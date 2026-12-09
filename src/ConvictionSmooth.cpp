// ConvictionSmooth - extra rendered frames between co-op lockstep simulation steps.
//
// In a lockstep session (co-op, LAN) the game steps the sim at the SyncSim rate and draws once per
// step; while it waits for the next step time it sleeps 1 ms at a time in the step-wait loop
// (0x7C330E). This mod replaces those two sleep calls: when a frame is due and the remaining time
// allows, it re-runs only the client draw (UWindowsClient::Tick -> viewport Repaint ->
// UGameEngine::Draw), the same call the engine tick makes after Level->Tick. No tick, no level
// update, no frame-boundary work (0x78BEEC) runs for an extra frame.
//
// The rendered camera (and only that) is smoothed: the call from Draw into the frame renderer
// (0x789A6D) gets a camera rotation blended between the last two real frames (or extrapolated),
// with the location orbited about the view target. The true camera is put back right after, so the
// scene node Draw stores in the viewport (+0x2BC) is bit-identical to vanilla.
//
// Sim safety: extra frames run only the per-viewport draw, which vanilla already runs on one peer
// only (each draws its own viewport), so per-player state it touches cannot be checksum-relevant.
// Count-based global effects are the risk; the synced RNG (SyncSim +0xC0) is snapshotted around each
// extra frame and restored if it moved, and a change of the step counter turns the mod off.
// Threaded rendering (l3d-thread) needs the frame-boundary swap, so extra frames are skipped then.
// Actor (tier 2) and bone (tier 3) interpolation are not implemented.
// Builds: retail 1.04 and Ubisoft Connect 2015 (addresses above are retail; the table below has both).

#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#include <math.h>
#include <stdio.h>
#include <string.h>
#include "scc.h"

using scc::g_log;
using scc::IsGameProcess;
using scc::OpenLog;
using scc::Log;
using scc::ReadFloat;
using scc::CheckBytes;
using scc::PatchLock;
using scc::WriteCodeAtomic;

namespace {

// ---------------------------------------------------------------------------------------------
// Game addresses (Conviction_game.exe, image base 0x400000, no ASLR): retail 1.04, Ubisoft Connect
// 2015; 0 on any other build
// ---------------------------------------------------------------------------------------------
const DWORD SITE_WaitStep = scc::VA(0x007C3526, 0x007C3A01);  // E8 sleep, step state 1 (before the next step time)
const DWORD SITE_WaitPeer = scc::VA(0x007C344B, 0x007C3926);  // E8 sleep, step state 2 (a peer's input missing)
const DWORD FN_Sleep = scc::VA(0x00447065, 0x00447944);       // void __cdecl(float seconds)
const DWORD SITE_Render = scc::VA(0x00795E54, 0x007960DA);    // E8 in UGameEngine::Draw
const DWORD FN_Render = scc::VA(0x00789A6D, 0x00789D33);      // void __cdecl(ViewCtx*): builds and (immediate) presents
const DWORD FN_GetEngine = scc::VA(0x00792C63, 0x00792ECC);   // UEngine* __cdecl()
const DWORD FN_Threaded = scc::VA(0x007875DE, 0x007878EE);    // bool __cdecl(): render thread in use
const DWORD G_SyncSim = scc::VA(0x0142DBA0, 0x0142EC60);
const DWORD G_NetSession = scc::VA(0x0142DFC4, 0x0142F084);
const DWORD G_FrameNumber = scc::VA(0x01266038, 0x012670D8);  // incremented once per engine tick (not by Draw)
// The 1 ms sleep's float constant, pushed before both wait sleeps.
const char* const SIG_Wait = scc::GameBuild() == scc::BUILD_UBI2015 ? "D9 05 C8 48 14 01 51 D9 1C 24 E8"
                                                                     : "D9 05 68 54 F4 00 51 D9 1C 24 E8";

constexpr DWORD SS_Step = 0x70;   // step counter
constexpr DWORD SS_State = 0x7C;  // 3 = running
constexpr DWORD SS_Hz = 0x90;     // float step frequency
constexpr DWORD SS_Rng = 0xC0;    // synced Mersenne Twister (624 dwords + index + mag01)
constexpr DWORD RNG_Size = 0x9CC;
constexpr DWORD ENG_Client = 0x44;
constexpr DWORD VT_ClientTick = 0x74;  // void __thiscall()
constexpr DWORD ACT_Location = 0x94;

// ViewCtx (dwords): [0] viewport, [1] view actor, [2..4] location, [5..7] rotation (P, Y, R).
constexpr int CTX_Actor = 1, CTX_Loc = 2, CTX_Rot = 5;

using SleepFn = void(__cdecl*)(float);
using RenderFn = void(__cdecl*)(DWORD*);
using GetEngineFn = BYTE*(__cdecl*)();
using BoolFn = int(__cdecl*)();
using ThisFn = void(__fastcall*)(void* self, void*);
const SleepFn g_sleep = reinterpret_cast<SleepFn>(FN_Sleep);
const RenderFn g_render = reinterpret_cast<RenderFn>(FN_Render);

// ---------------------------------------------------------------------------------------------
// Config
// ---------------------------------------------------------------------------------------------
enum Cam { CAM_Hold, CAM_Interpolate, CAM_Extrapolate };

struct Config {
    bool enabled = true;
    float fps = 60;
    int cam = CAM_Interpolate;
    bool orbit = true;
    bool whileWaiting = true;
    bool preciseWait = false;
    float maxCostMs = 20;
    float marginMs = 1;
    float cutDeg = 30;
    float cutDist = 150;
    bool actors = false;
    bool bones = false;
    bool log = true;
    bool stats = true;
};
Config g_cfg;
char g_dir[MAX_PATH];

float Clamp(float v, float lo, float hi) { return v < lo ? lo : v > hi ? hi : v; }

void LoadConfig() {
    const char* ini = scc::g_ini;
    const char* s = "Smooth";
    char buf[32];
    g_cfg.enabled = GetPrivateProfileIntA(s, "Enabled", 1, ini) != 0;
    g_cfg.fps = Clamp(ReadFloat(s, "TargetFPS", 120), 30, 500);
    GetPrivateProfileStringA(s, "Camera", "Interpolate", buf, sizeof(buf), ini);
    g_cfg.cam = !_stricmp(buf, "Hold") ? CAM_Hold : !_stricmp(buf, "Extrapolate") ? CAM_Extrapolate : CAM_Interpolate;
    g_cfg.orbit = GetPrivateProfileIntA(s, "Orbit", 1, ini) != 0;
    g_cfg.whileWaiting = GetPrivateProfileIntA(s, "WhileWaiting", 1, ini) != 0;
    g_cfg.preciseWait = GetPrivateProfileIntA(s, "PreciseWait", 0, ini) != 0;
    g_cfg.maxCostMs = Clamp(ReadFloat(s, "MaxFrameCostMs", 20), 2, 50);
    g_cfg.marginMs = Clamp(ReadFloat(s, "MarginMs", 1), 0, 20);
    g_cfg.cutDeg = Clamp(ReadFloat(s, "CutAngle", 30), 1, 180);
    g_cfg.cutDist = Clamp(ReadFloat(s, "CutDistance", 150), 1, 2000);
    g_cfg.actors = GetPrivateProfileIntA(s, "ActorInterpolation", 0, ini) != 0;
    g_cfg.bones = GetPrivateProfileIntA(s, "BoneInterpolation", 0, ini) != 0;
    g_cfg.log = GetPrivateProfileIntA(s, "Log", 1, ini) != 0;
    g_cfg.stats = GetPrivateProfileIntA(s, "StatsLog", 1, ini) != 0;
}

void LogConfig(const char* head) {
    static const char* const cam[] = {"Hold", "Interpolate", "Extrapolate"};
    Log("%s: Enabled=%d TargetFPS=%.0f Camera=%s Orbit=%d WhileWaiting=%d PreciseWait=%d MaxFrameCostMs=%.1f "
        "MarginMs=%.1f CutAngle=%.0f CutDistance=%.0f",
        head, g_cfg.enabled, g_cfg.fps, cam[g_cfg.cam], g_cfg.orbit, g_cfg.whileWaiting, g_cfg.preciseWait, g_cfg.maxCostMs,
        g_cfg.marginMs, g_cfg.cutDeg, g_cfg.cutDist);
    if (g_cfg.actors || g_cfg.bones) Log("ActorInterpolation / BoneInterpolation are not implemented; ignored");
}

// ---------------------------------------------------------------------------------------------
// Time / game state (all render-only; nothing here reaches the sim)
// ---------------------------------------------------------------------------------------------
LARGE_INTEGER g_qpf, g_qp0;

double Now() {
    LARGE_INTEGER c;
    QueryPerformanceCounter(&c);
    return static_cast<double>(c.QuadPart - g_qp0.QuadPart) / static_cast<double>(g_qpf.QuadPart);
}

BYTE* SyncSim() {
    __try {
        return *reinterpret_cast<BYTE* volatile*>(G_SyncSim);
    } __except (EXCEPTION_EXECUTE_HANDLER) {
        return nullptr;
    }
}

bool SyncRunning(BYTE* ss) {
    __try {
        return ss && *reinterpret_cast<volatile int*>(ss + SS_State) == 3;
    } __except (EXCEPTION_EXECUTE_HANDLER) {
        return false;
    }
}

double StepPeriod(BYTE* ss) {
    float hz = *reinterpret_cast<float*>(ss + SS_Hz);
    return (hz >= 5 && hz <= 240) ? 1.0 / hz : 1.0 / 30;
}

int Threaded() {
    __try {
        return reinterpret_cast<BoolFn>(FN_Threaded)() ? 1 : 0;
    } __except (EXCEPTION_EXECUTE_HANDLER) {
        return -1;
    }
}

bool ReadVec(DWORD actor, float out[3]) {
    if (actor < 0x10000) return false;
    __try {
        memcpy(out, reinterpret_cast<const void*>(actor + ACT_Location), 12);
        return isfinite(out[0]) && isfinite(out[1]) && isfinite(out[2]);
    } __except (EXCEPTION_EXECUTE_HANDLER) {
        return false;
    }
}

// ---------------------------------------------------------------------------------------------
// Camera history (per viewport, from real frames only)
// ---------------------------------------------------------------------------------------------
struct Sample {
    float loc[3];
    int rot[3];
    DWORD actor;
    float pivot[3];
    float dist;  // camera to pivot along the view; 0 = no orbit
};
struct View {
    DWORD vp;
    Sample prev, cur;
    double t;  // time of the real frame that recorded cur
};
View g_views[4];

constexpr float kAng = 6.28318530718f / 65536.0f;

int WrapDiff(int to, int from) { return static_cast<short>(static_cast<unsigned short>(to - from)); }

void Forward(const int rot[3], float f[3]) {
    float p = rot[0] * kAng, y = rot[1] * kAng;
    f[0] = cosf(p) * cosf(y);
    f[1] = cosf(p) * sinf(y);
    f[2] = sinf(p);
}

View* FindView(DWORD vp, bool create) {
    for (View& v : g_views)
        if (v.vp == vp) return &v;
    if (!create) return nullptr;
    for (View& v : g_views)
        if (!v.vp) {
            v.vp = vp;
            return &v;
        }
    return nullptr;
}

void ToSample(const DWORD* ctx, Sample& s) {
    memcpy(s.loc, ctx + CTX_Loc, 12);
    memcpy(s.rot, ctx + CTX_Rot, 12);
    s.actor = ctx[CTX_Actor];
    s.dist = 0;
    float a[3], f[3];
    if (!ReadVec(s.actor, a)) return;
    Forward(s.rot, f);
    float t = (a[0] - s.loc[0]) * f[0] + (a[1] - s.loc[1]) * f[1] + (a[2] - s.loc[2]) * f[2];
    if (!(t > 1 && t < 2000)) return;
    for (int i = 0; i < 3; ++i) s.pivot[i] = s.loc[i] + f[i] * t;
    s.dist = t;
}

bool IsCut(const Sample& a, const Sample& b) {
    if (a.actor != b.actor) return true;
    float lim = g_cfg.cutDeg / 360.0f * 65536.0f;
    for (int i = 0; i < 3; ++i)
        if (fabsf(static_cast<float>(WrapDiff(b.rot[i], a.rot[i]))) > lim) return true;
    float dx = b.loc[0] - a.loc[0], dy = b.loc[1] - a.loc[1], dz = b.loc[2] - a.loc[2];
    return dx * dx + dy * dy + dz * dz > g_cfg.cutDist * g_cfg.cutDist;
}

bool g_haveCur[4];

void Record(View* v, const DWORD* ctx, double now) {
    int i = static_cast<int>(v - g_views);
    Sample s;
    ToSample(ctx, s);
    v->prev = g_haveCur[i] ? v->cur : s;
    v->cur = s;
    if (IsCut(v->prev, v->cur)) v->prev = v->cur;  // no smoothing across a cut
    g_haveCur[i] = true;
    v->t = now;
}

// The camera to render: rotation blended by mode, location orbited about the pivot. into = ctx[2..7].
void Compose(const View* v, double now, double period, DWORD into[6]) {
    const Sample& c = v->cur;
    const Sample& p = v->prev;
    float a = static_cast<float>((now - v->t) / period);
    a = Clamp(a, 0, 1);
    int rot[3];
    for (int i = 0; i < 3; ++i) {
        int d = WrapDiff(c.rot[i], p.rot[i]);
        if (g_cfg.cam == CAM_Interpolate)  // relative to cur, so a = 1 is exactly cur
            rot[i] = c.rot[i] + static_cast<int>(lroundf(d * (a - 1)));
        else if (g_cfg.cam == CAM_Extrapolate)
            rot[i] = c.rot[i] + static_cast<int>(lroundf(d * a));
        else
            rot[i] = c.rot[i];
    }
    if (g_cfg.cam == CAM_Extrapolate) {  // keep pitch short of straight up / down
        int sp = static_cast<short>(static_cast<unsigned short>(rot[0]));
        int cp = static_cast<short>(static_cast<unsigned short>(c.rot[0]));
        if (sp > 16000 && sp > cp) rot[0] += (cp > 16000 ? cp : 16000) - sp;
        if (sp < -16000 && sp < cp) rot[0] += (cp < -16000 ? cp : -16000) - sp;
    }
    for (int i = 0; i < 3; ++i)
        if (c.rot[i] >= 0 && c.rot[i] < 65536) rot[i] &= 0xFFFF;  // same range as the game's value
    float loc[3] = {c.loc[0], c.loc[1], c.loc[2]};
    bool same = rot[0] == c.rot[0] && rot[1] == c.rot[1] && rot[2] == c.rot[2];
    if (g_cfg.orbit && c.dist > 0 && !same) {
        float f[3];
        Forward(rot, f);
        for (int i = 0; i < 3; ++i) loc[i] = c.pivot[i] - f[i] * c.dist;
    }
    memcpy(into, loc, 12);
    memcpy(into + 3, rot, 12);
}

// ---------------------------------------------------------------------------------------------
// State / stats
// ---------------------------------------------------------------------------------------------
bool g_installed = false;
bool g_inExtra = false;
bool g_broken = false;
bool g_running = false;  // SyncSim running (last seen)
double g_lastReal = 0, g_lastPresent = 0, g_lastExtra = -10;
double g_waitMark = 0, g_waitEnd = 0;  // estimated end of the latest wait call / of the wait before this step
DWORD g_frameNo = 0;
double g_cost = 0, g_realCost = 0;  // EMA seconds: extra frame (whole client tick), real render call
BYTE g_rng[RNG_Size];
int g_threadedSeen = 0;
struct Stats {
    int ticks, extras, skipBudget, skipCost, skipThreaded, rngRestores, drift, sleeps;
    double cost, sleepTime;
} g_st;
double g_statT = 0;
int g_rngLogs = 0;

void SessionCheck(BYTE* ss, bool running) {
    if (running == g_running) return;
    g_running = running;
    if (running) {
        DWORD net = 0;
        __try {
            net = *reinterpret_cast<volatile DWORD*>(G_NetSession);
        } __except (EXCEPTION_EXECUTE_HANDLER) {
        }
        Log("Lockstep session running (networked=%lu, step %.1f Hz)", net, 1.0 / StepPeriod(ss));
    } else {
        Log("Lockstep session ended");
        memset(g_views, 0, sizeof(g_views));
        memset(g_haveCur, 0, sizeof(g_haveCur));
        g_lastReal = g_waitEnd = 0;
    }
}

void StatsTick(BYTE* ss, double now) {
    if (now - g_statT < 1.0) return;
    double span = now - g_statT;
    if (g_cfg.stats && g_statT > 0 && g_running)
        Log("step %.1f Hz | ticks %.1f/s | extra %.1f/s (%.2f ms avg) | waits skipped: budget %d, cost %d, "
            "threaded %d | 1 ms sleep took %.2f ms avg | rng restores %d | camera drift %d",
            1.0 / StepPeriod(ss), g_st.ticks / span, g_st.extras / span,
            g_st.extras ? g_st.cost / g_st.extras * 1000 : 0.0, g_st.skipBudget, g_st.skipCost, g_st.skipThreaded,
            g_st.sleeps ? g_st.sleepTime / g_st.sleeps * 1000 : 0.0, g_st.rngRestores, g_st.drift);
    memset(&g_st, 0, sizeof(g_st));
    g_statT = now;
}

// ---------------------------------------------------------------------------------------------
// Hook B: the render call in UGameEngine::Draw
// ---------------------------------------------------------------------------------------------
void __cdecl SmoothRender(DWORD* ctx) {
    BYTE* ss = SyncSim();
    bool running = SyncRunning(ss);
    if (!g_inExtra) SessionCheck(ss, running);
    if (!g_cfg.enabled || g_broken || !running) {
        g_render(ctx);
        return;
    }
    double now = Now();
    double period = StepPeriod(ss);
    View* v = FindView(ctx[0], !g_inExtra);
    if (!g_inExtra) {
        DWORD frame = *reinterpret_cast<volatile DWORD*>(G_FrameNumber);
        if (frame != g_frameNo || g_lastReal <= 0) {  // first viewport of this engine tick
            g_frameNo = frame;
            ++g_st.ticks;
            g_waitEnd = g_waitMark > g_lastReal ? g_waitMark : 0;
            g_lastReal = now;
            StatsTick(ss, now);
        }
        if (v) Record(v, ctx, now);
    } else if (v && memcmp(ctx + CTX_Loc, v->cur.loc, 12) | memcmp(ctx + CTX_Rot, v->cur.rot, 12)) {
        ++g_st.drift;  // Draw's own camera differs from the real frame's (render-only, so harmless)
    }
    // Real frames are only shifted while extra frames are being drawn (Interpolate lags one step).
    bool smooth = v && g_haveCur[v - g_views] && (g_inExtra || now - g_lastExtra < 0.5);
    DWORD keep[6], want[6];
    if (smooth) {
        memcpy(keep, ctx + CTX_Loc, 24);
        Compose(v, now, period, want);
        memcpy(ctx + CTX_Loc, want, 24);
    }
    double t0 = Now();
    g_render(ctx);
    if (!g_inExtra) {
        double c = Now() - t0;
        g_realCost = g_realCost > 0 ? g_realCost * 0.8 + c * 0.2 : c;
    }
    if (smooth)
        for (int i = 0; i < 6; ++i)
            if (ctx[CTX_Loc + i] == want[i]) ctx[CTX_Loc + i] = keep[i];  // true camera back for Draw
    g_lastPresent = Now();
}

// ---------------------------------------------------------------------------------------------
// Hook A: the sleeps in the step-wait loop
// ---------------------------------------------------------------------------------------------
bool CallClientTick() {
    __try {
        BYTE* eng = reinterpret_cast<GetEngineFn>(FN_GetEngine)();
        if (!eng) return true;
        void* client = *reinterpret_cast<void**>(eng + ENG_Client);
        if (!client) return true;
        DWORD vt = *reinterpret_cast<DWORD*>(client);
        reinterpret_cast<ThisFn>(*reinterpret_cast<DWORD*>(vt + VT_ClientTick))(client, nullptr);
        return true;
    } __except (EXCEPTION_EXECUTE_HANDLER) {
        return false;
    }
}

// True if an extra frame was drawn (then the 1 ms sleep is skipped: the frame took longer).
bool TryExtra(bool peerWait) {
    double now = Now();
    g_waitMark = now + 0.001;
    if (!g_cfg.enabled || g_broken || g_inExtra) return false;
    if (peerWait && !g_cfg.whileWaiting) return false;
    BYTE* ss = SyncSim();
    if (!SyncRunning(ss)) return false;
    if (g_lastReal <= 0 || now - g_lastReal > 0.5) return false;  // no real frame lately (loading, menu)
    if (now - g_lastPresent < 1.0 / g_cfg.fps) return false;
    int th = Threaded();
    if (th != 0) {
        ++g_st.skipThreaded;
        if (th != g_threadedSeen) Log(th > 0 ? "Threaded rendering (l3d-thread) is on: no extra frames"
                                             : "Render mode unreadable: no extra frames");
        g_threadedSeen = th;
        return false;
    }
    g_threadedSeen = 0;
    double cost = g_cost > g_realCost ? g_cost : g_realCost;
    if (cost * 1000 > g_cfg.maxCostMs) {
        ++g_st.skipCost;
        return false;
    }
    if (!peerWait) {
        double base = g_waitEnd > 0 ? g_waitEnd : g_lastReal;
        double left = base + StepPeriod(ss) - now;
        if (left < cost * 1.25 + g_cfg.marginMs / 1000) {
            ++g_st.skipBudget;
            return false;
        }
    }

    BYTE* rng = ss + SS_Rng;
    DWORD step = *reinterpret_cast<volatile DWORD*>(ss + SS_Step);
    memcpy(g_rng, rng, RNG_Size);
    g_inExtra = true;
    double t0 = Now();
    bool ok = CallClientTick();
    double t1 = Now();
    g_inExtra = false;
    if (!ok) {
        g_broken = true;
        Log("Fault inside an extra frame; extra frames off until restart");
    }
    if (memcmp(g_rng, rng, RNG_Size)) {
        memcpy(rng, g_rng, RNG_Size);
        ++g_st.rngRestores;
        if (g_rngLogs++ < 5) Log("Extra frame moved the synced RNG; restored");
    }
    if (*reinterpret_cast<volatile DWORD*>(ss + SS_Step) != step) {
        g_broken = true;
        Log("Sim step counter changed during an extra frame; extra frames off until restart");
    }
    double c = t1 - t0;
    g_cost = g_cost > 0 ? g_cost * 0.8 + c * 0.2 : c;
    g_st.cost += c;
    ++g_st.extras;
    g_lastExtra = t1;
    g_waitMark = t1;
    return true;
}

#ifndef CREATE_WAITABLE_TIMER_HIGH_RESOLUTION
#define CREATE_WAITABLE_TIMER_HIGH_RESOLUTION 0x2
#endif
HANDLE g_timer = nullptr;  // high-resolution waitable timer (Windows 10 1803+), PreciseWait

// The game's sleep; PreciseWait makes the 1 ms really 1 ms instead of a whole timer tick.
void Wait(float s) {
    double t0 = Now();
    bool done = false;
    if (g_cfg.preciseWait && g_cfg.enabled && g_running) {
        if (!g_timer)
            g_timer = CreateWaitableTimerExW(nullptr, nullptr, CREATE_WAITABLE_TIMER_HIGH_RESOLUTION, TIMER_ALL_ACCESS);
        LARGE_INTEGER due;
        due.QuadPart = -static_cast<LONGLONG>(s * 1e7f);
        done = g_timer && SetWaitableTimer(g_timer, &due, 0, nullptr, nullptr, FALSE) &&
               WaitForSingleObject(g_timer, 100) == WAIT_OBJECT_0;
    }
    if (!done) g_sleep(s);
    g_st.sleepTime += Now() - t0;
    ++g_st.sleeps;
}

void __cdecl SleepStep(float s) {
    if (!TryExtra(false)) Wait(s);
}

void __cdecl SleepPeer(float s) {
    if (!TryExtra(true)) Wait(s);
}

// ---------------------------------------------------------------------------------------------
// Install
// ---------------------------------------------------------------------------------------------
DWORD CallTarget(DWORD site) { return site + 5 + *reinterpret_cast<const int*>(site + 1); }

struct Site {
    DWORD at;        // the E8
    const char* sig; // bytes from at - back
    DWORD back;
    DWORD target;
    void* mine;
    const char* what;
};

bool Install() {
    const Site sites[] = {
        {SITE_WaitStep, SIG_Wait, 10, FN_Sleep, reinterpret_cast<void*>(&SleepStep), "step-wait sleep"},
        {SITE_WaitPeer, SIG_Wait, 10, FN_Sleep, reinterpret_cast<void*>(&SleepPeer), "peer-wait sleep"},
        {SITE_Render, "8D 44 24 10 50 E8", 5, FN_Render, reinterpret_cast<void*>(&SmoothRender), "Draw render call"},
    };
    if (scc::GameBuild() == scc::BUILD_UNKNOWN) {
        Log("Not available on this Conviction_game.exe build (%s); nothing patched", scc::BuildName(scc::GameBuild()));
        return false;
    }
    PatchLock lock;
    for (const Site& s : sites) {
        if (!CheckBytes(s.at - s.back, s.sig)) {
            Log("%s at %08lX: unexpected bytes; nothing patched", s.what, s.at);
            return false;
        }
        DWORD cur = CallTarget(s.at);
        if (cur != s.target) {
            Log("%s at %08lX calls %08lX, not %08lX (another mod?); nothing patched", s.what, s.at, cur, s.target);
            return false;
        }
    }
    for (const Site& s : sites) {
        int rel = static_cast<int>(reinterpret_cast<DWORD>(s.mine) - (s.at + 5));
        if (!WriteCodeAtomic(s.at + 1, &rel, 4)) {
            Log("%s at %08lX: write failed", s.what, s.at);
            return false;  // earlier sites stay hooked; each hook is a plain pass-through on its own
        }
    }
    return true;
}

}  // namespace

BOOL APIENTRY DllMain(HMODULE module, DWORD reason, LPVOID) {
    if (reason != DLL_PROCESS_ATTACH) return TRUE;
    DisableThreadLibraryCalls(module);
    if (!IsGameProcess()) return TRUE;

    QueryPerformanceFrequency(&g_qpf);
    QueryPerformanceCounter(&g_qp0);
    GetModuleFileNameA(module, g_dir, MAX_PATH);
    if (char* slash = strrchr(g_dir, '\\')) *slash = '\0';
    snprintf(scc::g_ini, sizeof(scc::g_ini), "%s\\ConvictionSmooth.ini", g_dir);
    LoadConfig();
    if (g_cfg.log) g_log = OpenLog(g_dir, "ConvictionSmooth");
    LogConfig("ConvictionSmooth 1 loaded");
    Log("Game build: %s", scc::BuildName(scc::GameBuild()));
    g_installed = Install();
    if (g_installed)
        Log("Hooks installed (step-wait %08lX, peer-wait %08lX, render %08lX)", SITE_WaitStep, SITE_WaitPeer, SITE_Render);
    else
        Log("Not installed; the game runs unchanged");
    return TRUE;
}

// Re-reads the INI; every key but Log applies at once. Called on the game thread. Returns 1.
extern "C" __declspec(dllexport) int __cdecl ConvictionReload() {
    if (!g_dir[0]) return 1;
    LoadConfig();
    LogConfig("Settings reloaded");
    return 1;
}
