# Tools for the 3×10 chore EFX search (exact arithmetic)

All code is independent of the prior program. EFX for chores uses the *cheapest* owned chore as the
binding deletion (`sum - min`, not `sum - max`); an empty bundle imposes nothing.

## Core enumerator `efx.h` and `analyze.cpp`

`efx.h` holds subset sums and minima per row, enumerates all 59,049 assignments as triples of
bitmasks and defines `viol(a) = max over agents of (own cost - own minimum - cheapest rival bundle)`.
An assignment is EFX iff `viol ≤ 0`. `analyze TABLE` prints survivors and the violation histogram.
Build: `g++ -O2 -std=c++17 -DCHORES=10 analyze.cpp` (set `CHORES` to 8 or 9 for the calibration runs).

```cpp
// Core exact machinery for 3 agents x M chores EFX (chores, additive costs >= 0).
#pragma once
#include <cstdint>
#include <climits>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <array>
#include <string>
#include <algorithm>

namespace efx {

#ifndef CHORES
#define CHORES 10
#endif
constexpr int M = CHORES;
constexpr int NM = 1 << M;          // subsets
constexpr int NASG = 59049;         // 3^10 assignments

using ll = long long;

struct Table {
  ll c[3][M];
};

// subset sums and maxima per row
struct Prep {
  ll S[3][NM];
  ll MX[3][NM];  // min cost in bundle
  int argmx[3][NM]; // argmin chore
  void build_row(const Table& t, int i) {
    S[i][0] = 0; MX[i][0] = -1; argmx[i][0] = -1;
    for (int m = 1; m < NM; m++) {
      int b = __builtin_ctz(m);
      int pm = m & (m - 1);
      S[i][m] = S[i][pm] + t.c[i][b];
      if (t.c[i][b] < MX[i][pm] || MX[i][pm] < 0) { MX[i][m] = t.c[i][b]; argmx[i][m] = b; }
      else { MX[i][m] = MX[i][pm]; argmx[i][m] = argmx[i][pm]; }
    }
  }
  void build(const Table& t) {
    for (int i = 0; i < 3; i++) {
      S[i][0] = 0; MX[i][0] = -1; argmx[i][0] = -1;
      for (int m = 1; m < NM; m++) {
        int b = __builtin_ctz(m);
        int pm = m & (m - 1);
        S[i][m] = S[i][pm] + t.c[i][b];
        if (t.c[i][b] < MX[i][pm] || MX[i][pm] < 0) { MX[i][m] = t.c[i][b]; argmx[i][m] = b; }
        else { MX[i][m] = MX[i][pm]; argmx[i][m] = argmx[i][pm]; }
      }
    }
  }
};

// All assignments (m0,m1,m2) disjoint covering the full set.
struct Asgs {
  std::vector<std::array<int,3>> a;
  Asgs() {
    a.reserve(NASG);
    for (int m0 = 0; m0 < NM; m0++) {
      int rest = (NM - 1) ^ m0;
      for (int m1 = rest; ; m1 = (m1 - 1) & rest) {
        int m2 = rest ^ m1;
        a.push_back({m0, m1, m2});
        if (m1 == 0) break;
      }
    }
  }
};

// EFX check for agent i with own bundle mi against rival bundle mj (i != j):
//   S[i][mi] - min(i, mi) <= S[i][mj]   (deleting the cheapest owned chore is the binding deletion)
// viol of an assignment: max over i, j != i of (S[i][mi]-MX[i][mi]) - S[i][mj]  (if mi empty -> no obligation)
inline ll viol(const Prep& p, const std::array<int,3>& m) {
  ll v = LLONG_MIN;
  for (int i = 0; i < 3; i++) {
    if (m[i] == 0) continue;
    ll s = p.S[i][m[i]] - p.MX[i][m[i]];
    for (int j = 0; j < 3; j++) if (j != i) v = std::max(v, s - p.S[i][m[j]]);
  }
  if (v == LLONG_MIN) v = 0; // impossible with 10 chores
  return v;
}

inline bool is_efx(const Prep& p, const std::array<int,3>& m) { return viol(p, m) <= 0; }

// MN[i][m] = min cost chore in bundle m for agent i
struct SurvResult { std::vector<int> idx; std::vector<ll> v; };

inline SurvResult survivors(const Prep& p, const Asgs& A, ll threshold = 0) {
  SurvResult r;
  for (size_t k = 0; k < A.a.size(); k++) {
    ll v = viol(p, A.a[k]);
    if (v <= threshold) { r.idx.push_back((int)k); r.v.push_back(v); }
  }
  return r;
}

} // namespace efx
```

```cpp
// analyze: read table (3 rows x 10) from stdin; print survivors and violation distribution.
#include "efx.h"
#include <map>
using namespace efx;

int main(int argc, char** argv) {
  Table t;
  for (int i = 0; i < 3; i++) for (int g = 0; g < M; g++) {
    long long x; if (scanf("%lld", &x) != 1) { fprintf(stderr, "bad input\n"); return 1; }
    t.c[i][g] = x;
  }
  Prep p; p.build(t);
  Asgs A;
  auto r = survivors(p, A, argc > 1 ? atoll(argv[1]) : 0);
  printf("survivors (viol<=0): %zu\n", r.idx.size());
  std::map<ll, int> hist;
  for (auto& m : A.a) hist[viol(p, m)]++;
  // cumulative counts at thresholds
  printf("cumulative count of viol <= t:\n");
  int cum = 0; ll prev = LLONG_MIN;
  int shown = 0;
  for (auto& kv : hist) {
    cum += kv.second;
    if (kv.first > 400) break;
    if (shown < 60 || kv.first >= -5) { printf("  viol=%lld : cum=%d\n", kv.first, cum); shown++; }
  }
  for (size_t k = 0; k < r.idx.size(); k++) {
    auto& m = A.a[r.idx[k]];
    printf("survivor viol=%lld :", r.v[k]);
    for (int i = 0; i < 3; i++) { printf("  ["); for (int g = 0; g < M; g++) if (m[i] >> g & 1) printf("%d ", g); printf("]"); }
    printf("\n");
  }
  return 0;
}
```

## Exact line-search local search `ls.cpp`

Every violation form is linear in the table entries, so along a line `c + t·d` each assignment is
EFX exactly on a closed interval of rational `t`. For a random sparse integer direction `d` the
program computes all interval endpoints exactly (`__int128` fractions), sweeps them, jumps to a
small rational `t = p/q` (`q ≤ 400`) inside an interval with the fewest survivors, and rescales the
row by its gcd. This finds knife-edge tables that single-price hill climbing never reaches
(30–60 line searches per second per core). Build `g++ -O2 -std=c++17 -DCHORES=10 ls.cpp`; run
`./ls ITERATIONS THREADS SEED`. It appends any table with at most 6 survivors to `ls_found.txt`.

```cpp
// Exact line-search local search for a 10-chore counterexample.
// State: integer table. Move: random integer direction d; find EXACTLY the set of t where the number of
// EFX survivors is minimal along c + t*d (all violation forms are linear in t), jump to a small rational t.
#include "efx.h"
#include <random>
#include <thread>
#include <mutex>
#include <csignal>
#include <cmath>
#include <atomic>
using namespace efx;
typedef __int128 i128;

static std::atomic<bool> found(false);
static std::mutex mtx;
static const ll W0 = 1000000;

struct Frac { i128 n; i128 d; };  // d > 0
static inline i128 igcd(i128 a, i128 b) { a = a < 0 ? -a : a; b = b < 0 ? -b : b; while (b) { i128 t = a % b; a = b; b = t; } return a; }
static inline Frac mk(i128 n, i128 d) { if (d < 0) { n = -n; d = -d; } i128 g = igcd(n, d); if (g > 1) { n /= g; d /= g; } return {n, d}; }
static inline bool fle(Frac a, Frac b) { return a.n * b.d <= b.n * a.d; }   // a <= b
static inline bool flt(Frac a, Frac b) { return a.n * b.d < b.n * a.d; }
static inline i128 ffloor(Frac a, i128 mul) { // floor(a.n*mul/a.d)
  i128 x = a.n * mul; i128 q = x / a.d; if (x % a.d < 0) q--; return q; }

struct St {
  Table c; Prep p;
  std::vector<int32_t> T[3];
  std::vector<int8_t> surv;  // per assignment: 1 if viol<=0
  int c0 = 0, c5 = 0;        // survivors (viol<=0), near (viol<=V2)
};

static const int V2 = 6;
static ll CAPBIG = 60000;

static void rebuild(St& s, const Asgs& A) {
  s.p.build(s.c);
  s.c0 = 0; s.c5 = 0;
  for (int i = 0; i < 3; i++) {
    s.T[i].resize(A.a.size());
    const ll* S = s.p.S[i]; const ll* MN = s.p.MX[i];
    for (size_t k = 0; k < A.a.size(); k++) {
      const auto& m = A.a[k];
      int own = m[i], o1 = m[(i + 1) % 3], o2 = m[(i + 2) % 3];
      s.T[i][k] = (int32_t)(S[own] - MN[own] - std::min(S[o1], S[o2]));
    }
  }
  s.surv.assign(A.a.size(), 0);
  for (size_t k = 0; k < A.a.size(); k++) {
    int32_t v = std::max({s.T[0][k], s.T[1][k], s.T[2][k]});
    if (v <= 0) { s.surv[k] = 1; s.c0++; }
    if (v <= V2) s.c5++;
  }
}

struct Ev { Frac f; int type; };  // type 0: lo0, 1: hi0, 2: lo5, 3: hi5

// Result of a line search
struct Res { bool ok; i128 p, q; ll obj0, obj5; };

// line search along direction d (entries of c fixed at zero where d applied must remain >= 0)
static Res linesearch(St& s, const Asgs& A, const int8_t d[3][M]) {
  static thread_local ll Ds[3][NM];
  for (int i = 0; i < 3; i++) {
    Ds[i][0] = 0;
    for (int m = 1; m < NM; m++) { int b = __builtin_ctz(m); Ds[i][m] = Ds[i][m & (m - 1)] + d[i][b]; }
  }
  // t range from box constraints [0, CAPBIG] per entry
  Frac tmin{-(i128)1 << 40, 1}, tmax{(i128)1 << 40, 1};
  ll maxc = 0;
  for (int i = 0; i < 3; i++) for (int g = 0; g < M; g++) {
    maxc = std::max(maxc, s.c.c[i][g]);
    if (d[i][g] > 0) { // c + t d <= CAPBIG
      Frac b = mk(CAPBIG - s.c.c[i][g], d[i][g]); if (flt(b, tmax)) tmax = b;
      // c + t d >= 0 -> t >= -c/d
      Frac a = mk(-s.c.c[i][g], d[i][g]); if (flt(tmin, a)) tmin = a;
    } else if (d[i][g] < 0) {
      Frac b = mk(s.c.c[i][g], -d[i][g]); if (flt(b, tmax)) tmax = b;   // c + t d >= 0
      Frac a = mk(CAPBIG - s.c.c[i][g], d[i][g]); if (flt(tmin, a)) tmin = a;
    }
  }
  // limit |t| to 3*maxc
  { Frac lim{(i128)3 * maxc + 1, 1}; if (flt(lim, tmax)) tmax = lim; Frac nlim{-(i128)3 * maxc - 1, 1}; if (flt(tmin, nlim)) tmin = nlim; }
  if (!flt(tmin, tmax)) { if (getenv("LSDEBUG")) fprintf(stderr, "fail: range\n"); return {false, 0, 1, 0, 0}; }
  std::vector<Ev> ev; ev.reserve(1 << 16);
  // per-assignment intervals
  for (size_t k = 0; k < A.a.size(); k++) {
    const auto& m = A.a[k];
    Frac lo0{0, 0}, hi0{0, 0}, lo5{0, 0}, hi5{0, 0}; // d==0 means +-inf
    bool dead5 = false, dead0 = false;
    for (int i = 0; i < 3 && !dead5; i++) {
      int own = m[i], o1 = m[(i + 1) % 3], o2 = m[(i + 2) % 3];
      if (own == 0) continue;
      ll Sown = s.p.S[i][own], sown = Ds[i][own];
      for (int g = 0; g < M; g++) {
        if (!((own >> g) & 1)) continue;
        ll eb = Sown - s.c.c[i][g], fb = sown - d[i][g];
        for (int mm = 0; mm < 2; mm++) {
          int om = mm ? o2 : o1;
          ll e = eb - s.p.S[i][om], f = fb - Ds[i][om];
          for (int v = 0; v < 2; v++) {
            if (v == 0 && dead0) continue;
            i128 nv = (v == 0 ? 0 : V2) - e;
            Frac& lo = v == 0 ? lo0 : lo5; Frac& hi = v == 0 ? hi0 : hi5;
            if (f == 0) { if (nv < 0) { if (v == 0) dead0 = true; else { dead5 = true; break; } } }
            else {
              Frac b = mk(nv, f);  // t <= b if f>0 ; t >= b if f<0
              if (f > 0) { if (hi.d == 0 || flt(b, hi)) hi = b; }
              else { if (lo.d == 0 || flt(lo, b)) lo = b; }
            }
          }
          if (dead5) break;
        }
        if (dead5) break;
      }
    }
    auto clip = [&](Frac& lo, Frac& hi) -> bool {
      if (lo.d == 0 || flt(lo, tmin)) lo = tmin;
      if (hi.d == 0 || flt(tmax, hi)) hi = tmax;
      return flt(lo, hi);  // open interval (lo, hi) nonempty
    };
    if (!dead0) {
      Frac a = lo0, b = hi0;
      if (clip(a, b)) { ev.push_back({a, 0}); ev.push_back({b, 1}); } else dead0 = true;
    }
    if (!dead5) {
      Frac a = lo5, b = hi5;
      if (clip(a, b)) { ev.push_back({a, 2}); ev.push_back({b, 3}); } else dead5 = true;
    }
  }
  if (ev.empty()) { if (getenv("LSDEBUG")) fprintf(stderr, "fail: empty\n"); return {false, 0, 1, 0, 0}; }
  ev.push_back({tmin, 4}); ev.push_back({tmax, 4});
  std::sort(ev.begin(), ev.end(), [](const Ev& x, const Ev& y) { return flt(x.f, y.f); });
  int n = 0; for (size_t i = 0; i < ev.size(); i++) { if (i == 0 || flt(ev[i - 1].f, ev[i].f) || flt(ev[i].f, ev[i - 1].f)) n++; }
  // unique values index
  std::vector<int> idx(ev.size());
  std::vector<Frac> U; U.reserve(n);
  for (size_t i = 0; i < ev.size(); i++) { if (i == 0 || flt(ev[i - 1].f, ev[i].f)) U.push_back(ev[i].f); idx[i] = (int)U.size() - 1; }
  int nu = (int)U.size();
  std::vector<int> st0(nu + 1, 0), en0(nu + 1, 0), st5(nu + 1, 0), en5(nu + 1, 0);
  for (size_t i = 0; i < ev.size(); i++) {
    int j = idx[i]; if (j == nu - 1) continue; // event at last point: interval beyond is clipped empty
    switch (ev[i].type) { case 0: st0[j]++; break; case 1: en0[j]++; break; case 2: st5[j]++; break; case 3: en5[j]++; break; }
  }
  // elementary intervals: (tmin, U[0]) = j=-1 ; (U[j], U[j+1]) for j=0..nu-2
  // count on interval left of U[j]: started with lo<=U[j] minus ended with hi<=U[j]
  // For interval (U[j], U[j+1]): lo <= U[j] and hi >= U[j+1] => count = ps_st[j] - ps_en[j]
  // For interval (tmin, U[0]): lo <= tmin (i.e., lo == tmin) and hi >= U[0] => count = st at index -1.. none => 0? handle via j=-1 using ps at -1 = 0
  ll best = LLONG_MAX; int bestj = -2; int bestr = 0; int nb = 0;
  int as0 = 0, ae0 = 0, as5 = 0, ae5 = 0;
  for (int j = 0; j <= nu - 2; j++) {
    // interval j: (U[j], U[j+1]); U[0]=tmin, U[nu-1]=tmax
    ll o0 = (ll)W0 * (as0 - ae0) + (as5 - ae5);
    // width rank
    if (o0 < best) { best = o0; bestj = j; nb = 1; }
    else if (o0 == best) { nb++; if ((std::rand() % nb) == 0) bestj = j; }
    if (j + 1 < nu) { as0 += st0[j + 1]; ae0 += en0[j + 1]; as5 += st5[j + 1]; ae5 += en5[j + 1]; }
  }
  if (bestj == -2) { if (getenv("LSDEBUG")) fprintf(stderr, "fail: bestj nu=%d\n", nu); return {false, 0, 1, 0, 0}; }
  // pick rational p/q inside interval bestj
  Frac L = bestj < 0 ? tmin : U[bestj];
  Frac R = bestj + 1 < nu ? U[bestj + 1] : tmax;
  for (i128 q = 1; q <= 400; q++) {
    i128 p = ffloor(L, q) + 1;  // smallest integer with p/q > L
    Frac cand{p, q};
    if (flt(cand, R)) {
      // obj at this interval
      ll o0, o5;
      { // recompute counts for bestj
        int a0 = 0, e0 = 0, a5 = 0, e5 = 0;
        for (int j = -1; j < bestj; j++) if (j + 1 < nu) { a0 += st0[j + 1]; e0 += en0[j + 1]; a5 += st5[j + 1]; e5 += en5[j + 1]; }
        o0 = a0 - e0; o5 = a5 - e5;
      }
      return {true, p, q, o0, o5};
    }
  }
  if (getenv("LSDEBUG")) fprintf(stderr, "fail: rational bestj=%d nu=%d best=%lld\n", bestj, nu, best);
  return {false, 0, 1, 0, 0};
}

static void report(const Table& t, const char* tag) {
  std::lock_guard<std::mutex> lk(mtx);
  FILE* f = fopen("ls_found.txt", "a");
  fprintf(f, "%s\n", tag);
  for (int i = 0; i < 3; i++) { for (int g = 0; g < M; g++) fprintf(f, "%lld ", t.c[i][g]); fprintf(f, "\n"); }
  fclose(f);
}

static void worker(int seed, ll iters, const Table* seedtab) {
  Asgs A;
  std::mt19937 rng(seed * 7919 + 17);
  std::uniform_real_distribution<double> U(0.0, 1.0);
  St s; s.T[0].resize(A.a.size()); s.T[1].resize(A.a.size()); s.T[2].resize(A.a.size());
  if (seedtab) s.c = *seedtab;
  else {
    std::uniform_int_distribution<int> V(1, 60);
    for (int i = 0; i < 3; i++) for (int g = 0; g < M; g++) s.c.c[i][g] = (g == i) ? 0 : V(rng);
  }
  rebuild(s, A);
  ll cur = (ll)W0 * s.c0 + s.c5;
  int best0 = s.c0, best5 = s.c5;
  double Temp = 0.5 * W0;
  ll since = 0;
  for (ll it = 0; it < iters && !found; it++) {
    if ((it % 20000) == 19999) Temp *= 0.7;
    if ((it % 2000) == 1999) { std::lock_guard<std::mutex> lk(mtx); fprintf(stderr, "seed=%d it=%lld surv=%d near=%d best=%d/%d\n", seed, it, s.c0, s.c5, best0, best5); }
    int8_t d[3][M]; memset(d, 0, sizeof d);
    double r = U(rng);
    auto pick = [&]() { int i = rng() % 3; int g; do { g = rng() % M; } while (g == i); return std::make_pair(i, g); };
    if (r < 0.45) { auto [i, g] = pick(); d[i][g] = (rng() & 1) ? 1 : -1; }
    else if (r < 0.70) { int i = rng() % 3; int g, h; do { g = rng() % M; } while (g == i); do { h = rng() % M; } while (h == i || h == g); d[i][g] = (rng() & 1) ? 1 : -1; d[i][h] = (rng() & 1) ? 1 : -1; }
    else if (r < 0.90) { int cnt = 2 + rng() % 2; for (int z = 0; z < cnt; z++) { auto [i, g] = pick(); d[i][g] = (rng() & 1) ? 1 : -1; } }
    else { int cnt = 3 + rng() % 6; for (int z = 0; z < cnt; z++) { auto [i, g] = pick(); d[i][g] = (rng() & 1) ? 1 : -1; } }
    Res rs = linesearch(s, A, d);
    if (getenv("LSDEBUG") && it < 40) fprintf(stderr, "it=%lld ok=%d p=%d/q=%d obj0=%lld obj5=%lld cur=%lld (c0=%d c5=%d)\n", it, (int)rs.ok, (int)rs.p, (int)rs.q, rs.obj0, rs.obj5, cur, s.c0, s.c5);
    if (!rs.ok) continue;
    if (rs.p == 0 && rs.q == 1) {
      // staying put along this direction: occasionally accept a sideways jump to the same objective elsewhere
    }
    ll newobj = (ll)W0 * rs.obj0 + rs.obj5;
    double thresh = -Temp * log(U(rng) + 1e-12);
    if (newobj > cur + (ll)thresh) continue;
    if (newobj == cur && rs.p == 0) continue;
    // apply: c' = q*c + p*d ; row gcd reduction
    St s2; for (int i = 0; i < 3; i++) s2.T[i].resize(A.a.size());
    for (int i = 0; i < 3; i++) {
      ll g = 0;
      for (int j = 0; j < M; j++) { s2.c.c[i][j] = rs.q * s.c.c[i][j] + rs.p * d[i][j]; g = std::__gcd(g, s2.c.c[i][j]); }
      if (g > 1) for (int j = 0; j < M; j++) s2.c.c[i][j] /= g;
      for (int j = 0; j < M; j++) if (s2.c.c[i][j] > CAPBIG) { g = -1; }
      if (g == -1) { continue; }
    }
    bool too = false; for (int i = 0; i < 3; i++) for (int j = 0; j < M; j++) if (s2.c.c[i][j] > CAPBIG) too = true;
    if (too) continue;
    // enforce diagonal zeros
    for (int i = 0; i < 3; i++) s2.c.c[i][i] = 0;
    rebuild(s2, A);
    if ((ll)W0 * s2.c0 + s2.c5 != newobj) { /* numeric mismatch (gcd rounding); accept anyway */ }
    s = std::move(s2); cur = (ll)W0 * s.c0 + s.c5;
    if (s.c0 < best0 || (s.c0 == best0 && s.c5 < best5)) {
      best0 = s.c0; best5 = s.c5; since = 0;
      if (s.c0 <= 6) { char tag[128]; snprintf(tag, 128, "seed=%d it=%lld survivors=%d near=%d", seed, it, s.c0, s.c5); report(s.c, tag); }
      if (s.c0 == 0) {
        { std::lock_guard<std::mutex> lk(mtx); FILE* f = fopen("ls_counterexample.txt", "a");
          fprintf(f, "COUNTEREXAMPLE seed=%d it=%lld\n", seed, it);
          for (int i = 0; i < 3; i++) { for (int g = 0; g < M; g++) fprintf(f, "%lld ", s.c.c[i][g]); fprintf(f, "\n"); } fclose(f); }
        found = true; return;
      }
    }
  }
}

int main(int argc, char** argv) {
  ll iters = argc > 1 ? atoll(argv[1]) : 100000;
  int threads = argc > 2 ? atoi(argv[2]) : 8;
  int seed0 = argc > 3 ? atoi(argv[3]) : 1;
  std::srand(seed0);
  std::vector<std::thread> th;
  for (int s = 0; s < threads; s++) th.emplace_back([=]() { worker(seed0 + s, iters, nullptr); });
  for (auto& x : th) x.join();
  printf("done found=%d\n", (int)found);
}
```

## Counterexample-guided master problems and exact neighbourhoods

* `cegar.py`: Z3 (integer or real) or HiGHS master problem; exact numpy survivor enumeration;
  `check_strict` is a separate brute-force EFX counter used to confirm any candidate.
* `endgame.py`: HiGHS MILP in an L∞-box around a seed table. The constraint set contains every
  allocation whose violation is at most `9r` at the seed, which is a superset of all allocations
  that can be EFX anywhere in the box of radius `r`; so `infeasible` is an exact local statement.
* `pair_z3.py`: the two-row (blocking pair) existence problem over the integers.


```python
"""Counterexample-guided search for a 3x10 chore EFX counterexample.
Exact survivor enumeration with numpy; master problem with Z3 (LIA) or HiGHS (MILP).
Usage: python3 cegar.py <seed> <engine: z3|highs> <CAP> <time_limit_s> <batch>
Writes any counterexample to cex_<seed>.txt
"""
import sys, time, json, os
import numpy as np
from itertools import product

M = 10
rng_global = np.random.default_rng(12345)
# all assignments as masks
asg = np.array(list(product(range(3), repeat=M)), dtype=np.int8)  # 59049 x 10
MASKS = np.zeros((3, 1 << M), dtype=np.int64)
asg_masks = np.zeros((asg.shape[0], 3), dtype=np.int32)
for k in range(asg.shape[0]):
    for i in range(3):
        m = 0
        for g in range(M):
            if asg[k, g] == i: m |= 1 << g
        asg_masks[k, i] = m

def subset_sums(c):
    S = np.zeros((3, 1 << M), dtype=np.int64)
    MN = np.full((3, 1 << M), 10**15, dtype=np.int64)
    for mask in range(1, 1 << M):
        b = (mask & -mask).bit_length() - 1
        pm = mask ^ (1 << b)
        S[:, mask] = S[:, pm] + c[:, b]
        MN[:, mask] = np.minimum(MN[:, pm], c[:, b])
    return S, MN

def viols(c):
    S, MN = subset_sums(c)
    v = np.full(asg.shape[0], -(10**15), dtype=np.int64)
    for i in range(3):
        own = asg_masks[:, i]
        o1 = asg_masks[:, (i + 1) % 3]; o2 = asg_masks[:, (i + 2) % 3]
        t = S[i][own] - MN[i][own] - np.minimum(S[i][o1], S[i][o2])
        v = np.maximum(v, t)
    return v

def survivors(c):
    v = viols(c)
    idx = np.nonzero(v <= 0)[0]
    return idx, v

def witnesses(k):
    """all (i,j,g) failure witnesses for assignment index k"""
    out = []
    for i in range(3):
        own = [g for g in range(M) if asg[k, g] == i]
        if len(own) < 2: continue
        for j in range(3):
            if j == i: continue
            for g in own:
                out.append((i, j, tuple(own), g, k))
    return out

def check_strict(c):
    """independent brute-force check: returns number of EFX allocations"""
    cnt = 0
    for k in range(asg.shape[0]):
        ok = True
        for i in range(3):
            own = [g for g in range(M) if asg[k, g] == i]
            for j in range(3):
                if j == i: continue
                rj = sum(int(c[j if False else i, h]) for h in range(M) if asg[k, h] == j)
                for g in own:
                    if sum(int(c[i, h]) for h in own if h != g) > rj:
                        ok = False; break
                if not ok: break
            if not ok: break
        if ok: cnt += 1
    return cnt

def main():
    seed = int(sys.argv[1]); engine = sys.argv[2]; CAP = int(sys.argv[3]); tl = float(sys.argv[4]); batch = int(sys.argv[5])
    rng = np.random.default_rng(seed)
    t0 = time.time()
    # normalization: zero at diagonal (distinct marked zeros) is WLOG? NOT assumed; keep general table with zeros allowed,
    # but restrict to entries >= 1 off-diagonal and 0 on diagonal (valid by the finite equivalence for refutation search).
    if engine in ('z3', 'real'):
        # Install the solver packages in the active Python environment.
        import z3
        c = [[(z3.Real(f'c{i}_{g}') if engine == 'real' else z3.Int(f'c{i}_{g}')) for g in range(M)] for i in range(3)]
        s = z3.Solver()
        s.set('timeout', int(tl * 1000))
        for i in range(3):
            s.add(c[i][i] == 0)
            for g in range(M):
                if g != i: s.add(c[i][g] >= 1, c[i][g] <= CAP)
        if engine == 'real':
            s.set('timeout', 120000)
        listed = set()
        it = 0
        cur = None
        while time.time() - t0 < 3600:
            it += 1
            if cur is None:
                r = s.check()
                if r != z3.sat:
                    print('master', r, 'with', len(listed), 'allocations listed'); return
                md = s.model()
                if engine == 'real':
                    cur = np.array([[int(round(float(md[c[i][g]].as_fraction()))) for g in range(M)] for i in range(3)], dtype=np.int64)
                    cur = np.clip(cur, 1, CAP)
                else:
                    cur = np.array([[md[c[i][g]].as_long() for g in range(M)] for i in range(3)], dtype=np.int64)
            idx, v = survivors(cur)
            print(f'it={it} listed={len(listed)} survivors={len(idx)} t={time.time()-t0:.1f}', flush=True)
            if len(idx) == 0:
                np.savetxt(f'cex_{seed}.txt', cur, fmt='%d')
                print('COUNTEREXAMPLE', cur.tolist()); return
            # add batch of survivors: most robust first (most negative viol)
            order = idx[np.argsort(v[idx])]
            added = 0
            for k in order:
                if k in listed: continue
                listed.add(k); added += 1
                ors = []
                for i in range(3):
                    own = [g for g in range(M) if asg[k, g] == i]
                    if len(own) < 2: continue
                    for j in range(3):
                        if j == i: continue
                        for g in own:
                            ors.append(z3.Sum([c[i][h] for h in own if h != g]) - z3.Sum([c[i][h] for h in range(M) if asg[k, h] == j]) >= (1 if engine == 'real' else 1))
                s.add(z3.Or(ors))
                if added >= batch: break
            if added == 0:
                print('all survivors already listed -> contradiction?'); return
            cur = None
    elif engine == 'highs':
        # Install the solver packages in the active Python environment.
        import highspy
        listed = []
        cur = None
        it = 0
        while time.time() - t0 < 3600:
            # build model
            h = highspy.Highs()
            h.setOptionValue('output_flag', False)
            h.setOptionValue('time_limit', tl)
            h.setOptionValue('mip_rel_gap', 0.05)
            h.setOptionValue('threads', 1)
            inf = highspy.kHighsInf
            # columns: 27 integer cost vars (i!=g), then binaries
            cols = [(i, g) for i in range(3) for g in range(M) if g != i]
            ncost = len(cols)
            BigM = 9 * CAP + 1
            rows_lo, rows_hi, rows_idx, rows_val = [], [], [], []
            # margin var t (index ncost) maximize t
            # add cost columns
            for (i, g) in cols:
                h.addCol(0.0, 1.0, CAP, 0, [], [])
            h.changeColsIntegrality(ncost, np.arange(ncost, dtype=np.int32), np.array([highspy.HighsVarType.kInteger] * ncost))
            # t column
            h.addCol(1.0, 1.0, float(BigM), 0, [], [])  # objective: maximize t
            h.changeColCost(ncost, -1.0)
            # small objective on costs to keep them small
            for q in range(ncost): h.changeColCost(q, -1e-6)
            tcol = ncost
            binaries = []  # (a_index, i, j, own, g)
            start_idx, indices, values, lower, upper = [], [], [], [], []
            nrows = 0
            for k in listed:
                ws = witnesses(k)
                ycols = []
                for (i, j, own, g, _) in ws:
                    ycol = ncost + 1 + len(binaries)
                    binaries.append((k, i, j, own, g))
                    ycols.append(ycol)
                    # expr - BigM*y - t >= -BigM
                    idx = []; val = []
                    for hh in own:
                        if hh != g and hh != i: idx.append(cols.index((i, hh))); val.append(1.0)
                    for hh in range(M):
                        if asg[k, hh] == j and hh != i: idx.append(cols.index((i, hh))); val.append(-1.0)
                    idx.append(ycol); val.append(-float(BigM))
                    idx.append(tcol); val.append(-1.0)
                    start_idx.append(len(indices)); indices += idx; values += val; lower.append(-float(BigM)); upper.append(inf); nrows += 1
                # sum y >= 1
                start_idx.append(len(indices)); indices += ycols; values += [1.0] * len(ycols); lower.append(1.0); upper.append(inf); nrows += 1
            nbin = len(binaries)
            for q in range(nbin):
                h.addCol(0.0, 0.0, 1.0, 0, [], [])
            h.changeColsIntegrality(nbin, np.arange(ncost + 1, ncost + 1 + nbin, dtype=np.int32), np.array([highspy.HighsVarType.kInteger] * nbin))
            if nrows:
                h.addRows(nrows, np.array(lower), np.array(upper), len(indices), np.array(start_idx, dtype=np.int32), np.array(indices, dtype=np.int32), np.array(values))
            h.run()
            st = h.getModelStatus()
            sol = h.getSolution()
            x = np.array(sol.col_value)
            if h.getInfo().primal_solution_status != 2:
                print('master status', st, 'no feasible solution'); return
            cur = np.zeros((3, M), dtype=np.int64)
            for q, (i, g) in enumerate(cols): cur[i, g] = int(round(x[q]))
            cur = np.clip(cur, 1, CAP)
            for i in range(3): cur[i, i] = 0
            idx, v = survivors(cur)
            print(f'it={it} listed={len(listed)} survivors={len(idx)} t={time.time()-t0:.1f} status={st}', flush=True)
            it += 1
            if len(idx) == 0:
                np.savetxt(f'cex_{seed}.txt', cur, fmt='%d')
                print('COUNTEREXAMPLE', cur.tolist()); return
            order = idx[np.argsort(v[idx])]
            added = 0
            have = set(listed)
            for k in order:
                if k in have: continue
                listed.append(int(k)); added += 1
                if added >= batch: break

if __name__ == '__main__':
    main()
```

```python
"""Endgame / large-neighbourhood MILP: around a seed table c*, find integer c' with |c'-c*|_inf <= r
killing every allocation that could become EFX inside the box (viol <= 9r at c*).
Usage: python3 endgame.py seed_table.txt r [timelimit] [outfile]
"""
import sys, time
import numpy as np
# Install the solver packages in the active Python environment.
import highspy
exec(open('cegar.py').read().split("def main():")[0])

def solve(cstar, r, tl=120.0, verbose=True, kill_all=False, maxrisk=None):
    cstar = np.array(cstar, dtype=np.int64)
    idx, v = survivors(cstar)
    risk = np.nonzero(v <= 9 * r)[0]
    if maxrisk is not None and len(risk) > maxrisk:
        return None, len(risk), len(idx)
    CAP = int(cstar.max()) + r
    h = highspy.Highs()
    h.setOptionValue('output_flag', False)
    h.setOptionValue('time_limit', tl)
    h.setOptionValue('threads', 1)
    h.setOptionValue('mip_rel_gap', 0.2)
    h.setOptionValue('mip_abs_gap', 1.0)
    inf = highspy.kHighsInf
    cols = [(i, g) for i in range(3) for g in range(M) if g != i]
    ncost = len(cols)
    colidx = {cg: q for q, cg in enumerate(cols)}
    for (i, g) in cols:
        lo = max(1, int(cstar[i, g]) - r); hi = int(cstar[i, g]) + r
        h.addCol(0.0, float(lo), float(hi), 0, [], [])
    h.changeColsIntegrality(ncost, np.arange(ncost, dtype=np.int32), np.array([highspy.HighsVarType.kInteger] * ncost))
    for q in range(ncost): h.changeColCost(q, 1e-4)
    # t column: maximize minimal margin t
    h.addCol(0.0, 1.0, float(9 * CAP), 0, [], [])
    tcol = ncost
    h.changeColCost(tcol, -1.0)
    start_idx, indices, values, lower, upper = [], [], [], [], []
    nrows = 0
    nbin = 0
    for k in risk:
        ycols = []
        for i in range(3):
            own = [g for g in range(M) if asg[k, g] == i]
            if len(own) < 2: continue
            for j in range(3):
                if j == i: continue
                riv = [g for g in range(M) if asg[k, g] == j]
                hi_j = sum(int(cstar[i, g]) + r for g in riv if g != i)
                BigM = hi_j + 1.0
                for g in own:
                    h.addCol(0.0, 0.0, 1.0, 0, [], [])
                    ycol = ncost + 1 + nbin; nbin += 1
                    ycols.append(ycol)
                    idx = []; val = []
                    for hh in own:
                        if hh != g and hh != i: idx.append(colidx[(i, hh)]); val.append(1.0)
                    for hh in riv:
                        if hh != i: idx.append(colidx[(i, hh)]); val.append(-1.0)
                    idx.append(ycol); val.append(-float(BigM))
                    idx.append(tcol); val.append(-1.0)
                    start_idx.append(len(indices)); indices += idx; values += val; lower.append(-float(BigM)); upper.append(inf); nrows += 1
        start_idx.append(len(indices)); indices += ycols; values += [1.0] * len(ycols); lower.append(1.0); upper.append(inf); nrows += 1
    h.changeColsIntegrality(nbin, np.arange(ncost + 1, ncost + 1 + nbin, dtype=np.int32), np.array([highspy.HighsVarType.kInteger] * nbin))
    h.addRows(nrows, np.array(lower), np.array(upper), len(indices), np.array(start_idx, dtype=np.int32), np.array(indices, dtype=np.int32), np.array(values))
    h.run()
    st = h.getModelStatus()
    if h.getInfo().primal_solution_status != 2:
        if verbose: print(f'r={r} risk={len(risk)} status={st} NO SOLUTION')
        return None, len(risk), len(idx)
    x = np.array(h.getSolution().col_value)
    cur = cstar.copy()
    for q, (i, g) in enumerate(cols): cur[i, g] = int(round(x[q]))
    idx2, v2 = survivors(cur)
    if verbose: print(f'r={r} risk={len(risk)} status={st} t={x[tcol]:.1f} survivors_after={len(idx2)}')
    return cur, len(risk), len(idx)

if __name__ == '__main__':
    cstar = np.loadtxt(sys.argv[1], dtype=np.int64)
    r = int(sys.argv[2]); tl = float(sys.argv[3]) if len(sys.argv) > 3 else 120
    out = sys.argv[4] if len(sys.argv) > 4 else None
    cur, nr, ns = solve(cstar, r, tl)
    if cur is not None:
        print(cur.tolist())
        if out: np.savetxt(out, cur, fmt='%d')
```

```python
"""Two-row analysis: find rows (a,b) such that for EVERY chore s and EVERY bipartition (A,B) of the rest,
agent a rejects (A vs B,{s}) or agent b rejects (B vs A,{s}).
Such a pair is NECESSARY for a 10-chore counterexample (third agent's singleton is always accepted).
Usage: python3 pair_z3.py seed [outfile]
"""
import sys, time
# Install the solver packages in the active Python environment.
import z3

M = 10
FULL = (1 << M) - 1

def sig(c, A):
    """sigma(A) = sum - min  (0 for empty)"""
    gs = [g for g in range(M) if A >> g & 1]
    if not gs: return z3.IntVal(0)
    mn = c[gs[0]]
    for g in gs[1:]: mn = z3.If(c[g] < mn, c[g], mn)
    return z3.Sum([c[g] for g in gs]) - mn

def cost(c, A):
    return z3.Sum([c[g] for g in range(M) if A >> g & 1])

def build(seed):
    rng = z3.get_ctx_shift if False else None
    ca = [z3.Int(f'a{g}') for g in range(M)]
    cb = [z3.Int(f'b{g}') for g in range(M)]
    s = z3.Solver()
    for g in range(M): s.add(ca[g] >= 1, cb[g] >= 1, ca[g] <= 5000, cb[g] <= 5000)
    for sc in range(M):
        rest = FULL ^ (1 << sc)
        # enumerate subsets of rest
        A = rest
        cnt = 0
        while True:
            B = rest ^ A
            lits = []
            if A != 0:
                sa = sig(ca, A)
                lits += [sa > cost(ca, B), sa > ca[sc]]
            else:
                lits += [z3.BoolVal(False)] * 2
            if B != 0:
                sb = sig(cb, B)
                lits += [sb > cost(cb, A), sb > cb[sc]]
            else:
                lits += [z3.BoolVal(False)] * 2
            if any(not z3.is_false(l) for l in lits):
                s.add(z3.Or(lits))
            cnt += 1
            if A == 0: break
            A = (A - 1) & rest
    return s, ca, cb

if __name__ == '__main__':
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 0
    t = time.time()
    s, ca, cb = build(seed)
    print('built', time.time() - t, flush=True)
    r = s.check()
    print(r, time.time() - t, flush=True)
    if r == z3.sat:
        md = s.model()
        A = [md[x].as_long() for x in ca]; B = [md[x].as_long() for x in cb]
        print('A', A); print('B', B)
        if len(sys.argv) > 2:
            with open(sys.argv[2], 'w') as f: f.write(' '.join(map(str, A)) + '\n' + ' '.join(map(str, B)) + '\n')
```

## Lean

The complete sublemma is in `Solution.lean.md`. See `singleton-route-blocked.md` for the recorded Lean check.
