// Third checker for inequality (16) in Section 8.4 of the article.
// Written by another AI agent from the text of the article and the data file,
// without reading the two original checkers. It enumerates the 208012
// corridors of length 11, with no reduction by symmetry, for the ten rows.
// Counts compare each word directly with the bounds.
// Logarithms: MPFR with directed rounding, converted to integers in units 2^-K.
// Input (stdin): h, number of rows and, for each row, tau beta q rho,
// b_1..b_{h-1}, p_eta (2^{h-2}), number of classes, f0. Units of 1e-9.
// Build:  g++ -O2 -std=c++17 check_windows.cpp -o check_windows -lmpfr -lgmp
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <map>
#include <array>
#include <algorithm>
#include <mpfr.h>
typedef __int128 I;
typedef uint64_t u64;
typedef int64_t i64;
static const int h = 11, K = 46;
static const i64 U9 = 1000000000;
#define REQ(c) do{ if(!(c)){ fprintf(stderr,"FAILED %s line %d\n",#c,__LINE__); exit(1);} }while(0)

static i64 lg(u64 n, u64 d, bool up) { // bound for 2^K log2(n/d), working precision 200
  mpfr_t a, b; mpfr_init2(a, 200); mpfr_init2(b, 200);
  mpfr_rnd_t r = up ? MPFR_RNDU : MPFR_RNDD, s = up ? MPFR_RNDD : MPFR_RNDU;
  mpfr_set_ui(a, n, MPFR_RNDN); mpfr_log2(a, a, r);
  mpfr_set_ui(b, d, MPFR_RNDN); mpfr_log2(b, b, s);
  mpfr_sub(a, a, b, r); mpfr_mul_2ui(a, a, K, r);
  i64 v = mpfr_get_sj(a, r);
  mpfr_clear(a); mpfr_clear(b); return v;
}
static i64 lo[600], hi[600];
static const u64 GUARD = [] { u64 g = 0; for (int t = 0; t < h; t++) g |= 1ull << (5 * t + 4); return g; }();
static u64 pack(const int *H) { u64 x = 0; for (int t = 1; t <= h; t++) x |= (u64)H[t] << (5 * (t - 1)); return x; }
static inline bool le(u64 a, u64 b) { return (((b | GUARD) - a) & GUARD) == GUARD; } // a<=b at every time
static int bitat(int w, int n, int i) { return w >> (n - i) & 1; } // letter i=1..n
static void heights(int w, int n, int *H) { H[0] = 0; for (int i = 1; i <= n; i++) H[i] = H[i - 1] + bitat(w, n, i); }
static int fromH(const int *H, int n) { int w = 0; for (int i = 1; i <= n; i++) { int s = H[i] - H[i - 1]; REQ(s == 0 || s == 1); w = 2 * w + s; } return w; }

struct Row { i64 tau, beta, q, rho, b[h]; std::vector<i64> p, f0; std::vector<std::array<i64,2>> ell; };

int main() {
  int hh, nr; REQ(scanf("%d %d", &hh, &nr) == 2 && hh == h);
  std::vector<Row> R(nr);
  long long x;
  auto rd = [&] { REQ(scanf("%lld", &x) == 1); return (i64)x; };
  size_t ncl = 0;
  for (auto &r : R) {
    r.tau = rd(); r.beta = rd(); r.q = rd(); r.rho = rd();
    REQ(0 <= r.rho && r.rho <= U9 && r.tau >= r.rho && r.beta >= 0 && r.q >= 0);
    i64 s = 0; for (int i = 1; i < h; i++) { r.b[i] = rd(); REQ(r.b[i] >= 0); s += r.b[i]; } REQ(s == U9);
    r.p.resize(1 << (h - 2)); for (auto &v : r.p) { v = rd(); REQ(0 < v && v < U9); }
    ncl = rd(); r.f0.resize(ncl); for (auto &v : r.f0) v = rd();
    for (i64 v : r.p) r.ell.push_back({lg(U9, U9 - v, true), lg(U9, v, true)}); // [0] equal letter, [1] different
  }
  for (int n = 1; n < 600; n++) { lo[n] = lg(n, 1, false); hi[n] = lg(n, 1, true); }
  lo[0] = hi[0] = 0;
  // c_j rounded up
  i64 chi[h + 1];
  for (int j = 1; j <= h; j++) chi[j] = (j + 1) * hi[j + 1] + (j - 1) * hi[j - 1] - 2 * j * lo[j];

  // classes of ten letters for f0
  const int g = h - 1;
  std::map<std::pair<int,int>, int> cls;
  int nten = 0;
  {
    std::vector<std::array<int, 12>> H(1 << g);
    for (int w = 0; w < (1 << g); w++) heights(w, g, H[w].data());
    int mask = (1 << g) - 1;
    for (int a = 0; a < (1 << g); a++) for (int b = 0; b < (1 << g); b++) {
      if (H[a][g] != H[b][g]) continue;
      bool ok = true; for (int t = 1; t <= g; t++) ok &= H[a][t] <= H[b][t];
      if (!ok) continue;
      nten++;
      cls[std::min(std::make_pair(a, b), std::make_pair(b ^ mask, a ^ mask))] = 0;
    }
    int c = 0; for (auto &kv : cls) kv.second = c++;
  }
  printf("corridors of 10 letters %d, classes up to complement %zu\n", nten, cls.size());
  REQ(cls.size() == ncl);
  auto f0ix = [&](int a, int b) { int mask = (1 << g) - 1;
    auto it = cls.find(std::min(std::make_pair(a, b), std::make_pair(b ^ mask, a ^ mask))); REQ(it != cls.end()); return it->second; };

  std::vector<u64> PH(1 << h); std::vector<std::array<int, 12>> H(1 << h);
  std::vector<std::vector<int>> byA(h + 1);
  for (int w = 0; w < (1 << h); w++) { heights(w, h, H[w].data()); PH[w] = pack(H[w].data()); byA[H[w][h]].push_back(w); }
  std::vector<std::pair<int,int>> C; std::vector<int> id(1 << (2 * h), -1);
  for (int A = 0; A <= h; A++) for (int a : byA[A]) for (int b : byA[A]) if (le(PH[a], PH[b])) { id[a << h | b] = C.size(); C.push_back({a, b}); }
  printf("corridors of 11 letters %zu\n", C.size());
  std::vector<int> size(C.size());
  std::vector<I> E(C.size() * nr);
  u64 words = 0; int maxd = 0;
  for (size_t ci = 0; ci < C.size(); ci++) {
    int L = C[ci].first, Up = C[ci].second, A = H[L][h];
    const int *l = H[L].data(), *u = H[Up].data();
    std::vector<int> W; for (int w : byA[A]) if (le(PH[L], PH[w]) && le(PH[w], PH[Up])) W.push_back(w);
    int n = W.size(); size[ci] = n; words += n;
    auto in = [&](int w) { return H[w][h] == A && le(PH[L], PH[w]) && le(PH[w], PH[Up]); };
    // g_i, in units of 1/2
    int nu[4][h + 1]; nu[0][h] = nu[1][h] = nu[2][h] = nu[3][h] = 0;
    for (int t = 1; t < h; t++) {
      nu[0][t] = std::min(A, u[t - 1] + 1);          // ceiling, axis X
      nu[1][t] = std::min(t, u[t + 1]);              // ceiling, axis Y
      nu[2][t] = t - std::min(h - A, t - 1 - l[t - 1] + 1); // floor: the same on the complement
      nu[3][t] = t - std::min(t, t + 1 - l[t + 1]);
    }
    i64 g2[h];
    for (int i = 1; i < h; i++) g2[i] = 0;
    for (int s = 0; s < 4; s++) {
      int M[12]; for (int t = 0; t <= h; t++) M[t] = s < 2 ? u[t] : l[t];
      int prev = n;
      for (int i = 1; i < h; i++) {
        M[i] = nu[s][i];
        REQ(s < 2 ? (M[i] >= u[i] && M[i] <= A) : (M[i] <= l[i] && M[i] >= 0));
        u64 pm = pack(M); int cnt = 0;
        if (s < 2) { for (int w : byA[A]) cnt += le(PH[L], PH[w]) && le(PH[w], pm); }
        else { for (int w : byA[A]) cnt += le(pm, PH[w]) && le(PH[w], PH[Up]); }
        REQ(cnt >= prev);
        if (cnt != prev) g2[i] += lo[cnt] - hi[prev];
        prev = cnt;
      }
    }
    // pi and sigma (multiplied by n), entropies, prediction
    I pin = 0, sigman = 0;
    for (int a = 0; a < 2; a++) {
      I sl = 0; u64 T = 0; int na = 0;
      for (int w : W) {
        bool allother = w == (a ? 0 : (1 << h) - 1);
        if (allother) pin += chi[h];
        if (bitat(w, h, 1) != a) continue;
        // slide the first letter to the right across opposite letters
        for (int j = 1; j < h && bitat(w, h, 1 + j) != a; j++) {
          int v = w ^ (1 << (h - 1)) ^ (1 << (h - 1 - j));
          if (!in(v)) break;
          pin += chi[j];
        }
        // size of the fiber when the third copy of a is deleted
        int pos[h + 1], k = 0; for (int i = 1; i <= h; i++) if (bitat(w, h, i) == a) pos[++k] = i;
        if (k < 4) continue;
        int d = 0;
        for (int z = pos[2] + 1; z < pos[4]; z++) { int v = w ^ (1 << (h - pos[3])); v ^= 1 << (h - z); if (z == pos[3]) v = w; d += in(v); }
        REQ(d >= 1); maxd = std::max(maxd, d); REQ(27720 % d == 0);
        sl += lo[d]; T += 27720 / d; na++;
      }
      if (na) { REQ(T % 27720 == 0); sigman += sl + (I)na * (lo[T / 27720] - hi[na]); }
    }
    int f1 = 0, e1 = 0; for (int w : W) { f1 += bitat(w, h, 1); e1 += bitat(w, h, h); }
    auto nH = [&](int c) { return (I)n * lo[n] - (I)c * hi[c] - (I)(n - c) * hi[n - c]; };
    I e2 = (f1 && f1 < n ? nH(f1) : 0) + (e1 && e1 < n ? nH(e1) : 0); // 2 n e(V)
    // corridors of ten letters
    int lx[2] = {-1, -1}, rx[2] = {-1, -1};
    for (int c = 0; c < 2; c++) {
      if (c ? f1 : n - f1) { int a[12], b[12];
        for (int t = 1; t <= h; t++) { a[t - 1] = std::max(l[t], c) - c; b[t - 1] = std::min(u[t], c + t - 1) - c; }
        REQ(a[0] == 0 && b[0] == 0); lx[c] = f0ix(fromH(a, g), fromH(b, g)); }
      if (c ? e1 : n - e1) { int a[12], b[12], z = A - c;
        for (int t = 0; t < h; t++) { a[t] = std::max(l[t], z - (h - 1 - t)); b[t] = std::min(u[t], z); }
        REQ(a[0] == 0 && b[0] == 0 && a[g] == z && b[g] == z); rx[c] = f0ix(fromH(a, g), fromH(b, g)); }
    }
    for (int k = 0; k < nr; k++) {
      const Row &r = R[k];
      I s = 2 * ((I)r.q * U9 << K) * n;                                   // 2 n q
      I gs = 0; for (int i = 1; i < h; i++) gs += (I)r.b[i] * g2[i];
      s += gs * (U9 - r.rho) * n;
      s += 2 * (I)r.rho * U9 * (sigman - pin);
      s += (I)r.beta * U9 * e2;
      I f = 0;
      if (lx[0] >= 0) f += (I)(n - f1) * r.f0[lx[0]];
      if (lx[1] >= 0) f += (I)f1 * r.f0[lx[1]];
      if (rx[0] >= 0) f -= (I)(n - e1) * r.f0[rx[0]];
      if (rx[1] >= 0) f -= (I)e1 * r.f0[rx[1]];
      s += 2 * ((f * U9) << K);
      I pr = 0; for (int w : W) { int d = (w ^ (w >> 1)) & ((1 << (h - 1)) - 1); pr += r.ell[d >> 1][d & 1]; }
      s -= 2 * (I)(r.tau - r.rho) * U9 * pr;
      E[ci * nr + k] = s;
    }
  }
  printf("words %llu, largest fiber %d\n", (unsigned long long)words, maxd);
  // symmetrization with the reversed corridor
  int full = (1 << h) - 1; long fails = 0; size_t classes = 0;
  auto rev = [&](int w) { int v = 0; for (int i = 0; i < h; i++) v = 2 * v + (w >> i & 1); return v; };
  std::vector<double> mn(nr, 1e9); std::vector<long> bad(nr, 0);
  for (size_t ci = 0; ci < C.size(); ci++) {
    int L = C[ci].first, Up = C[ci].second;
    // reversing words changes the order: height A-H(h-t); the floor becomes the reversed ceiling
    int c2 = id[rev(Up) << h | rev(L)]; REQ(c2 >= 0 && size[c2] == size[ci]);
    int c3 = id[(Up ^ full) << h | (L ^ full)]; REQ(c3 >= 0);
    int c4 = id[rev(L ^ full) << h | rev(Up ^ full)]; REQ(c4 >= 0);
    classes += (int)ci <= c2 && (int)ci <= c3 && (int)ci <= c4;
    for (int k = 0; k < nr; k++) {
      I s = E[ci * nr + k] + E[(size_t)c2 * nr + k];
      if (s < 0) { bad[k]++; fails++; }
      double v = (double)s / 2 / size[ci] / 1e18 / (double)(1ull << K);
      mn[k] = std::min(mn[k], v);
    }
  }
  printf("classes up to reversal and complement %zu\n", classes);
  for (int k = 0; k < nr; k++) printf("row %d: minimum of E(V)+E(V*) = %.3e, violations %ld\n", k, mn[k], bad[k]);
  printf("%s\n", fails ? "FAIL" : "ALL HOLD");
  return fails != 0;
}
