// Numerical kernel for check_widening.py: the sums over cells of marks
// (Section 10.8) for a list of closed parameter boxes.
//
// IEEE binary64, round to nearest, no contraction or reassociation. See the
// README for error counts, including the larger allowance for n*n sums.
// Multiplicative pads apply to nonnegative numbers only. For the last
// subtraction use an absolute allowance proportional to the unsigned sum.
// The protocol on stdin/stdout is binary and private to check_widening.py.

#include <cfloat>
#include <cfenv>
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <limits>
#include <unordered_map>
#include <vector>

static_assert(std::numeric_limits<double>::is_iec559 &&
              std::numeric_limits<double>::digits == 53 &&
              sizeof(double) == 8 && FLT_EVAL_METHOD == 0, "binary64 required");
#ifdef __FAST_MATH__
#error "do not compile with -ffast-math"
#endif

typedef std::int64_t i64;
typedef std::vector<double> vec;

static const double TINY = std::ldexp(1.0, -40);
static const double LO = 1.0 - TINY, HI = 1.0 + TINY;
static inline double dn(double x) { return x * LO; }
static inline double up(double x) { return x * HI; }

static const i64 PU = i64(1) << 26;  // unit of the marks
static const i64 GU = i64(1) << 16;  // unit of gamma, sqrt(s), sqrt(t)
static const double CAP = 48.0;      // cap of S+K and T+K' (step 4)

template <class T> static void get(T *x, size_t n) {
  if (std::fread(x, sizeof(T), n, stdin) != n) {
    std::fprintf(stderr, "cells: truncated input\n");
    std::exit(2);
  }
}
static i64 geti() { i64 x; get(&x, 1); return x; }

// ------------------------------------------------------------------------
// Enclosures of E = exp(-y) and F = 1 - exp(-y).
struct Exp { double Elo, Ehi, Flo, Fhi; };

// y >= 0 has relative error at most 8u (y = 0 is exact).
//
// With z = y/2^k <= 1/2 the positive series M = e^z - 1 = sum z^j/j! is cut
// after 16 terms; the relative error of the cut is below 2^-64.  Horner's rule
// has at most 50 operations, so e^-z = 1/(1+M) has relative error <= 53u and
// F = M/(1+M) has <= 104u.  For k > 0 (then k <= 8) squaring k times gives at
// most 256*54u, and the error of y adds at most 128*8u.  All this is below
// 2^-38.
static Exp expneg(double y) {
  static const double MLO = 1.0 - std::ldexp(1.0, -38);
  static const double MHI = 1.0 + std::ldexp(1.0, -38);
  if (y == 0.0) return {1.0, 1.0, 0.0, 0.0};
  if (!(y <= 128.0)) return {0.0, std::ldexp(1.0, -180), LO, 1.0};
  int k = 0;
  double z = y;
  while (z > 0.5) { z *= 0.5; ++k; }
  double h = 1.0;
  for (int j = 16; j >= 2; --j) h = 1.0 + z * h / j;
  double M = z * h, E = 1.0 / (1.0 + M);
  Exp r;
  if (k == 0) {
    double F = M / (1.0 + M);
    r.Flo = F * MLO;
    r.Fhi = std::min(1.0, F * MHI);
  }
  for (int j = 0; j < k; ++j) E *= E;
  r.Elo = E * MLO;
  r.Ehi = std::min(1.0, E * MHI);
  if (k > 0) {
    r.Flo = dn(1.0 - r.Ehi);
    r.Fhi = std::min(1.0, up(1.0 - r.Elo));
  }
  return r;
}

// Cutoffs and masses.  A cutoff s is given by the integer S = 2^16 sqrt(s),
// so S^2 <= 2^38 is exact.  A mass c (alpha or gamma) is an integer over 2^16.
static double cutoff(i64 S) { return std::ldexp(double(S * S), -32); }

// exp(-s (mu_p + comp)), mu_p = 1/p - 1, p = P/2^26, comp = C/2^16.
// At p = 0 this is 0 for s > 0 and 1 for s = 0.  Three rounded operations.
static Exp decay(i64 S, i64 P, i64 C) {
  if (S == 0) return {1.0, 1.0, 0.0, 0.0};
  if (P == 0) return {0.0, 0.0, 1.0, 1.0};
  double mu = double(PU - P) / double(P);
  return expneg(cutoff(S) * (mu + double(C) / double(GU)));
}

// Lower bound on ln(1+eta), eta >= 0 with relative error <= 2u.
static double log1p_lower(double eta, double ln2_lo) {
  double z, whole = 0.0;
  if (eta < 1.0) {
    z = eta / (2.0 + eta);
  } else {
    double t = dn(1.0 + eta);     // from here on t is an exact number <= 1+eta
    int k = 0;
    while (t >= 2.0) { t *= 0.5; ++k; }
    z = (t - 1.0) / (t + 1.0);    // 1 <= t < 2, so t - 1 is exact
    whole = k * ln2_lo;
  }
  double zz = z * z, pw = z, sum = 0.0;
  for (int j = 1; j <= 41; j += 2) { sum += pw / j; pw *= zz; }
  return dn(whole + 2.0 * sum);   // positive series, truncation is downwards
}

// Lower bound on L_1(x) = e^-x sum_{n>=1} x^n/(n n!), x = s mu_p:
// terms 1..26 for x < 18 and 0 beyond (step 4).
static double L1_lower(i64 S, i64 P) {
  if (S == 0 || P == PU) return 0.0;
  if (P == 0) return 0.0;                         // infinite endpoint
  double x = cutoff(S) * (double(PU - P) / double(P));
  // Compare before floating-point rounding. Both products fit in uint64.
  if (std::uint64_t(S * S) * (PU - P) >= (std::uint64_t(18) * P << 32))
    return 0.0;
  double pw = 1.0, sum = 0.0;
  for (int n = 1; n <= 26; ++n) { pw *= x / n; sum += pw / n; }
  return dn(dn(expneg(x).Elo * sum));
}

// ------------------------------------------------------------------------
struct Mesh {
  i64 n;
  std::vector<i64> z;  // n+1 nodes over 2^26
  vec H;               // H[i*n+j] <= H_1(z_{i+1}; z_j, z_{j+1})
  vec Ht;              // transpose of H
  vec Mlo, Mhi;        // bounds on the cell masses
};

struct P1Table {
  std::vector<i64> l;  // left ends of the intervals, all positive
  vec w;               // lower bounds on ln(r/l)
  std::unordered_map<i64, double> memo;
  double lower(i64 S) {
    auto it = memo.find(S);
    if (it != memo.end()) return it->second;
    double sum = 0.0;
    for (size_t i = 0; i < l.size(); ++i) sum += decay(S, l[i], 0).Elo * w[i];
    return memo[S] = dn(sum);
  }
};

// The one-dimensional factors on one mark axis.  For the p axis the mass is
// alpha and the cutoff s; for the q axis the mass is gamma and the cutoff t.
// [c0,c1] is the range of the mass, [S0,S1] that of the root of the cutoff,
// and S1 < 0 means that the cutoff is infinite.
struct Axis {
  vec Elo, Ehi;     // bounds on  mass * exp(...), at the mass c0, c1 resp.
  vec Alo, Ahi;     // bounds on A for the partner term, at the mass c1, c0
  vec Aw, Awu;      // lower bounds on A, A*u for the energy, both at c0
  vec K;            // lower bound (36l)
};

// A(p) = 1 + c p F/(1 - c p),  u(p) = c F/(1 - c p + c p F),  F = 1 - E.
// The denominator 1 - c p is exact.  At c = p = 1: A = 1+s, u = s/(1+s).
static double Afun(i64 C, i64 P, i64 S, bool lower) {
  if (P == 0) return 1.0;
  double cp = std::ldexp(double(C * P), -42);
  double den = std::ldexp(double(GU * PU - C * P), -42);
  double A;
  if (S < 0) {
    if (den == 0.0) { std::fprintf(stderr, "cells: pole\n"); std::exit(2); }
    A = 1.0 / den;
  } else if (den == 0.0) {
    A = 1.0 + cutoff(S);
  } else {
    Exp e = decay(S, P, GU - C);
    A = 1.0 + cp * (lower ? e.Flo : e.Fhi) / den;
  }
  return lower ? dn(A) : up(A);
}
static double ufun_lower(i64 C, i64 P, i64 S) {
  double c = double(C) / double(GU);
  if (S < 0) return c;
  if (C * P == GU * PU) return dn(cutoff(S) / (1.0 + cutoff(S)));
  double cp = std::ldexp(double(C * P), -42);
  double den = std::ldexp(double(GU * PU - C * P), -42);
  double F = decay(S, P, GU - C).Flo;   // the quotient increases with F
  return dn(c * F / (den + cp * F));
}

static Axis make_axis(const Mesh &m, i64 c0, i64 c1, i64 S0, i64 S1,
                      double ln2_lo, P1Table &p1) {
  const i64 n = m.n;
  const bool inf = S1 < 0;
  Axis a;
  for (vec *v : {&a.Elo, &a.Ehi, &a.Alo, &a.Ahi, &a.Aw, &a.Awu, &a.K})
    v->assign(n, 0.0);
  double front = 0.0, log_eta = 0.0, P1 = 0.0;
  if (!inf && S1 > 0) {
    // alpha_0 e^{-eta_1}, ln(1+eta_0), P_1^-(s_1)
    front = dn(double(c0) / double(GU) *
               expneg(cutoff(S1) * (double(GU - c0) / double(GU))).Elo);
    log_eta = log1p_lower(cutoff(S0) * (double(GU - c1) / double(GU)), ln2_lo);
    P1 = p1.lower(S1);
  }
  for (i64 i = 0; i < n; ++i) {
    const i64 p0 = m.z[i], p1n = m.z[i + 1];
    a.Alo[i] = Afun(c1, p0, inf ? -1 : S1, true);
    a.Ahi[i] = Afun(c0, p1n, inf ? -1 : S0, false);
    a.Aw[i] = Afun(c0, p0, inf ? -1 : S0, true);
    a.Awu[i] = dn(a.Aw[i] * ufun_lower(c0, p1n, inf ? -1 : S0));
    if (inf) continue;
    a.Elo[i] = dn(double(c0) / double(GU) * decay(S1, p0, GU - c0).Elo);
    a.Ehi[i] = up(double(c1) / double(GU) * decay(S0, p1n, GU - c1).Ehi);
    if (S1 == 0) continue;
    double inner = std::min(L1_lower(S0, p1n), L1_lower(S1, p0)) +
                   decay(S1, p0, 0).Elo * log_eta +
                   decay(S0, p1n, GU - c1).Flo * P1;
    a.K[i] = dn(front * inner /
                std::ldexp(double(GU * PU - c0 * p0), -42));
  }
  return a;
}

struct Row { double m_lo, a_lo; };

struct Result { double lower[2], density; };

static Result cell_sums(const Mesh &m, const Axis &x, const Axis &y,
                        const Row rows[2], vec *fields) {
  const i64 n = m.n;
  vec S(n, 0.0), T(n, 0.0), S1(n), S2(n), T1(n), T2(n);
  const double *By = y.Alo.data(), *Ey = y.Elo.data();
  double *Tp = T.data();
  for (i64 i = 0; i < n; ++i) {                   // S_i^-, T_j^-
    const double e = x.Elo[i], A = x.Alo[i];
    const double *H = &m.H[i * n], *Ht = &m.Ht[i * n];
    double sum = 0.0;
    for (i64 j = 0; j < n; ++j) {
      double r = e * By[j] + Ey[j] * A;
      sum += r * H[j];
      Tp[j] += r * Ht[j];
    }
    S[i] = sum;
  }
  for (i64 i = 0; i < n; ++i) {                   // capped sums
    const double w = std::ldexp(double(m.z[i + 1]), -26);
    const double w1 = std::ldexp(double(PU - m.z[i + 1]), -26);
    const double sk = std::min(CAP, dn(dn(S[i]) + x.K[i]));
    const double tk = std::min(CAP, dn(dn(T[i]) + y.K[i]));
    S1[i] = sk * w1; S2[i] = sk * w;
    T1[i] = tk * w1; T2[i] = tk * w;
  }
  double pos0 = 0, neg0 = 0, pos1 = 0, neg1 = 0, dens = 0;
  const double *Bh = y.Ahi.data(), *Eh = y.Ehi.data();
  const double *Bw = y.Aw.data(), *Bv = y.Awu.data();
  const double *t1 = T1.data(), *t2 = T2.data();
  const double m0 = rows[0].m_lo, m1 = rows[1].m_lo;
  const double a0 = rows[0].a_lo, a1 = rows[1].a_lo;
  for (i64 i = 0; i < n; ++i) {
    const double e = x.Elo[i], A = x.Alo[i], eh = x.Ehi[i], Ah = x.Ahi[i];
    const double Aw = x.Aw[i], Au = x.Awu[i], s1 = S1[i], s2 = S2[i];
    const double *Ml = &m.Mlo[i * n], *Mh = &m.Mhi[i * n];
    // Upper bound on Phi for exact doubles r, z (z is a lower bound on a*w).
    auto test = [](double r, double z, double mm) {
      double phi = r >= z ? r - 0.5 * z : r * r / (2.0 * z);
      return mm * r - phi * HI;
    };
    for (i64 j = 0; j < n; ++j) {
      double rl = (e * By[j] + Ey[j] * A) * LO;
      double rh = (eh * Bh[j] + Eh[j] * Ah) * HI;
      rh = rh < 1.0 ? rh : 1.0;
      double w = (Bw[j] * s1 + Bv[j] * s2 + Aw * t1[j] + Au * t2[j]) * LO;
      double f0 = test(rl, w * a0, m0), g0 = test(rh, w * a0, m0);
      double f1 = test(rl, w * a1, m1), g1 = test(rh, w * a1, m1);
      double c0 = f0 < g0 ? f0 : g0, c1 = f1 < g1 ? f1 : g1;
      pos0 += (c0 > 0.0 ? c0 : 0.0) * Ml[j];
      neg0 += (c0 < 0.0 ? -c0 : 0.0) * Mh[j];
      pos1 += (c1 > 0.0 ? c1 : 0.0) * Ml[j];
      neg1 += (c1 < 0.0 ? -c1 : 0.0) * Mh[j];
      dens += rh * Mh[j];
    }
    if (fields)
      for (i64 j = 0; j < n; ++j) {
        fields->push_back((e * By[j] + Ey[j] * A) * LO);
        fields->push_back(std::min(1.0, (eh * Bh[j] + Eh[j] * Ah) * HI));
        fields->push_back((Bw[j] * s1 + Bv[j] * s2 + Aw * t1[j] +
                           Au * t2[j]) * LO);
      }
  }
  Result r;
  // Up to 768^2 additions per accumulator. The pad also absorbs the
  // rounding of the signed cell scores, final difference and correction.
  constexpr double pad = 0x1p-30;
  r.lower[0] = (pos0 - neg0) - pad * (pos0 + neg0);
  r.lower[1] = (pos1 - neg1) - pad * (pos1 + neg1);
  r.density = dens * (1.0 + pad);
  return r;
}

int main() {
  if (std::fegetround() != FE_TONEAREST) return 2;
  const i64 magic = geti();
  if (magic != 20260838) { std::fprintf(stderr, "cells: bad input\n"); return 2; }
  const bool want_fields = geti() != 0;
  double ln2_lo;
  get(&ln2_lo, 1);
  P1Table p1;
  {
    i64 k = geti();
    p1.l.resize(k); get(p1.l.data(), k);
    p1.w.resize(k); get(p1.w.data(), k);
  }
  // rows[d][r]: domain d (0 = box, 1 = face); rationals, rounded down here.
  Row rows[2][2];
  for (auto &d : rows)
    for (Row &r : d) {
      i64 v[4]; get(v, 4);
      r.m_lo = dn(double(v[0]) / double(v[1]));
      r.a_lo = dn(double(v[2]) / double(v[3]));
    }
  for (i64 meshes = geti(); meshes > 0; --meshes) {
    Mesh m;
    m.n = geti();
    const size_t n = m.n, nn = n * n;
    m.z.resize(n + 1); get(m.z.data(), n + 1);
    for (vec *v : {&m.H, &m.Mlo, &m.Mhi}) { v->resize(nn); get(v->data(), nn); }
    m.Ht.resize(nn);
    for (size_t i = 0; i < n; ++i)
      for (size_t j = 0; j < n; ++j) m.Ht[i * n + j] = m.H[j * n + i];
    // All boxes of a mesh are read before the first answer is written, so the
    // two pipes cannot block each other.  A box is (gamma, sqrt s, sqrt t) in
    // units of 2^-16, two ends each; a negative last end means t = infinity.
    std::vector<i64> boxes(6 * geti());
    get(boxes.data(), boxes.size());
    for (size_t leaf = 0; leaf < boxes.size(); leaf += 6) {
      const i64 *v = &boxes[leaf];
      const bool face = v[5] < 0;
      Axis x = make_axis(m, GU - v[1], GU - v[0], v[2], v[3], ln2_lo, p1);
      Axis y = make_axis(m, v[0], v[1], v[4], v[5], ln2_lo, p1);
      vec f;
      Result r = cell_sums(m, x, y, rows[face], want_fields ? &f : nullptr);
      std::fwrite(&r, sizeof r, 1, stdout);
      if (want_fields) std::fwrite(f.data(), sizeof(double), f.size(), stdout);
    }
    std::fflush(stdout);
  }
  return std::fflush(stdout) || std::ferror(stdout) ? 2 : 0;
}
