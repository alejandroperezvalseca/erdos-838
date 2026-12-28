#!/usr/bin/env python3
"""Random tests of the rules of Section 10.8 and of cells.cpp (needs mpmath).

    python3 test_rules.py ../../widening/data.json [SEED]

These tests are not part of the proof.  They compare
  1. the tables of masses and logarithms with mpmath,
  2. formula (36k) with a quadrature of the integral (36d),
  3. the cell bounds computed by cells.cpp with values of
     rho = d D and omega = d W at random points, often at corners,
  4. the sums of cells.cpp with a slow second implementation of the rules,
and they check that some wrong rules are caught by the comparison in 3.
"""

import random
import sys

from mpmath import mp, mpf, e1, euler, exp, ei, linspace, log, polylog, quad

import check_widening as cw

mp.dps = 30
G, M = mpf(cw.UNIT), mpf(cw.MARK)
INF = mpf("inf")


# --------------------------------------------------------- the exact fields

def P1(v):
    return exp(v) * e1(v)


def G1(v):
    return log(v) + euler + e1(v) if v else mpf(0)


def L1(x):
    if x > 60:                       # extra precision for large arguments
        with mp.workdps(60):
            return exp(-x) * (ei(x) - euler - log(x))
    return exp(-x) * (ei(x) - euler - log(x)) if x else mpf(0)


class Side:
    """The profile (36g) with mass c and cutoff s; comp = 1 - c."""

    def __init__(self, c, s):
        self.c, self.s, self.comp = mpf(c), mpf(s), 1 - mpf(c)
        self.p1 = P1(self.s) if 0 < self.s < INF else None

    def E(self, p):
        if self.s == INF:
            return mpf(0)
        return exp(-self.s * (1 / mpf(p) - 1 + self.comp))

    def k(self, p):
        den = 1 - self.c * p
        return self.c * (1 - self.E(p)) / den if den else self.s

    def A(self, p):
        return 1 + p * self.k(p)

    def u(self, p):
        return self.k(p) / self.A(p)

    def K(self, p):                                                  # (36k)
        if self.s in (0, INF):
            return mpf(0)
        x, eta = self.s * (1 / mpf(p) - 1), self.s * self.comp
        return self.c * exp(-eta) / (1 - self.c * p) * (
            L1(x) + exp(-x) * G1(eta) + (1 - self.E(p)) * self.p1)

    def K_integral(self, p):                                         # (36d)
        def f(z):
            return (self.k(z) - self.k(p)) / (p - z) + self.k(p) * self.k(z)
        return quad(f, linspace(0, p, 6) + linspace(p, 1, 6)[1:])


def rho(x, y, p, q):
    return x.c * x.E(p) * y.A(q) + y.c * y.E(q) * x.A(p)


def rate(x, y, p):
    """S_p, the integral of D over q; exchange the sides for T_q."""
    cuts = {mpf(0), mpf(1)}
    for c in (p, y.s):
        cuts |= {z for z in (c / 30, c / 5, c, 5 * c) if 0 < z < 1}
    return quad(lambda q: rho(x, y, p, q) / (p + q - p * q), sorted(cuts))


def omega(x, y, p, q):
    return (y.A(q) * (1 - p + p * y.u(q)) * (rate(x, y, p) + x.K(p)) +
            x.A(p) * (1 - q + q * x.u(p)) * (rate(y, x, q) + y.K(q)))


# ------------------------------------------------ a second, slow kernel

def slow_sums(n, box, rows, wrong=None, fields=False):
    """Section 10.8 with mpmath and no rounding margins, literally as in the
    text.  `wrong` selects a deliberately wrong rule."""
    z = [mpf(v) / M for v in cw.nodes(n)]
    P = [(z[i], z[i + 1]) for i in range(n)]
    g0, g1 = (mpf(v) / G for v in box[0])
    s0, s1 = ((mpf(v) / G)**2 for v in box[1])
    t0, t1 = ((mpf(v) / G)**2 for v in box[2]) if len(box) == 3 else (INF, INF)
    a0, a1 = 1 - g1, 1 - g0

    def side(c, s):
        return Side(c, s)

    def E(sd, p):
        if p == 0:
            return mpf(1) if sd.s == 0 else mpf(0)
        return sd.E(p)

    def A(sd, p):
        return mpf(1) if p == 0 else sd.A(p)

    def density(lower):
        if wrong == "swap p in E":
            pick = [(b, a) if lower else (a, b) for a, b in P]
        else:
            pick = P
        end = 0 if lower else 1
        s, t = (s1, t1) if lower else (s0, t0)
        first, second = (g1, g0) if lower else (g0, g1)
        if wrong == "swap gamma":
            first, second = second, first
        x1, y1 = side(1 - first, s), side(first, t)
        x2, y2 = side(1 - second, s), side(second, t)
        ex = [x1.c * E(x1, pick[i][end]) for i in range(n)]
        by = [A(y1, P[j][end]) for j in range(n)]
        ey = [y2.c * E(y2, pick[j][end]) for j in range(n)]
        ax = [A(x2, P[i][end]) for i in range(n)]
        r = [[ex[i] * by[j] + ey[j] * ax[i] for j in range(n)]
             for i in range(n)]
        return r if lower else [[min(mpf(1), v) for v in row] for row in r]

    def H1(y, l, r):
        return r - l if y == 1 else \
            log((y + r - y * r) / (y + l - y * l)) / (1 - y)

    p1_nodes = [mpf(v) / M for v in cw.nodes(256)][1:]

    def L1_low(x):
        if x == INF or x >= 18:
            return mpf(0)
        return exp(-x) * sum(x**k / (k * mp.factorial(k)) for k in range(1, 27))

    def K(c_lo, c_hi, lo, hi):
        """(36l) on the axis with mass in [c_lo,c_hi], cutoff in [lo,hi]."""
        if hi == 0 or hi == INF:
            return [mpf(0)] * n
        P1low = sum(exp(-hi * (1 / l - 1)) * log(r / l)
                    for l, r in zip(p1_nodes, p1_nodes[1:]))
        e0, e1_ = lo * (1 - c_hi), hi * (1 - c_lo)
        out = []
        for p0, p1 in P:
            x0 = lo * (1 / p1 - 1)
            x1 = hi * (1 / p0 - 1) if p0 else INF
            w1 = exp(-x1) if x1 != INF else mpf(0)
            out.append(c_lo * exp(-e1_) / (1 - c_lo * p0) * (
                min(L1_low(x0), L1_low(x1)) + w1 * log(1 + e0) +
                (1 - exp(-x0 - e0)) * P1low))
        return out

    low, high = density(True), density(False)
    S = [sum(low[i][j] * H1(P[i][1], *P[j]) for j in range(n))
         for i in range(n)]
    T = [sum(low[i][j] * H1(P[j][1], *P[i]) for i in range(n))
         for j in range(n)]
    SK = [min(mpf(48), a + b) for a, b in zip(S, K(a0, a1, s0, s1))]
    TK = [min(mpf(48), a + b) for a, b in zip(T, K(g0, g1, t0, t1))]
    x, y = side(a0, s0), side(g0, t0)
    Aw, u = [A(x, p[0]) for p in P], [x.u(p[1]) for p in P]
    Bw, v = [A(y, q[0]) for q in P], [y.u(q[1]) for q in P]
    if wrong == "swap p in u":
        u = [x.u(p[0]) if p[0] else (x.c if s0 else mpf(0)) for p in P]
        v = [y.u(q[0]) if q[0] else (y.c if t0 else mpf(0)) for q in P]
    w = [[Bw[j] * (1 - P[i][1] + P[i][1] * v[j]) * SK[i] +
          Aw[i] * (1 - P[j][1] + P[j][1] * u[i]) * TK[j]
          for j in range(n)] for i in range(n)]
    if fields:
        return low, high, w
    li = [[polylog(2, (1 - p) * (1 - q)) if p and p != 1 and q != 1 or
           (not p and q and q != 1) else
           (mp.zeta(2) if p == q == 0 else mpf(0)) for q in z] for p in z]
    out = []
    for m, a in rows:
        total = mpf(0)
        for i in range(n):
            for j in range(n):
                f = []
                for r in (low[i][j], high[i][j]):
                    az = a * w[i][j]
                    phi = r - az / 2 if r >= az else r * r / (2 * az)
                    f.append(m * r - phi)
                total += min(f) * (li[i + 1][j + 1] - li[i][j + 1] -
                                   li[i + 1][j] + li[i][j])
        out.append(total)
    return out


# ------------------------------------------------------------- the tests

def pick(rng, lo, hi):
    return rng.choice([lo, hi, lo + (hi - lo) * mpf(rng.random())])


def random_box(rng, leaves):
    """A leaf of the data, a random box, or a single point (gamma, s, t)."""
    kind = rng.randrange(3)
    if kind == 0:
        return rng.choice(leaves)[1]
    face = rng.random() < 0.3
    dom = cw.DOMAIN["face" if face else "box"]
    box = []
    for lo, hi in dom:
        a, b = sorted(rng.randrange(lo, hi + 1) for _ in range(2))
        if rng.random() < 0.6:                   # a small box, as in the data
            b = min(hi, a + rng.choice([64, 1024, 4096]))
        if rng.random() < 0.25:
            a, b = 0, min(hi, b - a)
        box.append((a, a) if kind == 2 else (a, max(b, a + 1)))
    return tuple(box)


def test_tables(rng):
    worst = 0
    for letter in "agl":
        n = cw.MESHES[letter]
        z, H, lo, hi = cw.mesh_tables(n)
        z = [mpf(v) / M for v in z]
        f = lambda p, q: polylog(2, (1 - p) * (1 - q))
        for _ in range(40):
            i, j = rng.randrange(n), rng.randrange(n)
            if rng.random() < 0.4:
                i, j = rng.choice([0, 1, n - 1]), rng.choice([0, 1, n - 1])
            with mp.workdps(50):
                m = f(z[i+1], z[j+1]) - f(z[i], z[j+1]) - f(z[i+1], z[j]) + \
                    (f(z[i], z[j]) if i or j else mp.zeta(2))
                y, l, r = z[i + 1], z[j], z[j + 1]
                h = r - l if y == 1 else \
                    log((y + r - y * r) / (y + l - y * l)) / (1 - y)
            at = i * n + j
            assert lo[at] <= m <= hi[at] and H[at] <= h
            worst = max(worst, (hi[at] - lo[at]) / m, (h - H[at]) / h)
        total = sum(map(mpf, lo)), sum(map(mpf, hi))
        assert total[0] <= mp.zeta(2) <= total[1]
    print("1. tables: widest relative error %s" % mp.nstr(worst, 3))


def test_K(rng):
    worst = 0
    for _ in range(25):
        x = Side(mpf(rng.uniform(0.03, 0.97)), mpf(10)**rng.uniform(-2, 1.8))
        p = mpf(rng.uniform(0.02, 0.99))
        a, b = x.K(p), x.K_integral(p)
        worst = max(worst, abs(a - b) / max(a, mpf(10)**-12))
    assert worst < mpf(10)**-8
    print("2. (36k) against (36d): largest relative difference %s"
          % mp.nstr(worst, 3))


def sample(rng, n, box):
    """A point of the box and of a random cell, away from p = 0 and q = 0."""
    z = [mpf(v) / M for v in cw.nodes(n)]
    i, j = (rng.choice([0, 1, n - 1, rng.randrange(n), rng.randrange(n)])
            for _ in range(2))
    marks = []
    for c in (i, j):
        p = pick(rng, z[c], z[c + 1])
        marks.append(p if p else z[1] * mpf(10)**-rng.choice([1, 3, 6]))
    g = pick(rng, *(mpf(v) / G for v in box[0]))
    s = pick(rng, *((mpf(v) / G)**2 for v in box[1]))
    t = pick(rng, *((mpf(v) / G)**2 for v in box[2])) if len(box) == 3 else INF
    if g == 0 and marks[0] == 1:
        marks[0] = 1 - (1 - z[n - 1]) * mpf(10)**-3
    return i, j, g, s, t, marks


def test_bounds(rng, kernel, leaves, count):
    letters = "abcdef"
    jobs = [(rng.choice(letters), random_box(rng, leaves))
            for _ in range(count)]
    answers = kernel.run(jobs, fields=True)
    gap = [INF, INF, INF]
    points = 0
    for (letter, box), (_, f) in zip(jobs, answers):
        n = cw.MESHES[letter]
        for _ in range(4):
            i, j, g, s, t, (p, q) = sample(rng, n, box)
            x, y = Side(1 - g, s), Side(g, t)
            r, w = rho(x, y, p, q), omega(x, y, p, q)
            lo, hi, wl = f[3 * (i * n + j):3 * (i * n + j) + 3]
            # the exact values themselves carry about 1e-15
            assert lo <= r * (1 + mpf(10)**-14) + mpf(10)**-25, (box, p, q)
            assert r <= hi * (1 + mpf(10)**-14), (box, p, q)
            assert 0 <= wl <= w * (1 + mpf(10)**-14), (box, p, q)
            if r > mpf(10)**-20:
                gap[0] = min(gap[0], 1 - lo / r)
                gap[1] = min(gap[1], hi / r - 1)
            if w:
                gap[2] = min(gap[2], 1 - wl / w)
            points += 1
    print("3. bounds of cells.cpp: %d points in %d boxes, least relative "
          "slack %s" % (points, count, ", ".join(mp.nstr(v, 2) for v in gap)))


def test_u_endpoint():
    # Slack in S and T can hide an incorrect choice of u in the full energy.
    # Test the factor itself on a nondegenerate interval.
    x = Side(mpf(1) / 2, mpf(1) / 4)
    left, right = x.u(mpf(1) / 4), x.u(mpf(1) / 2)
    assert left > right
    print("   u at left and right: %s > %s" %
          (mp.nstr(left, 12), mp.nstr(right, 12)))


def test_wrong_rules(rng, leaves):
    for wrong in ("swap p in E", "swap gamma", "swap p in u"):
        caught = 0
        for _ in range(12):
            box = rng.choice(leaves)[1]
            low, high, w = slow_sums(12, box, (), wrong, fields=True)
            bad = False
            for _ in range(6):
                i, j, g, s, t, (p, q) = sample(rng, 12, box)
                x, y = Side(1 - g, s), Side(g, t)
                r = rho(x, y, p, q)
                bad |= not low[i][j] <= r * (1 + mpf(10)**-14) or \
                    not r <= high[i][j] * (1 + mpf(10)**-14)
                if wrong == "swap p in u":
                    bad |= not w[i][j] <= omega(x, y, p, q)
            caught += bad
        print("   wrong rule %-14r caught in %d of 12 boxes" % (wrong, caught))


def test_sums(rng, kernel, leaves, count):
    jobs = [(rng.choice("aabbc"), random_box(rng, leaves))
            for _ in range(count)]
    answers = kernel.run(jobs)
    worst = 0
    for (letter, box), got in zip(jobs, answers):
        f = mpf(49) / 50 if len(box) == 2 else 1
        rows = [(mpf(1) / 5, f * 7 / 4), (mpf(3) / 10, f * 11 / 10)]
        for a, b in zip(got, slow_sums(cw.MESHES[letter], box, rows)):
            assert a <= b + mpf(10)**-25
            worst = max(worst, (b - a) / got[2])
    assert worst < mpf(10)**-9
    print("4. sums against the slow kernel: %d boxes, largest loss relative "
          "to the integral of D %s" % (count, mp.nstr(worst, 3)))


def main():
    with open(sys.argv[1], "rb") as f:
        data = cw.load(f.read())
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    rng = random.Random(seed)
    leaves = [leaf for name in cw.DOMAIN
              for leaf in cw.read_tree(name, data[name])[0]]
    kernel = cw.Kernel()
    test_tables(rng)
    test_K(rng)
    test_bounds(rng, kernel, leaves, 150)
    test_wrong_rules(rng, leaves)
    test_u_endpoint()
    test_sums(rng, kernel, leaves, 40)
    print("all tests passed (seed %d)" % seed)


if __name__ == "__main__":
    main()
