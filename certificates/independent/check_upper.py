#!/usr/bin/env python3
"""Third checker for Section 7 of the article (Theorem 2).

Written by another AI agent from the text of the article and the data file,
without reading the two original checkers.
Usage:  python3 check_upper.py ../upper_bound.json

All arithmetic uses integers or fractions. Logarithms are bounded below and
above in fixed point by the atanh series with a bound for the remainder.

Reading of the data file, as in ../README.md:
  [n, entries];  entry = [block, i, rho]               interval [i/n,(i+1)/n)
  block = [r_num, r_den, S, chain, rules, rates]       r = r_num/r_den
  chain = [B, 1, ell, rows] or [B, 1, ell, rows, S*D, [S*v_a]]
          if the last two are missing: D = B+r, v = (0, B+r)
  state (a, z) -> index a*(B+1)+z;  rows in units of 1e-10
  rates = margin r, then margins S/S, (S-1)/S, ..., 1/S, in units of 1e-9
  rule  = [a,b,h,k]            uniform interleaving with steps k
        | [a,b,h,k,u,v,p]      rule (8)
        | [a,b,h,t,tree]       tree = [k,p,left,right], leaf = [u,cap]
        | [a,b,1,0,[]]         uniform interleaving with k = 1
  p in units of 1e-9;  rho in units of 1e-10
If this were not the reading intended by the author, the result would still be
a valid bound, since all the hypotheses of the theorem are checked here.
"""
import sys, json, time, itertools
from fractions import Fraction as Fr
from math import comb, lcm

if not __debug__:
    sys.exit("run with assertions enabled")

P = 140          # fixed-point bits
G = 24           # guard bits
ONE = 1 << P


def cdiv(a, b):
    return -((-a) // b)


def _ln_bounds(n, d):
    """bounds for ln(n/d)*2^(P+G) when 1 <= n/d < 2"""
    Q = P + G
    zlo = ((n - d) << Q) // (n + d)
    zhi = cdiv((n - d) << Q, n + d)
    s = [0, 0]
    # lower
    z2 = (zlo * zlo) >> Q
    t, j, a = zlo, 1, 0
    while t:
        a += t // j
        t = (t * z2) >> Q
        j += 2
    # upper: stop when the term is <= 4 ulp and add the tail
    z2 = cdiv(zhi * zhi, 1 << Q)
    t, j, b = zhi, 1, 0
    while t > 4:
        b += cdiv(t, j)
        t = cdiv(t * z2, 1 << Q)
        j += 2
    # tail <= t/(1-z^2) <= t*9/8 because z<=1/3 (strictly z<1/3, plus rounding)
    b += 2 * t + 2
    return 2 * a, 2 * b


LN2 = _ln_bounds(2, 1)   # z = 1/3; rounding leaves z2 < 1/9 + 2ulp
_memo = {}


def log2b(n, d=1):
    """integers (lo, hi) with lo <= 2^P log2(n/d) <= hi, for n/d >= 1"""
    assert n >= d > 0
    key = (n, d)
    r = _memo.get(key)
    if r is not None:
        return r
    e = n.bit_length() - d.bit_length()
    if n < (d << e):
        e -= 1
    dd = d << e
    assert dd <= n < 2 * dd
    if n == dd:
        r = (e << P, e << P)
    else:
        a, b = _ln_bounds(n, dd)
        r = ((e << P) + (a << P) // LN2[1], (e << P) + cdiv(b << P, LN2[0]))
    _memo[key] = r
    return r


def selftest():
    from decimal import Decimal, getcontext
    getcontext().prec = 70
    import random
    rnd = random.Random(1)
    for _ in range(3000):
        d = rnd.randrange(1, 10**rnd.randrange(1, 12))
        n = d + rnd.randrange(0, 10**rnd.randrange(1, 12))
        lo, hi = log2b(n, d)
        x = (Decimal(n) / Decimal(d)).ln() / Decimal(2).ln() * (Decimal(2) ** P)
        assert lo - 1 <= x <= hi + 1 and hi - lo < 1 << 20
    _memo.clear()


def plogp(num, den, side):
    """bound for -(num/den) log2(num/den) * 2^P; side 0 lower, 1 upper"""
    if num == 0 or num == den:
        return 0
    v = num * log2b(den, num)[side]
    return v // den if side == 0 else cdiv(v, den)


def h2_lo(p):
    N = 10**9
    assert 0 <= p <= N
    return plogp(p, N, 0) + plogp(N - p, N, 0)


def stationary(rows):
    """exact stationary law as integers (pi, sum)"""
    n = len(rows)
    N = 10**10
    A = [[Fr(rows[j][i]) - (N if i == j else 0) for j in range(n)] for i in range(n)]
    A[n - 1] = [Fr(1)] * n
    rhs = [Fr(0)] * (n - 1) + [Fr(1)]
    for c in range(n):
        piv = next(i for i in range(c, n) if A[i][c] != 0)
        A[c], A[piv] = A[piv], A[c]
        rhs[c], rhs[piv] = rhs[piv], rhs[c]
        inv = 1 / A[c][c]
        A[c] = [x * inv for x in A[c]]
        rhs[c] *= inv
        for i in range(n):
            if i != c and A[i][c] != 0:
                f = A[i][c]
                A[i] = [x - f * y for x, y in zip(A[i], A[c])]
                rhs[i] -= f * rhs[c]
    den = 1
    for x in rhs:
        den = lcm(den, x.denominator)
    pi = [int(x * den) for x in rhs]
    assert all(x >= 0 for x in pi) and sum(pi) == den
    for j in range(n):
        assert sum(pi[i] * rows[i][j] for i in range(n)) == pi[j] * N
    return pi, den


def symbol_entropy(rows, start_vectors, m, w, ell, side):
    """sum over start vectors of H(A_{ell+1}|A_1..A_ell) weighted by mass.
    start_vectors: lists of integers, not normalized. Returns the bound for
    sum_{words} -P(w a) log2(P(w a)/P(w)), in the units of the lists,
    multiplied by 2^P and with denominator 10^(10(ell+1))."""
    n = len(rows)
    total = 0

    def step(vec, a):
        out = [0] * n
        for i, x in enumerate(vec):
            if x:
                row = rows[i]
                for j in range(a * w, (a + 1) * w):
                    if row[j]:
                        out[j] += x * row[j]
        return out

    def rec(vec, depth):
        nonlocal total
        if depth == ell:
            tot = sum(vec) * 10**10
            chk = 0
            for a in range(m):
                q = sum(step(vec, a))
                chk += q
                if q and q != tot:
                    total += q * log2b_frac(tot, q)[side]
            assert chk == tot
            return
        for a in range(m):
            v = step(vec, a)
            if any(v):
                rec(v, depth + 1)

    for v in start_vectors:
        if any(v):
            rec(v, 0)
    return total


def log2b_frac(n, d):
    # shorten huge numbers with outward rounding
    b = max(d.bit_length() - 400, 0)
    if b:
        lo = log2b_nomemo(n >> b, (d >> b) + 1)
        hi = log2b_nomemo((n >> b) + 1, d >> b)
        return lo[0], hi[1]
    return log2b_nomemo(n, d)


def log2b_nomemo(n, d):
    if n <= d:
        # only possible because of the shortening; trivial lower bound 0
        return (0, 0) if n == d else (0, 0)
    r = log2b(n, d)
    _memo.pop((n, d), None)
    return r


class Rect:
    """lower bounds (fixed point, 2^P) for the vectors E(a,b,h)"""

    def __init__(self, S, rules):
        self.S = S
        self.rules = {}
        for r in rules:
            a, b, h = r[:3]
            assert 1 <= a <= b and 1 <= h <= min(a, S)
            assert (a, b, h) not in self.rules
            self.rules[(a, b, h)] = r[3:]
        self.memo = {}
        self.used = set()
        self.kinds = [0, 0, 0]

    def E(self, a, b, h):
        assert a >= 0 and b >= 0 and h >= 1
        if a > b:
            a, b = b, a
        h = min(h, a)
        if a == 0:
            return {}
        key = (a, b, h)
        if key in self.memo:
            return self.memo[key]
        r = self.rules[key]
        self.used.add(key)
        if len(r) == 1 or (len(r) == 2 and r[1] == []):
            if len(r) == 1:
                k = r[0]
            else:
                assert r[0] == 0 and h == 1   # only admissible k
                k = 1
            assert 1 <= k <= h
            x, y = a // k, b // k
            out = {k: log2b(comb(x + y, x))[0]}
            self.kinds[0] += 1
        elif len(r) == 4:
            k, u, v, p = r
            assert 1 <= k <= h and 0 <= u <= a - k and k <= v <= b
            assert 0 < p < 10**9
            out = {}
            self.addmul(out, self.E(u, v, k), p)
            self.addmul(out, self.E(a - u, b - v, k), p)
            self.addmul(out, self.E(u + k, v - k, k), 10**9 - p)
            self.addmul(out, self.E(a - u - k, b - v + k, k), 10**9 - p)
            out[k] = out.get(k, 0) + h2_lo(p)
            self.kinds[1] += 1
        else:
            t, tree = r
            assert len(r) == 2 and 0 < t < a + b and len(tree) == 4
            out, _, _ = self.tree(a, b, t, tree, h)
            self.kinds[2] += 1
        for k in out:
            assert 1 <= k <= h
        self.memo[key] = out
        return out

    @staticmethod
    def addmul(out, vec, p):
        for k, x in vec.items():
            out[k] = out.get(k, 0) + x * p // 10**9

    def tree(self, a, b, t, node, cap):
        """returns (vector, min u, max u)"""
        if len(node) == 2:
            u, c = node
            assert 0 <= u <= a and 0 <= t - u <= b and 1 <= c <= cap
            out = dict(self.E(u, t - u, c))
            for k, x in self.E(a - u, b - t + u, c).items():
                out[k] = out.get(k, 0) + x
            return out, u, u
        k, p, left, right = node
        assert 1 <= k <= cap and 0 < p < 10**9
        L, l0, l1 = self.tree(a, b, t, left, k)
        R, r0, r1 = self.tree(a, b, t, right, k)
        assert r0 - l1 >= k
        out = {}
        self.addmul(out, L, p)
        self.addmul(out, R, 10**9 - p)
        out[k] = out.get(k, 0) + h2_lo(p)
        return out, l0, r1


def check_block(block):
    rn, rd, S, chain, rules, rates = block
    r = Fr(rn, rd)
    assert r > 1 and S >= 1 and (r * S).denominator == 1
    assert len(chain) in (4, 6)
    B, one, ell, rows = chain[:4]
    assert one == 1 and B >= 1 and ell >= 1
    if len(chain) == 6:
        SD, Sv = chain[4], chain[5]
    else:
        SD = int(S * (B + r))
        Sv = [0, SD]
    m, w = len(Sv), B + 1
    assert m >= 2 and 0 <= Sv[0] and Sv[-1] <= SD
    assert all(Sv[i + 1] - Sv[i] >= S * (B + r) for i in range(m - 1))
    n = m * w
    assert len(rows) == n
    N = 10**10
    jmap = {}
    for i, row in enumerate(rows):
        assert len(row) == n and all(type(x) is int and x >= 0 for x in row)
        assert sum(row) == N
        for k, x in enumerate(row):
            if x:
                j = Sv[k // w] + S * (k % w - i % w)
                assert 0 <= j <= SD
                jmap[(i, k)] = j
    pi, den = stationary(rows)
    # lower bound for J: sum pi(u) H(p_u)
    J = 0
    for i, row in enumerate(rows):
        J += pi[i] * sum(plogp(x, N, 0) for x in row)
    J //= den
    units = den * N**(ell + 1)
    am = symbol_entropy(rows, [[pi[i] if i == j else 0 for i in range(n)]
                               for j in range(n)], m, w, ell, 0) // units
    ap = cdiv(symbol_entropy(rows, [pi], m, w, ell, 1), units)
    mu = {}
    for (i, k), j in jmap.items():
        mu[j] = mu.get(j, 0) + pi[i] * rows[i][k]
    assert sum(mu.values()) == den * N
    R = Rect(S, rules)
    vec = [0] * (S + 1)
    for j, q in mu.items():
        for k, x in R.E(j, SD - j, S).items():
            vec[k] += q * x
    vec = [x // (den * N) for x in vec]
    vec[S] += J - ap
    assert len(rates) == S + 1 and all(type(x) is int and x >= 0 for x in rates)
    slack = [am - cdiv(rates[0] << P, 10**9)]
    for k in range(S, 0, -1):
        slack.append(vec[k] - cdiv(rates[1 + S - k] << P, 10**9))
    assert min(slack) >= 0, ("rate not achieved", min(slack) / ONE)
    H = [(r, rates[0])] + [(Fr(k, S), rates[1 + S - k]) for k in range(S, 0, -1)]
    stat = dict(B=B, m=m, ell=ell, rules=len(rules), unused=len(rules) - len(R.used),
                kinds=R.kinds, slack=max(slack) / ONE, minslack=min(slack) / ONE)
    return r, Fr(SD, S), H, stat


def main():
    t0 = time.time()
    selftest()
    n, entries = json.load(open(sys.argv[1]))
    U, N10 = 10**9, 10**10
    ev = {Fr(0): 0, Fr(1): 0}
    direct = Fr(0)
    tot_rules = unused = 0
    kinds = [0, 0, 0]
    Bs, ms, ells = set(), set(), set()
    worst = 0
    for c, (block, i, rho) in enumerate(entries):
        assert type(i) is int and 0 <= i < n and type(rho) is int and rho > 0
        r, D, H, st = check_block(block)
        tot_rules += st['rules']; unused += st['unused']
        kinds = [x + y for x, y in zip(kinds, st['kinds'])]
        Bs.add(st['B']); ms.add(st['m']); ells.add(st['ell'])
        worst = max(worst, st['slack'])
        lo, hi = Fr(i, n), Fr(i + 1, n)
        direct += Fr(rho, N10) * D / r * (hi * hi - lo * lo) / 2
        prev = None
        for mj, hj in H:
            assert prev is None or mj < prev
            prev = mj
            if hj == 0:
                continue
            d = r / mj
            assert d >= 1
            g = Fr(rho * hj, N10 * U) * d
            ev[lo / d] = ev.get(lo / d, 0) + g
            ev[hi / d] = ev.get(hi / d, 0) - g
        if c % 50 == 49:
            print(f"  {c+1} entries, {time.time()-t0:.0f} s", flush=True)
    xs = sorted(ev)
    assert xs[0] == 0 and xs[-1] == 1
    # F at the nodes
    F, slope, G = Fr(0), Fr(0), []
    for q, x in enumerate(xs):
        if q:
            F += slope * (x - xs[q - 1])
        slope += ev[x]
        assert F <= x, ("F(x)>x", float(x))
        G.append(x - F)
    F1 = F
    # b'(x) and the integral of x b'(x)
    b = G[-1]
    integral = Fr(0)
    tight = 0
    for q in range(len(xs) - 2, -1, -1):
        x0, x1, g0, g1 = xs[q], xs[q + 1], G[q], G[q + 1]
        assert b <= g1
        if g0 < b:
            s = (g1 - g0) / (x1 - x0)
            xc = x0 + (b - g0) / s
            assert x0 < xc <= x1
            integral += s * (xc * xc - x0 * x0) / 2
            b = g0
        tight += g0 == 0
    assert b == 0
    cost = direct + integral
    up = cdiv(cost.numerator * 10**10, cost.denominator)
    print("entries", len(entries), "rules", tot_rules, "unused", unused,
          "uniform/(8)/tree", kinds)
    print("B", sorted(Bs), "m", sorted(ms), "ell", sorted(ells))
    print("largest slack between certified and declared rate", worst)
    print("nodes", len(xs), " F(1) =", float(F1), " min x-F at interior nodes",
          float(min(G[1:])))
    print("direct sum", float(direct), " filler", float(integral))
    print("B_cost = %.15f" % float(cost), " <= %d/10^10" % up,
          " <4/9:", cost < Fr(4, 9), " <=4438584028/10^10:",
          cost <= Fr(4438584028, 10**10))
    print("time %.0f s" % (time.time() - t0))
    if cost > Fr(4438584028, 10**10):
        sys.exit("FAIL")


main()
