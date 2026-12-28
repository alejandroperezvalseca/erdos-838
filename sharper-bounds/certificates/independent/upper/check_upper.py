"""Separate check of the upper bound in "Sharper bounds for the convex subset constant
in Erdős problem 838". An AI reviewer wrote it from the text of the proof and the
format of the data, before reading ../../upper/verify.py.
Usage: python3 check_upper.py ../../upper/schedule.json
It rejects the data with an exception. If it accepts them it prints the exact cost.
Equation numbers are those of the article."""
import json, sys, time
from decimal import Decimal, getcontext, ROUND_FLOOR, ROUND_CEILING, localcontext
from fractions import Fraction
from math import comb, lcm, gcd
from functools import lru_cache
if not __debug__:
    raise SystemExit("The checks are assert statements. Run without -O and without PYTHONOPTIMIZE.")
sys.setrecursionlimit(10000)
getcontext().prec = 50
SH = 110                       # scale 2^110 for entropies
SC = 1 << SH
PW = 1 << 90                   # scale of the weights in the visible entropy
PROB = 10**14
CL = 10**12
# --- logarithms with bounds: Decimal.ln is correctly rounded (<=1 ulp)
_l2 = Decimal(2).ln(); L2LO, L2HI = _l2.next_minus(), _l2.next_plus()
def _bounds(x):
    if x == 1: return 0, 0
    d = Decimal(x)
    with localcontext() as c:
        c.prec = 50
        # Decimal(int) is exact; ln uses it exactly and rounds the result
        v = d.ln()
        lo, hi = v.next_minus(), v.next_plus()
        c.rounding = ROUND_FLOOR;   a = lo / L2HI * SC
        c.rounding = ROUND_CEILING; b = hi / L2LO * SC
    return int(a.to_integral_value(ROUND_FLOOR)) - 1, int(b.to_integral_value(ROUND_CEILING)) + 1
bounds = lru_cache(maxsize=200000)(_bounds)
def ent(cs):
    """(lower bound, upper bound) of 2^SH * (a log a - sum a_i log a_i)"""
    cs = [c for c in cs if c]
    if len(cs) < 2: return 0, 0
    a = sum(cs); lo, hi = bounds(a); L = a*lo; U = a*hi
    for c in cs:
        l, h = bounds(c); L -= c*h; U -= c*l
    return max(0, L), max(0, U)

def isint(*a): 
    for x in a: assert type(x) is int, 'not an integer'
def canon(A, B, a, b):
    """canonical form of a domain"""
    assert 0 <= a <= A and 0 <= b <= B
    if a < A and b < B:
        if a == 0: A, B = A, b; a = A; b = B
        elif b == 0: A, B = a, B; a = A; b = B
    if a == A or b == B: a, b = A, B
    if A > B: A, B, a, b = B, A, b, a
    return (A, B, a, b)
def same(d1, d2):
    if canon(*d1) == canon(*d2): return True
    A, B, a, b = canon(*d1)
    return A == B and canon(B, A, b, a) == canon(*d2)

class Rules:
    def __init__(s, T):
        assert T and T[0] == []; s.T = T; s.memo = {}; s.pend = set(); s.stats = dict(lat=0, sq=0, pt=0)
    def ref(s, r, dom, cap):
        """rule r in the domain dom with margin limit cap -> vector {margin:(lo,hi)}"""
        isint(r); assert 0 <= r < len(s.T)
        A, B, a, b = dom; assert 0 <= a <= A and 0 <= b <= B
        if r == 0: return {}
        row = s.T[r]; isint(*row[:5])
        assert same(tuple(row[:4]), dom), ('domain', r, row[:4], dom)
        if r not in s.memo:
            assert r not in s.pend, 'cycle'
            s.pend.add(r); s.memo[r] = s.ev(row); s.pend.discard(r)
        m, E = s.memo[r]
        assert m <= cap, ('margin limit', r, m, cap)
        return E
    def ev(s, row):
        A, B, a, b, t = row[:5]
        full = a == A or b == B
        if t < 0:
            q = -t; assert len(row) == 5 and full and A % q == 0 and B % q == 0
            s.stats['lat'] += 1
            lo, hi = bounds(comb((A+B)//q, A//q)); return q, {q: (max(lo, 0), hi)}
        if t == 0:
            assert len(row) == 11 and full; h, x, y, z, l, r = row[5:]; isint(h, x, y, z, l, r)
            assert h >= 1 and 0 <= x <= A-h and 0 <= y <= B-h and 0 < z < PROB
            s.stats['sq'] += 1
            E1 = s.ref(l, (A, B, x, y), h); E2 = s.ref(r, (A, B, A-h-x, B-h-y), h)
            return h, s.mix(h, z, E1, E2)
        assert len(row) == 6 and t < A+B
        s.stats['pt'] += 1
        mg, E, _, _ = s.tree(row[5], A, B, a, b, t)
        return mg, E
    @staticmethod
    def mix(h, z, E1, E2):
        L, U = ent([z, PROB-z]); out = {h: [L, U]}
        for w, E in ((z, E1), (PROB-z, E2)):
            for j, (x, y) in E.items():
                o = out.setdefault(j, [0, 0]); o[0] += w*x; o[1] += w*y
        return {j: (x//PROB, -((-y)//PROB)) for j, (x, y) in out.items()}
    def tree(s, n, A, B, a, b, t):
        assert type(n) is list
        if len(n) == 3:                       # leaf [x,l,r]
            x, l, r = n; isint(x, l, r); y = B-t+x
            assert 0 <= x <= A and 0 <= y <= B and (x <= a or y <= b), 'infeasible point'
            # restricted domains derived directly from (39), without the table in the text
            bef = (x, t-x, min(a, x), max(0, min(t-x, (t-x)-(B-b))))
            aft = (A-x, y, max(0, min(A-x, a-x)), min(b, y))
            if x <= a: bef = (x, t-x, x, t-x)
            if y <= b: aft = (A-x, y, A-x, y)
            E1 = s.ref(l, bef, 10**9); E2 = s.ref(r, aft, 10**9)
            m = max([0]+[s.memo[q][0] for q in (l, r) if q])
            E = {}
            for D in (E1, E2):
                for j, (u, v) in D.items():
                    o = E.get(j, (0, 0)); E[j] = (o[0]+u, o[1]+v)
            return m, E, x, x
        assert len(n) == 4; h, z, l, r = n; isint(h, z); assert h >= 1 and 0 < z < PROB
        m1, E1, a1, b1 = s.tree(l, A, B, a, b, t); m2, E2, a2, b2 = s.tree(r, A, B, a, b, t)
        assert b1 + h <= a2, 'separation'; assert m1 <= h and m2 <= h, 'order'
        return h, s.mix(h, z, E1, E2), a1, b2

def phase(ph, c):
    assert type(ph) is list and len(ph) == 6
    R, k, ell, w, lab, T = ph; isint(R, k, ell, *w)
    assert 1 <= k < R and ell >= 0 and all(x >= 0 for x in w) and len(lab) == len(w) >= 1
    assert len(c) == R; isint(*c); assert all(x >= 0 for x in c)
    N = len(w); inn = {}; out = {}; rows = {}
    RU = Rules(T); tot = 0; Tt = 0; rate = [[0, 0] for _ in range(R+1)]
    for v in range(N):
        prev = None
        for li, L in enumerate(lab[v]):
            assert len(L) == 4; u, d, v2, mv = L; isint(u, d, v2); assert d >= 1 and 0 <= v2 < N
            if prev:
                pu, pd, pw = prev
                assert pu + k*pw + R <= u and pd - pu - k*pw >= d - u + R, 'visible separation'
            prev = (u, d, w[v2]); seen = set()
            for m in mv:
                assert len(m) == 4; i, i2, n, r = m; isint(i, i2, n, r)
                assert 0 <= i <= w[v] and 0 <= i2 <= w[v2] and n > 0 and (i, i2) not in seen
                seen.add((i, i2)); A = u + k*(i2-i); assert 0 <= A <= d
                E = RU.ref(r, (A, d-A, A, d-A), R if w[v] == 0 == w[v2] else k)
                for j, (x, y) in E.items(): rate[j][0] += n*x; rate[j][1] += n*y
                tot += n; Tt += n*d
                out[v, i] = out.get((v, i), 0)+n; inn[v2, i2] = inn.get((v2, i2), 0)+n
                rows.setdefault((v, i), []).append((li, (v2, i2), n))
    assert out == inn and tot > 0, 'flow'
    assert len(RU.memo) == len(T)-1, 'unused rules'
    # B0*J
    J = [0, 0]
    for U, rs in rows.items():
        e = ent([n for _, _, n in rs]); J[0] += e[0]; J[1] += e[1]
    # B0*V by histories: distribution {state:weight} rounded down
    V = 0
    for U in rows:
        layer = [{U: out[U]*PW}]
        for step in range(ell+1):
            new = []
            for dist in layer:
                by = {}
                for S, a in dist.items():
                    for li, S2, n in rows[S]:
                        q = a*n//out[S]
                        if q: d2 = by.setdefault(li, {}); d2[S2] = d2.get(S2, 0)+q
                if step == ell: V += ent([sum(x.values()) for x in by.values()])[0]
                else: new += by.values()
            layer = new
    V //= PW
    V0 = min(V, J[0])
    lo = [x for x, _ in rate]; lo[R] += V0; lo[k] += J[0]-V0
    st = cs = 0; slack = None
    for h in range(R, 0, -1):
        st += lo[h]; cs += c[h-1]
        assert cs * SC * Tt <= CL * R * st, ('claim too large', h)
        sl = float(Fraction(R*st, SC*Tt) - Fraction(cs, CL)); slack = sl if slack is None else min(slack, sl)
    return RU.stats, slack, len(rows)

def main(data, only=None):
    assert type(data) is list and len(data) == 5
    H, W, I, C, P = data; isint(H, W); assert H > 0 and W > 0 and len(C) == len(P)
    stats = dict(lat=0, sq=0, pt=0); sl = []
    for p, (ph, c) in enumerate(zip(P, C)):
        if only is not None and p not in only: continue   # only for tests with altered data
        try: s, m, n = phase(ph, c)
        except AssertionError as e: raise AssertionError('phase %d: %s' % (p, e))
        for q in s: stats[q] += s[q]
        sl.append(m)
    # integral: F is piecewise linear, with exact fractions
    ev = {Fraction(0): Fraction(0), Fraction(1): Fraction(0)}; quad = Fraction(0)
    for e in I:
        assert len(e) == 4; p, a, b, z = e; isint(p, a, b, z)
        assert 0 <= p < len(P) and 0 <= a < b <= H and z > 0
        R = P[p][0]; quad += Fraction(z*(b*b-a*a), 2*W*H*H)
        for j, c in enumerate(C[p], 1):
            if c:
                f = Fraction(z*c*R, W*CL*j)
                x0, x1 = Fraction(a*j, H*R), Fraction(b*j, H*R)
                ev[x0] = ev.get(x0, 0)+f; ev[x1] = ev.get(x1, 0)-f
    F = Fraction(0); sg = Fraction(0); px = Fraction(0); mn = None; ntight = 0
    # exact evaluation at every endpoint
    for x in sorted(ev):
        F += sg*(x-px); assert F <= x, ('F(s)>s', float(x), float(F-x))
        if x > 0:
            g = x-F; mn = g if mn is None or g < mn else mn; ntight += g < Fraction(1, 10**9)
        sg += ev[x]; px = x
    assert px == 1 and sg == 0
    cost = quad + 1 - F
    return cost, F, stats, sl, len(ev), mn, ntight
if __name__ == '__main__':
    t = time.time(); d = json.load(open(sys.argv[1]))
    cost, F, st, sl, ne, mn, nt = main(d)
    print('cost', cost, float(cost)); print('F(1)', float(F), 'rules', st, 'total', sum(st.values()))
    print('phases', len(d[4]), 'entries', len(d[2]), 'endpoints', ne, 'least slack in F', float(mn), 'tight', nt)
    print('slack in the rates, min/max', min(sl), max(sl)); print('seconds', round(time.time()-t, 1))
    assert cost <= Fraction(44326, 100000); print('ACCEPTED <= 0.44326')
