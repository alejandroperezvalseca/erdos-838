"""Evaluate the 13 rows from quadrature.py with the 29 widening rows."""
from pathlib import Path
from fractions import Fraction as Q
from math import comb
from importlib.util import spec_from_file_location, module_from_spec
import hashlib
import json

RAW = Path(__file__).with_name("data.json").read_bytes()
if hashlib.sha256(RAW).hexdigest() != "4b3b8b2b2639a5f65f5b31d9597db4410d0bf89fd7f98c4828103bf971cd8a0a":
    raise ValueError("Unexpected data file")
DATA = json.loads(RAW)
KNOTS, TS, SLOPES, MS, XS = (DATA[key] for key in ("KNOTS", "TS", "SLOPES", "MS", "XS"))
A = Q(173, 200)
ZETA2 = Q(329, 200)
EPS = Q(3, 2000)
GAP = [[Q(86500-z, 100000) for z in reversed(b)] for b in (
    [0, 26299, 26299, 26299, 74073, 74073],
    [0, 22868, 22868, 50527, 74073, 74073])]


def ln_bounds(v):
    assert 1 <= v <= 2
    z = (v-1)/(v+1)
    lo = 2*sum(z**j/j for j in range(1, 30, 2))
    return lo, lo+2*z**31/(31*(1-z*z))


def powers(v, m):
    # v^m = exp(m log v). Enclose the argument first.
    a, b = ln_bounds(v)
    den = 10**17
    x, y = Q(m*a*den//1, den), Q(-((-m*b*den)//1), den)
    assert 0 < x <= y < 1
    l = r = Q(1)
    c = d = Q(1)
    for j in range(1, 19):
        c *= x/j
        d *= y/j
        l += c
        r += d
    r += d*y/19/(1-y/20)
    return Q(l*den//1, den), Q(-((-r*den)//1), den)


def evaluate(rows):
    knots = [Q(x, 10**6) for x in KNOTS]
    assert len(knots) == len(rows)+1
    z = ln_bounds(Q(2))[0]
    u = lo = hi = knots[0]
    area = u*u/3
    h = Q(0)
    for x, y, (m, a, sigma) in zip(knots, knots[1:], rows):
        assert 0 < x < y and m > 0 and a >= 0 and sigma >= 0
        v = y/x
        l, r = powers(v, m)
        u += (1+a)*(y-x)
        area += (1+a)*lo*x*(v*v*l-1)/(2+m)
        h += sigma*hi*(r-1)/(m*x*z)
        lo *= v*l
        hi *= v*r
    assert u == Q(216128268669975133, 218727600000000000) < 1
    value = (area+(1-u)*lo)/(h+hi/knots[-1])
    print('endpoint', u, 'lower x 10^16', value*10**16//1)
    return value


def bernstein(b, u):
    n = len(b)-1
    return sum(comb(n, i)*u**i*(1-u)**(n-i)*v for i, v in enumerate(b))


def verify_convex(b):
    assert min(b) > 0 and b == sorted(b)
    v = [0, 0]+[(i+1)*(i+2)*x for i, x in enumerate(b)]
    c = [l-2*m+r for l, m, r in zip(v, v[1:], v[2:])]
    print("G'' x 10^5", *[e*10**5 for e in c])
    while c:
        assert c[0] > 0 and c[-1] > 0
        c = [(x+y)/2 for x, y in zip(c, c[1:])]


def penalty(t, q, b):
    d = [5*(y-x) for x, y in zip(b, b[1:])]

    def values(x):
        u = (1-t)/2+t*x
        v = bernstein(b, u)
        return x*x*v, 2*x*v+t*x*x*bernstein(d, u)

    l, r = Q(0), Q(1)
    assert values(l)[1] < q < values(r)[1]
    for _ in range(28):
        x = (l+r)/2
        if values(x)[1] < q:
            l = x
        else:
            r = x
    assert values(l)[1] <= q <= values(r)[1]
    return q*r-values(l)[0]


def scale(t, q):
    assert 0 < t <= 1 and 0 < q < A
    p0, p1 = [penalty(t, q, b) for b in GAP]
    assert p0 > 0 and p1 > 0
    sigma = t*(p0+(ZETA2-1)*p1+ZETA2*q*q/(4*A))/(2*(1+EPS))
    sigma = Q(-((-sigma*10**14)//1), 10**14)
    m = (Q(2479, 10000)/t+EPS)/(1+EPS)
    a = t*(A-q)/(1+EPS)
    print("scaled", t, q, m, a, int(sigma*10**14))
    return m, a, sigma


def plain(m, x):
    m0, a0 = Q(1, 40), Q(66, 5)
    assert m >= m0 and 0 <= 2*x <= 1
    a = a0*m0/m
    print("plain", m, x, a*(1-2*x), ZETA2*a*x*x)
    return m, a*(1-2*x), ZETA2*a*x*x


def previous(name, digest):
    script = Path(__file__).resolve().with_name(name+".py")
    assert hashlib.sha256(script.read_bytes()).hexdigest() == digest
    spec = spec_from_file_location(name, script)
    calc = module_from_spec(spec)
    spec.loader.exec_module(calc)
    return calc


def check():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert all(type(x) is int for v in DATA.values() for x in v)
    four = previous("quadrature",
        "bb0b9f02f07dfd9595f044be819674d6131812e29abf2bf7caa2d3cf945f843f")
    rows = []
    for control in four.params():
        m, _, cost = four.controls(control)
        print("calibration", Q(m, four.R), cost)
        rows.append((Q(m, four.R), Q(0), Q(cost, 10**14)))
    assert len(rows) == 13
    assert [(1-m, s) for m, _, s in rows] == [(Q(b, 100), Q(t, 10**14)) for b, t, *_ in four.EXPECTED]
    for b in GAP:
        verify_convex(b)
    assert len(TS) == len(SLOPES) == 14 and len(MS) == len(XS) == 15
    rows.extend(scale(Q(t, 100), Q(q, 10**5)) for t, q in zip(TS, SLOPES))
    rows.extend(plain(Q(m, 1000), Q(x, 10**5)) for m, x in zip(MS, XS))
    assert len(rows) == 42
    value = evaluate(rows)
    assert value*10**16//1 == 3986897018363723
    assert value > Q(39868, 100000)


if __name__ == "__main__":
    check()
