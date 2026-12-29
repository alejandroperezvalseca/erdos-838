"""Growth rows with the two-mark additive test."""
from pathlib import Path
from fractions import Fraction as Q
from math import comb, factorial
from importlib.util import spec_from_file_location, module_from_spec
import hashlib
import sys

KNOTS = [
    54706, 96306, 126658, 152796, 176768, 199526, 221617, 243406,
    265160, 287093, 309390, 332222, 355752, 380148, 405584, 432247,
    460345, 473370, 481213, 520271, 552094, 571334, 584755, 598953,
    611016, 616241, 626996, 640852, 653256, 662689, 670564, 679709,
    680847, 687775, 702759, 704695, 709515, 712598, 719967, 726715,
    732820, 738349, 743364, 747970, 754513, 761175, 767909, 774693,
    781532, 788472, 795619, 796334, 798890, 801374, 803758, 806033,
    808190, 810220, 812110, 813850, 815427, 816828, 818038, 819043,
    819629, 820644,
]
TS = [72, 76, 80, 84, 88, 92, 96, 100, 100, 100, 100, 100, 100, 100]
SLOPES = [9771, 8978, 7994, 7101, 6297, 5573, 4922, 4237, 3681, 3145, 2637, 2159, 1713, 1293]
MS = [160, 150, 140, 130, 120, 110, 100, 90, 80, 70, 60, 50, 40, 30, 25]
XS = [2297, 2141, 1902, 1672, 1452, 1244, 1048, 865, 697, 544, 408, 289, 188, 117, 45]
MU = Q(246, 625)
A = Q(173, 200)
ZETA2 = Q(329, 200)
EPS = Q(3, 2000)
GAP = [[Q(86500-z, 100000) for z in reversed(b)] for b in (
    [0, 26299, 26299, 26299, 74073, 74073],
    [0, 22868, 22868, 50527, 74073, 74073])]


def row(beta):
    k, mu = Q(11, 10), MU
    z = beta/(2*(1-mu)-(1+2*k)*beta)
    assert 0 < z <= 1
    v = sum((-z)**j/(j*factorial(j)) for j in range(2, 19))
    v /= 1+(1+2*k)*z
    sigma = Q(-((-v*10**14)//1), 10**14)
    print("moment", beta, z, int(sigma*10**14))
    return 1-beta, Q(0), sigma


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
    assert m >= m0 and 0 <= 2*x < 1
    a = a0*m0/m
    print("plain", m, x, a*(1-2*x), ZETA2*a*x*x)
    return m, a*(1-2*x), ZETA2*a*x*x


def previous(name, digest):
    script = Path(__file__).resolve().parents[1]/name
    assert hashlib.sha256(script.read_bytes()).hexdigest() == digest
    spec = spec_from_file_location(script.stem, script)
    calc = module_from_spec(spec)
    spec.loader.exec_module(calc)
    return calc


def evaluate(rows, calc):
    knots = [Q(x, 10**6) for x in KNOTS]
    assert len(knots) == len(rows)+1
    z = calc.ln_bounds(Q(2))[0]
    u = lo = hi = knots[0]
    area = u*u/3
    h = Q(0)
    for x, y, (m, a, sigma) in zip(knots, knots[1:], rows):
        assert 0 < x < y and m > 0 and a >= 0 and sigma >= 0
        v = y/x
        l, r = calc.powers(v, m)
        u += (1+a)*(y-x)
        area += (1+a)*lo*x*(v*v*l-1)/(2+m)
        h += sigma*hi*(r-1)/(m*x*z)
        lo *= v*l
        hi *= v*r
    assert u == Q(720490720588975737, 729092000000000000) < 1
    value = (area+(1-u)*lo)/(h+hi/knots[-1])
    print('endpoint', u, 'lower x 10^16', value*10**16//1)
    return value


MOMENT = [
    1742439382, 7149710068, 16513181032, 30155914469,
    48437090196, 71757191519, 100564109724, 135360362533,
    176711670683, 225257199848, 281721856995, 346931137526,
    421829161148, 507500723019, 605198440198, 716376417641,
    842732330115,
]
SCALED = [
    668322207475, 622687527766, 548520182046, 481383491197,
    421372092180, 367622583890, 319442255938, 265020222636,
    206747573619, 156111647423, 113519496761, 78644407000,
    51074941066, 29942849628,
]


def check(path):
    if not __debug__:
        raise RuntimeError("Enable assertions")
    mean = previous("mean/quadrature.py",
        "c839b1fa1a91c0d1fc7c2146618fcb14fc6936b4e2c1d26eee0dec3b8a06c6e3")
    mean.MU = MU
    mean.check()
    calc = previous("logarithm/verify.py",
        "4bdfef6096c585eee395981fc89af4a2162a70a283c44efd8e17ab7a3ee71049")
    calc.LS[25] = (16, 12, 10, 8)
    rows = [row(Q(j, 100)) for j in range(1, 18)]
    rows.extend(r for tag in (70, 55, 40, 25) for r in calc.upper(path, tag))
    assert len(rows) == 36
    for b in GAP:
        verify_convex(b)
    assert len(TS) == len(SLOPES) == 14 and len(MS) == len(XS) == 15
    rows.extend(scale(Q(t, 100), Q(q, 10**5)) for t, q in zip(TS, SLOPES))
    rows.extend(plain(Q(m, 1000), Q(x, 10**5)) for m, x in zip(MS, XS))
    assert len(rows) == 65
    assert [r[2]*10**14 for r in rows[:17]] == MOMENT
    assert [r[2]*10**10 for r in rows[17:36]] == calc.EXPECTED[33:52]
    assert [r[2]*10**14 for r in rows[36:50]] == SCALED
    value = evaluate(rows, calc)
    assert value*10**16//1 == 3968372224337999
    assert value > Q(39683, 100000)


if __name__ == "__main__":
    check(Path(sys.argv[1]) if len(sys.argv) > 1 else
          Path("sharper-bounds/certificates/lower"))
