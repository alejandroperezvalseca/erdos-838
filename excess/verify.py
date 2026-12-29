"""Growth rows retaining the excess at the cap."""
from pathlib import Path
from fractions import Fraction as Q
from math import comb, factorial
from importlib.util import spec_from_file_location, module_from_spec
import hashlib
import sys

KNOTS = [
    69072, 120479, 156260, 185710, 211433, 234695, 256145, 276195,
    295139, 313164, 330417, 347020, 363049, 378578, 393670, 413213,
    428369, 443271, 457944, 472395, 486663, 500774, 514733, 528557,
    542265, 551736, 570453, 583927, 598182, 610284, 615530, 626319,
    640222, 652662, 662115, 670061, 679149, 680331, 687278, 702295,
    704241, 709071, 712159, 719543, 726302, 732418, 737956, 742981,
    747594, 754149, 760820, 767566, 774362, 781210, 788163, 795318,
    796034, 798594, 801081, 803468, 805747, 807907, 809940, 811832,
    813574, 815154, 816557, 817769, 818775, 819361, 820378,
]
MOMENT = [
    4758439959, 18428355978, 40177520460, 69264024740,
    105024483610, 146864039346, 194247852941, 246693830651,
    303766381609, 365071039934, 430249814837, 498977156318,
    570956443432, 645916917858, 723610998268, 803811921464,
    886311664829, 970919111749, 1057458427478, 1145767617846,
    1235697247240, 1327109295716, 1419876137935, 1513879629074,
    1609010284849,
]


def row(z):
    assert 0 < z <= Q(1, 2)
    k = Q(4, 5)
    mu = max(Q(47, 100)+Q(2, 125)*z, Q(231, 500)+Q(6, 125)*z)
    beta = 2*(1-mu)*z/(1+(1+k)*z)

    def moment(j):
        return sum(Q(comb(j, i), i+j) for i in range(j+1))/2**j

    v = sum((-z)**j*moment(j)/factorial(j) for j in range(2, 19))
    v /= 1+(1+k)*z
    sigma = Q(-((-v*10**14)//1), 10**14)
    print("moment", beta, z, int(sigma*10**14))
    return 1-beta, Q(0), sigma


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
    assert u == Q(10807179771286037, 10936380000000000) < 1
    value = (area+(1-u)*lo)/(h+hi/knots[-1])
    print('endpoint', u, 'lower x 10^16', value*10**16//1)
    return value


def check(path):
    if not __debug__:
        raise RuntimeError("Enable assertions")
    calc = previous("logarithm/verify.py",
        "4bdfef6096c585eee395981fc89af4a2162a70a283c44efd8e17ab7a3ee71049")
    b = previous("boundary/verify.py",
        "89e8e262a66f24cd8f74885135f53bb72e1e1ab91624b07a694a33049894d8c1")
    calc.LS[25] = (16, 12, 10, 8)
    rows = [row(Q(j, 60)) for j in range(1, 26)]
    rows.extend(r for tag in (55, 40, 25) for r in calc.upper(path, tag))
    assert len(rows) == 41
    for gap in b.GAP:
        b.verify_convex(gap)
    rows.extend(b.scale(Q(t, 100), Q(q, 10**5)) for t, q in zip(b.TS, b.SLOPES))
    rows.extend(b.plain(Q(m, 1000), Q(x, 10**5)) for m, x in zip(b.MS, b.XS))
    assert len(rows) == 70
    assert [r[2]*10**14 for r in rows[:25]] == MOMENT
    assert [r[2]*10**10 for r in rows[25:41]] == calc.EXPECTED[36:52]
    assert [r[2]*10**14 for r in rows[41:55]] == b.SCALED
    value = evaluate(rows, calc)
    assert value*10**16//1 == 3972461239671347
    assert value > Q(39724, 100000)


if __name__ == "__main__":
    check(Path(sys.argv[1]) if len(sys.argv) > 1 else
          Path("sharper-bounds/certificates/lower"))
