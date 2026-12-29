"""Evaluate the mean-mark rows using the same profile proof and weights as in the truncated logarithm note."""
from pathlib import Path
from fractions import Fraction as Q
from math import factorial
from importlib.util import spec_from_file_location, module_from_spec
import sys

KNOTS = [
    54797, 96429, 126848, 153048, 177050, 199864, 222000, 243838, 265663,
    287660, 310012, 332922, 356545, 381028, 406565, 433348, 461575, 472193,
    482237, 520446, 551580, 570788, 583962, 599415, 608840, 615687, 626510,
    639966, 652533, 663941, 669986, 676429, 680231, 688012, 698821, 706592,
    715801, 723577, 725652, 726670, 805489, 822269,
]


EXPECTED = [
    1750614858, 7183696302, 16592746761, 30303275858, 48677280428,
    72118497655, 101078591359, 136064470406, 177646988142, 226471336182,
    283269529692, 348875491111, 424243384369, 510470045106, 608822612658,
    720772823263, 848039909697,
]


# As in the preceding note, with the new partition and endpoint.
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
    assert u == Q(460544943, 500750000) < 1
    value = (area+(1-u)*lo)/(h+hi/knots[-1])
    print('endpoint', u, 'lower x 10^16', value*10**16//1)
    return value


def row(beta):
    k, mu = Q(11, 10), Q(79, 200)
    z = beta/(2*(1-mu)-(1+2*k)*beta)
    assert 0 < z <= 1
    v = sum((-z)**j/(j*factorial(j)) for j in range(2, 19))
    v /= 1+(1+2*k)*z
    sigma = Q(-((-v*10**14)//1), 10**14)
    print("moment", beta, z, int(sigma*10**14))
    return 1-beta, Q(0), sigma


def check(path):
    if not __debug__:
        raise RuntimeError("Enable assertions")
    script = Path(__file__).resolve().parents[1]/"logarithm/verify.py"
    spec = spec_from_file_location("logarithm", script)
    calc = module_from_spec(spec)
    spec.loader.exec_module(calc)
    rows = [row(Q(j, 100)) for j in range(1, 18)]
    rows.extend(r for tag in (70, 55, 40, 25) for r in calc.upper(path, tag))
    assert len(rows) == 39
    assert [int(r[2]*10**14) for r in rows[:17]] == EXPECTED
    assert [r[2]*10**10 for r in rows[17:]] == calc.EXPECTED[33:]
    rows.extend([(Q(2494, 10015), Q(1730, 2003), Q(0)),
                 (Q(1, 5), Q(7, 4), Q(0))])
    value = evaluate(rows, calc)
    assert value*10**16//1 == 3961136913617790
    assert value > Q(39611, 100000)


if __name__ == "__main__":
    check(Path(sys.argv[1]) if len(sys.argv) > 1 else
          Path("sharper-bounds/certificates/lower"))
