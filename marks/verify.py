"""Growth rows using a cap dependent on the mark."""
from pathlib import Path
from fractions import Fraction as Q
from math import comb, factorial
from importlib.util import spec_from_file_location, module_from_spec
import hashlib
import sys

KNOTS = [
    52563, 92228, 120837, 145170, 167213, 187873, 207656, 226890,
    245805, 264582, 283358, 302248, 321348, 340778, 360608, 380947,
    401876, 423495, 445904, 469212, 493541, 508765, 519675, 551583,
    570874, 584314, 598545, 610632, 615866, 626639, 640520, 652944,
    662388, 670279, 679435, 680574, 687511, 702516, 704453, 709280,
    712367, 719742, 726497, 732607, 738142, 743162, 747771, 754321,
    760987, 767728, 774519, 781363, 788311, 795460, 796175, 798733,
    801219, 803605, 805882, 808041, 810072, 811963, 813704, 815282,
    816685, 817896, 818902, 819488, 820504,
]
MU = Q(47, 100)
MOMENT = [
    1607925156, 6564519463, 15081591385, 27389162716,
    43737465134, 64399204654, 89672136782, 119882003119,
    155385889848, 196576080349, 243884488572, 297787777618,
    358813289845, 427545942106, 504636273657, 590809876970,
    686878495432, 793753140257, 912459666088, 1044157356888,
    1190161218728,
]


def row(beta):
    k = Q(33, 25)
    z = beta/(2*(1-MU)-(1+k)*beta)
    assert 0 < z <= 1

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
    assert u == Q(308780633120584811, 312468000000000000) < 1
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
    calc.LS[70] = (3, 2)
    calc.LS[25] = (16, 12, 10, 8)
    rows = [row(Q(j, 100)) for j in range(1, 22)]
    rows.extend(r for tag in (70, 55, 40, 25) for r in calc.upper(path, tag))
    assert len(rows) == 39
    for gap in b.GAP:
        b.verify_convex(gap)
    rows.extend(b.scale(Q(t, 100), Q(q, 10**5)) for t, q in zip(b.TS, b.SLOPES))
    rows.extend(b.plain(Q(m, 1000), Q(x, 10**5)) for m, x in zip(b.MS, b.XS))
    assert len(rows) == 68
    assert [r[2]*10**14 for r in rows[:21]] == MOMENT
    assert [r[2]*10**10 for r in rows[21:39]] == calc.EXPECTED[34:52]
    assert [r[2]*10**14 for r in rows[39:53]] == b.SCALED
    value = evaluate(rows, calc)
    assert value*10**16//1 == 3970532136311814
    assert value > Q(39705, 100000)


if __name__ == "__main__":
    check(Path(sys.argv[1]) if len(sys.argv) > 1 else
          Path("sharper-bounds/certificates/lower"))
