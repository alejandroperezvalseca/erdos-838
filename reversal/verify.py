"""Separate step and corner support lines after reversing the two chains."""
from fractions import Fraction as Q
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import json


def load():
    script = Path(__file__).with_name('profiles.py')
    assert sha256(script.read_bytes()).hexdigest() == (
        '69a13226f890e9286eec72be9ace94a271152a0015943514c79d825ac9c9b2c4')
    spec = spec_from_file_location('profile', script)
    profile = module_from_spec(spec)
    spec.loader.exec_module(profile)
    return profile


def scale(calc, t, q, f):
    assert 0 < t <= 1 and 0 < q < calc.A and 0 < f < calc.A
    p0, p1 = [calc.penalty(t, q, b) for b in calc.GAP]
    assert p0 > 0 and p1 > 0
    z = calc.ZETA2
    sigma = t*(p0+(z-1)*p1+z*f*f/(4*calc.A))/(2*(1+calc.EPS))
    sigma = Q(-((-sigma*10**14)//1), 10**14)
    m = (Q(2479, 10000)/t+calc.EPS)/(1+calc.EPS)
    a = t*(calc.A-(q+f)/2)/(1+calc.EPS)
    print("scaled", t, q, f, m, a, int(sigma*10**14))
    return m, a, sigma


def check(folder):
    if not __debug__:
        raise RuntimeError("Enable assertions")
    profile = load()
    calc, marks = profile.load(folder)
    data = Path(__file__).with_name('data.json').read_bytes()
    assert sha256(data).hexdigest() == (
        '76c20225bfaa7cc3beab62154e0a44772a076fd38e994e690a70020fb2f22139')
    raw = json.loads(data)
    assert all(type(x) is int for v in raw.values() for x in v)
    calc.KNOTS = raw['KNOTS']
    ts, qs, fs, ms, xs = [[Q(v,10**6) for v in raw[k]]
                           for k in ('TS', 'STEP', 'CORNER', 'MS', 'XS')]
    assert len(ts) == len(qs) == len(fs) == 35
    assert len(ms) == len(xs) == 44
    assert len(calc.KNOTS) == 102
    rows = profile.rows(marks)
    for b in calc.GAP:
        calc.verify_convex(b)
    rows.extend(scale(calc,t,q,f) for t,q,f in zip(ts,qs,fs))
    assert all(0 <= 2*x < 1 for x in xs)
    rows.extend(calc.plain(m,x) for m,x in zip(ms,xs))
    assert len(rows) == 101
    knots = [Q(n, 10**6) for n in calc.KNOTS]
    endpoint = knots[0] + sum((1+a)*(y-x) for (_, a, _), x, y in zip(rows, knots, knots[1:]))
    assert Q(98823, 100000) < endpoint < Q(98824, 100000)
    value = calc.evaluate(rows)
    assert value*10**16//1 == 4008722360605174


if __name__ == '__main__':
    check(Path(__file__).resolve().parents[1] / "thirds")
