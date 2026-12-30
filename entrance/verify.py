"""Use the input density in the cost of each corner."""
from fractions import Fraction as Q
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import json


def load():
    script = Path(__file__).resolve().parents[1] / 'reversal/profiles.py'
    assert sha256(script.read_bytes()).hexdigest() == (
        '69a13226f890e9286eec72be9ace94a271152a0015943514c79d825ac9c9b2c4')
    spec = spec_from_file_location('profile', script)
    profile = module_from_spec(spec)
    spec.loader.exec_module(profile)
    return profile


def improved(profile, marks, file):
    # First 22 growth rows. X and Y already include the upward rounding.
    assert sha256(file.read_bytes()).hexdigest() == (
        'd279696f1508c3dae1a46093cbc91f8abdd65a8715be0b6509b6b07bd53ff5d5')
    lines = file.read_text().splitlines()
    assert len(lines) == len(marks.EXPECTED) == len(marks.rows()) == 22
    out = []
    for line, row, (idx,cost,top,_,tail) in zip(lines,marks.rows(),marks.EXPECTED):
        fields = line.split()
        assert fields[::2] == ['tail','beta','gain','node','k']
        remote, beta, gain, index, mode = map(int, fields[1::2])
        assert idx == beta == row[0] and 0 <= gain <= remote and 0 <= index <= 1361
        assert mode in (0,1)
        m0, ends, sigma14 = marks.controls(row)
        m, sigma = Q(m0, marks.R), Q(cost, 10**14)
        parts = list(profile.pieces(marks,ends))
        assert m == 1-Q(idx,100) and sigma14 == cost
        L = 1-m-max((1-t[0])*t[6] for t in parts)
        X, Y = Q(top,10**9)-Q(gain,10**8), Q(tail,10**9)-Q(remote,10**8)
        assert 0 <= L < X < 1 and 0 < Y < 1
        delta = 1-max(X+(X-L)/6560,Y)
        cap = max(t[3] for t in parts)
        assert 0 < cap <= 1 and 0 < delta < m
        v = cap/(Q(1,2)-cap/12+2*cap)
        new = ((m-delta*(1-v))/(1+delta*v),Q(0),sigma/(1+delta*v))
        out.append(new)
        print('slope', idx, L, delta, cap, new[0], new[2])
    return out


def entry(calc, t, q, f, u, plain):
    A = calc.A
    assert 0 < q < q+u < A and 0 < f < A
    if plain:
        assert t >= Q(1,40)
        assert (q+u)**2 <= 4*A*u
        p = q*q/(4*A)
        m = t
        factor = Q(33,100)/(t*A)
    else:
        assert 0 < t <= 1
        assert all(calc.penalty(t, q+u, b) <= u for b in calc.GAP)
        p = max(calc.penalty(t, q, b) for b in calc.GAP)
        m = (Q(2479,10000)/t+calc.EPS)/(1+calc.EPS)
        factor = t/(1+calc.EPS)
    assert p > 0
    theta = f*f/(4*A)
    cost = calc.ZETA2*theta+p*u/(2*theta)
    a = factor*(A-(q+f)/2)
    sigma = factor*cost/2
    sigma = Q(-((-sigma*10**14)//1), 10**14)
    print("plain" if plain else "scaled", t, q, f, u, m, a, int(sigma*10**14))
    return m, a, sigma


def check(folder):
    if not __debug__:
        raise RuntimeError("Enable assertions")
    profile = load()
    calc, marks = profile.load(folder)
    data = Path(__file__).with_name('data.json').read_bytes()
    assert sha256(data).hexdigest() == (
        '8c8996cc979f8e57fdd6403263a3cd862632fc63e987422be4a230389ac09448')
    raw = json.loads(data)
    assert all(type(x) is int for v in raw.values() for x in v)
    calc.KNOTS = raw['KNOTS']
    ts, ms, qs, fs = [[Q(v,10**6) for v in raw[k]]
                      for k in ('TS', 'MS', 'STEP', 'CORNER')]
    us = [Q(v,10**8) for v in raw['U8']]
    assert len(ts) == 35 and len(ms) == 44
    assert len(qs) == len(fs) == len(us) == 79
    assert len(calc.KNOTS) == 102
    rows = improved(profile, marks, Path(__file__).with_name('gains.txt'))
    for b in calc.GAP:
        calc.verify_convex(b)
    rows.extend(entry(calc,t,q,f,u,i>=len(ts))
                for i,(t,q,f,u) in enumerate(zip(ts+ms,qs,fs,us)))
    assert len(rows) == 101
    knots = [Q(v, 10**6) for v in calc.KNOTS]
    endpoint = knots[0] + sum((1+a)*(y-x) for (_, a, _), x, y in zip(rows, knots, knots[1:]))
    assert Q(98822, 100000) < endpoint < Q(98823, 100000)
    value = calc.evaluate(rows)
    assert value*10**16//1 == 4010393296125924


if __name__ == '__main__':
    check(Path(__file__).resolve().parents[1] / 'thirds')
