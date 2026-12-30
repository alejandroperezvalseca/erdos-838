"""An algebraic refinement of the 22 rows from thirds. No quadrature to rerun."""
from fractions import Fraction as Q
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path


def load(folder):
    script = folder / 'verify.py'
    assert sha256(script.read_bytes()).hexdigest() == (
        '3ee87632d91edd25a15eb18baecfdee5136c1d9af8836871e565771d6eacb8c5')
    spec = spec_from_file_location('thirds_evaluator', script)
    calc = module_from_spec(spec)
    spec.loader.exec_module(calc)
    marks = calc.previous('quadrature',
        'ef3cce515bc76ed59660d829426ac9c8af61842c856eafb888e6df8f34d6d0c6')
    return calc, marks


def pieces(marks, ends):
    assert len(ends) == 110
    for (lo, _, c, h, y), (hi, _, cc, hh, yy) in zip(ends[::2], ends[1::2]):
        assert 0 <= lo < hi <= marks.P and (c,h,y) == (cc,hh,yy)
        yield (Q(lo, marks.P), Q(hi, marks.P), Q(y[0][1], marks.RH),
               Q(y[-1][0], marks.RK), Q(c, marks.R), Q(h, marks.R),
               Q(y[-1][2], 2*marks.RH*marks.RK))


def error(m, X, parts):
    unit = 10**12
    D = Q(0)
    for _, p, alpha, _, c, h, _ in parts:
        z = min(m, alpha-(1-m)+c+h*alpha)
        total = Q(0)
        for q, u, _, lam, gamma, theta, M in parts:
            s = 1-q
            low = (1-u)*q/(q+2*s*p)
            high = z+s*((m-z)*lam+M)-low*(gamma*lam+theta*M)
            cost = max(0, X-1+high)*p/(p+(1-p)*q)
            total += (u-q)*Q(-((-cost*unit)//1), unit)
        D = max(D, total)
    return D


def rows(marks):
    result = []
    assert len(marks.rows()) == len(marks.EXPECTED) == 22
    for row, (idx, cost, top, _, tail) in zip(marks.rows(), marks.EXPECTED):
        m0, ends, sigma14 = marks.controls(row)
        m = Q(m0, marks.R)
        sigma = Q(cost, 10**14)
        X, Y = Q(top, 10**9), Q(tail, 10**9)
        assert 1-m == Q(idx,100) and sigma14 == cost
        parts = list(pieces(marks, ends))
        assert parts[0][0] == 0 and parts[-1][1] == 1
        assert all(x[1] == y[0] for x,y in zip(parts,parts[1:]))
        L = 1-m-max((1-t[0])*t[6] for t in parts)
        D = error(m, X, parts)
        assert 0 <= L < X < 1 and 0 < Y < 1 and D >= 0
        delta = 1-max(Y, X+(X-L)/27999, X+D/6560)
        cap = max(t[3] for t in parts)
        assert 0 < cap <= 1 and 0 < delta < m
        ratio = cap/(Q(1,2)-cap/12)
        v = ratio/(1+2*ratio)
        new = ((m-delta*(1-v))/(1+delta*v), Q(0), sigma/(1+delta*v))
        result.append(new)
        print('slope', idx, D, delta, cap, new[0], new[2])
    return result
