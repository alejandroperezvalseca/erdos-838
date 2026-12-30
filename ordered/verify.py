"""Check the ordered profiles and evaluate the final partition."""
from fractions import Fraction as Q
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import json


def profiles():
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
        '0466574678cdb75b28e046c05cd98aaa8d0e2f336ba089f6b0f16047d3df4918')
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


local = Path(__file__).resolve().parent


def read(name, digest):
    data = (local/name).read_bytes()
    assert sha256(data).hexdigest() == digest
    return data.decode()


def load(name, digest):
    read(name+'.py', digest)
    spec = spec_from_file_location(name, local/(name+'.py'))
    out = module_from_spec(spec)
    spec.loader.exec_module(out)
    return out


def adjust(marks):
    gen = load('prepare',
        '07adefa8a125cacc49faa4415c78b16c94805f2449158030efb8c75ccaa51305')
    values = json.loads(read('coef.json',
        'fff896873c6eb18349f1f67602aebfdb72bb1110857f1112e24f3a17066a9f12'))
    logs = read('changes.txt',
        'd152c067063ebbdaab116458199f2df85798ce3a6ca543bc7253d9e6c06a8d94')
    ids = list(map(int,values))
    assert ids == [33,45,54,60,66]
    for b, line in zip(ids, logs.splitlines(), strict=True):
        w = line.split()
        assert w[::2] == ['price','tail','beta','gain','node','k']
        c, tail, idx, gain, j, mode = map(int,w[1::2])
        assert idx == b and 0 <= gain <= tail and 0 <= j <= 1361 and mode in (0,1)
        old = marks.rows()[b//3-1]
        ob, _, top, _, remote = marks.EXPECTED[b//3-1]
        mm, ends, _ = marks.controls(old)
        beta = Q(b,100)
        m = 1-beta
        assert Q(mm,marks.R) == m and old[0] == ob == b
        cost = peak = R = Q(0)
        for z, right, entry in zip(ends[::2], ends[1::2], values[str(b)], strict=True):
            _, _, A, _, _ = gen.variant(z,beta,entry,marks)
            lo,hi = Q(z[0],marks.P), Q(right[0],marks.P)
            R = max(R, Q(z[4][6][0],marks.RK))
            peak = max(peak, (1-lo)*A[-1])
            cost += (hi-lo)*A[-1]
        sigma = Q(c,10**14)
        assert 0 <= sigma-cost < Q(1,10**14)
        L = beta-peak
        X = Q(top,10**9)-Q(gain,10**8)
        Y = Q(remote,10**9)-Q(tail,10**8)
        assert 0 <= L < X < 1 and 0 < Y < 1
        delta = 1-max(X+(X-L)/6560,Y)
        assert 0 < R <= 1 and 0 < delta < m
        v = R/(Q(1,2)-R/12+2*R)
        result = ((m-delta*(1-v))/(1+delta*v),Q(0),sigma/(1+delta*v))
        print('adjusted', b, L, delta, R, result[0], result[2])
        yield result


def check(folder):
    profile = profiles()
    calc, marks = profile.load(folder)
    data = json.loads(read('data.json',
        'ba6b3f1d2e85b051abb527a0ef8f8bd22eb0959b10dad382fef798f36e06f3e6'))
    raw = json.loads(read('../entrance/data.json',
        '8c8996cc979f8e57fdd6403263a3cd862632fc63e987422be4a230389ac09448'))
    calc.KNOTS = data['KNOTS']
    idx = data['INDEX']
    assert all(type(x) is int for x in calc.KNOTS+idx)
    assert len(calc.KNOTS)==100 and len(idx)==20 and set(idx)<=set(range(27))
    controls = improved(profile, marks, local/'gains.txt')
    controls.extend(adjust(marks))
    rows = [controls[i] for i in idx]
    for b in calc.GAP:
        calc.verify_convex(b)
    ts, ms, qs, fs = [[Q(v,10**6) for v in raw[k]]
                      for k in ('TS', 'MS', 'STEP', 'CORNER')]
    us = [Q(v,10**8) for v in raw['U8']]
    rows.extend(entry(calc,t,q,f,u,i>=len(ts))
                for i,(t,q,f,u) in enumerate(zip(ts+ms,qs,fs,us,strict=True)))
    assert len(rows)==99
    result = calc.evaluate(rows)
    assert result*10**16//1 == 4011813339411000
    return result


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    check(local.parent/'thirds')
