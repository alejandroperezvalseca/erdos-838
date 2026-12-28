#!/usr/bin/env python3
"""Second checker for the lower bound: explicit word sets and a quadratic comparison."""
from collections import Counter
from fractions import Fraction as Q
from itertools import accumulate
from pathlib import Path
import json
from confirm_paths import (BILLION, K, address, between, flip, log_bound, log_under,
                           need, words)
from confirm_deletion import cost


def enumerate_growth(lo, hi, larger):
    # For each word, record the last position whose bound must be relaxed.
    n = len(lo)
    hist = [[0]*n for _ in range(2)]
    group = set()
    for w, z in larger:
        last = [0, 0]
        for j, v in enumerate(z):
            if v > hi[j]:
                if v > (hi[j-1] if j else 0)+1:
                    last[0] = -1
                elif last[0] >= 0:
                    last[0] = j+1
                if v > hi[j+1]:
                    last[1] = -1
                elif last[1] >= 0:
                    last[1] = j+1
        for counts, place in zip(hist, last):
            if place >= 0:
                counts[place] += 1
        if not last[0]:
            group.add(w)
    return group, [list(accumulate(row)) for row in hist]


def inspect(k, rows):
    small = words(k-1)
    pairs = sorted({address(a,b) for a,x in small.items() for b,y in small.items()
                    if between(x, y)})
    index = {x:i for i, x in enumerate(pairs)}
    lang = words(k)
    codes = []
    for t,b,q,rate,weights,probs,scores in rows:
        need(all(type(v) is int for v in [t,b,q,rate]+weights+probs+scores))
        need(t >= rate >= 0 and b >= 0 and q >= 0 and rate <= BILLION)
        need(len(scores) == len(index))
        need(sum(weights) == BILLION and min(weights) >= 0 and len(weights) == k-1)
        need(len(probs) == 2**(k-2) and 0 < min(probs) <= max(probs) < BILLION)
        code = {}
        for w in lang:
            u = 0
            for i in range(1, k-1):
                u = 2*u + int(w[i-1] != w[i])
            denom = probs[u] if w[-2] != w[-1] else BILLION-probs[u]
            code[w] = log_bound(BILLION, denom)
        codes.append(code)
    results = {}
    above = {a: [(w,z) for w,z in lang.items() if between(x,z)] for a,x in lang.items()}
    for a,x in lang.items():
        for b,y in above[a]:
            group, seq = enumerate_growth(x, y, above[a])
            _, other = enumerate_growth(lang[flip(b)], lang[flip(a)], above[flip(b)])
            n = len(group)
            need(n > 0 and all(r[0] == n for r in seq+other))
            gains = [sum(log_under(r[j+1], r[j]) for r in seq+other) for j in range(k-1)]
            c = cost(k, group) if any(r[3] for r in rows) else 0
            ent = 0
            face = Counter()
            for pos in (0, -1):
                for bit in (0, 1):
                    sample = [w[1:] if pos == 0 else w[:-1]
                              for w in group if w[pos] == bit]
                    if sample:
                        ent += len(sample)*log_under(n, len(sample))
                        key = address(min(sample), max(sample))
                        face[index[key]] += len(sample)*(1 if pos == 0 else -1)
            scores = []
            for (t, beta, q, rate, weight, _, f), code in zip(rows, codes):
                v = 2*K*(n*q+sum(f[i]*r for i, r in face.items())) + beta*ent
                v -= 2*(t-rate)*sum(code[w] for w in group)+2*rate*c
                growth = n*sum(u*v for u,v in zip(weight, gains))
                scores.append(v*BILLION+(BILLION-rate)*growth)
            results[a,b] = scores
    for (a,b), point in results.items():
        opposite = results[b[::-1], a[::-1]]
        need(all(p+q >= 0 for p,q in zip(point, opposite)))
    print('corridors', len(results), 'inequalities', len(results)*len(rows))


def quadratic(lines, target, start, plan):
    h = Q(1, 1000)
    x = u = h*start
    z = x-Q(2, 3)*x*x
    for end, i in plan:
        need(type(i) is int and 0 <= i < len(lines))
        need(type(end) is int and u < end*h <= 1)
        tau, b, q, r = [Q(t,BILLION) for t in lines[i][:4]]
        a = tau-b
        while u < end*h:
            first = (a*z-q*target)/x+b*(1-u)
            coeff = (a-r)*first+b*((1-u)*r-x)
            denom = 2*x-h*(a-2*r)
            need(denom > 0)
            second = min(coeff/(2*x), (coeff-b*r*h)/denom)
            # The difference of the two sides, after multiplying by x, vanishes at
            # the start and has nonnegative initial slope and final value.
            need(2*x*second <= coeff and denom*second <= coeff-b*r*h)
            z = (10**18*(z+h*first+h*h*second)//1)*Q(1,10**18)
            x += r*h
            u += h
    return z


def main():
    data = json.loads(Path(__file__).with_name('lower_bound.json').read_text())
    need(isinstance(data['tests'], list) and bool(data['tests']))
    lines = []
    for k, rows in data['windows']:
        need(type(k) is int and 4 <= k <= 12)
        inspect(k, rows)
        lines.extend(rows)
    for goal, first, plan in data['tests']:
        need(type(goal) is int and type(first) is int and 0 < first < 1000)
        target = Q(goal, 10**15)
        need(target >= Q(25, 64))
        z = quadratic(lines, target, first, plan)
        need(z > target)
        print('pieces',len(plan),'final value',z,'>',target)


if __name__ == '__main__':
    main()
