#!/usr/bin/env python3
"""First checker for the lower bound c > 25/64 (Theorem 3). Integers only."""
import json
from pathlib import Path
from verify_paths import (D, P, Z, canonical, check, heights, lower, reverse, upper,
                          windows)
from verify_deletion import removal


def counts(n, a, b):
    # Prefixes under one of the two expansions, suffixes unchanged.
    lo = (0,)+heights(n, a)
    hi = (0,)+heights(n, b)
    width = hi[-1]+1
    suffix = [[0]*(width-1)+[1]]
    for j in range(n, 0, -1):
        col = [v if lo[j] <= t <= hi[j] else 0
               for t, v in enumerate(suffix[-1])] + [0]
        suffix.append([x+y for x, y in zip(col, col[1:])])
    suffix.reverse()
    for ceiling in ((0,)+tuple(x+1 for x in hi[:-1]), (0,)+hi[2:]):
        prefix = [1]+[0]*(width-1)
        seq = [suffix[0][0]]
        for j in range(1, n):
            prefix = [(p+q if lo[j] <= t <= ceiling[j] else 0)
                      for t, (p, q) in enumerate(zip(prefix, [0]+prefix))]
            seq.append(sum(p*q for p, q in zip(prefix, suffix[j])))
        yield seq


def local(h, ends, group, prev):
    a, b = ends
    mask = (1 << h)-1
    gains = [0]*(h-1)
    for x, y in ((a, b), (b ^ mask, a ^ mask)):
        for nums in counts(h, x, y):
            check(nums[0] == len(group), 'initial corridor')
            for j, (u, v) in enumerate(zip(nums, nums[1:])):
                gains[j] += lower(v, u)
    return removal(h, group, prev), gains


def deficit(stats, n, row):
    t, b, _, rate, weights, code, f = row
    (loss, ent, pot, symbols), gains = stats
    a = sum(code[w]*r for w, r in symbols)
    flow = sum(f[j]*r for j, r in pot)
    fixed = 2*(t-rate)*a + 2*rate*loss - b*ent - 2*D*flow
    growth = n*sum(x*y for x, y in zip(gains, weights))
    return P*fixed - (P-rate)*growth


def compute(h, rows):
    pairs = windows(h)
    prev = {v: i for i, v in enumerate(sorted(windows(h-1)))}
    ext = []
    for t, b, q, rate, w, p, f in rows:
        check(all(type(x) is int for x in [t, b, q, rate]+w+p+f), 'integers')
        check(0 <= rate <= P and t >= rate and b >= 0 and q >= 0, 'signs')
        check(len(w) == h-1 and min(w) >= 0 and sum(w) == P, 'weights')
        check(len(p) == 1 << (h-2) and min(p) > 0 and max(p) < P, 'prediction')
        check(len(f) == len(prev), 'potential')
        ext.append([t, b, q, rate, w, [upper(P, v) for x in p for v in (P-x, x)], f])
    best = [0]*len(rows)
    total = 0
    for (a, b), v in pairs.items():
        key = canonical(h, reverse(h, b), reverse(h, a))
        if (a, b) > key:
            continue
        x = local(h, (a, b), v, prev)
        y = local(h, key, pairs[key], prev)
        n = len(v)
        for j, row in enumerate(ext):
            num = deficit(x, n, row) + deficit(y, n, row)
            best[j] = max(best[j], -((-num)//(4*n*P*D)))
        total += 1
    return best, total


def certify(data):
    lines = []
    for h, rows in data['windows']:
        check(type(h) is int and 4 <= h <= 12, 'length')
        limits, total = compute(h, rows)
        for row, q in zip(rows, limits):
            check(row[2] >= q, 'local inequality')
            lines.append(row[:4])
        print('h', h, 'orbits', total, 'lines', len(rows), 'local tests', total*len(rows))
    return lines


def advance(lines, test, parts=100):
    # u = j/s, x = xnum/(s*P), z = y/Z. Both endpoints of the inequality
    # are checked on each segment, after multiplying it by x.
    goal, start, plan = test
    check(type(goal) is int and 64*goal >= 25*Z, 'goal')
    check(type(start) is int and 0 < start < 1000, 'starting point')
    s = 1000*parts
    j = start*parts
    xnum = j*P
    y = (3*s-2*j)*j*Z//(3*s*s)
    for end, i in plan:
        check(type(end) is int and j < end*parts <= s, 'interval')
        check(type(i) is int and 0 <= i < len(lines), 'index')
        t, b, q, rate = lines[i]
        a = t-b
        while j < end*parts:
            xnew = xnum+rate
            check(xnew > a, 'slope')
            base = a*y-q*goal
            first = (base + b*Z*(s-j)*xnum//(s*s*P))//xnum
            last = (base + b*Z*(s-j-1)*xnew//(s*s*P))//(xnew-a)
            y += min(first, last)
            xnum = xnew
            j += 1
    return y


def main():
    data = json.loads(Path(__file__).with_name('lower_bound.json').read_text())
    check(type(data['tests']) is list and len(data['tests']) > 0, 'missing comparison')
    lines = certify(data)
    for test in data['tests']:
        y = advance(lines, test)
        check(y > test[0], 'final value too small')
        print('pieces', len(test[2]), 'final', y, '/', Z, '>', test[0], '/', Z)


if __name__ == '__main__':
    main()
