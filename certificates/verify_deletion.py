"""Local cost of deleting separated letters. Integers only."""
from collections import Counter
from functools import lru_cache
from math import lcm
from verify_paths import canonical, check, lower, upper


@lru_cache(maxsize=None)
def curvature(k):
    # Second difference of x log x, rounded up in units of 1/D.
    pos = (k+1)*upper(k+1, 1)
    if k > 1:
        pos += (k-1)*upper(k-1, 1)
    return pos-2*k*lower(k, 1)


def removal(k, words, prev):
    # (1) Upper bound for the cost of sliding to the right.
    members = set(words)
    whole = (1 << k)-1
    half = 1 << (k-1)
    span = lcm(*range(1, k+1))
    steps = 0
    anchors = [[], []]
    count = Counter()
    flow = Counter()
    start = [[], []]
    end = [[], []]
    for w in words:
        a = w//half
        start[a].append(w % half)
        end[w % 2].append(w >> 1)
        count[(w ^ (w >> 1)) & (half-1)] += 1
        for j in range(1, k):
            flag = half >> j
            if (w & flag != 0) == a or w ^ half ^ flag not in members:
                break
            steps += curvature(j)
        if w in (0, whole):
            steps += curvature(k)
        # (2) Third occurrence of the first letter, when there are four.
        locations = [i for i in range(k) if ((w >> i) & 1) == a][::-1]
        if len(locations) >= 4:
            i = locations[2]
            # Delete bit i and reinsert it between the second and the fourth.
            cut = ((w >> (i+1)) << i) | (w & ((1 << i)-1))
            options = 0
            for j in range(locations[3]+1, locations[1]):
                z = ((cut >> j) << (j+1)) | (a << j) | (cut & ((1 << j)-1))
                options += int(z in members)
            check(1 <= options <= k, 'fiber size')
            anchors[a].append(options)
    saving = 0
    for ds in anchors:
        if ds:
            num = sum(span//d for d in ds)
            saving += sum(lower(d, 1) for d in ds)
            saving -= len(ds)*upper(len(ds)*span, num)
    entropy = 0
    for side, sign in ((start, 1), (end, -1)):
        for v in side:
            if v:
                field = prev[canonical(k-1, min(v), max(v))]
                flow[field] += sign*len(v)
                entropy += len(v)*lower(len(words), len(v))
    return steps-saving, entropy, tuple(flow.items()), tuple(count.items())
