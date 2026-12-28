"""Corridors of lattice paths and integer logarithms, used by verify_lower.py."""
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from verify_logs import check, loglo

P = 10**9
D = 1 << 40
Z = 10**15


@lru_cache(maxsize=None)
def lower(a, b):
    check(a >= b > 0, 'quotient')
    x = loglo(F(a, b))*D
    check(x.denominator == 1, 'scale')
    return x.numerator


def upper(a, b):
    e = (a//b).bit_length()
    return D*e - lower(b << e, a)


def canonical(k, lo, hi):
    u = (1 << k)-1
    return min((lo, hi), (hi ^ u, lo ^ u))


def heights(k, v):
    return tuple((v >> j).bit_count() for j in reversed(range(k)))


def reverse(k, v):
    return int(format(v, '0%db' % k)[::-1], 2)


def windows(k):
    groups = defaultdict(list)
    for w in range(1 << k):
        groups[w.bit_count()].append((w, heights(k, w)))
    out = {}
    for group in groups.values():
        sub = {w: {t for t, b in group if all(x <= y for x, y in zip(a, b))}
               for w, a in group}
        sup = defaultdict(set)
        for w, v in sub.items():
            for t in v:
                sup[t].add(w)
        for a, _ in group:
            for b in sub[a]:
                if (a, b) == canonical(k, a, b):
                    out[a, b] = tuple(sorted(sub[a] & sup[b]))
    return out
