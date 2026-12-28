"""Deletion costs from classes of explicit words."""
from collections import Counter
from confirm_paths import log_bound, log_under


def marginal(k):
    if not k:
        return 0
    return (k+1)*log_bound(k+1, 1)-k*log_under(k)


def cost(k, wordset):
    # The sum of second differences telescopes to a single first difference.
    total = 0
    for w in wordset:
        if w.count(w[0]) == k:
            total += marginal(k) - k*log_under(k) + (k-1)*log_bound(k-1, 1)
        else:
            v = w
            for i in range(1, k):
                if v[i] == v[i-1]:
                    break
                v = v[:i-1]+(v[i], v[i-1])+v[i+1:]
                if v not in wordset:
                    break
            else:
                i = k
            total += marginal(i-1)
    # The sum of 1/d over an anchored class is its number of distinct images.
    for a in (0, 1):
        m = Counter()
        for w in wordset:
            if w[0] == a and w.count(a) >= 4:
                cut = w.index(a, w.index(a, 1)+1)
                m[w[:cut]+w[cut+1:]] += 1
        if m:
            total += m.total()*log_bound(m.total(), len(m))
            total -= sum(v*log_under(v) for v in m.values())
    return total
