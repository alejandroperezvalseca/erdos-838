"""Explicit binary words and corridors, used by confirm_lower.py."""
from itertools import accumulate, product
from confirm_logs import K, log_under, need

BILLION = 10**9


def words(n):
    return {w: tuple(accumulate(w)) for w in product((0, 1), repeat=n)}


def between(a, b):
    return a[-1] == b[-1] and all(x <= y for x, y in zip(a, b))


def flip(w):
    return tuple(1-i for i in w)


def address(x, y):
    return min((x, y), (flip(y), flip(x)))


def log_bound(a, b):
    u = a.bit_length()
    return K*u - log_under(b << u, a)
