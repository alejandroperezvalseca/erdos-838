"""Rational lower bounds for binary logarithms, without floating point."""
from fractions import Fraction as F
from functools import lru_cache


def check(test, reason):
    if not test:
        raise ArithmeticError(reason)


@lru_cache(maxsize=16384)
def loglo(x):
    """Lower bound for log2(x), x >= 1, using y/2^96 <= mantissa."""
    x = F(x)
    check(x >= 1, 'domain of the logarithm')
    a, b = x.numerator, x.denominator
    e = a.bit_length() - b.bit_length()
    if a < (b << e):
        e -= 1
    k = (a << 96) // (b << e)
    check(2**96 <= k < 2**97, 'normalization')
    for _ in range(40):
        k = k*k >> 96
        e *= 2
        if k >= 2**97:
            k >>= 1
            e += 1
    return F(e, 2**40)


def entropy(p):
    return sum(w * loglo(1 / w) for w in p if w)
