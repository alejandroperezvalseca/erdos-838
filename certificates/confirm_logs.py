"""Rational lower bounds for binary logarithms from a positive series."""
from fractions import Fraction
from functools import lru_cache

K = 1 << 84
M = 22
# ln(2) = 2 atanh(1/3).
LOG2_UP = sum(Fraction(2, (2*i+1)*3**(2*i+1)) for i in range(M))
LOG2_UP += Fraction(9,4*(2*M+1)*3**(2*M+1))


def need(x):
    if not x:
        raise ArithmeticError('The certificate fails the second check.')


@lru_cache(maxsize=40000)
def log_under(a,b=1):
    """Integer lower bound, scaled by K. Use the positive atanh series."""
    need(a >= b > 0)
    k = (a//b).bit_length()-1
    n = b << k
    t = K*(a-n)//(a+n)
    ratio = t*t//K
    lo = 0
    for i in range(M):
        lo += 2*t//(2*i+1)
        t = t*ratio//K
    return K*k + lo*LOG2_UP.denominator//LOG2_UP.numerator
