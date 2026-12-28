#!/usr/bin/env python3
"""Independent check of the evaluation in Section 10.

Written from the text of the proof only. Usage:  python3 check_constant.py

Computes a two-sided enclosure of the right side of (36) for the partition and
the pairs (theta, sigma) of the text. The pairs themselves are the subject of
check_growth.py, and both programs take them from the same list.

Logarithms and exponentials are enclosed by their series with explicit remainder
bounds, in rational arithmetic rounded outwards to multiples of 2^-256. Every
power t^alpha is then confirmed in a second way, by comparing integers.
"""
import sys
from fractions import Fraction as Fr

from check_growth import ROWS, Reject, need

CUTS = [Fr(3831, 10000), Fr(5875, 10000), Fr(7124, 10000), Fr(8465, 10000)]
CLAIM = Fr(3914261763380, 10**13)
TARGET = Fr(391426, 10**6)
UNIT = 1 << 256


def down(x):
    return Fr(x.numerator * UNIT // x.denominator, UNIT)


def up(x):
    return -down(-x)


def ln(x):
    """Enclosure of ln x for rational 1 < x <= 3.

    ln x = 2 sum z^(2n+1)/(2n+1) with z = (x-1)/(x+1) <= 1/2. After the terms
    n < N the remainder is positive and at most the next term over 1 - z^2.
    """
    need(1 < x <= 3, "argument of ln")
    z = (x - 1) / (x + 1)
    lo = hi = Fr(0)
    plo, phi = down(z), up(z)
    square_lo, square_hi = down(z * z), up(z * z)
    for n in range(130):
        lo += down(plo / (2 * n + 1))
        hi += up(phi / (2 * n + 1))
        plo, phi = down(plo * square_lo), up(phi * square_hi)
    hi += up(phi / 261 / (1 - square_hi))
    return 2 * lo, 2 * hi


def exp(lo, hi):
    """Enclosure of [e^lo, e^hi] for 0 <= lo <= hi <= 1.

    After the terms n < N the remainder is positive and at most 2 x^N / N!.
    """
    need(0 <= lo <= hi <= 1, "argument of exp")
    low = high = Fr(0)
    tlo = thi = Fr(1)
    for n in range(1, 70):
        low, high = low + tlo, high + thi
        tlo, thi = down(tlo * lo / n), up(thi * hi / n)
    return low, high + 2 * thi


def power(t, alpha):
    """Enclosure of t^alpha for t > 1 and 0 < alpha <= 1."""
    llo, lhi = ln(t)
    lo, hi = exp(down(alpha * llo), up(alpha * lhi))
    # Second proof, with integers only: z^j < t^i < Z^j for alpha = i/j and
    # rationals z < Z that are slightly outside the enclosure.
    i, j = alpha.numerator, alpha.denominator
    unit = 1 << 80
    a = lo.numerator * unit // lo.denominator - 1
    b = -(-hi.numerator * unit // hi.denominator) + 1
    n, d = t.numerator, t.denominator
    need(unit < a and a**j * d**i < n**i * unit**j, "lower bound of a power")
    need(n**i * unit**j < b**j * d**i, "upper bound of a power")
    return lo, hi


def enclosure(cuts=CUTS, pairs=None):
    """Enclosure of (36)."""
    if pairs is None:
        pairs = [(theta, sigma) for _, theta, sigma, *_ in ROWS]
    need(len(cuts) == len(pairs) + 1, "number of intervals")
    need(0 < cuts[0] and cuts[-1] < 1
         and all(a < b for a, b in zip(cuts, cuts[1:])), "partition")
    need(all(theta > 1 and sigma >= 0 for theta, sigma in pairs), "pairs")
    l2 = ln(Fr(2))
    d0 = cuts[0]
    # W = u^2/d0 and K = u/d0 on [0,d0].
    W, K, area = [d0, d0], [Fr(1), Fr(1)], [d0 * d0 / 3] * 2
    for a, b, (theta, sigma) in zip(cuts, cuts[1:], pairs):
        # W(u) = W(a) (u/a)^theta, integrated in closed form.
        alpha, t = theta - 1, b / a
        x = power(t, alpha)
        for side in (0, 1):
            rnd = (down, up)[side]
            area[side] = rnd(area[side] + a * W[side]
                             * (t * t * x[side] - 1) / (theta + 1))
            K[side] = rnd(K[side] + W[side] / a * (x[side] - 1)
                          * (1 + sigma / alpha / l2[1 - side]))
            W[side] = rnd(W[side] * t * x[side])
    e0 = cuts[-1]
    return tuple((down, up)[s]((area[s] + (1 - e0) * W[s]) / K[1 - s])
                 for s in (0, 1))


def decimal(x, digits):
    n = x.numerator * 10**digits // x.denominator
    return "0." + str(n).zfill(digits)


def main():
    try:
        lo, hi = enclosure()
        need(hi - lo < Fr(1, 10**60), "enclosure too wide")
        need(lo > CLAIM > TARGET, "the stated value is not a lower bound")
        need(int(lo * 10**13) == CLAIM * 10**13, "last stated digit")
    except Reject as problem:
        print("REJECTED:", repr(problem))
        return 1
    print("right side of (36) =", decimal(lo, 40) + "...")
    print("lower bound times 10^13, rounded down:", int(lo * 10**13))
    print("Section 10: c >= 0.3914261763380 > 0.391426, given Lemma 6 and (36).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
