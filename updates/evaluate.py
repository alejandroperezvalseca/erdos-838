"""Re-evaluate the five intervals of the supplement, Section 14, using integers.

The fourth row and all six knots change. The energy estimates are
justified separately in the note. Run with Python 3.9 or later.
"""
from fractions import Fraction as Q

SCALE = 10**23
KNOTS = [Q(t, 10**12) for t in (384851315781, 590173790123, 715648891795, 721006739045, 802827457964, 819617795544)]
# Exponent m, widening a, sigma, lower numerator for the rational power.
ROWS = [
    (Q(14001, 20000), 0, Q(77950485925286167, 3000000000000000000), 134893226985284649639097),
    (Q(8001, 20000), 0, Q(5331998405564551, 60000000000000000), 108017027014201381267826),
    (Q(2001, 20000), 0, Q(183741979280013399, 1000000000000000000), 100074653265195158674450),
    (Q(2494, 10015), Q(1730, 2003), 0, 102712967282269032015910),
    (Q(1, 5), Q(7, 4), 0, 100414824214016081752769),
]


def evaluate():
    if len(ROWS) != 5 or len(KNOTS) != 6 or not 0 < KNOTS[0] < KNOTS[-1] < 1:
        raise ValueError("Invalid partition")
    log_lo = 2 * sum(Q(1, j * 3**j) for j in range(1, 60, 2))
    u = w_lo = w_hi = KNOTS[0]
    integral_lo, h_hi = u*u/3, Q(0)
    for x, y, (m, a, sigma, k) in zip(KNOTS, KNOTS[1:], ROWS):
        if not (x < y and m > 0 and a >= 0 and sigma >= 0 and k > SCALE):
            raise ValueError("Invalid row")
        v = y/x
        i, j = m.numerator, m.denominator
        left = k**j * v.denominator**i
        middle = SCALE**j * v.numerator**i
        right = (k+1)**j * v.denominator**i
        if not left <= middle < right:
            raise ArithmeticError("Power enclosure failed")
        r_lo, r_hi = Q(k, SCALE), Q(k+1, SCALE)
        u += (1+a)*(y-x)
        integral_lo += (1+a)*w_lo*x*(v*v*r_lo-1)/(2+m)
        h_hi += sigma*w_hi*(r_hi-1)/(m*x*log_lo)
        w_lo *= v*r_lo
        w_hi *= v*r_hi
    if not u == Q(1842098619006797, 2003000000000000) < 1:
        raise ArithmeticError("Final endpoint")
    lower = (integral_lo + (1-u)*w_lo) / (h_hi + w_hi/KNOTS[-1])
    target = 39504034506101266040
    if not target < lower * 10**20 < target + 1:
        raise ArithmeticError("Final enclosure")
    print("Final u =", u)
    print("Lower quotient times 10^20 rounded down =", target)
    return lower


if __name__ == "__main__":
    evaluate()
