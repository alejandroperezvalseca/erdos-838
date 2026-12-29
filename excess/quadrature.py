"""Directed integer quadrature at the three values of the cutoff parameter."""
from bisect import bisect_left
from fractions import Fraction


Q = 2 ** 80
D = 2 ** 15
H = 2 ** 32
N = 32
M = 28
S = 2 ** 19 * M
B = 36


def ceil(x, y):
    return -(-x // y)


def grid(start):
    a = [i * start // N for i in range(N)]
    while start < D * H:
        a.extend(start + i * start // N for i in range(N))
        start *= 2
    assert start == D * H
    a.append(start)
    return a


def knots():
    return [0] + [j * 2 ** i for i in range(29) for j in range(M, 2 * M)] + [1024 * S]


def mark(x):
    return ceil(Q * D * (2 * D + 3 * x), 2 * (D + x) ** 2)


def high(v):
    # v/(S*D) = tx
    if not v:
        return Q
    if v >= 80 * S * D:
        return 1
    d = (S * D) << B
    a = ceil(Q * d, d + v)
    for _ in range(B):
        a = ceil(a * a, Q)
    return a


def low(v):
    # v/(2*S*D) = tx at a midpoint
    if not v:
        return Q
    if v >= 160 * S * D:
        return 0
    d = (2 * S * D) << B
    a = Q * (d - v) // d
    for _ in range(B):
        a = a * a // Q
    return a


def widths(a):
    return [a[min(len(a)-1, i+1)] - a[max(0, i-1)] for i in range(len(a))]


def bounds():
    X, Y, ts = grid(D // 1024), grid(D), knots()
    assert (len(X), len(Y), len(ts)) == (1377, 1057, 814)
    assert ts[:2] == [0, M] and ts[-1] == 1024*S
    assert all(0 < (b-a)*M <= a for a, b in zip(ts[1:], ts[2:]))
    wy = widths(Y)
    R = [mark(y) for y in Y]
    assert all(r >= s for r, s in zip(R, R[1:]))
    R.reverse()
    upper = [[144 * 20 * Q ** 4 // H] * len(ts) for _ in range(3)]
    lower = [0] * len(ts)
    for x, wx in zip(X, widths(X)):
        rp = mark(x)
        sw, sr = [0], [0]
        for y, h, rq in zip(reversed(Y), reversed(wy), R):
            c = ceil(Q * wx * h * D, 4 * (D+x) * (D+y) * (D+x+y))
            sw.append(sw[-1] + c)
            sr.append(sr[-1] + c * rq)
        for i, t in enumerate(ts):
            e = high(t * x)
            m = min(5 * e, 4 * (Q - e))
            j = bisect_left(R, ceil(m * Q, 5 * e))
            a0 = 5 * e * (rp * sw[-1] + sr[-1]) + (5 * e - m) * Q * sw[-1]
            d0 = ((Q-rp) * (m * Q * sw[j] - 5 * e * sr[j])
                  + (Q * sw[-1] - sr[-1]) * max(0, m * Q - 5 * e * rp)
                  - 10 * e * Q ** 2 * sw[-1])
            for h in range(3):
                upper[h][i] += 4 * Q * a0 + h * d0
    midy = [(a+b, b-a) for a, b in zip(Y, Y[1:])]
    for a, b in zip(X, X[1:]):
        x = a+b
        w = sum(Q * (b-a) * h * 8 * D //
                ((2*D+x) * (2*D+y) * (2*D+x+y)) for y, h in midy)
        for i, t in enumerate(ts):
            lower[i] += w * low(t * x)
    assert min(lower) > 0
    print("cells", len(X)-1, len(Y)-1, "knots", len(ts))
    for h, row in enumerate(upper):
        worst = max((ceil(10 ** 9 * u, 20 * Q ** 2 * v), i) for i, (u, v) in enumerate(zip(row, lower)))
        print("h, max x 10^9, index, t", h, *worst, Fraction(ts[worst[1]], S))
        print("last x 10^9", ceil(10 ** 9 * row[-1], 20 * Q ** 2 * lower[-1]))
        assert worst == ((1936940416, 198), (1445083833, 395), (969114440, 451))[h]
        assert ceil(10**9*row[-1], 20*Q**2*lower[-1]) == (1935617581, 1435437220, 935256859)[h]
        assert worst[0] <= (1939, 1447, 971)[h] * 10 ** 6


def tail():
    x = Fraction(5, 13)
    loglo = 2 * sum(x ** i / i for i in range(1, 16, 2))
    for h in range(3):
        y = 2 + Fraction(7, 12) - Fraction(h, 2) - Fraction(4, 5) * loglo
        u = y * Fraction(1024, 1022)
        assert u < Fraction((1940, 1448, 972)[h], 1000)
        assert ceil(u.numerator * 10**9, u.denominator) == (1938375059, 1437396586, 936418112)[h]
        print("tail", h, "x 10^9", ceil(u.numerator * 10 ** 9, u.denominator))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    from math import factorial
    h = Fraction(1, 2**19)
    b = Fraction(347, 500)
    assert sum(b**i / factorial(i) for i in range(6)) > 2 and 33*b+1 < 24
    t = 19*b
    assert h*(1+t)/(1-h)+h*t*t/2 < Fraction(1, 3000)
    assert 1939*Fraction(3000, 2999) < 1940
    assert 1939*(1+Fraction(M+1, 4*M**3)) < 1940
    tail()
    bounds()
