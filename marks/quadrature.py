"""Directed integer quadrature for the weighted mean of the marks."""
from bisect import bisect_left
from fractions import Fraction


Q = 2 ** 80
D = 2 ** 14
H = 2 ** 32
N = 32
M = 24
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
    return [0] + [j * 2 ** i for i in range(27) for j in range(M, 2 * M)] + [256 * S]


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
    X, Y, ts = grid(D // 256), grid(D), knots()
    assert (len(X), len(Y), len(ts)) == (1313, 1057, 650)
    assert ts[:2] == [0, M] and ts[-1] == 256*S
    assert all(0 < (b-a)*M <= a for a, b in zip(ts[1:], ts[2:]))
    wy = widths(Y)
    R = [mark(y) for y in Y]
    assert all(r >= s for r, s in zip(R, R[1:]))
    R.reverse()
    upper = [120 * 100 * Q ** 3 // H] * len(ts)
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
            v = max(0, e * (100 * rp + 132 * Q) - 90 * Q * Q)
            j = bisect_left(R, rp - v // (100 * e))
            upper[i] += 100 * e * (rp * sw[j] + sr[-1] - sr[j]) + v * (sw[-1] - sw[j])
    midy = [(a+b, b-a) for a, b in zip(Y, Y[1:])]
    for a, b in zip(X, X[1:]):
        x = a+b
        w = sum(Q * (b-a) * h * 8 * D //
                ((2*D+x) * (2*D+y) * (2*D+x+y)) for y, h in midy)
        for i, t in enumerate(ts):
            lower[i] += w * low(t * x)
    assert min(lower) > 0
    worst = max((ceil(10 ** 9 * u, 100 * Q * v), i) for i, (u, v) in enumerate(zip(upper, lower)))
    assert worst[0] <= 1359000000
    assert worst == (1357136926, 337) and ts[337]*32 == S
    assert ceil(10**9*upper[-1], 100*Q*lower[-1]) == 1340818184
    print("cells", len(X)-1, len(Y)-1, "knots", len(ts))
    print("max x 10^9, index, t", *worst, Fraction(ts[worst[1]], S))
    print("last x 10^9", ceil(10 ** 9 * upper[-1], 100 * Q * lower[-1]))


def tail():
    n = 256
    u = Fraction(1)
    for j in range(1, n+1):
        p = Fraction(j, n)
        r = p * (3-p) / 2
        y = (100 * r + 42) / (100 * r + 222)
        loglo = 2 * sum(y ** i / i for i in range(1, 16, 2))
        u += (r + Fraction(42, 100) - Fraction(9, 10) * loglo) / n
    u *= Fraction(256, 254)
    assert u < Fraction(136, 100)
    assert ceil(u.numerator * 10**9, u.denominator) == 1351940557
    print("tail x 10^9", ceil(u.numerator * 10 ** 9, u.denominator))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    h = Fraction(1, 2**19)
    t = Fraction(133, 10)
    assert h*(1+t)/(1-h)+h*t*t/2 < Fraction(1, 3000)
    assert Fraction(1359, 1000) < Fraction(34, 25)*(1-Fraction(1, 3000))
    assert Fraction(1359, 1000)*(1+Fraction(25, 4*24**3)) < Fraction(34, 25)
    assert 2 * (33 * Fraction(7, 10) + 1) * Fraction(242, 100) < 120
    assert sum(Fraction(1, i*i) for i in range(1, 201)) + Fraction(1, 200) < Fraction(329, 200)
    tail()
    bounds()
