"""An integral bound for the mean mark in the corridor. Exact integers."""
from fractions import Fraction as Q
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Enable assertions")

K = Q(11, 10)
MU = Q(79, 200)
N = 10**24
M = 2**28


def small_log(a, b):
    # Return an integer at most N log(a/b).
    assert 0 < b <= a <= 2*b
    v = (a-b)*N//(a+b)
    y, u = v, 0
    for j in range(1, 30, 2):
        u += 2*y//j
        y = y*v*v//(N*N)
    return u


LOG2 = small_log(2, 1)


def log_bound(r):
    a, b = r.numerator, r.denominator
    assert a >= b > 0
    j = a.bit_length()-b.bit_length()
    if a < (b << j):
        j -= 1
    return Q(j*LOG2 + small_log(a, b << j), N)


def decay(v, upper):
    # (1-v/M)^M <= exp(-v) <= (1+v/M)^(-M).
    a, b = v.numerator, v.denominator*M
    assert 0 <= a <= b
    u = -((-N*b)//(a+b)) if upper else N*(b-a)//b
    for _ in range(28):
        u = -((-u*u)//N) if upper else u*u//N
    return Q(u, N)


def endpoints():
    # 0 <= t <= 1/10000.  Sum of 1/n^2 and the bound on the deficit.
    Z = sum(Q(1, j*j) for j in range(1, 101))+Q(1, 100)
    assert Z < Q(1645, 1000)
    assert 10**4 < (Q(8, 3))**10 and Q(8, 3) < 1+1+Q(1, 2)+Q(1, 6)+Q(1, 24)
    assert 1-(1-MU)*Z > MU*(Q(11, 9999)+Q(50, 10000))
    # t >= 100.  Upper bound on the integrated numerator times t.
    a, b = K-Q(1, 2), K-1
    hi = Q(3, 4)-a*a*(log_bound(K/a)+Q(1, 2))+b*b*(Q(5, 2)+Q(1, 2))
    assert K/b == 11 and 11**2 < Q(8, 3)**5
    assert hi < MU*(1-Q(2, 100))
    print("Both tails verified")


def grid(a, r, b):
    x = [a]
    while x[-1] < b:
        x.append(Q(x[-1]*r*10**12//1, 10**12))
        assert x[-1] > x[-2]
    return x


@lru_cache(maxsize=None)
def full(x):
    return log_bound(1+x)


def numerator(t, x):
    if not x:
        return 3*N//4
    z = decay(t*x, True)
    b = 2*K*(1-z)-1/(1+x)
    if b >= 1:
        return 0
    a = max(b, 0)
    assert b+1/x > 0
    ln = log_bound((1+x)/(1+a*x)) if a else full(x)
    cost = (1-a-(b+1/x)*ln)/(2*x*(1+x))
    return -((-cost*N)//1)


def check():
    endpoints()
    T = grid(Q(1, 10000), Q(103, 100), 100)
    X = [Q(0)]+grid(Q(1, 5000), Q(11, 10), 30000)
    assert numerator(T[0], X[-1]) == 0
    mid = [(x+y)/2 for x, y in zip(X, X[1:])]
    den = [full(x)/(x*(1+x)) for x in mid]
    widths = [(y-x)*10**12 for x, y in zip(X, X[1:])]
    assert all(w.denominator == 1 for w in widths)
    widths = list(map(int, widths))
    worst = (0, 0)
    for i, (l, r) in enumerate(zip(T, T[1:])):
        u = [numerator(l, x) for x in X]
        v = [d*decay(r*x, False)*N//1 for x, d in zip(mid, den)]
        top = sum(w*(a+b) for w, a, b in zip(widths, u, u[1:]))
        bottom = 2*sum(w*c for w, c in zip(widths, v))
        assert 0 < top < MU*bottom
        worst = max(worst, (-((-top*10**9)//bottom), i))
    assert (len(T)-1, len(X)-1, worst) == (468, 199, (392640697, 0))
    print("intervals", len(T)-1, len(X)-1, "upper x 10^9 and index", worst)


if __name__ == "__main__":
    check()
