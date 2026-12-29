"""A second mesh for the mean inequality. Integer bounds and rational sums."""
from fractions import Fraction as Q
from functools import lru_cache

S = 10**30
GRID = 10**9
K = Q(11, 10)
MU = Q(79, 200)


def check(ok):
    if not ok:
        raise ArithmeticError('Uncertified bound')


def up(a, b):
    return -(-a // b)


def points(first, step, last):
    a = [first]
    while a[-1] < last:
        a.append(a[-1]+up(a[-1], step))
    return a


def small_log(a, b):
    # log(a/b) = sum (1-b/a)^i / i, dropping the positive tail.
    check(b <= a <= 2*b)
    power, total = S, 0
    for i in range(1, 81):
        power = power*(a-b)//a
        total += power//i
    return total


LN2 = small_log(2, 1)


def log_down(q):
    a, b = q.numerator, q.denominator
    j = 0
    while 2*b <= a:
        b *= 2
        j += 1
    return Q(j*LN2+small_log(a, b), S)


def exponential(a, b):
    # Return integer bounds on S exp(-a/b).
    check(a >= 0 and b > 0)
    if a >= 64*b:
        return 0, up(S, 2**64)
    # First enclose exp(a/(128 b)). The tail is at most twice term 15.
    b *= 128
    lower = upper = lo = hi = S
    for i in range(1, 15):
        lo = lo*a//(i*b)
        hi = up(hi*a, i*b)
        lower += lo
        upper += hi
    upper += 2*up(hi*a, 15*b)
    lower, upper = S*S//upper, up(S*S, lower)
    for _ in range(7):
        lower = lower*lower//S
        upper = up(upper*upper, S)
    return lower, upper


def numerator(t, u):
    if not u:
        return 3*S//4
    x = Q(u, GRID)
    v = Q(exponential(t*u, GRID**2)[1], S)
    h = 2*K*(1-v)-1/(1+x)
    if h >= 1:
        return 0
    j = max(0, h)
    check(h+1/x > 0)
    bound = (1-j-(h+1/x)*log_down((1+x)/(1+j*x)))/(2*x*(1+x))
    check(bound >= 0)
    return up(bound.numerator*S, bound.denominator)


@lru_cache(None)
def kernel(u):
    x = Q(u, 2*GRID)
    return int(S*log_down(1+x)/(x*(1+x)))


def denominator(t, u):
    return kernel(u)*exponential(t*u, 2*GRID**2)[0]//S


def tails():
    zeta = sum(Q(1, i*i) for i in range(1, 201))+Q(1, 200)
    check(Q(8, 3)**10 > 10000 and Q(8, 3)**5 > 121)
    check((1-MU)*zeta+MU*(Q(11, 9999)+Q(1, 200)) < 1)
    check(Q(3, 4)-Q(9, 25)*(log_down(Q(11, 6))+Q(1, 2))
          + Q(3, 100) < MU*Q(98, 100))


def main():
    tails()
    ts = points(GRID//10000, 40, 100*GRID)
    xs = [0]+points(GRID//10000, 12, 30000*GRID)
    check(numerator(ts[0], xs[-1]) == 0)
    worst = (0, 0)
    for i, (t, r) in enumerate(zip(ts, ts[1:])):
        total = base = 0
        left = numerator(t, 0)
        for u, w in zip(xs, xs[1:]):
            right = numerator(t, w)
            total += (w-u)*(left+right)
            base += 2*(w-u)*denominator(r, u+w)
            left = right
        check(base > 0 and total*MU.denominator < base*MU.numerator)
        worst = max(worst, (Q(total, base), i))
    value, idx = worst
    print(len(ts)-1, len(xs)-1, 'upper x 10^9 and index',
          up(value.numerator*10**9, value.denominator), idx)


if __name__ == '__main__':
    main()
