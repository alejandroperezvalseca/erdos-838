"""Upper and lower sums on a different grid, using the two endpoint functions."""
from bisect import bisect_right
from fractions import Fraction as F

Q = 1 << 92
N = 36
D = 2048*N
H = 1 << 32
A = 29 << 19


def require(ok):
    if not ok:
        raise ArithmeticError("failed mark inequality")


def axis(first):
    step = first//N
    out = list(range(0, first, step))
    while first < H*D:
        out.extend(range(first, 2*first, first//N))
        first *= 2
    require(first == H*D and all(x % 2 == 0 for x in out))
    return out+[first]


def mark(x):
    return -(-(D*(2*D+3*x)*Q)//(2*(D+x)**2))


def exponential(ax, high):
    # Taylor at -u/4096 through degree four or three, then square.
    if ax >= 96*A*D:
        return int(high)
    b = 4096*A*D
    num = 4*b*(6*b**3-6*ax*b*b+3*ax*ax*b-ax**3)
    den = 24*b**4
    if high:
        num += ax**4
    pad = Q-1 if high else 0
    e = (num*Q+(den-1 if high else 0))//den
    for _ in range(12):
        e = (e*e+pad) >> 92
    return e


def edges(points):
    return zip(points, points[1:])


def trapezoid(points):
    for i, t in enumerate(points):
        yield t, points[min(i+1, len(points)-1)]-points[max(0, i-1)]


def score(e, u, marks, sums, moments):
    # The endpoint functions at z=0 and z=1/2 in units of 1/(10 Q^4).
    mass, mean = sums[-1], moments[-1]
    m = min(5*e, 4*(Q-e))
    zero = 2*Q*(5*e*((u+Q)*mass+mean)-m*Q*mass)
    if 5*e == m:
        return zero, 10*e*u*mean
    # Sum (m/5 - e v)_+ by first taking its signed sum over all
    # vertices, then adding back the negative part above the split.
    k = bisect_right(marks, m*Q//(5*e))
    excess = m*Q*mass-5*e*mean
    excess += 5*e*(mean-moments[k])-m*Q*(mass-sums[k])
    half = zero-10*e*Q*Q*mass+(Q-u)*excess+max(m*Q-5*e*u, 0)*(Q*mass-mean)
    return zero, half


def limits():
    from math import factorial
    u, log2 = F(1, 2**19), F(347, 500)
    require(sum(log2**j/factorial(j) for j in range(6)) > 2)
    require(6*(33*log2+1) < 144)
    t = 19*log2
    require(u*(1+t)/(1-u)+u*t*t/2 < F(1, 3000))
    log = 2*sum(F(5, 13)**k/k for k in range(1, 22, 2))
    for j, target in enumerate((1940, 1448, 972)):
        cap = F(target-1, 1000)
        require(cap*3000/2999 < F(target, 1000))
        require(cap*(1+F(30, 4*29**3)) < F(target, 1000))
        tail = (F(31, 12)-F(j, 2)-4*log/5)*512/511
        require(tail < F(target, 1000))
        print("tail", F(j, 4), "x 10^9", -(-tail*10**9//1))


def main():
    limits()
    knots = [0]+[(29+i) << j for j in range(29) for i in range(29)]+[1024*A]
    require(len(knots) == 843 and knots[1]*2**19 == A)
    require(all(b-a <= F(a, 29) for a, b in edges(knots[1:])))
    xs, ys = axis(D//1024), axis(D)
    print("cells", len(xs)-1, len(ys)-1, "knots", len(knots))
    yz = [((a+b)//2, b-a) for a, b in edges(ys)]
    yr = list(trapezoid(ys))[::-1]
    marks = [mark(y) for y, _ in yr]
    require(marks == sorted(marks))
    lower = [0]*len(knots)
    upper = [[144*20*Q**4//H]*len(knots) for _ in range(3)]
    for l, r in edges(xs):
        x = (l+r)//2
        w = sum((r-l)*dy*D*Q//((D+x)*(D+y)*(D+x+y)) for y, dy in yz)
        for i, a in enumerate(knots):
            lower[i] += w*exponential(a*x, False)
    for x, dx in trapezoid(xs):
        sums, moments = [0], [0]
        for (y, dy), m in zip(yr, marks):
            mass = -(-(dx*dy*D*Q)//(4*(D+x)*(D+y)*(D+x+y)))
            sums.append(sums[-1]+mass)
            moments.append(moments[-1]+mass*m)
        p = mark(x)
        for i, a in enumerate(knots):
            lo, hi = score(exponential(a*x, True), p, marks, sums, moments)
            upper[0][i] += 2*lo
            upper[1][i] += lo+hi
            upper[2][i] += 2*hi
    for j, cap in enumerate((1939, 1447, 971)):
        ratios = []
        for b, z in zip(upper[j], lower):
            require(0 < 1000*b <= cap*20*Q**2*z)
            ratios.append(-(-10**9*b//(20*Q**2*z)))
        i = ratios.index(max(ratios))
        print("z, max x 10^9, index, t, last", F(j, 4), ratios[i], i, F(knots[i], A), ratios[-1])


if __name__ == "__main__":
    main()
