"""Upper and lower sums on a different grid, with two positive parts."""
from bisect import bisect_right
from fractions import Fraction as F

Q = 1 << 92
N = 36
D = 512*N
H = 1 << 32
A = 25 << 19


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


def score(a, x, mark_x, marks, sums, moments):
    e = exponential(a*x, True)
    split = bisect_right(marks, mark_x)
    # First integrate E max(P,R). The two prefix arrays start at zero.
    total = 50*e*(mark_x*sums[split]+moments[-1]-moments[split])
    # Now add [E(min(P,R)+K)-K1]_+ wherever it is positive.
    offset = 66*Q*e-45*Q*Q
    top = 50*e*mark_x+offset
    if top > 0:
        k = bisect_right(marks, (-offset)//(50*e))
        require(k <= split)
        total += top*(sums[-1]-sums[split])
        total += 50*e*(moments[split]-moments[k])+offset*(sums[split]-sums[k])
    return total


def limits():
    u = F(1, 2**19)
    t = 19*F(7, 10)
    loss = u*(1+t)/(1-u)+u*t*t/2
    cap = F(1359, 1000)
    require(loss < F(1, 3000) and cap < F(34, 25)*(1-loss))
    require(cap*(1+F(26, 4*25**3)) < F(34, 25))
    # A finer right sum and more terms in the odd log series.
    tail = F(1)
    for i in range(1, 513):
        q = F(i, 512)
        v = q*(3-q)/2+F(21, 50)
        y = v/(v+F(9, 5))
        log = 2*sum(y**k/k for k in range(1, 22, 2))
        tail += (v-F(9, 10)*log)/512
    bound = tail*128/127
    require(bound < F(34, 25))
    print("tail x 10^9", -(-bound*10**9//1))


def main():
    limits()
    knots = [0]+[(25+i) << j for j in range(27) for i in range(25)]+[256*A]
    require(len(knots) == 677 and knots[1]*2**19 == A)
    require(all(b-a <= F(a, 25) for a, b in edges(knots[1:])))
    xs, ys = axis(D//256), axis(D)
    print("cells", len(xs)-1, len(ys)-1, "knots", len(knots))
    yz = [((a+b)//2, b-a) for a, b in edges(ys)]
    yr = list(trapezoid(ys))[::-1]
    marks = [mark(y) for y, _ in yr]
    require(marks == sorted(marks))
    lower = [0]*len(knots)
    upper = [120*50*Q**3//H]*len(knots)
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
            upper[i] += score(a, x, p, marks, sums, moments)
    ratios = []
    for b, z in zip(upper, lower):
        require(0 < 1000*b <= 1359*50*Q*z)
        ratios.append(-(-10**9*b//(50*Q*z)))
    j = ratios.index(max(ratios))
    print("max x 10^9, index, a", ratios[j], j, F(knots[j], A))
    print("last x 10^9", ratios[-1])
    require((ratios[j], j, ratios[-1]) == (1357020848, 350, 1340630986))


if __name__ == "__main__":
    main()
