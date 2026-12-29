"""Four one-variable quadratics. All comparisons use integers or fractions."""
from fractions import Fraction as F
from functools import cache
from pathlib import Path
import json
from hashlib import sha256
from math import factorial

N, K, M = 48, 48, 32
D, H, S = N*1024, 2**32, M*2**22
Q, R = 2**64, 10**6
CUTS = [0, 2, 3, 5, 7, 9, 11, 13, 16, 19, 22, 25, 29, 33, 37, 42,
        48, 54, 62, 70, 80, 92, 106, 122, 144, 172, 208, 260, 336, 464, 720, 1488]
MARKS = [F(N, N+j) for j in CUTS]+[F(0)]
BINS = len(CUTS)
BITS = 132


def ceil(x, y):
    return -(-x//y)


def ceil_scaled(x, unit):
    return ceil(x.numerator*unit, x.denominator)


def params():
    path = Path(__file__).with_name("rows.json")
    raw = path.read_bytes()
    assert sha256(raw).hexdigest() == "0b0aec29e979a8a777b316b2f47b312f497607e511285c32fb71935cc5675ea4"
    data = json.loads(raw)
    assert len(data) == 13
    assert len(data) == len(set(b[0] for b in data)) and data == sorted(data)
    for row in data:
        assert len(row) == 10 and all(type(x) is int for x in row)
        assert 0 < row[0] <= 65
    return data


def controls(row):
    beta = row[0]*R//100
    m = R-beta
    ends = []
    cost = F(0)
    for left, right in zip(MARKS, MARKS[1:]):
        p = (left+right)/2

        def poly(i):
            return (row[i]+row[i+1]*p+row[i+2]*p*p)/10**5

        a0, d0, c0 = beta*poly(1), poly(4), R*poly(7)
        assert d0 > 0
        a, A, c = round(a0), round(a0/d0), round(c0)
        assert a > 0 and A > 0 and 0 <= c <= m
        assert A*(2-right) <= R and 3*A <= 2*R
        assert 3*A*(2*(m-c)+a) <= 2*R*R
        cost += (left-right)*a*A/(2*R*R)
        ends.extend((v.numerator, v.denominator, a, A, c) for v in (left, right))
    return m, ends, ceil_scaled(cost, 10**14)


def parabola(base, slope, curvature):
    # Lower bound for min(base - slope*t + curvature*t*t/2), 0 <= t <= 1.
    if slope <= 0:
        return base
    if slope >= curvature:
        return base-slope+curvature//2
    return base-ceil(slope*slope, 2*curvature)


def vertex(X, Y, m):
    # V(p,q,j/K) in units 1/Q, by excess. The two endpoints of a
    # discontinuity use their respective one-sided controls.
    p, P, a, A, c = X
    q, T, b, B, f = Y
    d = P*T-(P-p)*(T-q)
    unit = 2*K*P*T*R**3
    target = 2*P*T*R**2*m+(p*T+q*P)*R**3//2
    guard = 2*P*T*R**2*(m-max(c, f))
    edges = []
    for first, second, vertical in ((X, Y, True), (Y, X, False)):
        u, U, ax, cap, cx = first
        v, W, ay, end, cy = second
        for z in (0, end):
            L = (U-u)*W*R+d*z
            z0 = W*R-(W-v)*z
            w = z*(2*(m-cy)+ay)
            fixed = 0 if z else ay
            # Twice PQ R^3 times P on the edge is affine in E.
            def triple(e):
                h = (1-e)*c-e*(R-m)
                h += e*ax+fixed if vertical else ax+e*fixed
                t = e if vertical else 1
                val = U*R*(2*z0*h+e*(W-v)*w)
                s = 2*cap*L*(h-e*(m-cx+ax))+2*U*R*z0*t*ax-e*d*cap*w
                g = 2*cap*L*ax*(2*t-e)
                return val, s, g
            v0, s0, g0 = triple(0)
            v1, s1, g1 = triple(1)
            assert min(g0, g1) >= 0
            edges.append((K*v0, K*s0, K*g0, v1-v0, s1-s0, g1-g0))
    values = [0]
    for j in range(1, K+1):
        lo = j*guard
        for v, s, g, dv, ds, dg in edges:
            lo = min(lo, parabola(v+j*dv, s+j*ds, g+j*dg))
        y = ceil(Q*(j*target-lo), unit)
        assert 0 <= y <= 2*Q
        values.append(y)
    return values


def grid(start):
    out = [i*start//N for i in range(N)]
    while start < D*H:
        out.extend(start+i*start//N for i in range(N))
        start *= 2
    assert start == D*H
    out.append(start)
    assert set(1024*i for i in CUTS) <= set(out)
    return out


def nodes(positions):
    # Width equals twice the trapezoidal weight. At each control
    # boundary the left and right terms are returned separately.
    cuts = [1024*k for k in CUTS]+[D*H]
    for i, (a, b) in enumerate(zip(cuts, cuts[1:])):
        start, stop = positions.index(a), positions.index(b)
        for j in range(start, stop+1):
            x = positions[j]
            width = positions[min(j+1, stop)]-positions[max(j-1, start)]
            # Left endpoint's barycentric weight, linear in the mark.
            h, k = D+a, D+x
            if i+1 < BINS:
                h *= b-x
                k *= b-a
            assert 0 <= h <= k
            yield x, width, 2*i, h, k


def points():
    return [0]+[j*2**i for i in range(32) for j in range(M, 2*M)]+[1024*S]


@cache
def high(t):
    # exp(-t/(S D)) in units 1/Q
    if t >= 64*S*D:
        return 1
    d = (S*D) << 32
    a = ceil(Q*d, d+t)
    for _ in range(32):
        a = ceil(a*a, Q)
    return a


@cache
def low(t):
    # exp(-t/(2 S D)) at a midpoint
    if t >= 128*S*D:
        return 0
    d = (2*S*D) << 32
    a = Q*(d-t)//d
    for _ in range(32):
        a = a*a//Q
    return a


def weights(X, Y):
    ydata = list(nodes(Y))
    for x, wx, j, h, k in nodes(X):
        row = [0]*(2*BINS)
        for y, wy, i, r, s in ydata:
            num = Q*wx*wy*D
            den = 4*(D+x)*(D+y)*(D+x+y)*s
            row[i] += ceil(num*r, den)
            row[i+1] += ceil(num*(s-r), den)
        left = [ceil(w*h, k) for w in row]
        right = [ceil(w*(k-h), k) for w in row]
        assert sum(left)+sum(right) <= 2*Q
        yield x, j, left, right


def lower(X, Y, ts):
    midy = [(a+b, b-a) for a, b in zip(Y, Y[1:])]
    z = [0]*len(ts)
    pq = [0]*len(ts)
    for l, r in zip(X, X[1:]):
        x = l+r
        v = w = 0
        for y, h in midy:
            num = Q*8*D*(r-l)*h
            den = (2*D+x)*(2*D+y)*(2*D+x+y)
            v += num//den
            w += num*2*D*(4*D+x+y)//(den*(2*D+x)*(2*D+y))
        for i, t in enumerate(ts):
            e = low(t*x)
            z[i] += e*v
            pq[i] += e*w
    return z, pq


def pack(values):
    # The weighted sum cannot carry. A digit is <= 2Q and the sum of
    # the nonnegative integer weights per x is <= 2Q.
    assert 4*Q**2 < 2**BITS
    return sum(v << (BITS*j) for j, v in enumerate(values))


def interpolate(values, e):
    j = min(K-1, e*K//Q)
    t = e*K-j*Q
    return (Q-t)*values[j]+t*values[j+1]


def upper(matrix, ts, table):
    packed = [[pack(v) for v in r] for r in matrix]
    out = [72*Q**3//H]*len(ts)
    mask = (1 << BITS)-1
    for x, j, left, right in table:
        tot = sum(w*y for w, y in zip(left, packed[j]))
        tot += sum(w*y for w, y in zip(right, packed[j+1]))
        vs = [(tot >> (BITS*i)) & mask for i in range(K+1)]
        for i, t in enumerate(ts):
            out[i] += interpolate(vs, high(t*x))
    return out


def tail(row, m):
    # Upper bound in the first bin p~1, after the substitution v=t*x.
    assert F(CUTS[1], N)*1024 >= 24
    values = [0]*(K+1)
    for i, (l, r) in enumerate(zip(MARKS, MARKS[1:])):
        w = ceil_scaled((l-r)/2, Q)
        for j in range(K+1):
            values[j] += w*(row[2*i][j]+row[2*i+1][j])
    total = sum((1 if i in (0, 24*64) else 2)*interpolate(values, high(i*S*D//64))
                for i in range(24*64+1))
    u = F(total, 128*Q**3)+F(1, 2**23)
    v = F(m, R)+F(3, 8)-F(2*m+R, R*1024)
    return ceil_scaled(u/v, 10**9)


EXPECTED = [
    (3, 15006608206, 999407376, 685, 924737614),
    (6, 61302611266, 999482139, 707, 934207284),
    (9, 135818769163, 999494266, 59, 893950141),
    (12, 246937327313, 999502745, 156, 889730292),
    (15, 397286473906, 999428253, 133, 886248705),
    (18, 588751661307, 999535681, 203, 933356256),
    (24, 1112447503251, 999471137, 900, 998747003),
    (30, 1858884805731, 999509624, 896, 998284435),
    (36, 2781316783148, 999454930, 481, 995026604),
    (41, 3727003539169, 999367825, 539, 993542117),
    (45, 4588961054685, 999360706, 549, 993154239),
    (54, 6859826882583, 999293625, 624, 989485902),
    (62, 9231194051765, 999353168, 646, 992247345),
]


def check():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    u, log = F(1, 2**22), F(347, 500)
    assert sum(log**i/factorial(i) for i in range(6)) > 2 and 33*log+1 < 24
    assert u*(1+22*log)/(1-u)+u*(22*log)**2/2 < F(1, 28000)
    assert F(17, 7*28000) < F(3, 10000)
    assert 9997*(1+F(M+1, 4*M**3)) < 10000
    X, Y, ts = grid(N), grid(D), points()
    assert len(ts) == M*32+2 and ts == sorted(set(ts))
    assert (len(X), len(Y), len(ts)) == (2065, 1585, 1026)
    assert ts[1]*2**22 == S and ts[-1] == 1024*S
    assert all(0 < M*(b-a) <= a for a,b in zip(ts[1:],ts[2:]))
    print("cells", len(X)-1, len(Y)-1, "knots", len(ts), "bins", BINS, "steps", K)
    table = list(weights(X, Y))
    z, pq = lower(X, Y, ts)
    assert len(EXPECTED) == 13 and min(z) > 0
    for row, expected in zip(params(), EXPECTED):
        m, ends, sigma = controls(row)
        matrix = [[vertex(a, b, m) for b in ends] for a in ends]
        u = upper(matrix, ts, table)
        worst = max((ceil(10**9*4*R*x, Q*(4*m*a+R*b)), i)
                    for i, (x, a, b) in enumerate(zip(u, z, pq)))
        last = tail(matrix[0], m)
        print("beta100", row[0], "sigma14", sigma, "max9", worst[0],
              "index", worst[1], "t", F(ts[worst[1]], S), "tail9", last, flush=True)
        assert (row[0], sigma, *worst, last) == expected
        assert worst[0] <= 999700000 and last <= 10**9


if __name__ == "__main__":
    check()
