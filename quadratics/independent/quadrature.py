"""Upper and lower integrals by interpolation of samples and directed arithmetic."""
from fractions import Fraction as F
from pathlib import Path
from math import factorial
from hashlib import sha256
import json

HERE = Path(__file__).resolve().parents[1]
CUTS = [0, 2, 3, 5, 7, 9, 11, 13, 16, 19, 22, 25, 29, 33, 37, 42,
        48, 54, 62, 70, 80, 92, 106, 122, 144, 172, 208, 260, 336, 464, 720, 1488]
MARKS = [F(48, 48+i) for i in CUTS]+[F(0)]
R, Q, H = 10**6, 2**78, 2**32
K, M, N = 56, 34, 52
D, S = N*3*2048, M*2**22


def require(test):
    if not test:
        raise ArithmeticError("certificate check failed")


def inputs():
    raw = (HERE/'rows.json').read_bytes()
    require(sha256(raw).hexdigest() == '0b0aec29e979a8a777b316b2f47b312f497607e511285c32fb71935cc5675ea4')
    for row in json.loads(raw):
        beta = F(row[0], 100)
        m = 1-beta
        require(F(7, 20) <= m < 1)
        sides, cost = [], F(0)
        for hi, lo in zip(MARKS, MARKS[1:]):
            p = (hi+lo)/2
            x, y, z = [(row[j]+p*(row[j+1]+p*row[j+2]))/100000 for j in (1, 4, 7)]
            require(y > 0)
            a, A, c = [F(round(R*t), R) for t in (beta*x, beta*x/y, z)]
            require(a > 0 and 0 < A <= F(2, 3) and A*(2-lo) <= 1)
            require(0 <= c <= m and A*(m-c+a/2) <= F(1, 3))
            cost += (hi-lo)*a*A/2
            sides.extend((b, a, A, c) for b in (hi, lo))
        yield m, -(-cost*10**14//1), sides


def minimum(a, b, c):
    # Samples at 0, 1/2, 1. Recover the quadratic in the variable 2z.
    curvature = a+c-2*b
    slope = a-b
    h = 2*slope+curvature
    if h <= 0 or h >= 4*curvature:
        return min(a, c)
    return a - (h*h+8*curvature-1)//(8*curvature)


def table(left, right, m):
    p, a, A, c = left
    q, b, B, f = right
    r, s = 1-p, 1-q
    d = 1-r*s
    # Common unit for samples at E=0 and E=1. Use only perimeter points.
    unit = 16*p.denominator*q.denominator*R**3
    def ticks(t):
        v = t*unit
        require(v.denominator == 1)
        return v.numerator

    def axis(a, A, c):
        for i in range(3):
            k = i*A/2
            yield k, a*(2-i)/2, k*(m-c+a*(4-i)/4)
    xs, ys = list(axis(a, A, c)), list(axis(b, B, f))
    samples = []
    for i, j in ((0,0), (1,0), (2,0), (2,1), (2,2), (1,2), (0,2), (0,1)):
        k, h, w = xs[i]
        l, g, v = ys[j]
        rho = 1-r*k-s*l-d*k*l
        low = ticks(rho*(c+g))
        high = ticks(rho*(h+g+m-1)+(r+d*l)*w+(s+d*k)*v)
        samples.append((K*low, high-low))
    top = ticks(m+(p+q)/4)
    edge = ticks(m-max(c, f))
    scale = K*unit
    result = [0]
    for j in range(1, K+1):
        a0, a1, a2, a3, a4, a5, a6, a7 = (x+j*y for x,y in samples)
        v = min(j*edge, minimum(a0,a1,a2), minimum(a2,a3,a4),
                minimum(a4,a5,a6), minimum(a6,a7,a0))
        result.append(-((v-j*top)*Q//scale))
    return result


def exp_bound(n, den, upper):
    if n >= 96*den:
        return int(upper)
    b = 4096*den
    val = 4*b*(6*b**3-6*n*b*b+3*n*n*b-n**3)
    if upper:
        val += n**4
    div = 24*b**4
    x = (Q*val+(div-1 if upper else 0))//div
    pad = Q-1 if upper else 0
    for _ in range(12):
        x = (x*x+pad)//Q
    return x


def cell_grid(start):
    knots = {0, *[D*i//48 for i in CUTS]}
    b = start
    for a in [0]+[start*2**i for i in range(32+(start < D)*10)]:
        b = max(start, 2*a)
        knots.update(range(a, b, (b-a)//N))
    require(b == H*D and all(x%2 == 0 for x in knots))
    return sorted(knots)+[b]


def traces(grid):
    # Two distinct half weights at a change of coefficients.
    out = [[] for _ in CUTS]
    i = 0
    for a, b in zip(grid, grid[1:]):
        if i+1 < len(CUTS) and a*48 == CUTS[i+1]*D:
            i += 1
        for x in [a, b]:
            if out[i] and out[i][-1][0] == x:
                out[i][-1][1] += b-a
                continue
            t = (F(D, D+x)-MARKS[i+1])/(MARKS[i]-MARKS[i+1])
            require(0 <= t <= 1)
            out[i].append([x, b-a, t.numerator, t.denominator])
    return out


def weights(gx, gy):
    # Combine the trapezoid weights in y by trace before tabulating in E.
    ys = traces(gy)
    for i, col in enumerate(traces(gx)):
        group = []
        for x, dx, u, v in col:
            row = []
            for block in ys:
                first = second = 0
                for y, dy, h, k in block:
                    w = dx*dy*D*Q
                    den = 4*(D+x)*(D+y)*(D+x+y)*k
                    first -= -w*h//den
                    second -= -w*(k-h)//den
                row.extend([first, second])
            group.append((x, u, v, row))
        yield group


def lower(gx, gy, nodes):
    masses, moments = [0]*len(nodes), [0]*len(nodes)
    centers = [((a+b)//2, b-a) for a,b in zip(gy,gy[1:])]
    for a, b in zip(gx,gx[1:]):
        x = (a+b)//2
        w0 = w1 = 0
        for y, dy in centers:
            weight = (b-a)*dy*D*Q//((D+x)*(D+y)*(D+x+y))
            w0 += weight
            w1 += weight*D//(D+x)+weight*D//(D+y)
        for j,t in enumerate(nodes):
            e = exp_bound(x*t,D*S,False)
            masses[j] += e*w0
            moments[j] += e*w1
    return masses, moments


def interpolate(row, e):
    j, rem = divmod(K*e, Q)
    return row[j]*Q + (row[j+1]-row[j])*rem if rem else row[j]*Q


def tail(row, m):
    # Endpoint trapezoids in q, then 80 subintervals per unit of z.
    w = [-(-Q*(a-b)//2) for a,b in zip(MARKS, MARKS[1:]) for _ in range(2)]
    col = [sum(t*h for t,h in zip(values,w)) for values in zip(*row)]
    total = sum((1 if j in (0,1920) else 2)*interpolate(col, exp_bound(j,80,True))
                for j in range(1921))
    ratio = (F(total,160*Q**3)+F(1,2**23))/(m+F(3,8)-(2*m+1)/1024)
    require(ratio <= 1)
    return -(-ratio*10**9//1)


def main():
    u, log = F(1,2**22), F(347,500)
    require(sum(log**i/factorial(i) for i in range(6)) > 2 and 33*log+1 < 24)
    require(u*(1+22*log)/(1-u)+u*(22*log)**2/2 < F(1,28000))
    require(F(17,7*28000) < F(3,10000))
    require(9997*(1+F(M+1,4*M**3)) < 10000)
    nodes = [0]+[i << j for j in range(32) for i in range(M,2*M)]+[1024*S]
    require(nodes[1]*2**22 == S and all(0 < M*(b-a) <= a for a,b in zip(nodes[1:],nodes[2:])))
    gx, gy = cell_grid(D//1024), cell_grid(D)
    print("cells", len(gx)-1, len(gy)-1, "nodes", len(nodes), "steps", K)
    masses, moments = lower(gx, gy, nodes)
    coefficients = list(inputs())
    require(len(coefficients) == 13)
    # Aggregate using ordinary dot products. The final unit is 1/Q^3.
    upper = [[72*Q**3//H]*len(nodes) for _ in coefficients]
    tails = []
    for i, group in enumerate(weights(gx,gy)):
        exps = [[divmod(K*exp_bound(x*t,D*S,True),Q) for t in nodes] for x,_,_,_ in group]
        for (m, sigma, sides), accum in zip(coefficients, upper):
            left, right = [[table(s,b,m) for b in sides] for s in sides[2*i:2*i+2]]
            if i == 0:
                tails.append(tail(left,m))
            cols = list(zip(zip(*left),zip(*right)))
            for (_, u, v, w), ee in zip(group,exps):
                # Interpolate in p after summing in q, rounding up once.
                lo = [a*u for a in w]
                hi = [a*(v-u) for a in w]
                row = [(sum(map(int.__mul__,lo,a)) + sum(map(int.__mul__,hi,b)) + v-1)//v
                       for a,b in cols]
                row.append(row[-1])
                for j,(k,r) in enumerate(ee):
                    accum[j] += row[k]*(Q-r)+row[k+1]*r
    for (m, sigma, _), vals, last in zip(coefficients,upper,tails):
        ratios = [F(v, Q)/(m*a+F(b,4)) for v,a,b in zip(vals,masses,moments)]
        peak = max(ratios)
        require(peak <= F(9997,10000))
        print("beta100", 100*(1-m), "sigma14", sigma, "max9", -(-peak*10**9//1),
              "t", F(nodes[ratios.index(peak)], S), "tail9", last)


if __name__ == '__main__':
    main()
