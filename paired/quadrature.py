"""Two past marks per future mark. Integer certificate for the growth rows."""
from fractions import Fraction as F
from math import comb
from pathlib import Path
from array import array
import json
from hashlib import sha256

C, N, K, M = 40, 40, 48, 40
H, FRONT, SMALL = 46, 20, 22
P = C**3
T = P**2
R = 10**7
D = P*2**H
Q = 2**84
Z = 2**52
WORK = 2**96
BITS = 176
CUTS = [i**3 for i in range(C//2)]+[i*C*C for i in range(C//8, C+1)]
L = len(CUTS)-1
S = M*2**SMALL
COUNT = M*(FRONT+SMALL)+2


def ceil(x, y):
    return -(-x//y)


def ceil_scaled(x, unit):
    return ceil(x.numerator*unit, x.denominator)


def rows():
    data = Path(__file__).with_name("rows.json").read_bytes()
    assert sha256(data).hexdigest() == "eede741b7550b6a3e18aaab114d874207f5b43c9f8a326cc477621212cd3a27a"
    raw = json.loads(data)
    assert [z[0] for z in raw] == list(range(3, 67, 3))
    assert all(len(z) == 25 and all(type(y) is int for y in z) for z in raw)
    return raw


def controls(row):
    beta = row[0]*R//100
    m = R-beta
    ends = []
    cost = F(0)
    for left, right in zip(CUTS, CUTS[1:]):
        p = F(left+right, 2*P)
        if right == P and row[0] >= 54:
            p = F(1)

        def poly(j):
            return sum(row[j+i]*comb(5, i)*p**i*(1-p)**(5-i) for i in range(6))

        a, A, c, h = round(poly(1)), round(poly(7)/(2-p)), round(poly(13)), round(poly(19))
        assert 0 < a <= R and 0 < A and A*(2*P-left) <= P*R
        assert 0 <= c <= m and 0 <= h <= R and a*A <= 2*R*beta
        cost += F((right-left)*a*A, 2*P*R**2)
        ends.extend((u, left+right, a, A, c, h) for u in (left, right))
    return m, ends, ceil_scaled(cost, 10**14)


def ratios(p, w, q):
    # Upper tables for g=p/(p+2(1-p)q) and J=(1-p)g.
    # All marks have denominator P. w is twice the midpoint.
    if not q:
        return T, (P-p)*P
    d = p*P+2*(P-p)*q
    v = w*P+2*(2*P-w)*q
    # Excess over J at p of the tangent at w/2 in integer units of the mark.
    diff = 2*q*(2*p-w)**2*P**3
    den = d*v*v
    j = ceil(T*(p*(P-p)*v*v+diff), den)
    g = ceil(T*(p*P*v*v+diff*max(0, P-2*q)//P), den)
    return g, j


def side(x, mid, y):
    # Minimum from the values at 0, 1/2, 1, rounded down.
    h = 2*(x+y-2*mid)
    assert h >= 0
    if abs(x-y) >= h:
        return min(x, y)
    return x-ceil((x-y+h)**2, 4*h)


def vertex(X, Y, m):
    p, pm, a, A, c, h = X
    q, qm, b, B, f, g = Y
    gp, jp = ratios(p, pm, q)
    gq, jq = ratios(q, qm, p)
    r, s = (P-p)*P, (P-q)*P
    d = T-(P-p)*(P-q)
    unit = 16*K*K*T*R**4
    beta = R-m

    def value(u, v):
        # k=A*u/2 and ell=B*v/2 in physical units. The returned
        # triple represents P times unit as a polynomial in j=K E.
        k, l = A*u, B*v
        G1, G2 = a*k*(4-u), b*l*(4-v)
        W1, W2 = 4*m*k+G1, 4*m*l+G2
        K1, K2 = 4*R*c*k+h*G1, 4*R*f*l+g*G2
        L1, L2 = 2*R*r+d*l, 2*R*s+d*k
        rho = 4*T*R**2-2*R*(r*k+s*l)-d*k*l
        assert rho >= 0
        h0 = R*b*(2-v)
        h1 = R*(a*(2-u)-2*beta)
        h2 = 2*R*c+h*a*(2-u)
        w0 = 2*rho*K*K*h0
        w1 = K*(2*rho*(h1+h2)+R*(L1*W1+L2*W2)+L1*K1-2*R*jq*K2)
        w2 = -2*rho*h2-(L1+2*R*jp)*K1
        return w0, w1, w2

    perimeter = [value(*z) for z in ((0, 0), (1, 0), (2, 0), (2, 1),
                                     (2, 2), (1, 2), (0, 2), (0, 1))]
    ax = 8*R*K*(2*R**2*T*(m+c)+a*A*r*(R+h))
    bx = -8*R*(2*R**2*c*(T+gp)+a*A*h*(r+jp))
    ay = 8*R*K*(2*R**2*(m*T-f*gq)+b*B*(R*s-g*jq))
    out = [0]
    for j in range(1, K+1):
        a0, a1, a2, a3, a4, a5, a6, a7 = [u+j*(v+j*w) for u, v, w in perimeter]
        lo = min(j*(ax+j*bx), j*ay, side(a0, a1, a2), side(a2, a3, a4),
                 side(a4, a5, a6), side(a6, a7, a0))
        z = ceil((j*(unit//K)-lo)*Q, unit)
        assert 0 <= z <= 4*Q
        out.append(z)
    return out


def grid(front):
    # All positive breakpoints, in units of 1/D. front=0 for q.
    assert D % (N*2**H) == 0
    left = [j*(D//(N*2**k)) for k in range(2, H+1) for j in range(N, 2*N)]
    if not front:
        right = [j*(D//(2*N)) for j in range(N, 2*N+1)]
    else:
        right = [D-j*(D//(N*2**k)) for k in range(2, front+1) for j in range(N, 2*N)]
        right += [D-j*(D//(N*2**front)) for j in range(N+1)]
    return sorted(set(left+right+[i*D//P for i in CUTS[1:]]))


def bins(points):
    i = 0
    marks = [p*D//P for p in CUTS]
    for l, r in zip(points, points[1:]):
        if l == marks[i+1]:
            i += 1
        a, b = marks[i], marks[i+1]
        assert a <= l < r <= b and r-l <= l
        yield l, r, 2*i, (b-l, b-r), (l-a, r-a), b-a


def qshape(gridq):
    # Integral of each coarse q coordinate times each fine coordinate.
    for l, r, j, x, y, w in bins(gridq):
        for i, t in enumerate((l, r)):
            yield t, j, (r-l)*(2*x[i]+x[1-i]), (r-l)*(2*y[i]+y[1-i]), 6*w


def kernel(p, qnodes):
    out = [0]*(2*L)
    for q, j, wl, wr, den in qnodes:
        v = (p*D+q*(D-p))*den
        out[j] += ceil(wl*D*Q, v)
        out[j+1] += ceil(wr*D*Q, v)
    return out


def pshape(l, r, z, w, i, j):
    # Lambda_i for the kernel, Gamma_j for E, and the coarse mark coordinate.
    h = r-l
    top = 0
    for b in (0, 1):
        m = b+i
        top += z[b]*((15, 5, 5, 15)[m+j]*l+(2*j-1)*(3, 2, 3)[m]*h)
    assert top >= 0
    return top*h, 60*l*w*D


def weights(gridp, gridq):
    # First integrate q. Then distribute each p cell to the two endpoints for E.
    qnodes = list(qshape(gridq))
    table = [{} for _ in gridp]
    a = kernel(gridp[0], qnodes)
    for cell, (l, r, ix, x, y, w) in enumerate(bins(gridp)):
        b = kernel(r, qnodes)
        for t, z in enumerate((x, y)):
            for j in (0, 1):
                g, den = pshape(l, r, z, w, 0, j)
                u, den1 = pshape(l, r, z, w, 1, j)
                assert den == den1
                record = table[cell+j].setdefault(ix+t, [0]*(2*L))
                for i, (a0, b0) in enumerate(zip(a, b)):
                    record[i] += ceil(a0*g+b0*u, den)
        a = b
    assert sum(sum(sum(line) for line in tab.values()) for tab in table) < 2*Q
    return table


def powers(num, den, upper):
    # exp(-x t) with x = num/den. The positive knots have t=j*2^k/S.
    if upper:
        def mul(a, b):
            return ceil(a*b, WORK)
        v = WORK
    else:
        def mul(a, b):
            return a*b//WORK
        v = WORK
    if num >= 96*den*S:
        v = int(upper)
    else:
        d = (den*S) << 32
        v = ceil(WORK*d, d+num) if upper else WORK*(d-num)//d
        for _ in range(32):
            v = mul(v, v)
    out = array("Q", [Z])
    for _ in range(SMALL+FRONT):
        x = WORK
        for _ in range(M):
            x = mul(x, v)
        for _ in range(M):
            out.append(ceil(x*Z, WORK) if upper else x*Z//WORK)
            x = mul(x, v)
        v = mul(v, v)
    # x is now the bound at 2^FRONT.
    out.append(ceil(x*Z, WORK) if upper else x*Z//WORK)
    assert len(out) == COUNT
    return out


def lower(gridp, gridq):
    # Midpoints in x=1/p-1 and q for Z(t).
    intervals = [(l+r, r-l) for l, r in zip(gridq, gridq[1:])]
    out = [0]*COUNT
    for l, r in zip(gridp, gridp[1:]):
        num, den = D*(l+r)-2*l*r, 2*l*r
        w = sum(8*Q*h*(r-l)*l*r//((l+r)*(4*D*l*r+j*num))
                for j, h in intervals)
        for j, e in enumerate(powers(num, den, False)):
            out[j] += e*w
    return out


def pack(values):
    assert 8*Q*Q < 1 << BITS
    return sum(v << (BITS*i) for i, v in enumerate(values))


def upper(matrix, table, es):
    # Each digit of a packed sum is at most 4Q times 2Q.
    out = [4*(H+2)*Q**2*Z//(2**H)]*COUNT
    mask = (1 << BITS)-1
    packed = [[pack(v) for v in row] for row in matrix]
    for tab, exps in zip(table, es):
        s = sum(w*v for j, weights0 in tab.items() for w, v in zip(weights0, packed[j]))
        y = [(s >> (BITS*i)) & mask for i in range(K+1)]
        diff = [u-v for u, v in zip(y[1:], y)]+[0]
        u = [v*Z for v in y]
        for j, e in enumerate(exps):
            i, t = divmod(K*e, Z)
            out[j] += u[i]+diff[i]*t
    return out


def tail(row):
    # At p=1 the chord in q is integrated with one-sided controls.
    v = [0]*(K+1)
    for j, (l, r) in enumerate(zip(CUTS, CUTS[1:])):
        for i in range(K+1):
            v[i] += (r-l)*(row[2*j][i]+row[2*j+1][i])
    # At p in the last bin, the other endpoint has weight at most C*z/t.
    assert CUTS[-2]*C == (C-1)*P and 24*C <= 2**FRONT
    total = 0
    d = 128 << 32
    for j in range(24*128+1):
        e = ceil(Q*d, d+j)
        for _ in range(32):
            e = ceil(e*e, Q)
        i = min(K-1, K*e//Q)
        t = K*e-i*Q
        total += (1 if j in (0, 24*128) else 2)*((Q-t)*v[i]+t*v[i+1])
    u = F(total, 256*2*P*Q**2)+F(4*C, 2**FRONT)+F(1, 2**23)
    return ceil_scaled(u/(1-F(2, 2**FRONT)), 10**9)


def knot(i):
    if i == 0:
        return F(0)
    k, j = divmod(i-1, M)
    return F((M+j)*2**k, S)


EXPECTED = [
    (3, 15191603923, 999036824, 0, 948842562),
    (6, 56344638518, 999131935, 0, 992813710),
    (9, 127861065978, 999244792, 0, 989097499),
    (12, 231079581527, 999326603, 0, 998407489),
    (15, 367737971703, 999401021, 0, 998843447),
    (18, 539523754777, 999468219, 292, 997385157),
    (21, 748316082260, 999534344, 403, 996803054),
    (24, 995750299482, 999584497, 387, 996984898),
    (27, 1283466318510, 999613802, 332, 998075267),
    (30, 1614341597919, 999699869, 0, 998799220),
    (33, 1990094340576, 999716558, 0, 997532546),
    (36, 2413594610809, 999705197, 573, 998900900),
    (39, 2885950686161, 999759984, 593, 998886931),
    (42, 3408738567617, 999762177, 0, 998883881),
    (45, 3983138454353, 999770849, 0, 998678158),
    (48, 4609303201145, 999755366, 0, 998944262),
    (51, 5286341784066, 999645268, 0, 999397537),
    (54, 6013999598592, 999645587, 0, 999280797),
    (57, 6790355341383, 999595914, 0, 999275582),
    (60, 7614327020154, 999527818, 0, 999245697),
    (63, 8482733456289, 999455358, 0, 999242352),
    (66, 9394162103104, 999419126, 0, 999230294),
]


def check():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    v, log = F(1,2**SMALL), F(7,10)
    assert 1+log+log**2/2+log**3/6 > 2
    assert v*(1+SMALL*log)/(1-v)+v*(SMALL*log)**2/2 < F(1,28000) < F(175,10**6)
    assert 999825*(1+F(M+1,4*M**3)) < 10**6
    assert (1+H*log)/(1-F(1,2**H)) < H+2
    gridp, gridq = grid(FRONT), grid(0)
    assert (len(gridp)-1,len(gridq)-1,L,COUNT) == (2617,1857,55,1682)
    assert len(EXPECTED) == len(rows()) == 22
    assert gridp[0] == gridq[0] == D//2**H
    assert gridp[-1] == gridq[-1] == D
    print("cells", len(gridp)-1, len(gridq)-1, "knots", COUNT, "bins", L, "steps", K)
    table = weights(gridp, gridq)
    z = lower(gridp, gridq)
    assert min(z) > 0
    es = [powers(D-p, p, True) for p in gridp]
    for row, expected in zip(rows(), EXPECTED):
        m, ends, sigma = controls(row)
        matrix = [[vertex(a, b, m) for b in ends] for a in ends]
        u = upper(matrix, table, es)
        worst = max((ceil(10**9*x, Q*y), i) for i, (x, y) in enumerate(zip(u, z)))
        last = tail(matrix[-1])
        print("beta100", row[0], "sigma14", sigma, "max9", worst[0],
              "index", worst[1], "t", knot(worst[1]), "tail9", last, flush=True)
        assert (row[0],sigma,*worst,last) == expected
        assert worst[0] <= 999825000 and last <= 10**9


if __name__ == "__main__":
    check()
