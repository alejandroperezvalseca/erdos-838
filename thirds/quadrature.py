"""Three intervals per future mark. Integer certificate for the growth rows."""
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
    assert sha256(data).hexdigest() == "60caf63630621c80bfebdbf80926277eb81e92a0ef359ac8db6a4a2e82bb3600"
    raw = json.loads(data)
    assert [z[0] for z in raw] == list(range(3, 67, 3))
    assert all(len(z) == 37 and all(type(y) is int for y in z) for z in raw)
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
        i, o = round(poly(25)), round(poly(31))
        assert 0 < a <= R and 0 < A and A*(2*P-left) <= P*R
        assert 0 <= c <= m and 0 <= h <= R and a*A <= 2*R*beta
        assert i >= 0 and o >= 0 and i+o < R
        assert a*(2*R+4*i+o) <= 2*R**2
        y = profile(a, A, c, h, i, o, m)
        cost += F((right-left)*y[-1][2], 2*P*RH*RK)
        ends.extend((u, left+right, c, h, y) for u in (left, right))
    return m, ends, ceil_scaled(cost, 10**14)


RH, RK = 12*R**2, 6*R


def profile(a, A, c, h, i, o, m):
    # k, H, G, W, K, K' at k = A*u/6, u = 0,...,6.
    base = [a*v for v in (6*R, 4*(R-i)-o, 2*(R-i-o), 0)]
    y = [base[u//2]+base[(u+1)//2] for u in range(7)]
    pts = []
    G = 0
    for u, H0 in enumerate(y):
        if u:
            G += A*(y[u-1]+H0)
        k = A*u
        W = (2*RH//R)*m*k+G
        V = 2*RH*c*k+h*G
        Z0 = c*RH+h*H0
        pts.append((k, H0, G, W, V, Z0))
    return pts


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
    p, pm, c, h, xp = X
    q, qm, f, g, yq = Y
    gp, jp = ratios(p, pm, q)
    gq, jq = ratios(q, qm, p)
    r, s = (P-p)*P, (P-q)*P
    d = T-(P-p)*(P-q)
    unit = 2*RH*RK**2*T*R*K*K
    beta = R-m

    def value(x, y):
        # The triple represents P times unit as a polynomial in j=K E.
        k, H1, _, W1, K1, Z1 = x
        l, H2, _, W2, K2, _ = y
        L1, L2 = RK*r+d*l, RK*s+d*k
        rho = RK**2*T-RK*(r*k+s*l)-d*k*l
        assert rho >= 0
        h0 = R*H2
        h1 = R*H1-RH*beta
        w0 = 2*rho*K*K*h0
        w1 = K*(2*rho*(h1+Z1)+R*(L1*W1+L2*W2)+L1*K1-RK*jq*K2)
        w2 = -2*rho*Z1-(L1+RK*jp)*K1
        return w0, w1, w2

    values = [value(x, y) if i%2 == 0 or j%2 == 0 else (0, 0, 0)
              for i, x in enumerate(xp) for j, y in enumerate(yq)]
    U = 2*RH*RK**2
    xp6, yq6 = RK*xp[6][2], RK*yq[6][2]
    ax = K*(U*T*(m+c)+xp6*r*(R+h))
    bx = -(U*c*(T+gp)+xp6*h*(r+jp))
    ay = K*(U*(m*T-f*gq)+yq6*(R*s-g*jq))
    out = [0]
    for j in range(1, K+1):
        a = [u+j*(v+j*w) for u, v, w in values]
        lo = min(j*(ax+j*bx), j*ay)
        for t in (0, 14, 28, 42):
            lo = min(lo, side(a[t], a[t+1], a[t+2]),
                     side(a[t+2], a[t+3], a[t+4]), side(a[t+4], a[t+5], a[t+6]))
        for t in (0, 2, 4, 6):
            lo = min(lo, side(a[t], a[t+7], a[t+14]),
                     side(a[t+14], a[t+21], a[t+28]), side(a[t+28], a[t+35], a[t+42]))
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
    (3, 14377132100, 999326995, 0, 973022046),
    (6, 55199515626, 999410222, 84, 990065710),
    (9, 125410927870, 999484648, 2, 987816980),
    (12, 226244721799, 999539153, 0, 997979970),
    (15, 359225896003, 999581058, 258, 998473709),
    (18, 525901301637, 999637302, 245, 997911649),
    (21, 727771130163, 999695500, 220, 996806317),
    (24, 967415012742, 999615754, 181, 996449602),
    (27, 1244228791926, 999655021, 0, 996293359),
    (30, 1560906462350, 999621877, 0, 998264785),
    (33, 1919427076517, 999673908, 0, 997632767),
    (36, 2321590473517, 999722698, 560, 997417617),
    (39, 2772024220116, 999557140, 0, 998259393),
    (42, 3266725250774, 999562463, 617, 998449659),
    (45, 3808812398867, 999560410, 656, 998455670),
    (48, 4399385162403, 999544624, 671, 998469447),
    (51, 5039335411818, 999495728, 692, 998624205),
    (54, 5732715090910, 999302820, 1125, 999100945),
    (57, 6470910920921, 999236561, 699, 998934365),
    (60, 7257208601435, 999192682, 692, 998263183),
    (63, 8089913143273, 999169913, 705, 997489219),
    (66, 8967274457428, 999157418, 732, 996744908),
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
