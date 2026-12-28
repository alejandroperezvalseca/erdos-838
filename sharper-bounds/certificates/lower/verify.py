"""Reproduce the lower bound using integers and rational arithmetic.

Run with Python 3.10+ and a C++17 compiler supporting __int128.
No numerical packages, external data, or optimization software are used.
"""
from array import array
from fractions import Fraction as Rat
from functools import lru_cache
from math import comb, lcm
from pathlib import Path
from tempfile import TemporaryDirectory, TemporaryFile
import json
import os
import subprocess


ROOT = Path(__file__).resolve().parent
ZERO, ONE = Rat(0), Rat(1)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def spline(knots, degree, x, derivative):
    """All open B-splines with simple interior knots, or their derivatives."""
    t = (ZERO,) * degree + knots + (ONE,) * degree
    index = max(i for i in range(len(t)-1) if t[i] <= x and t[i] < t[i+1])
    row = [Rat(i == index) for i in range(len(t)-1)]
    for k in range(1, degree+1):
        a = [y/(t[i+k]-t[i]) if t[i+k] > t[i] else ZERO
             for i, y in enumerate(row)]
        if k == degree and derivative:
            return [k*(a[i]-a[i+1]) for i in range(len(a)-1)]
        row = [(x-t[i])*a[i] + (t[i+k+1]-x)*a[i+1] for i in range(len(a)-1)]
    require(sum(row) == 1, "B-spline basis")
    return row


@lru_cache(None)
def inverse(n):
    """Invert the Bernstein evaluation matrix at j/n using rationals."""
    rows = []
    for j in range(n+1):
        t = Rat(j, n)
        rows.append([comb(n, i)*t**i*(1-t)**(n-i) for i in range(n+1)]
                    + [Rat(i == j) for i in range(n+1)])
    for i in range(n+1):
        pivot = rows[i][i]
        rows[i] = [x/pivot for x in rows[i]]
        for j in range(n+1):
            if j != i:
                rows[j] = [x-rows[j][i]*y for x, y in zip(rows[j], rows[i])]
    return [row[n+1:] for row in rows]


def refine(knots, n):
    return tuple(a+(b-a)*Rat(i, n) for a, b in zip(knots, knots[1:])
                 for i in range(n)) + (ONE,)


class Axis:
    def __init__(self, knots, degree):
        self.knots = knots
        require(knots[0] == 0 and knots[-1] == 1
                and all(a < b for a, b in zip(knots, knots[1:])), "knots")
        self.cells = refine(knots, 2)
        self.n = degree
        self.nodes = refine(self.cells, degree)

    def project(self, f):
        """Columns of Bernstein coefficients with one common denominator."""
        n = self.n
        values = [f(t) for t in self.nodes]
        controls = []
        for i in range(0, len(values)-1, n):
            cols = list(zip(*values[i:i+n+1]))
            block = [[sum(x*y for x, y in zip(row, col)) for col in cols]
                     for row in inverse(n)]
            if controls:
                require(controls[-1] == block[0], "shared endpoint")
            controls.extend(block[1:] if controls else block)
        den = lcm(*(s.denominator for row in controls for s in row))
        matrix = [[s.numerator*(den//s.denominator) for s in row] for row in controls]
        return matrix, den

    def scalar(self, f):
        return self.project(lambda x: [f(x)])

    @lru_cache(None)
    def power(self, j=0):
        return self.scalar(lambda x: x**j)

    @lru_cache(None)
    def basis(self, j=0, derivative=False, auxiliary=False):
        knots = self.knots
        degree = 2
        if auxiliary:
            if len(knots) == 6 and self.n == 4:
                knots = tuple(knots[i] for i in (0, 2, 3, 5))
            else:
                knots, degree = (ZERO, ONE), 1
        require(degree+j-int(derivative) <= self.n, "degree")
        return self.project(lambda x: [x**j*y for y in spline(knots, degree, x, derivative)])


class Vector:
    """A vector of rational coefficients represented by integers / den."""
    def __init__(self, values, den):
        self.v = values
        self.den = den

    def times(self, c):
        return Vector([x*c.numerator for x in self.v], self.den*c.denominator)

    def __add__(self, other):
        require(len(self.v) == len(other.v), "vector lengths")
        den = lcm(self.den, other.den)
        a, b = den//self.den, den//other.den
        return Vector([x*a+y*b for x, y in zip(self.v, other.v)], den)

    def __sub__(self, other):
        return self + other.times(-1)

    def rounded(self, Q, up=False):
        sign = -1 if up else 1
        return [sign*((x*sign*Q)//self.den) for x in self.v]


def tensor(U, E, P, control=(((1,),),), den=1):
    """Apply the three basis changes, returning a vector in u,e,p order."""
    (X, a), (Y, b), (Z, c) = U, E, P
    require(len(control) == len(X[0])
            and all(len(row) == len(Y[0]) for row in control)
            and all(len(col) == len(Z[0]) for row in control for col in row), "tensor shape")
    # Keep p last and contract u last. The data are sparse in these coordinates.
    t = [[[sum(x*y for x, y in zip(z, v)) for z in Z] for v in row] for row in control]
    s = [[sum(x*y for x, y in zip(basis, column))
          for basis in Y for column in zip(*block)] for block in t]
    out = []
    for row in X:
        val = [0]*len(s[0])
        for x, terms in zip(row, s):
            if x:
                val = [w+x*y for w, y in zip(val, terms)]
        out.extend(val)
    return Vector(out, den*a*b*c)


def tables(data):
    m, eps, eta = (Rat(data[key]) for key in ("m", "eps", "eta"))
    beta = 1-m
    require(m in (Rat(1, 10), Rat(2, 5), Rat(7, 10)) and 0 < eps < beta and eta >= 0,
            "parameters")
    require((data["M"], data["ca"], data["cb"], data["cp"], data["sub"])
            == (5, 3, 1, 1, [2, 2, 2]), "format")
    U = Axis(tuple(map(Rat, data["ug"])), 4)
    E = Axis(tuple(Rat(i, 5) for i in range(6)), 3)
    P = Axis(tuple(map(Rat, data["pg"])), 4)
    require((len(U.nodes), len(E.nodes), len(P.nodes)) == (41, 31, 25), "grid sizes")
    ctrl, scale = data["C"], data["scale"]
    require(type(scale) is int and scale > 0, "scale")
    for i, plane in enumerate(ctrl):
        for j, row in enumerate(plane):
            for k, z in enumerate(row):
                require(type(z) is int and z >= 0 and (not i or ctrl[i-1][j][k] <= z)
                        and (not j or ctrl[i][j-1][k] >= z), "potential control")
    knots = (ZERO, ZERO) + P.knots + (ONE, ONE)
    sigma = sum((knots[j+3]-knots[j])*z for j, z in enumerate(ctrl[-1][0]))/(3*scale)
    sigma += eta*beta
    require(sigma == Rat(data["sigma"]), "integral of the upper boundary")

    def main(X, Y, Z):
        return tensor(X, Y, Z, ctrl, scale)

    def pure(X, Y, Z):
        return tensor(X, Y, Z)

    def L(j):
        # u^j [(1-pu)^2 Phi_u - beta(1/2-e) + eps/2]
        X = U.basis
        a = main(X(j, True), E.basis(), P.basis())
        b = main(X(j+1, True), E.basis(), P.basis(1))
        c = main(X(j+2, True), E.basis(), P.basis(2))
        d = pure(U.power(j), E.scalar(lambda t: beta*(t-Rat(1, 2))+eps/2), P.power())
        return a - b.times(2) + c + d

    def pwr(j, h):
        # p^j e^h (1-pu) Phi_f, with f=1-beta*e
        a = main(U.basis(), E.basis(h, True), P.basis(j))
        b = main(U.basis(1), E.basis(h, True), P.basis(j+1))
        c = pure(U.power(), E.power(h), P.power(j))
        d = pure(U.power(1), E.power(h), P.power(j+1))
        return (a-b).times(-1/beta) + (c-d).times(eta)

    n0, q0, n1, q1 = (pwr(j, h) for h in range(2) for j in range(2))
    n0, n1 = n0-q0, n1-q1
    F, G = n0-n1.times(beta), q0-q1.times(beta)
    J, D = n0.times(-beta), q0.times(-beta)
    ell = L(0)
    A, B = ell - L(1) + F, G - ell

    dx = lcm(*(x.denominator for x in U.nodes))
    dy = lcm(*(x.denominator for x in E.nodes))
    Q = dx*dy*(10**15//(dx*dy))
    require(Q > 10**14, "scale too small")

    def exact(x):
        require((x*Q).denominator == 1, "coordinate is not exact")
        return int(x*Q)

    coords = [exact(v) for u in U.nodes for e in E.nodes for v in (u, e, u*e)]
    whole, zmax = [0]*(41*41), [0]*(41*41)
    used = [0]*(31*31)
    for i, a in enumerate(U.cells[:-1]):
        for j, b in enumerate(U.cells[:-1]):
            if a+b >= 1:
                continue
            for x in range(i*4, i*4+5):
                for y in range(j*4, j*4+5):
                    index = x*41+y
                    if U.cells[i+1]+U.cells[j+1] <= 1:
                        whole[index] = 1
                    else:
                        zmax[index] = max(zmax[index], exact(1-a-b))

    terms = [(a, k, Rat(c)) for a, k, c in data["terms"]]
    require(terms in ([(0, 1, 0), (0, 2, 0), (1, 2, 0)],
                      [(0, 1, 1), (0, 2, Rat(3, 10)), (1, 2, 1)]), "correction terms")
    joint = terms[0][2] == 0
    for i, a in enumerate(E.cells[:-1]):
        for j, b in enumerate(E.cells[:-1]):
            if joint and a+b >= 1:
                continue
            require(beta*(E.cells[i+1]+E.cells[j+1]) <= 1, "delta domain")
            for x in range(i*3, i*3+4):
                for y in range(j*3, j*3+4):
                    used[x*31+y] = 1
    cols = [a.rounded(Q) for a in (A, B, J, D, ell, F, G)]
    aux = data["G"]
    require(len(aux) == 60 and all(type(x) is int and x >= 0 for x in aux),
            "auxiliary controls")
    for t, (a, k, c) in enumerate(terms):
        coeff = [[[aux[20*t+4*i+2*j+l] for l in range(2)] for j in range(2)]
                 for i in range(5)]
        for h in range(k+1 if joint else 1):
            if joint:
                def g(x):
                    return (-1)**h * comb(k, h) * (1-x)**(k-h)

                def dg(x):
                    return ZERO if k == h else (-1)**(h+1)*comb(k, h)*(k-h)*(1-x)**(k-h-1)
            else:
                require(c in E.cells and (k == 2 or c == 1), "cut location")

                def g(x):
                    return max(ZERO, 1-x/c)**k

                def dg(x):
                    return -k*max(ZERO, 1-x/c)**(k-1)/c
            for j in range(2):
                # d = p + (1-p)q.  h indexes the power of r in g.
                def factor(x):
                    return (1-x)**a * (x if j == 0 else 1-x)

                mult = tensor(U.basis(auxiliary=True), E.basis(h, auxiliary=True),
                              P.basis(j, auxiliary=True), coeff, scale)
                require(min(mult.v) >= 0, "auxiliary Bernstein coefficient")
                result = None
                for l in (0, 1):
                    R = P.scalar(lambda x: x**l*factor(x))
                    S = P.scalar(lambda x: x**l*factor(x)*(1-(2+a)*x))
                    T = E.scalar(lambda x: -x*(1-beta*x/2)*dg(x))
                    add = pure(U.power(l), E.scalar(g), S) + pure(U.power(l), T, R)
                    result = add if not l else result-add
                cols.extend([result.rounded(Q, up=True), mult.rounded(Q), mult.rounded(Q, up=True)])
    count = (len(cols)-7)//3
    require(len(cols) == 7+3*count and all(len(v) == 41*31*25 for v in cols), "row sizes")
    yield [Q, count]
    yield coords
    yield whole
    yield zmax
    yield used
    yield (x for row in zip(*cols) for x in row)
    yield (1+m+eps, sigma)


def check(name, executable):
    data = json.loads((ROOT/name).read_text(encoding="utf-8"))
    stream = tables(data)
    with TemporaryFile() as f:
        for i in range(6):
            row = array("q", next(stream))
            require(row.itemsize == 8, "expected 64-bit long long")
            row.tofile(f)
        theta, sigma = next(stream)
        f.seek(0)
        print(f"{name}   theta={theta}   sigma={sigma}", flush=True)
        subprocess.run([executable], stdin=f, check=True)
    return theta-1, sigma


def rational_powers(r, m):
    """Prove bounds for r^m by exact integer comparisons."""
    a, b = m.numerator, m.denominator
    require(1 < r < 2 and 0 < m < 1, "power range")
    # Truncated series for log and exp only suggest endpoints.
    # The final comparisons certify them independently of those series.
    Q = 10**14
    lo = Rat(1)
    z = (r-1)/(r+1)
    lnr = sum(2*z**(2*i+1)/(2*i+1) for i in range(28))
    for j in range(28, 0, -1):
        lo = 1 + lo*m*lnr/j
    w = (lo*Q).__floor__()
    goal = Q**b * r.numerator**a
    require((w-1)**b*r.denominator**a < goal < (w+2)**b*r.denominator**a, "power enclosure")
    return Rat(w-1, Q), Rat(w+2, Q)


def finish(rows):
    a = Rat(3831, 10000)
    ends = [Rat(5875, 10000), Rat(7124, 10000), Rat(8465, 10000)]
    lower_ln2 = sum(Rat(2, (2*i+1)*3**(2*i+1)) for i in range(24))
    lo, hi, area, cost = a, a, a*a/3, ONE
    for (m, sigma), b in zip(rows, ends):
        r = b/a
        z, Z = rational_powers(r, m)
        require(z > 1, "interval for the power")
        area += a*lo*(r*r*z-1)/(2+m)
        cost += hi/a*(1+sigma/(m*lower_ln2))*(Z-1)
        lo *= r*z
        hi *= r*Z
        a = b
    area += (1-a)*lo
    value = area/cost
    d = (value*10**13).__floor__()
    print("Lower enclosure in units of 10^(-13):", d, flush=True)
    require(d >= 3914261763380 and value > Rat(391426, 1000000), "final bound")


def main():
    with TemporaryDirectory() as tmp:
        exe = Path(tmp)/"pairs"
        subprocess.run([os.environ.get("CXX", "c++"), "-std=c++17", "-O3",
                        str(ROOT/"pairs.cpp"), "-o", str(exe)], check=True)
        rows = [check(f"row{j}.json", exe) for j in (70, 40, 10)]
        finish(rows)


if __name__ == "__main__":
    main()
