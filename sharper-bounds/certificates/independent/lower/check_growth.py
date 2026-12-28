#!/usr/bin/env python3
"""Independent check of Lemma 6, the growth inequality (G).

Written from the text of the proof (Sections 7 to 9) and the three data files
only. Usage:

    python3 check_growth.py DATA_DIR          (row70.json, row40.json, row10.json)

What is checked, for each row:

  1. the parameters are the ones stated in Lemma 6 and Section 9.1;
  2. the potential Phi is C^1 on the cube and satisfies (28), with exactly the
     stated value of sigma;
  3. the functions Gamma_0 are nonnegative;
  4. inequality (32) on the whole domain.

Method for (32). Split the unit cube in (u,e,p) into boxes on which every
function in (32) is a polynomial. On a pair of boxes the difference of the two
sides of (32) is a finite sum  sum_k X_k(u,e,p) Y_k(v,r,q).  Expand every X_k
and Y_k in the tensor Bernstein basis of its box, with rational arithmetic. The
Bernstein coefficients of the difference are then the entries of a product of
two small matrices, and the difference is nonnegative on the pair of boxes if
all the entries are. Boxes are treated separately, and nothing is shared
between neighbours.

The matrix products are evaluated by block_min.cpp in double precision with an
a priori error bound. An entry is accepted there only if it exceeds its error
bound. The few remaining entries are evaluated here exactly.

The link between the tables and (32) is tested separately: at random rational
points the tables must reproduce, exactly, a literal transcription of (32) that
shares no code with them.
"""
import array
import json
import os
import random
import subprocess
import sys
import tempfile
import time
from fractions import Fraction as Fr
from math import comb, lcm

HERE = os.path.dirname(os.path.abspath(__file__))

# Statement of Lemma 6 and of Section 9.1: file, theta, sigma, m, eta, terms.
EPS = Fr(1, 20000)
ROWS = [
    ("row70.json", Fr(34001, 20000), Fr(77950485925286167, 3 * 10**18),
     Fr(7, 10), Fr(1, 20000),
     [(0, 1, Fr(1)), (0, 2, Fr(3, 10)), (1, 2, Fr(1))]),
    ("row40.json", Fr(28001, 20000), Fr(5331998405564551, 6 * 10**16),
     Fr(2, 5), Fr(1, 20000),
     [(0, 1, Fr(0)), (0, 2, Fr(0)), (1, 2, Fr(0))]),
    ("row10.json", Fr(22001, 20000), Fr(183741979280013399, 10**18),
     Fr(1, 10), Fr(1, 2000),
     [(0, 1, Fr(0)), (0, 2, Fr(0)), (1, 2, Fr(0))]),
]

DEG = (4, 3, 4)                 # degrees in u, e, p; enough for every factor
NCOEF = 5 * 4 * 5


class Reject(Exception):
    pass


def need(condition, message):
    if not condition:
        raise Reject(message)


# ----------------------------------------------------------------- data files

def rational(value):
    need(isinstance(value, (str, int)) and not isinstance(value, bool),
         "a number is neither an integer nor a rational string")
    return Fr(value)


class Row:
    """One data file, with the shapes and ranges the text prescribes."""

    def __init__(self, path):
        with open(path) as handle:
            d = json.load(handle)
        self.m = rational(d["m"])
        self.eps = rational(d["eps"])
        self.eta = rational(d["eta"])
        self.sigma = rational(d["sigma"])
        self.beta = 1 - self.m
        self.terms = [(a, k, rational(c)) for a, k, c in d["terms"]]
        self.ug = [rational(x) for x in d["ug"]]
        self.pg = [rational(x) for x in d["pg"]]
        # Fields the text does not name: M intervals in e; (ca, cb, cp)
        # intervals of the knot lists of Gamma_0; sub, parts per interval.
        need(d["M"] == 5, "M")
        need((d["ca"], d["cb"], d["cp"]) == (3, 1, 1), "ca, cb, cp")
        need(d["sub"] == [2, 2, 2], "sub")
        self.eg = [Fr(i, 5) for i in range(6)]
        for name, g, n in (("ug", self.ug, 6), ("pg", self.pg, 4)):
            need(len(g) == n, name + ": length")
            need(g[0] == 0 and g[-1] == 1, name + ": ends")
            need(all(x < y for x, y in zip(g, g[1:])), name + ": order")
        scale = d["scale"]
        need(type(scale) is int and scale > 0, "scale")
        C = d["C"]
        need(len(C) == 7 and all(len(x) == 7 for x in C)
             and all(len(y) == 5 for x in C for y in x), "C: shape")
        need(all(type(z) is int for x in C for y in x for z in y), "C: type")
        self.C = [[[Fr(z, scale) for z in y] for y in x] for x in C]
        G = d["G"]
        need(len(G) == 20 * len(self.terms), "G: length")
        need(all(type(z) is int for z in G), "G: type")
        self.G = [[[[Fr(G[20 * t + 4 * i + 2 * j + k], scale)
                     for k in range(2)] for j in range(2)] for i in range(5)]
                  for t in range(len(self.terms))]
        self.vg = [self.ug[i] for i in (0, 2, 3, 5)]    # Gamma_0, first axis


def check_parameters(row, theta, sigma, m, eta, terms):
    need(row.m == m and row.eps == EPS and row.eta == eta, "m, eps or eta")
    need(1 + row.m + row.eps == theta, "theta")
    need(row.sigma == sigma, "sigma differs from Lemma 6")
    need(row.terms == terms, "terms differ from Section 9.1")
    need(0 < row.m < 1 and row.eps > 0 and row.eta > 0, "signs")
    for a, k, c0 in row.terms:
        need(type(a) is int and type(k) is int and a >= 0 and k >= 1
             and 0 <= c0 <= 1, "term out of range")


# --------------------------------------- polynomials in one and three variables
# One variable: list of coefficients.  Three variables: {(i,j,k): coefficient}.
# The variables are the local coordinates of a box, each running over [0,1].

def pmul(a, b):
    out = [Fr(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] += x * y
    return out


def padd(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)
            for i in range(n)]


def pval(a, x):
    total = Fr(0)
    for c in reversed(a):
        total = total * x + c
    return total


def spline_pieces(knots, degree, lo, hi):
    """Open B-splines on the given distinct knots, as polynomials on [lo,hi].

    [lo,hi] must lie in one knot interval. The local variable is
    (z-lo)/(hi-lo).
    """
    t = [knots[0]] * degree + list(knots) + [knots[-1]] * degree
    z = [lo, hi - lo]
    level = [[Fr(1)] if t[i] < t[i + 1] and t[i] <= lo and hi <= t[i + 1]
             else [Fr(0)] for i in range(len(t) - 1)]
    need(sum(x == [1] for x in level) == 1, "box crosses a knot")
    for j in range(1, degree + 1):
        new = []
        for i in range(len(level) - 1):
            piece = [Fr(0)]
            w = t[i + j] - t[i]
            if w:
                piece = padd(piece, pmul([(z[0] - t[i]) / w, z[1] / w],
                                         level[i]))
            w = t[i + j + 1] - t[i + 1]
            if w:
                piece = padd(piece, pmul([(t[i + j + 1] - z[0]) / w,
                                          -z[1] / w], level[i + 1]))
            new.append(piece)
        level = new
    return level


def mul3(a, b):
    out = {}
    for (i, j, k), x in a.items():
        for (l, m, n), y in b.items():
            key = (i + l, j + m, k + n)
            out[key] = out.get(key, 0) + x * y
    return out


def add3(a, b, factor=1):
    out = dict(a)
    for key, y in b.items():
        out[key] = out.get(key, 0) + factor * y
    return out


def scale3(a, factor):
    return {key: factor * x for key, x in a.items()}


def lift(poly, axis):
    """One-variable polynomial as a polynomial in three variables."""
    out = {}
    for i, x in enumerate(poly):
        if x:
            key = [0, 0, 0]
            key[axis] = i
            out[tuple(key)] = x
    return out


def diff3(a, axis, width):
    out = {}
    for key, x in a.items():
        if key[axis]:
            new = list(key)
            new[axis] -= 1
            out[tuple(new)] = out.get(tuple(new), 0) + key[axis] * x / width
    return out


def tensor(coefficients, pu, pe, pp):
    """Sum of coefficients[i][j][k] * pu[i] * pe[j] * pp[k]."""
    out = {}
    for i, a in enumerate(pu):
        for j, b in enumerate(pe):
            for k, c in enumerate(pp):
                w = coefficients[i][j][k]
                if not w:
                    continue
                for x, ax in enumerate(a):
                    for y, by in enumerate(b):
                        v = w * ax * by
                        if v:
                            for z, cz in enumerate(c):
                                if cz:
                                    key = (x, y, z)
                                    out[key] = out.get(key, 0) + v * cz
    return out


# z^i = sum_{j>=i} C(j,i)/C(n,i) * (j-th Bernstein polynomial of degree n).
# The rational factors are kept as integers over 3 (n = 3) and 12 (n = 4).
OVER = {3: 3, 4: 12}
TO_BERNSTEIN = {n: [[OVER[n] * comb(j, i) // comb(n, i) for i in range(n + 1)]
                    for j in range(n + 1)] for n in (3, 4)}
for n in (3, 4):
    if any(OVER[n] % comb(n, i) for i in range(n + 1)):
        raise ArithmeticError("common denominator")


def bernstein(a):
    """Bernstein coefficients of degree DEG, as a flat list (u, e, p order)."""
    for key, x in a.items():
        need(x == 0 or all(i <= n for i, n in zip(key, DEG)), "degree")
    below = lcm(*(Fr(x).denominator for x in a.values()))
    cur = {key: Fr(x).numerator * (below // Fr(x).denominator)
           for key, x in a.items() if x}
    for axis, n in enumerate(DEG):
        rule = TO_BERNSTEIN[n]
        below *= OVER[n]
        new = {}
        for key, x in cur.items():
            i = key[axis]
            for j in range(i, n + 1):
                k = key[:axis] + (j,) + key[axis + 1:]
                new[k] = new.get(k, 0) + rule[j][i] * x
        cur = new
    return [Fr(cur.get((i, j, k), 0), below) for i in range(DEG[0] + 1)
            for j in range(DEG[1] + 1) for k in range(DEG[2] + 1)]


# ------------------------------------------------------------------ the boxes

def bisect(knots):
    out = []
    for a, b in zip(knots, knots[1:]):
        out += [a, (a + b) / 2]
    return out + [knots[-1]]


class Tables:
    """All polynomials of one row on all boxes.

    With x = (u,e,p) and y = (v,r,q), half of (left side - right side) of (32)
    is  sum_k a_k(x) b_k(y),  and the whole is the sum of this and of its
    exchange. The first four b_k are 1, v, r, vr. The remaining ones carry the
    corrections, through  d = 1 - (1-p)(1-q):

        -d (1-pu) H Gamma_0(y)
            = sum_h [ -(1-pu) H_h(x) ] [ r^h Gamma_0(y) ]
            + sum_h [ (1-p)(1-pu) H_h(x) ] [ (1-q) r^h Gamma_0(y) ] ,

    where g = sum_h g_h(e) r^h and H_h is (30) for g_h.
    """

    def __init__(self, row):
        self.row = row
        self.cuts = [bisect(row.ug), bisect(row.eg), bisect(row.pg)]
        self.shape = [len(c) - 1 for c in self.cuts]
        for a, k, c0 in row.terms:
            need(c0 == 0 or c0 in self.cuts[1], "break of g inside a box")
        self.joint = any(c0 == 0 for a, k, c0 in row.terms)
        need(all((c0 == 0) == self.joint for a, k, c0 in row.terms),
             "both types of g in one row")
        self.pieces = []
        for axis, (knots, degree) in enumerate(
                ((row.ug, 2), (row.eg, 2), (row.pg, 2))):
            self.pieces.append([spline_pieces(knots, degree, a, b)
                                for a, b in zip(self.cuts[axis],
                                                self.cuts[axis][1:])])
        self.gpieces = [[spline_pieces(row.vg, 2, a, b)
                         for a, b in zip(self.cuts[0], self.cuts[0][1:])]]
        for axis in (1, 2):
            self.gpieces.append(
                [spline_pieces([Fr(0), Fr(1)], 1, a, b)
                 for a, b in zip(self.cuts[axis], self.cuts[axis][1:])])
        self.nterms = 4 + 2 * sum(len(self.g_expansion(k, c0, 0))
                                  for a, k, c0 in row.terms)

    def boxes(self):
        return [(i, j, k) for i in range(self.shape[0])
                for j in range(self.shape[1]) for k in range(self.shape[2])]

    def g_expansion(self, k, c0, ie):
        """Coefficients g_h(e) of r^h, in the local variable of e-interval ie,
        as pairs (g_h, derivative of g_h with respect to e)."""
        lo, hi = self.cuts[1][ie], self.cuts[1][ie + 1]
        out = []
        if c0 == 0:
            for h in range(k + 1):
                power = [Fr(1)]
                for _ in range(k - h):
                    power = pmul(power, [1 - lo, lo - hi])
                out.append([(-1) ** h * comb(k, h) * x for x in power])
        elif hi <= c0:
            power = [Fr(1)]
            for _ in range(k):
                power = pmul(power, [1 - lo / c0, (lo - hi) / c0])
            out.append(power)
        else:
            out.append([Fr(0)])
        return [(g, [i * x / (hi - lo) for i, x in enumerate(g)][1:]
                 or [Fr(0)]) for g in out]

    def potential(self, box):
        row = self.row
        phi = tensor(row.C, *(self.pieces[ax][box[ax]] for ax in range(3)))
        e0, e1 = self.cuts[1][box[1]], self.cuts[1][box[1] + 1]
        return add3(phi, lift([1 - e0, e0 - e1], 1), row.eta * row.beta)

    def box(self, box):
        """(a, b, a1_cross, av_cross, L, checks) for one box, as Bernstein
        coefficient lists. The two 'cross' lists replace a[0] and a[1] when the
        factor zeta is split off, see run_pairs."""
        row, beta = self.row, self.row.beta
        lo = [self.cuts[ax][box[ax]] for ax in range(3)]
        wd = [self.cuts[ax][box[ax] + 1] - lo[ax] for ax in range(3)]
        U, E, P = (lift([lo[ax], wd[ax]], ax) for ax in range(3))
        one = {(0, 0, 0): Fr(1)}
        cP = add3(one, P, -1)                       # 1 - p
        cE = add3(one, E, -beta)                    # 1 - beta e
        s = add3(one, mul3(P, U), -1)               # 1 - p u

        phi = self.potential(box)
        phi_u = diff3(phi, 0, wd[0])
        phi_e = diff3(phi, 1, wd[1])
        phi_f = scale3(phi_e, -1 / beta)

        # zeta-factor of (32), shared equally:  L(x) + L(y).
        L = add3(mul3(mul3(s, s), phi_u), one, -beta / 2 + row.eps / 2)
        L = add3(L, E, beta)
        # Delta-factor of (32):  n(x) + v w(x)  plus exchange.
        n = mul3(mul3(s, cP), phi_f)
        w = mul3(mul3(s, P), phi_f)
        # Delta = (1 - beta e) - beta r,  zeta = (1 - u) - v.
        a1x = mul3(cE, n)
        avx = mul3(cE, w)
        a = [add3(mul3(add3(one, U, -1), L), a1x), add3(avx, L, -1),
             scale3(n, -beta), scale3(w, -beta)]
        b = [one, U, E, mul3(U, E)]

        for t, (ta, k, c0) in enumerate(row.terms):
            gamma = tensor(row.G[t], *(self.gpieces[ax][box[ax]]
                                       for ax in range(3)))
            weight = s
            for _ in range(ta):
                weight = mul3(weight, cP)
            linear = add3(one, P, -(2 + ta))        # 1 - (2+a) p
            bend = mul3(E, add3(one, E, -beta / 2))  # e (1 - beta e/2)
            rh = one
            for g, dg in self.g_expansion(k, c0, box[1]):
                H = add3(mul3(linear, lift(g, 1)), mul3(bend, lift(dg, 1)), -1)
                X = mul3(weight, H)
                Y = mul3(rh, gamma)
                a += [scale3(X, -1), mul3(cP, X)]
                b += [Y, mul3(cP, Y)]
                rh = mul3(rh, E)
        need(len(a) == len(b) == self.nterms, "number of products")
        signs = [bernstein(f) for f in (phi, phi_u, phi_f)]
        # Only the entries for h = 0 are Gamma_0 itself; the others are its
        # products with nonnegative factors.
        signs += [bernstein(f) for f in b[4:]]
        return ([bernstein(f) for f in a], [bernstein(f) for f in b],
                bernstein(a1x), bernstein(avx), bernstein(L), signs)

    def region(self, bx, by):
        """None if the pair of boxes need not be tested, otherwise 'inside' or
        'cross' according to the position with respect to u+v = 1."""
        (u0, u1), (v0, v1) = ((self.cuts[0][b[0]], self.cuts[0][b[0] + 1])
                              for b in (bx, by))
        (e0, e1), (r0, r1) = ((self.cuts[1][b[1]], self.cuts[1][b[1] + 1])
                              for b in (bx, by))
        if u0 + v0 >= 1:
            return None                 # u+v <= 1 only at a corner
        if self.joint and e0 + r0 >= 1:
            return None                 # all corrections vanish
        need(self.row.beta * (e1 + r1) <= 1, "Delta negative on a tested pair")
        return "inside" if u1 + v1 <= 1 else "cross"


# --------------------------------------------------- conditions on Phi, Gamma_0

def check_potential(row, tables):
    """(28) and C^1, apart from the signs, which are checked box by box."""
    # Sufficient sign conditions named in the text.
    C = row.C
    for i in range(7):
        for j in range(7):
            for k in range(5):
                need(C[i][j][k] >= 0, "C: negative coefficient")
                need(i == 0 or C[i][j][k] >= C[i - 1][j][k],
                     "C: not monotone in u")
                need(j == 0 or C[i][j][k] <= C[i][j - 1][k],
                     "C: not monotone in e")
    need(all(x >= 0 for t in row.G for i in t for j in i for x in j),
         "G: negative coefficient")
    # C^1 matching of the one-variable pieces at every subdivision point.
    for axis in range(3):
        cuts, pieces = tables.cuts[axis], tables.pieces[axis]
        for i in range(1, len(pieces)):
            wl, wr = cuts[i] - cuts[i - 1], cuts[i + 1] - cuts[i]
            for left, right in zip(pieces[i - 1], pieces[i]):
                need(sum(left) == right[0], "spline: jump")
                need(sum(j * x for j, x in enumerate(left)) / wl
                     == right[1] / wr, "spline: jump in the derivative")
    # sigma = integral of Phi(p,1,0) over p, from the polynomial pieces.
    total = Fr(0)
    for ip in range(tables.shape[2]):
        phi = tables.potential((tables.shape[0] - 1, 0, ip))
        width = tables.cuts[2][ip + 1] - tables.cuts[2][ip]
        for (i, j, k), x in phi.items():
            if j == 0:                      # local e = 0, local u = 1
                total += x * width / (k + 1)
    need(total == row.sigma, "sigma is not the integral of Phi(p,1,0)")


# ------------------------------------------- literal transcription of (32), (30)

def basis_value(knots, degree, z, derivative=False):
    """Values (or derivatives) at z of the open B-splines, by the recurrence
    and the derivative formula of Section 9.1."""
    t = [knots[0]] * degree + list(knots) + [knots[-1]] * degree
    last = max(i for i in range(len(t) - 1) if t[i] < t[i + 1])

    def B(i, j):
        if j == 0:
            if t[i] == t[i + 1]:
                return Fr(0)
            inside = t[i] <= z < t[i + 1] or (i == last and z == t[i + 1])
            return Fr(int(inside))
        out = Fr(0)
        if t[i + j] > t[i]:
            out += (z - t[i]) / (t[i + j] - t[i]) * B(i, j - 1)
        if t[i + j + 1] > t[i + 1]:
            out += ((t[i + j + 1] - z) / (t[i + j + 1] - t[i + 1])
                    * B(i + 1, j - 1))
        return out

    count = len(t) - degree - 1
    if not derivative:
        return [B(i, degree) for i in range(count)]
    out = []
    for i in range(count):
        x = Fr(0)
        if t[i + degree] > t[i]:
            x += degree * B(i, degree - 1) / (t[i + degree] - t[i])
        if t[i + degree + 1] > t[i + 1]:
            x -= (degree * B(i + 1, degree - 1)
                  / (t[i + degree + 1] - t[i + 1]))
        out.append(x)
    return out


def literal(row, x, y):
    """Left side minus right side of (32) at x = (u,e,p), y = (v,r,q)."""
    (u, e, p), (v, r, q) = x, y
    beta, d = row.beta, p + q - p * q
    zeta, Delta = 1 - u - v, 1 - beta * (e + r)

    def contract(A, a, b, c):
        return sum(A[i][j][k] * a[i] * b[j] * c[k] for i in range(len(a))
                   for j in range(len(b)) for k in range(len(c)))

    def phi_u_and_f(u, e, p):
        bu, be, bp = (basis_value(g, 2, z) for g, z in
                      ((row.ug, u), (row.eg, e), (row.pg, p)))
        du = basis_value(row.ug, 2, u, True)
        de = basis_value(row.eg, 2, e, True)
        return (contract(row.C, du, be, bp),
                -(contract(row.C, bu, de, bp) - row.eta * beta) / beta)

    def gamma(t, u, e, p):
        return contract(row.G[t], basis_value(row.vg, 2, u),
                        [1 - e, e], [1 - p, p])

    def H(a, k, c0, p, e, r):
        if c0 == 0:
            base, slope = 1 - e - r, Fr(-1)
        else:
            base, slope = 1 - e / c0, -1 / c0
        if base < 0:
            return Fr(0)
        g, ge = base**k, k * base**(k - 1) * slope
        return (1 - p)**a * ((1 - (2 + a) * p) * g
                             - e * (1 - beta * e / 2) * ge)

    pu, pf = phi_u_and_f(u, e, p)
    qv, qh = phi_u_and_f(v, r, q)
    left = zeta * ((1 - p * u)**2 * pu + (1 - q * v)**2 * qv
                   - beta * (1 - e - r) + row.eps)
    left += Delta * ((1 - p * u) * (1 - p + p * v) * pf
                     + (1 - q * v) * (1 - q + q * u) * qh)
    right = Fr(0)
    for t, (a, k, c0) in enumerate(row.terms):
        right += d * (1 - p * u) * H(a, k, c0, p, e, r) * gamma(t, v, r, q)
        right += d * (1 - q * v) * H(a, k, c0, q, r, e) * gamma(t, u, e, p)
    return left - right


def bernstein_weights(local):
    axes = [[comb(n, i) * z**i * (1 - z)**(n - i) for i in range(n + 1)]
            for z, n in zip(local, DEG)]
    return [a * b * c for a in axes[0] for b in axes[1] for c in axes[2]]


def check_tables(row, tables, samples, seed=838):
    """Compare the tables with the literal inequality at random points."""
    rng = random.Random(seed)
    boxes, done, straddling = tables.boxes(), 0, 0
    while done < samples:
        bx, by = rng.choice(boxes), rng.choice(boxes)
        lx = [Fr(rng.randint(1, 96), 97) for _ in range(3)]
        ly = [Fr(rng.randint(1, 96), 97) for _ in range(3)]
        x, y = ([tables.cuts[ax][b[ax]] + l[ax] * (tables.cuts[ax][b[ax] + 1]
                                                   - tables.cuts[ax][b[ax]])
                 for ax in range(3)] for b, l in ((bx, lx), (by, ly)))
        kind = tables.region(bx, by)
        if kind is None or x[0] + y[0] > 1 or (tables.joint
                                               and x[1] + y[1] > 1):
            continue
        wx, wy = bernstein_weights(lx), bernstein_weights(ly)
        (ax, bbx, a1x, avx, Lx, _), (ay, bby, a1y, avy, Ly, _) = (
            tables.box(bx), tables.box(by))

        def at(table, weights):
            return sum(c * w for c, w in zip(table, weights))

        def total(ax, ay):
            return (sum(at(f, wx) * at(g, wy) for f, g in zip(ax, bby))
                    + sum(at(f, wy) * at(g, wx) for f, g in zip(ay, bbx)))

        if kind == "cross":
            straddling += 1
            value = (total([a1x, avx] + ax[2:], [a1y, avy] + ay[2:])
                     + (1 - x[0] - y[0]) * (at(Lx, wx) + at(Ly, wy)))
        else:
            value = total(ax, ay)
        need(value == literal(row, x, y), "tables disagree with (32)")
        done += 1
    return done, straddling


# ----------------------------------------------------------- pairs of boxes

def exact_entry(tables, cache, i, j, ii, jj, mode, boxes):
    """One Bernstein coefficient of a pair of boxes, exactly."""
    if len(cache) > 60:
        cache.clear()
    for n in (i, j):
        if n not in cache:
            cache[n] = tables.box(boxes[n])
    (ax, bx, a1x, avx, Lx, _), (ay, by, a1y, avy, Ly, _) = cache[i], cache[j]
    if mode:
        ax, ay = [a1x, avx] + ax[2:], [a1y, avy] + ay[2:]
    value = (sum(f[ii] * g[jj] for f, g in zip(ax, by))
             + sum(f[jj] * g[ii] for f, g in zip(ay, bx)))
    if mode == 2:
        z = 1 - tables.cuts[0][boxes[i][0]] - tables.cuts[0][boxes[j][0]]
        value += z * (Lx[ii] + Ly[jj])
    return value


def compile_loop(directory):
    binary = os.path.join(directory, "block_min")
    compiler = os.environ.get("CXX", "c++")
    base = [compiler, "-std=c++17", "-O3", "-o", binary,
            os.path.join(HERE, "block_min.cpp")]
    for extra in (["-march=native"], []):
        if subprocess.run(base + extra, stderr=subprocess.DEVNULL).returncode == 0:
            return binary
    subprocess.run(base, check=True)
    return binary


def run_pairs(tables, directory, binary):
    """Inequality (32) on all pairs of boxes.

    Pairs inside u+v <= 1: all Bernstein coefficients must be >= 0 (mode 0).
    Pairs across u+v = 1: write the difference as R + zeta (L(x)+L(y)). On the
    part with zeta >= 0 it is a convex combination of R (mode 1) and of
    R + z (L(x)+L(y)) (mode 2), where z is the largest value of zeta on the
    pair, so it suffices to test the coefficients of these two.
    """
    boxes = tables.boxes()
    path = os.path.join(directory, "tables.bin")
    with open(path, "wb") as handle:
        array.array("q", [len(boxes), NCOEF, tables.nterms]).tofile(handle)
        for box in boxes:
            a, b, a1, av, L, signs = tables.box(box)
            need(all(x >= 0 for f in signs for x in f),
                 "Phi, Phi_u, -Phi_e or Gamma_0 not shown nonnegative")
            flat = array.array("d")
            for f in a + b + [a1, av, L]:
                flat.extend([float(x) for x in f])
            need(all(x == 0 or 1e-60 < abs(x) < 1e60 for x in flat), "range")
            flat.tofile(handle)
        # For each ordered pair of boxes: 0 skip, 1 inside, 2 cross; and z.
        kinds, zs = array.array("b"), array.array("d")
        for x in boxes:
            for y in boxes:
                kinds.append({None: 0, "inside": 1, "cross": 2}
                             [tables.region(x, y)])
        for x in boxes:
            for y in boxes:
                zs.append(float(1 - tables.cuts[0][x[0]] - tables.cuts[0][y[0]]))
        kinds.tofile(handle)
        zs.tofile(handle)
    out = subprocess.run([binary, path], stdout=subprocess.PIPE, text=True)
    os.unlink(path)
    lines = out.stdout.split("\n")
    need(out.returncode == 0 and lines and lines[-2:-1] == ["end"],
         "pair loop: " + (lines[0] if lines else "no output"))
    count, smallest, open_entries = {}, {}, []
    for line in lines[:-2]:
        f = line.split()
        if f[0] == "count":
            count = {"pairs": int(f[1]), "entries": int(f[2])}
        elif f[0] == "min":
            smallest[int(f[1])] = (float.fromhex(f[2]), float.fromhex(f[3]),
                                   [int(z) for z in f[4:]])
        elif f[0] == "open":
            open_entries.append([int(z) for z in f[1:]])
        else:
            raise Reject("pair loop: unknown output")
    found = [tables.region(x, y) for i, x in enumerate(boxes)
             for y in boxes[i:]]
    inside, cross = found.count("inside"), found.count("cross")
    need(count["pairs"] == inside + cross
         and count["entries"] == NCOEF**2 * (inside + 2 * cross),
         "pair loop: number of pairs")
    cache = {}
    # The smallest entries must agree with exact arithmetic, within the bound.
    for mode, (value, bound, where) in smallest.items():
        exact = exact_entry(tables, cache, *where, mode, boxes)
        need(abs(exact - Fr(value)) <= Fr(bound), "pair loop: error bound")
    for i, j, ii, jj, mode in sorted(open_entries):
        value = exact_entry(tables, cache, i, j, ii, jj, mode, boxes)
        need(value >= 0, "(32): negative Bernstein coefficient")
    count.update(open=len(open_entries), smallest={
        mode: v[0] for mode, v in smallest.items()})
    return count


# ---------------------------------------------------------------------- main

def check_row(directory, spec, binary, workspace, samples=60, verbose=True):
    name, theta, sigma, m, eta, terms = spec
    start = time.time()
    row = Row(os.path.join(directory, name))
    check_parameters(row, theta, sigma, m, eta, terms)
    tables = Tables(row)
    check_potential(row, tables)
    done, straddling = check_tables(row, tables, samples)
    result = run_pairs(tables, workspace, binary)
    if verbose:
        print(f"{name}: theta = {theta}, sigma = {sigma}")
        print(f"  tables equal (32) at {done} random rational points "
              f"({straddling} in boxes across u+v=1)")
        print(f"  {result['pairs']} pairs of boxes, {result['entries']} "
              "Bernstein coefficients, all >= 0")
        low = result["smallest"]
        print("  smallest: " + ", ".join(
            f"{label} {low[mode]:.3e}" for mode, label in
            ((0, "inside"), (1, "across at zeta=0"),
             (2, "across at largest zeta")) if mode in low))
        print(f"  entries left to exact arithmetic: {result['open']}"
              f"   [{time.time() - start:.0f} s]", flush=True)
    return result


def main(argv):
    if len(argv) != 2:
        sys.exit(__doc__)
    try:
        with tempfile.TemporaryDirectory() as workspace:
            binary = compile_loop(workspace)
            for spec in ROWS:
                check_row(argv[1], spec, binary, workspace)
    except (Reject, KeyError, ValueError, TypeError, ZeroDivisionError,
            OSError) as problem:
        print("REJECTED:", repr(problem))
        return 1
    print("Lemma 6: the three certified pairs (theta, sigma) hold.")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
