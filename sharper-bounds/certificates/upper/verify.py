#!/usr/bin/env python3
"""Verify the finite upper bound for Erdős problem 838 with integer arithmetic.

Run with Python 3.9 or later. No third-party modules are used. The digest
identifies the supplied data. verify() performs the mathematical checks
without relying on this digest or on an optimization program.
"""

from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
import json
from math import comb, lcm
from pathlib import Path
import sys


DIGEST = "1dc25413db1069a87443d699677ba9f381c3eb61c9f9eb886b8dd4cd301c432e"
PROB = 10**14         # Split probability denominator
RATE = 10**12         # Normalized rate denominator
PATH = 1 << 44        # Scale for conditional prefix weights
Q = 1 << 52           # Units per bit
GRID = 15
M = 1 << GRID
ROUND = 4 + Q // (4*M*M)
TARGET = Fraction(44326, 100000)


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def integer(x, a, b):
    check(type(x) is int and a <= x <= b, "integer out of range")
    return x


def array(x, n=None):
    check(type(x) is list and (n is None or len(x) == n), "array format")
    return x


def make_log():
    """Lower bounds for Q log2(1 + i/M), 0 <= i <= M."""
    scale = 1 << 88
    w = [0]
    for j in range(M, 2*M):
        d = 2*j + 1
        z = sum(2*scale // (k*d**k) for k in (1, 3, 5))
        w.append(w[-1] + z)
    d = 2*M + 1
    check(2*scale*d**2 < 7*d**7*(d**2 - 1), "logarithm tail")
    a = w[-1]
    lo = [x*Q // (a + 4*M) for x in w]
    for i, v in enumerate(lo):
        check((w[i] + 4*i)*Q <= (v + 2)*a, "logarithm grid")
    return lo


LOG = make_log()


@lru_cache(maxsize=24000)
def loglo(x):
    """For positive integer x, return a lower bound with error <= ROUND."""
    k = x.bit_length() - 1
    a, r = divmod(x << GRID, 1 << k)
    i = a - M
    return k*Q + LOG[i] + ((LOG[i+1] - LOG[i])*r >> k)


def entropy(counts):
    """A lower bound for total times Shannon entropy, in units of 1/Q."""
    total = sum(counts)
    if not total:
        return 0
    lower = total*(loglo(total) - ROUND)
    return max(0, lower - sum(x*loglo(x) for x in counts if x))


def canonical(A, B, a, b):
    """X <= a or Y >= B-b. Remove forced segments, then use symmetry."""
    check(0 <= a <= A and 0 <= b <= B, "clipping parameters")
    if a == 0:
        B, a = b, A
    elif b == 0:
        A, b = a, B
    if a == A or b == B:
        a, b = A, B
    return (B, A, b, a) if A > B else (A, B, a, b)


def box(A, B):
    return canonical(A, B, A, B)


def parts(domain, t, x):
    """Domains before and after the prescribed point (x,t-x)."""
    A, B, a, b = domain
    y = B - t + x
    check(0 <= x <= A and 0 <= y <= B and (x <= a or y <= b), "infeasible pin")
    if x <= a and y <= b:
        return box(x, t-x), box(A-x, y)
    if x <= a:
        return box(x, t-x), canonical(A-x, y, a-x, b)
    return canonical(x, t-x, a, b-y), box(A-x, y)


class Rectangles:
    """Check all reachable rules and return their caps and entropy vectors."""

    def __init__(self, R, table):
        self.R = R
        self.table = array(table)
        check(table and table[0] == [], "empty rule")
        self.memo = {0: (0, [0]*R)}
        self.pending = set()

    def combine(self, h, z, left, right):
        integer(h, 1, self.R)
        integer(z, 1, PROB-1)
        check(max(left[0], right[0]) <= h, "increasing margin")
        binary = entropy([z, PROB-z])
        rate = []
        for i, (a, b) in enumerate(zip(left[1], right[1]), 1):
            credit = binary if i == h else 0
            rate.append((z*a + (PROB-z)*b + credit) // PROB)
        return h, rate

    def pin(self, domain, t, node):
        """Return least and greatest reachable X, then the code for this tree."""
        if len(array(node)) == 3:
            x, lref, rref = node
            integer(x, 0, domain[0])
            c, d = parts(domain, t, x)
            h, p = self.visit(lref, c)
            k, q = self.visit(rref, d)
            return x, x, (max(h, k), [m+n for m, n in zip(p, q)])
        h, z, left, right = array(node, 4)
        integer(h, 1, self.R)
        i, j, lo = self.pin(domain, t, left)
        k, m, hi = self.pin(domain, t, right)
        check(j+h <= k, "pin gap")
        return i, m, self.combine(h, z, lo, hi)

    def visit(self, key, domain):
        integer(key, 0, len(self.table)-1)
        if key == 0:
            return self.memo[0]
        rec = array(self.table[key])
        check(len(rec) >= 5 and tuple(rec[:4]) == domain
              and all(type(x) is int for x in rec[:4]), "wrong rectangle")
        if key in self.memo:
            return self.memo[key]
        check(key not in self.pending, "recursive rectangle")
        self.pending.add(key)
        A, B, a, b = domain
        t = integer(rec[4], -self.R, A+B-1)
        check(A > 0, "nonempty rectangle")
        if t < 0:
            s = -t
            array(rec, 5)
            check(a == A and b == B and A % s == B % s == 0, "uniform paths")
            rate = [0]*self.R
            rate[s-1] = loglo(comb((A+B)//s, A//s))
            out = s, rate
        elif t == 0:
            array(rec, 11)
            h, x, y, z, lref, rref = rec[5:]
            integer(h, 1, self.R)
            integer(x, 0, A-h)
            integer(y, 0, B-h)
            check(a == A and b == B, "square in a clipped rectangle")
            lo = self.visit(lref, canonical(A, B, x, y))
            hi = self.visit(rref, canonical(A, B, A-h-x, B-h-y))
            out = self.combine(h, z, lo, hi)
        else:
            array(rec, 6)
            _, _, out = self.pin(domain, t, rec[5])
        self.pending.remove(key)
        self.memo[key] = out
        return out

    def complete(self):
        check(len(self.memo) == len(self.table), "unused rule")


def visible(width, edges, totals, depth):
    """Last-letter conditional entropy given a full start and depth letters.

    Each row stores lower bounds on prefix flow, in units of 1/PATH.
    At the last step we keep the observed letter and sum over hidden ends.
    """
    def walk(v, weights, ell):
        if ell == 0:
            counts = []
            for dest, moves in edges[v]:
                c = 0
                for x, y, n in moves:
                    if weights[x]:
                        c += weights[x]*n // totals[v][x]
                counts.append(c)
            return entropy(counts)
        bits = 0
        for dest, moves in edges[v]:
            row = [0]*(1+width[dest])
            for x, y, n in moves:
                if weights[x]:
                    row[y] += weights[x]*n // totals[v][x]
            if any(row):
                bits += walk(dest, row, ell-1)
        return bits

    out = 0
    for v, row in enumerate(totals):
        for h, n in enumerate(row):
            if n:
                weights = [0]*len(row)
                weights[h] = n*PATH
                out += walk(v, weights, depth)
    return out // PATH


def verify_phase(cert, claim):
    """Verify geometry, stationarity and all normalized tail rates."""
    R, k, ell, width, options, table = array(cert, 6)
    integer(R, 2, 200)
    integer(k, 1, R-1)
    integer(ell, 0, 10)
    Z = len(array(width))
    check(1 <= Z <= 1000, "visible states")
    array(options, Z)
    array(claim, R)
    for w in width:
        integer(w, 0, 100)
    code = Rectangles(R, table)
    reward = [0]*R
    time_mass = 0
    outgoing = [[[] for _ in range(w+1)] for w in width]
    incoming = [[0]*(w+1) for w in width]
    edges = [[] for _ in width]
    for v, labels in enumerate(options):
        prev = None
        for opt in array(labels):
            u, d, dest, steps = array(opt, 4)
            integer(d, 1, 5000)
            integer(u, -5000, 5000)
            integer(dest, 0, Z-1)
            if prev is not None:
                low, high = prev
                check(low+R <= u and d-u+R <= high, "visible separation")
            prev = (u+k*width[dest], d-u-k*width[dest])
            limit = R if width[v] == width[dest] == 0 else k
            seen = set()
            moves = []
            check(bool(array(steps)), "empty action")
            for entry in steps:
                x, y, n, rule = array(entry, 4)
                integer(x, 0, width[v])
                integer(y, 0, width[dest])
                integer(n, 1, 10**18)
                check((x, y) not in seen, "duplicate move")
                seen.add((x, y))
                moves.append((x, y, n))
                outgoing[v][x].append(n)
                incoming[dest][y] += n
                t = u + k*(y-x)
                check(0 <= t <= d, "invalid step")
                cap, r = code.visit(rule, box(t, d-t))
                check(cap <= limit, "premature rectangle")
                time_mass += n*d
                for i, b in enumerate(r):
                    reward[i] += n*b
            edges[v].append((dest, moves))

    code.complete()
    totals = [[sum(row) for row in states] for states in outgoing]
    check(time_mass > 0 and totals == incoming, "unbalanced flow")
    joint = sum(entropy(row) for states in outgoing for row in states)
    top = min(joint, visible(width, edges, totals, ell))
    reward[R-1] += top
    reward[k-1] += joint - top
    slack = 0
    for i in reversed(range(R)):
        given = integer(claim[i], 0, R*RATE)
        slack += reward[i]*R*RATE // (time_mass*Q) - given
        check(slack >= 0, "unjustified tail rate")
    check(any(claim), "zero phase")


def schedule(H, W, slots, rates):
    """Integrate the piecewise constant density at all its breakpoints."""
    integer(H, 1, 10**9)
    integer(W, 1, 10**18)
    L = lcm(*range(1, 1+max(map(len, rates))))
    xscale = H*L
    yscale = W*RATE*L
    changes = defaultdict(int)
    changes[0] = changes[xscale] = 0
    base = 0
    used = set()
    for entry in array(slots):
        p, a, b, z = array(entry, 4)
        integer(p, 0, len(rates)-1)
        integer(a, 0, H-1)
        integer(b, a+1, H)
        integer(z, 1, 10**18)
        used.add(p)
        R = len(rates[p])
        for j, c in enumerate(rates[p], 1):
            if c:
                step = j*(L//R)
                rise = z*c*R*(L//j)
                changes[a*step] += rise
                changes[b*step] -= rise
        base += z*(b*b-a*a)
    check(len(used) == len(rates), "unused phase")

    prev = slope = area = 0
    for x, delta in sorted(changes.items()):
        area += (x-prev)*slope
        check(area <= x*yscale, "excess cumulative density")
        slope += delta
        check(slope >= 0, "negative density")
        prev = x
    check(prev == xscale and slope == 0, "schedule endpoints")
    mass = Fraction(area, xscale*yscale)
    cost = Fraction(base, 2*W*H*H) + 1 - mass
    check(cost <= TARGET, "target exceeded")
    return len(changes), mass, cost


def verify(data):
    H, W, slots, rates, phases = array(data, 5)
    check(bool(array(phases)), "no phases")
    array(rates, len(phases))
    for i, cert in enumerate(phases):
        try:
            verify_phase(cert, rates[i])
        except ValueError as exc:
            raise ValueError(f"phase {i}: {exc}") from exc
    points, mass, cost = schedule(H, W, slots, rates)
    rules = sum(len(p[-1])-1 for p in phases)
    print(f"{len(phases)} phases, {rules} rules, {len(slots)} intervals, "
          f"{points} endpoints")
    print("F(1) =", mass)
    print("Cost =", cost)
    print("Upper bound verified:", TARGET)
    return cost


def main():
    check(len(sys.argv) <= 2, "usage: python3 verify.py [schedule.json]")
    path = (Path(sys.argv[1]) if len(sys.argv) == 2
            else Path(__file__).with_name("schedule.json"))
    raw = path.read_bytes()
    check(sha256(raw).hexdigest() == DIGEST, "wrong file digest")
    verify(json.loads(raw))


if __name__ == "__main__":
    main()
