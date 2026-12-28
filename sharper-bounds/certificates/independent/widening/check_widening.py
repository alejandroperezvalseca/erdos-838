#!/usr/bin/env python3
"""Independent checker for the finite check of Section 10.9 and the evaluation
of Section 10.10.

    python3 check_widening.py ../../widening/data.json

Only the Python standard library and a C++17 compiler (g++ or clang++, or the
one named in the environment variable CXX) are needed.  The exit status is 0 if
and only if every part of the check passes.

Division of labour
  * This file: format of the data, the subdivision trees, the analytic
    omissions (exact integers), the tables of cell masses and logarithms
    (integers at scale 2^-128 with a stated error), and the weights.
  * cells.cpp: the sums over cells of marks in binary64 with proved outward
    margins.  See README.md for the error analysis.
"""

import argparse
import array
import hashlib
import json
import math
import os
import shutil
import struct
import subprocess
import sys
import tempfile
import time
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))

# ---------------------------------------------------------------- the article

ROWS = [[1, 5, 7, 4], [3, 10, 11, 10]]          # m = 1/5, a = 7/4; 3/10, 11/10
FACE_FACTOR = [49, 50]
SHA256 = "a5505e28f24a3908785cd07ecda6842080eae1097a78ee4869edad64acaa01af"
MESHES = dict(zip("abcdefghijklmno",
                  (12, 16, 24, 32, 48, 64, 96, 128, 160, 192, 256, 320, 384,
                   512, 768)))
# Leaves (numerical, analytic) and cells in the table of Section 10.9.
TABLE = {"face": (2687, 74, 27650304), "box": (14030, 225, 175669568)}
CLAIM = Fraction(39363417438817, 10**14)

UNIT = 1 << 16                    # unit of gamma, sqrt(s), sqrt(t)
MARK = 1 << 26                    # unit of the marks
DOMAIN = {                        # end of Section 10.7
    "face": ((0, 15 * UNIT // 16), (0, 8 * UNIT)),
    "box": ((0, UNIT // 2), (0, 8 * UNIT), (0, 3 * UNIT)),
}


class Reject(Exception):
    """The data do not pass."""


# ------------------------------------------------------ steps 1, 2, 3 and 5

def load(raw):
    """Step 1.  Return the data after the test of the format."""
    def no_duplicates(pairs):
        d = dict(pairs)
        if len(d) != len(pairs):
            raise Reject("duplicate key")
        return d
    try:
        data = json.loads(raw, object_pairs_hook=no_duplicates)
    except ValueError as e:
        raise Reject("not JSON: %s" % e)
    if not isinstance(data, dict) or \
            set(data) != {"rows", "face_factor", "face", "box"}:
        raise Reject("wrong keys")
    if json.dumps(data["rows"]) != json.dumps(ROWS):
        raise Reject("wrong rows")
    if json.dumps(data["face_factor"]) != json.dumps(FACE_FACTOR):
        raise Reject("wrong face_factor")
    for name in DOMAIN:
        if not isinstance(data[name], str):
            raise Reject("%s is not a string" % name)
    return data


def omissible(name, box):
    """Step 3: is the closed box contained in ONE region of Section 10.7?

    s = S^2/2^32 and gamma = G/2^16, so all comparisons are between integers.
    The least value of a product of nonnegative coordinates is at the lower
    ends; the least alpha is 1 - gamma_1.
    """
    (g0, g1), (s0, _) = box[0], box[1]
    if s0 * s0 * g0 >= 4 << 48:                              # s gamma >= 4
        return True
    if name == "box":
        t0 = box[2][0]
        if t0 * t0 * (UNIT - g1) >= 4 << 48:                 # t alpha >= 4
            return True
        if 16 * g1 <= UNIT and s0 * s0 >= 24 << 32:          # small gamma
            return True
    return False


def read_tree(name, text):
    """Steps 2, 3, 5.  Return ([(letter, box, position)], analytic leaves).

    The domain is put on a stack.  Each split replaces a box by two closed
    boxes whose union it is, and each leaf removes one box.  If the text ends
    exactly when the stack is empty, the leaves cover the domain.
    """
    stack = [DOMAIN[name]]
    numerical, analytic = [], 0
    for pos, ch in enumerate(text):
        if not stack:
            raise Reject("%s: unconsumed suffix at position %d" % (name, pos))
        box = stack.pop()
        axis = "XYZ".find(ch)
        if 0 <= axis < len(box):
            lo, hi = box[axis]
            mid = (lo + hi) // 2
            if not lo < mid < hi:
                raise Reject("%s: split %d is not interior" % (name, pos))
            stack.append(box[:axis] + ((mid, hi),) + box[axis + 1:])
            stack.append(box[:axis] + ((lo, mid),) + box[axis + 1:])
        elif ch == ".":
            if not omissible(name, box):
                raise Reject("%s: illegal omission at position %d, box %s"
                             % (name, pos, box))
            analytic += 1
        elif ch in MESHES:
            numerical.append((ch, box, pos))
        else:
            raise Reject("%s: character %r at position %d" % (name, ch, pos))
    if stack:
        raise Reject("%s: %d missing children" % (name, len(stack)))
    return numerical, analytic


# ------------------------------------------------- tables at scale 2^-BITS
#
# Integers represent reals in units of 2^-128. The absolute error budget
# ERR is applied to individual logs and dilogarithms before any differences
# are divided or converted to binary64. See README.md for the bounds.

BITS = 128
ONE = 1 << BITS
ERR = 1 << (BITS - 96)


def _atanh2(num, den):
    """2 artanh(num/den) for 0 <= num/den <= 1/3."""
    z = (num << BITS) // den
    zz = z * z >> BITS
    total, k = 0, 1
    while z:
        total += z // k
        z = z * zz >> BITS
        k += 2
    return 2 * total


LN2 = _atanh2(1, 3)
_LN_C = [_atanh2(c - 64, c + 64) for c in range(64, 128)]     # ln(c/64)


def ln_int(x):
    """ln x for an integer x >= 1.

    x = 2^k (c/64) w with c = 64..127 and 1 <= w < 1 + 1/64, and
    ln w = 2 artanh z with z < 1/128.
    """
    k = x.bit_length() - 1
    c = (x << 6) >> k
    a, b = x << 6, c << k
    z = ((a - b) << BITS) // (a + b)
    zz = z * z >> BITS
    total, j = z, 3
    while z:
        z = z * zz >> BITS
        total += z // j
        j += 2
    return k * LN2 + _LN_C[c - 64] + 2 * total


def _li2_coefficients():
    """B_{2k}/(2k+1)! for k = 1..19, from the recurrence for B_n."""
    b = [Fraction(1)]
    for n in range(1, 39):
        b.append(-sum(math.comb(n + 1, j) * b[j] for j in range(n)) / (n + 1))
    return [round(b[2 * k] * ONE / math.factorial(2 * k + 1))
            for k in range(1, 20)]


_LI2 = _li2_coefficients()


def li2_from_log(z):
    """Li2(1 - e^-z) for 0 <= z <= ln 2.

    The derivative in z is z/(e^z - 1) = sum B_n z^n/n!, whence
        Li2(1 - e^-z) = z - z^2/4 + sum_{k>=1} B_{2k} z^{2k+1}/(2k+1)! .
    Since |B_{2k}|/(2k)! <= 4 (2 pi)^{-2k} and z/(2 pi) < 1/9, the terms from
    k = 20 on add up to less than 2^-120.
    """
    zz = z * z >> BITS
    h = 0
    for c in reversed(_LI2):
        h = c + (h * zz >> BITS)
    return z - (zz >> 2) + ((h * zz >> BITS) * z >> BITS)


ZETA2 = 2 * li2_from_log(LN2) + (LN2 * LN2 >> BITS)


def dilog(ln_d, ln_1md, small):
    """Li2(1-d) from ln d and ln(1-d); `small` says that d <= 1/2.

    For small d use Li2(1-d) = zeta(2) - Li2(d) - ln d ln(1-d), whose value at
    d = 1/2 gives zeta(2).
    """
    if small:
        return ZETA2 - li2_from_log(-ln_1md) - (ln_d * ln_1md >> BITS)
    return li2_from_log(-ln_d)


_DOWN, _UP = 1 - 2.0**-50, 1 + 2.0**-50


def lower(x):
    """A double at most x/2^BITS, for an integer x (0 if x is negative)."""
    return x / ONE * _DOWN if x > 0 else 0.0


def upper(x):
    """A double at least x/2^BITS, for an integer x >= 0."""
    return x / ONE * _UP


def nodes(n):
    """z_i = 2^-26 floor(2^26 i^2 (3n-2i)/n^3), as integers over 2^26."""
    z = [MARK * i * i * (3 * n - 2 * i) // n**3 for i in range(n + 1)]
    if z[0] != 0 or z[n] != MARK or any(a >= b for a, b in zip(z, z[1:])):
        raise AssertionError("nodes")
    return z


def mesh_tables(n):
    """Nodes, lower bounds on H_1(z_{i+1}; z_j, z_{j+1}), bounds on masses.

    With d = p + q - pq, both H_1 and the masses only need ln d at the nodes:
        H_1(p; l, r) = (ln d(p,r) - ln d(p,l))/(1-p),  H_1(1; l, r) = r - l,
    and the mass of a cell is the mixed difference of Li2(1-d).
    """
    z = nodes(n)
    whole = 1 << 52
    ln_whole = 52 * LN2
    ln_comp = [ln_int(MARK - x) - 26 * LN2 for x in z[:n]]     # ln(1-z_i)
    logs = [[0] * (n + 1) for _ in range(n + 1)]               # ln d
    dil = [[0] * (n + 1) for _ in range(n + 1)]                # Li2(1-d)
    dil[0][0] = ZETA2
    # On the sides p = 1 and q = 1 we have d = 1, and both tables vanish.
    for i in range(n):
        for j in range(max(i, 1), n):
            d = ((z[i] + z[j]) << 26) - z[i] * z[j]
            v = ln_int(d) - ln_whole
            logs[i][j] = logs[j][i] = v
            dil[i][j] = dil[j][i] = dilog(v, ln_comp[i] + ln_comp[j],
                                          2 * d <= whole)
    H = array.array("d")
    for i in range(1, n + 1):
        row, comp = logs[i], MARK - z[i]
        if comp:
            H.extend([lower(((b - a - 2 * ERR) << 26) // comp)
                      for a, b in zip(row, row[1:])])
        else:
            H.extend([lower((b - a) << (BITS - 26)) for a, b in zip(z, z[1:])])
    lo, hi = array.array("d"), array.array("d")
    for i in range(n):
        r0, r1 = dil[i], dil[i + 1]
        diff = [a - b for a, b in zip(r1, r0)]
        cells = [b - a for a, b in zip(diff, diff[1:])]
        lo.extend([lower(c - 4 * ERR) for c in cells])
        hi.extend([upper(c + 4 * ERR) for c in cells])
    return z, H, lo, hi


# ----------------------------------------------------------------- the kernel

class Kernel:
    """Compiles cells.cpp in a temporary directory and runs it."""

    def __init__(self, verbose=False):
        self.dir = tempfile.TemporaryDirectory(prefix="widening-")
        self.exe = os.path.join(self.dir.name, "cells")
        self.cache = {}
        names = [os.environ["CXX"]] if os.environ.get("CXX") else \
            ["g++", "clang++", "c++"]
        compiler = next((c for c in names if shutil.which(c)), None)
        if compiler is None:
            raise SystemExit("no C++ compiler found")
        base = [compiler, "-std=c++17", "-O3", "-ffp-contract=off", "-o", self.exe,
                os.path.join(HERE, "cells.cpp")]
        for extra in (["-march=native"], []):
            done = subprocess.run(base[:3] + extra + base[3:],
                                  stderr=subprocess.PIPE)
            if done.returncode == 0:
                break
        else:
            raise SystemExit(done.stderr.decode())
        if verbose:
            print("compiler:", " ".join([os.path.basename(compiler)] +
                                        base[1:4] + extra))

    def tables(self, n):
        if n not in self.cache:
            z, H, lo, hi = mesh_tables(n)
            self.cache[n] = (array.array("q", z).tobytes(), H.tobytes(),
                             lo.tobytes(), hi.tobytes())
        return self.cache[n]

    def run(self, leaves, rows=ROWS, factor=FACE_FACTOR, fields=False):
        """Return (lower bound row 1, lower bound row 2, upper bound on the
        integral of D) for each (letter, box, ...), in the given order."""
        pack = struct.Struct
        head = [pack("=2qd").pack(20260838, int(fields), lower(LN2 - ERR))]
        p1 = nodes(256)
        logs = [lower(ln_int(b) - ln_int(a) - 2 * ERR)
                for a, b in zip(p1[1:], p1[2:])]
        head += [pack("=q").pack(len(logs)),
                 array.array("q", p1[1:-1]).tobytes(),
                 array.array("d", logs).tobytes()]
        for num, den in ((1, 1), factor):                       # box, face
            for m0, m1, a0, a1 in rows:
                head.append(pack("=4q").pack(m0, m1, a0 * num, a1 * den))
        groups = {}
        for index, leaf in enumerate(leaves):
            groups.setdefault(MESHES[leaf[0]], []).append(index)
        order = sorted(groups)
        head.append(pack("=q").pack(len(order)))
        out = [None] * len(leaves)
        with tempfile.TemporaryFile(dir=self.dir.name) as err:
            proc = subprocess.Popen([self.exe], stdin=subprocess.PIPE,
                                    stdout=subprocess.PIPE, stderr=err)
            try:
                proc.stdin.write(b"".join(head))
                for n in order:
                    proc.stdin.write(pack("=q").pack(n))
                    for block in self.tables(n):
                        proc.stdin.write(block)
                    boxes = array.array("q")
                    for index in groups[n]:
                        box = leaves[index][1]
                        t = box[2] if len(box) == 3 else (0, -1)
                        boxes.extend(box[0] + box[1] + t)
                    proc.stdin.write(pack("=q").pack(len(groups[n])))
                    proc.stdin.write(boxes.tobytes())
                    proc.stdin.flush()
                    size = 24 + (24 * n * n if fields else 0)
                    for index in groups[n]:
                        block = proc.stdout.read(size)
                        if len(block) != size:
                            raise RuntimeError("kernel stopped")
                        head3 = pack("=3d").unpack(block[:24])
                        out[index] = (head3, array.array("d", block[24:])) \
                            if fields else head3
                proc.stdin.close()
                if proc.stdout.read() or proc.wait():
                    raise RuntimeError("kernel failed")
            except (BrokenPipeError, RuntimeError) as e:
                proc.kill()
                proc.wait()
                err.seek(0)
                raise SystemExit("%s: %s" % (e, err.read().decode()))
        return out


# ------------------------------------------------------------- Section 10.9

def check_widening(data, kernel, rows=ROWS, factor=FACE_FACTOR):
    """Steps 2 to 5.  Return a summary for each domain or raise Reject.

    `rows` and `factor` are arguments so that the controls can strengthen the
    statement to be proved.
    """
    trees = {name: read_tree(name, data[name]) for name in DOMAIN}
    jobs = [(name, leaf) for name in DOMAIN for leaf in trees[name][0]]
    values = kernel.run([leaf for _, leaf in jobs], rows, factor)
    summary = {}
    for name in DOMAIN:
        summary[name] = {
            "numerical": len(trees[name][0]), "analytic": trees[name][1],
            "cells": sum(MESHES[leaf[0]]**2 for leaf in trees[name][0]),
            "ratios": []}
    for (name, leaf), (first, second, density) in zip(jobs, values):
        # `not >=` also rejects a NaN
        if not (0 <= first < 3 and 0 <= second < 3 and 0 < density < 3):
            raise Reject("%s: leaf %r at position %d fails, box %s, lower "
                         "sums %.3e %.3e" % (name, leaf[0], leaf[2], leaf[1],
                                             first, second))
        # Floor the displayed margin in Q units with no floating division.
        ratio = Fraction(min(first, second)) / Fraction(density)
        summary[name]["ratios"].append((ratio, leaf))
    return summary


# ------------------------------------------------------------ Section 10.10

RHO = [Fraction(x, 10**7) for x in
       (3841657, 5891225, 7143740, 7733746, 7924268, 8315995)]
# (m, a, sigma): Lemma 6 with m = theta-1 and a = 0, then (36a).
WEIGHT_ROWS = [
    (Fraction(14001, 20000), Fraction(0),
     Fraction(77950485925286167, 3000000000000000000)),
    (Fraction(8001, 20000), Fraction(0),
     Fraction(5331998405564551, 60000000000000000)),
    (Fraction(2001, 20000), Fraction(0),
     Fraction(183741979280013399, 1000000000000000000)),
    (Fraction(3, 10), Fraction(11, 10), Fraction(0)),
    (Fraction(1, 5), Fraction(7, 4), Fraction(0)),
]
POWERS = [134893244510558085, 108017021570594150, 100797126070416487,
          100732769680814531, 100969687680837180]              # over 10^17


def power(v, m):
    """Rational bounds on v^m for v > 1, 0 < m < 1, v^m < e: exp(m ln v)."""
    if not (1 < v < 2 and 0 < m < 1 and v.numerator < 2**52):
        raise Reject("power outside the proved range")
    x = m * (ln_int(v.numerator) - ln_int(v.denominator)) / ONE
    bounds = []
    for y in (x - Fraction(ERR, ONE), x + Fraction(ERR, ONE)):
        y = Fraction(math.floor(y * ONE), ONE)
        term, total, k = Fraction(1), Fraction(1), 1
        while k <= 40:
            term = Fraction(math.floor(term * y / k * ONE), ONE)
            total += term
            k += 1
        bounds.append(total)
    # At most 41 roundings amplified by less than 2^6, tail < 2^-160.
    return bounds[0] - Fraction(ERR, ONE), bounds[1] + Fraction(ERR, ONE)


def check_weights(rows=WEIGHT_ROWS, rho=RHO, powers=POWERS, printed=False):
    """Return a rational lower bound for (36), propagating (36)'s functions."""
    if (len(rows), len(rho), len(powers)) != (5, 6, 5):
        raise Reject("weights: wrong length")
    ln2 = Fraction(LN2 - ERR, ONE)                    # a lower bound
    if printed:
        ln2 = 2 * sum(Fraction(1, (2*n+1) * 3**(2*n+1)) for n in range(24))
    u = rho[0]
    w_lo = w_hi = rho[0]
    integral, h_hi = rho[0]**2 / 3, Fraction(0)
    for (m, a, sigma), x, y, k in zip(rows, rho, rho[1:], powers):
        if not (x < y and m > 0 and a >= 0 and sigma >= 0):
            raise Reject("weights: bad interval or row")
        v = y / x
        left, right = Fraction(k, 10**17), Fraction(k + 1, 10**17)
        if printed:
            # Check the article's endpoints by integer comparisons alone.
            i, j = m.numerator, m.denominator
            target = v.numerator**i * (10**17)**j
            den = v.denominator**i
            if not k**j * den <= target <= (k + 1)**j * den:
                raise Reject("weights: bad integer comparison")
            r_lo, r_hi = left, right
        else:
            r_lo, r_hi = power(v, m)
            if not left <= r_lo <= r_hi <= right:
                raise Reject("weights: printed power %d is wrong" % k)
        u += (1 + a) * (y - x)
        integral += (1 + a) * w_lo * x * (v * v * r_lo - 1) / (2 + m)
        h_hi += sigma * w_hi * (r_hi - 1) / (m * x * ln2)
        w_lo, w_hi = w_lo * v * r_lo, w_hi * v * r_hi
    if not u < 1:
        raise Reject("weights: e_0 >= 1")
    if u != Fraction(184221829, 200000000):
        raise Reject("weights: e_0 differs from the text")
    return (integral + (1 - u) * w_lo) / (h_hi + w_hi / rho[-1])


# ------------------------------------------------------------------- output

def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("data", help="path of data.json")
    path = parser.parse_args().data
    start = time.time()
    with open(path, "rb") as f:
        raw = f.read()
    digest = hashlib.sha256(raw).hexdigest()
    original = digest == SHA256
    print("SHA-256 %s\n  %s" % (digest, "equal to the digest in the article"
                                if original else "NOT the digest in the "
                                "article: the file is judged on its merits"))
    ok = True
    try:
        summary = check_widening(load(raw), Kernel(verbose=True))
        print("%-7s%10s%10s%12s%30s" % ("domain", "numerical", "analytic",
                                        "mark cells", "least margin * 2^25"))
        for name, got in summary.items():
            worst, leaf = min(got["ratios"])
            print("%-7s%10d%10d%12d%30d   (leaf %r at position %d)" %
                  (name, got["numerical"], got["analytic"], got["cells"],
                   worst * 2**25 // 1, leaf[0], leaf[2]))
            counts = got["numerical"], got["analytic"], got["cells"]
            if original and counts != TABLE[name]:
                ok = False
                print("  the counts differ from the table in Section 10.9")
        print("Section 10.9: every leaf passes for both rows")
    except Reject as e:
        ok = False
        print("Section 10.9: REJECTED:", e)
    try:
        printed = check_weights(printed=True) * 10**17 // 1
        print("Section 10.10: printed intervals give %d / 10^17" % printed)
        if printed != 39363417438817179:
            raise Reject("printed quotient differs from the text")
        bound = check_weights()
        print("Section 10.10: c >= %d / 10^17" % (bound * 10**17 // 1))
        if not bound > CLAIM:
            raise Reject("the bound is not larger than 0.39363417438817")
    except Reject as e:
        ok = False
        print("Section 10.10: REJECTED:", e)
    print("%s  (%.0f s)" % ("PASS" if ok else "FAIL", time.time() - start))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
