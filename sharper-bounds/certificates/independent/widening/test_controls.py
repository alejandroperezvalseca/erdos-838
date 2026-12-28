#!/usr/bin/env python3
"""Negative controls: altered data and altered statements must be rejected,
and harmless changes of the data must be accepted.

    python3 test_controls.py ../../widening/data.json
"""

import json
import math
import sys
from fractions import Fraction

import check_widening as cw

failures = 0


def expect(accepted, label, action):
    global failures
    try:
        action()
        got, why = True, ""
    except cw.Reject as e:
        got, why = False, str(e)
    if got != accepted:
        failures += 1
    print("%-4s %-8s %s%s" % ("ok" if got == accepted else "BAD",
                              "accepted" if got else "rejected", label,
                              "\n              " + why[:150] if why else ""))
    sys.stdout.flush()


def analytic_constants():
    """Short rational checks of the strict numerical comparisons in 10.7."""
    F = Fraction

    def exp_neg_upper(x):
        return 1 / sum(F(x)**k / math.factorial(k) for k in range(10))

    def log_lower(n):
        z = F(n-1, n+1)
        return 2 * sum(z**k / k for k in range(1, 16, 2))

    v = F(883, 1000)
    traps = (F(1, 2) + sum(v**k / (1 + F(3*k, 16)) for k in range(1, 65))
             + v**65 / (1-v)) / 8
    if not (exp_neg_upper(F(1, 8)) < v and
            traps < F(523, 1000) < F(33, 50)*F(15, 16)*F(24, 25)**4 and
            4*log_lower(2) - exp_neg_upper(F(3, 2))*F(2, 3) >
            F(13, 5) > F(25, 24) + F(50, 33) and
            exp_neg_upper(4) < F(1, 50) and
            F(49, 50)*log_lower(5) > F(50, 33)):
        raise cw.Reject("analytic comparison in 10.7")


def main():
    expect(True, "analytic constants in 10.7", analytic_constants)
    with open(sys.argv[1], "rb") as f:
        raw = f.read()
    data = cw.load(raw)
    kernel = cw.Kernel()
    base = cw.check_widening(data, kernel)
    worst = {name: min(base[name]["ratios"])[1] for name in cw.DOMAIN}
    letters = "abcdefghijklmno"

    def run(changes, **kw):
        new = dict(data)
        new.update(changes)
        return lambda: cw.check_widening(
            cw.load(json.dumps(new).encode()), kernel, **kw)

    def put(name, pos, text):
        s = data[name]
        return {name: s[:pos] + text + s[pos + 1:]}

    print("Alterations of the data that must be rejected")
    expect(False, "a fifth key", run({"note": 1}))
    expect(False, "a repeated key", lambda: cw.load(
        raw.rstrip()[:-1] + b', "face": "a"}'))
    expect(False, "rows with m = 1/6",
           run({"rows": [[1, 6, 7, 4], [3, 10, 11, 10]]}))
    for name in cw.DOMAIN:
        letter, box, pos = worst[name]
        expect(False, "%s: a leaf removed" % name, run(put(name, pos, "")))
        expect(False, "%s: one more leaf at the end" % name,
               run({name: data[name] + "g"}))
        expect(False, "%s: last character missing" % name,
               run({name: data[name][:-1]}))
        expect(False, "%s: the unknown letter p" % name,
               run(put(name, pos, "p")))
        expect(False, "%s: a tight leaf omitted as analytic" % name,
               run(put(name, pos, ".")))
        coarse = letters[letters.index(letter) - 1]
        expect(False, "%s: tight leaf %r with mesh %r" % (name, letter, coarse),
               run(put(name, pos, coarse)))
        first = data[name][0]
        expect(False, "%s: first split on the other axis" % name,
               run(put(name, 0, "X" if first == "Y" else "Y")))
        expect(False, "%s: a split of an interval of length one" % name,
               run(put(name, pos, "Y" * 25 + letter * 26)))
    expect(False, "a third coordinate on the face",
           run(put("face", worst["face"][2], "Zgg")))
    expect(False, "the two trees exchanged",
           run({"face": data["box"], "box": data["face"]}))

    # Omissions just outside the three regions.
    U = cw.UNIT
    root = lambda v: int(v * U)
    near = [("face", ((U // 4, U // 2), (4 * U - 1, 5 * U))),
            ("box", ((U // 4, U // 2), (4 * U - 1, 5 * U), (0, U))),
            ("box", ((U // 4, U // 2), (0, U), (root(2.8), 3 * U))),
            ("box", ((0, U // 16 + 1), (5 * U, 6 * U), (0, U))),
            ("box", ((0, U // 16), (root(24**0.5), 6 * U), (0, U)))]
    bad = [b for name, b in near if cw.omissible(name, b)]
    good = [("face", ((U // 4, U // 2), (4 * U, 5 * U))),
            ("box", ((U // 4, U // 2), (0, U), (root(8**0.5) + 1, 3 * U))),
            ("box", ((0, U // 16), (root(24**0.5) + 1, 6 * U), (0, U)))]
    bad += [b for name, b in good if not cw.omissible(name, b)]
    if cw.omissible("face", ((0, U // 16), (5 * U, 6 * U))):
        bad.append("small gamma is not a region of the face")

    def borders():
        if bad:
            raise cw.Reject(str(bad))
    expect(True, "nine boxes at the borders of the omitted regions", borders)

    print("Stronger statements that must be rejected")
    m1, m2 = Fraction(1, 5), Fraction(3, 10)
    a1, a2 = Fraction(7, 4), Fraction(11, 10)

    def rows(m1, a1, m2, a2):
        return [[v for x in r for v in (x.numerator, x.denominator)]
                for r in ((m1, a1), (m2, a2))]
    e = Fraction(1, 1000)
    expect(False, "row 1 with m = 0.1998", run({}, rows=rows(m1 - e/5, a1, m2, a2)))
    expect(False, "row 1 with a = 1.748", run({}, rows=rows(m1, a1 - 2*e, m2, a2)))
    expect(False, "row 2 with m = 0.2998", run({}, rows=rows(m1, a1, m2 - e/5, a2)))
    expect(False, "row 2 with a = 1.099", run({}, rows=rows(m1, a1, m2, a2 - e)))
    expect(False, "face with a multiplied by 48.9/50", run({}, factor=[489, 500]))

    print("Harmless changes that must be accepted")
    letter, box, pos = worst["box"]
    fine = letters[letters.index(letter) + 1]
    expect(True, "other order of the keys and white space", lambda:
           cw.check_widening(cw.load(json.dumps(
               {k: data[k] for k in reversed(list(data))}, indent=3).encode()),
               kernel))
    expect(True, "the tight leaf %r of the box with mesh %r" % (letter, fine),
           run(put("box", pos, fine)))
    expect(True, "the tight leaf of the box split into two",
           run(put("box", pos, "X" + 2 * letter)))
    dot = data["box"].index(".")
    expect(True, "an analytic leaf split into two", run(put("box", dot, "X..")))
    expect(True, "both rows with m larger by 1/1000",
           run({}, rows=rows(m1 + e, a1, m2 + e, a2)))

    print("Weights (Section 10.10)")
    W, P = cw.WEIGHT_ROWS, cw.POWERS

    def weights(**kw):
        def action():
            if not cw.check_weights(**kw) > cw.CLAIM:
                raise cw.Reject("the bound is not above 0.39363417438817")
        return action
    expect(True, "as printed", weights())
    expect(False, "last digit of a power", weights(powers=P[:2] + [P[2] + 1] + P[3:]))
    expect(False, "a partition point moved, same powers",
           weights(rho=cw.RHO[:3] + [cw.RHO[3] + Fraction(1, 10**7)] + cw.RHO[4:]))
    expect(False, "sigma of the first row larger by 10^-12", weights(
        rows=[(W[0][0], W[0][1], W[0][2] + Fraction(1, 10**12))] + W[1:]))
    expect(False, "the two rows (36a) exchanged",
           weights(rows=W[:3] + [W[4], W[3]]))

    # How sharp are the meshes?  Every leaf with the next coarser mesh.
    jobs = [(letters[letters.index(x) - 1], b, q) for name in cw.DOMAIN
            for x, b, q in cw.read_tree(name, data[name])[0] if x != "a"]
    values = kernel.run(jobs)
    count = sum(1 for v in values if min(v[0], v[1]) < 0)
    print("Of %d leaves with a mesh finer than 'a', %d fail with the next "
          "coarser mesh." % (len(jobs), count))
    print("%s" % ("all controls behave as expected" if not failures else
                  "%d controls FAILED" % failures))
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
