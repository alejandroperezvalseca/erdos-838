#!/usr/bin/env python3
"""Corrupted certificates must be rejected.

    python3 mutations.py DATA_DIR

Every corruption is made on a copy in a temporary directory. For each one the
program states which test has to catch it, and fails if the corrupted data are
accepted or are rejected for another reason. Two valid files are also run and
have to be accepted, one of them with a harmless change, so the rejections do
not come from a comparison with stored data.
"""
import copy
import json
import os
import sys
import tempfile
import time
from fractions import Fraction as Fr

import check_constant
import check_growth
from check_growth import ROWS, Reject

NEGATIVE = "negative Bernstein coefficient"
SPEC = {spec[0]: spec for spec in ROWS}


def integral(d):
    """sigma for the coefficients in d, by the formula of Section 9.1."""
    g = [Fr(x) for x in d["pg"]]
    t = [g[0]] * 2 + g + [g[-1]] * 2
    return (sum(d["C"][6][0][i] * (t[i + 3] - t[i]) / 3 for i in range(5))
            / d["scale"] + Fr(d["eta"]) * (1 - Fr(d["m"])))


# Each function changes the data d. If it returns a dictionary, the statement to
# be proved is changed in the same way, so that only (32) can find the fault.

def sigma_digit(d):
    d["sigma"] = str(Fr(d["sigma"]) - Fr(1, 10**18))


def not_monotone(d):
    d["C"][3][2][1] = d["C"][2][2][1] - 1


def corner_coefficient(d):
    d["C"][6][0][2] += 1


def negative_correction(d):
    d["G"][7] = -1


def smaller_eta(d):
    d["eta"] = "0.00005"


def other_break(d):
    d["terms"][1][2] = "2/5"


def other_m(d):
    d["m"] = "1/20"


def p_knot(d):
    d["pg"][1] = "4331448/10000000"


def lost_entry(d):
    d["G"].pop()


def unordered_knots(d):
    d["ug"][2], d["ug"][3] = d["ug"][3], d["ug"][2]


def smaller_potential(d):
    d["C"] = [[[z * 99 // 100 for z in y] for y in x] for x in d["C"]]
    d["sigma"] = str(integral(d))
    return {"sigma": Fr(d["sigma"])}


def no_corrections(d):
    d["G"] = [0] * len(d["G"])


def larger_corrections(d):
    d["G"] = [z * 11 // 10 for z in d["G"]]


def swapped_axes(d):
    d["G"] = [d["G"][20 * t + 4 * i + 2 * k + j] for t in range(3)
              for i in range(5) for j in range(2) for k in range(2)]


def u_knot(d):
    d["ug"][3] = str(Fr(d["ug"][3]) + Fr(1, 50))


def flat_in_u(d):
    # Remains nonnegative and monotone, and does not change sigma.
    for j in range(7):
        d["C"][3][j] = list(d["C"][2][j])


def smaller_theta(d):
    d["m"] = "39/100"
    d["sigma"] = str(integral(d))
    return {"theta": 1 + Fr(39, 100) + Fr(1, 20000), "m": Fr(39, 100),
            "sigma": Fr(d["sigma"])}


def harmless(d):
    # One unit of 10^-11 less in one correction coefficient.
    i = max(range(len(d["G"])), key=lambda n: d["G"][n])
    d["G"][i] -= 1


CASES = [
    ("sigma lowered by 10^-18", "row70.json", sigma_digit, "sigma differs"),
    ("C not monotone in u", "row40.json", not_monotone, "not monotone in u"),
    ("last digit of a coefficient at u=1, e=0", "row10.json",
     corner_coefficient, "sigma is not the integral"),
    ("negative entry of G", "row40.json", negative_correction,
     "G: negative"),
    ("eta ten times smaller", "row10.json", smaller_eta, "m, eps or eta"),
    ("break 3/10 changed to 2/5", "row70.json", other_break, "terms differ"),
    ("m lowered, theta unchanged", "row10.json", other_m, "m, eps or eta"),
    ("last digit of a knot in p", "row70.json", p_knot,
     "sigma is not the integral"),
    ("one entry of G missing", "row10.json", lost_entry, "G: length"),
    ("two knots in u exchanged", "row40.json", unordered_knots, "ug: order"),
    ("C lowered by 1%, statement adapted", "row10.json", smaller_potential,
     NEGATIVE),
    ("no corrections", "row40.json", no_corrections, NEGATIVE),
    ("G raised by 10%", "row70.json", larger_corrections, NEGATIVE),
    ("axes e and p of G exchanged", "row10.json", swapped_axes, NEGATIVE),
    ("one knot in u moved by 1/50", "row40.json", u_knot, NEGATIVE),
    ("Phi made flat on part of the u-axis", "row70.json", flat_in_u,
     NEGATIVE),
    ("theta lowered by 1/100, statement adapted", "row40.json",
     smaller_theta, NEGATIVE),
]


def run(directory, name, change, binary, workspace):
    with open(os.path.join(directory, name)) as handle:
        d = json.load(handle)
    original = copy.deepcopy(d)
    adapted = change(d) or {}
    if change is not unchanged and d == original:
        raise RuntimeError("the change does nothing")
    with open(os.path.join(workspace, name), "w") as handle:
        json.dump(d, handle)
    fields = ["name", "theta", "sigma", "m", "eta", "terms"]
    spec = tuple(adapted.get(f, x) for f, x in zip(fields, SPEC[name]))
    check_growth.check_row(workspace, spec, binary, workspace, samples=5,
                           verbose=False)


def unchanged(d):
    pass


def constant_cases():
    cuts = check_constant.CUTS
    pairs = [(theta, sigma) for _, theta, sigma, *_ in ROWS]
    claim = check_constant.CLAIM

    def below(cuts, pairs):
        return check_constant.enclosure(cuts, pairs)[0] < claim

    more = list(pairs)
    more[1] = (pairs[1][0], pairs[1][1] + Fr(1, 10**10))
    yield "sigma raised by 10^-10", below(cuts, more)
    yield "rows in another order", below(cuts, [pairs[1], pairs[0], pairs[2]])
    yield "a partition point moved by 1/1000", below(
        [cuts[0], cuts[1] + Fr(1, 1000)] + cuts[2:], pairs)
    yield "stated value raised by 10^-13", not (
        check_constant.enclosure()[0] >= claim + Fr(1, 10**13))
    for text, c, p in (("partition out of order", [cuts[i] for i in (0, 2, 1, 3)],
                        pairs),
                       ("one row missing", cuts, pairs[:2])):
        try:
            check_constant.enclosure(c, p)
            yield text, False
        except Reject:
            yield text, True


def main(argv):
    if len(argv) != 2:
        sys.exit(__doc__)
    bad = 0
    with tempfile.TemporaryDirectory() as workspace:
        binary = check_growth.compile_loop(workspace)
        for text, name, change, expected in CASES:
            start = time.time()
            try:
                run(argv[1], name, change, binary, workspace)
                verdict = "ACCEPTED, WRONG"
                bad += 1
            except (Reject, KeyError, ValueError, TypeError) as problem:
                verdict = "rejected: " + str(problem)
                if expected not in str(problem):
                    verdict += "   UNEXPECTED REASON"
                    bad += 1
            print(f"{name}  {text}\n    {verdict}  "
                  f"[{time.time() - start:.0f} s]", flush=True)
        for text, good in constant_cases():
            print(f"Section 10  {text}\n    "
                  + ("rejected" if good else "ACCEPTED, WRONG"), flush=True)
            bad += not good
        for text, change in (("no change", unchanged),
                             ("G changed in the last digit, still valid",
                              harmless)):
            try:
                run(argv[1], "row10.json", change, binary, workspace)
                print(f"row10.json  {text}\n    accepted", flush=True)
            except Reject as problem:
                print(f"row10.json  {text}\n    REJECTED, WRONG: {problem}")
                bad += 1
    print("All corruptions rejected, valid files accepted." if not bad
          else f"{bad} unexpected results.")
    return int(bad > 0)


if __name__ == "__main__":
    sys.exit(main(sys.argv))
