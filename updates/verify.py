"""Check the replacement schedule against Section 16 of Sharper bounds.

Run python3 -I -B updates/verify.py, then repeat with --independent.
The original checkers and their data remain in sharper-bounds/certificates.
"""
import argparse
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
CHECKERS = HERE.parent / "sharper-bounds" / "certificates"
DIGEST = "d01d41558f4f8b0310ee00f7d1a82d736c652a0ec884f46aa4df420936a6eed5"
COST = Fraction(1148773682907206602322439015979, 2592000000000000000000000000000)
BOUND = Fraction(443199723344, 10**12)


def check(independent):
    if not __debug__:
        raise RuntimeError("Enable assertions in the independent checker")
    raw = (HERE / "schedule.json").read_bytes()
    if sha256(raw).hexdigest() != DIGEST:
        raise ValueError("Unexpected schedule digest")
    data = json.loads(raw)
    if independent:
        script = CHECKERS / "independent" / "upper" / "check_upper.py"
        cost, mass, _, _, count, _, _ = runpy.run_path(str(script))["main"](data)
        print("Independent evaluation at", count, "endpoints")
        print("F(1) =", mass)
    else:
        script = CHECKERS / "upper" / "verify.py"
        cost = runpy.run_path(str(script))["verify"](data)
    if cost != COST or cost >= BOUND:
        raise ArithmeticError("The exact cost does not meet the stated bound")
    print("New cost =", cost, "<", BOUND)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--independent", action="store_true")
    check(parser.parse_args().independent)
