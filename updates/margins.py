"""Recompute the three floors in Section 1 from saved v2.2.0 grid results.

Use the output directory of either complete 95-mark run, with --independent
for the second format. No grid solver is run. See README.md for prerequisites.
"""
import argparse
from fractions import Fraction
from hashlib import sha256
import json
from math import isfinite
from pathlib import Path
import runpy
from struct import unpack

ROOT = Path(__file__).resolve().parents[1]
CERT = ROOT / "supplement" / "certificates"
GRID = CERT / "marks" / "l61audit.py"
WEAK = list(range(146))
# Number of group/weak-index pairs, floor of minimum after debit (millionths).
EXPECTED = ((135, 324), (10530, 1587), (584, 4129))


def require(ok, message):
    if not ok:
        raise ValueError(message)


def read_group(primary, i, d, n, k, independent):
    tag = f"s{i:03d}-g{d:02d}"
    record = json.loads((primary / (tag + ".json")).read_bytes())
    raw = (primary / (tag + ".bin")).read_bytes()
    if independent:
        indices = record["i"], record["g"], record["js"]
        shape = [record["n"], len(record["js"]), record["k"] + 1]
        digest = record["salida"]
        minima = record["minima"]
    else:
        meta = record["meta"]
        indices = meta["s"], meta["den"], meta["t"]
        shape = meta["shape"]
        digest = record["out"]
        minima = record["min"]["minima"]
    require(indices == (i, d, WEAK), tag + " index mismatch")
    require(shape == [n, len(WEAK), k + 1], tag + " shape mismatch")
    require(len(minima) == len(WEAK), tag + " missing minima")
    require(sha256(raw).hexdigest() == digest, tag + " binary checksum mismatch")
    size = n * len(WEAK) * (k + 1)
    require(len(raw) == 8 * size, tag + " wrong length")
    values = unpack(f"<{size}d", raw)
    require(all(map(isfinite, values)), tag + " nonfinite bound")
    for j in WEAK:
        # Order in both files: tangent, weak index, split. Preserve the first tie.
        x, tangent, split = min(
            (values[(t * len(WEAK) + j) * (k + 1) + h], t, h)
            for t in range(n) for h in range(k + 1)
        )
        debit = (634, 704, 2500, 2620)[2 * (i <= 1) + (j == 0)]
        entry = [tangent, split, x.hex()]
        if independent:
            entry = [j, *entry, debit]
        require(entry == minima[j], f"{tag} weak index {j}: inconsistent minimum")
        # Conversion from binary64 is exact. Subtract before taking the class minimum.
        yield j, Fraction.from_float(x) * 10**6 - debit


def check(directory, independent=False):
    if not __debug__:
        raise RuntimeError("The grid specification requires assertions")
    # Use the published grid specification only. No local solver or executable is loaded.
    grid = runpy.run_path(str(GRID))
    grid["verify_grid"]()
    primary = directory / "primary"
    best = [None] * 3
    counts = [0] * 3
    for i, d in grid["GROUPS"]:
        n, k, _, _ = grid["spec"](i, d)
        for j, gap in read_group(primary, i, d, n, k, independent):
            if d == 1 and 0 < j < 68:
                continue
            category = 2 if d == 40 else int(j > 0)
            require(j not in grid["RETRY"].get((i, d), ()), "supplementary pair in class")
            counts[category] += 1
            candidate = gap, i, j
            if best[category] is None or candidate < best[category]:
                best[category] = candidate

    for idx, (size, target) in enumerate(EXPECTED):
        require(counts[idx] == size, f"class {idx + 1}: incomplete coverage")
        gap, i, j = best[idx]
        print(f"class {idx + 1}: {size} pairs, i={i}, j={j}, gap={gap}, floor={gap // 1}")
        require(target <= gap < target + 1, f"class {idx + 1}: unexpected floor")
    print("PASS: three floors in millionths, independent" if independent else
          "PASS: three floors in millionths, original")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--independent", action="store_true", help="read the second grid format")
    parser.add_argument("directory", nargs="?", type=Path, help="run directory containing primary/")
    args = parser.parse_args()
    default = "independent/marks/second95" if args.independent else "marks/evidence95"
    check(args.directory or CERT / default, args.independent)
