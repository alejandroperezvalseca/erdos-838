#!/usr/bin/env python3
"""Emit a stand-alone Lean file, preserving proof bodies and import order."""
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
MODULES = (
    "LowerHalf.Basic LowerHalf.Geometry LowerHalf.Tree LowerHalf.Walk "
    "LowerHalf.Count LowerHalf.Layer LowerHalf.Calendar LowerHalf.Input "
    "LowerHalf.Cost LowerHalf.Budget LowerHalf.Arithmetic LowerHalf.Statement "
    "Masks.Binomial Masks.Stock Masks.Certified Masks.Words Masks.Separation "
    "Masks.Alphabet Masks.Timing Masks.Messages Masks.Potential Masks.Bill Masks.Final "
    "Four.Supply Four.Capacity Four.Words Four.Separation Four.Alphabet Four.Timing "
    "Four.Order Four.Messages Four.Potential Four.Bill Four.Final "
    "LowerHalf Masks Four"
).split()


def assemble():
    imports = []
    code = []
    seen = set()
    for name in MODULES:
        path = name.replace(".", "/") + ".lean"
        body = []
        for line in (ROOT / path).read_text(encoding="utf-8").splitlines():
            if line.startswith("import "):
                dependency = line.split()[1]
                if dependency.startswith("Mathlib."):
                    if dependency not in imports:
                        imports.append(dependency)
                elif dependency not in seen:
                    raise ValueError(f"{name} needs {dependency} first")
            else:
                body.append(line)
        code.append(f"\n-- {path}\n" + "\n".join(body))
        seen.add(name)
    return "\n".join(["module", *("public import " + m for m in imports),
                      "", "@[expose] public section", *code, ""])


if __name__ == "__main__":
    sys.stdout.write(assemble())
