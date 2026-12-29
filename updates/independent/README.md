# Independent checks of Sections 1–5

A second AI agent wrote [check.py](check.py) from the mathematical texts without consulting the authors’ programs, calculation reports or replacement schedule. The agent knew the method and the expected values. The checks use the same saved row bounds as the [primary calculation](../README.md).

Run the commands from the repository root with Python 3.9 or later and assertions enabled. These two scripts use only the standard library.

## With the two audited sets of tables

Use the complete outputs from the original and independent 95-mark computations in the [supplement](../../supplement/README.md). Each run directory must contain the paired JSON and binary files in both `primary/` and `supplement/`. Adjust these defaults if the outputs are elsewhere.

```sh
ORIGINAL=supplement/certificates/marks/evidence95
INDEPENDENT=supplement/certificates/independent/marks/second95
python3 -I -B updates/independent/check.py --witness supplement/l29tail.json \
  --tables "$ORIGINAL" --tables "$INDEPENDENT"
python3 -I -B updates/independent/test_check.py "$ORIGINAL"
```

The first command performs the numerical checks below, verifies the tail witness digest and tree structure, and audits each set of tables. It derives the group dimensions, checks result digests and finite binary64 values, recovers minima and their locations, and subtracts the debits as exact fractions. It checks all 2,621,138 first-pass entries and the 984 replacements for the six exceptional pairs. In both formats the floors were 324, 1587 and 4129 millionths.

The [negative tests](test_check.py) alter constants and table entries in memory. All seven changes to the calculations and four changes to the original table data were rejected. Use the original format for the data tests.

## Without saved results

```sh
python3 -I -B updates/independent/check.py
python3 -I -B updates/independent/test_check.py
```

These commands run the numerical checks and the seven tests on constants. They skip the table and witness audits and the four data tests.

The numerical checks cover the scalar estimates, all 4,096 cubic Bernstein coefficients in §3.1 of the supplement, the 149 transition points and 17,880 coefficients in §4 of the note, the five power enclosures and the final quotient. Comparisons use integers or fractions. The trigonometric bound uses a Taylor lower sum and $\pi>3.14159$. Exponentials use Taylor series with geometric remainders. Logarithms use the inverse hyperbolic tangent series after range reduction. Positive decimal diagnostics are rounded down.

## Scope

The audit takes the individual row bounds as inputs. It does not construct witnesses or reevaluate the rows. Even with `--witness`, the program assumes the strict margin of 0.00008467 in §3.4 of the supplement. The [supplement’s tail checker](../../supplement/certificates/independent/tail.py) established this margin by testing each of the 25,550,316 bounds.

For §6 the program checks consistency of the quoted mass and cost, infers the schedule moment and tests the bound 0.443199724. It does not read the schedule. The [two schedule checks](../README.md#section-6) verify the data and test the tighter threshold 0.443199723344.
