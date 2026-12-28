# Verification on 95 marks

This package implements the finite calculation in Sections 8 through 13 of the verification of the row with m = 1/4 and a = 173/200. It covers both values of the weak cap, all strong tangents and all weak scales on marks -42 through 52. The preceding reductions, the trimming estimates and the final bound for the convex subset constant require separate arguments.

## Requirements

Use a Linux system with a little-endian x86-64-v3 processor, an IEEE 754 binary64 implementation and a C++20 compiler available as `g++`. The checker uses SSE2 intrinsics, the floating-point environment and POSIX file locks. The reference run used GCC 16.2.1, CPython 3.14.7, NumPy 2.5.5 and python-flint 0.9.0 with FLINT 3.6.0. Use a virtual environment with the Python dependencies installed. The pinned versions are in `requirements.txt`.

```sh
python3 -m pip install -r requirements.txt
```

## Full calculation

From this directory run

```sh
python3 -I -B run.py
```

The command creates a new directory named `evidence95`, copies the calculation sources into it, builds the shared library there and runs every stage with a single computational thread. It will refuse to overwrite a directory. To choose another fresh directory, append `--output NAME`. A full calculation took about 42 minutes on the reference machine. Allow at least 50 MiB of free disk space for the build and results. The command displays the exact compiler flags and writes the source checksums and the build manifest. Keep assertions enabled and preserve all floating-point flags.

The first run and its input audit must each exit with code 2. The wrapper checks both codes, the complete index set and the six entries with nonpositive net margins before accepting this intermediate result. In all six cases the stored lower bound is positive but falls short of its threshold. A code of 2 alone does not establish any bound. The supplementary run, its input audit and the final coverage audit must all exit with code 0. The final line of a successful run is `PASS: full 95-mark verification.`

The primary calculation covers 139 groups, 493 strong controls, 20,294 weak profiles counted by group, 71,978 pairs of controls and 2,621,138 lower bounds. The table gives the only exceptions allowed in the primary pass. Indices start at zero. Each occurs at weak cap 1, strong control index 0 and split index 8.

| Strong scale index | Weak scale indices |
|---:|---|
| 73 | 51 |
| 74 | 50, 51, 52, 53 |
| 75 | 55 |

For each of those six scale pairs the supplement adds the reference (0.28, 4, 14), keeping the previous references and grid. It recomputes all four controls at all 41 split indices. All 984 additional values must be strictly above their respective charges. No entry may decrease, and entries outside indices 4 through 14 must remain unchanged. The supplementary columns replace the corresponding primary columns in the final test. Both sets of original files remain available.

The pilot and the full calculation use the same C++ library for Sections 9–13. The opening comment of `l59proof.cpp` uses the equation numbers from an earlier draft.

## Short test

```sh
python3 -I -B run.py --pilot
```

This builds in a fresh directory named `pilot95`. It runs the exact arithmetic tests, rejects eight malformed inputs, checks ten weak indices in each of five groups, then checks the four affected weak profiles at strong index 74 with and without the added reference. The eight diagnostic lines from the C++ checker are intentional. The short test does not certify the full grid.

## Files and acceptance checks

- `trim.py` and `splinecheck.py` supply the marks, scales and spline coefficients. Their standalone modes are unnecessary for this calculation.
- `l58coef.py` constructs enclosures with 182-bit Arb arithmetic. `l58search.hpp` selects candidate parameters. `l58bound.hpp` and `l59proof.cpp` verify the required bounds with outward rounding. `l58test.py` checks 42,847 enclosure operations and their endpoint sharpness against rational arithmetic.
- `l59pass.py` runs the primary grid. `l61repair.py` runs the supplement. Their respective `check` modes reconstruct the inputs and verify the checksums and minima. The `run` modes perform the actual row computations.
- `l61audit.py` uses only the Python standard library. It determines the number of tangents and the grid parameters independently, verifies each recorded lower bound by integer cross multiplication and checks the exact set of exceptions. The complete run writes `audit.json` in the output directory.
- `primary` and `supplement` each contain a manifest and one JSON and binary file per group. Binary arrays are little-endian binary64 values in C order, with axes for the strong control, weak scale and split. Each JSON record gives the dimensions, index lists, parameter choices, checksums and minima. The manifest includes the build and binary information directly or by reference to the primary manifest.

In the reference run the smallest combined net margin was

```text
359702271820422951 / 72057594037927936000000
```

at strong scale 73, cap 1, weak scale 50, strong control 0 and split index 8. This exceeds 0.000004991871802. The smallest supplementary margin exceeded 0.001586071584. The true acceptance test uses exact comparisons with zero after subtracting the specified charges. Reported decimal values and checksums from another build are for comparison only.
