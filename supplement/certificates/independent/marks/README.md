# Independent verification of the 95 marks

This program checks the finite inequalities in Sections 8–13 of [the supplement](../../../article.md), with the allowances at the end of Section 7.3. It uses the reductions and sign conditions in earlier sections. The [auxiliary checks](../../AUXILIARY.md) cover the numerical tests in those reductions and the final evaluation.

A separate Codex agent wrote the program from the mathematical specification without consulting the first implementation or its results. It recorded the entire first pass before reading Section 12.3. The distribution uses a portable launcher and records hashes of the distributed code and local executable. The calculations use the same sources for the mathematical inputs, interval operations and witness search as in that independent run.

## Reproduce both passes

Use Linux on an x86-64-v3 machine with Bash, Clang capable of C++20 and strict floating-point arithmetic, Python 3.14 and python-flint 0.9.0. The original independent calculation used Clang 23.1.5. In this directory, with a Python virtual environment active, run

```sh
python3 -m pip install python-flint==0.9.0
bash run.sh second95
```

Choose a new directory each time. The launcher copies the sources there, builds the executable and runs the arithmetic tests, negative controls and small rational examples. It then runs the full calculation and a separate audit. Allow about an hour of CPU time on a recent desktop processor. Keep the compiler flags in [compilar](compilar). The interval arithmetic relies on directed rounding.

The first pass reports six inconclusive entries. The driver requires exactly those entries. It saves the summary in `first.json`, adds the reference in Section 12.3 and recomputes 984 bounds. It checks every replacement against the first pass, requires bitwise equality outside the affected range and checks strict positivity after the allowances. The combined check covers 2,621,138 bounds. The launcher must exit with status zero and print `PASS` on its last line.

## Files and results

- [entradas.py](entradas.py) constructs input intervals with rational arithmetic and Arb at 320 bits.
- [filas.cpp](filas.cpp) calculates the row bounds with SSE2 interval operations and upward rounding. The implementation uses a power of two as the common normalization.
- [verificar.py](verificar.py) constructs the groups and checks the binary results by exact comparisons. [suplemento.py](suplemento.py) checks the exceptions, supplementary columns and combined minimum.
- [pruebas.py](pruebas.py) checks 5,100 arithmetic cases and rejects altered inputs. [contraste.py](contraste.py) checks the formulas on three marks against explicit rational enumeration.

Logs and field names in this implementation are in Spanish. In the output directory, `primary/resumen.json` records the first pass and `supplement/resumen.json` the combined result. The first field of `peor` is the minimum net margin as a fraction. The remaining fields identify the strong index, denominator of the cap, tangent index, weak index, split index, hexadecimal lower bound and allowance in millionths. In the independent calculation the minimum was greater than 0.000004991871802 at indices (73, 1, 0, 50, 8). Witness choices may vary with the build. The audit reconstructs inputs and checks saved results and hashes. Recomputing the inequalities requires a fresh run.
