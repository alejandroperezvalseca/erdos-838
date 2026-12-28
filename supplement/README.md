# Supplement to Sharper bounds

[PDF](supplement.pdf) · [Source](article.md) · [Sharper bounds, version 2.1.0](../sharper-bounds/sharper-bounds.pdf)

This supplement raises the lower bound for the Erdős–Hammer coefficient from $c>0.393634$ to **$c>0.395009$**. Section 14 uses five inequalities. The fourth is the new one. Two implementations verified the grid calculation, including the six supplementary columns in Section 12.3.

The argument uses Part I of *Sharper bounds*, including results that depend on the unrefereed manuscript of Howe, Huffman, Kohlmeyer and Kruer. The upper bound in Part II is independent of this supplement. The new argument has no Lean formalization or human expert review. AI systems developed and reviewed the argument and code.

## Reproduce the calculations

Use Linux on a little-endian x86-64-v3 machine with C++20 compilers available as `g++` and `clang++`. Use a Python 3.14 virtual environment. From this directory run

```sh
python3 -m pip install -r certificates/marks/requirements.txt
python3 -I -B certificates/check_auxiliary.py
python3 -I -B certificates/marks/run.py --output certificates/marks/evidence95
bash certificates/independent/marks/run.sh certificates/independent/marks/second95
```

The [auxiliary checks](certificates/AUXILIARY.md) cover the tail, the numerical reductions and the final evaluation. The [95-mark verifier](certificates/marks/README.md) computes the lower bounds for the finite grid. Its first pass leaves six entries unresolved. Section 12.3 covers those entries by adding one reference and recomputing 984 values. The final audit checks the combined result. Keep the output directory for inspection and choose a new directory for any subsequent run.

The [independent verifier](certificates/independent/marks/README.md) was written from the mathematical specification. Both programs found the same six inconclusive entries before the supplementary check. Both obtained a final minimum net margin greater than 0.000004991871802 at the same indices. The interval endpoints differ slightly.

Use the Python launcher for the original check. It builds the C++ library and constructs the arrays with the dimensions, index ranges and signs required by the internal C++ routines. Those routines assume these preconditions and should only be called through the supplied drivers.

The audit of saved files checks coverage, hashes and comparisons with the thresholds. To reproduce the bounds themselves, start with a fresh output directory and run the calculation above. The interval operations rely on the compiler respecting directed rounding. Keep the supplied build flags. The included arithmetic tests check the local build on sample inputs.

## Rebuild the PDF

The typesetting dependencies are separate from the calculation dependencies. In this directory run

```sh
python3 -m pip install -r requirements.txt
python3 -I -B build.py
```

The build reads [article.md](article.md), [style.typ](style.typ) and [opening.typ](opening.typ). It produces [supplement.pdf](supplement.pdf) and a temporary Typst source file.
