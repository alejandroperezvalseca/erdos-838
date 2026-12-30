# Entrance densities and the lower bound for Erdős problem 838

[Note (PDF)](entrance.pdf) · [Source](article.md) · [Evaluation](verify.py) · [Second evaluation](independent/check.py)

The convex subset constant satisfies **$c\ge 0.4010393296125924>0.401$**. With the upper bound of the [updated bounds](../updates/README.md), which does not change, this gives $0.401<c<0.44320$.

This note continues [Reversed corridors](../reversal/README.md). It uses 101 rows and 102 partition points again, and all the rows change.

- **The 79 rows that open the gates.** The corners of a corridor were charged with the largest possible density. The note charges them with the density at the entrance of each section. This density is tied to the one at the exit, so a section cannot be expensive at both ends.
- **The 22 rows that keep the gates.** The finite check of [Three-piece weights](../thirds/README.md), called [TP] below, bounds the two fields of the future separately at each pair of marks. But one field depends only on $p$ and the other only on $q$. A second finite calculation bounds from below what this saves. The check of [TP] is not repeated.

## What is computed

| Program | What it does |
|---|---|
| [prepare.py](prepare.py) | Writes the integers that `gain.cpp` reads, computed with fractions from the constants of [TP] |
| [gain.cpp](gain.cpp) | Computes the savings $g_0$ and $g_\infty$ of Section 9 of the note for the 22 rows, with integers of 64 and 128 bits |
| [independent samples](independent/samples.py) and [second calculation](independent/gain.cpp) | Bound both savings by converting point samples to Bernstein coefficients |
| [verify.py](verify.py) | Reads the savings from [gains.txt](gains.txt), computes the 101 rows and evaluates the bound |
| [independent/check.py](independent/check.py) | Checks that the second table covers the savings used, then evaluates the 101 rows and the bound again from the first table |

| Result | Value |
|---|---:|
| Rows | 101 |
| Endpoint $e_0$ | between $0.98822$ and $0.98823$ |
| Lower bound, rounded down | $4010393296125924/10^{16}$ |

The Python programs need Python 3.10 or later and use only its standard library. `gain.cpp` needs a C++17 compiler with the type `__int128`, such as GCC or Clang on a 64-bit system. It must be compiled with assertions enabled.

## Data

**[data.json](data.json)** has the partition points and the parameters of the 79 rows, as integers. Its SHA-256 digest is

`8c8996cc979f8e57fdd6403263a3cd862632fc63e987422be4a230389ac09448`

| Field | Entries | Unit | Meaning |
|---|---:|---:|---|
| `KNOTS` | 102 | $10^{-6}$ | Values of $\rho$ at the partition points |
| `TS` | 35 | $10^{-6}$ | Scale $t$ of the past in the first 35 of the 79 rows |
| `MS` | 44 | $10^{-6}$ | Parameter $m$ of the other 44 rows |
| `STEP` | 79 | $10^{-6}$ | Slope $\lambda_{\mathsf S}$ for the steps |
| `CORNER` | 79 | $10^{-6}$ | Slope $\lambda_{\mathsf C}$ for the corners |
| `U8` | 79 | $10^{-8}$ | Constant $\tau'$ of condition (4) in the note |

**[gains.txt](gains.txt)** is the output of `gain.cpp`, with one line for each of the 22 rows. Its SHA-256 digest is

`d279696f1508c3dae1a46093cbc91f8abdd65a8715be0b6509b6b07bd53ff5d5`

| Word before the number | Meaning |
|---|---|
| `tail` | $10^8g_\infty$, the saving for all $t\ge4096$ |
| `beta` | $100\beta$ |
| `gain` | $10^8g_0$, the least of the 1362 savings |
| `node` | Index of the case with the least saving. 0 is $t=0$, 1 to 1360 are the nodes with $2^{-22}\le t<4096$ in increasing order, and 1361 is $t\ge4096$ |
| `k` | 1 if the computed lower bound for $\mathcal G_k$ is at least the one for $\mathcal G_\ell$, and 0 otherwise. The program compares with zero when $t>3$ |

The constants of the 22 rows and the table of quotients come from [TP]. Keep [thirds](../thirds) and [reversal](../reversal) in place.

## What the programs assume

The programs do not check the proofs in Sections 1 to 8 and 10 of the note. They use the following results without checking them again.

- **The analytic part and the finite check of [Three-piece weights](../thirds/README.md).** Section 6 of the note explains why that check also bounds the interpolated table, which is what is needed here. Run [thirds/quadrature.py](../thirds/quadrature.py) to compute its table again. The program stops if a value differs.
- **The analytic part of [Paired marks](../paired/README.md)**, Sections 1 to 6, and the integration formulas of its Section 7. Its finite check is not needed.
- **Sections 1 and 2 of [Quadrature margins](../margins/README.md).**
- **Sections 3 to 6 of [Reversed corridors](../reversal/README.md).** Its rows are not used.
- **The reductions of [Sharper bounds](../sharper-bounds/README.md)**, Sections 2 to 10, including Lemma 7.
- **The estimate (A) of the [updated bounds](../updates/README.md)**, proved in their Sections 1–4 from the tables of the [supplement](../supplement/README.md).
- **Sections 1 to 6 of [Boundary terms](../boundary/README.md).** Run [trees.py](../boundary/trees.py) and its [second check](../boundary/independent/trees.py) for the finite part. Both need a C++17 compiler.

The four tables of profiles and the finite checks of [The mean mark](../mean/README.md), [A mark-dependent cutoff](../marks/README.md), [The excess term](../excess/README.md) and [Quadratic weights](../quadratics/README.md) are not needed.

The lower bound also uses the construction and intermediate proof steps of Howe, Huffman, Kohlmeyer and Kruer in an unrefereed manuscript.

Alejandro Perez-Valseca chose the problem and directed the research. OpenAI Codex (GPT-6.3-Astra) developed the argument and the programs. Claude (Opus 5.6) wrote the note and this guide. No human expert has reviewed the work. The improvement has not been formalized in Lean. The exact value of $c$ remains open.

## Run the programs

Run the commands from the repository root. To evaluate the bound from the file of savings, run both programs. They must exit successfully.

```sh
python3 -I -B entrance/verify.py
python3 -I -B entrance/independent/check.py
```

To compute the savings again, run these commands in Bash with assertions enabled.

```sh
g++ -std=c++17 -O3 entrance/gain.cpp -o gain
python3 -I -B entrance/prepare.py | ./gain
```

The output must equal [gains.txt](gains.txt). Follow the [independent instructions](independent/README.md) to recompute the second table and compare it with the first.

## Rebuild the PDF

Use a separate Python environment for typesetting. The [build script](build.py) reads [article.md](article.md) and [style.typ](style.typ) and writes [entrance.pdf](entrance.pdf). Once the pinned packages are installed, it runs offline.

```sh
python3 -m pip install -r entrance/requirements.txt
python3 -I -B entrance/build.py
```
