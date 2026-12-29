# Quadratic weights and the lower bound for Erdős problem 838

[Note (PDF)](quadratics.pdf) · [Source](article.md) · [Finite check](quadrature.py) · [Evaluation](verify.py) · [Second finite check](independent/quadrature.py) · [Second evaluation](independent/check.py)

The convex subset constant satisfies **$c\ge 0.3986897018363723>0.39868$**. With the upper bound of the [updated bounds](../updates/README.md), which does not change, this gives $0.39868<c<0.44320$.

The [previous note](../excess/README.md) used 41 rows of the growth inequality (G+) that do not open the gates of a corridor. This note replaces them by 13 rows. They come from a weighted identity with functions that are quadratic up to a cutoff and affine beyond it. The coefficients depend on the mark, in 32 intervals. The new rows hold for every corridor, and they need no table of profiles. They are followed by the 29 rows of [Boundary terms](../boundary/README.md) that open the gates.

## What is checked

All four programs need Python 3.10 or later and use only its standard library.

| Program | What it does |
|---|---|
| [quadrature.py](quadrature.py) | Computes the constants of the 13 new rows and checks the inequalities (19) and (20) of the note for each of them |
| [verify.py](verify.py) | Computes the 42 rows, the endpoint and the final quotient |
| [independent/quadrature.py](independent/quadrature.py) | Repeats the first check on other grids and with other bounds |
| [independent/check.py](independent/check.py) | Repeats the evaluation in another way |

For each row, (15) in the note is an inequality between two functions of $t\ge0$. At the nodes the programs check that the quotient is at most $0.9997$, and the difference covers the values in between. For $t\ge1024$ they check (20).

| | `quadrature.py` | `independent/quadrature.py` |
|---|---:|---:|
| Nodes in $t$ | 1026 | 1090 |
| Rectangles in $\xi,\zeta$ | 2064 × 1584 | 2261 × 1744 |
| Values of $\varepsilon$ in the tables of $V$ | 49 | 57 |
| Unit of rounding | $2^{-64}$ | $2^{-78}$ |
| Bounds for the exponential | $(1-x/2^{32})^{2^{32}}$ and $(1+x/2^{32})^{-2^{32}}$ | Taylor polynomials of degrees 3 and 4 |
| Quadratic functions on the sides | Coefficients from the formulas of Section 7 | Coefficients from three values |
| Step in $s$ for (20) | $1/64$ | $1/80$ |

Here $x=t\xi$ at the nodes and $x=s$ in (20). The bounds for the exponential apply below the cutoffs of 64 and 96 respectively. The largest quotient of the first program at a node is 0.999535681, for $\beta=0.18$. The note lists its results for the 13 rows, and the program stops if one of them differs. The second program checks the same bounds at its own nodes. See the [notes on the second check](independent/README.md) for its method.

The two evaluations confirm the endpoint $e_0=216128268669975133/218727600000000000$ and obtain the same values of $\sigma$ in all 42 rows.

| | `verify.py` | `independent/check.py` |
|---|---|---|
| New rows | Functions of [quadrature.py](quadrature.py) | Functions of [independent/quadrature.py](independent/quadrature.py) |
| Other rows and powers | Computed in the program | Functions of [boundary/independent/check.py](../boundary/independent/check.py) and of the programs that it loads |
| Final denominator | $H+W/\rho$ | $K$ of the evaluation lemma directly |
| Final lower bound, rounded down | $3986897018363723/10^{16}$ | $39868970183637287572/10^{20}$ |

The second lower bound is slightly larger because its enclosures are narrower. The note states the first. The evaluations use the 13 new rows, so they prove the bound only together with one of the finite checks.

## Inputs

The file [rows.json](rows.json) has one list for each new row. It contains $100\beta$ and then the nine integers $b_{10},b_{11},b_{12},b_{20},\dots,b_{32}$ of Section 6. The file [data.json](data.json) contains the following lists.

| Key | Content |
|---|---|
| `KNOTS` | The 43 values of $\rho$ in (23), in millionths |
| `TS`, `SLOPES` | $100t$ and $10^5\lambda$ for the 14 rows (8) of Boundary terms |
| `MS`, `XS` | $1000m$ and $10^5x$ for the 15 rows (13) of Boundary terms |

The programs check the digests of the files that they read. The second evaluation has its own copy of the parameters of the 29 rows. It loads functions from the independent programs in [boundary](../boundary/independent), [logarithm](../logarithm/independent) and [profiles](../profiles/independent), so keep them in place.

## What the programs assume

The programs do not check the proofs in Sections 1 to 5 beyond the finite computations listed above. They also use the following results without checking them again.

- **The reductions of [Sharper bounds](../sharper-bounds/README.md)**, Sections 2 to 10, including Lemma 7.
- **The estimate (A) of the [updated bounds](../updates/README.md)**, proved in their Sections 1–4 from the tables of the [supplement](../supplement/README.md).
- **The 29 rows of [Boundary terms](../boundary/README.md)**, Sections 1 to 6. Run [trees.py](../boundary/trees.py) and its [second check](../boundary/independent/trees.py) for the finite part. Both need a C++17 compiler.

The four tables of profiles and the finite checks of [The mean mark](../mean/README.md), [A mark-dependent cutoff](../marks/README.md) and [The excess term](../excess/README.md) are no longer needed.

The lower bound also uses the construction and intermediate proof steps of Howe, Huffman, Kohlmeyer and Kruer in an unrefereed manuscript.

Alejandro Perez-Valseca chose the problem and directed the research. OpenAI Codex (GPT-6.3-Astra) developed the argument and the programs. Claude (Opus 5.6) wrote the note and this guide. No human expert has reviewed the work. The improvement has not been formalized in Lean. The exact value of $c$ remains open.

## Run the programs

Run the commands from the repository root. All four must exit successfully.

```sh
python3 -I -B quadratics/quadrature.py
python3 -I -B quadratics/verify.py
python3 -I -B quadratics/independent/quadrature.py
python3 -I -B quadratics/independent/check.py
```

## Rebuild the PDF

Use a separate Python environment for typesetting. The [build script](build.py) reads [article.md](article.md) and [style.typ](style.typ) and writes [quadratics.pdf](quadratics.pdf). Once the pinned packages are installed, it runs offline.

```sh
python3 -m pip install -r quadratics/requirements.txt
python3 -I -B quadratics/build.py
```
