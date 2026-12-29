# Paired marks and the lower bound for Erdős problem 838

[Note (PDF)](paired.pdf) · [Source](article.md) · [Finite check](quadrature.py) · [Evaluation](verify.py) · [Second finite check](independent/quadrature.py) · [Second evaluation](independent/check.py)

The convex subset constant satisfies **$c\ge 0.4001976159357835>2/5$**. With the upper bound of the [updated bounds](../updates/README.md), which does not change, this gives $0.40019<c<0.44320$.

The [previous note](../quadratics/README.md) used 13 rows of the growth inequality (G+) that do not open the gates of a corridor, followed by the 29 rows of [Boundary terms](../boundary/README.md) that open them. This note replaces the 13 rows and the first two of the 29 by 22 rows. They come from a weighted identity that pairs each mark $p$ of the future with two marks of the past, $p$ and $p/(2-p)$. The new rows hold for every corridor. They do not use the finite check of the previous note or any table of profiles.

## What is checked

All four programs need Python 3.10 or later and use only its standard library.

| Program | What it does |
|---|---|
| [quadrature.py](quadrature.py) | Computes the constants of the 22 new rows and makes the finite check of Section 7 of the note for each of them |
| [verify.py](verify.py) | Computes the 49 rows, the endpoint and the final quotient |
| [independent/quadrature.py](independent/quadrature.py) | Repeats the finite check on another mesh, with its own tables and a separate integration |
| [independent/check.py](independent/check.py) | Repeats the evaluation and integrates the denominator $K$ of the evaluation lemma directly |

For each row, (16) in the note is an inequality $N(t)\le E(t)$ between two functions of $t\ge0$. At the nodes the first program checks that the quotient is at most $0.999825$, and the difference covers the values in between. For $t\ge2^{20}$ it computes the bound (23) and checks that it is at most 1.

| Data of `quadrature.py` | Value |
|---|---:|
| Intervals of the partition in each mark | 55 |
| Nodes in $t$ | 1682 |
| Cells in $p,q$ | 2617 × 1857 |
| Values of $\varepsilon$ in the tables | 49 |
| Unit of rounding for the tables and the weights | $2^{-84}$ |
| Unit of rounding for the powers of the exponentials | $2^{-96}$ |
| Step in $s$ for (23) | $1/128$ |

The largest quotient at a node is 0.999770849, for $\beta=0.45$ at $t=0$. The note lists the results for the 22 rows, and the program stops if one of them differs.

The evaluation gives the endpoint $e_0=2161468527478859723/2187276000000000000$ and the lower bound $4001976159357835/10^{16}$, rounded down. It uses the 22 new rows, so it proves the bound only together with the finite check. The second evaluation confirms $e_0$ and obtains the same values of $\sigma$ in all 49 rows. See the [notes on the second check](independent/README.md) for the methods of the other two programs. The second evaluation loads earlier functions from [boundary/independent/check.py](../boundary/independent/check.py), which in turn loads programs from [logarithm](../logarithm/independent) and [profiles](../profiles/independent), so keep these folders in place.

## Inputs

The file [rows.json](rows.json) has one list for each new row. It contains $100\beta$ and then four groups of six integers. These are the Bernstein coefficients, in units of $10^{-7}$, of the polynomials $b_1,b_2,b_3,b_4$ of Section 5. The file [data.json](data.json) contains the following lists.

| Key | Content |
|---|---|
| `KNOTS` | The 50 values of $\rho$ in (24), in millionths |
| `TS`, `SLOPES` | $100t$ and $10^5\lambda$ for the last 12 rows (8) of Boundary terms |
| `MS`, `XS` | $1000m$ and $10^5x$ for the 15 rows (13) of Boundary terms |

The programs check the digests of these files.

## What the programs assume

The programs do not check the proofs in Sections 1 to 6 beyond the finite computations listed above. They also use the following results without checking them again.

- **The reductions of [Sharper bounds](../sharper-bounds/README.md)**, Sections 2 to 10, including Lemma 7.
- **The estimate (A) of the [updated bounds](../updates/README.md)**, proved in their Sections 1–4 from the tables of the [supplement](../supplement/README.md).
- **27 of the 29 rows of [Boundary terms](../boundary/README.md)**, Sections 1 to 6. The first two are not used. Run [trees.py](../boundary/trees.py) and its [second check](../boundary/independent/trees.py) for the finite part. Both need a C++17 compiler.

The four tables of profiles and the finite checks of [The mean mark](../mean/README.md), [A mark-dependent cutoff](../marks/README.md), [The excess term](../excess/README.md) and [Quadratic weights](../quadratics/README.md) are not needed.

The lower bound also uses the construction and intermediate proof steps of Howe, Huffman, Kohlmeyer and Kruer in an unrefereed manuscript.

Alejandro Perez-Valseca chose the problem and directed the research. OpenAI Codex (GPT-6.3-Astra) developed the argument and the programs. Claude (Opus 5.6) wrote the note and this guide. No human expert has reviewed the work. The improvement has not been formalized in Lean. The exact value of $c$ remains open.

## Run the programs

Run the commands from the repository root. All four must exit successfully.

```sh
python3 -I -B paired/quadrature.py
python3 -I -B paired/verify.py
python3 -I -B paired/independent/quadrature.py
python3 -I -B paired/independent/check.py
```

## Rebuild the PDF

Use a separate Python environment for typesetting. The [build script](build.py) reads [article.md](article.md) and [style.typ](style.typ) and writes [paired.pdf](paired.pdf). Once the pinned packages are installed, it runs offline.

```sh
python3 -m pip install -r paired/requirements.txt
python3 -I -B paired/build.py
```
