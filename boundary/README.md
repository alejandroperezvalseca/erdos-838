# Boundary terms and the lower bound for Erdős problem 838

[Note (PDF)](boundary.pdf) · [Source](article.md) · [Trees](trees.py) · [Evaluation](verify.py) · [Second check of the trees](independent/trees.py) · [Second evaluation](independent/check.py)

The convex subset constant satisfies **$c\ge 0.3968372224337999>0.39683$**. With the upper bound of the [updated bounds](../updates/README.md), which does not change, this gives $0.39683<c<0.44320$.

The [previous note](../mean/README.md) ended with two rows of the growth inequality (G+) that open the gates of a corridor. This note replaces them by 29 rows. It keeps a quadratic term at the gates that the earlier proofs discarded, and it uses that term to lower the cost of the opening. For 14 of the rows it also scales the measures that describe the past. The other 15 come from one new pair in the quadratic test of [Sharper bounds](../sharper-bounds/README.md). For this pair the note only needs functions of the form $\phi(p)+\psi(q)$, so it can subtract a term whose integral against them is zero. The constant $\mu$ for the mean of the two parameters goes from $0.395$ to $0.3936$.

## What is checked

All four programs need Python 3.10 or later and use only its standard library. The two programs for the trees also need a C++17 compiler. Set `CXX` to select one. The compiler for `trees.py` must support `__int128`.

| Program | What it does |
|---|---|
| [trees.py](trees.py) | Compiles [check.cpp](check.cpp) in a temporary directory and checks the additive test of Section 5 on every leaf |
| [verify.py](verify.py) | Checks the coefficients of Section 4, the inequalities of Section 7 and the mean over its whole grid, and computes the 65 rows, the endpoint and the final quotient |
| [independent/trees.py](independent/trees.py) | Compiles [additive.cpp](independent/additive.cpp) and repeats the check of Section 5 with the meshes and fields of a [separate checker](../sharper-bounds/certificates/independent/widening/README.md) |
| [independent/check.py](independent/check.py) | Repeats the calculations of Sections 4, 7 and 8, except for the grid of the mean |

The two checks of the trees agree on the numbers of leaves, correction digits and mark cells.

| Domain | Numerical leaves | Analytic leaves | Mark cells | Margin, `trees.py` | Margin, `independent/trees.py` |
|---|---:|---:|---:|---:|---:|
| Face | 2705 | 74 | 33678272 | 342 | 429 |
| Box | 14296 | 225 | 218736192 | 338 | 340 |

The margins are in units of $2^{-25}$ and rounded down. Only their sign matters. The first program works with integers. The second works with binary64 numbers and rounds against the inequality to be proved, as explained in [its notes](independent/README.md).

The two evaluations confirm the endpoint $e_0=720490720588975737/729092000000000000$ and the numerators of $\sigma$ in the first two tables of Section 8. They stop if one of them differs.

| | `verify.py` | `independent/check.py` |
|---|---|---|
| Maxima of Section 4 | Bisection with the values of the polynomial and its derivative | Subdivision of its Bernstein coefficients in degree seven |
| Mean, tails | Computed with the new $\mu$ | Computed with the new $\mu$ |
| Mean, other values | Repeats the grid of [mean/quadrature.py](../mean/quadrature.py) | Uses the published quotient of [mean/independent/quadrature.py](../mean/independent/quadrature.py) |
| Entry profiles and powers | Functions of [logarithm/verify.py](../logarithm/verify.py) | Functions of [logarithm/independent/check.py](../logarithm/independent/check.py) |
| Final denominator | $H+W/\rho$ | $K$ directly |
| Final lower bound, rounded down | $3968372224337999/10^{16}$ | $39683722243380076317/10^{20}$ |

The second lower bound is slightly larger because its enclosures are narrower. The note states the first.

## Inputs

The programs for the trees read [data.json](data.json) and check its SHA-256 digest. The file holds the pair $(1/40,66/5)$, the factor $49/50$ for the face, the two subdivision trees and one digit from 0 to 4 for the correction on each numerical leaf. Section 5 describes the format.

The evaluations read `row70.json` and `row40.json` from [sharper-bounds/certificates/lower](../sharper-bounds/certificates/lower) and `row55.json` and `row25.json` from [logarithm](../logarithm), and check their digests. Keep the programs of the earlier notes in place, since these programs load functions from them.

## What the programs assume

The programs do not check the proofs in Sections 1 to 7 beyond the finite computations listed above. They also use the following results without checking them again.

- **The reductions of [Sharper bounds](../sharper-bounds/README.md)**, Sections 2 to 10, including Lemma 7.
- **The estimate (A) of the [updated bounds](../updates/README.md)**, proved in their Sections 1–4 from the tables of the [supplement](../supplement/README.md). The note applies it to a scaled past.
- **Propositions 1 and 3 of [The mean mark](../mean/README.md)**, Proposition 1 of [A truncated logarithm](../logarithm/README.md) and Lemmas A, B and C of [Entry profiles](../profiles/README.md).
- **Inequality (32) of Sharper bounds** for the four tables. Run the [verifier](../sharper-bounds/certificates/lower/verify.py) for `row70.json` and `row40.json`, and the [local check](../logarithm/local.py) for `row55.json` and `row25.json`. There are separate checkers for [the first two](../sharper-bounds/certificates/independent/lower/README.md) and [the last two](../logarithm/independent/local.py).

The lower bound also uses the construction and intermediate proof steps of Howe, Huffman, Kohlmeyer and Kruer in an unrefereed manuscript.

Alejandro Perez-Valseca chose the problem and directed the research. OpenAI Codex (GPT-6.3-Astra) developed the argument and the programs. Claude (Opus 5.6) wrote the note and this guide. No human expert has reviewed the work. The improvement has not been formalized in Lean. The exact value of $c$ remains open.

## Run the programs

Run the commands from the repository root. All four must exit successfully.

```sh
python3 -I -B boundary/trees.py
python3 -I -B boundary/verify.py
python3 -I -B boundary/independent/trees.py
python3 -I -B boundary/independent/check.py
```

## Rebuild the PDF

Use a separate Python environment for typesetting. The [build script](build.py) reads [article.md](article.md) and [style.typ](style.typ) and writes [boundary.pdf](boundary.pdf). Once the pinned packages are installed, it runs offline.

```sh
python3 -m pip install -r boundary/requirements.txt
python3 -I -B boundary/build.py
```
