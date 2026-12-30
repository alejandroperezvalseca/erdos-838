# Reversed corridors and the lower bound for Erdős problem 838

[Note (PDF)](reversal.pdf) · [Source](article.md) · [Evaluation](verify.py) · [Second evaluation](independent/check.py)

The convex subset constant satisfies **$c\ge 0.4008722360605174>0.40087$**. With the upper bound of the [updated bounds](../updates/README.md), which does not change, this gives $0.40087<c<0.44320$.

This note continues [Quadrature margins](../margins/README.md), called [MG] below. It changes the proof of the lower bound in two places.

- **The first 22 rows.** The finite check of [Three-piece weights](../thirds/README.md), called [TP] below, leaves some room in each row. The note finds a larger $\delta$ in the bound $N(t)\le(1-\delta)E(t)$ from the same check and uses it better, with a term that [MG] left out.
- **The rows that scale the past.** Reversing a corridor exchanges the contributions of its steps and its corners. So the rows of [Boundary terms](../boundary/README.md) can use one slope for the steps and another for the corners.

The bound uses 101 rows and 102 partition points. There are 22 rows of the first kind, 35 of the second, and 44 of a family that is already proved in [Boundary terms](../boundary/README.md).

## What is checked

Both programs need Python 3.10 or later and use only its standard library. They use exact fractions, and enclosures for the powers.

| Program | What it does |
|---|---|
| [verify.py](verify.py) | Computes the 101 rows, using [profiles.py](profiles.py) for the first 22, and evaluates the bound with the functions of [thirds/verify.py](../thirds/verify.py) |
| [independent/check.py](independent/check.py) | Reads the table of the published note, computes the 101 rows again and integrates the denominator $K$ of the evaluation lemma directly |

| Result | Value |
|---|---:|
| Rows | 101 |
| Endpoint $e_0$ | between $0.98823$ and $0.98824$ |
| Lower bound, rounded down | $4008722360605174/10^{16}$ |

Both programs print the exact fraction $e_0$. The first one stops if its bound differs from the value in the table, and the second one if its bound is less.

The second program finds the maxima $\tau_i$ of Section 6 in another way. The function to maximize is concave, so two tangents, one with positive slope and one with slope at most zero, bound it by the value at their intersection. The tangent points are the ends of an interval found by 32 bisections, and all the numbers are fractions. This gives slightly smaller costs $\sigma$ in the 35 rows with two slopes. The other 66 rows are the same in both programs.

It evaluates powers $v^m$ for $1<v\le 2$ and $0<m\le 1$ as in [margins/independent/check.py](../margins/independent/check.py). The method is described in the [guide to that program](../margins/README.md#what-is-checked).

## Inputs

The file [data.json](data.json) has the partition points and the parameters of 79 rows, as integers in units of $10^{-6}$. Its SHA-256 digest is

`76c20225bfaa7cc3beab62154e0a44772a076fd38e994e690a70020fb2f22139`

| Field | Entries | Meaning |
|---|---:|---|
| `KNOTS` | 102 | Values of $\rho$ at the partition points |
| `TS` | 35 | Scale $t$ of the past |
| `STEP` | 35 | Slope $\lambda_{\mathsf S}$ for the steps |
| `CORNER` | 35 | Slope $\lambda_{\mathsf C}$ for the corners |
| `MS` | 44 | Parameter $m$ of the last 44 rows |
| `XS` | 44 | Parameter $x$ of the last 44 rows |

Both programs check the digest. They also use these files of [TP].

- `verify.py` and `profiles.py` use [thirds/quadrature.py](../thirds/quadrature.py), [thirds/verify.py](../thirds/verify.py), [thirds/rows.json](../thirds/rows.json) and [thirds/data.json](../thirds/data.json). The costs and the quotients come from the list of expected results in `thirds/quadrature.py`.
- `independent/check.py` takes the costs and the quotients from the table in [thirds/article.md](../thirds/article.md). It uses [thirds/independent/quadrature.py](../thirds/independent/quadrature.py) for the constants of the intervals.

Keep the folder [thirds](../thirds) in place.

## What the programs assume

The programs do not check the proofs in Sections 1 to 6 of the note, and they do not repeat the integrals. They use the following results without checking them again.

- **The analytic part and the finite check of [Three-piece weights](../thirds/README.md).** Run [thirds/quadrature.py](../thirds/quadrature.py) to compute the table again. The program stops if a value differs.
- **The analytic part of [Paired marks](../paired/README.md)**, Sections 1 to 6, and the integration formulas of its Section 7. Its finite check is not needed.
- **Sections 1 and 2 of [Quadrature margins](../margins/README.md).** Its rows and its programs are not used.
- **The reductions of [Sharper bounds](../sharper-bounds/README.md)**, Sections 2 to 10, including Lemma 7.
- **The estimate (A) of the [updated bounds](../updates/README.md)**, proved in their Sections 1–4 from the tables of the [supplement](../supplement/README.md).
- **Sections 1 to 6 of [Boundary terms](../boundary/README.md).** Run [trees.py](../boundary/trees.py) and its [second check](../boundary/independent/trees.py) for the finite part. Both need a C++17 compiler.

The four tables of profiles and the finite checks of [The mean mark](../mean/README.md), [A mark-dependent cutoff](../marks/README.md), [The excess term](../excess/README.md) and [Quadratic weights](../quadratics/README.md) are not needed.

The lower bound also uses the construction and intermediate proof steps of Howe, Huffman, Kohlmeyer and Kruer in an unrefereed manuscript.

Alejandro Perez-Valseca chose the problem and directed the research. OpenAI Codex (GPT-6.3-Astra) developed the argument and the programs. Claude (Opus 5.6) wrote the note and this guide. No human expert has reviewed the work. The improvement has not been formalized in Lean. The exact value of $c$ remains open.

## Run the programs

Run the commands from the repository root. Both must exit successfully.

```sh
python3 -I -B reversal/verify.py
python3 -I -B reversal/independent/check.py
```

## Rebuild the PDF

Use a separate Python environment for typesetting. The [build script](build.py) reads [article.md](article.md) and [style.typ](style.typ) and writes [reversal.pdf](reversal.pdf). Once the pinned packages are installed, it runs offline.

```sh
python3 -m pip install -r reversal/requirements.txt
python3 -I -B reversal/build.py
```
