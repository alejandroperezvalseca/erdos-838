# The excess term and the lower bound for Erdős problem 838

[Note (PDF)](excess.pdf) · [Source](article.md) · [Finite check](quadrature.py) · [Evaluation](verify.py) · [Second finite check](independent/quadrature.py) · [Second evaluation](independent/check.py)

The convex subset constant satisfies **$c\ge 0.3972461239671347>0.39724$**. With the upper bound of the [updated bounds](../updates/README.md), which does not change, this gives $0.39724<c<0.44320$.

The [previous note](../marks/README.md) started with 21 rows of the growth inequality (G+). They came from a logarithm truncated at a cutoff that depends on the mark. This note keeps the excess above the cutoff, which the earlier proof discarded. The additional term gives 25 new rows, which replace those 21 and hold for every corridor. They are followed by 16 rows of [A truncated logarithm](../logarithm/README.md) and the 29 rows of [Boundary terms](../boundary/README.md) that open the gates.

## What is checked

All four programs need Python 3.10 or later and use only its standard library.

| Program | What it does |
|---|---|
| [quadrature.py](quadrature.py) | Checks the inequality in one variable of Lemma 4 at 814 nodes for three values of $z$, and the numerical inequalities of Section 5 |
| [verify.py](verify.py) | Computes the 70 rows, the endpoint and the final quotient |
| [independent/quadrature.py](independent/quadrature.py) | Repeats the first check on other grids and with other bounds for the exponential |
| [independent/check.py](independent/check.py) | Repeats the evaluation in another way |

Lemma 4 is affine in $z$ on two intervals, so it is enough to prove it for $z=0,1/4,1/2$. It needs quotients of at most $1.940$, $1.448$ and $0.972$ for all $t\ge0$. At the nodes the programs check the stronger bounds $1.939$, $1.447$ and $0.971$, and the difference covers the values in between.

| | `quadrature.py` | `independent/quadrature.py` |
|---|---:|---:|
| Nodes in $t$ | 814 | 843 |
| Rectangles in $\xi,\zeta$ | 1376 × 1056 | 1548 × 1188 |
| Unit of rounding | $2^{-80}$ | $2^{-92}$ |
| Bounds for the exponential | $(1-x/2^{36})^{2^{36}}$ and $(1+x/2^{36})^{-2^{36}}$ | Taylor polynomials of degrees 3 and 4 |
| Largest quotient at a node, $z=0$ | 1.936940416, $t=29/114688$ | 1.936785209, $t=15/59392$ |
| Largest quotient at a node, $z=1/4$ | 1.445083833, $t=15/448$ | 1.444959769, $t=31/928$ |
| Largest quotient at a node, $z=1/2$ | 0.969114440, $t=15/112$ | 0.969022313, $t=31/232$ |
| Quotient at $t=1024$, $z=0$ | 1.935617581 | 1.935403571 |
| Quotient at $t=1024$, $z=1/4$ | 1.435437220 | 1.435278571 |
| Quotient at $t=1024$, $z=1/2$ | 0.935256859 | 0.935153571 |
| Bound for $t\ge1024$, $z=0$ | 1.938375059 | 1.938375050 |
| Bound for $t\ge1024$, $z=1/4$ | 1.437396586 | 1.437396576 |
| Bound for $t\ge1024$, $z=1/2$ | 0.936418112 | 0.936418102 |

Here $x=t\xi$. The displayed formulas apply below the cutoffs of 80 and 96 respectively. All these numbers are rounded up. The bounds for $t\ge1024$ use odd powers up to 15 and 21 in the series for $\ln(9/4)$. For $z=1/4$ the second program takes the arithmetic mean of the sums for $z=0$ and $z=1/2$.

The two evaluations confirm the endpoint $e_0=10807179771286037/10936380000000000$ and the rounded values of $\sigma$ in the first 55 rows. They stop if one of these differs. The values of $\sigma$ in the last 15 rows are exact fractions, and both programs obtain the same ones.

| | `verify.py` | `independent/check.py` |
|---|---|---|
| New rows | Series of Proposition 1 up to $n=18$ | Exact integrals of polynomials, between the sums up to $n=25$ and $n=24$ |
| Other rows and powers | Functions of [logarithm/verify.py](../logarithm/verify.py) and [boundary/verify.py](../boundary/verify.py) | Functions of [logarithm/independent/check.py](../logarithm/independent/check.py) and [boundary/independent/check.py](../boundary/independent/check.py) |
| Final denominator | $H+W/\rho$ | $K$ of the evaluation lemma directly |
| Final lower bound, rounded down | $3972461239671347/10^{16}$ | $39724612396713561240/10^{20}$ |

The second lower bound is slightly larger because its enclosures are narrower. The note states the first. See the [notes on the second check](independent/README.md) for its method.

## Inputs

The two programs for the finite check have no input files. The evaluations read `row40.json` from [sharper-bounds/certificates/lower](../sharper-bounds/certificates/lower) and `row55.json` and `row25.json` from [logarithm](../logarithm), and check their digests. Keep the programs of the earlier notes in place, since the evaluations load functions from them.

## What the programs assume

The programs do not check the proofs in Sections 1 to 6 beyond the finite computations listed above. They also use the following results without checking them again.

- **The reductions of [Sharper bounds](../sharper-bounds/README.md)**, Sections 2 to 10, including Lemma 7.
- **The estimate (A) of the [updated bounds](../updates/README.md)**, proved in their Sections 1–4 from the tables of the [supplement](../supplement/README.md).
- **The identities and estimates of [A mark-dependent cutoff](../marks/README.md)**, Sections 1 to 5, except for its Proposition 2, Lemma 4 and finite check.
- **The 29 rows of [Boundary terms](../boundary/README.md)**, Sections 1 to 6. Run [trees.py](../boundary/trees.py) and its [second check](../boundary/independent/trees.py) for the finite part. Both need a C++17 compiler.
- **The 16 rows of [A truncated logarithm](../logarithm/README.md)**, Section 4, and Lemmas B and C of [Entry profiles](../profiles/README.md).
- **Inequality (32) of Sharper bounds** for the three tables. Run the [verifier](../sharper-bounds/certificates/lower/verify.py) for `row40.json`, and the [local check](../logarithm/local.py) for `row55.json` and `row25.json`. There are separate checkers for [the first](../sharper-bounds/certificates/independent/lower/README.md) and [the last two](../logarithm/independent/local.py).

The finite check of [A mark-dependent cutoff](../marks/README.md) and the table `row70.json` are no longer needed.

The lower bound also uses the construction and intermediate proof steps of Howe, Huffman, Kohlmeyer and Kruer in an unrefereed manuscript.

Alejandro Perez-Valseca chose the problem and directed the research. OpenAI Codex (GPT-6.3-Astra) developed the argument and the programs. Claude (Opus 5.6) wrote the note and this guide. No human expert has reviewed the work. The improvement has not been formalized in Lean. The exact value of $c$ remains open.

## Run the programs

Run the commands from the repository root. All four must exit successfully.

```sh
python3 -I -B excess/quadrature.py
python3 -I -B excess/verify.py
python3 -I -B excess/independent/quadrature.py
python3 -I -B excess/independent/check.py
```

## Rebuild the PDF

Use a separate Python environment for typesetting. The [build script](build.py) reads [article.md](article.md) and [style.typ](style.typ) and writes [excess.pdf](excess.pdf). Once the pinned packages are installed, it runs offline.

```sh
python3 -m pip install -r excess/requirements.txt
python3 -I -B excess/build.py
```
