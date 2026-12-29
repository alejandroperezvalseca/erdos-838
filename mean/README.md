# The mean mark and the lower bound for Erdős problem 838

[Note (PDF)](mean.pdf) · [Source](article.md) · [Quadrature](quadrature.py) · [Evaluation](verify.py) · [Second quadrature](independent/quadrature.py) · [Second evaluation](independent/check.py)

The convex subset constant satisfies **$c\ge 0.3961136913617790>0.39611$**. With the upper bound of the [updated bounds](../updates/README.md), which does not change, this gives $0.39611<c<0.44320$.

The note keeps the truncated logarithm of the [previous note](../logarithm/README.md) and adds a bound for the mean of the two parameters $p,q$ under the density of the mass $\ln C$. A finite check with integers proves this bound. It gives 17 rows of the growth inequality (G+) that replace the 33 rows of Section 3 of the previous note. The final evaluation also uses the other 22 rows of that note and the two rows with widening from the earlier articles.

## What is checked

All four programs use only the Python standard library. They need Python 3.10 or later and assertions enabled.

| Program | What it does |
|---|---|
| [quadrature.py](quadrature.py) | Checks the numerical inequalities of Section 2 and inequality (8) on every interval of the grid in Section 3 |
| [verify.py](verify.py) | Computes the 17 new rows, the 22 earlier ones, the endpoint and the final quotient |
| [independent/quadrature.py](independent/quadrature.py) | Repeats the checks of `quadrature.py` with other grids and series |
| [independent/check.py](independent/check.py) | Repeats the calculations of `verify.py` |

The two quadratures compare as follows. The quotient must stay below $\mu=0.395$. In both it is largest on the first interval in $t$.

| | `quadrature.py` | `independent/quadrature.py` |
|---|---|---|
| Intervals in $t$ and $\xi$ | 468 and 199 | 560 and 245 |
| Ratio of consecutive grid points in $t$ and $\xi$ | 1.03 and 1.1 | $1+1/40$ and $1+1/12$ |
| Units | $10^{-24}$ | $10^{-30}$ |
| Logarithm of $y\in[1,2]$ | Series in $(y-1)/(y+1)$ | 80 terms of the series in $1-1/y$ |
| Exponential | $(1\mp w/2^{28})^{\pm2^{28}}$ | Taylor polynomial for $e^{w/128}$, reciprocal, seven squarings |
| Largest quotient, rounded up | 0.392640697 | 0.392373761 |

The grid points after the first are rounded, so the ratios in the table are approximate.

The two evaluations confirm the 17 numerators in Section 4 and the endpoint $e_0=460544943/500750000$, and stop if one of them differs.

| | `verify.py` | `independent/check.py` |
|---|---|---|
| Series in (9) | Sum up to $i=18$ | Sums up to $i=24$ and $i=25$ |
| Entry profiles and powers | Functions of [logarithm/verify.py](../logarithm/verify.py) | Functions of [logarithm/independent/check.py](../logarithm/independent/check.py) |
| Final denominator | $H+W/\rho$ | $K$ directly |
| Final lower bound, rounded down | $3961136913617790/10^{16}$ | $39611369136177943618/10^{20}$ |

The second lower bound is slightly larger because its enclosures are narrower. The note states the first.

## Inputs

There are no new data files. The evaluations read `row70.json` and `row40.json` from [sharper-bounds/certificates/lower](../sharper-bounds/certificates/lower) and `row55.json` and `row25.json` from [logarithm](../logarithm), and check their SHA-256 digests. Keep the programs of the two previous notes in place, since these programs load functions from them.

## What the programs assume

The programs do not check the proofs in Sections 1, 2 and 4 or the convexity used in Section 3. They also use the following results without checking them again.

- **The reductions of [Sharper bounds](../sharper-bounds/README.md)**, Sections 2 to 10, including Lemma 7.
- **Proposition 1 of [A truncated logarithm](../logarithm/README.md)** and Lemmas A, B and C of [Entry profiles](../profiles/README.md).
- **Inequality (32) of Sharper bounds** for the four tables. Run the [verifier](../sharper-bounds/certificates/lower/verify.py) for `row70.json` and `row40.json`, and the [local check](../logarithm/local.py) for `row55.json` and `row25.json`. There are separate checkers for [the first two](../sharper-bounds/certificates/independent/lower/README.md) and [the last two](../logarithm/independent/local.py).
- **The row $(2494/10015,1730/2003,0)$**, proved in Sections 1–4 of the [updated bounds](../updates/README.md) from the tables of the [supplement](../supplement/README.md).
- **The row $(1/5,7/4,0)$**, proved in Section 10 of Sharper bounds with the [widening certificate](../sharper-bounds/certificates/widening/README.md).

The lower bound also uses the construction and intermediate proof steps of Howe, Huffman, Kohlmeyer and Kruer in an unrefereed manuscript.

Alejandro Perez-Valseca chose the problem and directed the research. OpenAI Codex (GPT-6.3-Astra) developed the argument and the programs. Claude (Opus 5.6) wrote the note and this guide. No human expert has reviewed the work. The improvement has not been formalized in Lean. The exact value of $c$ remains open.

## Run the programs

Run the commands from the repository root. All four must exit successfully.

```sh
python3 -I -B mean/quadrature.py
python3 -I -B mean/verify.py
python3 -I -B mean/independent/quadrature.py
python3 -I -B mean/independent/check.py
```

## Rebuild the PDF

Use a separate Python environment for typesetting. The [build script](build.py) reads [article.md](article.md) and [style.typ](style.typ) and writes [mean.pdf](mean.pdf). Once the pinned packages are installed, it runs offline.

```sh
python3 -m pip install -r mean/requirements.txt
python3 -I -B mean/build.py
```
