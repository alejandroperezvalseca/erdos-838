# A truncated logarithm and the lower bound for Erdős problem 838

[Note (PDF)](logarithm.pdf) · [Source](article.md) · [Local check](local.py) · [Evaluation](verify.py) · [Second local check](independent/local.py) · [Second evaluation](independent/check.py)

The convex subset constant satisfies **$c\ge 0.3960023296403324>0.396$**. With the upper bound of the [updated bounds](../updates/README.md), which does not change, this gives $0.396<c<0.44320$.

The note adds two kinds of rows to the growth inequality (G+) of [Sharper bounds](../sharper-bounds/article.md).

- **33 rows proved by hand.** A truncated logarithm is used as a multiplier in the equations for the fields. Sections 1 to 3 prove the resulting inequality and give each constant in closed form.
- **Two more tables for the pointwise inequality (32)**, with $m=11/20$ and $m=1/4$. They give 12 rows through the [entry profiles](../profiles/README.md) of release 2.4.0. Ten more rows use the tables `row70.json` and `row40.json` of Sharper bounds in the same way.

The final evaluation uses these 55 rows and the two rows with widening from the earlier articles.

## What is checked

| Program | What it does | Needs |
|---|---|---|
| [local.py](local.py) | Checks (32) for `row55.json` and `row25.json` with the method and the program [pairs.cpp](../sharper-bounds/certificates/lower/pairs.cpp) of Sharper bounds | Python 3.10, C++17 compiler with `__int128` |
| [verify.py](verify.py) | Computes the 55 values of $\sigma$, the endpoint and the final quotient | Python 3.10 |
| [independent/local.py](independent/local.py) | Checks (32) for the two tables with the [separate checker](../sharper-bounds/certificates/independent/lower/README.md) of Sharper bounds, which is unchanged | Python 3.10, C++17 compiler |
| [independent/check.py](independent/check.py) | Repeats the calculations of `verify.py` | Python 3.10 |

Both local programs use exact arithmetic to build their tables. The first uses integers throughout. The second evaluates the coefficients in double precision with a proved error bound, and exactly if the bound does not decide the sign.

`independent/check.py` was written before its author read the original evaluation program, from the formulas, the data and the 55 numerators. It takes the spline coefficients and the enclosures of the powers from the [second program](../profiles/independent/check.py) of the previous note, so keep that file in place. It differs from `verify.py` as follows.

| | `verify.py` | `independent/check.py` |
|---|---|---|
| Constants $\sigma_j$ of Section 3 | Formula (10) | Formula (10) with the logarithms regrouped |
| Logarithms | Series in $(v-1)/(v+1)$ | 64 terms of the series for $-\ln(1-x)$ |
| Spline coefficients | Values at three points | De Boor's algorithm |
| Powers $R=v^m$ | Series for $\ln$ and $\exp$ | Integer powers with outward rounding |
| Final denominator | $H+W/\rho$ | $K$ directly |
| Final lower bound, rounded down | $3960023296403324/10^{16}$ | $39600232964033296553/10^{20}$ |

Both evaluations stop if a numerator or the endpoint $e_0=3684476801/4006000000$ differs from the note. The second lower bound is slightly larger because its enclosures are narrower. The note states the first.

## Data

[row55.json](row55.json) and [row25.json](row25.json) have the format described in Section 9.1 of Sharper bounds. The programs check these SHA-256 digests, and those of the earlier tables that they read.

```text
dc898c9f5322387853ea1c09c61114479c326b21a8712e7ac06653652670015c  row55.json
678ba369a23faa6b71acefbd879a8896aa43a5ee8c75398c8a6c8341a3898d3f  row25.json
```

## What the programs assume

The programs do not check the proofs in Sections 1 to 3. They also use the following results without checking them again.

- **The reductions of Sharper bounds**, Sections 2 to 10, including the step from (32) to a row of (G+) and Lemma 7.
- **Inequality (32) for `row70.json` and `row40.json`.** Run its [verifier](../sharper-bounds/certificates/lower/verify.py) or the [separate checker](../sharper-bounds/certificates/independent/lower/README.md).
- **Lemmas A, B and C of [Entry profiles](../profiles/README.md).**
- **The row $(2494/10015,1730/2003,0)$**, proved in Sections 1–4 of the [updated bounds](../updates/README.md) from the tables of the [supplement](../supplement/README.md).
- **The row $(1/5,7/4,0)$**, proved in Section 10 of Sharper bounds with the [widening certificate](../sharper-bounds/certificates/widening/README.md).

The lower bound also uses the construction and intermediate proof steps of Howe, Huffman, Kohlmeyer and Kruer in an unrefereed manuscript.

Alejandro Perez-Valseca chose the problem and directed the research. OpenAI Codex (GPT-6.3-Astra) developed the argument, the data and the programs. Claude (Opus 5.6) wrote the note and this guide. No human expert has reviewed the work. The improvement has not been formalized in Lean. The exact value of $c$ remains open.

## Run the programs

Run the commands from the repository root. The default compiler is `c++`. Set `CXX` to use another one.

```sh
python3 -I -B logarithm/local.py
python3 -I -B logarithm/verify.py
python3 -I -B logarithm/independent/local.py
python3 -I -B logarithm/independent/check.py
```

All four must exit successfully. The two evaluations take seconds. The two local checks take minutes. `local.py` reports these numbers of pairs.

| Table | Ordinary pairs | Crossing pairs, two tests each |
|---|---:|---:|
| `row55.json` | 329452500 | 115622250 |
| `row25.json` | 160027950 | 66894750 |

## Rebuild the PDF

Use a separate Python environment for typesetting. The [build script](build.py) reads [article.md](article.md) and [style.typ](style.typ) and writes [logarithm.pdf](logarithm.pdf). Once the pinned packages are installed, it runs offline.

```sh
python3 -m pip install -r logarithm/requirements.txt
python3 -I -B logarithm/build.py
```
