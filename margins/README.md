# Quadrature margins and the lower bound for Erdős problem 838

[Note (PDF)](margins.pdf) · [Source](article.md) · [Evaluation](verify.py) · [Second evaluation](independent/check.py)

The convex subset constant satisfies **$c\ge 0.4008016101093405>0.4008$**. With the upper bound of the [updated bounds](../updates/README.md), which does not change, this gives $0.4008<c<0.44320$. A simpler variant gives $c\ge0.4008003873218346$.

This note continues [Three-piece weights](../thirds/README.md), called [TP] below, and uses the notation of [Paired marks](../paired/README.md). The finite check of [TP] proves an inequality $N(t)\le E(t)$ for each of 22 rows, with some room. The note turns this room into a factor $1-\delta$ that holds for all $t$, and then into smaller parameters $m$ and $\sigma$ for the 22 rows. The weights used in the quadrature, the integrals, the other 27 rows and the partition points do not change.

## What is checked

Both programs need Python 3.10 or later and use only its standard library. They use exact fractions, and enclosures for the powers.

| Program | What it does |
|---|---|
| [verify.py](verify.py) | Computes the 22 improved rows for both variants and evaluates the two bounds with the functions of [thirds/verify.py](../thirds/verify.py) |
| [independent/check.py](independent/check.py) | Reads the table of the published note, computes the improved rows again and integrates the denominator $K$ of the evaluation lemma directly |

The variants differ in the number $\beta_*$ of Section 1 of the note.

| | Main bound | Simpler variant |
|---|---:|---:|
| Choice of $\beta_*$ | Formula (3), from the constants of the 55 intervals | $\max\{0,\beta-1/4\}$ |
| Lower bound, rounded down | $4008016101093405/10^{16}$ | $4008003873218346/10^{16}$ |

In both cases the endpoint is $e_0=720507482334986011/729092000000000000$. The note lists $\beta_*$, $\delta$ and the improved parameters for the main bound.

The second program evaluates powers $v^m$ for $1<v\le 2$ and $0<m\le 1$. It bounds $\log v$ by taking the terms through degree 79 of $2\operatorname{atanh}((v-1)/(v+1))$ and bounding the rest by a geometric series. It rounds the two bounds for $m\log v$ outwards to multiples of $10^{-32}$. For the exponential it uses the Taylor polynomial through degree 30. Twice the first omitted term bounds the tail since the argument is at most 1. It rounds outwards again and uses the lower bounds for the numerator and the upper bounds for the denominator, with a lower bound for $\log 2$ in the denominator of the cost term.

## Inputs

There are no new data files. The programs use these files of [TP].

- `verify.py` uses [thirds/quadrature.py](../thirds/quadrature.py), [thirds/verify.py](../thirds/verify.py), [thirds/rows.json](../thirds/rows.json) and [thirds/data.json](../thirds/data.json). The costs and the quotients come from the list of expected results in `thirds/quadrature.py`.
- `independent/check.py` takes the costs and the quotients from the table in [thirds/article.md](../thirds/article.md). It uses [thirds/independent/quadrature.py](../thirds/independent/quadrature.py) for the constants of the intervals.

Keep the folders [thirds](../thirds), [boundary](../boundary), [logarithm](../logarithm) and [profiles](../profiles) in place.

## What the programs assume

The programs do not check the proofs in Sections 1 and 2 of the note, and they do not repeat the integrals. They use the following results without checking them again.

- **The analytic part and the finite check of [Three-piece weights](../thirds/README.md).** Run [thirds/quadrature.py](../thirds/quadrature.py) to compute the table again. The program stops if a value differs.
- **The analytic part of [Paired marks](../paired/README.md)**, Sections 1 to 6, and the integration formulas of its Section 7. Its finite check is not needed.
- **The reductions of [Sharper bounds](../sharper-bounds/README.md)**, Sections 2 to 10, including Lemma 7.
- **The estimate (A) of the [updated bounds](../updates/README.md)**, proved in their Sections 1–4 from the tables of the [supplement](../supplement/README.md).
- **27 of the 29 rows of [Boundary terms](../boundary/README.md)**, Sections 1 to 6. The first two are not used. Run [trees.py](../boundary/trees.py) and its [second check](../boundary/independent/trees.py) for the finite part. Both need a C++17 compiler.

The four tables of profiles and the finite checks of [The mean mark](../mean/README.md), [A mark-dependent cutoff](../marks/README.md), [The excess term](../excess/README.md) and [Quadratic weights](../quadratics/README.md) are not needed.

Both lower bounds also use the construction and intermediate proof steps of Howe, Huffman, Kohlmeyer and Kruer in an unrefereed manuscript.

Alejandro Perez-Valseca chose the problem and directed the research. OpenAI Codex (GPT-6.3-Astra) developed the argument and the programs. Claude (Opus 5.6) wrote the note and this guide. No human expert has reviewed the work. The improvement has not been formalized in Lean. The exact value of $c$ remains open.

## Run the programs

Run the commands from the repository root. Both must exit successfully.

```sh
python3 -I -B margins/verify.py
python3 -I -B margins/independent/check.py
```

## Rebuild the PDF

Use a separate Python environment for typesetting. The [build script](build.py) reads [article.md](article.md) and [style.typ](style.typ) and writes [margins.pdf](margins.pdf). Once the pinned packages are installed, it runs offline.

```sh
python3 -m pip install -r margins/requirements.txt
python3 -I -B margins/build.py
```
