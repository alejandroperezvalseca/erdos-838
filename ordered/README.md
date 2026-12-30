# Ordered profiles and the lower bound for Erdős problem 838

[Note (PDF)](ordered.pdf) · [Source](article.md) · [Evaluation](verify.py) · [Second evaluation](independent/check.py)

The convex subset constant satisfies **$c\ge 0.4011813339411000>0.40118$**. With the upper bound of the [updated bounds](../updates/README.md), which does not change, this gives $0.40118<c<0.44320$.

This note continues [Entrance densities](../entrance/README.md), called [ED] below. It uses 99 rows and 100 partition points. The 79 rows of [ED] that open the gates stay the same. The rows that keep the gates are 20 new ones, and three changes improve them.

- **Order.** The fields of the future at a point of a corridor satisfy a monotonicity condition in the mark. A finite recursion bounds the integral over all fields that satisfy it. In [ED] each mark was treated separately.
- **Curve.** On the curve $\eta=0$ the bound now uses the weight of each of the two values and an additional term.
- **Weights.** In five rows the weights of [Three-piece weights](../thirds/README.md), called [TP] below, are replaced by weights with two independent profiles. The new weights are compared with the old ones, so the finite check of [TP] is not repeated for them.

## What is computed

| Program | What it does |
|---|---|
| [recompute.sh](recompute.sh) | Repeats the two finite calculations of Section 7 of the note and compares the results with [gains.txt](gains.txt) and [changes.txt](changes.txt) |
| [verify.py](verify.py) | Reads the savings from these two files, computes the 99 rows and evaluates the bound |
| [independent/check.py](independent/check.py) | Checks the savings against a second table and evaluates the bound independently |

| Result | Value |
|---|---:|
| Rows | 99 |
| Endpoint $e_0$ | between $0.98824$ and $0.98825$ |
| Lower bound, rounded down | $4011813339411000/10^{16}$ |

The Python programs need Python 3.10 or later and use only its standard library. `recompute.sh` also needs Bash, `g++` with C++17 and `__int128` support, `cmp` and `sha256sum`. The programs must run with assertions enabled.

## Data

**[coef.json](coef.json)** has the new weights. Its SHA-256 digest is

`fff896873c6eb18349f1f67602aebfdb72bb1110857f1112e24f3a17066a9f12`

There is one list for each of the values 33, 45, 54, 60 and 66 of $100\beta$, with one entry for each of the 55 intervals of the mark in increasing order. An entry has the seven integers $\gamma,y_0,y_1,y_2,x_0,x_1,x_2$ in units of $10^{-9}$. Here $x_i$ and $y_i$ are the values of $G$ and $H$ at $i\lambda/3$. The entry `null` keeps the weights of [TP].

**[gains.txt](gains.txt)** has the savings for the 22 rows with the weights of [TP], and **[changes.txt](changes.txt)** those for the five rows with new weights. Their SHA-256 digests are, in this order,

`0466574678cdb75b28e046c05cd98aaa8d0e2f336ba089f6b0f16047d3df4918`

`d152c067063ebbdaab116458199f2df85798ce3a6ca543bc7253d9e6c06a8d94`

| Word before the number | Meaning |
|---|---|
| `price` | Only in `changes.txt`. $10^{14}\sigma$ for the new weights, rounded up |
| `tail` | $10^8g_\infty$, the saving for all $t\ge4096$ |
| `beta` | $100\beta$ |
| `gain` | $10^8g_0$, the least of the 1362 savings |
| `node` | Index of the case with the least saving. 0 is $t=0$, 1 to 1360 are the nodes with $2^{-22}\le t<4096$ in increasing order, and 1361 is $t\ge4096$ |
| `k` | 1 if the computed lower bound for $\mathcal G_k$ is at least the one for $\mathcal G_\ell$, and 0 otherwise. The programs compare with zero when $t>3$ |

**[data.json](data.json)** has the partition points and the choice of rows. Its SHA-256 digest is

`ba6b3f1d2e85b051abb527a0ef8f8bd22eb0959b10dad382fef798f36e06f3e6`

| Field | Entries | Meaning |
|---|---:|---|
| `KNOTS` | 100 | Values of $\rho$ at the partition points, in units of $10^{-6}$ |
| `INDEX` | 20 | The rows that keep the gates. 0 to 21 are the rows of `gains.txt` and 22 to 26 those of `changes.txt`, in the order of the files |

The parameters of the other 79 rows come from [entrance/data.json](../entrance/data.json). The constants of the weights that do not change and the table of quotients come from [TP]. Keep the earlier directories in place, including [thirds](../thirds), [reversal](../reversal) and [entrance](../entrance).

## What the programs assume

The programs do not check the proofs in Sections 1 to 6 and 8 of the note. They use the following results without checking them again.

- **The analytic part and the finite check of [Three-piece weights](../thirds/README.md).** Run [thirds/quadrature.py](../thirds/quadrature.py) to compute its table again. The program stops if a value differs.
- **Sections 1 to 8 and 10 of [Entrance densities](../entrance/README.md).** Its savings and its 22 rows that keep the gates are not used.
- **The analytic part of [Paired marks](../paired/README.md)**, Sections 1 to 6, and the integration formulas of its Section 7. Its finite check is not needed.
- **Sections 1 and 2 of [Quadrature margins](../margins/README.md).**
- **Sections 3 to 6 of [Reversed corridors](../reversal/README.md).** Its rows are not used.
- **The reductions of [Sharper bounds](../sharper-bounds/README.md)**, Sections 2 to 10, including Lemma 7.
- **The estimate (A) of the [updated bounds](../updates/README.md)**, proved in their Sections 1–4 from the tables of the [supplement](../supplement/README.md).
- **Sections 1 to 6 of [Boundary terms](../boundary/README.md).** Run [trees.py](../boundary/trees.py) and its [second check](../boundary/independent/trees.py) for the finite part. Both need a C++17 compiler.

The lower bound also uses the construction and intermediate proof steps of Howe, Huffman, Kohlmeyer and Kruer in an unrefereed manuscript.

Alejandro Perez-Valseca chose the problem and directed the research. OpenAI Codex (GPT-6.3-Astra) developed the argument and the programs. Claude (Opus 5.6) wrote the note and this guide. No human expert has reviewed the work. The improvement has not been formalized in Lean. The exact value of $c$ remains open.

## Run the programs

Run the commands from the repository root. To evaluate the bound from the files of savings, run both programs. They must exit successfully.

```sh
python3 -I -B ordered/verify.py
python3 -I -B ordered/independent/check.py
```

To compute the savings again, run this command. It must exit successfully too.

```sh
bash ordered/recompute.sh
```

The [independent guide](independent/README.md) gives the commands to regenerate the second table with [samples.py](independent/samples.py) and [gain.cpp](independent/gain.cpp). The two implementations share the formulas, input data and partitions (48 steps in $\varepsilon$, 3072 subdivisions and 96 states). The second uses point samples and different rounding rules to check the arithmetic of every saving used by the first. Both rely on the same analytic proof.

## Rebuild the PDF

Use a separate Python environment for typesetting. The [build script](build.py) reads [article.md](article.md) and [style.typ](style.typ) and writes [ordered.pdf](ordered.pdf). Once the pinned packages are installed, it runs offline.

```sh
python3 -m pip install -r ordered/requirements.txt
python3 -I -B ordered/build.py
```
