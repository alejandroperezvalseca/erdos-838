# Entry profiles and the lower bound for Erdős problem 838

[Note (PDF)](profiles.pdf) · [Source](article.md) · [Program](verify.py) · [Second program](independent/check.py)

The convex subset constant satisfies **$c\ge 0.3951126253039397>0.39511$**. With the upper bound of the [updated bounds](../updates/README.md), which does not change, this gives $0.39511<c<0.44320$.

The note improves one estimate in the proof of Lemma 6 of [Sharper bounds](../sharper-bounds/article.md). That proof bounds a potential at the start of each section of the region of paths by its value at $u=1$. The actual profile $u(p)$ is nonincreasing in $p$, and the integral of $k=u/(1-pu)$ adds up to $\ln C$ over all sections. Charging part of the potential to that integral gives eleven new rows of the growth inequality with $a=0$. The pointwise inequality (32) and its certificates are unchanged.

## What is checked

Both programs read `row70.json`, `row40.json` and `row10.json` from [sharper-bounds/certificates/lower](../sharper-bounds/certificates/lower) and check their SHA-256 digests. All calculations use integers or fractions. They compute

- the eleven numerators in the table of Section 3,
- the endpoint $e_0=1473953157/1602400000$ in Section 4, with a check that it is below 1,
- a lower bound for the final quotient (11), with a check that it exceeds 0.39511.

The second program also stops if a numerator or the endpoint differs from the note.

The second program was written from the proof and the published data before its author read the first. The two differ as follows.

| | `verify.py` | `independent/check.py` |
|---|---|---|
| Spline coefficients | Values at three points | De Boor's algorithm |
| Order of the cells in $p$ | Increasing | Decreasing |
| Powers $R=v^m$ | Series for $\ln$ and $\exp$ | Integer powers with outward rounding |
| Final denominator | $H+W/\rho$ | $K$ directly |
| Lower bound for (11), rounded down | $3951126253039397/10^{16}$ | $39511262530393990926/10^{20}$ |

The second value is slightly larger because its enclosures of $R$ are narrower. The note states the first.

## What the programs assume

The programs do not check the proofs of Lemmas A, B and C, which are in the note. They also use the following results without checking them again.

- **Inequality (32) of Sharper bounds** for the three data files. Run its [verifier](../sharper-bounds/certificates/lower/verify.py) or the [independent checker](../sharper-bounds/certificates/independent/lower/README.md).
- **The row $(2494/10015,1730/2003,0)$**, proved in Sections 1–4 of the [updated bounds](../updates/README.md) from the tables of the [supplement](../supplement/README.md).
- **The row $(1/5,7/4,0)$**, proved in Section 10 of Sharper bounds with the [widening certificate](../sharper-bounds/certificates/widening/README.md).

The lower bound also uses the construction and intermediate proof steps of Howe, Huffman, Kohlmeyer and Kruer in an unrefereed manuscript.

Alejandro Perez-Valseca chose the problem and directed the research. OpenAI Codex (GPT-6.3-Astra) developed the argument and wrote both programs. Claude (Opus 5.6) wrote the note and this guide. No human expert has reviewed the work. The improvement has not been formalized in Lean. The exact value of $c$ remains open.

## Run the programs

Run both commands from the repository root. They need only the Python standard library and take a few seconds each.

```sh
python3 -I -B profiles/verify.py
python3 -I -B profiles/independent/check.py
```

Each program prints one line for every row of the table and a last line with the endpoint and the rounded lower bound. It must exit successfully.

## Rebuild the PDF

Use a separate Python environment for typesetting. The [build script](build.py) reads [article.md](article.md) and [style.typ](style.typ) and writes [profiles.pdf](profiles.pdf). Once the pinned packages are installed, it runs offline.

```sh
python3 -m pip install -r profiles/requirements.txt
python3 -I -B profiles/build.py
```
