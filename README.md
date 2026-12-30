# Bounds for the Erdős–Hammer coefficient of convex subsets

[Español](README.es.md) · [Ordered profiles (PDF)](ordered/ordered.pdf) · [Entrance densities (PDF)](entrance/entrance.pdf) · [Reversing the gates (PDF)](reversal/reversal.pdf) · [Quadrature margins (PDF)](margins/margins.pdf) · [Three linear pieces (PDF)](thirds/thirds.pdf) · [Paired marks (PDF)](paired/paired.pdf) · [Four quadratics (PDF)](quadratics/quadratics.pdf) · [Beyond the cutoff (PDF)](excess/excess.pdf) · [Mark-dependent cutoff (PDF)](marks/marks.pdf) · [Boundary terms (PDF)](boundary/boundary.pdf) · [Mean mark (PDF)](mean/mean.pdf) · [Truncated logarithm (PDF)](logarithm/logarithm.pdf) · [Entry profiles (PDF)](profiles/profiles.pdf) · [Updated bounds (PDF)](updates/updates.pdf) · [Supplement (PDF)](supplement/supplement.pdf) · [Sharper bounds (PDF)](sharper-bounds/sharper-bounds.pdf) · [First article (PDF)](paper/erdos-hammer-838.pdf)

```math
0.40118 \;<\; c \;<\; 0.44320
```

Take $n$ points in the plane with no three on a line. A subset is *convex* if none of its points lies in the convex hull of the others. The empty set, single points and pairs count as convex, and unchosen points may lie anywhere. Let $f(n)$ be the least number of convex subsets that a set of $n$ points can have. The constant $c$ is the limit

```math
c=\lim_{n\to\infty}\frac{\log_2 f(n)}{(\log_2 n)^2},
```

so that $f(n)=2^{(c+o(1))(\log_2 n)^2}$. Estimating $f(n)$ is [Erdős problem 838](https://www.erdosproblems.com/838), asked by Erdős and Hammer. The exact value of $c$ remains open.

The repository contains two articles, a supplement and fourteen notes.

* The [note on ordered profiles](ordered/README.md) raises the lower bound from $0.4010393296125924$ to $0.4011813339411000$. It uses the order of the marks to restrict which choices can occur together. Five new profiles allow different slopes in the three parts of each interval.
* The [note on entrance densities](entrance/README.md) raises the lower bound from $0.4008722360605174$ to $0.4010393296125924$. It uses the density at the entrance to a section in 79 rows. In the other 22 rows it holds one mark fixed while the other varies.
* The [note on reversing the gates](reversal/README.md) raises the lower bound from $0.4008016101093405$ to $0.4008722360605174$. It refines the estimates in 22 rows and uses reversal to choose separate slopes for steps and corners. The final calculation uses 101 rows.
* The [note on quadrature margins](margins/README.md) raises the lower bound from $0.4007740732429933$ to $0.4008016101093405$. It uses the slack in 22 previously checked inequalities to improve their coefficients. The printed table alone suffices for the simpler bound $0.4008003873218346$.
* The [note on three linear pieces](thirds/README.md) raises the lower bound from $0.4001976159357835$ to $0.4007740732429933$. A convex profile with three linear pieces reduces the costs in each of the 22 paired-mark inequalities. The other 27 inequalities are unchanged.
* The [note on paired marks](paired/README.md) raises the lower bound from $0.3986897018363723$ to $0.4001976159357835$, which exceeds $2/5$. Pairing each mark $p$ with $p/(2-p)$ gives 22 new inequalities. These replace the first 15 inequalities of the previous note. The other 27 stay the same.
* The [note on four quadratics](quadratics/README.md) raises the lower bound from $0.3972461239671347$ to $0.3986897018363723$. Minimizing four quadratic functions gives 13 inequalities that replace the first 41 inequalities of the previous note. The other 29 stay the same. The proof no longer needs the entry profile tables or the integral estimate for the mean mark.
* The [note on the remainder beyond the cutoff](excess/README.md) raises the lower bound from $0.3970532136311814$ to $0.3972461239671347$. Keeping a positive term beyond the cutoff gives 25 new inequalities. Together with 45 earlier inequalities, they give the new bound.
* The [mark-dependent cutoff](marks/README.md) raises the lower bound from $0.3968372224337999$ to $0.3970532136311814$. The point at which the logarithm is cut off now varies with the mark. An estimate for a weighted mean gives the first 21 of the 68 inequalities used in the proof.
* The [boundary terms note](boundary/README.md) raises the lower bound from $0.3961136913617790$ to $0.3968372224337999$. Keeping quadratic terms at the gates of a corridor and using an additive test gives 29 inequalities in place of two. The note also tightens the estimate for the mean mark.
* The [mean mark note](mean/README.md) raises the lower bound from $0.3960023296403324$ to $0.3961136913617790$. A bound on the mean of two parameters gives 17 inequalities that replace the 33 in the previous note.
* The [truncated logarithm note](logarithm/README.md) raises the lower bound from $0.39511$ to $0.3960023296403324$. It proves a family of inequalities by hand and combines 33 of them with 22 from entry profiles and two from widening.
* The [entry profiles note](profiles/README.md) raises the lower bound from $0.39504$ to $0.39511$. It uses the order of the values at the start of each section to obtain eleven new inequalities.
* The [update](updates/README.md) strengthens both bounds. It uses the margins in the supplement to improve the lower bound and replaces the schedule in Part II of the second article to improve the upper bound.
* The [supplement](supplement/README.md) raises the lower bound from $0.393634$ to $0.395009$. It uses Part I of the second article.
* [Sharper bounds for the convex subset constant in Erdős problem 838](sharper-bounds/README.md) proves $0.393634<c\le 0.44326$.
* [Bounds for the Erdős–Hammer coefficient of convex subsets](paper/erdos-hammer-838.pdf), the first article, proves $25/64<c\le 0.4438584028$. It does not depend on the second one. Its version 1.0.0 is kept at the tag [v1.0.0](https://github.com/alejandroperezvalseca/erdos-838/tree/v1.0.0).

## Status

| Statement | Status | Where |
|---|---|---|
| $c>0.40118$ | Written proof with two checks of the savings and two evaluations. Relies on an unrefereed manuscript. Outside Lean | [Ordered profiles](ordered/README.md) |
| $c>0.401$ | Written proof with two checks of the savings and two evaluations. Relies on an unrefereed manuscript. Outside Lean | [Entrance densities](entrance/README.md) |
| $c>0.40087$ | Written proof with two evaluations using the previous quadrature. Relies on an unrefereed manuscript. Outside Lean | [Reversing the gates](reversal/README.md) |
| $c>0.4008$ | Written proof with two evaluations using the previous quadrature. Relies on an unrefereed manuscript. Outside Lean | [Quadrature margins](margins/README.md) |
| $c>0.40077$ | Written proof with separate checks of the integral estimate and the final bound. Relies on an unrefereed manuscript. Outside Lean | [Three linear pieces](thirds/README.md) |
| $c>0.40019$ | Written proof with separate checks of the integral estimate and the final bound. Relies on an unrefereed manuscript. Outside Lean | [Paired marks](paired/README.md) |
| $c>0.39868$ | Written proof with separate checks of the integral estimate and the final bound. Relies on an unrefereed manuscript. Outside Lean | [Four quadratics](quadratics/README.md) |
| $c>0.39724$ | Written proof with separate checks of the integral estimate and the final bound. Relies on an unrefereed manuscript. Outside Lean | [Beyond the cutoff](excess/README.md) |
| $c>0.39705$ | Written proof with separate checks of the integral estimate and the final bound. Relies on an unrefereed manuscript. Outside Lean | [Mark-dependent cutoff](marks/README.md) |
| $c>0.39683$ | Written proof with separate checks of the quadratic test and the final bound. Relies on an unrefereed manuscript. Outside Lean | [Boundary terms](boundary/README.md) |
| $c>0.39611$ | Written proof with separate checks of the integral inequality and the final bound. Relies on an unrefereed manuscript. Outside Lean | [Mean mark](mean/README.md) |
| $c>0.396$ | Written proof with separate checks of the new tables and the final bound. Relies on an unrefereed manuscript. Outside Lean | [Truncated logarithm](logarithm/README.md) |
| $c>0.39511$ | Written proof with two independent exact calculations. Relies on an unrefereed manuscript. Outside Lean | [Entry profiles](profiles/README.md) |
| $c<0.44320$ | Written proof with a new exact certificate checked by both upper-bound programs. Outside Lean | [Update](updates/README.md#section-6), Section 6 |
| $c>0.39504$ | Written proof using the supplement's audited tables and two implementations of the new calculations. Relies on an unrefereed manuscript. Outside Lean | [Update](updates/README.md), Sections 1–5 |
| $c\le 0.44326$ | Written proof with an exact certificate, not in Lean | [sharper-bounds/](sharper-bounds/README.md), Part II |
| $c>0.395009$ | Written proof with interval arithmetic and two independent implementations of the grid check. Relies on an unrefereed manuscript. Not in Lean | [Supplement](supplement/README.md) |
| $c>0.393634$ | Written proof with an exact certificate, not in Lean. Relies on an unrefereed manuscript | [sharper-bounds/](sharper-bounds/README.md), Part I |
| $3/8\le c\le 2349/5000$ | Proved in Lean 4, using the convergence theorem formalized by Qin Zhao. Not a new bound, see [Earlier work](#earlier-work) | [formal-inferior/](formal-inferior/README.md), [formal/](formal/README.md) |
| Two asymptotic equivalents of $\ln f(n)$ with explicit errors | Proved in Lean 4 | [formal-inferior/](formal-inferior/README.md#two-equivalents-that-do-not-use-the-convergence-proof) and Section 9 of the first article |
| $c\le 0.4438584028$ | Written proof with an exact certificate, not in Lean | Section 7 of the first article, [certificates/](certificates/README.md) |
| $c>25/64$ | Written proof with an exact certificate, not in Lean. Relies on an unrefereed manuscript | Section 8 of the first article, [certificates/](certificates/README.md) |
| The exact value of $c$ | Open | |

Alejandro Perez-Valseca chose the problem and directed the research. OpenAI Codex (GPT-6.3-Astra) developed the arguments, the text, the programs and the Lean proofs. Claude (Opus 5.6) carried out checks and internal review. Codex wrote Section 10 of the second article. Claude suggested setting $Z=0$ in the working notation. Claude and Codex reviewed and edited version 2.1.0. Codex developed the supplement and the update and carried out their internal reviews. For the entry profiles note, Codex developed the argument and wrote the two programs. Claude wrote the note. For the notes on the truncated logarithm, the mean mark, boundary terms, the mark-dependent cutoff, the remainder beyond it, the four quadratics, paired marks, three linear pieces, quadrature margins, reversing the gates, entrance densities and ordered profiles, Codex developed the arguments, data and programs. Claude drafted the texts. **No human expert has reviewed this work.** The seventeen written lower bounds rely on a construction in an unrefereed manuscript of Howe, Huffman, Kohlmeyer and Kruer. The parts of that construction used in the first article are proved in Lean. The arguments of its Section 8, which give $25/64$, are not. The second article, supplement and all fourteen notes have no Lean formalization.

## Earlier work

* [Erdős (1978)](https://users.renyi.hu/~p_erdos/1978-44.pdf), pp. 52–53, asked with J. Hammer for an estimate of $f(n)$, proved $n^{c_1\log n}<f(n)<n^{c_2\log n}$, and expected the limit to exist.
* [Savova](https://github.com/NikolSavova/erdos-838-convex-subsets/tree/52159227983814f01cddb6478234eba2b8d3af15) (September 2026) proved $c\le 1/2$. [Davis and OpenAI Codex](https://github.com/1337isnot1337/solved-conjectures/blob/2ced98d1201999cb23bfea6cda4767d712fa2ce2/research/erdos-hammer-838/LOWER.md) (11 December 2026) proved $c\ge 1056250/4215849$.
* [Howe, Huffman, Kohlmeyer and Kruer](https://github.com/Ghuffy1/erdos-838/blob/8021edaff518f9d24e28f163fb4a5e6ed8c9c44e/paper/Erdos838.tex) (12 December 2026) proved that the limit exists. [Qin Zhao](https://github.com/Drag0ndddd1118/jsp-000694-formalization/tree/870ccebc0fa106ed2d49ead86ed6f9e4213ce63d) formalized this in Lean 4.
* [Ibáñez Sánchez](https://doi.org/10.5281/zenodo.25490913) (21 December 2026) gave $c<0.466$, which already rules out $1/2$, and $c\ge 3267/13000$.
* [wispiANt](https://github.com/wispiANt/lean-proofs/tree/9c0e9dba02f94332c9c7c210884c025a8cc24675/erdos-hammer-838) (22 December 2026) proved in Lean 4 that $3/8\le c\le 0.45373338733412$ and that $c$ can be computed to any prescribed precision. We have not rebuilt that proof.

The first article proves $25/64<c\le 0.4438584028$ and the second one $0.393634<c\le 0.44326$. Several of the methods already appear in the last two works. Section 1.2 of the first article and Section 1.1 of the second say which.

## How to check it

The certificates of the first article need Python 3.10 or later and nothing else. Each bound has two checkers with different arithmetic. All the inequalities are checked with integers and fractions.

```sh
git clone https://github.com/alejandroperezvalseca/erdos-838
cd erdos-838
sha256sum --check --quiet SHA256SUMS
python3 certificates/verify_theorem1.py
python3 certificates/verify_upper.py
python3 certificates/confirm_upper.py
python3 certificates/verify_lower.py
python3 certificates/confirm_lower.py
```

The first program takes under a second and the other four from under a minute to several minutes each, depending on the machine. They stop with an error if any inequality fails. See [certificates/](certificates/README.md) for what each one checks and the output to expect.

There is also a [third check](certificates/README.md#third-check) of the same inequalities. Another AI agent wrote it from the text of the article and the data files, without reading the four programs above. It needs a C++ compiler, MPFR and GMP.

The second article has its own certificates. The first three programs are for the bound $0.393634$ and the last one for $0.44326$. The first two also need a C++17 compiler.

```sh
python3 sharper-bounds/certificates/lower/verify.py
python3 -I -B sharper-bounds/certificates/widening/verify.py
python3 -I -B sharper-bounds/certificates/widening/evaluate.py
python3 sharper-bounds/certificates/upper/verify.py
```

The [second article](sharper-bounds/README.md#how-to-check-it) also provides separate checkers for Lemma 6, Section 10 and the upper bound.

The [supplement](supplement/README.md#reproduce-the-calculations) includes its own checks of the reductions, two implementations of the grid calculation and the final evaluation. Its instructions use Python 3.14 and C++20 compilers.

For the [update](updates/README.md), retain both audited runs from the supplement. Its guide explains how to recover the margins, reproduce the tail checks and run the independent calculation. To check the replacement schedule, run both commands from the repository root.

```sh
python3 -I -B updates/verify.py
python3 -I -B updates/verify.py --independent
```

The [entry profiles note](profiles/README.md) uses three data files from the second article. To check the eleven new inequalities and the final evaluation, run both programs from the repository root. The guide lists the earlier checks they rely on.

```sh
python3 -I -B profiles/verify.py
python3 -I -B profiles/independent/check.py
```

The [truncated logarithm note](logarithm/README.md) adds two data tables. Check both tables and the final bound with the four commands below. The local checks require a C++17 compiler with `__int128`. The guide lists the earlier results used.

```sh
python3 -I -B logarithm/local.py
python3 -I -B logarithm/verify.py
python3 -I -B logarithm/independent/local.py
python3 -I -B logarithm/independent/check.py
```

The [mean mark note](mean/README.md) uses the same tables. The four programs below check the new integral inequality and evaluate the bound with two different methods. They use only the Python standard library.

```sh
python3 -I -B mean/quadrature.py
python3 -I -B mean/verify.py
python3 -I -B mean/independent/quadrature.py
python3 -I -B mean/independent/check.py
```

The [boundary terms note](boundary/README.md) uses new subdivision trees and an additive test. The four programs below check the new pair and evaluate all 65 rows in two ways. They need the Python standard library and a C++17 compiler with `__int128` and IEEE 754 binary64 arithmetic.

```sh
python3 -I -B boundary/trees.py
python3 -I -B boundary/verify.py
python3 -I -B boundary/independent/trees.py
python3 -I -B boundary/independent/check.py
```

The [note on the mark-dependent cutoff](marks/README.md) uses two different grids to check the weighted mean and two evaluations of the final bound. These four programs need only Python 3.10 or later and its standard library.

```sh
python3 -I -B marks/quadrature.py
python3 -I -B marks/verify.py
python3 -I -B marks/independent/quadrature.py
python3 -I -B marks/independent/check.py
```

The [note on the remainder beyond the cutoff](excess/README.md) checks an integral inequality for three parameter values on two different grids and evaluates the 70 rows twice. These programs need only Python 3.10 or later and its standard library.

```sh
python3 -I -B excess/quadrature.py
python3 -I -B excess/verify.py
python3 -I -B excess/independent/quadrature.py
python3 -I -B excess/independent/check.py
```

The [note on four quadratics](quadratics/README.md) verifies the 13 new inequalities on two grids and evaluates all 42 rows by two methods. These programs need only Python 3.10 or later and its standard library.

```sh
python3 -I -B quadratics/quadrature.py
python3 -I -B quadratics/verify.py
python3 -I -B quadratics/independent/quadrature.py
python3 -I -B quadratics/independent/check.py
```

The [note on paired marks](paired/README.md) checks the 22 new inequalities on two grids and evaluates all 49 rows by two methods. These programs need only Python 3.10 or later and its standard library.

```sh
python3 -I -B paired/quadrature.py
python3 -I -B paired/verify.py
python3 -I -B paired/independent/quadrature.py
python3 -I -B paired/independent/check.py
```

The [note on three linear pieces](thirds/README.md) uses the same four checks with a different profile and partition. Run them with Python 3.10 or later.

```sh
python3 -I -B thirds/quadrature.py
python3 -I -B thirds/verify.py
python3 -I -B thirds/independent/quadrature.py
python3 -I -B thirds/independent/check.py
```

The [note on quadrature margins](margins/README.md) uses the results of the preceding finite check. The following two programs evaluate both variants with Python 3.10 or later.

```sh
python3 -I -B margins/verify.py
python3 -I -B margins/independent/check.py
```

The [note on reversing the gates](reversal/README.md) uses the same quadrature. Both programs below need only Python 3.10 or later.

```sh
python3 -I -B reversal/verify.py
python3 -I -B reversal/independent/check.py
```

The [note on entrance densities](entrance/README.md) gives instructions for computing the savings with C++17 and Python. To check the bound from the saved tables, use Python 3.10 or later.

```sh
python3 -I -B entrance/verify.py
python3 -I -B entrance/independent/check.py
```

The [note on ordered profiles](ordered/README.md) explains how to recompute the gains with C++17 and Python. To check the bound from the saved tables, use Python 3.10 or later.

```sh
python3 -I -B ordered/verify.py
python3 -I -B ordered/independent/check.py
```

The Lean proofs need [Elan](https://github.com/leanprover/elan), a network connection and several gigabytes of disk space for Mathlib.

```sh
cd formal
lake exe cache get
lake env bash verify.sh
lake env python3 ../formal-inferior/verify_scale.py
lake env python3 ../formal-inferior/verify.py
```

These programs check exactly the formal statements in the table above. They do not check the other bounds in the table.

To rebuild the articles, run `pip install -r paper/requirements.txt` in a virtual environment and then `python3 paper/build.py` and `python3 sharper-bounds/build.py`. See [the supplement](supplement/README.md#rebuild-the-pdf), [the update](updates/README.md#rebuild-the-pdf), [the entry profiles note](profiles/README.md), [the truncated logarithm note](logarithm/README.md), [the mean mark note](mean/README.md), [the boundary terms note](boundary/README.md), [the note on the mark-dependent cutoff](marks/README.md), [the note on the remainder](excess/README.md), [the note on four quadratics](quadratics/README.md), [the note on paired marks](paired/README.md), [the note on three linear pieces](thirds/README.md), [the note on quadrature margins](margins/README.md), [the note on reversing the gates](reversal/README.md), [the note on entrance densities](entrance/README.md) and [the note on ordered profiles](ordered/README.md) for their build instructions.

## How to cite

```bibtex
@misc{PerezValseca2026ErdosHammer,
  author = {Perez-Valseca, Alejandro},
  title  = {Bounds for the {Erd\H{o}s--Hammer} coefficient of convex subsets},
  year   = {2026},
  month  = dec,
  url    = {https://github.com/alejandroperezvalseca/erdos-838}
}
```

The same data are in [CITATION.cff](CITATION.cff).

## License

The code, the certificates and the Lean proofs are under the [Apache License 2.0](LICENSE). The texts and PDFs of the two articles, the supplement and all fourteen notes are not covered by this license. The files derived from the work of Qin Zhao are listed in [NOTICE](NOTICE), and its [license](formal-inferior/upstream/LICENSE) and [notice](formal-inferior/upstream/NOTICE) are kept.
