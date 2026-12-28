# Bounds for the Erdős–Hammer coefficient of convex subsets

[Español](README.es.md) · [Article (PDF)](paper/erdos-hammer-838.pdf)

```math
\frac{25}{64}=0.390625 \;<\; c \;\le\; 0.4438584028
```

Take $n$ points in the plane with no three on a line. A subset is *convex* if none of its points lies in the convex hull of the others. The empty set, single points and pairs count as convex, and unchosen points may lie anywhere. Let $f(n)$ be the least number of convex subsets that a set of $n$ points can have. The constant $c$ is the limit

```math
c=\lim_{n\to\infty}\frac{\log_2 f(n)}{(\log_2 n)^2},
```

so that $f(n)=2^{(c+o(1))(\log_2 n)^2}$. Estimating $f(n)$ is [Erdős problem 838](https://www.erdosproblems.com/838), asked by Erdős and Hammer. The exact value of $c$ remains open.

## Status

| Statement | Status | Where |
|---|---|---|
| $3/8\le c\le 2349/5000$ | Proved in Lean 4, using the convergence theorem formalized by Qin Zhao. Not a new bound, see [Earlier work](#earlier-work) | [formal-inferior/](formal-inferior/README.md), [formal/](formal/README.md) |
| Two asymptotic equivalents of $\ln f(n)$ with explicit errors | Proved in Lean 4 | [formal-inferior/](formal-inferior/README.md#two-equivalents-that-do-not-use-the-convergence-proof) and Section 9 of the article |
| $c\le 0.4438584028$ | Written proof with an exact certificate, not in Lean | Section 7, [certificates/](certificates/README.md) |
| $c>25/64$ | Written proof with an exact certificate, not in Lean | Section 8, [certificates/](certificates/README.md) |
| The exact value of $c$ | Open | |

Alejandro Perez-Valseca chose the problem and directed the research. OpenAI Codex (GPT-6.3-Astra) developed the arguments, the text, the programs and the Lean proofs. Claude (Opus 5.6) carried out checks and internal review. **No human expert has reviewed this work.** The lower bound relies on a construction in an unrefereed manuscript of Howe, Huffman, Kohlmeyer and Kruer. The parts of that construction used here are proved in Lean. The arguments of Section 8 of the article, which give $25/64$, are not.

## Earlier work

* [Erdős (1978)](https://users.renyi.hu/~p_erdos/1978-44.pdf), pp. 52–53, asked with J. Hammer for an estimate of $f(n)$, proved $n^{c_1\log n}<f(n)<n^{c_2\log n}$, and expected the limit to exist.
* [Savova](https://github.com/NikolSavova/erdos-838-convex-subsets/tree/52159227983814f01cddb6478234eba2b8d3af15) (September 2026) proved $c\le 1/2$. [Davis and OpenAI Codex](https://github.com/1337isnot1337/solved-conjectures/blob/2ced98d1201999cb23bfea6cda4767d712fa2ce2/research/erdos-hammer-838/LOWER.md) (11 December 2026) proved $c\ge 1056250/4215849$.
* [Howe, Huffman, Kohlmeyer and Kruer](https://github.com/Ghuffy1/erdos-838/blob/8021edaff518f9d24e28f163fb4a5e6ed8c9c44e/paper/Erdos838.tex) (12 December 2026) proved that the limit exists. [Qin Zhao](https://github.com/Drag0ndddd1118/jsp-000694-formalization/tree/870ccebc0fa106ed2d49ead86ed6f9e4213ce63d) formalized this in Lean 4.
* [Ibáñez Sánchez](https://doi.org/10.5281/zenodo.25490913) (21 December 2026) gave $c<0.466$, which already rules out $1/2$, and $c\ge 3267/13000$.
* [wispiANt](https://github.com/wispiANt/lean-proofs/tree/9c0e9dba02f94332c9c7c210884c025a8cc24675/erdos-hammer-838) (22 December 2026) proved in Lean 4 that $3/8\le c\le 0.45373338733412$ and that $c$ can be computed to any prescribed precision. We have not rebuilt that proof.

The new bounds here are $25/64<c$ and $c\le 0.4438584028$. Several of the methods already appear in the last two works. Section 1.2 of the article says which. As far as we know on 28 December 2026, no better bound on either side has been published.

## How to check it

The certificates need Python 3.10 or later and nothing else. Each bound has two checkers with different arithmetic. All the inequalities are checked with integers and fractions.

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

The Lean proofs need [Elan](https://github.com/leanprover/elan), a network connection and several gigabytes of disk space for Mathlib.

```sh
cd formal
lake exe cache get
lake env bash verify.sh
lake env python3 ../formal-inferior/verify_scale.py
lake env python3 ../formal-inferior/verify.py
```

These programs check exactly the formal statements in the table above. They do not check the two sharper bounds.

To rebuild the article, run `pip install -r paper/requirements.txt` in a virtual environment and then `python3 paper/build.py`.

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

The code, the certificates and the Lean proofs are under the [Apache License 2.0](LICENSE). The text and PDF of the article are not covered by this license. The files derived from the work of Qin Zhao are listed in [NOTICE](NOTICE), and its [license](formal-inferior/upstream/LICENSE) and [notice](formal-inferior/upstream/NOTICE) are kept.
