# Sharper bounds for the convex subset constant in Erdős problem 838

[Article (PDF)](sharper-bounds.pdf) · [Source](article.md) · [First article](../paper/erdos-hammer-838.pdf)

```math
0.393634 \;<\; c \;\le\; 0.44326
```

The constant $c$ is the limit of $\log_2 f(n)/(\log_2 n)^2$, where $f(n)$ is the least number of convex subsets that a set of $n$ points in the plane can have, with no three on a line. The [main page](../README.md) gives the full definition and the earlier work. This article is separate from the first one and does not use its results.

## Status

| Statement | Status | Where |
|---|---|---|
| $c>0.393634$ (Theorem 1) | Written proof with an exact certificate, not in Lean | Part I, [certificates/lower/](certificates/lower/README.md) and [certificates/widening/](certificates/widening/README.md) |
| $c\le 0.44326$ (Theorem 2) | Written proof with an exact certificate, not in Lean | Part II, [certificates/upper/](certificates/upper/README.md) |

Version 2.0.0 of this article proved $c>0.391426$ using the four rows of Lemma 6. The first, $(2,0)$, is proved analytically in Section 7. The other three require a finite check. Version 2.1.0 replaces Section 10 and adds its certificate. The arguments of Sections 2 to 9 and the upper bound have not changed.

Alejandro Perez-Valseca chose the problem and directed the research. OpenAI Codex (GPT-6.3-Astra) developed the arguments, the text, the programs and the certificates. Claude (Opus 5.6) wrote an earlier version of one step of the lower bound and carried out checks and internal review. Codex wrote Section 10. Claude suggested setting $Z=0$ in the working notation. Claude and Codex reviewed and edited this update. **No human expert has reviewed this work.**

The lower bound relies on a construction in an unrefereed manuscript of Howe, Huffman, Kohlmeyer and Kruer, including steps inside its proofs. An error there could affect it. The upper bound does not depend on that manuscript. Section 1.1 of the article says which methods were already published and by whom.

## How to check it

Run from the root of the repository.

```sh
python3 sharper-bounds/certificates/lower/verify.py
python3 -I -B sharper-bounds/certificates/widening/verify.py
python3 -I -B sharper-bounds/certificates/widening/evaluate.py
python3 sharper-bounds/certificates/upper/verify.py
```

The first three are for the lower bound and the last one for the upper bound. All of them run with Python 3.10 or later, and the first two also need a C++17 compiler. On our machine the first and the last took about a minute each, the second about 25 seconds and the third a second or two. They stop with an error if an inequality fails. They check the finite part of each proof. The passage from those inequalities to the bounds is the written proof.

There are also separate checkers for the upper bound and for the three rows of Lemma 6 with $\sigma>0$. These three rows and the two in (36a) cover $[d_0,e_0]$. Up to $d_0$ the proof uses the first row of Lemma 6, $(2,0)$. AI agents wrote these checkers from the text of the proof and the data files, before reading the programs above.

```sh
python3 sharper-bounds/certificates/independent/lower/check_growth.py sharper-bounds/certificates/lower
python3 sharper-bounds/certificates/independent/lower/check_constant.py
python3 sharper-bounds/certificates/independent/lower/mutations.py sharper-bounds/certificates/lower
python3 sharper-bounds/certificates/independent/upper/check_upper.py sharper-bounds/certificates/upper/schedule.json
```

They took about 5 minutes, 2 seconds, 10 minutes and 17 minutes on our machine. The first and the third need a C++17 compiler. The second evaluates the bound of version 2.0.0. The third alters the data of Lemma 6 and checks that every altered copy is rejected. The folders for [Lemma 6](certificates/independent/lower/README.md) and the [upper bound](certificates/independent/upper/README.md) say what each program checks and the output to expect.

Claude and Codex wrote a [third checker](certificates/independent/widening/README.md) from Section 10 and the data file. It checks the other two rows and evaluates (36) in two ways. It uses integer and rational arithmetic and IEEE binary64 with explicit error bounds. Run it with CPython 3.10 or later, round to nearest, gradual underflow and a C++17 compiler (GCC or Clang). The check took about 20 seconds on our machine.

```sh
python3 sharper-bounds/certificates/independent/widening/check_widening.py sharper-bounds/certificates/widening/data.json
```

To rebuild the article, run `pip install -r paper/requirements.txt` in a virtual environment and then `python3 sharper-bounds/build.py`.
