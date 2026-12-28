# Sharper bounds for the convex subset constant in Erdős problem 838

[Article (PDF)](sharper-bounds.pdf) · [Source](article.md) · [First article](../README.md)

```math
0.391426 \;<\; c \;\le\; 0.44326
```

The constant $c$ is the limit of $\log_2 f(n)/(\log_2 n)^2$, where $f(n)$ is the least number of convex subsets that a set of $n$ points in the plane can have, with no three on a line. The [main page](../README.md) gives the full definition and the earlier work. This article is separate from the first one and does not use its results.

## Status

| Statement | Status | Where |
|---|---|---|
| $c>0.391426$ (Theorem 1) | Written proof with an exact certificate, not in Lean | Part I, [certificates/lower/](certificates/lower/README.md) |
| $c\le 0.44326$ (Theorem 2) | Written proof with an exact certificate, not in Lean | Part II, [certificates/upper/](certificates/upper/README.md) |

Alejandro Perez-Valseca chose the problem and directed the research. OpenAI Codex (GPT-6.3-Astra) developed the arguments, the text, the programs and the certificates. Claude (Opus 5.6) wrote an earlier version of one step of the lower bound and carried out checks and internal review. **No human expert has reviewed this work.**

The lower bound relies on a construction in an unrefereed manuscript of Howe, Huffman, Kohlmeyer and Kruer, including steps inside its proofs. An error there could affect it. The upper bound does not depend on that manuscript. Section 1.1 of the article says which methods were already published and by whom.

## How to check it

Run from the root of the repository.

```sh
python3 sharper-bounds/certificates/lower/verify.py
python3 sharper-bounds/certificates/upper/verify.py
```

The first program needs Python 3.10 or later and a C++17 compiler. The second needs Python 3.9 or later. Each took about a minute on our machine. They stop with an error if an inequality fails. They check the finite part of each proof. The passage from those inequalities to the bounds is the written proof.

Each bound also has a separate checker, written by an AI agent from the text of the proof and the data files, before it had read the programs above.

```sh
python3 sharper-bounds/certificates/independent/lower/check_growth.py sharper-bounds/certificates/lower
python3 sharper-bounds/certificates/independent/lower/check_constant.py
python3 sharper-bounds/certificates/independent/lower/mutations.py sharper-bounds/certificates/lower
python3 sharper-bounds/certificates/independent/upper/check_upper.py sharper-bounds/certificates/upper/schedule.json
```

They took about 5 minutes, 2 seconds, 10 minutes and 17 minutes on our machine. The first and the third need a C++17 compiler. The third alters the data of the lower bound and checks that every altered copy is rejected. The folders for the [lower](certificates/independent/lower/README.md) and the [upper](certificates/independent/upper/README.md) bound say what each program checks and the output to expect.

To rebuild the article, run `pip install -r paper/requirements.txt` in a virtual environment and then `python3 sharper-bounds/build.py`.
