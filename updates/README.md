# Updated bounds for Erdős problem 838

[Note (PDF)](updates.pdf) · [Source](article.md) · [Independent checks](independent/README.md)

The convex subset constant satisfies **$0.39504 < c < 0.44320$**. The lower bound strengthens the fourth row used in the [supplement](../supplement/article.md) and changes the partition. The upper bound replaces the schedule in Part II of [Sharper bounds](../sharper-bounds/article.md). Both articles are from release 2.2.0.

## What was checked

- **Sections 1–5.** Two separately written programs recovered the same three floors from both sets of saved 95-mark results. They checked the new numerical estimates and obtained the same enclosure for the final quotient. The [second program](independent/check.py) derives its own grid dimensions and also checks the supplementary columns.
- **Tail.** The supplement's [independent tail checker](../supplement/certificates/independent/tail.py) verified both strict thresholds used below. The new estimates use those margins. Checking the structure of the witness alone cannot establish the smaller margin.
- **Section 6.** Both upper-bound verifiers from release 2.2.0 accepted the replacement schedule and returned the same exact mass and cost.

The numerical checks depend on the analytic reductions in the articles and on the validity of the individual row bounds in the supplement. Reading the saved tables does not recompute those bounds. The lower bound also uses the construction and intermediate proof steps of Howe, Huffman, Kohlmeyer and Kruer in an unrefereed manuscript. The upper-bound argument is independent of that manuscript.

Alejandro Perez-Valseca chose the problem and directed the research. OpenAI Codex (GPT-6.3-Astra) developed the arguments, text, programs and certificates for this update and carried out internal checks. No human expert has reviewed the work. Neither improvement has been formalized in Lean. The exact value of $c$ remains open.

## Inputs and setup

Run the commands from the repository root with assertions enabled. The new calculation programs use the Python standard library. The reference runs used Python 3.14. Keep the 2.2.0 programs and data unchanged.

**Grid.** Use two complete, successfully audited 95-mark runs, including the supplementary pass for the six pairs in §12.3 of the supplement. Reuse those outputs if available. To generate them, follow the [supplement guide](../supplement/README.md) and the audit instructions for the [original](../supplement/certificates/marks/README.md) and [independent](../supplement/certificates/independent/marks/README.md) programs. A pilot run covers only part of the grid.

Set the paths to the run directories containing both `primary/` and `supplement/`. The defaults from the supplement guide are

```sh
ORIGINAL=supplement/certificates/marks/evidence95
INDEPENDENT=supplement/certificates/independent/marks/second95
```

**Tail.** To reproduce the two strict tests separately from the other auxiliary checks, use python-flint 0.9.0 and the supplied `supplement/l29tail.json`.

```sh
python3 -I -B supplement/certificates/independent/tail.py
```

In §3.1 of the supplement all 4,096 cubic Bernstein coefficients exceeded 0.0049. In §3.4 all 25,550,316 lower bounds exceeded 0.00008467 (8467/100000000). The second test covers 642 leaves, 27 Bernstein positions per leaf and 1,474 intervals per position. The program compares every entry with the threshold. The printed approximate minimum is diagnostic.

## Sections 1–4

```sh
python3 -I -B updates/margins.py "$ORIGINAL"
python3 -I -B updates/margins.py --independent "$INDEPENDENT"
python3 -I -B updates/estimates.py
```

Both invocations of [margins.py](margins.py) use the same grid specification from [l61audit.py](../supplement/certificates/marks/l61audit.py). The flag selects the second output format. With the default directories you can omit the path arguments.

For each run the program reads 139 pairs of `sNNN-gDD.json` and `sNNN-gDD.bin` files in `primary/`. It checks indices, shapes, binary SHA-256 digests and finiteness of the 2,621,138 bounds. For each of 146 weak indices per group it minimizes over tangents and splits, then compares the value and position with the saved record. It converts each little-endian binary64 minimum to an exact fraction before scaling by a million and subtracting the debit in (12) of the supplement.

| Strong index | Debit for $j=0$ | Debit for $j>0$ |
|---|---:|---:|
| $i\le 1$ | 2620 | 2500 |
| $i\ge 2$ | 704 | 634 |

The two runs gave slightly different fractions. They agreed on the counts, minimizing indices and floors below. None of the six supplementary pairs belongs to these classes. Other parts of the proof use the full audited result.

| Capacity | Weak indices | Group/index pairs | Minimizer $(i,j)$ | Floor in millionths |
|---|---|---:|---|---:|
| $1$ | $j=0$ | 135 | $(74,0)$ | 324 |
| $1$ | $j\ge 68$ | 10,530 | $(1,76)$ | 1587 |
| $1/40$ | all | 584 | $(124,0)$ | 4129 |

[estimates.py](estimates.py) assumes the three floors and both tail thresholds. It reads no result files. It checks the following inequalities with rational arithmetic.

- The frequency and strip bounds round up to 21,649 and 19,157 billionths. The transfer checks give 608 and 798 millionths in the box and on the faces. For the small positive weak controls the loss including the strong reserve is 126.139210925, below 128.
- After checking the face comparison and the small-mean estimate, the program uses bisection to locate the transition in (B) for each of the 149 intervals of $Z$. On 24 intervals per transition, all 17,880 Bernstein coefficients exceeded 11 millionths.
- The final two comparisons recover the fourth-row parameters $2494/10015$ and $1730/2003$. Sections 1–4 explain why the estimates imply (A).

## Section 5

```sh
python3 -I -B updates/evaluate.py
```

Given the five rows, [evaluate.py](evaluate.py) uses the six knots in §5. It checks the integer inequalities for each power, the endpoint $u=1842098619006797/2003000000000000$ and the strict enclosure of the lower quotient between consecutive multiples of $10^{-20}$. The lower numerator is `39504034506101266040`.

## Second implementation of Sections 1–5

```sh
python3 -I -B updates/independent/check.py --witness supplement/l29tail.json \
  --tables "$ORIGINAL" --tables "$INDEPENDENT"
python3 -I -B updates/independent/test_check.py "$ORIGINAL"
```

The [independent guide](independent/README.md) explains the table audit, the numerical checks and the tests with altered inputs. This implementation recomputes the cubic coefficients of §3.1 and takes the strict margin in §3.4 as an input. It checks consistency of the stated schedule fractions. Use the next two commands to check the schedule itself.

## Section 6

```sh
python3 -I -B updates/verify.py
python3 -I -B updates/verify.py --independent
```

[verify.py](verify.py) checks the SHA-256 digest of [schedule.json](schedule.json) given in §6. The first invocation calls `verify(data)` in [the original verifier](../sharper-bounds/certificates/upper/verify.py). The second calls `main(data)` in [the independent verifier](../sharper-bounds/certificates/independent/upper/check_upper.py). Here the flag selects a different implementation. The original verifier still reports its old target $22163/50000$.

Both commands must exit successfully. In each run the launcher requires the exact cost shown below and checks the first strict inequality.

$$
\mathrm{cost}=\frac{1148773682907206602322439015979}{2592000000000000000000000000000}
<\frac{443199723344}{10^{12}}<0.44320.
$$

Both verifiers report $F(1)$. Compare the printed fraction with §6 separately. The launcher checks the cost but does not test the reported mass for equality.

## Rebuild the PDF

Use a separate Python environment for typesetting. The [build script](build.py) reads [article.md](article.md) and [style.typ](style.typ) and writes [updates.pdf](updates.pdf). Once the pinned packages are installed, it runs offline.

```sh
python3 -m pip install -r updates/requirements.txt
python3 -I -B updates/build.py
```
