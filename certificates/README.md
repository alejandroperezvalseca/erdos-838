# Certificates and checkers

The bounds of Theorems 2 and 3 rest on two data files. Each has two checkers, which need Python 3.10 or later and the standard library. They use integers and fractions, round every logarithm in the safe direction and stop with an error if an inequality fails.

| Bound | Data | First checker | Second checker |
|---|---|---|---|
| $c\le 0.4438584028$ (Theorem 2, Section 7) | [upper_bound.json](upper_bound.json) | [verify_upper.py](verify_upper.py) | [confirm_upper.py](confirm_upper.py) |
| $c>25/64$ (Theorem 3, Section 8) | [lower_bound.json](lower_bound.json) | [verify_lower.py](verify_lower.py) | [confirm_lower.py](confirm_lower.py) |

The programs check the finite inequalities stated in the [article](../paper/erdos-hammer-838.pdf). The passage from those inequalities to the bounds is the written proof. [verify_theorem1.py](verify_theorem1.py) is the short program printed in Section 10.

## Expected output

Run from the root of the repository.

`python3 certificates/verify_upper.py`

```text
433 entries, 2775 endpoints, 54956 rules
Additional cost <= 2551551 / 10^10
Upper bound <= 4438584028 / 10^10
PASS  c ≤ 0.4438584028
```

There are 109 distinct blocks with 14186 rectangle rules in all, or 54956 counted once per entry.

`python3 certificates/confirm_upper.py`

```text
5799 reads and 2774 intervals
Direct cost <= 4438584028 / 10^10
PASS  independent check, c <= 0.4438584028
```

`python3 certificates/verify_lower.py`

```text
h 11 orbits 52234 lines 10 local tests 522340
pieces 10 final 390705349819173 / 1000000000000000 > 390625000000000 / 1000000000000000
```

`python3 certificates/confirm_lower.py`

```text
corridors 208012 inequalities 2080120
pieces 10 final value 97676710929750797/250000000000000000 > 25/64
```

## Files

| Topic | First checker | Second checker |
|---|---|---|
| Rational bounds for logarithms | [verify_logs.py](verify_logs.py), repeated squaring | [confirm_logs.py](confirm_logs.py), a positive series |
| Rectangle rules and cost of the schedule | [verify_schedule.py](verify_schedule.py), savings relative to 1/2 | [confirm_schedule.py](confirm_schedule.py), direct cost |
| Corridors of paths | [verify_paths.py](verify_paths.py), counts of paths | [confirm_paths.py](confirm_paths.py), lists of words |
| Cost of deleting letters | [verify_deletion.py](verify_deletion.py), fiber sizes | [confirm_deletion.py](confirm_deletion.py), distinct images |

## Third check

The programs in [independent/](independent/) check the same inequalities a third time. Another AI agent wrote them from the text of the article and the data files, without reading the programs above. For the lower bound, [check_windows.cpp](independent/check_windows.cpp) enumerates the 208012 corridors without using symmetry and bounds the logarithms with MPFR and directed rounding. The Python programs use only integers and fractions.

It needs a C++17 compiler with the MPFR and GMP libraries (`libmpfr-dev` and `libgmp-dev` on Debian and Ubuntu).

```sh
cd certificates/independent
g++ -O2 -std=c++17 check_windows.cpp -o check_windows -lmpfr -lgmp
python3 check_upper.py ../upper_bound.json
python3 check_lower.py ../lower_bound.json ./check_windows
```

The output of `check_upper.py` ends with

```text
B_cost = 0.443858402722234  <= 4438584028/10^10  <4/9: True  <=4438584028/10^10: True
```

followed by the running time. The output of `check_lower.py` ends with

```text
ALL HOLD
linear 33200 steps: P(0.946) >= 390705349819173 / 1000000000000000  >= figure in the article: True  > 25/64: True
quadratic 332 steps: P(0.946) >= 390706843719003188 / 1000000000000000000  >= figure in the article: True  > 25/64: True
PASS
```

[mutations.py](independent/mutations.py) alters the data in eleven ways and runs the third check on each altered copy. All eleven must be rejected.

```sh
python3 mutations.py ../upper_bound.json ../lower_bound.json "$(mktemp -d)"
```

## Format of the data

Both files contain only integers and nested lists. The symbols are those of the article.

### upper_bound.json

The file is `[n, entries]` with $n=240$. An entry is `[block, i, ρ]`. It acts on the interval $[i/n,(i+1)/n)$ with density $\rho$, in units of $10^{-10}$.

```text
block = [num r, den r, S, chain, rules, rates]
chain = [B, 1, ℓ, rows]   or   [B, 1, ℓ, rows, S·D, [S·v_a]]
```

* In the chain, `1` is the memory in symbols. If the last two fields are missing, $D=B+r$ and $v=(0,B+r)$. This is the case in 51 of the 433 entries.
* `rows` is the transition matrix. The state $(a,z)$ has index $a(B+1)+z$. Probabilities are in units of $10^{-10}$.
* `rates` are in units of $10^{-9}$. The first is the rate at margin $r$. The others are the rates at margins $S/S,(S-1)/S,\ldots,1/S$.

A rule bounds the vector $E(a,b,h)$ of Section 7.2, with lengths and margins in units of $1/S$. It takes one of these forms.

| Form | Meaning |
|---|---|
| `[a, b, h, k]` | uniform rule with step $k$ |
| `[a, b, h, k, u, v, p]` | rule (8) |
| `[a, b, h, t, tree]` | tree of comparisons at the time $t/S$ |
| `[a, b, 1, 0, []]` | uniform rule with $k=1$ |

An internal node of `tree` is `[k, p, left, right]` and a leaf is `[u, cap]`. The probability $p$ is in units of $10^{-9}$ and belongs to the left branch.

### lower_bound.json

The file has two keys.

* `windows` is a list with one element `[h, rows]`, where $h=11$. Each of the ten rows is $[\tau,\beta,q,\rho,(b_i),(p_\eta),(f_0(V))]$ in units of $10^{-9}$, with 10 values $b_i$ and 512 values $p_\eta$. Section 8.4 gives the order of the $p_\eta$ and of the values of $f_0$.
* `tests` is a list with one element `[10¹⁵·C₀, 1000·d, pieces]`, where $C_0=25/64$ and $d=0.614$ is the starting point. Each piece is `[right endpoint, row]`, with the endpoint in thousandths and the rows numbered from 0.
