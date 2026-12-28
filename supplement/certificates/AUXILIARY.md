# Auxiliary checks for the supplement

Run the following command in this directory with Python 3 and python-flint 0.9.0 installed in the same environment. The command checks the digest of [the tail data](../l29tail.json) and runs the four programs in order. It stops if any program fails.

```sh
python3 -I -B check_auxiliary.py
```

| Program | Scope |
|---|---|
| [tail.py](tail.py) | Checks (7) using integer bounds for the logarithms and the exponential series in Section 3.4. The inputs describe 642 leaves. Each requires 27 coefficients on 1,474 intervals. |
| [independent/tail.py](independent/tail.py) | Checks the 4,096 coefficients in Section 3.1 and evaluates all 25,550,316 bounds in Section 3.4 by a separate implementation using Arb and exponential integrals. Seven deliberately corrupted inputs must be rejected. |
| [independent/reductions.py](independent/reductions.py) | Checks constants, signs, interpolation, trimming, tangents, the list of indices and the conditional evaluation. Uses rational arithmetic and Arb at 256 bits. |
| [evaluate.py](evaluate.py) | Evaluates Section 14 using integers and fractions, assuming all five rows. |

The two independent programs were written from the mathematical specification without consulting the original implementations. The interpolation check takes the maximum over the Bernstein index after summing the weighted absolute coefficients for that index. It checks 101 branches on 89 pieces. The trimming check covers 39,420 combinations. The final rational lower bound multiplied by ten to the seventeenth power has floor 39500988787561045.

These programs do not calculate the minima of the 95-mark problem. Counting the 2,621,138 required entries does not establish their signs. The two full calculations must be run separately.
