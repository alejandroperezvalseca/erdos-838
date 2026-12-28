# A certified upper bound for Erdős–Hammer problem 838

The main theorem in this directory is `LowerHalf.Four.upper`, in [Four/Final.lean](Four/Final.lean). For every sufficiently large $n$ it proves

```math
  \frac{\log_2 f(n)}{(\log_2 n)^2}\le\frac{2349}{5000}=0.4698 .
```

The proof is written in Lean 4 with Mathlib. It does not assume that the limit exists, and it uses no optimizer. [Four.lean](Four.lean) prints the definitions, the statements and the axioms they depend on.

This bound is weaker than the ones published earlier by [Ibáñez Sánchez](https://doi.org/10.5281/zenodo.25490913) (below 0.466) and [wispiANt](https://github.com/wispiANt/lean-proofs/tree/9c0e9dba02f94332c9c7c210884c025a8cc24675/erdos-hammer-838) (0.45373338733412, in Lean). The sharper bound 0.4438584028 of the [article](../paper/erdos-hammer-838.pdf) is not formalized.

## Scope

Let $f(n)$ be the minimum number of subsets in convex position among all sets of $n$ points in the plane with no three on a line. The empty set, single points and pairs are counted. The [formal statement](LowerHalf/Statement.lean) uses pairs of real numbers. `NoThree` requires a nonzero determinant for each triple of distinct points, with no condition on the abscissae. In [Basic.lean](LowerHalf/Basic.lean), `Extreme` requires each point to lie outside the convex hull of the rest. [Count.lean](LowerHalf/Count.lean) defines `polygons` by filtering the power set with this condition. The theorem `minimum_attained` shows that the infimum is attained for every natural number, zero included. The ratio is written using the change of base

```math
             \frac{\ln f(n)\,\ln 2}{(\ln n)^2}.
```

The integer version `LowerHalf.Four.integer_upper` proves

```math
 f(n)^{5000}\le 2^{2349\lfloor\log_2 n\rfloor^2}
 \quad\text{if}\quad
 \lfloor\log_2 n\rfloor\ge 41\,008\,308\,633\,600\cdot 10^{6}.
```

The explicit threshold makes the estimates easier. The theorem `LowerHalf.Four.coefficient` shows that any limit of the ratio, if there is one, is at most $2349/5000$.

## Construction

The proof follows Sections 2 to 5 of the [article](../paper/erdos-hammer-838.pdf), in a finite variant. Each block has a weight $r$ equal to 2, 4, 8 or 16. A mask fixes the lengths of the symbols, and the positions of the free zeros in the expansion are chosen later. The first change of mask forces a gap of at least $r$ between prefixes of the expansion. On an expansion edge a gap of one is enough. The formal count includes the starting points and the full patterns of first differences.

There are four stages, with $32768t$, $1024t$, $32t$ and $t$ units. The virtual number of bits is $1048576\cdot39108608t$. The last $39108608t$ bits are dropped when the labels are formed and are still charged to the cost budget. The final normalization uses the actual number of bits, $1048575\cdot39108608t$. This variant leaves enough room for the formal inequality. The article allows any number of stages and obtains the slightly smaller fraction $382400/813967$. The passage to infinitely many stages is outside the formal proof.

| Files | Role |
|---|---|
| [Geometry](LowerHalf/Geometry.lean), [Tree](LowerHalf/Tree.lean) | Cover the convex sets by two chains and realize the slope priorities by points in the plane. |
| [Walk](LowerHalf/Walk.lean), [Count](LowerHalf/Count.lean) | Encode the traversals and count the possible descriptions. |
| [Binomial](Masks/Binomial.lean), [Stock](Masks/Stock.lean) | Prove where the binomial distribution attains its maximum and combine the lists. |
| [Supply](Four/Supply.lean), [Capacity](Four/Capacity.lean) | Certify the number of lists and the four capacities by integer inequalities. |
| [Words](Four/Words.lean), [Separation](Four/Separation.lean), [Alphabet](Four/Alphabet.lean) | Build the words, prove the separation and encode the messages. |
| [Timing](Four/Timing.lean), [Order](Four/Order.lean), [Messages](Four/Messages.lean) | Fix the two orders and recover each known prefix. |
| [Potential](Four/Potential.lean), [Bill](Four/Bill.lean) | Add up the increments of the chain counters and the cost of their edges. |
| [Final](Four/Final.lean) | Sums the progressions, absorbs the rounding and extends the result to every sufficiently large size. |

The directory also contains two earlier verified estimates, $49999/100000$ in [LowerHalf](LowerHalf.lean) and $4789/10000$ in [Masks](Masks.lean). Their lemmas on geometry, encoding and arithmetic are reused. For the strongest bound it is enough to read the statement in Four.

## Reproduction

The proof uses Lean 4.34.1 and Mathlib v4.34.1 (revision `d13f23b723b8a846827a245b89c10fc7d3f11612`), Python 3, Bash and sha256sum. The file [lake-manifest.json](lake-manifest.json) fixes the revision of every dependency. On a machine with Elan installed, prepare the dependencies and run the check from this directory with

```sh
lake exe cache get
lake env bash verify.sh
```

The [script](verify.sh) uses [assemble.py](assemble.py) to gather the modules into one temporary file, keeping the proof bodies in dependency order. It removes the internal imports and groups those of Mathlib. It compiles in an empty directory with warnings turned into errors, checks the ten axiom reports and runs `leanchecker -v Erdos838`. That last command replays the declarations with the Lean kernel in the environment of their imports. The standard Mathlib cache is used. Alternatively, `lake build` compiles the libraries module by module.

To inspect the file passed to the kernel, run `python3 assemble.py > Erdos838.lean`. The SHA-256 of that file appears in the output of the check. The only axioms in the ten reports are `propext`, `Classical.choice` and `Quot.sound`. The [recorded output](verification.txt) is included. The match between the definitions and the geometric problem can also be read directly in the files listed above.
