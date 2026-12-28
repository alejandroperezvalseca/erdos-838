# Lower and upper bounds in Lean 4

The main result, [Mesh838.Corridor.bounds](Strips/Results.lean), states

```math
 \exists c\in\mathbb R,\qquad
 \frac{3}{8}\le c\le \frac{2349}{5000},\qquad
 \lim_{n\to\infty}\frac{\log_2 f(n)}{(\log_2 n)^2}=c .
```

This interval is not new. On 22 December 2026 [wispiANt](https://github.com/wispiANt/lean-proofs/tree/9c0e9dba02f94332c9c7c210884c025a8cc24675/erdos-hammer-838) published a Lean 4 proof of the narrower interval $3/8\le c\le 0.45373338733412$. The sharper interval $25/64 < c\le 0.4438584028$ of the [article](../paper/erdos-hammer-838.pdf) is not formalized.

The theorem `Mesh838.Corridor.bounds_natlog` gives the normalization with natural logarithms. The corresponding constant is $c/\ln 2$. [Check.lean](Grids/Check.lean) and [Audit.lean](Strips/Audit.lean) print the definitions, the statements and a total of 24 axiom reports. See the [log](verification.txt).

The minimum `Erdos838.f` is taken over sets of $n$ points of the Euclidean plane with no three on a line. The empty set and the sets of one or two points are counted, and no chosen point may lie in the convex hull of the other chosen points. This convention agrees with [Formal Conjectures, problem 838](https://github.com/google-deepmind/formal-conjectures/blob/017f9f77ee753c7a00de0171c9f73a19832b4e89/FormalConjectures/ErdosProblems/838.lean). The upper bound has a [self-contained proof](../formal/README.md) with pairs of real numbers. [Bridge.lean](Grids/Bridge.lean) proves that the linear equivalence between the two planes preserves admissibility and the number of subsets, and that the minima agree for *every* $n$.

## A first bound of 63/212

The proof works with finite sums. For a function $F$ on a set $S$, add the logarithms of the sizes of the fibres containing each element of $S$. Dividing this sum by $|S|$ and subtracting it from $\log_2|S|$ gives the entropy of $F$ under the uniform law. The formal argument uses the sums directly.

1. [Fibres](Grids/Fibres.lean) and [Split](Grids/Split.lean) prove the inequality that combines descriptions. The hypothesis `Budget S d p w` asks that, for every $h>0$, every set connected by pairs of cost at most $h$ has at most $2^{ph+w}$ elements. Two descriptions that distinguish all pairs of cost greater than $h$ then have the connected component in common. The combination lemma controls the joint fibres by double counting.
2. [Grid](Grids/Grid.lean), [Nets](Grids/Nets.lean) and [Projection](Grids/Projection.lean) prove the covers and the count over several scales. One region closed downwards is used for each point. Suppose that pairs of regions are distinguished on squares of side at least $d_{ij}$, that the costs of distinct pairs have a positive minimum and that $2^b\le |S|$. The theorem `entropy_grid` gives

   ```math
   b-4-w-\frac{53}{63}\,p a\le\frac{A+B}{a}.
   ```

   Here $a>0$ is the spacing of the first grid and $A,B$ are the sides of the rectangle. The constant term covers the rounding. The recursion ends when the spacing falls below the minimum cost.
3. [Chains](Grids/Chains.lean), [Panels](Grids/Panels.lean) and [Glue](Grids/Glue.lean) build these regions from maximal costs of caps and cups. Extending the chains produces the separating square. [Data](Grids/Data.lean) applies the argument to the selected bands.
4. [Tree](Grids/Tree.lean) controls every connected component of good leaves by induction on the restriction tree. If a connected set reaches two children, some pair of small cost crosses between them. The mass bounds at the node then give the estimate for the whole set. If it stays in one child, the induction applies. The generated module `Grids.Selection` uses this lemma to keep that control in the probabilistic selection.
5. [Parameters](Grids/Parameters.lean), [Estimate](Grids/Estimate.lean), [Bound](Grids/Bound.lean) and [Lower](Grids/Lower.lean) take $a=63L/106$, with $L=\log_2 n$, and bound the losses. For each $0<\delta\le1/4$ and every sufficiently large $n$ this gives

   ```math
   \frac{63}{212}\le\frac{\log_2 g(n)}{(\log_2 n)^2}+35\delta ,
   ```

   where $g(n)$ is the minimum of the product of the two chain counts. [Bounds](Grids/Bounds.lean) concludes from the comparison of $f$ and $g$ and the convergence results.

## From there to three eighths

Section 6 of the [article](../paper/erdos-hammer-838.pdf) contains the argument in mathematical language. A *band* is a class of pairs of points. One board is built for each band. Each point determines a set of cells closed downwards. The corridor of a group of points contains all the sets closed downwards between the intersection and the union of theirs.

1. [Transfer](Strips/Transfer.lean), [Words](Strips/Words.lean), [Masks](Strips/Masks.lean), [Gallery](Strips/Gallery.lean) and [Price](Strips/Price.lean) compute the number of projections of a corridor to a grid. The sum of the logarithms over the translates of the grid increases with the spacing in each axis. For a board of sides $A,B$ and a common spacing $s$, the sum is at most $s(A+B)$.
2. The generated module `Strips.Branching`, [Pruning](Strips/Pruning.lean) and the generated module `Strips.Select` preserve the following property. When a large subgroup branches, all the pairs across the split have the same band and a controlled minimum cost.
3. [Lines](Strips/Lines.lean), [Angles](Strips/Angles.lean), [Staircase](Strips/Staircase.lean) and [Band](Strips/Band.lean) build the boards from maximal costs of chains. [Cover](Strips/Cover.lean), [Profiles](Strips/Profiles.lean) and [Contacts](Strips/Contacts.lean) produce the line tests. As soon as two subgroups, one on each side, are uniform for these tests, one square distinguishes all the elements of their two corridors.
4. [Board](Strips/Board.lean), [Debit](Strips/Debit.lean), [Frame](Strips/Frame.lean), [Multiscale](Strips/Multiscale.lean), [Depth](Strips/Depth.lean) and [Scale](Strips/Scale.lean) control the losses from the line tests and add the separation inequality along the tree and the changes of spacing.
5. [Arithmetic](Strips/Arithmetic.lean), [Endgame](Strips/Endgame.lean) and [Limit](Strips/Limit.lean) take $3L/4$ as the largest physical spacing. The result is $3/8\le\log_2 g(n)/(\log_2 n)^2+35\delta$ for every sufficiently large $n$, if $0<\delta\le1/4$. [Results](Strips/Results.lean) passes to the limit and applies the identification of the minima to give the stated interval.

## Dependency and attribution

The proof uses the convergence theorem of [W. Howe, G. Huffman, J. Kohlmeyer and L. Kruer](https://github.com/Ghuffy1/erdos-838/blob/8021edaff518f9d24e28f163fb4a5e6ed8c9c44e/paper/Erdos838.tex), as [formalized by Qin Zhao](https://github.com/Drag0ndddd1118/jsp-000694-formalization/tree/870ccebc0fa106ed2d49ead86ed6f9e4213ce63d). The exact revision is `870ccebc0fa106ed2d49ead86ed6f9e4213ce63d`. The directory `upstream/` keeps the [Apache 2.0 license](upstream/LICENSE), the [attribution notice](upstream/NOTICE) and the [hashes of the 30 files](upstream/files.sha256) that are read.

[prepare.py](prepare.py) compares these hashes before generating the sources. The global Mathlib imports are narrowed to reduce memory use, with the extensions needed to evaluate square roots. The original proofs in the `JSP694` modules are kept. One more module is generated from two selection proofs in `RandomTreeGood` and `RandomTreeMain`. The last part of the degree bound is replaced by an application of `linked_bound`, and the stronger conclusion is kept. [branch.py](branch.py) adapts the realization proof in `RandomTreeCore` so that the pairs across a split keep a common band. A second version of the selection keeps this information when passing to the set of points. The three generated files state their changes and their origin. The program does not run any script from the source repository.

## Reproduction from scratch

With Elan installed and Python 3.10 or later, run from the root of the repository

```sh
cd formal
lake update
lake exe cache get
lake env python3 ../formal-inferior/verify.py
```

The two Lake commands can be skipped if the [upper-bound proof](../formal/README.md) has already been prepared. Both proofs use Lean 4.34.1 and Mathlib v4.34.1. If the pinned sources are available locally, add `--checkout /path/to/project` to the last command, naming the directory that contains `JSP694/`. Otherwise the program downloads the pinned revision from GitHub. To inspect the generated sources separately, run `python3 formal-inferior/prepare.py sources` from the root with an empty destination directory.

[verify.py](verify.py) creates a new temporary directory, uses the libraries of the Mathlib packages and recompiles the 74 modules needed in dependency order, one at a time. Warnings in the modules written for this work are treated as errors. Warnings in the sources of the dependency and in the adapted part are counted separately. Then the 24 axiom reports are checked and `leanchecker` replays each module with the kernel. The expected final message is

```text
PASS 74 modules, 24 axiom checks and kernel replay
```

## Two equivalents that do not use the convergence proof

Theorem 4 of the [article](../paper/erdos-hammer-838.pdf), in Section 9, has a separate certificate. It is compiled with Mathlib and the [self-contained file of the upper bound](../formal/Erdos838.lean). It does not need to download the convergence library. Once Mathlib is ready, run from `formal/`

```sh
lake env python3 ../formal-inferior/verify_scale.py
```

The [checker](verify_scale.py) works in an empty temporary directory, treats warnings as errors, checks the 21 reports of [Audit.lean](Scale/Audit.lean) and replays each module with the kernel. The [log](scale-verification.txt) identifies the 16 sources used and ends in `PASS 16 modules, 21 axiom checks and kernel replay`.

The theorems are in `LowerHalf.Weighted`. The notation $Z_P$, $A$, $\Phi$, $M$ and $K$ is explained in Section 9 of the article.

- [Projection](Scale/Projection.lean) and [Counting](Scale/Counting.lean) prove that every convex subset of a duplicated set projects to a convex set of centers. Only the two extreme centers can be repeated. This gives the inequality for $Z_P$.
- [Sampling](Scale/Sampling.lean) and [Extension](Scale/Extension.lean) prove the sampling by deletion and the extension by duplication to any larger size.
- [Minimum](Scale/Minimum.lean), [Cutoff](Scale/Cutoff.lean) and [Equivalent](Scale/Equivalent.lean) give the comparison with the weighted maximum of the counts by length. The theorem `equivalent` accepts any function with $N(n)\ge n$ from some index on. `log_f_equivalent` takes $N(n)=n^2$.
- [Envelope](Scale/Envelope.lean) proves the monotonicity of $A$, the estimate $A(t,N)\le\Phi(t)\le e^{t/N} A(t,N)$ and the logarithmic error of one unit for $t=N=n$. The theorem `Phi_equivalent` states $\ln f(n)\sim\ln\Phi(n)$.

The two Poisson formulas in Section 9 are proved in the article only.
