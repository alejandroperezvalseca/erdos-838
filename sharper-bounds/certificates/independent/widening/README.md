# Independent widening certificate checker

Run the following command from this directory. It reads the [certificate](../../widening/data.json) in the main checker’s directory.

```sh
python3 check_widening.py ../../widening/data.json
```

Use CPython 3.10 or later on an IEEE binary64 system with gradual underflow,
round to nearest and a C++17 compiler (GCC or Clang). Set `CXX` to an executable
name to select a compiler. The script compiles `cells.cpp` in a temporary
directory, without fast math or floating-point contraction. It checks both
trees and both rows of Sections 10.8–10.9, then evaluates (36) twice. A
successful run prints `PASS` and exits with status zero. Tree positions start
at zero. The digest identifies the published file. For that file the counts
must also match the table. Other files are judged by the same mathematical
tests, so even a changed subdivision can pass.

The optional tests are separate from the proof. Run them in a virtual environment
with assertions enabled. Only the second test needs mpmath (tested with 1.4.1).

```sh
python3 test_controls.py ../../widening/data.json
python3 -m pip install mpmath==1.4.1
python3 test_rules.py ../../widening/data.json 1
```

The first test mutates data and statements in memory. The second test requires
mpmath, takes a random seed and checks sampled points, quadratures and a
second implementation of the sums. Run these with assertions enabled.

## What is checked

The stack starts with the full domain. Every split covers the parent by two
closed children, including the exact integer midpoint rounded down. A dot
requires one omission to cover the full child. Coordinates, node floors,
omission tests and the threshold at 18 are evaluated with integers. The
largest product for the threshold is at most 2^64 minus one since the mark
is nonzero. The two axes in the kernel store separate factors for the density
endpoints and the energy. In particular, when the first density term uses
the least alpha, its partner B uses the greatest gamma. The upper endpoint
of the mark gives the upper exponential. On the face the second cutoff is
infinite and the energy coefficient is reduced.

A mass is the mixed difference of four dilogarithms. The rate sums use a
matrix of integrals of 1/d and its transpose. Both are formed before the
energy test. In each cell we minimize over the two density endpoints and
use the mass bound selected by the sign. Only the signs of the two totals
are required. The reported margin is the floor of 2^25 times the smaller
total divided by an upper bound on the integral of the density, minimized
over leaves. This final division uses exact ratios of binary64 numbers.

## Error bounds for the integer tables

Write U = 2^-128. Every shift after a multiplication and every floor division
loses less than U in real units. The budget per log or dilogarithm is
2^-96 = 2^32 U. The following loose bounds include all internal errors.

* All logarithms of positive integers use at most 52 copies of ln 2, one
  tabulated log and one residual log. In each twice-atanh series z <= 1/3.
  The error in the square is at most 2U. The error of the next odd power
  is at most the preceding error divided by 9 plus 2U, hence at most 3U.
  There are at most 42 nonzero powers since 3^83 > 2^128. At the first
  zero the true power is at most 3U and the geometric tail is at most
  4U before doubling. Including the divisions gives less than 512U per
  series. Integer logs, differences, and sums of two such differences
  used as ln d or ln(1-d) have errors below 2^17 U.
* For z = -ln(1-x) with x <= 1/2, integrate the Taylor series of
  z/(exp(z)-1). Use the exact Bernoulli recurrence and round each
  coefficient to the nearest multiple of U. The standard bound
  |B_(2k)|/(2k)! = 2 zeta(2k)/(2 pi)^(2k) <= 4/(2 pi)^(2k)
  gives a tail below 2^-120 for k >= 20, even at z = 0.695.
  The derivative is at most one on the nonnegative axis, so the input log
  error is not amplified. At the computed argument z < 0.695 each
  intermediate Horner coefficient has magnitude below one (each original
  coefficient is below 1/10 and z^2 < 1/2). Each step carries at most half
  the previous error and adds at most 3U for the square, product and
  coefficient. Including the outside factors gives less than 64U of
  evaluation error. Thus this dilogarithm has error below 2^18 U.
  Reflection uses the midpoint identity for zeta(2) and a product of
  logs of magnitude below 37, giving total error below 2^26 U.
* Subtract two budgets before dividing the log difference for H, and
  add or subtract four for the mixed difference. Integer floor division
  for the lower H is safe. Conversion of a positive integer scaled by
  2^-128 to a double and the subsequent multiplication are covered by
  factors 1 +/- 2^-50. A negative lower estimate may be replaced by zero.

## Error bounds for the kernel

Let u = 2^-53. A normal positive result of one elementary operation carries
a factor in [1-u,1+u]. For a product add the two error counts and one.
For a quotient invert the denominator factors and add one rounding.
For a positive sum take the larger count and add one. Thus a count of
4096, even allowing inverse factors, costs less than 2^-40 including
rounding the final pad. This is the meaning of `dn` and `up`. Counts
start over once a directed bound is obtained. Signed operations are
discussed separately below.

* Cutoff squares and complements of products of dyadics are exact.
  The exponent entering `expneg` has relative error at most 8u. Above
  128 the true exponential is less than 2^-180. Otherwise reduce by
  2^k, k <= 8, to z <= 1/2. For exp(z)-1 the relative tail after term
  16 is at most (1/2)^16 / (17! (1-1/36)) < 2^-64. There are fewer
  than 50 operations in Horner form. The reciprocal of 1 plus this
  sum and the quotient for its complement cost at most 110u each
  before squaring (the reciprocal alone costs at most 54u). The k
  squarings amplify a reciprocal error by at most 256 to first order,
  with at most 255 extra rounding factors. Perturbing the argument
  changes exp(-y) by a factor bounded by exp(±128·9u), and the relative
  sensitivity of 1-exp(-y) is at most one. These factors together fit
  inside the 2^-38 pad. For k > 0 subtract the already bounded
  exponential from one in the opposite direction and pad again.
* The log of 1+eta uses a positive truncated series in z. Below one
  the error count of z = eta/(2+eta) is at most 8, including eta.
  Above that range a downward pad on 1+eta precedes exact halvings
  and an exact subtraction by one. Through degree 41 the powers,
  divisions and sums cost fewer than 600 factors. The 26 terms for
  L use fewer than 200 including repetitions of the argument error.
  P uses at most 255 positive products and additions along any path.
  An exceptionally small power in either short positive series can
  underflow. Allow an extra absolute 2^-1022 per such operation.
  In the log series subsequent power multipliers are below one, and
  for L their cumulative amplification is at most exp(18). Even
  1000 exp(18) such errors are below 2^-980, while a nonzero leading
  term before the external exponential exceeds 2^-61. This costs
  less than one extra u in the sum.
* All other nonzero intermediates are normal. For example, nonzero
  exponentials used as endpoints exceed 2^-186, complements exceed
  2^-60, and masses and H exceed 2^-53 and 2^-27 respectively
  (use 1/d >= 1 and the node spacing). Nonzero density endpoints
  exceed 2^-205. For the energy, a nonzero inner term in K exceeds
  2^-250 (the last P interval alone exceeds 2^-28 for s <= 64).
  Its prefactor exceeds 2^-204. Each subsequent mark factor or
  nonzero u or v costs at most 80 further bits. Thus a nonzero
  energy bound exceeds 2^-700. Scores only divide by the energy
  when it exceeds the density after scaling, and the density square
  exceeds 2^-410 when nonzero. A nonzero difference of nearby
  doubles loses at most 53 bits of absolute scale relative to the
  larger operand. These estimates also leave room for multiplying
  scores by masses and correcting the final sums. Upper magnitudes
  are small since denominators 1-cp, when positive, are at least
  2^-42 and all sums have fewer than 2^20 terms.
* Use monotonicity in the complement F for cF/(1-cp+cpF), evaluating
  both occurrences at the same lower F. Each rational field expression
  needs fewer than 32 factors. Rate sums have at most 768 additions
  plus fewer than 16 factors on a path. The four products for the
  energy use fewer than 32. The coefficient a is padded down after
  conversion so its product with the bounded energy remains a lower
  bound even after multiplication. Likewise the product of m with
  either exact double endpoint is a lower bound. For these double
  inputs the branch comparison is exact. The selected penalty uses
  at most three operations and is padded up. Subtraction gives a
  lower score before the last rounding. Taking the lesser of the
  two rounded scores preserves a lower estimate up to that rounding.
* Accumulate positive and negative magnitudes separately. Undoing
  the score rounding, the mass multiplication and at most 768^2
  additions changes either magnitude by less than 2^-33 relatively,
  since (1-u)^(-589830) < 1+2^-33. Subtract 2^-30 times the sum
  of both computed magnitudes from their difference. This covers
  both errors and the three final roundings even in cancellation.
  Apply the same larger pad upwards to the positive density sum.

## The five weight intervals

One pass uses the printed rational endpoints, checked by integer powers,
and the stated 24-term lower bound on ln 2. A second pass encloses
m ln v with the integer logs above and a 2^-96 allowance. Both arguments
are between zero and one. For the exponential through term 40 each
downward rounding propagates through factors at most one, so even
42^2 U bounds the accumulated error including rounding the argument.
The tail is at most 42/(41!·41) < 2^-160. An extra 2^-96 on each side
therefore suffices. All remaining propagation uses rational arithmetic.
The lower numerator and upper denominator in (36) use opposite bounds
for W. The program checks the printed e_0 and the strict final inequality.
