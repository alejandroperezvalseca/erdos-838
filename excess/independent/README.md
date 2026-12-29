# Independent checks of the remainder estimate

Run both commands from the repository root with Python 3.10 or later.

```sh
python3 -I -B excess/independent/quadrature.py
python3 -I -B excess/independent/check.py
```

The implementation of the new calculations was written from the mathematical description and numerical data before consulting the primary programs for this note. It adapts the [earlier independent programs](../../marks/independent/README.md). Equation numbers here refer to the [new note](../article.md).

## Quadrature

The two axes have 36 intervals in each block. There are 1548 by 1188 rectangles. With D = 2048 × 36, all vertices and centres have integer coordinates in units of 1/D. Set Q = 2⁹². At a vertex (x,y) in integer coordinates, dx and dy are the sums of the adjacent widths, with zero outside the grid. The integer weight is the ceiling of

    dx dy D Q / (4 (D+x) (D+y) (D+x+y)).

At a centre use the individual cell widths, omit the 4 and round down. The proof of separate convexity gives the directions of the bounds. We add 144/H to the upper integral for the part outside the square, with H = 2³². The program checks the estimate for ln 2 by summing six terms of the exponential series.

For w = t x/D below 96, the cubic and quartic Taylor polynomials at −w/4096 give positive lower and upper bounds for exp(−w/4096) by the alternating series estimate. Round down and up respectively in units of 1/Q, then square twelve times with the same directed rounding. For w ≥ 96 we use 0 and 1/Q since exp(−96) < 2⁻⁹².

For the upper integral the three arguments of (12) are rounded up first. Let e, u and v denote their integer numerators with denominator Q. Put m = min(5e, 4(Q−e)), so that the value of γ at e/Q is m/(5Q). With e and u fixed, the code computes the weighted sums at z = 0 and z = 1/2 in units of 1/(10 Q⁴).

* At zero the formula is affine in v. We need the sum of weights and the sum of weights times v.
* At one half, if m = 5e, (14) gives the product of the three arguments. Otherwise the only additional sum needed is that of the positive part of m Q − 5 e v. The program sums the signed expression first, then adds back the magnitude of the negative terms on the suffix where 5 e v > m Q. Equality contributes zero. The other positive part is independent of v.
* At one quarter the exact arithmetic mean of the two sums suffices by affinity in z. All three upper sums are stored in units of 1/(20 Q⁴). The lower sum uses units of 1/Q².

The 843 nodes consist of zero and the endpoints of 29 equal subdivisions of each doubling from 2⁻¹⁹ to 1024. The code checks (16) at each node by cross multiplication. Between positive nodes the factor is at most 1 + 30/(4 × 29³). For the initial interval we check the loss bound 1/3000 and the factor 3000/2999. For the final half-line the logarithm in (19) is bounded below by the odd-power series through degree 21 with argument 5/13. All checks use integers or fractions.

## Growth rows and final quotient

At z = j/60 the formula for μ changes at j = 15, where both branches agree. The code forms the coefficients of (−z v(1+v)/2)ᵏ/k! by repeated multiplication and division by k. From k = 2 onwards it divides by v and integrates over [0,1] term by term. The sums through 25 and 24 bracket the series. After division by 1 + (9/5)z both bounds give the same ceiling in units of 10⁻¹⁴.

The [independent profile calculation](../../logarithm/independent/check.py) supplies the tables and the tensor routine for the 16 profile rows. The [boundary checker](../../boundary/independent/check.py) supplies the last 29 rows. The earlier finite certificates remain prerequisites. See the [reproduction guide](../README.md).

Track W divided by the partition coordinate. If this ratio starts an interval at L, its ending value is L times the power R in Section 7. The denominator in (22) starts at 1 and increases by L (1 + σ/(m ln 2)) (R − 1). We use upper enclosures for this increment and lower ones for the area and final contribution. The first 99 terms of the series with terms 1/(j 2ʲ) give a lower bound for ln 2. The expected last line is

    endpoint 10807179771286037/10936380000000000 lower x 10^20 39724612396713561240
