# Independent checks of the mark-dependent cutoff

Run both commands from the repository root with Python 3.10 or later.

```sh
python3 -I -B marks/independent/quadrature.py
python3 -I -B marks/independent/check.py
```

These programs were written from the mathematical description and numerical data before consulting the primary programs for this note. They use integers and rational numbers. The equation numbers below refer to the [note](../article.md).

## Integral in (10)

The proof of separate convexity in Section 5 permits upper sums at vertices and lower sums at centres. We use 36 intervals per block on each axis, including the initial block. There are 1476 by 1188 cells. The distance unit is 1/D with D = 512 × 36, so even the centres have integer coordinates in these units. The outer cutoff is H = 2³². We charge 120/H to the numerator and omit the exterior in the denominator.

Put Q = 2⁹². At vertex (x,y) in integer coordinates, let dx and dy be the sums of the two adjacent widths on each axis, with zero outside the grid. The upper weight in units of 1/Q is the ceiling of

    dx dy D Q / (4 (D+x) (D+y) (D+x+y)).

At a centre we take the floor, use the cell widths and omit the factor 4. Both expressions include the density in (12). Each mark weight is rounded up in units of 1/Q. For u = t x/D below 96, the cubic and quartic Taylor polynomials of exp(−u/4096) give positive lower and upper bounds by the alternating series estimate. Round down and up respectively, then square twelve times with the same directed rounding. For u ≥ 96 we use 0 and 1/Q since exp(−96) < 2⁻⁹².

Write P and R for the two rounded mark weights and e for the upper exponential. The maximum in (10) can be written as

    e max(P,R) + [e (min(P,R) + 33/25) − 9/10]₊.

Both parts are nondecreasing in the three inputs. For each x the code orders the vertices by increasing R. It accumulates the weights and the weights times R in two prefix arrays. The first split is after R ≤ P. On R > P the positive part is constant. On R ≤ P the second split finds the first strictly positive term. With e and R now represented by their integer numerators, the test is 50 e R + 66 Q e − 45 Q² > 0. Equality contributes zero. The result uses units of 1/(50 Q³) for the upper sum and 1/Q² for the lower sum.

There are 677 nodes including zero, with 25 equal steps per doubling from 2⁻¹⁹ to 256. At each node the program requires the upper sum to be at most 1.359 times the positive lower sum. The largest quotient rounded up to nine places is 1.357020848 at 49/1600. At 256 it is at most 1.340630986. The interpolation factor in Section 4 is now 1 + 26/(4 × 25³). The code checks that this factor times 1.359 is below 1.36. Near zero it uses ln 2 < 7/10 and the same loss estimate as Section 4. For (13) it takes 512 right endpoints and the odd powers through 21 in the lower bound for the logarithm. This gives an upper bound of 1.351455996 for the ratio on the final half-line.

## Rows and quotient in (16)

For each of the 21 values of z in (14), the code constructs the coefficients of (−z v(1+v)/2)ᵏ/k! by repeated polynomial multiplication and division by k. From k = 2 onwards it divides by v and integrates over [0,1] term by term. The sums through 25 and 24 bracket the series. After division by 1 + (58/25)z, both bounds give the same ceiling in units of 10⁻¹⁴.

The [earlier independent checker](../../boundary/independent/check.py) supplies the previous row calculations and access to the profile and power routines. We select the 18 profiles in Section 6 and keep all 29 boundary rows. The earlier finite certificates remain prerequisites. See the [reproduction guide](../README.md).

The final computation tracks W divided by the partition coordinate. If this ratio starts an interval at L, its ending value is L times the power R in Section 6. The denominator in (16) thus starts at 1 and increases by L (1 + σ/(m ln 2)) (R − 1). We use upper enclosures for this increment and lower ones for the area and final contribution. A lower bound for ln 2 is the sum of 1/(j 2ʲ) for j from 1 through 99. The expected last line is

    endpoint 308780633120584811/312468000000000000 lower x 10^20 39705321363118230788
