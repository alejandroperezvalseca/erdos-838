# Independent checks for paired marks

Run both commands from the repository root with Python 3.10 or later. They use only the standard library.

```sh
python3 -I -B paired/independent/quadrature.py
python3 -I -B paired/independent/check.py
```

The two checks were written from the mathematical description and the [rows](../rows.json) and [partition](../data.json) before consulting the primary programs for this note. See the [reproduction guide](../README.md) for the other checks needed. The evaluation assumes that the integral inequalities have been verified.

## Bounds at the corners

The function `inputs` uses de Casteljau's algorithm with rational arithmetic for the four Bernstein polynomials. On the last of the 55 intervals it evaluates at 1 for β ≥ 0.54. All other evaluations use the midpoint. The second value is divided by 2 minus the evaluation point. Round the four controls to the nearest multiple of 1/R, R = 10⁷, with ties to even. Sum the exact costs and round the total up in units of 10⁻¹⁴. Keep the two traces at a shared endpoint separate.

At each corner use the larger of the function value and the value of the midpoint tangent for each of g and J. Compute the slopes by differentiation, and round each upper bound up in units of 1/T with T = 4096 × 64000². When the second mark is zero use 1 and 1 − p, including at the origin.

For the four corners and four side midpoints of the rectangle in k and ℓ, `axis` uses units of 1/(2R) for the coordinates and H, 1/(8R³) for W and K, and 1/(2R²) for the derivative of K. Assemble the coefficients of 1, E and E(1 − E) and convert to powers of j with E = j/52. For the two boundary terms divided by E, use the affine interpolation of the endpoint values, with the continuous extension at zero.

For a side parameter running from 0 to 2, the samples a, b and c at 0, 1 and 2 give the quadratic

    a − h t/2 + g t²/2,       g = a + c − 2b,       h = 2(a − b) + g.

For 0 < h < 4g the minimum is a − h²/(8g). Otherwise take the smaller endpoint. Round down in units of 1/(16 T R⁴ × 52²) before comparing with the boundary terms. Subtract the minimum from E and round up in units of 1/Q, with Q = 2⁸⁸.

## Integration and interpolation

Take the same 1682 values of t as in the article. The grid for the two marks starts at δ = 2⁻⁴⁷. Divide each doubling up to 1/2 into 44 equal parts. Above 1/2 use 44 equal parts for q. For p reflect the grid from [2⁻²⁰, 1/2], including the mark cuts in this range, and subdivide the final interval of length 2⁻²⁰ into 44 equal parts. Insert every positive mark cut on each axis. This gives 2966 and 2113 intervals respectively, in units of 1/D with D = 64000 × 44 × 2⁴⁷.

* For the lower integral use midpoints in x = 1/p − 1 and q. Round the product of area and density down in units of 1/Q. Omit the strips outside the grid.
* For the upper integral use the bilinear interpolation of 1/d. At each p endpoint the product of the linear coordinate of the coarse q interval and the chord of 1/d is quadratic in q. Simpson's rule gives its exact integral on a fine interval. Round up once for that interval and coordinate in units of 1/Q.
* In p, multiply the coarse coordinate, the fine coordinate for the kernel and the quadratic weight for the exponential. Boole's rule, with weights (7, 32, 12, 32, 7)/90 at the endpoints and quarter points, integrates this quartic exactly. Sum the two kernel contributions before rounding up in units of 1/Q. Accumulate by exponential endpoint within each piece. Use ordinary integer dot products with the table and include 4 × 49δ for the two omitted strips.
* To enclose exp(−w) with 0 ≤ w < 96 use the cubic and quartic Taylor polynomials at −w/4096. Round outwards in units of 1/Q and square twelve times with directed rounding. For w ≥ 96 use 0 and 1/Q. Start each of the 40 mantissas at its own argument. Each doubling requires one more square. Round the exponential down for the lower integral and up for the upper integral in units of 2⁻⁶⁰. Use the monotonicity of the exact convex functions before interpolating the table.
* Between positive nodes use the factor 1 + 41/(4 × 40³) and check the initial loss using ln 2 < 7/10. On the last half-line use trapezoids of step 1/144 up to 24 and include the two remainders 160/2²⁰ and 2⁻²³. Divide by 1 − 2/2²⁰.

Each output row gives the cost, the maximum upper quotient over the nodes, the index of its first occurrence starting at zero, and the upper quotient for the tail. The quotients are rounded up in units of 10⁻⁹. Their respective limits in these units are 999825000 and 1000000000.

## Final evaluation

The second program reconstructs the 22 costs and takes the last 27 rows of the [boundary calculation](../../boundary/independent/check.py), skipping the scales 0.72 and 0.76. The [power enclosures](../../profiles/independent/check.py) use integer comparisons. No entry profile tables are needed. The first 99 terms with summand 1/(j 2ʲ) give a lower bound for ln 2.

Track W divided by the partition coordinate. If this ratio starts an interval at L and the power of the ratio of successive coordinates is B, the new ratio is LB. The denominator starts at 1 and increases by L (1 + σ/(m ln 2)) (B − 1). Use upper enclosures for these increments and lower ones for the area and final contribution. The last line should be

    endpoint 2161468527478859723/2187276000000000000 lower x 10^20 40019761593578416516
