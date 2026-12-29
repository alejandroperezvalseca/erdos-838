# Independent checks for the four quadratics

Use Python 3.10 or later from the repository root.

```sh
python3 -I -B quadratics/independent/quadrature.py
python3 -I -B quadratics/independent/check.py
```

These checks were written from the mathematical description and numerical data before consulting the primary programs for this note. They use the same [row data](../rows.json) and [partition](../data.json). The [reproduction guide](../README.md) lists the earlier results needed.

## Sampling the four sides

The function `inputs` evaluates each polynomial by Horner's rule at the midpoint in the **mark**. The three rounded controls are exact fractions. Each interval contributes half its length times the product of the first two controls to the cost, before rounding the total up. Each end of a shared interval is kept with its own controls.

For each pair of endpoints, evaluate the expression to be minimized at the four corners and the four side midpoints. Do this at exponential arguments 0 and 1. Integer units of size 1/(16 P₁ P₂ R³) suffice, where P₁ and P₂ are the two mark denominators and R is one million. The code checks this division. Affine interpolation at j/56 gives integer samples in units smaller by a factor of 56.

On any side let a, b and c denote the three samples in order. With the side parameter running from 0 to 2, the polynomial is

    a − h t/2 + g t²/2,       g = a + c − 2b,       h = 2(a − b) + g.

For 0 < h < 4g its minimum is a − h²/(8g). Otherwise take the smaller endpoint. Round down before taking the minimum with the boundary estimate. Subtract from the reference value and round up in units of 1/Q, with Q = 2⁷⁸. The resulting 57 entries for a pair of endpoints are stored separately.

## Integration

Divide each initial interval and each subsequent doubling into 52 equal parts. Insert every finite cut of the control table. The two axes then have 2261 and 1744 intervals. Coordinates are integers in units of 1/D with D = 52 × 3 × 2048. Every interval has an integer midpoint in these units. The grid of the exponential parameter has 1090 nodes, including zero and the ends of the 34 subdivisions of each doubling from 2⁻²² to 1024.

* For the lower integral use the cell centre. At (x,y) in integer coordinates the cell weight for side lengths dx and dy is dx dy D / ((D+x)(D+y)(D+x+y)). Round it down in units of 1/Q. Multiply this rounded weight by each mark separately and round down again. Accumulate the constant and mark terms separately so that the same sums work for all 13 rows.
* For the upper integral replace each side length by half the sum of the adjacent widths within the same piece. At a cut, integrate the two traces separately. Distribute this weight between the two endpoints of the second mark interval by linear interpolation in the mark, rounding each contribution up in units of 1/Q. Multiply by the tabulated values and sum by ordinary integer dot products. Interpolate these sums in the first mark and round up in units of 1/Q². Interpolate in the exponential argument with no further rounding. The sums have units of 1/Q³. Include 72/H for the part outside the square of side H = 2³².
* For exp(−w) with 0 ≤ w < 96 use the cubic and quartic Taylor polynomials at −w/4096. The alternating series gives positive lower and upper bounds. Round in the corresponding direction and square twelve times with directed rounding, always in units of 1/Q. For w ≥ 96 use 0 and 1/Q. For the upper integral use the upper argument by monotonicity of the exact function before applying the three chords.
* Between positive nodes the relative interpolation factor is at most 1 + 35/(4 × 34³). The code checks the loss below the first positive node using ln 2 < 347/500. On the final half-line it integrates up to 24 by trapezoids of step 1/80 and includes the remainder 2⁻²³.

Each line gives the cost rounded up in units of 10⁻¹⁴, the maximum upper quotient over the nodes and its location, and the final half-line quotient. Both quotients are rounded up in units of 10⁻⁹. Their respective limits in these units are 999700000 and 1000000000.

## Final evaluation

The second program reconstructs the 13 costs. It uses the [boundary checker](../../boundary/independent/check.py) for the other 29 rows, including subdivision of the Bernstein coefficients. The imported routines need no entry profile tables. The [power enclosures](../../profiles/independent/check.py) use integer comparisons. The first 99 terms with summand 1/(j 2ʲ) give a lower bound for ln 2.

As in the previous independent evaluation, track W divided by the partition coordinate. If this ratio starts an interval at L and the power of the ratio of successive coordinates is B, the new ratio is LB. The denominator K starts at 1 and increases by L (1 + σ/(m ln 2)) (B − 1). Use upper enclosures for these increments and lower ones for the area and final contribution. The last line should be

    endpoint 216128268669975133/218727600000000000 lower x 10^20 39868970183637287572
