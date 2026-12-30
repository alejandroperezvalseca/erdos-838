# Checking both tables by point samples

Run in Bash from the repository root with Python 3.10 or later and a C++17 compiler with signed 128-bit integers. Keep assertions enabled.

```sh
set -eo pipefail
g++ -std=c++17 -O3 ordered/independent/gain.cpp -o check-ordered
python3 -I -B ordered/independent/samples.py | ./check-ordered > checked.txt
cmp checked.txt ordered/independent/gains.txt
python3 -I -B ordered/independent/check.py
```

The first five lines of [gains.txt](gains.txt) refer to the changed profiles. The other 22 use the original profiles. The columns give $100\beta$, the uniform gain and the tail gain in units of $10^{-8}$, and the cost in units of $10^{-14}$. The final script checks all 54 lower bounds used by the article against these independent bounds and uses the smaller gains from the article.

## Reconstructing the functions

We use the independent [three-piece reconstruction](../../thirds/independent/quadrature.py) with envelope denominator $64000^2$. The new coefficients are the integers in [coef.json](../coef.json) divided by a billion. For both sets of profiles the sample generator checks the inequalities on the drops, evaluates the two linear functions at endpoints and midpoints and obtains primitives by exact trapezoids. It also integrates the cost and computes the cap from the maximum of the weighted masses. The C++ program evaluates the polynomial at all 49 pairs of samples, then recovers the Bernstein coefficients by two passes of midpoint conversion. It computes the edge minima both before and after each change.

## Errors

Use $U=2^{46}$ and measure errors in units of $1/U$. The [earlier point check](../../entrance/independent/README.md) gives errors below 400 for each sample and 30000 for each minimum. The sample formula is unchanged. For the two boundary polynomials we now supply the two masses separately, each in $[0,1]$ with error at most one. For example, the linear coefficient of the first polynomial is $m+\gamma+r(M+N)$ and the negative of its quadratic coefficient is $\gamma(1+\kappa)+N(r+\omega)$. Each has error below 20 by the product rule in the earlier check. The cap has error at most two after multiplication by the grid value.

For the curve weights we evaluate $x/[x+s(1-rx)]$ with exact endpoint marks and the rounded length. The length is greater than $1/50$ in the input. The derivative in $x$ is $s/[x+s(1-rx)]^2$, bounded by $1/x^2$, so 2502 units suffice including division and the factor $i/6$. Both boundary values have magnitude at most 10. Thus mixing them costs at most $20\cdot2502+400+2$ units. The products for the corner term involve factors in $[0,1]$ and cost less than 30 units before mixing. Including the error in its weight costs at most another 2503. Consequently 90000 units cover the error in the difference from the reference minimum, including the latter's 30000 units. This allowance is added when bounding the possible loss and subtracted when bounding the gain. The charge for variation of the denominator is rounded up. On the first pair of intervals the two sets of profiles agree exactly.

## Ordered integration

The logarithm series and the two endpoint integrals follow the earlier check. We use 3072 subdivisions, time denominator $40\cdot2^{42}$ and length denominator $64000\cdot2^{34}$. An inner interval gives the lower integral of each linear weight and an outer interval gives its upper integral. The denominator uses upper sums. In the tail the total length in the transformed coordinate is below nine. For the 96 states, the lower endpoint in local coordinates uses the upper length and the upper endpoint uses the lower length. Both are rounded outward to the grid of step $2^{-22}$. A quadratic is minimized over this enlarged range using its endpoints and its stationary point if that is a minimum in range. The exterior value is also tested whenever admissible.

The path costs start at zero. Each update uses the least previous cost at or above the current index. The two paths on the first axis and the single path on the second axis use signed 128-bit sums. For the second axis the weighted controls are rounded down to units of $1/U$ before minimization. For each node the program checks nonnegativity before dividing by the upper bound for the denominator. The omitted-region loss is rounded up and subtracted for positive times and the tail.

Products in the edge calculation use the size bounds of the earlier check. The numerator for the curve ratio is at most $U^2 64000^2<2^{124}$. The interval coordinates use numerators below $2^{94}$. The inputs to restricted minimization have magnitude below $2^{57}$, and the products for the value and stationary point use signed 128-bit arithmetic. The bounds can also be checked on the fixed inputs by compiling with Clang and adding `-fsanitize=undefined -fno-sanitize-recover=all` to the command above.

Finally [check.py](check.py) reconstructs the 27 candidate costs, selects 20 using [data.json](../data.json), and adds the 79 rows from the [entrance-density note](../../entrance/README.md). As in that note, the independent rational tangent estimates can give slightly smaller costs. The last line is a lower bound in units of $10^{-20}$. The underlying quadrature and the manuscript dependency are unchanged.
