# Checking the gain by point samples

From the repository root, with Python 3.10 or later and a C++17 compiler supporting signed 128-bit integers, run in Bash with assertions enabled

```sh
set -eo pipefail
g++ -std=c++17 -O3 entrance/independent/gain.cpp -o check-gain
python3 -I -B entrance/independent/samples.py | ./check-gain > checked.txt
cmp checked.txt entrance/independent/gains.txt
python3 -I -B entrance/independent/check.py
```

The three columns in [gains.txt](gains.txt) give $100\beta$ and lower bounds for the uniform and tail gains in units of $10^{-8}$. The final script checks that these bounds cover the two gains used in each row of the [article](../article.md). It uses the latter, smaller gains to reproduce the argument.

## Samples and errors

The Python program starts with the independent reconstruction of [the three-piece weights](../../thirds/independent/quadrature.py). It sets the denominator for rounding the envelopes to $64000^2$ before calling the cached function for the first time. At each of the 110 endpoints it computes the values of the ramps and their primitives at the seven equidistant points. The C++ program evaluates the polynomial at all 49 pairs of points for each value $h/48$, then converts these samples to Bernstein coefficients, one axis at a time. This also computes the nine entries for which both indices are odd.

Here are error bounds in units of $1/U$, where $U=2^{46}$. Each scalar input to the polynomial has error at most one unit. Products are truncated toward zero. For exact factors bounded in absolute value by $a,b$ and errors of $u,v$ units, a product costs at most $av+bu+uv/U+1$ units. The following loose bounds also allow for the rounding of $r$ and $s$.

* The errors in $d$, either $\Lambda$ and $\eta=1-rk-\Lambda_q\ell$ are at most 5, 10 and 20 units. The marks, $m$, $\gamma$, $\theta$, $M$ and $G$ are bounded by one, and the primitives, derivative and rounded envelopes by two.
* For the three coefficients of the polynomial in Section 9 the errors are at most 24, 200 and 110 units. For instance the linear coefficient uses products of $\eta$ with a quantity bounded by four, $\Lambda_p$ with a sum bounded by four, $\Lambda_q$ with a quantity bounded by two and the envelope with a quantity bounded by two. The errors in these four products are at most 85, 46, 24 and 6. The two boundary evaluations also have error below 400 units, by the same product rule.
* After substitution of $h/48$ the sample error is below 400 units. Each conversion doubles a midpoint and subtracts half the sum of two endpoints. It increases the error by a factor at most three plus one unit. Taking the minimum of a quadratic is nonexpansive in its Bernstein coefficients. The division at an interior minimum rounds down by less than one unit. Thus 30000 units suffice for each minimum. The program deducts 60000 units from a difference of two minima before weighting it. It also checks the lower bound on the edge minimum needed for the estimate by two.

All products in the fixed point operations and the interior minimum use signed 128-bit integers. Before conversion the three sampled coefficients have absolute values below $2U,24U,12U$ respectively, by the bounds above. The two higher coefficients are combined before division by $48^2$, with intermediate integers bounded by $48^2(24+12)U<2^{63}$. The constant is added after division. Even a bound of $1000U$ for converted values gives products below $2^{115}$. Each weighted difference has absolute value below $2001U$ since the weight is at most one. For summation in 64 bits one can use the stronger bound $\sum_b C_{ab}\le 1+\ln(64000)<13$ from the right endpoint sum for $1/q$ after the first interval. The signed sums over the hats use 128 bits.

## Integration and evaluation

The partition is the one in Section 9. The logarithm series goes through degree 47 and the remainder is bounded by the geometric tail starting at degree 49. Time has denominator $40\cdot 2^{42}$. Lengths have denominator $64000\cdot 2^{36}$. The integral of the right endpoint coordinate on each retained subinterval is enclosed first. Subtracting from the length encloses the other coordinate. Signs are taken after lowering the weighted differences. The outer intervals for the denominator use the upper bound on the density at the left endpoint of each mark interval, with the separate bound on the first interval. The final division rounds down twice, first to units of $1/U$ in the numerator and then to units of $10^{-8}$ in the ratio.

The last script reads the table in the three-piece article and recomputes the 22 margins. It bounds the support functions in the next 35 rows with the rational tangents of the [previous independent check](../../reversal/independent/check.py), so these costs can be slightly smaller. It integrates the area and the growth of the denominator separately, using lower and upper bounds on powers of the knot ratios. The final line is a lower bound in units of $10^{-20}$. The underlying quadrature and the manuscript dependency are as in the article.
