# A second check of the boundary terms

Run both commands from the repository root.

~~~sh
python3 -I -B boundary/independent/trees.py
python3 -I -B boundary/independent/check.py
~~~

The inputs are the trees and digits in [data.json](../data.json), the
parameters in the [note](../article.md) and four earlier profile tables.
Both programs use the Python standard library. The first compiles
[additive.cpp](additive.cpp) with a C++17 compiler.

## The mark cells

[trees.py](trees.py) uses the tree reader, analytic tests, meshes and
integral tables of the [second checker for Sharper bounds](../../sharper-bounds/certificates/independent/widening/README.md).
It assigns digits on the face and then in the box, before grouping the
leaves by mesh. It checks that every numerical leaf gets exactly one
digit and that the digit counts agree with Section 5. The C++ driver
uses the two density endpoints, the lower energy field and the upper
density sum from that checker. It computes a fresh score for the additive
test. The earlier score sums play no role.

The error bounds for the fields, cell masses and density sum in the
linked analysis apply unchanged. We assume IEEE binary64 with rounding
to nearest and gradual underflow, without fast math. The driver disables
contraction and checks the rounding mode. The unit roundoff is $2^{-53}$.
Here are the additional bounds needed for the score.

1. With $P=2^{26}$, the minimum of the four signed bilinear numerators
   lies in $[-P^2,P^2]$. Use the upper corner for $d$ if that minimum
   is negative and the lower corner otherwise. Both numerators are
   exact signed 64-bit integers and division by $2^{52}$ is exact in
   binary64. After multiplying the factors, move one double towards
   negative infinity. Do this again after multiplication by the
   nonnegative digit divided by four. Exact zeros can be kept. This
   gives a lower bound $c$ for the correction, of either sign.
2. For each density endpoint $r$, round $\max(0,r-c)$ upwards with
   the factor $1+2^{-40}$ to get $z$. This covers rounding in the
   subtraction and in the multiplication itself. The factor
   $1-2^{-40}$ applied to the converted constants $m_*,a$ likewise
   makes the products with $r$ and the lower energy field lower bounds.
   Write $E$ for the latter product. The maximum in Section 5 is
   nondecreasing in $z$ and nonincreasing in $E$. Compare these two
   doubles exactly. If $z\ge E$, use $z-E/2$, which is at least $z/2$.
   This includes $E=0$. Otherwise use $z^2/(2E)$. Multiplication by
   $1+2^{-40}$ covers the rounding of either formula and the final
   multiplication. Subtract this upper bound from the lower product
   for $m_*r$.
3. Nonzero corrections have magnitude above $2^{-107}$, from the two
   denominators $2^{52}$ and the factor $1/4$. Nonzero density endpoints
   exceed $2^{-205}$ by the earlier analysis. Cancellation between
   nearby doubles can cost at most 53 bits of absolute scale relative
   to the larger operand, so nonzero $z$ exceeds $2^{-260}$. The
   energy satisfies $E<2^{20}$ by the cap 48, the four factors bounded
   by 66 and $a\le66/5$. Hence a nonzero quadratic penalty exceeds
   $2^{-550}$. These bounds leave ample room for the score subtraction,
   the mass factor (above $2^{-53}$) and the final differences.
4. Take the smaller score and multiply by the lower mass for a positive
   score and the upper mass otherwise. With separate sums of positive
   and negative magnitudes, the last rounding of the score, multiplication
   and at most $768^2$ additions change each magnitude by less than
   $2^{-33}$ relatively, since $(1-2^{-53})^{-589830}<1+2^{-33}$.
   Subtracting $2^{-30}$ times their sum from their difference covers
   these errors and the final roundings.

Python checks strict positivity on every leaf and takes ratios of the
returned doubles as exact fractions. The least ratios, multiplied by
$2^{25}$ and rounded down, are 429 on the face and 340 in the box.
The two implementations enclose the fields and the correction differently.

## The 65 rows

[check.py](check.py) checks the two tails for the new mean constant,
using the previously published [second grid](../../mean/independent/quadrature.py)
bound $0.392373761$ in between. It brackets the alternating series by
partial sums through terms 24 and 25. For the next 19 rows it uses the
[separate profile calculation](../../logarithm/independent/check.py).

For each scaled row the program restricts the degree-five Bernstein
polynomial to $[(1-t)/2,(1+t)/2]$ by subdivision. Multiplication by
$z^2$ moves coefficient $i$ to $i+2$ with factor $(i+1)(i+2)/42$.
The program verifies monotonicity and positive second differences
on both halves, then bisects 28 times using the endpoint slopes of
the two children. The final 15 rows are rational.

It integrates $K$ directly with integer root enclosures for the powers
and a 99-term lower sum for $\ln 2$. The endpoint is
$720490720588975737/729092000000000000$. The lower bound times $10^{20}$
rounded down is $39683722243380076317$. See the [guide](../README.md)
for dependencies and the scope of these checks.
