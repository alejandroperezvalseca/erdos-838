# Independent check of the second lower bound

These programs check the finite part of the proof that c > 0.391426. They were written from the text of the proof, Sections 7 to 10, and from the files `row70.json`, `row40.json` and `row10.json`, by an AI agent that did not see the original verifier.

They were written for version 2.0.0 of the article. `check_growth.py` verifies (32) for the three rows of Lemma 6 with $\sigma>0$. Section 7 proves the first row, $(2,0)$, analytically. `check_constant.py` evaluates the weights of version 2.0.0, which used all four rows of Lemma 6. In that version (36) and Section 10 had no widening. The [Section 10 checker](../widening/README.md) checks the two rows added in version 2.1.0 and evaluates the new bound.

They need Python 3.10 or later and a C++17 compiler. The default compiler is `c++`. Set `CXX` to use another one. No other library is used.

Run from the root of the repository.

```sh
cd sharper-bounds/certificates/independent/lower
python3 check_growth.py ../../lower     # Lemma 6
python3 check_constant.py               # Section 10 of version 2.0.0
python3 mutations.py ../../lower        # corrupted copies must be rejected
```

The argument is the directory with the three JSON files. All three programs return a nonzero exit code if anything fails.

## What is checked

For each of the three rows with $\sigma>0$, `check_growth.py` verifies the following.

* The parameters are those of Lemma 6 and Section 9.1.
* The potential Φ is continuously differentiable and satisfies the sign conditions in (28), and σ is exactly the integral of Φ(p,1,0).
* The functions Γ₀ are nonnegative.
* Inequality (32) holds on the whole domain.

For (32), the unit cube is split into 600 boxes on which all the functions are polynomials. On each pair of boxes, the difference of the two sides is expanded in the Bernstein basis, and all the coefficients must be nonnegative. The factors are computed with fractions. `block_min.cpp` adds up the products in double precision with a proved error bound, and accepts a coefficient only if it exceeds that bound. Any other coefficient would be computed exactly. With these data none is needed.

At 60 random rational points per row, the tables must also agree exactly with a separate transcription of (32), including the splines.

`check_constant.py` encloses the right side of (36) with rational arithmetic and confirms each power by comparing integers.

These programs do not check the arguments of Sections 2 to 8, which reduce the theorem to (32) and (36).

## Differences from the method in Section 9

The inequality and the subdivision are the same, so the Bernstein coefficients are the same numbers. The rest is different. Each box is treated separately, so nothing depends on sharing coefficients between neighbours. The polynomials are converted from powers to the Bernstein basis by a formula, without inverting matrices. The products are bounded in floating point instead of with 128-bit integers.

## Output

`check_growth.py` takes about five minutes on a laptop with one process:

```text
row70.json: theta = 34001/20000, sigma = 77950485925286167/3000000000000000000
  tables equal (32) at 60 random rational points (5 in boxes across u+v=1)
  149610 pairs of boxes, 1838400000 Bernstein coefficients, all >= 0
  smallest: inside 3.727e-05, across at zeta=0 1.678e-05, across at largest zeta 3.232e-05
  entries left to exact arithmetic: 0   [84 s]
row40.json: theta = 28001/20000, sigma = 5331998405564551/60000000000000000
  tables equal (32) at 60 random rational points (11 in boxes across u+v=1)
  76335 pairs of boxes, 951600000 Bernstein coefficients, all >= 0
  smallest: inside 2.819e-05, across at zeta=0 1.137e-05, across at largest zeta 3.118e-05
  entries left to exact arithmetic: 0   [98 s]
row10.json: theta = 22001/20000, sigma = 183741979280013399/1000000000000000000
  tables equal (32) at 60 random rational points (10 in boxes across u+v=1)
  67410 pairs of boxes, 862350000 Bernstein coefficients, all >= 0
  smallest: inside 6.391e-05, across at zeta=0 1.719e-06, across at largest zeta 1.181e-04
  entries left to exact arithmetic: 0   [111 s]
Lemma 6: the three certified pairs (theta, sigma) hold.
```

The three smallest values are for pairs of boxes inside u+v ≤ 1, and for the two tests on the boxes that u+v = 1 crosses.

`check_constant.py` takes two seconds:

```text
right side of (36) = 0.3914261763380792789725305300337054237493...
lower bound times 10^13, rounded down: 3914261763380
Section 10: c >= 0.3914261763380 > 0.391426, given Lemma 6 and (36).
```

`mutations.py` takes about ten minutes. It alters the data in 17 ways and the evaluation of Section 10 in 6 ways. All of them must be rejected, each change to the data for the stated reason. In seven cases only inequality (32) can detect the change. Two valid files must be accepted, one of them with the last digit of a coefficient changed. The output ends with

```text
All corruptions rejected, valid files accepted.
```
