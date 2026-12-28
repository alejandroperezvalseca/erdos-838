# Certificate for the widening of corridors

Section 10 of the [article](../../sharper-bounds.pdf) proves $c>0.393634$ (Theorem 1). Up to $d_0$ the proof uses the first row of Lemma 6, $(2,0)$, proved analytically in Section 7. On $[d_0,e_0]$ it uses five rows that require finite checks. The [Lemma 6 certificate](../lower/README.md) covers the three with $\sigma>0$. The other two are given in (36a). The programs here check the finite part of the proof of those two rows and evaluate the final bound.

| File | Contents |
|---|---|
| [data.json](data.json) | the two rows and two subdivision trees, for the domains called face and box in Section 10.7 |
| [verify.py](verify.py) | reads the data strictly, then compiles and runs `check.cpp` |
| [check.cpp](check.cpp) | checks every leaf of the two trees with integers, as described in Sections 10.8 and 10.9 |
| [evaluate.py](evaluate.py) | evaluates (36) with fractions, as described in Section 10.10. It takes the five rows as given |

`verify.py` needs Python 3 and a C++17 compiler that supports `__int128`, available as `c++`. `evaluate.py` needs only Python 3.

The [independent checker](../independent/widening/README.md) uses the same data and a different arithmetic implementation.

## Expected output

Run from the root of the repository.

`python3 -I -B sharper-bounds/certificates/widening/verify.py`

```text
face leaves 2687 analytic 74 cells 27650304 margin/norm 779 / 33554432
box leaves 14030 analytic 225 cells 175669568 margin/norm 802 / 33554432
checked both rows, m=1/5 a=7/4 and m=3/10 a=11/10
```

It took about 25 seconds on our machine.

`python3 -I -B sharper-bounds/certificates/widening/evaluate.py`

```text
e 184221829/200000000 lower floor at 1e-17 39363417438817179 bound > 39363417438817/100000000000000
```

It took a second or two. Both programs stop with an error if a check fails.

The SHA-256 digest of `data.json` is

```text
a5505e28f24a3908785cd07ecda6842080eae1097a78ee4869edad64acaa01af
```

`verify.py` does not test this digest. It checks the inequalities for whatever trees the file contains.
