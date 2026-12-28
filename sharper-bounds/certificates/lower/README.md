# Certificate of Lemma 6

Lemma 6 of the [article](../../sharper-bounds.pdf) has four rows. Section 7 proves the first, $(2,0)$, analytically. [verify.py](verify.py) uses the three data files to check (32) for the rows with $\sigma>0$. It then evaluates the bound $0.391426$ obtained in version 2.0.0 using all four rows. The [widening certificate](../widening/README.md) covers the two additional rows in (36a) and the evaluation of Theorem 1 in version 2.1.0.

`verify.py` needs Python 3.10 or later and a C++17 compiler that supports `__int128`. The default compiler is `c++`. Set `CXX` to use another one.

| File | Contents |
|---|---|
| [row70.json](row70.json) | data for $m=7/10$, that is $\theta=34001/20000$ |
| [row40.json](row40.json) | data for $m=2/5$, that is $\theta=28001/20000$ |
| [row10.json](row10.json) | data for $m=1/10$, that is $\theta=22001/20000$ |
| [verify.py](verify.py) | builds the tables with integers and fractions and evaluates the bound of version 2.0.0 |
| [pairs.cpp](pairs.cpp) | checks all pairs of coefficients with 128-bit integers. `verify.py` compiles and runs it |

## Expected output

Run from the root of the repository.

`python3 sharper-bounds/certificates/lower/verify.py`

```text
row70.json   theta=34001/20000   sigma=77950485925286167/3000000000000000000
  329452500 ordinary pairs, 115622250 crossing pairs (two tests each)
row40.json   theta=28001/20000   sigma=5331998405564551/60000000000000000
  173928750 ordinary pairs, 66894750 crossing pairs (two tests each)
row10.json   theta=22001/20000   sigma=183741979280013399/1000000000000000000
  148907950 ordinary pairs, 66894750 crossing pairs (two tests each)
Lower enclosure in units of 10^(-13): 3914261763380
```

The last line is the bound of version 2.0.0, $c\ge 0.3914261763380$. The program took about a minute on our machine. It stops with an error if a check fails.

## Format of the data

Section 9.1 of the article describes every field. All numbers are integers or strings with a rational number or a finite decimal, which are read exactly.
