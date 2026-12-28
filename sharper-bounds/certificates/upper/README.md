# Certificate of the upper bound

The bound $c\le 0.44326$ (Theorem 2 of the [article](../../sharper-bounds.pdf)) rests on one data file. [verify.py](verify.py) checks it with integers and fractions and rounds every logarithm in the safe direction. It needs Python 3.9 or later and the standard library.

| File | Contents |
|---|---|
| [schedule.json](schedule.json) | 195 phases, their claimed rates and a schedule of 868 entries |
| [verify.py](verify.py) | checks the rules, the flows, the rates and the schedule, and computes the cost |

## Expected output

Run from the root of the repository.

`python3 sharper-bounds/certificates/upper/verify.py`

```text
195 phases, 45910 rules, 868 intervals, 7558 endpoints
F(1) = 143999999948414842145134343789/144000000000000000000000000000
Cost = 574459852115176057205509655899/1296000000000000000000000000000
Upper bound verified: 22163/50000
```

The cost is the value of (48) and is less than $0.443256058731$. The last line is the bound of Theorem 2, since $22163/50000=0.44326$. The program took about 45 seconds on our machine. It stops with an error if a check fails.

The program first compares the SHA-256 digest of the data file with

```text
1dc25413db1069a87443d699677ba9f381c3eb61c9f9eb886b8dd4cd301c432e
```

This only identifies the file. The function `verify` checks the mathematical conditions and does not use the digest.

## Format of the data

The file contains only integers and nested lists. Section 16.1 of the article describes it. The program also sets limits on some sizes, for instance $R\le 200$, that the article does not mention. The proof does not need them.
