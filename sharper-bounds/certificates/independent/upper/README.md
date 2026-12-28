# Second check of the upper bound

[check_upper.py](check_upper.py) checks the data of the bound $c\le 0.44326$ a second time. The AI agent that reviewed the proof wrote it from the text of the proof and the data file, before reading [verify.py](../../upper/verify.py). Its comments and messages were translated into English for this repository, and it now refuses to run with `python -O`. The calculations were not changed.

It needs Python 3.10 or later and the standard library. The checks are `assert` statements, so it does not run with `-O` or with `PYTHONOPTIMIZE`.

Run from the root of the repository.

```sh
cd sharper-bounds/certificates/independent/upper
python3 check_upper.py ../../upper/schedule.json
```

## Expected output

```text
cost 574459852115176057205509655899/1296000000000000000000000000000 0.4432560587308457
F(1) 0.9999999996417698 rules {'lat': 2214, 'sq': 2235, 'pt': 41461} total 45910
phases 195 entries 868 endpoints 7558 least slack in F 2.018194385121316e-13 tight 874
slack in the rates, min/max 2.5109627736312417e-11 5.770095846119441e-07
ACCEPTED <= 0.44326
```

The program also prints its running time in seconds, about 17 minutes on our machine. The cost is the same fraction that `verify.py` gives. If a condition fails, the program stops with an error.

## Differences from verify.py

| Topic | verify.py | check_upper.py |
|---|---|---|
| Logarithms | a table built from a series, with integers | the `ln` function of the `decimal` module with 50 digits, rounded outwards |
| Domains before and after a point | the table in the proof of Lemma 10 | derived from (39) |
| Entropy of the visible labels | goes through the graph recursively | one layer of histories at a time |
| Schedule | integers with a common denominator | fractions |
