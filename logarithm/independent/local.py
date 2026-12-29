"""Run the independent Sharper bounds checker on the two new tables."""
from fractions import Fraction as Q
import hashlib
from pathlib import Path
import runpy
import tempfile

DATA = Path(__file__).resolve().parents[1]
CHECKER = DATA.parent / 'sharper-bounds/certificates/independent/lower/check_growth.py'
SPECS = [
    ('row55.json', Q(31001, 20000), Q(27055435027660137, 5*10**17),
     Q(11, 20), Q(1, 20000), [(0, 1, Q(1)), (1, 1, Q(1)), (0, 2, Q(2, 5))]),
    ('row25.json', Q(25001, 20000), Q(396037302658244707, 3*10**18),
     Q(1, 4), Q(1, 20000), [(0, 1, Q(0)), (0, 2, Q(0)), (1, 2, Q(0))]),
]
DIGESTS = {
    'row55.json': 'dc898c9f5322387853ea1c09c61114479c326b21a8712e7ac06653652670015c',
    'row25.json': '678ba369a23faa6b71acefbd879a8896aa43a5ee8c75398c8a6c8341a3898d3f',
}


def main():
    for name, digest in DIGESTS.items():
        if hashlib.sha256((DATA / name).read_bytes()).hexdigest() != digest:
            raise ValueError(f'Unexpected data in {name}')
    checker = runpy.run_path(str(CHECKER))
    with tempfile.TemporaryDirectory() as work:
        binary = checker['compile_loop'](work)
        for spec in SPECS:
            checker['check_row'](DATA, spec, binary, work)
    print('Independent check of (32) passed for both new tables.')


if __name__ == '__main__':
    main()
