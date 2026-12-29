"""Check the additive test using the independent fields of Sharper bounds."""
from array import array
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import runpy
import struct
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
BASE = HERE.parents[1] / 'sharper-bounds/certificates/independent/widening'
SB = runpy.run_path(str(BASE / 'check_widening.py'))
EXPECTED = {
    'face': (2705, 74, 33678272, [2098, 145, 113, 159, 190]),
    'box': (14296, 225, 218736192, [3518, 1032, 1141, 2109, 6496]),
}


def require(ok):
    if not ok:
        raise ValueError('Additive test failed')


def inputs():
    raw = (HERE.parent / 'data.json').read_bytes()
    require(hashlib.sha256(raw).hexdigest() ==
            'ec71d97f783f735526ce8de27dead157d2595bbb0c180b3badd1743539ac8383')
    data = json.loads(raw)
    require(set(data) == {'face', 'box', 'rows', 'face_factor', 'corr'})
    require(data['rows'] == [[1, 40, 66, 5]] and data['face_factor'] == [49, 50])
    require(isinstance(data['corr'], str) and set(data['corr']) <= set('01234'))
    groups = {}
    digits = iter(data['corr'])
    for name in ('face', 'box'):
        leaves, analytic = SB['read_tree'](name, data[name])
        counts = [0]*5
        cells = 0
        for symbol, box, _ in leaves:
            n = SB['MESHES'][symbol]
            cells += n*n
            digit = int(next(digits))
            counts[digit] += 1
            g, s = box[:2]
            t = box[2] if name == 'box' else (0, -1)
            groups.setdefault(n, []).append((name, (*g, *s, *t, digit)))
        require((len(leaves), analytic, cells, counts) == EXPECTED[name])
    require(next(digits, None) is None)
    return groups


def write_input(f, groups):
    lower, ln, err = SB['lower'], SB['ln_int'], SB['ERR']
    p = SB['nodes'](256)[1:]
    f.write(struct.pack('=d', lower(SB['LN2']-err)))
    array('q', p[:-1]).tofile(f)
    array('d', (lower(ln(b)-ln(a)-2*err) for a, b in zip(p, p[1:]))).tofile(f)
    f.write(struct.pack('=q', len(groups)))
    for n, jobs in groups.items():
        f.write(struct.pack('=q', n))
        z, H, lo, hi = SB['mesh_tables'](n)
        array('q', z).tofile(f)
        for block in (H, lo, hi):
            block.tofile(f)
        f.write(struct.pack('=q', len(jobs)))
        for _, box in jobs:
            f.write(struct.pack('=7q', *box))


def main():
    groups = inputs()
    with tempfile.TemporaryDirectory() as work, tempfile.TemporaryFile() as f:
        exe = Path(work)/'additive'
        subprocess.run([os.environ.get('CXX', 'c++'), '-O3', '-std=c++17',
                        '-ffp-contract=off', HERE/'additive.cpp', '-o', exe], check=True)
        write_input(f, groups)
        f.seek(0)
        raw = subprocess.check_output([exe], stdin=f)
    order = [name for jobs in groups.values() for name, _ in jobs]
    require(len(raw) == 16*len(order))
    margins = {name: [] for name in EXPECTED}
    for name, (x, y) in zip(order, struct.iter_unpack('=2d', raw)):
        require(0 < x < 3 and 0 < y < 3)
        margins[name].append(Fraction(x)/Fraction(y))
    for name, counts in EXPECTED.items():
        require(len(margins[name]) == counts[0])
        print(name, *counts, 'least margin x 2^25', min(margins[name])*2**25//1)


if __name__ == '__main__':
    main()
