"""Rebuild the rounded coefficients and integrate K directly."""
from fractions import Fraction as Q
from pathlib import Path
import runpy

ROOT = Path(__file__).resolve().parents[2]
BOUNDARY = runpy.run_path(str(ROOT/'boundary/independent/check.py'))
PREVIOUS = BOUNDARY['PREVIOUS']
require = PREVIOUS['require']

def main():
    from hashlib import sha256
    import json
    here = Path(__file__).resolve().parents[1]
    raw = (here/'data.json').read_bytes()
    require(sha256(raw).hexdigest() == '97aac6326c47c40ec31a145c12754278c4ccc57a8c55e7ab2a3a127e7f5ca364')
    knots = json.loads(raw)['KNOTS']
    quad = runpy.run_path(str(here/'independent/quadrature.py'))
    rows = []
    for m, cost, _ in quad['inputs']():
        print('calibration', m, cost)
        rows.append((m, 0, Q(cost,10**14)))
    require(len(rows) == 22)
    import io, contextlib
    widening = BOUNDARY['boundary_rows']()
    with contextlib.redirect_stdout(io.StringIO()):
        next(widening)
        next(widening)
    rows.extend(widening)
    nodes = [Q(n, 10**6) for n in knots]
    require(len(rows)+1 == len(nodes) == 50)
    ln2 = sum(Q(1, j*2**j) for j in range(1, 100))
    end = nodes[0]
    area = end**2/3
    low = high = K = Q(1)
    for (m, a, sigma), x, y in zip(rows, nodes, nodes[1:]):
        require(0 < x < y <= 2*x and m > 0 and a >= 0 and sigma >= 0)
        L, U = PREVIOUS['PROFILE']['root_bounds'](y/x, m)
        require(1 < L <= U)
        end += (1+a)*(y-x)
        area += low*(1+a)*(y*y*L-x*x)/(2+m)
        K += high*(1+sigma/(m*ln2))*(U-1)
        low *= L
        high *= U
    require(end == Q(2161468527478859723, 2187276000000000000) < 1)
    bound = (area+(1-end)*nodes[-1]*low)/K
    print('endpoint', end, 'lower x 10^20', bound*10**20//1)
    require(bound >= Q(4001976159357835, 10**16) > Q(2, 5))


if __name__ == '__main__':
    main()
