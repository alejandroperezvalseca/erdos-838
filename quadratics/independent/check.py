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
    require(sha256(raw).hexdigest() == '4b3b8b2b2639a5f65f5b31d9597db4410d0bf89fd7f98c4828103bf971cd8a0a')
    knots = json.loads(raw)['KNOTS']
    quad = runpy.run_path(str(here/'independent/quadrature.py'))
    rows = []
    for m, cost, _ in quad['inputs']():
        print('calibration', m, cost)
        rows.append((m, 0, Q(cost,10**14)))
    require(len(rows) == 13)
    rows.extend(BOUNDARY['boundary_rows']())
    nodes = [Q(n, 10**6) for n in knots]
    require(len(rows)+1 == len(nodes) == 43)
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
    require(end == Q(216128268669975133, 218727600000000000) < 1)
    bound = (area+(1-end)*nodes[-1]*low)/K
    print('endpoint', end, 'lower x 10^20', bound*10**20//1)
    require(bound >= Q(3986897018363723, 10**16) > Q(39868, 100000))


if __name__ == '__main__':
    main()
