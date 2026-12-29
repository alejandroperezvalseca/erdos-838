"""Integrate the exponential remainder as a polynomial, then integrate K."""
from fractions import Fraction as Q
from pathlib import Path
import runpy

ROOT = Path(__file__).resolve().parents[2]
BOUNDARY = runpy.run_path(str(ROOT/'boundary/independent/check.py'))
PREVIOUS = BOUNDARY['PREVIOUS']
require = PREVIOUS['require']
KNOTS = [
    69072, 120479, 156260, 185710, 211433, 234695, 256145, 276195,
    295139, 313164, 330417, 347020, 363049, 378578, 393670, 413213,
    428369, 443271, 457944, 472395, 486663, 500774, 514733, 528557,
    542265, 551736, 570453, 583927, 598182, 610284, 615530, 626319,
    640222, 652662, 662115, 670061, 679149, 680331, 687278, 702295,
    704241, 709071, 712159, 719543, 726302, 732418, 737956, 742981,
    747594, 754149, 760820, 767566, 774362, 781210, 788163, 795318,
    796034, 798594, 801081, 803468, 805747, 807907, 809940, 811832,
    813574, 815154, 816557, 817769, 818775, 819361, 820378,
]
EXPECTED = [
    4758439959, 18428355978, 40177520460, 69264024740,
    105024483610, 146864039346, 194247852941, 246693830651,
    303766381609, 365071039934, 430249814837, 498977156318,
    570956443432, 645916917858, 723610998268, 803811921464,
    886311664829, 970919111749, 1057458427478, 1145767617846,
    1235697247240, 1327109295716, 1419876137935, 1513879629074,
    1609010284849,
]


def moment_rows():
    for j, target in enumerate(EXPECTED, 1):
        z = Q(j, 60)
        mu = (235+8*z if j <= 15 else 231+24*z)/500
        den = 1+Q(9, 5)*z
        beta = 2*(1-mu)*z/den
        require(0 < beta < 1 and 0 < z <= Q(1, 2))
        # term is (-z v(1+v)/2)^k/k!, in increasing powers of v.
        term, total = [Q(1)], Q(0)
        for k in range(1, 26):
            term = [0]+[-z*(l+r)/(2*k)
                        for l, r in zip([0]+term, term+[0])]
            if k > 1:
                previous = total
                total += sum(c/i for i, c in enumerate(term) if i)
        require(target-1 < total*10**14/den < previous*10**14/den <= target)
        print('moment', beta, z, target)
        yield 1-beta, 0, Q(target, 10**14)


def profile_rows():
    # Keep the independent tensor construction and take only the three tables used here.
    import hashlib
    import json
    from itertools import accumulate
    for tag in (55, 40, 25):
        path = (PREVIOUS['DATA'] if tag == 40 else PREVIOUS['HERE']) / f'row{tag}.json'
        raw = path.read_bytes()
        require(hashlib.sha256(raw).hexdigest() == PREVIOUS['DIGESTS'][tag])
        m, data = Q(tag, 100), json.loads(raw)
        require(Q(data['m']) == m and Q(data['eps']) == Q(data['eta']) == Q(1, 20000))
        tables = list(PREVIOUS['PROFILE']['tensor'](data, m))
        for ell, target in PREVIOUS['PROFILES'][tag][:4 if tag == 25 else None]:
            states = [[0]*180 for _ in range(3)]
            for k, width, row in tables:
                states[k] = list(accumulate(
                    (b + width*(2000*f-ell*g) for b, (f, g) in zip(states[k], row)), max))
            bound = Q(sum(x[-1] for x in states), 3*120000000*2000*10**14)
            require(target-1 < bound*10**10 <= target)
            exponent = m + Q(1+20*ell, 20000)
            print(tag, ell, exponent, target)
            yield exponent, 0, Q(target, 10**10)


def main():
    rows = [*moment_rows(), *profile_rows(), *BOUNDARY['boundary_rows']()]
    nodes = [Q(n, 10**6) for n in KNOTS]
    require(len(rows)+1 == len(nodes) == 71)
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
    require(end == Q(10807179771286037, 10936380000000000) < 1)
    bound = (area+(1-end)*nodes[-1]*low)/K
    print('endpoint', end, 'lower x 10^20', bound*10**20//1)
    require(bound >= Q(3972461239671347, 10**16) > Q(39724, 100000))


if __name__ == '__main__':
    main()
