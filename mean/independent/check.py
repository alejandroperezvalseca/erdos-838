"""Check the new series coefficients, then integrate K directly."""
from fractions import Fraction as Q
from pathlib import Path
import runpy

ROOT = Path(__file__).resolve().parents[2]
PREVIOUS = runpy.run_path(str(ROOT/'logarithm/independent/check.py'))
require = PREVIOUS['require']
KNOTS = [
    54797, 96429, 126848, 153048, 177050, 199864, 222000, 243838, 265663,
    287660, 310012, 332922, 356545, 381028, 406565, 433348, 461575, 472193,
    482237, 520446, 551580, 570788, 583962, 599415, 608840, 615687, 626510,
    639966, 652533, 663941, 669986, 676429, 680231, 688012, 698821, 706592,
    715801, 723577, 725652, 726670, 805489, 822269,
]
EXPECTED = [
    1750614858, 7183696302, 16592746761, 30303275858, 48677280428,
    72118497655, 101078591359, 136064470406, 177646988142, 226471336182,
    283269529692, 348875491111, 424243384369, 510470045106, 608822612658,
    720772823263, 848039909697,
]


def moment_rows():
    for j, target in enumerate(EXPECTED, 1):
        z = Q(5*j, 605-16*j)
        den = 1+Q(16, 5)*z
        beta = Q(121, 100)*z/den
        require(beta == Q(j, 100) and 0 < z <= 1)
        # Consecutive partial sums bound the alternating series.
        term = total = z*z/4
        for i in range(3, 26):
            term *= -z*(i-1)/(i*i)
            total += term
        require(target-1 < total*10**14/den < (total-term)*10**14/den <= target)
        print('moment', beta, z, target)
        yield 1-beta, 0, Q(target, 10**14)


def main():
    rows = [*moment_rows(), *PREVIOUS['profile_rows'](),
            (Q(2494, 10015), Q(1730, 2003), 0), (Q(1, 5), Q(7, 4), 0)]
    nodes = [Q(n, 10**6) for n in KNOTS]
    require(len(rows)+1 == len(nodes) == 42)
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
    require(end == Q(460544943, 500750000) < 1)
    bound = (area+(1-end)*nodes[-1]*low)/K
    print('endpoint', end, 'lower x 10^20', bound*10**20//1)
    require(bound*10**20//1 == 39611369136177943618)
    require(bound >= Q(3961136913617790, 10**16) > Q(39611, 100000))


if __name__ == '__main__':
    main()
