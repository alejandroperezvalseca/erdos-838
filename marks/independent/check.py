"""Integrate the exponential remainder as a polynomial, then integrate K."""
from fractions import Fraction as Q
from pathlib import Path
import runpy

ROOT = Path(__file__).resolve().parents[2]
BOUNDARY = runpy.run_path(str(ROOT/'boundary/independent/check.py'))
PREVIOUS = BOUNDARY['PREVIOUS']
require = PREVIOUS['require']
KNOTS = [
    52563, 92228, 120837, 145170, 167213, 187873, 207656, 226890,
    245805, 264582, 283358, 302248, 321348, 340778, 360608, 380947,
    401876, 423495, 445904, 469212, 493541, 508765, 519675, 551583,
    570874, 584314, 598545, 610632, 615866, 626639, 640520, 652944,
    662388, 670279, 679435, 680574, 687511, 702516, 704453, 709280,
    712367, 719742, 726497, 732607, 738142, 743162, 747771, 754321,
    760987, 767728, 774519, 781363, 788311, 795460, 796175, 798733,
    801219, 803605, 805882, 808041, 810072, 811963, 813704, 815282,
    816685, 817896, 818902, 819488, 820504,
]
EXPECTED = [
    1607925156, 6564519463, 15081591385, 27389162716,
    43737465134, 64399204654, 89672136782, 119882003119,
    155385889848, 196576080349, 243884488572, 297787777618,
    358813289845, 427545942106, 504636273657, 590809876970,
    686878495432, 793753140257, 912459666088, 1044157356888,
    1190161218728,
]


def moment_rows():
    for j, target in enumerate(EXPECTED, 1):
        beta = Q(j, 100)
        z = Q(25*j, 2650-58*j)
        den = 1+Q(58, 25)*z
        require(0 < z <= 1 and Q(53, 50)*z == den*beta)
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


def main():
    profiles = PREVIOUS['PROFILES']
    profiles[70] = profiles[70][1:]
    profiles[25] = profiles[25][:4]
    require([[i for i, _ in profiles[tag]] for tag in (70, 55, 40, 25)] ==
            [[3, 2], [12, 10, 8, 6, 5], [12, 10, 8, 6, 5, 4, 3], [16, 12, 10, 8]])
    rows = [*moment_rows(), *PREVIOUS['profile_rows'](), *BOUNDARY['boundary_rows']()]
    nodes = [Q(n, 10**6) for n in KNOTS]
    require(len(rows)+1 == len(nodes) == 69)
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
    require(end == Q(308780633120584811, 312468000000000000) < 1)
    bound = (area+(1-end)*nodes[-1]*low)/K
    print('endpoint', end, 'lower x 10^20', bound*10**20//1)
    require(bound*10**20//1 == 39705321363118230788)
    require(bound >= Q(3970532136311814, 10**16) > Q(39705, 100000))


if __name__ == '__main__':
    main()
