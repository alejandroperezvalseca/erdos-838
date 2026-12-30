"""Read the printed table, reconstruct the weights and integrate K directly."""
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
import contextlib
import io
import json
import runpy

ROOT = Path(__file__).resolve().parents[2]
TP = ROOT / 'thirds'
SCALE = 10**32


def require(test):
    if not test:
        raise ArithmeticError("margin check failed")


def read(name, digest):
    data = (TP / name).read_bytes()
    require(sha256(data).hexdigest() == digest)
    return data.decode('utf-8')


def new_rows():
    article = read('article.md', '990c6e9d4fd16c049f336511930621a367bdfc0c22bfef974d9367cb05aac459')
    table = [line.strip('|').split('|') for line in article.splitlines()
             if line.startswith('| ') and line.split('|')[1].strip().isdigit()]
    require(len(table) == 22)
    quad = runpy.run_path(str(TP / 'independent/quadrature.py'))
    controls = list(quad['inputs']())
    require(len(controls) == 22)
    for j, (line, (m, cost, ends)) in enumerate(zip(table, controls), 1):
        tag, printed, x, node, y = map(Q, line)
        beta = 1-m
        require(tag == 3*j == beta*100 and cost == printed and len(ends) == 110)
        require(0 <= node <= 2**20 and beta < x <= Q(999825, 10**6) and 0 <= y < 1)
        # Integrate the three ramps separately at the left endpoint of each piece.
        residual = []
        for i, q, a, length, _, _, u, v in ends[::2]:
            require(q == quad['CUT'][i])
            a, length, u, v = (Q(z, quad['R']) for z in (a, length, u, v))
            mass = a*length*((1-u-v)/2 + u/6 + v/3)
            residual.append(beta - (1-Q(q, quad['P']))*mass)
        simple, sharp = max(Q(0), beta-Q(1, 4)), min(residual)
        require(0 <= simple <= sharp <= beta)
        pair = []
        for shift in (simple, sharp):
            delta = min(1-y, 1-x-(x-shift)/6560)
            require(0 < delta < 2*m)
            weight = 1/(1+delta/2)
            pair.append(((1+m)*weight-1, 0, printed*weight/10**14))
        print('row', int(tag), 'shift', sharp, 'm', pair[1][0], 'sigma', pair[1][2])
        yield pair


def logarithm(x):
    # log(x) = 2 atanh(z). Bound the omitted terms by a geometric series.
    require(1 <= x <= 2)
    z = (x-1)/(x+1)
    partial = 2*sum(z**i/i for i in range(1, 81, 2))
    return partial, partial + 2*z**81/(81*(1-z*z))


def powers(x, m):
    lo, hi = logarithm(x)
    a, b = Q((m*lo*SCALE)//1, SCALE), Q(-((-m*hi*SCALE)//1), SCALE)
    require(0 <= a <= b <= 1)
    # Taylor sums through degree 30, with tail at most twice term 31.
    lower = upper = Q(1)
    for n in range(30, 0, -1):
        lower = 1+a*lower/n
        upper = 1+b*upper/n
    from math import factorial
    upper += 2*b**31/factorial(31)
    return Q((lower*SCALE)//1, SCALE), Q(-((-upper*SCALE)//1), SCALE)


def evaluate(rows, knots):
    require(len(rows) == 49 and len(knots) == 50)
    ln2, _ = logarithm(Q(2))
    end = knots[0]
    area = end**2/3
    low = high = K = Q(1)
    for (m, a, sigma), x, y in zip(rows, knots, knots[1:]):
        require(0 < x < y <= 2*x and 0 < m <= 1 and a >= 0 and sigma >= 0)
        L, U = powers(y/x, m)
        require(1 < L <= U)
        end += (1+a)*(y-x)
        area += low*(1+a)*(y*y*L-x*x)/(2+m)
        K += high*(1+sigma/(m*ln2))*(U-1)
        low *= L
        high *= U
    require(end == Q(720507482334986011, 729092000000000000) < 1)
    return (area+(1-end)*knots[-1]*low)/K


def main():
    data = read('data.json', '714dbca9e560290c2648fc271d28fb63307a08acc27aca0cef079467149b1785')
    knots = [Q(n, 10**6) for n in json.loads(data)['KNOTS']]
    boundary = runpy.run_path(str(ROOT / 'boundary/independent/check.py'))
    with contextlib.redirect_stdout(io.StringIO()):
        retained = list(boundary['boundary_rows']())[2:]
    require(len(retained) == 27)
    pairs = list(new_rows())
    for i, target in enumerate((4008003873218346, 4008016101093405)):
        bound = evaluate([pair[i] for pair in pairs] + retained, knots)
        print(('table', 'profiles')[i], 'lower x 10^20', bound*10**20//1)
        require(bound >= Q(target, 10**16) > Q(501, 1250))


if __name__ == '__main__':
    main()
