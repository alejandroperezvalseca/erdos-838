"""Reconstruct section costs using rational tangents and integrate K directly."""
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from math import ceil
import json
import runpy

ROOT = Path(__file__).resolve().parents[2]


def require(test):
    if not test:
        raise ArithmeticError("section cost check failed")


TP = ROOT / 'thirds'


def read(name, digest):
    data = (TP / name).read_bytes()
    require(sha256(data).hexdigest() == digest)
    return data.decode('utf-8')


def new_rows():
    folder = ROOT / 'entrance'
    def read_gains(path):
        result = [tuple(map(int,line.split())) for line in path.read_text().splitlines()]
        require(len(result)==22)
        return result
    require(sha256((folder / 'gains.txt').read_bytes()).hexdigest() ==
            'd279696f1508c3dae1a46093cbc91f8abdd65a8715be0b6509b6b07bd53ff5d5')
    require(sha256((folder / 'independent/gains.txt').read_bytes()).hexdigest() ==
            'f923d7685ce815dfbc6436dfc587a075ffb0126e00b7a76fc6d57c3d1a7f74cc')
    claimed = []
    for line in (folder / 'gains.txt').read_text().splitlines():
        words = line.split()
        require(words[::2] == ['tail','beta','gain','node','k'])
        claimed.append(tuple(int(words[k]) for k in (3,5,1)))
    require(len(claimed)==22)
    checked = read_gains(folder / 'independent/gains.txt')
    article = read('article.md', '990c6e9d4fd16c049f336511930621a367bdfc0c22bfef974d9367cb05aac459')
    table = [line.strip('|').split('|') for line in article.splitlines()
             if line.startswith('| ') and line.split('|')[1].strip().isdigit()]
    require(len(table) == 22)
    read("independent/quadrature.py", "3e7b36e099eeca4f6252ce4af254527752b1c56ea44a7c5e3afc416624d72611")
    quad = runpy.run_path(str(TP / 'independent/quadrature.py'))
    controls = list(quad['inputs']())
    require(len(controls) == 22)
    for j, (line, (m, cost, ends)) in enumerate(zip(table, controls), 1):
        tag, printed, x, node, y = map(Q, line)
        beta = 1-m
        require(tag == 3*j == beta*100 and cost == printed and len(ends) == 110)
        require(0 <= node <= 2**20 and beta < x <= Q(999825, 10**6) and 0 <= y < 1)
        parts = []
        for left, right in zip(ends[::2], ends[1::2]):
            a, b = Q(left[1], quad['P']), Q(right[1], quad['P'])
            alpha, length, gamma, theta, u, v = (Q(z, quad['R']) for z in left[2:])
            mass = alpha*length*((1-u-v)/2 + u/6 + v/3)
            z = min(m, alpha*(1+theta)-beta+gamma)
            parts.append((a, b, length, gamma, theta, mass, z))
        R = max(row[2] for row in parts)
        shift = beta-max((1-a)*mass for a, _, _, _, _, mass, _ in parts)
        require(0 < R <= 1 and 0 <= shift <= beta)
        index, gain, tail = claimed[j-1]
        key, bound, limit = checked[j-1]
        require(key == index == tag and 0 <= gain <= bound and 0 <= tail <= limit)
        x -= Q(gain,10**8)
        y -= Q(tail,10**8)
        require(shift < x)
        gap = 1-max(y, x+(x-shift)/6560)
        require(0 < gap < m)
        weight = 12*R/(6+23*R)
        scale = 1/(1+gap*weight)
        print('profile', int(tag), gap, R)
        yield 1-beta*scale-gap*scale, 0, printed*scale/10**14


def evaluate(rows, knots, aux):
    logarithm, powers = aux["logarithm"], aux["powers"]
    require(len(rows) == 101 and len(knots) == 102)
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
    print('endpoint', end)
    require(Q(98822, 100000) < end < Q(98823, 100000))
    return (area+(1-end)*knots[-1]*low)/K


def main():
    previous = ROOT / 'reversal/independent/check.py'
    require(sha256(previous.read_bytes()).hexdigest() == '02c67038db069f3f243869bbfb89487eeb50a4e077b180273ad6f160b596f037')
    aux = runpy.run_path(str(previous))
    data = (ROOT / 'entrance/data.json').read_bytes()
    require(sha256(data).hexdigest() == '8c8996cc979f8e57fdd6403263a3cd862632fc63e987422be4a230389ac09448')
    columns = {k:[Q(v,10**(8 if k=='U8' else 6)) for v in column]
               for k, column in json.loads(data).items()}
    require([len(columns[k]) for k in ('KNOTS','TS','MS','STEP','CORNER','U8')]
            == [102,35,44,79,79,79])
    rows = list(new_rows())
    alpha, zeta = Q(173,200), Q(329,200)
    coeffs = ([12427,12427,60201,60201,60201,86500],
              [12427,12427,35973,63632,63632,86500])
    for i, (q,r,u) in enumerate(zip(columns['STEP'],columns['CORNER'],columns['U8'])):
        require(0 < min(q,r) <= max(q,r) < alpha and u > 0)
        if i < 35:
            t = columns['TS'][i]
            require(0 < t <= 1)
            b = 2000*t/2003
            m = (Q(2479,5)/t+3)/2003
            def support(y):
                return max(aux['maximum'](t,y,c) for c in coeffs)
        else:
            m = columns['MS'][i-35]
            require(Q(1,40) <= m <= 1)
            b = Q(33,100)/(m*alpha)
            def support(y):
                return y*y/(4*alpha)
        p = support(q)
        require(p > 0 and support(q+u) <= u)
        a = b*(2*alpha-q-r)/2
        cost = b*(zeta*r*r/(8*alpha)+alpha*p*u/(r*r))
        rows.append((m,a,Q(ceil(10**14*cost),10**14)))
    for j,row in enumerate(rows,1):
        print('row', j, *row)
    result = evaluate(rows,columns['KNOTS'],aux)
    print('lower x 10^20', result*10**20//1)
    require(result >= Q(4010393296125924,10**16))


if __name__ == '__main__':
    main()
