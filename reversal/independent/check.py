"""Read the printed table, reconstruct the weights and integrate K directly."""
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from math import comb, ceil
import json
import runpy

ROOT = Path(__file__).resolve().parents[2]
TP = ROOT / 'thirds'
SCALE = 10**32


def require(test):
    if not test:
        raise ArithmeticError("reversal check failed")


def read(name, digest):
    data = (TP / name).read_bytes()
    require(sha256(data).hexdigest() == digest)
    return data.decode('utf-8')


def new_rows():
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
        D = Q(0)
        for _, b, *_, z in parts:
            total = Q(0)
            for a, upper, length, gamma, theta, mass, _ in parts:
                omega = a*(1-upper)/(a+2*b*(1-a))
                excess = x-1+z + (1-a)*(mass+length*(m-z))
                excess -= omega*(length*gamma+theta*mass)
                trace = max(0, excess)*b/(a+b-a*b)
                total += (upper-a)*ceil(10**12*trace)
            D = max(D, total/10**12)
        gap = min(1-y, 1-x-max(D/6560, (x-shift)/27999))
        require(0 < gap < m)
        weight = 12*R/(6+23*R)
        scale = 1/(1+gap*weight)
        print('profile', int(tag), D, gap, R)
        yield 1-beta*scale-gap*scale, 0, printed*scale/10**14


def bernstein(coeff, x):
    n = len(coeff)-1
    return sum(c*comb(n,i)*x**i*(1-x)**(n-i) for i,c in enumerate(coeff))


def maximum(t, q, coefficients):
    # Intersect two upper tangents to the concave function qz-G(z).
    diff = [5*(v-u) for u,v in zip(coefficients, coefficients[1:])]
    def tangent(z):
        y = (1-t)/2+t*z
        g = bernstein(coefficients,y)/10**5
        dg = bernstein(diff,y)/10**5
        return q*z-z*z*g, q-2*z*g-z*z*t*dg
    left, right = Q(0), Q(1)
    for _ in range(32):
        mid = (left+right)/2
        if tangent(mid)[1] > 0:
            left = mid
        else:
            right = mid
    a, b = tangent(left)
    c, d = tangent(right)
    require(b > 0 >= d)
    point = (c-a+left*b-right*d)/(b-d)
    require(left <= point <= right)
    return a+(point-left)*b


def remaining(data):
    Z, alpha, den = Q(329,200), Q(173,200), Q(2003,2000)
    for t,q,f in zip(data['TS'], data['STEP'], data['CORNER']):
        require(0 < t <= 1 and 0 < min(q,f) <= max(q,f) < alpha)
        a = maximum(t,q,[12427,12427,60201,60201,60201,86500])
        b = maximum(t,q,[12427,12427,35973,63632,63632,86500])
        require(min(a,b) >= 0)
        cost = t*(a+(Z-1)*b+Z*f*f/(4*alpha))/(2*den)
        yield (Q(2479,10000)/t+den-1)/den, t*(alpha-(q+f)/2)/den, Q(ceil(cost*10**14),10**14)
    for m,x in zip(data['MS'],data['XS']):
        require(Q(1,40) <= m <= 1 and 0 <= 2*x < 1)
        slope = Q(33,100)/m
        yield m, slope*(1-2*x), Z*slope*x*x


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
    require(Q(98823, 100000) < end < Q(98824, 100000))
    return (area+(1-end)*knots[-1]*low)/K


def main():
    raw = (ROOT / 'reversal/data.json').read_bytes()
    require(sha256(raw).hexdigest() == '76c20225bfaa7cc3beab62154e0a44772a076fd38e994e690a70020fb2f22139')
    data = {k:[Q(v,10**6) for v in column] for k,column in json.loads(raw).items()}
    require([len(data[k]) for k in ('KNOTS','TS','STEP','CORNER','MS','XS')] == [102,35,35,35,44,44])
    rows = list(new_rows())+list(remaining(data))
    for j,row in enumerate(rows,1):
        print('row', j, *row)
    result = evaluate(rows, data['KNOTS'])
    print('lower x 10^20', result*10**20//1)
    require(result >= Q(4008722360605174,10**16))


if __name__ == '__main__':
    main()
