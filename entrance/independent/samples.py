"""Generate samples at endpoints and midpoints, in units of 2^-46."""
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import runpy

file = Path(__file__).resolve().parents[2] / 'thirds/independent/quadrature.py'
if sha256(file.read_bytes()).hexdigest() != '3e7b36e099eeca4f6252ce4af254527752b1c56ea44a7c5e3afc416624d72611':
    raise ValueError('unexpected quadrature source')
q = runpy.run_path(str(file))
P, R, B, C = (q[key] for key in ('P', 'R', 'B', 'C'))
U, L = 2**46, 1536
# Round the envelopes on the grid used by the original table.
q['envelope'].__wrapped__.__globals__['T'] = P**2


def log_bounds(x):
    j = 0
    while x >= 2:
        x /= 2
        j += 1

    def series(v):
        lo = sum(2*v**n/n for n in range(1, 48, 2))
        return lo, lo + 2*v**49/(49*(1-v*v))

    a, b = series((x-1)/(x+1))
    c, d = series(F(1, 3))
    return a+j*c, b+j*d


for j in range(1, L+1):
    a, b = log_bounds(F(L, j))
    scale = 40*2**42
    print(a*scale//1, -(-b*scale//1))
for p in q['CUT'][:-1]:
    print(p, -(-log_bounds(F(P, p))[1]*U*P//(P-p)) if p else 0)
rows = list(q['inputs']())
ends = rows[0][2]
for i, p, *_ in ends:
    for _, y, *_ in ends:
        print(*(v*U//P**2 for v in q['envelope'](i,p,y)))
for m, _, ends in rows:
    print(m*U//1)
    for i, p, a, A, c, t, b, f in ends:
        grid, mass = q['axis'](a,A,c,t,b,f,int(m*R))
        print(c*U//R, t*U//R, mass*U//(2*B*C))
        for k, h, w, u, z in grid:
            print(k*U//C, h*U//B, w*U//(2*B*C*R), u*U//(2*B*C*R), z*U//(B*R))
