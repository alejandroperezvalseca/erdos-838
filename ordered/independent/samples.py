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
U, L = 2**46, 3072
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
import json
from math import ceil

changed = json.loads(Path(__file__).resolve().parents[1].joinpath("coef.json").read_bytes())
assert sorted(changed)==['33','45','54','60','66']


def emit(m, ends, modifications):
    prepared = []
    cost = peak = 0
    assert len(modifications)==55 and modifications[0] is None
    for (i,p,a,A,c,t,b,f), repl in zip(ends[::2], modifications):
        length = F(A,R)
        assert length > F(1,50)
        if repl is None:
            gamma = F(c,R)
            vs, _ = q['axis'](a,A,c,t,b,f,int(m*R))
            g = [F(v[1],B) for v in vs[::2]]
            h = [F(t,R)*v for v in g]
        else:
            assert len(repl)==7 and all(type(v)==int for v in repl)
            gamma, *rest = [F(v,10**9) for v in repl]
            h,g = rest[:3]+[0],rest[3:]+[0]
        dg = [s-e for s,e in zip(g,g[1:])]
        dh = [s-e for s,e in zip(h,h[1:])]
        assert 0<=gamma<=m and g[0]<=1 and length*g[0]<=2*(1-m)
        assert F(1,3)>=dg[0]>=dg[1]>=dg[2]>0 and all(0<=v<=u for u,v in zip(dg,dh))
        def values(v):
            out = [v[0]]
            for start,end in zip(v,v[1:]):
                out.extend([(start+end)/2,end])
            sums=[F(0)]
            for start,end in zip(out,out[1:]):
                sums.append(sums[-1]+(start+end)*length/12)
            return out,sums
        height, mass = values(g)
        derivative, extra = values(h)
        peak = max(peak, (1-F(p,P))*mass[-1])
        cost += F(q['CUT'][i+1]-p,P)*mass[-1]
        z = [gamma, mass[-1], extra[-1], length]
        for j in range(7):
            k=j*length/6
            z.extend((k,height[j],m*k+mass[j],gamma*k+extra[j],gamma+derivative[j]))
        prepared.append(z)
    print(m*U//1,(m+peak)*U//1,ceil(cost*10**14))
    for z in prepared:
        print(*(v*U//1 for v in z))


for m, _, ends in rows:
    emit(m, ends, [None]*55)
for tag,v in sorted(changed.items()):
    m, _, ends=rows[int(tag)//3-1]
    emit(m,ends,v)
