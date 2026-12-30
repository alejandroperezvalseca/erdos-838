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


folder = ROOT / 'ordered'


def pinned(name,digest):
    raw = (folder/name).read_bytes()
    require(sha256(raw).hexdigest()==digest)
    return raw.decode()


def new_rows():
    changes=json.loads(pinned('coef.json','fff896873c6eb18349f1f67602aebfdb72bb1110857f1112e24f3a17066a9f12'))
    keys=[33,45,54,60,66]
    require(list(map(int,changes))==keys)
    claims = pinned('gains.txt','0466574678cdb75b28e046c05cd98aaa8d0e2f336ba089f6b0f16047d3df4918').splitlines()
    extra = pinned('changes.txt','d152c067063ebbdaab116458199f2df85798ce3a6ca543bc7253d9e6c06a8d94').splitlines()
    alt = pinned('independent/gains.txt','eb7941207a264aa61fad2d98252aba27f46bfe2e43298e68fdc3dbde56d53133')
    checked = [list(map(int,t.split())) for t in alt.splitlines()]
    require(len(checked)==27 and len(extra)==5 and len(claims)==22)
    article = read('article.md', '990c6e9d4fd16c049f336511930621a367bdfc0c22bfef974d9367cb05aac459')
    table = [line.strip('|').split('|') for line in article.splitlines()
             if line.startswith('| ') and line.split('|')[1].strip().isdigit()]
    require(len(table) == 22)
    read("independent/quadrature.py", "3e7b36e099eeca4f6252ce4af254527752b1c56ea44a7c5e3afc416624d72611")
    quad = runpy.run_path(str(TP / 'independent/quadrature.py'))
    controls = list(quad['inputs']())
    require(len(controls) == 22)
    for j, (line, values) in enumerate(zip(claims+extra,checked[5:]+checked[:5])):
        index=j if j<22 else keys[j-22]//3-1
        m, cost, ends = controls[index]
        tag, printed, x, node, y = map(Q, table[index])
        require(tag==3*(index+1)==(1-m)*100 and cost==printed)
        require(0<=node<=2**20 and 1-m<x<1 and 0<y<1)
        fields = dict(zip(line.split()[::2],map(int,line.split()[1::2])))
        key, bound, limit, price = values
        require(tag==fields['beta']==key and 0<=fields['gain']<=bound and 0<=fields['tail']<=limit)
        mods = [None]*55 if j<22 else changes[str(int(tag))]
        require(len(mods)==55 and mods[0] is None)
        peak = area = R = 0
        for left,right,repl in zip(ends[::2],ends[1::2],mods,strict=True):
            alpha,length,gamma,theta,u,v = (Q(z,quad['R']) for z in left[2:])
            a,b = Q(left[1],quad['P']),Q(right[1],quad['P'])
            if repl is None:
                mass=alpha*length*((1-u-v)/2+u/6+v/3)
            else:
                gamma,h0,h1,h2,g0,g1,g2=[Q(z,10**9) for z in repl]
                require(0<=gamma<=m and g0<=1 and g0*length<=2*(1-m))
                require(Q(1,3)>=g0-g1>=g1-g2>=g2>0)
                require(0<=h2<=g2 and 0<=h1-h2<=g1-g2 and 0<=h0-h1<=g0-g1)
                mass = length*(g0+2*(g1+g2))/6
            peak=max(peak,(1-a)*mass)
            area+=mass*(b-a)
            R=max(R,length)
        require(price==ceil(area*10**14)==fields.get('price',printed))
        shift=1-m-peak
        x-=Q(fields['gain'],10**8)
        y-=Q(fields['tail'],10**8)
        require(0<=shift<x<1 and 0<y<1)
        gap=1-max(y,x+(x-shift)/6560)
        require(0<gap<m and 0<R<=1)
        factor=1/(1+gap*12*R/(6+23*R))
        print('margin',key,bound-fields['gain'],limit-fields['tail'])
        yield 1-(1-m+gap)*factor,0,Q(price,10**14)*factor


def evaluate(rows, knots, aux):
    logarithm, powers = aux["logarithm"], aux["powers"]
    require(len(rows) == 99 and len(knots) == 100)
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
    require(Q(98824, 100000) < end < Q(98825, 100000))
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
    all_rows = list(new_rows())
    chosen = json.loads(pinned('data.json','ba6b3f1d2e85b051abb527a0ef8f8bd22eb0959b10dad382fef798f36e06f3e6'))
    require(len(chosen['INDEX'])==20 and all(0<=i<27 for i in chosen['INDEX']))
    rows = [all_rows[i] for i in chosen['INDEX']]
    columns['KNOTS'] = [Q(x,10**6) for x in chosen['KNOTS']]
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
    require(result >= Q(4011813339411000,10**16))


if __name__ == '__main__':
    main()
