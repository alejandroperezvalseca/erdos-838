#!/usr/bin/env python3
"""First checker for the upper bound c <= 0.4438584028 (Theorem 2).

Every rate declared in upper_bound.json is compared with a rational lower
bound, and the cost of the schedule is then integrated exactly. The
stationary laws are found by elimination.
"""
from collections import defaultdict
from functools import lru_cache
from fractions import Fraction as F
from math import comb
from itertools import product
import json
from pathlib import Path
from verify_logs import check, entropy, loglo
from verify_schedule import P, G, rectangle, alphabet as run_alphabet
from verify_schedule import verify as schedule


def loghi(x):
    x=F(x)
    k=x.numerator.bit_length()-x.denominator.bit_length()+1
    return k-loglo(2**k/x)


def stationary(matrix):
    """Solve the left fixed point equations with normalized last row."""
    n=len(matrix)
    a=[[F(matrix[i][j],P)-int(i==j) for i in range(n)]+[F(0)] for j in range(n-1)]
    a.append([F(1)]*(n+1))
    for j in range(n):
        k=next(k for k in range(j,n) if a[k][j])
        a[j],a[k]=a[k],a[j]
        scale=a[j][j]
        a[j]=[x/scale for x in a[j]]
        for k,r in enumerate(a):
            if k!=j and r[j]:
                a[k]=[x-r[j]*y for x,y in zip(r,a[j])]
    pi=[r[n] for r in a]
    check(min(pi)>0 and sum(pi)==1,'stationary law')
    check(all(sum(z*r[j] for z,r in zip(pi,matrix))==P*pi[j] for j in range(n)),'stationary equations')
    return pi


def height(S,policy):
    if len(policy[0])!=5:
        return rectangle(S,policy)
    seen=set()
    rules={tuple(r[:3]):r[3:] for r in policy}
    check(len(rules)==len(policy),'tables')
    @lru_cache(None)
    def rate(x,y,cap):
        a,b=sorted((x,y))
        cap=min(a,cap)
        check(a>=0,'nonnegative lengths')
        if a==0:return (F(0),)*S
        key=a,b,cap
        t,root=rules[key]
        seen.add(key)
        if t==0:
            check(not root and a%cap==0 and b%cap==0,'uniform grid')
            return (F(0),)*(S-cap)+(loglo(comb((a+b)//cap,a//cap)),)+(F(0),)*(cap-1)
        check(0<t<a+b,'valid time')
        info=[F(0)]*S
        def add(branch,k,w):
            if len(branch)==2:
                p,h=branch
                q=t-p
                check(0<=p<=a and 0<=q<=b and 1<=h<=k,'crossing point')
                for i,j in [(p,q),(a-p,b-q)]:
                    for m,z in enumerate(rate(i,j,h)):
                        if z:
                            check(S-m<=h,'order of margins')
                            info[m]+=w*z
                return p,p
            m,z,l,r=branch
            check(1<=m<=k and 0<z<G,'decision node')
            p=F(z,G)
            info[S-m]+=w*entropy((p,1-p))
            a0,a1=add(l,m,w*p)
            b0,b1=add(r,m,w*(1-p))
            check(b0-a1>=m,'gap')
            return a0,b1
        add(root,cap,F(1))
        return tuple(info)
    return rate,seen


def strip(doc):
    a,b,S,model,policy,claimed=doc
    if type(model[0])!=int:
        return run_alphabet(doc)
    r=F(a,b)
    B,h,ell,rows=model[:4]
    check(r>1 and S>=1 and B>=1 and h>=0 and ell>=h and len(claimed)==S+1,'dimensions')
    if len(model)==4:
        L=(B+r)*S
        check(L.denominator==1,'step duration')
        L=int(L)
        offsets=[0,L]
    else:
        L,offsets=model[4:]
    length=F(L,S)
    base=len(offsets)
    check(base>=2 and 0<=offsets[0]<=offsets[-1]<=L,'offsets')
    check(all(y-x>=(B+r)*S for x,y in zip(offsets,offsets[1:])),'separation of offsets')
    n=(B+1)*base**h
    check(len(rows)==n,'states')
    continuation=[[[0]*n for _ in range(n)] for _ in offsets]
    matrix=[[0]*n for _ in range(n)]
    for i,probabilities in enumerate(rows):
        check(len(probabilities)==base*(B+1) and sum(probabilities)==P,'transition')
        m,z=divmod(i,B+1)
        for t,w in enumerate(probabilities):
            bit,y=divmod(t,B+1)
            dest=(m*base+bit)%(base**h)*(B+1)+y
            good=0<=offsets[bit]+(y-z)*S<=L
            check(w>0 if good else w==0,'increment')
            continuation[bit][i][dest]+=w
            matrix[i][dest]+=w
    pi=stationary(matrix)
    joint=sum(t*entropy([F(w,P) for w in row]) for t,row in zip(pi,rows))
    mass=defaultdict(F)
    for i,row in enumerate(rows):
        for j,w in enumerate(row):
            if w:
                digit,y=divmod(j,B+1)
                u=offsets[digit]+(y-i%(B+1))*S
                mass[min(u,L-u)]+=pi[i]*w/P
    check(sum(mass.values())==1,'mass of the increments')

    @lru_cache(maxsize=None)
    def sign_counts(q):
        if not q:
            return [1]*n
        old=sign_counts(q[1:])
        A=continuation[q[0]]
        return [sum(x*y for x,y in zip(row,old)) for row in A]

    scale=P**(ell+1)
    low=F(0)
    high=F(0)
    for q in product(range(base),repeat=ell):
        c=[sign_counts(q+(d,)) for d in range(base)]
        labels=[F(0)]*base
        for p,row in zip(pi,zip(*c)):
            check(min(row)>0,'admissible word')
            total=sum(row)
            low+=p*sum(x*loglo(F(total,x)) for x in row)/scale
            for j,x in enumerate(row):
                labels[j]+=p*x
        total=sum(labels)
        high+=sum(x*loghi(total/x) for x in labels)/scale
    check(0<=low<=high,'conditional entropy')
    choices,visited=height(S,policy)
    budget=[low,joint-high]+[F(0)]*(S-1)
    for k,m in mass.items():
        for j,g in enumerate(choices(k,L-k,S)):
            if g:
                budget[1+j]+=m*g
    check(len(visited)==len(policy),'unused rules')
    true=[F(g,G) for g in claimed]
    for j,(u,v) in enumerate(zip(true,budget)):
        check(0<=u<=v,f'rate {j} not achievable, difference in units of 1e-9: {int((v-u)*G)}')
    return r,length,true,[F(1)]+[r*S/k for k in range(S,0,-1)]


def verify(doc):
    return schedule(doc,read_block=strip,continuous=True)


if __name__=="__main__":
    data=json.loads(Path(__file__).with_name('upper_bound.json').read_text())
    value=verify(data)
    check(value <= F(4438584028,10**10),'final bound')
    print("PASS  c ≤ 0.4438584028")
