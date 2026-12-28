#!/usr/bin/env python3
"""Second checker for the upper bound: endpoint-state masses and direct schedule cost."""
from fractions import Fraction as Q
from pathlib import Path
from math import gcd
from functools import lru_cache
from confirm_schedule import FREQ, UNIT, check_symbol, check_all, decode, pascal
from confirm_logs import K, log_under, need


def det(a):
    prev=1
    n=len(a)
    for t in range(n-1):
        pivot=a[t][t]
        need(pivot>0)
        for i in range(t+1,n):
            for j in range(t+1,n):
                q,r=divmod(a[i][j]*pivot-a[i][t]*a[t][j],prev)
                need(r==0)
                a[i][j]=q
        prev=pivot
    return a[-1][-1]


def masses(P):
    n=len(P)
    raw=[]
    for i in range(n):
        S=[j for j in range(n) if j!=i]
        raw.append(det([[(FREQ if j==k else 0)-P[j][k] for k in S] for j in S]))
    norm=gcd(*raw)
    need(min(raw)>0)
    weights=[x//norm for x in raw]
    need(all(sum(w*r[j] for w,r in zip(weights,P))==FREQ*weights[j] for j in range(n)))
    return weights


def log_over(a,b):
    need(a>=b>0)
    whole=(a//b).bit_length()
    return K*whole-log_under(b<<whole,a)


def entropy_range(parts):
    total=sum(parts)
    lower=upper=0
    for v in parts:
        if v:
            lower+=v*log_under(total,v)
            upper+=v*log_over(total,v)
    return lower//total,-(-upper//total)


def sign_entropy(start,edges,t,base):
    # Propagate all sign-labelled paths simultaneously, by initial and final states.
    laws=[[{j:w}] for j,w in enumerate(start)]
    def entropy_pair():
        totals=[[sum(q.values()) for q in row] for row in laws]
        by_word=list(map(sum,zip(*totals)))
        return (
            entropy_range([v for row in totals for v in row]),entropy_range(by_word))
    for k in range(t+1):
        if k==t:
            lo,hi=entropy_pair()
        for i,row in enumerate(laws):
            todo=[]
            for q in row:
                pair=[{} for _ in range(base)]
                for src,w in q.items():
                    for bit,dest,p in edges[src]:
                        new=pair[bit]
                        new[dest]=new.get(dest,0)+w*p
                todo.extend(pair)
            laws[i]=todo
    a,b=entropy_pair()
    low=a[0]-lo[1]
    high=b[1]-hi[0]
    need(0<=low<=high)
    return low,high


def alternatives(s,rows):
    if all(len(row) in (4,7) for row in rows):
        return decode(s,rows)
    rules={}
    used=set()
    for x,y,k,time,program in rows:
        need(0<k<=x<=y and k<=s and (x,y,k) not in rules)
        rules[x,y,k]=time,program

    @lru_cache(None)
    def visit(x,y,limit):
        if x>y:
            return visit(y,x,limit)
        ret=[0]*(s+1)
        if not x:
            return tuple(ret)
        k=min(x,limit)
        key=x,y,k
        used.add(key)
        time,program=rules[key]
        if not time:
            need(program==[] and not (x%k or y%k))
            ret[k]=log_under(pascal(x//k,y//k))
            return tuple(ret)
        need(0<time<x+y)
        # Each stack entry specifies the interval allowed by earlier thresholds.
        todo=[(program,k,Q(1),())]
        leaves=[]
        weights=Q()
        while todo:
            rule,cap,freq,word=todo.pop()
            if len(rule)==4:
                h,w,left,right=rule
                need(0<h<=cap and 0<w<UNIT)
                for side,part,mass in [(0,left,w),(1,right,UNIT-w)]:
                    scale=freq*mass/UNIT
                    ret[h]+=scale*log_under(UNIT,mass)//1
                    todo.append((part,h,scale,word+((side,h),)))
            else:
                i,z=rule
                j=time-i
                need(0<z<=cap and 0<=i<=x and 0<=j<=y)
                for y0,x0 in ((i,j),(x-i,y-j)):
                    for h,v in enumerate(visit(x0,y0,z)):
                        need(h<=z or not v)
                        ret[h]+=freq*v//1
                leaves.append((word,i))
                weights+=freq
        need(weights==1)
        # Test all pairs by their first divergent comparison.
        leaves.sort()
        for u,(w,i) in enumerate(leaves):
            for t,j in leaves[u+1:]:
                root=next((x for x,y in zip(w,t) if x!=y),None)
                need(root is not None and root[0]==0 and j-i>=root[1])
        return tuple(ret)
    return visit,used


def read_block(block):
    a,d,s,model,policy,encoded=block
    if type(model[0])!=int:
        return check_symbol(block)
    need(a>d>0 and s>0 and a*s%d==0)
    B,h,t,p=model[:4]
    need(h>=0 and B>0 and t>=h and len(encoded)==s+1)
    if len(model)==4:
        T=B*s+a*s//d
        positions=[0,T]
    else:
        T,positions=model[4:]
    base=len(positions)
    need(base>1 and all(0<=u<=T for u in positions))
    ranges=[(u,u+B*s) for u in positions]
    for j,(x,y) in enumerate(ranges):
        for u,w in ranges[j+1:]:
            need((u-y)*d>=a*s)
    n=(base**h)*(B+1)
    need(len(p)==n and all(len(row)==base*(B+1) and sum(row)==FREQ for row in p))
    edges=[[] for _ in range(n)]
    matrix=[[0]*n for _ in range(n)]
    for src,row in enumerate(p):
        loc=src%(B+1)
        for bit,shift in enumerate(positions):
            for y in range(B+1):
                u=row[bit*(B+1)+y]
                dest=((src-loc)*base+bit*(B+1)+y)%n
                if shift+y*s<loc*s or shift+y*s>loc*s+T:
                    need(u==0)
                else:
                    need(u>0)
                    edges[src].append((bit,dest,u))
                    matrix[src][dest]+=u
    start=masses(matrix)
    den=sum(start)*FREQ
    amount=[0]*(T+1)
    hj=0
    for j,row in enumerate(edges):
        for bit,k,u in row:
            count=u*start[j]
            amount[positions[bit]+(k%(B+1)-j%(B+1))*s]+=count
            hj+=count*log_under(FREQ,u)
    need(sum(amount)==den)
    early,limit=sign_entropy(start,edges,t,base)
    E,used=alternatives(s,policy)
    total=[0]*(s+1)
    total[0]=early*den
    total[s]=hj-limit*den
    for height,count in enumerate(amount):
        if not count:
            continue
        for k,r in enumerate(E(T-height,height,s)):
            total[k]+=count*r
    need(len(used)==len(policy))
    spec=[]
    for i,c in enumerate(encoded):
        k=0 if i==0 else s-i+1
        need(c>=0 and c*den*K<=total[k]*UNIT)
        if c:
            spec.append((Q(c,UNIT),Q(1) if not k else Q(a*s,d*k)))
    return Q(T*d,s*a),spec


if __name__=="__main__":
    path=Path(__file__).with_name('upper_bound.json')
    cost=check_all(path,read_symbol=read_block,continuous=True)
    need(cost<=Q(4438584028,10**10))
    print("PASS  independent check, c <= 0.4438584028")
