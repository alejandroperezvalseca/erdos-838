"""Rectangle rules and accumulated load of a schedule.

Fractions and rational lower bounds for the logarithms are used throughout.
The search program takes no part in the check.
"""
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from math import comb
from verify_logs import check, entropy, loglo

P = 10**10
W = 10**7
G = 10**9
ALPHA = F(23,25)


def rectangle(S, policy):
    rules = {tuple(row[:3]): row[3:] for row in policy}
    check(len(rules)==len(policy),'repeated nodes')
    seen=set()

    @lru_cache(None)
    def rates(x,y,cap):
        a,b = sorted((x,y))
        cap=min(a,cap)
        check(a>=0 and cap>=0,'sides')
        if a==0:
            return (F(0),)*S
        key=(a,b,cap)
        seen.add(key)
        k,*plan=rules[key]
        check(1<=k<=cap,'inadmissible margin')
        out=[F(0)]*S
        if not plan:
            m,n=a//k,b//k
            out[S-k]=loglo(comb(m+n,n))
        else:
            u,v,r=plan
            check(0<=u<=a-k and k<=v<=b and 0<r<G,'inadmissible cut')
            p=F(r,G)
            out[S-k]=entropy((p,1-p))
            for z,t in ((p,0),(1-p,k)):
                i,j=u+t,v-t
                check(i+j==u+v and 0<=i<=a and 0<=j<=b,'cut time')
                for A,B in ((i,j),(a-i,b-j)):
                    check(A+B<a+b,'recursion')
                    for l,e in enumerate(rates(A,B,k)):
                        if e:
                            out[l]+=z*e
        return tuple(out)
    return rates,seen


def floor_rate(x):
    return F(x*P//1,P)


def alphabet(data):
    # Symbol format of an earlier certificate, not present in upper_bound.json.
    a,b,S,rows,cuts,claimed=data
    check(a>b>0 and S>=1 and len(claimed)==S+1,'parameters')
    r=F(a,b)
    sub,seen=rectangle(S,cuts)
    p,U,C=[],[],[]
    for j,(num,slots) in enumerate(rows,1):
        check(num>0 and slots,'length rows')
        p.append(F(num,P))
        check(all(n>0 and k>=0 and w>0 for n,k,w in slots),'intervals')
        check(sum(n*(S+k) for n,k,w in slots)<=j*S*(1+r),'duration')
        total=sum(n*w for n,k,w in slots)
        U.append(F(total,W))
        rates=[F(0)]*S
        for n,k,w in slots:
            prob=F(n*w,total)
            rates[0]+=prob*loglo(F(total,w))
            for ell,h in enumerate(sub(S,k,S)):
                if h:
                    rates[ell]+=prob*h
        C.append(rates)
    check(len(seen)==len(cuts),'unvisited rules')
    check(sum(p)==1,'length distribution')
    J=range(len(p))
    xi=ALPHA*sum(p[i]/U[i] for i in J)/(1+ALPHA*sum(p[i]/(U[i]**2) for i in J))
    rates=[F(0)]*S
    for i in J:
        free=1-xi/U[i]
        check(0<free<=1,'free frequency')
        prob=F(0)
        for j in J:
            q=ALPHA/(U[i]*U[j])
            check(0<q<1,'domino')
            prob+=p[j]*q
            rates[0]+=floor_rate(p[i]*free*p[j]*entropy((q,1-q)))
        for l,h in enumerate(C[i]):
            if h:
                rates[l]+=floor_rate(p[i]*free*(1-prob)*h)
    R=[F(x,G) for x in claimed]
    for j,(h,y) in enumerate(zip(R,[entropy(p)]+rates)):
        check(0<=h<=y, f'rate {j} too high')
    check(R[0]>0,'first read')
    D=(1+r)*sum((i+1)*p[i] for i in J)
    return r,D,R,[F(1)]+[r*S/k for k in range(S,0,-1)]


def verify(doc,read_block=alphabet,continuous=False):
    Q,blocs=doc
    check(Q>0 and blocs,'resolution')
    change=defaultdict(F)
    change[F(0)]=change[F(1)]=F(0)
    savings=F(0)
    steps=0
    for block,i,speed in blocs:
        check(0<=i<Q and speed>0,'schedule')
        r,D,R,mults=read_block(block)
        rate=F(speed,P)
        l,u=F(i,Q),F(i+1,Q)
        steps+=len(block[4])
        credit=-D/r
        for h,t in zip(R,mults):
            if h:
                change[l/t]+=h*t*rate
                change[u/t]-=h*t*rate
                credit+=h/t
        savings+=rate*(u*u-l*l)/2*credit
    end=sorted(change)
    load=F(0)
    vals=[]
    for y in end:
        load+=change[y]
        check(load>=0,'negative load')
        vals.append(load)
    check(load==0,'final load')
    surplus=penalty=F(0)
    for i in reversed(range(len(end)-1)):
        width=end[i+1]-end[i]
        now=max(F(0),surplus+(vals[i]-1)*width)
        check(1-vals[i]+(now-surplus)/width>=0,'filler')
        if continuous and not now and surplus:
            penalty+=surplus**2/(2*(1-vals[i]))
        else:
            penalty+=(now+surplus)*width/2
        surplus=now
    check(surplus==0,'excess at the origin')
    result=F(1,2)-savings+penalty
    print(len(blocs),'entries,',len(end),'endpoints,',steps,'rules')
    print('Additional cost <=',-(-penalty*10**10//1),'/ 10^10')
    print('Upper bound <=',-(-result*10**10//1),'/ 10^10')
    return result
