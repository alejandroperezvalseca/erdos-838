"""Path counts, explicit intervals and direct cost of a schedule."""
from fractions import Fraction as Q
from functools import lru_cache
import json
from confirm_logs import log_under, K, need

UNIT = 10**9
FREQ = 10**10


def enclose(prob, weights):
    length = len(weights)
    matrix = []
    for z in weights:
        row = []
        for v,p in zip(weights,prob):
            a,n=23*10**14,25*z*v
            need(0<a<n)
            row.append(K*p*a//(FREQ*n))
        matrix.append(row)
    # Actions of a pair at the current place, given the next length.
    lo,hi=[0]*length,[K]*length
    for _ in range(50):
        lower=[sum(v*x for v,x in zip(row,lo))//K for row in matrix]
        upper=[-(-sum((v+1)*x for v,x in zip(row,hi))//K) for row in matrix]
        lo,hi=[K-x for x in upper],[K-x for x in lower]
        need(all(0<=l<=h<=K for l,h in zip(lo,hi)))
    return lo


@lru_cache(None)
def pascal(n,m):
    if min(n,m)==0:
        return 1
    return pascal(n-1,m)+pascal(n,m-1)


def decode(s, instructions):
    data={}
    used=set()
    for x,y,h,*op in instructions:
        need((x,y,h) not in data and 0<h<=x<=y)
        data[x,y,h]=op

    @lru_cache(None)
    def evaluate(x,y,h):
        # Exchanging the axes of a rectangle reverses the order of the answers.
        # The entropy assigned to each margin is unchanged.
        if x>y:
            return evaluate(y,x,h)
        need(x>=0)
        if not x:
            return (0,)*(s+1)
        key=(x,y,min(h,x))
        used.add(key)
        k,*branch=data[key]
        need(0<k<=key[2])
        result=[0]*(s+1)
        if not branch:
            i,j=x//k,y//k
            need(k*i<=x and k*j<=y and min(i,j)>=1)
            result[k]=log_under(pascal(i,j))
            return tuple(result)
        u,v,w=branch
        endpoints=[(u,v),(u+k,v-k)]
        need(0<w<UNIT and sum(endpoints[0])==sum(endpoints[1]))
        for (a,b),z in zip(endpoints,(w,UNIT-w)):
            need(0<=a<=x and 0<=b<=y and 0<a+b<x+y)
            values=evaluate(a,b,k)
            later=evaluate(x-a,y-b,k)
            result[k]+=z*log_under(UNIT,z)//UNIT
            for bit in range(1,s+1):
                need(bit<=k or not (values[bit]+later[bit]))
                result[bit]+=z*(values[bit]+later[bit])//UNIT
        return tuple(result)
    return evaluate,used


def check_symbol(symbol):
    # Symbol format of an earlier certificate, not present in upper_bound.json.
    a,b,s,rows,policy,encoded=symbol
    need(a>b>0 and s>0 and len(encoded)==s+1)
    need(all(t>=0 for t in encoded))
    r=Q(a,b)
    p=[u for u,row in rows]
    need(min(p)>0 and sum(p)==FREQ)
    den=[]
    cells=[]
    read,used=decode(s,policy)
    for i,(_,entries) in enumerate(rows,1):
        need(entries)
        total=sum(v*w for v,k,w in entries)
        rates=[0]*(s+1)
        pos=0
        for n,k,w in entries:
            need(n>0 and k>=0 and w>0)
            step=read(s,k,s)
            for _ in range(n):
                pos+=s+k
                rates[s]+=w*log_under(total,w)
                for j,q in enumerate(step):
                    if q:rates[j]+=w*q
        need(pos<=i*s*(1+r))
        cells.append([z//total for z in rates])
        den.append(total)
    need(len(used)==len(policy))
    avail=enclose(p,den)
    rates=[0]*(s+1)
    scale=FREQ**2*K**2
    # Keep the two branches separate. Weight the outcomes directly.
    for i,pi in enumerate(p):
        rates[0]+=pi*log_under(FREQ,pi)*FREQ*K
        for j,pj in enumerate(p):
            x,y=23*10**14,25*den[i]*den[j]
            mass=pi*pj*avail[i]
            rates[s]+=mass*x*log_under(y,x)//y
            rates[s]+=mass*(y-x)*log_under(y,y-x)//y
            for k,ck in enumerate(cells[i]):
                rates[k]+=mass*(y-x)*ck//y
    order=[0]+list(range(s,0,-1))
    for k,j in enumerate(order):
        need(rates[j]*UNIT>=encoded[k]*scale)
    cost=(1+1/r)*sum((j+1)*pj for j,pj in enumerate(p))/FREQ
    return cost,[(Q(t,UNIT),Q(1) if not j else r*s/j)
                 for j,t in zip(order,encoded) if t]


def check_all(path,read_symbol=check_symbol,continuous=False):
    resolution,table=json.loads(path.read_text())
    need(resolution>0)
    cost=Q()
    jobs=[]
    knots={Q(),Q(1)}
    for symbol,i,n in table:
        need(0<=i<resolution and n>0)
        rate=Q(n,FREQ)
        L=Q(i,resolution)
        R=L+Q(1,resolution)
        duration,parts=read_symbol(symbol)
        cost+=rate*duration*(L+R)*(R-L)/2
        for entropy,stretch in parts:
            a,b=L/stretch,R/stretch
            knots.update((a,b))
            jobs.append((a,b,entropy*rate*stretch))
    pts=sorted(knots)
    # Accumulate by intervals, without forming the profit relative to 1/2.
    at={x:i for i,x in enumerate(pts)}
    mass=[Q() for _ in pts]
    for a,b,load in jobs:
        for i in range(at[a],at[b]):
            mass[i+1]+=load*(pts[i+1]-pts[i])
    free=[]
    total=Q()
    for x,w in zip(pts,mass):
        total+=w
        need(total<=x)
        free.append(x-total)
    for i in range(len(free)-1,0,-1):
        free[i-1]=min(free[i-1],free[i])
    need(free[0]==0 and total+free[-1]==1)
    for i in range(1,len(free)):
        need(free[i]>=free[i-1])
        increase=free[i]-free[i-1]
        stop=pts[i]
        if continuous and increase:
            available=pts[i]-pts[i-1]-mass[i]
            need(available>=increase)
            stop=pts[i-1]+increase*(pts[i]-pts[i-1])/available
        cost+=increase*(stop+pts[i-1])/2
    print(len(jobs),'reads and',len(pts)-1,'intervals')
    print('Direct cost <=',-(-cost*10**10//1),'/ 10^10')
    return cost
