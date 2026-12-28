"""Independent coverage and integrity audit. Use python -I -B l61audit.py PRIMARY SUPPLEMENT.
This reads the enclosures and tests every stored binary value against an exact decimal.
It does not re-evaluate the enclosures. Rebuild the inputs with the two drivers in check mode,
or recalculate all enclosures with the two drivers in run mode in fresh directories.
"""
from pathlib import Path
from fractions import Fraction as Q
from hashlib import sha256
from struct import pack, iter_unpack
from collections import Counter
import json, math, sys
if not __debug__: raise RuntimeError('Assertions required')
HERE=Path(__file__).resolve().parent
def sha(x):return sha256(x).hexdigest()
def encode(x):return (json.dumps(x,sort_keys=True,separators=(',',':'),allow_nan=False)+'\n').encode()
def read(p):
    data=p.read_bytes()
    obj=json.loads(data)
    assert encode(obj)==data
    return obj,sha(data)
def tag(i,d):return f's{i:03d}-g{d:02d}'
GROUPS=[(i,1) for i in range(135)]+[(i,40) for i in range(121,125)]
WEAK=list(range(146))
# Supplement targets and references. In each case exactly one scalar in this t failed.
RETRY={(73,1):[51],(74,1):[50,51,52,53],(75,1):[55]}
EXTRA=[[.28,4,14]]
def expected_failures():
    return {(i,d,t,0,8) for (i,d),tt in RETRY.items() for t in tt}
def need(i,t):
    if i<2:return 2620 if t==0 else 2500
    return 704 if t==0 else 634

# Order 10 positive Taylor sum plus an upper bound on the positive tail. The
# interval is raised to signed powers with rational arithmetic and no library exp.
H=Q(31,200)
X=sum(H**j/math.factorial(j) for j in range(11))
Y=X+2*H**11/math.factorial(11)
assert 0<H<1 and H/12<Q(1,2)
assert 100*Y**8<360<100*X**9 and Y**138<2*10**9<X**139
assert 9*Y**6<Q(2282,100)
def mesh(i,d):
    assert (i,d) in GROUPS
    if i==0:return 1,0
    lo,hi=sorted([100*x**(i-120) for x in (X,Y)])
    assert lo>0 and (hi<=100 if i<=120 else lo>100)
    # For s>=3 the number of internal knots is the number of v strictly between
    # s(1-alpha_max) and min(s/d,22.82). Check all signs on the whole interval.
    def classify(s):
        if s<Q('0.03'):return 2
        if s<3:return 4
        low=s/40 if d==1 and i>120 else 0
        high=min(s/d,Q('22.82'))
        assert low<high
        count=2
        for knot in (1040,520,260,130,65,28):
            v=Q(knot,100)
            assert v!=low and v!=high
            assert (lo/40>v or hi/40<v) if d==1 and i>120 else v>0
            assert lo/d>v or hi/d<v
            if low<v<high:count+=1
        return count
    for v in ('0.008','0.03','0.04','0.25','1.6','3','4','21','22.82'):
        assert hi<Q(v) or lo>Q(v)
    n=classify(lo)
    assert n==classify(hi)
    return n,lo

def spec(i,d):
    n,s=mesh(i,d)
    if d==40:return n,56,1,[[.355,0,32],[.81,33,56]]
    if s<Q('.008'):return n,28,.50,[[.22,0,11],[.60,12,20],[.81,19,28]]
    if s<Q('.04'):return n,32,.52,[[.22,0,10],[.295,5,16],[.57,13,22],[.81,21,32]]
    if s<Q('.25'):return n,40,.45,[[.18,0,9],[.355,8,19],[.57,18,28],[.81,26,38],[.98,36,40]]
    if s<Q('1.6'):return n,40,.57,[[.18,0,10],[.355,6,16],[.375,10,21],[.57,18,29],[.81,27,39],[.95,34,40]]
    if s<4:return n,36,.83,[[.18,0,12],[.43,9,21],[.575,16,27],[.77,20,36]]
    if s<21:return n,32,1,[[.18,0,10],[.255,5,16],[.4,10,22],[.77,18,32]]
    if s<=100:return n,40,1,[[.18,0,9],[.255,5,17],[.335,11,25],[.81,23,40]]
    return n,32,.975,[[.29,0,17],[.81,18,32]]

def verify_grid():
    assert len(set(GROUPS))==len(GROUPS)==139
    dims=[spec(*p) for p in GROUPS]
    assert Counter(n for n,*_ in dims)=={1:1,2:72,3:5,4:34,6:7,7:5,8:15}
    assert sum(n for n,*_ in dims)==493
    assert sum(n*(k+1) for n,k,*_ in dims)*len(WEAK)==2621138
    for _,k,_,rows in dims:
        assert set().union(*(set(range(l,u+1)) for _,l,u in rows))==set(range(k+1))
    assert len(WEAK)==146 and len(WEAK)*493==71978 and len(WEAK)*139==20294

def audit_files(path,groups):
    names={'manifest.json'}|{tag(*p)+ext for p in groups for ext in ('.json','.bin')}
    assert {v.name for v in path.iterdir()}==names
    return read(path/'manifest.json')

def audit_header(path,updates):
    m,id0=audit_files(path,GROUPS)
    assert len(m['groups'])==139 and sorted(map(tuple,m['groups']))==sorted(GROUPS)
    assert m['bits']==182 and m['marks']==[-42,52] and m['t']==WEAK
    assert m['units']==1000000 and m['required']==[634,704,2500,2620]
    assert m['tiny_anchor']=='0x1p-1000'
    assert set(m['hashes'])=={'l59pass.py','l59proof.cpp','l59proof_lib.so','l58coef.py',
        'l58test.py','l58bound.hpp','l58search.hpp','trim.py',
        'splinecheck.py'}
    for rel,code in m['hashes'].items():
        assert sha((HERE/rel).read_bytes())==code,rel
    assert m['build'].split()==('g++ -std=c++20 -march=x86-64-v3 -O3 -shared -fPIC '
            '-ffp-contract=off -frounding-math -fno-fast-math -fno-associative-math '
            '-ftrapping-math -Wall -Wextra l59proof.cpp -o l59proof_lib.so').split()
    u,id1=audit_files(updates,RETRY)
    assert u['primary']==id0 and u['driver']==sha((HERE/'l61repair.py').read_bytes())
    assert set(u['groups'])=={tag(*p) for p in RETRY}
    return id0,id1,u['groups']

def scan(path,identity,pair,extra=False,previous=None):
    i,d=pair
    name=tag(i,d)
    n,K,alpha,refs=spec(i,d)
    if extra:refs+=EXTRA
    tt=RETRY[pair] if extra else WEAK
    row,_=read(path/(name+'.json'))
    assert row['manifest']==identity
    m=row['meta']
    assert m['s']==i and m['den']==d and m['t']==tt
    assert (m['refs'],m['alpha_ref'])==(refs,alpha)
    assert m['shape']==[n,len(tt),K+1] and m['dims']==[95,K,n,len(tt),len(refs),65,6]
    assert sha(b''.join(pack('<ddd',*r) for r in refs))==m['params']
    assert bytes.fromhex(m['input']).hex()==m['input'] and len(m['input'])==64
    assert sha(encode({k:v for k,v in m.items() if k!='arguments'}))==m['arguments']
    assert len(row['seconds'])==3 and all(math.isfinite(x) and x>=0 for x in row['seconds'])
    raw=(path/(name+'.bin')).read_bytes()
    assert len(raw)==8*n*len(tt)*(K+1) and sha(raw)==row['out']
    smallest={t:(float('inf'),-1,-1) for t in tt}
    bad=[]
    retained={}
    vals=iter_unpack('<d',raw)
    for a in range(n):
        for t in tt:
            charge=need(i,t)
            best=smallest[t][0]
            for k in range(K+1):
                x,=next(vals)
                assert math.isfinite(x)
                num,den=x.as_integer_ratio()
                if num*1000000<=den*charge:
                    bad.append((i,d,t,a,k))
                if x<best:
                    best=x
                    smallest[t]=(x,a,k)
                if extra:
                    assert previous is not None
                    old=previous[t,a,k]
                    assert x>=old and (4<=k<=14 or x==old)
                elif t in RETRY.get(pair,()):retained[t,a,k]=x
    assert next(vals,None) is None
    floors={}
    for t,(x,a,k) in smallest.items():
        q=Q.from_float(x)-Q(need(i,t),1000000)
        floors[t]=(q,(i,d,t,a,k),x.hex())
    bottom,(_,_,j,A,B),h=min(floors.values())
    fails=[t for t in tt if floors[t][0]<=0]
    assert fails==sorted(set(x[2] for x in bad))
    assert row['min']==dict(minima=[[a,k,x.hex()]for x,a,k in smallest.values()],
        net=[bottom.numerator,bottom.denominator],debit=need(i,j),where=[A,j,B],
        raw=min(smallest.values())[0].hex(),lower=h,fail=fails)
    digest=[name,m['arguments'],row['out']]
    return digest,bad,floors,retained,len(raw)//8

def summary(entry):
    q,pos,y=entry
    return dict(net=[q.numerator,q.denominator],net_floor_1e15=q*10**15//1,
                index_s_den_t_a_k=pos,raw_hex=y,charge_1e6=need(pos[0],pos[2]))

def audit(primary,update):
    verify_grid()
    id0,id1,recipes=audit_header(primary,update)
    failures=[]
    before=[]
    extra=[]
    after=[]
    totals=Counter()
    digests=[id0,id1]
    for pair in GROUPS:
        h,bad,floors,old,cnt=scan(primary,id0,pair)
        digests.append(h)
        failures.extend(bad)
        before.extend(floors.values())
        totals['first']+=cnt
        if pair in RETRY:
            assert recipes[h[0]]==dict(arguments=h[1],out=h[2],t=RETRY[pair],extra=EXTRA)
            h,bad,fresh,_,cnt=scan(update,id1,pair,True,old)
            assert not bad
            assert set(fresh)=={t for t,entry in floors.items() if entry[0]<=0}
            digests.append(h)
            extra.extend(fresh.values())
            totals['supplement']+=cnt
            floors.update(fresh)
        assert all(gap>0 for gap,_,_ in floors.values())
        after.extend(floors.values())
    assert len(before)==len(after)==20294
    assert len(extra)==6 and totals=={'first':2621138,'supplement':984}
    assert sorted(failures)==sorted(expected_failures())
    assert audit_header(primary,update)==(id0,id1,recipes)
    return dict(primary=id0,supplement=id1,inventory=sha(encode(digests)),
         checker=sha(Path(__file__).read_bytes()),groups=139,tangents=493,pairs=71978,
         profiles=len(after),additional_profiles=len(extra),values=dict(totals),
         initially_nonpositive=sorted(failures),first_worst=summary(min(before)),
         supplement_worst=summary(min(extra)),combined_worst=summary(min(after)),status='PASS')

if __name__=='__main__':
    base,more=sys.argv[1:]
    sys.stdout.buffer.write(encode(audit(Path(base),Path(more))))
