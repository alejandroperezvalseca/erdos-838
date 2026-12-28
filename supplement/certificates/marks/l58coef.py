"""Enclosures of the controls for the finite verification on marks -42,...,52."""
from pathlib import Path
import math,sys,ctypes as ct
from functools import lru_cache
import numpy as np
from flint import arb as A,ctx
if not __debug__:raise RuntimeError('Assertions required')
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here))
args=sys.argv
try:
    sys.argv=[sys.argv[0]]
    import trim as tr
finally:
    sys.argv=args
assert ctx.prec==182 and ctx.threads==1
def bounds(q):
    if q==0:return 0.,0.
    if q==1:return 1.,1.
    l,u=q.lower(),q.upper()
    a=math.nextafter(float(l),-math.inf)
    b=math.nextafter(float(u),math.inf)
    assert math.isfinite(a) and math.isfinite(b) and A(a)<=l and u<=A(b)
    return a,b

def pack(*cols):
    return np.array([bounds(q) for col in cols for q in col],dtype=np.float64).ravel()
def ptr(x):
    assert x.dtype==np.float64 and x.flags.c_contiguous
    return x.ctypes.data_as(ct.c_void_p)
I=range(60,155)
n=len(I)
p,r,w,x,mu=([data[i] for i in I] for data in (tr.p,tr.r,tr.w,tr.x,tr.mu))
slist,tlist=tr.s,tr.t
assert len(slist)==135 and len(tlist)==146 and slist[120]==100
def rat(a,b=1):return A(a)/b
@lru_cache(None)
def lattice():
    b0=[0,26299,26299,26299,74073,74073]
    b1=[0,22868,22868,50527,74073,74073]
    z=[(r[i]*u+p[i]*v)/100000 for i in range(n) for u,v in zip(b0,b1)]
    C=[];M=[];U=[]
    for i in range(n):
        for j in range(n):
            d=p[i]+r[i]*p[j]
            M.append(w[i]*w[j]/d)
            C.append(r[i]*w[j]/d)
            U.append(A(0) if i==j else w[j]/(p[i]-p[j]))
    assert min(M)>0 and min(C)>0
    return pack(w,x,z,C,M,U)
@lru_cache(None)
def strong(si):
    s=slist[si]
    X=[];dX=[];k=[]
    for a,b in zip(mu,r):
        f,d=tr.control(s*a)
        X.append(f)
        dX.append(tr.h*s*a*d)
        k.append((1-f)/b)
    assert all(v>=0 for row in (X,dX,k) for v in row)
    return pack(X,dX,k)

@lru_cache(None)
def weak(ti,den):
    t=tlist[ti]
    W=[];dW=[];ell=[]
    for a,b,c in zip(mu,r,p):
        f,d=tr.control(t*a)
        z=(1-f)/(b*den)
        V=c*z
        ell.append(z)
        W.append(1+V)
        dW.append(tr.h*(V-t*d/den))
    assert all(v>=0 for row in (W,dW,ell) for v in row)
    return pack(W,dW,ell)
def profile(s,alpha):
    # The tangent uses the polynomial without clipping at the first root.
    ks=[];ds=[]
    for a,b in zip(mu,p):
        y=s*(a+1-alpha)
        assert y>0
        e=(-y).exp()
        G=(1-e*tr.horner(tr.PC,y))/y
        H=(G-e*tr.horner(tr.RC,y))/y
        ks.append(s*alpha*G/b)
        ds.append(s*(G+s*alpha*H)/b)
    return ks,ds
def controls(si,den):
    if si==0:return [pack([A(0)]*n)]
    s=slist[si]
    lo=1-rat(1,den)
    if s>rat(2282,100)*den:lo=1-rat(2282,100)/s
    else:assert s<rat(2282,100)*den
    hi=rat(39,40) if si>120 and den==1 else A(1)
    assert 0<=lo and lo<hi and hi<=1
    knots=[lo]
    if s>=3:
        for j in (1040,520,260,130,65,28):
            v=1-rat(j,100)/s
            if lo<v and v<hi:knots.append(v)
            else:assert v<lo or v>hi
    elif s>=rat(3,100):
        knots.extend([lo+(hi-lo)*j/3 for j in (1,2)])
    knots.append(hi)
    assert all(l<u for l,u in zip(knots,knots[1:]))
    v,d=profile(s,knots[0])
    rows=[pack(v)]
    for right in knots[1:]:
        b,f=profile(s,right)
        top=sum(c*(z-y) for y,z,c in zip(v,b,w))
        base=sum(y*c for y,c in zip(d,w))
        assert base>0 and top>0
        step=top/base
        row=[y+h*step for y,h in zip(v,d)]
        assert all(x>0 for x in row)
        rows.append(pack(row))
        v,d=b,f
    return rows
def reference(si,alpha):
    if si==0:return pack([A(0)]*n)
    return pack(profile(slist[si],A(str(alpha)))[0])
def plan(si,den):
    s=slist[si]
    if den==40:
        assert 121<=si<=124
        return 56,1,[(.355,0,32),(.81,33,56)]
    assert den==1 and 0<=si<=134
    if s<.008:return 28,.50,[(.22,0,11),(.60,12,20),(.81,19,28)]
    if s<.04:return 32,.52,[(.22,0,10),(.295,5,16),(.57,13,22),(.81,21,32)]
    if s<.25:return 40,.45,[(.18,0,9),(.355,8,19),(.57,18,28),(.81,26,38),(.98,36,40)]
    if s<1.6:return 40,.57,[(.18,0,10),(.355,6,16),(.375,10,21),(.57,18,29),(.81,27,39),(.95,34,40)]
    if s<4:return 36,.83,[(.18,0,12),(.43,9,21),(.575,16,27),(.77,20,36)]
    if s<21:return 32,1,[(.18,0,10),(.255,5,16),(.4,10,22),(.77,18,32)]
    if si<=120:return 40,1,[(.18,0,9),(.255,5,17),(.335,11,25),(.81,23,40)]
    return 32,.975,[(.29,0,17),(.81,18,32)]

@lru_cache(None)
def library(name):
    lib=ct.CDLL(str(here/name))
    lib.cert58.argtypes=[ct.c_int]*7+[ct.c_void_p]*4
    lib.cert58.restype=ct.c_int
    lib.itest58.argtypes=[ct.c_int]+[ct.c_void_p]*2
    lib.itest58.restype=ct.c_int
    return lib
def proof(si,den,tt,config=None,sr=65,it=6,name='l59proof_lib.so'):
    K,a0,rows=plan(si,den) if config is None else config
    aa=controls(si,den)
    data=np.concatenate([lattice(),strong(si),reference(si,a0),weak(0,1),*aa,*[weak(i,den) for i in tt]])
    assert data.size==2*n*(8+3*n+3+1+3+len(aa)+3*len(tt))
    par=np.array(rows,dtype='d')
    assert all(0<=l<=u<=K and int(l)==l and int(u)==u for th,l,u in rows)
    out=np.full((len(aa),len(tt),K+1),np.nan)
    tm=np.zeros(3)
    ok=library(name).cert58(n,K,len(aa),len(tt),len(rows),sr,it,*[ptr(v)for v in (data,par,out,tm)])
    if ok!=1 or not np.isfinite(out).all():raise ArithmeticError('failed proof calculation')
    return out,tm
def debit(si,t):
    return [634,704,2500,2620][2*int(si<=1)+int(t==0)]
def pilot(si,den,tt,**kw):
    y,tm=proof(si,den,tt,**kw)
    scores=y-np.array([debit(si,t) for t in tt])[None,:,None]*1.e-6
    i,j,k=np.unravel_index(scores.argmin(),scores.shape)
    print('s',si,'%.7g'%float(slist[si]),'g 1/%d'%den,'K',y.shape[2]-1,'a,t',y.shape[:2],'floor %.9f'%y.min(),
          'net %.9f'%scores.min(),'at',int(i),int(tt[j]),int(k),'time',tm.round(3),flush=True)
    return y
if __name__=='__main__':
    tt=[0,1,69,76,85,96,108,115,128,145]
    for si in (sys.argv[1:] or ['78']):
        pilot(abs(int(si)),40 if int(si)<0 else 1,tt)
