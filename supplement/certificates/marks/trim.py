"""Directed enclosures for the two-list trimming loss on all 205 marks.
Needs python-flint. Run with python -I -B trim.py from this directory.
"""
from pathlib import Path
import sys
from fractions import Fraction as Q
import flint
from flint import arb as A, arb_mat as Mat, ctx
if not __debug__:raise RuntimeError("Run with assertions enabled")
sys.path.insert(0,str(Path(__file__).resolve().parent))
import splinecheck as sc
ctx.prec=182 if len(sys.argv)==1 else int(sys.argv[1])
assert ctx.prec>=182
ctx.threads=1
step=A(31)/200
h=A(9)/25
nodes=range(-102,103)
x=[h*i for i in nodes]
mu=[(-v).exp() for v in x]
p=[1/(1+v) for v in mu]
r=[a*b for a,b in zip(p,mu)]
w=[h*a*b for a,b in zip(p,r)]
P=sc.coeffs(11,Q(31,200),18)
R=sc.minus(P,sc.der(P))
end=Q('19.682')
assert P[0]==1 and sc.val(P,end)<0 and sc.positive(R,end)[1]>0
def coeffs(v):
    return [A(a.numerator)/a.denominator for a in v[::-1]]
PC=coeffs(P)
RC=coeffs(R)
def horner(v,y):
    a=v[0]
    for b in v[1:]:a=a*y+b
    return a
def control(y):
    # f and -f', using that e^-y P decreases up to 19.682, past its first zero.
    if y>A('19.682'):return A(0),A(0)
    assert y<A('19.682')
    z=horner(PC,y)
    if z<0:return A(0),A(0)
    assert z>0
    e=(-y).exp()
    return e*z,e*horner(RC,y)
s=[A(0)]+[100*((i-119)*step).exp() for i in range(134)]
t=[A(0)]+[(i*step).exp()/10**6 for i in range(145)]
assert s[-1]*(-6*step).exp()<360<s[-1]*(-5*step).exp()
assert t[-1]*(-6*step).exp()<2000<t[-1]*(-5*step).exp()
def strong(a):
    c=[control(a*m) for m in mu]
    E=[f for f,d in c]
    dE=[a*m*d for m,(f,d) in zip(mu,c)]
    k=[(1-f)/b for f,b in zip(E,r)]
    J=sum(v*z for v,z in zip(k,w))
    H=[f*(J-u).max(0) for f,u in zip(E,x)]
    return E,dE,k,H
def weak(a):
    c=[control(a*m) for m in mu]
    l=[(1-f)/b for (f,d),b in zip(c,r)]
    V=[v*b for v,b in zip(l,p)]
    dV=[v-a*d for v,(f,d) in zip(V,c)]
    return V,dV,l
def arrays():
    return list(zip(*(strong(a) for a in s))),list(zip(*(weak(a) for a in t)))
def table(data,left,right):
    S,T=data
    I=list(range(102-left,103+right))
    def select(m):
        return Mat([[v[i] for i in I] for v in m])
    E,dE,k,H=map(select,S)
    dV,l=map(select,T[1:])
    c=[];a=[]
    for i in I:
        c.append(sum(w[j]*r[i]/(1-r[i]*r[j]) for j in I))
        a.append(sum(w[j]/(p[i]-p[j]) for j in I if i!=j))
    b=[2*(y+z) for y,z in zip(a,c)]
    M=[];B=[]
    for ii,i in enumerate(I):
        row=[];rowB=[]
        for jj,j in enumerate(I):
            d=1-r[i]*r[j]
            m=w[i]*w[j]/d
            row.append(m)
            rowB.append(m*(b[ii]+b[jj]-h*r[i]*r[j]*(p[i]+p[j])/d))
        M.append(row);B.append(rowB)
    M=Mat(M);B=Mat(B)
    EM=E*M;HM=H*M
    NM=E*B+(dE*M)*h
    weights=Mat([[w[i]] for i in I])
    J=k*weights
    j=l*weights
    # Return the values at g=1 and g=1/40. U=1+g V.
    outputs=[]
    for g in [A(1),A(1)/40]:
        U=Mat([[1+g*v[i] for i in I] for v in T[0]])
        Uneg=Mat([[(1+g*v[i])*(-x[i]).max(0) for i in I] for v in T[0]])
        F=EM*U.transpose()
        N=NM*U.transpose()+(EM*dV.transpose())*(h*g)
        logs=HM*U.transpose()+EM*Uneg.transpose()
        outputs.append((F,N,logs,J,j*g))
    return outputs
limits={
    (40,49):([787,732,2574,2652],232),
    (42,52):([634,704,2500,2620],79),
}
def check(data,full,bounds):
    a,b=bounds
    sub=table(data,a,b)
    for g,(F,N,H,K,J),(f,n,u,k,j) in zip(['1','1/40'],full,sub):
        maxloss=A(0);maxratio=A(0);minweight=A(1)
        groups=[A(0) for _ in range(4)]
        for i in range(len(s)):
            for q in range(len(t)):
                mass=F[i,q];z=f[i,q]
                assert mass>0 and z>0
                miss=mass-z
                loss=(A('0.7515')*miss+A('0.195')*(H[i,q]-u[i,q]+z*(K[i,0]-k[i,0]))
                      +A('0.4325')*(miss*J[q,0]+z*(J[q,0]-j[q,0]))+A('0.0975')*(N[i,q]-n[i,q]))
                err=loss/mass
                share=z/mass
                budget=(loss+A('0.000555')*mass)/z
                key=int(q==0)+2*int(i<=1)
                target=(loss+mass*(555+128*(q==0)+1900*(i<=1))/10**6)/z
                groups[key]=groups[key].max(target)
                if err>maxloss:idx=(i,q)
                maxloss=maxloss.max(err)
                minweight=minweight.min(share)
                maxratio=maxratio.max(budget)
        print(bounds,g,'worst index',idx,'cost',maxloss.str(14),'retained >=',minweight.str(14),'max required',maxratio.str(14),flush=True)
        caps=[int((v*10**6).upper().ceil().unique_fmpz()) for v in groups]
        assert all(v<A(c)/10**6 for v,c in zip(groups,caps))
        goals,debit=limits[bounds]
        assert maxloss*10**6<debit
        assert all(v*10**6<c for v,c in zip(groups,goals))
        print('sufficient in millionths [normal, t0, s0, both]',caps,flush=True)
if __name__=='__main__':
    print('python-flint',flint.__version__,'bits',ctx.prec,'sizes',len(s),len(t),flush=True)
    data=arrays()
    full=table(data,102,102)
    for ab in [(40,49),(42,52)]:check(data,full,ab)
