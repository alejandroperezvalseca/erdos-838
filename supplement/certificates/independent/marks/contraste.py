"""Contraste exacto adicional. No se usa para formar ni aceptar los registros."""
from fractions import Fraction as R
from itertools import product,combinations_with_replacement
from math import comb
from random import Random
rng=Random(832025)
def require(cond):
    if not cond: raise AssertionError
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def sq(h):return [a*a for a in h]
def prod(a,b):return [x*y for x,y in zip(a,b)]
def sub(a,b):return [x-y for x,y in zip(a,b)]
def mul(N,h):return [dot(r,h) for r in N]
def val(p,e,k=0):
    a=[(b+(c-b)*p)/100000 for b,c in zip([0,26299,26299,26299,74073,74073],[0,22868,22868,50527,74073,74073])]
    for _ in range(k):
        a=[(len(a)-1)*(y-x) for x,y in zip(a,a[1:])]
    return sum(c*comb(5-k,i)*e**i*(1-e)**(5-k-i) for i,c in enumerate(a))
def check(st):
    # Tres marcas, N simétrico que domina D B^t por construcción.
    ix=range(3)
    p=R(5,13)
    a=R(173,200)
    B=[R(3,8),R(2,7),R(1,10)]
    D=[R(1,4),R(3,17),R(2,5)]
    E=[R(1,7),R(3,13),R(1,17)]
    b=[R(1,12),R(3,16),R(1,6)]
    J=R(1,3) if st else 0
    x=[-1,0,1]
    B1=[R(0)]*3 if st else b
    D1=[R(0)]*3 if st else E
    N=[[max(D[i]*B[j],D[j]*B[i])+R(1+i+j,15) for j in ix] for i in ix]
    C,T,C1,T1=map(sum,[B,D,B1,D1])
    kap=list(map(sum,N))
    K=[kap[i]-D[i]*C for i in ix]
    M0=[a*(T*B[j]+K[j]+T*b[j]-D[j]*sum(b)) for j in ix]
    M=[T*B[j]-K[j]+2*D[j]*(x[j]-J)+T*b[j]-D[j]*sum(b) for j in ix]
    def energy(e,h):
        z,d=val(p,e),val(p,e,1)
        return (dot(M0,sq(h))+z*(dot(M,sq(h))-dot(h,mul(N,h)))+
                d*(dot(B,h)*dot(D,sq(h))+dot(B1,h)*dot(D1,sq(h))))/2
    def original(e,h):
        z,d=val(p,e),val(p,e,1)
        total=0
        for i,j in product(ix,repeat=2):
            total+=N[i][j]*((a-z)*h[i]**2-z*h[i]*h[j])
            total+=(a+z)*D[i]*(B[j]+b[j])*(h[j]**2-h[i]**2)
            total+=d*(D[i]*B[j]+D1[i]*B1[j])*h[i]**2*h[j]
        total+=2*z*sum(D[i]*(x[i]+C-J)*h[i]**2 for i in ix)
        return total/2
    y=[-R(3,8),-R(5,12),R(1,7)]
    r=[[N[i][j]-(D[i]*B[j]+D[j]*B[i])/2 for j in ix] for i in ix]
    row=list(map(sum,r))
    Ly=sub(prod(y,row),mul(r,y))
    def aux(e,h):
        z,d=val(p,e),val(p,e,1)
        A=[M0[j]+z*(M[j]-row[j]) for j in ix]
        c=-z*dot(y,Ly)/2
        l=[z*u for u in Ly]
        phi=c+dot(l,h)+(dot(A,sq(h))+dot(B,h)*(d*dot(D,sq(h))-z*dot(D,h))+dot(B1,h)*d*dot(D1,sq(h)))/2
        return phi,c,l,A
    def coefficients(e,H,lam):
        z,d=val(p,e),val(p,e,1)
        L=[D[j]*(2*d*H[j]-z) for j in ix]
        Q=[2*d*D1[j]*H[j] for j in ix]
        def cost(b,l,c):
            g=list(map(abs,sub([c*t for t in b],l)))
            return [x*sum(g)/(4*c) for x in g]
        j0,j1=cost(B,L,R(3,8)),cost(B1,Q,R(1,3))
        V,V1=dot(B,H),dot(B1,H)
        W=(d*dot(D,sq(H))-z*dot(D,H))/2
        W1=d*dot(D1,sq(H))/2
        _,c,l,A=aux(e,H)
        out=[]
        for j in ix:
            r=d*lam*(D[j]*sum(B[:j])+D1[j]*sum(B1[:j]))-j0[j]-j1[j]
            g=d*(D[j]*sum(B[j:])+D1[j]*sum(B1[j:]))
            b=V*L[j]+V1*Q[j]
            u=H[j]
            out.append([u*(r*u-b)/2,l[j]+W*B[j]+W1*B1[j]+b/2-r*u+g*u*u/2,(A[j]+r)/2-g*u,g/2])
        return c,out
    cnt=0
    for m in range(7):
        e=R(m,6)
        for lower in range(7-m):
            lam=R(lower,6)
            H=sorted([R(rng.randrange(lower,7-m),6) for _ in ix])
            c,q=coefficients(e,H,lam)
            def polynomial(j,h):return sum(t*h**a for a,t in enumerate(q[j]))
            def lower_bound(h):return c+sum(polynomial(i,h[i]) for i in ix)
            require(lower_bound(H)==aux(e,H)[0])
            marks=[R(j,6) for j in range(lower,7-m)]
            best=[]
            for h in combinations_with_replacement(marks,3):
                cnt+=1
                require(original(e,h)==energy(e,h))
                require(energy(e,h)>=aux(e,h)[0]>=lower_bound(h))
                best.append((h[0],lower_bound(h)))
            v=[c]*len(marks)
            for i in reversed(ix):
                v=[y+polynomial(i,h) for y,h in zip(v,marks)]
                for j in range(len(v)-2,-1,-1):v[j]=min(v[j],v[j+1])
            for j,h in enumerate(marks):require(v[j]==min(u for a,u in best if a>=h))
    print('fuerte' if st else 'débil',cnt,'contrastes exactos de (15), (19), (20) y mínimos')
for st in (False,True):check(st)
