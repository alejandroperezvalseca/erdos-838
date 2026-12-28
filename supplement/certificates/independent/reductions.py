"""Independent interval and rational checks for Sections 5 to 8 and 14."""
from math import factorial as fac, comb
from collections import Counter
import flint
from flint import fmpq as Q, fmpq_poly as Pol, arb as A, arb_mat as Mat, arb_poly, ctx
if not __debug__:raise SystemExit("Run with assertions enabled")
ctx.prec=256
ctx.threads=1
H=Q(31,200)
hx=Q(9,25)
X=Pol([0,1])
E=lambda t:A(t).exp()
def dec(s):
    a,b=s.split('.')
    return Q(int(a+b),10**len(b))
def bern(F,l,r,n=None):
    if n is None:n=F.degree()
    G=F(l+(r-l)*X)
    assert G.degree()<=n
    return [sum(G[j]*Q(comb(k,j),comb(n,j)) for j in range(k+1)) for k in range(n+1)]
def positive(F,l,r,depth=0):
    assert depth<30 and F(l)>0 and F(r)>0
    if min(bern(F,l,r))>0:return 1
    m=(l+r)/2
    return positive(F,l,m,depth+1)+positive(F,m,r,depth+1)
def profile():
    # Denominator (sinh(Hv/2)/(Hv/2))^12, triangular inversion.
    den=sum((X*H/2)**(2*i)/fac(2*i+1) for i in range(10)).pow_trunc(12,19)
    t=[Q(1)]
    for i in range(1,19):t.append(-sum(den[j]*t[i-j] for j in range(1,i+1)))
    assert (Pol(t)*den).truncate(19)==1
    p=Pol([0])
    for c in reversed(t):p=X*(p.derivative()-p)+c
    return p
P=profile()
P1=P-P.derivative()
def signs():
    r=dec('19.682')
    assert P(0)==1 and P(dec('19.68'))>0>P(r) and 0<P1(0)<1
    counts=[]
    for f in (P,P1):
        a=f.derivative()
        counts.extend([positive(f-a,Q(0),r),positive(a*a-f*a.derivative(),Q(0),r)])
    counts.append(positive(1+X-P1+P1.derivative(),Q(0),Q(4)))
    for row in ([0,26299,26299,26299,74073,74073],[0,22868,22868,50527,74073,74073]):
        assert all(0<=5*(b-a)<=240000 for a,b in zip(row,row[1:]))
        z=sum(c*comb(5,i)*X**i*(1-X)**(5-i) for i,c in enumerate(row))/100000
        a=Q(173,200)
        for f in (Q(195,1000)-z*(1-X)**2,a-(a+z)*(1-X)**2,Q(1315,1000)-z.derivative()*(1-X)**3):
            while f(0)==0:f=f.right_shift(1)
            counts.append(positive(f,Q(0),Q(1)))
    print('§6.1 and (10) sign checks, leaf counts',counts)
def extension():
    b=Q(1968,100)
    M=Q(4,10**12)*sum(b**i/fac(i) for i in range(64))
    p=P
    for i in range(19):
        assert abs(p(b))<M
        p=p.derivative()
    assert Q(4006,1000)*Q(369,10)*Q(4,10**12)/2<Q(3,10**10)
    qq=[P]
    for i in range(3):qq.append((i+1+X)*qq[i]-X*qq[i].derivative())
    for i,p in enumerate(qq):
        for j in range(p.degree()+1):
            v=fac(i)-fac(j)*p[j]
            assert v==0 if j<=i else v>0
    for i,j,u,v,N in [(0,2,1,1,40),(0,3,1,2,42),(1,3,2,2,42)]:
        c=fac(i)*fac(j)-fac(u)*fac(v)
        r=fac(i)*qq[j]+fac(j)*qq[i]-fac(u)*qq[v]-fac(v)*qq[u]
        s=qq[i]*qq[j]-qq[u]*qq[v]
        assert N>s.degree() and N>=2*r.degree() and c>0
        for n in range(N+1):
            terms=[r[k]*(fac(n)//fac(n-k)) for k in range(min(n,r.degree())+1)]
            d=c*2**n-sum(terms)+fac(n)*s[n]
            assert d==0 if n<=i+j+1 else d>0
        assert c*2**N>sum(map(abs,terms))
        print('§8 product',i,j,u,v,'degrees R,S',r.degree(),s.degree(),'tail from',N)
def spline():
    js=range(-5,7)
    weights=[]
    for j in js:
        q=sum((-1)**l*comb(12,l)*(X-j+6-l)**11 for l in range(7-j))/fac(11)
        assert min(bern(q,Q(0),Q(1)))>=0
        weights.append(q)
    assert sum(weights)==1
    # Transform weights and powers of z to the Bernstein basis in u.
    B=Mat([bern((2*X-1)**i,Q(0),Q(1),30) for i in range(23)])
    W=Mat([bern(q,Q(0),Q(1),30) for q in weights])
    lo,hi=Q(19),Q(20)
    for _ in range(64):
        m=(lo+hi)/2
        if P(m)>0:lo=m
        else:hi=m
    assert P(lo)>0>P(hi)
    pts={Q(0),Q(64)}|{Q(i,2) for i in range(1,128,2)}
    cuts={}
    for j in js:
        a=E(j*H)
        l=Q((lo*2**50/a).floor().unique_fmpz(),2**50)
        r=Q((hi*2**50/a).ceil().unique_fmpz(),2**50)
        assert a*l<lo and a*r>hi
        pts.update([l,r]);cuts[j]=(l,r)
    pts=sorted(pts)
    assert len(pts)==90 and pts[1]==Q(1,2) and pts[-1]==64
    a0=Q(114,10**14); a1=Q(258,10**13)
    assert 64*E(-5*H)>dec('19.682')
    assert 64**3*E(-64)<a0*24**3 and 64**4*E(-64)<a1*24**3
    assert E(6*H)<3 and E(H)<Q(6,5) and E(13*H/2)<4 and H*6<A.pi()/2
    assert sum(abs(P[i])*fac(i) for i in range(19))<10**5
    assert E(30)*10**5+Q(12,11)*E(20)<10**21
    rem=Q(1,10**18)
    # Derivative of the tail in w, sum of k*(1/10)^(k-1), k>=44.
    assert Q(256,11*12**22)+Q(10**21*64*2*44,5*10**43)<rem
    r=[E(H/2)*(H/2)**k/fac(k) for k in range(23)]
    maximum=[(A(0),0),(A(0),0)]
    num=0
    for index,(l,h) in enumerate(zip(pts,pts[1:])):
        c=(l+h)/2 if l else Q(0)
        rad=h-c
        assert rad<=Q(1,2)
        factor=(min(Q(1),l) if l else Q(1))/max(Q(1),(h/20)**3)
        # E_0(z)=exp(-c*r(z)), E'_0=-c*r'*E_0. E_{k+1}=-r E_k/(k+1).
        e=[E(-c*r[0])]
        for n in range(1,23):e.append(-c*sum(i*r[i]*e[n-i] for i in range(1,n+1))/n)
        rows=[e]
        for k in range(1,44):
            e=[-sum(r[i]*e[n-i] for i in range(n+1))/k for n in range(23)]
            rows.append(e)
        target=Mat(rows)*B
        controls=[]; uncertain=[]
        for j in js:
            ll,rr=cuts[j]
            if l>=rr:
                controls.append([A(0)]*44)
                continue
            if h>ll:
                assert (l,h)==(ll,rr)
                uncertain.append(len(controls))
            a=E(j*H)
            p=arb_poly(P)(arb_poly([c*a,a]))
            expc=[E(-a*c)]
            for k in range(1,44):expc.append(-expc[-1]*a/k)
            vals=p*arb_poly(expc)
            controls.append([vals[k] for k in range(44)])
        assert len(uncertain)<=1
        for branch in range(1+len(uncertain)):
            num+=1
            if branch:controls[uncertain[0]]=[A(0)]*44
            diff=Mat(controls).transpose()*W-target
            if not l:assert all(diff[0,i].contains(0) for i in range(31)) # zero by the partition of unity
            by_index=[[A(0)]*31 for _ in range(2)]
            for k in range(0 if l else 1,44):
                p=rad**(k if l else k-1)
                pieces=([diff[k,i].abs_upper() for i in range(31)],
                        [(k*diff[k,i]+(c*(k+1)*diff[k+1,i] if k<43 else 0)).abs_upper() for i in range(31)])
                for j,terms in enumerate(pieces):
                    for i,q in enumerate(terms):by_index[j][i]+=p*q
            sums=[max(v.upper() for v in row) for row in by_index]
            for i,cap in enumerate((a0,a1)):
                val=(sums[i]+rem)/factor
                assert val<cap
                if val.upper()>maximum[i][0].upper():maximum[i]=(val,index)
    assert num==101
    print('§6.1 pieces',len(pts)-1,'branches',num,'normalized maxima and zero-based indices',[(a.str(14),b) for a,b in maximum])
def scales():
    return [A(0)]+[100*E((i-120)*H) for i in range(1,135)], [A(0)]+[E((j-1)*H)/10**6 for j in range(1,146)]
def cuts():
    scalesS,scalesT=scales()
    ix=range(205)
    x=[(i-102)*hx for i in ix]
    mu=[E(-y) for y in x]
    p=[1/(1+y) for y in mu]
    w=[hx*y/(1+y)**2 for y in mu]
    assert sum(w)<Q(3,2)
    for i in ix:assert sum(w[j]/abs(p[j]-p[i]) for j in ix if j!=i)<42
    N=arb_poly(P); N1=arb_poly(P1)
    def ff(y):
        if y>dec('19.682'):return A(0),A(0)
        assert y<dec('19.682')
        val=N(y)
        if val<0:return A(0),A(0)
        assert val>0
        return E(-y)*val, E(-y)*N1(y)
    strong=[];weak=[]
    for s in scalesS:
        t=[ff(s*z) for z in mu]
        strong.append(([v for v,d in t],[s*z*d for z,(v,d) in zip(mu,t)],[(1-t[i][0])/(1-p[i]) for i in ix]))
    for g in (Q(1),Q(1,40)):
        for t in scalesT:
            z=[ff(t*m) for m in mu]
            u=[g*(1-z[i][0])/mu[i] for i in ix]
            weak.append(([1+v for v in u],[u[i]-g*t*z[i][1] for i in ix],[u[i]/p[i] for i in ix]))
    kernel=[[w[i]*w[j]/(p[i]+p[j]-p[i]*p[j]) for j in ix] for i in ix]
    def rho(y):
        if y*y<8:return y*y/8
        assert y*y>8
        return A(1)
    marg=[sum(row) for row in kernel]
    b=Q(1,10**6)
    r=sum(c*rho(b*z) for c,z in zip(marg,mu))/sum(marg)
    z=sum(c*min(A(1),b*m) for c,m in zip(marg,mu))/sum(marg)
    dk=sum(w[i]*rho(b/p[i])/(1-p[i]) for i in ix)
    small=(288*r+Q(173,400)*dk)/(1-z)
    assert small<Q(19,10000)
    print('§7.2 rho,z,dk and charge',*[a.str(14) for a in (r,z,dk,small)])
    J=[sum(w[i]*f[i] for i in ix) for a,d,f in strong]
    def block(I):
        # Three bilinear forms. Use the full J in both blocks for the exterior penalty.
        S={i:sum(w[j]/(p[i]-p[j]) for j in I if i!=j) for i in I}
        C={i:(1-p[i])*sum(kernel[i][j] for j in I)/w[i] for i in I}
        K=Mat([[kernel[i][j] for j in I] for i in I])
        L=Mat([[kernel[i][j]*(2*(S[i]+S[j]+C[i]+C[j])-hx*(1-p[i])*(1-p[j])*(p[i]+p[j])/(p[i]+p[j]-p[i]*p[j])) for j in I] for i in I])
        def vectors(rows):
            return (Mat([[a[i] for i in I] for a,d,f in rows]),Mat([[d[i] for i in I] for a,d,f in rows]),
                    [sum(w[i]*f[i] for i in I) for a,d,f in rows])
        Xs,Xds,jj=vectors(strong);Us,Uds,ll=vectors(weak)
        XP=Mat([[a[i]*max(A(0),J[k]-x[i]) for i in I] for k,(a,d,f) in enumerate(strong)])
        assert all((u-y>0 or u-y<0 or (s==0 and y==0)) for s,u in enumerate(J) for y in (x[i] for i in I))
        V=Us.transpose()
        XK=Xs*K
        F=XK*V
        penalty=XP*K*V+XK*Mat([[a[i]*max(Q(0),-x[i]) for a,d,f in weak] for i in I])
        mass=(Xs*L+hx*(Xds*K))*V+hx*(XK*Uds.transpose())
        return F,penalty,mass,jj,ll
    F,RR,NN,Jfull,lfull=block(ix)
    Fi,Ri,Ni,Ji,li=block(range(102-42,102+53))
    minima={}
    for s in range(135):
        for t in range(292):
            f=F[s,t]; fi=Fi[s,t]
            assert fi>0
            loss=Q(1503,2000)*(f-fi)+Q(39,200)*(RR[s,t]-Ri[s,t]+fi*(Jfull[s]-Ji[s]))+Q(173,400)*(f*lfull[t]-fi*li[t])+Q(39,400)*(NN[s,t]-Ni[s,t])
            d=2*(s<=1)+(t%146==0)
            target=(634,704,2500,2620)[d]
            need=(10**6*loss+(555+1900*(s<=1)+128*(t%146==0))*f)/fi
            assert need<target,(s,t,d,need)
            if d not in minima or (target-need).lower()<minima[d][0]:
                minima[d]=((target-need).lower(),s,t%146,t//146)
    print('§7.3 combinations',135*292)
    for i in sorted(minima):
        margin,s,t,g=minima[i]
        print('b, slack in millionths, s,t,cap',i,margin.str(15),s,t,('1','1/40')[g])
def constants():
    h=hx; beta=Q(7,5); n=102; L=n*h
    a=Q(173,200); z=dec('0.741'); zz=Q(12,5); M=dec('0.195'); C=Q(369,10)
    assert 2*A(3).zeta()/A(2).zeta()<Q(3,2)
    assert 2*E(1)*361<1990 and 1+A(1990).log()<dec('8.6')
    assert 1+A(101).log()<6 and 1+A(361).log()<7
    assert 2*(2*dec('8.6')+Q(3,2))<38
    assert 2*3**5*z<361 and 2*3**4*zz<389
    assert 1/A(beta).cos()<6 and beta+A(6).log()+h<dec('3.6')
    assert 2*(dec('8.6')+Q(3,2)+dec('3.6'))<28
    assert 2+Q(723*53,2)+361*40+Q(389*15,2)<50000
    poisson=50000*((1+72/(E(2*A.pi()*beta/h)-1))**3-1)
    assert poisson<dec('0.000268')
    assert E(1)*max(361*2,19*102)<6000 and E(1)*361<1000
    # Integrals of polynomials in -log p on (0,exp(-L)), divided by exp(-L).
    assert L**2+2*L+2+103*(L+1)+102<(L+105)**2
    assert L**2+2*L+2+3*(L+1)+2<(L+105)**2
    assert 1000*(361+7*361*(L+103)/(L+105)**2)<380000
    assert 2*(a+z)/2<4 and 1+2*((a+z+zz+z)/2+2*z)<30
    assert 4*380000+30*6000<2000000
    omitted=6*E(6*h-L)*(L+105)**2*2000000
    assert omitted<dec('0.000236') and omitted+poisson<dec('0.00055')
    print('§5 Poisson error, truncation, total',*[x.str(14) for x in (poisson,omitted,poisson+omitted)])
    # §6.2. Logit grids and error propagation in the energy.
    assert 2/A(1).cos()/(E(2*A.pi()/h)-1)<Q(1,10**6)
    assert E(h)*(362*E(-L)+E(-2*E(L)))+Q(1,10**6)<Q(1,1000)
    assert (2*C+36+24*h)/dec('0.999')<119
    assert 2+2*h/E(1)<3 and (2*C+3)/dec('0.999')<77
    assert C+2*(1-(1-E(-h)).log())<42
    assert h*(2*n+1)/2==C
    u=Q(114,10**14); v=Q(258,10**13)
    d0=Q(15,10**11); d1=Q(4,10**9)
    assert (1+2*u)*119*u+2*u<d0
    assert d0+(1+2*u)*119*v+154*u+119*u+2*(u+v)*(1+119*u)<d1
    def loss(d,r,k):
        b=74*d+Q(3,2)*k*(1+d)
        return d+a*(158*d+h*r)+2*z*74*d+dec('4.006')*b
    perturb=loss(d0,d1,2001*u)
    assert perturb<Q(1,10**7)
    # Infinite face. The factor 2 covers the derivatives of U and 1/d on the weak axis.
    eps=120*E(-50)
    face=loss(eps,80*eps,eps)+dec('0.00055')*eps
    assert face<Q(1,10**14)
    assert dec('0.000551')*(1-d0)-Q(1,10**7)-Q(4,10**10)>dec('0.00055')
    print('§6 perturbation, face',perturb,face.str(12))
    s,t=scales()
    for b,y in [(s[-1],360),(t[-1],2000)]:assert b*E(-6*H)<y<b*E(-5*H)
    assert s[120]==100 and s[1]<Q(1,10**6) and 9*E(6*H)<dec('22.82')
    assert E(-2*h)<Q(1,2) and 2*E(4*h)+1<10 and s[-1]*E(-101*h)<Q(1,1000)
    assert 158+11*h<162 and 158+2*h<159
    first=dec('0.7515')+M*(162+159)/2+a*4*C/2+2*M*L
    second=dec('0.7525')+M*(316+13*h)/2+a*(4+dec('1.0001'))*C/2+2*M*L
    third=dec('0.2485')+a*(158+3*h)+dec('1.09')*(3*C+Q(1,1000))+2*M*(L+C)
    assert first<128 and second<128 and third<288 and C*s[1]<Q(1,1000)
    assert dec('0.000555')-(128+dec('0.000555'))/fac(11)>dec('0.000551')
    assert dec('0.000555')+Q(128,10**6)<Q(1,1000)
    print('§7.1–2 bounds',first,second,third)
def tangents(s,knots):
    # For (14), prefix ordering implies
    # the comparison at the upper knot for any increasing V.
    grid=[E(-hx*i) for i in range(-42,53)]
    wt=[hx*z/(1+z)**2 for z in grid]
    poly=arb_poly(P); diff=arb_poly(P1)
    def data(alpha):
        k=[];dk=[]
        for mu in grid:
            y=s*(mu+1-alpha)
            assert y>0
            e=E(-y)
            g=(1-e*poly(y))/y
            g1=(g-e*diff(y))/y
            k.append(s*alpha*(1+mu)*g)
            dk.append(s*(1+mu)*(g+s*alpha*g1))
            assert k[-1]>=0 and dk[-1]>0
        return k,dk
    k,dk=data(knots[0])
    for u in knots[1:]:
        right,deriv=data(u)
        delta=sum(w*(r-l) for w,r,l in zip(wt,right,k))
        den=sum(w*d for w,d in zip(wt,dk))
        assert delta>0 and den>0
        prefix=A(0)
        for j,(w,r,l,d) in enumerate(zip(wt,right,k,dk)):
            star=l+d*delta/den
            assert star>0
            prefix+=w*(star-r)
            if j<94:assert prefix>0
        assert prefix.contains(0)
        k,dk=right,deriv
def coverage():
    s,t=scales()
    table=[
        (56,[(0,32),(33,56)]),
        (28,[(0,11),(12,20),(19,28)]),
        (32,[(0,10),(5,16),(13,22),(21,32)]),
        (40,[(0,9),(8,19),(18,28),(26,38),(36,40)]),
        (40,[(0,10),(6,16),(10,21),(18,29),(27,39),(34,40)]),
        (36,[(0,12),(9,21),(16,27),(20,36)]),
        (32,[(0,10),(5,16),(10,22),(18,32)]),
        (40,[(0,9),(5,17),(11,25),(23,40)]),
        (32,[(0,17),(18,32)])]
    thresh=[Q(8,1000),Q(4,100),Q(25,100),Q(16,10),4,21]
    def lt(x,y):
        assert x<y or x>y or x==y
        return x<y
    dist=Counter();total=0;counts=Counter()
    for i,g in [(i,Q(1)) for i in range(135)]+[(i,Q(1,40)) for i in range(121,125)]:
        a=s[i]
        assert (i>120)==lt(100,a)
        if i==0:n=1
        else:
            l=A(1-g); u=A(Q(39,40) if i>120 and g==1 else 1)
            tmp=1-dec('22.82')/a
            if lt(l,tmp):l=tmp
            assert l<u and l>=0 and u<=1
            if lt(a,Q(3,100)):knots=[l,u]
            elif lt(a,3):knots=[l+(u-l)*j/3 for j in range(4)]
            else:
                knots=[l]
                for v in [1040,520,260,130,65,28]:
                    c=1-Q(v,100)/a
                    if lt(l,c) and lt(c,u):knots.append(c)
                knots.append(u)
            assert all(x<y for x,y in zip(knots,knots[1:]))
            n=len(knots)
            tangents(a,knots)
        r=0 if g<1 else next((j for j,z in enumerate(thresh,1) if lt(a,z)),7 if i<=120 else 8)
        K,ranges=table[r]
        allk=set(range(K+1))
        assert set().union(*(set(range(l,u+1)) for l,u in ranges))==allk
        assert set().union(*(set(range(K-u,K-l+1)) for l,u in ranges))==allk
        total+=146*n*(K+1);dist[n]+=1;counts[r]+=1
    assert dist=={1:1,2:72,3:5,4:34,6:7,7:5,8:15}
    groups=sum(dist.values()); controls=sum(x*y for x,y in dist.items())
    assert (groups,controls,len(t)*groups,len(t)*controls,total)==(139,493,20294,71978,2621138)
    print('§§8,12,13 groups by size',sorted(dist.items()),'by table row',sorted(counts.items()),'total',total)
def bridge():
    rows=[(Q(14001,20000),0,Q(77950485925286167,3000000000000000000),134893233714367145),
          (Q(8001,20000),0,Q(5331998405564551,60000000000000000),108017026978962105),
          (Q(2001,20000),0,Q(183741979280013399,1000000000000000000),100085828052214486),
          (Q(1,4),Q(173,200),0,102691086982704856),
          (Q(1,5),Q(7,4),0,100422727111004905)]
    knots=[Q(k,10**8) for k in (38483644,59015102,71562128,72178400,80267226,81978187)]
    D=10**17
    loglo=2*sum(Q(1,(2*j+1)*3**(2*j+1)) for j in range(24))
    u=lo=hi=knots[0]; I=u*u/3; HH=Q(0)
    for (m,a,sig,k),x,y in zip(rows,knots,knots[1:]):
        assert 0<x<y<1
        v=y/x; i=int(m.p);j=int(m.q)
        left=Q(k,D);right=Q(k+1,D)
        vpower=v.p**i*flint.fmpz(D)**j
        assert flint.fmpz(k)**j*v.q**i<=vpower<flint.fmpz(k+1)**j*v.q**i
        u+=(1+a)*(y-x)
        I+=(1+a)*lo*x*(v*v*left-1)/(2+m)
        HH+=sig*hi*(right-1)/(m*x*loglo)
        lo*=v*left; hi*=v*right
        assert 0<lo<hi and 0<u<1
    assert u==Q(2299230081,2500000000)
    ratio=(I+(1-u)*lo)/(HH+hi/knots[-1])
    floor=(ratio*D).floor()
    assert floor==39500988787561045 and ratio>Q(floor,D)
    print('§14 u',u,'floor',floor,'rational lower bound',ratio)
if __name__=='__main__':
    print('python-flint',flint.__version__,'bits',ctx.prec,'threads',ctx.threads)
    constants();signs();extension();coverage();bridge()
    spline()
    cuts()
    print('Checks passed for the reductions and conditional evaluation')
