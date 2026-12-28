"""Independent Arb checker of Sections 3.1 and 3.4, including seven negative tests."""
import json, hashlib, copy
from functools import lru_cache
from math import comb
from pathlib import Path
import flint
from flint import fmpq as Q, arb as A, arb_mat as Mat, fmpq_poly as Poly
flint.ctx.prec=144
flint.ctx.threads=1
def require(ok,msg):
    if not ok: raise ValueError(msg)
a=Q(173,200)
m=Q(497,2000)
eps=Q(3,2000)
U=Q(1,100)
delta=2*U
g=1+delta**2
astar=Q(39,40)
cstar=Q(31,5000)
jmin=Q(343,100)
D=10**7
threshold=Q(8467,10**8)
endpoints=[[0,26299,26299,26299,74073,74073],[0,22868,22868,50527,74073,74073]]
T=Poly([0,1])
unity=Poly([1])
def bernstein(c):
    n=len(c)-1
    return sum(Q(b,10**5)*comb(n,i)*T**i*(1-T)**(n-i) for i,b in enumerate(c))
Z=[bernstein(c) for c in endpoints]
def ctrl(poly,n,l,r):
    # Coefficients on [l,r] by composition and exact degree elevation.
    f=poly(l+(r-l)*T)
    require(f.degree()<=n,'degree')
    return [sum(f[k]*Q(comb(i,k),comb(n,k)) for k in range(i+1)) for i in range(n+1)]
def cubics():
    mins=[Q(100)]*3
    for i in range(32):
        l,r=Q(i,32),Q(i+1,32)
        y=max(p(1-l) for p in Z)
        chi=y**2/(2*(a+y))
        for p in Z:
            z=p(r)
            dz=min(ctrl(p.derivative(),4,l,r))
            const=(a-z)*(jmin-1-Q(1,40))-2*chi*(Q(165,100)/jmin+Q(26,1000))
            require(a-z>=chi and const>0 and dz>=0,'cubic sign')
            cub=m-T+T**2*(const+dz*jmin*T)/2
            for k in range(16):
                low=min(ctrl(cub,3,(1-l)*k/16,(1-l)*(k+1)/16))
                require(low>Q(49,10000),'cubic')
                mins=list(map(min,mins,[a-z-chi,const,low]))
    print('§3.1 4096 coefficients. Minima for a-Z-chi, bracket and cubic',*[A(x) for x in mins])
def grid(n,kmax):
    return [Q(0)]+[Q(2)**k*(1+Q(j,n)) for k in range(-15,kmax) for j in range(n)]+[Q(2)**kmax]
anchors=grid(3,6)
axis=grid(64,8)+[None]
nb=len(axis)-1
bands=list(map(Q,[0]))+[Q(1,4),Q(1,2),Q(1),Q(2),Q(4),Q(8)]
def leaves(t,box,path):
    require(type(t)==list and len(t) in (2,3) and type(t[0])==int,'node type')
    if len(t)==2:
        n,s=t
        require(type(s)==list,'atom list')
        for atom in s:
            require(type(atom)==list and len(atom)==2 and all(type(x)==int for x in atom),'atom type')
            i,w=atom
            require(0<=i<len(anchors) and w>0,'index or weight')
        yield box,path,Q(n,D),[(anchors[i],Q(w,D)) for i,w in s]
    else:
        d=t[0]
        require(d in (0,1),'axis')
        l,r=box[d]
        mid=(l+r)/2
        for bit,interval in enumerate([(l,mid),(mid,r)]):
            child=list(box)
            child[d]=interval
            yield from leaves(t[bit+1],child,path+str(bit))
def parse(root):
    require(type(root)==list and len(root)==3 and root[:2]==[64,3] and all(type(x)==int for x in root[:2]),'header')
    require(type(root[2])==list and len(root[2])==6,'bands')
    trees={}
    for i,pair in enumerate(root[2]):
        require(type(pair)==list and len(pair)==2,'pair')
        for q,t in enumerate(pair):
            ls=list(leaves(t,[(Q(0),Q(1))]*2,''))
            require(sum((r-l)*(v-u) for ((l,r),(u,v)),*rest in ls)==1,'area')
            trees[i,q]=ls
    require(sum(map(len,trees.values()))==642 and nb==1474 and len(anchors)==65,'size')
    return trees
@lru_cache(None)
def controls(q,l,r):
    p=Z[q](1-T)
    dz=Z[q].derivative()(1-T)
    return [ctrl(f,8,l,r) for f in [unity,p,T,T*p,T,T*T*p,T*T*p,T**3*dz]]
def coef(q,box,xi,ss):
    (l,r),(u,v)=box
    ct=controls(q,l,r)
    cz=[ctrl(T**k,2,u,v) for k in (0,0,0,0,1,1,2,2)]
    rows=[]
    for i in range(9):
        for j in range(3):
            vals=[x[i]*y[j] for x,y in zip(ct,cz)]
            require(min(vals)>=0,'negative coefficient')
            one,p,c,cp,b,cbp,bbp,cbbdz=vals
            d1c=cbbdz/(2*g**2)
            h=cbp-d1c
            require(20*h<=3*c,'C')
            f=A(m-(1+xi)*b)-ss[0]-ss[1]*A(p)
            rows.append([f,A(c),A(cp),A(eps*c),A(max(h,0)),A(min(h,0)),A(bbp/g**2),A(d1c)])
    return Mat(rows)
def log(x): return A(x).log()
def E1(x): return -(-A(x)).ei()
@lru_cache(None)
def G(d): return log(d)+A.const_euler()+E1(d) if d else A(0)
def lfun(v): return log(1+1/v)
def Ufun(d,v):
    if not d: return lfun(v)
    return A(d*v).exp()*(E1(d*v)-E1(d*(1+v)))
def Afun(d,v): return lfun(v)-Ufun(d,v) if v else G(d)
def B(v): return 1/(1+v) if v is not None else Q(0)
def vBl(v): return A(v*B(v))*lfun(v) if v else A(0)
@lru_cache(None)
def R(d,j):
    if j is None: return A(0),A(0)
    x=(1+delta)*j+delta
    b=A(B(j))
    plus=A(astar)*Ufun(d,x)+G(d)*b
    minus=b*lfun(x)
    return ((A(a)*(plus+minus)/2-b*A(cstar))/A(g),
            ((plus-minus)/2+b*log(1+j))/A(g))
def common(f):
    cols=[]
    for l,h in zip(axis,axis[1:]):
        j=1/((1+delta)*h+delta) if h is not None else Q(0)
        lp=A(U*j)+log((1+l)/(l+Q(14,25)*U/(1+delta)))
        lm=log((1+h)/(h+U)) if h is not None else A(0)
        cols.append([A(1),A(j),-lp,-lm,vBl(l).min(vBl(h)),-Afun(f,l)-A(delta*B(l))])
    return list(zip(*cols))
@lru_cache(None)
def pair(d,t):
    return Mat([[R(d,t+h if h is not None else None)[k] for h in axis[1:]] for k in (0,1)])
@lru_cache(None)
def rowB(sign):
    return Mat([[A(B(v)) for v in (axis[:-1] if sign<0 else axis[1:])],[A(0)]*nb])
def check(q,d,com,leaf):
    box,path,xi,s=leaf
    ss=[sum((A(w*z)*R(d,x+y)[k] for x,w in s for y,z in s),A(0)) for k in (0,1)]
    h=rowB(-1 if xi<0 else 1)*A(xi)
    for x,w in s: h+=pair(d,x)*A(2*w)
    matrix=Mat([com[0],*h.tolist(),*com[1:]])
    values=(coef(q,box,xi,ss)*matrix).entries()
    require(len(values)==27*nb,'count')
    # The minimum is diagnostic only. Test every entry individually.
    bound=A(threshold)
    require(all(y>bound for y in values),f'insufficient {q=} {d=} {path=} minimum {min(values)}')
    at=min(range(len(values)),key=values.__getitem__)
    ij,v=divmod(at,nb)
    return values[at],path,divmod(ij,3),v
def constants():
    require(A.const_euler()<G(Q(8))-3*log(2)<log(Q(25,14))<A(Q(58,100)),'Euler')
    e=A.const_e()
    z=Q(74073,100000)
    require(log(40)-(1+1/e)/(2*e)>A(jmin),'J minimum')
    require(z*z/(2*(a+z))<Q(171,1000) and Q(171,1000)*(U+Q(1,39))<cstar,'charge')
    require(A(eps)*e**8>A(1+z*(1+U)),'large eta')
    for p in (Q(0),z):
        require((a+p)*astar/(2*(1+delta))>max(p,p*Q(60,100)+cstar),'Omega')
    require(log(100)+A.const_euler()+A(U)<A(Q(52,10)) and log(2)<A(Q(7,10)),'J and j')
    require(log(Q(1600,39))<A(Q(372,100)),'J+j')
    require(A(2).zeta()<A(Q(165,100)) and 4*A(3).zeta()<3*A(2).zeta(),'zeta')
    for fac,c in [(2,Q(372,100)),(1,Q(59,10))]:
        require(A(fac*(1+Q(741,1000)*(c+3)))*e**(-9)<A(eps),'faces')
    print('Constants OK')
def negative_tests(root,trees,com):
    def reject(fn,tag):
        try: fn()
        except ValueError as exc:
            require(tag in str(exc),'unexpected reason for rejection')
            print('Rejected as expected',str(exc))
        else: raise RuntimeError('negative test accepted')
    for case in ['bands','axis','index or weight','mass','node type']:
        bad=copy.deepcopy(root)
        node=bad[2][0][0]
        if case=='bands': bad[2].pop()
        elif case=='axis': node[0]=2
        else:
            while len(node)==3: node=node[1]
            if case=='node type': node[0]=True
            elif case=='mass': node[1][0][1]=0
            else: node[1][0][0]=65
        reject(lambda:parse(bad),'index or weight' if case=='mass' else case)
    for change in ('xi','atom'):
        bad=copy.deepcopy(root)
        node=bad[2][0][0]
        while len(node)==3: node=node[1]
        if change=='xi': node[0]=100*D
        else: node[1][0][1]=100*D
        leaf=parse(bad)[0,0][0]
        reject(lambda:check(0,Q(0),com,leaf),'insufficient')
def main():
    data=(Path(__file__).resolve().parents[2]/'l29tail.json').read_bytes()
    require(hashlib.sha256(data).hexdigest()=='f51dc3aa2ea1313c2041f0eb6971007c0fb2799087f02b606bbc8bc73d2d6f74','digest')
    root=json.loads(data)
    trees=parse(root)
    print(flint.__version__,flint.ctx.prec,flint.ctx.threads)
    constants()
    cubics()
    total=0
    results=[]
    for i,(d,f) in enumerate(zip(bands,bands[1:])):
        com=common(f)
        if i==0: negative_tests(root,trees,com)
        for q in (0,1):
            ls=trees[i,q]
            low=min(check(q,d,com,leaf) for leaf in ls)
            results.append((low,i,q))
            total+=len(ls)*27*nb
            print('eta',d,f,'q',q,'leaves',len(ls),'observed minimum',low,flush=True)
        pair.cache_clear()
        R.cache_clear()
    require(total==25550316,'total')
    print('OK',total,'>',threshold,'observed minimum',min(results))
if __name__=='__main__': main()
