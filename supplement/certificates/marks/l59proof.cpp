// Pilot of the checker for (53.1), (55.1) and (55.3).
// Build with -O3 -march=x86-64-v3 -std=c++20 -shared -fPIC -frounding-math -ffp-contract=off -fno-fast-math
#include "l58search.hpp"
#include "l58bound.hpp"
#include <chrono>

namespace rig {
static boxes read(const double*& p,int n){
    boxes a(n);
    for(auto &x:a){
        if(!isfinite(p[0]) || !isfinite(p[1]) || p[0]>p[1])throw runtime_error("invalid input enclosure");
        x=I(*p,p[1]);p+=2;
    }
    return a;
}
struct Lattice {
    int n;
    boxes w,x,z,C,M,U;
    Lattice(const double*& p,int n):n(n),w(read(p,n)),x(read(p,n)),z(read(p,6*n)),
                          C(read(p,n*n)),M(read(p,n*n)),U(read(p,n*n)){}
};
struct Strong {
    int n;
    boxes X,deriv,k0,base;
    I mass;
    Strong(const double*&p,const Lattice& lat):n(lat.n),X(read(p,n)),deriv(read(p,n)),k0(read(p,n)),base(n*n){
        for(int i=0;i<n;++i)for(int j=0;j<n;++j){
            int a=i*n+j;
            base[a]=pos(lat.M[a],X[i]);
            mass+=base[a];
        }
        if(!(mass.lo()>0))throw runtime_error("nonpositive reference mass");
        double k=1./mass.mid();
        if(!(isfinite(k)&&k>0.))throw runtime_error("invalid reference scale");
        for(auto&x:base)x=scale(x,k);
        // Keep this scale a power of 2 or an arbitrary positive binary64 number.
        for(auto&x:X)x=scale(x,k);
        for(auto&x:deriv)x=scale(x,k);
    }
};
struct Weak{
    boxes W,deriv,l;
    Weak(const double*& p,int n):W(read(p,n)),deriv(read(p,n)),l(read(p,n)){}
};
struct Shape{
    I v,z;
    double left,right,z1,z2p,z2m,z3;
};
struct Grid{
    int n,k;
    boxes points;
    I delta,eps;
    vector<Shape> shape;
    Grid(const Lattice& t,int K):n(t.n),k(K),points(k+1),delta(::ratio(1,k)),eps(::ratio(1,8*k*k)),shape(n*(k+1)){
       using Jet=array<I,6>;
       vector<Jet> jets(k+1);
       for(int j=0;j<=k;++j)points[j]=::ratio(j,k);
       for(int i=0;i<n;++i){
          for(int j=0;j<=k;++j){
             Jet row;
             copy_n(&t.z[i*6],6,row.begin());
             for(int a=0;a<=5;++a){
                Jet tmp=row;
                for(int d=5-a;d>0;--d)for(int u=0;u<d;++u)
                    tmp[u]=mpos(tmp[u],points[k-j])+mpos(tmp[u+1],points[j]);
                jets[j][a]=tmp[0];
                for(int u=0;u<5-a;++u)row[u]=scale(row[u+1]-row[u],5-a);
             }
          }
          for(int j=0;j<=k;++j){
             int l=max(0,j-1),r=min(k,j+1);
             I w=points[r-l];
             Shape &q=shape[i*(k+1)+j];
             q.v=nonneg(jets[j][0]);q.z=nonneg(jets[j][1]);
             q.left=max(0.,jets[l][0].lo());q.right=jets[r][0].hi();
             q.z1=q.z2p=q.z2m=q.z3=0.;
             for(int a=1;a<=3;++a){
                int d=5-a;
                for(int b=0;b<=d;++b){
                    I v=jets[l][a],fac(1.);
                    for(int e=1;e<=b;++e){
                        fac=scale(pos(fac,w),b-e+1)/(e*(d-e+1));
                        v+=mpos(jets[l][a+e],fac);
                    }
                    if(a==1)q.z1=max(q.z1,v.hi());
                    else if(a==2){q.z2p=max(q.z2p,v.hi());q.z2m=max(q.z2m,v.neg());}
                    else q.z3=max(q.z3,v.hi());
                }
             }
          }
       }
    }
};
struct Model {
    bool strong;
    int n;
    boxes D,B,A,P,K,M,L,extra,D1,B1,kap,diagB,base,den2,suf,suf1;
    boxes L1,cap,T,cap1,T1;
    Model(bool str,int n):strong(str),n(n),D(n*n),B(n*n),A(n*n),P(n*n),K(n*n),M(n*n),L(n*n),extra(n*n),D1(n*n),B1(n*n),
       kap(n*n),diagB(n*n),base(n*n),den2(n*n),suf(n*n),suf1(n*n),L1(n),cap(n),T(n),cap1(n),T1(n){}
    void finish(const Lattice& lat,const boxes& add,I J){
       I a0=::ratio(173,200);
       I Jadd;
       for(int j=0;j<n;++j)Jadd+=add[j];
       for(int i=0;i<n;++i){
           int k=i*n;
           for(int j=n-1;j>=0;--j){
               int a=k+j;
               cap[i]+=B[a];T[i]+=D[a];cap1[i]+=B1[a];T1[i]+=D1[a];L1[i]+=L[a];
               suf[a]=cap[i];suf1[a]=cap1[i];
           }
       }
       for(int i=0;i<n;++i)for(int j=0;j<n;++j){
           int a=i*n+j;
           P[a]=pos(B[a],T[i]);
           K[a]=pos(A[a],L1[j]);
           extra[a]=pos(T[i],add[j])-pos(D[a],Jadd);
           M[a]=P[a]-K[a]+2.*mpos(lat.x[j]-J,D[a])+extra[a];
           kap[a]=K[a]+pos(D[a],cap[i]);
           diagB[a]=M[a]-kap[a]+.5*(pos(D[a],cap[i])+P[a]);
           base[a]=mpos(P[a]+K[a]+extra[a],a0);
           den2[a]=2.*(pos(D[a],cap[i])+pos(D1[a],cap1[i]))+P[a]+pos(B1[a],T1[i]);
       }
    }
    Model(const Lattice& lat,const Strong& st,const boxes& kt):Model(true,lat.n){
        boxes kv(n),add(n);
        I J;
        for(int j=0;j<n;++j){
            I b=st.k0[j],k=kt[j];
            if(!(k.lo()>=0))throw runtime_error("invalid tangent");
            kv[j]=pos(I(min(k.lo(),b.lo()),min(k.hi(),b.hi())),lat.w[j]);
            add[j]=pos(nonneg(k-b),lat.w[j]);
            J+=kv[j];
        }
        for(int i=0;i<n;++i)for(int j=0;j<n;++j){
            int a=i*n+j;
            I dd=i==j?st.deriv[i]:(st.X[i]-st.X[j])*lat.U[a];
            L[a]=nonneg(dd-pos(st.X[i],kv[j]));
            D[a]=st.base[j*n+i];
            B[a]=lat.C[a]+kv[j];
            A[a]=lat.M[j*n+i];
        }
        finish(lat,add,J);
    }
    Model(const Lattice& lat,const Strong& st,const Weak& wk):Model(false,lat.n){
        boxes add(n);
        for(int j=0;j<n;++j)add[j]=pos(lat.w[j],wk.l[j]);
        for(int i=0;i<n;++i)for(int j=0;j<n;++j){
            int a=i*n+j;
            I dd=i==j?wk.deriv[i]:(wk.W[i]-wk.W[j])*lat.U[a];
            L[a]=nonneg(dd);
            D[a]=pos(st.base[a],wk.W[j]);
            B[a]=lat.C[a];A[a]=st.base[a];B1[a]=add[j];D1[a]=st.base[a];
        }
        finish(lat,add,I());
    }
    void dump(vec& y)const{
        for(auto u:{&D,&B,&A,&P,&K,&M,&L,&extra,&D1,&B1})
            for(auto x:*u)y.push_back(x.mid());
    }
};
struct Transfer {
    int n,l,u;
    double theta;
    vec e,R,S;
    Transfer(Proof&ref,int n,int k,const double* par,int sr):n(n),l((int)par[1]),u((int)par[2]),theta(par[0]),R(n*n),S(n*n){
        if(!isfinite(theta)||theta<0||theta>1||l<0||u<l||u>k)throw runtime_error("reference parameters");
        ref.ref(theta,sr);
        e=ref.e;
        for(int i=0;i<n;++i)for(int j=0;j<n;++j){
            R[i*n+j]=ref.p.g0[i*n+j]+ref.p.frac[i]*ref.grad[j+n]; // v
            S[i*n+j]=ref.q.g0[j*n+i]+ref.q.frac[j]*ref.grad[i];   // u
        }
        for(const auto*v:{&e,&R,&S})for(double a:*v)
            if(!isfinite(a)||abs(a)>1.e20)throw runtime_error("nonfinite reference");
    }
};
struct Fit {
    vec h,den,a,b,g;
    vector<Block>block;
    explicit Fit(int n):h(n),den(n),a(n),b(n),g(n),block(n){}
    void choose(const Model &r,const double*u,double e0,int i,double tau,double x,
                int it,const boxes&A,const boxes&lin,I val,I dz){
        int n=r.n,k=i*n;
        double l=max(0.,tau-x),hi=max(l,1.-x),z=val.mid(),zp=dz.mid();
        for(int j=0;j<n;++j){
            int t=k+j;
            h[j]=clamp(1.-e0-u[j],l,hi);
            a[j]=A[j].mid();b[j]=lin[j].mid();
            den[j]=max(1.e-32,fabs(a[j])+zp*r.den2[t].mid()+z*(r.D[t].mid()*r.cap[i].mid()+r.P[t].mid()));
        }
        for(int step=0;step<it;++step){
            double V=0,W=0,V1=0,W1=0;
            for(int j=0;j<n;++j){
                int t=k+j;
                V+=r.B[t].mid()*h[j];W+=.5*r.D[t].mid()*h[j]*(zp*h[j]-z);
                V1+=r.B1[t].mid()*h[j];W1+=.5*zp*r.D1[t].mid()*h[j]*h[j];
            }
            for(int j=0;j<n;++j){
                int t=k+j;
                double d=a[j]*h[j]+b[j]+W*r.B[t].mid()+V*r.D[t].mid()*(zp*h[j]-.5*z)
                                    +W1*r.B1[t].mid()+V1*zp*r.D1[t].mid()*h[j];
                h[j]-=1.536*d/den[j];
            }
            project(h.data(),den.data(),n,l,hi,block.data());
        }
        for(double&v:h){
            if(!(v>=0&&v<=1.00001))throw runtime_error("nonfinite anchor");
            if(v<0x1p-1000)v=0.; // Thus all scalar half-heights below are exact.
        }
    }
};
struct Scratch {
    int n,k;
    Fit fit;
    boxes lu,lap,lin,A,b,L,Q;
    vec absw,absw1,dp,ans;
    Scratch(int n,int k):n(n),k(k),fit(n),lu(n),lap(n),lin(n),A(n),b(n),L(n),Q(n),absw(n),absw1(n),dp(k+1),ans(k+1){}
    // Output is an upper bound on the negative cost in each row.
    void sweep(const Grid& g,const Model& r,const Transfer& tr,const Weak& wk,int it,double*out){
        int off=r.strong?n:0;
        int low=off?k-tr.u:tr.l, high=off?k-tr.l:tr.u;
        double tau=off?1.-tr.theta:tr.theta;
        auto e=tr.e.data()+off,u=tr.e.data()+n-off;
        for(int i=0;i<n;++i){
            I y;
            for(int j=0;j<n;++j)y+=r.L[i*n+j]*u[j];
            lu[i]=y;
        }
        I m0=::ratio(497,2000);
        const double k2=k*k,k3=k2*k;
        for(int i=0;i<n;++i){
            int d=i*n;
            I lu0,lu1,ck,sk,lp;
            I C=r.cap[i],C1=r.cap1[i],T=r.T[i],T1=r.T1[i];
            for(int j=0;j<n;++j){
                int a=d+j;
                lu0+=r.B[a]*u[j];lu1+=r.D[a]*u[j];
                I h0=I(1.)-I(e[i])-I(u[j]);
                int q=off?j*n+i:a;
                I rt=off?I(tr.R[q]):wk.W[j]*tr.R[q],st=off?I(tr.S[q]):wk.W[j]*tr.S[q];
                lin[j]=off?-st:-rt;
                ck-=lin[j]*h0;
                sk+=r.D[a]-rt-st;
                if(off)ck+=mpos(m0-h0,r.D[a]);
            }
            if(!off && T.hi()==0.){
                I sum;double mn=0.;
                for(int j=0;j<n;++j){sum-=lin[j];mn=max(mn,sum.neg());}
                I c=ck-sk*e[i]-sum;
                for(int o=low;o<=high;++o)
                    out[i*(k+1)+o]=c.neg()+g.points[o].hi()*max(0.,(sk+sum).neg())+g.points[k-o].hi()*mn;
                continue;
            }
            for(int j=0;j<n;++j){
                int a=d+j;
                // Anchor -u differs from 1-e[i]-u by a constant.
                I rr=r.kap[a]-.5*(pos(r.D[a],C)+r.P[a]);
                lap[j]=mpos(lu[j],r.A[a])+.5*(mpos(lu0,r.D[a])-mpos(lu1,r.B[a]))-rr*u[j];
                lp-=lap[j]*u[j];
            }
            fill(ans.begin(),ans.end(),-numeric_limits<double>::infinity());
            for(int m=0;m<=high;++m){
                int lowh=max(0,low-m),highh=k-m;
                const Shape& s=g.shape[i*(k+1)+m];
                I z=s.v,zp=s.z;
                I x=g.points[m],ll=g.points[lowh];
                I bias=ck+sk*(x-I(e[i]))-.5*mpos(lp,z);
                for(int j=0;j<n;++j){
                    int a=d+j;
                    A[j]=r.base[a]+mpos(r.diagB[a],z);
                    b[j]=lin[j]+mpos(lap[j],z);
                }
                fit.choose(r,u,e[i],i,tau,x.mid(),it,A,b,z,zp);
                I V,W,V1,W1;
                double ca=0,cb=0;
                for(int j=0;j<n;++j){
                    int a=d+j;
                    double h=fit.h[j];
                    I y=scale(zp,h);
                    V+=scale(r.B[a],h);
                    W+=scale(mpos(y-z,r.D[a]),.5*h);
                    V1+=scale(r.B1[a],h);
                    W1+=scale(pos(y,r.D1[a]),.5*h);
                    L[j]=mpos(2.*y-z,r.D[a]);
                    Q[j]=2.*pos(y,r.D1[a]);
                    ca+=L[j].ab();cb+=Q[j].ab();
                }
                ca=max(1.e-40,updiv(ca,max(C.hi(),1.e-40)));
                cb=max(1.e-40,updiv(cb,max(C1.hi(),1.e-40)));
                if(!(isfinite(ca)&&isfinite(cb)&&ca>0.&&cb>0.))throw runtime_error("invalid cross coefficient");
                double ra=0,rb=0;
                for(int j=0;j<n;++j){
                    int a=d+j;
                    absw[j]=(scale(r.B[a],ca)-L[j]).ab();ra+=absw[j];
                    absw1[j]=(scale(r.B1[a],cb)-Q[j]).ab();rb+=absw1[j];
                }
                ra=updiv(ra,4.*ca);rb=updiv(rb,4.*cb);
                double penal=g.eps.hi()*s.z1*g.delta.hi()*(C.hi()*T.hi()+C1.hi()*T1.hi());
                double minus=bias.neg()+penal;
                fill(dp.begin()+lowh,dp.begin()+highh+1,0.);
                for(int j=n-1;j>=0;--j){
                    int a=d+j;
                    double h=fit.h[j];
                    I G=pos(zp,pos(r.D[a],r.suf[a])+pos(r.D1[a],r.suf1[a]));
                    I pre=pos(r.D[a],nonneg(C-r.suf[a]))+pos(r.D1[a],nonneg(C1-r.suf1[a]));
                    // Choose the computed upper bound for the rank loss itself.
                    I change=pos(pos(zp,ll),pre)-I(ra*absw[j]+rb*absw1[j]);
                    I dif=mpos(L[j],V)+pos(Q[j],V1);
                    I q0=scale(scale(change,h)-dif,.5*h);
                    I q1=b[j]+mpos(W,r.B[a])+pos(W1,r.B1[a])+.5*dif-scale(change,h)+scale(scale(G,h),.5*h);
                    I q2=.5*(A[j]+change)-scale(G,h);
                    I q3=.5*G;
                    double f=r.M[a].hi(),rpos=max(f,0.),rneg=max(0.,r.M[a].neg())+r.kap[a].hi(),g2=r.den2[a].hi();
                    double p0=max(0.,r.base[a].hi()+max(s.left*f,s.right*f));
                    double p1=s.z1*(2.*rneg+g2);
                    double p2=.5*(s.z2p*rpos+s.z2m*rneg)+s.z2m*g2;
                    double p3=updiv(s.z3*g2,6.);
                    minus+=q0.neg()+g.eps.hi()*p0;
                    double b1=updiv(q1.neg()+g.eps.hi()*p1,k);
                    double b2=updiv(q2.neg()+g.eps.hi()*p2,k2);
                    double b3=updiv(q3.neg()+g.eps.hi()*p3,k3);
                    double top=-numeric_limits<double>::infinity();
                    for(int t=highh;t>=lowh;--t){
                        double y=t;
                        double z=dp[t]+((b3*y+b2)*y+b1)*y;
                        top=max(top,z);
                        dp[t]=top;
                    }
                }
                for(int o=max(low,m);o<=high;++o)ans[o]=max(ans[o],minus+dp[o-m]);
            }
            for(int j=low;j<=high;++j)out[i*(k+1)+(off?k-j:j)]=ans[j];
        }
    }
};
static void bench(const double* v){
    if(!(I(v[0],v[1])*I(v[2],v[3])).ab())throw runtime_error("arithmetic test");
    volatile double one=1.;
    if(!(one+0x1p-54>one))throw runtime_error("rounding test");
    if(!(::ratio(1,10).lo()<::ratio(1,10).hi() && ::ratio(173,200).lo()<::ratio(173,200).hi()))
        throw runtime_error("inexact ratio test");
}
void verify(int n,int K,int na,int nt,int nr,int sr,int it,const double* input,const double* par,double*out,double*timing){
    if(!(n>1 && n<=256 && K>=2 && K<=256 && nr>0 && nt>0 && na>0))throw runtime_error("dimension");
    using watch=chrono::steady_clock;
    auto stamp=watch::now();
    ScopedEnv guard;
    bench(input);
    Lattice lat(input,n);
    Strong st(input,lat);
    boxes target=read(input,n);
    Weak nil(input,n);
    for(int i=0;i<n;++i){
        if(nil.W[i].lo()!=1.||nil.W[i].hi()!=1.||nil.deriv[i].ab()!=0.||nil.l[i].ab()!=0.)
            throw runtime_error("invalid zero profile");
    }
    Model p0(lat,st,nil),q0(lat,st,target);
    vec h;
    for(I x:lat.z)h.push_back(x.mid());
    p0.dump(h);q0.dump(h);
    Proof ref(n,K,h.data());
    vector<Transfer> transfers;
    vector<bool> seen(K+1);
    guard.check();
    if(fesetround(FE_TONEAREST))throw runtime_error("reference environment");
    for(int i=0;i<nr;++i){
        transfers.emplace_back(ref,n,K,par+3*i,sr);
        const auto&t=transfers.back();
        for(int j=t.l;j<=t.u;++j)seen[j]=true;
    }
    if(!all_of(seen.begin(),seen.end(),[](bool y){return y;}))throw runtime_error("coverage");
    if(fesetround(FE_UPWARD))throw runtime_error("proof environment");
    guard.check();
    Grid g(lat,K);
    Scratch d(n,K);
    int len=n*(K+1);
    vec big(na*nr*len),small(nr*len);
    auto prep=watch::now();
    for(int a=0;a<na;++a){
        boxes k=read(input,n);
        Model q(lat,st,k);
        for(int r=0;r<nr;++r)
            d.sweep(g,q,transfers[r],nil,it,big.data()+(a*nr+r)*len);
    }
    guard.check();
    auto mid=watch::now();
    for(int b=0;b<nt;++b){
        Weak wk(input,n);
        Model p(lat,st,wk);
        I mass;
        for(auto z:p.T)mass+=z;
        if(!(mass.lo()>0.&&isfinite(mass.hi())))throw runtime_error("zero mass");
        for(int r=0;r<nr;++r)
            d.sweep(g,p,transfers[r],wk,it,small.data()+r*len);
        for(int a=0;a<na;++a){
            double* y=out+(a*nt+b)*(K+1);
            fill(y,y+K+1,-numeric_limits<double>::infinity());
            for(int r=0;r<nr;++r){
                auto* v=big.data()+(a*nr+r)*len;
                auto* w=small.data()+r*len;
                for(int j=transfers[r].l;j<=transfers[r].u;++j){
                    double x=0.;
                    for(int i=0;i<n;++i){
                        int slot=i*(K+1)+j;
                        double z=v[slot];
                        x+=w[slot]+z*(z>=0?wk.W[i].hi():wk.W[i].lo());
                    }
                    x=updiv(x,x>=0?mass.lo():mass.hi());
                    if(!isfinite(x))throw runtime_error("nonfinite proof");
                    y[j]=max(y[j],-x);
                }
            }
        }
        guard.check();
    }
    auto end=watch::now();
    timing[0]=chrono::duration<double>(prep-stamp).count();
    timing[1]=chrono::duration<double>(mid-prep).count();
    timing[2]=chrono::duration<double>(end-mid).count();
    guard.check();
}
}
extern "C" int cert58(int n,int K,int na,int nt,int nr,int sr,int it,const double*input,const double*par,double*out,double*timing){
    try{rig::verify(n,K,na,nt,nr,sr,it,input,par,out,timing);return 1;}
    catch(const exception&e){fprintf(stderr,"cert58 failure: %s\n",e.what());return 0;}
}
extern "C" int itest58(int n,const double*p,double*out){
    try{
       ScopedEnv guard;
       for(int i=0;i<n;++i){
           I a(p[0],p[1]),b(p[2],p[3]);
           for(I u:{a+b,a-b,a*b,mpos(a,nonneg(b)),pos(nonneg(a),nonneg(b)),a*p[2],a/37.}){
               *out++=u.lo();*out++=u.hi();
           }
           p+=4;
       }
       guard.check();
       return 1;
    }catch(...){return 0;}
}
