// Approximate search only. Output is used as free real parameters.
#include <algorithm>
#include <vector>
#include <array>
#include <cmath>
#include <numeric>
#include <cassert>
#include <cstdio>
using namespace std;
using vec=vector<double>;
struct Block{double s,w;int n;};
static inline void project(double *x,const double*w,int n,double l,double u,Block *b){
 int h=0;
 for(int i=0;i<n;++i){
   double z=max(w[i],1.e-36);
   Block t{z*x[i],z,1};
   while(h&&b[h-1].s*t.w>t.s*b[h-1].w){
    const auto &p=b[--h];
    t.s+=p.s;t.w+=p.w;t.n+=p.n;
   }
   b[h++]=t;
 }
 int k=0;
 for(int i=0;i<h;++i){
   double c=clamp(b[i].s/b[i].w,l,u);
   for(int j=0;j<b[i].n;++j)x[k++]=c;
 }
}
static inline array<double,6> jet(const double *z,double x){
 array<double,6> y,v;
 copy_n(z,6,v.begin());
 for(int i=0;i<=5;++i){
   auto row=v;
   for(int a=5-i;a>0;--a)
     for(int j=0;j<a;++j)row[j]+=x*(row[j+1]-row[j]);
   y[i]=row[0];
   for(int j=0;j<5-i;++j)v[j]=(5-i)*(v[j+1]-v[j]);
 }
 return y;
}
static constexpr double A0=.865;
struct Axis{
 int n;
 const double *D,*B,*C,*P,*K,*M,*L,*D1,*B1;
 vec L1,cap,T,frac,b12,cap1,T1,base,diagB,kap,g0,de0,v0,lap,lr,proj,b11,den1,den2;
 Axis(int n0,const double *ptr):n(n0),D(ptr),B(ptr+n*n),C(ptr+2*n*n),P(ptr+3*n*n),K(ptr+4*n*n),M(ptr+5*n*n),L(ptr+6*n*n),D1(ptr+8*n*n),B1(ptr+9*n*n),
    L1(n),cap(n),T(n),frac(n),b12(n*n),cap1(n),T1(n),base(n*n),diagB(n*n),kap(n*n),g0(n*n),de0(n),v0(n),lap(n*n),lr(n),proj(n),b11(n*n),den1(n*n),den2(n*n){
    double tot=0;
    for(int i=0;i<n;++i){
      double ll=0,cc=0,t=0,y=0;
      for(int j=0;j<n;++j){
         int r=i*n+j;
         ll+=L[r];cc+=B[r];t+=D[r];y+=K[r];cap1[i]+=B1[r];T1[i]+=D1[r];
      }
      L1[i]=ll;cap[i]=cc;T[i]=t;frac[i]=t+.15*y+1.e-26;tot+=frac[i];
      double suf=0,suf1=0;
      for(int j=n-1;j>=0;--j){
        int r=i*n+j;
        base[r]=A0*(P[r]+K[r]+L[n*n+r]);
        kap[r]=K[r]+D[r]*cc;
        diagB[r]=M[r]-kap[r]+.5*(D[r]*cc+P[r]);
        suf+=B[r];b11[r]=suf;suf1+=B1[r];b12[r]=suf1;
        den1[r]=D[r]*cc+B[r]*t;
        den2[r]=2*D[r]*cc+B[r]*t+2*D1[r]*cap1[i]+B1[r]*T1[i];
      }
    }
    for(double &f:frac)f/=tot;
 }
 // e first argument is focal deficit, u the other; both unconstrained in search
 double eval(const double*z,const double *e,const double*u,double*ge,double*gu,bool save){
   double val=0;
   for(int i=0;i<n;++i){
     auto r=L+i*n;double x=0;
     for(int j=0;j<n;++j)x+=r[j]*u[j];
     proj[i]=x;
   }
   for(int i=0;i<n;++i){
     auto p=jet(z+6*i,e[i]);
     const double c=1.-e[i],w=p[0],dw=p[1],ddw=p[2];
     double V=0,W=0,U=0,V1=0,W1=0;
     const int b=i*n;
     for(int j=0;j<n;++j){
       int r=b+j;
       double h=c-u[j];
       V+=B[r]*h;W+=D[r]*h*h;U+=D[r]*h;V1+=B1[r]*h;W1+=D1[r]*h*h;
     }
     double q0=0,q1=0,g=0;
     for(int j=0;j<n;++j){
       int r=b+j;
       const double h=c-u[j],nh=D[r]*V+C[r]*(c*L1[j]-proj[j]),mh=M[r]*h-nh;
       const double h1=base[r]*h+w*mh+dw*(V*D[r]*h+.5*W*B[r]+V1*D1[r]*h+.5*W1*B1[r]);
       q0+=base[r]*h*h;q1+=mh*h;
       g+=h1;gu[j]-=h1;
       if(save){
         lap[r]=(M[r]-diagB[r])*h-nh+.5*(D[r]*V+B[r]*U);
         g0[r]=h1;
       }
     }
     double v=.5*(q0+w*q1+dw*(V*W+V1*W1)),d=.5*(dw*q1+ddw*(V*W+V1*W1));
     ge[i]+=d-g;val+=v;
     if(save){de0[i]=d;v0[i]=v;}
   }
   return val;
 }
};
struct Proof{
 int n,K;
 const double *z;
 Axis p,q;
 vec scale,e,grad,baseg;
 vector<Block>block;
 Proof(int n0,int K0,const double*input):n(n0),K(K0),z(input),
    p(n,input+6*n),q(n,input+6*n+10*n*n),scale(2*n),e(2*n),grad(2*n),baseg(2*n),block(n){
    for(int i=0;i<n;++i){
       baseg[i]=p.T[i];baseg[i+n]=q.T[i];
       for(int j=0;j<n;++j){
         scale[i]+=fabs(p.base[i*n+j])+fabs(q.base[j*n+i]);
         scale[i+n]+=fabs(q.base[i*n+j])+fabs(p.base[j*n+i]);
       }
    }
    for(double&u:scale)u=max(1.e-25,u);
 }
 double eval(const vec&x,vec&g,bool save=false){
    g=baseg;double y=-.7515;
    for(int i=0;i<2*n;++i)y+=baseg[i]*x[i];
    y+=p.eval(z,x.data(),x.data()+n,g.data(),g.data()+n,save);
    y+=q.eval(z,x.data()+n,x.data(),g.data()+n,g.data(),save);
    return y;
 }
 double ref(double theta,int steps){
   const int N=2*n;
   for(int i=0;i<N;++i)e[i]=(i<n?theta:1-theta)*.6;
   vec y=e,x(N),g(N);
   double rate=.3;
   for(int step=0;step<steps;++step){
     double v=eval(y,grad);
     for(int i=0;i<N;++i)x[i]=-y[i]+rate*grad[i]/scale[i];
     project(x.data(),scale.data(),n,-theta,0.,block.data());
     project(x.data()+n,scale.data()+n,n,theta-1.,0.,block.data());
     double b=v;
     for(int i=0;i<N;++i){
       x[i]=-x[i];
       double d=x[i]-y[i];b+=d*(grad[i]+.5*d*scale[i]/rate);
     }
     double u=eval(x,g);
     if(u<=b+1.e-14){
       double f=step/(step+3.);
       for(int i=0;i<N;++i)y[i]=x[i]+f*(x[i]-e[i]);
       e.swap(x);rate*=1.13;
     }else{
       y=e;rate*=.42;
     }
   }
   return eval(e,grad,true);
 }
};
