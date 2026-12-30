// Bounds for the gains relative to the published [TP] table.
// Single-threaded. This file is called via prepare.py over standard input.
#ifdef NDEBUG
#error Enable assertions
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <type_traits>
#include <iostream>
#include <limits>
#include <vector>

using I = std::int64_t;
static_assert(std::is_same_v<decltype(std::abs(I{})), I>);
using Z = __int128;
using namespace std;
constexpr int N=110, H=48, D=7;
constexpr I U=1000000000, UNIT=100000000, P=64000, K=60000000;
constexpr I T=P*P;
constexpr Z B=Z(K)*K*T;
constexpr I W=P*(I(1)<<32), S=40*(I(1)<<42);
constexpr int R=32, L=H*R;
constexpr I WT=I(1)<<31;
constexpr I DEN=100000000;
constexpr I SAFE=12; // units of 10^-8 per control difference

I down(Z x, Z y) {
    assert(y>0);
    Z d=x/y-(x<0 && x%y!=0);
    assert(d>=numeric_limits<I>::min() && d<=numeric_limits<I>::max());
    return I(d);
}
I get() {
    I v;
    if (!(cin>>v)) throw "input";
    return v;
}

struct Mark {
    I p,upper,width,m,c,h,M;
    I k[D],G[D],V[D],Y[D],S[D];
    void read() {
        p=get(); upper=get(); width=get(); m=get(); c=get(); h=get(); M=get();
        assert(0<=p && p<=upper && upper<=P && width>0 && width<=upper);
        assert(0<m && m<=U && 0<=c && c<=m && 0<=h && h<=U && 0<=M && M<=U);
        for(int i=0;i<D;++i) {
            k[i]=get(); G[i]=get(); V[i]=get(); Y[i]=get(); S[i]=get();
            assert(0<=k[i] && k[i]<=K && 0<=G[i] && G[i]<=U);
            assert(0<=Y[i] && Y[i]<=V[i] && V[i]<=2*U && 0<=S[i] && S[i]<=2*U);
        }
    }
} marks[N];

struct Poly {
    I c0,c1,c2;
    I at(I h) const {
        return (c0*H*H+(c1*H+c2*h)*h)/(10*H*H);
    }
    void set(Z a,Z b,Z c,Z den) {
        assert(den>0);
        c0=I(a/den); c1=I(b/den); c2=I(c/den);
        assert(std::abs(c0)<=32*U && std::abs(c1)<=32*U && std::abs(c2)<=32*U);
    }
};

// The three arguments are the Bernstein coefficients on one third.
inline I quad(I x,I y,I z) {
    if(y>=min(x,z))return min(x,z);
    I a=x-y, b=z-y;
    return y+a*b/(a+b);
}
inline I best(I* a,int step,I border) {
    for(int h=0;h<3;++h) {
        I* v=a+2*step*h;
        border=min(border,quad(v[0],v[step],v[2*step]));
    }
    return border;
}
struct Seven { int32_t x[D]; };
// tag, control index of exp, q tag
static Seven elltab[N][H+1][N];
static I ktab[N][H+1];

void vertex(int i,int j,I total[][D]) {
    const Mark &x=marks[i], &y=marks[j];
    const I r=(P-x.p)*P,s=(P-y.p)*P,d=T-(P-x.p)*(P-y.p);
    const I gp=get(), jp=get(), gq=get(), jq=get();
    assert(min({gp,jp,gq,jq})>=0 && max({gp,jp,gq,jq})<=2*T);
    const Z dmax=T-(P-x.upper)*(P-y.upper);
    const I m=x.m;
    assert(m==y.m && 0<dmax && dmax<=T);
    Z eta[D][D];
    for(int u=0;u<D;++u) for(int v=0;v<D;++v) {
        eta[u][v]=B-Z(K)*(r*x.k[u]+s*y.k[v])-Z(d)*x.k[u]*y.k[v];
        assert(0<=eta[u][v] && eta[u][v]<=B);
    }
    Poly tab[D*D], one,two;
    for(int u=0;u<D;++u) for(int v=0;v<D;++v) {
        int a=u%2,b=v%2;
        Z Gq=eta[u][v-b]*y.G[v+b]+eta[u][v+b]*y.G[v-b];
        Z Gp=eta[u-a][v]*x.G[u+a]+eta[u+a][v]*x.G[u-a];
        Z Sp=eta[u-a][v]*x.S[u+a]+eta[u+a][v]*x.S[u-a];
        Z Lp=Z(K)*(r*K+d*y.k[v]),Lq=Z(K)*(s*K+d*x.k[u]);
        Z Wp=2*Lp*x.V[u], Wq=2*Lq*y.V[v];
        Z Up=2*Lp*x.Y[u], Jp=Z(2)*K*K*jp*x.Y[u], Jq=Z(2)*K*K*jq*y.Y[v];
        tab[D*u+v].set(Gq,Gp-2*(U-m)*eta[u][v]+Sp+Wp+Wq+Up-Jq,-Sp-Up-Jp,2*B);
    }
    one.set(0,Z(m+x.c)*T*U+Z(x.M)*r*(U+x.h),
            -Z(x.c)*(T+gp)*U-Z(x.M)*x.h*(r+jp),Z(T)*U);
    two.set(0,(Z(m)*T-Z(y.c)*gq)*U+Z(y.M)*(s*U-y.h*jq),0,Z(T)*U);

    for(int e=1;e<=H;++e) {
        I A[D*D],ki[D],el[D];
        I cap=min(one.at(e),two.at(e)),low=cap;
        for(int n=0;n<D*D;++n){
            A[n]=tab[n].at(e);
            assert(std::abs(A[n])<=12*UNIT);
        }
        for(int n=0;n<D;++n){
            ki[n]=best(A+D*n,1,cap);
            el[n]=best(A+n,D,cap);
            if(!(n&1))low=min({low,ki[n],el[n]});
        }

        // The unrounded interpolant is at most 2, even on the two strips.
        assert(low>=-UNIT+10);
        for(int n=0;n<D;++n){
            I dk=ki[n]-low-SAFE;
            I dl=el[n]-low-SAFE;
            assert(max(std::abs(dk),std::abs(dl))<8*UNIT);
            total[e][n]+=down(Z(dk)*P*y.width,2*dmax);
            I v=down(Z(dl)*P*y.width,2*dmax);
            assert(std::abs(v)<UNIT);
            elltab[i][e][j].x[n]=int32_t(v);
        }
    }
}

void table() {
    for(auto &x:marks)x.read();
    for(int i=0;i<N;++i){
        I total[H+1][D]={};
        for(int j=0;j<N;++j)vertex(i,j,total);
        for(int e=1;e<=H;++e)ktab[i][e]=*min_element(total[e],total[e]+D);
    }
}

// Logarithms in units of 1/S, with an absolute enclosure of one unit.
struct Lg { I lo,hi; };
Lg lg[L+1];
I mean_hi[N/2];
struct Item { int i,e; I l,h; };
struct Control { I t; I den; vector<Item> weights; };
vector<Control> nodes;

void partition(I t) {
    // t in units 1/S. A negative argument denotes the entire tail.
    I lower[N][H+1]={},upper[N][H+1]={};
    Z total=0;
    auto add=[&](int a,int m,I l,I h){
        assert(0<=l && l<=h);
        int e=m/R,u=m%R;
        lower[a][e]+=l*(R-u-1); upper[a][e]+=h*(R-u);
        lower[a][e+1]+=l*u; upper[a][e+1]+=h*(u+1);
    };
    if(t==0) {
        for(int i=0;i<N;++i){
            lower[i][H]=upper[i][H]=marks[i].width*(W/P)/2*R;
        }
    } else if(t>0) {
        int idx=0;
        for(int m=0;m<L;++m){
            I xl=m==0?0:down(Z(t)*W,t+lg[m].hi);
            I xr=m==0?0:-down(-Z(t)*W,t+lg[m].lo);
            I yl=down(Z(t)*W,t+lg[m+1].hi);
            I yr=-down(-Z(t)*W,t+lg[m+1].lo);
            assert(0<=xl && xl<=xr && xr<yl && yl<=yr && yr<=W);
            while(idx+2<N && marks[idx+1].p*(W/P)<=xl)idx+=2;
            for(int i=idx;i<N && marks[i].p*(W/P)<yr;i+=2){
                I a=marks[i].p*(W/P),b=marks[i+1].p*(W/P);
                // Entire first interval is covered separately in total.
                if(i>0)total+=Z(mean_hi[i/2])*(min(b,yr)-max(a,xl))*(m+1);
                if(m==0)continue;
                I x=max(a,xr),y=min(b,yl);
                if(x>=y)continue;
                Z u=Z(y-x)*(2*b-x-y),v=Z(y-x)*(x+y-2*a);
                add(i,m,down(u,2*(b-a)),-down(-u,2*(b-a)));
                add(i+1,m,down(v,2*(b-a)),-down(-v,2*(b-a)));
            }
        }
        total+=Z(14)*DEN*(W/P)*L;
    } else {
        // t>=4096. Keep 1/(48 R) <= exp(-z) <=1, z=t(1/p-1).
        assert(lg[1].hi*Z(500)<Z(4096)*S);
        assert(marks[N-2].p==P*39/40 && marks[N-1].p==P);
        for(int m=1;m<L;++m){
            I l=down(Z(W)*(lg[m].lo-lg[m+1].hi),S);
            I h=-down(-Z(W)*(lg[m].hi-lg[m+1].lo),S);
            add(N-2,m,0,-down(-Z(h)*2,25));
            add(N-1,m,down(Z(l)*23*499*499,25*500*500),h);
        }
    }
    Control node;
    node.t=t;
    node.den=164500000;
    if(t<0)node.den=DEN;
    if(t>0)node.den=min({node.den,-down(-Z(DEN)*S,t),-down(-total,W*L)});
    for(int i=0;i<N;++i)for(int e=1;e<=H;++e){
        I lo=down(Z(lower[i][e])*WT,W*R);
        I hi=-down(-Z(upper[i][e])*WT,W*R);
        if(hi>0)node.weights.push_back({i,e,lo,hi});
    }
    assert(node.den>0);
    nodes.push_back(std::move(node));
}

void check(int beta){
    I gain=2*DEN, index=-1, win=0;
    for(int j=0;j<int(nodes.size());++j) {
        const auto &z=nodes[j];
        Z kg=0,eg=0;
        I scores[N][D]={};
        I mass=0;
        for(auto [i,e,l,h]:z.weights){
            I delta=ktab[i][e];
            kg+=Z(delta)*(delta>0?l:h);
            if(z.t<0 || z.t>3*S)continue;
            mass+=h;
            for(int q=0;q<N;++q)
                for(int v=0;v<D;++v) {
                    I y=elltab[i][e][q].x[v];
                    scores[q][v]+=y*(y>=0?l:h);
                }
        }
        assert(mass<2*WT);
        for(int q=0;q<N;++q)eg+=*min_element(scores[q],scores[q]+D);
        static_assert(UNIT==DEN);
        I improvement=down(max(Z(0),max(eg,kg))*DEN,Z(WT)*z.den);
        if(improvement<gain){gain=improvement; index=j; win=kg>=eg;}
        if(z.t<0)cout<<"tail "<<improvement<<" ";
    }
    cout<<"beta "<<beta<<" gain "<<gain<<" node "<<index<<" k "<<win<<endl;
}

int main() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    for(int j=1;j<=L;++j){
        lg[j]={get(),get()};
        assert(lg[j].lo>=0 && lg[j].lo<=lg[j].hi && lg[j].hi<=8*S);
    }
    for(I &u:mean_hi){u=get();assert(0<=u && u<=14*DEN);}
    int n=int(get());
    for(int it=0;it<n;++it){
        int beta=int(get());
        table();
        if(!it){
            partition(0);
            for(int k=0;k<34;++k)
                for(int j=40;j<80;++j)
                    partition(I(j)<<(k+20));
            partition(-1);
        }
        check(beta);
    }
}
