// Ordered profiles, two exterior alternatives and the gain over [TP].
// Single-threaded. This file is called via prepare.py over standard input.
#ifdef NDEBUG
#error Enable assertions
#endif
#include <algorithm>
#include <cstdlib>
#include <type_traits>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <limits>
#include <vector>

using I = std::int64_t;
using Z = __int128;
using namespace std;
static_assert(is_same_v<decltype(std::abs(I{})),I>);
bool revised;
constexpr int N=110, H=48, D=7, F=8;
constexpr I U=1000000000, UNIT=100000000, P=64000, K=60000000;
constexpr I T=P*P;
constexpr Z B=Z(K)*K*T;
constexpr I W=P*(I(1)<<32), S=40*(I(1)<<42);
constexpr int R=64, L=H*R;
constexpr I WT=I(1)<<31;
constexpr I DEN=100000000;
constexpr I SAFE=24; // units of 10^-8 per control difference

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
        assert(0<m && m<=U && 0<=c && c<=m && 0<=h && h<=(revised?M:U) && 0<=M && M<=U);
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
// The state is a bin of k/(1+p k) or its counterpart on the other axis.
constexpr int G=96;
constexpr I ZOOM=1<<18;
struct Range { I lo,hi; } bins[N][G];
void limits(int a) {
    I l=marks[a].upper-marks[a].width,r=marks[a].upper,c=marks[a].k[6];
    for(int h=0;h<G;++h){
        I x=down(Z(3)*ZOOM*h*P*K,Z(c)*(G*P-l*h));
        I y=(h+1==G && r==P)?3*ZOOM:-down(-Z(3)*ZOOM*(h+1)*P*K,Z(c)*(G*P-r*(h+1)));
        bins[a][h]={min(x,3*ZOOM+1),min(y,3*ZOOM)};
    }
}
I value(I x,I y,I z,I t) {
    return down(Z(ZOOM-t)*(ZOOM-t)*x+2*Z(ZOOM-t)*t*y+Z(t)*t*z,ZOOM*ZOOM);
}
I aggregate(const I* row, Range bin) {
    I out=(bin.hi>=3*ZOOM)?row[7]:numeric_limits<I>::max();
    // Equality with the last knot may be assigned to the exterior.
    int n=int(bin.lo/ZOOM);
    for(;n<=2 && n*ZOOM<=bin.hi;++n){
        I l=max(I(0),bin.lo-n*ZOOM), r=min(ZOOM,bin.hi-n*ZOOM);
        I x=row[2*n],y=row[2*n+1],z=row[2*n+2],a=x-y,b=z-y;
        out=min(out,min(value(x,y,z,l),value(x,y,z,r)));
        if(a>0 && b>0 && Z(l)*(a+b)<=Z(a)*ZOOM && Z(a)*ZOOM<=Z(r)*(a+b))
            out=min(out,y+I(Z(a)*b/(a+b)));
    }
    assert(out!=numeric_limits<I>::max());
    return out;
}
struct Profile {
    Z dp[G]={};
    void add(const I *cost, I low=1, I high=1){
        Z prior=dp[G-1];
        for(int j=G-1;j>=0;--j) {
            prior=min(prior,dp[j]);
            dp[j]=prior+Z(cost[j])*(cost[j]<0?high:low);
        }
    }
    Z minimum() const { return *min_element(dp,dp+G); }
};

struct Eight { int32_t x[F]; };
// tag, control index of exp, q tag
static Eight elltab[N][H+1][N];
static I ktab[N][H+1][G];

I peak, loss;
bool original;
I baseline[N][N][H+1];
void vertex(int i,int j,I total[][F]) {
    const Mark &x=marks[i], &y=marks[j];
    const I r=(P-x.p)*P,s=(P-y.p)*P,d=T-(P-x.p)*(P-y.p);
    const I gp=get(), jp=get(), gq=get(), jq=get();
    assert(min({gp,jp,gq,jq})>=0 && max({gp,jp,gq,jq})<=2*T);
    const Z dmax=T-(P-x.upper)*(P-y.upper);
    const I dm=T-(P-x.upper+x.width)*(P-y.upper+y.width);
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
    if (!revised) {
        // h is the constant multiplier of G.
        one.set(0,Z(m+x.c)*T*U+Z(x.M)*r*(U+x.h),
                -Z(x.c)*(T+gp)*U-Z(x.M)*x.h*(r+jp),Z(T)*U);
        two.set(0,(Z(m)*T-Z(y.c)*gq)*U+Z(y.M)*(s*U-y.h*jq),0,Z(T)*U);
    } else {
        // M is the primitive of G at the last knot. h is the primitive
        // of the second, independent profile H at the same point.
        one.set(0,Z(m+x.c)*T+Z(r)*(x.M+x.h),
                -Z(x.c)*(T+gp)-Z(x.h)*(r+jp),T);
        two.set(0,Z(m)*T-Z(y.c)*gq+Z(s)*y.M-Z(y.h)*jq,0,T);
    }

    // Bracket the weight (r+d*l)k on eta=0.
    const I xmax=x.k[D-1], ymax=y.k[D-1];
    assert(xmax>0 && ymax>0);
    const I rl=P-x.upper, rh=rl+x.width, sl=P-y.upper, sh=sl+y.width;
    const Z num=Z(xmax)*T*U;
    const I wlo=down(num,Z(xmax)*T+Z(sh)*(P*K-rl*xmax));
    const I whi=-down(-num,Z(xmax)*T+Z(sl)*(P*K-rh*xmax));
    const I slo=down(Z(sl)*ymax*U,P*K), shi=-down(-Z(sh)*ymax*U,P*K);
    assert(0<=wlo && wlo<=whi && whi<=U && 0<=slo && slo<=shi && shi<=U);
    for(int e=1;e<=H;++e) {
        I A[D*D],ki[F],el[F];
        I cap=min(one.at(e),two.at(e)),low=cap;
        for(int n=0;n<D*D;++n){
            A[n]=tab[n].at(e);
            assert(std::abs(A[n])<=12*UNIT);
        }
        const I first=one.at(e), second=two.at(e);
        const I g=down(Z(m)*e*d*xmax*ymax,10*H*B);
        const I extra=down(Z(g)*min(sl*K,P*xmax),P*xmax);
        auto mix=[](I w,I a,I b){return (w*a+(U-w)*b)/U;};
        const I aux=(m+peak)*e/(10*H);
        for(int n=0;n<D;++n){
            ki[n]=best(A+D*n,1,aux);
            el[n]=best(A+n,D,aux);
            if(!(n&1))low=min({low,ki[n],el[n]});
        }

        assert(low>=-UNIT+10);
        if(original) {
            baseline[i][j][e]=low;
            continue;
        }
        I ref=revised?baseline[i][j][e]:low;
        I debit=revised?max(I(0),ref-low+8):0;
        if(!dm) { assert(ref==low); debit=0; }
        if(e==1)loss=max(loss,debit*H);
        I toll=debit?-down(-Z(debit)*(dmax-dm),dm):0;
        // Last index means exterior. The previous seven are interior.
        ki[D]=min({ki[D-1],first,mix(wlo,first,second+g)});
        el[D]=min({el[D-1],second,mix(slo,second,first+extra)});
        for(int n=0;n<D;++n){
            I w=(first>=second?wlo*n/6:whi);
            I z=(second>=first?slo:shi)*n/6;
            ki[n]=min(ki[n],mix(w,first,second)+g*n/6);
            el[n]=min(el[n],mix(z,second,first)+g*n/6);
        }
        // The unrounded interpolant is at most 2, even on the two strips.
        assert(low>=-UNIT+10);
        for(int n=0;n<F;++n){
            I dk=ki[n]-ref-SAFE-toll;
            I dl=el[n]-ref-SAFE-toll;
            assert(max(std::abs(dk),std::abs(dl))<8*UNIT);
            total[e][n]+=down(Z(dk)*P*y.width,2*dmax);
            I v=down(Z(dl)*P*y.width,2*dmax);
            assert(std::abs(v)<UNIT);
            elltab[i][e][j].x[n]=int32_t(v);
        }
    }
}

void table(bool orig) {
    original=orig;
    peak=0;
    for(auto &x:marks){
        x.read();
        assert(x.upper>=x.width && x.upper<=P);
        peak=max(peak,(P-x.upper+x.width)*x.M/P);
    }
    for(int i=0;i<N;i+=2){
        assert(marks[i].p==(i==0?0:marks[i-1].p));
        assert(marks[i].p+marks[i].width==marks[i].upper);
        assert(marks[i+1].p==marks[i+1].upper && marks[i].upper==marks[i+1].p);
        assert(marks[i].width==marks[i+1].width);
    }
    assert(marks[N-1].p==P);
    for(int i=0;i<N;++i){
        I total[H+1][F]={};
        for(int j=0;j<N;++j)vertex(i,j,total);
        if(orig) continue;
        limits(i);
        for(int e=1;e<=H;++e)
            for(int k=0;k<G;++k)ktab[i][e][k]=aggregate(total[e],bins[i][k]);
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
                I x=max(a,xr),y=max(x,min(b,yl));
                I X=max(a,xl),Y=min(b,yr);
                Z u=Z(y-x)*(2*b-x-y),v=Z(y-x)*(x+y-2*a);
                if (!revised) { X=x; Y=y; }
                Z U0=Z(Y-X)*(2*b-X-Y),V0=Z(Y-X)*(X+Y-2*a);
                add(i,m,down(u,2*(b-a)),-down(-U0,2*(b-a)));
                add(i+1,m,down(v,2*(b-a)),-down(-V0,2*(b-a)));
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
        // The two p chains have fixed endpoint parity and increasing h.
        Profile k[2],qdp;
        I scores[N][F]={};
        I mass=0;
        for(auto [i,e,l,h]:z.weights){
            k[i%2].add(ktab[i][e],l,h);
            if(z.t<0 || z.t>3*S)continue;
            mass+=h;
            for(int q=0;q<N;++q)
                for(int v=0;v<F;++v) {
                    I y=elltab[i][e][q].x[v];
                    scores[q][v]+=y*(y>=0?l:h);
                }
        }
        assert(mass<2*WT);
        if(mass)for(int q=0;q<N;++q) {
            I v[G];
            for(int n=0;n<G;++n)v[n]=aggregate(scores[q],bins[q][n]);
            qdp.add(v);
        }
        Z kg=k[0].minimum()+k[1].minimum(),eg=qdp.minimum();
        static_assert(UNIT==DEN);
        Z best=mass?max(eg,kg):kg;
        assert(best>=0);
        I improvement=down(best*DEN,Z(WT)*z.den);
        if(z.t!=0)improvement-=(loss+L-1)/L;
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
        assert(lg[j].lo>=0 && lg[j].lo<=lg[j].hi && lg[j].hi<=9*S);
    }
    for(I &u:mean_hi){u=get();assert(0<=u && u<=14*DEN);}
    int n=int(get());
    assert(n==5 || n==22);
    revised=(n==5);
    for(int it=0;it<n;++it){
        int beta=int(get());
        loss=0;
        if(revised) table(true);
        table(false);
        if(revised) cout<<"price "<<get()<<" ";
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
