// Integer checker for the additive restriction of (36i) in Section 5.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>

using U = std::uint64_t;
using I = std::int64_t;
using Wide = unsigned __int128;
using Sum = __int128;

namespace {
constexpr U H=1ULL<<16, P=1ULL<<26, S=1ULL<<58, Q=1ULL<<25;
constexpr U T=1ULL<<32, V=1ULL<<46;
constexpr U sizes[]={12,16,24,32,48,64,96,128,160,192,256,320,384,512,768};
constexpr int levels=sizeof(sizes)/sizeof(sizes[0]);

void need(bool ok) {
    if (!ok) throw std::runtime_error("rejected");
}
struct Interval { U lo,hi; };
U down(Wide x,Wide y) { return U(x/y); }
U up(Wide x,Wide y) { return U((x+y-1)/y); }
U mul(U x,U y) { return U((Wide(x)*y)>>58); }
U mulup(U x,U y) { return U((Wide(x)*y+S-1)>>58); }
U sq(U n) { return n*n; }

// Logarithms with p >= q. Arguments before scaling are at most 2^55.
U log_part(U p,U q) {
    need(p>=q && p<=2*q);
    U z=down(Wide(S)*(p-q),p+q), z2=mul(z,z), r=0;
    for (U j=1;j<=43;j+=2) {
        r+=z/j;
        z=mul(z,z2);
    }
    return 2*r;
}
Interval log_bounds(U p,U q) {
    need(q && q<=p && p<=(1ULL<<55));
    U k=0;
    while (2*q<=p) { q*=2; ++k; }
    static const U log2=log_part(2,1);
    U low=k*log2+log_part(p,q);
    return {low,low+256*(1+k)};
}

// exp(-n/d), with n <= 2^64. First reduce to x=n/(128d) <= 1/2.
// The nested remainder factors 1-x/(j+1)+... are in [0,1].
Interval exp_bounds(Wide n,Wide d) {
    if (!n) return {S,S};
    if (!d || n>=64*d) return {0,1};
    U xl=down(n*S,d*128), xh=up(n*S,d*128);
    U a=0,b=S;
    for (U j=16;j>0;--j) {
        U aa=S-up(Wide(b)*xh,j*S);
        b=S-down(Wide(a)*xl,j*S);
        a=aa;
    }
    for (int j=0;j<7;++j) { a=mul(a,a); b=mulup(b,b); }
    return {a,b};
}

// All inputs of the dilogarithm have denominator P^2, which divides S.
Interval li_small(U n) {
    need(n<=P*P/2);
    U x=n*(S/(P*P)), t=x, a=0;
    for (U j=1;j<=58;++j) { a+=t/(j*j); t=mul(t,x); }
    return {a,a+192};
}
Interval li(U n) {
    if (n<=P*P/2) return li_small(n);
    static const auto h=li_small(P*P/2), z=log_bounds(2,1);
    U a=2*h.lo+mul(z.lo,z.lo), b=2*h.hi+mulup(z.hi,z.hi);
    if (n==P*P) return {a,b};
    auto x=li_small(P*P-n), l=log_bounds(P*P,n), r=log_bounds(P*P,P*P-n);
    U high=x.hi+mulup(l.hi,r.hi);
    return {a>high?a-high:0,b-x.lo-mul(l.lo,r.lo)};
}
U point(U n,U j) { return j*j*(3*n-2*j)*P/(n*n*n); }
struct Mesh {
    int n;
    std::vector<U> p, integral;
    std::vector<Interval> weight;
    explicit Mesh(int m):n(m),p(n+1),integral(n*n),weight(n*n) {
        need(n>=12 && n<=768);
        for (int i=0;i<=n;++i) {
            p[i]=point(n,i);
            if(i) need(p[i]>p[i-1]);
        }
        need(p.front()==0 && p.back()==P);
        std::vector<Interval> L((n+1)*(n+1));
        for (int i=0;i<=n;++i) for (int j=0;j<=n;++j)
            L[i*(n+1)+j]=li((P-p[i])*(P-p[j]));
        for (int i=0;i<n;++i) {
            U check=0;
            for (int j=0;j<n;++j) {
                int k=i*(n+1)+j;
                auto a=L[k], b=L[k+1], c=L[k+n+1], d=L[k+n+2];
                I low=I(a.lo+d.lo)-I(b.hi+c.hi);
                I high=I(a.hi+d.hi)-I(b.lo+c.lo);
                need(high>=0);
                weight[i*n+j]={U(std::max<I>(0,low))/(S/V),up(high,S/V)};
                U y=p[i+1],z=P-y;
                U h=z ? down(Wide(P)*log_bounds(y*P+z*p[j+1],y*P+z*p[j]).lo,z*(S/T))
                      : (p[j+1]-p[j])*(T/P);
                need(h<=20*T);
                check+=h;
                integral[i*n+j]=h;
            }
            need(check<20*T);
        }
    }
};

U P_lower(U height) {
    if (!height) return 0;
    static std::map<U,U> memo;
    auto it=memo.find(height);
    if (it!=memo.end()) return it->second;
    U sum=0;
    for (U j=1;j<256;++j) {
        U x=point(256,j);
        U w=exp_bounds(Wide(sq(height))*(P-x),Wide(H)*H*x).lo;
        sum+=mul(w,log_bounds(point(256,j+1),x).lo);
    }
    need(sum<=12*S);
    memo[height]=sum;
    return sum;
}

// For the two endpoints of x=s*(1/p-1), in units of S.
struct Term { Interval exp; U L; };
Term term(U height,U p) {
    if (!height || p==P) return {{S,S},0};
    if (!p) return {{0,0},0};
    Wide x=Wide(sq(height))*(P-p), y=Wide(H)*H*p;
    Interval w=exp_bounds(x,y);
    U r=0;
    if (x<18*y) {
        U h=down(x*S,y), u=w.lo;
        for (U j=1;j<=26;++j) {
            u=down(Wide(u)*h,Wide(j)*S);
            r+=u/j;
        }
    }
    need(r<=S);
    return {w,r};
}

const std::vector<Term>& terms(const Mesh& mesh,U h) {
    // Limit memory independently of the shape of the subdivision.
    struct Slot { int n=0; U height=0; std::vector<Term> rows; };
    static std::array<Slot,4096> slots;
    auto& slot=slots[(h*8191 + (h>>4)*2957 + mesh.n*151) % slots.size()];
    if (slot.n!=mesh.n || slot.height!=h) {
        slot.rows.resize(mesh.n+1);
        for (int j=0;j<=mesh.n;++j) slot.rows[j]=term(h,mesh.p[j]);
        slot.n=mesh.n;
        slot.height=h;
    }
    return slot.rows;
}
struct Range { U lo,hi; };
struct Box { Range g,x,y; bool face; };

// p has scale P. The mass alpha and the square root of the height have scale H.
// e is a bound for exp(-s*(1/p-alpha)) at scale S.
U factor(U p,U a,U x,U e,bool upper) {
    need(p<=P && a<=H && x<=8*H && e<=S);
    U w=p*a;
    if (w==P*H) {
        Wide z=Wide(Q)*sq(x);
        return Q + (upper?up(z,H*H):down(z,H*H));
    }
    Wide z=Wide(w)*(S-e), t=Wide(P*H-w)*(S/Q);
    return Q+(upper?up(z,t):down(z,t));
}
U field(U p,U a,U x,U e) {
    need(p<=P && a<=H && x<=8*H && e<=S);
    if (p*a==P*H) return down(Wide(Q)*sq(x),H*H+sq(x));
    return down(Wide(Q)*(P*a)*(S-e),Wide(P*H)*S-Wide(p*a)*e);
}
struct Values {
    U e0,e1,b0,b1; // alpha E and the opposite A factors for rho lower, upper
    U prod0,prod1,k0; // A_min, u_min (later A_min*u_min), K_min
    U f0,f1; // (1-p1) and p1 times the lower bound on S_p + K_p
};
std::vector<Values> bounds(const Mesh& mesh,Range mass,Range height,bool infinity) {
    U a=mass.lo, b=mass.hi, x=height.lo, y=height.hi;
    need(a<=b && b<=H && x<=y && y<=8*H);
    std::vector<Values> v(mesh.n);
    if (infinity) {
        need(b<=15*H/16);
        for (int i=0;i<mesh.n;++i) {
            U l=mesh.p[i],r=mesh.p[i+1];
            v[i]={0,0,factor(l,b,0,0,false),factor(r,a,0,0,true),
                  factor(l,a,0,0,false),a*(Q/H),0,0,0};
        }
        return v;
    }
    U base=H*H*H;
    auto g00=exp_bounds(sq(x)*(H-a),base), g01=exp_bounds(sq(x)*(H-b),base);
    auto g10=exp_bounds(sq(y)*(H-a),base), g11=exp_bounds(sq(y)*(H-b),base);
    U G=log_bounds(base+sq(x)*(H-b),base).lo;
    U Z=P_lower(y);
    // Copy one endpoint to allow a cache collision on the next lookup.
    const auto first=terms(mesh,x);
    const auto& last=terms(mesh,y);
    for (int i=0;i<mesh.n;++i) {
        U p=mesh.p[i],r=mesh.p[i+1];
        const Term& far=last[i];
        const Term& near=first[i+1];
        U aE=down(Wide(a)*mul(g10.lo,far.exp.lo),H*(S/Q));
        U bE=up(Wide(b)*mulup(g01.hi,near.exp.hi),H*(S/Q));
        U B0=factor(p,b,y,mulup(g11.hi,far.exp.hi),false);
        U B1=factor(r,a,x,mul(g00.lo,near.exp.lo),true);
        U C=factor(p,a,x,mulup(g00.hi,first[i].exp.hi),false);
        U V0=field(r,a,x,mulup(g00.hi,near.exp.hi));
        U bracket=std::min(far.L,near.L)+mul(far.exp.lo,G)+mul(S-mulup(g01.hi,near.exp.hi),Z);
        U K=down(Wide(a*P)*mul(g10.lo,bracket),Wide(P*H-a*p)*(S/Q));
        v[i]={aE,bE,B0,B1,C,V0,K,0,0};
    }
    return v;
}

U low(const Values& x,const Values& y) {
    return (x.e0*y.b0+x.b0*y.e0)/Q;
}
void prepare(const Mesh& mesh,std::vector<Values>& v,const std::vector<Values>& w) {
    for (auto& x:v)
        need(x.e0<=Q && x.e1<=Q && x.b0<=66*Q && x.b1<=66*Q &&
             x.prod0<=66*Q && x.prod1<=Q && x.k0<=200*Q);
    for (auto& x:w)
        need(x.e0<=Q && x.b0<=66*Q);
    for (int i=0;i<mesh.n;++i) {
        U sum=0;
        for (int j=0;j<mesh.n;++j) {
            U l=low(v[i],w[j]);
            need(l<=Q);
            sum+=l*mesh.integral[mesh.n*i+j];
        }
        U m=std::min(48*Q, v[i].k0+sum/T);
        v[i].f0=m*(P-mesh.p[i+1])/P;
        v[i].f1=m*mesh.p[i+1]/P;
        v[i].prod1=v[i].prod0*v[i].prod1/Q;
    }
}
struct Row { U num,den,an,ad; };
I cost(U r,U w,I shift,Row a) {
    U positive=r*a.num/a.den;
    if (I(r)<=shift) return I(positive);
    U z=U(I(r)-shift);
    if (z*a.ad>=w*a.an) return I(positive+w*a.an/(2*a.ad))-I(z);
    return I(positive)-I((z*z*a.ad+2*a.an*w-1)/(2*a.an*w));
}

// Lower bound of Q times (multiple/4) d (2p-1) (2q-1).
I correction(const Mesh& m,int i,int j,I multiple) {
    I p=m.p[i],r=m.p[i+1],q=m.p[j],s=m.p[j+1],base=P;
    I a=2*p-base,b=2*r-base,c=2*q-base,d=2*s-base;
    I t=std::min({a*c,a*d,b*c,b*d});
    I e=base*base-(t<0?(base-r)*(base-s):(base-p)*(base-q));
    Sum num=Sum(t)*e*multiple,den=Sum(1)<<81;
    return I(num>=0 ? num/den : -((-num+den-1)/den));
}
std::string coeff;
std::size_t cursor=0;

struct Stats { U leaves=0,skip=0,pairs=0; U smallest=Q; U use[5]={}; };

void rectangle(const Box& box,int level,Stats& stats) {
    static std::map<int,Mesh> meshes;
    need(level>=0 && level<levels);
    auto& m=meshes.try_emplace(level,sizes[level]).first->second;
    auto x=bounds(m,{H-box.g.hi,H-box.g.lo},box.x,false);
    auto y=bounds(m,box.g,box.y,box.face);
    prepare(m,x,y);
    prepare(m,y,x);
    Row row=box.face?Row{1,40,1617,125}:Row{1,40,66,5};
    need(cursor<coeff.size() && coeff[cursor]>='0' && coeff[cursor]<='4');
    I multiple=coeff[cursor++]-'0';
    ++stats.use[multiple];
    Sum total=0,norm=0;
    for (int i=0;i<m.n;++i) for (int j=0;j<m.n;++j) {
        const auto& p=x[i]; const auto& q=y[j];
        U l=low(p,q),h=std::min(Q,(p.e1*q.b1+p.b1*q.e1+Q-1)/Q);
        need(l<=h);
        U w=(p.f0*q.prod0+p.f1*q.prod1+q.f0*p.prod0+q.f1*p.prod1)/Q;
        auto mu=m.weight[m.n*i+j];
        I shift=multiple?correction(m,i,j,multiple):0;
        I g=std::min(cost(l,w,shift,row),cost(h,w,shift,row));
        total+=Sum(g)*(g>=0?mu.lo:mu.hi);
        norm+=Sum(h)*mu.hi;
    }
    need(total>0 && norm>0);
    ++stats.leaves;
    stats.pairs+=m.n*m.n;
    stats.smallest=std::min(stats.smallest,U(Q*total/norm));
}

void check(const std::string& data,std::size_t& pos,Box b,Stats& stats) {
    need(pos<data.size());
    char c=data[pos++];
    if(c=='.') {
        U cutoff=4*H*H*H;
        need(sq(b.x.lo)*b.g.lo>=cutoff ||
             (!b.face && (sq(b.y.lo)*(H-b.g.hi)>=cutoff ||
                          (b.g.hi<=H/16 && sq(b.x.lo)>=24*H*H))));
        ++stats.skip;
    } else if (c>='a' && c<'a'+levels) {
        rectangle(b,c-'a',stats);
    } else {
        need(c=='X'||c=='Y'||(c=='Z'&&!b.face));
        Box left=b,right=b;
        Range Box::* r=c=='X'?&Box::g:(c=='Y'?&Box::x:&Box::y);
        auto h=b.*r;
        need(h.hi>=h.lo+2);
        (left.*r).hi=(right.*r).lo=(h.lo+h.hi)/2;
        check(data,pos,left,stats);
        check(data,pos,right,stats);
    }
}
void run(bool face,const std::string& data) {
    Box b{{0,face?15*H/16:H/2},{0,8*H},{0,face?0:3*H},face};
    Stats stats;
    std::size_t pos=0;
    check(data,pos,b,stats);
    need(pos==data.size() && stats.leaves);
    std::cout<<(face?"face":"box")<<" leaves "<<stats.leaves<<" analytic "<<stats.skip
             <<" cells "<<stats.pairs<<" margin/norm "<<stats.smallest<<" / "<<Q<<" counts";
    for(auto count:stats.use) std::cout<<" "<<count;
    std::cout<<std::endl;
}
}  // namespace
int main() {
    try {
        std::string face,box;
        need(bool(std::cin>>coeff));
        need(bool(std::cin>>face));
        run(true,face);
        need(bool(std::cin>>box));
        run(false,box);
        need(cursor==coeff.size());
        std::string extra;
        need(!(std::cin>>extra));
        std::cout<<"checked additive test m=1/40 a=66/5\n";
        return 0;
    } catch (const std::exception& e) {
        std::cerr<<e.what()<<"\n";
        return 1;
    }
}
