// Verificación independiente de las secciones 9 a 13. clang++ -ffp-model=strict.
#include <immintrin.h>
#include <array>
#include <string_view>
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <bit>
#include <cfenv>
#include <algorithm>
#include <vector>
#include <limits>
#include <ctime>
#pragma STDC FENV_ACCESS ON
using namespace std;
void demand(bool b,const char *s){if(!b){fprintf(stderr,"ERROR %s\n",s);exit(2);}}
void environment(){
    demand(fegetround()==FE_UPWARD && (_mm_getcsr()&0xe040)==0x4000,"ambiente");
    demand(!fetestexcept(FE_INVALID|FE_DIVBYZERO|FE_OVERFLOW),"excepción IEEE");
}
struct I {
    __m128d t;
    I(): t(_mm_setzero_pd()) {}
    I(double a):t(_mm_set_pd(a,-a)){}
    explicit I(__m128d x):t(x){}
    double lo()const{return -t[0];}
    double hi()const{return t[1];}
    double val()const{return (hi()+lo())*0.5;}
    double mag()const{return max(t[0],t[1]);}
};
I operator-(I x){return I(_mm_shuffle_pd(x.t,x.t,1));}
I operator+(I x,I y){return I(_mm_add_pd(x.t,y.t));}
I operator-(I x,I y){return x+(-y);}
I operator*(I x,double a){
    return I(_mm_mul_pd(a>=0?x.t:(-x).t,_mm_set1_pd(fabs(a))));
}
I operator*(double a,I x){return x*a;}
I operator*(I x,I y){
    // Para cada extremo b de y, calcular x*b en las dos vías.
    return I(_mm_max_pd((x*y.lo()).t,(x*y.hi()).t));
}
I& operator+=(I &x,I v){return x=x+v;}
double up(double x,I a){return x*(x>=0?a.hi():a.lo());}
double pos(double x){return max(x,0.0);}
constexpr int n=95, maxk=56;
using V=array<I,n>;
using D=array<double,n>;
using Tab=array<double,maxk+1>;
#define each(i) for(int i=0;i<n;++i)
struct Basis{I mass,C,diff;};
struct Zeta{I z,d,left,right,z1,zp,zm,z3;};
struct Profile{V f,der,field;};
struct Control{V v,excess;};
struct Ref{double theta;int l,u;};
int K,ns,nt,nr;
I a,m0;
V X,dx,xlog;
Basis base[n][n];
Zeta Z[n][maxk+1];
vector<Ref> refs;
vector<Profile> weak;
vector<Control> strong;
I input(){
    double t[2]; demand(fread(t,8,2,stdin)==2,"entrada corta");
    demand(isfinite(t[0])&&isfinite(t[1])&&-t[0]<=t[1],"intervalo");
    return I(_mm_loadu_pd(t));
}
void read_data(){
    static_assert(sizeof(double)==8 && numeric_limits<double>::is_iec559 && endian::native==endian::little);
    demand(scanf("%d%d%d%d",&K,&ns,&nt,&nr)==4 && K>=2&&K<=maxk&&ns>=1&&ns<=8&&nt>=1&&nt<=146&&nr>=1&&nr<=8,"dimensiones");
    refs.resize(nr);
    array<int,maxk+1> cover{};
    for(auto &r:refs){
        demand(scanf("%la%d%d",&r.theta,&r.l,&r.u)==3 && r.theta>=0&&r.theta<=1&&r.l>=0&&r.l<=r.u&&r.u<=K,"referencia");
        for(int h=r.l;h<=r.u;h++)cover[h]++;
    }
    for(int h=0;h<=K;h++)demand(cover[h],"hueco");
    demand(getchar()=='\n',"cabecera");
    a=input();m0=input();
    for(auto &t:xlog)t=input();
    each(i)each(j)base[i][j]={input(),input(),input()};
    each(i)for(int m=0;m<=K;m++)Z[i][m]={input(),input(),input(),input(),input(),input(),input(),input()};
    each(i){X[i]=input();dx[i]=input();}
    strong.resize(ns+1);
    for(auto &s:strong)each(i){s.v[i]=input();s.excess[i]=input();}
    weak.resize(nt);
    for(auto &t:weak)each(i){t.f[i]=input();t.field[i]=input();t.der[i]=input();}
    demand(getchar()==EOF&&!ferror(stdin),"entrada larga");
    double total=0;each(i)each(j)total+=base[i][j].mass.val()*X[i].val();
    demand(total>0&&isfinite(total),"masa inicial");
    // Una escala diádica común para todas las filas y testigos.
    double scale=ldexp(1.,-ilogb(total)-1);
    each(i)each(j)base[i][j].mass=base[i][j].mass*scale;
}
struct Witness{D e,r; D u[n],v[n];};
struct Row {
    V fac,B,D0,D1,B1,kap,M0,M,G,R1;
    I C,T,C1,T1,pi;
};
struct Axis{
    bool st;
    V div[n],divsum;
    Row row[n];
    // N = D C_base^t + diag(fac) div, con div independiente de la fila.
    void make(const Control *control,const Profile *pr){
        st=control!=nullptr;
        auto &f=st?X:pr->f; auto &df=st?dx:pr->der;
        each(j){
            divsum[j]=0.;
            each(l){
                div[j][l]=base[j][l].diff*(j==l?df[j]:f[j]-f[l]);
                divsum[j]+=div[j][l];
            }
        }
        each(i){
            auto &r=row[i]; r=Row{};
            I Cbase,J,A;
            each(j){
                const auto &b=base[i][j];
                r.fac[j]=st?b.mass:b.mass*X[i];
                r.D0[j]=r.fac[j]*f[j];
                r.B[j]=b.C;
                if(st){
                    r.B[j]+=control->v[j];J+=control->v[j];A+=control->excess[j];
                }else{
                    r.D1[j]=r.fac[j];r.B1[j]=pr->field[j];
                    r.T1+=r.D1[j];r.C1+=r.B1[j];A+=r.B1[j];
                }
                r.T+=r.D0[j];r.C+=r.B[j];Cbase+=b.C;
            }
            I S;
            each(j){
                I b=r.B[j],d=r.D0[j],P=r.T*b,CD=r.C*d;
                I extra=st?control->excess[j]:r.B1[j];
                I loc=r.T*extra-d*A;
                I cap=r.kap[j]=d*Cbase+r.fac[j]*divsum[j];
                I residual=cap-CD; S+=residual;
                r.M0[j]=a*(P+residual+loc);
                r.M[j]=P-residual+2*d*(xlog[j]-J)+loc;
                r.G[j]=2*CD+P+2*r.C1*r.D1[j]+r.T1*r.B1[j];
                r.R1[j]=cap-0.5*(CD+P);
            }
            r.pi=r.T+.15*S+1e-26;
        }
    }
};
Axis sf,wk;
void project(D &out,const D&x,const D&w,double l,double u,bool inc){
    double tot[n],mass[n];int end[n],b=0;
    each(j){
        tot[b]=w[j]*x[j];mass[b]=w[j];end[b]=j;
        while(b>0){
            double t1=tot[b-1]*mass[b],t2=tot[b]*mass[b-1];
            if(inc?t1<=t2:t1>=t2)break;
            tot[b-1]+=tot[b];mass[b-1]+=mass[b];end[b-1]=j;b--;
        }
        b++;
    }
    int j=0;
    for(int k=0;k<b;k++){
        double v=clamp(tot[k]/mass[k],l,u);
        demand(isfinite(v),"proyección");
        while(j<=end[k])out[j++]=v;
    }
}
// Solo búsqueda, sin valor probatorio. Derivadas de (15) y del término afín.
struct Point {D e,r;};
struct Search{
    double z[n][6];
    double eval(const Point&pt,Point&grad,Witness*wit=nullptr){
        grad={};double value=0;
        for(auto axis:{&sf,&wk}){
            bool st=axis->st;
            auto &own=st?pt.r:pt.e;auto &opp=st?pt.e:pt.r;
            auto &go=st?grad.r:grad.e;auto &gp=st?grad.e:grad.r;
            D dOpp{};
            each(j)each(l)dOpp[j]+=axis->div[j][l].val()*opp[l];
            each(i){
                auto &r=axis->row[i];
                double e=own[i],c=1-e,b[6];
                for(int j=0;j<6;j++)b[j]=z[i][j];
                for(int k=5;k>=3;k--)for(int j=0;j<k;j++)b[j]=c*b[j]+e*b[j+1];
                double dd=20*(b[0]+b[2]-2*b[1]);
                double lo=c*b[0]+e*b[1],hi=c*b[1]+e*b[2],d=5*(hi-lo),v=c*lo+e*hi;
                double V=0,W=0,Y=0,R=0,baseOpp=0;
                each(j){
                    double h=c-opp[j];
                    V+=r.B[j].val()*h;W+=r.D0[j].val()*h*h;
                    Y+=r.M0[j].val()*h*h;
                    baseOpp+=base[i][j].C.val()*opp[j];
                }
                each(j){
                    double h=c-opp[j];
                    double nh=c*r.kap[j].val()-r.D0[j].val()*baseOpp-r.fac[j].val()*dOpp[j];
                    R+=h*(r.M[j].val()*h-nh);
                    double dh=(r.M0[j].val()+v*r.M[j].val()+d*V*r.D0[j].val())*h-v*nh+.5*d*W*r.B[j].val();
                    if(wit)(st?wit->u[j][i]:wit->v[i][j])=dh;
                    if(st){value+=r.D0[j].val()*(e+opp[j]);dh-=r.D0[j].val();}
                    gp[j]-=dh;go[i]-=dh;
                }
                value+=.5*(Y+v*R+d*V*W);
                go[i]+=.5*(d*R+dd*V*W);
            }
        }
        return value;
    }
    Witness find(const Ref&ref){
        Point w{},pt{},y,g,x,dummy;
        for(auto axis:{&sf,&wk}){
            auto &a=axis->st?w.r:w.e;auto &b=axis->st?w.e:w.r;
            each(i)each(j){
                double t=fabs(axis->row[i].M0[j].val());a[i]+=t;b[j]+=t;
            }
        }
        each(i){
            w.r[i]=max(1e-25,w.r[i]);w.e[i]=max(1e-25,w.e[i]);
            pt.e[i]=.6*ref.theta;pt.r[i]=.6*(1-ref.theta);
            // Las ordenadas de Z se recuperan directamente de la marca.
            double p=1/(1+exp(-xlog[i].val()));
            const int a[]={0,26299,26299,26299,74073,74073},b[]={0,22868,22868,50527,74073,74073};
            for(int j=0;j<6;j++)z[i][j]=(a[j]+p*(b[j]-a[j]))/100000;
        }
        y=pt;double step=.3;
        for(int k=0;k<=64;k++){
            double val=eval(y,g),line=0,norm=0;
            each(i){
                x.e[i]=y.e[i]-step*g.e[i]/w.e[i];x.r[i]=y.r[i]-step*g.r[i]/w.r[i];
            }
            project(x.e,x.e,w.e,0,ref.theta,false);
            project(x.r,x.r,w.r,0,1-ref.theta,false);
            each(i){
                double a=x.e[i]-y.e[i],b=x.r[i]-y.r[i];
                line+=a*g.e[i]+b*g.r[i];norm+=a*a*w.e[i]+b*b*w.r[i];
            }
            if(eval(x,dummy)<=val+line+norm/(2*step)+1e-14){
                each(i){
                    y.e[i]=x.e[i]+k*(x.e[i]-pt.e[i])/(k+3);
                    y.r[i]=x.r[i]+k*(x.r[i]-pt.r[i])/(k+3);
                }
                pt=x;step*=1.13;
            }else{y=pt;step*=.42;}
        }
        Witness wit;wit.e=pt.e;wit.r=pt.r;eval(pt,g,&wit);
        double totalS=0,totalW=0;
        each(i){totalS+=sf.row[i].pi.val();totalW+=wk.row[i].pi.val();}
        each(i)each(j){
            wit.u[i][j]+=sf.row[j].pi.val()/totalS*g.e[i];
            wit.v[i][j]+=wk.row[i].pi.val()/totalW*g.r[j];
            demand(isfinite(wit.u[i][j])&&isfinite(wit.v[i][j]),"transferencia");
        }
        return wit;
    }
};
struct Transfer{
    I fixed,slope,quad;
    V linear,ly;
    D height;
};
Transfer transfer(const Axis &ax,int i,const Witness &w,const Profile *pr,const V &divY){
    bool st=ax.st;
    auto &r=ax.row[i];auto &opp=st?w.e:w.r;
    double own=st?w.r[i]:w.e[i];
    Transfer t;
    I by,dy,cy;
    each(j){
        double y=-opp[j];
        by+=r.B[j]*y;dy+=r.D0[j]*y;cy+=base[i][j].C*y;
    }
    each(j){
        double y=-opp[j];
        I ny=r.D0[j]*cy+r.fac[j]*divY[j];
        t.ly[j]=r.R1[j]*y-ny+0.5*(r.D0[j]*by+r.B[j]*dy);
        t.quad+=t.ly[j]*y;
        I self,other,extra;
        I H=I(1)-own-opp[j];
        if(st){
            self=r.D0[j]-w.v[j][i];other=w.u[j][i];
            extra=r.D0[j]*(m0-H);
        }else{
            self=(r.fac[j]-w.u[i][j])*pr->f[j];other=pr->f[j]*w.v[i][j];
        }
        t.fixed+=extra-self*own+other*(I(1)-opp[j]);
        t.slope+=self-other;t.linear[j]=-other;
        t.height[j]=H.val();
    }
    return t;
}
// Se elige H libre usando las aproximaciones centrales de los coeficientes.
D support(const Row&r,const Transfer&t,const V&A,const V&b,double z,double d,double e,double ref,bool second){
    D H,w,inv,B,D0,B1,D1,a,lin;
    double l=max(0.,ref-e),u=1-e;
    each(j){
        B[j]=r.B[j].val(); D0[j]=r.D0[j].val();B1[j]=r.B1[j].val();D1[j]=r.D1[j].val();
        a[j]=A[j].val();lin[j]=b[j].val();
        w[j]=max(1e-32,fabs(a[j])+d*r.G[j].val()+z*(r.C.val()*D0[j]+r.T.val()*B[j]));
        inv[j]=1.536/w[j];H[j]=clamp(t.height[j],l,u);
    }
    for(int k=0;k<6;k++){
        double v=0,v1=0,u0=0,w0=0,w1=0;
        each(j){
            double h=H[j];
            v+=B[j]*h; u0+=D0[j]*h;w0+=D0[j]*h*h;
            if(second){v1+=B1[j]*h;w1+=D1[j]*h*h;}
        }
        each(j){
            double h=H[j];
            double grad=lin[j]+a[j]*h+0.5*((d*w0-z*u0)*B[j]+v*D0[j]*(2*d*h-z));
            if(second)grad+=d*(.5*w1*B1[j]+v1*D1[j]*h);
            H[j]-=inv[j]*grad;
        }
        project(H,H,w,l,u,true);
    }
    for(auto &v:H)if(v<0x1p-1000)v=0;
    return H;
}
D cauchy(const V&B,I C,const V&L){
    double norm=0;each(j)norm+=fabs(L[j].val());
    double c=max(1e-40,norm/max(C.val(),1e-40));
    demand(c>0&&isfinite(c),"escala Cauchy");
    D cost;double sum=0;
    each(j){cost[j]=(B[j]*c-L[j]).mag();sum+=cost[j];}
    double scale=sum/(4*c);
    for(double &v:cost)v*=scale;
    return cost;
}
I ratio(int m){return I(_mm_div_pd(I(m).t,_mm_set1_pd(K)));}
Tab solve(const Row&r,const Transfer&t,int i,int left,int right,double ref,bool second){
    Tab best;
    best.fill(-numeric_limits<double>::infinity());
    double delta=1./(8*K*K);
    V prefix{},suffix{};
    I f,g;
    each(j){
        prefix[j]=r.D0[j]*f+r.D1[j]*g;
        f+=r.B[j];g+=r.B1[j];
    }
    f=g=I(0);
    for(int j=n-1;j>=0;j--){
        f+=r.B[j];g+=r.B1[j];suffix[j]=r.D0[j]*f+r.D1[j]*g;
    }
    for(int m=0;m<=right;m++){
        auto &z=Z[i][m];auto d=z.d;
        int bottom=max(0,left-m),top=K-m;
        I e=ratio(m),lambda=ratio(bottom);
        I constant=t.fixed+t.slope*e-0.5*z.z*t.quad;
        V A,b,L,Q;
        each(j){
            A[j]=r.M0[j]+z.z*(r.M[j]-r.R1[j]);
            b[j]=t.linear[j]+z.z*t.ly[j];
        }
        D H=support(r,t,A,b,z.z.val(),d.val(),e.val(),ref,second);
        I V0,V1,W0,W1;
        each(j){
            double h=H[j];
            L[j]=r.D0[j]*(d*(2*h)-z.z);
            V0+=r.B[j]*h;
            W0+=r.D0[j]*(d*h-z.z)*h;
            if(second){
                Q[j]=r.D1[j]*d*(2*h);
                V1+=r.B1[j]*h;
                W1+=r.D1[j]*d*h*h;
            }
        }
        D J=cauchy(r.B,r.C,L),J1{};
        if(second)J1=cauchy(r.B1,r.C1,Q);
        double z1=z.z1.hi(),zp=z.zp.hi(),zm=z.zm.hi(),z3=z.z3.hi();
        double p0=z1*(r.C*r.T+r.C1*r.T1).hi()/K;
        double neg=-constant.lo();
        Tab dp{};
        for(int j=n-1;j>=0;j--){
            double h=H[j];
            I R=d*lambda*prefix[j]-J[j]-J1[j],G=d*suffix[j];
            I Dstar=V0*L[j]+V1*Q[j];
            I q0=(R*h-Dstar)*h*0.5;
            I q1=b[j]+0.5*(W0*r.B[j]+W1*r.B1[j]+Dstar+G*h*h)-R*h;
            I q2=0.5*(A[j]+R)-G*h,q3=0.5*G;
            double mp=pos(r.M[j].hi()),mm=pos(-r.M[j].lo()),gg=r.G[j].hi(),mk=mm+r.kap[j].hi();
            p0+=pos(r.M0[j].hi()+max((z.left*r.M[j]).hi(),(z.right*r.M[j]).hi()));
            double p1=z1*(2*mk+gg);
            double p2=.5*(zp*mp+zm*mk)+zm*gg,p3=z3*gg/6;
            neg+=-q0.lo();
            double a1=(-q1.lo()+delta*p1)/K,a2=(-q2.lo()+delta*p2)/(K*K),a3=(-q3.lo()+delta*p3)/(K*K*K);
            double tail=-numeric_limits<double>::infinity();
            for(int h=top;h>=bottom;--h){
                double v=((a3*h+a2)*h+a1)*h+dp[h];
                tail=max(tail,v);dp[h]=tail;
            }
        }
        neg+=delta*p0;
        for(int o=max(left,m);o<=right;o++)best[o]=max(best[o],neg+dp[o-m]);
    }
    return best;
}
using Grid=array<Tab,n>;
Grid compute(const Axis&ax,const Ref&ref,const Witness&w,const Profile*pr){
    Grid grid{};
    int l=ax.st?K-ref.u:ref.l,u=ax.st?K-ref.l:ref.u;
    V divY;
    auto &opp=ax.st?w.e:w.r;
    each(j)each(h)divY[j]+=ax.div[j][h]*(-opp[h]);
    each(i){
        auto &r=ax.row[i];
        if(!ax.st&&X[i].lo()==0&&X[i].hi()==0){
            I own,other,constant;
            double most=0;
            each(j){
                I b=pr->f[j]*w.v[i][j],a=pr->f[j]*(-w.u[i][j]);
                own+=a;other+=b;constant+=a*w.e[i]+b*w.r[j];
                most=max(most,-other.lo());
            }
            for(int h=l;h<=u;h++)grid[i][h]=constant.hi()+(pos(-own.lo())*h+most*(K-h))/K;
        }else{
            auto tr=transfer(ax,i,w,pr,divY);
            auto ans=solve(r,tr,i,l,u,ax.st?1-ref.theta:ref.theta,!ax.st);
            for(int h=l;h<=u;h++)grid[i][ax.st?K-h:h]=ans[h];
        }
    }
    return grid;
}
// Canal de ensayo con las mismas operaciones que el cálculo de las filas.
int main(int argc,char **argv){
    demand(fesetround(FE_UPWARD)==0,"redondeo");environment();
    volatile double tiny=numeric_limits<double>::denorm_min(),one=1.;
    demand(one+tiny>1 && tiny*0.5==tiny && (-tiny)*0.5==0,"subnormales");
    if(argc==2 && string_view(argv[1])=="ensayo"){
        int count;
        demand(scanf("%d",&count)==1 && getchar()=='\n',"casos");
        while(count--){
            I a=input(),b=input();
            for(auto v:{a+b,a-b,a*b}){
                double pair[]={v.lo(),v.hi()};
                demand(fwrite(pair,8,2,stdout)==2,"ensayo");
            }
        }
        environment();return 0;
    }
    demand(argc==1,"argumentos");
    read_data();environment();
    Profile zero{};zero.f.fill(1);
    sf.make(&strong.back(),nullptr);wk.make(nullptr,&zero);
    vector<Witness>wit;
    for(auto &r:refs)wit.push_back(Search().find(r));
    environment();
    double tref=double(clock())/CLOCKS_PER_SEC;
    vector<vector<Grid>> grids(ns,vector<Grid>(nr));
    V mass;
    for(int s=0;s<ns;s++){
        sf.make(&strong[s],nullptr);
        each(i)mass[i]=sf.row[i].T;
        for(int b=0;b<nr;b++)grids[s][b]=compute(sf,refs[b],wit[b],nullptr);
    }
    environment();
    double tstrong=double(clock())/CLOCKS_PER_SEC;
    vector<vector<Tab>> results(ns,vector<Tab>(nt));
    for(int t=0;t<nt;t++){
        const auto &pr=weak[t];wk.make(nullptr,&pr);
        I F;each(i)F+=mass[i]*pr.f[i];
        demand(F.lo()>0&&isfinite(F.hi()),"masa");
        vector<Tab> top(ns);
        for(auto &v:top)v.fill(-numeric_limits<double>::infinity());
        for(int b=0;b<nr;b++){
            auto rows=compute(wk,refs[b],wit[b],&pr);
            for(int h=refs[b].l;h<=refs[b].u;h++){
                double v=0;each(i)v+=rows[i][h];
                for(int s=0;s<ns;s++){
                    double y=v;each(i)y+=up(grids[s][b][i][h],pr.f[i]);
                    double lower=-(y/(y>=0?F.lo():F.hi()));
                    demand(isfinite(lower),"inferior");
                    top[s][h]=max(top[s][h],lower);
                }
            }
        }
        for(int s=0;s<ns;s++)results[s][t]=top[s];
        environment();
    }
    for(auto &v:results)for(auto &a:v){
        for(int h=0;h<=K;h++)demand(isfinite(a[h]),"reparto");
        demand(fwrite(a.data(),8,K+1,stdout)==size_t(K+1),"salida");
    }
    environment();
    fprintf(stderr,"cpu búsqueda %.4f fuertes %.4f débiles %.4f\n",tref,tstrong-tref,double(clock())/CLOCKS_PER_SEC-tstrong);
}
