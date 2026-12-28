// Outward binary64 enclosures. Throughout this header the rounding mode must be FE_UPWARD.
#pragma once
#include <immintrin.h>
#include <limits>
#include <cfenv>
#include <cmath>
#include <stdexcept>
#ifdef __FAST_MATH__
#error fast math is forbidden
#endif
static_assert(std::numeric_limits<double>::is_iec559 && std::numeric_limits<double>::digits==53);
struct ScopedEnv{
    fenv_t old;
    unsigned csr;
    ScopedEnv(){
        csr=_mm_getcsr();
        if(std::feholdexcept(&old))throw std::runtime_error("fenv");
        _mm_setcsr(_mm_getcsr()&~(0x8000u|0x0040u));
        if(std::fesetround(FE_UPWARD) || (_mm_getcsr()&(0x6000u|0x8040u))!=0x4000u){
            std::fesetenv(&old);_mm_setcsr(csr);
            throw std::runtime_error("rounding environment");
        }
    }
    void check() const {
        if(std::fegetround()!=FE_UPWARD || (_mm_getcsr()&(0x6000u|0x8040u))!=0x4000u ||
           std::fetestexcept(FE_INVALID|FE_DIVBYZERO|FE_OVERFLOW))
            throw std::runtime_error("arithmetic exception");
    }
    ~ScopedEnv(){std::fesetenv(&old);_mm_setcsr(csr);}
};
static inline __m128d swap2(__m128d a){return _mm_shuffle_pd(a,a,1);}
static inline __m128d neglo(__m128d a){return _mm_xor_pd(a,_mm_set_pd(0.,-0.));}
static inline __m128d negboth(__m128d a){return _mm_xor_pd(a,_mm_set1_pd(-0.));}
struct I {
    __m128d v;  // lanes are minus the lower endpoint, then the upper endpoint
    I():v(_mm_setzero_pd()){}
    explicit I(__m128d x):v(x){}
    explicit I(double x):v(_mm_set_pd(x,-x)){}
    I(double l,double u):v(_mm_set_pd(u,-l)){}
    inline double neg()const{return _mm_cvtsd_f64(v);}
    inline double lo()const{return -neg();}
    inline double hi()const{return _mm_cvtsd_f64(swap2(v));}
    inline double ab()const{return std::max(hi(),neg());}
    inline double mid()const{return .5*(lo()+hi());}
    inline I operator-()const{return I(swap2(v));}
    inline I operator+(I b)const{return I(_mm_add_pd(v,b.v));}
    inline I operator-(I b)const{return I(_mm_add_pd(v,swap2(b.v)));}
    inline I operator*(double x)const{return I(_mm_mul_pd(x>=0?v:swap2(v),_mm_set1_pd(std::fabs(x))));}
    inline I operator/(double x)const{assert(x>0);return I(_mm_div_pd(v,_mm_set1_pd(x)));}
    inline I operator*(I b)const{
        __m128d ys=_mm_unpackhi_pd(b.v,b.v),ym=negboth(_mm_unpacklo_pd(b.v,b.v));
        // For each endpoint y, consider [-a.lo*y, a.hi*y] and [-a.hi*y, a.lo*y].
        __m128d p=_mm_max_pd(_mm_mul_pd(v,ys),_mm_mul_pd(v,ym));
        __m128d alt=negboth(swap2(v));
        return I(_mm_max_pd(p,_mm_max_pd(_mm_mul_pd(alt,ys),_mm_mul_pd(alt,ym))));
    }
    I& operator+=(I b){v=_mm_add_pd(v,b.v);return *this;}
    I& operator-=(I b){v=_mm_add_pd(v,swap2(b.v));return *this;}
};
inline I operator*(double t,I a){return a*t;}
inline I nonneg(I a){return I(std::max(0.,a.lo()),std::max(0.,a.hi()));}
inline I pos(I a,I b){ // both nonnegative
    return I(_mm_mul_pd(a.v,neglo(b.v)));
}
inline I scale(I a,double t){ // t >= 0
    return I(_mm_mul_pd(a.v,_mm_set1_pd(t)));
}
inline I mpos(I a,I b){ // b nonnegative
    __m128d top=_mm_unpackhi_pd(b.v,b.v),bottom=negboth(_mm_unpacklo_pd(b.v,b.v));
    return I(_mm_max_pd(_mm_mul_pd(a.v,top),_mm_mul_pd(a.v,bottom)));
}
inline I ratio(int n,int d){return I(double(n))/double(d);}
inline double updiv(double n,double d){return _mm_cvtsd_f64(_mm_div_sd(_mm_set_sd(n),_mm_set_sd(d)));}
using boxes=std::vector<I>;
