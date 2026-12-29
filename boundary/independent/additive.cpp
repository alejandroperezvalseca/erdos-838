// Use the independently bounded fields of Sharper bounds, Section 10.8.
// This driver receives the mesh tables and the correction digit for each leaf.
#define main original_widening_main
#include "../../sharper-bounds/certificates/independent/widening/cells.cpp"
#undef main

// Lower bounds for d (2p-1)(2q-1). The factors here are exact binary64
// numbers with denominator 2^52. One nextafter covers each multiplication.
static vec coefficients(const Mesh &m) {
    vec out;
    for (i64 i = 0; i < m.n; ++i) {
        for (i64 j = 0; j < m.n; ++j) {
            i64 low = PU * PU;
            for (int h : {0, 1})
                for (int k : {0, 1})
                    low = std::min(low, (2*m.z[i+h]-PU)*(2*m.z[j+k]-PU));
            int k = low < 0;
            i64 d = PU*PU - (PU-m.z[i+k])*(PU-m.z[j+k]);
            double c = std::ldexp(double(low), -52) * std::ldexp(double(d), -52);
            out.push_back(c == 0 ? 0 : std::nextafter(c, -INFINITY));
        }
    }
    return out;
}

static double score(double r, double c, double energy) {
    // An upper bound for the positive part of the linear coefficient.
    double z = up(std::max(0.0, r-c));
    double penalty = z >= energy ? z-0.5*energy : z*z/(2*energy);
    return dn(1.0/40)*r - up(penalty);
}

static void evaluate(const Mesh &m, const vec &coeff, P1Table &p1, double ln2) {
    i64 g0=geti(), g1=geti(), s0=geti(), s1=geti(), t0=geti(), t1=geti();
    i64 digit=geti();
    bool face = t1 < 0;
    Axis x = make_axis(m, GU-g1, GU-g0, s0, s1, ln2, p1);
    Axis y = make_axis(m, g0, g1, t0, t1, ln2, p1);
    double a = dn(face ? 1617.0/125 : 66.0/5);
    // Only the fields and upper density sum are needed from this call.
    Row row = {dn(1.0/40), a};
    Row rows[2] = {row, row};
    vec fields;
    fields.reserve(3*coeff.size());
    auto density = cell_sums(m, x, y, rows, &fields).density;
    double pos = 0, neg = 0;
    for (size_t t = 0; t < coeff.size(); ++t) {
        double product = (0.25*digit)*coeff[t];
        double c = product == 0 ? 0 : std::nextafter(product, -INFINITY);
        double energy = a*fields[3*t+2];
        double left = score(fields[3*t], c, energy);
        double right = score(fields[3*t+1], c, energy);
        double value = std::min(left, right);
        if (value > 0) pos += value*m.Mlo[t];
        else neg -= value*m.Mhi[t];
    }
    double sums[] = {(pos-neg) - 0x1p-30*(pos+neg), density};
    if (std::fwrite(sums, sizeof(double), 2, stdout) != 2) std::exit(2);
}

int main() {
    if (std::fegetround() != FE_TONEAREST) return 2;
    double ln2;
    get(&ln2, 1);
    P1Table p1;
    p1.l.resize(255); get(p1.l.data(), 255);
    p1.w.resize(255); get(p1.w.data(), 255);
    for (i64 remaining = geti(); remaining > 0; --remaining) {
        Mesh m;
        m.n = geti();
        size_t n = m.n;
        m.z.resize(n+1); get(m.z.data(), n+1);
        for (vec *v : {&m.H, &m.Mlo, &m.Mhi}) {
            v->resize(n*n); get(v->data(), n*n);
        }
        m.Ht.resize(n*n);
        for (size_t i=0; i<n; ++i)
            for (size_t j=0; j<n; ++j) m.Ht[j*n+i] = m.H[i*n+j];
        vec coeff = coefficients(m);
        for (i64 jobs = geti(); jobs > 0; --jobs) evaluate(m, coeff, p1, ln2);
    }
    return std::fflush(stdout) || std::ferror(stdout) ? 2 : 0;
}
