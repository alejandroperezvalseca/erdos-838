// Pair loop of check_growth.py.
//
// Input: for every box the Bernstein tables a[k], b[k] (k < K) and three more
// tables a1, av, L, each with N entries, rounded to the nearest double.
// For a pair of boxes x, y the entry (i,j) of the difference in (32) is
//
//     sum_k a_x[k][i] b_y[k][j] + sum_k b_x[k][i] a_y[k][j] .
//
// mode 0: this sum, for pairs of boxes inside u+v <= 1;
// mode 1: the same with a[0], a[1] replaced by a1, av (zeta = 0);
// mode 2: mode 1 plus z (L_x[i] + L_y[j]) (zeta = z).
//
// Error bound. Let w = 2^-53. Each table entry and z has relative error at most
// w, and a sum of T products computed in any order, with or without fused
// operations, has relative error at most (1+w)^T - 1 with respect to the sum of
// the absolute values. With at most 2K+2 <= 100 products and at most five
// further roundings per product, the total error is below 128 w = 2^-46 times
//
//     S = sum_k max|a_x[k]| max|b_y[k]| + max|b_x[k]| max|a_y[k]|
//           + z (max|L_x| + max|L_y|),
//
// also when S itself is evaluated in double precision. Table entries are zero
// or between 1e-60 and 1e60 in absolute value, so products cannot underflow.
//
// An entry is accepted if it is at least the bound. An entry below minus the
// bound is negative and ends the program. The others are printed as "open" and
// left to exact arithmetic.
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>

static_assert(sizeof(double) == 8, "IEEE double expected");

[[noreturn]] static void fail(const char *text) {
    std::printf("%s\n", text);
    std::exit(1);
}

template <class T> static void get(std::FILE *f, T *p, size_t n) {
    if (std::fread(p, sizeof(T), n, f) != n) fail("short input");
}

struct Low { double value = INFINITY, bound = 0; int at[4] = {0, 0, 0, 0}; };

int main(int argc, char **argv) {
    if (argc != 2) fail("usage: block_min TABLES");
    std::FILE *f = std::fopen(argv[1], "rb");
    if (!f) fail("cannot open the tables");
    int64_t head[3];
    get(f, head, 3);
    const int B = int(head[0]), N = int(head[1]), K = int(head[2]);
    if (B < 1 || B > 5000 || N != 100 || K < 4 || 2 * K + 2 > 100)
        fail("sizes");

    // Per box: a (K), b (K), a1, av, L; and the largest absolute values.
    const int R = 2 * K + 3;
    std::vector<double> tab(size_t(B) * R * N), top(size_t(B) * R, 0.0);
    get(f, tab.data(), tab.size());
    for (size_t r = 0; r < size_t(B) * R; ++r)
        for (int i = 0; i < N; ++i) {
            double x = std::fabs(tab[r * N + i]);
            if (!(x < 1e60)) fail("range");
            if (x > top[r]) top[r] = x;
        }
    std::vector<int8_t> kind(size_t(B) * B);
    std::vector<double> zmax(size_t(B) * B);
    get(f, kind.data(), kind.size());
    get(f, zmax.data(), zmax.size());
    if (std::fgetc(f) != EOF) fail("long input");
    std::fclose(f);

    const double unit = std::ldexp(1.0, -46);
    std::vector<double> sum(size_t(N) * N);
    Low low[3];
    long long pairs = 0, entries = 0, open = 0;

    for (int x = 0; x < B; ++x)
        for (int y = x; y < B; ++y) {
            const int kd = kind[size_t(x) * B + y];
            if (kd == 0) continue;
            ++pairs;
            const double z = zmax[size_t(x) * B + y];
            const double *tx = &tab[size_t(x) * R * N];
            const double *ty = &tab[size_t(y) * R * N];
            const double *mx = &top[size_t(x) * R], *my = &top[size_t(y) * R];
            const bool cross = kd == 2;
            // Row of the table that plays the part of a[k].
            auto rowa = [&](int k) { return cross && k < 2 ? 2 * K + k : k; };

            double S = 0;
            for (int k = 0; k < K; ++k)
                S += mx[rowa(k)] * my[K + k] + mx[K + k] * my[rowa(k)];
            for (int i = 0; i < N; ++i) {
                double *s = &sum[size_t(i) * N];
                for (int j = 0; j < N; ++j) s[j] = 0;
                for (int k = 0; k < K; ++k) {
                    const double p = tx[size_t(rowa(k)) * N + i];
                    const double q = tx[size_t(K + k) * N + i];
                    const double *b = ty + size_t(K + k) * N;
                    const double *a = ty + size_t(rowa(k)) * N;
                    for (int j = 0; j < N; ++j) s[j] += p * b[j] + q * a[j];
                }
            }
            const double *Lx = tx + size_t(2 * K + 2) * N;
            const double *Ly = ty + size_t(2 * K + 2) * N;
            for (int mode = cross ? 1 : 0; mode <= (cross ? 2 : 0); ++mode) {
                if (mode == 2) {
                    if (!(z > 0)) fail("z");
                    S += z * (mx[2 * K + 2] + my[2 * K + 2]);
                    for (int i = 0; i < N; ++i)
                        for (int j = 0; j < N; ++j)
                            sum[size_t(i) * N + j] += z * (Lx[i] + Ly[j]);
                }
                const double bound = unit * S;
                if (!(bound < 1e60)) fail("bound");
                entries += (long long)N * N;
                double least = INFINITY;
                bool ordered = true;
                for (int t = 0; t < N * N; ++t) {
                    least = sum[t] < least ? sum[t] : least;
                    ordered &= sum[t] == sum[t];
                }
                if (!ordered) fail("not a number");
                if (least >= bound && least >= low[mode].value) continue;
                for (int t = 0; t < N * N; ++t) {
                    const double v = sum[t];
                    if (v < low[mode].value)
                        low[mode] = {v, bound, {x, y, t / N, t % N}};
                    if (v >= bound) continue;
                    if (v < -bound) fail("(32): negative Bernstein coefficient");
                    if (++open > 200000) fail("too many undecided entries");
                    std::printf("open %d %d %d %d %d\n", x, y, t / N, t % N, mode);
                }
            }
        }
    std::printf("count %lld %lld\n", pairs, entries);
    for (int mode = 0; mode < 3; ++mode)
        if (low[mode].value < INFINITY)
            std::printf("min %d %a %a %d %d %d %d\n", mode, low[mode].value,
                        low[mode].bound, low[mode].at[0], low[mode].at[1],
                        low[mode].at[2], low[mode].at[3]);
    std::puts("end");
    return 0;
}
