// Check the lower bounds for the tensor-product Bernstein coefficients.
// Input is a stream of native signed 64-bit integers produced by verify.py.
// This file has no input files of its own.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>

using I = std::int64_t;
using Wide = __int128;
constexpr int U = 41, E = 31, P = 25, N = U * E * P;
constexpr I limit = 1000000000000000000LL;

static std::vector<I> read_table(std::size_t n) {
    std::vector<I> a(n);
    if (std::fread(a.data(), sizeof(I), n, stdin) != n) {
        std::fputs("Short coefficient table\n", stderr);
        std::exit(2);
    }
    for (I v : a) {
        if (v < -limit || v > limit) {
            std::fputs("Integer out of range\n", stderr);
            std::exit(2);
        }
    }
    return a;
}

static void failure(int i, int j, int kind) {
    std::fprintf(stderr, "Negative coefficient at %d %d (test %d)\n", i, j, kind);
    std::exit(1);
}

int main() {
    const auto header = read_table(2);
    const I Q = header[0];
    if (Q <= 0 || (header[1] != 6 && header[1] != 16)) return 2;
    const int stride = 7 + 3 * static_cast<int>(header[1]);
    const auto coordinates = read_table(3 * U * E); // Q times (u,e,ue)
    const auto whole = read_table(U * U);
    const auto zmax = read_table(U * U);             // Q times upper bound on zeta
    const auto used = read_table(E * E);
    const auto data = read_table(N * stride);
    if (std::fgetc(stdin) != EOF) return 2;
    long long ordinary = 0, crossing = 0;

    // A row starts with A,B,J,D,L,F,G rounded down in units of 1/Q.
    // The remaining triples are (upper left factor, lower right, upper right).
    // No sum has more than 42 products of two numbers of magnitude <= 10^18.
    for (int a = 0; a < U * E; ++a) {
        const Wide u = coordinates[3*a], e = coordinates[3*a+1], ue = coordinates[3*a+2];
        for (int b = a; b < U * E; ++b) {
            const int h = (a/E)*U + b/E;
            const Wide z = zmax[h];
            if (!whole[h] && !z) continue;
            if (!used[(a%E)*E + b%E]) continue;
            const Wide v = coordinates[3*b], r = coordinates[3*b+1], vr = coordinates[3*b+2];
            for (int i = a*P; i < (a+1)*P; ++i) {
                const I* x = &data[i*stride];
                const Wide common_x = x[2]*r + x[3]*vr;
                const Wide main_x = Wide(x[0])*Q + x[1]*v + common_x;
                const Wide edge_x = Wide(x[5])*Q + x[6]*v + common_x;
                for (int j = std::max(i, b*P); j < (b+1)*P; ++j) {
                    const I* y = &data[j*stride];
                    Wide rest = y[2]*e + y[3]*ue;
                    for (int k = 7; k < stride; k += 3) {
                        rest -= Wide(x[k])*y[k + (x[k] > 0 ? 2 : 1)];
                        rest -= Wide(y[k])*x[k + (y[k] > 0 ? 2 : 1)];
                    }
                    if (whole[h]) {
                        ++ordinary;
                        if (main_x + Wide(y[0])*Q + y[1]*u + rest < 0) failure(i, j, 0);
                    }
                    if (z) {
                        ++crossing;
                        const Wide base = edge_x + Wide(y[5])*Q + y[6]*u + rest;
                        if (base < 0) failure(i, j, 1);
                        if (base + z*(Wide(x[4]) + y[4]) < 0) failure(i, j, 2);
                    }
                }
            }
        }
    }
    if (!ordinary || !crossing) return 2;
    std::printf("  %lld ordinary pairs, %lld crossing pairs (two tests each)\n",
                ordinary, crossing);
}
