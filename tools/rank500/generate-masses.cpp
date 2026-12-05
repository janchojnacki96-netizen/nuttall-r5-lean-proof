#define NUTTALL_NO_ENDPOINT_MAIN
#include "endpoint.cpp"

int main() {
    constexpr unsigned long N = 131072, center = 20;
    constexpr long p = 9000;
    precision = p + 128;
    const Ball piv = pi();
    const long logN = bitlog(N);
    std::vector<Z> masses(N / 2 + center);
    #pragma omp parallel for schedule(dynamic,32)
    for (unsigned long j = 0; j < masses.size(); j++) {
        if (2 * j * 12 >= 7 * N) continue;
        const Ball u = shift(constant(12 * j), -logN);
        const Ball eu = expB(u), x = mul(piv, expB(scale(u, 4)));
        const Ball b = shift(scale(theta(eu, x, p), 12), -logN);
        if (!mpfr_number_p(b.lo.v) || !mpfr_number_p(b.hi.v)) std::abort();
        const Z z = fixed(b.lo, p);
        if (z < 0 || fixed(b.hi, p) + 1 - z > 1024) std::abort();
        masses[j] = z;
    }
    std::cout << N << ' ' << masses.size() << ' ' << p << '\n';
    for (const Z& v : masses) std::cout << v.get_str(16) << '\n';
    return std::cout ? 0 : 1;
}
