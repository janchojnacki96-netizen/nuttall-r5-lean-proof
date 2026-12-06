#define NUTTALL_NO_ENDPOINT_MAIN
#include "endpoint.cpp"
int main() {
    constexpr unsigned long N=32768;
    constexpr long p=5000;
    precision=p+128;
    std::vector<Z> masses(N/2);
    const Ball pib=pi();
    const long logN=bitlog(N);
    #pragma omp parallel for schedule(dynamic,32)
    for (unsigned long j=0;j<N/2;j++) {
        const Ball u=shift(constant(6*j),-logN);
        const Ball eu=expB(u), sq=mul(eu,eu), x=mul(pib,mul(sq,sq));
        const Ball b=shift(scale(theta(eu,x,p),6),-logN);
        if (!mpfr_number_p(b.lo.v) || !mpfr_number_p(b.hi.v)) std::abort();
        const Z e=fixed(b.lo,p);
        if(e<0 || fixed(b.hi,p)+1-e>1024) std::abort();
        masses[j]=e;
    }
    for (const Z& e:masses) std::cout << e.get_str(16) << '\n';
}
