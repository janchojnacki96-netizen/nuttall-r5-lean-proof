"""Exact scalar certificate for LX and diagnostic tests for LXI--LXII."""
import sympy as sp
from mpmath import mp

if not __debug__:
    raise RuntimeError("Run without -O")


def polynomial():
    x, k, t, u = sp.symbols("x k t u")
    d = 1-k
    a = sp.Rational(1, 2)+k
    p = (1-2*k)**2+4*k*d*x-k*d*x*x
    Q = sp.cancel(p+x*sp.diff(p, x)/d)
    assert sp.expand(Q-((1-2*k)**2+4*k*(d+1)*x-k*(d+2)*x*x)) == 0
    U = x+(1-x)*(a-x/(4-2*x))
    W = sp.cancel((4-2*x)*(2*(1+(1-a)*(1-x))*(1+2*(1-x)/5)*U
                             -sp.Rational(11, 7)*d*(Q+(1-x)*sp.diff(Q, x))))
    # Homogenize term by term over the rationals.
    terms = sp.Poly(W, x, k).terms()
    poly = sp.Poly(sum(420*c*t**i*(1+t)**(4-i)*(u/2)**j*(1+u)**(3-j)
                       for (i, j), c in terms), t, u)
    rows = [[poly.coeff_monomial(t**i*u**j) for j in range(4)] for i in range(5)]
    assert rows == [[888,1056,912,744], [2688,5568,5604,3384],
                    [3072,8496,8676,4572], [1632,4896,4896,2457], [360,1080,1080,525]]
    assert len(poly.terms()) == 20 and min(poly.coeffs()) > 0
    print("20 exact positive coefficients of (60.2)")


def contact():
    mp.dps = 70
    for k0, initial in [('.08','.6'), ('.25','1.47'), ('.35','2'), ('.42','4'), ('.47','10')]:
        k, d = mp.mpf(k0), 1-mp.mpf(k0)
        def x(v):
            return 1-mp.tanh(v)
        def N(v, t=0):
            return mp.cosh(v)*(2*mp.atan(mp.exp(-v))-mp.pi/2*(t+(1-t)*x(v))**d)/(1-t)
        def R(v, t):
            return N(v, t)/v
        def sigma(t):
            v = mp.findroot(lambda z: mp.diff(lambda w: R(w, t), z), mp.mpf(initial))
            assert mp.diff(lambda w: R(w, t), v, 2) < 0
            return 1-(t+(1-t)*x(v))**k
        for v in map(mp.mpf, ('.01','.8','1.4','5','11')):
            y = x(v)
            g = mp.acos(1-y)-(1-y)*mp.sqrt(y*(2-y))
            g -= mp.pi/2*y**d*((1-2*k)**2+4*k*d*y-k*d*y*y)
            assert abs(mp.diff(N, v, 2)/mp.cosh(v)-g) < mp.mpf('1e-55')
        s0 = sigma(0)
        s1 = sigma(mp.mpf('1e-19'))
        assert 0 < s1 < s0 < 1
        if k0 == '.25':
            assert mp.mpf('.87632') < 2*s0 < mp.mpf('.87634')
        for j in range(1, 101):
            uj = 2**j
            # log r before taking the integer part in LXII
            log_r = mp.mpf('1.5')*uj/s0
            assert min(abs(uj/log_r-s0), abs(2*uj/log_r-s0)) > s0/4
        print("k, C-contact exponent, power threshold", k0, mp.nstr(s0, 10), mp.nstr(2*s0, 10))


def amplitudes():
    # Varying polynomials with roots planted exactly at n of n+1 candidates.
    mp.dps = 75
    count = 0
    for L in (20, 100, 1000):
        for n in range(1, 8):
            Y = [mp.j*mp.exp(mp.mpf(L)/2-mp.mpf(j)/L**2) for j in range(n+1)]
            for last in range(n+1):
                roots = Y[:last]+Y[last+1:]
                c = [mp.mpc(1)]
                for z in roots:
                    c = [a-z*b for a, b in zip(c+[0], [0]+c)]
                v = Y[last]
                p = mp.polyval(c, v)
                assert abs(p/mp.fprod(v-z for z in roots)-1) < mp.mpf('1e-24')
                assert abs(p) > mp.polyval(list(map(abs, c)), abs(v))/(8*L**2)**n
                count += 1
    print(count, "near-root avoidance tests, including non-real coefficients")


if __name__ == "__main__":
    polynomial()
    contact()
    amplitudes()
