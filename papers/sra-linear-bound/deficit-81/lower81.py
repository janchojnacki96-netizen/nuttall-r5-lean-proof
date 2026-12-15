"""Finite checks for the rotating gamma ray and contact inequality.

All determinants are finite toy tridiagonal examples. Numerical integration
uses mpmath, not rigorous interval quadrature. Run without python -O.
"""
from math import factorial
from fractions import Fraction as F
import mpmath as mp
import sympy as sp

if not __debug__:
    raise SystemExit("Run Python without -O")


def identities():
    m, t, w, k, r, b2, tau, N, c = sp.symbols("m t w k r b2 tau N c", positive=True)
    D, P, a = m*t/w, r*w/t, m*k/w
    v = sp.symbols("v", positive=True)  # D-b^2, treated separately
    L = sp.log(a)+N-1+r-tau*sp.log(r/t)-2*c-sp.log(k*v)
    j = P*v/m
    R = N+(tau-1)*sp.log(w/P)+(D-v)*P/m-2*c+j-1-sp.log(j)
    assert sp.simplify(sp.expand_log(L-R, force=True)) == 0
    y0, p, a, rho = sp.symbols("y0 p a rho", positive=True)
    phase = (rho+y0**2/rho)/2-1-p*sp.log(2*a/rho)
    Y = sp.sqrt(y0**2+p**2)-p
    assert sp.simplify(sp.diff(phase, rho).subs(rho, Y)) == 0
    assert sp.simplify(sp.diff(phase, rho, 2)-(y0**2-p*rho)/rho**3) == 0
    print("Exact contact, leading critical point and curvature: OK")


def tridiagonal(m, a, q):
    # Coefficients in increasing powers of the argument z.
    c = [[F(1)]]
    for j in range(q):
        D = F(m-2*j, m)+F(1, a)
        B = F(j*(m-j), m*m)
        v = c[j]+[F(0)]
        for l, b in enumerate(c[j]):
            v[l+1] -= D*b
        if j:
            for l, b in enumerate(c[j-1]):
                v[l+2] += B*b
        c.append(v)
    return [[mp.mpf(z.numerator)/z.denominator for z in v[::-1]] for v in c]


def test(m, q, a, y, angle, i, j, e):
    C = tridiagonal(m, a, q)
    x = mp.mpf(y)/a*mp.exp(1j*mp.mpf(angle))
    t = mp.expm1(x)
    tau = mp.mpf(2*q)/m

    def derivative(r):
        pol, dp = mp.polyval(C[q], t/r, derivative=True)
        return -1+tau/r-2*t*dp/(m*r*r*pol)
    r0 = mp.findroot(derivative, tau)
    assert abs(derivative(r0)) < mp.mpf("1e-48") and r0.real > 0
    d = i+j+e
    # Multiply G by t^d on both sides to avoid unnecessarily large scales.
    exact = mp.fsum(vi*vj*t**(l+n)*factorial(d-l-n)/m**(d-l-n)
                    for l, vi in enumerate(C[i][::-1])
                    for n, vj in enumerate(C[j][::-1]))

    def integrand(u):
        if not u:
            return 0
        r = r0*u
        return m*r0*mp.exp(-m*r)*r**d*mp.polyval(C[i], t/r)*mp.polyval(C[j], t/r)
    rotated = mp.quad(integrand, [0, mp.mpf("0.3"), 1, 2, mp.inf])
    assert abs(rotated/exact-1) < mp.mpf("1e-36")

    if angle == 0:
        t, r0 = t.real, r0.real
        k0, b = mp.mpf(4)/a, mp.pi/8
        w = m*k0/a
        N = -mp.mpf(1)/a
        chi = mp.polyval(C[q], t/r0)
        S = -r0+tau*mp.log(r0)-tau*mp.log(t/x.real)+2*mp.log(chi)/m
        sigma = mp.mpf("1e-12")
        endpoint = a*x.real**tau*mp.exp(N-1-S-sigma)
        D = m*t/w
        P = m*r0/D
        j0 = P*(D-b*b)/m
        contact = mp.log(endpoint/(k0*(D-b*b)))+sigma
        model = N+(tau-1)*mp.log(w/P)+b*b*P/m-2*mp.log(chi)/m
        assert j0 > 0 and contact >= model
        assert abs(contact-model-(j0-1-mp.log(j0))) < mp.mpf("1e-45")


if __name__ == "__main__":
    mp.mp.dps = 55
    identities()
    examples = [(16,8,90,"0.3",0,8,8,0), (19,10,110,"1.1",0,10,10,1),
                (19,10,110,"1.7","0.8",9,10,0), (24,12,100,"2.2","1.7",12,11,1),
                (25,13,70,"0.2","2.7",2,3,1), (25,13,70,"0.6","-1.6",13,13,0)]
    for case in examples:
        test(*case)
    print("Six rotated gamma integrals vs. factorial sums: relative errors < 1e-36")
    print("Two real endpoint identities: absolute errors < 1e-45")
    print("These finite tests are not bounds on the sign threshold.")
