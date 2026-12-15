"""Finite checks for the modified window. Python 3, python-flint, mpmath.

The polynomial, moment and majorant tests use exact rational arithmetic.
The contour integrations are independent numerical checks, not certificates.
"""
from math import comb, factorial
from flint import fmpz_poly, fmpq as Q
import mpmath as mp

if not __debug__:
    raise SystemExit("Run Python without -O")


def laguerre(k, m):
    # C = sqrt(2)*B. P(Y) = Y^(k-m) L(CY)/C^m.
    # L(t) = m! Laguerre_m^(k-m)(-t), monic.
    coeff = [comb(m, i)*factorial(k)//factorial(k-m+i) for i in range(m+1)]
    L = fmpz_poly(coeff)
    x = fmpz_poly([0, 1])
    # Independent Jacobi determinant calculation, tI + J.
    p, q = fmpz_poly(), fmpz_poly([1])
    a = k-m
    for j in range(m):
        p, q = q, (x + (a+1+2*j))*q - j*(a+j)*p
        assert q[0] == factorial(a+j+1)//factorial(a)
    assert q == L
    assert L[m-1] == m*k
    assert L[m-1]**2 - 2*(int(L[m-2]) if m>1 else 0) == m*k*(k+m-1)
    # Check every coefficient of integral e^(-sY) P(Y) dY
    # = k! s^(-k-1) (1+s/C)^m.
    for j in range(m+1):
        assert L[m-j]*factorial(k-j) == factorial(k)*comb(m, j)
    return coeff


def exact_tests():
    count = 0
    pairs = [(k, m) for k in (1, 2, 4, 9, 18, 30) for m in range(1, k+1)]
    pairs += [(100, 4), (256, 9), (1024, 16), (4096, 32)]
    for k,m in pairs:
        coeff = laguerre(k, m)
        # Re(s), Im(s) with s=lambda/C. Multiply by u^m before comparing.
        for r,i in [(0,1), (Q(1,100),203), (5,-7), (Q(7,3),0)]:
            for u in [Q(1,11), Q(k,2), k, 2*k, 13*k]:
                # |prod (u+s*r_j)|^2 from polynomial coefficients.
                R, I = coeff[0], 0
                for j in range(1, m+1):
                    R, I = R*r-I*i+coeff[j]*u**j, I*r+R*i
                v = R*R+I*I
                mean = u*u + 2*u*r*k + (r*r+i*i)*k*(k+m-1)
                bound = max(k,u)**2*((1+r)**2+i*i)*Q(k+m-1,k)
                assert v <= mean**m and mean <= bound
                count += 1
        # The extra factor from u<k is the gamma negative moment.
        assert Q(k**m*factorial(k-m),factorial(k)) == Q(k**m,coeff[0])
    print("Exact Laguerre, Jacobi, moments of roots and Laplace identities:",len(pairs))
    print("Exact complex majorant samples:",count)


def check_integrals():
    mp.mp.dps = 52
    b = mp.pi/8
    # xi0, q, and alpha=A^(-3) are independent model parameters here.
    cases = [(3,1,7,3,2,1), (8,2,12,4,-3,2),
             (14,4,36,9,3,3), (21,5,45,10,-7,4)]
    for k,m,xi0,qr,qi,delta in cases:
        q = mp.mpc(qr,qi)
        C = mp.sqrt(2)*mp.mpf("0.75")
        alpha = mp.mpf("0.001")
        lam = alpha+xi0/(2*q)
        L = laguerre(k,m)
        def poly(y):
            return y**(k-m)*mp.polyval(L[::-1],C*y)/C**m
        def x(y):
            return 2*y/(1+mp.sqrt(1+2*y/xi0))
        def integral(a, gap):
            def term(u):
                y = a*u
                return a*mp.exp(-lam*y-gap*x(y)/(2*q))*poly(y)
            return mp.quad(term,[0,k,3*k,mp.inf])
        base = factorial(k)*lam**(-k-1)*(1+lam/C)**m
        assert abs(integral(1,0)/base-1) < mp.mpf("1e-30")
        direct, rotated = integral(1,delta), integral(1/lam,delta)
        assert abs((direct-rotated)/base) < mp.mpf("1e-30")
        extra = (1+mp.mpf(k)**m*factorial(k-m)/factorial(k))
        extra *= (mp.mpf(k+m-1)/k)**(mp.mpf(m)/2)
        assert abs(rotated) <= abs(base)*extra
        # Evaluate the same averaged Gaussian directly in the x variable.
        def integrand(z):
            y = z+z*z/(2*xi0)
            return ((1+z/xi0)*poly(y)*mp.exp(-alpha*y-(xi0+delta+z)**2/(4*q)))
        original = mp.quad(integrand,[0,k,3*k,mp.inf])
        ref = mp.exp(-(xi0+delta)**2/(4*q))*rotated
        assert abs(original/ref-1)<mp.mpf("1e-30")
        # Normalization at b by direct integration.
        def tilted(y):
            return mp.exp(-alpha*y-b*x(y))*poly(y)
        norm = mp.quad(tilted,[0,k/b,3*k/b,mp.inf])
        assert norm > 0
        print("k=%d M=%d  |rotated/base|=%s  log(Z_b)=%s" %
              (k,m,mp.nstr(abs(rotated/base),12),mp.nstr(mp.log(norm),12)))
    print("Numerical contour and Gaussian identities agreed within 1e-30.")


if __name__ == "__main__":
    exact_tests()
    check_integrals()
