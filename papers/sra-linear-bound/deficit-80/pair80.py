"""Exact checks for the conjugate pair of stage 80. Run with SymPy, without -O."""
from math import factorial
import sympy as s

if not __debug__:
    raise SystemExit("Run Python without -O")


def zero(expr):
    assert s.simplify(s.cancel(s.expand(expr))) == 0, expr


def calibration():
    # Chebyshev recurrence retains the exact relation between all cosines.
    z, c = s.symbols("z c")
    Q = 1 + 2*c*z + z*z
    T = [s.chebyshevt(i, c) for i in range(7)]
    logQ = sum(2*(-1)**(i-1)*T[i]*z**i/i for i in range(1, 7))
    # Compare derivatives through degree 5 after clearing denominators.
    P = s.Poly(s.diff(logQ, z)*Q-s.diff(Q, z), z)
    for i in range(6):
        zero(P.nth(i))
    gamma = s.cos(s.pi/8)
    zero(T[4].subs(c, gamma))
    a, eta, d, K, v = s.symbols("a eta d K v")
    B = 2*T[3]*(a-eta)/(3*d*T[2])
    mu = (a-eta)*B**2/T[2]
    H = 2*mu*c/B + 2*K*v
    zero(mu*T[2]/B**2-a+eta)
    zero(2*mu*T[3]/(3*B**3)-d)
    zero(s.expand(a*z*z-d*z**3-H*z+mu*logQ.subs(z,z/B)).coeff(z,1)+2*K*v)
    print("log Q through degree 6, quartic zero and calibration: exact")


def concavity():
    # Scale x and u by B. t = u^2. D = |Q(x + i u)|^2.
    x, u, t, c, b = s.symbols("x u t c b", real=True)
    a = x+c
    D = (a*a+b*b)**2 + 2*(a*a-b*b)*t + t*t
    val = (x+s.I*u)**2 + 2*c*(x+s.I*u)+c*c+b*b
    zero(val*val.conjugate()-D.subs(t, u*u))
    # -d^2 log|Q| / dt^2 = numerator / D^2.
    numerator = (s.diff(D,t)**2-D*s.diff(D,t,2))/2
    zero(numerator-(t*t+2*(a*a-b*b)*t+a**4-6*a*a*b*b+b**4))
    theta = s.pi/8
    polynomial = s.Poly(numerator.subs({c:s.cos(theta), b:s.sin(theta)}), x,t)
    zero(polynomial.nth(0,0))
    assert all(s.simplify(p).is_positive for mon,p in polynomial.terms() if mon!=(0,0))
    # Monotonicity along any ray in the closed right half plane.
    # r = modulus, w = cosine of the argument.
    r,w = s.symbols("r w", real=True)
    radial = D.subs({x:r*w,t:r*r*(1-w*w),b:s.sin(theta),c:s.cos(theta)})
    assert all(s.simplify(p).is_positive for p in s.Poly(radial,r,w).coeffs())
    print("Concavity in u^2 and monotonicity on right-half-plane rays: exact")


def window():
    # Generic q1 = sqrt(2)*cos(theta)/B, q2 = 1/(2 B^2).
    y,z,q1,q2 = s.symbols("y z q1 q2")
    count = 0
    for k in [2, 5, 8, 11, 16]:
        P = y**k
        for m in range(1, min(k//2, 5)+1):
            P = s.expand(P+q1*s.diff(P,y)+q2*s.diff(P,y,2))
            poly = s.Poly(P,y)
            coef = s.Poly((1+q1*z+q2*z*z)**m, z)
            for j in range(2*m+1):
                zero(poly.nth(k-j)*factorial(k-j) - factorial(k)*coef.nth(j))
            # Laplace moments, after multiplication by z^(k+1+order).
            for order in (0,1,2):
                L = sum(poly.nth(i)*factorial(i+order)*z**(k-i) for i in range(k+1))
                f = factorial(k)*(1+q1*z+q2*z*z)**m/z**(k+1)
                zero(L-(-1)**order*z**(k+1+order)*s.diff(f,z,order))
                count += 1
    print("Polynomial coefficients and exact Laplace moments (orders 0, 1, 2):",count)


if __name__=="__main__":
    calibration()
    concavity()
    window()
