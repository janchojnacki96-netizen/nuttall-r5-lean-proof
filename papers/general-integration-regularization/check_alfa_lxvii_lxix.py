"""Alfa LXVII--LXIX. Exact algebra and numerical contour checks.
No numerical test here certifies an asymptotic error or verifies a Lean proof.
"""
from random import Random

import sympy as sp
from mpmath import mp

if not __debug__:
    raise RuntimeError("Run without -O")

mp.dps = 58


def sign(n):
    return (-1)**(n*(n-1)//2)


def jets():
    rng = Random(67)
    for _ in range(12):
        jet = [rng.randrange(-9, 10) for _ in range(13)]

        def minor(j, row=0, col=0):
            return sign(j)*sp.Matrix(j, j, lambda u, v: jet[
                u+v+row*(u == j-1)+col*(v == j-1)]).det()

        for j in range(1, 7):
            assert minor(j)*minor(j, 1, 1)-minor(j, 1)**2 == -minor(j-1)*minor(j+1)

    for j in range(1, 9):
        for d in (2, 4, 6):
            n = j-1+d
            center = sp.eye(j+1).tolist()[:j-1]  # derivatives divided by factorials

            def row(t):
                return [t**i for i in range(j-1)]+[t**n, n*t**(n-1)]

            right = sp.Matrix(center+[row(1), row(2)]).det()
            across = sp.Matrix([row(-1)]+center+[row(1)]).det()
            assert right == -n*2**(n-1) and across == 2*n

    x = sp.Symbol("x")
    g = sp.exp(-x**4)
    for j, poly in [(2, 12*x**2), (3, 288*x**2+3456*x**6)]:
        T = sign(j)*sp.Matrix(j, j, lambda a, b: g.diff(x, a+b)).det()
        assert sp.simplify(T/g**j-poly) == 0
    z = sp.Rational(15, 16)
    A, B = z**8, sp.sqrt(z)
    det = sp.Matrix([[A, B, 1], [B, 1, B], [1, B, A]]).det()
    assert det == (A-1)*(A+1-2*z) > 0
    assert (1/z-1)/2 < sp.Rational(1, 16)  # log(1/z) < 1/z-1
    print("PASS 72 Toda identities, 24 confluent signs, quartic counterexample")


def dyadic():
    # Bound for the scalar geometric majorant, not for individual singular integrals.
    ratio = 1/mp.sqrt(2)
    for n in (4, 16, 128):
        bound = 1+2*ratio/(1-ratio)
        assert max(sum(ratio**abs(i-j) for j in range(n)) for i in range(n)) < bound
    print("PASS dyadic majorant")


def factors():
    # Integrate the defining log on an oriented circular arc.
    # gamma=alpha*sin(t) cancels both square root singularities.
    R = mp.mpf(2)
    w = 3+mp.j/3
    v = -mp.mpf("0.3")+mp.j/5
    errors = []
    for alpha in map(mp.mpf, ("1.7", "2.7", "3.0")):
        a, b = R*mp.cos(alpha), R*mp.sin(alpha)
        D1 = (R+a)/2
        T = mp.sqrt((w-a)**2+b*b)
        d = (w+R-T)/(2*mp.sqrt(D1))
        assert abs(d-2*mp.sqrt(D1)*w/(w+R+T)) < mp.mpf("1e-54")
        for power, tilt in [(1, 0), (0, v), (mp.mpf("-0.4"), v)]:
            def integrand(t):
                gamma = alpha*mp.sin(t)
                z = R*mp.exp(mp.j*gamma)
                rho = mp.sqrt(mp.sinc((alpha+gamma)/2)*mp.sinc((alpha-gamma)/2))
                ds_over_Tplus = -mp.j*mp.exp(mp.j*gamma/2)/rho
                return (power*mp.log(z)-tilt*z)*ds_over_Tplus/(z-w)

            integral = T*mp.quad(integrand, [-mp.pi/2, 0, mp.pi/2])/(2*mp.pi*mp.j)
            errors.append(abs(integral-(power*mp.log(d)-tilt*(w-T)/2)))
    assert max(errors) < mp.mpf("1e-47")
    print("PASS 9 contour comparisons, max log error", mp.nstr(max(errors), 4))


def amplitudes():
    # Limiting geometry at w_c, checking the power of 2 and the branch in (69.5).
    h = mp.mpf("1e-20")
    a, b = -2+2*h, mp.sqrt(8*h-4*h*h)
    for k in (2, 3, 5, 7):
        phi = mp.pi/k if k % 2 else mp.zero
        w, c = 2*mp.exp(mp.j*phi), mp.cos(phi/2)
        T = mp.sqrt((w-a)**2+b*b)
        d = 2*mp.sqrt(h)*w/(w+2+T)
        for nu in map(mp.mpf, ("-1.25", "0", "0.5", "1", "3.3")):
            A = 2**nu*mp.exp(mp.j*mp.pi*nu)/mp.sqrt(2*mp.pi)
            direct = -A*b/(2*T*T)*d**(1-2*nu)
            predicted = (2**(3*nu-5)*c**(2*nu-3)*h**(1-nu)/mp.sqrt(mp.pi)
                         * mp.exp(mp.j*(mp.pi*(nu+1)-(nu+mp.mpf("0.5"))*phi)))
            assert abs(direct/predicted-1) < 10*h
    print("PASS 20 limiting amplitudes")


if __name__ == "__main__":
    jets()
    dyadic()
    factors()
    amplitudes()
