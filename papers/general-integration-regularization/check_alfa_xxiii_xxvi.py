"""Finite regressions and identities for Alfa XXIII to XXVI.

Run with Python 3, mpmath and SymPy. No bounds on the onset rank,
no certification of asymptotic estimates and no theta minimum search.
"""
from cmath import exp, log as clog, sqrt
from math import cos, sin, pi, log

import mpmath as mp
import sympy as sp

if not __debug__:
    raise RuntimeError("Run without -O")

mp.mp.dps = 60


def size(m):
    return max(abs(x) for x in m)


def jumps_and_reflection():
    # Use free columns subject only to Y0+Y1+Y2=0.
    A, B = sp.Matrix(sp.symbols("a:2")), sp.Matrix(sp.symbols("b:2"))
    C = -A-B
    pair = sp.Matrix.hstack
    s1, s2, s3, s4 = pair(A, -C), pair(-B, -C), pair(-C, B), pair(A, B)
    U = sp.Matrix([[1, 1], [0, 1]])
    J = sp.Matrix([[0, 1], [-1, 0]])
    for plus, minus, jump in [(s1, s4, U), (s1, s2, U.T),
                              (s2, s3, J), (s3, s4, U.T)]:
        assert (plus-minus*jump).expand() == sp.zeros(2)

    # After reversing the reflected path the plus side is still plus.
    def diag(z):
        return mp.diag([z, 1/z])

    def upper(z):
        return mp.matrix([[1, z], [0, 1]])

    f, phi = mp.mpc('0.78', '0.41'), mp.mpc('-.23', '.32')
    N = mp.matrix([[2, 1j], [-1j, 1]])
    for p, twice_q in [(6, 11), (7, 12), (8, 17), (9, 17)]:
        q = mp.mpf(twice_q)/2
        reflected = mp.conj(phi)
        shifted = reflected+2*mp.pi*1j*p/q
        half = lambda z: diag(mp.exp(-q*z/2))
        assert size(half(shifted)-(-1)**p*half(reflected)) < mp.mpf('1e-52')
        jump = upper(f*mp.exp(q*phi))
        lower = upper(mp.conj(f)*mp.exp(q*shifted))
        assert size((N*jump).conjugate()-N.conjugate()*lower) < mp.mpf('1e-52')
        for n, j in [(N, jump), (N.conjugate(), lower)]:
            E = n*(j-mp.eye(2))*n**-1
            assert size(E*n[:, 0]) < mp.mpf('1e-52')
            assert size(E*n[:, 1]) > mp.mpf('.01')
    print("XXIII sector jumps, parity, reflection and exit cancellation: PASS")


def close_lips():
    # Arclength parameter of a circle, nonconstant normal displacements.
    worst = 0.
    for rho in [1e-2, 1e-4, 1e-7, 1e-10]:
        def curve(s, j):
            d = j*rho*(.9+.2*sin(s))
            return (1-d)*exp(1j*s), (1j*(1-d)-j*rho*.2*cos(s))*exp(1j*s)
        for j in [-1, 1]:
            for s in [0., .1, .6, 1.]:
                for t in [0., .333, 1., s, s+rho, s-rho, s+rho**.5]:
                    z, dz = curve(t, j)
                    w, _ = curve(s, -j)
                    err = abs(dz/(z-w)-1/(t-s+1j*j*rho))
                    worst = max(worst, err/(1+rho/(abs(t-s)+rho)**2))
    assert worst < 2
    print("XXIII sampled (23.2) max normalized residual:", round(worst, 6))


def ray():
    l, b, am = sp.symbols("l b am", positive=True)
    s = sp.sqrt(l*l-1)
    left = (am*(l-1)+sp.I*b*l)**2+b*b
    right = -b*b*(l*l-1)*(1-(am/b)**2*(l-1)/(l+1)-2*sp.I*am/b*l/(l+1))
    assert sp.cancel(left-right) == 0
    # Use log form of acosh for the exact derivatives at l>1.
    funcs = [l*sp.asin(1/l)+sp.log(l+s)-sp.pi/2,
             l-1-s+sp.log(l+s), sp.log(l+s)-s/l]
    for f, target in zip(funcs, [sp.asin(1/l), 1-(l-1)/s, s/l**2]):
        assert sp.simplify(sp.diff(f, l)-target) == 0
        assert f.subs(l, 1) == 0
    for slope in [-3, 0, 2]:
        for end in map(mp.mpf, ['1.001', '1.8', '5']):
            h = mp.sqrt(end**2-1)
            exact = (2*(end*mp.asin(1/end)+mp.acosh(end)-mp.pi/2)
                     - min(slope, 0)*(end-1-h+mp.acosh(end))
                     - max(slope, 0)*(mp.acosh(end)-h/end))
            def density(x):
                y = mp.sqrt(x*x-1)
                return (2*mp.asin(1/x)-min(slope, 0)*(1-y/(x+1))
                        - max(slope, 0)*y/x**2)
            assert abs(mp.quad(density, [1, end])-exact) < mp.mpf('1e-50')
    print("XXIV root, all three derivatives and integrated cost: PASS")


def scalar(k, L, B, count, bend):
    # Compare on the curve Re C(A)=0, which agrees with U=0 through
    # the displayed second coefficient. Two different curved cuts.
    e, mu = 1/(k*L), 1-1/k

    def saddle(w, v):
        h = clog(w)-v
        z = h
        for _ in range(6):
            z -= (z-h+mu*clog(1+z/L))/(1+mu/(L+z))
        return k*L*(exp(clog(1+z/L)/k)-1), exp(z+v)

    nodes = [(cos(pi*(j+.5)/count), sin(pi*(j+.5)/count)**2)
             for j in range(count)]

    def moments(a, b):
        j0 = j1 = 0j
        for x, y in nodes:
            w = a+bend*y+1j*b*x
            T = sqrt(b*b+bend*bend*y+2j*b*bend*x)
            v = (1j*b-2*bend*x)*(2/w-1-e*saddle(w, 0)[0])/(1j*count*T)
            j0 += v
            j1 += w*v
        assert abs(j0.imag)+abs(j1.imag) < 1e-11
        return j0.real, j1.real

    def cost(w, v):
        h0, q0 = saddle(w, 0)
        h, q = saddle(w, v)
        return w*(h0-h)+q-q0

    a, b = -pi*(k-1)*e, 2.
    for _ in range(7):
        w = a+1j*b
        step = 1e-5
        a -= step*cost(w, B).real/(cost(w+step, B)-cost(w, B)).real
        j0, _ = moments(a, b)
        b -= step*j0/(moments(a, b+step)[0]-j0)
    A = a+1j*b
    j0, j1 = moments(a, b)
    assert abs(j0)+abs(cost(A, B).real) < 1e-10
    second = (j1/2-1-(1+pi*(k-1)/2)*e)/e**2
    phase = (2*B-cost(A, B).imag)/e
    B3 = B+.61
    gap = cost(A, B3).real/(e*e*mu*pi*k*k*B3*(B3-B)/2)
    return second, phase, gap


def new_ratios():
    for k, B in [(2., .45), (3., log(4)), (2.5, 2.1), (2., log(9))]:
        c = log(2)-B/2
        target = ((k-1)*(pi/2-2*log(2)-pi*k*c/2), 2*B*(k-1)*c, 1.)
        previous = float("inf")
        for L in [40, 80, 160, 320, 640]:
            u = scalar(k, L, B, 112, .83)
            v = scalar(k, L, B, 192, 1.08)
            assert max(abs(x-y) for x, y in zip(u, v)) < 1e-5
            error = max(abs(x-y) for x, y in zip(u, target))
            assert error < previous and u[-1] > 0
            previous = error
        assert previous < .06
        print("XXIV–XXV k, B, max coefficient error at L=640:",
              k, round(B, 6), round(previous, 7))


def prefactor():
    h, k, c, Y = sp.symbols("h k c Y", real=True)
    P = sp.pi/2
    d = k-1
    C = 1+P*d
    b = d*(P-2*sp.log(2))-P*k*d*c
    det = sp.Matrix([[-2*C, -2*b], [-1/Y, d*c/Y]]).det()
    assert sp.simplify(det+2*d*(P-2*sp.log(2)+(1-P)*c)/Y) == 0
    # Substitute a(e,delta) and solve the scalar equation through e^2.
    e, delta = sp.symbols("e delta")
    a = 2*(e-delta)*(1-e)-4*d*sp.log(2)*e**2
    U = a+sp.pi*d*e-d*(1+c)*a*e-sp.pi*(d**2+d*(2*k-1)*c)*e**2
    res = sp.expand(U.subs(delta, C*e+h*e**2)).coeff(e, 2)
    assert sp.simplify(sp.solve(res, h)[0]-b) == 0
    assert sp.simplify(sp.expand(sp.diff(U, delta)).coeff(e, 1)-2*(k+d*c)) == 0
    I = mp.quad(lambda x: 1/((x+2j)*mp.sqrt(x*x+4)), [0, 1, mp.inf])
    assert abs(I-(1-1j)/2) < mp.mpf('1e-50')
    assert abs(2j*I-(1+1j)) < mp.mpf('1e-50')
    assert 10-1-2*pi/log(4) > 4
    print("XXV b(k,B), slope, determinant and equal-amplitude example: PASS")


def initial_segment():
    # Physical h from f(t)=exp(-exp(t^2)), with q=2.  Compare the direct
    # subtracted transform on [0,1/2] and the n-fold integration by parts
    # used in (26.4), including the exact terms at the other endpoint.
    x, u, ell, th = sp.symbols("x u ell th")
    n, q, stop = 5, 2, mp.mpf('.5')
    # d/dx exp(-u(x)) times a polynomial, with u=exp(L*zeta^2).
    du = 2*ell*(1-th)*(th+(1-th)*x)*u
    poly = sp.Integer(1)
    polys = []
    for _ in range(n+1):
        polys.append(sp.lambdify((x, u, ell, th), poly, "mpmath"))
        poly = sp.expand(sp.diff(poly, x)+du*(sp.diff(poly, u)-poly))
    for theta in [mp.mpf(0), mp.mpf('.9')]:
        L = mp.lambertw(q/(2*(1-theta)))
        def jet(t, j):
            arg = mp.exp(L*(theta+(1-theta)*t)**2)
            return mp.exp(-arg)*polys[j](t, arg, L, theta)
        for v in [6, 24]:
            s = q*mp.mpc(-mp.mpf(v)/20, v)
            def terms(t):
                return mp.exp(s*t)*sum((-1)**j*jet(t, j)/s**(j+1) for j in range(n))
            direct = mp.quad(lambda t: mp.exp(s*t)*jet(t, 0), [0, stop])+terms(0)
            rem = (-1/s)**n*mp.quad(lambda t: mp.exp(s*t)*jet(t, n), [0, stop])
            assert abs(direct-terms(stop)-rem) < mp.mpf('1e-49')
    print("XXVI physical initial segment, two starts and two heights: PASS")


def tilted():
    # Exact solvable transform h(x)=exp(-x). This tests the orientation,
    # polynomial subtraction and highest moment, not the physical saddle.
    q, n, p = 3, 5, 5
    def shape(v):
        return mp.mpf(1)/6-max(0, v-1)/5+1j*v

    def transform(w):
        return 1/(1-q*w)+sum((q*w)**(-i-1) for i in range(n))

    for v in [0, 1, 3, 10]:
        w = shape(v)
        assert abs(transform(w)-(q*w)**(-n)/(1-q*w)) < mp.mpf('1e-54')

    for degree in [0, 2*q-1, 2*q, 2*p-2]:
        def integrand(v):
            w = shape(v)
            dw = 1j if v < 1 else 1j-mp.mpf(1)/5
            return (w**(degree-2*q)*(q*w)**(-n)/(1-q*w)*dw).imag/mp.pi
        val = mp.quad(integrand, [0, .1, .5, 1, 2, 10, mp.inf])
        assert abs(val/mp.mpf(q)**(2*q-degree-1)-1) < mp.mpf('1e-48')
    # Sample (26.3) at both scales of 1-theta, including theta=0.
    for k in (2, 3, 9):
        for L in (10, 100, 10000):
            for theta in [0., .37, 1-L**(-.5)]:
                e = 1/(k*L*(1-theta))
                for j in range(121):
                    x = .8*exp(2j*pi*j/121)
                    z = L*((theta+(1-theta)*x)**k-1)
                    assert z.real <= -.2/(k*e)+1e-10
    print("XXVI tilted rays, four moments through degree 2p-2 and disk: PASS")


if __name__ == "__main__":
    jumps_and_reflection()
    close_lips()
    ray()
    new_ratios()
    prefactor()
    initial_segment()
    tilted()
    print("Finite checks only. The contour and rank estimates require proof.")
