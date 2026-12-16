"""Regression checks for Alfa XIX–XXII. Python 3, mpmath and sympy.

These are finite examples and identities. They do not certify uniform
analytic estimates, an onset rank, asymptotic statements or theta minima.
"""
from cmath import log as clog, sqrt as csqrt, exp as cexp
from math import pi, log, cos, sin

import mpmath as mp
import sympy as sp

if not __debug__:
    raise RuntimeError("Run without -O")

mp.mp.dps = 65


def maxabs(mat):
    return max(abs(x) for x in mat)


def theta_phase(k, L, nodes):
    # theta=0. Solve J0=0 and Re(C(A))=0, recover lambda from J1.
    # This is the scalar comparison curve, not the finite-q threshold.
    eps, mu, B, B3 = 1/(k*L), 1-1/k, log(4), log(9)

    def saddle(w, v):
        z = clog(w)-v
        for _ in range(6):
            z -= (z+v-clog(w)+mu*clog(1+z/L))/(1+mu/(L+z))
        H = k*L*(cexp(clog(1+z/L)/k)-1)
        return H, cexp(z+v)

    def averages(a, b):
        j0 = j1 = 0j
        for n in range(nodes):
            t = pi*(n+.5)/nodes
            w = a+sin(t)**2+1j*b*cos(t)
            T = csqrt(b*b+sin(t)**2+2j*b*cos(t))
            density = (1j*b-2*cos(t))/(1j*nodes*T)
            val = density*(2/w-1-eps*saddle(w, 0)[0])
            j0 += val
            j1 += w*val
        assert abs(j0.imag)+abs(j1.imag) < 1e-12
        return j0.real, j1.real

    def gap(A, v):
        h0, Q0 = saddle(A, 0)
        h, Q = saddle(A, v)
        return (A*(h0-h)+Q-Q0).real

    a, b = -pi*(k-1)*eps, 2.
    for _ in range(6):
        w = a+1j*b
        step = 1e-5
        a -= gap(w, B)*step/(gap(w+step, B)-gap(w, B))
        j0, _ = averages(a, b)
        b -= j0*step/(averages(a, b+step)[0]-j0)

    A = a+1j*b
    j0, j1 = averages(a, b)
    assert a < 0 and abs(j0)+abs(gap(A, B)) < 1e-10
    second = (j1/2-1-(1+pi*(k-1)/2)*eps)/eps**2
    target = (k-1)*(pi/2-2*log(2))
    # At zero mean over [0,B], Re Q_v starts with
    # mu*pi*k^2*eps^2*(v-B/2). Integrate to B3 for the third ratio.
    factor = mu*pi*k*k
    return (second/target,
            saddle(A, B3)[1].real/(eps**2*factor*(B3-B/2)),
            gap(A, B3)/(eps**2*factor*B3*(B3-B)/2))


def scalar_regression():
    for k in (1.5, 2.5):
        last = 1e6
        for L in (40, 80, 160, 320):
            out = theta_phase(k, L, 96)
            dense = theta_phase(k, L, 192)
            assert max(abs(x-y) for x, y in zip(out, dense)) < 2e-7
            assert min(out[1:]) > 0
            error = max(abs(x-1) for x in out)
            assert error < last
            last = error
        assert last < .05
        print("XIX scalar phase, k =", k, "ratios at L=320:", *(round(x, 6) for x in out))


def scalar_ray():
    # The integral in XIX (19.2), before and after the change of variable.
    for a, b in [(0, 2), (-0.07, 2.01), (0.25, 1.97)]:
        a, b = mp.mpf(a), mp.mpf(b)
        R = mp.sqrt(a*a+b*b)
        u0, h0 = (R+a)/2, (R-a)/2
        w = a+3j
        raw = mp.quad(lambda t: 1/((t+w)*mp.sqrt((t+a)**2+b*b)), [0, 1, mp.inf])
        alt = mp.quad(lambda s: 1/((1-s)*(u0+h0*s)+s*w), [0, 1])
        assert abs(raw-alt) < mp.mpf('1e-55')
    for v in map(mp.mpf, [2, '2.001', 3, 10, 100]):
        h = mp.sqrt(v*v-4)
        I = mp.quad(lambda s: 1/(1-s*s+1j*v*s), [0, 1])
        assert abs(mp.pi/2-h*I.real-mp.asin(2/v)) < mp.mpf('1e-55')
        assert mp.asin(2/v) <= mp.pi/v
    # Compare d Re(phi-E)/dv with its first-order expansion. Use the exact
    # Cauchy factor of the logarithmic model at imposed endpoints
    # (without imposing the moment equations) for both signs of a.
    for slope in [-3, 0, 2]:
        for v in map(mp.mpf, ['2.001', 3, 7]):
            for eps in map(mp.mpf, ['1e-4', '1e-6']):
                a, b = slope*eps, mp.mpf(2)
                R = mp.sqrt(a*a+b*b)
                da = min(a, 0)/b
                w, dw = max(a, 0)+v*da+1j*v, da+1j
                T = mp.sqrt((w-a)**2+b*b)
                if T.imag < 0:
                    T = -T
                M = 2/(R*w)+eps*mp.quad(
                    lambda t: 1/((t+w)*mp.sqrt((t+a)**2+b*b)), [0, 1, mp.inf])
                direct = ((T*M-1-eps*mp.log(w))*dw).real
                h = mp.sqrt(v*v-b*b)
                first = eps*mp.asin(2/v)-da*(1-(v-b)/h)-max(a, 0)*h/(v*v)
                assert abs(direct-first) < 20*eps**2
    print("XIX scalar integral and ray derivative: PASS")


def bridges():
    # Exact decomposition (19.1) on an independent family of meromorphic
    # transforms. The tail above the common cut cancels identically.
    def integral(f, nodes):
        return mp.quad(f, nodes)

    def W(j, w):
        return w**(-6)*(mp.exp(j*w/3)/w+(j+1)/w**3)

    def arc(x, bend):
        upper = [mp.mpc(x), mp.mpc(x/2, 1), mp.mpc(bend, 3)]
        return [s.conjugate() for s in upper[:0:-1]]+upper

    path = arc(1.5, -0.02)
    for j, other in [(1, arc(1.1, -0.4)), (2, arc(1.3, -0.17))]:
        for deg in (0, 1, 4):
            def func(w):
                return W(j, w)*w**deg
            main = integral(func, other)
            connectors = (integral(func, [path[0], other[0]])
                          + integral(func, [other[-1], path[-1]]))
            assert abs(connectors) > mp.mpf('1e-10')
            assert abs(integral(func, path)-main-connectors) < mp.mpf('1e-53')
    print("XIX both orientations of the finite bridges: PASS")


def airy():
    omega = mp.expj(2*mp.pi/3)
    B = mp.matrix([[1, 1j], [-1, 1j]])/(2*mp.sqrt(mp.pi))
    U = mp.matrix([[1, 1], [0, 1]])
    L = U.T
    J = mp.matrix([[0, 1], [-1, 0]])
    assert maxabs(mp.diag([-1j, 1j])*B-B*J) < mp.mpf('1e-60')

    def sectors(z):
        Y = [mp.matrix([omega**j*mp.airyai(omega**j*z),
                        omega**(2*j)*mp.airyai(omega**j*z, 1)]) for j in range(3)]
        def pair(x, y):
            return mp.matrix([[x[0], y[0]], [x[1], y[1]]])
        a, b, c = Y
        return pair(a, -c), pair(-b, -c), pair(-c, b), pair(a, b)

    for z in [mp.mpc(0), mp.mpc(1, 2), mp.mpc(-2, -1)]:
        a, b, c, d = sectors(z)
        for error in (a-d*U, a-b*L, b-c*J, c-d*L):
            assert maxabs(error) < mp.mpf('1e-55')
        for mat in (a, b, c, d):
            assert abs(mp.det(mat)-mp.det(B)) < mp.mpf('1e-55')
    for sector, arg in enumerate([0.2, 0.87, -0.87, -0.2]):
        z = 25*mp.expj(arg*mp.pi)
        mat = sectors(z)[sector]
        chi = 2*z**mp.mpf('1.5')/3
        norm = (B**-1*mp.diag([z**mp.mpf('.25'), z**mp.mpf('-.25')])
                * mat*mp.diag([mp.exp(chi), mp.exp(-chi)]))
        assert maxabs(norm-mp.eye(2)) < mp.mpf('.003')
    print("XX four Airy jumps, determinant and sectors: PASS")


def base_kernel():
    # epsilon=delta=0, F(w)=w^(-2p) exp(p w). The entries below are
    # exact residues, with analytic G and ell=i*pi on the right sheet.
    def G(w):
        T = mp.sqrt(w*w+4)
        return mp.log(w)+(T-w)/2+mp.log(w/(2+T))

    def g(w):
        return mp.log((w-2j)/(w+2j))/4

    def model(w, z):
        if w == z:
            return -1/(w*w+4)
        return 1j*mp.sinh(g(z)-g(w))/(z-w)

    with mp.workdps(135):
        W = [mp.mpc(2), mp.mpc('.15', '2.7'), mp.mpc('.15', '-2.7')]
        last = mp.inf
        for p in (6, 13, 24, 49, 80):
            moments = [mp.mpf(p)**j/mp.factorial(j) for j in range(2*p)]
            M = mp.matrix([[moments[2*p-1-i-j] for j in range(p)] for i in range(p)])
            V = mp.matrix([[w**i*mp.exp(-p*G(w)) for w in W] for i in range(p)])
            exact = (-1)**p * V.T * (M**-1) * V
            error = max(abs(exact[i, j]/model(w, z)-1)
                        for i, w in enumerate(W) for j, z in enumerate(W))
            assert error < last and p*error < 3.2
            print("XX model kernel, p =", p, "max relative error", mp.nstr(error, 7))
            last = error


def phase_and_rounding():
    # H3 lower-envelope coefficient and the continuous second derivative
    # in the saddle chart. Check the floor/ceil argument on an exact grid.
    e, B, C, C1, C2 = sp.symbols("e B C C1 C2", positive=True)
    H = B*e*(1+C*e)*(1-C1*e)
    delta = (1-sp.exp(-H))**2-(B*e+C2*e**2)**2
    lead = sp.series(delta, e, 0, 4).removeO().expand().coeff(e, 3)
    assert sp.simplify(lead-2*B*(B*(C-C1)-B**2/2-C2)) == 0
    Y = mp.pi/mp.log(4)
    for kappa in map(mp.mpf, ['.005', '.04', '.1']):
        for x in range(301):
            t = mp.mpf(x)/10
            z = t+1j*kappa*(t-mp.log(4)**2)
            assert ((1+1j*kappa)**2/mp.sqrt(z)).imag > 0
    cases = 0
    # Units of 1/10000. C5=3, C6=12, C7=8, M=4, e=0.001.
    scale = 10000
    for X in range(0, scale, 79):
        for y in range(40, int(Y*scale)+40, 113):
            m = (X-2*y+scale-120)//scale
            for shift in (-30, 30):
                d = m*scale-X+2*(y+shift)
                assert d*d+80*scale < scale**2
                assert (m+1)*scale > X-2*y+scale-120
                cases += 1
    print("XX–XXI curvature, H3 coefficient and", cases, "rounding cases: PASS")


def crossing():
    # An arbitrary coherent jet g_l'=-g_(l-1); no positivity assumptions.
    v = sp.symbols("v0:15")
    def tau(i, l):
        return (-1)**(i*(i-1)//2)*sp.det(
            sp.Matrix(i, i, lambda a, b: (-1)**(a+b)*v[l-a-b]))

    def der(expr):
        return -sum(sp.diff(expr, v[j])*v[j-1] for j in range(1, len(v)))

    for i in range(1, 5):
        a, b = tau(i, 10), tau(i, 11)
        assert sp.expand(der(a)*b-der(b)*a-tau(i-1, 10)*tau(i+1, 11)) == 0
    # (rank shift, level shift) relative to (p,n) in XXII.
    def point(dp, dn):
        return dn-2*dp, -1-dn
    four = [(0, 0), (-1, -1), (0, -1), (-1, -2)]
    assert [point(*ij) for ij in four] == [(0, -1), (1, 0), (-1, 0), (0, 1)]
    for ij in [(-2, -2), (-2, -1), (-1, 0), (1, 0), (0, 1), (1, 1)]:
        d, v0 = point(*ij)
        # Exact minimum over 0 <= 2w <= 1.
        assert d*d+(v0-min(1, max(0, v0)))**2 > 1
    print("XXII signed flow (i=1..4) and all ten lattice positions: PASS")


if __name__ == "__main__":
    scalar_regression()
    scalar_ray()
    bridges()
    airy()
    base_kernel()
    phase_and_rounding()
    crossing()
    print("Finite checks only. No verification of uniform theta estimates.")
