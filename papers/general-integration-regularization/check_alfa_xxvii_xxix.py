"""Finite diagnostics for XXVII–XXIX. Python 3 and mpmath.

The separate integer program verify_alfa_xxvii_r100.py checks a
finite sign certificate. This program only tests analytic calculations.
"""
import mpmath as mp
from math import comb

if not __debug__:
    raise RuntimeError("Run without -O")

mp.mp.dps = 55


def exponential_coefficients(p, n):
    # Taylor coefficients of exp(sum(p[j]*z**j)).
    a = [mp.exp(p[0])]
    for j in range(1, n+1):
        a.append(mp.fsum(i*p[i]*a[j-i] for i in range(1, min(len(p), j+1)))/j)
    return a


def maxima():
    phases = []
    for j in range(41):
        u = mp.pi/4+j*mp.pi/160
        R = u/mp.sin(u)
        z = R*mp.expj(mp.pi-u)
        y = u*mp.cot(u)-mp.log(R)
        assert abs(z*mp.exp(y+z)+1) < mp.mpf('1e-49')
        assert (1+z).real > mp.mpf('.21')
        phases.append((1/z).imag-mp.arg(z))
    assert abs(phases[-1]-phases[0]-mp.pi/4) < mp.mpf('1e-49')
    print("XXVII: limiting stationary points and phase span pi/4: PASS")


def derivative_check(n, k, nu, a, P, y):
    # Compare (27.6) to direct Taylor recurrence. No saddle approximation
    # is used to calculate the Taylor coefficient.
    with mp.workdps(n+65):
        nu, a, y = map(mp.mpf, [nu, a, y])
        L = mp.log(n/a)
        def h(z):
            return L*((1+z/(k*L))**k-1)

        def hp(z):
            return (1+z/(k*L))**(k-1)

        def hpp(z):
            return (k-1)/(k*L)*(1+z/(k*L))**(k-2)

        def eq(z):
            return z*hp(y+z)*mp.exp(h(y+z))+1

        z = mp.findroot(eq, mp.mpc('-.5', '1.3'))
        assert z.imag > 0
        H = h(y+z)
        phase = -mp.exp(H)-1j*mp.arg(z)
        neg_second = -(z*hp(y+z)+z*z*(hpp(y+z)+hp(y+z)**2))*mp.exp(H)
        assert neg_second.real > 0
        degree = len(P)-1
        amp = mp.fsum(p*mp.exp((j-degree)*L+(nu+j)*H)/P[-1]
                      for j, p in enumerate(P))
        B = amp/mp.sqrt(neg_second)
        predicted = 2*(B*mp.expj(n*phase.imag)).real

        coeff = [h(y)]+[L*comb(k, j)*(1+y/(k*L))**(k-j)/(k*L)**j
                        for j in range(1, k+1)]
        E = exponential_coefficients(coeff, n)
        val = mp.mpf(0)
        for j, p in enumerate(P):
            if not p:
                continue
            g = [-n*t for t in E]
            for i, t in enumerate(coeff):
                g[i] += (nu+j)*t
            val += p*mp.exp((j-degree)*L)*exponential_coefficients(g, n)[n]/P[-1]
        normalized = val*mp.sqrt(2*mp.pi*n)*abs(z)**n*mp.exp(-n*phase.real)
        return abs(normalized-predicted)/(2*abs(B))


def derivative_regression():
    for k, nu, a, P, y in [(2, 0, 1, [1], '.12'),
                            (3, '-.7', 2, [1, 2], '-.1'),
                            (5, '.25', 1, [0, -1, 2], '.23')]:
        errors = [derivative_check(n, k, nu, a, P, y) for n in (64, 128, 256)]
        assert max(errors) < .035 and errors[-1] < .009
        print("XXVII: k =", k, "absolute error / envelope at n=64,128,256:",
              *(mp.nstr(x, 5) for x in errors))


def contour_check(k, zeta, N):
    # Integrate the normalized, shifted contour of (28.5).
    def value(w):
        return mp.exp(N*zeta*((w**k-1)/k-(w-1)))

    def vertical(t):
        return 1j*value(1+1j*t)

    if k == 2:
        numerical = mp.quad(vertical, [-mp.inf, 0, mp.inf])
    else:
        alpha = mp.pi/k
        y = mp.tan(alpha)
        numerical = mp.quad(vertical, [-y, 0, y])
        for sign in (-1, 1):
            rotation = mp.expj(sign*alpha)
            part = mp.quad(lambda t: rotation*value(rotation*t),
                           [1/mp.cos(alpha), 3, mp.inf])
            numerical += sign*part
    leading = 1j*mp.sqrt(2*mp.pi/(N*zeta*(k-1)))
    return abs(numerical/leading-1)


def contour_regression():
    zeta = mp.mpc('1.4', '.04')
    for k in (2, 3, 5):
        e1, e2 = (contour_check(k, zeta, N) for N in (14, 56))
        assert e2 < (mp.mpf('1e-42') if k == 2 else e1/3)
        print("XXVIII: k =", k, "shifted contour relative errors:",
              mp.nstr(e1, 6), mp.nstr(e2, 6))


def tent():
    # k=2, a=1, nu=0. Remove A_k and use the exact Gaussian formula.
    # This tests the finite sum, including all signs of the coefficients.
    h = mp.mpf('.35')
    for t in (0, 1, 12, 39):
        got = mp.quad(lambda v: (1-abs(v)/h)*mp.expj(v*t)/h, [-h, 0, h])
        assert abs(got-mp.sinc(t*h/2)**2) < mp.mpf('1e-49')
    for r in (2000, 20000):
        L = mp.log(r)
        u = mp.mpf('1.4')
        rho = [r/(2*l*L) for l in range(1, int(4*r/L)+1)]
        freq = [r*x/2 for x in rho]
        coeff = [(-1)**l*mp.sqrt(x/r)*mp.exp(-w*u)/mp.factorial(l)
                 for l, (x, w) in enumerate(zip(rho, freq), 1)]
        j = max(range(len(coeff)), key=lambda i: abs(coeff[i]))
        # At these finite ranks a narrow tent is not selective yet.
        # Both widths are allowed since |arg sqrt(u+iv)| < pi/6.
        for width in (h, mp.mpf('1')):
            assert abs(mp.arg(mp.sqrt(1+1j*width))) < mp.pi/6
            weighted = [c/coeff[j]*mp.sinc((w-freq[j])*width/2)**2
                        for w, c in zip(freq, coeff)]
            others = mp.fsum(abs(x) for i, x in enumerate(weighted) if i != j)
            signed = mp.fsum(weighted)
            if width == h:
                assert others > 1 and abs(signed) < mp.mpf('1e-8')
            else:
                assert others < 1 and abs(signed) > mp.mpf('.5')
            print("XXVIII: finite tent r =", r, "h =", width, "index =", j+1,
                  "other absolute terms / selected =", mp.nstr(others, 6),
                  "signed total / selected =", mp.nstr(signed, 6))


def branch_regression():
    # One direct turn versus the difference on the two banks of the cut.
    # The second example has W'(0)=0 and its first visible term has order 2.
    for k, nu, j0 in [(mp.mpf('.5'), 0, 1), (mp.mpf('.75'), 1, 2),
                      (mp.mpf('1.5'), 0, 1)]:
        def W(z):
            return mp.exp(nu*z-mp.exp(z))

        omega = mp.expj(2*mp.pi*k)
        d = (omega**j0-1)*mp.diff(W, 0, j0)/mp.factorial(j0)
        assert abs(d) > mp.mpf('.3')
        rho, L, r = mp.mpf('.5'), mp.log(14), 28

        def integrand(theta):
            z = rho*mp.expj(theta)
            return 1j*z*mp.exp(-r*z)*W(L*rho**k*mp.expj(k*theta))

        circle = mp.quad(integrand, [j*mp.pi/4 for j in range(9)])
        cut = mp.quad(lambda x: mp.exp(-r*x)*(W(omega*L*x**k)-W(L*x**k)),
                      [0, rho])
        assert abs(circle-cut) < mp.mpf('1e-40')
        errors = []
        for r in (10000, 1000000):
            L = mp.log(r/2)
            def scaled(t):
                z = L*(t/r)**k
                return mp.exp(-t)*(W(omega*z)-W(z))
            val = mp.quad(scaled, [0, 1, 10, 100, r*rho])/r
            target = d*L**j0*mp.gamma(1+k*j0)/r**(1+k*j0)
            errors.append(abs(val/target-1))
        assert errors[1] < errors[0] and errors[1] < mp.mpf('.01')
        print("XXIX: turn and bank signs k =", k, "j0 =", j0,
              "leading-term relative errors:", *(mp.nstr(x, 6) for x in errors))

    # Nonzero second weight, arbitrary fixed k. On the limiting circles
    # keep a strict margin from pi/2 while retaining the phase span.
    stop = mp.pi/2-mp.mpf('.05')
    phase = lambda u: u-mp.sin(u)**2/u
    assert phase(stop)-phase(mp.pi/4) > mp.pi/5
    assert stop/mp.sin(stop) < mp.pi/2
    print("XXIX: truncated saddle interval: PASS")


if __name__ == "__main__":
    maxima()
    derivative_regression()
    contour_regression()
    tent()
    branch_regression()
    print("Finite analytic diagnostics only. No onset rank or uniform bound.")
