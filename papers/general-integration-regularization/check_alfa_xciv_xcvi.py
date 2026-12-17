"""Tests of scalar motion, phase averaging and error exponents. mpmath."""
from fractions import Fraction as F
from mpmath import mp
from check_alfa_lxxvii_lxxx import G, B, data

if not __debug__:
    raise RuntimeError("Run without -O")

mp.dps = 52
P = mp.pi/2


def motion(k, x, t):
    z, h, y, v, l, angle = data(k, x, t)
    c = B(k, x, 0, t)
    def gx(x, c, t):
        return mp.diff(lambda u: G(k, u, c, t), x)
    def H(x, c, t):
        Z, h, y, v, l, a = data(k, x, t)
        return l*l*(l*(a-P*Z**(1-k))-y*(1+h*c))/(v*h*h)
    def px(x, t):
        Z, h, y, v, l, a = data(k, x, t)
        return -2*l*Z**(1-k)/(k*h)
    hx = mp.diff(lambda u: H(u, c, t), x)
    assert abs(hx) > mp.mpf("1e-8")
    vel = -gx(x, c, t)/(v*hx)
    speed = px(x, t)*(1+l*l*vel/h)
    assert abs(speed) > mp.mpf("1e-8")
    # Keep both the value and the slope of exp(lambda)*G fixed.
    # G is zero at the reference point. Eliminate c first.
    def sample(lam):
        def eq(t0):
            return mp.exp(lam)*gx(x, B(k, x, 0, t0), t0)-gx(x, c, t)
        t0 = mp.findroot(eq, (t, t+vel*lam*2))
        c0 = B(k, x, 0, t0)
        assert abs(G(k, x, c0, t0)) < mp.mpf("1e-42")
        assert abs(eq(t0)) < mp.mpf("1e-42")
        return t0, mp.exp(lam)*px(x, t0)
    step = mp.mpf("1e-11")
    a, b = sample(-step), sample(step)
    for i, exact in enumerate((vel, speed)):
        assert abs((b[i]-a[i])/(2*step)-exact) < (1+abs(exact))*mp.mpf("1e-15")


def oscillations():
    # Finite, equally spaced linear phases, strong cancellation at the origin.
    # Compare explicit integrals with a Gram matrix row bound.
    trials = 0
    for n in (4, 8, 24, 48):
        for spacing in (20, 40, 80):
            phase = [mp.mpf(spacing)*i for i in range(n)]
            a = [(-1)**i*(1+i//2) for i in range(n)]
            norm = sum(v*v for v in a)
            assert sum(a) == 0
            mean = norm+2*mp.fsum(a[i]*a[j]*mp.sinc(phase[i]-phase[j])
                                  for i in range(n) for j in range(i))
            row = max(mp.fsum(1/abs(w-v) for w in phase if w != v) for v in phase)
            assert abs(mean/norm-1) <= row and row < .5
            trials += 1
    print("PASS", trials, "averages with complete cancellation at one point")


def budgets():
    for i in range(501, 1000):
        rho = F(i, 1000)
        eps = (1-rho)/13
        w = -F(1, 2)+eps
        n = rho+w
        for e in (rho-1+4*eps, n+w, F(3, 2)*n+2*w, n/2+w, n/2-F(1, 2)):
            assert e < 0
    print("PASS 499 rational choices of spacing exponent")


if __name__ == "__main__":
    for k in (".15", ".25", ".35", ".4"):
        for x in (".08", ".17", ".32", ".5"):
            motion(mp.mpf(k), mp.mpf(x), mp.mpf(".001"))
    print("PASS 16 differentiations of the moving slope and phase")
    oscillations()
    budgets()
