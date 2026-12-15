"""Verify the determinant correction of stage 93.

The numerical check uses the limiting recurrence of stage 89, not the
full theta kernel. Dependencies: SymPy and mpmath.
"""
import sympy as sp
import mpmath as mp
if not __debug__:
    raise SystemExit("Run without -O")


def identities():
    B, b, d, z, rho, rho_h, u, step = sp.symbols("B b d z rho rho_h u step")
    D = (1 + z**2*B/rho - rho)/z
    correction = (-z*d+z**2*b/rho+z**2*B*rho_h/rho**2)/(1+z**2*B/rho**2)
    prev = rho+step*(correction-rho_h)
    residual = 1-z*(D+step*d)+z**2*(B+step*b)/prev-(rho+step*correction)
    assert sp.cancel(residual.subs(step, 0)) == 0
    assert sp.cancel(residual.diff(step).subs(step, 0)) == 0
    factorization = rho*(1-z*u/rho)*(1+z*B/(rho*u))
    assert sp.cancel(factorization-(1-z*(D+u-B/u))) == 0
    print("Ratio expansion through 1/m and symbol factorization: exact")


def limiting_chi():
    mp.mp.dps = 55
    h = mp.mpf("0.5")
    for z in (mp.mpf("0.1"), mp.mpc("0.1", "0.1")):
        def coeff(t):
            return t*(1-t), 1-2*t, -7*t/4, -mp.mpf(11)/4

        def rho(t):
            B, D, _, _ = coeff(t)
            v = 1-z*D
            return (v+mp.sqrt(v*v+4*z*z*B))/2

        def ratio_correction(t):
            B, _, b, d = coeff(t)
            r = rho(t)
            w = z*z*B/r**2
            r_h = (2*z+z*z*(1-2*t)/r)/(1+w)
            return (-z*d+z*z*b/r+w*r_h)/(1+w)

        main = mp.quad(lambda t: mp.log(rho(t)), [0,h])
        endpoint = (mp.log(rho(0))-mp.log(rho(h)))/2
        correction = endpoint+mp.quad(lambda t: ratio_correction(t)/rho(t), [0,h])
        print("z=%s, C1=%s" % (mp.nstr(z, 8), mp.nstr(correction, 13)))
        for m in (64, 256, 1024, 4096):
            q = m//2
            # Compute the determinant by its continuant recurrence.
            prev, curr = 0, 1
            for i in range(q):
                B, D, b, d = coeff(mp.mpf(i)/m)
                prev, curr = curr, (1-z*(D+d/m))*curr+z*z*(B+b/m)*prev
            # The branch is fixed by continuity at 0. Take the log after
            # canceling the main exponential to avoid a multiple of 2 pi i.
            err = mp.log(curr*mp.exp(-m*main-correction))
            assert abs(m*err) < 1
            print("m=%d, m times limiting-model error = %s" % (m,mp.nstr(m*err,13)))


if __name__ == "__main__":
    identities()
    limiting_chi()
