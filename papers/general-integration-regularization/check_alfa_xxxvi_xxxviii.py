"""Finite diagnostics for XXXVI–XXXVIII. Python 3 + mpmath.
The directed determinant checks are separate (verify_alfa_xxxviii.py).
"""
import mpmath as mp

if not __debug__:
    raise RuntimeError("Run without -O")

mp.mp.dps = 44


def contours():
    P = mp.pi/2
    for h in map(mp.mpf, ("0.10", "0.025", "0.001")):
        xc, yc = 1-h, P-mp.mpf("0.89")*h
        assert mp.acos(1-xc) < yc < P*mp.sqrt(xc)
        for j in range(501):
            l = mp.exp(mp.mpf(j)/100)
            x = 1-mp.sqrt(1-l**-2)
            u = l*mp.asin(1/l)-x
            assert u+xc < yc*(1+mp.log(l))
            if x <= xc:
                assert mp.acos(1-x) < yc*mp.sqrt(x/xc)
                assert abs((u+x)/l-mp.acos(1-x)) < mp.mpf("1e-38")
        for j in (2, 3, 5, 10, 100):
            l = mp.mpf(j)/2+1
            X = 1-mp.sqrt(1-l**-2)
            f = lambda z: (z*mp.asin(1/z)-1+mp.sqrt(1-z**-2)+xc)/z
            assert abs(mp.diff(f,l) - (2*X-1-xc)/l**2) < mp.mpf("1e-39")
    print("36.5 and 37.4: gap and derivative samples PASS")


def parabola():
    d = mp.mpf("0.78")
    assert 2*mp.sqrt(2)*d > 2 and 2*d < mp.pi/2
    for eps in map(mp.mpf, ("0.1","0.01","0.001")):
        for j in range(101):
            h = mp.mpf(j)/100+1j*d*eps
            x = h*h
            ray = 1j*abs(h)/h
            assert abs(mp.re(ray*x)+d*eps*abs(h)) < mp.mpf("1e-40")
            for t in (0, mp.mpf("0.0001"), mp.mpf("0.1"), mp.mpf("0.7")):
                assert mp.im(mp.sqrt(t+(1-t)*x)) <= mp.sqrt(1-t)*d*eps+mp.mpf("1e-39")
            for a in map(mp.mpf, ("0.5","1","1.41421","2","4")):
                w = ray*a/abs(h)
                assert mp.re(-2/w+w*x) <= -2*mp.sqrt(2)*d*eps+mp.mpf("1e-38")
    print("37.2 and 37.4a: parabola, square root and rotated ray PASS")


def banks():
    # q=1, moment weight w^(-d), w0=1, h(x)=(x+rho)^mu on [0,1].
    # Upper integral in w from 1 to 1+i*infinity equals E_d(-x)
    # for Im x>0 by continuation from Re x<0. Analytic model only.
    for d, mu, rho in [(3, mp.mpf("1.5"), 0), (4, mp.mpf("0.75"), mp.mpf("0.125")),
                       (5, mp.mpf("2.25"), mp.mpf("0.625"))]:
        B = mp.mpf("0.5")
        def upper(x):
            return (x+rho)**mu*mp.expint(d,-x)
        arc = mp.quad(upper, [-B, -B+0.5j, 1+0.5j, 1])
        jump = 0
        if rho < B:
            jump = -mp.sin(mp.pi*mu)*mp.quad(
                lambda z: (z-rho)**mu*mp.expint(d,z), [rho,B])/mp.pi
            assert abs(jump) > mp.mpf("1e-6")
        direct = mp.quad(lambda x: x**(d-1)*(x+rho)**mu, [0,1])/mp.factorial(d-1)
        assert abs(mp.im(arc)/mp.pi+jump-direct) < mp.mpf("1e-35")
    print("37.1: two branch signs and an absent jump PASS")


def saddle():
    # Explicit eps=0 geometry: a=2s, b=2*sqrt(1-s^2).
    # D'=sqrt(1-4s/u+4/u^2)-1. Test the curvature and the full
    # Laplace prefactor with model phase centered at 1/s.
    for s in map(mp.mpf, ("0.05","0.01","0.001")):
        d = lambda u: mp.sqrt(1-4*s/u+4/u**2)-1
        assert abs(d(1/s)) < mp.mpf("1e-40")
        assert abs(mp.diff(d,1/s)+2*s**3) < mp.mpf("1e-40")
        for mu in [mp.mpf("0.75"), mp.mpf("1.5")]:
            q, e = mp.mpf("1e12"), mp.mpf("0.025")
            u = 1/s
            exact = (u**-2*mp.sqrt(q/(2*mp.pi*e))*(q*u)**(-1-mu)
                     *mp.sqrt(2*mp.pi/(q*2*s**3)))
            asym = s**(mu+mp.mpf("1.5"))/(q**(1+mu)*mp.sqrt(2*e))
            assert abs(exact/asym-1) < mp.mpf("1e-40")
    print("38.2 and 38.4: model curvature, normalization and powers PASS")


def parity():
    for mu, beta, odd in [(mp.mpf("1.5"), -1, True), (mp.mpf("0.75"), 1, True), (mp.mpf("0.75"), -1, False)]:
        sigma = int(mp.sign(mp.sin(mp.pi*mu)*beta))
        for r in range(3, 104):
            p = r if (-1)**r*sigma == -1 else r-1
            assert p % 2 == int(odd)
            assert (-1)**(p+1)*sigma == 1
            assert (-1)**p*sigma == -1
    der = lambda x: x*(-8*x**2+30*x-15)*mp.exp(-x)
    pair = sum(der(mp.pi*j*j) for j in (1,2))
    tail = sum(der(mp.pi*j*j) for j in range(3,9))
    assert pair > 0 and tail < 0 and abs(pair+tail) < mp.mpf("1e-40")
    print("38.7-38.9: parity and theta cancellation samples PASS")


if __name__ == "__main__":
    contours()
    parabola()
    banks()
    saddle()
    parity()
    print("Finite checks only. They do not prove the contour estimates.")
