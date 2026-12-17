"""Two quadratures for the scalar variation in Alfa LXXXVIII.
One representation uses the limiting vertical segment. The other evaluates
the action on an arc translated with the endpoints. Diagnostics, not intervals.
"""
from mpmath import mp
from check_alfa_lxxvii_lxxx import B, data

if not __debug__:
    raise RuntimeError("Run without -O")

mp.dps = 60
i = mp.j
P = mp.pi/2


def arc_nodes(n):
    nodes, weights = mp.gauss_quadrature(n, "legendre")
    for t, weight in zip(nodes, weights):
        t *= P
        z = P*mp.sin(t)
        rho = mp.sqrt(mp.sinc((P+z)/2)*mp.sinc((P-z)/2))
        yield 2*mp.exp(i*z), weight*mp.exp(i*z/2)/(2*rho)


def check(k, s, arc):
    X, _, y, v, l, angle = data(k, s, 0)
    c = B(k, s, 0, 0)
    d = 1-k
    w, T = 2*i*l, 2*i*mp.sinh(v)
    u = mp.log(2*l*X**d)+i*P
    b = 2*(1+c)/k
    curvature = -4/(w**3*y)
    x1, x2 = X**d*u/k, d*X**(1-2*k)*u**2/k**2

    def V1(z):
        return -z*(mp.log(z)-1)/k

    def V2(z):
        return -d*z*mp.log(z)**2/k**2

    # Integrable log at the middle of the vertical segment.
    def S(f, derivative=False):
        def integrand(t):
            z = 2*i*mp.cos(t)
            jac = w/T/(w-z)-T/(w-z)**2 if derivative else T/(w-z)
            return jac*f(z)/mp.pi
        return mp.quad(integrand, [0, P, 2*P])

    p1 = S(V1)-2*c/k*mp.log((w+T)/2)
    assert abs(p1.real-2*(l*angle-c*v)/k) < mp.mpf("1e-42")
    slope = S(V1, True)-2*c/(k*T)
    second = S(lambda z: V2(z)-b*mp.log(z)/k)-b*slope
    A = k/(4*v)*mp.re(second+w*x2-(slope+x1)**2/curvature)

    # Direct action. The linear motion of the saddle suffices for order two.
    dw = -(slope+x1)/curvature
    def trial(t):
        center = b*t
        W = w+dw*t
        z = W-center
        root = T*mp.sqrt((z*z+4)/(T*T))
        def V(x):
            return 2*mp.log(x)-x+t*V1(x)+t*t*V2(x)/2
        pot = root*mp.fsum(weight*V(center+p)/(z-p) for p, weight in arc)
        pot += 2*(1-c*t/k)*mp.log((z+root)/2)-2*mp.log(W)
        return pot+W*(X**k+u*t)**(1/k)-t*mp.exp(u)/k

    err = []
    for t in (mp.mpf("1e-5"), mp.mpf("1e-7")):
        direct = k/(4*v)*mp.re(trial(t)+trial(-t)-2*trial(0))/(t*t)
        err.append(abs(direct-A))
    print("k, sigma", mp.nstr(k, 5), mp.nstr(s, 7), "A", mp.nstr(A, 14),
          "errors", [mp.nstr(e, 4) for e in err])
    assert err[-1] < mp.mpf("1e-8") and err[-1] < err[0]/1000


if __name__ == "__main__":
    arc = list(arc_nodes(150))
    for k0, s0 in ((".25", "1/3"), (".25", ".43816429475261"),
                   (".4", ".5"), (".4", ".3")):
        check(mp.mpf(k0), mp.mpf(s0), arc)
    print("PASS 4 comparisons of the two representations")
