"""Direct potential diagnostics for Alfa LXXXIX--XC. NumPy, no interval claims."""
import numpy as np
from numpy.polynomial.legendre import leggauss

if not __debug__:
    raise RuntimeError("Run without -O")

P = np.pi/2
nodes, weights = leggauss(20)


def model(k, L, C, theta, n):
    h = 1-theta
    eps = 1/(k*L*h)
    # Joukowski contour around [-1,1], bent to the right of zero.
    t = 1.35*np.exp(2j*np.pi*np.arange(n)/n)
    z = (t+1/t)/2
    c = 0.45
    base = 1j*z+c*(1-z*z)
    wt = (1+2j*c*z)/np.sqrt(1+2j*c*z+c*c*(1-z*z))/n

    def point(w, sigma):
        u = np.log(w)
        d = (1-k)/k
        for _ in range(7):
            arg = 1-sigma+u/L
            u -= (u-np.log(w)-d*np.log(arg))/(1-d/(L*arg))
        x = 1+np.expm1(np.log1p(-sigma+u/L)/k)/h
        return x, np.exp(u)

    def equations(a, b):
        w = a+b*base
        vp = 2/w-point(w, 0)[0]
        vals = np.array([wt @ vp, wt @ (vp*w)-2*(1-C/(k*L))])
        assert max(abs(vals.imag)) < 1e-10
        return vals.real

    r = np.array([2*eps*(1+h*C), 2.])
    for _ in range(5):
        e = np.eye(2)*1e-6
        jac = np.column_stack([(equations(*(r+v))-equations(*(r-v)))/2e-6 for v in e])
        r -= np.linalg.solve(jac, equations(*r))
    assert max(abs(equations(*r))) < 1e-13
    a, b = r
    A = a+1j*b
    W = a+b*base
    J = wt*(2/W-point(W, 0)[0])

    def D(xi):
        return -1j*np.sqrt(2*b+xi*xi)*np.sum(J/(W-A-1j*xi*xi))

    def phi(xi):
        return 1j*xi*sum(w*u*u*D(u) for w, u in zip(weights, xi*(nodes+1)/2))

    def saddle(x):
        y = (1-(1-x)**(1/k))/h

        def diff(w):
            p, e = point(w, 0)
            q, f = point(w, x)
            return w*(p-q)+eps*(f-e)

        xi = y+0j
        for _ in range(15):
            w = A+1j*xi**2
            xi = (point(w, 0)[0]-point(w, x)[0])/D(xi)
        w = A+1j*xi**2
        assert abs(xi*D(xi)-(point(w, 0)[0]-point(w, x)[0])) < 2e-14
        action = phi(xi)-diff(w)
        v = np.arctanh(y)
        G = (np.cosh(v)*(np.arccos(y)-P*(1-x)**((1-k)/k))/h-v*C)
        err = abs((k*L*action.real/2-G)/x)
        assert abs((action+diff(A)).real) < 20*eps*y**3
        kappa = .1
        off = (w-A).real+kappa*(w-A).imag
        def value(tau, d):
            root = np.sqrt(complex(tau, -d))
            return (phi(root)-diff(A+1j*root**2)).real
        for s in np.linspace(0, 7, 29):
            tau = y*y*s
            val = value(tau, off-kappa*tau)
            assert val <= action.real-0.002*(tau-(w-A).imag)**2/y+2e-13
        for s in (12, 16, 20):
            tau = y*y*s
            assert value(tau, 0) < action.real-.01*eps*tau**1.5
        return err, action
    return saddle


def run():
    total, worst = 0, 0
    for k in (.125, .25, .35):
        C = P*(1-k)-1
        for theta in (0., .02):
            last = {}
            for L in (400., 1600., 6400.):
                coarse = model(k, L, C, theta, 256)
                dense = model(k, L, C, theta, 512)
                for x in (.003, .005, .008):
                    err, action = dense(x)
                    disagreement = abs(action-coarse(x)[1])
                    assert disagreement < 2e-13
                    if x in last:
                        assert err < .45*last[x]
                    last[x] = err
                    total += 1
                    worst = max(worst, disagreement)
    print("PASS", total, "saddles,", 29*total, "inclined path and", 3*total,
          "vertical comparisons. Largest quadrature change", float(worst))


if __name__ == "__main__":
    run()
