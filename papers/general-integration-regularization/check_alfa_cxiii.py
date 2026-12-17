"""Alfa CXIII–CXIV. Three-window model, operator and exact root counting examples.
Needs Python 3, mpmath and SymPy. No bounds for the original contour error.
"""
from mpmath import mp
import sympy as sp

mp.dps = 65


def operator():
    v, t, c = sp.symbols("v t c")
    A, B = (sp.Function(name)(v) for name in ("A", "B"))
    def D(f):
        return f.diff(v)
    def L(f):
        return D(f)+t*f
    f = A+c*sp.exp(-t*v)*B
    U = t**2*D(D(A))+2*t*A.diff(v, 3)+A.diff(v, 4)
    V = t**2*D(D(B))-2*t*B.diff(v, 3)+B.diff(v, 4)
    assert sp.expand(D(D(L(L(f))))-U-c*sp.exp(-t*v)*V) == 0


def example(shift, phase, jump):
    e = mp.mpf("0.014")
    a, b = 2*e, mp.mpf(2)
    A = a+mp.j*b
    w = A+mp.j*e**2*(1+mp.j*e)
    u = mp.log(1/e)/e
    z = (1+e*shift)*mp.exp(mp.j*(mp.pi+phase))
    def g(y):
        return mp.log((y-A)/(y-A.conjugate()))/4
    def kernel(y, x):
        if x == y:
            return mp.j*(1/(x-A)-1/(x-A.conjugate()))/4
        return mp.j*mp.sinh(g(x)-g(y))/(x-y)
    def T(y):
        return mp.sqrt(y-A)*mp.sqrt(y-A.conjugate())
    tau, zeta = T(u).real, T(w)
    beta2 = 4*abs(w-A)*abs(w-A.conjugate())/(abs(w-A)+abs(w-A.conjugate()))**2
    h, h0 = mp.exp(2*g(w)), mp.exp(2*g(u))
    t2 = ((h-h0)/(h+h0))**2
    def deriv(v, n, factor=1, decay=0):
        power = lambda y: mp.exp(-v*(y+decay))*(-(y+decay))**n
        return (power(0)+2*(z*factor*power(zeta)).real
                +(1-beta2)*abs(z*factor)**2*power(2*zeta.real))
    def f(v, n):
        return deriv(v, n)+jump*deriv(v, n, t2, tau)
    nodes = (w, w.conjugate(), u)
    def direct(v):
        mat = mp.eye(3)
        for j, (y, mass) in enumerate(zip(nodes, (z, z.conjugate(), jump))):
            for i, x in enumerate(nodes):
                mat[i, j] += kernel(x, y)*mp.exp(-T(y)*v)*mass/kernel(y, y)
        return mp.det(mat)
    for v in (0, 1/tau, mp.mpf("0.6"), 1, 2/e):
        assert abs(f(v, 0)-direct(v)) < mp.mpf("1e-55")*(1+abs(jump))
    if abs(phase) > mp.pi/4:
        return 0
    # Undo the three factors on monotonicity intervals.
    levels = [lambda v: f(v, 4)+2*tau*f(v, 3)+tau*tau*f(v, 2),
              lambda v: f(v, 3)+tau*f(v, 2),
              lambda v: f(v, 2), lambda v: f(v, 1)]
    roots = []
    for k, fun in enumerate(levels):
        cuts = [mp.mpf(0)]+roots+[mp.mpf(1)]
        roots = [v for v in cuts[1:-1] if fun(v) == 0]
        for lo, hi in zip(cuts, cuts[1:]):
            if fun(lo)*fun(hi) >= 0:
                continue
            sign = mp.sign(fun(lo))
            for _ in range(125):
                mid = (lo+hi)/2
                if sign*fun(mid) <= 0:
                    hi = mid
                else:
                    lo = mid
            roots.append((lo+hi)/2)
        roots.sort()
        assert len(roots) <= k+1
    found = min(f(v, 0) for v in roots+[mp.mpf(0), mp.mpf(1)])
    assert all(f(mp.mpf(j)/300, 0) >= found-mp.mpf("1e-36") for j in range(301))
    return len(roots)


if __name__ == "__main__":
    operator()
    counts = [example(a, mp.mpf(p), m) for a in (-2, 0, 2)
              for p in ("0", "0.017", "0.4", "1.5") for m in (-8, 0, 5)]
    assert max(counts) >= 2
    print("PASS operator identity,", 5*len(counts),
          "direct determinants,", len(counts)*3//4, "root searches", sorted(set(counts)))
