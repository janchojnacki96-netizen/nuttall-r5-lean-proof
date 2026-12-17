"""Scalar identities and diagnostics for Alfa LXXVII--LXXX.
Finite tests only. No verification of actual matrix asymptotics.
"""
from mpmath import mp

if not __debug__:
    raise RuntimeError("Run without -O")

mp.dps = 60
P = mp.pi/2


def data(k, x, theta):
    h = 1-theta
    Z = (1-x)**(1/k)
    y = (1-Z)/h
    v = mp.atanh(y)
    return Z, h, y, v, mp.cosh(v), mp.acos(y)


def G(k, x, C, theta):
    Z, h, y, v, l, angle = data(k, x, theta)
    return l*(angle-P*Z**(1-k))/h-v*C


def B(k, x, b, theta):
    return (G(k, x, 0, theta)-b)/data(k, x, theta)[3]


def scalar():
    count = 0
    for k in map(mp.mpf, ("0.10", ".25", ".37", ".4", ".45", ".49")):
        for i in range(1, 20):
            x = mp.mpf(i)/20
            Z = (1-x)**(1/k)
            for theta in (mp.zero, Z/10, Z/2, Z*9/10):
                Z, h, y, v, l, angle = data(k, x, theta)
                for C in (0, mp.mpf(".3"), 1):
                    exact = l*l/h**2*(l*(angle-P*Z**(1-k))-y*(1+h*C))
                    derivative = mp.diff(lambda t: G(k, x, C, t), theta)
                    assert exact < 0 and mp.almosteq(exact, derivative, rel_eps=mp.mpf("1e-36"))
                    assert abs(G(k, x, B(k, x, C, theta), theta)-C) < mp.mpf("1e-38")
                    count += 1
    print("PASS", count, "fixed-weight derivatives and implicit thresholds")


def contour_model():
    # Worst case for the two constant-height tails of the limiting phase.
    count = 0
    for k in map(mp.mpf, (".25", ".4", ".45")):
        for theta in (mp.zero, mp.mpf(".03")):
            for i in range(1, 20):
                X = mp.mpf(i)/20
                Z = theta+(1-theta)*X
                l = 1/mp.sqrt(X*(2-X))
                v = mp.atanh(1-X)
                w = 2*l*Z**(1-k)
                for S in (mp.mpf(".001"), mp.mpf(".22")):
                    J = 2*(l*mp.acos(1-X)-S*v)-w*P
                    delta = mp.mpf(".04")
                    T, H = 12, 100
                    left = J-w*H+w*mp.exp(-T)
                    right = J+w*delta-w*mp.exp(T)*mp.sin(delta)
                    assert left < -1 and right < -1
                    assert -delta+mp.exp(-mp.mpf(".1"))*mp.sin(delta) < 0
                    assert delta-mp.exp(mp.mpf(".1"))*mp.sin(delta) < 0
                    count += 1
    print("PASS", count, "limiting contour configurations")


def roots():
    # Compare product estimates used after (80.7) with complex polynomial values.
    count = 0
    for j in range(1, 41):
        roots = [(1+mp.mpf(i)/j)*mp.exp(mp.j*(i+1)/7) for i in range(j)]
        z = 1+mp.j/3
        ds = [abs(z-u)/max(abs(z), abs(u)) for u in roots]
        val = mp.fprod(z-u for u in roots)
        assert abs(val) >= mp.fprod(ds)*mp.fprod((abs(z)+abs(u))/2 for u in roots)
        for step in (mp.mpf("1e-15"), mp.mpf("1e-5"), mp.mpf(".1")):
            after = mp.fprod((1+step*mp.j)*z-u for u in roots)
            assert abs(after/val-1) <= mp.expm1(step*mp.fsum(1/d for d in ds))
            count += 1
    print("PASS", count, "complex product bounds")


if __name__ == "__main__":
    scalar()
    contour_model()
    roots()
