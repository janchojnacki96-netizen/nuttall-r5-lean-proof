"""Alfa CXXV. Bounded half step and both determinant signs in the limiting model."""
from fractions import Fraction as F
from mpmath import mp

mp.dps = 45


def rounding():
    for i in range(-1000, 1001):
        p = F(172)+F(i, 1001)
        twice_h = round(2*p)
        dp = F((twice_h+1)//2)-p
        dq = F(twice_h%2, 2)
        assert abs(dp-dq) <= F(1, 4)
        assert abs(dp) <= 1
    return 2001


def direct(v, offset):
    l, s = mp.cosh(v), mp.sinh(v)
    w = 2j*l
    # Differentiate the zero-parameter action along the imaginary axis.
    f = lambda w: mp.sqrt(w-2j)*mp.sqrt(w+2j)
    assert abs(f(w)-2j*s) < mp.mpf("1e-38")
    assert abs(mp.diff(f, w)-l/s) < mp.mpf("1e-38")
    g = lambda z: mp.log((z-2j)/(z+2j))/4
    def K(z, y):
        return 1j*(mp.diff(g, z) if z == y else mp.sinh(g(y)-g(z))/(y-z))
    nodes = [w, w.conjugate()]
    for sign in (-1, 1):
        Z = sign*l*mp.exp(2*v*offset)
        diag = [Z/K(z, z) for z in nodes]
        M = mp.eye(2)
        for i, z in enumerate(nodes):
            for j, y in enumerate(nodes):
                M[i, j] += K(z, y)*diag[j]
        actual = mp.det(M)
        model = (1+Z)**2-(mp.tanh(v)*Z)**2
        assert abs(actual-model) < mp.mpf("1e-36")*(1+Z**2)
        assert sign*actual.real > 0


if __name__ == "__main__":
    for v in ("0.01", "0.1", "0.5", "1.5", "3", "7"):
        for j in range(-15, 16):
            direct(mp.mpf(v), mp.mpf(j)/60)
    print("PASS", rounding(), "exact roundings and 372 two-point determinants")
