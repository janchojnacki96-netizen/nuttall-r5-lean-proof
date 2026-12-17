"""Rational bounds for the second-scale example (100.2), no asymptotic claims.
Uses the integer enclosures in verify_alfa_lxxxii.py. No external dependencies.
"""
from verify_alfa_lxxxii import num, data, bracket, log

if not __debug__:
    raise RuntimeError("Run without -O")


def at_root(n, m, left, right, dlo, dhi, alo, ahi):
    s = bracket(left, right)
    assert data(left, n, m)[0].u < 0 and data(right, n, m)[0].l > 0
    k = num(n)/m
    Z = (1-s).root(n)**m
    v = -log((Z/(2-Z)).root(2))
    # v=atanh(1-Z), dv/ds = 1/(k*(1-s)*(2-Z))
    slope = data(s, n, m)[1]/(v**2*k*(1-s)*(2-Z))
    assert slope.inside(dlo, dhi)
    double = 2/(s**2*slope)
    assert double.inside(alo, ahi)
    assert (slope*(double/2)*s**2).inside("0.99999999", "1.00000001")
    print("PASS k =", n, "/", m, "slope in", (dlo, dhi), "A for 2 in", (alo, ahi))


def run():
    at_root(2, 5, "0.1562287720083", "0.1562287720084", "0.29263591",
            "0.29263592", "280.01437730", "280.01437733")
    at_root(9, 20, "0.5596113487547", "0.5596113487548", "0.15661546",
            "0.15661547", "40.77766261", "40.77766262")


if __name__ == "__main__":
    run()
