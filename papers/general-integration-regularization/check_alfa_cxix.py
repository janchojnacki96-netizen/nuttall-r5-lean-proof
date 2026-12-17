"""Alfa CXVIII–CXIX. Exact cutoff budgets and finite scalar profile diagnostics.
Python 3 without -O. No conclusions about signs of the original determinants.
"""
from fractions import Fraction as F
from mpmath import mp


def margins():
    cases = 0
    for i in range(1, 25):
        delta = F(i, 100)
        # Exponents relative to r. The moment cost has only extra logs.
        assert (1+delta)/2 < 1 < 1+delta/3 < 1+delta/2 < 1+delta
        for j in range(1, 33):
            gamma = 1+F(j, 10)
            d = (1+1/gamma)/2
            eps = min(delta, (gamma*d-1)/2)
            assert 0 < d < 1 and 0 < eps < F(1, 4)
            assert gamma*d > 1+eps
            cases += 1
    return cases


def profile():
    mp.dps = 60
    total = 0
    for k in (1-2/mp.pi, mp.mpf("0.4"), mp.mpf("0.45")):
        def R(x):
            z = (1-x)**(1/k)
            v = mp.atanh(1-z)
            return mp.cosh(v)*(mp.acos(1-z)-mp.pi*z**(1-k)/2)/v
        # Work with exact logarithmic scales before rounding to an integer.
        u = [mp.mpf(4)]
        for _ in range(7):
            u.append(u[-1]**2)
        for i in range(2, 6):
            T = u[i]**mp.mpf("1.5")
            assert u[i]/T < mp.mpf("0.75") and u[i+1]/T > mp.mpf("1.1")
            M = max([mp.mpf(0)]+[R(w/T) for w in u[:i+1]])
            if k == 1-2/mp.pi:
                error = abs(M*mp.sqrt(u[i])-mp.mpf(".5"))
                assert error < 2/mp.sqrt(u[i])
                if i == 2:
                    assert mp.mpf(".4423") < M*mp.sqrt(u[i]) < mp.mpf(".4424")
            else:
                assert M == 0
            assert R(mp.mpf(".6")) > 0
            total += 1
    return total


if __name__ == "__main__":
    print("PASS", margins(), "exact exponent comparisons,", profile(), "scalar samples")
