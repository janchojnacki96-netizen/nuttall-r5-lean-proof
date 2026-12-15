"""Finite consistency checks for the one-sided displacement in stage 90.

Numerical comparisons use mpmath. The analytic tail estimates and every-rank
Wronskian signs are not tested here.
"""
from fractions import Fraction as F
import mpmath as mp
import sympy as sp

if not __debug__:
    raise SystemExit("Run without -O")


def prefactors():
    m, a, h, L = sp.symbols("m a h L", positive=True)
    # Product of the two square roots in the Laplace and Stirling
    # prefactors, and the Stirling term of sum log(i/m).
    B = sp.sqrt(m/(2*sp.pi))*sp.sqrt(2*sp.pi/(m*a))*sp.sqrt(2*sp.pi*m*h)
    assert sp.simplify(B.subs(m,sp.pi*a*sp.exp(L))
                       -sp.pi*sp.sqrt(2*h)*sp.exp(L/2))==0
    assert F(9,4)+F(1,2)==F(11,4)
    for kernel_power,budget,shift in ((F(9,4),F(9,4),F(1,2)),
                                         (F(5,2),F(5,2),F(1,4))):
        assert F(11,4)-budget==shift
        assert F(1,2)+F(1,2)+kernel_power-1==budget
        assert 7+budget-40<0
    print("Saddle and Stirling prefactors, two exponent budgets: exact")


def powers():
    r, delta, p = sp.symbols("r delta p", positive=True)
    for exponent in [sp.Rational(9,4),sp.Rational(5,2)]:
        value = sp.integrate(2*sp.pi*r*(delta+r*r)**(-exponent),(r,0,sp.oo))
        assert sp.simplify(value-sp.pi*delta**(1-exponent)/(exponent-1))==0
    print("Two radial contact integrals: exact")


def poisson(U):
    z = mp.exp(U)-1j
    assert z.real>0
    # Sum on both sides of Poisson, with finite cutoffs chosen generously
    # at each point. No certification of the neglected tails is attempted.
    length = lambda x: int(mp.ceil(mp.sqrt(240/(mp.pi*x))))+3
    direct = mp.mpc(0)
    for n in range(1,length(z.real)):
        w = mp.pi*n*n*mp.exp(U)
        direct += w*(2*w-3)*mp.exp(-w)
    direct *= mp.exp(U/4)
    first,second = mp.mpc(0),mp.mpc(0)
    for j in range(length((1/z).real)):
        c = mp.pi*(j+mp.mpf(".5"))**2
        w = 2*mp.exp(-c/z)/mp.sqrt(z)
        first += w*(-1/(2*z)+c/z**2)
        second += w*(3/(4*z*z)-3*c/z**3+c*c/z**4)
    dual = mp.exp(U/4)*(mp.exp(2*U)*second+mp.mpf("1.5")*mp.exp(U)*first)
    assert abs(direct-dual)<mp.mpf("1e-49")*(1+abs(direct))


if __name__=="__main__":
    prefactors()
    powers()
    mp.mp.dps = 80
    for gap in (mp.mpf(".01"),mp.mpf(".0002"),mp.mpf(".00001")):
        for t in (0,-1,1,4):
            poisson(t*mp.sqrt(gap)+1j*(mp.pi/2-gap))
    print("Alternating theta and differentiated Poisson sums: 12 numerical checks")
