"""Exact bounds (II §4) and independent Taylor algebra (II §§1-3)."""
from fractions import Fraction as F
from math import factorial as fac
import sympy as sp

if not __debug__:
    raise RuntimeError("Run without -O")


def upper_exp_minus(u):
    return 1 / sum(u**k / fac(k) for k in range(25))


for a, d, h, cap in [(1, F(3, 4), F(4, 9), F(95, 100)),
                     (2, F(7, 4), F(6, 7), F(99, 100))]:
    ratio = F(9, 4)**a * upper_exp_minus(5*d)
    first = (4**a + 4**(a-1)*h) * upper_exp_minus(3*d)
    upper = h + first/(1-ratio)
    assert 0 < ratio < 1 and upper < cap
    print("OK: exponent", a, "bound below", cap)

# Exact formal R5 test for Psi(t)=exp(4*z*t); factors c and exp(4*z*t) removed.
z, x, u, v, b, d, p = sp.symbols("z x u v b d p")
r = 8
def entry(i):
    return sp.expand_func(sum(sp.binomial(z-sp.Rational(5, 4), j)
                              * x**(2*j-i)/fac(i-j) for j in range(i+1)))

for i in range(r):
    row = sp.Poly(entry(i), z)
    assert row.degree() == i and sp.expand(row.LC() - x**i/fac(i)) == 0
    # direct series of gauge * (log(1+xu)/4)^k / k!
    logc = [0] + [F((-1)**(j-1), 4*j)*x**j for j in range(1, r)]
    ref = [entry(j).subs(z, 0) for j in range(i+1)]
    for k in range(i+1):
        assert sp.expand(ref[i] - row.nth(k)/4**k) == 0
        ref = [sum(ref[m-j]*logc[j] for j in range(1, m+1))/(k+1)
               for m in range(i+1)]
print("OK: normalized triangular rows 0..7")

# Coefficients of exp(-d(u+v)-puv) via recurrence vs R5 formula.
C = {}
for i in range(r):
    for j in range(r):
        C[i,j] = ((-d)**j/fac(j) if not i else
                  (-d*C[i-1,j]-p*C.get((i-1,j-1), 0))/i)
        ref = sum((-1)**(i+j-k)*d**(i+j-2*k)*p**k
                  / (fac(k)*fac(i-k)*fac(j-k)) for k in range(min(i,j)+1))
        assert sp.expand(C[i,j]-ref) == 0
print("OK: 64 Gaussian coefficients")
