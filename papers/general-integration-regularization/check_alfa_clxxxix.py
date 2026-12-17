"""Checks for CLXXXIX and CXCIII, independent of the determinant asymptotics."""
from math import comb
import sympy as sp
import mpmath as mp

mp.mp.dps = 60
for b in range(3, 151):
    roots = [mp.exp(2j*mp.pi*j/b) for j in range(1, b)]
    w = min(roots, key=lambda x: abs(x.real))
    assert abs(w.real) <= mp.mpf(".5")+mp.mpf("1e-55")
    for d in (0, mp.mpf(".7"), mp.mpf(".99999")):
        assert mp.exp(w*mp.j*mp.acos(-d)).real > 0
    w = roots[b//2-1] if b % 2 == 1 else roots[b//2-2]
    assert w.real < mp.mpf("1e-55") and w.imag > 0
    for d in (1, 2, 1000):
        assert abs(mp.exp(w*(mp.log(d)+mp.j*mp.pi))) < 1

for n in range(1, 9):
    mat = sp.diag(*(1+sp.Rational(i, 1000) for i in range(n)))
    for i in range(n-1):
        mat[i, i+1] = -1
    for m in (1, 3, 20, 51):
        inv = mat**(-m)
        assert max(sum(abs(inv[i,j]) for j in range(n))
                   for i in range(n)) <= comb(m+n-1, n-1)
        assert all(abs(inv[i,j]) <= comb(m+j-i-1, j-i)
                   for i in range(n) for j in range(i,n))

# Projection with confluent nodes, including a very short gap.
z = sp.Symbol("z")
for g in (sp.Rational(1,2), sp.Rational(1,10**18)):
    inside = (z-1)**3*(z-1-g)**2
    outside = (z-1-2*g)**2*(z+1)**3
    p = sp.rem(outside*sp.invert(outside, inside, z), inside*outside, z)
    assert sp.rem(p-1, inside, z) == sp.rem(p, outside, z) == 0
    assert sp.degree(p,z) < 10

a, T, xi = sp.symbols("a T xi", positive=True)
test = sp.log(a/sp.pi)/T-xi
assert sp.simplify(3*a*sp.diff(test, a)+2*a**2*sp.diff(test,a,2)-1/T) == 0
print("CLXXXIX/CXCIII: rotations, filter inverse, projection and theta moment passed")
