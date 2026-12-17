"""CLXXVI–CLXXIX. Algebraic and scalar tests only."""
from math import comb
from fractions import Fraction as Q
import mpmath as mp
import sympy as sp

x = sp.symbols("x")
for n in range(2, 8):
    # Recover data in one block, zero on another. Very small inner spacing.
    nodes = [sp.Rational(1,3)+i*sp.Rational(1,10**18) for i in range(n)]
    nodes += [sp.Rational(2,3)+i*sp.Rational(1,10**17) for i in range(2)]
    target = (x-sp.Rational(1,3))**(n-1)*(1+x**2)
    basis = [x**l for l in range(2*len(nodes))]
    rows, values = [], []
    for j,u in enumerate(nodes):
        for d in (0,1):
            rows.append([t.diff(x,d).subs(x,u) for t in basis])
            values.append(target.diff(x,d).subs(x,u) if j<n else 0)
    # Newton coefficients via residues at double and single nodes.
    poly = sp.S.Zero
    prod = sp.S.One
    for m in range(1,len(rows)+1):
        active = [u for u in nodes for _ in range(2)][:m]
        coeff = sp.S.Zero
        for u in nodes[:n]:
            if u not in active:
                continue
            term = target / sp.prod(x-w for w in active if w!=u)
            coeff += term.diff(x,active.count(u)-1).subs(x,u)
        poly += coeff*prod
        prod *= x-active[-1]
    coefs = sp.Poly(poly,x)
    assert sp.Matrix(rows)*sp.Matrix([coefs.nth(l) for l in range(len(rows))]) == sp.Matrix(values)
print("PASS 6 confluent interpolation problems, 78 data")

for n in range(2, 15):
    baseline = None
    for plus in range(8):
        blocks = [[Q(comb(n,i), 2**(n+3*l))*(1 if l==plus else (-1)**i)
                   for i in range(n+1)] for l in range(8)]
        weights = [abs(c) for block in blocks for c in block]
        if baseline is None:
            baseline = weights
        assert baseline == weights
        assert sum(sum(row) for row in blocks)==Q(1,2**(3*plus))
print("PASS 104 sign choices with common absolute coefficients")

mp.mp.dps = 210
for n in range(2, 13):
    A, h, T = mp.mpf(10)**2, mp.mpf('1e-8'), mp.log(10)*7
    xi = mp.log(A)/T + mp.mpf('.0001')
    def moment(l):
        return sum((-1)**i*comb(n,i)*(mp.log(A+i*h)/T-xi)**l for i in range(n+1))/2**n
    vals = [abs(moment(l)) for l in range(n+1)]
    assert vals[1] >= (h/2)**n*mp.factorial(n-1)/(T*(A+n*h)**n)
    assert max(vals) <= h**n*mp.factorial(n)/A**n
print("PASS 11 moment bounds")
P = mp.pi/2
for k in map(mp.mpf,('.08','.2','.3','.36')):
    for y0 in map(mp.mpf,('.01','.2','.45','.7','.85')):
        h = mp.mpf('.99')
        Z = 1-h*y0
        def D(theta):
            y=(1-Z)/(1-theta)
            return (mp.acos(y)-P*Z**(1-k))/((1-theta)*mp.sqrt(1-y*y)) - (P*(1-k)-1/(1-theta))*mp.atanh(y)
        l = 1/mp.sqrt(1-y0**2)
        F = l**3*(mp.acos(y0)-P*Z**(1-k))-P*(1-k)*h*y0*l**2
        assert abs(h*h*mp.diff(D,1-h)-F-mp.atanh(y0))<mp.mpf('1e-180')
print("PASS 20 derivative identities for the positive edge")
