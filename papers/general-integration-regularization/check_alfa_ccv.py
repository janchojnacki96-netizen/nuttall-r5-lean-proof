"""Exact confluent interpolation checks for Alfa CCV. Python 3 and SymPy."""
import sympy as sp

x = sp.Symbol("x")
for digits in (4, 20, 90):
    gap = sp.Rational(1, 10**digits)
    h = sp.Rational(1, 100)
    center = sp.Rational(1, 2)
    inner = [(center-gap, 3), (center+gap, 2)]
    outer = [(center-h, 2), (center+h, 3)]
    def nodal(seq):
        return sp.prod((x-y)**d for y,d in seq)
    F, G = nodal(inner), nodal(outer)
    W = 1+x+x**2
    ell = sum(d for y,d in inner)-1
    target = (x-center)**ell
    P = sp.rem(G*sp.invert(G*W,F,x)*target,F*G,x)
    assert sp.rem(W*P-target,F,x) == 0
    assert sp.rem(P,G,x) == 0
    assert sp.degree(P,x) < sp.degree(F*G,x)
    for seq, value in ((inner,target),(outer,0)):
        for y,d in seq:
            for j in range(d):
                assert sp.diff(W*P-value,x,j).subs(x,y) == 0
    normalized = target/(4*h)**ell
    Q = sp.rem(G*sp.invert(G,F,x)*normalized,F*G,x)
    assert sp.Poly(sp.rem(Q,F,x),x).LC() == (4*h)**(-ell)
    constant = sp.rem(G*sp.invert(G,F,x),F*G,x)
    norm_bound = sum(abs(a)*8**j for (j,),a in sp.Poly(constant,x).terms())
    assert norm_bound >= sp.prod((7/abs(inner[0][0]-y))**d for y,d in outer)
print("CCV: exact moment recovery, multiplicities and two lower bounds at 3 gap scales")
