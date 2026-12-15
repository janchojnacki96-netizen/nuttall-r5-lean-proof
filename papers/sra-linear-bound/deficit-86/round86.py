"""Finite checks for the integer obstruction. No data for m(r) are used."""
from fractions import Fraction as Q
import sympy as sp

if not __debug__:
    raise SystemExit("Run without -O")


def derivatives():
    R = sp.symbols("R", positive=True)
    U, V = sp.symbols("u v")
    A = sp.Function("A")(U,V)
    def D(f):
        return -U**2*f.diff(U)+V*(U-1)*f.diff(V)
    # First check the parameter flow, then differentiate a generic function.
    sub = {U:1/sp.log(R), V:sp.log(R)/R}
    for y in (U,V):
        assert sp.simplify(R*sub[y].diff(R)-D(y).subs(sub))==0
    def dR(f):
        return f.diff(R)+D(f)/R
    F = U*A/R
    B = D(A)-(1+U)*A
    assert sp.simplify(dR(F)-U*B/R**2)==0
    assert sp.simplify(dR(dR(F))-U*(D(B)-(2+U)*B)/R**3)==0
    print("Both derivative formulas and the parameter flow: exact")


def fractional(z):
    return z % 1


def discrepancy(points):
    ordered = sorted(map(fractional,points))
    n = len(ordered)
    return (max(Q(i+1,n)-x for i,x in enumerate(ordered))
           +max(x-Q(i,n) for i,x in enumerate(ordered)))


def check_arc_bound():
    # An increasing concave quadratic with reciprocal slope q at 0.
    # All operations below are on fractions, including discrepancy.
    count = 0
    for q in (Q(17),Q(63,5),Q(120),Q(1000,3)):
        for phase in (Q(0),Q(1,2),Q(17,23)):
            for H in (2, int(q)+2, int(4*q), int(12*q)):
                curvature = Q(1,10**5)/q**2
                def g(x):
                    return phase+x/q-curvature*x*x/2
                values = [g(i) for i in range(H)]
                deriv = 1/q-curvature*H
                assert deriv>0
                bound = (g(H)-g(0)+2)/H + 1/(4*H*deriv)
                assert discrepancy(values)<=bound
                if H>=int(q)+2:
                    assert max(abs((x+Q(1,2))%1-Q(1,2)) for x in values)>=Q(1,2)-1/(2*q)
                count += 1
    print("Rational concave examples, exact arc bounds:",count)
    for q in (50,100,200):
        for H in (q,3*q//2,2*q,11*q//5):
            points = [Q(i,q) for i in range(H)]
            t = Q(H,q)
            b = fractional(t)
            assert abs(discrepancy(points)-b*(1-b)/t)<=Q(2, q)
    print("Uniform grids and the fractional part of the window length: 12 checks")


if __name__=="__main__":
    derivatives()
    check_arc_bound()
