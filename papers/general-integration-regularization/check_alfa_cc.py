"""Exact checks for CC-CCIV. Requires SymPy and two older checkers in this directory."""
from fractions import Fraction as Q
from itertools import combinations
from math import factorial
from pathlib import Path
import re
import sympy as sp

from check_alfa_cxciv import Z, single_weight, primitive
from check_alfa_cxcvi import certify, binade


def signs():
    # Test (200.1) with x = exp(-t), R(t) = integral_0^x A(u) du.
    # An even root of A between changes checks the handling of stationary points.
    x = sp.Symbol("x")
    count = 0
    grid = [sp.Rational(i, 8) for i in range(1, 8)]
    for n in range(8):
        for nodes in combinations(grid, n):
            A = (1-3*x)**2 * sp.prod(c-x for c in nodes)
            R = sp.integrate(A, (x, 0, x))
            tests = [R.subs(x, c) for c in nodes[1::2]]
            if n % 2:
                tests.append(R.subs(x, 1))
            assert len(tests) == (n+1)//2
            # Independent check at ALL stationary points and the finite boundary.
            extrema = [
                R.subs(x,c) for c in (*nodes, sp.Rational(1,3))]
            assert (all(y >= 0 for y in tests)
                    == (min(extrema) >= 0 and R.subs(x,1) >= 0))
            assert ((all(y > 0 for y in tests[:n//2]) and all(y >= 0 for y in tests))
                    == (min(extrema) > 0 and R.subs(x,1) >= 0))
            count += 1
    # Explicit tangency at an interior minimum and equality only at the boundary.
    for j in (2, 3, 4, 5):
        R = x*(1-2*x)**j
        assert R.diff(x,j).subs(x,sp.Rational(1,2)) != 0
        assert all(R.diff(x,k).subs(x,sp.Rational(1,2)) == 0 for k in range(j))
    R = x*(1-x)
    assert R.subs(x,1) == 0 and R.subs(x,Q(1,2)) > 0
    print("CC:", count, "sign patterns and four contact orders")


def kernel():
    # Direct check of (202.2) with finite discrete measures and ordered nodes.
    for p in range(2, 7):
        nodes = list(range(1, p+2))
        V = lambda x: sp.Matrix([[(-x)**j for j in range(p)]])
        rows = [sum((V(x)*x**d/sp.factorial(d) for x in nodes), sp.zeros(1,p))
                for d in reversed(range(p-1))]
        lhs = sp.Matrix.vstack(*rows, V(0)).det()
        rhs = 0
        for seq in combinations(nodes, p-1):
            vd = sp.prod(b-a for a,b in combinations(seq,2))
            det = sp.Matrix.vstack(V(0), *(V(x) for x in seq)).det()
            rhs += (-1)**(p*(p-1)//2)*vd*det/sp.prod(factorial(i) for i in range(p-1))
        assert lhs == rhs and lhs > 0
    print("CCII: ordered row integral signs through order 6")


def certificates():
    rows = Path(__file__).with_name("ALFA_CXCVIII.md").read_text(encoding="utf-8")
    data = re.findall(r"^\| (\d+) \| \$(\d+/\d+)\$ \| (\d+) \| (—|−\d+) \| (−\d+) \|", rows, re.M)
    assert len(data) == 11
    for order, arg, level, lo, hi in data:
        r, a, M = int(order), Q(arg), int(level)
        before, now = certify(r, a, M, precision=180 if r >= 4 or M > 10 else 120)
        assert now[0] > 0 and binade(now[0]) == int(hi.replace("−","-"))
        if M:
            assert before[1] < 0 and binade(-before[1]) == int(lo.replace("−","-"))
        else:
            assert before is None and lo == "—"
    for a, poly, target in [(Q(1,4), Z*(Z+1), 0),
                             (Q(3,8), Z*(Z**2+12), 0),
                             (Q(1,3), Z*(Z**2+12), 1)]:
        assert single_weight(poly, 2, 1, 1, 0, a) == (target == 0)
        if target:
            g = primitive(poly, 1, 1, 0, a)
            assert sp.expand(g-3*(Z**2+6*Z+30)) == 0
            assert single_weight(g, 2, 1, 1, 0, a)
        if a == Q(3,8):
            assert not single_weight(poly, 3, 1, 1, 0, a)
    D = lambda P: sp.expand((Z**2+12)**2*P-48*Z)
    assert sp.factor(D(Q(3,8))-Q(3,8)*(Z-2)**2*(Z**2+4*Z+36)) == 0
    assert D(Q(1,3)).subs(Z, 2) < 0
    print("CCIII: eleven certified minima, two exact contacts and two sign changes")


def reduction():
    s = sp.Symbol("s", positive=True)
    y = sp.Function("R")(s)
    for P, Q0 in [(s**2+1, 2-s), (s**4-3, s**2), (1+s, -1+s**3)]:
        F = P+Q0*y
        d = sp.diff(sp.exp(-s)*F/Q0,s).subs(sp.diff(y,s),y-1/s)
        num = s*(Q0*P.diff(s)-(Q0.diff(s)+Q0)*P)-Q0**2
        assert sp.simplify(s*Q0**2*sp.exp(s)*d-num) == 0
    # Compute the normalized jets of I f in two ways and verify (204.1).
    for P in [1+s**2, 1-2*s+s**3, 2*s+3*s**2]:
        c = P.subs(s,0)
        poly = sp.Poly(P,s)
        H = sum(poly.nth(j)*factorial(j-1)*sum(s**i/factorial(i) for i in range(j))
                for j in range(1,poly.degree()+1))
        jets = [H+c*y]
        derivative = -P
        for i in range(6):
            current = sp.expand(s*(sp.diff(jets[-1],s)-jets[-1])).subs(sp.diff(y,s),y-1/s)
            assert sp.expand(current-derivative) == 0
            jets.append(derivative)
            derivative = sp.expand(s*(sp.diff(derivative,s)-derivative))
        for p in range(1,5):
            mat = sp.Matrix(p,p,lambda i,j: jets[i+j])
            assert sp.expand(mat.det()-mat.subs(y,0).det()-c*y*mat.cofactor(0,0)) == 0
    print("CCIV: three rational reductions and twelve first-integral determinants")


if __name__ == "__main__":
    signs()
    kernel()
    reduction()
    certificates()
