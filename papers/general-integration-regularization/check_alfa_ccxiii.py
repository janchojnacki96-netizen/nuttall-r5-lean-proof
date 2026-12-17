"""Local exact identities and numerical stress cases. Does not verify contour estimates."""
from fractions import Fraction as Q
import math
import mpmath as mp
import sympy as sp


def exact():
    q, r, k, T, U, h, x, z = sp.symbols("q r k T U h x z", positive=True)
    D0 = 2*r*(1-x)/(k*T)
    q = r + r*x/(k*T*(U+h))
    assert sp.cancel((2*q/(k*T)-D0)/(q-r)-2*(U+h)-2/(k*T)) == 0
    v = 2/(1+sp.sqrt(1+2*z))
    G = 2-2*sp.log(v)-2/v-z*v
    assert sp.simplify(sp.diff(G, z)+v) == 0
    a = (1+sp.sqrt(1-2*x))/x
    assert sp.simplify(sp.diff(2*(2-sp.log(a)-2/a), x)-a) == 0
    assert sp.simplify((2-sp.log(a)-2/a).subs(x, Q(1,2)) - 1 + sp.log(2)) == 0
    # Charge depending on r cancels from the derivative of an exact threshold.
    b, ell = sp.symbols("b ell", positive=True)
    for s, inverse in [(2, sp.exp(b-2*h)), (-2, 2*sp.exp(b+2*h-2))]:
        root = ell-inverse
        jac = sp.Matrix([root, sp.diff(root,h)]).jacobian([ell,b])
        assert sp.simplify(jac.det()-s*inverse) == 0


def psi(x):
    if x <= 0:
        return mp.ninf
    if x >= mp.mpf('0.5'):
        return 1+mp.log(x/2)/2
    a = (1+mp.sqrt(1-2*x))/x
    return 2-mp.log(a)-2/a


def jump(z):
    v = 2/(1+mp.sqrt(1+2*z))
    return 2-2*mp.log(v)-2/v-z*v


def numerical():
    mp.mp.dps = 65
    for z in [mp.mpf(10)**(-n) for n in (3, 5, 10, 20)]:
        for x in map(mp.mpf, ['0.4','0.5','0.9','1','1.1','2']):
            cost = 2*psi(x)
            assert cost > 0
            delta = 2*psi(x-z)-cost-jump(z)
            assert delta < 0 if x <= 1 else delta > 0
    # Rival switch from a larger position (costly) to a smaller one (cheap)
    # as cost increases at time zero. Reverse switch as time increases.
    x, y = mp.mpf('0.7'), mp.mpf('1.2')
    gap = 2*(psi(y)-psi(x))
    assert 2*psi(y)-(gap+mp.mpf('0.01')) < 2*psi(x)
    assert 2*psi(y)-(gap-mp.mpf('0.01')) > 2*psi(x)
    assert 2*psi(y-mp.mpf('0.1'))-(gap+mp.mpf('0.01')) > 2*psi(x-mp.mpf('0.1'))
    # Finite grids converging to the example in CCXI section 4.
    for j in range(1, 21):
        z = mp.mpf(j)/100
        grid = [mp.mpf('0.5')+mp.mpf(n)/100 for n in range(25)]
        best = max(grid, key=lambda a: 2*psi(a-z)-(2*a-1))
        assert mp.almosteq(best-z, mp.mpf('0.5'))
        assert 2*psi(best-z)-(2*best-1) > jump(z)
    for gamma in [Q(1,4), Q(3,4)]:
        for W in (10, 100, 1000):
            U = W/2+math.log(2)/2
            limit = max(1, 2*(1-gamma))
            assert abs(max(1, W*(1-gamma)/U)-limit) <= 2/W


def projection():
    # Finite analogue of CCXIV: coalesce 3 nodes at each of 3 centers.
    x = sp.symbols('x')
    centers = [sp.Rational(i, 5) for i in [1, 2, 3]]
    weight = 1+x+x*x
    m = 5
    for star in centers:
        basis = sp.prod((x-y)**m for y in centers if y != star)
        # Truncated inverse in the local power series ring.
        local = sp.invert(weight*basis, (x-star)**m, x)
        p = sp.expand(basis*local)
        total = sp.Integer(0)
        for y in centers:
            err = sp.expand(weight*p-int(y==star))
            assert sp.rem(err,(x-y)**m,x) == 0
            for j, d in enumerate([1,-3,4]):
                w = y + j*sp.Rational(1,10**24)
                total += d*(weight*p).subs(x,w)
        assert abs(total-2) < sp.Rational(1,10**105)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    exact()
    numerical()
    projection()
    print("PASS CCXI–CCXIV: recentering, derivatives, ties, switch, fold, clustered jets")
