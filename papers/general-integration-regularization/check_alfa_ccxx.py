"""Kontrola modelu CCXIX–CCXX. Bez wnioskowania o błędach dokładnych całek."""
import math
import cmath
import mpmath as mp
import sympy as sp

v, m, h = sp.symbols("v m h", positive=True)
H = 2*(1-h)-2*sp.log(v)-2/v+v*m
assert sp.diff(H, v, 3).subs(v, 2) == sp.Rational(1, 4)
assert sp.diff(H, v, 4).subs(v, 2) == -sp.Rational(3, 4)
assert sp.diff(H, v, 2).subs(v, 2) == 0
assert sp.diff(H, v).subs(v, 2) == m-sp.Rational(1, 2)


def center(a, x):
    return (a+cmath.sqrt(a*a-2*x))/x


def action(a, x, w):
    return 2-2*a*cmath.log(w)-2/w+x*w


def test_vertical():
    for a in (0.996, 1, 1.004):
        for diff in (-.003, -.0001, -1e-6, 0, 1e-6, .0001, .003):
            x = a*a/2+diff
            s = center(a, x)
            assert abs(-2*a/s+2/s**2+x) < 1e-14
            for i in range(-80, 81):
                y = i*.004
                loss = (action(a, x, s)-action(a, x, s.real+1j*y)).real
                bound = ((math.sqrt(-diff)*y*y+y**4) if diff <= 0
                         else (y*y-s.imag**2)**2)
                assert loss >= 0.003*bound-2e-15


def test_grid(n):
    # CCXI §4, koszty bez zaokrąglenia, z dokładnym progiem skoku.
    grid = [.5+.1*i/n for i in range(n+1)]
    winners = set()
    for j in range(1, n):
        z = .1*(j+.37)/n
        thresholds = [(action(1, u-z, center(1, u-z)).real-2*u+1)/2 for u in grid]
        vz = 2/(1+math.sqrt(1+2*z))
        jump = action(1, -z, vz).real/2
        order = sorted(range(n+1), key=thresholds.__getitem__, reverse=True)
        i = order[0]
        winners.add(i)
        assert i in (j, j+1)
        assert abs(grid[i]-z-.5) > n**-4
        assert thresholds[i]-max(thresholds[order[1]], jump) > n**-10
    assert len(winners) >= n//2


mp.mp.dps = 65
# Lokalny model A=2 eps q-2(q-p) log(v/b)-2qb/v+qb v*(ell-z).
# q-p ustalone. Początkowa faza i przesunięcie rzeczywiste są dowolne.
def test_phase(initial_y, phase):
    T = mp.mpf("30000")
    q0 = mp.mpf(10)**25
    eps = 1/(T*mp.mpf(".4"))
    b = eps/mp.log(T)
    m0 = (1+mp.sqrt(1-initial_y**2))/(initial_y**2)
    # Dla Im v=y mamy y^2*m^2-2*m+1=0, bierzemy m bliskie 1/2.
    m0 = 1/(initial_y**2*m0)

    def evaluate(n, x):
        q = q0-n
        a = q0/q
        w = (a+mp.j*mp.sqrt(2*x-a*a))/x
        val = 2*eps*q-2*q0*b*mp.log(w/b)+q*b*(x*w-2/w)
        return w, val

    w0, value0 = evaluate(0, m0)
    assert abs(w0.imag-initial_y) < mp.mpf("1e-55")
    # Dla ruchu o -n prędkość ma przeciwny znak do (220.4).
    fixed = 2*eps+b*(m0*w0-2/w0)
    slope = fixed.real*w0.imag/w0.real-fixed.imag
    assert mp.mpf(".65") < slope/(2*eps*w0.imag/w0.real) < mp.mpf("1.01")
    n0 = 2*int(mp.nint((mp.pi-phase)/(2*slope)))
    assert n0 > 0
    best = mp.inf
    for n in (n0-2, n0, n0+2):
        x = m0
        for _ in range(5):
            w, value = evaluate(n, x)
            x -= (value-value0).real/((q0-n)*b*w.real)
        w, value = evaluate(n, x)
        assert abs((value-value0).real) < mp.mpf("1e-39")
        assert abs((value-value0).imag/(n*slope)-1) < mp.mpf("1e-5")
        Z = mp.exp(value-value0+mp.j*phase)
        best = min(best, abs(Z+1))
    assert best < 3*slope
    return n0


if __name__ == "__main__":
    test_vertical()
    for size in (12, 32, 90, 200):
        test_grid(size)
    for y in (".25", ".03", ".003", ".0005"):
        print("Im v =", y, "even shifts", [test_phase(mp.mpf(y), p)
                                              for p in (-2, 0, 2)])
    print("PASS 21 verticals, 4 grids and 12 compensated phase tests")
