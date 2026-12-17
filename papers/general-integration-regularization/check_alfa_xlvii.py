"""Alfa XLVII. Diagnostics for the three-window determinant and the transition.
Run with Python 3 and mpmath, without -O. No claim about asymptotic errors.
"""
from mpmath import mp

mp.dps = 70


def compare(e, gap, phase, amplitude, jump):
    # Use the sinh kernel directly, without its Cauchy factorization.
    a, b = 2*e, mp.mpf(2)
    A = a + mp.j*b
    saddle = A + mp.j*(gap*e)**2*(1+mp.j*e)
    u = mp.log(1/e)/e
    nodes = [saddle, mp.conj(saddle), u]

    def g(w):
        return mp.log((w-A)/(w-mp.conj(A)))/4

    def kernel(w, z):
        if w == z:
            return mp.j*(1/(w-A)-1/(w-mp.conj(A)))/4
        return mp.j*mp.sinh(g(z)-g(w))/(z-w)

    z = amplitude*mp.exp(mp.j*phase)
    masses = [v/kernel(w, w) for w, v in zip(nodes, [z, mp.conj(z), jump])]
    direct = mp.eye(3)
    for i, w in enumerate(nodes):
        for j, v in enumerate(nodes):
            direct[i, j] += kernel(w, v)*masses[j]
    determinant = mp.det(direct)
    plus, minus = abs(saddle-A), abs(saddle-mp.conj(A))
    beta2 = 4*plus*minus/(plus+minus)**2
    h, real_h = mp.exp(2*g(saddle)), mp.exp(2*g(u))
    factor = (h-real_h)/(h+real_h)

    def Q(v):
        return abs(1+v)**2-beta2*abs(v)**2

    formula = Q(z)+jump*Q(z*factor**2)
    assert abs(determinant-formula) < mp.mpf('1e-53')*(1+abs(jump))
    return determinant.real


def three_windows():
    count = 0
    for gap in [mp.mpf('.2'), mp.log(4), mp.mpf('3')]:
        for e in [mp.mpf('.01'), mp.mpf('.0001')]:
            for j in range(16):
                phase = j*mp.pi/8
                for amplitude in [mp.mpf('.4'), 1, mp.exp(-10*gap*e)]:
                    for jump in [-e**(-5), -1, 0, e**5, e**(-3)]:
                        compare(e, gap, phase, amplitude, jump)
                        count += 1
                assert compare(e, gap, phase, mp.exp(-10*gap*e), -e**(-5)) < 0
                assert compare(e, gap, phase, mp.exp(-10*gap*e), -e**5) > 0
            assert compare(e, gap, mp.pi, 1, e**5) < 0
    print(count, "three-window identities plus sign checks: PASS")


def crossover():
    # Compare leading scalar equations only. T=log(1/e), -c*=alpha/T.
    for alpha in map(mp.mpf, ['-1', '0', '.5', '1', '1.1', '2']):
        errors = []
        for T in (10, 100, 1000):
            x = mp.findroot(lambda x: x-T-mp.log(x)-1, T+mp.log(T)+1)
            assert x>T
            scaled = max(T/x, alpha)
            errors.append(abs(scaled-max(1, alpha)))
        assert errors[2] <= errors[1] <= errors[0] and errors[2] < mp.mpf('.008')
    print("Leading transition model: PASS. No test of the full contour estimates.")


if __name__ == '__main__':
    three_windows()
    crossover()
