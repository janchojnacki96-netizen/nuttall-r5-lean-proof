"""Numerical checks of CCXV and the scalar profile. No determinant claims."""
from mpmath import mp
from check_alfa_lxxvii_lxxx import B

if not __debug__:
    raise RuntimeError("Run without -O")

mp.dps = 45


def compare(delta, angle, n):
    J = mp.mpf(n) + mp.mpf("0.5")
    z = 8 * mp.exp(1j * angle)
    h = lambda t: 1 / (1 + mp.exp(2 * mp.pi * t))
    f = lambda t: mp.exp(-z * (1 + 1j * t / J) ** delta)
    correction = -1j * mp.quad(lambda t: h(t) * (f(t)-f(-t)), [0, 1, 4, mp.inf])
    # (215.2), evaluated independently of the rotated ray
    ref = J * (mp.gamma(1+1/delta) * mp.exp(-(mp.log(8)+1j*angle)/delta)
               - mp.quad(lambda t: mp.exp(-z*t**delta), [0, 1])) + correction
    if angle < 1:
        # The integral test bounds the discarded absolute tail.
        N = 2000
        err = J/delta * mp.gammainc(1/delta, z.real*(N/J)**delta, mp.inf) / z.real**(1/delta)
        assert err < mp.mpf("1e-27")
        other = mp.fsum(mp.exp(-z*(j/J)**delta) for j in range(n+1, N+1))
    else:
        other = -1j * mp.quad(lambda t: (1-h(t))*f(-t)+h(t)*f(t),
                              [0, 1, 4, 16, 64, 256, 1024, mp.inf])
    residual = abs(ref-other)
    assert residual < mp.mpf("1e-25"), (delta, angle, n, residual)
    return residual


if __name__ == "__main__":
    errors = [compare(d, a, n) for d in (mp.mpf(".5"), mp.mpf(".8"))
              for a in (mp.mpf(".35"), mp.pi/2, mp.pi/2+mp.mpf(".08"))
              for n in (3, 9)]
    k = mp.mpf(".25")
    value = B(k, mp.mpf(1)/6, 0, 0)
    print("Abel-Plana comparisons:", len(errors), "max residual", mp.nstr(max(errors), 4))
    print("R(1/6) =", mp.nstr(value, 16))
    assert mp.mpf(".23969") < value < mp.mpf(".23970")
    assert B(k, mp.mpf(1)/3, 0, 0) > value
    assert B(mp.mpf(".45"), mp.mpf(".1"), 0, 0) < 0
