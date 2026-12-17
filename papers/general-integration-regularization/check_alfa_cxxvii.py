"""Kontrola (127.1) oraz (128.1)–(128.4) na jawnej fazie modelowej."""
import numpy as np
from scipy.special import roots_legendre

s = 1 / 3
n = np.arange(2, 200002, dtype=float)
u = s * np.log(n) + (-1.)**n * s / (8 * n)
D = n * (1.5 + .5 * np.cos(n**2))
gaps = np.diff(u)
assert np.all(gaps >= s / (2 * n[1:]))
assert np.min(gaps * (1 + np.maximum(D[:-1], D[1:]))) >= s / 2
assert np.ptp((n[:-1] * gaps)[-100:]) > s * .49

# F_x(0, theta) = (i + 1/T)*theta.
# F(x, theta) = x*(i+1/T)*theta + x^2*(-1/T + theta/(10*T) + i*theta^2/2).
t, wt = roots_legendre(1200)
chi = (1 - t*t)**4
chi1 = -8*t*(1 - t*t)**3
chi2 = 8*(1 - t*t)**2 * (7*t*t - 1)
wt /= wt @ chi
count = 0
for T in (10., 14., 18., 22.):
    q = np.exp(T)
    R = q / T
    b = 1j / (1j + 1 / T)
    theta = t*b
    assert np.max(np.abs(theta * (1j + 1 / T) - 1j*t)) < 1e-14
    assert np.max(np.abs(theta.imag)) <= 1 / T
    total = -1 + 0j
    for j in range(-20, 21):
        if not j:
            continue
        x = j * (1 + .08 * np.sin(j)) * T / q
        phase = q * (x*(1j+1/T)*theta + x*x*(-1/T + theta/(10*T) + .5j*theta**2))
        d1 = q * (1j*x + x*x*(b/(10*T) + 1j*b**2*t))
        d2 = 1j*q*x*x*b*b
        assert np.min(np.abs(d1)) >= .5*q*abs(x)
        assert np.max(phase.real + .5*R*x*x) < 1e-12
        amp = 1 + .1j*b*t
        f = chi*amp
        f1 = chi1*amp + .1j*b*chi
        f2 = chi2*amp + .2j*b*chi1
        z = np.exp(phase)
        direct = wt @ (f*z)
        parts = wt @ (z*(f2/d1**2 - 3*f1*d2/d1**3 + 3*f*d2**2/d1**4))
        assert abs(parts - direct) < 3e-13
        assert abs(direct) * (q*x)**2 < 40
        total += (-1)**j * direct
        count += 1
    assert abs(total + 1) < .15
    print("T", T, "absolute extraction error", abs(total + 1))
print("PASS", len(gaps), "neighbour gaps and", count, "integrations by parts")
