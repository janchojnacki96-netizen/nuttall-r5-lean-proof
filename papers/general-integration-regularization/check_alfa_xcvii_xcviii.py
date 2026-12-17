"""Finite complex Gaussian and periodic resonance checks. NumPy only."""
import numpy as np

if not __debug__:
    raise RuntimeError("Run without -O")


def resonance(period, peak, harmonic, sign):
    # Synthetic actions with exact stationary modulus and a resonant linear part.
    # H' = peak/n-1. The imaginary log has derivative omega at the peak.
    m = len(period)
    omega = 2*np.pi*(sign*harmonic+1/m)
    Fourier = np.mean(np.asarray(period)*np.exp(2j*np.pi*np.arange(m)/m))
    assert abs(Fourier) > .05
    lam = 1+1j*omega
    n0 = int(peak)
    length = int(13*np.sqrt(peak))
    n = np.arange(n0-length, n0+length+1)
    delta = n-peak
    osc = np.exp(2j*np.pi*(n % m)/m)
    # Both sides have the same unit factor exp(-i omega * peak) removed.
    weight = np.asarray(period)[n % m]*osc
    y = delta/peak
    g = np.exp(-lam*delta**2/(2*peak))
    b = np.exp(lam*peak*(np.log1p(y)-y))
    exact = np.sum(weight*b)
    quadratic = np.sum(weight*g)
    leading = Fourier*np.sqrt(2*np.pi*peak/lam)
    for a in range(m):
        assert abs(sum(g[n % m == a])-np.sqrt(2*np.pi*peak/lam)/m) < 2*abs(lam)+1e-6
    return abs(exact/leading-1), abs(quadratic/leading-1)


def run():
    worst = [0., 0.]
    cases = 0
    for d in ([1], [1, -1], [1, 0, -1], [.2, .4, 0, -1], [0, 0, 0, .9, 0]):
        for n in (260000.25, 1150000.37, 2200000.83):
            for sign in (-1, 1):
                for harmonic in (1, 3, 5):
                    a, b = resonance(d, n, harmonic, sign)
                    assert a < 1e-5 and b < 1e-9
                    worst = max(worst[0], a), max(worst[1], b)
                    cases += 1
    print("PASS", cases, "resonance models. Largest relative differences",
          *(float(x) for x in worst))


if __name__ == "__main__":
    run()
