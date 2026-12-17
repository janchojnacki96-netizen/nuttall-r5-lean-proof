"""Alfa CXV–CXVII. Finite tests, not asymptotic certificates. Requires mpmath and NumPy."""
from mpmath import mp
import numpy as np

mp.dps = 45


def charts():
    # Two independent calculations of d²R/d(log A)² on the limiting chart.
    count = 0
    for sk, sx in [("0.25", "0.3333333333333333"), ("0.31", "0.28"),
                   ("0.4", "0.34")]:
        k, s = mp.mpf(sk), mp.mpf(sx)
        def data(x, t):
            z = (1-x)**(1/k)
            h = 1-t
            y = (1-z)/h
            ell = 1/mp.sqrt(1-y*y)
            v = mp.atanh(y)
            return ell*(mp.acos(y)-mp.pi*z**(1-k)/2)/h, v, -2*ell*z**(1-k)/(k*h)
        def g(t):
            a, v, _ = data(s, t)
            return mp.diff(lambda x: data(x, t)[0]-data(x, t)[1]*a/v, s)
        L = lambda t: mp.log(2*s*g(t)/k)
        R = lambda t: k*data(s, t)[2]/(2*g(t))
        for t in map(mp.mpf, ("0.0001", "0.0003", "0.0005")):
            assert g(t) > 0 and data(s, t)[0] > 0
            d1, d2 = mp.diff(L, t), mp.diff(L, t, 2)
            result = (mp.diff(R, t, 2)*d1-mp.diff(R, t)*d2)/d1**3
            du = mp.mpf("1e-8")
            def inverted(u):
                return R(mp.findroot(lambda x: L(x)-u, t))
            numeric = (inverted(L(t)+du)-2*R(t)+inverted(L(t)-du))/du**2
            assert abs(result) > mp.mpf("1e-6")
            assert abs(numeric-result) < mp.mpf("1e-9")*(1+abs(result))
            count += 1
    return count


def phase_average():
    # Quadratic model P(u)=u²+u. Integral on a full period is exactly diagonal.
    for m in (5, 23, 71):
        u = np.pi*np.arange(1024)/1024
        t = np.arange(m)[:, None]/1000
        for b in (1, 2, 5):
            phase = b*1000*((u-t)**2+u-t)
            energy = np.mean(abs(np.mean(np.exp(1j*phase), axis=0))**2)
            assert abs(energy-1/m) < 1e-12
    return 9


def filter_model():
    # A switch of 0 and pi near a slowly moving gap, far from 0 and pi.
    # Here the symmetric bumps are disjoint, allowing exact Fourier translation.
    m = 32768
    rho = .13
    y = (np.arange(m)/m-.5)*2*np.pi
    w = np.clip(abs(y)/rho-1, 0, 1)
    def flat(v):
        return np.exp(-1/np.maximum(v, 1.e-10))
    bump = flat(1-w)/(flat(w)+flat(1-w))
    coeff = np.fft.fft(np.fft.ifftshift(bump)).real/m
    l = np.arange(-1800, 1801)
    B = coeff[l]
    n = np.arange(-2000, 2001)
    alpha = np.pi/2+n*1e-6
    u = lambda j: np.where(j >= 0, 1., (-1.)**j)
    d = np.empty(len(n))
    for j in range(0, len(n), 100):
        ind = slice(j, j+100)
        K = 2*np.cos(alpha[ind, None]*l)*B
        d[ind] = .8*(u(n[ind])-np.sum(K*u(n[ind, None]-l), axis=1))
    assert np.min(abs(d)) >= .5 and np.max(abs(d)) <= 1
    ratios = []
    for angle in (-.02, 0, .02):
        term = np.exp(1j*(np.pi/2+angle)*n-(1+1j*.25)*n**2/(2*150**2))
        ratios.append(abs(d@term)/abs(u(n)@term))
    assert max(ratios) < 1.e-6
    return max(ratios)


if __name__ == "__main__":
    print("PASS charts", charts(), "phase averages", phase_average(),
          "max ratio in three filtered sums", filter_model())
