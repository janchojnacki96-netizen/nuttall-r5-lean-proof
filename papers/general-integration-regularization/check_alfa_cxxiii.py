"""Alfa CXXIII. Exact coefficient extraction in a quadratic model; complex tilt."""
import numpy as np


def example(N, model):
    rng = np.random.default_rng(N+model)
    j = np.arange(-3*N//4, 3*N//4+1)
    if model == 0:
        d = rng.choice([-1., 1.], size=j.size)*rng.uniform(.1, 1., size=j.size)
    elif model == 1:
        d = np.where(j % 13 == 0, (-1.)**j, 0.)
    else:
        d = np.cos(np.sqrt(2)*j)
    c = 1.3
    shift, w0 = .12, 1.83
    angles = 2*np.pi*np.arange(4*N)/(4*N)
    z = (angles+1j*shift)/c
    # Linear real variation is removed on the complex curve.
    assert max(abs(shift+1j*w0+1j*c*z-1j*(w0+angles))) < 5e-14
    obs = d*np.exp(1j*j*w0-(1+1j*np.log(N))*j*j/(2*N))
    recovered = np.fft.ifft(np.bincount(j%(4*N), weights=obs.real, minlength=4*N)
                            +1j*np.bincount(j%(4*N), weights=obs.imag, minlength=4*N))*(4*N)
    for n in (0, 3, 10):
        direct = np.sum(d*np.exp(j*(shift+1j*w0+1j*c*z[n])-(1+1j*np.log(N))*j*j/(2*N)))
        assert abs(direct-recovered[n]) < 1e-10
    assert abs(recovered.mean()-d[j == 0][0]) < 1e-12
    assert max(abs(recovered)) >= abs(d[j == 0][0])-1e-12


if __name__ == "__main__":
    for N in [32, 128, 512, 2048]:
        for model in range(3):
            example(N, model)
    print("PASS 12 extractions and 36 direct complex sums")
