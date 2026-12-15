"""Numerical illustration only. Fourier convention exp(+i xi x), using ifft."""
import numpy as np
from scipy.integrate import quad

b = np.pi/8
sigma = 2*np.sqrt(2.)
eta = 0.2
B = np.pi*(np.arange(100)+.5)**2
left,right = sigma+.01, sigma+.51
center,half = (left+right)/2,(right-left)/2


def test(x):
    y = (x-center)/half
    return np.exp(1-1/np.maximum(1-y*y,1.e-6))


def density(x):
    k = x-2*eta*b
    return k**3*np.exp(-2*k)*np.exp(-eta*B/(2*k)).sum()/256


def rescaled(s,nu):
    z = s/np.sqrt(nu)-1j/nu
    u = z+1j*b
    delta = 1j*np.expm1(4*z)
    Y = delta+1j
    inv = 1/delta
    total = np.zeros_like(u)
    for a in B:
        t = (Y**2*(a*a-3*a*delta+.75*delta**2)
             +1.5*Y*(a*delta**2-.5*delta**3))
        total += 2*t*np.exp(-a*inv)
    return (np.exp(u-eta*s*s-2j*eta*np.sqrt(nu)*(b-1/nu)*s)
            *(np.sqrt(nu)*delta)**(-4.5)*total)


def spectral(nu,nsamples,width):
    step = 2*width/nsamples
    assert np.pi/step/np.sqrt(nu)>right
    samples = rescaled(step*np.arange(-nsamples//2,nsamples//2),nu)
    scaled_freq = 2*np.pi*np.fft.fftfreq(nsamples,step)/np.sqrt(nu)
    return (np.abs(np.fft.ifft(samples))**2*test(scaled_freq)).sum()*nsamples*step


if __name__=="__main__":
    target = quad(lambda x: test(x)*density(x),left,right,
                  epsabs=1.e-14,epsrel=1.e-12)[0]
    print("Floating point illustration, 100 terms. No interval certification.")
    print("eta, lower edge, upper edge, predicted mass")
    print(f"{eta} {left:.10f} {right:.10f} {target:.12g}")
    print("nu   N  width12_N   width14_2N   ratio_to_limit")
    for nu in [256,1024,4096,16384,65536,262144,1048576]:
        N = max(16384,int(128*np.sqrt(nu)))
        v=spectral(nu,N,12)
        u=spectral(nu,2*N,14)
        print(f"{nu}  {N}  {v:.12g}  {u:.12g}  {u/target:.8f}",flush=True)
