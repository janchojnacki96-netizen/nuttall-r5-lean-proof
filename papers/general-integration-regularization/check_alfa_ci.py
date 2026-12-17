"""Alfa CI. Exact residue moments, plus a numerical kernel check on both exits."""
from fractions import Fraction as F
from math import comb, factorial as fac
import mpmath as mp


def coeff(q, n, j, m):
    return (-1)**(n-j)*comb(n, j)*fac(m-j-1)//fac(m-n-1)


def exact(q, m):
    for n in range(1, (m+1)//2):
        c = [F(coeff(q,n,j,m), q**(n-j)) for j in range(n+1)]
        for t in range(n+1):
            val = sum(c[j]*F(q**(m-1-j-t),fac(m-1-j-t)) for j in range(n+1))
            assert val == (F((-1)**n*fac(n)*q**(m-1-2*n),fac(m-1-n)) if t==n else 0)
    return 1


def trial(q, p, v0):
    m = 2*q
    mp.mp.dps = 60+q
    a = 2*(1-mp.mpf(p)/q)
    b = mp.sqrt(4-a*a)
    v = mp.mpf(v0)
    w = a+1j*b*mp.cosh(v)
    phi = mp.quad(lambda t: -b*b*mp.sinh(t)**2/(a+1j*b*mp.cosh(t)), [0,v])
    norm = mp.exp(-q*(phi+2*mp.log(w)-w)/2)
    def pol(n):
        co = [mp.mpf(coeff(q,n,j,m))/q**(n-j) for j in range(n,-1,-1)]
        return mp.polyval(co,w,derivative=True)
    P, dP = pol(p)
    S, dS = pol(p-1)
    h = mp.mpf((-1)**(p-1)*fac(p-1)*q**(m+1-2*p))/fac(m-p)
    S, dS = -S/h, -dS/h
    K = norm**2*(P*dS-S*dP)
    M = (-1)**p*abs(norm)**2*(P*S.conjugate()-S*P.conjugate())/(w.conjugate()-w)
    K0 = -b/(2*((w-a)**2+b*b))
    g = mp.log(mp.tanh(v/2))/2
    M0 = 1j*mp.sinh(-2*g)/(w.conjugate()-w)
    # Reverse the relative sign by omitting the lower period at odd p.
    if p%2:
        assert abs(M/M0+1)>1
    assert abs(abs(M0/K0)-mp.tanh(v)) < mp.mpf('1e-40')
    return float(abs(K/K0-1)),float(abs(M/M0-1))


if __name__ == '__main__':
    print("exact cases",sum(exact(q,2*q) for q in range(3,19)))
    for v in ['0.6','1.1']:
        for parity in [0,1]:
            prev = None
            for q in (32,64,128,256):
                p=3*q//4+parity
                err=trial(q,p,v)
                print(v,q,p,*('%.7g'%x for x in err))
                if prev:
                    assert max(err)<max(prev)
                prev=err
            assert max(err)<0.04
