"""Numerical checks of the exact positive-axis integral in stage 80."""
import mpmath as mp
from math import factorial

if not __debug__:
    raise SystemExit("Run Python without -O")

mp.mp.dps = 76
gamma = mp.cos(mp.pi/8)
tau = mp.mpf("0.001")
for k, m, B, xi0, qr, qi, gap in (
        (3,1,2,9,2,1,3), (7,3,4,14,3,-3,4),
        (13,5,5,27,3,7,3), (30,9,7,41,8,-11,8)):
    q = mp.mpc(qr,qi)
    omega = tau+xi0/(2*q)
    a = gap/(2*q)
    def R(w):
        return (1+mp.sqrt(2)*gamma*w/B+w*w/(2*B*B))**m
    # Repeated application of Q(D/sqrt(2)) to Y^k.
    p = [mp.mpf(1)]+[mp.mpf(0)]*k
    for j in range(m):
        dp = [0]+[(k-i)*t for i,t in enumerate(p[:-1])]
        ddp = [0]+[(k-i)*t for i,t in enumerate(dp[:-1])]
        p = [x+mp.sqrt(2)*gamma*y/B+z/(2*B*B) for x,y,z in zip(p,dp,ddp)]
    def integrand(Y):
        x = 2*Y/(1+mp.sqrt(1+2*Y/xi0))
        return mp.exp(-omega*Y-a*x)*mp.polyval(p,Y)
    direct = mp.quad(integrand,[0,k,2*k,4*k,8*k,mp.inf])
    def aux(u):
        w = omega+a*u
        return u**(-mp.mpf("1.5"))*mp.exp(-a*xi0*(u-1)**2/(2*u))*R(w)/w**(k+1)
    transformed = factorial(k)*mp.sqrt(a*xi0/(2*mp.pi))*mp.quad(aux,[0,1,2,5,10,mp.inf])
    base = factorial(k)*abs(R(omega)/omega**(k+1))
    assert abs((transformed-direct)/base)<mp.mpf("1e-30")
    assert abs(direct)<=base*mp.sqrt(abs(q)/qr)
    print("k=%d m=%d |integral|/majorant = %s" %
          (k,m,mp.nstr(abs(direct)/(base*mp.sqrt(abs(q)/qr)),12)))
print("Four numerical comparisons agreed within 1e-30 of the Laplace scale.")
