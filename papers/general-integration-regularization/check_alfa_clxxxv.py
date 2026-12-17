"""Checks of the common-contour algebra and local stability. Not a sign proof."""
from fractions import Fraction as Q
import mpmath as mp
mp.mp.dps = 90
for n in range(500):
    gamma = Q(n,1000)
    xi = (gamma+Q(1,2))/2
    a = (max(gamma,Q(1,3))+Q(1,2))/2
    assert gamma<xi<Q(1,2)
    assert a>gamma and 2*a<1 and 3*a>1 and 1-a>gamma
    assert 2*gamma<1
print("PASS 500 ranges of exponents")
# At w=2*pi*i/n, P is almost zero if its coefficients are almost equal.
# Check (185.2) with complex g and a wide range of coefficients.
for n in (3,7,17,50):
    for power in (0,3,7):
        r = mp.mpf(10)**22
        rho = mp.mpf('0.00006')
        q = r*(1+mp.mpf('.0001'))
        D = mp.mpf('1000')
        A0 = r/100
        ts = [mp.mpf(j)*10**power for j in range(n)]
        As = [A0*(1+D*t/(r*rho)) for t in ts]
        ds = [mp.exp(-mp.mpf(90)/(1+j)) for j in range(n)]
        for angle in ('0','.7','1.5707963','1.5707964'):
            wall = mp.exp(1j*mp.mpf(angle))/D
            w = q/r*D*wall
            y = q*rho*wall/A0
            direct = mp.fsum(d*mp.exp(-(b-A0)*y) for d,b in zip(ds,As))
            factored = mp.fsum(d*mp.exp(-t*w) for d,t in zip(ds,ts))
            assert abs(direct-factored)<mp.mpf('1e-60')
print("PASS 48 weighted sums in the two half-planes")
def factor(z,a):
    return 3*(z-a)/(9-a.conjugate()*z)
for n in (3,8,32):
    zeros = [mp.exp(2j*mp.pi*j/n)/6 for j in range(n)]
    z = mp.mpc('.12','.04')
    for delta in (0,mp.mpf('1e-9'),mp.mpc('.03','.04'),zeros[0]-z):
        budget = 0
        ratio = 1
        for a in zeros:
            ratio *= factor(z+delta,a)/factor(z,a)
            budget += 2*abs(delta)*(1+1/abs(z-a))
        assert abs(ratio-1)<=mp.expm1(budget)
print("PASS 12 relative bounds including shifts through zeros")
