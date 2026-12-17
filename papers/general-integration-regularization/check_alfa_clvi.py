"""Rational bounds and scalar tests for CLVI–CLXVII. No contour error claims."""
from fractions import Fraction as Q
import mpmath as mp
mp.mp.dps = 60
# log(4)>1.35 and exp(2)>20/3 from positive partial sums
assert 4*sum(Q(1,(2*j+1)*3**(2*j+1)) for j in range(3))>Q(27,20)
assert sum(Q(2**j,int(mp.factorial(j))) for j in range(6))>Q(20,3)
a0=mp.findroot(lambda x:2-mp.log(x)-2/x, 5)
cv=2*(a0-1)/a0**2
def psi(m):
    if m>=mp.mpf('.5'):
        return 1+mp.log(m/2)/2
    a=(1+mp.sqrt(1-2*m))/m
    return 2-mp.log(a)-2/a
assert abs(psi(cv))<mp.mpf('1e-50')
assert 2*mp.exp(-2)<mp.mpf('.3')<cv<mp.mpf('.5')
def cost(m,a,z):
    return 1-mp.log(a)-mp.log(z)/2-1/(a*z)+a*m/2
for i in range(1,201):
    m=mp.mpf(i)/100
    v=(1+mp.sqrt(1-2*m))/m
    assert abs(m*v*v-2*v+2)<mp.mpf('1e-50')
    a=v.real
    assert abs(cost(m,a,max(1,2/a))-psi(m))<mp.mpf('1e-50')
    for f in ('.1','.75','1.25','5'):
        u=a*mp.mpf(f)
        assert cost(m,u,max(1,2/u))>psi(m)
    if i!=50:
        assert (2/v**2-4/v**3).real>0
    if i<50:
        assert 1+mp.log(m/2)/2>psi(m)
# Solve both stationary equations of the scaled limiting action
# with the exact exponential wall at finite D (F replaced by its limit).
def solve(m,z,k,D):
    lam=m+z
    v0=(1+mp.sqrt(1-2*m))/m
    g=lambda x:D*((z+x)**k-lam**k)
    gp=lambda x:D*k*(z+x)**(k-1)
    v,x=mp.findroot(lambda v,x:(-2/v+2/v**2+x,g(x)+mp.log(gp(x))-mp.log(v)),(v0,m))
    H=2-2*mp.log(v)-2/v+v*x-mp.exp(g(x))
    assert abs(mp.exp(g(x))*gp(x)-v)<mp.mpf('1e-45')
    assert abs(g(x).imag)<mp.pi/2
    assert (2/v**2-4/v**3).real>0
    assert (mp.exp(g(x))*(gp(x)**2+mp.diff(gp,x))).real>0
    return abs(H.real/2-psi(m))
for mu in ('.24','.36','.48','.53','.75','1.3','3'):
    for k in ('.37','.43','.49'):
        err=[solve(mp.mpf(mu),mp.mpf('.07'),mp.mpf(k),mp.mpf(10)**n) for n in (5,8,11)]
        assert err[2]<err[1]<err[0] and err[2]<mp.mpf('1e-7')
print("PASS 200 optimizations, 63 finite wall saddles, cv =",mp.nstr(cv,14))
# CLXVIII, leading model with endpoints +/-2i and unit Szego factors
def scaled(v,u,b):
    w,z=v/b,u/b
    g=lambda t:mp.log((t-2j)/(t+2j))/4
    if w==z:
        return -1/(b*b*(w*w+4))
    return 1j*mp.sinh(g(z)-g(w))/(b*b*(z-w))
points=[mp.mpc(3),mp.mpc(4),mp.mpc(1,1),mp.mpc(1,-1)]
for v in points:
    for u in points:
        assert abs(scaled(v,u,mp.mpf('1e-10'))+1/(v*u))<mp.mpf('1e-18')
print("PASS 16 scaled kernel pairs")
