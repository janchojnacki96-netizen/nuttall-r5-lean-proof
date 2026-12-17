"""Scalar regression tests for B. No determinant or contour certification."""
from fractions import Fraction
from math import ceil, floor
import mpmath as mp
import sympy as sp

mp.mp.dps = 80
v, y, t = sp.symbols("v y t", real=True)
H = -2*sp.log(v)-2/v+v/2
assert [sp.diff(H, v, j).subs(v, 2) for j in range(1, 5)] == [0, 0, sp.Rational(1,4), -sp.Rational(3,4)]
assert sp.diff(-sp.log(4+y)-4/(4+y), y, 2).subs(y, 0) == -sp.Rational(1,16)
# Inclined contour and quadratic loss at both stationary variables.
eta = sp.Rational(1,5)
V = eta*(1-y)+sp.I*y
loss = sp.factor(-sp.re(V-1/V)/(1-y)**2)
assert sp.simplify(loss-eta*((1+eta**2)*y+1-eta**2)/(y**2+eta**2*(1-y)**2)) == 0
assert sp.diff(eta*t-sp.exp(t)*sp.sin(eta*t),t,2).subs(t,0) == -2*eta
for degree in (1, 2, 4, 9):
    poly = sum((j+1)*v**j for j in range(degree+1))
    direct = sp.series(poly*sp.exp(-v/3),v,0,degree+3).removeO().expand()
    for j in range(degree+3):
        value = sum((i+1)*(-sp.Rational(1,3))**(j-i)/sp.factorial(j-i)
                    for i in range(min(j,degree)+1))
        assert direct.coeff(v,j) == value
    assert sp.series((sp.exp(-v)-1)**degree,v,0,degree+1).removeO() == (-v)**degree

def psi(x):
    if x >= mp.mpf(".5"):
        return 1+mp.log(x/2)/2
    d=(1+mp.sqrt(1-2*x))/x
    return 2-mp.log(d)-2/d

cv=mp.findroot(psi, (mp.mpf(".28"),mp.mpf(".45")))
assert 2*mp.exp(-2)<cv<mp.mpf(".5")
assert abs(psi(mp.mpf(".5")-mp.mpf("1e-40"))-psi(mp.mpf(".5")))<mp.mpf("2e-40")
assert max(0,psi(cv/2),psi(1)-1)==0
for k in (1-2/mp.pi,mp.mpf(".4"),mp.mpf(".45")):
    a=1-2*k
    K=mp.pi/(2*mp.sqrt(2))
    W=mp.mpf(10000)
    rho=W**(-1/(2*a))
    Z=rho**2
    # Stable expressions retain the small correction when Z is tiny.
    u=2*mp.asin(rho/mp.sqrt(2))
    I=(u-mp.pi/2*Z**(1-k))/(rho*mp.sqrt(2-Z))
    V0=mp.log((2-Z)/Z)/2
    assert abs((1-I)*mp.sqrt(W)-K)<mp.mpf("1e-9")
    for gamma in (K/2,K,2*K):
        cost=1-gamma/mp.sqrt(W)
        assert ((I-cost)/V0>1/W)==(gamma>K)
    E=1/W
    def G(z):
        h=1-Z*z
        d=Z*(1-z)/h
        return (2*mp.asin(mp.sqrt(d/2))-mp.pi/2*Z**(1-k))/(h*mp.sqrt(d*(2-d)))-E*mp.log((2-d)/d)/2
    assert abs(-2*mp.diff(G,0)/(E+K*rho**a)-1)<mp.mpf("1e-9")
for j in range(90):
    for i in range(24):
        x,d=Fraction(j,7),Fraction(i,9)
        count=max(0,floor(x+d)-ceil(x-d)+1)
        assert count==sum(abs(x-n)<=d for n in range(-4,18))
        assert count<=floor(2*d)+1
print("OK: phase derivatives, contour slope, moments, transitions, near cancellation, 2160 integer intervals")
