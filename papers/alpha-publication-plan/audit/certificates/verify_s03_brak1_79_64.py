#!/usr/bin/env python3
"""S03/R: rigorous one-boundary-point obstruction to BRAK-1.
Only point T=699/640 on |T-159/128|=3/20. mpmath.iv provides
outward-rounded real interval arithmetic; all inequality thresholds exact.
"""
from fractions import Fraction as F
from math import factorial
from mpmath import iv
iv.dps=55

# I. Rational proof of one global complex derivative bound, not a sampled bound.
a = F(1)-119*F(11,50)/(6*365)
b = F(119,3*365**2)
assert a-170*b>F(93,100)
assert F(119,170)-a+2*b*330<0
amp=(1+F(331,4*365))*(1+F(101,100)*F(331,365))
assert amp<3
ELOW=F(2718,1000)
# s=Re(Y) in [0,20], [20,35], [35,50], [50,170], [170,330]
small=[
 3*F(23)**119/factorial(119),
 3*F(37)**119/factorial(119)*ELOW**(-18),
 3*F(51)**119/factorial(119)*ELOW**(-32),
 9*F(119)**119/factorial(119)/(F(93,100)*ELOW)**119,
 3*F(171)**119/factorial(119)*ELOW**(-158),
]
assert max(small)<2000
# s in [-10,0]. Here |w|<1/24, |F|<11/10, |C|<3.
negative=3*F(15)**119/factorial(119)*3**10*F(11,10)**119
assert negative<2000
# Therefore on every |Y-y|<=10, 0<=y<=320: |f(Y)|<2000,
# hence Cauchy: |f''''(y)| <= 24*2000/10^4.
SimErr=F(320,180)*F(1,100)**4*F(24*2000,10**4)
assert SimErr==F(1,11718750)

# II. Define exact first-theta-component Gamma integrand.
T=iv.mpf(699)/640
u=T**(iv.mpf(3)/2)
x=iv.pi*iv.exp(4*u)
theta=1/(4*u)
kappa=iv.mpf(1)/2+theta/6
Hamp=2/(2-3/x)
D=x+119*kappa
q=1/D
assert D.a>iv.mpf(365) and D.b<iv.mpf(366)
assert theta.b<iv.mpf(11)/50
assert Hamp.b<iv.mpf(101)/100
assert kappa.b<iv.mpf(537)/1000
assert (119*kappa*q).b < iv.mpf(19)/100
FACT=iv.mpf(factorial(119))

def Qval(Y):
    if Y==0:
        return iv.mpf(1)
    w=q*Y
    ell=iv.ln(1+w)
    aa=theta*ell
    J=3*((1+aa)**(iv.mpf(2)/3)-1)/(2*aa)
    FF=ell/w*J
    C=(1+aa)**(-iv.mpf(1)/3)*(1+w)**(iv.mpf(1)/4)*(1+Hamp*w)
    return C*FF**119*iv.exp(119*kappa*w)

def gamma_integrand(i):
    if i==0: return iv.mpf(0)
    Y=iv.mpf(i)/100
    return Y**119*iv.exp(-Y)/FACT*Qval(Y)

# III. Directed Simpson with 32000 rational subintervals.
SS=gamma_integrand(32000)
for i in range(1,32000):
    SS+=(4 if i%2 else 2)*gamma_integrand(i)
Bcentral=SS/300

# IV. Infinite Gamma tail with full H_amp>1 and F^119.
# q >= 1/366 => r(320*q) <= 1-eta/2+eta^2/3 (eta <=1).
eta=F(320,366)
beta=(1-eta/2+eta*eta/3)**119
v=F(41,100);ha=F(51,50);den=365
GammaTail=beta*ELOW**(-128)*v**(-120)*(
  1+2*ha*120/(den*v)+ha**2*120*121/(den**2*v**2)
)
assert GammaTail<F(1,10**15)
# N>=2 theta contributions were previously bounded <1e-200 on
# the larger disk. This much smaller input is enough here.
Err=iv.mpf(SimErr.numerator)/SimErr.denominator + \
    iv.mpf(GammaTail.numerator)/GammaTail.denominator + iv.mpf(1)/10**200
Bfull=Bcentral+iv.mpf([-1,1])*Err

# V. Signed Gamma polynomial B_50 and B_60, using exact formal recurrence.
N=60
z=iv.mpf(0)
def log0(a):
    K=len(a)-1
    p=[iv.mpf(0) for _ in range(K+1)]
    for n in range(1,K+1):
        p[n]=(n*a[n]-sum(k*p[k]*a[n-k] for k in range(1,n)))/(n*a[0])
    return p

def exp0(a):
    K=len(a)-1
    p=[iv.mpf(0) for _ in range(K+1)]; p[0]=iv.mpf(1)
    for n in range(1,K+1):
        p[n]=sum(k*a[k]*p[n-k] for k in range(1,n+1))/n
    return p

ell=[z]+[iv.mpf((-1)**(n+1))/n for n in range(1,N+2)]
AA=[iv.mpf(1)]+[theta*ell[n] for n in range(1,N+2)]
logAA=log0(AA)
V=exp0([iv.mpf(2)/3*t for t in logAA])
FF=[iv.mpf(1)]+[3*V[n+1]/(2*theta) for n in range(1,N+1)]
logFF=log0(FF)
logQ=[z for _ in range(N+1)]
for n in range(1,N+1):
    logQ[n]=-logAA[n]/3+ell[n]/4+(-1)**(n+1)*Hamp**n/n+119*logFF[n]
    if n==1: logQ[n]+=119*kappa
cn=exp0(logQ)
prod=iv.mpf(1)
Bn=iv.mpf(1)
B50=None
for n in range(1,N+1):
    prod*=q*(119+n)
    Bn+=cn[n]*prod
    if n==50:B50=Bn
B60=Bn
assert B50 is not None

# VI. Decisive directed-rational comparisons: no point-wise floating guesses.
assert Bfull.a >iv.mpf('18.38825944')
assert Bfull.b <iv.mpf('18.38825962')
assert B50.a >iv.mpf('18.38829110')
assert B50.b <iv.mpf('18.38829112')
assert B60.a >iv.mpf('18.38826096')
assert B60.b <iv.mpf('18.38826099')
assert (Bfull-B50).b < -iv.mpf(3)/10**5
assert (B60-B50).b < -iv.mpf(3)/10**5
assert (Bfull-B60).a > -iv.mpf(2)/10**6
assert (Bfull-B60).b <  iv.mpf(2)/10**6
print('PASS rational analytic bound M=2000')
print('PASS Simpson bound',SimErr)
print('PASS exact Gamma tail < 1e-15; full theta input <1e-200')
print('Bfull(T0)',Bfull)
print('B50(T0)',B50)
print('B60(T0)',B60)
print('Bfull-B50',Bfull-B50)
print('B60-B50',B60-B50)
print('Bfull-B60',Bfull-B60)
print('STRICT BRAK-1 COUNTEREXAMPLE AT T=699/640: YES')
