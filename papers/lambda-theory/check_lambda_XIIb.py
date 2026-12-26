"""Numerical cross-check of Lambda XII b (1)-(4), not a proof.
Python 3 + mpmath. The test uses an actual zero on the critical line.
"""
import mpmath as mp
from check_lambda_G6 import q as heights

mp.mp.dps = 42
R = mp.mpf
pi = mp.pi
B = mp.log(2)
t = R(1)/50
lam, phi = R('0.2'), R('0.8')
roots = [mp.findroot(mp.siegelz,mp.sqrt(k)/20) for k in heights[:6]]
rho = R(1)/2+1j*roots[0]
w0 = 2*roots[0]

def xi(s):
    if s==0 or s==1:
        return R(1)/2
    return s*(s-1)*mp.power(pi,-s/2)*mp.gamma(s/2)*mp.zeta(s)/2

norm = xi(R(1)/2)
def theta(v):
    x=abs(v)
    y=pi*mp.exp(4*x)
    return 4*mp.exp(x)/norm*mp.fsum(k*k*y*(2*k*k*y-3)*mp.exp(-k*k*y)
                                   for k in range(1,8))

def check(label,error,tol):
    print(label,mp.nstr(abs(error),6))
    if abs(error)>R(tol):
        raise ArithmeticError(label)

def rule(n):
    xs,ws=mp.gauss_quadrature(n,"legendre")
    return [((x+1)/2,w/2) for x,w in zip(xs,ws)]

# p(v) from the primitive on the positive half-axis and conjugation.
# For a real w0, p(-v) = conjugate(p(v)). V=1 for these quadratures.
def primitive():
    grid = rule(18)
    step=R(1)/12
    tail=0j
    for i in reversed(range(12)):
        a,b=i*step,(i+1)*step
        def piece(x):
            return (b-x)*mp.fsum(c*theta(x+(b-x)*s)*mp.exp(1j*w0*(x+(b-x)*s))
                                  for s,c in grid)
        for u,w in grid:
            v=a+u*step
            p=1j*mp.exp(-1j*w0*v)*(tail+piece(v))
            yield v,w*step,p
            yield -v,w*step,mp.conj(p)
        tail += piece(a)

grid=[]
for v,weight,p in primitive():
    dens=theta(v)+lam*(mp.exp(1j*phi)*p).real
    if dens<=0:
        raise ArithmeticError("positive density")
    grid.append((2*v,weight*dens*mp.exp(v)))
Z=mp.fsum(c for y,c in grid)
nu=[(y,c/Z) for y,c in grid]

def factor(s):
    if s==1:
        return B
    return mp.expm1(B*(s-1))/(s-1)*mp.exp(t*(s-1)**2)
def direct(s):
    return factor(s)*mp.fsum(c*mp.exp((s-1)*y) for y,c in nu)
def rational(s):
    if s==rho:
        return lam*mp.exp(1j*phi)*mp.diff(xi,rho)/(-4j)
    if s==mp.conj(rho):
        return mp.conj(rational(rho))
    return xi(s)*(1+lam/2*(mp.exp(1j*phi)/(-2j*(s-rho))
                         +mp.exp(-1j*phi)/(2j*(s-mp.conj(rho)))))
def analytic(s):
    return factor(s)*rational(s)/rational(1)
check("tilt",Z-rational(1)/norm,"1e-27")
check("multiplier including removable poles",
      max(abs(direct(s)-analytic(s)) for s in
          (1,rho,mp.conj(rho),R(1)/3+1j,R(2)+2j)),"1e-27")
check("other five pairs",
      max(abs(direct(R(1)/2+1j*g)) for g in roots[1:]),"1e-26")
if abs(direct(rho))<R('1e-13'):
    raise ArithmeticError("selected node lost")
print("retained multiplier",mp.nstr(abs(direct(rho)),8))

def W(v):
    return mp.fsum(c*(mp.erf((v-y)/(2*mp.sqrt(t)))-
                       mp.erf((v-y-B)/(2*mp.sqrt(t))))/2 for y,c in nu)
check("tiling",mp.fsum(W(B*(i+R('0.2'))) for i in range(-6,7))-1,"1e-23")
# Identity (4) for a finite set of primes. Left via erf, right via quadrature.
primes=(2,3,5,7,11,13,17,19,23,29,31)
coeff=[(mp.log(k),mp.log(k)/k) for k in primes]
x=R('1.5')
left=mp.fsum(c*W(u-x) for u,c in coeff)
def G(z):
    return mp.fsum(c*mp.exp(-(z-u)**2/(4*t)) for u,c in coeff)/mp.sqrt(4*pi*t)
right=mp.fsum(v*c*B*G(x+y+B*z) for z,v in rule(26) for y,c in nu)
check("smoothed finite prime sum",left-right,"1e-25")
print("Lambda XII b OK")
