"""Checks for the Blaschke correction and admissible exponents of stage 88.
No computation of the integer threshold. Python 3, SymPy, python-flint.
"""
from fractions import Fraction as Fr
from flint import arb, ctx
import sympy as sp

if not __debug__:
    raise SystemExit("Run without -O")


def paired():
    t = sp.symbols("t",real=True)
    b = (1-t+t*t)/(1+t+t*t)
    assert sp.series(sp.log(b),t,0,6).removeO().expand()==-2*t+4*t**3/3-2*t**5/5
    x,y,a,c = sp.symbols("x y a c",real=True)
    pole, z = a+sp.I*c, x+sp.I*y
    num, den = pole-z, pole.conjugate()+z
    assert sp.expand(num*num.conjugate()-den*den.conjugate()+4*a*x)==0
    assert 5*Fr(69,100)-2-2*Fr(3,4)<0
    assert Fr(69,100)+3*(Fr(3,4)-1)<0
    print("Cubic term, right half-plane modulus and exponents: exact")


def angles(alpha):
    beta = (alpha+1-alpha/3)/2
    J = 3
    while 3*beta-2+(alpha-beta)*(J+2)>=0:
        J += 2
    n = J+1
    assert Fr(2,3)<alpha<beta<1-alpha/3
    assert 4*alpha-3<0 and 3*beta-3<0
    assert alpha+3*(beta-1)<0
    points = [arb.pi()*(2*i+1-n)/(2*n) for i in range(n)]
    # Normalize M3=-1, M1=3. Check all nonnegative weights
    # via cos(3x)=4cos(x)^3-3cos(x).
    weights = [2*(3*z.cos()-(3*z).cos())/n for z in points]
    assert all(w>0 for w in weights)
    assert all((weights[j]-weights[n-1-j]).contains(0) for j in range(n))
    for k in range(1,J+1,2):
        m = sum(w*(k*z).cos() for w,z in zip(weights,points))
        target = {1:3,3:-1}.get(k,0)
        assert (m-target).contains(0)
        assert m.rad() < arb("1e-50")
    print("alpha=%s beta=%s J=%d n=%d, angle sums and margins OK" % (alpha,beta,J,n))


if __name__=="__main__":
    ctx.prec = 256
    paired()
    for a in (Fr(69,100),Fr(7,10),Fr(18,25),Fr(37,50),Fr(749,1000)):
        angles(a)
