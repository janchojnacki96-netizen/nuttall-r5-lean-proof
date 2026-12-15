"""Independent local checks for supplement 66. Run with python3 check66.py.
The finite tests do not establish an asymptotic threshold or the main theorem.
"""
from fractions import Fraction as F
import sympy as S
from flint import arb, acb, ctx

if not __debug__:
    raise SystemExit("Run without -O")


def identities():
    h, u, x, c, r, k, t = S.symbols("h u x c r k t", positive=True)
    b = h/(1-h)-2*S.log(1-h)
    assert S.integrate(b, (h,0,S.Rational(1,2))) == S.Rational(1,2)
    assert S.simplify(S.diff(h*(1-h)*b,h,2) - 6 + 2*b) == 0
    # Row bound: exact generating function and numerator in the Schur test.
    assert S.simplify(S.diff(u/(1-u),u)*u-u/(1-u)**2) == 0
    assert S.simplify(S.diff(u/(1-u)**2,u)*u-u*(1+u)/(1-u)**3) == 0
    # Pointwise elementary bound: (u+1)*u <= 2u for 0<u<1.
    # Tangent to 2 asinh(v/sqrt(h)).
    fun = 2*S.asinh(x/S.sqrt(h))
    line = fun.subs(x,c)+(r/4-c)*S.diff(fun,x).subs(x,c)
    assert S.simplify(line-(2*S.asinh(c/S.sqrt(h))-2*c/S.sqrt(h+c*c)
                            +r/(2*S.sqrt(h+c*c)))) == 0
    # First variation of v/A and of 1-rho*(1+c*x/A)/(v/A).
    U = x+t*((S.exp(-x)-1)/2+k*x)
    V = (1-k*t*U)*S.exp(U)
    assert S.simplify(S.diff(V,t).subs(t,0)-(1-S.exp(x))/2) == 0
    f = 1-r*(1+c*x*t)/V
    deriv = S.diff(f,t).subs(t,0)
    assert S.simplify(deriv-r*S.exp(-x)*((S.exp(-x)-1)/2-c*x)) == 0
    assert S.simplify(S.limit(deriv.subs(r,1)/(1-S.exp(-x)),x,0)+c+S.Rational(1,2)) == 0
    # Uniform quadratic lower bound in the limiting parabola, III §11.
    P, y, a, q = S.symbols("P y a q", positive=True)
    lower = 2*y*y-4*a*y*q+P*P - 4*a*a*y*y*(1-q*q)/(P*P)
    squares = (P-2*a*y*q/P)**2+(2-4*a*a/P**2)*y*y
    assert S.simplify(lower-squares)==0
    # Worst block for the 100 auxiliary blocks, III §6.
    ratios = [(4*(1-F(j,200))/F(21,10)**2+F(5,1000))/(1-F(j+1,200)) for j in range(100)]
    assert max(ratios)<F(95,100)
    print("Identities and all 100 limiting block bounds PASS, maximum =",max(ratios))


def constants():
    ctx.prec=160
    d=arb.pi()/arb(8).sqrt()-1
    eps,gam,lam,mu=(arb(j)/10000 for j in (1,1105,1101,1))
    s=arb(1)/100
    assert gam < d and gam-eps > lam
    assert 4*lam > arb(44)/100 and 3*lam < 1-eps
    assert arb(104)/1000+s*s/100 < gam
    assert (1+gam+mu) < (1+d)*(1-s*s/24)
    assert (1+gam+arb(1)/2+mu)*s < arb.pi()/2
    assert 3*s**2+18*s+s*s < arb(1)/4
    assert (arb(222)/1000-eps)*arb.pi()/2 + arb(1)/2-arb.pi()/4 > arb(57)/1000
    print("Uniform scalar inequalities PASS, 4*d =", (4*d).str(20))
    print("Small-angle margins gamma-epsilon-lambda =", (gam-eps-lam).str(8),
          "and 1-epsilon-3*lambda =", (1-eps-3*lam).str(8))


def point(bits, gamma_num, mode):
    # At t=0 take m = ceil(pi*A0*exp(2*A0)). Then A0 <= A <= A0+A0^(-4).
    # All comparisons below cover the entire enclosure. We never construct m.
    ctx.prec = 5*bits+160
    A0=arb(2)**bits
    A=A0.union(A0+A0**(-4))
    P=arb.pi()/2
    eps=arb(1)/10000
    lam=arb(1101)/10000
    c=arb(gamma_num)/10000
    theta=(arb(1)/100 if mode=="switch" else A.log()**2)/A
    # K <= 1/2, so the point is in the true disk regardless of quadrature.
    R=theta*(1-(arb(1)/2-eps)/A)
    x=acb(0,R)
    U=x+(((-x).exp()-1)/2+x/2)/A
    v=A*(1-U/(2*A))*U.exp()
    rho=theta.cos()
    D=A*rho*(1+c*x/A)
    Q=(2*A-U)**2-4*A*D
    im=((abs(Q)-Q.real)/2).sqrt()
    re=((abs(Q)+Q.real)/2).sqrt()
    assert re < A
    # |Re exp(sqrt(Q)-2A)| <= exp(-A) <= 1/A.
    bound=arb(0,1)/A
    G=A*(theta.sin().log()-abs(1-D/v).log())-(-U).exp().real+bound
    net=G+lam*theta.sin().log()/A.log()
    strip=P-im
    print(f"{mode} bits={bits} c={gamma_num}/10000",
          "strip =",strip.str(9),"A*gap =",G.str(9),"net =",net.str(9))
    return strip,G,net

if __name__=="__main__":
    identities()
    constants()
    for bits, sign in ((20,-1),(5000,1)):
        strip,G,net=point(bits,1105,"switch")
        assert strip>0 and G>0 and sign*net>0
    for g,sign in ((1105,1),(1110,-1)):
        strip,G,net=point(1024,g,"obstruction")
        assert sign*strip>0
        assert abs(G-arb(g-1)/10000)<arb("1e-8")
    print("Finite point checks PASS (negative controls included).")

