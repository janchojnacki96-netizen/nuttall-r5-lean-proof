"""Finite algebraic and interval checks for the matched second family."""
from flint import arb, acb, ctx
import sympy as sp

if not __debug__:
    raise SystemExit("Run Python without -O")


def zero(expr):
    assert sp.simplify(sp.expand(expr)) == 0, expr


def algebra():
    e, p, g, y, b, x, N = sp.symbols("e p g y b x N", positive=True)
    # Retain ALL p dependence at order 2, using d/m = 1 + p/a.
    r = 1+e*p
    X = e*x
    tilted = r*(X/2-(sp.exp(X/2)-1)) - (1+e*g)*sp.sinh(X/2)/r
    gamma = tilted.series(e,0,3).removeO()
    zero(gamma+X/2+X*X/8+(g-p)*e*X/2)
    cauchy = 1-r+r*sp.log(r)-r*(X/2+X**2/24)
    total = gamma+cauchy.series(e,0,3).removeO()
    zero(total+X+X*X/6+g*e*X/2-p*p*e*e/2)
    h = sp.Symbol("h",positive=True)
    B = h/(1-h)-2*sp.log(1-h)
    zero((B.subs(h,sp.Rational(1,2))-1)/2-sp.log(2))
    print("Gamma rotation, Cauchy prefactor, factorial, norm endpoint OK")

    # Exact contact Y and comparison of both families.
    Y = sp.sqrt(y*y+p*p)-p
    C = (y*y+Y*Y)/(2*Y)
    zero(Y-C+p)
    n = N+p*sp.log(2)-p*p/2
    lower = n+g*Y/2+(Y-C)**2/2-p*(Y+p-1)
    G = N+p*(1+sp.log(2))-p*p+Y*(g/2-p)
    zero(lower-G)
    # F(y,p) and window shift: this includes the derivative of -p*log xi_0
    F = sp.sqrt(y*y+p*p)-1-p*sp.asinh(p/y)
    zero(y*sp.diff(F,y)-p-Y)
    y1 = y*(1+e*(g/2-p))
    upper = (N+p+p*sp.log(2)-p*p+
             sp.diff(F.subs(y,y1)-p*sp.log(y1/y),e).subs(e,0))
    zero(upper-G)
    print("Exact contact and matched lower/upper families OK")


def intervals():
    ctx.prec = 896
    g = arb("0.5")+arb(2).log()
    N = arb("0.5")-3*arb(2).log()/2
    y0 = arb.pi()/arb(8).sqrt()
    d = y0-1
    H = N+g*y0/2
    J = d*(arb(2).log()-g/2-d)-H*(2/y0).log()
    def Y(v):
        return (y0*y0+v*v).sqrt()-v
    def F(v):
        return (y0*y0+v*v).sqrt()-1-v*(v/y0).asinh()
    def G(v):
        return N+v*(1+arb(2).log())-v*v+Y(v)*(g/2-v)
    def root(X,correction):
        # Both maps preserve [0,.1] on this finite test set.
        v=arb("0.05","0.05")
        for _ in range(200):
            v=(F(v)+correction(v))/X
            assert v>0 and v<arb("0.1")
        assert (F(v)+correction(v)-X*v).contains(0)
        return v
    print("J =",J.str(22))
    lam = y0.log()
    beta = (4/arb.pi()).log()
    coeff = 4*(d*(lam*lam+2*lam-beta*(lam+1))-d*d/(2*y0))+8*(H*arb(2).log()+J)
    print("C_next =",coeff.str(22))
    last=arb(1)
    for j in (5,10,20,40,80):
        a = arb(10)**j
        X = (2*a/y0).log()
        z = root(X,lambda v:arb(0))
        v = root(X,lambda v:G(v)/a)
        Jj = a.log()*(a*a.log()*(v-z)-H)
        err = abs(Jj-J)
        assert err < last
        last=err
        # Exact change to m=M*(1-v/A), a_m with pi*a_m*exp(2*a_m)=m.
        # am = a+(log(1-v/a)-log(am/a))/2. Bracket by monotonicity.
        assert -2+(1-1/a).log() < (1-v/a).log() < 0
        am = a-arb("0.5","0.5")
        for _ in range(45):
            am = a+((1-v/a).log()-(am/a).log())/2
        p = v*am/(a-v)
        residual = am*(F(p)-(2*am/y0).log()*p)+N+p*arb(2).log()+g*Y(p)/2
        assert abs(residual)<1/a
        print("A=1e"+str(j),"J(A)",Jj.str(13),"A*lower residual",(a*residual).str(10))
    print("Model checks only. The determinant estimates are analytic.")


if __name__=="__main__":
    algebra()
    intervals()
