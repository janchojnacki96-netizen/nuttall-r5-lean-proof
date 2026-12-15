"""Algebra and interval checks for the second family of the asymptotic model.

Requires SymPy 1.14.0 and python-flint 0.9.0. All large-parameter tests use
the real comparison model, not signs of Hankel determinants. Run without -O.
"""
import sympy as sp
from flint import arb, ctx

if not __debug__:
    raise SystemExit("Run Python without -O")


def zero(expr):
    assert sp.simplify(sp.expand(expr)) == 0, expr


def symbolic():
    # The new term in log P comes from summing beyond m/2.
    e, v, p, x, y = sp.symbols("e v p x y", positive=True)
    N, g, l2, X = sp.symbols("N g l2 X", real=True)
    h = sp.Symbol("h", positive=True)
    beta = h/(1-h)-2*sp.log(1-h)
    zero((beta.subs(h,sp.Rational(1,2))-1)/2-sp.log(2))

    # e=1/a. Keep p fixed. At the rotated gamma center, the mixed
    # coefficient p*x disappears after including the Cauchy factor.
    tau = 1+p*e
    z = x*e
    stirling = 1-tau+tau*sp.log(tau)
    gamma = tau*(z/2-sp.exp(z/2)+1)-(1+g*e)*sp.sinh(z/2)/tau
    cauchy = -tau*(z/2+z**2/24)
    compensated = stirling+gamma+cauchy + z+z**2/6+g*e*z/2
    zero(compensated.subs(e,0))
    zero(compensated.diff(e).subs(e,0))
    zero(compensated.diff(e,2).subs(e,0)-p*p)

    def root(t):
        return sp.sqrt(y*y+t*t)-t
    def F(t,Y):
        return sp.sqrt(Y*Y+t*t)-1-t*sp.asinh(t/Y)

    contact = root(p)
    zero((contact*contact+y*y)/(2*contact)-contact-p)
    local = N+p*l2-p*p/2+g*contact/2 + p*p/2
    zero(local-N-p*l2-g*root(p)/2)
    print("Gamma / Cauchy mixed term, Stirling and contact cancellation OK")

    # e=1/A. m=M-h, h=nu*v, a-A=O(e), hence a/A=1+O(e^2).
    # In the conversion the model residual F(v,y)-X*v equals O(e).
    # X here is independent for differentiation; insert the leading root
    # relation X*v=F(v,y) only after differentiating at e=0.
    scaled = v/(1-e*v)
    convert = (F(scaled,y)-X*scaled).diff(e).subs(e,0)
    convert = convert.subs(X,F(v,y)/v)
    target = N+v*(1+l2)-v**2+root(v)*(g/2-v)
    zero(local.subs(p,v)+convert-target)
    print("Local lower correction and conversion to G(v) OK")

    # Upper matching. Factor w_m/w=1-v/A+O(1/A^2) at the anchor.
    # lam=xi_0/(sigma*nu); y*lam=b*xi_0/nu enters window and shift.
    lam = 1+e*(g/2-v)
    zero(((1-e*v)**2*(1+g*e)-lam**2).diff(e).subs(e,0))
    norm = -(1-e*v)+e*(N+v*l2)+v*sp.log(1-e*v)
    window = F(v,y*lam)+1-y*lam
    logterm = -v*sp.log(lam)
    upper = norm+window+logterm+y*lam
    zero(upper.subs(e,0)-F(v,y))
    zero(upper.diff(e).subs(e,0)-target)
    print("Upper norm, trace, shifted window and log term give the same G(v)")

    # u=1/L, L=log log r, la=log y, b0=log(4/pi).
    u, la, b0 = sp.symbols("u la b0")
    d = y-1
    H = N+g*y/2
    c = 1+l2-y-g/2
    zero(target.subs(v,0)-H)
    zero(target.diff(v).subs(v,0)-c)
    Z = d*u+d*la*u**2+(d*la**2-d*d/(2*y))*u**3
    # F(Z,y)=d-Z^2/(2y)+O(Z^4)
    for k in range(3):
        zero(sp.expand((1/u-la)*Z-d+Z**2/(2*y)).coeff(u,k))
    # B=X+asinh(Z/y). Need 1/B through u^2 only.
    Bi = u+la*u**2
    zero(sp.expand((1/u-la+Z/y)*Bi-1).coeff(u,0))
    zero(sp.expand((1/u-la+Z/y)*Bi-1).coeff(u,1))
    # z'=-Z/B.
    result = sp.expand(4/u*((1/u-b0)*(Z+Z*Bi)+2*(H+c*Z)*Bi))
    zero(result.coeff(u,-1)-4*d)
    zero(result.coeff(u,0)-4*d*(1+la-b0)-8*H)
    C76 = 4*(d*(la*la+2*la-b0*(1+la))-d*d/(2*y)+2*(H*la+c*d))
    zero(result.coeff(u,1)-C76)
    print("Expansion of the second family through C76/L OK")


def intervals():
    ctx.prec = 2304
    pi = arb.pi()
    y = pi/arb(8).sqrt()
    l2 = arb(2).log()
    N = (1-3*l2)/2
    g = arb("0.5")+l2
    H = N+g*y/2
    d = y-1
    la = y.log()
    b0 = (4/pi).log()
    c = 1+l2-y-g/2
    C75 = 4*d*(1+la-b0)+8*H
    C76 = 4*(d*(la*la+2*la-b0*(1+la))-d*d/(2*y)+2*(H*la+c*d))
    print("G'(0)",c.str(30))
    print("C75",C75.str(30))
    print("C76",C76.str(30))
    assert 0<C76<arb("0.05")

    def Y(v):
        return (y*y+v*v).sqrt()-v
    def F(v,b):
        return (b*b+v*v).sqrt()-1-v*(v/b).asinh()
    def G(v):
        return N+v*(1+l2)-v*v+Y(v)*(g/2-v)
    def fixed(X,e):
        # z or the corrected model root.  First bracket a root, then
        # repeatedly enclose it by the image of the previous ball.
        hi=arb("0.1")
        assert F(arb(0),y)+e*H>0 and F(hi,y)+e*G(hi)-X*hi<0
        v=arb("0.05","0.05")
        for _ in range(420):
            v=(F(v,y)+e*G(v))/X
        assert v>0 and (F(v,y)+e*G(v)-X*v).contains(0)
        return v

    for j in (4,8,16,32,64,128,256,512):
        A=arb(10)**j
        rho=(-A.log()/100).exp()
        v=fixed((2*A/y).log(),1/A)
        # a exp(2a)=A(1-v/A) exp(2A). Work with the correction a-A.
        diff=arb(0,1)
        for _ in range(100):
            diff=((1-v/A).log()-(1+diff/A).log())/2
        a=A+diff
        assert (2*diff+(1+diff/A).log()-(1-v/A).log()).contains(0)
        p=v*a/(A-v)
        lower=a*(F(p,y)-p*(2*a/y).log()) + N+p*l2+g*Y(p)/2
        lam=1+(g/2-v)/A
        wm=(1-v/A)*(A/a)**2
        upper=(A*(-(A-v)/a+v*wm.log()+F(v,y*lam)+1
                  -v*(2*A/y).log()-v*lam.log())
               +(N+p*l2)*A*(A-v)/(a*a))
        assert abs(lower)<rho and abs(upper)<rho
        # r=1+pi*A*exp(2A)/2. Since A>=10^4, omitting 1/(r-1)
        # without an interval would be unjustified at high precision.
        inv=arb(0,"1e-1000")  # encloses 1/(r-1)
        R=2*A+(pi*A/2).log()+(1+inv).log()
        L=R.log()
        X=L-la
        z=fixed(X,arb(0))
        B=X+(z/y).asinh()
        observed=4*R*L*(R*v/(2*A*(1+inv))-z)
        predicted=4*L*((L-b0)*(z+z/B)+2*G(z)/B)
        assert abs(observed-predicted)<rho
        extracted=L*(observed-4*d*L-C75)
        assert abs(extracted-C76)<2/L
        print("A=1e"+str(j), "rho",rho.str(6), "extracted C76",extracted.str(13))
    print("8 model checks of both residuals and the full change of scale passed.")
    print("No determinant signs or thresholds for finite r were tested.")


if __name__=="__main__":
    symbolic()
    intervals()
