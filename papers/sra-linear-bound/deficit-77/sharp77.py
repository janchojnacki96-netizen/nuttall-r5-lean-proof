"""Finite audit for stage 77. No individual determinant threshold is inferred.

The asymptotic big-O estimates, including the comparison of the actual
minimum with the model, require the analytic arguments in the paper.
"""
from fractions import Fraction
from math import comb
from flint import arb, acb, ctx
import sympy as sp

if not __debug__:
    raise SystemExit("Run Python without -O")


def moments():
    # Project the uniform hemisphere X>=0 to X+iY. Condition on X and
    # expand Y=sqrt(1-X^2) cos(theta). Integrate each term on 0<=X<=1.
    for power in range(65):
        value = Fraction()
        for k in range(power//2+1):
            avg = Fraction(comb(2*k,k),4**k)
            integral = sum(Fraction((-1)**j*comb(k,j),power-2*k+2*j+1)
                           for j in range(k+1))
            value += (-1)**k*comb(power,2*k)*avg*integral
        if power in (0,1):
            assert value==Fraction(1,power+1)
        if power>0 and power%2==0:
            assert value==0
    print("Hemisphere: mass 1, first moment 1/2, even moments 2..64 vanish")


def frozen():
    ctx.prec = 384
    tests = 0
    for d in (arb(0), arb("0.6"), arb(1)):
        B = (1-d*d)/4
        for n in (1, 2, 5, 16, 63):
            roots = [acb(d,2*B.sqrt()*(arb.pi()*k/(n+1)).cos())
                     for k in range(1,n+1)]
            for re, im in (("0.001", "0.8"),("0.01", "-1"),("1","0"),("11","3")):
                z=acb(arb(re),arb(im))
                # Compare the continuant determinant to the block
                # eigenvalue product, and compare the log derivatives.
                r0,r1=acb(1),z+d
                t0,t1=acb(0),acb(1)
                for _ in range(2,n+1):
                    r0,r1,t0,t1=r1,(z+d)*r1+B*r0,t1,r1+(z+d)*t1+B*t0
                prod=acb(1)
                for lam in roots:
                    prod *= z+lam
                difference = r1/prod-1
                trace = t1/r1 - sum(1/(z+lam) for lam in roots)
                for delta in (difference,trace):
                    assert delta.contains(0) and abs(delta)<arb("1e-50")
                tests += 1
    print("Frozen blocks: determinant and trace of resolvent agree in",tests,"cases")


def zero(expr):
    assert sp.cancel(sp.expand(expr))==0, expr


def coefficients():
    # e=1/R, t=L-beta. Work to order e^2 with L fixed formally.
    e,t=sp.symbols("e t")
    z,z1,z2,H,H1,J=sp.symbols("z z1 z2 H H1 J")
    r=1-t*e+t*e**2   # r here denotes 2A/R, not the physical order
    Xdiff=-t*e+(t-t*t/2)*e**2
    zero((r+e*t+e*Xdiff-1).expand().coeff(e,2))
    zero((Xdiff-(r-1)+(r-1)**2/2).expand().coeff(e,2))
    factor=1+t*e+(t*t-t)*e**2
    for j in range(3):
        zero((factor*r-1).expand().coeff(e,j))
    # v=z_A+H_A/A+J_A/A^2+... for the comparison root.
    # The J term affects only the bounded part at physical order R^-2.
    v=z+z1*Xdiff+z2*Xdiff**2/2+2*e*factor*(H+H1*Xdiff)+4*e**2*J
    full=(v*factor).expand()
    zero(full.coeff(e,0)-z)
    zero(full.coeff(e,1)-t*(z-z1)-2*H)
    P=(t*t-t)*z+(t-3*t*t/2)*z1+t*t*z2/2+4*t*H-2*t*H1
    zero(full.coeff(e,2)-P-4*J)

    # Taylor equation for the pure comparison root, B=X+asinh(z/y0).
    B,S,G1=sp.symbols("B S G1",nonzero=True)
    model_J=(G1*H-H*H/(2*S))/B
    zero(-B*model_J-H*H/(2*S)+G1*H)

    u,la,beta,d,star=sp.symbols("u la beta d star")
    # u=1/L, z'=-d/L^2+O(L^-3), z''=O(L^-3).
    divergent=(4/u*P.subs({z:d*u+d*la*u*u,z1:-d*u*u,
        z2:0,H:star*u,H1:0,t:1/u-beta})).expand()
    zero(divergent.coeff(u,-2)-4*d)
    zero(divergent.coeff(u,-1)-4*d*(la+sp.Rational(1,2)-2*beta)-16*star)
    print("Change of scale through R^-2, both growing coefficients OK")


def comparison():
    ctx.prec = 6400
    y=arb.pi()/arb(8).sqrt()
    g=arb("0.5")+arb(2).log()
    N=(1-3*arb(2).log())/2
    Hstar=N+y*g/2
    d=y-1
    la=y.log()
    beta=(4/arb.pi()).log()
    C=4*d*(la+arb("0.5")-2*beta)+16*Hstar
    print("Coefficient at L^2/R^2",(4*d).str(28))
    print("Coefficient at L/R^2",C.str(28))

    def F(v):
        return (y*y+v*v).sqrt()-1-v*(v/y).asinh()
    def G(v):
        return N+v*(1+arb(2).log())-v*v+((y*y+v*v).sqrt()-v)*(g/2-v)
    def fixed(X,e):
        hi=arb("0.1")
        assert F(arb(0))+e*Hstar>0 and F(hi)+e*G(hi)-X*hi<0
        v=arb("0.05","0.05")
        for _ in range(500):
            v=(F(v)+e*G(v))/X
        assert v>0 and (F(v)+e*G(v)-X*v).contains(0)
        return v

    # These are comparison parameters with a real (unrounded) order
    # r=1+pi*A*exp(2A)/2. The ball contains 1/(r-1) since A>=10^4.
    for j in (4,8,16,32,64,128,256,512):
        A=arb(10)**j
        inv=arb(0,"1e-2000")
        R=2*A+(arb.pi()*A/2).log()+(1+inv).log()
        L=R.log()
        t=L-beta
        X=L-la
        v=fixed((2*A/y).log(),1/A)
        z=fixed(X,arb(0))
        S=(y*y+z*z).sqrt()
        B=X+(z/y).asinh()
        z1=-z/B
        z2=-(2*z1+z1*z1/S)/B
        H=G(z)/B
        G1=1+arb(2).log()-2*z+(z/S-1)*(g/2-z)-(S-z)
        H1=(G1*z1-H*(1+z1/S))/B
        J=(G1*H-H*H/(2*S))/B
        scaled=4*L*R**2*(R*v/(2*A*(1+inv))-z-(t*(z-z1)+2*H)/R)
        predicted=4*L*((t*t-t)*z+(t-3*t*t/2)*z1+t*t*z2/2+4*t*H-2*t*H1+4*J)
        assert abs(R*(scaled-predicted))<100*L**3
        extracted=(scaled-4*d*L**2)/L
        assert abs(extracted-C)<20/L
        print("A=1e"+str(j), "pure-model L coefficient after subtraction",extracted.str(13))
    print("8 finite comparison tests passed. No claim on the pure R^-2 coefficient of the true minimum.")


if __name__=="__main__":
    moments()
    frozen()
    coefficients()
    comparison()
