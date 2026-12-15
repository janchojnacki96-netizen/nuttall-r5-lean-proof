"""Finite algebra and Arb checks for the lower estimate. Run without -O."""
from math import factorial
from flint import arb, acb, ctx
import sympy as sp

if not __debug__:
    raise SystemExit("Run Python without -O")


def zero(expr):
    assert sp.cancel(sp.expand(expr)) == 0, expr


def gram_cauchy():
    # A test family of monic polynomials from rational tridiagonal matrices.
    # chi_j(Z) = Z**j Q_j(1/Z), including empty determinants.
    X, Z, V, W = sp.symbols("X Z V W")
    q = [sp.S.One]
    chi = [sp.S.One]
    for j in range(1, 8):
        D = sp.Rational(j+1, 2*j+1)
        B = sp.Rational(j+2, 4*j+1)
        q.append(sp.expand((X-D)*q[-1]+(B*q[-2] if j>1 else 0)))
        chi.append(sp.cancel(Z**j*q[-1].subs(X, 1/Z)))
    checked = 0
    for i in range(len(q)):
        for j in range(i, len(q)):
            d = i+j
            poly = sp.Poly(q[i]*q[j], X)
            direct = sum(poly.nth(k)*factorial(k)*(-W)**(d-k)
                         for k in range(d+1))
            gamma = sp.Poly(sp.cancel(V**d*(chi[i]*chi[j]).subs(Z, -W/V)), V)
            integral = sum(gamma.nth(k)*factorial(k) for k in range(d+1))
            zero(integral-direct)
            # Independent residue against f(z)=(1+z)^(d+2).
            w = sp.Rational(7, 3)
            z = sp.Symbol("z")
            f = sp.Poly((1+z)**(d+2), z)
            derivative = sum(poly.nth(k)*factorial(k)*f.nth(k)*(-1/w)**k
                             for k in range(d+1))
            product = sp.Poly(f.as_expr()*integral.subs(W, w*z), z)
            zero(derivative - product.nth(d)/(-w)**d)
            checked += 1
    print("Exact Cauchy residues and gamma integrals:", checked, "pairs")


def analytic():
    # Natural x = log(1-W/a). General alpha in the two saddle equations.
    a, e, y, h, x, u = sp.symbols("alpha e y h x u", positive=True)
    s = sp.exp(x)
    q = x+e*(a*x-x/s)
    v = s-e*x+e**2*(x/s-a*x+a*x**2/2)
    zero((v-(1-a*e*q)*sp.exp(q)).diff(e).subs(e,0))
    zero((v-s+e*q-a*e**2*q*q/2).diff(e,2).subs(e,0))
    data = sp.log(v.diff(x))-x-2*sp.log(v)
    zero(data.diff(e,2).subs(e,0)/2-(x*x-3*x+sp.Rational(1,2))/s**2
         -a*(-x*x+3*x-1)/s)
    # The second-order correction is Y + alpha*Z at x=0.
    l = sp.log(1-h)
    b = h/(1-h)-2*l
    Y = -1/(2*(1-h)**2)-2/(1-h)+3+4*l+l**2-l/(1-h)
    Z = l/h-4*l+2*sp.polylog(2, h)
    primitive = (2*h-1)*sp.polylog(2,h)+2*((1-h)*l+h)
    zero(primitive.diff(h).subs(sp.polylog(1,h),-l)-Z)
    half = sp.Rational(1,2)
    L = sp.log(2)
    N = -L+a*(1-L)
    g = half+L
    zero(sp.integrate(Y,(h,0,half))+a*(primitive.subs(h,half)
         -primitive.subs(h,0))-N)
    zero(4*sp.integrate(2*h-(1-2*h)*l, (h,0,half))-g)
    zero(sp.integrate((1-2*h)**2-2*h*(1-h), (h,0,half)))
    zero(sp.integrate(b-1, (h,0,half)))
    print("General alpha saddle, norm N_alpha and both trace integrals OK")

    # Gamma deformation v=m*u*exp(x/2). Only the trace is needed through
    # order e^2 at d=m. The leading second trace coefficient vanishes.
    H, C, n, G = sp.symbols("H C n G")
    X = e*y*H
    rotated = X/2-u*(sp.exp(X/2)-1) - (1+G*e)*sp.sinh(X/2)/u
    zero(rotated.diff(e,u).subs({e:0,u:1}))
    gamma = rotated.subs(u,1).series(e,0,3).removeO()
    zero(gamma + X/2+X*X/8+G*e*X/2)
    ratio = (sp.exp(X)-1).series(e,0,4).removeO().expand()/X
    cauchy = -sp.log(sp.cancel(ratio)).series(e,0,3).removeO()
    zero(cauchy+X/2+X*X/24)
    zero(gamma+cauchy+X+X*X/6+G*e*X/2)
    print("Rotated gamma, linear fluctuation and Cauchy cancellation OK")

    # Endpoint series. n is the chosen second-order endpoint parameter.
    exponent = -C*e+n*e**2+X+X*X/6+G*e*X/2
    numerator = y*sp.exp(exponent)*(H+e*y/2)/(1+e*y*H/2)
    z = ((1-sp.exp(X)).series(e,0,4).removeO()/e
         +numerator.series(e,0,3).removeO())
    v2 = (y**3*H**3/4+(G-C)*y*y*H*H/2
          +(C*C*y/2+n*y+y**3/4)*H-C*y*y/2)
    zero(z-e*(y*y/2-C*y*H)-e*e*v2)
    zero(v2.subs({H:1,C:y})-y*(G*y/2+n))
    zero((H+e*y/2)*(1/H+e*y/2)-(1+e*y*H/2)*(1+e*y/(2*H)))
    print("Blaschke modulus, endpoint expansion and contact value OK")


def endpoints():
    # These are finite samples on the physical t=0 slice, not a proof of
    # the inequalities for all arguments or all orders.
    ctx.prec = 768
    P = arb.pi()/2
    y0 = P/arb(2).sqrt()
    N = (1-3*arb(2).log())/2
    g = arb("0.5")+arb(2).log()
    star = N+y0*g/2
    delta = arb(1)/16
    eps = arb(1)/64
    checked = 0
    for j in (8,16,32,48):
        a = arb(10)**j
        X = (2*a/y0).log()
        z = arb("0.05","0.05")
        assert X > 10 and (y0-1)/X < arb("0.1")
        for _ in range(130):
            z = ((y0*y0+z*z).sqrt()-1-z*(z/y0).asinh())/X
        assert z>0 and (X*z-(y0*y0+z*z).sqrt()+1+z*(z/y0).asinh()).contains(0)
        p = z+(star-delta)/(a*a.log())
        ystar = (y0*y0+p*p).sqrt()-p
        for index,y in enumerate((ystar, y0, 2*y0, arb("0.1"), 1/(a*a))):
            theta = y/a
            C = 1+p*(2/theta).log()
            for k in range(32):
                H = (acb(0,1)*arb.pi()*k/16).exp()
                x = theta*H
                arg = x+x*x/6+g*x/(2*a)-C/a+(N-eps)/(a*a)
                end = y*arg.exp()*(H+theta/2)/(1+theta*H/2)
                Q = 4*a*(a*(1-x.exp())+end)
                margin = Q.real+P*P-Q.imag**2/(4*P*P)
                assert margin>0
                assert (abs(end)/(y*arg.real.exp())).contains(1)
                if index==0 and k==0:
                    val = a*margin/(4*y)
                    assert abs(val-(delta-eps)) < 1/a.log()
                    print("a=1e"+str(j), "scaled contact margin",val.str(16))
                checked += 1
    print("Arb endpoint samples at t=0:",checked,"positive margins")
    print("All checks passed. Uniform estimates require analytic arguments.")


if __name__ == "__main__":
    gram_cauchy()
    analytic()
    endpoints()
