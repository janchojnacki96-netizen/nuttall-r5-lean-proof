"""Sra 74. Checks for the analytic model, not a determinant certificate."""
import sympy as sp
from flint import arb, arb_poly, ctx

if not __debug__:
    raise SystemExit("Use Python without -O")


def zero(z):
    assert sp.simplify(sp.expand(z)) == 0, z


def analytic():
    x, h, e = sp.symbols("x h e", positive=True)
    s = sp.exp(x)
    q = x + e*(x/2-x/s)
    v = s-e*x+e**2*(x/s-x/2+x*x/4)
    zero((v-(1-e*q/2)*sp.exp(q)).diff(e).subs(e,0))
    zero((v-s+e*q-e**2*q*q/4).diff(e,2).subs(e,0))
    data = sp.log(v.diff(x))-x-2*sp.log(v)
    zero(data.diff(e).subs(e,0)-(2*x-1)/s)
    zero(data.diff(e,2).subs(e,0)/2-(x*x-3*x+sp.Rational(1,2))/s**2
         -(-x*x+3*x-1)/(2*s))
    print("Saddle and initial data OK")
    u = 1-h
    l = sp.log(u)
    B = h/u-2*l
    G = h*u
    Y = -1/(2*u*u)-2/u+3+4*l+l*l-l/u
    Z = l/h-4*l+2*sp.polylog(2,h)
    F = 2*x-1+B
    T = x*x+(B-3)*x+Y
    V = -x*x+(3-B)*x+Z
    for j,f,extra in [(1,F,0),(2,T,F*F/2),(1,V,0)]:
        lhs = (G*(f+extra)).diff(h,2)+f.diff(x,2)-(2*j+1)*f.diff(x)+j*(j+1)*f
        zero(lhs.subs(sp.polylog(1,h),-l))
    zero(Y.subs(h,0)-sp.Rational(1,2))
    zero(sp.limit(Z,h,0)+1)
    print("All three Toda identities and endpoint values OK")
    half = sp.Rational(1,2)
    L2 = sp.log(2)
    # Primitive for Z. The dilogarithm drops out at h=1/2.
    primitive = (2*h-1)*sp.polylog(2,h)+2*(u*l+h)
    zero(primitive.diff(h).subs(sp.polylog(1,h),-l)-Z)
    zero(primitive.subs(h,half)-primitive.subs(h,0)-1+L2)
    for f,val in [(Y,-L2),(B-1,0),(4*(2*h-(1-2*h)*l),half+L2),
                  ((1-2*h)**2-2*G,0)]:
        zero(sp.integrate(f,(h,0,half))-val)
    print("Norm, trace and second trace integrals OK")


def geometry():
    t,T,K,L,P,g,N,B = sp.symbols("t T K L P g N B", positive=True)
    a = sp.Symbol("a")
    s = 1/t+K*a
    q = s+2*K*a
    b = sp.sqrt(2)*T
    rate = (2*(1-L*a)**2+2*g*a)/s-(2*sp.sqrt(2)+P*a)**2/(4*q)
    zero(rate.subs(a,0))
    correction = rate.diff(a).subs(a,0)
    zero(correction-2*t*g+4*t*L-4*K*t*t+sp.sqrt(2)*t*P)
    star = N+2*T*g
    E = B+N+4*T*L+correction+b*P-2*K*b*b
    zero(E-(B+star+(4*T-4*t)*L+(t-T)*(2*g+4*K*(t+T)-sp.sqrt(2)*P)))
    pmin = sp.solve(E.subs(L,0),P)[0]
    zero(N+b*pmin-4*K*T*T-star-4*K*T*t-T*(B+star)/(t-T))
    a = sp.sqrt(2)*P-2*g-8*K*T
    zero(E-(B+star+4*K*(t-T)**2-(a+4*L)*(t-T)))
    U = sp.Symbol("U",positive=True)
    opt = T+sp.sqrt(U/K)/2
    zero(4*K*T*opt+T*U/(opt-T)-4*K*T*T-4*T*sp.sqrt(K*U))
    print("Circle exponent, shift and adaptive obstruction OK")


def discrete(m):
    # Apply (2) to saddle data alone. Leading coefficient u=1-(p-1)/m.
    # The arrays contain F, T, V_1. Prefixes evaluate the triangular sum.
    A = arb_poly
    f0,t0,v0 = A([-1,2]),A([arb(1)/2,-3,1]),A([-1,3,-1])
    sums,weights = [A() for _ in range(3)],[A() for _ in range(3)]
    def operator(f,j):
        return f.derivative().derivative()-(2*j+1)*f.derivative()+j*(j+1)*f
    total=arb(0)
    for p in range(1,m//2+1):
        a,b,c = [(s*p-w)* (arb(1)/(m*p)) for s,w in zip(sums,weights)]
        inv = arb(m)/(m+1-p)
        f = (f0-a)*inv
        t = (t0+f0*f0*arb("0.5")-b)*inv-f*f*arb("0.5")
        v = (v0-c)*inv
        total += t[0]+v[0]/2
        for i,z in enumerate([operator(f,1),operator(t,2),operator(v,1)]):
            sums[i] += z
            weights[i] += z*p
    return total/m


if __name__=="__main__":
    analytic()
    geometry()
    ctx.prec=256
    y=arb.pi()/arb(8).sqrt()
    N=(1-3*arb(2).log())/2
    g=arb("0.5")+arb(2).log()
    H=N+y*g/2
    C=4*(y-1)*(1+y.log()-(4/arb.pi()).log())
    for name,value in [("N",N),("g",g),("C_scale",C),("H_star",H),("C_comparison",C+8*H)]:
        print(name,value.str(24))
    assert H>0 and N<0 and 1<C+8*H<2
    last=arb(1)
    for m in (64,256,1024,4096,16384):
        w=discrete(m)
        err=abs(w-N)
        assert err<last and err<10/arb(m)
        last=err
        print("m =",m,"phase-only sum / m",w.str(14),"absolute error",err.str(8))
    print("All checks passed. Identification of the sign threshold remains open.")
