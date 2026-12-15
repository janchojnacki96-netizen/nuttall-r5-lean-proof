"""Finite algebraic checks, stage 79. Requires SymPy and python-flint.

Uses the definitions from stages 76--78. The comparisons between actual
thresholds and the implicit roots require the analytic estimates in the text.
"""
import sympy as sp
from flint import arb, ctx

if not __debug__:
    raise SystemExit("Run Python without -O")


def zero(expr):
    residual = sp.factor(expr)
    assert residual==0, residual


v,y,g,g2,N,N3,l,B0,e = sp.symbols("v y g g2 N N3 log2 B0 e")
S = y+v
L0 = N+v*l+g*y/2
G = L0+v*(1-S)
T = (N3+B0*v/2+v**2+(sp.Rational(1,6)-v/4)*y**2
     +(g2/2+v-v*g/2)*y-y**3/24+v**3/3-(g*y/2-v*S)**2/(2*S))
G12 = N3+v*(B0/2-N-sp.Rational(1,2))+2*v**2-2*v**3/3
f = g/2-v
f2 = g2/2+3*v/2-v*g-f*f/2
t = y/4
G2 = G12+y*f2+v*y*f*f/(2*S)+(sp.Rational(8,3)-4*v)*t*t-sp.Rational(8,3)*t**3


def lower():
    # p=v here. Integrate the extra norm factors at h=1/2+u.
    u = sp.symbols('u')
    terms = (-2*l-4*u**2)+(2*l+8*u)*e+B0*e**2
    tail = sp.integrate(terms,(u,0,v*e/2))
    zero(tail + v*e*l-v*l*e**2-e**3*(B0*v/2+v**2-v**3/6))
    # Extra half-interval trace contributions.
    zero(4*sp.integrate(e-2*u,(u,0,v*e/2))-e**2*(2*v-v**2))
    zero(2*sp.integrate(-sp.Rational(1,2),(u,0,v*e/2))+v*e/2)
    # Rotated gamma phase plus Cauchy exponent.
    x = y*e
    tau = 1+v*e
    z = (x+x**3/24)*(1-v*e+v**2*e**2)
    phase = (-tau*(x*x/8+x**3/48)
             -(1+g*e+(g2+2*v-v*v)*e**2)*z/2
             -(sp.Rational(1,3)-v/2)*e*z*z/2+z**3/24)
    cauchy = -tau*(x/2+x*x/24)
    B = (x+x*x/6+g*x*e/2+(sp.Rational(1,6)-v/12)*e*x*x
         +(g2/2+v-v*g/2)*x*e*e)
    residual = sp.expand(phase+cauchy+B)
    for k in range(4):
        zero(residual.coeff(e,k))
    # Minimum of the corrected phase. At the stationary point t_y=-v+O(e).
    F2 = (N3+B0*v/2+v**2+(sp.Rational(1,6)-v/12)*y*y
          +(g2/2+v-v*g/2)*y-y**3/24-v*(L0-v*v/2+y*y/6)-v**3/6)
    zero(F2+v*L0-(g/2-v*S/y)**2*y*y/(2*S)-T)
    print("Local tails, gamma phase, contact and minimum shift: exact")


def conversion():
    # e=1/A. Use a/A=1-v e^2/2+O(e^3), v*B=S-1-R, A*R=-G+O(e).
    aa = 1-v*e**2/2
    p = v*aa*(1+v*e+v**2*e**2)
    p1,p2 = (sp.expand(p-v).coeff(e,i) for i in (1,2))
    zero(p1-v**2)
    zero(p2-v**3+v*v/2)
    slope = (S-1+G*e)/v
    local = (-p1*slope+L0+e*(-p2*slope-p1**2/(2*S)+v*v/2
                             +p1*(l-g*y/(2*S))+T))
    zero(sp.expand(local).coeff(e,0)-G)
    zero(sp.expand(local).coeff(e,1)-G2)
    # Independent global norm and trace expansion at m/M=1-v e.
    nu_ratio = (1-v*e)*(1+v*e**2/2)
    w_ratio = (1-v*e)*(1+v*e**2)
    norm = (-nu_ratio+e*w_ratio*(N+p*l)
            +e*e*(N3+B0*v/2+v**2-v**3/6)-v*(v*e+(v**2/2-v)*e*e))
    zero(sp.expand(norm).coeff(e,1)-(N+v*(1+l)-v**2))
    zero(sp.expand(norm).coeff(e,2)-G12)
    trace = (1-v*e)*w_ratio*(1+g*e+(g2+2*v-v*v)*e**2)
    for k in range(3):
        zero(sp.expand(trace-(1+f*e+f2*e*e)**2).coeff(e,k))
    # Exact cancellation of the height terms after the shift of xi_0.
    zero(4*(t*t-(y*y+2*v*y)/16)+2*v*t)
    print("Local/global G2 identity, norm, trace and height terms: exact")


def converted_series():
    # u=1/L. Build the first two terms of the third analytic family.
    u, d, lam, beta, y0, H0, H2, c = sp.symbols("u d lambda beta y0 H0 H2 c")
    slope = (B0/2-N-sp.Rational(1,2)-g2/2+g*g/4
             +y0*(sp.Rational(7,6)-g/2)-y0**2/8)
    zero((G2.diff(v)-G2.diff(y)*y/S).subs({v:0,y:y0})-slope)
    z3 = d*lam*lam-d*d/(2*y0)
    z4 = d*lam**3-3*d*d*lam/(2*y0)
    h2 = H0*lam+c*d
    h3 = H0*(lam*lam-d/y0)+2*c*d*lam+g*d*d/(4*y0)
    j2 = H2*lam+slope*d+c*H0
    z = d*u+d*lam*u**2+z3*u**3+z4*u**4
    H = H0*u+h2*u**2+h3*u**3
    J = H2*u+j2*u*u
    D = lambda x: -u*u*x.diff(u)
    t = 1/u-beta
    family = (4/u*((t*t-t)*z+(t-3*t*t/2)*D(z)+t*t*D(D(z))/2
                   +4*t*H-2*t*D(H)+4*J)).expand()
    C77 = 4*d*(lam+sp.Rational(1,2)-2*beta)+16*H0
    C0 = 4*(z3+2*d*lam*(1-beta)+d*beta*(beta-2)+4*h2+(2-4*beta)*H0)
    zero(family.coeff(u,-2)-4*d)
    zero(family.coeff(u,-1)-C77)
    zero(family.coeff(u,0)-C0-16*H2)
    C1 = 4*(z4+(sp.Rational(7,2)-2*beta)*z3+d*lam*(beta**2-5*beta+1)
            +d*(3*beta**2/2-beta)+4*h3+(4-4*beta)*h2+4*j2-2*beta*H0)
    zero(family.coeff(u,1)-C1)
    print("Third family through its 1/L coefficient: exact")
    lam2 = sp.log(2)
    yval = sp.pi/sp.sqrt(8)
    gv = sp.Rational(1,2)+lam2
    g2v = -sp.Rational(7,8)+lam2/4+3*lam2**2/4+sp.pi**2/24
    Nv = (1-3*lam2)/2
    N3v = sp.Rational(11,12)+lam2/4-5*lam2**2/4-sp.pi**2/24
    assignments = {d:yval-1,y0:yval,lam:sp.log(yval),beta:sp.log(4/sp.pi),
                   g:gv,g2:g2v,N:Nv,B0:-3-lam2+lam2**2/2+sp.pi**2/12,
                   H0:Nv+gv*yval/2,c:1+lam2-gv/2-yval,
                   H2:N3v+yval*(g2v/2-gv**2/8)+yval**2/6-yval**3/24}
    # Recursive real-ball evaluation of exact elementary expressions.
    ctx.prec = 256
    def ball(z):
        if z==sp.pi:
            return arb.pi()
        if z.is_Rational:
            return arb(int(z.p))/int(z.q)
        if z.is_Add:
            return sum(map(ball,z.args),arb(0))
        if z.is_Mul:
            ans = arb(1)
            for x in z.args:
                ans *= ball(x)
            return ans
        if z.is_Pow:
            return ball(z.base)**ball(z.exp)
        if z.func==sp.log:
            return ball(z.args[0]).log()
        raise ValueError(z)
    constant = ball((C0+16*H2).subs(assignments))
    linear = ball(C1.subs(assignments))
    assert abs(constant-arb("1.639989598645394693560202486058016"))<arb("1e-33")
    assert abs(linear+arb("1.116611026159019420052793555760097"))<arb("1e-33")
    print("C0+16H2",constant.str(36))
    print("C1     ",linear.str(36))


if __name__=="__main__":
    lower()
    conversion()
    converted_series()
