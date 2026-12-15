"""Closed formulas for fourth-order continuum Toda data. Run beside series81.py."""
import sympy as s
from series81 import initial
if not __debug__:
    raise SystemExit("Use Python without -O")

# u=1-h, l=log(u), D=Li_2(1-u), Z=int_1^u D(v) dv/v.
x,u,l,D,Z=s.symbols("x u l D Z")
h=1-u


def der(p):
    return p.diff(u)+p.diff(l)/u+p.diff(D)*l/h+p.diff(Z)*D/u


def upper(p):
    # Only l and l^2 occur with singular denominators.
    return s.limit(p.subs({l:-h,D:h,Z:-h**2/2}),u,1)


def lower():
 b = h/u-2*l
 Y = -1/(2*u**2)-2/u+3+4*l+l**2-l/u
 W = l/h-4*l+2*D
 F = 2*x-1+b
 T = x**2+(b-3)*x+Y
 V = -x**2+(3-b)*x+W
 r = x-l
 Q = [
    V,
    -x**3+(3*l+8-3/(2*u))*x**2
    +(2*D-2*l**2+(-16+2/u+1/h)*l-14+6/u+1/u**2)*x
    +(1/u-4-2*l)*D+(6-1/h)*l**2+(14-2/u)*l+4-3/u,
    2*r**3/3+(1/u-5)*r**2+(10-5/u-1/u**2)*r-s.Rational(17,3)+5/u+1/(3*u**3)]
 return [[F],[V/2,T],[Q[0]/4,Q[1]/2,Q[2]]]
L=lower()

Q4 = [
    D*(-s.Rational(1,4) + 1/(8*u)) - Z/4 + l*(-s.Rational(1,2) + 1/(8*(1 - u))) - x**3/24 + x**2*(l/8 + s.Rational(1,8) - 1/(16*u)) + x*(D/4 + l*(-s.Rational(1,4) + 1/(8*(1 - u))) + s.Rational(1,2) - 1/(8*u)),
    D*(D/4 + l*(-2 + 1/(4*(1 - u))) - 2 + 1/(2*u)) + l**2*(7 - 2/(1 - u) - 1/(4*(1 - u)**2))/2 + l*(s.Rational(11,2) - 1/(4*(1 - u)) - 3/(4*u)) + x**4/16 + x**3*(-l/4 - 1 + 1/(8*u)) + x**2*(-D/4 + l**2/4 + l*(3 - 1/(8*(1 - u)) - 1/(4*u)) + s.Rational(9,2) - 5/(4*u) - 1/(8*u**2)) + x*(D*(l/2 + 2 - 1/(4*u)) + l**2*(-4 + 1/(2*(1 - u)))/2 + l*(-9 + 1/(2*(1 - u)) + 1/u) - s.Rational(11,2) + 5/(2*u) + 1/(4*u**2)) + 1 - 3/(4*u),
    D*(l**2 + l*(5 - 1/u) + 5 - 5/(2*u) - 1/(2*u**2)) + l**3*(-21 + 3/(1 - u))/6 + l**2*(-37 + 1/(1 - u) + 9/(2*u))/2 + l*(-s.Rational(49,2) + 11/u + u**(-2)) - x**4/2 + x**3*(2*l + 6 - 1/u) + x**2*(D - 5*l**2/2 + l*(-18 + 1/(2*(1 - u)) + 5/(2*u)) - 21 + 8/u + 5/(4*u**2)) + x*(D*(-2*l - 5 + 1/u) + l**3 + l**2*(31 - 2/(1 - u) - 3/u)/2 + l*(42 - 1/(2*(1 - u)) - 23/(2*u) - 3/(2*u**2)) + s.Rational(49,2) - 16/u - 1/u**2 - 1/(2*u**3)) - s.Rational(15,2) + 29/(4*u) - 1/(4*u**2),
    l**4/2 + l**3*(34 - 6/u)/6 + l**2*(40 - 17/u - 3/u**2)/2 + l*(27 - 20/u - 1/u**2 - 1/u**3) + x**4/2 + x**3*(-2*l - s.Rational(17,3) + 1/u) + x**2*(3*l**2 + l*(17 - 3/u) + 20 - 17/(2*u) - 3/(2*u**2)) + x*(-2*l**3 + l**2*(-34 + 6/u)/2 + l*(-40 + 17/u + 3/u**2) - 27 + 20/u + u**(-2) + u**(-3)) + s.Rational(73,6) - 27/(2*u) + u**(-2) + 5/(6*u**3) - 1/(4*u**4)
]

d,primitives = [
    [2*u - 1,
    -2*l*u + l - 2*u + 2,
    D*u - D/2 + 2*l**2*u - l**2 + 4*l*u - 9*l/2 + 4*u - 5 + 1/u,
    -2*D*l*u + D*l - 5*D*u/2 + 9*D/4 - 2*l**3*u + l**3 - 6*l**2*u + 7*l**2 - 10*l*u + 57*l/4 - 3*l/u - 7*u + 11 - 7/(2*u) - 1/(2*u**2)],
    [D**2*u/4 - D**2/8 + D*l**2*u - D*l**2/2 + 3*D*l*u/2 - 2*D*l + 3*D*u/2 - 15*D/8 + D/(2*u) - Z*u/4 + Z/8 + l**4*u/2 - l**4/4 + 7*l**3*u/6 - 25*l**3/12 + 3*l**2*u - 5*l**2 - l**2/(8*(1 - u)) + 3*l**2/(2*u) + 3*l*u - 7*l + 3*l/u + l/(2*u**2) + 8*u/3 + 9/(4*u) - 1/(6*u**2) + 1/(12*u**3),
    -D*l*u**2 + D*l*u - 3*D*u**2/4 + 5*D*u/4 - D/2 - l**3*u**2 + l**3*u - 2*l**2*u**2 + 4*l**2*u - 3*l**2/2 - 27*l*u**2/8 + 27*l*u/4 - 7*l/2 - 29*u**2/16 + 17*u/4 + 1/(2*u),
    2*D*u**3 - 3*D*u**2 + D*u + 6*l**2*u**3 - 9*l**2*u**2 + 3*l**2*u + 26*l*u**3/3 - 20*l*u**2 + 13*l*u - 2*l + 64*u**3/9 - 17*u**2 + 13*u,
    -15*l*u**4 + 30*l*u**3 - 18*l*u**2 + 3*l*u - 45*u**4/4 + 30*u**3 - 27*u**2 + 9*u]
]

L.append(Q4)
init=initial(4)
E={}
for r, row in enumerate(L,1):
    for j,q in enumerate(row,1):
        # Nonlinear part of exp(sum e^r L_r).
        M=sum(s.Rational(i,r)*v*E.get((r-i,j-f),0)
              for i in range(1,r) for f,v in enumerate(L[i-1],1))
        E[r,j]=q+M
        op=q.diff(x,2)-(2*j+1)*q.diff(x)+j*(j+1)*q
        R0=s.cancel(der(s.cancel(der(s.cancel(h*u*(q+M)))))+op)
        assert R0==0
        data=sum(s.Rational(str(init[r,j][k]))*x**k for k in range(r+1))
        assert s.expand(upper(q)-data)==0
    print("Toda equations and initial data: order",r)

for i in range(1,4):
    p=sum((g.diff(x)-j*g).subs(x,0) for j,g in enumerate(L[i-1],1))
    assert s.cancel(der(d[i])+p)==0 and upper(d[i])==0

B=[h*u]+[h*u*sum(E[r,j] for j in range(1,r+1)).subs(x,0) for r in (1,2)]
integrands=[sum(Q4).subs(x,0),d[3],2*d[0]*d[2]+d[1]**2-2*B[2],
            3*d[0]**2*d[1]-6*(d[1]*B[0]+d[0]*B[1])]
b=s.log(2)
pi=s.pi
closed=[(-96+240*b+66*b**2+pi**2-84*b**3-10*pi**2*b)/96,
        (51-186*b-6*b**2+pi**2+24*b**3+4*pi**2*b)/192,
        (21*b-1)/36,-(3+12*b)/64]
for name,f,g,exact in zip(["N4","T13","T22","T31"],integrands,primitives,closed):
    assert s.cancel(der(g)-f)==0
    bottom=g.subs({l:-b,D:pi**2/12-b**2/2,u:s.Rational(1,2)})
    assert s.expand(upper(g)-bottom-exact)==0
    print(name, "primitive and endpoints: exact",exact.evalf(28))

t=pi/s.sqrt(128)
N4,T13,T22,T31=closed
g=s.Rational(1,2)+b
g2=-s.Rational(7,8)+b/4+3*b**2/4+pi**2/24
F3=N4+8*t*T13+16*t*t*T22+s.Rational(128,3)*t**3*T31
F2prime=2*g2+s.Rational(8,3)*(2*t-3*t**2)
H3=s.expand(F3-g*t*F2prime/2+g**3*t/4)
print("H3 exact:",H3)
print("H3 approximate:",H3.evalf(45))
