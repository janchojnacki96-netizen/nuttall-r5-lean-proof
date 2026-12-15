"""Exact check of the third-order Toda polynomials and integrals (stage 78)."""
import sympy as sp

if not __debug__:
    raise SystemExit("Run Python without -O")

x, u, ell, D = sp.symbols("x u ell D")
h = 1-u
b = h/u-2*ell
Y = -1/(2*u**2)-2/u+3+4*ell+ell**2-ell/u
Z = ell/h-4*ell+2*D
F = 2*x-1+b
T = x**2+(b-3)*x+Y
V = -x**2+(3-b)*x+Z
r = x-ell
Q = [
    V,
    -x**3+(3*ell+8-3/(2*u))*x**2
    +(2*D-2*ell**2+(-16+2/u+1/h)*ell-14+6/u+1/u**2)*x
    +(1/u-4-2*ell)*D+(6-1/h)*ell**2+(14-2/u)*ell+4-3/u,
    2*r**3/3+(1/u-5)*r**2+(10-5/u-1/u**2)*r-sp.Rational(17,3)+5/u+1/(3*u**3),
]
P = [
    -x**2+3*x-1,
    -x**3+13*x**2/2-8*x+1,
    2*x**3/3-4*x**2+4*x-sp.Rational(1,3),
]
M = [0, F*V, F*T+F**3/6]
A = [
    (2*u-1)*D-2*u*(ell-1),
    ((1-2*u)*ell+2*h)*D+(4*u-1)*ell**2+(4*u-3)*ell,
    -5*u/3+(1-2*u)*ell**3/3+(sp.Rational(5,2)-3*u)*ell**2
    +(-4*u+5-1/u)*ell-1/u-1/(6*u**2),
]


def derivative(p):
    return sp.diff(p,u)+sp.diff(p,ell)/u+sp.diff(p,D)*ell/h


L = sp.log(2)
J = []
for j,(q,p,m,a) in enumerate(zip(Q,P,M,A),1):
    assert sp.cancel(derivative(derivative(u*h*(q+m)))+
                     sp.diff(q,x,2)-(2*j+1)*sp.diff(q,x)+j*(j+1)*q)==0
    assert sp.expand(sp.limit(q.subs({ell:-h,D:h}),u,1)-p)==0
    assert sp.cancel(derivative(a)-q.subs(x,0))==0
    upper = a.subs({u:1,ell:0,D:0})
    lower = a.subs({u:sp.Rational(1,2),ell:-L,D:sp.pi**2/12-L**2/2})
    J.append(sp.expand(upper-lower))
    print("Q%d  equation, initial data, primitive OK   J%d =" % (j,j),J[-1])
N3 = sp.expand(J[0]/4+J[1]/2+J[2])
assert sp.expand(N3-(sp.Rational(11,12)+L/4-5*L**2/4-sp.pi**2/24))==0
print("N3 =",N3)
print("N3 =",N3.evalf(55))
