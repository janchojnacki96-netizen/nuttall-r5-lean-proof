"""Model, first path, moving endpoint and exact rescaling checks."""
import sympy as S
v,h=S.symbols('v h',positive=True)
Q=v/(1+v)
L=1-h*Q
w=S.log(L/v)-v
G=L/(v*(1+v))
U=(2*L-1)/v
D=1-h*Q**2*(2-Q)
def check(expr):
    r=S.factor(S.together(expr))
    assert r==0,r
def dw(x):
    return S.diff(x,v)/S.diff(w,v)
def dh(x):
    return S.diff(x,h)-S.diff(w,h)*dw(x)
check(dh(v)+Q**2/D)
check(-dh(G)/G-Q**3/D)
check(dh(h*G)-dw(U))
check(dh(U)+dw(G)/G)
a,b=S.symbols('a b',real=True)
check(1-S.re((a+S.I*b)**2*(2-a-S.I*b))-(1-2*a*a+a**3+(2-3*a)*b*b))
check(1-2*a*a+a**3+(2-3*a)*(a-a*a)-(1-a)**2*(1+4*a))
rho,c,e,s,y,C,T,F,V,H,D0,t,B,r,E=S.symbols('rho c e s y C T F V H D0 t B r E',real=True)
p=1+c*e*s;d=c*e*y
ch,sh=S.symbols('ch sh')
# T is sin(y), C is cos(y). V=e^(-s). F=psi. B=psi(beta*p).
res=p*C+d*T-rho*(ch+V*(2*c*e*s+c*c*e**2*(s**2+y**2))/2)
check(res.subs(V,ch-sh)-(p*(C-rho*ch)+c*e*(rho*s*sh+y*T)-rho*(ch-sh)*c*c*e**2*(s**2+y**2)/2))
check((C*(1-E)+rho*E*D0-rho*((1-E)*ch+E*D0)-(C-rho*ch)*rho*p*B/e).subs(E,1-rho*p*B/e))
q,k,I=S.symbols('q k I',real=True)
u=H-S.I*I
den=1+q*k*u
check(den*S.conjugate(den)-((1+q*k*H)**2+(q*k*I)**2))
check(S.re(S.expand((u*S.conjugate(den))**2))-((H+q*k*(H**2+I**2))**2-I**2))
m,j,i,tau=S.symbols('m j i tau',positive=True)
check((j-i)/(m*j)-tau*(j-i)/(tau*m*j))
u,hh=S.symbols('u hh',real=True)
bh=hh/(1-hh)-2*S.log(1-hh)
check(S.integrate(bh,(hh,0,S.Rational(1,2)))-S.Rational(1,2))
print('Symbolic identities passed.')
