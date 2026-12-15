"""Symbolic cross-check of the calculations in sections 2, 4, 13 and 17."""
import sympy as sp

x,h,s,a,c,e=sp.symbols('x h s alpha c e',real=True)
E=sp.exp
def check(expr):
    z=sp.simplify(sp.expand(expr))
    assert z==0,z

def taylor(expr,n):
    return sp.series(expr,e,0,n+1).removeO().expand()
u1=(E(-x)-1)/2+a*x
U=x+e*u1
V=(1-a*e*U)*E(x)*(1+e*u1+e**2*u1**2/2)
W=1-V-e*U+a*e**2*U**2/2
check(taylor(V,1)-E(x)-e*(1-E(x))/2)
wx=sp.diff(W,x)
check(taylor(wx,1)+E(x)-e*(E(x)/2-1))
check(taylor(sp.diff(V,x)*(-wx)/V**2,1)-1)
check(taylor(sp.diff(wx,x)/wx,1)-1+e*E(-x))
B=h/(1-h)-2*sp.log(1-h)
logG=-2*x+e*(1+(B-2)*E(-x))
P=sp.diff(logG,x,2)-(1-e*E(-x))*sp.diff(logG,x)
check(taylor(P,1)-2-e*(2*B-6)*E(-x))
check(sp.diff(h*(1-h)*B,h,2)-6+2*B)
check(sp.diff(2*h-(1-2*h)*sp.log(1-h),h)-3+B)
check(taylor((sp.diff(logG,x)/wx).subs(x,0),1)-2-e*(B-3))
d=s*(1+c*x*e)
dp=s+e*(s*(a+c)*x-a*s**2/2)
check(taylor((1-a*e*U)*dp+a*e*dp**2/2-d,1))
invv=e*E(-x)+e**2*(E(-x)-E(-2*x))/2
expdp=E(s)*(1+dp-s)
delta=d*invv-(d*invv)**2/2-(1-a*e*U)*invv*(expdp-1)
K=E(s)-1-s
candidate=-K*invv+e*invv*(a*x*K-(a+c)*x*s*(E(s)-1)+a*E(s)*s**2/2)-s**2*invv**2/2
check(taylor(delta-candidate,2))
print('All symbolic identities passed.')
