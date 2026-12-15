"""Identity and constant checks using exact arithmetic."""
import sympy as S
from fractions import Fraction as F
d,h,z,m,q,V=S.symbols('d h z m q V', positive=True)
L=1-h/(1+d)
w=S.log(z*d*L)-1/d
D=h*d**2*L/(d+1)
U=d*(2*L-1)
def dw(f):return S.factor(f.diff(d)/w.diff(d))
def dh(f):return S.factor(f.diff(h)-dw(f)*w.diff(h))
def same(a,b):assert S.factor(a-b)==0
same(dh(D),dw(U))
same(dh(U),-dw(S.log(D)))
same(dh(D).subs(h,0),d**2/(1+d))
A=(1+d)**3-h*(1+2*d)
same(dw(S.log(D)),d*(d*d+3*d-2*h+2)/A)
M=2*d**3+(6-3*h)*d**2+(6-6*h)*d+2*(1-h)**2
same(dw(dw(S.log(D))),d*d*(d+1)*(d+1-h)*M/A**3)
Q=1/(1+d)
den=1-h*Q**2*(2-Q)
same(dh(Q),-Q**2*(1-Q)**2/den)
same(-dh(S.log(D/h)),Q**3/den)
print("Profile and derivatives PASS")
p=F(602,1000);v=p*p/(1-p*p)
assert v*(1+v+v*v/2+v**3/6+v**4/24)>1
assert p*p<F(363,1000)
assert F(715,1000)**2>F(51,100)
assert F(148,100)-F(206,100)*F(715,1000)>F(7,1000)
assert 1/(1-F(46,1000))<F(1049,1000)
assert F(105,100)*F(1001,1000)*F(944,1000)<F(993,1000)
assert 4/F(206,100)**2 < F(943,1000)
print("Constants PASS")
