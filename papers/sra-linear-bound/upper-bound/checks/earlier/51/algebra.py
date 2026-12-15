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
from math import factorial
def low(x,n=12):return sum(x**j/factorial(j) for j in range(n+1))
def hi(x,n=12):return low(x,n)+x**(n+1)/factorial(n+1)/(1-x/(n+2))
p=F(600,1000);v=p*p/(1-p*p)
assert v*hi(v)<1
p=F(739,1000);v=p*p/(1-p*p)
assert v*low(v)>4
assert p*p<F(547,1000)
assert F(715,1000)**2>F(51,100)
assert F(151,100)-F(211,100)*F(715,1000)>F(1,1000)
assert hi(F(9,100))<F(1095,1000)
assert F(1096,1000)*F(1001,1000)*F(9,10)<F(988,1000)
assert 4/F(211,100)**2 < F(9,10)
assert hi(F(1))-low(F(1))<F(1,10**9)
def coslo(x):return 1-x*x/2+x**4/24-x**6/720
x=F(118,100)
assert coslo(x)>F(38,100)
assert x-x**3/6+x**5/120<F(93,100)
assert coslo(F(93,100))>F(59,100)
assert F(1)+1/F(43,10)>F(12,10)
assert F(12,10)*low(F(38,100))*F(59,100)>1
assert x**3/6<F(28,100)
assert low(F(38,100))*coslo(F(28,100))>1
print("Constants and saddle rays PASS")
