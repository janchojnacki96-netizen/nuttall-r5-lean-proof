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

H=F(5001,10000)
a,b,c=F(2025,1000),F(95,100),F(72,100)
assert b>2*c*H and a>2
up,lo=F(70719,100000),F(70717,100000)
assert lo**2<H<up**2 and H<F(1415,2000)**2
assert up*(a+b*H/2-c*H**2/3)<F(1558,1000)
assert lo*(b*H/6-c*H**2/6)>F(34,1000)
assert lo*c*H**2/30>F(4,1000)
u,s=S.symbols('u s')
x=H*((1-s**2)*u+s**2*u**2)
same(S.integrate(a+b*x-c*x*x,(u,0,1)),a+b*H*(S.Rational(1,2)-s**2/6)-c*H**2*(S.Rational(1,3)-s**2/6+s**4/30))
assert 1558>3*34+5*4 and 1+1558-34-4==1521
assert F(39,100)**11/factorial(11)/(1-F(39,1200))<F(1,10**8)
assert F(997,1000)*F(1001,1000)**2<F(9991,10000)
p=F(4230,5000);v=p*p/(1-p*p)
assert v*hi(v)<32 and p*p>F(715,1000)
p=F(4389,5000);v=p*p/(1-p*p)
assert v*low(v)>96 and v<F(34,10) and p*p<F(771,1000)
assert F(34,10)**24/factorial(26)<F(1,10**9)
assert F(9,10)**139*10/141<F(1,10**6)
assert F(4,5)+F(16,5)/low(F(15,4))<F(876,1000)
print("Radius, gain, endpoints and finite cutoff PASS")
def coslo(x):return sum((-1)**i*x**(2*i)/factorial(2*i) for i in range(6))
def sinlo(x):return sum((-1)**i*x**(2*i+1)/factorial(2*i+1) for i in range(6))
x1=F(95,100);x2=F(12,10);x3=F(14,10);rho=F(42,100)
def horiz(x):return low(rho*coslo(x))*coslo(x-rho*sinlo(x))
assert coslo(x3)>F(16,100)
assert (1+rho/15)*low(rho*F(16,100))*coslo(rho)>1
assert horiz(x1)>1
assert 2*sinlo(x1)*horiz(x2)>1
assert 2*sinlo(x2)*horiz(x3)>1
print("Saddle and horizontal ray PASS")
"""Finite exact checks of the determinant and tridiagonal identities."""
import random
from fractions import Fraction as Q
import sympy as sp
if not __debug__:raise RuntimeError('Assertions are required.')
rng=random.Random(606)
cnt=0
for p in range(3,10):
 for rep in range(9):
  m=2*p+2
  a=[rng.randrange(1,100) for _ in range(m+1)]
  def det(j,n,der=False):
   if j==0:return int(not der)
   M=sp.Matrix(j,j,lambda i,k:a[n-i-k-int(der and i==j-1)])
   return int(M.det(method="bareiss"))*(-1)**(int(der)+j*(j-1)//2)
  F,G,dF=det(p,m),det(p,m-1),det(p,m,True)
  u=p-1
  A,B,C=[det(u,m-i) for i in range(3)]
  D,E,H=[det(u-1,m-i) for i in range(3)]
  da,db,dc=[det(u,m-i,True) for i in range(3)]
  dh=det(u-1,m-2,True)
  assert dF*B-F*db==-G*A
  assert B*B-A*C==F*H
  assert db*C-B*dc==-G*H
  assert db*H-B*dh==-C*E
  assert da*H-A*dh==-B*E
  assert (dF*C-F*dc)==-G*B
  y,z,oldU=Q(0),Q(0),Q(0)
  for j in range(1,p):
   Fj,Fj1,Fj0=det(j,m),det(j+1,m),det(j-1,m)
   U=Q(Fj1*Fj0,Fj*Fj)
   alpha=Q(det(j-1,m,True),Fj0)-Q(det(j,m,True),Fj)
   y=alpha if j==1 else alpha+oldU/y
   z=(1-z)*U/y**2
   oldU=U
   assert y==Q(det(j,m-1)*Fj0,det(j-1,m-1)*Fj)
   assert z==1-Q(det(j,m)*det(j,m-2),det(j,m-1)**2)
  assert z==Q(F*H,B**2)
  # w, lambda, rho and the two boundary identities
  J=det(u-2,m-2)
  rho=Q(C*E,B*H)
  lam=Q(B*J,H*E)
  w0=Q(B*E,H**2)
  IE=Q(A*H,B*E)
  assert rho*IE==1-z
  assert lam*IE==1-Q(D*H,E**2)
  assert Q(db,B)+Q(det(u-1,m-1,True),E)-2*Q(dh,H)==-rho-lam
  assert Q(da*H-A*dh,H*H)==-w0
  # Shift back one level before evaluating rho
  ys=prevU=Q(0)
  for j in range(1,p):
   Fj,Fj0=det(j,m-1),det(j-1,m-1)
   alpha=Q(det(j-1,m-1,True),Fj0)-Q(det(j,m-1,True),Fj)
   lamj=Q(0) if j==1 else prevU/ys
   ys=alpha+lamj
   prevU=Q(det(j+1,m-1)*Fj0,Fj*Fj)
  assert rho==ys and lam==lamj
  alpha_last=Q(det(u-1,m-1,True),E)-Q(db,B)
  assert rho==alpha_last+lam
  cnt+=1
print(cnt,'exact tests of shifts and normalized recurrences PASS')
