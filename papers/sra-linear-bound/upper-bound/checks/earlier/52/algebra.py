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
p=F(738,1000);v=p*p/(1-p*p)
assert v*hi(v)<4 and p*p>F(544,1000)
p=F(847,1000);v=p*p/(1-p*p)
assert v*low(v)>32 and p*p<F(718,1000)
H=F(51,100);lam=F(225,100);R=F(161,100)
assert F(715,1000)**2>H
assert R-lam*F(715,1000)>F(1,1000)
assert R>F(1606,1000) and H*lam**2>F(1606,1000)**2
assert hi(F(224,1000))<F(1252,1000)
assert F(1254,1000)*F(1001,1000)*F(791,1000)<F(993,1000)
assert 4/lam**2<F(791,1000)
assert F(3)**24/factorial(26)<F(1,10**9)
assert F(9,10)**139*10/141<F(1,10**6)
assert F(98,100)<1 and F(2,1000)*F(2,100)**2==F(8,10**7)
def coslo(x):return sum((-1)**i*x**(2*i)/factorial(2*i) for i in range(6))
def sinlo(x):return sum((-1)**i*x**(2*i+1)/factorial(2*i+1) for i in range(6))
x1=F(95,100);x2=F(12,10);x3=F(143,100);rho=F(42,100)
def horiz(x):return low(rho*coslo(x))*coslo(x-rho*sinlo(x))
assert coslo(x3)>F(14,100)
assert (1+rho/F(112,10))*low(rho*F(14,100))*coslo(rho)>1
assert horiz(x1)>1
assert 2*sinlo(x1)*horiz(x2)>1
assert 2*sinlo(x2)*horiz(x3)>1
for offset in (114,60,24,4):
    ss=[F(i,500)+F(105,1000)*(1-F(i,500))**2-F(106,1000)*F(i,500)**2*(1-F(i,500))+F(offset,1000) for i in range(1,491)]
    assert ss[0]>F(1,10) and all(t<u for t,u in zip(ss,ss[1:]))
    assert min(abs(t-1) for t in ss)>F(1,10**10)
print("Constants and saddle rays PASS")
s,y,c,t,L,vv=S.symbols('s y c t L vv',positive=True)
a=S.symbols('a',real=True)
# Differentiate the integrated cost and radius and check the tangent.
b=2*y*S.asinh(c/S.sqrt(y))-2*c*(S.sqrt(y+c**2)-c)
def eq(x,z):assert S.simplify(x-z)==0
eq(S.diff(b,y),2*(S.asinh(c/S.sqrt(y))-c/S.sqrt(y+c**2)))
f=2*S.asinh(t/S.sqrt(y))
eq(S.diff(f,t).subs(t,c),2/S.sqrt(y+c**2))
eq((S.sqrt(1+(1/s-s)**2/4))**2,((s+1/s)/2)**2)
c0=(1/s-s)/2
eq(-2*c0*((s+1/s)/2-c0),s**2-1)
# Formal curve V(X)=V exp(b X) at X=0, b arbitrary, tests the chain rule.
X,beta=S.symbols("X beta")
vX=vv*S.exp(beta*X)
dx=1-a
B=1-a*L*X
C=vX*B
E=(1-S.exp(-dx*C))/dx
Z=(dx*C+S.exp(-dx*C)-1)/(dx**2*vX)
eq(E.diff(X),C.diff(X)*(1-dx*E))
eq(Z.diff(X),(beta*B-a*L)*E-beta*Z)
eq(dx+dx**2*(L*X+(S.log(1+dx*L*X)-dx*L*X)/dx**2-Z),
   S.log(1+dx*L*X)+(1-S.exp(-dx*C))/vX)
print("Transport and endpoint identities PASS")
# Obstruction for arbitrary holomorphic lower endpoints at a=4/5.
def coshi(x):return sum((-1)**i*x**(2*i)/factorial(2*i) for i in range(5))
def explow(x):return sum(x**j/factorial(j) for j in range(10))
def cost2low(s):return F(102,100)*(s*s-1+2*sum((1-s)**j/j for j in range(1,9)))
assert F(4,5)*(1+cost2low(F(1,2))/2)>1
gap=F(5)
for j in range(1000,2000):
    l,r=F(j,2000),F(j+1,2000)
    y=F(26,25)-F(2,5)*coshi(F(161,100)*l)
    val=y*explow(cost2low(r))
    gap=min(gap,val-1)
assert gap>F(4,1000)
print("Holomorphic endpoint obstruction PASS")
# Section 10. Exact examples at t=0 for f=1_[0,1] and a signed change.
for rank in range(2,7):
    n=2*rank
    mu=lambda k:S.Rational(1,factorial(n-k))
    nu=lambda k:mu(k)*(S.Rational(2,3)**(n-k)-S.Rational(4,5)**(n-k)/2)
    A=S.Matrix(rank,rank,lambda i,j:mu(i+j))
    B=S.Matrix(rank,rank,lambda i,j:nu(i+j))
    sig=S.diag(*[(-1)**i for i in range(rank)])
    Q=S.zeros(rank)
    for i in range(rank):
        Q[i,i]=1
        if i:Q[i,:i]=-(A[:i,:i].inv()*A[:i,i]).T
        D=(-1)**i*(Q[i,:]*A*Q[i,:].T)[0]
        assert D>0
        Q[i,:]=Q[i,:]/S.sqrt(D)
    assert Q*A*Q.T==sig
    E=Q*B*Q.T
    deriv=[0]
    ratio=[1]
    for i in range(rank):
        k=i+1
        deriv.append((A[:k,:k].inv()*B[:k,:k]).trace())
        ratio.append((A+B)[:k,:k].det()/A[:k,:k].det())
        val=E[i,i]
        if i:val-=(E[i,:i]*(sig+E)[:i,:i].inv()*E[:i,i])[0]
        eq(ratio[-1]/ratio[-2],1+(-1)**i*val)
        if i:
            eq(deriv[-1]+deriv[-3]-2*deriv[-2],(-1)**i*(E[i,i]+E[i-1,i-1]))
print("Signed variation and Schur examples PASS")
