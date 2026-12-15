"""Exact algebra for the continuous Toda model at h=1/2.
Requires SymPy. No numerical quadrature or fitted coefficients.
"""
import sympy as s
if not __debug__:
    raise SystemExit("Run without -O")

e,b,P,t,x,y=s.symbols("e b P t x y")
# b=log(2), P=pi**2, y=pi/sqrt(8)
R=s.Rational
def cut(f,n=4,var=e):
    p=s.expand(f)
    return sum(p.coeff(var,k)*var**k for k in range(n+1))
def mul(f,g,n=4):
    return cut(f*g,n)
def exp(f,n=4):
    w=1
    for j in range(n,0,-1):
        w=1+mul(w,f,n)/j
    return cut(w,n)

# A(t) = P_t(0), B(t) = P_(-t)(0), retain through order t**3.
# The coefficient [t**3] A(t) is never needed when m=0.
Z=s.Symbol('Z')
A = 1-b*t+(b*b/2-P/12)*t*t+Z*t**3
B = A.subs(t,-t)
a=[A,cut((-t+t**2-t**3)*B,3,t)]
for m in range(1,5):
    # P_(m+1+t)(0) = -(m+t)/(m+1+t) P_(m-1+t)(0)
    a.append(cut(-(m+t)*a[m-1]*sum((-t)**j/R(m+1)**(j+1) for j in range(4)),3,t))

def legendre(m):
    z=m+t
    p=[a[m],cut(z*(a[m-1] if m else B),3,t)]
    for j in range(3):
        p.append(cut(p[j]*(j-z)*(j+z+1)/((j+1)*(j+2)),3,t))
    return sum(c*x**j for j,c in enumerate(p))

polys=[legendre(m) for m in range(5)]
def moments(m,r,u,n,order):
    # <zeta**m (-log zeta)**j> for j=0,...,order
    base=polys[m]
    coeff=[cut(s.expand(base).coeff(t,k).subs(x,u),n) for k in range(order+1)]
    er=exp(m*r,n)
    return [(-1)**j*s.factorial(j)*mul(er, sum(mul(r**i if i<2 else cut(r**i,n),coeff[j-i],n)/s.factorial(i) for i in range(j+1)),n) for j in range(order+1)]
def perturb(M,n=4):
    # epsilon*(Q-epsilon*Q**2/4), Q=L-log(1-epsilon*Q/2)
    m=(M+[0,0,0])[1:]
    return cut(e*m[0]+(e**2/2+e**3/4)*(m[0]-m[1]/2)+e**4/8*(m[0]-m[2]/6),n)

L=s.Symbol('L')
Q=L
for _ in range(3):
    w=e*Q/2
    Q=cut(L+w+w*w/2+w**3/3,3)
assert cut(e*(Q-e*Q*Q/4)-perturb([1,L,L**2,L**3]))==0

# 0=<Y>, 1=<zeta Y>. Use x=D/exp(r), 4B=exp(2r)*(1-x**2).
r=u=s.Integer(0)
for n in range(1,5):
    M=moments(1,r,u,n-1,min(n,3))
    v=cut(-mul(exp(r,n),u,n)+perturb(M,n),n)
    if n<4:
        J=moments(0,r,u,n-1,min(n,2))
        f=cut(exp(-r,n)-1+perturb(J,n),n)
        assert cut(f,n-1)==0
        r+=e**n*f.coeff(e,n)
    assert cut(v,n-1)==0
    u+=e**n*v.coeff(e,n)
print("x =",u)
print("r =",r)

M=moments(1,r,u,3,2)
N=cut(-u-u**3/3-e*M[0]+e**2*M[1]/2+e**3*M[1]/4+e**4*(M[1]+M[2]/2)/8)
print("N =",N)
assert not N.has(Z)
expected=-1+5*b/2+11*b*b/16+P/96-7*b**3/8-5*b*P/48
assert s.expand(N.coeff(e,4)-expected)==0
D=mul(exp(r,3),u,3)
B=mul(exp(2*r,3),1-cut(u**2,3),3)/4
a=[0,1]
for j in range(2,5):
    n=5-j
    M=moments(j,r,u,n,min(n,2))
    J=moments(j-1,r,u,n,0)
    a.append(cut(J[0]-M[0]+perturb(M,n),n))
T1=cut((a[2]-D)/2,3)
T2=cut((a[3]-D*a[2]+2*B)/2,2)
T3=cut((a[4]-D*a[3]+2*B*a[2]+2*D*B)/2,1)
t13,t22,t31=T1.coeff(e,3),T2.coeff(e,2),T3.coeff(e,1)
print("T13 =",t13)
print("T22 =",t22)
print("T31 =",t31)
assert s.expand(192*t13-51+186*b+6*b*b-P-24*b**3-4*b*P)==0
assert s.expand(36*t22+1-21*b)==0
assert s.expand(64*t31+3+12*b)==0
g=b+R(1,2)
g2=-R(7,8)+b/4+3*b*b/4+P/24
assert s.expand(T1.coeff(e,1)-g/4)==0
assert s.expand(T1.coeff(e,2)-g2/4)==0
assert T2.coeff(e,1)==R(1,6)
assert T3.coeff(e,0)==-R(1,16)
H3=s.expand(N.coeff(e,4)+2*y*t13+y**2*t22+2*y**3*t31/3
          -g*y/2*(g2/2+y/3-y**2/8)+g**3*y/16)
print("H3 =",s.collect(H3,y))
for name,q in [("N4",N.coeff(e,4)),("H3",H3)]:
    z=q.subs({P:s.pi**2,b:s.log(2),y:s.pi/s.sqrt(8)})
    print(name,s.N(z,55))
