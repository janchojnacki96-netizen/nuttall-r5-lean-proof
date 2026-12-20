#!/usr/bin/env python3
# S03/R: signed B25 and full theta, one complex disc.
# Covers [11/8,23/16] with discs |T-t|<=1/10.
import math
from fractions import Fraction as F
from math import factorial, isqrt

SC=10**95
K, NW, NLOG = 70, 25, 60
M=F(45,32)
RO=F(4,25)
BIG=F(1,5)

def floor(x):
    return x.numerator//x.denominator

def ceil(x):
    return -floor(-x)

class I:
    def __init__(self,a,b=None,raw=False):
        if raw:
            self.lo,self.hi=a,b
        else:
            a=F(a)
            b=a if b is None else F(b)
            self.lo,self.hi=floor(a*SC),ceil(b*SC)

    def __add__(a,b):
        b=iv(b)
        return I(a.lo+b.lo,a.hi+b.hi,True)
    __radd__=__add__

    def __neg__(a):
        return I(-a.hi,-a.lo,True)

    def __sub__(a,b):
        return a+-iv(b)

    def __rsub__(a,b):
        return iv(b)+-a

    def __mul__(a,b):
        b=iv(b)
        p=[a.lo*b.lo,a.lo*b.hi,
           a.hi*b.lo,a.hi*b.hi]
        return I(min(p)//SC,-((-max(p))//SC),True)
    __rmul__=__mul__

    def inv(a):
        assert a.lo>0 or a.hi<0
        if a.hi<0:
            return -(-a).inv()
        return I((SC*SC)//a.hi,
                 -((-SC*SC)//a.lo),True)

    def __truediv__(a,b):
        return a*iv(b).inv()

    def __rtruediv__(a,b):
        return iv(b)*a.inv()

    def scaled(a,x):
        x=F(x)
        z=[a.lo*x,a.hi*x]
        return I(floor(min(z)),ceil(max(z)),True)

    def bound(a):
        return F(max(abs(a.lo),abs(a.hi)),SC)

def iv(v):
    return v if isinstance(v,I) else I(v)

class S:
    def __init__(self,c):
        if isinstance(c,S):
            self.c=c.c[:]
        elif isinstance(c,list):
            self.c=[iv(v) for v in c]
            self.c += [I(0)]*max(0,K+1-len(c))
        else:
            self.c=[iv(c)]+[I(0)]*K
        self.c=self.c[:K+1]

    def __add__(a,b):
        b=S(b)
        return S([a.c[n]+b.c[n]
                  for n in range(K+1)])
    __radd__=__add__

    def __neg__(a):
        return S([-v for v in a.c])

    def __sub__(a,b):
        return a+-S(b)

    def __rsub__(a,b):
        return S(b)+-a

    def __mul__(a,b):
        b=S(b)
        out=[]
        for n in range(K+1):
            z=I(0)
            for k in range(n+1):
                if (a.c[k].lo==a.c[k].hi==0 or
                    b.c[n-k].lo==b.c[n-k].hi==0):
                    continue
                z=z+a.c[k]*b.c[n-k]
            out.append(z)
        return S(out)
    __rmul__=__mul__

    def inv(a):
        out=[a.c[0].inv()]
        for n in range(1,K+1):
            z=I(0)
            for k in range(1,n+1):
                z=z+a.c[k]*out[n-k]
            out.append(-z*out[0])
        return S(out)

    def __truediv__(a,b):
        return a*S(b).inv()

    def __rtruediv__(a,b):
        return S(b)*a.inv()

    def exp0(a):
        assert a.c[0].lo==a.c[0].hi==0
        out=[I(1)]
        for n in range(1,K+1):
            z=I(0)
            for k in range(1,n+1):
                z=z+a.c[k].scaled(k)*out[n-k]
            out.append(z.scaled(F(1,n)))
        return S(out)

    def l1(a,r,start=0):
        return sum(
            (a.c[k].bound()*r**k
             for k in range(start,K+1)),F(0)
        )

def atan(n,den):
    return sum(
        (F((-1)**k,(2*k+1)*den**(2*k+1))
         for k in range(n)),F(0)
    )

pi=I(
    16*atan(62,5)-4*atan(63,239),
    16*atan(63,5)-4*atan(62,239)
)

def exp_lower(x):
    return sum(
        (x**k/F(factorial(k))
         for k in range(65)),F(0)
    )

def x_lower(rad,s):
    a=M-rad
    assert s*s<a
    u=a*s-F(3,8)*rad**2/s
    return F(157,50)*exp_lower(4*u)

assert x_lower(F(4,25),F(1116,1000))>790
assert x_lower(F(1,5),F(1098,1000))>590

assert (
    F(1,4)/(M-F(1,5))/F(1098,1000)
    <F(19,100)
)
assert 1/(1-F(3,2*590))<F(1003,1000)
assert 590-119*F(54,100)>525
assert 790-119*F(54,100)>725

# Sector geometry and Re x > 250.
assert 6*F(63,50)*F(4,25)<F(61,50)
assert F(3,2)*F(4,25)/(M-F(4,25))<F(1,5)

angle=F(61,50)
coslow=(
    1-angle**2/2
    +angle**4/24-angle**6/720
)
assert coslow>F(1,3)
assert F(790,3)>250

# Exact origin parameters.
root=isqrt(M.numerator*SC**2//M.denominator)
sqrtm=I(root,root+1,True)

sqr=[sqrtm]
coef=F(1)
for n in range(1,K+1):
    coef*=(F(1,2)-(n-1))/n/M
    sqr.append(sqrtm.scaled(coef))

T=S([I(M),I(1)])
u=T*S(sqr)

v=u.c[0].scaled(4)
term=I(1)
total=I(1)
for n in range(1,185):
    term=(term*v).scaled(F(1,n))
    total=total+term

next_term=(term*v).scaled(F(1,185))
tail=next_term/(1-v/I(186))

x0=pi*I(total.lo,total.hi+tail.hi,True)
x=S(x0)*S(
    [I(0)]+[a.scaled(4) for a in u.c[1:]]
).exp0()

th=1/(4*u)
kap=S(F(1,2))+th*F(1,6)
H=2/(2-3/x)
q=1/(x+119*kap)

# Exact formal coefficients of log Q(w).
N=NLOG
lw=[F(0)]+[
    F((-1)**(n+1),n)
    for n in range(1,N+1)
]
r=[F((-1)**n,n+1) for n in range(N+1)]

j=[F(1)]
a=F(1)
for n in range(1,N+1):
    a*=(-F(1,3)-(n-1))/n
    j.append(a/F(n+1))

def slog(v):
    out=[F(0)]*(N+1)
    for n in range(1,N+1):
        out[n]=v[n]-sum(
            (F(k,n)*out[k]*v[n-k]
             for k in range(1,n)),F(0)
        )
    return out

lr,lj=slog(r),slog(j)

poww=[[F(0)]*(N+1) for _ in range(N+1)]
poww[0][0]=F(1)

for m in range(1,N+1):
    for n in range(m,N+1):
        poww[m][n]=sum(
            poww[m-1][k]*lw[n-k]
            for k in range(n+1)
        )

# (i,j) represents theta**i * H**j.
polys=[{} for _ in range(N+1)]

for n in range(1,N+1):
    p={
        (0,0):119*lr[n]+lw[n]/4,
        (0,n):F((-1)**(n+1),n)
    }
    for m in range(1,n+1):
        p[(m,0)]=p.get((m,0),F(0))+(
            119*lj[m]
            -F(1,3)*F((-1)**(m+1),m)
        )*poww[m][n]

    if n==1:
        p[(0,0)]+=F(119,2)
        p[(1,0)]+=F(119,6)

    polys[n]={k:v for k,v in p.items() if v}

assert polys[1]=={
    (0,0):F(1,4),
    (0,1):F(1),
    (1,0):-F(1,3)
}

hp=[S(1)]
tp=[S(1)]

for n in range(1,NW+1):
    hp.append(hp[-1]*H)
    tp.append(tp[-1]*th)

d=[S(0)]*(NW+1)

for n in range(1,NW+1):
    z=S(0)
    for (i,j),v in polys[n].items():
        z=z+tp[i]*hp[j]*v
    d[n]=z

c=[S(1)]

for n in range(1,NW+1):
    z=S(0)
    for k in range(1,n+1):
        z=z+k*d[k]*c[n-k]
    c.append(z*F(1,n))

B=S(1)
powq=S(1)

for n in range(1,NW+1):
    powq=powq*q*(119+n)
    B=B+c[n]*powq

signed=(B.c[0]-I(1)).bound()+B.l1(RO,1)

# Signed Taylor part + Cauchy tail for B25.
Btail=8*(RO/BIG)**(K+1)/(1-RO/BIG)
assert signed+Btail<F(853,1000)

# Uniform bounds for log Q and Gamma error.
thm,Hm=F(19,100),F(1003,1000)

dm=[F(0)]+[
    sum(
        abs(v)*thm**i*Hm**j
        for (i,j),v in polys[n].items()
    )
    for n in range(1,N+1)
]

r0=F(2,5)
logQ=(
    sum((dm[n]*r0**n
         for n in range(1,N+1)),F(0))
    +170*F(4,5)**(N+1)/(1-F(4,5))
)
assert logQ<F(13,2)

# Rational proof exp(13/2)<700.
xexp=F(13,2)
acc=F(1)
ss=acc

for k in range(1,65):
    acc*=xexp/k
    ss+=acc
ss+=acc*xexp/F(65)/(1-xexp/F(66))
assert ss<700

cm=[F(1)]
for n in range(1,NW+1):
    cm.append(sum(
        F(k,n)*dm[k]*cm[n-k]
        for k in range(1,n+1)
    ))

def rising(n):
    return math.prod(range(120,120+n))

def main(D):
    return sum(
        (cm[n]*rising(n)/D**n
         for n in range(NW+1)),F(0)
    )

assert main(F(525))<8

D=725
Y=250
e0=F(2718,1000)

local=(
    700*rising(26)/(r0*D)**26
    /(1-F(Y)/(r0*D))
)

be=F(2,5)
aa=F(9,100)
vm=1-be-aa

tailQ=(
    e0**(-be*Y)*vm**(-120)
    *(
        1+2*120*Hm/D/vm
        +120*121*(Hm/D)**2/vm**2
    )
)

tailP=(
    e0**(-F(Y,2))*2**120*main(F(D,2))
)

error=local+tailQ+tailP+F(1,10**250)

assert error<F(1,140000)
assert signed+Btail+error<F(853,1000)

print("SIGNED_FINITE_B25",float(signed))
print("TAYLOR_TAIL_B25",float(Btail))
print("GAMMA_REMAINDER",float(error))
print("FULL_THETA_B_MINUS_ONE_LT_853_OVER_1000")
