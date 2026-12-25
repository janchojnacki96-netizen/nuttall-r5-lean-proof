"""Directed integer bounds for the auxiliary kernel and comparison tests.
Standard library only. Run with Python 3.10+ without optimization.
"""
from math import factorial
from fractions import Fraction as Q
if not __debug__:
    raise RuntimeError("Enable assertions.")
S=10**22
def ceil(a,b):return -((-a)//b)
class Box:
    def __init__(self,l,h):
        assert l<=h
        self.l=l;self.h=h
    def __add__(self,v):
        v=I(v);return Box(self.l+v.l,self.h+v.h)
    __radd__=__add__
    def __neg__(self):return Box(-self.h,-self.l)
    def __sub__(self,v):return self+(-I(v))
    def __rsub__(self,v):return I(v)+(-self)
    def __mul__(self,v):
        if isinstance(v,int) and v>=0:return Box(self.l*v,self.h*v)
        v=I(v)
        if self.l>=0 and v.l>=0:return Box(self.l*v.l//S,ceil(self.h*v.h,S))
        z=[self.l*v.l,self.l*v.h,self.h*v.l,self.h*v.h]
        return Box(min(z)//S,ceil(max(z),S))
    __rmul__=__mul__
    def __pow__(self,p):
        assert p>=0 and type(p)==int
        if not p:return I(1)
        if p==1:return self
        t=self**(p//2)
        return t*t if p%2==0 else t*t*self
    def __truediv__(self,v):
        v=I(v)
        assert v.l>0
        return Box(self.l*S//(v.h if self.l>=0 else v.l),ceil(self.h*S,v.l if self.h>=0 else v.h))
    def __rtruediv__(self,v):return I(v)/self
    def __str__(self):
        return f"[{Q(self.l,S)}, {Q(self.h,S)}]"
def I(a):
    if isinstance(a,Box):return a
    assert isinstance(a,int)
    return Box(a*S,a*S)
def bounds(lo,hi,n):
    return Box(lo*S//n,ceil(hi*S,n))
def atan1(n):
    v=sum(Q((-1)**k,n**(2*k+1)*(2*k+1)) for k in range(24))
    assert n>1
    return Box(v.numerator*S//v.denominator,ceil(v.numerator*S,v.denominator)+ceil(S,n**49*49))
pi=16*atan1(5)-4*atan1(239)
def expdown(t):
    # Bound exp(-t/S) for integer t>=0. For t<64, scale t by 1024.
    assert t>=0
    if t>=64*S:return (0,1) # e^64>(5/2)^64>S
    a=b=S
    l=h=S
    for k in range(1,11):
        a,b=a*t//(S*1024*k),ceil(b*t,S*1024*k)
        l+=a;h+=b
    h+=2*ceil(b*t,S*1024*11)
    l,h=S*S//h,ceil(S*S,l)
    for k in range(10):
        l,h=l*l//S,ceil(h*h,S)
    return l,h
def eneg(t):return Box(expdown(t.h)[0],expdown(t.l)[1])
assert 5**64>S*2**64 and pi.l>314159*S//100000 and pi.h<314160*S//100000
c=3/(2*pi)
def derivatives(x):
    # R_k = (-1)^k R^(k); R = sum_{j>=2} [j^4+(j^4-j^2)c/(x-c)] exp(-pi(j^2-1)x)
    a=x-c
    f=[Box(0,0) for i in range(5)]
    for j in [2,3,4]:
        v=pi*(j*j-1)
        e=eneg(v*x)
        b=j**4-j**2
        y=j**4+b*c/a
        for k in range(5):
            f[k]+=e*y
            # Recompute exactly by the binomial rule for the next order.
            if k<4:y=j**4*v**(k+1)+b*c*sum(factorial(k+1)//factorial(k+1-d)*v**(k+1-d)/a**(d+1) for d in range(k+2))
    return [v+Box(0,ceil(S,10**16)) for v in f]
def baseline():
    # Q = 4 integral exp(u) h / h(0) for h=Phi.
    # After division by pi*exp(-pi), terms with j>=5 total < 10^-19.
    assert 2*7*5**4*100**75*10**19<271**75
    assert 2*6**4<5**4*2**33
    U=V=Box(0,ceil(S,10**19))
    for j in range(1,5):
        e=j*j*eneg(pi*(j*j-1))
        U+=e
        V+=e*(2*pi*j*j-3)
    q=2*U/V
    print("Q(theta)",q)
    assert q.l*1000>608*S and q.h*1000<609*S
    w=Q(107,5000)
    assert 1/(3*(1-w*Q(8,7)))<Q(342,1000)
    assert Q(33*34,35*36)>Q(89,100)
def test_J():
    # r_k bound, j>=5, k<=4, x>=1. Sum of 1000 j^12 exp(-3.14(j^2-1)).
    # To check the first term we use e>2.71, and first exponent >=75.
    for k in range(5):
        b=4**k+sum(factorial(k)//factorial(k-i)*4**(k-i)*Q(2,25)**i for i in range(k+1))
        assert b<=1000
    assert 2*1000*5**12*100**75*10**16<271**75
    assert 2*6**12<5**12*2**33
    d=derivatives(I(1))
    assert d[1].h*10<S
    assert (-I(5)/4-1/(1-c)**2+d[2]/(1+d[0])-(d[1]/(1+d[0]))**2).h<0
    best=100*S
    for i in range(1000,1200):
        x=bounds(i,i+1,1000);a=x-c
        r=derivatives(x)
        u,v,w,z=[f/(1+r[0]) for f in r[1:]]
        L3=I(5)/(2*x**3)+2/a**3-w+3*u*v-2*u**3
        L4=-I(15)/(2*x**4)-6/a**4+z-4*u*w-3*v**2+12*u**2*v-6*u**4
        deriv=-4*L3-x*L4
        best=min(best,deriv.l)
    print("M' lower",Q(best,S))
    assert best*10000>11437*S
    # Positive part of 5/(4x^2)+(x-3c)/(x-c)^3 on [6/5,infinity).
    X=I(6)/5
    assert (9*X**3-27*c*X**2+15*c**2*X-5*c**3).l>0
    assert (X-2*c).l>0
def check_integral(n=32768):
    den=num=I(0)
    for i in range(n,2*n):
        y=bounds(i,i+1,n)
        t=y**4;pol=t*t-1
        g=I(0)
        for j in [1,2,3]:
            a=pi*(j*j);u=a*t
            g+=a*(2*u-3)*eneg(u)
        den+=pol*g;num+=pol*g*(y-1)
    # Omitted integrands for j>=4 or y>=2 are bounded by exp(-X/2) for X>=50
    # <= exp(-20)*exp(-.15*(j+y)) . Use exp(.15)>1.15 and exp(20)>(2.7)^20.
    assert 2*50**4*10**25<27**25
    assert 20*20*10**20*10**6<3*3*27**20
    den=den/n+Box(0,S//10**6);num=num/n+Box(0,S//10**6)
    ratio=4*num/den
    threshold=(2*pi-I(15)/4)/((pi-I(3)/2)**2+I(3)/2)
    print("4 I1/I0",ratio)
    print("threshold",threshold)
    assert ratio.l*10000>5970*S and ratio.h*10000<5987*S
    assert threshold.l*1000 > 603*S and threshold.h*1000<604*S

# Integral of the Lagrange basis for equispaced nodes on [0,1].
def weights(n):
    w=[]
    for i in range(n+1):
        poly=[Q(1)]
        for j in range(n+1):
            if j==i:continue
            co=[Q(0)]*(len(poly)+1)
            for k,v in enumerate(poly):
                co[k]-=v*Q(j,i-j)
                co[k+1]+=v*Q(n,i-j)
            poly=co
        w.append(sum(t/(k+1) for k,t in enumerate(poly)))
    for k in range(n+1):
        assert sum(w[i]*Q(i,n)**k for i in range(n+1))==Q(1,k+1)
    return w
def moment_ratio(m=256,n=15):
    assert (m,n)==(256,15)
    assert 18*64**2*100**64*S < 271**64
    assert 2*18*79**2*100**78*10**25<271**78
    w=weights(n)
    v=[bounds(t.numerator,t.numerator,t.denominator) for t in w]
    A=B=I(0)
    for i in range(m):
        for j in range(n+1):
            a=i*n+j
            u=bounds(a,a,m*n)
            eu=1/eneg(u)
            x=pi*eu**4
            phi=I(0)
            for k in range(1,5):
                y=x*k*k
                if y.l>=64*S:
                    phi+=Box(0,1)
                else:
                    phi+=eu*y*(2*y-3)*eneg(y)
            A+=v[j]*phi
            B+=v[j]*phi*u**2/2
    err=ceil(80*16**16*S,m**16)
    A=A/m+Box(-err,err+1)
    B=B/m+Box(-err,err+1)
    ratio=B/A
    print("beta_1/beta_0",ratio)
    assert ratio.l*10**14>577624827885*S
    assert ratio.h*10**14<577624827886*S
if __name__=="__main__":
    baseline()
    test_J()
    check_integral()
    moment_ratio()
