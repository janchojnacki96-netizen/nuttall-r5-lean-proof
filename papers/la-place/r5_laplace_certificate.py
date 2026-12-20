#!/usr/bin/env python3
"""Exact integer interval replay for signed Hankel minors of I Phi, ranks 1..5.
No third-party dependencies. See comments and accompanying derivation.
"""
from fractions import Fraction as F
from math import comb

S=1<<90
class IV:
    __slots__=('lo','hi')
    def __init__(self,a=0,b=None,raw=False):
        if raw: self.lo,self.hi=a,b; return
        if isinstance(a,IV) and b is None: self.lo,self.hi=a.lo,a.hi; return
        a=F(a); b=a if b is None else F(b)
        self.lo=a.numerator*S//a.denominator
        self.hi=-((-b.numerator*S)//b.denominator)
        assert self.lo<=self.hi
    def __add__(self,b):
        b=IV(b); return IV(self.lo+b.lo,self.hi+b.hi,True)
    __radd__=__add__
    def __neg__(self): return IV(-self.hi,-self.lo,True)
    def __sub__(self,b):return self+-IV(b)
    def __rsub__(self,b):return IV(b)+-self
    def __mul__(self,b):
        b=IV(b); v=[self.lo*b.lo,self.lo*b.hi,self.hi*b.lo,self.hi*b.hi]
        return IV(min(v)//S,-((-max(v))//S),True)
    __rmul__=__mul__
    def __truediv__(self,b):
        b=IV(b); assert b.lo*b.hi>0
        rec=IV(S*S//b.hi,-((-S*S)//b.lo),True)
        return self*rec
    def __rtruediv__(self,b):return IV(b)/self
    def __pow__(self,k):
        assert k>=0
        if k==0:return IV(1)
        if k==1:return self
        if k%2:return self*(self**(k-1))
        # exact range of square of interval, then recursion
        a,b=self.lo,self.hi
        low=0 if a<=0<=b else min(a*a,b*b)
        v=IV(low//S,-((-max(a*a,b*b))//S),True)
        return v**(k//2)
    def __repr__(self):return f'[{self.lo/S:.12g},{self.hi/S:.12g}]'

def expminus_point(a):
    # a is a nonnegative fixed-point endpoint. Reduce to [0,1].
    assert a>=0
    j=max(0,a.bit_length()-S.bit_length()+1)
    x=IV(a,a,True)/(1<<j)
    assert x.hi<=S
    term=IV(1); total=IV(1)
    for k in range(1,25):
        term=term*x/k
        total=total+term if k%2==0 else total-term
    # alternating series: partial sum through 24 upper, through 25 lower
    lower=total-term*x/25
    ans=IV(max(0,lower.lo),total.hi,True)
    return ans**(1<<j)

def expminus(x):
    assert x.lo>=0
    return IV(expminus_point(x.hi).lo,expminus_point(x.lo).hi,True)

def add(a,b):
    c=a.copy()
    for k,v in b.items():c[k]=c.get(k,F(0))+v
    return {k:v for k,v in c.items() if v}
def mul(a,b):
    c={}
    for j,v in a.items():
        for k,w in b.items():c[j+k]=c.get(j+k,F(0))+v*w
    return {k:v for k,v in c.items() if v}
def scale(a,c):return {k:v*c for k,v in a.items() if v*c}
def ppow(a,k):
    p={0:F(1)}
    for _ in range(k):p=mul(p,a)
    return p

def evaluate(poly,x):
    if not poly:return IV(0)
    low=min(poly); high=max(poly)
    q=IV(0)
    for i in range(high,low-1,-1):q=q*x+poly.get(i,0)
    if low<0:return q/(x**(-low))
    return q*x**low

# Psi_n^(j)/B_n = p_j(n^2 X), j>=1; B_n=e^t*x_n*exp(-x_n)/2.
p=[None,{0:F(6),1:F(-4)}]
for k in range(1,8):
    p.append(add(mul({0:F(5),1:F(-4)},p[k]),{j:4*j*v for j,v in p[k].items() if j}))
assert all(1+sum(F(comb(k,j),4**j)*sum(abs(v) for v in p[j].values()) for j in range(1,k+1))<=142500 for k in range(9))

def falling(L):
    a=F(1)
    for l in range(L):a*=F(1,4)-l
    return a

def build(n,L):
    # y=1/sqrt(X). q_k = y^(-k) P_k(y^2).
    # p0 truncated from R(x)=integral exp(-v)(1+v/x)^(1/4) dv.
    b=[{0:F(1),**{l+1:-falling(l)/ (4*n**(2*l+2)) for l in range(L)}}]
    for j in range(1,9):
        b.append({j-h:v*F(n**(2*h),4**j) for h,v in p[j].items()})
    a={0:F(1),1:F(-5,4)}
    pol=[]
    for k in range(9):
        P={}
        for j in range(k+1):P=add(P,scale(mul(ppow(a,k-j),b[j]),comb(k,j)))
        pol.append({2*h-k:v for h,v in P.items()})
    return pol

# Tail: X>=16; compact: X>=3 (verified below), n=1..4.
# Sum n>=N bound: 2*142500*X0^4*N^18*exp(-(N^2-1)*X0).
# e^3>20 follows by summing its Taylor terms through degree 8.
assert sum(F(3**k,1) / __import__('math').factorial(k) for k in range(9))>20
TAIL=F(1,100000); COMPACT=F(1,10**11)
assert F(2*142500*16**4*2**18,20**16)<TAIL
assert F(2*142500*3**4*5**18,20**24)<COMPACT
# Ratio between consecutive majorant terms <= ((N+1)/N)^18 exp(-(2N+1)X0).
assert F(3,2)**18 / 20**26 < F(1,2)  # X0=16, (2N+1)X0=80>=78
assert F(6,5)**18 / 20**11 < F(1,2)

LTAIL=12; LCOMPACT=5
POLT=build(1,LTAIL)
POLC=[build(n,LCOMPACT) for n in range(1,5)]
assert all(min(q)>=0 for q in POLT+POLC[0])

# A unit lower triangular Hermite congruence for the alternating Gaussian moments.
HERM=[{0:1},{1:1},{0:1,2:1},{1:3,3:1},{0:3,2:6,4:1}]
C=[[{} for j in range(5)] for i in range(5)]
for i in range(5):
    for j in range(i,5): C[i][j]=mul(HERM[i],HERM[j])

def conjugate(pol):
    A=[[None for j in range(5)] for i in range(5)]
    for i in range(5):
        for j in range(i,5):
            v={}
            for k,a in C[i][j].items():v=add(v,scale(pol[k],a))
            A[i][j]=v
    return A
CT=conjugate(POLT); CC=[conjugate(p) for p in POLC]

def enclosure(a,b,tail):
    y=IV(a,b); v=y*y; L=LTAIL if tail else LCOMPACT
    g=1-F(5,4)*v
    assert g.lo>=0 and g.hi<=S
    A=[[IV(0) for j in range(5)] for i in range(5)]
    for n in range(1,2 if tail else 5):
        w=IV(1) if n==1 else n*n*expminus((n*n-1)/v)
        pol=CT if tail else CC[n-1]
        errors=[abs(falling(L))/(4*n**(2*L+2))*y**(2*L+2-k)*g**k for k in range(9)]
        for i in range(5):
            for j in range(i,5):
                e=sum(a*errors[k] for k,a in C[i][j].items())
                signed_error=IV(0,e.hi,True) if falling(L)<0 else IV(-e.hi,0,True)
                A[i][j]+=w*(evaluate(pol[i][j],y)+signed_error)
    for i in range(5):
        for j in range(i,5):
            e=(TAIL if tail else COMPACT)*sum(C[i][j].values())
            A[i][j]+=IV(-e,e)
    return A

def pivots(A):
    piv=[]
    for k in range(5):
        p=A[k][k]; z=p if k%2==0 else -p
        if z.lo<=0:return None
        piv.append(z.lo)
        for i in range(k+1,5):
            for j in range(i,5):
                A[i][j]=A[i][j]-A[k][i]*A[k][j]/p
    return piv

def certify(a,b,tail):
    todo=[(a,b,0)]; count=0; depth=0; lows=[None]*5
    while todo:
        a,b,d=todo.pop(); r=pivots(enclosure(a,b,tail))
        if r is None:
            assert d<22,(a,b,tail,enclosure(a,b,tail))
            mid=(a+b)/2; todo.extend([(a,mid,d+1),(mid,b,d+1)])
        else:
            count+=1;depth=max(depth,d)
            lows=[p if q is None else min(p,q) for p,q in zip(r,lows)]
    # Integer lower bounds rounded down to millionths, for display.
    return count,depth,[v*1000000//S for v in lows]

def negative_witness():
    # X=(25/14)^2, so t=log(X/pi)/4 > 0 (pi < 22/7 < X).
    y=IV(F(14,25)); v=y*y
    assert F(25,14)**2>F(22,7)
    p9=add(mul({0:F(5),1:F(-4)},p[-1]),{j:4*j*a for j,a in p[-1].items() if j})
    pp=p+[p9]
    assert all(sum(F(comb(k,j),4**(j+1))*sum(abs(a) for a in pp[j+1].values()) for j in range(k+1))<=1000000 for k in range(9))
    # For Phi, use normalization 4X B and shift c'=4X-9.
    # The omitted n>=5 are bounded by 2*10^6*3^4*5^20*exp(-72).
    assert F(2*1000000*3**4*5**20,20**24)<F(1,10**9)
    assert F(6,5)**20/20**11<F(1,2)
    a={0:F(1),1:F(-9,4)}
    q=[IV(0) for _ in range(9)]
    for n in range(1,5):
        w=IV(1) if n==1 else n*n*expminus((n*n-1)/v)
        b=[{j+1-h:-val*F(n**(2*h),4**(j+1)) for h,val in pp[j+1].items()} for j in range(9)]
        for k in range(9):
            P={}
            for j in range(k+1):P=add(P,scale(mul(ppow(a,k-j),b[j]),comb(k,j)))
            q[k]+=w*evaluate({2*h-k:val for h,val in P.items()},y)
    q=[a+IV(-F(1,10**9),F(1,10**9)) for a in q]
    from itertools import permutations
    d=IV(0)
    for perm in permutations(range(5)):
        term=IV(1)
        for j,k in enumerate(perm):term*=q[j+k]
        inv=sum(perm[j]>perm[k] for j in range(5) for k in range(j+1,5))
        d=d-term if inv%2 else d+term
    assert d.hi<0
    return (d.lo*1000//S,-((-d.hi*1000)//S))

if __name__=='__main__':
    # pi > 3.14 > (200/113)^2, and (113/200)^2<1/3.
    assert F(157,50)>F(200,113)**2>3
    print('tail',certify(F(0),F(1,4),True),flush=True)
    print('compact',certify(F(1,4),F(113,200),False),flush=True)
    print('m=0 normalized W5 interval in thousandths',negative_witness(),flush=True)
