"""Finite models G1-G5, G7. Python 3 and SymPy 1.14. No network or data files."""
from fractions import Fraction as Q
from math import comb, factorial
from itertools import permutations
import sympy as sp

if not __debug__:
    raise RuntimeError("Run without -O")


def models():
    u, x, s, t = sp.symbols("u x s t")
    d = [sp.Integer(1)]
    for j in range(4):
        d.append(sp.expand(u*x*(sp.diff(d[-1], x)-d[-1])-j*d[-1]))
    def W(r):
        return sp.factor((-1)**comb(r, 2)*sp.Matrix(r, r, lambda i,j:d[i+j]).det())
    p = x*u*(u-1)
    assert sp.expand(W(2)-p) == 0
    assert sp.expand(W(3)-p*p*(2*p+u-2)) == 0
    for r in range(2, 8):
        assert sp.Matrix(r,r,lambda i,j:(-1)**(i+j)).det() == 0
    for r in (2,3):
        counts=[0]*4
        axes=0
        for a in range(1,17):
            for b in range(-8,9):
                z=sp.Rational(a,4)+sp.I*sp.Rational(b,4)
                y=z*(z-1)
                v=(y if r==2 else y*y*(2*y+z-2)).expand()
                R,I=v.as_real_imag()
                if not R or not I: axes+=1
                else: counts[{(1,1):0,(-1,1):1,(-1,-1):2,(1,-1):3}
                             [int(sp.sign(R)),int(sp.sign(I))]]+=1
        print("G1/G4",r,counts,"axes (incl. zeros)",axes)
        assert (counts,axes)=={2:([75,45,45,75],32),3:([48,80,80,48],16)}[r]
    # At x=exp(pi), lambda=1+i the factor t^(-2) rotates by pi.
    rot=sp.exp(-2*sp.pi/(1+sp.I)).expand(complex=True)
    assert sp.simplify(rot*(1+sp.I)*sp.I-sp.exp(-sp.pi)*(1-sp.I))==0
    for n in (2,4,8):
        F=sp.prod(1+s/sp.Integer(j) for j in range(1,n+1))
        C=[n*(-1)**(j-1)*comb(n-1,j-1) for j in range(1,n+1)]
        assert sp.cancel(sum(c/(s+j) for j,c in enumerate(C,1))-1/F)==0
        assert all(sp.diff(F,s).subs(s,-j)*c==1 for j,c in enumerate(C,1))
        for b in (2,8):
            for coeff in [C,[1]*n]:
                h=[sum(sp.Rational(c*(-j)**k,b**j) for j,c in enumerate(coeff,1))
                   for k in range(2*n+1)]
                for r in range(1,n+2):
                    v=sp.Matrix(r,r,lambda i,j:h[i+j]).det()
                    if coeff==C: v*=(-1)**comb(r,2)
                    assert (v>0 if r<=n else v==0)
    print("G2: 68 determinants, simple poles")
    eps=sp.Rational(1,10**120)
    assert sp.cancel(sum(1/(s+2+z)**2 for z in [sp.I,-sp.I])/2
                     -((s+2)**2-1)/((s+2)**2+1)**2)==0
    def filt(g):
        return sp.simplify(sp.diff(g,t,2)-2*sp.diff(g,t)+g)
    assert sp.simplify(filt(eps*t*sp.cos(t))-2*eps*((t-1)*sp.sin(t)-sp.cos(t)))==0
    g=(t+1)*sp.sin(t)+2*sp.cos(t)
    assert sp.simplify(filt(g)-2*(sp.sin(t)-t*sp.cos(t)))==0
    h=s+2
    assert sp.cancel(1/(s+1)**2-2/(s+1)+2*h/(h*h+1)**2+(1+2*h)/(h*h+1)
                     -4/((s+1)**2*(h*h+1)**2))==0
    assert 300**300 > 2*10**120*factorial(300)
    print("G3: double conjugate poles, tiny coefficient and relative error")


# Real intervals [a/S,b/S], then complex rectangles. All division is outward.
S=10**90
def up(n,d): return -((-n)//d)
def real(q):
    z=Q(q)*S
    return (z.numerator//z.denominator,up(z.numerator,z.denominator))
def plus(a,b): return (a[0]+b[0],a[1]+b[1])
def neg(a): return (-a[1],-a[0])
def mul(a,b):
    v=[x*y for x in a for y in b]
    return (min(v)//S,up(max(v),S))
def div(a,k): return (a[0]//k, up(a[1],k))

class Box:
    def __init__(self,a,b=(0,0)):
        self.x=a if isinstance(a,tuple) else real(a)
        self.y=b if isinstance(b,tuple) else real(b)
    def __neg__(self): return Box(neg(self.x),neg(self.y))
    def __add__(self,z):
        if not isinstance(z,Box): z=Box(z)
        return Box(plus(self.x,z.x),plus(self.y,z.y))
    __radd__=__add__
    def __mul__(self,z):
        if not isinstance(z,Box): z=Box(z)
        return Box(plus(mul(self.x,z.x),neg(mul(self.y,z.y))),
                   plus(mul(self.x,z.y),mul(self.y,z.x)))
    __rmul__=__mul__
    def __pow__(self,n):
        if not n: return Box(1)
        h=self**(n//2)
        return h*h*self if n%2 else h*h
    def divide(self,k): return Box(div(self.x,k),div(self.y,k))
    def pad(self,d,complex_case):
        m=real(d)[1]
        return self+Box((-m,m),(-m,m) if complex_case else (0,0))

def pi_box():
    def atan(b,k):
        return sum(Q((-1)**j,(2*j+1)*b**(2*j+1)) for j in range(k))
    lo=16*atan(5,72)-4*atan(239,23)
    hi=16*atan(5,73)-4*atan(239,22)
    return Box((real(lo)[0],real(hi)[1]))

def polynomials():
    p=[0,-3,2]
    for _ in range(9):
        yield p
        p=[(4*j+1)*a-4*(p[j-1] if j else 0)
           for j,a in enumerate(p+[0])]

def theta(z):
    complex_case=z.y!=(0,0)
    assert z.x[0]>=3*S and sum(max(map(abs,a))**2 for a in (z.x,z.y))<=25*S*S
    h=E=Box(1)
    for k in range(1,205):
        h=(h*(-z)).divide(k)
        E=E+h
    E=E.pad(Q(2*5**205,factorial(205)), complex_case)
    # e^3 > 20. The tail from n=7 is bounded geometrically, ratio < 1/2.
    assert sum(Q(3**j,factorial(j)) for j in range(10))>20
    assert Q(8,7)**20/20**15<Q(1,2)
    d=[]
    for p in polynomials():
        a=Box(0)
        for n in range(1,7):
            v=Box(0)
            for c in reversed(p): v=v*(n*n*z)+c
            a=a+v*E**(n*n-1)
        tail=Q(2*sum(abs(c)*245**j for j,c in enumerate(p)),20**48)
        d.append(a.pad(tail,complex_case))
    for r in range(1,6):
        w=Box(0)
        for perm in permutations(range(r)):
            b=Box((-1)**(comb(r,2)+sum(a>b for i,a in enumerate(perm) for b in perm[i+1:])))
            for i,j in enumerate(perm): b=b*d[i+j]
            w=w+b
        yield w

def outer(a,k):
    # units 10^k
    unit=10**(90+k)
    return a[0]//unit,up(a[1],unit)

if __name__=="__main__":
    models()
    delta=10**70
    # Expected lower endpoints, units 10^k. Check both endpoints.
    exps=[-3,0,6,13,22]
    lows=[[(10336,0),(8003,0),(739,0),(619,0),(-2650,0)],
          [(20002,0),(31620,0),(6693,0),(22660,0),(237811,0)],
          [(17997,12998),(7394,37094),(-6168,5969),(-33797,-29973),(378153,-962695)]]
    square=Box((4*S-delta,4*S+delta),(S-delta,S+delta))
    for j,q in enumerate([pi_box(),Box(4),square]):
        for r,v in enumerate(theta(q),1):
            k=exps[r-1]
            a,b=lows[j][r-1]
            assert outer(v.x,k)==(a,a+1)
            assert outer(v.y,k)==(b,b+1 if j==2 else 0)
            print("G5/G7",j,r,k,outer(v.x,k),outer(v.y,k))
    for i,sign in [(3558321479,-1),(3558321480,1)]:
        q=Box(Q(i,10**9))
        r5=list(theta(q))[-1]
        assert (r5*sign).x[0]>0
        print("G5/G7 W5 at q =",Q(i,10**9),"sign",sign)
