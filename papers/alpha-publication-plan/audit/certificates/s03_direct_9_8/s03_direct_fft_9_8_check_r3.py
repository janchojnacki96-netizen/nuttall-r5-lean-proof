from s03_direct_fft_9_8_gates import *
import json
import sys
from fractions import Fraction as F
from math import factorial, isqrt
sys.set_int_max_str_digits(0)
K=390;SC=10**95
Z=F(0);O=F(1)
class I:
    def __init__(self,a,b=None,raw=False):
        if raw:self.lo,self.hi=a,b
        else:
            a=F(a);b=a if b is None else F(b)
            self.lo=a.numerator*SC//a.denominator
            self.hi=-(-b.numerator*SC//b.denominator)
    def __add__(a,b):
        b=iv(b);return I(a.lo+b.lo,a.hi+b.hi,True)
    __radd__=__add__
    def __neg__(a):return I(-a.hi,-a.lo,True)
    def __sub__(a,b):return a+-iv(b)
    def __rsub__(a,b):return iv(b)+-a
    def __mul__(a,b):
        b=iv(b);p=(a.lo*b.lo,a.lo*b.hi,a.hi*b.lo,a.hi*b.hi)
        return I(min(p)//SC,-(-max(p)//SC),True)
    __rmul__=__mul__
    def inv(a):
        assert a.lo>0 or a.hi<0
        if a.hi<0:return -(-a).inv()
        return I(SC**2//a.hi,-(-SC**2//a.lo),True)
    def __truediv__(a,b):return a*iv(b).inv()
    def __rtruediv__(a,b):return iv(b)*a.inv()
    def times(a,r):
        r=F(r);p=r.numerator;d=r.denominator
        if p>=0:return I(a.lo*p//d,-(-a.hi*p//d),True)
        return I(a.hi*p//d,-(-a.lo*p//d),True)

def iv(z):return z if isinstance(z,I) else I(z)

class PS:
    def __init__(self,z):
        if isinstance(z,PS):self.c=z.c[:]
        elif isinstance(z,list):self.c=([iv(v) for v in z]+[I(0)]*max(0,K+1-len(z)))[:K+1]
        else:self.c=[iv(z)]+[I(0)]*K
    def __add__(a,b):
        b=PS(b);return PS([a.c[n]+b.c[n] for n in range(K+1)])
    __radd__=__add__
    def __neg__(a):return PS([-v for v in a.c])
    def __sub__(a,b):return a+-PS(b)
    def __rsub__(a,b):return PS(b)+-a
    def __mul__(a,b):
        b=PS(b);o=[]
        for n in range(K+1):
            v=I(0)
            for k in range(n+1):
                x,y=a.c[k],b.c[n-k]
                if (x.lo==x.hi==0 or y.lo==y.hi==0):continue
                v=v+x*y
            o.append(v)
        return PS(o)
    __rmul__=__mul__
    def div(a,b):return a*PS(b).inv()
    def inv(a):
        o=[a.c[0].inv()]
        for n in range(1,K+1):
            v=I(0)
            for k in range(1,n+1):v=v+a.c[k]*o[n-k]
            o.append(-v*o[0])
        return PS(o)
    def __truediv__(a,b):return a*PS(b).inv()
    def __rtruediv__(a,b):return PS(b)*a.inv()
    def times(a,r):return PS([v.times(r) for v in a.c])
    def exp0(a):
        assert a.c[0].lo==a.c[0].hi==0
        o=[I(1)]
        for n in range(1,K+1):
            v=I(0)
            for k in range(1,n+1):v=v+a.c[k].times(k)*o[n-k]
            o.append(v.times(F(1,n)))
        return PS(o)
    def log0(a):
        o=[I(0)];inv0=a.c[0].inv()
        for n in range(1,K+1):
            v=a.c[n].times(n)
            for k in range(1,n):v=v-o[k].times(k)*a.c[n-k]
            o.append(v.times(F(1,n))*inv0)
        return PS(o)
    def der(a,n=1):
        v=a.c[:]
        for _ in range(n):v=[v[i+1].times(i+1) for i in range(K)]+[I(0)]
        return PS(v)

def atan(n,d):return sum((F((-1)**k,(2*k+1)*d**(2*k+1)) for k in range(n)),Z)
pi_lo=16*atan(62,5)-4*atan(63,239)
pi_hi=16*atan(63,5)-4*atan(62,239)

def build_Y(center):
    base=isqrt(center.numerator*SC*SC//center.denominator)
    sq=I(base,base+1,True)
    sqcoeff=[sq];c=O
    for n in range(1,K+1):
        c*= (F(1,2)-(n-1))/n/center
        sqcoeff.append(sq.times(c))
    T=PS([I(center),I(1)])
    u=T*PS(sqcoeff)
    v= sq.times(center*4)
    term=I(1);ss=I(1)
    for n in range(1,185):term=(term*v).times(F(1,n));ss=ss+term
    term185=(term*v).times(F(1,185))
    exp_tail=term185/(1-v/I(186))
    x0=I(pi_lo,pi_hi)*I(ss.lo,ss.hi+exp_tail.hi,True)
    x=PS(x0)*PS([I(0)]+[c.times(4) for c in u.c[1:]]).exp0()
    theta=1/(u.times(4));kappa=PS(F(1,2))+theta.times(F(1,6))
    H=2/(2-3/x);q=1/(x+119*kappa)
    return x+471*u+60*T.log0()-(1-3/(2*x)).log0()+120*(1+119*kappa/x).log0()
from math import comb, prod
def get(z):return F(max(abs(z.lo),abs(z.hi)),SC)
def l1der(z,order,r,known_upto):
 z=z.der(order)
 return sum(get(z.c[n])*r**n for n in range(known_upto+1))
def ff(n,k):return prod(range(n-k+1,n+1)) if k else 1
def tail(M,R,r,start,j):
 q=r/R;N=start
 assert q<1 and N>=j
 return M/R**j*sum(F(comb(j,k)*factorial(k)*ff(N,j-k))*q**(N-j+k)/(1-q)**(k+1) for k in range(j+1))
def bound_deg(z,j,RR,M,outer,degree):
 return l1der(z,j,RR,degree-j)+tail(M,outer,RR,degree+1,j)
def exp_hi(y,N=100):
 assert 0<=y and y<N+1
 sm=sum(y**n/F(factorial(n)) for n in range(N))
 return sm+(y**N/F(factorial(N)))/(1-y/F(N+1))

def floor(v):return v.numerator//v.denominator
def ceil(v):return -floor(-v)
def bloat(z,delta):
    n=ceil(delta*SC); return I(z.lo-n,z.hi+n,True)
def lo(z):return z.lo if z.lo>0 else (-z.hi if z.hi<0 else 0)
def normlo(z):return F(isqrt(lo(z[0])**2+lo(z[1])**2),SC)
def normhi(z):return F(isqrt(max(abs(z[0].lo),abs(z[0].hi))**2+max(abs(z[1].lo),abs(z[1].hi))**2)+1,SC)
def add(a,b):return a[0]+b[0],a[1]+b[1]
def sub(a,b):return a[0]-b[0],a[1]-b[1]
def mul(a,b):return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def scale(a,k):return a[0]*k,a[1]*k
def ev(v,powers):
    # Estrin rather than interval Horner: logarithmic wrapping depth.
    v=[(z,I(0)) for z in v]
    for hp in powers:
        if len(v)==1:return v[0]
        q=[add(v[k],mul(hp,v[k+1])) for k in range(0,len(v)-1,2)]
        if len(v)%2:q.append(v[-1])
        v=q
    assert len(v)==1
    return v[0]
def num(b,y):
    b0,b1,b2,b3,b4=b;y2,y3,y4=y
    b00=mul(b0,b0)
    b01=mul(b0,b1)
    b11=mul(b1,b1)
    b02=mul(b0,b2)
    n=sub(add(mul(y2,b00),b11),b02)
    np=add(add(mul(y3,b00),scale(mul(y2,b01),2)),sub(mul(b1,b2),mul(b0,b3)))
    npp=add(add(mul(y4,b00),scale(mul(y3,b01),4)),add(scale(mul(y2,add(b11,b02)),2),sub(mul(b2,b2),mul(b0,b4))))
    return n,np,npp
def winding(points,tag):
    k=0
    for j,(x1,y1) in enumerate(points):
        x2,y2=points[(j+1)%len(points)]
        assert lo(y1)>0 and lo(y2)>0, (tag,j,'ambiguous node')
        if (y1.lo>0)==(y2.lo>0):continue
        a=-y1/(y2-y1);xc=x1+a*(x2-x1)
        assert lo(xc)>0,(tag,j,'ambiguous ray')
        if xc.lo>0:k+=1 if y1.hi<0 else -1
    assert k==0,(tag,k)
    print('winding',tag,k,flush=True)
def hull(u,v):return tuple(I(min(a.lo,b.lo),max(a.hi,b.hi),True) for a,b in zip(u,v))
def turn(pairs,tag):
    winding([p for p,a in pairs],tag)
    for j,(p,a) in enumerate(pairs):
        pp,aa=pairs[(j+1)%len(pairs)]
        assert normlo(hull(a,aa))>0,(tag,j,'homotopy hull')
R=RG; MB=F(10**27); MY=F(10000); KB=860; KY=K
# Y = X + 471u + 60 log(T) − log(1−3/(2X)) + 120 log(1+119κ/X), up to a constant.
assert (C+OUT)**3<F(7,4)**2 and 4*exp_hi(F(7))<5000
v=119*(F(1,2)+theta/6)/xleft
assert 471*2+120*2*v/(1-v)+125<5000
Ymodel=build_Y(C)
raw=json.load(open("s03_direct_fft_9_8_jets.json"))
assert len(raw)==1024
Bdata=[I(a,b,True) for a,b in raw[:KB+1]]
# Weighted polynomial in ζ=(T−C)/R; separate derivative weights.
def prep(raw,j,K0,M):
    pol=tuple(raw[k].times(R**(k-j)*ff(k,j)) for k in range(j,K0+1))
    e0=tail(M,OUT,R,K0+1,j)
    return pol,e0
Bset=[prep(Bdata,j,KB,MB) for j in range(7)]
Yset=[prep(Ymodel.c,j,KY,MY) for j in range(2,7)]
def ma(pol):return sum(F(max(abs(z.lo),abs(z.hi)),SC) for z in pol)
BG=[ma(p)+e for p,e in Bset];YG=[ma(p)+e for p,e in Yset]
print('B envelopes',*[float(x) for x in BG],flush=True)
print('Y envelopes',*[float(x) for x in YG],flush=True)
def vals(pre,premax,h):
  centers=[]
  powers=[h]
  for _ in range(10):powers.append(mul(powers[-1],powers[-1]))
  for pol,e in pre[:6]:
   v=ev(pol,powers);centers.append(tuple(bloat(x,e) for x in v))
  arcs=[]
  for j in range(len(pre)-2):
   rad=R/Ngrid
   err=min(premax[j+1]*rad,normhi(centers[j+1])*rad+premax[j+2]*rad*rad/2)
   arcs.append(tuple(bloat(x,err) for x in centers[j]))
  return centers,arcs
def div(a,b):
    re,im=b
    # Interval squares evaluated by modulus bounds, not by dependency-sensitive products.
    denom=I(normlo(b)**2,normhi(b)**2)
    assert denom.lo>0
    c=mul(a,(re,-im))
    return c[0]/denom,c[1]/denom
Ngrid=1024
Bp=[];Np=[];LB=F(10**9);LC=F(10**9); GG=Z
for sign in (1,-1):
 for i in range(-Ngrid,Ngrid):
  v=F(2*i+1,2*Ngrid); z=(I(sign*(1-v*v)/(1+v*v)),I(sign*2*v/(1+v*v)))
  bc,ba=vals(Bset,BG,z);yc,ya=vals(Yset,YG,z)
  nc,npc,nppc=num(bc[:5],yc[:3]); nr,npr,npp=num(ba,ya)
  dr=R/Ngrid
  n=tuple(bloat(z,dr*normhi(npc)+dr**2*normhi(npp)/2) for z in nc)
  np=tuple(bloat(z,dr*normhi(npp)) for z in npc)
  bl=normlo(ba[0]); nl=normlo(n); assert bl>0 and nl>0,(sign,i,float(bl),float(nl))
  cmin=nl/normhi(ba[0])**2
  p=div(ba[1],ba[0]);q=div(np,n)
  g=sub(sub(div(npp,n),mul(q,q)),scale(sub(div(ba[2],ba[0]),mul(p,p)),2))
  LB=min(LB,bl);LC=min(LC,cmin);GG=max(GG,normhi(g))
  Bp.append((bc[0],ba[0]));Np.append((nc,n))
 print('arc half',sign,float(LB),float(LC),float(GG),flush=True)
turn(Bp,'B exact')
turn(Np,'N exact')
assert LB>F(89,100);assert LC>7000;assert GG<5300
print('Exterior certificate for the entire direct B disc',float(LC),float(GG),flush=True)
