from s03_direct_fft_9_8_gates import *
import os, json, sys, time
from math import factorial
from mpmath import iv,mp
from scipy.special import roots_legendre
import numpy as np
mp.dps=95;iv.dps=60
N=80
FSC=10**65

def legendre_fr(n,x):
 p0=F(1);p1=x
 for k in range(1,n):
  p2=((2*k+1)*x*p1-k*p0)/(k+1)
  p0,p1=p1,p2
 return p1

def legendre_iv(n,x):
 p0=iv.mpf(1);p1=x
 for k in range(1,n):
  p2=((2*k+1)*x*p1-k*p0)/(k+1)
  p0,p1=p1,p2
 return p1

def fr_decimal(z):
 assert FSC%z.denominator==0
 z=int(z.numerator*(FSC//z.denominator))
 sign='-' if z<0 else ''
 z=abs(z)
 return sign+str(z//FSC)+'.'+str(z%FSC).zfill(65)

starts,_=roots_legendre(N)
roots=[]
brackets=[]
now=time.monotonic()
for i,t in enumerate(starts):
 a=mp.findroot(lambda x: mp.legendre(N,x),(mp.mpf(str(t))-mp.mpf('.000001'),mp.mpf(str(t))+mp.mpf('.000001')))
 cen=int(mp.floor(a*FSC))
 lo=F(cen-2,FSC); hi=F(cen+3,FSC)
 brackets.append((lo,hi))
 assert legendre_fr(N,lo)*legendre_fr(N,hi)<0
 b=iv.mpf([fr_decimal(lo),fr_decimal(hi)])
 pp=legendre_iv(N-1,b)
 w=2*(1-b*b)/(N*N*pp*pp)
 assert w.a>0
 roots.append((b,w))
assert len(brackets)==N and -1<brackets[0][0] and brackets[-1][1]<1
assert all(x[1]<y[0] for x,y in zip(brackets,brackets[1:]))
print('ROOTS DONE',time.monotonic()-now,flush=True)
weightsum=sum(w for b,w in roots)
assert weightsum.a<2 and weightsum.b>2
fact=iv.mpf(factorial(119))
def ivfrac(q):return iv.mpf(q.numerator)/q.denominator
nodes=[]
for cellid in range(32):
  for z,w in roots:
    v=20*cellid+10+10*z
    nodes.append((v,10*w*v**119*iv.exp(-v)/fact))
def gl(T):
  u=T**(iv.mpf(3)/2); x=iv.pi*iv.exp(4*u)
  th=1/(4*u); ka=iv.mpf(1)/2+th/6
  ha=1/(1-iv.mpf(3)/(2*x)); q=1/(x+119*ka)
  res=iv.mpc(0)
  for v,wt in nodes:
    w=q*v; l=iv.ln(1+w); aa=th*l
    J=3*(iv.exp(iv.mpf(2)/3*iv.ln(1+aa))-1)/(2*aa)
    res+=wt*(1+aa)**(-iv.mpf(1)/3)*(1+w)**(iv.mpf(1)/4)*(1+ha*w)*(l/w*J)**119*iv.exp(119*ka*w)
  return res
S=10**50
def rat(v):
  sg,m,e,_=v
  return F((-1)**sg*m)*(F(2)**e)
def enc(v):
  a,b=(rat(x)*S for x in v._mpi_)
  return [a.numerator//a.denominator,-(-b.numerator//b.denominator)]
out=os.environ.get("S03_OUT","s03_direct_fft_9_8_samples.jsonl")
NF=1024; c,r=ivfrac(C),ivfrac(RS)
start=int(sys.argv[1]) if len(sys.argv)>1 else 0
stop=int(sys.argv[2]) if len(sys.argv)>2 else NF//2+1
with open(out,"x") as fp:
  for j in range(start,stop):
    th=2*iv.pi*j/NF
    T=iv.mpc(c+r*iv.cos(th),r*iv.sin(th))
    X=gl(T)
    fp.write(json.dumps([j,enc(X.real),enc(X.imag)])+"\n"); fp.flush()
    if j%16==0:print("sample",j,flush=True)
