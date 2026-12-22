import json
from mpmath import iv
from s03_direct_fft_9_8_gates import *
NN=1024; NS=10**50; SC=10**95
iv.dps=70
def ivf(q):return iv.mpf(q.numerator)/q.denominator
def rat(v):
 sg,m,e,_=v
 return F((-1)**sg*m)*(F(2)**e)
def bracket(v):
 a,z=(rat(x)*SC for x in v._mpi_)
 return [a.numerator//a.denominator,-(-z.numerator//z.denominator)]
def mk(x):return iv.mpf([ivf(F(x[0],NS)).a,ivf(F(x[1],NS)).b])
a=[None]*NN
with open("s03_direct_fft_9_8_samples.jsonl") as f:
 for l in f:
  j,r,i=json.loads(l)
  assert 0<=j<=NN//2 and a[j] is None
  if j in (0,NN//2):
   assert i[0]<=0<=i[1]
   a[j]=iv.mpc(mk(r),0)
  else:
   a[j]=iv.mpc(mk(r),mk(i))
   a[NN-j]=iv.mpc(mk(r),-mk(i))
assert all(z is not None for z in a)
for j in range(NN):
 i=int(f'{j:010b}'[::-1],2)
 if i>j:a[i],a[j]=a[j],a[i]
h=2
while h<=NN:
 W=[iv.mpc(iv.cos(-2*iv.pi*l/h),iv.sin(-2*iv.pi*l/h)) for l in range(h//2)]
 for i in range(0,NN,h):
  for j in range(h//2):
   u=a[i+j];v=a[i+j+h//2]*W[j]
   a[i+j]=u+v;a[i+j+h//2]=u-v
 h*=2
rho=RS/OUT
e=32*Ecell+tail+tail_theta
power=F(1);err_alias=F(10**27)*rho**NN/(1-rho**NN)
coef=[]
for k,v in enumerate(a):
 v=v/NN
 assert v.imag.a<=0<=v.imag.b
 error=ivf(e+err_alias).b
 c=iv.mpf([v.real.a-error,v.real.b+error])/ivf(power)
 coef.append(bracket(c))
 power*=RS;err_alias*=rho
with open("s03_direct_fft_9_8_jets.json","x") as f:json.dump(coef,f)
print('EXACT B_FULL JETS',len(coef),flush=True)
