from pathlib import Path
scrip=Path("s03_direct_fft_9_8_check_r3.py").read_text()
exec(compile(scrip[:scrip.index('Ngrid=1024')], "s03_direct_fft_9_8_check_r3.py", "exec"))
# Read the same true B and exact Y coefficient intervals as the exterior calculation.
from mpmath import iv as mpiv
mpiv.dps=65
NF=1024; RS2=F(77,500) # .154 < R_G=.157
TWO=mpiv.mpf(2)
def ivf(x):return mpiv.mpf(x.numerator)/x.denominator
E=mpiv.mpf(0)
def convert(z):return mpiv.mpf([ivf(F(z.lo,SC)).a,ivf(F(z.hi,SC)).b])
def rat(t):
 a,b,e,_=t
 return F((-1)**a*b)*F(2)**e
def ends(x):
 return tuple(rat(v) for v in x._mpi_)
def absint(x):
 z,w=ends(x);return max(abs(z),abs(w))
def inflate(x,f):
 d=ivf(f).b
 return mpiv.mpf([x.a-d,x.b+d])
order=[int(f'{j:010b}'[::-1],2) for j in range(NF)]
tw={}
for sign in (-1,1):
 for h in (2,4,8,16,32,64,128,256,512,1024):
  tw[sign,h]=[mpiv.mpc(mpiv.cos(sign*TWO*mpiv.pi*k/h),mpiv.sin(sign*TWO*mpiv.pi*k/h)) for k in range(h//2)]
def fft(a,sign):
 a=[a[j] for j in order]; h=2
 while h<=NF:
  W=tw[sign,h]
  for i in range(0,NF,h):
   for j in range(h//2):
    u=a[i+j];v=a[i+j+h//2]*W[j]
    a[i+j]=u+v;a[i+j+h//2]=u-v
  h*=2
 return a
def values(raw,K0,j,M):
 f=[convert(raw[k].times(RS2**(k-j)*ff(k,j))) for k in range(j,K0+1)]
 f+= [E]*(NF-len(f))
 d=tail(M,OUT,RS2,K0+1,j)
 return [mpiv.mpc(inflate(a.real,d),inflate(a.imag,d)) for a in fft(f,1)]
Bv=[values(Bdata,KB,j,MB) for j in range(5)]
Yv=[values(Ymodel.c,KY,j,MY) for j in range(2,5)]
cg=[];aa=[];cc=[]
for b,b1,b2,b3,b4,y2,y3,y4 in zip(*(Bv+Yv)):
 b0=b1/b; b2n=b2/b;b3n=b3/b;b4n=b4/b
 L2=y2-b2n+b0*b0
 L3=y3-b3n+3*b0*b2n-2*b0**3
 L4=y4-b4n+4*b3n*b0+3*b2n**2-12*b2n*b0*b0+6*b0**4
 A0=L3/L2
 G0=L4/L2-A0*A0
 cg.append(G0);aa.append(A0);cc.append(L2)
print('All interval jet ratios on inner circle',flush=True)
LB=F(89,100); LC=F(7000); GG=F(5300) # prior successful exact exterior winding and bounds
MC=YG[0]+BG[2]/LB+(BG[1]/LB)**2
b0,b1,b2,b3=[Bdata[i]*factorial(i) for i in range(4)]
y2,y3=[Ymodel.c[i]*factorial(i) for i in (2,3)]
z1=b1/b0; z2=b2/b0; z3=b3/b0
c0=y2-z2+z1*z1
a0=(y3-z3+3*z1*z2-2*z1*z1*z1)/c0
assert -8*SC<a0.lo<=a0.hi<8*SC
# A' = G, so integrate a straight segment from the disk center.
MA=8+R*GG
def coef(v,ext):
 a=fft(v,-1)
 rho=RS2/R
 e0=ext*rho**NF/(1-rho**NF)
 ans=[]
 for k,z in enumerate(a):
  z=z/NF
  assert z.imag.a<=0<=z.imag.b
  ans.append(ends(inflate(z.real,e0)))
  e0*=rho
 return ans
GJ=coef(cg,GG); AJ=coef(aa,MA); CJ=coef(cc,MC)
A=F(1,32);H=F(61,1000);WZ=F(25,4);s=A+H;r=A+2*H
assert C-A==F(9,8) and C+A==F(19,16) and r<RS2<R
assert all(WZ**(2*j)>=factorial(j) for j in range(100))
U=10**17
def round_up(v):return F(ceil(v*U),U)
def round_down(v):return F(floor(v*U),U)
def env(z):return max(abs(z[0]),abs(z[1]))
def W(j):
 return RS2**2*((r/RS2)**(j+2)-2*(s/RS2)**(j+2)+(A/RS2)**(j+2))/F((j+1)*(j+2))
Dshort=sum(round_up(env(g)*W(j)) for j,g in enumerate(GJ))
Dtail=H**2*GG*(r/R)**NF/(1-r/R)
print('MIXED for full B via direct G jets',float(Dshort),float(Dtail),flush=True)
assert Dshort+Dtail<F(1,18) and exp_hi(WZ**2/F(4*17))<2
def absvar(jets,z,ext,n=150):
 error=ext*(z/R)**n/(1-z/R)
 return sum(round_up(env(v)*(z/RS2)**j) for j,v in enumerate(jets[1:n],1))+error
def signed_left(jets,ext,n=150):
 error=ext*(A/R)**n/(1-A/R)
 terms=[sorted((a*(-A/RS2)**j,b*(-A/RS2)**j)) for j,(a,b) in enumerate(jets[:n])]
 return sum(round_down(a) for a,b in terms)-error,sum(round_up(b) for a,b in terms)+error
cmin=CJ[0][0]-absvar(CJ,A,MC); assert cmin>0
cleft,_=signed_left(CJ,MC);al,ah=signed_left(AJ,MA)
av=absvar(AJ,A,MA);amin=AJ[0][0]-av;amax=AJ[0][1]+av
GS=env(GJ[0])+absvar(GJ,s,GG)
print('INVERSE inputs',*[float(x) for x in (cmin,cleft,al,ah,amin,amax,GS)],flush=True)
assert amin>0 and GS<amin**2/2
root=F(isqrt(floor(cleft*10**12)),10**6)
def up(x):return F(ceil(x*10**8),10**8)
def down(x):return F(floor(x*10**8),10**8)
ah,al,amax,GS=up(ah),down(al),up(amax),up(GS)
def logup(x,n=65):
 assert 0<=x<1
 return sum(x**k/F(k) for k in range(1,n+1))+x**(n+1)/(F(n+1)*(1-x))
rate=ah*WZ/root; fl=logup(rate)/al
ex=exp_hi(amax*H+GS*H**2/2)
omega=GS*H**3*ex/6; omegad=GS*H**2*ex/2
rate+=amax*omega
assert rate<1 and fl+omega/(1-rate)<H and omegad/(1-rate)<1
print('CERTIFIED FULL B CARD [9/8,19/16]',float(fl+omega/(1-rate)),float(omegad/(1-rate)),flush=True)
