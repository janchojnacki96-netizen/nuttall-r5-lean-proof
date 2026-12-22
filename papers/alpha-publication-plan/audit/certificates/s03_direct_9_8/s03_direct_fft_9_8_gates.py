from fractions import Fraction as F
from math import factorial as fac
C=F(37,32); OUT=F(9,50); RS=F(4,25); RG=F(157,1000)
D=F(180); theta=F(27,100); eps=F(37,100); b=1-eps; Y=640; ng=80; cell=20
def elo(x,N=180):
 x=F(x)
 assert x>=0
 t=s=F(1)
 for n in range(1,N):t*=x/n;s+=t
 return s
def ehi(x,N=180):
 assert 0<=x<N+1
 return elo(x,N)+x**N/F(fac(N))/(1-x/F(N+1))
def coslo(x):return 1-x*x/2+x**4/24-x**6/720
a=C-OUT; ar=C-F(7,50)
# |X| increases from the real leftmost point on each disk as in the previous card.
assert F(988,1000)**2<a and F(1008,1000)**2<ar and F(7,6)**2>C+OUT
assert F(3,2)*F(988,1000)>F(3,4)*OUT/F(988,1000)
xleft=F(31415,10000)*elo(4*a*F(988,1000))
xright=F(31415,10000)*elo(4*(ar*F(1008,1000)-F(3,8)*OUT**2/F(1008,1000)))
angX=7*OUT;angtheta=F(3,2)*OUT/a
assert F(114,1000)**2>OUT**2-F(7,50)**2
assert 1/(4*a*F(988,1000))<theta
assert angX+angtheta<F(157,100) # below pi/2
assert xleft>145 and xright>D
assert xleft**2+F(119,2)**2+119*xleft*coslo(7*F(114,1000)+theta/3)>D*D
assert (F(1,2)+theta/6)*119/D<eps
assert xleft*coslo(angX)>44
# Re w >= 0 and Re(theta log(1+w))>=0 for Y>=0.
# Full norm of first term over OUT, using |Q| <= (1+2Y/D)^2 exp(eps Y).
outer=b**(-120)*(1+4*120/(D*b)+4*120*121/(D**2*b*b))
assert outer<10**27
# Re w>=-35/D on the Y tube. Use the straight-line log comparison at any real Y.
d=35/D; assert d<1 and theta*d/(1-d)<F(7,100)
# Both F factors and all amplitude excluding exp(119*kappa*w):
# C <=(1-0.07)^(-1/3) (1+(Y+35)/D)^(1/4)
#                 (1+(51/50)*(Y+35)/D).
assert 1/(1-F(3,2)/xleft)<F(51,50)
qamp=F(100,93)*(1+(Y+35)/D)*(1+F(51,50)*(Y+35)/D)
qamp*=(1-d)**(-119)*F(100,93)**40
# For u=Re Y>=0, |Y|-u<=35, with e^eps |Im| from exp(119*kappa*w).
# For u<0, u>=-35 and |Y|<=70; use the same larger bound 70 b and 35 eps.
comb=qamp*b**(-119)
assert comb*ehi(70*b+35*eps)<F(11,4)**169
assert qamp*F(50)**119/F(fac(119))*ehi(35+70*eps)<F(11,4)**169
M=F(11,4)**169
Ecell=M*cell*F(fac(ng)**4,(2*ng+1)*fac(2*ng)**2)*F(cell,25)**(2*ng)
# Upper tail gamma via exact incomplete gamma polynomial.
s=F(0)
for j,c in enumerate([F(1),4/D,4/D**2]):
  s+=c*F(fac(119+j),fac(119))*b**(-120-j)*sum((b*Y)**k/F(fac(k)) for k in range(120+j))
tail=s/elo(b*Y,1200)
print('min X cards',float(xleft),float(xright),'M outer',float(outer),'GL total',float(32*Ecell),'gamma tail',float(tail),flush=True)
assert 32*Ecell< F(1,10**30) and tail<F(1,10**35)
# Uniform n>=2 contribution in absolute normalized B. D_n>=n^2 |X|;
# |D_1/D_n|<=n^(-2)(1+119 |kappa|/|X|).
tail_theta=2*(1+119*(F(1,2)+theta/6)/xleft)**120*outer*(F(1,2)**236*(1+F(2,235)))/elo(132)
assert tail_theta<F(1,10**75)
