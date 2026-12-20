"""Interval certificate for the scalar saddle of the actual first two Riemann poles.
Input intervals for gamma_j are outward-rounded from FLINT's published
128-bit isolation example (not a new independent zero computation).
No RHP estimates are certified by this script.
"""
import mpmath as mp
from mpmath import iv
mp.mp.dps=75; iv.dps=60
I,Z=iv.mpf,iv.mpc
r=lambda n,d=1:I(n)/I(d)
g1=I(['14.13472514173469379045725198','14.13472514173469379045725199'])
g2=I(['21.02203963877155499262847959','21.02203963877155499262847960'])
g3=I(['25.01085758014568876321379099','25.01085758014568876321379100'])
lam=(g2/g1)**2; third=(g3/g1)**2; delta=1-1/lam; C=1-delta**2
print('lambda',lam,'third',third)

def pars(k):
    a=iv.sqrt((k-2+2*iv.sqrt(k*k-k+1))/6); b=iv.sqrt(2-k+2*a*a)
    return a,b,b/(iv.sqrt(a*a+b*b)+a)

def Tval(x,y,a,b):
    d=x-a; DD=d**2+b**2-y**2
    R2=(DD+iv.sqrt(DD**2+4*d**2*y**2))/2
    if R2.a<=0:return None
    R=iv.sqrt(R2); return Z(R,d*y/R)

def P(k,a,b,w):return C*w**4+(2-k)*w**2+2*a*b*b*w+k*k/4

def dP(k,a,b,w):return 4*C*w**3+2*(2-k)*w+2*a*b*b

D=Z(I('-8.86'),I('6.75')) # approximate fixed complex preconditioner; verified below
# Propose centres using point arithmetic only.
lp=(mp.mpf('21.0220396387715549926284795939')/mp.mpf('14.1347251417346937904572519836'))**2
cp=1-(1-1/lp)**2

def center(kk):
    k=mp.mpf(kk); a=mp.sqrt((k-2+2*mp.sqrt(k*k-k+1))/6); b=mp.sqrt(2-k+2*a*a)
    w=mp.findroot(lambda w:cp*w**4+(2-k)*w*w+2*a*b*b*w+k*k/4,(mp.mpc('1.16','1.14'),mp.mpc('1.17','1.15')))
    return Z(I(mp.nstr(w.real,55)),I(mp.nstr(w.imag,55)))

def root_box(k,c,rad):
    a,b,q=pars(k); w=Z(c.real+I([-rad.b,rad.b]),c.imag+I([-rad.b,rad.b]))
    L=abs(1-dP(k,a,b,w)/D); off=abs(P(k,a,b,c)/D)
    assert L.b<1 and (off+L*rad).b<rad.a,(L,off,rad)
    T=Tval(w.real,w.imag,a,b)
    assert T is not None and (w.real-a).a>0 and w.imag.a>0
    assert abs((w+a)*T+delta*w*w).a>1 # exclude wrong sign of squared equation
    return a,b,q,w,T

def phi(k,a,b,q,w,T):
    v=(w-a+T)/b
    return ((w+a)*T).real+(2-k)*iv.ln(abs(v))+k*iv.ln(abs((v-q)/(1+q*v)))

lo='3.05379749697'; hi='3.05379749699'
k=I([lo,hi]); c=center('3.05379749698'); a,b,q,w,T=root_box(k,c,r(1,10**8))
for s,sign in [(lo,1),(hi,-1)]:
    k0=I(s); a0,b0,q0,w0,T0=root_box(k0,center(s),r(1,10**22))
    H=phi(k0,a0,b0,q0,w0,T0)-delta*(w0*w0).real
    assert H.a>0 if sign>0 else H.b<0
    print('H',s,H)
v=(w-a+T)/b; ratio=(v-q)/(v*(1+q*v)); K=Z(iv.ln(abs(ratio)),iv.atan2(ratio.imag,ratio.real)); L=-2*T
assert K.real.b<0 and L.real.b<0
speed=(K-L*K.real/L.real).imag
zz=(w-a)/b; r1=abs(zz-Z(0,1)); r2=abs(zz+Z(0,1)); rho=4*r1*r2/(r1+r2)**2
print('root box',w,'Re(w^2)',(w.real**2-w.imag**2),'dH/dk',K.real,'dH/dtau',L.real,'phase speed',speed,'rho',rho)
assert (w.real**2-w.imag**2).a>r(55,1000) and speed.a>r(1,5) and rho.a>r(1,5)
# Common contour on the critical card, for every real rate z >= 3.13.
x=w.real; X=r(6,5); y0=r(3,5); B0=r(313,100)
assert third.a>B0.b and x.b<X.a and x.a>b.b and w.imag.b<x.a

def phi_xy(x,y):
    T=Tval(x,y,a,b)
    return None if T is None else phi(k,a,b,q,Z(x,y),T)

def S_tail(x,y):
    f=phi_xy(x,y)
    return None if f is None else f-(1-1/B0)*(x**2-y**2)

def segment(x,l,h,target):
    stack=[(r(0),r(1),0)]; n=0; worst=I('-inf')
    while stack:
        s,t,depth=stack.pop(); y=l+(h-l)*I([s.a,t.b]); val=S_tail(x,y)
        if val is not None and val.b<target.a:
            n+=1
            if val.b>worst:worst=val.b
        else:
            assert depth<32,(s,t,val)
            mid=(s+t)/2; stack.extend([(s,mid,depth+1),(mid,t,depth+1)])
    return n,worst
threshold=r(-1,2000)
print('central',segment(X,r(0),y0,threshold));print('outer to diagonal',segment(x,y0,x,threshold))
# Horizontal connector: phi increasing with x for y0<b.
hor=phi_xy(X,y0)-(1-1/B0)*(x**2-y0**2)
assert hor.b<threshold.a
end=phi_xy(x,x);assert end.b<threshold.a
print('connector',hor,'diagonal start',end)
# Diagonal derivative negative for u<=a: (2a^2-b^2)y>ab^2.
assert (2*a*a-b*b).a>0 and ((2*a*a-b*b)*x-a*b*b).a>0
# Fixed vertical at Re(w)=10, Im(w)>=10. Bound phi-w^2 by primitive.
# |w-a| >= sqrt((10-a)^2+100), |Delta| <= b^2/|w-a|,
# |Delta-b^2/(2(w-a))| <= b^4/(2|w-a|^3).
Dmin=iv.sqrt((10-a)**2+100); vmin=(2*Dmin-b*b/Dmin)/b
# w+a = (w-a)+2a
term1=-a*a+b*b/2+a*b*b/Dmin+(1+2*a/Dmin)*b**4/(2*Dmin**2)
# |(v-q)/(1+q*v)| <= (|v|+q)/(q*|v|-1), decreasing with |v|.
assert (q*vmin-1).a>0
term2=(2-k)*iv.ln(vmin)+k*iv.ln((vmin+q)/(q*vmin-1))
assert (term1+term2).b<r(-1,2).a
print('far vertical upper for Re(phi-w^2)',term1+term2)
# On finite path to 10+10i: Re S_z <= Re(phi-w^2)+100/B.
# S_tail <= -1/2000 and Re(w^2)>=0 on prediagonal segments;
# on diagonal Re(phi-w^2) decreases from 'end'. B>=10^6 gives reserve.
assert (threshold+r(100,10**6)).b<r(-1,3000).a
print('PASS: actual critical scalar bracket, phase speed, common local tail contour, and far complex-rate estimate for Re z >= 10^6.')

# Further checks: reference cut separation, bypass for the actual second rate,
# transport of S_delta and S_(1-1/B0) on the normalized contour.
A=a/b; dc=(x-a)/b; dx=(X-a)/b; Y0=y0/b
Amin=r(99,100); dlo=r(12,100); douter=r(122,1000); dhi=r(157,1000)
xlo=Amin+dlo; Y1=r(11,10); Y2=r(8,5)
assert A.a>Amin.b and dc.a>dlo.b and dc.b<douter.a and dx.b<dhi.a
assert b.b**2<r(11,10).a
assert (Amin*Amin+2*Amin*dlo).a>1 and (Amin*(Amin+dlo)).a>1
for d,ym,yM in [(dx,r(0),Y0),(dc,Y0,r(1))]:
    h=iv.sqrt(1-ym**2); rr=iv.sqrt(A*A+1)
    F=rr*iv.ln((rr+h)/(rr-h))/(2*h)-1
    gap=(A*A+1)*(d*(1/A+(A+d)/((A+d)**2+yM**2))-F)-d*(A+1/A-2)
    assert gap.a>0
    print('reference cut scaled gap',gap)
# Strict bypass for the actual second rate, enough to use its saddle maximum.
for j in range(128):
    yy=y0*I([r(j,128).a,r(j+1,128).b]); z=phi_xy(X,yy)-delta*(X**2-yy**2)
    assert z.b<r(-1,5).a
assert (phi_xy(X,y0)-delta*(x**2-y0**2)).b<r(-1,5).a
# Unique vertical maximum: d=x-a, s0=d/delta < sqrt(dx);
# derivative of G(s) strictly positive between these two values.
assert (x-3*(x-a)).a>0 and (x-(x-a)/delta**2).a>0
assert delta.b<1/iv.sqrt(3).b
# Transport for all normalized heights <=1.6. The gain is increasing in delta
# since the real part of its multiplicative factor is positive.
cost1=(r(2,3)+2*dhi*(1+dhi*dhi))/(Amin*Amin)
cost2=2*douter*iv.sqrt(douter*douter+Y2*Y2)*iv.sqrt(1+douter*douter+Y2*Y2)/(Amin*Amin)
gainA=2*delta*xlo
assert cost1.b<gainA.a and cost2.b<gainA.a
assert (Y1*Y1).b<(2*(1-dhi*dhi)).a and xlo.a>Y1.b
costtau=(1+dhi*dhi)**r(3,2); gaintau=delta*xlo*(Amin*Amin+1)
assert costtau.b<gaintau.a
assert (Y1*Y1-1-douter*douter).a>(2*douter*Y1/iv.sqrt(3)).b
assert (Amin*Amin+1+xlo*xlo-Y2*Y2).a>0
# Upper vertical tail for the second rate in normalized coordinates.
assert (Y2*Y2).a>r(16,7).b
assert (8*douter/(3*Amin)-r(3,2)+2*delta).b<r(-7,100).a
# Diagonal monotonicity after transport for all A>=.99, d>=.12.
# The function (A+d)(2A^2-1)-A has strictly positive derivative there.
assert ((Amin+dlo)*(2*Amin*Amin-1)-Amin).a>0
assert (6*Amin*Amin-2+4*Amin*dlo).a>0
# Far-complex-rate tail, global split at a=20; Y=10^6; B in (10^17,2*10^17).
# For x>=20, 1.3+8 log(1+167 x) <= x^2/2, first at x=20, then by derivative.
assert (r(13,10)+8*iv.ln(1+167*20)).b<200
assert (8*r(167)/(1+167*20)).b<20
assert (8*dhi*iv.sqrt(1+dhi*dhi)).b<r(13,10).a
# y>=10 x: derivative upper <= -0.7/y (b^2<=2, u/y<=.1, kappa>=3)
assert (-r(100,101)+2*(r(11,10)-r(100,101))+r(44,10)/(200**2)).b<r(-7,10).a
# a<=20, Y=10^6. On x=Y, y>=Y, |D|>=Y-20, |v|>=10^6;
# q0>=1/42, kappa<=804, b^2<=2, |v|q0>=23000.
Y=r(10**6); Dm=Y-20
assert ((2*Dm-2/Dm)/iv.sqrt(2)).a>Y.b
assert (2*20*iv.sqrt(20**2+2)).b<804
assert (Y/42).a>23000
# ratio <= (1/q0)*exp(1/20000)
assert iv.ln((1+1/Y)/(1-42/Y)).b<r(1,20000).a
# First term after subtracting w^2 bounded by 1.001, omitting -a^2.
assert (1+40/Dm+(1+40/Dm)*2/Dm**2).b<r(1001,1000).a
# Combine logarithms: -(kappa-2)log(|v|q0)+2log(1/q0)+kappa/20000.
assert (r(1001,1000)-iv.ln(23000)+2*iv.ln(42)+r(804,20000)).b<-1
assert (Y**2/r(10**17)).b<r(1,90000).a
assert (threshold/r(11,10)+Y**2/r(10**17)).b<r(-4,10000).a
print('PASS: cut and bypass, unique-maximum constants, global scalar transport and far-tail constants.')
