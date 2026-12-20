"""Interval scalar checks for the critical saddle, lambda=2, tau=0.
No asymptotic RHP/Fredholm assertions are made by this script.
The only point calculations used are to propose rational boxes; Banach's
contraction theorem on a complex disk verifies the root in each box.
Requires mpmath; run with assertions enabled.
"""
import mpmath as mp
from mpmath import iv
mp.mp.dps=70; iv.dps=55
I=iv.mpf; Z=iv.mpc
R=lambda n,d=1:I(n)/I(d)

def params(k):
    a=iv.sqrt((k-2+2*iv.sqrt(k*k-k+1))/6)
    b=iv.sqrt(2-k+2*a*a); rr=iv.sqrt(a*a+b*b)
    return a,b,rr,b/(rr+a)

def poly(k,a,b,w): return 3*w**4/4+(2-k)*w**2+2*a*b*b*w+k*k/4

def derivative(k,a,b,w): return 3*w**3+2*(2-k)*w+2*a*b*b

def exact_center(k):
    k=mp.mpf(k); a=mp.sqrt((k-2+2*mp.sqrt(k*k-k+1))/6); b=mp.sqrt(2-k+2*a*a)
    p=lambda w:3*w**4/4+(2-k)*w**2+2*a*b*b*w+k*k/4
    w=mp.findroot(p,(mp.mpc('1.139','1.12'),mp.mpc('1.14','1.121')))
    return Z(I(mp.nstr(w.real,55)),I(mp.nstr(w.imag,55)))

def root_box(k,center,r):
    a,b,rr,q=params(k)
    w=Z(center.real+I([-r.b,r.b]),center.imag+I([-r.b,r.b]))
    D=Z(R(-85845,10000),R(64918,10000)) # rational preconditioner
    contraction=abs(1-derivative(k,a,b,w)/D)
    displacement=abs(poly(k,a,b,center)/D)
    assert contraction.b<1
    assert (displacement+contraction*r).b<r.a, (displacement,contraction,r)
    # right sheet for T, and reject the extraneous squared-equation branch
    d=w.real-a; y=w.imag
    D0=d**2+b**2-y**2
    reT=iv.sqrt((D0+iv.sqrt(D0**2+4*d**2*y**2))/2)
    T=Z(reT,d*y/reT)
    assert d.a>0 and y.a>0
    assert abs((w+a)*T+w*w/2).a>1
    return a,b,rr,q,w,T,contraction,displacement

def phase(k,a,b,q,w,T):
    v=(w-a+T)/b
    # Real part is independent of choices of log branches.
    return ((w+a)*T).real+(2-k)*iv.ln(abs(v))+k*iv.ln(abs((v-q)/(1+q*v)))-(w*w).real/2

# Root for an entire kappa interval. The disk radius is deliberately larger
# than the displacement bound, including interval overestimation in a,b.
lo='3.0615'; hi='3.0616'; k=I([lo,hi])
center=exact_center('3.06155')
a,b,rr,q,w,T,con,disp=root_box(k,center,R(1,5000))
print('uniform saddle box:',w,'contraction:',con,'displacement:',disp,flush=True)
# Sharp bracket on the zero of H at tau=0.
for kk,want in [('3.0615287589',1),('3.0615287590',-1)]:
    k0=I(kk); c0=exact_center(kk)
    assert (abs(c0-center)+R(1,10**38)).b<R(1,5000).a
    a0,b0,rr0,q0,w0,T0,_,_=root_box(k0,c0,R(1,10**38))
    H=phase(k0,a0,b0,q0,w0,T0)
    assert (H.a>0 if want==1 else H.b<0),H
    print('H at',kk,H,flush=True)

# Check contour separation and scalar sign away from the exterior saddle for
# the whole parameter interval, refining kappa for the cut-gap estimates.
# The initial wide disk is not used for these tighter interval evaluations.
X=R(6,5); y0=R(3,5); Amin=R(99,100); dlo=R(96,1000); dhi=R(155,1000); dout=R(97,1000)

def center_phase(k,a,b,q,x,y):
    d=x-a; D0=d**2+b**2-y**2
    reT=iv.sqrt((D0+iv.sqrt(D0**2+4*d**2*y**2))/2)
    T=Z(reT,d*y/reT)
    v=(Z(x,y)-a+T)/b
    return ((Z(x,y)+a)*T).real+(2-k)*iv.ln(abs(v))+k*iv.ln(abs((v-q)/(1+q*v)))
speedlo=I("inf"); speedhi=I("-inf"); rholo=I("inf"); rhohi=I("-inf")
for j in range(20):
    kl=R(30615,10000)+R(j,200000);kr=R(30615,10000)+R(j+1,200000)
    ki=I([kl.a,kr.b]); ci=exact_center(mp.nstr(mp.mpf(lo)+(mp.mpf(j)+mp.mpf('.5'))/200000,60))
    assert (abs(ci-center)+R(1,100000)).b<R(1,5000).a
    ai,bi,rri,qi,wi,Ti,_,_=root_box(ki,ci,R(1,100000))
    A=ai/bi; dc=(wi.real-ai)/bi; dx=(X-ai)/bi; Y0=y0/bi
    v=(wi-ai+Ti)/bi; ratio=(v-qi)/(v*(1+qi*v))
    K=Z(iv.ln(abs(ratio)),iv.atan2(ratio.imag,ratio.real)); L=-2*Ti
    assert K.real.b<R(-27,100).a and L.real.b<R(-45,100).a
    speed=(K-L*K.real/L.real).imag
    assert speed.a>R(27,100).b and speed.b<R(33,100).a,(j,speed)
    zeta=(wi-ai)/bi; r1=abs(zeta-Z(0,1));r2=abs(zeta+Z(0,1))
    rho=4*r1*r2/(r1+r2)**2
    assert rho.a>R(19,100).b and rho.b<R(23,100).a
    if speed.a<speedlo: speedlo=speed.a
    if speed.b>speedhi: speedhi=speed.b
    if rho.a<rholo: rholo=rho.a
    if rho.b>rhohi: rhohi=rho.b
    assert A.a>Amin.b and A.b<1 and dc.a>dlo.b and dc.b<dout.a and dx.b<dhi.a
    assert wi.imag.a>y0.b and wi.real.b<X.a
    assert (wi.real-4*(wi.real-ai)).a>0
    assert bi.b**2<R(11,10).a
    # The possible loss in the scaled A+1/A term is included.
    for d,Ymin,Ymax in [(dx,R(0),Y0),(dc,Y0,R(1))]:
        h=iv.sqrt(1-Ymin**2); rrn=iv.sqrt(A*A+1)
        F=rrn*iv.ln((rrn+h)/(rrn-h))/(2*h)-1
        gap=(A*A+1)*(d*(1/A+(A+d)/((A+d)**2+Ymax**2))-F)-d*(A+1/A-2)
        assert gap.a>0, (j,gap)
    # No saddle on the bypass. Enclose every point of the central vertical.
    for jj in range(64):
        Y=I([(y0*R(jj,64)).a,(y0*R(jj+1,64)).b])
        S=center_phase(ki,ai,bi,qi,X,Y)-(X*X-Y**2)/2
        assert S.b<R(-1,5).a,(j,jj,S)
    S=center_phase(ki,ai,bi,qi,X,y0)-(wi.real**2-y0*y0)/2
    assert S.b<R(-1,5).a,(j,S)
print('speed enclosure',speedlo,speedhi,'rho enclosure',rholo,rhohi)
print('PASS: full kappa interval, saddle existence and branch, strict crossing, phase speed, rho, separation and bypass.',flush=True)
