"""Scalar contour certificate for kappa=31/10, lambda=2, tau=0.
Requires mpmath. Uses interval elementary functions and interval Riemann sums,
not numerical point quadrature. No assertion about RHP error terms.
"""
from mpmath import iv
iv.dps = 45
I = iv.mpf
rat = lambda n,d=1: I(n)/I(d)
def hull(x,y):
    return I([x.a,y.b])
k=rat(31,10); delta=rat(1,2)
a=iv.sqrt((k-2+2*iv.sqrt(k*k-k+1))/6)
b=iv.sqrt(2-k+2*a*a); R=iv.sqrt(a*a+b*b)
c=rat(23,20); X=rat(6,5); y0=rat(3,5)
base=-2*a*(R*iv.ln((R+b)/(R-b))/2-b)
# For x>a, T(x+iy)=u+iv, u>0; v=(x-a)y/u.
def T_uv(x,y):
    d=x-a; A=d*d+b*b-y*y
    u=iv.sqrt((A+iv.sqrt(A*A+4*d*d*y*y))/2)
    return u,d*y/u

def phix_real(x):
    return 2*(1+a/x)*iv.sqrt((x-a)**2+b*b)

def phiy(x,y):
    u,v=T_uv(x,y)
    den=x*x+y*y
    return 2*(a*y*u/den-(1+a*x/den)*v)

def real_base(x,n=4096):
    h=(x-a)/n; res=base
    for i in range(n):
        # interval x coordinate, not a point quadrature
        t=a+(x-a)*hull(rat(i,n),rat(i+1,n))
        res += h*phix_real(t)
    return res

# Bounds on all points in each cell, using integrated derivative interval.
def vertical(x, end, n, start=rat(0), check_from=rat(0), cut_to=None):
    # end rational, start zero in all calls
    h=(end-start)/n; val=real_base(x)
    lower_phi=I('inf'); upper_S=I('-inf'); upper_phi=I('-inf'); check_n=0
    for i in range(n):
        l=start+h*i; r=start+h*(i+1); Y=hull(l,r)
        der=phiy(x,Y)
        box=val+hull(rat(0),h)*der
        if r.b >= check_from.a:
            ss=box-delta*(x*x-Y*Y)
            if ss.b>upper_S: upper_S=ss.b
            if box.b>upper_phi: upper_phi=box.b
            check_n+=1
            if cut_to is None or l.a <= cut_to.b:
                if box.a<lower_phi: lower_phi=box.a
        val+=h*der
    return val,lower_phi,upper_S,upper_phi,check_n

# Exact parameter geometry.
assert a.b<c.a and c.b<X.a and y0.b<b.a
# central bypass and vertical branch (upper half-plane)
endX,loX,hiX,_,nX=vertical(X,y0,4096)
endc,loc,hic,_,nc=vertical(c,rat(2),32768,check_from=y0,cut_to=b)
# Monotonicity in x on the right sheet gives horizontal join upper bound.
hor=endX-delta*(c*c-y0*y0)
assert loX>rat(7,100) and hiX<rat(-3,10)
assert loc>rat(4,100) and hic<rat(-8,1000)
assert hor.b<rat(-1,4)
# y>=2: u/d<=4/3, and u^2<=c*d. Therefore d/u>=3/4
# and d/dy Re S <= -y/2. Check sufficient inequalities exactly.
d=c-a
assert (rat(16,7)*(b*b-rat(7,9)*d*d)).b<4
assert (rat(16,9)*d*d).b<(c*d).a
assert endc.b-delta*(c*c-4)<-1
for name,value in [('a',a),('b',b),('central min Re phi',loX),('central max Re S',hiX),('horizontal upper Re S',hor.b),('outer min Re phi before b',loc),('outer max Re S (.6 to 2)',hic),('Re S at 2 upper',endc.b-delta*(c*c-4)),('cells checked',nX+nc)]:
    print(name,value)
print('PASS: Re S < -0.008 on contour; for y>=2 an additional -(y*y-4)/4 decay.')

# Uniform transport in tau at fixed kappa: normalize by a+b*zeta.
A=a/b; U=A; dC=(c-a)/b; dX=(X-a)/b; Y0=y0/b
assert A.a>1 and U.b<rat(101,100)
assert dC.a>rat(98,1000) and dX.b<rat(147,1000)
assert Y0.a>0 and Y0.b<1
# To keep contour to the right of the band, sufficient inequality
# d*(1/U+(A+d)/((A+d)^2+Ymax^2)) > F(A,sqrt(1-Ymin^2)).
# For A increasing, U decreasing, multiply by A^2+1 to see both
# sides improve (the left increases, the right decreases).
def cut_gap(d,Ymin,Ymax):
    h=iv.sqrt(1-Ymin*Ymin); R=iv.sqrt(A*A+1)
    F=R*iv.ln((R+h)/(R-h))/(2*h)-1
    return d*(1/U+(A+d)/((A+d)**2+Ymax*Ymax))-F
cg1=cut_gap(dX,rat(0),Y0);cg2=cut_gap(dC,Y0,rat(1))
assert cg1.a>rat(17,10000) and cg2.a>rat(55,10000)
# Let Z=sqrt(1+(d+iy)^2), W=A+d+iy. The tau derivative has sign
# Re[U Z^3/W - W(A^2+1+U W)/2]. For 0<=y<=1.1 bound first by
# absolute value; for 1.1<=y<=1.6 real part of first is nonpositive.
dlo=rat(98,1000); dhi=rat(147,1000); Uhi=rat(101,100); xlo=1+dlo
Y1=rat(11,10);Y2=rat(8,5)
assert (Y1*Y1).b<(2*(1-dhi*dhi)).a # convexity of |Z|^4 in y^2
left=Uhi*(1+dhi*dhi)**rat(3,2)/xlo
right= (2*xlo-Uhi*(Y1*Y1-xlo*xlo))/2
assert left.b<right.a
assert (Y1*Y1-1-dhi*dhi).a>(2*dhi*Y1/iv.sqrt(3)).b
assert (2*Y1-2*dhi/iv.sqrt(3)).a>0
right2=(2*xlo-Uhi*(Y2*Y2-xlo*xlo))/2
assert right2.a>0
assert (Y2*Y2).a>rat(16,7).b
assert (rat(16,9)*dhi).b<1
for name,value in [('normalized central gap',cg1),('normalized outer gap',cg2),('first derivative upper cost',left),('first derivative lower gain',right),('second derivative lower gain',right2)]:print(name,value)
print('PASS: transport of scalar phase and band separation for all tau>=0.')

# Extension to all kappa>=31/10. At tau=0 A=a/b increases and b>=1.
# Along fixed normalized zeta=d+iy, derivative in A of Re(S)/b^2
# is bounded above by either cost_A_1 or cost_A_2 minus A+d.
cost_A_1=rat(2,3)+2*dhi*(1+dhi*dhi)
cost_A_2=2*dhi*iv.sqrt(dhi*dhi+Y2*Y2)*iv.sqrt(1+dhi*dhi+Y2*Y2)
assert cost_A_1.b<xlo.a and cost_A_2.b<xlo.a
# For tau transport use 0<U<=A (not U<=1.01).
# If x^2-y^2<0 then U<=A<y<=1.1, otherwise drop the term.
cost_tau=(1+dhi*dhi)**rat(3,2)
gain_tau=(2*xlo-Y1*(Y1*Y1-xlo*xlo))/2
assert cost_tau.b<gain_tau.a
assert (2+xlo*xlo-Y2*Y2).a>0
for name,value in [('kappa derivative cost y<=1',cost_A_1),('kappa derivative cost 1<=y<=1.6',cost_A_2),('uniform tau derivative cost',cost_tau),('uniform tau derivative gain',gain_tau)]:print(name,value)
print('PASS: scalar transport constants valid for all kappa>=31/10 and tau>=0.')
