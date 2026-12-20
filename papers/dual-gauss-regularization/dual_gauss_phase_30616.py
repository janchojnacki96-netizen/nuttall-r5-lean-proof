"""Interval certificate: kappa=3.0616, lambda=2, tau=0.
Transport to larger kappa and tau uses the inequalities checked below.
Only scalar inequalities; RHP is a separate analytic argument.
Requires mpmath. Run with assertions enabled.
"""
from mpmath import iv
from collections import deque
iv.dps=45
I=iv.mpf
R=lambda n,d=1:I(n)/I(d)
k=R(3827,1250) # 3.0616
c=R(113939,100000); X=R(6,5); y0=R(3,5)
a=iv.sqrt((k-2+2*iv.sqrt(k*k-k+1))/6)
b=iv.sqrt(2-k+2*a*a); radius=iv.sqrt(a*a+b*b)
q0=b/(radius+a)

def hull(x,y): return I([x.a,y.b])

def scalar_phi(x,Y):
    d=x-a; D=d*d+b*b-Y*Y
    u=iv.sqrt((D+iv.sqrt(D*D+4*d*d*Y*Y))/2)
    v=d*Y/u
    vr=(d+u)/b; vi=(Y+v)/b
    # Re phi = Re((w+a)T)+(2-k) log|v|+k log|(v-q0)/(1+q0*v)|.
    return (x+a)*u-Y*v+(2-k)*iv.ln(vr*vr+vi*vi)/2 + k*iv.ln(((vr-q0)**2+vi*vi)/((1+q0*vr)**2+(q0*vi)**2))/2

def S(x,Y): return scalar_phi(x,Y)-(x*x-Y*Y)/2

# Adaptive interval enclosure; no quadrature or point samples are used.
def certify_vertical(x,left,right,target):
    todo=deque([(left,right,0)]); accepted=0; ub=I('-inf'); max_depth=0
    while todo:
        l,r,depth=todo.pop(); Y=hull(l,r)
        # D*D in interval arithmetic can be negative if D crosses zero;
        # use exponentiation instead of interval multiplication for squares.
        d=x-a; D=d*d+b*b-Y**2
        disc=D**2+4*d*d*Y**2
        T2=(D+iv.sqrt(disc))/2
        if T2.a>0:
            u=iv.sqrt(T2); v=d*Y/u
            vr=(d+u)/b; vi=(Y+v)/b
            s=(x+a)*u-Y*v+(2-k)*iv.ln(vr**2+vi**2)/2+k*iv.ln(((vr-q0)**2+vi**2)/((1+q0*vr)**2+(q0*vi)**2))/2-(x*x-Y**2)/2
            if s.b<target.a:
                accepted+=1; max_depth=max(max_depth,depth)
                if s.b>ub:ub=s.b
                continue
        assert depth<40, ('unresolved interval',l,r)
        mid=(l+r)/2; todo.append((mid,r,depth+1));todo.append((l,mid,depth+1))
    print('vertical',x,'accepted cells',accepted,'max depth',max_depth,'upper bound',ub,flush=True)
    return ub

# Outer contour through almost the scalar saddle. Target -1e-5, leaving a reserve.
assert a.b<c.a and c.b<X.a
threshold=R(-1,100000)
certify_vertical(X,R(0),y0,threshold)
certify_vertical(c,y0,R(2),threshold)
horizontal=scalar_phi(X,y0)-(c*c-y0*y0)/2
assert horizontal.b<threshold.a
print('horizontal',horizontal,flush=True)
# Transport in normalized coordinates.
A=a/b; dC=(c-a)/b; dX=(X-a)/b; Y0=y0/b
Amin=R(99,100); dlo=R(96,1000); dhi=R(155,1000); dOuter=R(97,1000)
xlo=Amin+dlo; Y1=R(11,10);Y2=R(8,5)
assert A.a>Amin.b and A.b<1
assert dC.a>dlo.b and dC.b<dOuter.a and dX.b<dhi.a
assert b.b**2<R(11,10).a
assert Y0.b<1 and Y0.a>0
assert 2/b.b>Y2.b
# Separation from the arc. For A>=A_base and U<=A the scaled second term is
# increasing, as A^2+2Ad>=1. The scaled first may decrease by at most
# d*(A_base+1/A_base-2); check this possible loss explicitly.
assert (Amin*Amin+2*Amin*dlo).a>1
assert (Amin*(Amin+dlo)).a>1
for d,Ymin,Ymax in [(dX,R(0),Y0),(dC,Y0,R(1))]:
    h=iv.sqrt(1-Ymin**2); rr=iv.sqrt(A*A+1)
    F=rr*iv.ln((rr+h)/(rr-h))/(2*h)-1
    gap=(A*A+1)*(d*(1/A+(A+d)/((A+d)**2+Ymax**2))-F)-d*(A+1/A-2)
    assert gap.a>0
    print('scaled cut gap after possible loss',gap,flush=True)
# Derivative in A (at tau=0): y<=1 and 1<=y<=1.6.
cost1=(R(2,3)+2*dhi*(1+dhi*dhi))/(Amin*Amin)
cost2=2*dhi*iv.sqrt(dhi*dhi+Y2*Y2)*iv.sqrt(1+dhi*dhi+Y2*Y2)/(Amin*Amin)
assert cost1.b<xlo.a and cost2.b<xlo.a
# Derivative in tau, y<=1.1; for y>=1.1 only the outer vertical is used.
assert (Y1*Y1).b<(2*(1-dhi*dhi)).a
cost=(1+dhi*dhi)**R(3,2)
gain=(xlo*(Amin*Amin+1)-Y1*(Y1*Y1-xlo*xlo))/2
assert cost.b<gain.a
assert (Y1*Y1-1-dOuter*dOuter).a>(2*dOuter*Y1/iv.sqrt(3)).b
assert (2*Y1-2*dOuter/iv.sqrt(3)).a>0
assert (Amin*Amin+1+xlo*xlo-Y2*Y2).a>0
# Quadratic tail in normalized variable. U/|W|^2<=1/Amin.
assert (Y2*Y2).a>R(16,7).b
assert (8*dOuter/(3*Amin)-R(1,2)).b<R(-1,5).a
print('PASS: base Re S < -1e-5; transported Re S < -9e-6; quadratic tails.',flush=True)
