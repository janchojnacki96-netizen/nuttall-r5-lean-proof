"""Interval test for negative real second derivative on the first contour."""
from flint import arb,ctx
ctx.prec=96
P=arb.pi()/2
c=arb(62)/100
lam=(54-18*P)/100
def sqrtpos(x):
    if x>0: return x.sqrt()
    return arb(0).union(abs(x).upper().sqrt())
def sq(x): return x**2 if x>0 or x<0 else arb(0).union(abs(x).upper()**2)
def test(e,z,q):
    R=P*(1-lam*e)
    s=R*z
    y=R*sqrtpos(1-sq(z))
    p=1+c*e*s; d=c*e*y
    C,S=y.cos(),y.sin()
    H=p*C+d*S
    I=p*S-d*C
    k=e*(-s).exp()
    den=sq(1+q*k*H)+sq(q*k*I)
    if not den>0:return False
    second=(-s).exp()*(sq(H+q*k*(sq(p)+sq(d)))-sq(I))/sq(den)
    b=q*d
    A=(sq(p)-sq(d))*b.cos()-2*p*d*b.sin()
    B=c*y*((sq(p)-sq(d))*q*b.sinc()+2*p*b.cos())
    T=(q*p).exp()
    if T*(A*C+e*B*S)+e*second>0:return True
    if not A>0:return False
    # cos(y) >= sin(P*lam*e) + (R*z)^2*sinc(R)/2
    low=P*lam*(P*lam*e).sinc()+sq(s)*R.sinc()/(2*e.upper())
    return T*(A*low+B*S)+second>0
def check():
    todo=[((arb(0),arb('0.30')),(arb(-1),arb(1)),(arb('-0.25'),arb(3)),0)]
    count,depth=0,0
    while todo:
        *box,h=todo.pop()
        if test(*(l.union(r) for l,r in box)):
            count+=1;depth=max(depth,h)
            continue
        assert h<60,box
        i=(1,2,0)[h%3]
        l,r=box[i];m=(l+r)/2
        for pair in [(l,m),(m,r)]:
            box[i]=pair;todo.append((*box,h+1))
    print('initial contour passed, boxes, max depth:',count,depth)
if __name__=='__main__':check()
