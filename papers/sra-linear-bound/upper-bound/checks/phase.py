"""Interval test for the sign of the endpoint phase after factoring out e*theta^2."""
from flint import arb,ctx
from initial import P,c,sq,sqrtpos
ctx.prec=96
zero=arb(0);one=arb(1)
def psi(t):
    if t<arb(0) or t.is_zero():return one
    return -(-t).expm1()/t
def pos(x):return x.max(zero)
def lower(e,t,z,rho,beL,beU):
    lam=(54-18*t)/100
    a=1-lam*e; R=t*a
    Z=sq(z); s=R*z;Y=1-Z;y=R*sqrtpos(Y)
    p=1+c*e*s
    if not p>0:return None
    uL=(beL*p.lower()).lower()
    uU=(beU*p.upper()).upper() if beU is not None else None
    EU=(-uL).exp(); EL=(-uU).exp() if uU is not None else zero
    co=s.cosh();r2=sq(R);a2=sq(a)
    A=lam*(1+a)/2*((1+a)*t/2).sinc()*((1-a)*t/2).sinc()*co+a2*Z*r2*R.sinc()/(6*e.upper())
    C=pos(y.cos())
    D=c*y*(y*(1+c*rho/2)).sin()*(c*rho*y/2).sinc()
    # T = C*(1-E) + E*rho*D, lower bound. G=psi(2*e*exp(-s)*T).
    Tmin=pos((C*(1-EU)+EL*rho*D).lower())
    es=(-s).exp()
    G=psi(pos((2*e*es*Tmin).lower()))
    L=A*p*(1-sq(t.sin())*G*psi(uL))
    M=c*a2*(rho*Z*(1+sq(s)/6)+Y*y.sinc())-rho*sq(c)*e*a2*es/2
    # max of (1-E)*cosh(s)+E*D at endpoints
    F0=(1-EL)*co+EL*D
    F1=(1-EU)*co+EU*D
    return L+M-sq(t.sinc())*G*F0.max(F1)
def test(e,v,z,which):
    if which==0:
        rho=e*v
        t=rho.acos()
        return lower(e,t,z,rho,v.lower(),v.upper())
    t=P*v
    rho=pos(t.cos())
    if rho.upper()<2*e.lower():return arb(1)
    bL=(rho.lower()/e.upper()).max(arb(2))
    bU=rho.upper()/e.lower() if e.lower()>0 else None
    return lower(e,t,z,rho,bL,bU)
def check(which):
    todo=[((zero,arb(3)/10),(arb(1)/4 if which==0 else zero,arb(2) if which==0 else one),(-one,one),0)]
    count,depth=0,0
    while todo:
        *box,h=todo.pop()
        value=test(*(l.union(r) for l,r in box),which)
        if value is not None and value>arb('0.0001'):
            count+=1;depth=max(depth,h)
            continue
        assert h<72,(box,value)
        i=(1,2,0)[h%3]
        l,r=box[i];m=(l+r)/2
        for pair in [(l,m),(m,r)]:
            box[i]=pair;todo.append((*box,h+1))
    print('endpoint part',which,'passed, boxes, max depth:',count,depth,flush=True)
if __name__=='__main__':
    import sys
    for i in sys.argv[1:] or [0,1]:check(int(i))
