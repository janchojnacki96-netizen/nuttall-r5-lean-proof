"""Finite stress tests of the exact complex endpoint. No interpolation in A."""
from flint import acb, arb, ctx
ctx.prec=220
P=arb.pi()/2
def sqp(x):
    if x > 0:
        return x.sqrt()
    return arb(0).union(abs(x).upper().sqrt())
def sample(A,alpha,theta,X):
    L=A/alpha
    rho=theta.cos()
    c0=arb('0.124')-arb('0.020')*rho
    c=c0+arb('0.5')-alpha
    # Lower bound for a(theta) by (11), so R is >= the radius in the note.
    a=(theta*arb('0.219')).max(theta.sin()/2-(c0-arb('0.003'))*theta)
    R=theta-a/A
    x=R*X
    U=x+(((-x).exp()-1)/2+alpha*x)/A
    v=A*(1-U/L)*U.exp()
    beta=A*rho
    diff=beta*(1+c*x/A)
    Q=(L-U)**2-2*L*diff
    im=sqp((abs(Q)-Q.real)/2)
    re=sqp((abs(Q)+Q.real)/2)
    loss=abs(1-diff/v).log()+((-U).exp().real-(re-L).exp()*im.cos())/A
    return (P-im)*A,(theta.sin().log()-loss)*A**2
def test():
    directions=[acb((P*i/32).cos(),(P*i/32).sin()) for i in range(65)]
    directions.extend([acb(0),acb('0.5'),acb(0,'0.5'),acb('-0.5')])
    for a_int in [1000,10000,1000000]:
        A=arb(a_int)
        angles=[P*i/40 for i in range(1,40)]
        angles.extend([1/A**3,1/A**2,1/(10*A),1/A,2/A,10/A,1/A.sqrt()])
        angles.extend([(arb(str(b))/A).acos() for b in ['0.01','0.1','0.5','1','2','10','100']])
        count=0
        min_strip=min_gap=arb('1e100')
        for alpha in [arb('0.001'),arb('0.25'),arb('0.49'),arb('0.5')-1/A**2,arb('0.5')]:
            for theta in angles:
                for X in directions:
                    strip,gap=sample(A,alpha,theta,X)
                    assert strip>0 and gap>0,(A,alpha,theta,X,strip,gap)
                    min_strip=min_strip.min(strip)
                    min_gap=min_gap.min(gap)
                    count+=1
        print(f'A={a_int}  tests={count}  min A*(P-|Im sqrt(Q)|)={min_strip}  min A^2*(log(sin)-loss)={min_gap}')
if __name__=='__main__':
    test()
