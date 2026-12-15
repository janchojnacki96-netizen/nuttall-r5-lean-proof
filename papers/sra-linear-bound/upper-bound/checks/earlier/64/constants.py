"""Rigorous lower bounds using Arb, Python 3 and python-flint 0.9.0."""
from flint import arb, ctx
import csv
from pathlib import Path
ctx.prec = 100
P=arb.pi()/2
def sinc(x):
    return x.sin()/x if not x.is_zero() else arb(1)
def c(x):
    return (124-20*x.cos())/1000
def k_lower(theta,n):
    # u -> (1-theta*u)_+ B(h(u,theta))/2 is decreasing.
    s=theta.sin()
    ans=arb(0)
    for i in range(1,n+1):
        x=theta*i/n
        if not (x < 1):
            continue
        h=(1-x.sin()/s)/2
        B=h/(1-h)-2*(1-h).log()
        ans+=B*(1-x)
    return ans/(2*n)
def check():
    n=1024
    N=256
    cols=['index','theta_min','theta_max','lower_K','lower_phase_margin']
    rows=[]
    for i in range(N):
        a,b=P*i/N,P*(i+1)/N
        K=k_lower(b,n)
        margin=K-sinc(a)/2+c(a)
        assert margin > arb('0.006'), (i,margin,K,a,b)
        rows.append([i,float(a),float(b),float(K),float(margin)])
    assert K > arb('0.222')
    print("K(pi/2) >",K, "min of phase bounds (rounded)", min(r[-1] for r in rows))
    # F = P*sqrt(2)*sin(x/2) - x*(1+(c(x)+0.003)*cos(x)).
    # F/x away from P. On last part prove F' < 0 and use F(P)=0.
    for i in range(4096):
        a,b=P*i/4096,P*(i+1)/4096
        if i < 4000:
            val=P/arb(2).sqrt()*sinc(b/2)-1-(c(b)+arb('0.003'))*a.cos()
            assert val > 0, (i,val)
        else:
            val=P/arb(2).sqrt()*(a/2).cos()-1+b*(c(b)+arb('0.003'))*b.sin()
            assert val < 0, (i,val)
    assert (arb('0.624')+arb('0.003'))*P < 1
    assert (arb('0.222')-arb('0.003'))*P+arb('0.5')-P/2 > arb('0.057')
    assert arb('0.057')/2>1-arb('0.624')*P
    assert arb('1.104')*arb(2).sqrt()<P
    print('All interval inequalities passed.')
    with (Path(__file__).parent / 'Sra_siodlo_etap64.csv').open('w',newline='') as f:
        out=csv.writer(f)
        out.writerow(cols)
        out.writerows(rows)
if __name__=='__main__':
    check()
