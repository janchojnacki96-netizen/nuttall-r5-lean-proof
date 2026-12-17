"""Exact checks for CLIV and scalar checks of the CLII example."""
from fractions import Fraction as Q
from math import log
for delta in (Q(0), Q(1,1000)):
    for x in (Q(-1),Q(1,20),Q(1)):
        b=10+4*x**3+delta*x
        p=12*x*x+delta
        assert b*b>p>0
        assert (p-24*x/b+(p/b)**2<0)==(x==Q(1,20))
    if not delta:
        assert -24*10//12==-20
for k in (0.37,0.4,0.49):
    for b in (k/4,k/2,0.75*k):
        for u in (1e8,1e16,1e32):
            T=u+log(b*u)
            W=log(T)
            # continuous r before rounding; compute the small gap directly
            z=(log(b*u)/T)**(1/k)
            assert ((T-1)/(b*u)>=2/k+100*z-log(W)/(8*k*W))==(b<=k/2)
print("PASS CLIV and 27 scalar comparisons for CLII")
