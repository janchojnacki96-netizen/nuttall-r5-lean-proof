"""Exact cancellation and one finite scale check for CLIX."""
from math import comb, factorial
from fractions import Fraction as Q
for n in range(1,41):
    c=[(-1)**i*comb(n,i) for i in range(n+1)]
    assert sum(map(abs,c))==2**n
    for j in range(n+1):
        assert sum(a*i**j for i,a in enumerate(c)) == (0 if j<n else (-1)**n*factorial(n))
    for den in [3,7,23]:
        t=Q(den-1,den)
        assert sum(a*t**i for i,a in enumerate(c))==(1-t)**n
        assert sum(abs(a)*t**i for i,a in enumerate(c))==(1+t)**n
print("PASS 40 binomial blocks and 120 exact pairs")
