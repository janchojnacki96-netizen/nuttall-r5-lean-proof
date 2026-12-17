"""Exact rational enclosure for (148.2), no floating point."""
from fractions import Fraction as Q
from math import comb, isqrt

P = Q(355, 226)
def atan_bounds(d):
    t = sum(Q((-1)**j, (2*j+1)*d**(2*j+1)) for j in range(10))
    return t, t + Q(1,21*d**21)

assert 8*atan_bounds(5)[1]-2*atan_bounds(239)[0] < P
def check(a,b,c,d,depth=0):
    # y in [a,b], k in [c,d]
    t = (2+c)*a-1+c
    low = t**3 + (3*t-2*b)*((2+d)*(1-a*a) if 3*t<2*b else (2+c)*(1-b*b))
    if low >= 0:
        return (1,depth)
    arc = P - sum(Q(comb(2*j,j),4**j*(2*j+1))*a**(2*j+1) for j in range(32))
    root = Q(isqrt(int((1-b*b)*10**24)),10**12)
    high = (21*b+6*b**3)*arc - (12+15*a*a)*root - P*(1-(1-d)*a)*low
    if high < 0:
        return (1,depth)
    assert depth < 40, (a,b,c,d)
    if 8*(b-a)>d-c:
        h=(a+b)/2
        boxes=((a,h,c,d),(h,b,c,d))
    else:
        h=(c+d)/2
        boxes=((a,b,c,h),(a,b,h,d))
    u,v=(check(*box,depth+1) for box in boxes)
    return (u[0]+v[0],max(u[1],v[1]))

if __name__ == "__main__":
    print("PASS leaves, depth",check(Q(0),Q(9,10),Q(0),Q(1,2)))
