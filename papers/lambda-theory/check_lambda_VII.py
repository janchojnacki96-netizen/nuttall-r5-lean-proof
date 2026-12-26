"""Exact rational estimates in VII and VIII. Python 3, no dependencies."""
from fractions import Fraction as Q
from math import prod
from functools import lru_cache
from itertools import combinations_with_replacement

if not __debug__:
    raise RuntimeError("Run without -O")


def atan(x, terms):
    return sum((-1)**i*x**(2*i+1)/(2*i+1) for i in range(terms))


def log_part(x):
    assert 1 <= x <= 2
    z = (x-1)/(x+1)
    lo = 2*sum(z**(2*j+1)/(2*j+1) for j in range(20))
    return lo, lo + 2*z**41/(41*(1-z*z))


def log_bounds(q):
    q = Q(q)
    assert q >= 1
    k = 0
    while q >= 2:
        q /= 2
        k += 1
    return tuple(a+k*b for a,b in zip(log_part(q),log_part(Q(2))))


def constants():
    # Machin's identity and the alternating series theorem.
    p, P = Q('3.14159265'), Q('3.14159266')
    assert 16*atan(Q(1,5),10)-4*atan(Q(1,239),5) > p
    assert 16*atan(Q(1,5),11)-4*atan(Q(1,239),4) < P
    H = 3*10**12
    a = Q(93,100)
    U = H*a
    assert log_bounds(H)[1] < 29 and log_bounds(29)[1] < 4
    assert Q('.1038')*29+Q('.2573')*4+Q('9.4925') < 14
    assert log_bounds(3)[1]<2 and Q('.1038')*2+Q('.2573')+Q('9.4925')<12
    assert log_bounds(U/(2*p))[1]/(2*p)<Q('4.27')
    assert U/(2*P)*(log_bounds(U/(2*P))[0]-1)-14 > 11_464_000_000_000
    w = a*a/(1-a*a)
    bound = Q('4.27')*(log_bounds((1+a)/(1-a))[1]/2-a)+40*w/H
    assert bound < Q('3.111')
    h=Q('0.0001')
    rate=Q('3.13')*(h-h*h/2)-h*Q('3.111')/(1-h*w)
    assert rate>Q('0.0000016')
    assert h>1/Q(3*H) and (1+h)*a*a<1
    assert log_bounds(4*H)[1]<Q('0.0000006')*H
    assert Q('1.0001')**2*(1-Q(1,4*H**2))>1
    assert (Q('3.13')+Q(1,H))*Q('1.0001')<Q('3.131')
    x=p-Q('3.131')
    assert x>0 and (x-x**3/6)/Q('3.131')>Q(1,400)
    assert 40*log_bounds(10)[1] < 3000000
    assert Q(4*H*H,10**40-4)<Q(1,10**10)
    assert Q(800,10**10-1)<Q(1,2)
    print("VII OK: N, derivative, integral, tilt, sine, union bound")
    # VIII: 3*10^11 independent intervals.
    assert 8*log_bounds(10**11/(2*P))[0]/(2*P)>28
    assert 10**11+9*(3*10**11-1)+8 < 28*10**11
    assert log_bounds(10**15)[1]<35
    assert log_bounds(2)[1]<1
    assert log_bounds(3*10**11)[1]<27 and log_bounds(2*H)[1]<30
    A, N = 28*10**11, 3*10**11
    assert 4*H*H-1-4*A*A>4*10**24
    assert 10*H*H<10**15*8*10**11
    assert 2*(1+30)+2*27+2*(N-1)*(35+2)<3*10**13
    print("VIII OK: separated nodes and exponential margins")


@lru_cache(maxsize=None)
def schur(shape, weights):
    if not shape:
        return Q(1)
    if len(shape)>len(weights):
        return Q(0)
    # Ordinary branching by horizontal strips (last letter).
    def branch(i, mu):
        if i==len(shape):
            return weights[-1]**(sum(shape)-sum(mu))*schur(tuple(t for t in mu if t),weights[:-1])
        low=shape[i+1] if i+1<len(shape) else 0
        return sum(branch(i+1,mu+(t,)) for t in range(low,shape[i]+1))
    return branch(0,())


def test_tilt():
    count=0
    for X in [(Q(3),),(Q(4),Q(4)),(Q(2),Q(3),Q(5))]:
        for Z in [(),(Q(1),),(Q(5),Q(1,2))]:
            for u in [Q(6,5),Q(3,2)]:
                bound=prod((x-1)/(x-u) for x in X)
                for seq in combinations_with_replacement(range(6),len(X)):
                    sh=tuple(k for k in reversed(seq) if k)
                    assert schur(sh,X+Z+(u,))<=bound*schur(sh,X+Z+(Q(1),))
                    count+=1
    print("VII OK: tilt checks",count)


if __name__=="__main__":
    constants()
    test_tilt()
