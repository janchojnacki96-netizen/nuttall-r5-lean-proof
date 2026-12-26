"""Rational bounds and sample checks for VIIb. Run next to check_lambda_VII.py."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import prod
from check_lambda_VII import atan, log_bounds, schur

if not __debug__:
    raise RuntimeError("Run without -O")


def constants():
    # Tighten Machin's enclosure of pi to control the integer endpoints.
    p = 16*atan(Q(1,5),18)-4*atan(Q(1,239),9)
    P = 16*atan(Q(1,5),19)-4*atan(Q(1,239),8)
    for H, claimed in [(3*10**12,12_362_403_019_561),
                       (3_000_175_332_800,12_363_153_437_037)]:
        U = H-20
        assert log_bounds(2*H+1)[1] < 30 and log_bounds(30)[1] < 4
        assert Q('.1038')*30+Q('.2573')*4+Q('9.4925') < 14
        assert log_bounds(H/(2*p))[1]/(2*p) < Q('4.28')
        assert log_bounds((2*H+1)/(2*p))[1]/(2*p) < Q('4.4')
        z = U/(2*P)
        assert z*(log_bounds(z)[0]-1)-14 > claimed-1
        assert 12*H*H < (10**40-4)//10**10
        assert 40*log_bounds(10)[1] < Q('0.97')*H
        assert (Q('3.13')+Q(1,H))*Q('1.0001') < Q('3.131')
        assert Q('1.0001')**2*(1-Q(1,4*H**2))>1
        print("VIIb: H =",H,"n <=",claimed)
    # 2(cosh(v)-1)/v^2, 0 <= v <= 1/2; bound the terms of order >= 2.
    assert 1+Q(1,48)/(1-Q(1,120)) < Q('1.03')
    rate = Q('1.03')/4*(Q('4.28')/4+Q(10,20))/(1-Q('1.03')/16)
    assert rate < Q('0.433')
    assert Q('0.9')*Q('3.13')/2-rate > Q('0.97')
    assert log_bounds(2)[1] < Q('0.97')
    assert 8*log_bounds(10)[1] < Q('0.97')*20
    # Sine lower bound and total mass of bad pair shapes.
    x = p-Q('3.131')
    assert x>0 and (x-x**3/6)/Q('3.131') > Q(1,400)
    eps = 20*(Q(2*40,10**8)+Q(1,10**10))
    assert eps < Q(1,50000)
    assert 800*eps/(1-eps) < Q(1,2)
    print("VIIb: exponential and union estimates passed")


def tilt():
    count = 0
    for X in [(Q(3),),(Q(4),Q(4)),(Q(2),Q(3),Q(5))]:
        for Z in [(),(Q(1),),(Q(5),Q(1,2))]:
            for u in [Q(6,5),Q(3,2),Q(199,100)]:
                # y=1 and exp(v)=u. Repeated x values test continuity.
                bound = prod((x-1)**2/((x-u)*(x-1/u)) for x in X)
                for seq in combinations_with_replacement(range(6),len(X)):
                    sh = tuple(k for k in reversed(seq) if k)
                    assert schur(sh,X+Z+(u,1/u)) <= bound*schur(sh,X+Z+(Q(1),Q(1)))
                    count += 1
    print("VIIb: exact two-letter tilt checks",count)


if __name__ == '__main__':
    constants()
    tilt()
