"""Checks of the scalar identities and the paired floor rule.
The coefficients are illustrative. No Sra values m(r) are computed.
"""
from fractions import Fraction as Q
import sympy as sp

if not __debug__:
    raise SystemExit("Run without -O")


def identities():
    b,z = sp.symbols("b z",positive=True)
    d=b/(1+b)**2
    U=(1+b)/b
    for s in (-1,1):
        u=s*U
        r0=1+u*z+d*u*u
        r1=1-b*u*(z+2)+d*b*b*u*u
        assert sp.cancel(r0-U*(1+s*z))==0
        assert sp.cancel(r1-(1+b)*(1-s*(z+2)))==0
    y0=sp.pi/sp.sqrt(8)
    zeta=2*sp.sqrt(y0)/sp.pi
    assert sp.simplify(sp.pi/(4*y0**sp.Rational(3,2))/zeta-1)==0
    assert sp.simplify(sp.pi/sp.sqrt(y0)/zeta-4*y0)==0
    print("Both simultaneous contact identities and both phase shifts: exact")


def transitions():
    # A model with U multiplied by A and Z shifted by -1 at each step.
    # Start with exactly R0(0)=0. Ensure R0>=0 by convexity after
    # multiplying by exp(t), and R1>0 by t*exp(-t)<=1.
    n=0
    for a in (64,128,256,512):
        b=Q(1,a*a)
        d=b/(1+b)**2
        for u in (Q(1,a),Q(1,2),Q(1),Q(a,4),Q(a,2),Q(a),Q(2*a)):
            y=-1-d*u*u
            assert 1+y+d*u*u==0
            assert 1+u-d*u*u>0
            assert 1-3*b*u>0
            z=y/u
            # At the next level test the endpoint first. If it is
            # inconclusive, test U(t)=Ustar two levels above.
            Ustar=(1+b)/b
            v=a*u
            r0=1+v*(z-1)+d*v*v
            if r0>=0:
                v=a*a*u
                assert v>=Ustar
                # A lower bound for log(v/Ustar) by exact fractions.
                multiple=(v/Ustar)
                k=0
                while multiple>=2:
                    k+=1
                    multiple/=2
                assert z-2+Q(2*k,3)>-1  # log(2)>2/3
            n+=1
    print("%d model contacts and subsequent violations checked" % n)


def paired_steps():
    trials=0
    for den in (13,24,37,110):
        for offset in range(den):
            for parity in (0,1):
                def formula(r):
                    j=(r+parity)%2
                    return 2*(r-1-j)-(3*(r-j)+offset)//den
                steps=[formula(r+1)-formula(r) for r in range(10,10+2*den)]
                assert set(steps)<={0,3,4}
                assert steps.count(0)==den and steps.count(3)==6
                assert sum(steps)==4*den-6
                trials+=len(steps)
    print("%d integer increments on affine test functions: exact" % trials)


if __name__=="__main__":
    identities()
    transitions()
    paired_steps()
