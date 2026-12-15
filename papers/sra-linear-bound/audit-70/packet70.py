"""Enclose the first term after phase removal and bound all higher terms.
Covers every N >= 2^24, 0 <= 1/l <= 0.4, |s-s0| <= N^(-2/3).
The global determinant threshold is not computed.
"""
from flint import arb as R, acb as C, ctx

if not __debug__:
    raise SystemExit("Run without -O")


def check(bits,j,n):
    ctx.prec=bits
    pi=R.pi()
    b=pi/8
    a=pi/4
    im=C(0,1)
    assert ((R(2)**24/pi.sqrt()).log()).log()>R(5)/2
    r=R(0).union(R(1)/256)     # N^(-1/3)
    t=r**3
    h=(R(2)*j/(5*n)).union(R(2)*(j+1)/(5*n))       # 1/log A
    u=R(0,1)                    # (s-s0) N^(2/3)
    eta=h*h/16
    k=2*R(2).sqrt()+2*h-2*eta*b
    s0=(a/(4*k)).sqrt()
    s=s0+r*r*u
    assert s>R('0.22') and s<R('0.28')
    z=4*t*(s-im*t)
    assert abs(z)<R('0.000001')
    # W=(exp(z)-1)/z, H=(exp(z)-1-z)/z^2. Both remainders after
    # their linear terms have absolute value <= |z|^2 if |z| < 10^-6.
    err=C(R(0,'1e-12'),R(0,'1e-12'))
    W=1+z/2+err
    H=1/2+z/6+err
    D=4*im*(s-im*t)*W          # N delta
    delta=t*D
    Y=im+delta
    F=im*H/W+1/(4*s*(s-im*t))  # 1/delta + iN/(4s)
    # Exact first term after cancelling the tangent at s0.
    phase=r*k*u*u/s+2*eta*s*t
    U=t*s+im*(b-t*t)
    amp=2*(U-eta*s*s-a*F+im*phase-9*D.log()/2).exp()
    leading=amp*(Y**2*(a*a-3*a*delta+3*delta**2/4)
                 +3*Y*(a*delta**2-delta**3/2)/2)
    assert F.real>3 and abs(D)>R('0.8') and abs(Y)<2 and abs(delta)<1
    assert U.real.exp()<2
    # For B=pi*(j+1/2)^2, j>=1, each absolute term <= 200 B^2 exp(-3B).
    assert 2*2*(R(5)/4)**(R(9)/2)*(4*(1+R(3)/7+R(3)/196)+3*(R(1)/7+R(1)/98))<200
    assert 9*a>7 and 9*a<8 and 4*pi>12
    ratio=(R(5)/3)**4*(-R(36)).exp()
    tail=200*64*(-R(21)).exp()/(1-ratio)
    assert tail<R('0.00001')
    # -exp(9*pi*i/4) is the conjugate of the leading constant's direction.
    rotated=-((9*pi/4)*im).exp()*leading

    return (rotated.real-tail).lower()


if __name__=="__main__":
    for bits in (96,180):
        n=32
        lo=min(check(bits,j,n) for j in range(n))
        print(bits,"bits,",n,"intervals, lower bound",lo.str(8))
        assert lo>R('0.04')
