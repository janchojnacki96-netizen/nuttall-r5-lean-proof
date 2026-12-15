"""Finite numerical checks of the Gaussian sign lemma, not interval bounds."""
import mpmath as mp

if not __debug__:
    raise SystemExit("Run without -O")


def check(D):
    p = mp.pi/4
    prefactor = mp.sqrt(mp.pi)/(2*mp.sqrt(2*D))
    low = prefactor*mp.exp(-p*p/D)
    terms = [(-1)**(j*(j+1)//2)*mp.exp(-D*(j+mp.mpf(".5"))**2)
             for j in range(128)]
    for i in range(65):
        x = i*p/32
        t = 2*p-x
        W = mp.fsum(a*mp.cos((2*j+1)*t) for j,a in enumerate(terms))
        Wx = mp.fsum(a*(2*j+1)*mp.sin((2*j+1)*t) for j,a in enumerate(terms))
        G = Gx = 0
        for n in range(8):
            for b in ((4*n+1)*p, (4*n+3)*p):
                left = mp.exp(-(x-b)**2/D)
                right = mp.exp(-(x+b)**2/D)
                G += (-1)**n*(left-right)
                Gx += (-1)**n*2*((b-x)*left+(b+x)*right)/D
        assert abs(W-prefactor*G)<mp.mpf("1e-60")
        assert abs(Wx-prefactor*Gx)<mp.mpf("1e-60")
        if i:
            assert W>=low*x/4
        else:
            assert abs(W)<mp.mpf("1e-60")
        if i<=16:
            assert Wx>=low*4*p/(5*D)
    print("D=%s : 65 paired sums and derivatives, 64 sign gaps, 17 slope bounds OK"
          % mp.nstr(D,8))


if __name__=="__main__":
    mp.mp.dps = 85
    for n in range(6):
        check(mp.mpf(2)**(-n))
    print("Maximum allowed absolute discrepancy between finite sums: 1e-60")
