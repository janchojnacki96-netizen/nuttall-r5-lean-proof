"""Alfa CXX. Analytic model with large absolute mass. Python 3 + mpmath."""
from math import comb
from mpmath import mp

mp.dps = 135


def check(h):
    R = h**2
    # b(w)=w+w², b(w_j)=ij/R, phi(z,w)=z*b(w).
    b = lambda w: w+w*w
    nodes = [(mp.sqrt(1+4*mp.j*j/R)-1)/2 for j in range(h+1)]
    weights = [(-1)**j*comb(h, j)+(j == 0) for j in range(h+1)]
    assert sum(abs(c) for c in weights) == 1+2**h
    def I(z, g):
        return mp.fsum(c*mp.exp(R*z*b(w))*g(w) for c, w in zip(weights, nodes))
    for z in [mp.mpf("-0.3"), mp.mpf("0"), mp.mpf(".5"), mp.j/10]:
        val = I(z, lambda w: 1)
        assert abs(val-1-(1-mp.exp(mp.j*z))**h) < mp.mpf("1e-82")
        for a in [mp.mpf(".25"), mp.mpf("-.6"), mp.j]:
            g = lambda w: 1/(1-a*w)
            quotient = lambda w: a/((1-a*w)*(1+w))
            deriv = mp.diff(lambda y: I(y, quotient), z)
            assert abs(I(z, g)-val-deriv/R) < mp.mpf("1e-82")
    return max(abs(I(0, lambda w: 1/(1-a*w))-1) for a in (1, -1, mp.j))


if __name__ == "__main__":
    errors = [check(h) for h in (8, 16, 32, 64, 96)]
    assert max(errors[3:]) < mp.mpf("1e-72")
    print("PASS 20 mass identities and 60 derivative tests; max TV", 1+2**96)
