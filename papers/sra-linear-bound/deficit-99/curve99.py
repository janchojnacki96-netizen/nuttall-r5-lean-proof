"""Finite checks for stage 99. Python 3 and mpmath.
The curvature check uses finite Gaussian sums. The lattice check uses exact
integer arithmetic on quadratic examples. Neither evaluates m(r).
"""
from math import gcd
import mpmath as mp
if not __debug__:
    raise SystemExit("Run without -O")


def curvature(t, d):
    p = mp.pi/4
    s0 = s1 = s2 = s3 = mp.mpf(0)
    for n in range(-5, 6):
        for shift in (-p,p):
            u = t - n*mp.pi - shift
            g = (-1)**n*mp.exp(-u*u/d)
            z = -2*u/d
            s0 += g
            s1 += g*z
            s2 += g*(z*z-2/d)
            s3 += g*(z**3-6*z/d)
    a, b = s1/s0, s2/s0
    return -d*(b-a*a)/2, -d*(s3/s0-3*a*b+2*a**3)/2


def gaussian_test():
    mp.mp.dps = 95
    p = mp.pi/4
    for ds in ("0.10","0.05","0.025","0.0125"):
        d = mp.mpf(ds)
        # Compare with the central pair near zero and the odd pair near pi/2.
        for i in range(1,65):
            t = p*i/64
            u = 2*p*t/d
            k0 = 1-2*p*p/d*mp.sech(u)**2
            k1 = 1+2*p*p/d*mp.csch(u)**2
            assert abs(curvature(t,d)[0]-k0) < mp.exp(-1/d)
            assert abs(curvature(2*p-t,d)[0]-k1) < mp.exp(-1/d)
        root = d*mp.acosh(mp.sqrt(2*p*p/d))/(2*p)
        k, dk = curvature(root,d)
        assert abs(k) < mp.exp(-1/d)
        assert dk > p/d
        for sign in (-1,1):
            assert sign*curvature(root+sign*d/100,d)[0] > 0
        print("D=%s   model zero %s   two Gaussian pairs and derivative OK" %
              (ds,mp.nstr(root,12)))


def lattice_test():
    # f(h) = u h/q + (c L^2 +/- h^2)/(128 L^3).
    # If |f(h)-v| <= 1/(32L), then all points lie within 5/(128L)
    # of one affine function. Check the exact determinant and denominators.
    for L in (32,96,257):
        count=triples=hits=0
        for q in (1,2,3,7,17,31,43):
            for u in range(q):
                if gcd(u,q)!=1:
                    continue
                for c in (-10,-4,-1,0,1,4,10):
                    for sign in (-1,1):
                        den = 128*q*L**3
                        pts=[]
                        for h in range(L):
                            num=128*L**3*u*h + q*(c*L**2+sign*h*h)
                            v=(2*num+den)//(2*den)
                            if 32*L*abs(v*den-num)<=den:
                                pts.append((h,v))
                        count += 1
                        hits += len(pts)
                        if len(pts)<2:
                            continue
                        x,y=pts[0]
                        D=pts[-1][0]-x
                        dy=pts[-1][1]-y
                        Q=D//gcd(D,dy)
                        assert len(pts)<=1+D//Q
                        for h,v in pts[1:-1]:
                            assert D*(v-y)==dy*(h-x)
                            assert (h-x)%Q==0
                            triples += 1
        assert triples>0
        print("L=%d   %d blocks   %d hits   %d exact collinearity checks" %
              (L,count,hits,triples))


if __name__=="__main__":
    gaussian_test()
    lattice_test()
