"""Alfa L. Finite tests of the local expressions, not of the contour bounds."""
from math import exp, log, pi, sin
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Run without -O")


def kernel_test():
    from check_alfa_xlvii import compare
    from mpmath import mp
    # compare() independently assembles the three-point sinh kernel.
    # Choose the same saddle and real point as that calculation.
    count = 0
    worst = []
    for eps in (1e-3, 1e-5):
        peak = 0
        for B in (.3, log(4), 2.5):
            s = eps/log(1/eps)
            for a in (-1.6, -.25, .6, 2):
                for l in range(3):
                    for angular in (0, .8*B*eps, -2*B*eps, .4):
                        R2 = (2*sin(angular/2)/(B*eps))**2
                        E = 1+R2
                        left = (a+2*l)**2+R2-1
                        right = (a+2*l+2)**2+R2-1
                        for v in (0, log(1/eps)):
                            y = eps*s*v
                            angle = pi+angular-2*B*y
                            amplitude = exp(-B*eps*(a+2*l+2*y))
                            for jump in (-12, -.3, 3):
                                mass = jump*exp(-v)
                                exact = float(compare(mp.mpf(eps),mp.mpf(B),
                                              mp.mpf(angle),mp.mpf(amplitude),mp.mpf(mass)))
                                difference = abs(exact/(B*eps)**2-left-mass*right)
                                peak = max(peak,difference/(E*(1+abs(mass))))
                                count += 1
        worst.append(peak)
    print(count,"boundary comparisons; max scaled differences",worst)
    assert worst[1]<worst[0]/75 and worst[1]<.02


def finite_signs():
    # Compare endpoint control with fractional-linear interpolation in (50.8).
    # All entries are rational. Check that the first adverse parity suffices
    # in the margin regime, even when the favorable mass is large.
    n = 0
    eps = F(1,1000)
    for a0 in range(-10,16):
        for r0 in [0,1,3,6,20,100]:
            a = F(a0,5)
            R2 = F(r0,5)**2
            E = 1+R2
            N = [(a+2*l)**2+R2-1 for l in range(9)]
            if min(N)<=10*eps*E:
                continue
            for adverse in [0,1]:
                for z in [F(1,1000),F(1,5),F(1),5,10000]:
                    D = (N[adverse]-z*N[adverse+1])/(E*(1+z))
                    for l in range(8):
                        mass = z*eps**(2*(l-adverse))
                        sign = 1 if (l-adverse)%2 else -1
                        def value(t):
                            return (N[l]+sign*t*mass*N[l+1])/(E*(1+t*mass))
                        ends = [value(0),value(1)]
                        if D>10*eps:
                            assert min(ends)>eps
                        if l==adverse:
                            assert ends[1]==D
                        for j in range(1,6):
                            assert min(ends)<=value(F(j,6))<=max(ends)
                            n += 1
    print(n,"rational tests of endpoint and parity reductions")


def rounding():
    # Nonresonant limiting model. Compare separate saddle hits for all l
    # and both possible adverse parities with the rounded larger threshold.
    from math import ceil, floor
    total = 0
    for Y in [F(2,7),F(3,2),F(5,2),F(9,2)]:
        for j in range(1,10):
            tau = Y*F(j,10)
            for a in [F(1,13), F(4,11), F(5,9)]:
                for drift in range(-5,6):
                    for star in [0,1]:
                        xb = F(drift,2)+F(1,7)
                        W = max(a+1-2*tau,xb-2*star)
                        if floor(W)==W:
                            continue
                        for m in [floor(W),ceil(W)]:
                            bad_jump = any(m<xb-2*l for l in range(star,18,2))
                            bad_saddle = any(abs(m-a+2*l+2*(tau+q*Y))<1
                                             for l in range(8) for q in range(8))
                            assert (bad_jump or bad_saddle)==(m<W)
                            total += 1
    print(total,"integer choices in the limiting model")


if __name__ == "__main__":
    finite_signs()
    rounding()
    kernel_test()
    print("PASS. No claim about uniform bounds on the full determinant.")
