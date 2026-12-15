"""Checks of the discrete Toda correction in the limiting model of stage 89.

The last test uses the exactly solvable limit of the recurrence. It is not
a computation of signs for the full theta kernel. Requires SymPy, mpmath.
"""
import sympy as sp
import mpmath as mp
if not __debug__:
    raise SystemExit("Run without -O")


def identities():
    m, x, h, V, a, L = sp.symbols("m x h V a L", positive=True)
    i = sp.symbols("i", positive=True, integer=True)
    j = sp.symbols("j", integer=True)

    def D(f):
        return f.diff(x, 2)-f.diff(x)

    mu = -9*x/4-x+x/2
    assert D(mu) == sp.Rational(11, 4)
    t = sp.summation((1-j/i)/m, (j, 1, i-1))
    e2L = 1-D(mu)/m-D(-2*x)*t
    assert sp.simplify(e2L-(1-i/m-7/(4*m))) == 0
    # In the limiting model the correction has no x dependence.
    s = sp.solve((1-h)*V+D(mu)-D(-2*x)/2, V)[0]
    assert sp.simplify(s+7/(4*(1-h))) == 0
    print("Saddle amplitude, discrete sum, correction to Lambda: exact")

    pi = sp.pi
    # Add the Gaussian and Stirling prefactors without approximating m/a.
    log_p0 = (m*sp.log(m/a)+sp.log(2*pi**2)+9*L/4
              +m*(sp.log(a)-1/a)+sp.log(2*pi/(m*a))/2
              -((m-sp.Rational(1,2))*sp.log(m)-m+sp.log(2*pi)/2))
    p0_target = m*(1-1/a) + 9*L/4 + sp.log(2*pi**2)-sp.log(a)/2
    assert sp.simplify(sp.expand_log(log_p0-p0_target,force=True)) == 0
    main = p0_target-m*(1-1/a)+sp.log(2*pi*m*h)/2
    c = sp.log(2*pi**2)+sp.log(2*pi**2*h)/2
    diff = sp.expand_log((main-11*L/4-c).subs(m,pi*a*sp.exp(L)),force=True)
    assert sp.simplify(diff)==0
    endpoint = sp.log(1-h)/2+sp.Rational(7,4)*sp.log(1-h)
    cp = (c+endpoint).subs(h,sp.Rational(1,2))
    assert sp.simplify(sp.expand_log(cp,force=True)-3*sp.log(pi)+5*sp.log(2)/4)==0
    print("Coefficients of L: 9/4 in log P0, 11/4 in log Pi")
    print("C*(1/2) = 3 log(pi) - 5 log(2)/4")


def limiting_products():
    mp.mp.dps = 60
    # Lambda_i(x)=log(1-i/m-7/(4m))-2x in the limiting recurrence.
    # Compare the exact product of B_i with the integral plus endpoint terms.
    for m in (128,512,2048,8192):
        i = m//2
        h = mp.mpf(i)/m
        exact = mp.loggamma(i+1) + mp.loggamma(m-mp.mpf(7)/4)
        exact -= mp.loggamma(m-i-mp.mpf(7)/4) + 2*i*mp.log(m)
        integral = h*mp.log(h)-2*h-(1-h)*mp.log(1-h)
        model = m*integral+mp.log(2*mp.pi*m*h)/2+9*mp.log(1-h)/4
        err = exact-model
        assert abs(err)<4/m
        print("m=%d, m times limiting-model error = %s" % (m,mp.nstr(m*err,13)))


if __name__=="__main__":
    identities()
    limiting_products()
