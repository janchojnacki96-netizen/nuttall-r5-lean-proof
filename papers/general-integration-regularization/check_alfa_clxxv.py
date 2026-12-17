"""Scalar checks for CLXIX–CLXXV. The exterior model uses R_0,
not the full matrix potential. No assertion about a contour remainder."""
import mpmath as mp
mp.mp.dps = 65
log, exp, sqrt = mp.log, mp.exp, mp.sqrt

# Primitives of sqrt(1+4/w^2)-1 and the imaginary-axis symmetry.
def R0(w):
    return w*(sqrt(1+4/w**2)-1)-2*mp.asinh(2/w)

def test_saddle(c, tau, D, k, h):
    # Reduced wall g, preserving the log of the normalization.
    z = 1-exp(-2*h)
    mu = 1-z
    g = lambda x: D*((z+x)**k-1)-log(c)
    gp = lambda x: D*k*(z+x)**(k-1)
    gpp = lambda x: (k-1)*gp(x)/(z+x)
    a = 1/mu
    v0 = tau*a+1j*sqrt(2*a)
    F = lambda v,x: 2*tau*(h+log(2)/2-log(v))+R0(v/c)/c+v*x
    Fv = lambda v,x: -2*tau/v+(sqrt(1+4*c*c/v**2)-1)/c**2+x
    v,x = mp.findroot(lambda v,x: (Fv(v,x),g(x)+log(gp(x))-log(v)), (v0,mu))
    assert abs(mp.diff(lambda w: F(w,x), v)-Fv(v,x)) < mp.mpf("1e-43")
    assert abs(exp(g(x))*gp(x)-v)<mp.mpf("1e-36")
    assert 0<mp.pi/2-g(x).imag<3*tau
    assert (mp.diff(lambda w:Fv(w,x),v)).real>0
    assert (exp(g(x))*(gp(x)**2+gpp(x))).real>0
    assert abs(R0(3j/c).real)<mp.mpf("1e-50")
    # Check the decrease to the left even when the cosine changes sign.
    S = lambda w: (F(v,w)-exp(g(w))).real
    assert mp.cos(g(x-mp.mpf('.1')).imag)<0
    for d in (1/D,tau/10,tau,mp.mpf('.01'),mp.mpf('.1')):
        assert S(x-d)<S(x) and S(x+d)<S(x)
    return abs(v.real/tau-a)+abs(S(x)/tau-(2*h+log(mu)))

count = 0
for h in map(mp.mpf, ('.03','.1','.2')):
    for k in map(mp.mpf, ('.37','.43','.49')):
        errs = []
        for n in (3,4,5):
            c = mp.mpf(10)**(-n)
            tau = c/2
            D = c**(-3)
            errs.append(test_saddle(c,tau,D,k,h))
            count += 1
        assert errs[0]>errs[1]>errs[2] and errs[2]<mp.mpf('1e-7')
print("PASS",count,"scaled model saddles with a negative cosine on the left")

# Exact cancellation at one point of the imaginary segment, followed by recovery.
for n in range(2,34):
    P = lambda w: sum(exp(-j*w) for j in range(n))
    w = 2j*mp.pi/n
    assert abs(P(w))<mp.mpf("1e-55")
    assert abs(P(w/2))>=2*n/mp.pi
    assert abs(P(w/2+mp.mpf('1e-20')))>n/2

# Check the coefficient match for lambda >= 1/2 and the correction below.
for n in (25,40,60):
    b = mp.mpf(10)**(-n)
    for lam in map(mp.mpf, ('.25','.3','.4','.5','.7','2','25')):
        Jinv = 1-log(b)
        U = log(sqrt(2)/(b*sqrt(lam)))
        L = 1+log(lam/2)/2
        assert abs(Jinv-L-U)<mp.mpf('1e-60')
        if lam < mp.mpf('.5'):
            a = (1+sqrt(1-2*lam))/lam
            assert 2-log(a)-2/a<L
print("PASS 32 cancellations, 21 reciprocal comparisons")
