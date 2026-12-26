"""Numerical cross-check of Lambda X, not a proof. python-flint and mpmath."""
from flint import arb, arb_series, ctx
import mpmath as mp
from check_lambda_G6 import q

mp.mp.dps = 45
ctx.prec = 1152
m, k = 160, 6
t = mp.mpf('0.035')
ctx.cap = m + 2
s = arb_series([arb(1)/2, 1])
xi = s*(s-1)*(-s*arb.pi().log()/2).exp()*(s/2).gamma()*s.zeta()/2
coef = [mp.mpf((xi[2*j]/xi[0]).mid().str(52, radius=False))*(-1)**j/4**j
        for j in range(m//2)]
if any(xi[2*j+1].contains(0) is False for j in range(m//2)):
    raise ArithmeticError("parity")
# Taylor of A, Horner in z^2. The horizontal integral is symmetric in x.
def moments(nodes):
    xs, ws = mp.gauss_quadrature(nodes, 'legendre')
    mu = [mp.mpf(0)]*(2*k+1)
    for start in range(60):
        for x,w in zip(xs,ws):
            z = start+(1+x)/2+2j
            u = z*z
            y, dy = coef[-1], 0
            for b in reversed(coef[:-1]):
                dy, y = y+u*dy, b+u*y
            val = -w/(2*mp.pi)*(2*z*dy/y)*mp.exp(-t*u)
            for i in range(len(mu)):
                mu[i] += val.imag
                val *= -u
    return mu

# Independent local computation of the first 12 ordinates, seeded by G6.
p = []
for val in q[:12]:
    start = mp.sqrt(val)/20
    height = mp.findroot(mp.siegelz, start)
    if abs(start-height) > mp.mpf('.001'):
        raise ArithmeticError("seed")
    p.append(-4*height**2)
ref = [mp.fsum(x**j*mp.exp(t*x) for x in p) for j in range(2*k+1)]
def err(a,b):
    return max(abs(u/v-1) for u,v in zip(a,b))
for nodes in (12,24):
    mu = moments(nodes)
    error = err(mu,ref)
    print("nodes",nodes,"max relative difference from truncated zero sum",mp.nstr(error,7))
if error > mp.mpf('1e-14'):
    raise ArithmeticError("contour normalization")
# Verify the regularization and Toda identities independently of using them
# to evaluate determinants. Derivatives via sums of column replacements.
a = [mu[j]+(-1)**j*mp.gamma(j+mp.mpf('.5'))/(k*t**(j+mp.mpf('.5')))
     for j in range(len(mu))]
def det(n,shifts=()):
    if len({j+shifts.count(j) for j in range(n)}) < n:
        return mp.mpf(0)
    return mp.det(mp.matrix([[a[i+j+shifts.count(j)] for j in range(n)] for i in range(n)]))
tau = [1]+[det(n) for n in range(1,k+1)]
for n in range(1,k):
    d1 = sum(det(n,(j,)) for j in range(n))
    d2 = sum(det(n,(i,j)) for i in range(n) for j in range(n))
    e = abs((tau[n]*d2-d1*d1)/(tau[n-1]*tau[n+1])-1)
    if e > mp.mpf('1e-24') or tau[n] <= 0 or tau[n+1] <= 0:
        raise ArithmeticError((n,e))
print("Toda and leading signs OK through size",k)

# Model with one conjugate pair. The two nonzero eigenvalues of
# 2(Re(v)Re(v)^T-Im(v)Im(v)^T) are computed by a 2 by 2 reduction.
def model(k):
    t = mp.log(k)**2/k
    w = mp.mpc('2','.6')
    prev, val = 0, (t/mp.pi)**mp.mpf('.25')*mp.exp(-t*w*w/2)
    tr, norm, cross = 0, 0, 0
    for j in range(2*k-1):
        if j%2 == 0:
            tr += val.real**2-val.imag**2
            norm += abs(val)**2
            cross += 2*val.real*val.imag
        prev,val = val,(mp.sqrt(2*t)*w*val-mp.sqrt(j)*prev)/mp.sqrt(j+1)
    loss = mp.sqrt(norm*norm-cross*cross)-tr
    return mp.log1p(loss)/mp.sqrt(k*t)

for k in (64,256,1024,4096,16384):
    print("model",k,"rate",mp.nstr(model(k),9),"limit 2.4")
