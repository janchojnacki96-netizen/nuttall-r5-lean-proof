"""Rational bounds and numerical checks of Lambda XI, XI b and XI c. Python + mpmath.
The finite sums and quadratures are diagnostics, not interval certificates.
"""
from fractions import Fraction as Q
import mpmath as mp
from check_lambda_G6 import q

# XI b, finite window. These inequalities use exact rational numbers.
# Input enclosures and completeness are those of G6, not verified here.
def finite_window():
    if len(q)!=200 or not all(a<b for a,b in zip(q, q[1:])):
        raise ArithmeticError("G6 order")
    def bound(n):
        return (1+Q(n-1,20000*512))**(-512)
    cap = sum(map(bound,q[:3]))+197*bound(q[3])
    if not (cap < Q(189,10000) and q[-1]-1>400*300**2):
        raise ArithmeticError("G6 range")
    height, umax = 3*10**12, 15*10**22
    if Q(1,50)-Q(umax,height**2) != Q(1,300):
        raise ArithmeticError("window endpoint")
    # e>8/3, e<11/4. Ratio of the tail terms after the first.
    if not (Q(302,301)**2*Q(3,8)**2 < Q(1,2)
            and 100*2*2*301**2*Q(3,8)**300 < Q(1,10**100)
            and Q(11,4)**5 < 160):
        raise ArithmeticError("tail constants")
    print("rational finite-window bounds OK")
finite_window()

mp.mp.dps = 44
pi = mp.pi
one = mp.mpf(1)
h = one/200
centres = [mp.mpf(v) for v in ("0", "0.3", "1.0", "1.6")]
w = [2*mp.findroot(mp.siegelz, mp.sqrt(v)/20) for v in q[:24]]
if any(abs(t-mp.sqrt(v)/10) > one/500 for t,v in zip(w,q)):
    raise ArithmeticError("seed")
Z = -mp.power(pi, -one/4)*mp.gamma(one/4)*mp.zeta(one/2)/32

def theta(x):
    # Evaluate the series itself on either side. Use parity only below
    # to integrate the normalized function over negative arguments.
    Q = pi*mp.exp(4*x)
    nmax = 7 if x >= 0 else 23
    return mp.exp(x)*mp.fsum(n*n*Q*(2*n*n*Q-3)*mp.exp(-n*n*Q)
                               for n in range(1, nmax+1))/Z

def check(label, error, threshold='1e-24'):
    print(label, mp.nstr(error, 6))
    if abs(error) > mp.mpf(threshold):
        raise ArithmeticError(label)

def rule(n):
    x, weights = mp.gauss_quadrature(n, "legendre")
    return [((s+1)/2,c/2) for s,c in zip(x,weights)]

def composite(nodes, panels, step):
    return [((i+s)*step, weight*step)
            for i in range(panels) for s,weight in nodes]

def xi_ratio(z):
    s = one/2+1j*z/2
    return s*(s-1)*mp.power(pi,-s/2)*mp.gamma(s/2)*mp.zeta(s)/(8*Z)

check("parity error", max(abs(theta(x)-theta(-x))
                           for x in [one/20,one/5,2*one/5]))
nodes = rule(22)
grid = [(x, c*theta(x)) for x,c in composite(nodes,16,one/16)]
check("theta transform error", max(abs(2*mp.fsum(c*mp.cos(z*x) for x,c in grid)
                     - xi_ratio(z)) for z in [0,2+1j/2,w[0],w[3]]))
def S(u):
    return mp.fsum(mp.exp(-h*z*z)*mp.cos(u*z) for z in w)

# Positive and negative means use the same nodes. Only their difference
# is tested for high accuracy. The absolute value has corners.
def halves(u):
    val = [(S(u+sign*x),c) for sign in (-1,1) for x,c in grid]
    return [mp.fsum(c*max(0,s*y) for y,c in val) for s in (1,-1)]

for u in centres:
    plus, minus = halves(u)
    if min(plus,minus) < mp.mpf('0.001'):
        raise ArithmeticError("lost oscillation")
    print("u", mp.nstr(u,4), "S",mp.nstr(S(u),12),
          "two parts",mp.nstr(plus,8),mp.nstr(minus,8))
    check("signed theta mean", plus-minus)

# Von Mangoldt sum includes powers with exponent >= 2.
def mangoldt_table(bound):
    prime = bytearray(b'\1')*(bound+1)
    for p in range(2,bound+1):
        if not prime[p]:
            continue
        for j in range(p*p,bound+1,p):
            prime[j] = 0
        n = p
        while n <= bound:
            yield mp.log(n)/2, mp.log(p)/mp.sqrt(n)
            n *= p

powers = list(mangoldt_table(8192))
def arithmetic(n):
    real_axis = [(x, c*mp.exp(-h*x*x)*((mp.digamma((1+1j*x)/4)).real
                                        -mp.log(pi))/(4*pi))
                 for x,c in composite(rule(n),70,mp.mpf(2))]
    for u in centres:
        arch = mp.fsum(v*mp.cos(u*x) for x,v in real_axis)
        primes = mp.fsum(v*(mp.exp(-(u-x)**2/(4*h))+mp.exp(-(u+x)**2/(4*h)))
                          for x,v in powers)/(8*mp.sqrt(pi*h))
        yield abs(mp.exp(h)*mp.cosh(u)+arch-primes-S(u))

for n in (16,32):
    check("prime-power formula, nodes "+str(n),max(arithmetic(n)),
          '1e-11' if n == 16 else '1e-22')

# Q_w from a numerical primitive on the positive half-axis and reflection.
# p(-v)=conjugate(p(v)) at a real zero. No division at that zero.
def primitive_grid(root):
    panels = 12
    step = one/panels
    nodes = rule(18)
    tail = 0j
    for i in reversed(range(panels)):
        a, b = i*step,(i+1)*step
        def piece(x):
            return (b-x)*mp.fsum(c*theta(x+(b-x)*s)*mp.exp(1j*root*(x+(b-x)*s))
                                  for s,c in nodes)
        for t,c in nodes:
            x = a+step*t
            yield x, step*c*1j*mp.exp(-1j*root*x)*(tail+piece(x))
        tail += piece(a)

pgrid = list(primitive_grid(w[0]))
def projector(z):
    return mp.fsum(v*mp.exp(1j*z*x)+mp.conj(v)*mp.exp(-1j*z*x) for x,v in pgrid)

check("projector at its own node",projector(w[0])-mp.diff(xi_ratio,w[0]))
check("projector at remaining nodes",max(abs(projector(z)) for z in w[1:8]))
check("projector off the axis",projector(2+1j/2)-xi_ratio(2+1j/2)/(2+1j/2-w[0]))

# XI c. Correct three moments by a degree-four polynomial, keeping
# the leading coefficient. Use a close pair from the finite G6 table.
r1,r2 = [2*mp.findroot(mp.siegelz,mp.sqrt(seed)/20) for seed in q[185:187]]
b = mp.mpf('0.4')
root = mp.sqrt(r1*r2-b*b)-1j*b
delta = (r2-r1)**2+4*b*b
def change(y):
    return 1+delta*y/((y-r1**2)*(y-r2**2))
def base(y):
    return mp.fprod(1-y/t**2 for t in w[:4])
def correction(y):
    return base(y)*(1/change(y)-1)
coef = mp.taylor(correction,0,3)
def new_poly(y):
    return base(y)+mp.polyval(coef[::-1], y)
check("rational identity", change(2j)-(2j-root**2)*(2j-mp.conj(root)**2)
      /((2j-r1**2)*(2j-r2**2)))
check("moment matching (0 through 3)",max(abs(c) for c in mp.taylor(
      lambda y: change(y)*new_poly(y)/base(y)-1,0,3)))
new_roots = [mp.findroot(new_poly,t**2) for t in w[:4]]
if not (0 < r2-r1 < 1 and all(y>0 for y in new_roots)
        and all(x<y for x,y in zip(new_roots,new_roots[1:]))):
    raise ArithmeticError("perturbed real roots")
print("perturbed data, gap and max root motion",
      mp.nstr(r2-r1,7),mp.nstr(max(abs(mp.sqrt(y)-z)
                                for z,y in zip(w,new_roots)),7))

# Phase test on that modified transform. Cancel (z-root) analytically.
def isolate(z):
    return (xi_ratio(z)*(z+root)*(z*z-mp.conj(root)**2)*new_poly(z*z)
            /((z*z-r1**2)*(z*z-r2**2)*base(z*z)))
M, time = mp.mpf('8.7'),mp.mpf('0.000002')
def phase_test(phase):
    c = phase*mp.exp(-1j*M*root.real+1j*time*(root**2).imag/2)/isolate(root)
    def wave(z):
        return c*mp.exp(1j*M*z)*isolate(z)
    def packet(z):
        return mp.exp(-time*z*z/2)*(wave(z)+wave(-z)
                   +mp.conj(wave(mp.conj(z))+wave(-mp.conj(z))))
    return (packet(root)**2+packet(mp.conj(root))**2)/(
            2*mp.exp(2*M*b-time*(root**2).real))
check("negative phase",phase_test(1j)+1)
check("positive phase",phase_test(1)-1)

# Explicit sample matrix with two non-real pairs. The diagonal regularizer
# separates eigenvalues from zero. Compare inertia, principal minors and (12).
k = 12
t = mp.mpf('0.47')
def even_values(z):
    values = [(t/pi)**(one/4)*mp.exp(-t*z*z/2)]
    values.append(mp.sqrt(2*t)*z*values[0])
    for n in range(1,2*k-1):
        values.append(mp.sqrt(2*t/(n+1))*z*values[-1]
                      -mp.sqrt(one*n/(n+1))*values[-2])
    return mp.matrix(values[::2])

mat = mp.eye(k)/10
qvec = []
for x,offset in [(1.8,0.6),(5.5,0.7),(3.1,0),(2.2,0),(4.5,0),(6,0)]:
    z = mp.mpc(x,offset)
    e = even_values(z)
    re,im = e.apply(mp.re),e.apply(mp.im)
    if offset:
        mat += 2*(re*re.T-im*im.T)
        qvec.append(mp.sqrt(2)*im)
    else:
        mat += re*re.T
ev = [abs(e) for e in mp.eigsy(mat,eigvals_only=True) if e < 0]
tau = [one]+[mp.det(mat[:j,:j]) for j in range(1,k+1)]
changes = sum(x*y<0 for x,y in zip(tau,tau[1:]))
if changes != len(ev) or len(ev)!=2:
    raise ArithmeticError("inertia and rank")
for p in (one,one/6,one/10):
    if sum(e**p for e in ev)>sum(mp.fdot(v,v)**p for v in qvec):
        raise ArithmeticError("fractional trace bound")
print("synthetic block, negative eigenvalues and sign changes",len(ev),changes)
print("Lambda XI OK")
