#!/usr/bin/env python3
# S03/R: signed Gamma(50), nonlinear L' basis.
# Full theta, alpha=3/2, m=120.
# Uniform t in [11/8, 23/16], all j <= 100.
# No t-microcells, no external packages.

import sys
from fractions import Fraction as F
from math import factorial, isqrt

sys.set_int_max_str_digits(0)

K = 164
NW = 50
SC = 10**95
ZERO, ONE = F(0), F(1)
center = F(45, 32)
R = F(581, 4000)
RO = F(4, 25)

def fl(a, b):
    return a // b

def ce(a, b):
    return -((-a) // b)

class I:
    __slots__ = ("a", "b")

    def __init__(self, a, b=None, raw=False):
        if raw:
            self.a, self.b = a, b
        else:
            a = F(a)
            if b is None:
                b = a
            b = F(b)
            self.a = fl(a.numerator * SC, a.denominator)
            self.b = ce(b.numerator * SC, b.denominator)

    def __add__(a, b):
        b = iv(b)
        return I(a.a+b.a, a.b+b.b, True)

    __radd__ = __add__

    def __neg__(a):
        return I(-a.b, -a.a, True)

    def __sub__(a, b):
        return a + -iv(b)

    def __rsub__(a, b):
        return iv(b) + -a

    def __mul__(a, b):
        b = iv(b)
        p = [
            a.a*b.a, a.a*b.b,
            a.b*b.a, a.b*b.b
        ]
        return I(fl(min(p), SC), ce(max(p), SC), True)

    __rmul__ = __mul__

    def inv(a):
        assert a.a > 0 or a.b < 0
        if a.b < 0:
            return -(-a).inv()
        return I(
            fl(SC*SC, a.b),
            ce(SC*SC, a.a),
            True
        )

    def __truediv__(a, b):
        return a * iv(b).inv()

    def __rtruediv__(a, b):
        return iv(b) * a.inv()

    def divint(a, n):
        assert n > 0
        return I(fl(a.a,n), ce(a.b,n), True)

    def sf(a, r):
        r = F(r)
        p, q = r.numerator, r.denominator
        if p >= 0:
            return I(fl(a.a*p,q), ce(a.b*p,q), True)
        return I(fl(a.b*p,q), ce(a.a*p,q), True)

    def upper(a):
        return F(max(abs(a.a),abs(a.b)), SC)

def iv(a):
    return a if isinstance(a, I) else I(a)

class PS:
    def __init__(self, c):
        if isinstance(c, PS):
            self.c = c.c[:]
        elif isinstance(c, list):
            self.c = [iv(v) for v in c]
            self.c += [I(0)]*max(0,K+1-len(c))
        else:
            self.c = [iv(c)]+[I(0)]*K
        self.c = self.c[:K+1]

    def __add__(a,b):
        b = PS(b)
        return PS([a.c[i]+b.c[i] for i in range(K+1)])

    __radd__ = __add__

    def __neg__(a):
        return PS([-v for v in a.c])

    def __sub__(a,b):
        return a+-PS(b)

    def __rsub__(a,b):
        return PS(b)+-a

    def __mul__(a,b):
        b = PS(b)
        out = []
        for n in range(K+1):
            v = I(0)
            for k in range(n+1):
                u,w = a.c[k],b.c[n-k]
                if (u.a==u.b==0 or w.a==w.b==0):
                    continue
                v = v+u*w
            out.append(v)
        return PS(out)

    __rmul__ = __mul__

    def scale(a,r):
        return PS([v.sf(r) for v in a.c])

    def inv(a):
        out = [a.c[0].inv()]
        for n in range(1,K+1):
            v = I(0)
            for k in range(1,n+1):
                if a.c[k].a==a.c[k].b==0:
                    continue
                v = v+a.c[k]*out[n-k]
            out.append(-v*out[0])
        return PS(out)

    def __truediv__(a,b):
        return a*PS(b).inv()

    def __rtruediv__(a,b):
        return PS(b)*a.inv()

    def exp0(a):
        assert a.c[0].a==a.c[0].b==0
        out = [I(1)]
        for n in range(1,K+1):
            v = I(0)
            for k in range(1,n+1):
                if a.c[k].a==a.c[k].b==0:
                    continue
                v = v+a.c[k].sf(k)*out[n-k]
            out.append(v.divint(n))
        return PS(out)

    def log0(a):
        out = [I(0)]
        inv0 = a.c[0].inv()
        for n in range(1,K+1):
            v = a.c[n].sf(n)
            for k in range(1,n):
                v = v-out[k].sf(k)*a.c[n-k]
            out.append(v.divint(n)*inv0)
        return PS(out)

    def der(a,n=1):
        v = a.c[:]
        for _ in range(n):
            v = [v[i+1].sf(i+1) for i in range(K)]
            v.append(I(0))
        return PS(v)

    def l1(a,r,start=0,end=None):
        if end is None:
            end = K+1
        return sum(
            (a.c[k].upper()*r**k for k in range(start,end)),
            F(0)
        )

# I. Rigorous initialization: pi, sqrt(center), exp.
def atan(n,d):
    return sum(
        (F((-1)**k,(2*k+1)*d**(2*k+1))
         for k in range(n)), F(0)
    )

pi_lo = 16*atan(62,5)-4*atan(63,239)
pi_hi = 16*atan(63,5)-4*atan(62,239)
pi = I(pi_lo,pi_hi)

def exlo(v,n=80):
    return sum((v**k/F(factorial(k))
                for k in range(n)),F(0))

def exhi(v,n=80):
    return exlo(v,n) + (
        v**n/F(factorial(n))
        /(1-v/F(n+1))
    )

def xlower(a,b,s):
    assert s*s<a
    return pi_lo*exlo(
        4*(a*s-F(3,8)*b*b/s)
    )

assert xlower(F(997,800),F(4,25),F(1116,1000))>790
assert xlower(F(981,800),F(9,50),F(1106,1000))>655
assert xlower(F(965,800),F(1,5),F(1098,1000))>590

assert F(19,100)*4*F(965,800)*F(1098,1000)>1
assert F(1003,1000)>1/(1-F(3,1180))
assert 590-119*F(54,100)>525
assert 655-119*F(54,100)>590
assert 790-119*F(54,100)>725

sl = isqrt(center.numerator*SC*SC//center.denominator)
sqrtc = I(sl,sl+1,True)
u0 = sqrtc.sf(center)

v = u0.sf(4)
term,total = I(1),I(1)

for n in range(1,185):
    term = (term*v).divint(n)
    total = total+term

term185 = (term*v).divint(185)
etail = term185/(I(1)-v/I(186))
exp0 = I(total.a,total.b+etail.b,True)
x0 = pi*exp0

sqr = [sqrtc]
coeff = F(1)
for n in range(1,K+1):
    coeff *= (F(1,2)-(n-1))/n/center
    sqr.append(sqrtc.sf(coeff))

T = PS([I(center),I(1)])
u = T*PS(sqr)
x = PS(x0)*PS(
    [I(0)]+[v.sf(4) for v in u.c[1:]]
).exp0()

theta = 1/(u.scale(4))
kappa = PS(F(1,2))+theta.scale(F(1,6))
H = 2/(2-3/x)
q = 1/(x+119*kappa)

# II. Exact signed coefficients of log Q(w).
def make_log_data(N):
    lw = [F(0)]+[
        F((-1)**(n+1),n) for n in range(1,N+1)
    ]
    r = [F((-1)**n,n+1) for n in range(N+1)]

    j = [F(1)]
    a = F(1)
    for n in range(1,N+1):
        a *= (-F(1,3)-(n-1))/n
        j.append(a/F(n+1))

    def slog(a):
        out = [F(0)]*(N+1)
        for n in range(1,N+1):
            out[n] = a[n]-sum(
                (F(k,n)*out[k]*a[n-k]
                 for k in range(1,n)),F(0)
            )
        return out

    lr,lj = slog(r),slog(j)
    wp = [[F(0)]*(N+1) for _ in range(N+1)]
    wp[0][0] = F(1)

    for m in range(1,N+1):
        for n in range(m,N+1):
            wp[m][n] = sum(
                wp[m-1][k]*lw[n-k]
                for k in range(n+1)
            )

    return lw,lr,lj,wp

lw,lr,lj,wp = make_log_data(NW)

tp = [PS(1)]
hp = [PS(1)]
for n in range(1,NW+1):
    tp.append(tp[-1]*theta)
    hp.append(hp[-1]*H)

d = [PS(0)]*(NW+1)

for n in range(1,NW+1):
    if n==1:
        d[n] = PS(F(1,4))+H-theta.scale(F(1,3))
        continue

    a = PS(119*lr[n]+lw[n]/4)
    a = a+hp[n].scale(F((-1)**(n+1),n))

    for m in range(1,n+1):
        c = (
            119*lj[m]
            -F(1,3)*F((-1)**(m+1),m)
        )*wp[m][n]
        if c:
            a = a+tp[m].scale(c)
    d[n] = a

c = [PS(1)]
for n in range(1,NW+1):
    v = PS(0)
    for k in range(1,n+1):
        v = v+d[k]*c[n-k]*k
    c.append(v.scale(F(1,n)))

B = PS(1)
qp = PS(1)

for n in range(1,NW+1):
    qp = qp*q*(119+n)
    B = B+c[n]*qp

L = (
    x+471*u+60*T.log0()
    -(1-3/(2*x)).log0()
    +120*(1+119*kappa/x).log0()
    -B.log0()
)

G = L.der(2).log0().der(2)

finite = G.l1(R,0,K-3)
gtail = F(32000)*(R/RO)**(K-3)/(1-R/RO)

assert finite<F(3238,1000)
assert gtail<F(6,100)

# III. Positive majorants, only AFTER signed model.
from math import comb

NLOG = 60
lw2,lr2,lj2,wp2 = make_log_data(NLOG)
th0,H0 = F(19,100),F(1003,1000)

dm = [F(0)]*(NLOG+1)
for n in range(1,NLOG+1):
    p = {
        (0,0):119*lr2[n]+lw2[n]/4,
        (0,n):F((-1)**(n+1),n)
    }
    for m in range(1,n+1):
        v = (
            119*lj2[m]
            -F(1,3)*F((-1)**(m+1),m)
        )*wp2[m][n]
        p[(m,0)] = p.get((m,0),F(0))+v

    if n==1:
        p[(0,0)] += F(119,2)
        p[(1,0)] += F(119,6)

    dm[n] = sum(
        abs(v)*th0**i*H0**j
        for (i,j),v in p.items()
    )

logQ = (
    sum(dm[n]*F(2,5)**n for n in range(1,NLOG+1))
    +170*F(4,5)**(NLOG+1)/(1-F(4,5))
)

assert logQ<F(13,2)
assert exhi(F(13,2))<700

cm = [F(1)]
for n in range(1,NW+1):
    cm.append(sum(
        F(k,n)*dm[k]*cm[n-k]
        for k in range(1,n+1)
    ))

def rising(n):
    v = 1
    for k in range(n):
        v *= 120+k
    return v

def main(D,low=1,high=NW):
    return sum(
        cm[n]*rising(n)/F(D)**n
        for n in range(low,high+1)
    )

assert main(525)<7
assert main(F(725,2))<120
assert main(590,26,50)<F(1,10000)

# |B50|<8 on the larger circle |T-center|=1/5.
# Exact Cauchy bounds for uncomputed coefficients.
rad = F(4,25)
outer = F(1,5)
qr = rad/outer
N = K+1

def cauchy_der_tail(k):
    fall = factorial(N)//factorial(N-k)
    ratio = qr*F(N+1,N+1-k)
    assert ratio<1
    return (
        F(8)*fall*qr**(N-k)
        /(outer**k*(1-ratio))
    )

assert (
    (B-1).l1(rad)+cauchy_der_tail(0)
    <F(853,1000)
)

bd = [F(0)]+[
    B.der(k).l1(rad)+cauchy_der_tail(k)
    for k in range(1,5)
]

assert bd[1]<13
assert bd[2]<205
assert bd[3]<4110
assert bd[4]<100000

# IV. Positive 4-jet of explicit Lref-X.
JJ = 4

def zz(c=0):
    return [F(c)]+[F(0)]*JJ

def add(a,b):
    return [a[i]+b[i] for i in range(JJ+1)]

def mul(a,b):
    return [
        sum(a[j]*b[i-j] for j in range(i+1))
        for i in range(JJ+1)
    ]

def sc(a,v):
    return [v*x for x in a]

def logp(a,den):
    b = zz()
    for n in range(1,JJ+1):
        b[n] = (
            a[n]+sum(
                F(k,n)*b[k]*a[n-k]
                for k in range(1,n)
            )
        )/den
    return b

tmin,tmax = F(997,800),F(1253,800)
U0 = F(1,790)
pmax,p1,p2,p3 = F(8),F(27,10),F(11,10),F(13,10)

assert pmax*pmax>36*tmax and p1*p1*tmin>9
assert p2*2*tmin*F(1116,1000)>3
assert p3*4*tmin*tmin*F(1116,1000)>9

U = [
    U0,
    U0*pmax,
    U0*(pmax*pmax+p1)/2,
    U0*(pmax**3+3*pmax*p1+p2)/6,
    U0*(pmax**4+6*pmax*pmax*p1+3*p1*p1
        +4*pmax*p2+p3)/24
]

thb = F(1,5)
assert thb*4*tmin*F(1116,1000)>1

Th = [thb]
v = F(1)
for n in range(1,JJ+1):
    v *= (F(3,2)+n-1)/n/tmin
    Th.append(thb*v)

Kap = add(zz(F(1,2)),sc(Th,F(1,6)))
Ref = logp(sc(U,F(3,2)),1-F(3,2)*U0)
D = sc(mul(Kap,U),119)
Ref = add(Ref,sc(logp(D,1-D[0]),120))

v = F(1)
power = [F(21,10)]
for n in range(1,JJ+1):
    v *= abs(F(3,2)-(n-1))/n/tmin
    power.append(F(21,10)*v)

Ref = add(Ref,sc(power,471))
Ref = add(
    Ref,
    sc([F(0)]+[
        F(1,n)/tmin**n for n in range(1,JJ+1)
    ],60)
)

ref2,ref3,ref4 = (
    factorial(k)*Ref[k] for k in (2,3,4)
)

assert ref2<1300
assert ref3<8200
assert ref4<93000

# V. Bound G50 on the outer circle.
Bm = F(146,1000)

db2 = bd[2]/Bm+(bd[1]/Bm)**2
db3 = (
    bd[3]/Bm
    +3*bd[2]*bd[1]/Bm**2
    +2*bd[1]**3/Bm**3
)
db4 = (
    bd[4]/Bm
    +(4*bd[3]*bd[1]+3*bd[2]**2)/Bm**2
    +12*bd[2]*bd[1]**2/Bm**3
    +6*bd[1]**4/Bm**4
)

E2,E3,E4 = ref2+db2,ref3+db3,ref4+db4
pmin = 790*(36*tmin-p1)

e0 = E2/pmin
e1 = (E3+9*E2)/pmin
e2 = (E4+18*E3+100*E2)/pmin

Gouter = 5+e2/(1-e0)+e1**2/(1-e0)**2

assert e0<1
assert Gouter<32000

# Additional bounds for the difference of two G quotients.
assert pmin*(1-e0)>22000
assert (9+E3/pmin)/(1-e0)<100
assert (100+E4/pmin)/(1-e0)<25000

# VI. Complete Gamma remainder plus infinite theta tail.
Y = 275
loc = (
    F(700)*rising(51)/F(290)**51
    /(1-F(Y,290))
)

elower = F(2718,1000)
v = F(41,100)

tailQ = elower**(-137)*v**(-120)*(
    1+F(2*120,725)*F(1003,1000)/v
    +F(120*121,725**2)*F(1003,1000)**2/v**2
)

tailPoly = (
    elower**(-137)*2**120
    *(1+main(F(725,2)))
)

assert 1000*elower**(-750)<F(1,10**250)

thetaTail = F(1,10**250)
eps = loc+tailQ+tailPoly+thetaTail

assert eps<F(1,10**11)
assert eps/(Bm-eps)<F(1,10**10)

# Cauchy applies ONLY to log(B/B50).
gap = RO-R
assert gap==F(59,4000)

d2 = 2*F(1,10**10)/gap**2
d3 = 6*F(1,10**10)/gap**3
d4 = 24*F(1,10**10)/gap**4

m0 = F(22000)
r3 = F(100)
r4 = F(25000)

dr = (d3+r3*d2)/(m0-d2)
Gdelta = (
    (d4+r4*d2)/(m0-d2)
    +2*r3*dr+dr**2
)

assert Gdelta<F(1,100000)
assert finite+gtail+Gdelta<F(33,10)

print("SIGNED_G50_FIRST_161",float(finite))
print("G50_OUTER",float(Gouter))
print("G50_CAUCHY_TAIL",float(gtail))
print("FULL_GAMMA_REMAINDER",float(eps))
print("FULL_G_DIFFERENCE",float(Gdelta))
print("FULL_THETA_G_LT_33_OVER_10",True)

# VII. Existing nonlinear inverse, radius 14.
rho = F(57,1000)
r = F(5,7)

S = sum(
    (r**k/F(k+1) for k in range(1,151)),F(0)
)
S += r**151/(F(152)*(1-r))

Uker = exhi(F(33,10)*rho*rho)-1
Rker = 100*Uker*S*S
Kerror = exhi(Rker)-1

assert Kerror<F(17,20)

print("KERNEL_NORM_UPPER",float(Kerror))
print("ALL_j_LE_100_ON_[11/8,23/16]",
      "UNDER_PREVIOUS_ANALYTIC_XI_AND_GAMMA_LEMMAS")
