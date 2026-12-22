

from fractions import Fraction as F
from math import factorial

Z = F(0)
c = F(87, 64)

def test(name, ok):
    assert ok, name
    print("PASS", name)

def exp_lo(v, N=80):
    return sum((v**k/factorial(k)
                for k in range(N)), Z)

def exp_hi(v, N=80):
    return exp_lo(v,N) + (
        v**N/factorial(N)/(1-v/F(N+1))
    )

def atan(n, d):
    return sum(
        (F((-1)**k,(2*k+1)*d**(2*k+1))
         for k in range(n)), Z
    )

pi = 16*atan(62,5)-4*atan(63,239)
test("pi_lower", pi>F(157,50))

def xlow(a, r, s):
    assert s*s<a
    return pi*exp_lo(
        4*(a*s-F(3,8)*r*r/s)
    )

# Geometria q=(x+119*kappa)^(-1).
for r,d,s,im,Tmax,D,sl in [
    (F(1,5),F(9,50),F(1085,1000),
     F(9,100),F(5,4),370,F(1076,1000)),
    (F(6,25),F(11,50),F(1067,1000),
     F(1,10),F(127,100),300,F(1057,1000))
]:
    assert im**2>r*r-d*d
    assert Tmax*Tmax>c+r
    assert 6*Tmax*im+F(1,10)<1

    left = xlow(c-r,r,sl)
    right = xlow(c-d,r,s)-119*F(3,5)
    test("denominator_"+str(r),
         min(left,right)>D)

# Exact formal coefficients of log Q(w).
def data(N):
    lw = [Z]+[F((-1)**(n+1),n)
              for n in range(1,N+1)]
    rr = [F((-1)**n,n+1)
          for n in range(N+1)]
    J = [F(1)]
    a = F(1)

    for n in range(1,N+1):
        a *= (-F(1,3)-(n-1))/n
        J.append(a/(n+1))

    def lg(f):
        out=[Z]*(N+1)
        for n in range(1,N+1):
            out[n]=f[n]-sum(
                F(k,n)*out[k]*f[n-k]
                for k in range(1,n)
            )
        return out

    lr,lj=lg(rr),lg(J)
    pw=[[Z]*(N+1) for _ in range(N+1)]
    pw[0][0]=F(1)

    for j in range(1,N+1):
        for n in range(j,N+1):
            pw[j][n]=sum(
                pw[j-1][k]*lw[n-k]
                for k in range(n+1)
            )
    return lw,lr,lj,pw

def majorants(N,theta,H):
    lw,lr,lj,pw=data(N)
    out=[Z]*(N+1)

    for n in range(1,N+1):
        p={
            (0,0):119*lr[n]+lw[n]/4,
            (0,n):F((-1)**(n+1),n)
        }
        for j in range(1,n+1):
            v=(
                119*lj[j]
                -F(1,3)*F((-1)**(j+1),j)
            )*pw[j][n]
            p[(j,0)]=p.get((j,0),Z)+v

        if n==1:
            p[(0,0)]+=F(119,2)
            p[(1,0)]+=F(119,6)

        out[n]=sum(
            abs(v)*theta**i*H**j
            for (i,j),v in p.items()
        )
    return out

def Qmajor(D):
    theta,H = (
        (F(24,100),F(101,100))
        if D==300
        else (F(21,100),F(1005,1000))
    )

    d=majorants(50,theta,H)
    a=[F(1)]
    for n in range(1,51):
        a.append(sum(
            F(k,n)*d[k]*a[n-k]
            for k in range(1,n+1)
        ))

    result=F(1)
    rising=1
    for n in range(1,51):
        rising*=119+n
        result+=a[n]*rising/D**n
    return result

d60=majorants(
    60,F(21,100),F(1005,1000)
)
logQ = sum(
    d60[n]*F(2,5)**n for n in range(1,61)
) + 170*F(4,5)**61/(1-F(4,5))

test("Q_on_2_over_5",
     logQ<F(13,2) and exp_hi(F(13,2))<700)

test("B50_outer_0p2",Qmajor(370)<100)
test("B50_outer_0p24",Qmajor(300)<3400)

# Exterior constants.
r=F(3,20)
assert xlow(c-r,r,F(1099,1000))>620
assert (c+r)**3<4
assert 4*exp_hi(8)<12000

d0=119*F(3,5)/620
d24=119*F(3,5)/300

ref0=942+30+1+120*d0/(1-d0)
ref24=1413+60+1+120*d24/(1-d24)

test("M1200",ref0+7<1200)
test("M10000",ref24<10000)
test("M100000",12000+ref0+7<100000)

# Gamma: all decisions are rational.
D=F(600)
Y=230
rQ=F(2,5)
gamma=F(7,20)
alpha=F(9,80)

prod=1
for n in range(120,171):
    prod*=n

local=700*prod/(rQ*D)**51/(
    1-Y/(rQ*D)
)

# exp(-80.5) <= (1000/2718)^80 * 48/79
eTail=F(1000,2718)**80*F(48,79)
v=1-gamma-alpha

far=eTail*v**(-120)*(
    1+F(240,D)*F(201,200)/v
    +F(120*121,D**2)*F(201,200)**2/v**2
)

poly=eTail*(1-gamma)**(-120)*Qmajor(
    D*(1-gamma)
)

assert (
    6*F(11,4)**14*F(1000,2718)**600
    <F(1,10**200)
)

test("B_minus_B50",
     local+far+poly+F(1,10**200)
     <F(1,200))

print("LOCAL",float(local))
print("GAMMA",float(far))
print("POLY",float(poly))

# Exact infinite Ddtail.
A=F(1,64)
H=F(1,20)
V=F(29,200)
m=79
q=(A+2*H)/V

assert q==F(185,232)

Ddtail=H**2/V**2*q**m*(
    F((m+1)*(m+2))/(1-q)
    +2*(m+2)*q/(1-q)**2
    +2*q*q/(1-q)**3
)

test("Ddtail_infinite",Ddtail<F(1,10000))
print("Ddtail",float(Ddtail))

