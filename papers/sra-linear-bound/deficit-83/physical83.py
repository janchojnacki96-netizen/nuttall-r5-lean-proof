"""Physical series of stage 83. Requires SymPy and python-flint.

We write c[n,j] = [v**n u**j] D. The Arb enclosure of H3 is the
one printed by the independent continuous Toda calculation, series81.py.
This script tests the formal change of variables, not the comparison with
the actual integer threshold.
"""
import sympy as sp
from flint import arb, ctx

if not __debug__:
    raise SystemExit("Run without -O")


def symbolic():
    v,d,H,lam,beta,b = sp.symbols("v d H lambda beta b")
    # At u=0: s=S, f=p/u. Differentiate the two implicit equations.
    s = 1-v
    s1 = v*(beta-sp.log(s))
    f1 = 2*H*v/s + d*(lam-b) - d*(sp.log(s)-b)
    D0 = 4*d/s
    D1 = 4*(f1/s-d*s1/s**2)
    # Coefficient of v**n in v*log(1-v)/(1-v)**2 is n*(1-H_n).
    # Check it by a finite difference: change from n-1 equals -H_{n-1}.
    n,Hn = sp.symbols("n Hn",positive=True)
    assert sp.simplify(n*(1-Hn)-(n-1)*(1-Hn+1/n)+(Hn-1/n))==0
    A = sp.series(D0,v,0,7).removeO().expand()
    B = sp.series(D1,v,0,7).removeO().expand()
    for i in range(7):
        assert A.coeff(v,i)==4*d
        target = 4*d*(lam+(1-i)*sp.harmonic(i)+i-i*beta)+8*i*H
        assert sp.expand(B.coeff(v,i)-target)==0

    # Minimum of the local phase, through degree two in epsilon.
    p,y,g,g2,B0,N3 = sp.symbols("p y g g2 B0 N3")
    S = y+p
    T = (N3+B0*p/2+p**2+(sp.Rational(1,6)-p/4)*y**2
         +(g2/2+p-p*g/2)*y-y**3/24+p**3/3-(g*y/2-p*S)**2/(2*S))
    local = (N3+B0*p/2+p**2-p**3/6+(g2/2+p-p**2/2)*y
             +(sp.Rational(1,6)-p/4)*y**2-y**3/24-g**2*y**2/(8*S))
    assert sp.cancel(T-local)==0
    # y'(0)=-1 for y=sqrt(y0**2+p**2)-p.
    q21 = B0/2+2*y/3-g2/2-y*y/8+g*g/4
    assert sp.cancel((T.diff(p)-T.diff(y)).subs(p,0)-q21)==0
    print("Symbolic: D(0,v), derivative in u through v^6, harmonic recurrence, T(p), T'(0) OK")


class Jet:
    """Rectangular truncation. Keys (i,j) correspond to v**i u**j."""
    N, J = 6, 3

    def __init__(self, x):
        if isinstance(x, dict):
            self.a = x
        elif isinstance(x, Jet):
            self.a = x.a
        else:
            self.a = {(0,0):arb(x)}

    def __getitem__(self, key):
        return self.a.get(key, arb(0))

    def __add__(self, other):
        y = self.a.copy()
        for key,c in Jet(other).a.items():
            y[key] = y.get(key,0)+c
        return Jet(y)

    __radd__ = __add__

    def __neg__(self):
        return Jet({key:-c for key,c in self.a.items()})

    def __sub__(self, other):
        return self+(-Jet(other))

    def __rsub__(self, other):
        return Jet(other)+(-self)

    def __mul__(self, other):
        y = {}
        other = Jet(other)
        for (n,j),c in self.a.items():
            for (m,k),b in other.a.items():
                if n+m<=self.N and j+k<=self.J:
                    key = (n+m,j+k)
                    y[key] = y.get(key,0)+c*b
        return Jet(y)

    __rmul__ = __mul__

    def elementary(self, logarithm):
        assert self[0,0] == 1
        x = Jet({key:a for key,a in self.a.items() if key!=(0,0)})
        power, value = Jet(1), Jet(0 if logarithm else 1)
        for i in range(1,self.N+self.J+1):
            power = power*(-x)
            value = value + power*(-arb(1)/i if logarithm else 1)
        return value

    def log(self):
        return self.elementary(True)

    def inv(self):
        return self.elementary(False)


def physical():
    ctx.prec = 300
    y = arb.pi()/arb(8).sqrt()
    b = arb(2).log()
    d,lam,beta = y-1,y.log(),(4/arb.pi()).log()
    g = arb(1)/2+b
    g2 = -arb(7)/8+b/4+3*b*b/4+arb.pi()**2/24
    N = (1-3*b)/2
    B0 = -3-b+b*b/2+arb.pi()**2/12
    N3 = arb(11)/12+b/4-5*b*b/4-arb.pi()**2/24
    H = N+g*y/2
    H2 = N3+y*(g2/2-g*g/8)+y*y/6-y**3/24
    H3 = arb("0.00493321598606859507831773005879165678","4e-39")
    q21 = B0/2+2*y/3-g2/2-y*y/8+g*g/4

    def Q(e,p):
        # Terms of total degree >=4 do not affect [u^j] for j<=3.
        q0 = Jet(d)+p*(lam-b)-p*p*(1/(2*y))
        q1 = Jet(H)+p*(b-g/2)+p*p*(g/(4*y))
        return q0 + e*(q1+e*(Jet(H2)+p*q21+e*H3))

    v = Jet({(1,0):arb(1)})
    u = Jet({(0,1):arb(1)})
    S, F = 1-v, Jet(d)
    # F=p/u. One simultaneous substitution gains one power of u.
    for step in range(4):
        p = u*F
        e = 2*u*v*S.inv()
        S1 = 1-v+u*v*(Jet(beta)-(S+2*u*v*p).log())
        F1 = Q(e,p)*(1+u*(S.log()-b)).inv()
        if step==3:
            for i in range(7):
                for j in range(4):
                    assert (S1-S)[i,j].contains(0) and (F1-F)[i,j].contains(0)
        S, F = S1,F1
    D = 4*F*(S+2*u*u*v*F).inv()
    print("Arb: c[n,j]=[v^n u^j]D, j=0,1,2,3")
    h = arb(0)
    for n in range(7):
        if n:
            h += arb(1)/n
        assert (D[n,0]-4*d).contains(0)
        assert (D[n,1]-4*d*(lam+(1-n)*h+n-n*beta)-8*n*H).contains(0)
        print("n=%d" % n, *(D[n,j].str(32) for j in range(4)))
    # Checks against the previously obtained physical families.
    for key,val in [((1,1),"1.36565198348689"),((1,2),"0.04832270799733"),
                    ((2,1),"2.02047281434742"),((2,2),"1.63998959864539"),
                    ((2,3),"-1.11661102615901")]:
        assert abs(D[key]-arb(val))<arb("1e-13")
    print("Checks of implicit system and previous constants OK")
    print("c[3,2] =",D[3,2].str(42))
    print("c[3,3] =",D[3,3].str(38))


if __name__=="__main__":
    symbolic()
    physical()
