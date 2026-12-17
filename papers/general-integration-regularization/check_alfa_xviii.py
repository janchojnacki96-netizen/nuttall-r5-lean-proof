"""Independent checks for Alfa XVIII. Run with Python 3, mpmath and sympy."""
import itertools
import mpmath as mp
import sympy as sp

if not __debug__:
    raise RuntimeError("Run without -O")

mp.mp.dps = 65

# Integrate on a curved cut from 2i to -2i, with the opposite orientation
# for its right bank. The factor sin(t) cancels from dw/T(w).
def average(func):
    def density(t):
        c, s = mp.cos(t), mp.sin(t)
        w = s*s + 2j*c
        return func(w)*(2j-2*c)/mp.sqrt(4+s*s+4j*c)/(mp.pi*1j)
    return mp.quad(density, [0, mp.pi/2, mp.pi])

checks = [
    (lambda w: 1, 1),
    (lambda w: 2/w-1, 0),
    (lambda w: 2-w, 2),
    (mp.log, 0),
    (lambda w: w*mp.log(w), -2),
    (lambda w: w*(mp.log(w)**2+2*mp.log(w)), -8*mp.log(2)),
    (lambda w: (2/w-1)/(w-2), -mp.mpf("0.5")),
]
errors = [abs(average(fn)-target) for fn, target in checks]
assert max(errors) < mp.mpf("1e-54")
print("H1 curved cut:", len(errors), "max residual", mp.nstr(max(errors), 4))

# Solve the endpoint equation through second order, then differentiate
# the parametrized curve. Unknown third order terms must disappear.
e,k,h,c,b,j,t,V = sp.symbols("e k h c b j t V")
d = k-1
delta = c*e+b*e**2+j*e**3
a = 2*(e-delta)*(1-e)-4*d*sp.log(2)*e**2
eq = (a+sp.pi*d*e).expand()
sol = sp.solve([eq.coeff(e,i) for i in [1,2]], (c,b), dict=True)[0]
assert sp.simplify(sol[c]-1-sp.pi*d/2)==0
assert sp.simplify(sol[b]-d*(sp.pi/2-2*sp.log(2)))==0
De = -k*e**2/(1+k*e)
for W,v,u in [(-2*delta,-2*c,-2*b),(V*e+t*e**3,V,0)]:
    der = (W+De*W.diff(e))/(1+delta+De*delta.diff(e))
    assert sp.simplify(sp.series(der,e,0,3).removeO()-v*e-(u-(k+c)*v)*e**2)==0
print("H1 threshold and both derivatives: PASS")

# Coefficient of the transformed curvature in section 2.
b0,beta,y,z = sp.symbols("b0 beta y z",positive=True)
F=b0*sp.log(1+y/(b0*(1-z)))-y-beta*y**2/2
at0=lambda f:f.subs({y:0,z:0})
curv=1-(at0(F.diff(z,2))-at0(F.diff(z,y))**2/at0(F.diff(y,2)))/b0
assert sp.simplify(curv-b0*beta/(1+b0*beta))==0
print("H2 curvature: PASS")

# Finite complex measure, frozen determinant and exact row/column scaling.
def det(M):
    if not M.rows:
        return mp.mpf(1)
    return mp.det(M)

def K(x, y):
    return mp.exp(x*y/3)+1j*(x-y)/4

def example(h):
    nodes=[-1-h,-1+h,1-h,1+h,3]
    coeff=[1+2j,2-1j,3+1j,-1j,h**6]
    groups=[0,0,1,1,2]
    A=mp.matrix(5)
    for i,j in itertools.product(range(5),repeat=2):
        A[i,j]=K(nodes[i],nodes[j])
    exact=det(mp.eye(5)+A*mp.diag(coeff))
    total=0
    high=mp.mpf(0)
    for n in range(1,6):
        for ix in itertools.combinations(range(5),n):
            T=mp.matrix([[A[i,j] for j in ix] for i in ix])
            orig=det(T)
            weight=mp.fprod(coeff[i] for i in ix)
            total+=orig*weight
            if n>2:
                high+=abs(orig*weight)
            reps={}
            scale=mp.mpf(1)
            E=mp.eye(n)
            for i,index in enumerate(ix):
                group=groups[index]
                if group==2:
                    E[i,i]=h/100
                elif group in reps:
                    E[i,i]=1/h
                    E[i,reps[group]]=-1/h
                else:
                    reps[group]=i
                scale*=E[i,i]
            assert abs(det(E*T*E.T)/scale**2-orig)<mp.mpf("1e-48")
    assert abs(exact-(1+total))<mp.mpf("1e-48")
    masses=[coeff[0]+coeff[1],coeff[2]+coeff[3]]
    centers=[mp.mpf(-1),mp.mpf(1)]
    frozen=det(mp.eye(2)+mp.matrix([[K(x,y) for y in centers] for x in centers])*mp.diag(masses))
    return high,abs(exact-frozen)

last=None
for n in (3,4,5,6):
    h=mp.mpf(10)**(-n)
    high,err=example(h)
    print("h =",mp.nstr(h,2),"sum n>=3 / h^2 =",mp.nstr(high/h**2,10),
          "freezing error / h =",mp.nstr(err/h,10))
    if last:
        assert high<last[0]/90 and err<last[1]/9
    last=high,err

assert mp.exp(2*mp.pi+mp.log(4)/100)<544
print("Fredholm and amplitude checks: PASS. No verification of theta contour estimates.")
