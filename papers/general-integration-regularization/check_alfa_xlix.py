"""Checks for Alfa XLIX. Python 3 + SymPy. Run without -O.
No estimates of the uniform remainders are inferred from these tests.
"""
import sympy as sp
from math import comb, factorial
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Run without -O")

z, u = sp.symbols("z u")
c = 2
x = 24


def apply(p):
    return sp.expand((z-c)*p-z*p.diff(z))


def orbit(p, n):
    out = []
    for _ in range(n):
        out.append(p)
        p = apply(p)
    return out


@lru_cache(None)
def power_moment(k, l, m):
    if m == 1:  # genuine integral after multiplying by exp(x)
        n = k+c-1
        return sum(factorial(n)*x**j//factorial(j) for j in range(n+1))
    # For larger m use an auxiliary discrete ordered measure for row algebra.
    return sum((x+t)**k*t**l*(t+2) for t in range(1,m+4))


def moment(p, l, m):
    return sum(co*power_moment(k,l,m) for (k,),co in sp.Poly(p,z).terms())


def rows(cols, m, d):
    top = [[sp.diff(p,z,i).subs(z,x) for p in cols] for i in range(d)]
    lower = [[moment(p,l,m) for p in cols] for l in range(m)]
    return sp.Matrix(top+lower)


def mellin(p):
    return sp.Poly(sum(co*sp.rf(u,k) for (k,),co in sp.Poly(p,z).terms()),u).as_expr()


def jets(cols, roots):
    fs = [mellin(p) for p in cols]
    return sp.Matrix([[sp.expand(sp.diff(f,u,j).subs(u,b))/factorial(j) for f in fs]
                      for b,h in roots for j in range(h)])


def kernel(m,d,s):
    # Uses no Mellin identity: null columns from the last m constraints.
    cols, factors = [], []
    for b in range(s):
        base = [sp.expand((z-x)**d*z**(b+j)) for j in range(m+1)]
        if m:
            mat = sp.Matrix([[moment(t,l,m) for t in base] for l in range(m)])
            sol = mat[:,:-1].inv()*(-mat[:,-1])
            q = (-1)**m*sol[0]
            col = base[-1]+sum(sol[l]*base[l] for l in range(m))
        else:
            q, col = sp.Integer(1), base[0]
        assert q > 0
        factors.append(q)
        cols.append(sp.expand((-1)**(m+d)*col/q))
    return cols, factors


def compare():
    cases = [[(-2,1),(0,1),(3,1)],[(1,1),(3,1)],[(2,3)],
             [(-1,2),(4,1)],[(2+sp.I,1),(2-sp.I,1)],
             [(1+sp.I,2),(1-sp.I,2)],[(1,1),(3,1),(2+sp.I,1),(2-sp.I,1)]]
    checked = 0
    for m in range(4):
        for d in [1,2,4]:
            j = m+d
            normal = rows(orbit(sp.Integer(1),j),m,d).det()
            assert normal > 0
            for roots in cases:
                p = sp.Integer(1)
                for b,h in roots:
                    for _ in range(h):
                        p = sp.expand(apply(p)-(b-c)*p)
                s = sum(h for b,h in roots)
                base = [z**l for l in range(s)]
                denom = jets(base,roots).det()
                assert sp.expand(denom-sp.prod((b-a)**(h*t)
                        for i,(b,h) in enumerate(roots) for a,t in roots[:i])) == 0
                cols, factors = kernel(m,d,s)
                direct = rows(orbit(p,j),m,d).det()/normal
                ratio = sp.prod(factors)*jets(cols,roots).det()/denom
                assert sp.cancel(direct-ratio) == 0
                checked += 1
    print(checked,"exact determinant comparisons, including confluent complex nodes")


def left_identity():
    # The joint average on common points vs. separate shifted averages.
    from itertools import combinations
    B = list(range(x+1,x+7))
    n = 0
    for m in [1,2,3]:
        for d in [1,3]:
            for s in [2,3,4]:
                t = [sp.Rational(i,3) for i in range(1,s+1)]
                pts = list(combinations(B,m))
                # y=z-x in this algebra test.
                W = [sp.prod((v-w)**2 for w,v in combinations(row,2))*
                     sp.prod((v-x)**d*(v-x+2) for v in row) for row in pts]
                def expval(b,values):
                    weights = [p*sp.prod(row)**b for row,p in zip(pts,W)]
                    return sp.cancel(sum(p*y for p,y in zip(weights,values))/sum(weights))
                def factor(row,a):
                    return sp.prod(1-a/v for v in row)
                mat = sp.Matrix([[a**b*expval(b+1,[factor(row,a) for row in pts])
                                  for b in range(s)] for a in t])
                rhs = sp.prod(v-w for w,v in combinations(t,2))*expval(
                    s,[sp.prod(factor(row,a) for a in t) for row in pts])
                assert mat.det()==rhs and rhs>0
                n += 1
    print(n,"common-point determinant identities in rational arithmetic")


def gamma_split():
    # Test (49.3) for the actual integral rows, including complex beta.
    # The right integral is evaluated as a divided difference determinant
    # and compared to the full polynomial functional minus the left part.
    from mpmath import mp
    mp.dps = 65
    a = mp.mpf('1.75')
    n = 0

    @lru_cache(None)
    def moment_tail(d,b,v,l):
        def fn(w):
            return sum(comb(d,i)*(-a)**(d-i)*mp.gammainc(c+b+i+w,a,mp.inf)
                       for i in range(d+1))
        return mp.diff(fn,v,l)

    for m in (1,2,3):
        for d in (1,4):
            for b in (0,1,2):
                moments = mp.matrix([[moment_tail(d,b+k,0,l) for k in range(m+1)]
                                     for l in range(m)])
                base = moments[:,:m]
                coeff = list(mp.lu_solve(base,-moments[:,m]))+[mp.mpf(1)]
                q = (-1)**m*coeff[0]
                denominator = mp.det(moments[:,1:])
                assert abs(denominator/mp.det(base)/q-1)<mp.mpf('1e-49')
                for beta in [mp.mpf('.25'),mp.mpf('2'),mp.mpf('3.5'),
                             mp.mpc('2','1.25'),mp.mpf('-.5')]:
                    v = beta-c
                    row = mp.matrix([[moment_tail(d,b+k,v,0) for k in range(m+1)]])
                    joined = mp.matrix(m+1,m+1)
                    joined[:m,:] = moments
                    joined[m:,:] = row
                    right = (-1)**(m+d)*mp.det(joined)/(denominator*mp.gamma(beta))
                    full = left = mp.mpf(0)
                    for k in range(m+1):
                        for l in range(d+1):
                            v0 = coeff[k]*(-1)**(m+d)*comb(d,l)*(-a)**(d-l)/q
                            full += v0*mp.rf(beta,b+k+l)
                            left += v0*mp.gammainc(beta+b+k+l,0,a)/mp.gamma(beta)
                    assert abs(full-left-right)<mp.mpf('1e-42')*(1+abs(full))
                    n += 1
    print(n,"Mellin splits with upper gamma moments (numerical)")


if __name__ == "__main__":
    compare()
    left_identity()
    gamma_split()
