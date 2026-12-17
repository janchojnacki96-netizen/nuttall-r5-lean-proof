"""Exact finite checks for (102.2)-(102.4) and the improved cost (103.3)."""
from fractions import Fraction as F
from math import comb
import sympy as sp


def shifts():
    z=sp.Symbol("z")
    hs=[sp.S(0),sp.Rational(1,10**18),sp.Rational(1,10**18),sp.Rational(1,7)]
    ps=[2-3*z,3+4*z,z**2-4,sp.S(-2)]
    # Group equal nodes first, with multiplicities determined by the degrees.
    nodes=[hs[0]]*2+[hs[1]]*3+[hs[-1]]
    data=list(zip([hs[0],hs[1],hs[-1]],[ps[0],ps[1]+ps[2],ps[-1]]))
    n=len(nodes)
    S=sp.eye(n)[:,1:].row_join(sp.zeros(n,1)).T
    # S is the upper shift
    assert S[0,1]==1 and S**n==sp.zeros(n)
    D=S-sp.diag(*nodes)
    def basis(values):
        out=[]
        for h in nodes:
            out.append(sum(p.subs(z,0) for t,p in values))
            values=[(t,sp.expand(sp.diff(p,z)+(h-t)*p)) for t,p in values]
        assert all(p==0 for t,p in values)
        return sp.Matrix(out)
    b=basis(data)
    for m in (1,2,7,23,53):
        vals=[]
        for t,p in data:
            u=p
            for _ in range(m):
                u=sp.expand((1+t)*u-sp.diff(u,z))
            formula=sum((-1)**j*comb(m,j)*(1+t)**(m-j)*sp.diff(p,z,j)
                        for j in range(min(m,sp.degree(p,z))+1))
            assert sp.expand(u-formula)==0
            vals.append((t,u))
        T=(sp.eye(n)-D)**m
        assert T*b==basis(vals)
        U=T.inv()
        assert U*basis(vals)==b
        for i in range(n):
            for j in range(i,n):
                assert 0<=U[i,j]<=comb(m+j-i-1,j-i)
    return 5


def products():
    count=0
    for n in range(1,9):
        S=sp.zeros(n)
        for i in range(n-1):
            S[i,i+1]=1
        D=S-sp.diag(*[sp.Rational(i%3,6) for i in range(n)])
        P=sp.eye(n)
        g=sp.Rational(1,6)
        for l in range(1,11):
            a=sp.Rational(1,2) if l%2 else -sp.Rational(1,6)
            P=P*(a*sp.eye(n)+D).inv()
            for i in range(n):
                assert sum(abs(P[i,j]) for j in range(n))<=comb(l+n-1,n-1)/g**(l+n-1)
            count+=1
    return count


def isolate():
    # log scores chosen as rational slopes and intercepts.
    A=10**8
    gap=10**6
    pairs=[(F(0),0),(F(1,4),-A//4),(F(-1,5),A//5)]
    def scores(m):
        return [s*m+b for s,b in pairs]
    out=sum(1+2*gap/abs(s-t) for i,(s,b) in enumerate(pairs) for t,_ in pairs[:i])
    assert out < 2*(A//8)
    for m in (A-A//8,A+A//8):
        vals=scores(m)
        assert all(abs(a-b)>gap for i,a in enumerate(vals) for b in vals[:i])
    return 2


if __name__=="__main__":
    print("transforms",shifts(),"products",products(),"separations",isolate())
