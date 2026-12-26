"""Exact models of VI. Test the primal/dual identity and column detection."""
from fractions import Fraction as Q
from sympy import Matrix

if not __debug__:
    raise RuntimeError("Run without -O")


def product(a,b):
    return [sum(a[j]*b[i-j] for j in range(len(a)) if 0<=i-j<len(b))
            for i in range(len(a)+len(b)-1)]


def model(A, B, m):
    # variables 2 (A copies), 1 (B copies), (3+4i)/5 and conjugate (m copies)
    e=[Q(1)]
    for factor in [[1,2]]*A+[[1,1]]*B+[[1,Q(6,5),1]]*m:
        e=product(e,factor)
    h=[Q(1)]
    for k in range(1,151):
        h.append(sum((-1)**(j+1)*e[j]*h[k-j] for j in range(1,min(k+1,len(e)))))
    def det(seq,n,r):
        return Matrix(r,r,lambda i,j:seq[n+j-i] if 0<=n+j-i<len(seq) else 0).det()
    for n in range(1,A+B+2):
        for r in range(1,10):
            assert det(e,n,r)==det(h,r,n)
        col=[det(h,r,n) for r in range(70,141)]
        if n<=A:
            assert min(col)>0
        if n==A+1 and not B:
            assert min(col)<0<max(col)
    for a in [2]*A+[1]*B:
        h=[b-a*c for b,c in zip(h[1:],h)]
    assert all(min(h[k:k+10])<0<max(h[k:k+10]) for k in range(70,130))
    print("OK: duality and oscillating filtered sequence", A,B,m)


for params in [(0,0,1),(2,0,1),(1,1,1),(2,1,2)]:
    model(*params)
