"""Rational audit of the double elimination, complementary minors and rescaling."""
from itertools import combinations
from functools import lru_cache
from random import Random
from sympy import Matrix, Rational as R, eye, I, factorial

def check(n,h,rng):
    a={j:R(rng.randint(-200,200),17) for j in range(-n,3*n+1)}
    w=R(5,3)
    rho=R(7,11)
    M=2*n-1-h
    p=h//2+1
    v={j:w**j*x for j,x in a.items()}
    co=Matrix(n,n,lambda i,j:v[-h+i+1+j]).inv()*Matrix([-v[-h+i] for i in range(n)])
    c=[1]+list(co)
    assert all(sum(c[l]*v[u+l] for l in range(n+1))==0 for u in range(-h,M-n+1))
    C=Matrix(p,p,lambda i,j:c[i-j] if i>=j else 0)
    V=Matrix(p,p,lambda i,j:v[-i-j])
    B=C*V*C.T
    for i in range(p):
        for j in range(p):
            x=sum(c[l]*c[b]*v[l+b-i-j] for l in range(i+1,n+1) for b in range(j+1,n+1))
            x-=sum(c[l]*c[b]*v[l+b-i-j] for l in range(M-n+i+j+1,n+1) for b in range(n+1))
            assert B[i,j]==x
    A=Matrix(p,p,lambda i,j:a[-i-j]*rho**(i+j)/(factorial(i)*factorial(j)))
    U=C.inv()
    def comp(t):return tuple(j for j in range(p) if j not in t)
    @lru_cache(None)
    def coefficient(i,j):
        result=(-1)**(sum(i)+sum(j))*C.extract(comp(j),comp(i)).det()
        assert result==U.extract(i,j).det()
        return result
    @lru_cache(None)
    def minor(i,j):return B.extract(i,j).det()
    total=0
    z=I*R(2,7)
    count=0
    for s in range(p+1):
        ids=list(combinations(range(p),s))
        for i in ids:
            val=sum(coefficient(i,j)*minor(j,k)*coefficient(i,k) for j in ids for k in ids)
            for x in i:val*=(rho*w)**(2*x)/factorial(x)**2
            assert val==A.extract(i,i).det()
            total+=z**s*val
            count+=1
    assert (total-(eye(p)+z*A).det()).expand()==0
    return count

if __name__=='__main__':
    rng=Random(350715)
    trials=[(n,h) for n in (6,9,12,16) for h in range(2,min(10,n))]
    print('systems',len(trials),'principal minors including empty',sum(check(n,h,rng) for n,h in trials),'OK')
