"""Exact checks for the sign-to-derivative and Volterra identities. Python 3."""
from fractions import Fraction as F
from functools import lru_cache
from math import factorial as fac


if not __debug__:
    raise SystemExit("Run without -O")


def test(n,h,shift,mixed):
    M, w, offset = 2*n, F(7,3), 2*n+2
    low = M-2*h
    assert 0 < h <= n//2
    eps = F(1,10**(6*n+4)) if mixed else F(0)
    @lru_cache(None)
    def a(l,t):
        i = l+offset
        if i<0:
            return F(0)
        return ((F(3)-t)**i + eps*(F(5)-t)**i)/fac(i)
    def v(l,t):
        return w**l*a(l,t)
    def pairing(p,q,L,t,extra=0):
        return sum(x*y*v(L-i-j-extra,t) for i,x in enumerate(p)
                   for j,y in enumerate(q))
    @lru_cache(None)
    def data(L,t,j):
        if j==0:
            return (F(1),), v(L,t)
        prev, pp = data(L,t,j-1)
        p = [F(0)]+list(prev)
        for k in range(max(0,j-2),j):
            q,pk = data(L,t,k)
            c = pairing(prev,q,L,t,1)/((-1)**k*pk)
            for i,b in enumerate(q):
                p[i] -= c*b
        p = tuple(p)
        norm = (-1)**j*sum(b*v(L-j-i,t) for i,b in enumerate(p))
        assert norm>0
        return p,norm
    def R(L,t,j):
        q,_=data(L,t,j)
        return sum((-1)**(j-i)*c for i,c in enumerate(q))
    def P(L,t,j):
        return data(L,t,j)[1]
    def expansion(p,L,t):
        rem = list(p)
        c = [F(0)]*len(p)
        for j in reversed(range(len(p))):
            c[j] = rem[j]
            for i,b in enumerate(data(L,t,j)[0]):
                rem[i] -= b*c[j]
        assert not any(rem)
        return c
    count, pairs = 0,0
    q,_=data(M,0,n)
    for t in (F(0),shift):
        for L in range(low,M+1):
            for j in range(n+1):
                assert R(L,t,j)>0 and P(L,t,j)>0
                if L>low and j:
                    y = P(L-1,t,j-1)/P(L,t,j-1)
                    lam = P(L,t,j)/P(L-1,t,j-1)
                    assert R(L,t,j)==R(L-1,t,j-1)+y*R(L,t,j-1)
                    assert R(L,t,j)==R(L-1,t,j)+lam*R(L-1,t,j-1)
                    assert P(L,t,j)/R(L,t,j)<=P(L-1,t,j-1)/R(L-1,t,j-1)
                    count += 1
        c=expansion(q,M,t)
        for d in range(h+1):
            L=M-d
            b=expansion(q,L,t)
            direct=pairing(q,q,L,t)
            assert direct==sum((-1)**j*P(L,t,j)*b[j]**2 for j in range(n+1))
            col=[F(0)]*(n+1)
            for i in range(n+1):
                U=expansion(data(M,t,i)[0],L,t)
                assert all(x==0 for x in U[:max(0,i-d)])
                assert all((-1)**(i-j)*x>=0 for j,x in enumerate(U))
                assert sum(abs(x)*R(L,t,j) for j,x in enumerate(U))==R(M,t,i)
                for j,x in enumerate(U):
                    col[j]+=x*c[i]
                pairs+=1
            assert col==b
            # Differentiate Q fixed at zero, even when evaluating at t>0.
            p2=[sum(q[n-i]*q[n-k+i] for i in range(max(0,k-n),min(k,n)+1))*w**k
                for k in range(M+1)]
            assert w**d*direct==sum(p2[k]*a(k-d,t) for k in range(M+1))
    # Extend moments modulo Q using only the first M positive moments.
    top=3*n+1
    seq=[v(M-i,0) for i in range(M)]
    for d in range(top+1):
        seq.append(-sum(q[j]*seq[n+d+j] for j in range(n)))
    # Lists of signed derivatives at zero. V is the negative primitive.
    f=[a(-d,0)-w**d*seq[M+d] for d in range(top+1)]
    g=[sum(p2[k]*a(k-d,0) for k in range(M+1)) for d in range(top+1)]
    def dot(u,v,k):
        return sum(u[j]*v[k-j] for j in range(min(k,len(u)-1)+1))
    inv=[F(1)]
    for d in range(1,top+1):
        inv.append(-sum(p2[j]*inv[d-j] for j in range(1,min(M,d)+1)))
    for d in range(top+1):
        assert dot(p2,f,d)==g[d]
        assert dot(inv,g,d)==f[d]
    print(f"n={n} h={h} mixed={mixed} shift_pairs={count} rows={pairs} "
          f"volterra_pairs={top+1} OK",flush=True)


if __name__=="__main__":
    for n,h in [(4,1),(6,2),(8,3),(10,4)]:
        for mixed in (False,True):
            test(n,h,F(1,11),mixed)
    print("All checks used exact rational arithmetic on polynomial models.")
