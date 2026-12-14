"""Small exact checks for (21), (24), (28) and restriction at the left endpoint."""
from sympy import I,Matrix,Rational as R,sqrt,binomial,eye,factorial,zeros,expand
from math import comb

def symmetric(N):
    J=Matrix.diag(*[N-2*i for i in range(N+1)])
    for i in range(N):J[i,i+1]=J[i+1,i]=-I*sqrt((i+1)*(N-i))
    x=R(5,7)
    T=Matrix(N+1,N+1,lambda l,a: I**a*(-I)**(l-a)*binomial(N-a,l-a)/sqrt(binomial(N,l)) if a<=l else 0)
    B=Matrix(N+1,N+1,lambda a,k:binomial(N,a)*binomial(N-a,k)*x**(N-a-k))
    X=eye(N+1)
    Y=X
    for i in range(1,N+1):
        X=X*J*(x-1)/i
        Y+=X
    assert (X*J).applyfunc(expand)==zeros(N+1)
    assert (T*B*T.T-Y).applyfunc(expand)==zeros(N+1)
    delta=R(1,13)
    E=[R(1)]
    for i in range(N):E.append(E[-1]*sqrt(1+N*delta/(i+1)))
    for i in range(N):
        a,b=R(i,N),R(i+1,N)
        assert (E[i+1]/E[i]*J[i,i+1]/N + I*sqrt((b+delta)*(1-a))).simplify()==0
        assert (E[i]/E[i+1]*J[i+1,i]/N + I*b*sqrt((1-a)/(b+delta))).simplify()==0

def check_lax(n,order):
    # Taylor coefficients in time, taking A of time-independent length 1.
    A=Matrix(n,n,lambda i,j: (2*i+1 if i==j else -I*i if i==j+1 else -I*(2*i+3) if j==i+1 else 0))
    def lower(a):return Matrix(n,n,lambda i,j:a[i,j] if i>j else 0)
    C=[A];L=[eye(n)];U=[eye(n)];P=eye(n)
    for k in range(order):
        dC=zeros(n);dL=zeros(n);dU=zeros(n)
        for i in range(k+1):
            t=lower(C[i])
            dC+=C[k-i]*t-t*C[k-i]
            dL+=L[k-i]*t
            dU+=(C[i]-t)*U[k-i]
        C.append(dC/(k+1));L.append(dL/(k+1));U.append(dU/(k+1))
        P=P*A/(k+1)
        for r in range(1,n+1):
            Z=sum((L[i][:r,:r]*U[k+1-i][:r,:r] for i in range(k+2)),zeros(r))
            assert P[:r,:r]==Z
    print('Lax series through degree',order,'for all leading blocks of size 1 to',n,'OK')
if __name__=='__main__':
    for n in range(2,10):symmetric(n)
    print('symmetric power congruence, nilpotence and both gauge entries N=2..9 OK')
    check_lax(8,7)
