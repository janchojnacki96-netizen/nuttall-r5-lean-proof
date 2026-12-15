"""Finite exact checks for the stage 42 draft. Python 3 and SymPy.
Run with python3 check42.py. These checks do not certify asymptotic estimates.
"""
import sympy as sp
from sympy import I, Rational as Q, factorial as f, binomial, sqrt, Matrix, eye, zeros

def spin(N, k):
    J = Matrix.diag(*[N-2*j for j in range(N+1)])
    for j in range(N):
        J[j,j+1]=J[j+1,j]=-I*sqrt((j+1)*(N-j))
    U = Matrix(k,k,lambda i,j: I**j*(-I)**(i-j)*binomial(N-j,i-j)/sqrt(binomial(N,i)) if i>=j else 0)
    return J,U

def check_normalization():
    count=bad=0
    for N in range(5,16):
        k=(N-1)//2
        J,U=spin(N,k)
        r=sp.Integer(k+2)
        s=Q(11,7)
        for a in range(min(4,N-2*k+2)):
            # Full vertical line, R(w)=w^a. B_l=(rs)^(l-a)/(l-a)!.
            def entry(i,j):
                d=N-j-a-i
                deriv=r**i*(r*s)**d/f(d) if d>=0 else 0
                return f(N)/(r*s)**N*s**i/f(i)*(r*s)**j/f(j)*deriv
            H=Matrix(k,k,entry)
            target=(J/(r*s))**a
            assert (U*H*U.T-target[:k,:k]).applyfunc(sp.expand)==zeros(k)
            count+=1
            if a==2:
                assert target[:k,:k] != (J[:k,:k]/(r*s))**2
                bad+=1
    print('Exact jet and spin checks:',count,'; premature truncations detected:',bad)

def check_pole():
    # The formal symbol E is exp(N*zeta). The inverse transform is
    # computed independently by residues at 0 and zeta, then via a
    # matrix exponential integrated over the interval [0,1].
    E=sp.Symbol('E')
    count=0
    for N in range(5,12):
        k=(N-1)//2
        J,U=spin(N,k)
        for zeta in [Q(1,11),Q(1,9)+I*Q(2,7)]:
            def entry(i,j):
                d=N-i-j
                res=sum((N*zeta)**a/f(a) for a in range(d+1))-E
                return f(N)/sp.Integer(N)**d/f(i)/f(j)*res/zeta**(d+1)
            M=U*Matrix(k,k,entry)*U.T
            # integral of u^a exp(N*zeta*u) from 0 to 1
            b=(E-1)/(N*zeta)
            term=eye(N+1)
            S=term*b
            for a in range(1,N+1):
                b=sp.expand((E-a*b)/(N*zeta))
                term=(-term*J/a).applyfunc(sp.expand)
                S+=term*b
            assert (M+N*S[:k,:k]).applyfunc(sp.expand)==zeros(k)
            count+=1
    print('Exact left-edge pole checks:',count)

def check_toda():
    # A finite sum of signed exponentials with distinct exponents.
    # We compute independent determinant jets by Cauchy-Binet, then
    # test (17) at s=0 including the e^s normalization via its zero log curvature.
    import itertools
    count=0
    for N in range(4,10):
        X=[Q(j*j+3*j+1,N+3) for j in range(N)]
        weights=[Q(1+j,2*j+1) for j in range(N)]
        jet=[]
        for p in range(N+1):
            values=[sp.S.Zero]*3
            for subset in itertools.combinations(range(N),p):
                x=sum(X[i] for i in subset)
                v=sp.prod(weights[i] for i in subset)*sp.prod((X[i]-X[j])**2 for i,j in itertools.combinations(subset,2))
                for d in range(3):
                    values[d]+=(-1)**(p*(p-1)//2)*v*x**d
            jet.append(values)
        a=[(b*b-c*d)/c**2 for c,b,d in jet]
        for p in range(1,N):
            assert a[p]==jet[p+1][0]*jet[p-1][0]/jet[p][0]**2
            # (log a_j)'' = -a_(j+1)-a_(j-1)+2a_j.
            assert a[p]==p*a[1]-sum((p-j)*(-a[j+1]-a[j-1]+2*a[j]) for j in range(1,p))
            count+=1
    print('Exact signed Toda and telescoping checks:',count)

def check_theta():
    Y,h,b=sp.symbols('Y h b',positive=True)
    direct=b**2*Y*(b**2*Y*sp.exp(h)-Q(3,2))*sp.exp(Q(5,4)*h-b**2*Y*sp.exp(h))
    f=lambda t:(Y*sp.exp(t)-Q(3,2))*sp.exp(Q(5,4)*t-Y*sp.exp(t))
    assert sp.simplify(direct-Y*f(h+2*sp.log(b))/sqrt(b))==0
    print('Symbolic theta shift and b^(-1/2): OK')

if __name__=='__main__':
    check_normalization()
    check_pole()
    check_toda()
    check_theta()
