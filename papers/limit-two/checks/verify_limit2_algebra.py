"""Exact finite algebra checks. These are not a proof of the asymptotics."""
from pathlib import Path
import json
import sympy as sp

def moment_system(q):
    rates = list(range(1, q + 5))
    weights = [sp.Rational(k+2, k+1) for k in range(len(rates))]
    def mu(k):
        return sum(w * sp.Rational(-x)**k for x,w in zip(rates,weights))
    def h(k):
        return sum(w * sp.Rational(x)**(2*q-k-1) for x,w in zip(rates,weights))
    return mu,h

def orthopoly(mu,n):
    if n==0:
        return [sp.Integer(1)]
    H=sp.Matrix([[mu(i+j) for j in range(n)] for i in range(n)])
    v=sp.Matrix([mu(n+i) for i in range(n)])
    return list(H.inv()*(-v))+[sp.Integer(1)]

checks=[]
for q in range(1,9):
    mu,h=moment_system(q)
    A=sp.Matrix([[h(i+j+1) for j in range(q)] for i in range(q)])
    Ap=sp.Matrix([[h(i+j+1) for j in range(q+1)] for i in range(q+1)])
    C=list(A.inv()[:,0])
    Cp=list(Ap.inv()[:,0])
    Delta=[Cp[i]-(C[i] if i<q else 0) for i in range(q+1)]
    beta=sum(h(i)*Delta[i] for i in range(q+1))/Delta[0]
    c=list(A.inv()*sp.Matrix([h(i) for i in range(q)]))
    Q=[sp.Integer(1)]+[-x for x in c]
    expected=[Delta[i]/Delta[0]-(beta*C[i-1] if i else 0) for i in range(q+1)]
    assert all(sp.cancel(x-y)==0 for x,y in zip(Q,expected))
    numerator=sp.Matrix([[h(i+j) for j in range(q+1)] for i in range(q+1)]).det()
    denominator=sp.Matrix([[h(i+j+2) for j in range(q)] for i in range(q)]).det()
    assert sp.cancel(beta-numerator/denominator)==0
    p=orthopoly(mu,q)
    for l in range(1,q+1):
        assert sp.cancel(p[q-l]-(-1)**(l-1)*c[l-1])==0
    H=sp.Matrix([[mu(i+j) for j in range(q)] for i in range(q)])
    Hp=sp.Matrix([[mu(i+j+1) for j in range(q)] for i in range(q)])
    vp=sp.Matrix([mu(q+i+1) for i in range(q)])
    a_prime=H.inv()*(-vp-Hp*sp.Matrix(p[:-1]))
    Dminus=sp.Matrix([[mu(i+j) for j in range(q-1)] for i in range(q-1)]).det() if q>1 else sp.Integer(1)
    Dplus=sp.Matrix([[mu(i+j) for j in range(q+1)] for i in range(q+1)]).det()
    lam=-Dplus*Dminus/H.det()**2
    previous=orthopoly(mu,q-1)
    assert all(sp.cancel(a_prime[i]-lam*previous[i])==0 for i in range(q))
    checks.append({"q":q,"geronimus":True,"scalar_ratio":True,"border_sign_convention":True,"toda_polynomial_flow":True})

out={"method":"exact rational arithmetic","status":"passed","checks":checks,
     "limitation":"Finite algebra checks only; the accompanying proof project contains the analytic argument. These checks do not verify its asymptotic estimates."}
path=Path(__file__).with_name("verification_limit2_algebra.json")
path.write_text(json.dumps(out,indent=2),encoding="utf-8")
print(json.dumps({"status":"passed","orders":[1,8],"identity_checks":4*len(checks),"output":str(path)}))
