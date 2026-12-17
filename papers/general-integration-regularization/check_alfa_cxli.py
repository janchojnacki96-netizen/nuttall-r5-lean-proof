"""Exact integer jets for (141.1) and a zero with strict neighbours."""
from random import Random
from sympy import Matrix, Symbol, expand

def signed(jet,p,offset,derivative=False):
    if not p:
        return int(not derivative)
    return (-1)**(p*(p-1)//2)*Matrix(p,p,lambda i,j:
        jet[i+j+offset+int(derivative and i==p-1)]).det(method="bareiss")

rng=Random(241)
count=0
for p in range(1,9):
    for case in range(20):
        y=[rng.randint(-7,7) for _ in range(2*p+1)]
        if case<3:
            y=[case**i for i in range(len(y))]
        # y=g_{m+1}, g_m=-y'
        def t(j,d=False):
            return (-1)**j*signed(y,j,1,d)
        assert t(p,True)*signed(y,p,0)-t(p)*signed(y,p,0,True)==t(p-1)*signed(y,p+1,0)
        count+=1
# from g_m=(1+t+t^2/2)e^{-t}, I g_m=(3+2t+t^2/2)e^{-t}.
x=Symbol("x")
def jet(poly,n):
    out=[]
    for _ in range(n):
        out.append(poly)
        poly=poly.diff(x)-poly
    return out
y=jet(3+2*x+x**2/2,5)
assert expand(signed(y,2,1))==x+x**2/2
assert expand(signed(y,2,0))==1+2*x+x**2/2
assert expand(signed(y,3,0))==1
print("PASS",count,"integer identities and one exact endpoint tie")
