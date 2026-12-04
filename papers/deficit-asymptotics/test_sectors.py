"""Exact jump calculations and high-precision Airy asymptotic spot checks."""
import sympy as s
import mpmath as m
X,Y=s.eye(2).columnspace()
Z=-X-Y
A,B,C,D=[s.Matrix.hstack(*v) for v in [(X,-Z),(-Y,-Z),(-Z,Y),(X,Y)]]
L=s.Matrix([[1,0],[1,1]])
J=s.Matrix([[0,1],[-1,0]])
assert D*L.T==A and B*L==A and C*J==B and D*L==C
print('All four oriented jump identities passed exactly.')
m.mp.dps=60
om=m.exp(2j*m.pi/3)
def col(j,z):
    return m.sqrt(2*m.pi)*m.matrix([om**j*m.airyai(om**j*z),-1j*om**(2*j)*m.airyai(om**j*z,1)])
def trial(r,angle):
    z=r*m.exp(1j*m.radians(angle))
    if angle>120:v,w=-col(1,z),-col(2,z)
    elif angle>0:v,w=col(0,z),-col(2,z)
    elif angle>-120:v,w=col(0,z),col(1,z)
    else:v,w=-col(2,z),col(1,z)
    A=m.matrix([[v[0],w[0]],[v[1],w[1]]])
    B=m.diag([z**(-.25),z**.25])*m.matrix([[1,1j],[1j,1]])/m.sqrt(2)
    h=2*z**1.5/3
    E=B**-1*A*m.diag([m.exp(h),m.exp(-h)])-m.eye(2)
    return r**1.5*max(abs(t) for t in E)
for r in [10,50,200]:
    val=max(trial(r,k*l) for k in [-1,1] for l in [.001,30,90,119.999,120.001,150,179.999])
    print('r =',r,'maximum scaled entry error =',m.nstr(val,7))
    assert val<1
print('Finite checks only. Uniform estimates are justified in the manuscript.')
