"""Cross-check CL from the direct kernel, including zero masses."""
import numpy as np
rng=np.random.default_rng(241)
for run in range(500):
    v=np.array([rng.uniform(.1,.8),rng.uniform(.9,2.)])
    a=np.tanh(v/2)
    s=np.sqrt(np.outer(a,a))
    A=2*s/np.add.outer(a,a)
    B=2*s/(1+s*s)
    H=np.block([[A,B],[B,A]])
    w=2j*np.cosh(v)
    w=np.r_[w,-w]
    g=.5*np.r_[np.log(a),-np.log(a)]
    d=np.r_[np.sinh(v),-np.sinh(v)]
    for i in range(4):
        for j in range(4):
            K=1j*np.sinh(g[j]-g[i])/(w[j]-w[i]) if i!=j else -1/(w[i]**2+4)
            assert abs(4*d[i]*d[j]*K-H[i,j])<1e-10
    assert np.linalg.eigvalsh(H)[0]>0
    u=rng.random(2)
    if run%3==0:
        u[run%2]=0
    def U(t):
        z=np.sqrt(u)*np.exp(t*v)
        return np.outer(z,z)*(A+B)
    u/=np.linalg.eigvalsh(U(-.5))[-1]
    for t in (-.25,0,.25):
        assert abs(np.linalg.det(U(t)-U(t-2)))<1e-10
        z=-u*np.exp(2*t*v)
        det=np.linalg.det(np.eye(4)+H*np.tile(z,2))
        assert det<0
        assert abs(det-np.linalg.det(np.eye(2)-U(t))*np.linalg.det(np.eye(2)-U(t-1)))<1e-10
print("PASS 500 kernels and 1500 sign tests")
