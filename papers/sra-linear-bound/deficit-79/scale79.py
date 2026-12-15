"""Physical scale of stage 79. Arb interval checks for the model, not m(r)."""
from flint import arb, ctx
import sympy as sp

if not __debug__:
    raise SystemExit("Run Python without -O")


def polynomial_check():
    u, b, d, z2, z3, z4, h, h2, h3, j, j2 = sp.symbols("u b d z2 z3 z4 h h2 h3 j j2")
    t = 1/u-b
    Z = d*u+z2*u**2+z3*u**3+z4*u**4
    H = h*u+h2*u**2+h3*u**3
    J = j*u+j2*u**2
    diff = lambda w: -u*u*sp.diff(w, u)
    result = sp.expand(4/u*((t*t-t)*Z+(t-3*t*t/2)*diff(Z)+t*t*diff(diff(Z))/2
                            +4*t*H-2*t*diff(H)+4*J))
    assert sp.expand(result.coeff(u,-2)-4*d) == 0
    assert sp.expand(result.coeff(u,-1)-(4*(z2+d/2-2*b*d)+16*h)) == 0
    assert sp.expand(result.coeff(u,0)-4*(z3+2*z2*(1-b)+d*b*(b-2)+4*h2+(2-4*b)*h+4*j)) == 0
    print("Physical third family (constant and both growing terms): exact")
    print("Coefficient at 1/L divided by 4:", sp.collect(sp.expand(result.coeff(u,1)/4),
                                                          [z4,z3,z2,d,h3,h2,h,j2]))


def comparison():
    ctx.prec = 6400
    pi, log2 = arb.pi(), arb(2).log()
    y = pi/arb(8).sqrt()
    g = arb("0.5")+log2
    N = (1-3*log2)/2
    star, d, la, beta = N+y*g/2, y-1, y.log(), (4/pi).log()
    g2 = -arb(7)/8 + log2/4 + 3*log2**2/4 + pi**2/24
    N3 = arb(11)/12 + log2/4 - 5*log2**2/4 - pi**2/24
    B0 = -3-log2+log2**2/2+pi**2/12

    def F(v):
        return (y*y+v*v).sqrt()-1-v*(v/y).asinh()

    def G(v):
        return N+v*(1+log2)-v*v+((y*y+v*v).sqrt()-v)*(g/2-v)

    def G2(v):
        S = (y*y+v*v).sqrt()
        Y = S-v
        t = Y/4
        f = g/2-v
        f2 = g2/2+3*v/2-v*g-f*f/2
        a = arb(8)/3
        return (N3+v*(B0/2-N-arb(1)/2)+2*v*v-2*v**3/3
                +Y*f2+v*Y*f*f/(2*S)+(a-4*v)*t*t-a*t**3)

    def fixed(X,e):
        def rhs(v):
            return F(v)+e*G(v)+e*e*G2(v)
        hi = arb("0.1")
        assert rhs(arb(0))>0 and rhs(hi)<X*hi
        v = arb("0.05","0.05")
        for _ in range(510):
            v = rhs(v)/X
        assert v>0 and (rhs(v)-X*v).contains(0)
        return v

    C77 = 4*d*(la+arb("0.5")-2*beta)+16*star
    gp = 1+log2-g/2-y
    t0 = y/4
    g2p = B0/2-N-arb(1)/2+y*(arb(3)/2-g/2)-g2/2+g*g/4-2*t0*t0-4*t0/3
    H2 = G2(arb(0))
    assert (H2-(N3+y*(g2/2-g*g/8)+y*y/6-y**3/24)).contains(0)
    eps = arb("1e-80")
    assert abs((G2(eps)-G2(-eps))/(2*eps)-g2p)<arb("1e-150")
    z2, z3, z4 = d*la, d*la**2-d*d/(2*y), d*la**3-3*la*d*d/(2*y)
    h2 = star*la+gp*d
    h3 = star*(la**2-d/y)+2*la*gp*d+g*d*d/(4*y)
    j2 = H2*la+g2p*d+gp*star
    C78 = 4*(z3+2*z2*(1-beta)+d*beta*(beta-2)+4*h2+(2-4*beta)*star+4*H2)
    C79 = 4*(z4+(arb(7)/2-2*beta)*z3+(beta**2-5*beta+1)*z2
             +(3*beta**2/2-beta)*d+4*h3+(4-4*beta)*h2-2*beta*star+4*j2)
    print("Constant at R^-2:",C78.str(32))
    print("Coefficient at R^-2 / L:",C79.str(32))

    for j in (4,8,16,32,64,128,256,512):
        A = arb(10)**j
        inv = arb(0,"1e-2000")  # enclosure of 1/(r-1) since A >= 10^4
        R = 2*A+(pi*A/2).log()+(1+inv).log()
        L = R.log()
        t,X = L-beta,L-la
        v,z = fixed((2*A/y).log(),1/A),fixed(X,arb(0))
        S,B = (y*y+z*z).sqrt(),X+(z/y).asinh()
        z1 = -z/B
        zpp = -(2*z1+z1*z1/S)/B
        H = G(z)/B
        G1 = 1+log2-2*z+(z/S-1)*(g/2-z)-(S-z)
        H1 = (G1*z1-H*(1+z1/S))/B
        J = (G2(z)+G1*H-H*H/(2*S))/B
        scaled = 4*L*R**2*(R*v/(2*A*(1+inv))-z-(t*(z-z1)+2*H)/R)
        predicted = 4*L*((t*t-t)*z+(t-3*t*t/2)*z1+t*t*zpp/2+4*t*H-2*t*H1+4*J)
        assert abs(R*(scaled-predicted))<100*L**3
        extracted = (predicted-4*d*L**2-C77*L-C78)*L
        print("A=1e"+str(j), "model after third-family subtraction",extracted.str(13))
        assert abs(extracted-C79)<10/L
    print("Eight model comparisons passed. No finite determinant threshold tested.")


if __name__=="__main__":
    polynomial_check()
    comparison()
