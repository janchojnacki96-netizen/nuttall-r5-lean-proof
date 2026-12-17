"""Checks for LII--LIV. No verification of uniform large-order estimates."""
from mpmath import mp
mp.dps = 65
if not __debug__:
    raise RuntimeError("Run without -O")

P = mp.pi/2
i = mp.j


def R(v, th, k):
    x = 1-mp.tanh(v)
    z = th+(1-th)*x
    return mp.cosh(v)*(2*mp.atan(mp.exp(-v))-P*z**(1-k))/((1-th)*v)


def check_derivatives():
    count = 0
    for k in map(mp.mpf, ('.08', '.25', '.35', '.42', '.47')):
        for v in map(mp.mpf, ('.08', '.4', '1', '1.47', '2', '4', '8')):
            x = 1-mp.tanh(v)
            l = mp.cosh(v)
            alpha = mp.acos(1-x)
            for th in [mp.mpf(0),mp.mpf('.00001'),mp.mpf('.02')]:
                z = th+(1-th)*x
                loss = l*(P*(k*z**(1-k)+(1-k)*z**(-k))-alpha)/(v*(1-th)**2)
                assert abs(mp.diff(lambda a: R(v,a,k), th)+loss) < mp.mpf('1e-49')
                assert loss > 0
                if th == 0:
                    assert mp.diff(lambda b:mp.diff(lambda a:R(b,a,k),0),v) < 0
                w = 2*i*l
                D = lambda w: mp.sqrt(1+4/w**2)-1
                assert abs(D(w)+x) < mp.mpf('1e-55')
                assert abs(mp.diff(D,w)+i*4/((2*l)**3*(1-x))) < mp.mpf('1e-55')
                count += 1
    print(count, "time derivatives and w saddles")


def constants():
    for k, guess in [('.08','.6'),('.25','1.47'),('.35','2'),('.42','4'),('.47','10')]:
        k, guess = mp.mpf(k), mp.mpf(guess)
        fn = lambda v:R(v,0,k)
        v = mp.findroot(lambda x:mp.diff(fn,x), (guess,guess+mp.mpf('.1')))
        C = fn(v)
        gamma = (1-(1-mp.tanh(v))**k)/2
        assert v>0 and 0<gamma<mp.mpf('.5') and mp.diff(fn,v,2)<0
        assert C > max(0,P*(1-k)-1)
        if k == mp.mpf('.25'):
            assert mp.mpf('.267552') < C < mp.mpf('.267553')
            assert mp.mpf('.71563') < 8*C-3*mp.pi+8 < mp.mpf('.71565')
        print("stationary values", *(mp.nstr(x,13) for x in (k,v,C,2*C/k,gamma)))


def check_modes():
    # Compare the exact theta term and the factored expression (52.5)
    # before computing exp(-q*eps*exp(u)), common to both.
    count = 0
    for k in map(mp.mpf, ('.13','.25','.4')):
        for L in map(mp.mpf,('25','60','100')):
            th = mp.mpf('.01')
            eps = 1/(k*L*(1-th))
            q = mp.pi*mp.exp(L)/eps
            for j in (2, 15, 51):
                zeta = (1-2*mp.log(j)/L)**(1/k)
                x = (zeta-th)/(1-th)
                a = 2*mp.log(j)
                for u in (mp.mpc('.1','1.45'),mp.mpc('-.5','1.59'),mp.mpc('1.4','1.7')):
                    xu = ((zeta**k+u/L)**(1/k)-th)/(1-th)
                    z = L*((th+(1-th)*xu)**k-1)
                    assert abs(z+a-u) < mp.mpf('1e-55')
                    arg = (L+z)/4
                    h = mp.pi*j**2*mp.exp(4*arg)
                    left = mp.exp(arg)*h*(2*h-3)/(2*mp.pi**2*mp.exp(9*L/4))
                    right = mp.exp(9*u/4)/mp.sqrt(j)*(1-3/(2*q*eps*mp.exp(u)))
                    assert abs(left/right-1)<mp.mpf('1e-52')
                    count += 1
    print(count, "complex theta prefactors and inverses")


def kernel():
    count = 0
    for v in map(mp.mpf,('.06','.3','1','1.474','3','6','10')):
        w = 2*i*mp.cosh(v)
        z = w.conjugate()
        g = lambda s: mp.log((s-2*i)/(s+2*i))/4
        K = lambda x,y: i*(mp.diff(g,x) if x==y else mp.sinh(g(y)-g(x))/(y-x))
        for phase in (0,mp.pi,mp.pi/4,mp.pi/3):
            mass = mp.exp(i*phase)/K(w,w)
            a = mp.matrix([[1+K(w,w)*mass, K(w,z)*mass.conjugate()],
                           [K(z,w)*mass, 1+K(z,z)*mass.conjugate()]])
            actual = mp.det(a)
            target = 2+2*mp.cos(phase)-mp.tanh(v)**2
            assert abs(actual-target) < mp.mpf('1e-50')
            assert (phase==mp.pi) == (actual.real < 0)
            count += 1
    print(count,"two-window determinants")


def gaussian():
    # Test (53.3) using two different tilted paths in the limiting model.
    count = 0
    for v in map(mp.mpf, ('.4','1.47','2.1')):
        l = mp.cosh(v)
        x = 1-mp.tanh(v)
        c = 4/((2*l)**3*(1-x))
        d = x**mp.mpf('.75')
        for kap in map(mp.mpf, ('.25','.4')):
            h = -1+i
            b = 1-i*kap
            dw = h**2*i*c
            du = b**2*2*i*l*d
            def integrate(D):
                r = mp.sqrt(D.real)
                return (2/r)*mp.quad(lambda t:mp.exp(-D*t*t/(2*D.real)),[0,2,5,10,16])
            measured = h*b*integrate(dw)*integrate(du)/(2*mp.pi*i*mp.sqrt(2*mp.pi))
            expected = h*b/(i*mp.sqrt(2*mp.pi)*mp.sqrt(dw)*mp.sqrt(du))
            assert abs(measured-expected) < mp.mpf('1e-42')
            count += 1
    print(count,"oriented double Gaussians")


def rounding():
    # (52.9)--(54.3) with limiting X and C held constant.
    count = 0
    for k, X in [('.25','.1'),('.38','.02'),('.1','.5')]:
        k,X = mp.mpf(k),mp.mpf(X)
        th = mp.mpf('.001')
        Z = th+(1-th)*X
        gamma = (1-Z**k)/2
        ns = (1000,10000,100000)
        if k == mp.mpf('.38'):
            ns += (10**15,)
        previous = 0
        for n in ns:
            L = mp.log(n)/gamma
            q0 = mp.pi*mp.exp(L)*k*L*(1-th)
            q = mp.nint(q0)
            La = mp.lambertw(q/(mp.pi*k*(1-th)))
            ratios = []
            for t in (th,th-La**2/q,th+La**2/q):
                Lt = mp.lambertw(q/(mp.pi*k*(1-t)))
                def loc(j):
                    return ((1-2*mp.log(j)/Lt)**(1/k)-t)/(1-t)
                for j in [n-1,n+1]:
                    assert abs(loc(n)-X) < abs(loc(j)-X)/100
                    gap = q*(loc(j)-X)**2/(Lt*k*(1-t))
                    ratios.append(gap/mp.log(q))
                    count += 1
            assert min(ratios)>previous
            previous = max(ratios)
            if k == mp.mpf('.38') and n<=100000:
                assert max(ratios)<1
            else:
                assert min(ratios)>10
    print(count,"rounding and separation checks in the limiting model")


if __name__ == '__main__':
    check_derivatives()
    constants()
    check_modes()
    kernel()
    gaussian()
    rounding()
