"""Numerical cross-checks of XIV. Use assertions and mpmath. No interval claims."""
import mpmath as mp
from check_lambda_XIII import division

mp.mp.dps = 75


def power_split():
    # Keep p**j <= cap for D(s), and the identical even powers for D(2s).
    a, cap, n = mp.mpf(10), 50000, 7
    z = a+mp.mpf('0.5')
    sieve = bytearray([1])*(cap+1)
    for p in range(2, 224):
        if sieve[p]:
            for i in range(p*p,cap+1,p):
                sieve[i] = 0
    sums = [[mp.mpf(0) for _ in range(n+1)] for _ in range(3)]
    for p in range(2,cap+1):
        if not sieve[p]:
            continue
        i,j = p,1
        L = mp.log(p)
        while i <= cap:
            val = a*L*i**(-z)
            row = sums[0 if j == 1 else (1 if j % 2 == 0 else 2)]
            for l in range(1,n+1):
                row[l] += val
                val *= a*j*L/l
            i *= p
            j += 1
    def neg_log_derivative(m):
        q = [(-m*a)**j * mp.zeta(m*z, derivative=j)/mp.factorial(j) for j in range(n+1)]
        return [-x/m for x in division([x/q[0] for x in q], n)]
    D1, D2 = neg_log_derivative(1),neg_log_derivative(2)
    err1 = max(abs(D1[j]-sum(row[j] for row in sums)) for j in range(2,n+1))
    err2 = max(abs(D2[j]-sums[1][j]) for j in range(2,n+1))
    print("truncated vs differentiated, full and even",mp.nstr(err1,6),mp.nstr(err2,6))
    assert max(err1,err2) < mp.mpf("1e-30")


def differential_test():
    primes = [2,3,5,7,11,13,17,19,23,29,31,37,41,43]
    k = 17
    def U(l,v):
        return (1-v/2)**(-l)-sum((mp.log(p)/v)**l*p**(-1/v-mp.mpf('0.5'))
                                  for p in primes)/mp.factorial(l-1)
    for v in [mp.mpf(1)/4,mp.mpf('0.77')]:
        u,y,z = [U(l,v) for l in range(k,k+3)]
        assert abs(v*mp.diff(lambda x:U(k,x),v)-k*(y-u))<mp.mpf('1e-60')
        assert abs(v*v*mp.diff(lambda x:U(k,x),v,2)-k*(k+1)*(z-2*y+u))<mp.mpf('1e-60')
        C = mp.matrix([[u,mp.sqrt(k)*(y-u)],[mp.sqrt(k)*(y-u),z+k*(z-2*y+u)]])
        assert abs(mp.det(C)-((k+1)*u*z-k*y*y)) < mp.mpf('1e-58')
    print("two derivatives and Gram congruence OK")


def tie_test():
    # Two distinct right-hand pairs reach |lambda|=1 at exactly the same V.
    V, delta = mp.mpf(1)/160, mp.mpf(1)/5
    gamma = mp.sqrt(2*delta/V-delta**2)
    gamma2 = mp.sqrt(4*delta/V-(2*delta)**2)
    r = delta/gamma
    theta, P, d = 2*mp.atan(r), 2*mp.pi*r, V*delta
    phi, b = -mp.atan(r), mp.log(2*mp.cos(mp.atan(r)))
    ys = [mp.mpc(s*x,t) for x,t in [(delta,gamma),(2*delta,gamma2)]
          for s in (1,-1)]
    for y in ys[::2]:
        assert abs(abs(1-V*y)-1) < mp.mpf('1e-70')

    def test_one(k):
        def moments(x):
            v = V+(mp.log(k)+x)/(delta*k)
            lm = [1/(1-v*y) for y in ys]
            Z = [k*mp.exp(k*mp.log(l)) for l in lm]
            return [2*mp.re(sum(t*(l-1)**s for t,l in zip(Z,lm))) for s in range(3)]
        # Leading-phase prediction. Check a neighbouring peak on each side.
        start = b-mp.fmod(b+mp.log(k)+r*(k*theta-phi),P)
        roots = []
        for x0 in [start+P,start,start-P]:
            x = x0
            for _ in range(3):
                q,z,w = moments(x)
                dx = ((k+1)*w+z)/(delta*k*V+mp.log(k)+x)
                x -= z/dx
            q,z,w = moments(x)
            assert abs(z)<mp.mpf('1e-42')
            if 1 <= q <= 2:
                roots.append((x,q,z,w))
        x,q,z,w = max(roots)
        v = V+(mp.log(k)+x)/(delta*k)
        mass = mp.mpf('0.5')+q/k
        J = mass*(mass+(2*z+w)/k+w)-z*z/k
        assert abs(-w/(2*q)-d)<mp.mpf('1e-13')
        assert abs(J-(mp.mpf('0.25')-q*d)) < mp.mpf('1e-13')
        return v,q,J

    K,n = 10**20,320
    a = [test_one(k) for k in range(K,K+n+1)]
    shifts = [int(y[0]>x[0]) for x,y in zip(a,a[1:])]
    assert 1 <= sum(shifts) < n
    assert shifts == [int(y[2]>x[2]) for x,y in zip(a,a[1:])]
    prediction = n*theta/(2*mp.pi)+(mp.log1p(mp.mpf(n)/K)-mp.log(a[-1][1]/a[0][1]))/P
    err = abs(prediction-sum(shifts))
    assert err < mp.mpf('1e-10')
    print("model pairs at a shared contact, shifts",sum(shifts),"of",n,
          "discrepancy",mp.nstr(err,6))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions")
    power_split()
    differential_test()
    tie_test()
