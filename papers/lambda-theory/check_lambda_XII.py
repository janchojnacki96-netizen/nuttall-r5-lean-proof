"""Lambda XII. Exact upper bounds with integer arithmetic and fractions.
The finite zero enclosures q and their completeness are inputs as in G6.
Run with Python 3.11+ (standard library).
"""
from fractions import Fraction as F
from math import isqrt
from check_lambda_G6 import q

S = 10**14
N = 4096

def need(ok):
    if not ok:
        raise ArithmeticError("bound failed")

def ceil_ratio(a,b):
    return -(-a//b)

def integer_log(n):
    # log n = k log 2 + 2 atanh((n-2^k)/(n+2^k)).
    def part(x):
        t = 20
        y = 2*sum(x**(2*j+1)/(2*j+1) for j in range(t))
        return y, y+2*x**(2*t+1)/((2*t+1)*(1-x*x))
    k = n.bit_length()-1
    a,b = part(F(1,3))
    c,d = part(F(n-2**k,n+2**k))
    lo,hi = S*(a*k+c), S*(b*k+d)
    return lo.numerator//lo.denominator, ceil_ratio(hi.numerator,hi.denominator)

def exponential_upper(z):
    # ceil-rounded upper bound for S exp(-25/2 * (z/S)^2).
    # Start from (1+r/N)^(-1), round up after every squaring.
    y = ceil_ratio(2*S**3*N, 2*S*S*N+25*z*z)
    for _ in range(12):
        y = ceil_ratio(y*y,S)
    return y

def mesh():
    sieve = bytearray(b'\1')*(N+1)
    for i in range(2,isqrt(N)+1):
        if sieve[i]:
            for j in range(i*i,N+1,i):
                sieve[j] = 0
    data = [(p,*integer_log(p)) for p in range(2,N+1) if sieve[p]]
    need(len(data)==564 and 2**12 == N)
    lo2,hi2 = integer_log(2)
    need(lo2>=69*S//100 and hi2<=70*S//100)
    need(12*69-604>3*70 and 2*N*10**16<24*2**75)
    def upper(i):
        x=i*S//25
        return sum(ceil_ratio(2*hi*exponential_upper(max(0,lo-x,x-hi)),S*p)
                   for p,lo,hi in data)
    largest,index = max((upper(i),i) for i in range(152))
    print("grid max upper bound, numerator/scale, point i/25:",
          largest, S,index)
    need(100*largest < 99*S)
    need((F(99,100)+F(1,10**16))*F(200,199)<1)
    return largest

def zero_bounds():
    need(len(q)==200 and all(x<y for x,y in zip(q, q[1:])))
    need(q[-1]-1>400*300**2)
    # XII b, section 7. The remaining indices use the counting inequality.
    need(all(q[j-1]+1<400*(15*j)**2 for j in range(1,10)))
    for mult,cap in [(1,F(189,10000)),(4,F(56,100))]:
        def term(a):
            return (1+F(a-1,20000*mult*512))**(-512)
        val = sum(map(term,q[:10]))+190*term(q[10])
        print("first 200, h=1/%d, rational upper bound <" % (200*mult),cap)
        need(val<cap)
    T=3*10**12
    need(F(1,50)-F(15*10**22,T*T)==F(1,300))
    need(F(302,301)**2*F(3,8)**2<F(1,2))
    need(4*301**2*F(3,8)**300<F(1,10**100))
    # psi-integral bounds using 25/8<pi<22/7.
    for den,root,cap in [(200,26,14),(800,51,43)]:
        need(F(22,7)*den < root**2 and 5*root+den<25*cap)
    # e^(-r) <= (1+r/512)^(-512). u >= 3.
    h=F(1,200)
    def exp_neg(r):
        return (1+r/512)**(-512)
    bound = (F(19,1000)+14*exp_neg(9-9*h)
             + F(28,100)*exp_neg(F(3,2)-h/4)
             + F(47,2)*exp_neg(6-4*h)+F(1,10**90))
    need(bound<F(15,100))
    print("combined one-sided error for u>=3 < 0.15")

if __name__=="__main__":
    mesh()
    zero_bounds()
    print("Lambda XII OK")
