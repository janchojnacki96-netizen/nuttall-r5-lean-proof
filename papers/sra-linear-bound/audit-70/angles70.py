"""Exact certificate of III (11). Standard library only, no quadrature.
All polynomials use ascending order. Q is a rational number.
"""
from fractions import Fraction as Q
from math import comb, factorial
from pathlib import Path
import sys
if not __debug__:
    raise SystemExit("Run without -O")


def poly(*xs):
    return [Q(v) for v in xs]


def add(*args):
    out = [Q(0)]*max(map(len,args))
    for p in args:
        for i,v in enumerate(p):
            out[i] += v
    return out


def scale(p,c):
    return [c*v for v in p]


def product(*args):
    out = poly(1)
    for p in args:
        temp = [Q(0)]*(len(p)+len(out)-1)
        for i,u in enumerate(out):
            for j,v in enumerate(p):
                temp[i+j] += u*v
        out = temp
    return out


def power(p,n):
    return product(*([p]*n))


def sinc(n, a=Q(1)):
    return [Q(0) if j%2 else (-1)**(j//2)*a**j/Q(factorial(j+1))
            for j in range(2*n+1)]


def cos(n):
    return [Q(0) if j%2 else Q((-1)**(j//2),factorial(j))
            for j in range(2*n+1)]


def val(p,x):
    return sum(c*x**i for i,c in enumerate(p))


def atan_lo(n):
    return sum(Q((-1)**i,(2*i+1)*n**(2*i+1)) for i in range(6))


def atan_hi(n):
    return atan_lo(n)+Q(1,13*n**13)


def scalars():
    # Machin and alternating series for P = pi/2.
    p,T = Q(333,212),Q(11,7)
    assert p < 8*atan_lo(5)-2*atan_hi(239)
    assert 8*atan_hi(5)-2*atan_lo(239) < T
    assert 2*Q(11106,10000)**2 < p*p and T*T < 2*Q(1112,1000)**2
    assert Q(1112,1000)*val(cos(2),Q(77,100))-1+T*Q(127,1000)<-Q(1,1000)
    assert Q(627,1000)*T<1
    assert (Q(219,1000)-Q(1,2))*T+Q(1,2)>Q(57,1000)
    assert 0<1-Q(624,1000)*T and 1-Q(624,1000)*p<Q(57,2000)
    assert Q(4,15)-2*Q(112,1000)>Q(1,25)
    assert sum(Q(5,2)**i/factorial(i) for i in range(6))>10
    assert Q(1,8)+Q(2,5)+Q(112,1000)*Q(5,2)<1
    assert Q(183,100)+Q(1,100)<Q(3,2)**2
    print("Machin, strip end, contraction and moving constants OK")


def certify(name,p,r,threshold):
    # Coefficients in Bernstein basis on [0,r].
    m=len(p)-1
    b=[sum(p[j]*r**j*Q(comb(k,j),comb(m,j)) for j in range(k+1))
       for k in range(m+1)]
    assert min(b)>threshold
    # Invert the triangular basis transformation, coefficient by coefficient.
    for j in range(m+1):
        backward=comb(m,j)*sum((-1)**(j-k)*comb(j,k)*b[k] for k in range(j+1))
        assert backward==p[j]*r**j
    print(name, "degree",m,"argmin",b.index(min(b)), "lower bound",threshold)
    return [(name,k,v) for k,v in enumerate(b)]


def checks():
    T=Q(11,7)
    a=Q(4,5)
    D=sinc(3)
    J=add(D,scale(sinc(2,a),-a))
    # (D - u*sinc_2(u*x))^j via binomial expansion.
    # Integrate u^k (1-u*x) on [0,a] term by term.
    R=poly(0)
    for j in range(1,6):
        for i in range(j+1):
            N=power(sinc(2),i)
            I=poly(0)
            for k,v in enumerate(N):
                if not v:
                    continue
                t=k+i
                I=add(I,poly(*([0]*k),v*a**(t+1)/(t+1),-v*a**(t+2)/(t+2)))
            coef=Q((-1)**i*comb(j,i)*(j+2),2*j*2**j)
            R=add(R,scale(product(power(D,5-i),I),coef))
    F=add(R,product(power(D,5),
                    add(poly(Q(118,1000)),scale(cos(2),-Q(1,50)),scale(sinc(2),-Q(1,2)))))
    K=add(R,scale(power(D,5),-Q(222,1000)))
    C=cos(4)
    G=add(scale(sinc(3,Q(1,2)),Q(11106,10000)),poly(-1),
          scale(C,-Q(127,1000)),scale(power(C,2),Q(1,50)))
    rows=certify("J",J,T,Q(3,100))
    rows+=certify("F",F,T,Q(7,10000))
    rows+=certify("K",K,T,Q(9,100000))
    rows+=certify("G",G,Q(77,50),Q(16,100000))
    assert len(rows)==91
    return "polynomial,k,numerator,denominator\n"+"".join(
        f"{name},{k},{v.numerator},{v.denominator}\n" for name,k,v in rows)


if __name__=="__main__":
    scalars()
    data=checks()
    dest=Path(__file__).with_name("bernstein70.csv")
    if sys.argv[1:]==["--write"]:
        dest.write_text(data,encoding="ascii")
    assert dest.read_text(encoding="ascii")==data
    print("91 exact rational coefficients and their inverse transforms OK")
