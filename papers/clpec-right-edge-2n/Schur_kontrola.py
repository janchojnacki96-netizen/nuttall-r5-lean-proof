#!/usr/bin/env python3
"""Kontrole do tekstu Schur_powyzej_2n.md. Python 3, bez bibliotek zewnętrznych.
Stałe w nierównościach i testy skończonych przykładów nie certyfikują całego
dowodu ani znaku dla funkcji Riemanna. Wspólne procedury logarytmu oraz
wyznacznika zaadaptowano z check_constants.py i check_edge_identities.py
w PR 248 (98217d0). Kontrole nie pobierają plików z sieci.
"""
from itertools import combinations_with_replacement, product
from fractions import Fraction as Q
from math import factorial
from collections import Counter

count = Counter()


def check(label, claim):
    if not claim:
        raise AssertionError(label)
    count[label] += 1


def series(x, n=20):
    """Enclose 2 atanh(x) for 0 <= x <= 1/3 by summing positive terms."""
    if not 0 <= x <= Q(1, 3):
        raise ValueError(x)
    a = 2*sum(x**(2*k+1)/(2*k+1) for k in range(n))
    return a, a+2*x**(2*n+1)/((2*n+1)*(1-x*x))


def log_bounds(q):
    """Scale to [1,2), then use the atanh series. Round out to 14 digits."""
    if q <= 0:
        raise ValueError(q)
    q, k = Q(q), 0
    while q >= 2:
        q /= 2
        k += 1
    while q < 1:
        q *= 2
        k -= 1
    a, b = series((q-1)/(q+1))
    u, v = series(Q(1, 3))
    a += min(k*u, k*v)
    b += max(k*u, k*v)
    scale = 10**14
    return Q(a*scale//1, scale), Q(-((-b*scale)//1), scale)


def lo(q):
    return log_bounds(q)[0]


def hi(q):
    return log_bounds(q)[1]


def lower_sine(x):
    # The first omitted term is positive and the tail decreases at x <= 3.101.
    return sum(Q((-1)**k*x**(2*k+1), factorial(2*k+1)) for k in range(10))


def det(a):
    a = [row[:] for row in a]
    n = len(a)
    prev, sign = 1, 1
    for k in range(n - 1):
        pivot = next((i for i in range(k, n) if a[i][k]), None)
        if pivot is None:
            return 0
        if pivot != k:
            a[k], a[pivot] = a[pivot], a[k]
            sign = -sign
        p = a[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                v = a[i][j] * p - a[i][k] * a[k][j]
                a[i][j], rem = divmod(v, prev)
                if rem: raise ArithmeticError("Bareiss")
            a[i][k] = 0
        prev = p
    return sign * a[-1][-1]



PI0, PI1 = Q("3.14159265358979"), Q("3.14159265358980")
D0, D1 = 1+lo(2*PI0), 1+hi(2*PI1)


def atanh_upper(z):
    return hi((1+z)/(1-z))/2


def constants():
    T0 = 3*10**12
    cmin = Q("0.618")
    y = Q("0.97")
    check("sektor", (9*10**12+1)*Q("1.0001") < PI0*T0)
    check("sektor", Q("2.71829")**27*(27-D0)*Q("4.30") < 18*10**12*PI0)
    check("B", Q("2.86")*PI0*y*y*cmin-Q(".60") > Q("4.30")**2/4)
    check("B", Q("2.86")*PI1*y*y-Q(".60") < Q("5.605")**2/4)
    check("8", Q(1000,999)*(1+Q(2,24))*Q("1.003")/Q(".9999") < Q("1.089"))
    check("8", Q("1.10")*Q("1.001")**2*atanh_upper(Q(".501"))/Q(".501") < Q("1.5"))
    a, c = Q("1.00001"), Q("0.99999")
    check("11", 1+(2+hi(a))/(27-D1) < Q("1.084"))
    check("11", Q(".0002")*Q("5.61")+Q("1.05")*a*a*Q("1.084")/2+Q(".000002") < Q(".59"))
    z = y*Q(2000,1999)
    integral = PI1**2/8+atanh_upper(z/a)**2/2
    cost = Q(1000,999)*(Q(".0002")*Q("6.62")/(c*c-z*z)+Q("1.05")*Q("1.084")*integral)
    check("13", cost+Q(".000002") < Q("3.96"))
    check("14", lo(2)-(1+Q(2000,1999))*atanh_upper(Q(1,4)) > Q(".17"))
    check("14", lo(2)-Q(2000,1999)*atanh_upper(Q(1,4))-atanh_upper(Q(100,103)) > Q("-1.70"))
    check("14", lo(y)-Q("1.84")+D0 > Q(".96"))
    check("14", lo(y)-hi(12)-Q(".60")+D0 > Q("-.30"))
    H = Q("28.77")
    g = min(lo(T0), H+lo(y))
    check("14", g-hi(12*H**3)-Q(".60") > Q(".600")*(H-D0))
    H = Q("30.5")
    L = H-D0
    check("14", L < Q("27.663"))
    check("14", Q(".60")+Q(".576")/L-2/L**2 > cmin)
    check("14", 1-(3*hi(H)+Q(".30"))/(H-D1) > cmin)
    g = min(lo(T0), H+lo(5/L))
    check("14", g-Q("3.23") > Q(".91")*L)
    check("14", g-hi(12*H**3)-Q("1.75") > Q(".51")*L)
    check("14", Q(".91")*Q(".51") > Q(".46"))
    check("14", 4/(Q(".46")*PI0) < Q("2.86"))
    check("14", 2*PI1*(27+hi(27)+hi(4)+4)*Q("1.00001")/(12*27**3) < Q(".01"))
    H = Q(700)
    check("17", 5000*H**(-10)+30*H**(-17) < H**(-8))
    check("18", 2*Q(".51")*Q("2.1")/(Q(".90")*Q(".4")) < 7)
    check("18", 25000*H**(-14)+H**(-10) < H**(-8))
    check("19", 30*H**(-17)+20*(H**(-12)+200*H**(-17))*H**3 < H**(-8))
    check("21", 17*lo(H) > 2+30*(1+hi(2)))
    check("21", H-33*hi(H) > 4*hi(H)+30*(1+hi(4*H*hi(H))))
    for H, A, c, u, v in [(27,12,"2.8",Q(".90")*27,Q("4.5")), (700,200,"47",Q(".16")*700**2,Q("19"))]:
        check("23", Q(".24")*(A*H**3-101)-3*H > Q(c)*H**3)
        mass = 1+6*Q("4.11")*(Q("4.2")*H*u+Q("2.1")*H*(Q(".04")+3*H/(2*PI0)))
        check("25", mass < v*H**3)
    for x, bound in [(Q("3.101"),Q(".46")),(Q(1),Q(".18"))]:
        check("sin", hi(x/lower_sine(x)) < bound*x*x)
    check("sin", Q(".46")*Q(16,15) < Q(".5"))
    check("sin", (Q("3.1")+Q(1,T0))*Q("1.0001") < Q("3.101"))


def table():
    """Przedziały wymierne z równania H + log(H-1-log(2π)) = log(2πn)."""
    values = {13:430,15:439,17:452,20:467,22:475,33:501,40:510,100:537,247:550,300:551,320:652,322:1043,350:6560,1000:144537}
    for power, hundredths in values.items():
        # Approximate search only. Both endpoints are then checked with fractions.
        from math import log, pi
        target = power*log(10)+log(2*pi)
        h = target
        for _ in range(20):
            h = target-log(h-1-log(2*pi))
        low, high = Q(str(h))-Q("0.0000001"), Q(str(h))+Q("0.0000001")
        check("tabela", low+hi(low-D0) < power*lo(10)+D0-1)
        check("tabela", high+lo(high-D1) > power*hi(10)+D1-1)
        def c1sq(H, bound_log, d, p):
            beta = max(Q(".618"),1-(3*bound_log(H)+Q(".30"))/(H-d))
            return 4*(Q("2.86")*p*Q(".97")**2*beta-Q(".60"))
        def c2sq(H, bound_log):
            return max(0,H-110*bound_log(H))**2 if H>=700 else 0
        below = max(c1sq(low,hi,D1,PI0),c2sq(low,hi))
        above = max(c1sq(high,lo,D0,PI1),c2sq(high,lo))
        # Near 27 <= H < 30 the rational max is on its constant part.
        check("tabela", low>=27 and Q(hundredths,100)**2 < below <= above < Q(hundredths+1,100)**2)
        print(f"n=10^{power:<4}   c >= {hundredths//100},{hundredths%100:02d}")

def strips():
    """Reszta w (5), również dla partycji z dolnymi wierszami i większą szerokością."""
    for r,p,B,J in product(range(1,6),range(1,5),range(3),range(3)):
        R, P = r+B,p+2
        for h in combinations_with_replacement(range(P+1),R):
            cols = h[::-1]
            if cols[r-1]<p or sum(k>p for k in cols)>J+B:
                continue
            for bits in product(*[range(2 if k else 1) for k in cols]):
                rem = [x-d for x,d in zip(cols,bits)]
                if any(x<y for x,y in zip(rem,rem[1:])):
                    continue
                k = sum(bits)
                z = sum(cols)+sum(pos-height for pos,(height,bit) in enumerate(zip(cols,bits),1) if bit)-k*(k+1)//2
                deficit = (R-k)*(P+k)-z
                check("paski (5)",0<=deficit<=R*P-r*p+(J+2*B)*R)


def trace():
    """Porównanie z dualnym wyznacznikiem Jacobiego–Trudiego na 5 literach."""
    def schur(lam,w):
        e = [1]
        for x in w:
            e = [a+x*b for a,b in zip(e+[0],[0]+e)]
        cols = [sum(k>j for k in lam) for j in range(lam[0])]
        def E(i):
            return e[i] if 0<=i<len(e) else 0
        return det([[E(col-i+j) for j in range(len(cols))] for i,col in enumerate(cols)])
    for R in range(2,7):
        r,p,B,J,P = R-1,2,1,1,3
        for a,b,c in product(range(r,R+1),range(r,R+1),range(3)):
            if a<b or b<c:
                continue
            lam=(a,b,c)
            cols=[sum(x>j for x in lam) for j in range(R)]
            for w in [(13,11,7,3,1),(94,47,19,18,17)]:
                tot = schur(lam,w)
                m,V,E = [],[],[]
                for i,x in enumerate(w):
                    t=m1=m2=res=0
                    for mu in product(range(b,a+1),range(c,b+1),range(c+1)):
                        old=[sum(x>j for x in mu) for j in range(R)]
                        k = sum(lam)-sum(mu)
                        wt = x**k*schur(mu,w[:i]+w[i+1:])
                        z = sum(lam)+sum(j+1-cols[j] for j in range(R) if cols[j]>old[j])-k*(k+1)//2
                        res+=wt*((R-k)*(P+k)-z)
                        t+=wt
                        m1+=wt*k
                        m2+=wt*k*k
                    check("rozgałęzienie",tot==t)
                    m.append(Q(m1,t))
                    V.append(Q(m2,t)-m[-1]**2)
                    E.append(Q(res,t))
                for i,x in enumerate(w):
                    K = sum(Q(v,x-v)*(m[i]-m[j]) for j,v in enumerate(w) if j!=i)
                    check("ślad (5)",K+V[i]+E[i]==(R-m[i])*(P+m[i]))
                    if i>=P:
                        check("RSK (4)",m[i]<=sum(Q(x,v-x) for v in w[:P]))
                    if i<p:
                        check("RSK (3)",R-m[i]<=B+sum(Q(v,x-v) for v in w[p:]))
                        KA=sum(Q(w[j],x-w[j])*(m[i]-m[j]) for j in range(p) if j!=i)
                        upper=B*(P+m[i])+sum(Q(w[j],x-w[j])*(P+m[j]) for j in range(p,len(w)))
                        check("odejmowanie (13)",0<=KA<=upper)
                    Kstar = K-sum(u-m[i] for u in m[:p])
                    upper=(R-m[i])*m[i]+(P-p)*(R-m[i])+sum(R-u for u in m[:p])
                    check("odejmowanie (12)",0<=Kstar<=upper)




def paths():
    def update(i,j,w):
        return w+max(i-j,0),w+max(j-i,0),min(i,j)
    for i,j,w in product(range(16),repeat=3):
        ii,jj,ww = update(i,j,w)
        check("Burke",update(ii,jj,ww)==(i,j,w) and ii+ww==i+w and jj+ww==j+w)
    # Rectangle (r,r), x = [D, X+iY, X-iY, F], X^2+Y^2=C^2.
    # Exact coefficients of prod (1+x*z), and independent evaluation of
    # (26), without the positive geometric normalizers, including 1/sin.
    for D,X,Y,C,F in [(10,3,4,5,1),(8,-3,4,5,2),(22,5,12,13,6),(15,12,5,13,10)]:
        check("dane",D>C>F>0 and X*X+Y*Y==C*C)
        coeff=[1,D+2*X+F,D*F+2*X*(D+F)+C*C,2*X*D*F+C*C*(D+F),D*F*C*C]
        def e(j):
            return coeff[j] if 0<=j<=4 else 0
        re,im = [1],[0]
        for _ in range(13):
            re.append(X*re[-1]-Y*im[-1])
            im.append(Y*re[-2]+X*im[-1])
        for r in range(1,13):
            exact=det([[e(2+j-i) for j in range(r)] for i in range(r)])
            total=Q(0)
            for a,b in product(range(r+1),repeat=2):
                for t in range(r-max(a,b)+1):
                    L=max(a,b)+t
                    l=abs(L-a-b)
                    phase=Q(re[l],C**l)*Q(im[r-L+1],Y*C**(r-L))
                    total+=Q(C,D)**a*Q(F,C)**b*Q(F,D)**t*phase
            check("narożnik (26)",exact==(D*C)**r*total)
            if exact < 0:
                count["w tym ujemne"]+=1


if __name__=="__main__":
    constants()
    table()
    strips()
    trace()
    paths()
    print("OK",dict(count))
    print("Zakres kontroli to wybrane stałe, tabela i przykłady skończone. Dowód wymaga osobnego audytu.")
