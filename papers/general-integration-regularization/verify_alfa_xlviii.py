"""Integer intervals for signed Hankel minors of exp(-exp(t^2)) at zero.
Python 3 with mpmath for proposing a triangular congruence. Run without -O.
"""
from math import comb, factorial
from mpmath import mp

if not __debug__:
    raise RuntimeError("Run without -O")

BITS = 1632
S = 1 << BITS
N = 458
MAX_M = 210
DERIV = 340
D = 64


def up(a, b):
    assert b > 0
    return -((-a)//b)


def exp_pos(x):
    # Positive x. Divide by 2048, use 300 terms and a geometric tail.
    a,b = x
    assert 0 <= a <= b <= 2048*S
    l = h = lo = hi = S
    for j in range(1,301):
        l = (l*a >> (BITS+11))//j
        h = -(((-h*b) >> (BITS+11))//j)
        lo += l
        hi += h
    hi += h
    for _ in range(11):
        lo = lo*lo >> BITS
        hi = -((-hi*hi) >> BITS)
    return lo,hi


def coefficients(i, n):
    # Local coordinate t=(i+u)/32, a=exp(t^2), b=exp(-a).
    x = i*i*S//1024
    l,h = exp_pos((x,x))
    a = [(l,h)]
    v,w = exp_pos((l,h))
    b = [(S*S//w,up(S*S,v))]
    for j in range(1,n):
        ll,hh = a[j-2] if j>1 else (0,0)
        a.append(((i*a[-1][0]+ll)//(512*j),up(i*a[-1][1]+hh,512*j)))
        lo = hi = 0
        for k in range(1,j+1):
            al,ah = a[k]
            bl,bh = b[j-k]
            lo -= k*bh*(ah if bh>=0 else al)
            hi -= k*bl*(al if bl>=0 else ah)
        b.append(((lo >> BITS)//j,-(((-hi) >> BITS)//j)))
    return b


def block(i):
    b = coefficients(i,N)
    values = []
    for k in range(MAX_M):
        lo = hi = 0
        for j in range(k%2,N,2):
            lo += (2*b[j][0])//(j+k+1)
            hi += up(2*b[j][1],j+k+1)
        values.append((lo,hi))
    powers = [i**j for j in range(MAX_M)]
    out = []
    for p in range(MAX_M):
        lo = hi = 0
        for k in range(p+1):
            weight = comb(p,k)*powers[p-k]
            lo += weight*values[k][0]
            hi += weight*values[k][1]
        # Integral of (t/3)^p f(t) dt.
        den = 32*96**p
        out.append((lo//den,up(hi,den)))
    return out


def moments():
    from multiprocessing import Pool
    values = [[0,0] for _ in range(MAX_M)]
    with Pool(4) as pool:
        for row in pool.imap(block,range(1,88,2)):
            for pair,(a,b) in zip(values,row):
                pair[0] += a
                pair[1] += b
    error = up(22*S,7*8**N)
    t = 121*S//16
    assert exp_pos((t,t))[0] > 1700*S
    assert exp_pos((1700*S,1700*S))[0] > S*S
    out = {}
    for p,(a,b) in enumerate(values):
        num = D*(3*D)**p
        den = factorial(p)
        out[p+1] = ((a-error)*num//den,up((b+error+1)*num,den))
        assert out[p+1][0]>0
    # Touchard numbers at -1, with exact odd zeros.
    z = [1]
    L,H = exp_pos((S,S))
    for j in range(DERIV+1):
        if j%2:
            out[-j] = (0,0)
            continue
        n = j//2
        if n>0:
            z.append(-sum(comb(n-1,k)*v for k,v in enumerate(z)))
        num = factorial(j)*z[n]*S*S
        den = factorial(n)*D**j
        out[-j] = (num//(den*(H if num>=0 else L)),
                   up(num,den*(L if num>=0 else H)))
    return out


# Each pair requests a negative signed determinant of order p at level m.
CASES = [(49,41),(100,88),(150,134),(199,179),(224,203),(233,210)]


def proposal(seq, p):
    # Monic three-term recurrence. Verification does not assume orthogonality.
    mp.dps = 320
    h = [mp.mpf(l+u)/(2*S) for l,u in seq]
    current,prev,last = [mp.mpf(1)],[],None
    for j in range(p):
        norm = mp.fdot(current,h[j:j+len(current)])
        factor = S/mp.sqrt(abs(norm))
        yield [int(mp.nint(c*factor)) for c in current]
        if j+1 == p:
            return
        alpha = mp.fdot(current,h[j+1:j+1+len(current)])/norm
        if j:
            alpha += current[-2]
        nxt = [mp.mpf(0)]+current
        for i,v in enumerate(current):
            nxt[i] -= alpha*v
        if j:
            ratio = norm/last
            for i,v in enumerate(prev):
                nxt[i] -= ratio*v
        current,prev,last = nxt,current,norm


def product(row, seq, offset):
    lo = hi = 0
    for i,c in enumerate(row):
        l,h = seq[offset+i]
        if c<0:
            l,h = h,l
        lo += c*l
        hi += c*h
    return lo,hi


def certify(a,p,m):
    seq = [a[m-j] for j in range(2*p-1)]
    weights = [0]*p
    diag = S**3
    err = 0
    count = 0
    for i,row in enumerate(proposal(seq,p)):
        count += 1
        assert len(row)==i+1 and row[-1]!=0
        left = [product(row,seq,k) for k in range(i+1)]
        lo,hi = product(row,left,0)
        # Expected pivot signs alternate until the last one is reversed.
        signed = (-1)**(i+int(i==p-1))
        diag = min(diag,lo if signed>0 else -hi)
        subtotal = sum(weights[k]*max(abs(l),abs(u)) for k,(l,u) in enumerate(left))
        err = max(err,subtotal)
        for k,c in enumerate(row):
            weights[k] += abs(c)
    assert count == p
    assert 2*diag>S**3 and 4*p*err<S**3
    print("p=%d m=%d  min |diag| > 1/2, 4*p*upper_error < 1, signed det < 0"
          % (p,m),flush=True)


if __name__ == "__main__":
    data = moments()
    from multiprocessing import Pool
    with Pool(4) as pool:
        pool.starmap(certify,[(data,p,m) for p,m in CASES])
    print("All six signed minors certified by integer bounds.")
