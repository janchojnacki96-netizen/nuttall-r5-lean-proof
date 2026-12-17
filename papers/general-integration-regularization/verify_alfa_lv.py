"""Alfa LV. Run python3 verify_alfa_lv.py after generating moments_lv.tmp.
The external file contains the output of moments_lv.cpp. Run without -O.
"""
from math import comb, factorial

if not __debug__:
    raise RuntimeError("Run without -O")

D = 192
PREC = 3200
S = 1 << PREC
DERIV = 630


def up(a, b):
    return -((-a)//b)


def data(path='moments_lv.tmp'):
    ans = {}
    with open(path) as f:
        bits,n,size = map(int,next(f).split())
        assert (bits,n,size)==(6400,1530,510)
        for p in range(size):
            lo,hi = map(int,next(f).split())
            assert 0<lo<=hi
            den = factorial(p) << (bits-PREC)
            num = D*(3*D)**p
            ans[p+1] = lo*num//den,up(hi*num,den)
    # e between L/fac and H/fac.
    L = fac = 1
    for j in range(1,901):
        L = L*j+1
        fac *= j
    H = L+1
    b = [1]
    for j in range(DERIV+1):
        if j%2:
            ans[-j]=(0,0)
            continue
        n=j//2
        if n>0:
            b.append(-sum(comb(n-1,k)*v for k,v in enumerate(b)))
        a=factorial(j)*b[n]*fac*S
        den=factorial(n)*D**j
        ans[-j]=a//(den*(H if a>=0 else L)), up(a,den*(L if a>=0 else H))
    return ans


def dot(a,b):
    return sum(x*y for x,y in zip(a,b)) >> PREC


def proposal(seq,p):
    # Approximate monic recurrence on midpoints. No assumptions in verifier.
    h=[(l+u)//2 for l,u in seq]
    current,prev,last=[S],[],None
    rec=[]
    for j in range(p):
        norm=dot(current,h[j:j+len(current)])
        if (-1)**j*norm < 0:
            return j+1,rec
        if j+1==p:
            return None,rec
        alpha=dot(current,h[j+1:j+1+len(current)])*S//norm
        if j:
            alpha+=current[-2]
        beta=norm*S//last if j else 0
        rec.append((alpha,beta))
        nxt=[0]+current
        for i,v in enumerate(current):
            nxt[i]-=(alpha*v)>>PREC
        for i,v in enumerate(prev):
            nxt[i]-=(beta*v)>>PREC
        current,prev,last=nxt,current,norm
    raise AssertionError("empty proposal")


def verify(seq,rec,verbose=True):
    """Bound the Gram matrix of the dyadic recurrence, without forming it."""
    p=len(rec)+1
    assert len(seq)==2*p-1 and p>1 and rec[0][1]==0
    assert all(lo<=hi for lo,hi in seq)
    row=[(lo+hi)//2 for lo,hi in seq]
    err=max((hi-lo+1)//2 for lo,hi in seq)
    old,old_err=[],0
    l1,old_l1=S,0
    max_num,max_den=0,1
    worst=PREC
    for j in range(p):
        sign=(-1)**(j+int(j==p-1))
        low=sign*row[j]-err
        off=(max(map(abs,row[:j]),default=0)+err)*l1
        diag=low*S-off
        assert diag>0, ("diagonal",j,low.bit_length(),off.bit_length())
        if j:
            residual=max(map(abs,row[:j]))+err
            left=(2*p*residual)**2*max_num
            right=diag*max_den
            assert left<right, ("off diagonal",j,left.bit_length(),right.bit_length())
            worst=min(worst,right.bit_length()-left.bit_length())
        if l1*l1*max_den>diag*max_num:
            max_num,max_den=l1*l1,diag
        if j+1==p:
            break
        a,b=rec[j]
        size=len(row)-1
        if not old:
            old=[0]*size
        nxt=[row[k+1]-((a*row[k]+b*old[k])>>PREC) for k in range(size)]
        err,old_err=err+up(abs(a)*err+abs(b)*old_err,S)+1,err
        l1,old_l1=l1+up(abs(a)*l1+abs(b)*old_l1,S),l1
        old,row=row,nxt
    if verbose:
        print("p=%d negative signed determinant, margin bits >= %d" % (p,worst-1),flush=True)
    return True


def certify(a,p,m):
    seq=[a[m-k] for k in range(2*p-1)]
    found,rec=proposal(seq,p)
    assert found==p,(found,p)
    return verify(seq,rec)


CASES=[(233,210),(300,274),(400,367),(499,460),(550,508),(552,510)]


if __name__=="__main__":
    from multiprocessing import Pool
    a=data()
    with Pool(5) as pool:
        pool.starmap(certify,[(a,p,m) for p,m in CASES])
    print("All signed determinants certified by integer bounds.")
