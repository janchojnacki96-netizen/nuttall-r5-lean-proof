"""CLXXX–CLXXXIII. Integer interval certificate for k = 1/3 and identities.
All arguments and bounds in the certificate are integers in units 10^(-24).
No rounding from binary floating point. Run without -O.
"""
from functools import lru_cache
from math import factorial
from sympy import Matrix, symbols, expand, prod, diff, Poly

S = 10**24
lo_c, hi_c = 165*S//100, 166*S//100
lo_star, hi_star = 165956*S//100000, 165958*S//100000

def ceil_div(a, b):
    return -((-a)//b)

@lru_cache(maxsize=200000)
def exp_bounds(x):
    if x < 0:
        l, h = exp_bounds(-x)
        return S*S//h, ceil_div(S*S, l)
    assert 0 <= x <= 64*S
    # Positive Taylor series for exp(x/64), through degree 24.
    # Remainder <= 2/25!, smaller than one unit.
    assert 2*S < factorial(25)
    a = b = l = h = S
    for j in range(1, 25):
        a = a*x//(64*j*S)
        b = ceil_div(b*x, 64*j*S)
        l += a
        h += b
    h += 1
    for _ in range(6):
        l, h = l*l//S, ceil_div(h*h, S)
    return l, h

def data(l, h):
    # v in [l,h], Y = exp(v), e = exp(-Y), p = e/(1+e)
    yl, yh = exp_bounds(l)[0], exp_bounds(h)[1]
    el, eh = exp_bounds(-yh)[0], exp_bounds(-yl)[1]
    pl, ph = S*el//(S+el), ceil_div(S*eh, S+eh)
    al, ah = yl*(S+pl)//S, ceil_div(yh*(S+ph), S)
    # H = (1-v/2)A+(v/2)Y^2 p(1-p)
    linear = [(2*S-v)*a for v in (l,h) for a in (al,ah)]
    low = min(linear)//(2*S) + l*yl*yl*pl*(S-ph)//(2*S**4)
    high = ceil_div(max(linear),2*S) + ceil_div(h*yh*yh*ph*(S-pl),2*S**4)
    return low, high, ah, yl, yh, el, eh

def bound_maximum():
    point = 957*S//1000
    assert data(point, point)[0] > lo_star
    stack = [(0, 3*S//2), (3*S//2, 4*S)]
    count = 0
    while stack:
        l, h = stack.pop()
        target = lo_c if l >= 3*S//2 else hi_star
        if data(l,h)[1] < target:
            count += 1
        else:
            mid = (l+h)//2
            assert l < mid < h
            stack.extend(((l,mid),(mid,h)))
    return count

def f_bounds(l, h):
    _, _, ah, yl, yh, el, eh = data(l,h)
    fl = exp_bounds(hi_c*l//S-yh)[0]*(S+el)//S
    fh = ceil_div(exp_bounds(ceil_div(hi_c*h,S)-yl)[1]*(S+eh), S)
    return fl, fh, ah

def integral_test():
    # Bound g_hi(4^3) by an exponential tangent beyond v = 4.
    # Y(4) - hi_c > 1, so exp(-(v-4)) is sufficient.
    assert exp_bounds(4*S)[0]-hi_c > S
    g = 3*(16+8+2)*f_bounds(4*S,4*S)[1]
    n = 2048
    assert S % n == 0
    step = S//n
    minimum = S**2
    for j in reversed(range(4*n)):
        l, h = j*step,(j+1)*step
        fl, fh, ah = f_bounds(l,h)
        g += ceil_div((h**3-l**3)*fh,S**3)
        if l < 3*S//2:
            # 3v^2 f_hi - max(A-lo_c,0)g_hi, in units S^(-2).
            # If A < lo_c the logarithmic derivative is strictly positive.
            if ah < lo_c:
                continue
            margin = 3*l*l*fl//S - (ah-lo_c)*g
            assert margin > 0, (j,margin)
            minimum = min(minimum, margin)
    assert minimum > S**2//100
    return 4*n, minimum

def algebra():
    for p in range(1, 9):
        def moment(i,j):
            n = i+j
            if n%2:
                return 0
            return (-1)**(n//2)*factorial(n)//(2**(n//2)*factorial(n//2))
        assert (-1)**(p*(p-1)//2)*Matrix(p,p,moment).det() == prod(factorial(i) for i in range(p))
    y,t,a,b = symbols('y t a b')
    for n in range(1,16):
        pn = t**2+n
        P = pn*y**n+sum((t**j+3)*y**j for j in range(n))
        Q = expand(pn*(diff(P,t)+(a*y+b)*diff(P,y)) - (diff(pn,t)+n*a*pn)*P)
        assert Poly(Q,y).degree() <= n-1

if __name__ == "__main__":
    algebra()
    boxes = bound_maximum()
    n, margin = integral_test()
    print("PASS 8 Gaussian determinants, 15 degree reductions")
    print("PASS 1.65956 < c_* < 1.65958,", boxes, "intervals")
    print("PASS g_1 for 1.65 <= c <= 1.66,", n, "intervals, margin >", margin*1000//S**2, "/1000")
