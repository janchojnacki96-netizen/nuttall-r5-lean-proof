"""Diagnostic checks of angular selection and integer sampling in LXIII--LXVI.
Model (30.1) only, retaining the exact k-th root on the chosen sheet.
No reference matrix or Wronskian is certified here.
"""
from mpmath import mp
from math import cos, pi as float_pi

if not __debug__:
    raise RuntimeError("Run without -O")

mp.dps = 88
pi, i = mp.pi, mp.j


def J(v):
    return 4*mp.re((1+mp.exp(i*v))*mp.log(1+mp.exp(-i*v)))


def angle(k):
    return pi/k if k % 2 else mp.zero


def angular_checks():
    for k in range(2, 102):
        v = angle(k)
        assert abs((-mp.exp(-i*v))**k-1) < mp.mpf('1e-80')
        assert J(v) > J(0)-2
        jp = -4*mp.sin(v)*mp.log(2*mp.cos(v/2))+2*v*mp.cos(v)
        assert abs(mp.diff(J, v)-jp) < mp.mpf('1e-80')
        if k % 2:
            assert -2*k*pi < jp < 0
    assert abs(J(pi/3)-3*mp.log(3)-pi/mp.sqrt(3)) < mp.mpf('1e-80')
    print("100 angular identities, H_k/(2k) for k=2,3,4,5:",
          *(mp.nstr(J(angle(k))/(2*k), 14) for k in range(2, 6)))


class Model:
    def __init__(self, k, B):
        self.k, self.v = k, angle(k)
        self.rho = -mp.exp(-i*self.v)
        self.B, self.e = B, mp.exp(-B)
        self.th = self.e**2
        self.L = 1/(k*(1-self.th)*self.e)
        self.lam = 2+2*self.e-J(self.v)*self.e/B

    def params(self, lam=None, th=None):
        k, e = self.k, self.e
        th = self.th if th is None else th
        lam = self.lam if lam is None else lam
        L = self.L
        if th != self.th:
            L = mp.findroot(lambda x:x-self.L+mp.log(x/self.L)
                            +mp.log((1-th)/(1-self.th)), self.L)
            e = 1/(k*(1-th)*L)
        h = 2+2*e-lam
        R = mp.findroot(lambda x:2/x-1-e*mp.log(x*(1-lam/(2+e*x))),
                        2/(1+e*mp.log(h)), solver="newton")
        d = 2*lam/(2+e*R)-1
        a, b = -R*d, R*mp.sqrt(1-d*d)
        A = a+i*b
        C = mp.sqrt((1-d)/2)

        def derivative(w):
            s = w/R
            root = mp.sqrt(1-w/A)*mp.sqrt(1-w/mp.conj(A))
            return 2*root/w+2*e*mp.log((1+s+root)/(2*C*mp.sqrt(s)))-1-e*mp.log(w)

        def Y(z):
            return mp.exp(mp.log(1+z/L)/k)

        def x(z):
            return (self.rho*Y(z)-th)/(1-th)

        def saddle(n=0):
            w, z = mp.findroot((lambda w,z:derivative(w)+x(z),
                                lambda w,z:self.rho*w*Y(z)**(1-k)-mp.exp(z)),
                               (2*mp.exp(i*self.v),mp.log(2)+(2*n+1)*pi*i))
            return w, z, w*x(z)-e*mp.exp(z)
        return a, b, derivative, saddle

    def action(self, lam=None, th=None):
        a,b,dp,saddle = self.params(lam,th)
        w,z,H = saddle()
        A = a+i*b
        lam = self.lam if lam is None else lam
        t = self.th if th is None else th
        L = mp.findroot(lambda x:x-self.L+mp.log(x/self.L)+mp.log((1-t)/(1-self.th)),
                        self.L)
        e = 1/(self.k*(1-t)*L)
        initial = -A-e*A*(mp.log(A)-1)+i*pi*lam
        delta = mp.log(w)-mp.log(A)
        def integrand(u):
            point = A*mp.exp(delta*u*u)
            return 2*u*delta*point*dp(point)
        return initial+mp.quad(integrand, [0,mp.mpf('.01'),mp.mpf('.1'),1])+H

    def gaps(self):
        a,b,dp,saddle = self.params()
        w,z,H = saddle()
        assert abs(w-2*mp.exp(i*self.v)) < 50*self.e
        assert abs(z-mp.log(2)-i*pi) < 100*self.e
        jp = mp.diff(J, self.v)
        def pred(u):
            return jp*u-self.k*u**2
        errors, refined = [], []
        for n in [-2,-1,1]:
            w1,z1,H1 = saddle(n)
            # Direct action difference at two complex saddles, no large constant.
            delta = mp.quad(lambda u:dp(w+u*(w1-w))*(w1-w),[0,1])+H1-H
            gap = -mp.re(delta)/self.e**2
            target = pred(-pi)-pred(-(2*n+1)*pi)
            if n == -1 and self.k % 2 == 0:
                assert abs(gap) < mp.mpf('1e-40')
            else:
                assert gap > 0
            errors.append(abs(gap-target))
            correction = J(self.v)*mp.tan(self.v/2)*2*n*pi/self.B
            refined.append(abs(gap-target-correction))
        return max(errors), max(refined)

    def cost_error(self):
        H = J(self.v)
        h = self.e*H/self.B
        pred = self.e*H-2*(1+mp.cos(self.v))*self.th
        pred -= h*(1+mp.log(8*mp.cos(self.v/2)**2/h))
        return abs(mp.re(self.action())-pred)/h

    def gradients(self):
        a,b,dp,saddle = self.params()
        w = saddle()[0]
        step = self.e*mp.mpf('1e-13')
        dl = (self.action(lam=self.lam+step)-self.action(lam=self.lam-step))/(2*step)
        dt = (self.action(th=self.th+step)-self.action(th=self.th-step))/(2*step)
        exact = 2*mp.log((w-a+mp.sqrt((w-a)**2+b*b))/b)
        assert abs(dl-exact) < mp.mpf('1e-21')
        assert abs(dt+2*(1+mp.exp(i*self.v))) < mp.mpf('0.035')
        if self.k%2 == 0:
            assert abs(mp.im(dt)/self.e-2*pi) < mp.mpf('0.05')
        print("k, time derivative, d_lambda error", self.k, mp.nstr(dt,12),
              mp.nstr(abs(dl-exact),5))


def sampling():
    count = 0
    for s in [.001,.024,.15,.25]:
        for first in [.91,1,1.09]:
            for second in [.91,1,1.09]:
                for j in range(6001):
                    y = float_pi*j/3000
                    assert min(cos(y),-cos(y-s*first),-cos(y+s*second)) <= -s/4
                    count += 1
    print(count, "three-size phase tests")


if __name__ == "__main__":
    angular_checks()
    sampling()
    for k in (2,3,4,5,7):
        errors, refined = zip(*(Model(k,B).gaps() for B in (14,28,56)))
        print("k, errors of (64.5) in units of epsilon^2:", k,
              *(mp.nstr(v,6) for v in errors), flush=True)
        assert errors[0] > errors[1] > errors[2]
        print("after (66.2):", *(mp.nstr(v,6) for v in refined), flush=True)
        assert refined[0] > refined[1] > refined[2]
        assert refined[2] < mp.mpf('1e-19')
        cost = [Model(k,B).cost_error() for B in (14,28)]
        assert cost[0] > cost[1] and cost[1] < mp.mpf('1e-7')
        print("errors in (66.3) in units of h:", *(mp.nstr(v,6) for v in cost))
    for k in (2,3,4,5):
        Model(k,10).gradients()
