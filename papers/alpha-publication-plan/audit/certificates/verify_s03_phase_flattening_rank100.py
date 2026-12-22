#!/usr/bin/env python3
"""Exact arithmetic for phase-flattening on [2,277/128]."""
from fractions import Fraction as F
from math import factorial,isqrt
def require(label, x):
    assert x, label
    print("PASS",label)
def e_lower(x,n=48):
    return sum(x**j/factorial(j) for j in range(n+1))
def e_upper(x,n=16):
    return e_lower(x,n)+x**(n+1)/factorial(n+1)/(1-x/F(n+2))
pi0=16*sum(F((-1)**j,(2*j+1)*5**(2*j+1)) for j in range(12))-4*sum(F((-1)**j,(2*j+1)*239**(2*j+1)) for j in range(11))
def xlower(u,h,root,L,amin):
    require("sqrt lower "+str(u),root**2<u)
    require("Re power lower "+str(u),4*u*root-F(3,2)*h*h/root>L)
    require("X lower "+str(u),pi0*e_lower(L)>amin)
outer=F(3,50); inner=F(3,200); tmax=F(277,128)
xlower(2-outer,outer,F(1741,1250),F(54,5),150000)
xlower(2-inner,inner,F(14089,10000),F(1118,100),220000)
xlower(F(2),F(0),F(141421356,100000000),F(1131370847,100000000),257400)
require("outer argument",tmax+outer<F(9,4) and 6*F(3,2)*outer==F(54,100))
require("inner beta",36*(tmax+inner)<81 and 36*(2-inner)>F(42,5)**2)
require("inner a",144*(2-inner)**3>33**2)
require("outer positive sector",150000*(1-F(54,100)**2/2)>125000)
require("h derivative and log", F(1,10)/3/(1-F(1,300))**2<F(1,10) and
   119*F(55,100)/(1-F(55,3000))+F(11,10)/(1-F(11,300))+F(9,4)+F(1,1000)<71)
require("Gamma near",F(120*71,150000-120*71)<F(1,16))
require("Q with negligible residual",F(1,16)+F(1,1000)<F(1,15))
require("inner Cauchy correction",
  all(val<cap for val,cap in zip(
  (F(3,2)*471*F(3,2)+60/(2-inner)+(F(1,14)+F(1,80000))/F(9,200),
   F(3,4)*471/F(7,5)+60/(2-inner)**2+2*(F(1,14)+F(1,80000))/F(9,200)**2,
   F(3,8)*471/(F(7,5)*(2-inner))+120/(2-inner)**3+6*(F(1,14)+F(1,80000))/F(9,200)**3,
   F(9,16)*471/(F(7,5)*(2-inner)**2)+360/(2-inner)**4+24*(F(1,14)+F(1,80000))/F(9,200)**4),
  (1250,500,5000,425000))))
require("squared center scale",257400*72-500>4300**2)
a=F(1,33)
require("model derivative ratios",
    9*(1+a)<10 and 9*(1+3*a+a*a)<10 and 81*(1+6*a+a*a+3*a**3)<100)
dv12=F(500+10*1250,1800000-1250)
dv23=F(5000+10*500,15000000-500)
dv24=F(425000+100*500,15000000-500)
require("L curvature over slope",10+dv12<11)
require("D1",9*(a+2*a*a)+dv12+dv23<F(35,100))
require("D2",81*(a+2*a*a+8*a**3+2*a**4)+dv24+(20+dv23)*dv23<4)
require("inverse Rouche", e_upper(F(11,200))-1<F(6,100) and F(94,100)*F(4300,200)>20)
logarg=2*F(35,100)/200+F(4,40000)
require("log R",400*(e_upper(logarg)-1)<F(29,20))
require("exponential R",e_upper(F(29,20))-1<F(7,2))
n=100
fac=[factorial(j) for j in range(2*n+1)]
powers=[20**j for j in range(2*n+1)]
def upnorm(p):
    out=F(0)
    for i in range(p,n,2):
        s=F(0)
        for j in range(p,n,2):
            w=fac[i]*fac[j]; root=isqrt(w)+(isqrt(w)**2<w)
            s+=root*sum(F(1,fac[r]*powers[i+j-2*r])
                        for r in range(min(i,j)) if i+j-2*r>=4)
        out=max(out,s)
    return out
for p in (0,1):
    v=upnorm(p)
    print("BLOCK",p,float(v))
    require("block norm",v<F(13,50))
require("margin",F(7,2)*F(13,50)==F(91,100))
