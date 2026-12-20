"""Scalar constants for the narrow spectral wedge and uniform outer-contour bounds.
Uses rigorous interval arithmetic; assumes the published finite zero verification
up to T=3e12 and the existing critical saddle/transport certificate.
This is not a certificate of the matrix RHP.
"""
from mpmath import iv
iv.dps=45
I=iv.mpf
r=lambda a,b=1:I(a)/I(b)
B=r(313,100); eps=r(1,10**12); T=r(3*10**12); Y=r(1000)
g1=I(['14.13472514173469379045725198','14.13472514173469379045725199'])
g3=I(['25.01085758014568876321379099','25.01085758014568876321379100'])
assert ((g3/g1)**2).a>B.b
# gamma/(gamma^2-1/4-B*gamma_1^2) decreases for gamma>=T.
slope=T/(T*T-r(1,4)-B*g1**2)
assert slope.b<eps.a
# Up to the far vertical, and also on it for y>=Y, complex rates
# add at most 2 eps Y^2/B to the real phase bound.
penalty=2*eps*Y**2/B
assert (r(-49,100000)/r(11,10)+penalty).b<r(-4,10000).a
# a>=20, all rates Re z>=2. x<=a+1/4.
# E + x^2/2 + a^2/4 <= -a^2/4+2+3a+2log(2a+1)+a/4+1/32.
a=r(20)
far=-a*a/4+2+3*a+2*iv.ln(2*a+1)+a/4+r(1,32)
assert far.b<0
assert (-a/2+r(13,4)+4/(2*a+1)).b<0
# a<=20, x=Y, y>=Y. |v|>=2*y/b-1>=y.
assert (2*Y/iv.sqrt(2)-1).a>Y.b
Amin=r(99,100)
# -a^2+2log(2a+1) decreases for a>=.99.
assert (-2*Amin+4/(2*Amin+1)).b<0
const=-Amin*Amin+2*iv.ln(2*Amin+1)+1+1/Y**2+40*iv.sqrt(2)/Y-iv.ln(Y/41)+penalty
assert const.b<r(-9,10).a
print('max slope:',slope)
print('finite-path complex penalty:',penalty)
print('a>=20 reserve after adding a^2/4:',far)
print('a<=20 far-vertical bound at y=1000:',const)
print('PASS: narrow wedge and both uniform far-contour estimates')
