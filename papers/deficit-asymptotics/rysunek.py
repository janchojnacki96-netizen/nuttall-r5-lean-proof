import numpy as np
import matplotlib.pyplot as plt
from scipy.optimize import brentq
from matplotlib.patches import FancyArrowPatch
e=.25
lam=1
C=2.25-np.log(4)
R=brentq(lambda r:2/r-1-e*(np.log(r-lam*r/(2+e*r))+1-C),.05,6)
h=lam*R/(2+e*R)
u=R-h
a,b=u-h,2*np.sqrt(u*h)
def level(x,y):
    w=x+1j*y
    v=(a-w+np.sqrt((w-a)**2+b*b))/(2*u)
    def g(v):return ((2/R-e)*u*v+(2-e*w)*np.log(1-v)).real-lam*np.log(abs(v))
    return g(v)-g(-h/(u*v))
y=np.linspace(-b,b,241)
x=[brentq(level,a+1e-10,5,args=(t,)) if abs(t)<b else a for t in y]
navy='#173850';teal='#007a78';red='#ad501b'
fig,(ax,bx)=plt.subplots(1,2,figsize=(9,3.6),gridspec_kw={'width_ratios':[.85,1.15]})
def line(ax,p,q,color,ls='-'):
    ax.plot([p[0],q[0]],[p[1],q[1]],ls,color=color,lw=1.8)
    d=np.subtract(q,p)
    ax.add_patch(FancyArrowPatch(p+.44*d,p+.62*d,arrowstyle='-|>',mutation_scale=14,color=color,lw=1.4))
ax.axvline(0,color='.67',lw=.8);ax.axhline(0,color='.67',lw=.8)
ax.plot([a,a],[-b,b],':',color='.6')
ax.plot(x,y,color=teal,lw=2)
ax.plot(x[120],0,'^',color=teal)
line(ax,(a,b),(a,b+1.2),navy);line(ax,(a,-b-1.2),(a,-b),navy)
for t,s in [(b,'$A$'),(-b,r'$\overline{A}$')]:
    ax.plot(a,t,'o',color=navy);ax.text(a+.32,t+(0.13 if t>0 else -0.25),s,fontsize=13)
ax.text(max(x)+.13,.35,'$K$',color=teal,fontsize=14)
ax.text(a,-.36,'$a$',ha='center')
ax.text(-.22,.13,'0');ax.text(2.3,.14,'Re $w$');ax.text(-.14,b+1,'Im $w$',ha='right')
ax.set_xlim(-1,3.4);ax.set_ylim(-b-1.3,b+1.3)
ax.set_title('Kontur w płaszczyźnie $w$',color=navy)
line(bx,(-1.35,0),(0,0),teal);line(bx,(0,0),(1.35,0),navy)
for s in [-1,1]:line(bx,(-.62,s*1.08),(0,0),teal)
line(bx,(0,0),(1,-.75),red,'--')
for xx,yy,t,col in [(-1,.13,'$J_1$',teal),(.88,.13,'$I+e_{12}$',navy),(-1,.78,'$L(1)$',teal),(-1,-.85,'$L(1)$',teal),(.38,-.98,'obraz pionu',red)]:
    bx.text(xx,yy,t,color=col,fontsize=11)
bx.set_aspect('equal');bx.set_xlim(-1.45,1.45);bx.set_ylim(-1.22,1.22)
bx.set_title('Model przy $A$ w zmiennej $l$',color=navy)
for z in [ax,bx]:z.axis('off')
plt.tight_layout();fig.savefig('kontur.pdf',bbox_inches='tight')
