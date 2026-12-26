"""Plot for Lambda XII. Finite, floating-point illustration. Not a proof."""
from math import isqrt, pi
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.ticker import FuncFormatter
import numpy as np

def prime_sum(x, t, limit):
    mask = np.ones(limit+1, dtype=bool)
    mask[:2] = False
    for i in range(2, isqrt(limit)+1):
        if mask[i]:
            mask[i*i::i] = False
    primes = np.flatnonzero(mask)
    lp = np.log(primes)
    return np.array([np.sum((lp/primes)*np.exp(-(lp-y)**2/(4*t)))
                     for y in x])/np.sqrt(4*pi*t)

x = np.linspace(0,10,1201)
t = 1/50
g = prime_sum(x,t,500000)
gap = (1-g)*np.exp(x/2-t/4)/2
assert gap.max()<.68 and g.max()<1 and gap[x>=6.02].min()>.10
dark,blue,teal,muted,amber = '#142B44','#1659BD','#057365','#435D72','#AC4B12'
plt.rcParams.update({'font.family':'DejaVu Sans','font.size':12,'text.color':dark})
fig,(top,bot)=plt.subplots(2,1,figsize=(10,7.85),dpi=140)
fig.subplots_adjust(left=.095,right=.955,top=.79,bottom=.15,hspace=.6)
fig.text(.045,.946,'LAMBDA  XII     /     SUMA PO LICZBACH PIERWSZYCH',color=teal,weight='bold',size=11)
fig.text(.045,.892,'Jak blisko wartości 1 jest suma?',size=23,weight='bold')
for ax in (top,bot):
    ax.set_xlim(0,10)
    ax.spines[['left','right','top']].set_visible(False)
    ax.spines['bottom'].set_color('#A9BACC')
    ax.tick_params(length=0,pad=7,labelcolor=muted,labelsize=11)
    ax.set_xticks(np.arange(11))
    ax.yaxis.set_major_formatter(FuncFormatter(lambda y,j:('%g'%y).replace('.',',')))
    ax.grid(axis='y',color='#DDE6EE',lw=.8)
    ax.set_axisbelow(True)
top.set_ylim(0,1.10)
top.set_yticks([0,.25,.5,.75,1])
top.set_title(r'A     Suma ważona $G_{1/50}(x)$',loc='left',size=14,pad=11,weight='bold')
top.axhline(1,lw=1.6,color=amber,ls=(0,(4,2)))
top.plot(x,g,color=blue,lw=2.6)
top.text(.12,1.025,'próg 1',color=amber,va='bottom',fontsize=11)
top.text(4.5,.39,'Każda liczba pierwsza $p$ wnosi najwięcej\nw pobliżu punktu $x=\\log p$.',color=muted,fontsize=12,va='center')
bot.set_ylim(0,.68)
bot.set_yticks([0,.1,.25,.4,.55])
bot.set_title(r'B     Zapas do progu po zmianie skali  $\frac{1}{2} e^{x/2-1/200}(1-G_{1/50}(x))$',loc='left',size=14,pad=13,weight='bold')
bot.plot(x,gap,color=teal,lw=2.45)
bot.hlines(.10,6.02,10,ls='--',color=amber,lw=1.8)
bot.text(6.10,.038,'dolna granica 0,10 od x = 6,02',color=amber,fontsize=11)
bot.text(5.25,.575,'Po przeskalowaniu widać odległość od progu.',fontsize=11,color=muted)
fig.text(.526,.073,'x     /     logarytm naturalny skali',ha='center',color=dark,size=12)
fig.text(.045,.019,'Ilustracja numeryczna dla p ≤ 500 000. Dowód nierówności i zakres jej stosowania podano w rozdziale XII.',color=muted,size=9.6)
fig.savefig('Lambda_XII_suma.png', facecolor='white')
print('G(0), G(5), G(10):',g[::600])
