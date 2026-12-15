"""Upper bounds for integral of the radius slopes. Arb with 96-bit precision."""
from flint import arb,ctx
import csv
ctx.prec=96
P=arb.pi()/2
def lam(t):return (54-18*t)/100
def check(N=256,M=512):
    assert arb(10)/3*(arb(10)/3).exp()<96
    assert (arb(10)/3)*(-P).exp()>arb('0.69')
    assert arb(2).log()<arb('0.70')
    assert P*arb('.62')<1 and lam(P)>arb('.25')
    assert arb('0.30')*P*arb('.62')<arb('.30')
    assert (arb('2.10').exp()-1)*arb('.62')>arb('.8')*P.exp()
    assert (arb('2.40').exp()-1)*arb('.62')>P.exp()
    assert arb('.30')*P.exp()*arb('1.30')/4<arb('.5')
    rows=[]
    for i in range(N):
        a,b=P*i/N,P*(i+1)/N
        vals=[arb(0) for _ in range(3)]
        pairs=[(arb(j)/100,arb(k)/100) for j,k in [(0,18),(18,26),(26,30)]]
        for j in range(M):
            r=b*(j+1)/M
            rm=a*j/M
            H=(1-r.sin()/b.sin())/2 if j+1<M else arb(0)
            Hmax=(1-(rm.sin()/a.sin() if i else arb(j)/M))/2
            L=-(1-H).log(); U=-(1-Hmax).log()
            t=r.exp()
            C=r.cos().max(arb(0)) if (i<N-1 or j<M-1) else arb(0)
            for k,(lo,hi) in enumerate(pairs):
                X=(2*C+lo/t)/t
                Y=(2*(C-U*hi*t).max(arb(0))+lo/t)/(t*(1+U*hi*t)**2)
                bnd=1/(1+hi*X).sqrt().sqrt()
                bnd*=(-L*(1-1/((1+hi*Y)**3).sqrt())/2).exp()
                vals[k]+=(1-bnd)/hi
        gaps=[v/M-lam(a) for v in vals]
        rows.append((i,float(a),float(b),*map(float,gaps)))
        for v,tgt in zip(gaps,['0.0273','0.0120','0.00435']):
            assert v>arb(tgt)>arb('0.002'),(i,v)
    print('radius, certified > .002, minima displayed as floats:',*[min(r[i] for r in rows) for i in (3,4,5)])
    with open('radius.csv','w',newline='') as f:
        out=csv.writer(f);out.writerow(['n','left','right','gap_0_018','gap_018_026','gap_026_03']);out.writerows(rows)
if __name__=='__main__':check()
