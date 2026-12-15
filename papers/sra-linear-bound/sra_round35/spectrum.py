"""Numerical scaling check of the theta kernel. No interval claims."""
import numpy as np
from scipy.linalg import eigvalsh
from pathlib import Path
import csv

def run(N, length):
    x=1/N+1j*(1.1+0.8*(np.arange(length)+.5)/length)
    t=(np.log(x)/4)**2
    W=np.exp(4*np.sqrt((t[:,None]+t[None,:])/2))
    assert np.min(W.real)>0 and np.max(np.abs(np.diag(W)-x))<1e-12
    s=np.zeros_like(W)
    for m in range(1,1+int(np.ceil(np.sqrt(52/(np.pi*W.real.min()))))):
        q=np.pi*m*m*W
        s+=q*(2*q-3)*np.exp(-q)
    K=s*W**.25*(.8/length)
    B=K@K.conj().T
    squared=np.trace(B).real
    top=eigvalsh(B,subset_by_index=[length-1,length-1])[0]
    return (N,length,squared/N**4,np.sqrt(top/N**3),squared/top,squared/top/N)

if __name__=='__main__':
    records=[]
    for N in (16,32,64,128,256,512):
        x=run(N,2*N)
        y=run(N,3*N)
        print(N,'scaled HS^2, op, stable rank and ratio:',y[2:],'two mesh rel error',np.max(np.abs(np.array(x[2:])/y[2:]-1)),flush=True)
        records.extend([x,y])
    with open(Path(__file__).with_name('spectrum.csv'),'w') as f:
        out=csv.writer(f)
        out.writerow(('N','grid','HS_squared_over_N4','op_over_N_1.5','stable_rank','stable_rank_over_N'))
        out.writerows(records)
