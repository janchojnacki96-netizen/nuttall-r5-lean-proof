"""Reproduce the interval and symbolic checks in the stage 65 paper."""
from pathlib import Path
import os,sys,subprocess
from flint import ctx
if not __debug__:
    raise SystemExit('Enable assertions by running Python without -O.')
os.chdir(Path(__file__).resolve().parent)
import initial,phase,radius
if len(sys.argv)>1:
    ctx.prec=int(sys.argv[1])
    if ctx.prec<96: raise ValueError('precision below 96')
    for mod in (initial,phase,radius):
        mod.P=initial.arb.pi()/2
    phase.c=initial.c=initial.arb(62)/100
    initial.lam=(54-18*initial.P)/100
print('Arb bits:',ctx.prec,flush=True)
radius.check()
initial.check()
phase.check(0)
phase.check(1)
subprocess.run([sys.executable,'-E','algebra65.py'],check=True)
