"""Advance the certified frontier, one (rank, integration level) at a time."""
import argparse
import csv
from fractions import Fraction
import os
from pathlib import Path
import subprocess
import time

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

base = Path(__file__).resolve().parent
parser = argparse.ArgumentParser()
parser.add_argument("--target", type=int, default=10000, choices=range(51,10001), metavar="51..10000")
parser.add_argument("--seconds", type=int, default=600)
parser.add_argument("--depth", type=int, default=14)
args = parser.parse_args()
out = Path("results")
out.mkdir(exist_ok=True)
deadline = time.monotonic() + args.seconds
with (base/"seed.csv").open() as f:
    exact = [0,0,0,0,1,1,1,2]+[int(row["m"]) for row in csv.DictReader(f)]

def publish():
    with (out/"exact.csv").open("w", newline="") as f:
        w=csv.writer(f)
        w.writerow(["r","exact_m"])
        w.writerows(enumerate(exact,1))
    fig,ax=plt.subplots()
    ax.step(range(1,len(exact)+1),exact,where="post")
    ax.scatter(range(1,len(exact)+1),exact,s=8)
    ax.set(xlabel="Rząd r", ylabel="Dokładne minimum m(r)", title="Potwierdzone minima")
    fig.savefig(out/"exact.png",dpi=150)
    plt.close(fig)

def inspect(path,r):
    intervals=[]
    with path.open() as f:
        for row in csv.reader(f):
            if row[0]=="negative":
                p,t,d=map(int,row[1:])
                if not 1<=p<=r or t<0 or d<0: raise ValueError(row)
                return "negative"
            if row[0]!="cell": raise ValueError(row)
            k,d=map(int,row[1:])
            intervals.append((Fraction(k,2**d),Fraction(k+1,2**d)))
    right=Fraction(0)
    for a,b in sorted(intervals):
        if a!=right: raise ValueError("cover gap")
        right=b
    end=Fraction(3,4) if r<=61 else 1 if r<=144 else 2 if r<=9000 else 3
    if right!=end: raise ValueError("incomplete cover")
    return "positive"

def search():
    for r in range(51,args.target+1):
        for m in range(exact[-1],2*r+1):
            path=out/f"r{r}-m{m}.csv"
            if path.exists():
                verdict=inspect(path,r)
            else:
                pending=out/"current.tmp"
                print(f"Checking r={r}, m={m}",flush=True)
                remaining=deadline-time.monotonic()
                if remaining<=0:return f"Time budget reached at r={r}, m={m}"
                try:
                    verdict=subprocess.check_output(["./verify",str(r),str(m),str(args.depth),pending],
                                                    text=True,timeout=remaining).strip()
                except subprocess.TimeoutExpired:
                    pending.unlink(missing_ok=True)
                    return f"Time budget reached at r={r}, m={m}"
                if verdict=="unresolved":
                    pending.unlink()
                    return f"Undecided at r={r}, m={m}, depth={args.depth}"
                if verdict!=inspect(pending,r):raise ValueError("invalid certificate")
                os.replace(pending,path)
            if verdict=="positive":
                exact.append(m)
                publish()
                print(f"EXACT m({r})={m}",flush=True)
                break
        else:raise RuntimeError("all levels failed")
    return "Target reached"

publish()
status=search()
print(status,flush=True)
(out/"status.txt").write_text(f"Last exact rank: {len(exact)}\n{status}\n")
