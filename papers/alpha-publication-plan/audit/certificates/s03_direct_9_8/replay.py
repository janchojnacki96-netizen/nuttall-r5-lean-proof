#!/usr/bin/env python3
"""Reproduce the full-theta S03 card [9/8,19/16]. Requires mpmath and SciPy."""
from pathlib import Path
from subprocess import run
from sys import executable
from tempfile import TemporaryDirectory
from shutil import copy2
src=Path(__file__).resolve().parent
stages=[
 "s03_direct_fft_9_8_gates.py","s03_direct_fft_9_8_samples.py",
 "s03_direct_fft_9_8_jets.py","s03_direct_fft_9_8_check_r3.py",
 "s03_direct_fft_9_8_finish_r2.py",
]
with TemporaryDirectory(prefix="s03_9_8_") as tmp:
 for name in stages:copy2(src/name,tmp)
 for name in stages:run([executable,"-B",name],cwd=tmp,check=True)
