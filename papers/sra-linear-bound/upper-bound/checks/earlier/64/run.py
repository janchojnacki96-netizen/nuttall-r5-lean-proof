"""Reproduce the exact and numerical checks from the report."""
import sys
import subprocess
from pathlib import Path
if not __debug__:
    raise RuntimeError("Run without -O so that the checks are active.")
base = Path(__file__).resolve().parent
for item in ['constants.py','algebra.py','endpoint.py']:
    print(item,flush=True)
    subprocess.run([sys.executable,'-E',str(base/item)],check=True,cwd=base)
