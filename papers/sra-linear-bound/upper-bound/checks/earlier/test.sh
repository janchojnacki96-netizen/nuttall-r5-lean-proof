#!/bin/bash
set -euo pipefail
unset PYTHONOPTIMIZE
cd "$(dirname "$0")"
for d in 50 51 52; do
    echo "Stage $d"
    bash "$d/run.sh"
done
echo "Stage 61, analytic strip"
(cd 61 && python3 algebra.py && bash strip/run.sh)
echo "Stage 64"
(cd 64 && python3 run.py)
