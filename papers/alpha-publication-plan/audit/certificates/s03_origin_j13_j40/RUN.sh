#!/bin/sh
# Validate delivered precomputed certificate without mpmath (Python standard library).
set -eu
cd "$(dirname "$0")"
python3 verify_bounds.py
python3 verify_exact.py
# Explicit opt-in argument regenerates ALL 79 full-theta moment enclosures.
if [ "${1:-}" = "--regenerate" ]; then
    python3 -u produce.py > produce_recomputed.log 2>&1
    python3 verify_exact.py
fi
