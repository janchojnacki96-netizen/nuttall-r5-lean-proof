#!/usr/bin/env bash
# All scratch files go into a private, disposable directory.
set -euo pipefail
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -R checks "$tmp/"
cd "$tmp/checks"
bash earlier/test.sh
for bits in 96 180; do
    python3 check.py "$bits"
done
printf '%s\n' 'All checks finished successfully.'
