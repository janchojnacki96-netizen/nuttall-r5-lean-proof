#!/usr/bin/env bash
# Run with bash verify70.sh, optionally with --full to replay dependencies.
set -euo pipefail
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")"
sha256sum --quiet -c SHA256SUMS
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
for job in angles70 packet70; do
    python3 "$job.py" > "$scratch/$job.log"
    cmp "$job.log" "$scratch/$job.log"
    cat "$scratch/$job.log"
done
if (( $# > 0 )); then
    [[ $# -eq 1 && $1 == --full ]] || { echo "Usage: bash verify70.sh [--full]" >&2; exit 2; }
    for old in upper-bound audit-66 deficit-69; do
        (cd "../$old" && sha256sum --quiet -c SHA256SUMS)
    done
    bash ../upper-bound/check_all.sh > "$scratch/65.log" 2>&1 || { tail -n 25 "$scratch/65.log" >&2; exit 1; }
    cmp ../upper-bound/checks/replay.log "$scratch/65.log"
    python3 ../audit-66/check66.py > "$scratch/66.log"
    cmp ../audit-66/checks66.log "$scratch/66.log"
    python3 ../deficit-69/check69.py > "$scratch/69.log"
    cmp ../deficit-69/checks69.log "$scratch/69.log"
    echo "Full replay of 65 and algebra checks for 66 and 69 match."
fi
echo "Stage 70 checks passed."
