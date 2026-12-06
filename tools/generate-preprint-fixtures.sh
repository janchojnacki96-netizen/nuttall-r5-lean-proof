#!/usr/bin/env bash
# Generate immutable inputs, not evidence of the certified inequalities.
set -euo pipefail
verify=0
if [[ ${1:-} == --verify-only ]]; then verify=1; shift; fi
if [[ $# != 2 || ! $1 =~ ^(142|500|all)$ ]]; then
  echo "Usage: $0 [--verify-only] {142|500|all} FIXTURE_DIRECTORY" >&2
  exit 2
fi
scope=$1
out="$(realpath -m "$2")"
tools="$(cd "$(dirname "$0")" && pwd)"

hash142=46e156f8db755aae6e96d005162b592ebc39eed6fdcb55c674a868d8a674d9da
hash500=0eac390663fbc056d10a6012f5876b96d9e48699c5e048e43a7bf6c496ea898b
verify142() {
  test -s "$out/rank142.mass-hex" &&
    echo "$hash142  $out/rank142.mass-hex" | sha256sum -c
}
verify500() {
  python3 - "$out/rank500-mass-slices" "$hash500" <<'PY'
from pathlib import Path
import hashlib
import sys

root, expected = Path(sys.argv[1]), sys.argv[2]
files = sorted(root.glob("*.hex"))
if [f.name for f in files] != [f"{i:02}.hex" for i in range(41)]:
    sys.exit("Rank 500: expected exactly the canonical hex slices 00–40")
h = hashlib.sha256()
for path in files:
    if not path.is_file() or path.stat().st_size == 0:
        sys.exit(f"Rank 500: missing data in {path.name}")
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1024 * 1024), b""):
            h.update(chunk)
if h.hexdigest() != expected:
    sys.exit("Rank 500: fixture fingerprint mismatch")
print("Rank 500: all 41 fixture slices match the exact fingerprint")
PY
}
if [[ $scope == 142 || $scope == all ]]; then
  if ! verify142; then
    [[ $verify == 0 ]] || exit 1
    bash "$tools/rank142/generate-masses.sh" "$out/rank142.mass-hex"
    verify142
  fi
fi
if [[ $scope == 500 || $scope == all ]]; then
  if ! verify500; then
    [[ $verify == 0 ]] || exit 1
    bash "$tools/rank500/generate-masses.sh" "$out/rank500-mass-slices"
    verify500
  fi
fi
