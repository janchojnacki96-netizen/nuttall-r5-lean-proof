#!/usr/bin/env bash
# The MPFR values are proposals; each slice is independently checked in Lean.
set -euo pipefail
if [[ $# != 1 ]]; then echo "Usage: $0 OUTPUT_DIRECTORY" >&2; exit 2; fi
out="$(realpath -m "$1")"
here="$(cd "$(dirname "$0")" && pwd)"
root="$(cd "$here/../.." && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
unzip -p "$root/papers/linear-bounds/certificates.zip" rank500/endpoint.cpp > "$tmp/endpoint.cpp"
printf '3e1a42d2d2e42e60418400f32e9b051be9bfe19b58ab8f410b83f387a10b82ad  %s\n' "$tmp/endpoint.cpp" | sha256sum -c
printf '#include <mpfr.h>\n' > "$tmp/mpfr_compat.h"
read -r -a inc <<< "${CPPFLAGS:-}"
read -r -a libs <<< "${LDLIBS:--lmpfr -lgmpxx -lgmp}"
"${CXX:-c++}" -std=c++17 -O3 -fopenmp "${inc[@]}" -I"$tmp" \
  "$here/generate-masses.cpp" "${libs[@]}" -o "$tmp/generate-masses"
OMP_NUM_THREADS="${OMP_NUM_THREADS:-2}" "$tmp/generate-masses" > "$tmp/rank500.mass-hex"
python3 "$here/split-masses.py" "$tmp/rank500.mass-hex" "$out"
