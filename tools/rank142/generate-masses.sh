#!/usr/bin/env bash
# The MPFR values are proposals; the Lean module independently checks them.
set -euo pipefail
if [[ $# != 1 ]]; then echo "Usage: $0 OUTPUT" >&2; exit 2; fi
out="$(realpath -m "$1")"
here="$(cd "$(dirname "$0")" && pwd)"
root="$(cd "$here/../.." && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
unzip -p "$root/papers/linear-bounds/certificates.zip" rank500/endpoint.cpp > "$tmp/endpoint.cpp"
printf '3e1a42d2d2e42e60418400f32e9b051be9bfe19b58ab8f410b83f387a10b82ad  %s\n' "$tmp/endpoint.cpp" | sha256sum -c
# Use the system MPFR public header, never the supplement's ABI shim.
printf '#include <mpfr.h>\n' > "$tmp/mpfr_compat.h"
# CPPFLAGS and LDLIBS allow distributions where development files live elsewhere.
read -r -a inc <<< "${CPPFLAGS:-}"
read -r -a libs <<< "${LDLIBS:--lmpfr -lgmpxx -lgmp}"
"${CXX:-c++}" -std=c++17 -O3 -fopenmp "${inc[@]}" -I"$tmp" \
  "$here/generate-masses.cpp" "${libs[@]}" -o "$tmp/generate-masses"
OMP_NUM_THREADS="${OMP_NUM_THREADS:-2}" "$tmp/generate-masses" > "$tmp/rank142.mass-hex"
printf '46e156f8db755aae6e96d005162b592ebc39eed6fdcb55c674a868d8a674d9da  %s\n' "$tmp/rank142.mass-hex" | sha256sum -c
mkdir -p "$(dirname "$out")"
mv "$tmp/rank142.mass-hex" "$out"
