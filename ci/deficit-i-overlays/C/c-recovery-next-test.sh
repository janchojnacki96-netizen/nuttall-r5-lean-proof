#!/usr/bin/env bash
# Requires two pre-existing exact checkouts plus resolved/cached Mathlib.
# $1 must be a DISPOSABLE C checkout. This script copies sources into it.
# Do not run in a shared or personal source checkout.
set -euo pipefail
export GIT_NO_LAZY_FETCH=1
if [[ $# -ne 4 ]]; then
  echo 'Usage: bash c-recovery-next-test.sh DISPOSABLE_C PINNED_B EXPORTED_NOTES OUT_DIR' >&2
  exit 2
fi
C=$(realpath "$1")
B=$(realpath "$2")
S=$(realpath "$3")
OUT=$(realpath -m "$4")
C_SHA=5fbbe2525ab7b382fded5177013478374d30f771
B_SHA=2e906b0aeec6ae25e505a837ad1f20da4a1063d4
ML_SHA=56a005855ea17e0b0958f73ec801ae140b0a1679
test "$C" != "$B"
test "$(git -C "$C" rev-parse HEAD)" = "$C_SHA"
test "$(git -C "$B" rev-parse HEAD)" = "$B_SHA"
git -C "$C" diff --quiet HEAD --
git -C "$B" diff --quiet HEAD --
test "$(lake --version)" = 'Lake version 5.0.0-src+eb6cafb (Lean version 4.35.0)'
test -s "$C/lake-manifest.json"
test "$(git -C "$C/.lake/packages/mathlib" rev-parse HEAD)" = "$ML_SHA"
for p in Mathlib/Analysis/Complex/RealDeriv Mathlib/LinearAlgebra/Matrix/NonsingularInverse; do
  test -s "$C/.lake/packages/mathlib/.lake/build/lib/lean/$p.olean"
done
for p in $(python3 -c 'import json,sys; print(*(p["name"] for p in json.load(open(sys.argv[1]))["packages"]))' "$C/lake-manifest.json"); do
  test -d "$C/.lake/packages/$p"
done
test "$(git hash-object -- "$C/Nuttall/DeficitIAiryD7Certificate.lean")" = bd64667d1a55c3dc3796d8f5a8f1d78a3616e16b
test "$(git hash-object -- "$C/Nuttall/DeficitIAiryUniformMatching.lean")" = 3b180567d09109302a9927d6861b9ccddd96ff06

verify_input() {
  local h=$1 p=$2 input=$3
  test ! -e "$C/$p"
  test "$(git hash-object -- "$input")" = "$h"
}
while read -r h p; do
  verify_input "$h" "$p" "$B/$p"
  test "$(git -C "$B" rev-parse "HEAD:$p")" = "$h"
done < "$S/c-recovery-b-imports.sha1"
while read -r h p; do
  verify_input "$h" "Nuttall/$p" "$S/$p"
done <<'EOF'
890524a3e67422a55ac4bba7c2074ff25662049c DeficitISharedMellinJumpRank.lean
a8ef18de7acd81ea67c4272507793b61921c1776 DeficitISharedMellinCircleBudget.lean
8882ba65cf4a8d45fcfde0cdc5d8fe35948f32eb DeficitIAiryCircleExitSign.lean
EOF

mkdir -p "$OUT"
while read -r h p; do cp -- "$B/$p" "$C/$p"; done < "$S/c-recovery-b-imports.sha1"
for p in DeficitISharedMellinJumpRank.lean DeficitISharedMellinCircleBudget.lean DeficitIAiryCircleExitSign.lean; do
  cp -- "$S/$p" "$C/Nuttall/$p"
done
cd "$C"
# A listing of the exact full project-source closure can be saved before elaboration.
python3 - "$S/c-recovery-b-imports.sha1" > "$OUT/c-recovery-project-dag.sha1" <<'PY'
import re
from pathlib import Path
import subprocess
import sys

known = {}
for l in Path(sys.argv[1]).read_text().splitlines():
    h, p = l.split()
    known[p] = h
known.update({
    "Nuttall/DeficitISharedMellinJumpRank.lean": "890524a3e67422a55ac4bba7c2074ff25662049c",
    "Nuttall/DeficitISharedMellinCircleBudget.lean": "a8ef18de7acd81ea67c4272507793b61921c1776",
    "Nuttall/DeficitIAiryCircleExitSign.lean": "8882ba65cf4a8d45fcfde0cdc5d8fe35948f32eb",
})
out = {}
def git(*args):
    return subprocess.check_output(["git", *args], text=True).strip()
def visit(module):
    path = module.replace(".", "/") + ".lean"
    if path in out:
        return
    live = git("hash-object", "--", path)
    pinned = known.get(path) or git("rev-parse", f"HEAD:{path}")
    assert live == pinned, (path, live, pinned)
    out[path] = live
    for m in re.finditer(r"^(?:public\s+|private\s+|meta\s+)*import\s+([^\n]+)", Path(path).read_text(), re.M):
        for sub in m[1].split("--", 1)[0].split():
            if sub.startswith(("Nuttall.", "W5.")):
                visit(sub)

for root in ("Nuttall.DeficitISharedMellinCircleBudget", "Nuttall.DeficitIAiryCircleExitSign"):
    visit(root)
assert set(known) <= set(out), sorted(set(known) - set(out))
for path, h in sorted(out.items()):
    print(h, path)
PY
lake --no-cache build Nuttall.DeficitISharedMellinCircleBudget Nuttall.DeficitIAiryCircleExitSign \
  2>&1 | tee "$OUT/c-recovery-named.log"

cat > "$OUT/CRecoveryFresh.lean" <<'EOF'
import Nuttall.DeficitISharedMellinCircleBudget
import Nuttall.DeficitIAiryCircleExitSign
#print axioms Nuttall.DeficitI.SharedMellinJumpRank.exists_rank_log_floor
#print axioms Nuttall.DeficitI.SharedMellinJumpRank.half_le_actual_epsilon_mul_log
#print axioms Nuttall.DeficitI.SharedMellinCircleBudget.d7_budget_of_fractional_mellin
#print axioms Nuttall.DeficitI.SharedMellinCircleBudget.exists_actual_mellin_circle_budget
#print axioms Nuttall.DeficitI.AiryCircleExitSign.phaseM_im_neg_upper
#print axioms Nuttall.DeficitI.AiryCircleExitSign.upper_vertical_phase_im_pos
#print axioms Nuttall.DeficitI.AiryCircleExitSign.upper_exit_arg_neg_of_phase
EOF
lake --no-cache env lean "$OUT/CRecoveryFresh.lean" 2>&1 | tee "$OUT/c-recovery-fresh.log"
python3 - "$OUT/c-recovery-fresh.log" "$OUT/CRecoveryFresh.lean" <<'PY'
import re
import sys
from pathlib import Path
s = Path(sys.argv[1]).read_text()
expect = set(re.findall(r"^#print axioms (\S+)", Path(sys.argv[2]).read_text(), re.M))
actual = {}
for name, axioms in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", s):
    actual[name] = {x.strip() for x in axioms.split(",") if x.strip()}
for name in re.findall(r"'([^']+)' does not depend on any axioms", s):
    actual[name] = set()
assert set(actual) == expect, (expect, actual)
base = {"propext", "Classical.choice", "Quot.sound"}
for name, axioms in actual.items():
    assert axioms <= base, (name, axioms - base)
print(f"{len(expect)} exact target declarations; standard axioms only")
PY
