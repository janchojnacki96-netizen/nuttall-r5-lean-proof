# Auditing the exported Lean declarations

Audit transitive dependencies by running `#print axioms` on the exported
declaration itself. A source scan is not a substitute. For example, from
the repository root after building the rank-32 module:

```sh
tmp=$(mktemp --suffix=.lean)
cat > "$tmp" <<'LEAN'
import Nuttall.CenteredRank32OrderGridClosure
#print axioms Nuttall.signs_two_mul_rank32_order_grid
#print axioms Nuttall.kernelIntegrationOrder_le_two_mul_rank_32_order_grid
LEAN
set -o pipefail
lake env lean "$tmp" | tee rank32-axioms.log
python3 tools/audit-lean-trust.py rank32-axioms.log \
  --expect Nuttall.signs_two_mul_rank32_order_grid \
  --expect Nuttall.kernelIntegrationOrder_le_two_mul_rank_32_order_grid \
  --allow-literature Nuttall.Literature.andreief \
  --allow-literature Literature.andreief
rm "$tmp"
```

The two accepted spellings for Andréief allow Lean's shortened
name printing. The script refuses missing or inconsistent outputs,
`sorryAx`, and unlisted axioms. It reports separately the standard
Lean axioms, explicitly reviewed literature axioms, and the named
results of `native_decide` runs. The latter are a trust category,
not an assertion that the computations ran in the kernel.
The script checks the reported names; review the sources and
the exact build as well, rather than treating a passing log as
a substitute for either.
