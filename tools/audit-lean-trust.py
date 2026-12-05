"""Audit Lean's actual transitive #print axioms output.

This does not prove a theorem or authorize a new axiom. An expected
list of exported declarations avoids accepting a successful but empty
or unrelated audit. Native checker axioms are counted separately.
"""
import argparse
from pathlib import Path
import re
import sys

p = argparse.ArgumentParser()
p.add_argument("log", type=Path)
p.add_argument("--expect", action="append", required=True)
p.add_argument("--allow-literature", action="append", default=[])
args = p.parse_args()
standard = {"propext", "Classical.choice", "Quot.sound"}
allow_literature = set(args.allow_literature)
log = args.log.read_text()
rx = re.compile(r"^'([^'\n]+)' depends on (?:axioms:\s*\[([^\]]*)\]|no axioms)(?=\s|$)", re.M)
native_re = re.compile(r"^\S+\._native\.native_decide\.ax_\d+(?:_\d+)*$")
found = {}
bad = []
for m in rx.finditer(log):
    name, body = m.groups()
    if name not in args.expect:
        continue
    axioms = {x.strip().removesuffix("✝") for x in (body or "").split(",") if x.strip()}
    if name in found and found[name] != axioms:
        bad.append(f"{name}: more than one inconsistent result")
    found[name] = axioms
for name in args.expect:
    if name not in found:
        bad.append(f"No audited output for {name}")
        continue
    axioms = found[name]
    native = {a for a in axioms if native_re.fullmatch(a)}
    literature = axioms & allow_literature
    unknown = axioms - standard - native - literature
    if unknown:
        bad.append(f"{name}: disallowed or unreviewed: {', '.join(sorted(unknown))}")
    print(f"{name}: {len(axioms & standard)} standard, "
          f"{len(native)} native-certificate, {len(literature)} explicit literature")
    for a in sorted(literature):
        print(f"  {a}")
if bad:
    print("\n".join(bad), file=sys.stderr)
    sys.exit(1)
