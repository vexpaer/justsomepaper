#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lake build SparsePerfectPebbling
lake env lean Audit.lean | tee lean-axioms.txt
python3 - <<'PY'
import pathlib, re
report = pathlib.Path("lean-axioms.txt").read_text()
names = ["allOnes_not_stackable","clearable_imp_stackable","triangle_stack_clearable","universal_hub_perfectly_pebblable","coneCycleSq_card","coneCycleSq_edge_card","coneCycleSq_perfectly_pebblable","blockWheel_card","blockWheel_edge_card","blockWheel_perfectly_pebblable"]
allowed = {"propext", "Classical.choice", "Quot.sound"}
for theorem in names:
    name = "SparsePerfectPebbling." + theorem
    pattern = r"'" + re.escape(name) + r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
    matches = re.findall(pattern, report)
    assert len(matches) == 1, f"Missing or ambiguous audit: {name}"
    axioms = {x.strip() for x in matches[0].split(",") if x.strip()}
    assert axioms <= allowed, f"{name}: unexpected axioms {axioms - allowed}"
print(f"All {len(names)} theorem axiom checks passed.")
PY
