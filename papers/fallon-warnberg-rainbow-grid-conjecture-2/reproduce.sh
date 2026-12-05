#!/usr/bin/env bash
set -euo pipefail
PROJECT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
WORK_DIR="${1:-$(mktemp -d)}"
mkdir -p "$WORK_DIR"
unzip -q "$PROJECT_DIR/original-source.zip" -d "$WORK_DIR"
ROOT="$WORK_DIR/fallon_rainbow_grid"
cp "$PROJECT_DIR/manuscript.tex" "$ROOT/manuscript.tex"
cp "$PROJECT_DIR/verify.py" "$ROOT/verify.py"
cp "$PROJECT_DIR/AxiomAudit.lean" "$ROOT/lean/AxiomAudit.lean"
cp "$PROJECT_DIR/README.md" "$ROOT/README.md"
cp "$PROJECT_DIR/SCOPE_AUDIT.md" "$ROOT/SCOPE_AUDIT.md"
cp "$PROJECT_DIR/PRIORITY.md" "$ROOT/PRIORITY.md"
cp "$PROJECT_DIR/RELEASE_NOTES.md" "$ROOT/RELEASE_NOTES.md"
cd "$ROOT/lean"
if grep -R -nE --include='*.lean' 'sorry|admit|native_decide|^[[:space:]]*axiom[[:space:]]' RainbowGrid.lean RainbowGrid AxiomAudit.lean; then
  echo "Forbidden Lean placeholder or axiom declaration found." >&2
  exit 1
fi
lake clean
lake build
lake env lean AxiomAudit.lean | tee "$ROOT/lean-axioms.txt"
python3 - "$ROOT/lean-axioms.txt" <<'PY_AUDIT'
from pathlib import Path
import re
import sys
text = Path(sys.argv[1]).read_text()
expected = {
    "RainbowGrid.disjoint_union_rainbow_additivity",
    "RainbowGrid.rb_consec_exact",
    "RainbowGrid.aw_eq_rb_consec_iff",
    "RainbowGrid.rb_grid_fixed_delta_exact",
    "RainbowGrid.rb_grid_parallel_delta_exact",
    "RainbowGrid.fallon_conjecture_2_dichotomy",
    "RainbowGrid.fallon_conjecture_2_disproof_square",
}
allowed = {"propext", "Classical.choice", "Quot.sound"}
pattern = re.compile(r"'(RainbowGrid\.[^'\n]+)' depends on axioms: \[([^\]]*)\]")
reports = list(pattern.finditer(text))
if {r.group(1) for r in reports} != expected or len(reports) != len(expected):
    raise SystemExit("Unexpected or missing named theorem axiom reports")
if pattern.sub("", text).strip():
    raise SystemExit("Unexpected output in axiom audit")
for report in reports:
    axioms = {x.strip() for x in report.group(2).split(",") if x.strip()}
    if not axioms <= allowed:
        raise SystemExit(f"Non-core axiom dependency: {report.group(0)}")
PY_AUDIT
cd "$ROOT"
python3 verify.py
echo "Lean build, named-theorem axiom audit, and Python verifier passed."
