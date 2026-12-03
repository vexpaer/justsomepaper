#!/usr/bin/env bash
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT

archive="$root/original/fib_catalan_log_balanced.zip"
test -s "$archive"
unzip -tq "$archive"
unzip -q "$archive" -d "$tmp"
project="$tmp/fib_catalan_log_balanced"
test -s "$project/lean-toolchain"
grep -qx 'leanprover/lean4:v4.36.0' "$project/lean-toolchain"
cp "$root/Audit.lean" "$project/Audit.lean"

if grep -REn '\b(sorry|admit|axiom)\b' "$project" --include='*.lean'; then
  echo "Found a proof placeholder or custom axiom declaration." >&2
  exit 1
fi

(
  cd "$project"
  lean --version | tee "$root/toolchain-version.txt"
  lake build 2>&1 | tee "$root/build.log"
  lake env lean Audit.lean 2>&1 | tee "$root/lean-axioms.txt"
)

python3 "$root/scripts/verify_fib_catalan_log_balanced.py"
python3 - "$root/lean-axioms.txt" <<'PY'
import pathlib
import re
import sys

report = pathlib.Path(sys.argv[1]).read_text()
names = [
    "FibCatalan.a_pos",
    "FibCatalan.log_convex_ge32",
    "FibCatalan.log_concave_ge32",
    "FibCatalan.conjecture_26_log_convex",
    "FibCatalan.conjecture_26_log_concave_div_fact",
    "FibCatalan.conjecture_26_log_balanced",
]
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name in names:
    pattern = r"'" + re.escape(name) + r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
    matches = re.findall(pattern, report)
    assert len(matches) == 1, f"Missing or ambiguous axiom report for {name}: {report}"
    axioms = {item.strip() for item in matches[0].split(",") if item.strip()}
    assert axioms <= allowed, f"{name} uses unexpected axioms: {axioms - allowed}"
print("All six declaration axiom audits passed.")
PY
