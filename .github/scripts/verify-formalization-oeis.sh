#!/usr/bin/env bash
set -euo pipefail
number="$1"
source_file="$2"
namespace="$3"
shift 3
test "$#" -gt 0
root="$(cd "$(dirname "$0")/../.." && pwd)"
source="$root/formalizations/oeis-a$number/$source_file"
test -s "$source"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
git clone --filter=blob:none https://github.com/google-deepmind/formal-conjectures.git "$tmp/upstream"
cd "$tmp/upstream"
git checkout f606af160664c5a10952e9a957b100a1cd45bbeb
test "$(cat lean-toolchain)" = leanprover/lean4:v4.33.1
lean --version
mkdir -p FormalConjectures/OEIS
# Normalize only encoding markers and line endings in the temporary build copy.
python3 - "$source" "FormalConjectures/OEIS/$number.lean" <<'PY'
import pathlib, sys
pathlib.Path(sys.argv[2]).write_text(pathlib.Path(sys.argv[1]).read_text(encoding="utf-8-sig"), encoding="utf-8")
PY
lake exe cache get
module="FormalConjectures.OEIS.«$number»"
lake build "$module"
printf 'import %s\n' "$module" > Audit.lean
for theorem in "$@"; do
  printf '#print axioms %s.%s\n' "$namespace" "$theorem" >> Audit.lean
done
report="$root/formalizations/oeis-a$number/lean-axioms.txt"
lake env lean Audit.lean | tee "$report"
python3 - "$report" "$namespace" "$@" <<'PY'
import pathlib, re, sys
s = pathlib.Path(sys.argv[1]).read_text()
ns = sys.argv[2]
allowed = {"propext", "Classical.choice", "Quot.sound"}
for theorem in sys.argv[3:]:
    name = ns + "." + theorem
    pattern = r"'" + re.escape(name) + r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
    matches = re.findall(pattern, s)
    assert len(matches) == 1, f"Missing or ambiguous audit: {name}\n{s}"
    axioms = {x.strip() for x in matches[0].split(",") if x.strip()}
    assert axioms <= allowed, f"{name}: unexpected axioms {axioms - allowed}"
print("All requested theorem axiom checks passed.")
PY
