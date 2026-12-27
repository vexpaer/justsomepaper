#!/usr/bin/env bash
set -euo pipefail
root="$(cd "$(dirname "$0")/../.." && pwd)"
paper="$root/papers/forbidden-sum-complementary"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
git clone --filter=blob:none https://github.com/google-deepmind/formal-conjectures.git "$tmp/upstream"
cd "$tmp/upstream"
git checkout f606af160664c5a10952e9a957b100a1cd45bbeb
test "$(cat lean-toolchain)" = leanprover/lean4:v4.33.1
lean --version
mkdir -p "$tmp/gap"
python3 - "$paper" "$tmp/gap" <<'PY'
import pathlib, sys
src, dst = map(pathlib.Path, sys.argv[1:])
for name in ("ForbiddenSumComplementary", "A394576GapCore", "A394576Gap"):
    fn = name + ".lean"
    (dst / fn).write_text((src / fn).read_text(encoding="utf-8-sig"), encoding="utf-8")
PY
lake exe cache get
cat > "$tmp/gap/Audit.lean" <<'LEAN'
import A394576Gap
#print axioms ForbiddenSumComplementary.u_even_closed_form
#print axioms ForbiddenSumComplementary.u_odd_succ_closed_form
#print axioms ForbiddenSumComplementary.echo_law
#print axioms ForbiddenSumComplementary.b_star_eq_sum_a_star
#print axioms ForbiddenSumComplementary.forbidden_sum_pair_exists
#print axioms ForbiddenSumComplementary.forbidden_sum_pair_unique
#print axioms ForbiddenSumComplementary.universal_envelope_bounds
#print axioms ForbiddenSumComplementary.stable_block_length
#print axioms ForbiddenSumComplementary.stable_block_endpoints_closed_form
#print axioms ForbiddenSumComplementary.stable_blocks_exact
#print axioms ForbiddenSumComplementary.a394676_complete_resolution
#print axioms ForbiddenSumComplementary.a394576_conjectures_1_2
#print axioms ForbiddenSumComplementary.a394576_gap_structure
#print axioms ForbiddenSumComplementary.a394576_gap_count
#print axioms A394576Gap.gapWord_sum
#print axioms A394576Gap.deficit_of_bridge
#print axioms A394576Gap.ceil_step_one
#print axioms A394576Gap.wave_gap_word
#print axioms A394576Gap.gap_count_formula
LEAN
# Evaluate Lean from the pinned Lake environment, retaining its dependency paths.
lake env bash -euo pipefail -c '
  cd "$1"
  export LEAN_PATH="$PWD:${LEAN_PATH:-}"
  lean -o A394576GapCore.olean A394576GapCore.lean
  lean -o ForbiddenSumComplementary.olean ForbiddenSumComplementary.lean
  lean -o A394576Gap.olean A394576Gap.lean
' bash "$tmp/gap" | tee "$paper/lean-build.txt"
# Separate build logging from the exact audit, so printed declarations can
# also occur in the source files without producing ambiguous audit matches.
lake env bash -euo pipefail -c '
  cd "$1"
  export LEAN_PATH="$PWD:${LEAN_PATH:-}"
  lean Audit.lean
' bash "$tmp/gap" | tee "$paper/lean-axioms.txt"
python3 - "$paper/lean-axioms.txt" "$tmp/gap/Audit.lean" <<'PY'
import pathlib, re, sys
report, audit = (pathlib.Path(p).read_text() for p in sys.argv[1:])
allowed = {"propext", "Classical.choice", "Quot.sound"}
names = re.findall(r"^#print axioms (\S+)$", audit, re.M)
assert len(names) == 19 and len(set(names)) == 19
for name in names:
    pattern = r"'" + re.escape(name) + r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
    matches = re.findall(pattern, report)
    assert len(matches) == 1, f"Missing or ambiguous audit: {name}"
    axioms = {x.strip() for x in matches[0].split(",") if x.strip()}
    assert axioms <= allowed, f"{name}: unexpected axioms {axioms - allowed}"
print("All 19 theorem axiom checks passed.")
PY
python3 "$paper/verify_gap.py"
