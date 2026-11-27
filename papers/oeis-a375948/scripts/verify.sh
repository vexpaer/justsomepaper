#!/usr/bin/env bash
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
unzip -q "$root/original/oeis-a375948-lean.zip" -d "$tmp/source"
mapfile -t sources < <(find "$tmp/source" -type f -name '375948.lean')
test "${#sources[@]}" -eq 1
source="${sources[0]}"
python3 - "$source" "$root/FormalConjectures/OEIS/375948.lean" <<'PY'
import pathlib, sys
def normalize(p):
    return [line.strip() for line in pathlib.Path(p).read_text(encoding="utf-8-sig").splitlines() if line.strip()]
assert normalize(sys.argv[1]) == normalize(sys.argv[2]), "Source copy differs from original ZIP"
PY
git clone --filter=blob:none https://github.com/google-deepmind/formal-conjectures.git "$tmp/upstream"
cd "$tmp/upstream"
git checkout f606af160664c5a10952e9a957b100a1cd45bbeb
test "$(cat lean-toolchain)" = leanprover/lean4:v4.33.1
mkdir -p FormalConjectures/OEIS
cp "$source" FormalConjectures/OEIS/375948.lean
lake exe cache get
lake build 'FormalConjectures.OEIS.«375948»'
cat > Audit375948.lean <<'LEAN'
import FormalConjectures.OEIS.«375948»
#print axioms OeisA375948.kurkovPair_eq
#print axioms OeisA375948.egfC_pow_mul
#print axioms OeisA375948.egfA_pow_mul
#print axioms OeisA375948.conjecture_kurkov_a375948
#print axioms OeisA375948.egf_a375948_spec
#print axioms OeisA375948.coupled_recurrence_a375949
#print axioms OeisA375948.a375948_initial
#print axioms OeisA375948.a305404_initial
#print axioms OeisA375948.a375949_initial
LEAN
lake env lean Audit375948.lean | tee "$root/lean-axioms.txt"
python3 - "$root/lean-axioms.txt" <<'PY'
import pathlib,re,sys
s=pathlib.Path(sys.argv[1]).read_text()
matches=re.findall(r"depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms",s)
assert len(matches)==9,s
allowed={"propext","Classical.choice","Quot.sound"}
for m in matches:
    assert {x.strip() for x in m.split(",") if x.strip()} <= allowed,m
PY
