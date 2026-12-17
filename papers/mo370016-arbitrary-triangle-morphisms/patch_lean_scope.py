#!/usr/bin/env python3
"""Correct stale scope-only comments in the supplied MO370016 Lean snapshot.

No Lean declarations or proof terms are changed. The mathematical formalization
scope is documented in README.md and SCOPE_AUDIT.md.
"""
from pathlib import Path
import re
import sys

root = Path(sys.argv[1] if len(sys.argv) > 1 else "MO370016Lean")
root_file = root / "MO370016Lean.lean"
obstruction_file = root / "MO370016Lean" / "Obstruction.lean"

root_text = root_file.read_text()
new_root = """/-- Core formalized results for MathOverflow 370016:
    1. The canonical cone-to-quotient homology comparisons in degrees 0 and 1.
    2. Chain-level perturbation data, liftability criteria, and invariance under an explicit lift.
    3. Algebraic invariants separating the supplied integer and local-Artinian counterexamples.
    The general derived-category classification of all compatible morphisms and its Ext^1
    embedding are proved in the manuscript, not formalized in this Lean project. -/"""
root_text, n = re.subn(r"/-- Complete formal resolution of MathOverflow 370016:.*? -/", new_root, root_text, count=1, flags=re.S)
if n == 0 and "Core formalized results for MathOverflow 370016" not in root_text:
    raise SystemExit("Root Lean scope comment not found")
root_file.write_text(root_text)

obs_text = obstruction_file.read_text()
new_header = """ /-
  MO370016Lean/Obstruction.lean
  Chain-level perturbation data, an explicit homotopy witness, invariance of ConeH0 under
  liftable perturbations, and sufficient liftability criteria (u surjective or u' injective).
  The full derived-category quotient description of Delta and its Ext^1 embedding are not
  formalized in this file.
-/"""
obs_text, n1 = re.subn(r"/-\s*MO370016Lean/Obstruction\.lean.*?-/",
                      new_header.strip(), obs_text, count=1, flags=re.S)
new_struct = """/-- Chain-level perturbation data (0, beta) : C -> C' with beta o u = 0 and an
    explicit homotopy witness s : C.deg1 -> C'.deg0 satisfying beta = u' o s.
    This data is used to verify the displayed counterexamples; it is not a model of the
    general derived category or the full classification theorem. -/"""
obs_text, n2 = re.subn(r"/-- A triangle-compatible perturbation.*? -/", new_struct, obs_text, count=1, flags=re.S)
if n1 == 0 and "The full derived-category quotient description" not in obs_text:
    raise SystemExit("Obstruction module header not found")
if n2 == 0 and "This data is used to verify the displayed counterexamples" not in obs_text:
    raise SystemExit("Obstruction structure docstring not found")
obstruction_file.write_text(obs_text)
