# Lean source layout

The full submitted Lean 4.36.0 project is stored in the adjacent ../source_bundle.zip under lean/. This directory tracks the corrected ChordalRing/Main.lean overlay and the explicit Audit.lean theorem-axiom check. CI extracts the archive, applies these tracked files, then builds and audits the resulting project.
