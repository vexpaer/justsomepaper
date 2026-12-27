# Lean source and verification

The complete Lean 4.36.0 source archive is included as MO203695Lean.zip. It contains 8 Lean project files, 5,388 source lines, and 224 declarations. The supplied verification report records 18/18 Lake build jobs, zero sorry, zero native_decide, and only standard axioms.

CI extracts this archive, overlays the corrected Main.lean documentation (the theorem bodies are unchanged), runs lake build, and prints the axiom dependencies of the combined theorem and companion identities.

The original archive's Main.lean docstring had a stale Conjecture 2 display. The actual rhs2 definition and theorem in Conjecture2.lean use the original MathOverflow q-Pochhammer expression. The archive's description of the exponent-3-binomial r-variant as Cigler's comment is also corrected in the overlay.
