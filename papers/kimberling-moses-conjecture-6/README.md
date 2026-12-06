# Kimberling–Moses (2021), Conjecture 6

**Author:** Ximing Wang.

**Priority: provisional mathematical and Lean first for the general corrected result.** Not a first for uniqueness or h=k=2 (Theorems 1 and 3 of the original paper). Conjectures 14–16 are excluded: [trureturing PR #39451](https://github.com/the-omega-institute/trureturing/pull/39451), [prior commit 941758a](https://github.com/the-omega-institute/trureturing/commit/941758a351da3edb21b7abd55f982d9dee48fce8), merged 2026-12-04 before the supplied manuscript. [Original article, p. 8](https://cs.uwaterloo.ca/journals/JIS/VOL24/Kimberling/kimb23.pdf#page=8).

For every h,k≥2 the unique complementary solution has value modulus M=(k+1)(h(k+1)+1) and b-index period P=h(k+1)^2. Initial a values and recurrence hold; printed modulus fails for h≥3 and printed b lag P−5 fails for all h,k≥2. The case h=k=2 is a prior special case, not a new theorem. Search of literature and GitHub on 2026-12-05 found no earlier general corrected resolution; priority remains provisional.

The manuscript is narrowed to Conjecture 6. Its b residue formula uses max(t−2,0) to match Lean Nat subtraction (the original integer-floor formula was wrong at t=1). Source Lean modules are retained; the combined entry point is scoped to Conjecture 6. Gemini reported 12/12 clean build for the original full package, with no sorry and standard axioms only; CI independently checks the extracted scope. No new local compile was performed. Run `lake build` and `lake env lean AxiomAudit.lean` inside lean/, and `python3 verify.py` for finite checks.
