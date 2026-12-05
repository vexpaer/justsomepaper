# Formalization scope review

This note distinguishes the supplied Lean declarations from the broader mathematical wording in the supplied manuscript. The manuscript is preserved unchanged for provenance.

## Theorem 1

pauli_twirl_identity and depol_eq_bloch_shrink prove exact identities in the file's custom Mat2/CRing model. This is a valid algebraic formalization of those stated expressions. It is not built on the standard complex-matrix quantum-channel API.

## Theorem 2

The Lean file defines integer-valued expressions depolP0, depolP, depolLam, ptSymEig and ptAntiEig. It proves:
- the scalar weight sum depolP0 + 3 * depolP = 3 * D;
- nonnegativity conditions on those weights;
- the sign condition ptAntiEig ≥ 0 iff D ≤ 2*qNum;
- the scalar inequality 3 * depolLam ≤ 2*(3*D) iff D ≤ 4*qNum.

It does **not** define a Choi matrix, a partial-transpose matrix, or their eigenvalues. It therefore does not prove that ptSymEig/ptAntiEig are the spectrum of the actual partial transpose. Similarly, antidegradable_cloning_iff proves a scalar Bloch-contraction inequality; it does not construct a cloning channel or prove the channel's antidegradability. The manuscript's Choi-spectrum and cloning/antidegradability labels should be read as mathematical context for these scalar identities, not as completed Lean formalizations of those channel-theoretic statements.

## Theorem 3

repEven and repOdd are recursively defined integer-valued weighted sums indexed by qubit count and bit-flip weight. Lean proves the parity and binomial identities for these recursive definitions for all natural parameters. The Lean file does not separately define the sums by an explicit finite enumeration of all Pauli strings or define a recovery circuit. The supplied Python verifier explicitly enumerates the 4^n Pauli strings for 1 ≤ n ≤ 6 and checks the formulas on those finite cases.

## Theorem 4

The finite certificates verify the ordering of the hard-coded threshold values and selected arithmetic points. They do not independently re-derive the cited literature's capacity bounds or certify the underlying numerical research papers.

## Verification status

The supplied manuscript reports a clean Lean 4.36.0 build, 0 sorry, 0 warnings and no custom axioms. The user explicitly accepts Gemini's successful Lean report without requiring a separate local compilation. Repository CI replays the build and audits named theorem dependencies. The supplied Python verifier was executed and all four test groups passed.

## Consequence for claims

The strongest defensible claim is a provisional formalization of the recurrence-based all-n Pauli weight/phase-parity identities, accompanied by standard algebraic channel identities and scalar threshold checks. No quantum-capacity formula, new capacity lower bound, full Choi-spectrum formalization, or channel-antidegradability proof is included.
