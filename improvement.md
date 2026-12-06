# Improvement backlog

Last updated: 2026-12-06 (UTC+08:00)

A living, evidence-based queue for correcting, completing and strengthening existing JustSomePaper projects. This is separate from [research ratings](RATING_POLICY.md), [priority assessments](PRIORITY.md) and [publication tracking](PUBLICATION.md).

## Triage and maintenance

| Priority | Meaning |
| --- | --- |
| P0 | Confirmed mathematical error, false theorem, invalid formalization or materially misleading public claim; correct or withdraw affected claims first. |
| P1 | Material proof gap, incomplete end-to-end formalization, missing verification, or release blocked by a demonstrable defect. |
| P2 | Substantial mathematical strengthening, remaining cases or reusable formalization improvements. |
| P3 | Documentation, packaging, attribution, reproducibility or presentation improvements. |

Priority is independent of O.W.L. grade. Status: Open / Investigating / In progress / Blocked / Resolved. Evidence: Confirmed defect / Documented scope gap / Audit required / Research opportunity. A provisional result or an intentionally limited theorem is not automatically erroneous.

For each new entry record a stable ID, project path, type, evidence (specific theorem, source file, issue, or pinned CI run), precise next action and objective acceptance criteria. Re-check existing IDs before adding duplicates. Keep verified fixes in the resolved log with commit/release links and retain the history. Do not close a mathematical gap merely because a Lean build passes; check theorem statements, hypotheses, correspondence to the original problem, imports and axiom audit. Do not label an improved OQP result a full solution. Update project README, root README, PRIORITY.md and ratings.json when affected; publish a corrected/new release when appropriate. Re-audit prior claims before submission to external registries.

## P0 — confirmed defects

No new P0 defect has been independently established in this initial index-level triage. Add verified defects here immediately, with a counterexample or exact failing statement and affected releases. Suspicions belong in the audit queue below until substantiated.

## P1 — material verification and completion gaps

| ID | Project | Evidence / current gap | Next action and closure criterion | Status |
| --- | --- | --- | --- | --- |
| IMP-001 | [Roberts four-vortex stability](papers/roberts-kite-four-vortex-stability/) | Root README records computer-assisted mathematical classification and scoped Lean coverage. | Audit the active development branch and formalize the full claimed physical dynamics, elliptic C1 nonlinear stability, critical and resonant cases; verify statement correspondence, axiom audit and pinned CI; release only after completion. | In progress (recheck branch) |
| IMP-002 | [MO 504074](papers/mo504074-sharp-nilpotent-products/) | Root README explicitly excludes the Briançon–Skoda upper bound from Lean. | Formalize or rigorously instantiate the upper-bound theorem, connect it to the constructive lower bound, and prove the exact maximum in Lean. | Open |
| IMP-003 | [MO 511777](papers/mo511777-derived-brick-nakayama/) | Root README says partial Lean only, without concrete derived-category instance. | Construct the actual derived category and brick predicates, discharge abstraction hypotheses and prove both directions of the dichotomy. | Open |
| IMP-004 | [MO 466063](papers/mo466063-epi-sourced-ar-sequences/) | Root README records abstract/combinatorial model only. | Verify the Type A criterion against actual representation-theoretic definitions and formalize the bridge; distinguish the unproved general classification. | Open |
| IMP-005 | [C11](papers/c11-qubit-depolarizing-structure/) | Root README: no Choi matrix or channel antidegradability in Lean. | Build the physical channel model and connect the Pauli identities to the precisely claimed channel-level results. Do not claim the exact capacity threshold. | Open |
| IMP-006 | [Partial domination Vizing](papers/partial-domination-vizing-disproof/) | Root index points to verification details rather than asserting complete Lean coverage. | Inspect source and CI; verify connected broom construction, all rational p in (0,1), and unbounded ratio in the actual graph model. Record exact missing components before implementation. | Audit required |
| IMP-007 | [ERH obstructions/reductions](papers/erh-non-cm-obstructions-reductions/), [coset collapse](papers/erh-non-cm-coset-collapse-zero-exclusion/), [critical-line zeros](papers/erh-non-cm-critical-line-distinct-zeros/), [clipped energy](papers/erh-non-cm-clipped-energy-gl-m-rigidity/) | Root README lists no Lean artifacts for these four manuscripts. | Independently audit analytic hypotheses and constants; inventory formalizable lemmas and start with self-contained exact inequalities; no full ERH claim. | Open |
| IMP-008 | [Independent formalizations](formalizations/README.md) | Index contains replay-pending or reported-only entries. | Reconcile each entry against its latest relevant Actions run and source commit; log actual failures individually, repair and record successful build plus axiom audit. Do not infer failure from stale labels. | Audit required |
| IMP-009 | [Zhang–Li uniform prime trees](formalizations/zhang-li-uniform-prime-trees/) | Formalization index says minimality and unconditional infinite family are not certified. | Compare the exact original Question 2 with Lean statements; prove any missing claims or explicitly preserve the scoped theorem. | Open |
| IMP-010 | [U4](formalizations/u4-capacity-computability/) | Formalization index says no channel, Choi or coherent-information model. | Extend the generic arithmetic package to concrete quantum-channel definitions, with an explicit map to the claimed prior theorem. | Open |
| IMP-011 | [A19](formalizations/a19-mahadev-hadamard-decoding/) | Formalization index says unnormalized algebraic weights and no protocol soundness. | Normalize the model and formalize the decoding bridge; treat protocol soundness as a separate target. | Open |
| IMP-012 | [MO 464808](formalizations/mo464808-tao-lie-algebra/) | Formalization index marks priority provisional/contested. | Audit statement equivalence, original proof provenance and earlier submissions; update attribution and priority status with dated evidence. | Audit required |

| IMP-035 | [MO 320418](papers/mo320418-kernel-relation-module/) | The supplied Lean bundle's intake README overstates coverage: the actual RAAG chain complexes, Crowell–Lyndon identification and class-four group witness are not formalized. | Formalize the concrete group-ring resolution and relation-module bridge; add universal-property proofs for the nilpotent models and a group-level class-four witness; update the source package's internal scope documentation. | Open |

## P2 — mathematical research opportunities

These are documented scope boundaries or research targets, not confirmed errors in the existing results.

| ID | Project | Remaining target | Status |
| --- | --- | --- | --- |
| IMP-013 | [F19](papers/f19/), [ongoing research](research/f19/) | General non-diagonal pure-state Wigner–Husimi inequality; extend the proven phase-invariant and local non-diagonal families. | Open |
| IMP-014 | [Erdős 1110](papers/erdos-1110/) | Complete the remaining parameter classification and resolve the original problem. | Open |
| IMP-015 | [Non-CM ERH series](papers/erh-non-cm-obstructions-reductions/) | Seek a rigorous fixed-field zero-free breakthrough or full ERH for an eligible non-CM, non-totally-real field; keep intermediate advances separate. | Open |
| IMP-016 | [E17](papers/e17-antisymmetric-convergence/) | Exact finite-dimensional distillable entanglement and the limiting constant. | Open |
| IMP-017 | [E29](papers/e29-magic-purity-threshold/) | Exact magic-purity threshold beyond current improved bounds. | Open |
| IMP-018 | [E27](papers/e27-nonlocal-magic-constant/) | Audit remaining general E27 claims and extend the improved universal bound toward the official target. | Open |
| IMP-019 | [O11](papers/o11-glauber-pi-toom-time-crystal/) | Full Floquet–Langevin problem beyond the provisional no-inertia intermediate result. | Open |
| IMP-020 | [A41](papers/a41-pi-quadratic-lower-bound/) | Exact PI length beyond the claimed quadratic lower bound. | Open |
| IMP-021 | [E28](papers/e28-liu-low-yin-sre-disproof/) | Official exact maximum for n ≥ 4 and qudit variant beyond the disproof. | Open |
| IMP-022 | [E24](papers/e24-lc3-graph-states/) | Exact c(3) beyond claimed improved upper bound 158. | Open |
| IMP-023 | [N21](papers/n21-povm-subspace-bounds/) | Exact POVM subspace threshold beyond current lower bounds. | Open |
| IMP-024 | [M17](papers/m17-amoeba-upper-bound/) | General convergence beyond restricted results. | Open |
| IMP-025 | [Diko–Mazák](papers/diko-mazak-circulant-ecd/) | Discharge generator-pairing assumptions or delimit the higher-degree extension. | Open |
| IMP-026 | [Mackeigan](papers/mackeigan-orthogonal-crown/) | Exact orthogonal chromatic number for arbitrary G × K₂ beyond crown graphs and universal upper bound. | Open |
| IMP-027 | [MO 377654](papers/mo377654-frobenius-algebra-lattice-basis/) | Full classification beyond counterexamples, diamond and kite realizations. | Open |
| IMP-028 | [MO 466063](papers/mo466063-epi-sourced-ar-sequences/) | General classification beyond Type A and elementary obstructions. | Open |
| IMP-029 | [A10](formalizations/a10-qma-search-to-decision/), [A12](formalizations/a12-bosonsampling-permanent/), [A13](formalizations/a13-random-circuit-sampling/), [A14](formalizations/a14-graph-isomorphism-hsp/), [A27](formalizations/a27-pseudorandom-unitaries/), [B22](formalizations/b22-mbl-time-crystal/), [G4](formalizations/g4-kerr-kruskal-hadamard/), [U4](formalizations/u4-capacity-computability/) | Each artifact is scoped and the official problem remains open. Develop separate project-level research plans only where a concrete promising next theorem exists; preserve prior-work attribution. | Open |

## P3 — repository-wide maintenance and audit queue

| ID | Action | Acceptance criteria | Status |
| --- | --- | --- | --- |
| IMP-030 | Independent proof audit, prioritizing released, externally submitted and high-impact results. | Inspect actual theorem statements and proofs; record per-project evidence and any specific counterexamples; promote verified defects to P0. | Open |
| IMP-031 | Audit Lean scope across all projects, independent of CI badge color. | Per project: compare original statement to formal theorem, check vacuous assumptions, custom axioms, sorry/admit, missing imports/targets and pinned CI; create individual entries for real gaps. | Open |
| IMP-032 | Reconcile CI and releases. | Inspect current workflow runs and tags, verify artifacts, fix confirmed failures and publish versioned corrections; distinguish pending from failed. | Open |
| IMP-033 | Review priority and publication metadata. | Check original theorem and prior art, match release/DOI/registry records, correct conflicting claims and distinguish mathematical from formalization priority. | Open |
| IMP-034 | Keep this backlog current during project maintenance. | Add newly documented gaps, update evidence/status, deduplicate IDs, preserve resolved records and link actual fixes; keep ratings and README consistent. | Open |

## Resolved history

| ID | Resolution | Verified commit / CI / release | Date |
| --- | --- | --- | --- |
| — | No entries closed during initial triage. | — | — |

## Audit coverage

Initial index-level review: root [README.md](README.md), [formalizations/README.md](formalizations/README.md), and rating-data sample. The root index reported 124 paper directories and 29 independent formalizations (153 indexed projects). This is a seed backlog, not a complete project-by-project proof audit. The listed gaps derive from documented scope statements; no new mathematical error or CI failure was inferred solely from a provisional label or a badge. Future passes should replace index-level evidence with theorem/file/commit/run references and split grouped tasks as necessary.
