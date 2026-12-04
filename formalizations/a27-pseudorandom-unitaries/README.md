# A27 — Random circuits as pseudorandom unitaries (scoped Lean-only formalization)

**Mathematical priority: ❌ not first. Lean priority: 🟡 provisional first formalization of the arbitrary-`StarCRing` finite-ensemble composition, frame-potential lower-bound and permutation–phase matrix package.**

## Official problem status

The [Open Quantum Problems A27 entry](https://openquantumproblems.com/p/A27) is listed **Sharp · Open**. This project is a scoped structural formalization, not a solution or disproof of A27. It does not construct a pseudorandom-unitary ensemble, prove indistinguishability from Haar measure, or analyze polynomial-time quantum distinguishers.

## Prior mathematics and attribution

- The single-qubit Pauli group is a standard unitary 1-design; its twirling identity and failure to be a 2-design are established results.
- The frame-potential diagonal argument gives the standard exact-design cardinality bound (M \ge d^{2k}/k!) when the normalized (k)-th frame potential is (k!). A direct derivation appears in [these unitary-design notes](https://harris-junseo-lee.github.io/assets/pdf/QLCT/QLCT_Lec2.pdf#page=33).
- The permutation/diagonal commutation relation and monomial-matrix semidirect-product structure are standard; see the [2024 NeurIPS paper](https://papers.nips.cc/paper_files/paper/2024/file/577cd5863ec73be4e6871340be0936ae-Paper-Conference.pdf#page=4).
- The Pauli twirl is also already formalized in Lean: [QudeLeap/Lean-QuantumAlg, `Haar.lean`](https://github.com/QudeLeap/Lean-QuantumAlg/blob/61a6ce5b3818d4c23c1e928d4869f0c6692f0a8b/QuantumAlg/Analysis/Haar.lean), commit dated 2026-10-19, proves `pauliTwirl_eq` and finite-group twirl properties. That part is not claimed as a first Lean formalization.

## Formalized scope

The supplied Lean 4.36.0 source contains a self-contained `CRing` / `StarCRing` interface and formalizes:

1. Matrix multiplication, conjugate transpose, trace cyclicity and unitary closure over commutative rings with involution.
2. Unitary conjugation invariance of trace and the Hilbert–Schmidt inner product.
3. The unnormalized finite-list twirling channel and the exact composition law for product ensembles.
4. The Pauli 1-design identity over the Gaussian extension of an arbitrary commutative ring, plus exact (k=1) and (k=2) frame-potential certificates.
5. The diagonal lower bound for finite-ensemble frame potentials and the resulting exact-design cardinality obstruction.
6. Unitarity of permutation and unit-modulus diagonal matrices, and the permutation–phase commutation law over any `StarCRing`.
7. Four concrete machine-checkable certificates.

The source uses Lean's core library and has no imports. It declares no `axiom`, `sorry` or `admit` theorem placeholders; ring and involution laws are explicit fields of the custom `CRing` and `StarCRing` typeclasses. The file includes `#print axioms` audits for 18 principal results. The supplied Gemini report states that Lean 4.36.0 passed; the repository CI rebuilds and audits the source.

## Priority assessment

- **Mathematical first: ❌.** The Pauli twirl, exact-design frame-potential cardinality bound and monomial-matrix semidirect-product identity are prior mathematics. The arbitrary-ring formulations are routine algebraic generalizations, not a new A27 result.
- **Lean first: 🟡 provisional.** Targeted public code searches did not locate the same arbitrary-`StarCRing`, arbitrary finite-list ensemble-composition and combined frame-potential / permutation–phase package. The prior QudeLeap Lean module is credited for the Pauli twirl and finite-group twirl. The claim is restricted to the additional arbitrary-ring formalization package; it is not a global novelty certification.

## Scope corrections and verification limits

- The manuscript's circuit-count corollary (M \le G^m) omits the choice of qubit pair at each two-qubit gate. If there are (G) gate choices and (inom n2) possible pairs, the elementary description-count bound is ((G\binom n2)^m), not (G^m). The manuscript's stated A27 application therefore needs correction.
- The frame-potential cardinality theorem applies to exact unitary designs under a frame-potential bound. It does not by itself prove or refute computational pseudorandomness.
- The Python verifier was executed and all four test groups passed. It is a finite regression test, not a proof of the universal theorems; in particular, it does not independently test the Hilbert–Schmidt conjugation-invariance theorem.

## Reproduction

```bash
cd lean
lake build
lake env lean A27_Pseudorandom_Unitaries.lean
cd ..
python3 verify_A27_pseudorandom_unitaries.py
```

CI and automatic release: [A27 Lean build, axiom audit and release](https://github.com/vexpaer/justsomepaper/actions/workflows/a27-pseudorandom-unitaries-lean.yml).

## Original source artifacts

- [Original Drive folder](https://drive.google.com/drive/folders/1SzBb-gWp1MPRymDNpEG-8aZzIpLxgDSI)
- [Original manuscript Google Doc](https://docs.google.com/document/d/1dkCCFzRsh2YgJqKXqRzi6tbNdyz4kBp1AAG-pEAS5j4/edit)
- [Original Lean Google Doc](https://docs.google.com/document/d/1bwBpTyReVfiQTYFcTA7D8Lz-9pCP25t-iq0P7j0Zwyc/edit)
- [Original Python verifier in Drive](https://drive.google.com/file/d/10HwAgaPM0DIc2LEDRzAVgqXMYy2jrl9i/view)

The original manuscript is preserved unchanged in `paper/A27_Pseudorandom_Unitaries_Manuscript.md`.
