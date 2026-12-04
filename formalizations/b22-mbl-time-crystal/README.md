# B22 — MBL time-crystal fixed-point Floquet algebra

**Mathematical priority: ❌ not first. Lean priority: 🟡 provisional first formalization of this exact all-\(N\) N-qubit fixed-point Floquet package. Official B22 remains open.**

## Official problem status

[Open Quantum Problems B22](https://openquantumproblems.com/p/B22) asks whether a disordered interacting Floquet spin chain admits discrete-time-crystal order stable for time \(e^{\Omega(N)}\) under small extensive period-1 perturbations. Huang's [Conjecture 2](https://arxiv.org/abs/2309.05641) is the cited source.

This project formalizes the exactly solvable fixed-point map \(U_F=P_XD_\phi\) and related algebraic identities. It does **not** prove exponential lifetime, stability under generic extensive perturbations, existence of a stable parameter point, or an exponentially small quasienergy splitting. It is an **Improved / partial formalization**, not a solution of B22.

## Formalized scope

The Lean 4.36.0 source covers:

1. Exact two-period diagonalization \(U_F^2\), closed-form even/odd stroboscopic evolution, sitewise anticommutation \(U_F Z_\ell=-Z_\ell U_F\), inner-product preservation under unit-modulus phases, and period-2 magnetization.
2. Universal \(\pi\)-paired cat-state eigenvectors with eigenvalues \(+\lambda\) and \(-\lambda\), orthogonality, unit norm under explicit hypotheses, vanishing one-site magnetization, and long-range two-point \(Z_jZ_k\) order.
3. A scalar perturbed-doublet beating identity under the assumption \(\beta=-\alpha\eta\), a star-ring Chebyshev recurrence, and a geometric phase-drift factorization.
4. Three concrete kernel-checkable certificates: an \(N=4\) period-doubling example, an \(N=3\) cat doublet, and the \(\eta=i\) beating certificate.

## Mathematical priority and prior work

**Mathematics: ❌ not first.** The fixed-point spin-flip/Ising Floquet construction, cat-state eigenvectors, \(\pi\)-spectral pairing, long-range spin-glass order and period doubling are established time-crystal results. See Else–Bauer–Nayak, [*Floquet Time Crystals*](https://arxiv.org/abs/1603.08001) (2016), the [2021 Nature experiment/theory paper](https://www.nature.com/articles/s41586-021-04257-w), and the [2024 Nature Communications treatment](https://www.nature.com/articles/s41467-024-54086-4). The perturbation identities in this source are standard scalar algebra and do not establish the missing many-body stability estimate.

## Lean priority

**Lean: 🟡 provisional.** Targeted global GitHub searches, repository searches and a Mathlib-oriented search found no equivalent Lean implementation of this exact all-\(N\) N-qubit \(P_XD_\phi\) operator algebra together with the cat-doublet and long-range-\(ZZ\) package.

Related prior Lean work: [Eigenverse — TimeCrystal.lean](https://github.com/beanapologist/Eigenverse/blob/32c2b3dbbc84fd9b9708f50be4bd6296590a9f8e/formal-lean/TimeCrystal.lean) formalizes scalar Floquet phases and period doubling, but not this N-qubit MBL spin-chain model or its cat-state doublets. The priority claim is restricted to the model-specific formalization package and remains provisional.

## Verification and scope limits

- The supplied source reports Lean 4.36.0 verification, zero sorry, zero warnings, zero custom axioms and 18 **#print axioms** audits. The [GitHub Actions run 47430512038](https://github.com/vexpaer/justsomepaper/actions/runs/47430512038) passed the Lean 4.36.0 build, all 18 theorem axiom audits, and the Python verifier.
- The Python 3 verifier was executed during this review; all four verification groups passed. These finite regression checks do not replace the universal Lean proofs.
- The file defines its own **CRing** and **StarCRing** interfaces. It supplies **Int** and generic **Gauss R** instances when **R** has a **CRing** instance; this source does not itself supply a concrete **Real**/**Complex** instance.
- The Lean Chebyshev theorem is stated in the abstract star-ring form. The real-part recurrence is tested numerically by Python, not separately formalized over \(\mathbb C\).
- The scalar beating theorem assumes \(\beta=-\alpha\eta\) and unit-modulus \(\alpha\); the source does not derive this relation from a microscopic perturbed spin-chain Hamiltonian. The phase-drift factorization is formalized, but no norm estimate for \(|\eta^t-1|\) or exponential-in-\(N\) bound on \(|\eta-1|\) is proved.

## Reproduction

    cd lean
    lake build
    lake env lean B22_MBL_Time_Crystal.lean
    cd ..
    python3 verify_B22_mbl_time_crystal.py

CI and automatic release: [B22 Lean build, axiom audit and release](https://github.com/vexpaer/justsomepaper/actions/workflows/b22-mbl-time-crystal-lean.yml).

## Original source artifacts

- [Original Drive folder](https://drive.google.com/drive/folders/1B_ixjJ9DLWcRw6x23n1nRwbpklPKQMBu)
- [Original manuscript Google Doc](https://docs.google.com/document/d/19BErYL1DVr4deE9h44yoBU2HOqht9MDBX7BJpzcsNvU/edit)
- [Original Lean Google Doc](https://docs.google.com/document/d/1flI8-ROfYAICzJsvB5Zz2ifBEasKWYoK2LjKehrYPXQ/edit)
- [Original Python verifier in Drive](https://drive.google.com/file/d/1KVArqXERgyMXSLSutDKuuYCN3tVRoDPk/view)

The original manuscript text is preserved unchanged at source/B22_MBL_Time_Crystal_Manuscript.md. It is retained as source history, not as a claim of mathematical priority.
