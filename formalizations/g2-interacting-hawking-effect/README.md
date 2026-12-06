# G2 — Hawking effect for an interacting field (scoped Lean-only formalization)

**Mathematical priority: ❌ not first. Lean priority: 🟡 provisional first Lean formalization of this exact integrated G2-specific package.**

## Official problem and scope

The [official Open Quantum Problems G2 entry](https://openquantumproblems.com/p/G2) remains **Open**. It asks for order-by-order late-time convergence, on a four-dimensional spherical-collapse spacetime settling to Schwarzschild, of a locally covariant perturbative interacting \(\lambda\phi^4\) theory to an interacting Unruh-type stationary state near future null infinity.

This repository entry is a **scoped structural formalization**, not a proof or disproof of G2. It does not formalize the interacting field algebra, the collapse evolution, renormalization, the asymptotic observable algebra, late-time convergence, or the actual first interacting correction.

The source header originally mentioned an inverse-mass Hawking-temperature ordering, but no such definition or theorem is present in the supplied Lean source. That unsupported header claim is omitted from the repository copy and is not counted in the formalized scope.

## Mathematical priority: not first

The 11 Lean theorem declarations package standard identities and direct algebraic consequences:

1. The Schwarzschild lapse numerator \(r-2M\), the scalar Regge–Wheeler potential numerator
   \[
   (r-2M)(\ell(\ell+1)r+2M),
   \]
   its exterior positivity, and its monotonicity in \(\ell\). The underlying scalar potential is standard; see Graham, [*Schwarzschild Quantum Fluctuations from Regge–Wheeler Scattering*](https://arxiv.org/abs/1810.07671), Eq. (8).
2. The strict inequality following from the assumed Bogoliubov normalization, the Bose–Einstein ratio obtained from two assumed algebraic relations, and a grey-body flux bound following from nonnegative transmission/reflection and \(T+R=D\). These are standard consequences of Bogoliubov relations and scattering unitarity.
3. The first-order product coefficient identity \(\Phi_1=\Gamma_1 n_0+\Gamma_0 n_1\) and positivity of a chosen polynomial tadpole-shift term. These are coefficient algebra and sign propagation, not a calculation of the interacting QFT correction.

The broader Hawking-effect literature predates this artifact:

- Fredenhagen and Haag, [*On the Derivation of Hawking Radiation Associated with the Formation of a Black Hole*](https://doi.org/10.1007/BF02096757), *Commun. Math. Phys.* 127 (1990), 273–284, establish the free-field collapse result and explicitly discuss the difficulty of evaluating realistic interacting theories from general principles.
- Bouvier and Gérard, [*Hawking Effect for a Toy Model of Interacting Fermions*](https://arxiv.org/abs/1310.1279), prove an interacting result for a **1+1-dimensional fermionic toy model**, not the four-dimensional \(\lambda\phi^4\) problem.
- Dappiaggi, Moretti and Pinamonti, [*Rigorous Construction and Hadamard Property of the Unruh State in Schwarzschild Spacetime*](https://arxiv.org/abs/0907.1034), construct the free-field Unruh state.

The official G2 page itself lists the 1+1-dimensional Bouvier–Gérard model as the only interacting result and keeps the four-dimensional target open. No new mathematical proof of the stated G2 problem is established here.

## Formalized scope

The standalone Lean 4.36.0 file contains 11 theorem declarations:

- Schwarzschild lapse sign trichotomy, scalar Regge–Wheeler barrier positivity, and angular-momentum monotonicity.
- Bogoliubov strict amplification, a conditional Bose–Einstein ratio identity, and a conditional grey-body unitarity bound.
- First-order perturbative product decomposition and positivity of the stated tadpole polynomial.
- Three concrete finite certificates using `decide`.

The thermal-ratio theorem assumes both the ratio relation and the Bogoliubov difference identity; it does not derive either from the interacting field dynamics. The flux theorem assumes the transmission/reflection decomposition. The first-order identity formalizes a product coefficient, not the actual interacting correction.

## Lean priority: provisional first for this exact package

Targeted public GitHub searches on 2026-12-07 for the exact file name and the identifiers `schwarzschild_lapse_signs`, `regge_wheeler_potential_strict_pos`, `hawking_thermal_ratio_identity`, and `greybody_unitarity_flux_bound` returned no matches. The current `vexpaer/justsomepaper` tree also contained no Hawking-G2 formalization before this addition. This supports a **provisional** first Lean formalization claim for this exact integrated package; it does not claim first formalization of the underlying elementary mathematics.

## Verification

The supplied manuscript reports a successful standalone Lean 4.36.0 compilation, with 11 theorems, 0 `sorry`, 0 warnings, 0 `native_decide`, and only the constructive core axioms `propext` and `Quot.sound`; it reports the three finite certificates as zero-axiom. The accompanying Python script performs finite exact-integer checks and is supplementary, not a proof of the universal Lean theorems.

The repository CI independently runs `lake build`, checks the source for placeholders/custom axioms and forbidden `native_decide`, audits the theorem axioms, and runs the Python verifier. The official G2 problem remains open regardless of this scoped formalization.

## Reproduction

```bash
cd lean
lake build
lake env lean G2_Interacting_Hawking_Effect.lean
cd ..
python3 verify_G2_interacting_hawking.py
```

## Original source artifacts

- [Original Drive folder](https://drive.google.com/drive/folders/13_NmoQnSmcGlAF0QjY8ZLtzxx5xm28tX)
- [Manuscript Google Doc](https://docs.google.com/document/d/1d-FNo9Qg7TCC0CvozT7ofMr82If9McL3DnOLMwY0aAU/edit)
- [Lean source Google Doc](https://docs.google.com/document/d/1bkpvnOOGvBYsVwdnnrgMhQtFP6cyRZ0997DTcLK5AZ8/edit)
- [Independent Python verifier](https://drive.google.com/file/d/1U8F8lwLNGkGYB4ZkzDJKfYvFAZ9Dr8A0/view)
