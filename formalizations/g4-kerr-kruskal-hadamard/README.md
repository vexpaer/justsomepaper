# G4 — Kerr/Kruskal Hadamard structural formalization

A scoped Lean 4 formalization of selected algebraic and coordinate facts related to Open Quantum Problem G4, “Distinguished Hadamard states on Kerr and on Kruskal in a box”.

## Priority and status

- **Mathematical proof priority: ❌ not first.** The manuscript contains standard Kerr identities, Kruskal boost/reflection geometry, and abstract Dirichlet image-kernel identities. It proves neither the existence of a distinguished Hadamard state nor the Kay–Lupo non-existence conjecture.
- **Lean priority: 🟡 provisional and narrowly scoped.** Kerr horizon and ergoregion formalization already exists in [KerrFormalization](https://github.com/abdulrahimiqbal/KerrFormalization). General 1+1 Lorentz boosts are also formalized in [Lumenary's spacetime-geometry Lean material](https://scientia.lumenary.academy/en/math/lessons/relativity/). Targeted public GitHub searches on 2026-12-05 found no equivalent Lean artifact for the specific Kruskal right-wedge box/reflection statements or this abstract Dirichlet image-kernel package. This is a provisional first-formalization claim for that narrow package, not a global novelty certification.
- **Official G4 status: Sharp · Improved.** The catalogue says the massless Dirac part of (a) is settled, the massless scalar result is claimed in a February 2026 preprint but has not been independently assessed, and the massive Dirac case plus part (b), the Kay–Lupo conjecture, remain open. See the [official G4 entry](https://open-quantum-problems.vercel.app/p/G4).

## What is formalized

1. **Kerr algebra:** integer-valued Kerr `Delta` and ergoregion expressions, horizon/Vieta identities, a surface-gravity positivity lemma, an equatorial ergoregion sign test, and the algebraic superradiance window.
2. **Kruskal box geometry:** an integer-coordinate `KruskalPt` model, the right-wedge constant-radius box `UV = -C`, preservation under the null-coordinate scaling `(U,V) ↦ (U/λ, λV)`, and the fact that wedge reflection sends the right-wedge box into the left wedge.
3. **Abstract Dirichlet kernel:** the four-term alternating image-charge expression for a generic mirror involution, boundary vanishing, anti-invariance, an isometry-forced vanishing lemma, and an integer-valued positive-semidefinite quadratic-form Cauchy–Schwarz inequality.
4. **Finite certificates:** explicit algebraic instances checked by the accompanying Python verifier.

## Formalization boundary

The Kerr and Kruskal coordinate models use `Int`; `KruskalPt` is not a real smooth spacetime manifold. The Dirichlet kernel is an abstract algebraic alternating sum, not a constructed Green function or distributional two-point function. The positivity lemma is over integer-valued quadratic forms, not a construction of a quantum state.

The project does **not** formalize:
- the Kerr metric as a Lorentzian tensor field or its field equation;
- the Klein–Gordon/Dirac solution spaces, scattering theory, or Unruh-state construction;
- the Hadamard microlocal spectrum condition;
- the analytic Dirichlet boundary-value problem or an actual two-point distribution;
- the Kay–Lupo no-go theorem or a proof/refutation of its Kruskal-box conjecture.

## Prior work and overlap

- [KerrFormalization](https://github.com/abdulrahimiqbal/KerrFormalization) predates this artifact. Its checked [horizon module](https://github.com/abdulrahimiqbal/KerrFormalization/blob/main/KerrFormalization/Kerr/Horizons.lean) proves the outer/inner horizon roots, sum and product identities; its [ergoregion module](https://github.com/abdulrahimiqbal/KerrFormalization/blob/main/KerrFormalization/Kerr/Ergoregion.lean) formalizes the Boyer–Lindquist ergoregion criterion. The Kerr overlap in this project is therefore not a Lean-first claim.
- Kay and Lupo, [arXiv:1502.06582](https://arxiv.org/abs/1502.06582), formulate the Kruskal black-hole-in-a-box conjecture and prove a related no-go result for an accelerating mirror in 1+1 Minkowski spacetime. The current Lean file formalizes only elementary coordinate and kernel identities around that setup.
- The generic image-method and positivity identities are established mathematics. The provisional Lean claim is restricted to the specific combined G4 box/reflection and abstract kernel package.

Targeted code-search evidence:
- [Exact Kruskal box theorem search](https://github.com/search?q=kruskal_boost_preserves_box&type=code)
- [Exact wedge-reflection theorem search](https://github.com/search?q=wedge_reflection_breaks_right_box&type=code)
- [Exact Dirichlet-kernel theorem search](https://github.com/search?q=dirichletKernel_vanishes_left&type=code)
- [KerrFormalization source repository](https://github.com/abdulrahimiqbal/KerrFormalization)

## Verification

- Toolchain: Lean 4.36.0, pinned in `lean-toolchain`.
- The supplied manuscript reports a successful Lean build, 0 `sorry`, and an axiom audit using the 18 `#print axioms` commands at the end of the Lean source. The source uses a custom `CRing` structure with law fields; it does not introduce global `axiom` declarations.
- The independent Python verifier was run during intake and all four theorem/certificate groups passed.
- The GitHub Actions workflow replays Lean, checks all 18 axiom audits, runs the Python verifier, and uploads a source ZIP artifact. GitHub Release creation requires repository secret `RELEASE_TOKEN` with Contents: write; the connected GitHub integration returned HTTP 403 when attempting release creation.

## Files

- [`G4_Kerr_Kruskal_Hadamard.lean`](G4_Kerr_Kruskal_Hadamard.lean) — supplied Lean source.
- [`verify_G4_kerr_kruskal.py`](verify_G4_kerr_kruskal.py) — supplied independent finite/randomized verifier.
- [`manuscript.md`](manuscript.md) — preserved manuscript source.
- Original [manuscript Google Doc](https://docs.google.com/document/d/1Ci6X4WLqHMSq3U2E54ljdN9wEKaXEKPQXx7EfexWX90/edit), [Lean Google Doc](https://docs.google.com/document/d/1sveU35EYd0KVNCNubIBNZOScFVrJAGjitkJnQERXtkw/edit), and [Python verifier in Drive](https://drive.google.com/file/d/17g77sYzI8IXMmQ3G-Htr3R0kWyzir_5B/view).
