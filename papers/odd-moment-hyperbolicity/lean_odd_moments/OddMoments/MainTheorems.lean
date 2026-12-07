/-
  OddMoments/MainTheorems.lean
  Master Integration Module for Round 29:
  Complete Resolution of the Odd-Order Kinetic Moment Closure Hyperbolicity
  and Structural Open Problems (Bandopadhyay, arXiv:2606.26032v2, June 2026;
  Morin & McDonald, J. Comput. Phys. 523, 113659, 2025).

  Bundles all 5 end-to-end formally verified theorems with zero sorry and
  core Lean axioms only ([propext, Classical.choice, Quot.sound]):
  - Theorem 1a: Global strict hyperbolicity of Morin–McDonald (η = 1) at M = 5
    on the entire realizability interior H₂ ≻ 0.
  - Theorem 1b: Sharp η = 1 rigidity at M = 5 — every η < 1 loses hyperbolicity
    on the explicit strictly realizable ray U(r) = (1, 0, 1, 0, 2 r³ + 1, 0).
  - Theorem 2: Universal equilibrium strict hyperbolicity of Morin–McDonald for
    ALL odd orders M = 2n - 1 ≥ 3 (exact Christoffel–Darboux identity).
  - Theorem 3: Universal non-hyperbolicity of ALL (ρ, v, θ)-only margins for
    ALL odd orders M = 2n - 1 ≥ 5 (odd n via Vieta; even n = 2m via 3 e₁ e₃ ≤ 2 e₂²).
  - Theorem 4: Exact full affine covariance & density homogeneity of C_{η,n} for
    ALL n ≥ 2 and ALL η ∈ F (general-k Hankel congruence + Schur/Jacobi invariance).
  - Theorem 5a & 5b: Euler-scaling sign obstruction for pure Schur margins and
    unconditional global strict hyperbolicity of the reference-temperature closure
    D(U) = n θ₀ σ_{n-1,n-1}(U) for ALL odd orders M = 2n - 1 ≥ 3.

  100% pure Lean 4.36.0 (zero Mathlib, zero sorry, core axioms only).
-/
import OddMoments.OrderedField
import OddMoments.HermiteCD
import OddMoments.MorinMcDonaldM5
import OddMoments.RVTNonHyperbolicity
import OddMoments.AffineCovariance
import OddMoments.EulerAndRefTemp

namespace OddMoments

/-- **Master Theorem 1 (Exact `M = 5` Dichotomy & `η = 1` Rigidity)**:
    - **(1a)** At `η = 1` (Morin–McDonald), `P_MM_M5 a1 a2 b2` has 6 strictly ordered,
      pairwise distinct real eigenvalues for ALL `a1, a2 : F` and ALL `b2 > 0`
      (the entire standardized realizability interior `H₂ ≻ 0`).
    - **(1b)** For EVERY `η < 1`, there exists `r > 0` such that on the strictly realizable
      symmetric state `U(r) = (1, 0, 1, 0, 2 r³ + 1, 0)` (`H₂(U(r)) ≻ 0`), the reduced
      cubic `Q_eta_ray η r` cannot factor into 3 nonnegative `μ = λ²` roots (loss of hyperbolicity). -/
theorem master_theorem1_M5_dichotomy_and_rigidity {F : Type} [IVTOrdField F] :
    (∀ (a1 a2 b2 : F), 0 < b2 → HasStrictRealRoots (P_MM_M5 a1 a2 b2) 6) ∧
    (∀ (eta : F), eta < 1 →
      ∃ r : F, 0 < r ∧
        (∀ v0 v1 v2 : F, (v0 ≠ 0 ∨ v1 ≠ 0 ∨ v2 ≠ 0) →
          0 < (v0 + v2) * (v0 + v2) + v1 * v1 + (2 * powF r 3) * (v2 * v2)) ∧
        (∀ (mu : Fin 3 → F), (∀ i, 0 ≤ mu i) →
          ¬ (∀ x : F, Q_eta_ray eta r x = prodFin 3 (fun i => x - mu i)))) :=
  ⟨fun a1 a2 b2 hb2 => theorem1a_morin_mcdonald_M5_globally_strictly_hyperbolic a1 a2 b2 hb2,
   fun _ heta => theorem1b_eta_lt_one_not_hyperbolic heta⟩

/-- **Master Theorem 2 (Universal Equilibrium Strict Hyperbolicity for ALL Odd `M = 2n - 1 ≥ 3`)**:
    For EVERY `n ≥ 2`, the equilibrium Morin–McDonald characteristic polynomial
    `P_MM_eq n` has `2n` strictly ordered, pairwise distinct real eigenvalues. -/
theorem master_theorem2_equilibrium_all_odd_orders {F : Type} [IVTOrdField F] :
    ∀ n : Nat, 2 ≤ n → HasStrictRealRoots (P_MM_eq (F := F) n) (2 * n) :=
  fun n hn => theorem2_equilibrium_strict_hyperbolicity n hn

/-- **Master Theorem 3 (Universal Non-Hyperbolicity of ALL `(ρ, v, θ)`-Only Margins for ALL `M = 2n - 1 ≥ 5`)**:
    For EVERY `n ≥ 3`, the standardized equilibrium characteristic polynomial `Q_rvt n` of any
    `(ρ, v, θ)`-only closure cannot factor into `n` nonnegative `μ = λ²` roots. -/
theorem master_theorem3_rvt_nonhyperbolicity_all_odd_orders {F : Type} [OrdField F] :
    ∀ n : Nat, 3 ≤ n →
      ∀ (mu : Fin n → F), (∀ i, 0 ≤ mu i) →
        ¬ (∀ x : F, evalPoly (Q_rvt n) x = prodFin n (fun i => x - mu i)) :=
  fun _ hn => theorem3_universal_rvt_nonhyperbolicity hn

/-- **Master Theorem 4 (Exact General-`k` Hankel Congruence & Full `C_{η,n}` Affine Covariance)**:
    For EVERY ordered field `F`:
    - Exact Hankel quadratic form congruence `vᵀ H_k(u') v = α (L_k(γ, β)ᵀ v)ᵀ H_k(u) (L_k(γ, β)ᵀ v)`.
    - Exact affine invariance of `R_j`, `S_n`, and `D'_{η,n} = α γ^{2n} D_{η,n}` for all `n ≥ 2`. -/
theorem master_theorem4_affine_covariance {F : Type} [OrdField F] :
    (∀ (alpha gamma beta : F) (u : Nat → F) (k : Nat) (v : Fin (k + 1) → F),
      hankelQuad (affineMoment alpha gamma beta u) k v =
        alpha * hankelQuad u k (applyLT gamma beta k v)) ∧
    (∀ (n : Nat) (hn : 2 ≤ n) (alpha gamma beta : F), 0 < alpha → gamma ≠ 0 →
      ∀ (sigma : Fin n → F), (∀ j, 0 < sigma j) → ∀ (a : Fin n → F) (G_A : (Fin n → F) → F),
        let sigma' : Fin n → F := fun j => alpha * powF gamma (2 * j.val) * sigma j
        let a' : Fin n → F := fun j => gamma * a j + beta
        let theta : F := sigma ⟨1, by omega⟩ / sigma ⟨0, by omega⟩
        let theta' : F := sigma' ⟨1, by omega⟩ / sigma' ⟨0, by omega⟩
        let R : Fin n → F := fun j => sigma j / (factF j.val * sigma ⟨0, by omega⟩ * powF theta j.val)
        let R' : Fin n → F := fun j => sigma' j / (factF j.val * sigma' ⟨0, by omega⟩ * powF theta' j.val)
        let S : F := sumFin (n - 1) (fun l =>
            (a ⟨n - 1, by omega⟩ - a ⟨l.val, by omega⟩) * (a ⟨n - 1, by omega⟩ - a ⟨l.val, by omega⟩)) /
            (natCast (n * (n - 1)) * theta)
        let S' : F := sumFin (n - 1) (fun l =>
            (a' ⟨n - 1, by omega⟩ - a' ⟨l.val, by omega⟩) * (a' ⟨n - 1, by omega⟩ - a' ⟨l.val, by omega⟩)) /
            (natCast (n * (n - 1)) * theta')
        let D : F := factF n * sigma ⟨0, by omega⟩ * powF theta n * R ⟨n - 1, by omega⟩ * (G_A R + S)
        let D' : F := factF n * sigma' ⟨0, by omega⟩ * powF theta' n * R' ⟨n - 1, by omega⟩ * (G_A R' + S')
        theta' = (gamma * gamma) * theta ∧ (∀ j : Fin n, R' j = R j) ∧ S' = S ∧ D' = alpha * powF gamma (2 * n) * D) :=
  ⟨fun alpha gamma beta u k v => hankelQuad_affine_congruence alpha gamma beta u k v,
   fun _ hn alpha gamma beta halpha hgamma sigma hsigma a G_A =>
     theorem4_full_affine_covariance hn alpha gamma beta halpha hgamma sigma hsigma a G_A⟩

/-- **Master Theorem 5 (Euler-Scaling Sign Obstruction & Reference-Temperature Global Strict Hyperbolicity)**:
    - **(5a)** Any positive affine-covariant pure Schur margin `Φ(σ₀, ..., σ_{n-1}) > 0`
      must have at least one strictly negative lower Schur sensitivity `g_j < 0` (`j ≤ n - 2`).
    - **(5b)** The reference-temperature closure `D(U) = n θ₀ σ_{n-1,n-1}(U)` (`θ₀ > 0`) is
      unconditionally globally strictly hyperbolic (`2n` distinct real eigenvalues) for EVERY
      odd order `M = 2n - 1 ≥ 3` and EVERY realizable state `(a, b > 0)`. -/
theorem master_theorem5_euler_and_reftemp {F : Type} [IVTOrdField F] :
    (∀ (n : Nat), 2 ≤ n → ∀ (sigma g : Fin n → F) (Phi : F),
      (∀ j, 0 < sigma j) → 0 < Phi →
      sumFin n (fun j => sigma j * g j) = Phi →
      sumFin n (fun j => natCast (2 * j.val) * (sigma j * g j)) = natCast (2 * n) * Phi →
      ∃ j : Fin n, j.val ≤ n - 2 ∧ g j < 0) ∧
    (∀ (a b : Nat → F), (∀ j, 1 ≤ j → 0 < b j) →
      ∀ (n : Nat), 2 ≤ n → ∀ (theta0 : F), 0 < theta0 →
        HasStrictRealRoots (P_ref a b n theta0) (2 * n)) :=
  ⟨fun _ hn sigma g Phi hsigma hPhi ha hg =>
      theorem5a_euler_scaling_sign_obstruction hn sigma g Phi hsigma hPhi ha hg,
   fun a b hb _ hn _ ht0 =>
      theorem5b_reftemp_globally_strictly_hyperbolic a b hb hn ht0⟩

end OddMoments
