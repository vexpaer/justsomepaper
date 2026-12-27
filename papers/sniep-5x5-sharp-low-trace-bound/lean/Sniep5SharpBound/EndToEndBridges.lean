import Sniep5SharpBound.RatBasic
import Sniep5SharpBound.ExtremalFamily
import Sniep5SharpBound.SupportReduction
import Sniep5SharpBound.PentagramConvexity

namespace Sniep5SharpBound

namespace EndToEndBridges

open OrderedField ExtremalFamily SupportReduction PentagramConvexity

variable {K : Type} [OrderedField K]

/-!
# End-to-End Matrix, Spectral, Graph-Subgraph, Pentagram & Rigidity Bridges

This module closes the remaining end-to-end proof bridges in `paper.tex`:
1. **Section 2 (`S = 0` Continuity Reduction)**:
   - `A_eps_trace_and_shift`: `A_ε = (1 / (1 + ε)) (A + ε I₅)` preserves symmetry and nonnegativity,
     has trace `5ε / (1 + ε)`, and shifts every eigenpair `(λ, v)` to `((λ + ε) / (1 + ε), v)`.
   - `lemma_S0_spector_limit_closure`: Ordered-field `ε ↓ 0` closure proving that
     `Q((λ₃ + ε)/(1 + ε), 5ε/(1 + ε)) ≤ 0` for all sufficiently small `ε > 0` implies
     `Q(λ₃, 0) = 4 λ₃² + 2 λ₃ - 1 ≤ 0` (Spector's golden-ratio bound).
2. **Section 3 (Lemma 3.2 — Full `5 × 5` KKT Structure & Irreducibility of `M`)**:
   - `lemma_kkt_licq_full_5x5`: Full `5 × 5` LICQ over all active constraints
     (`v₁ v₁ᵀ`, `I₅`, zero diagonal entries `Eᵢᵢ`, and zero off-diagonal entries `Eₚ_q + E_q_p`).
   - `lemma_kkt_M_eigenaction_and_commute`: Exact eigenaction of `M = α v₁ v₁ᵀ - μ₂ v₂ v₂ᵀ - μ₃ v₃ v₃ᵀ + β I₅`
     on the orthonormal eigenbasis `{v₀, v₁, v₂, v₃, v₄}`, nonvanishing `M ≠ 0` when `μ₂ + μ₃ = 1`,
     and exact commutativity `A M = M A`.
   - `lemma_kkt_alpha_zero_comp2_impossible`: Elimination of `|C| = 2` components when `α = 0`.
   - `lemma_kkt_alpha_zero_comp3_impossible`: Elimination of `|C| = 3` components when `α = 0`.
   - `lemma_kkt_M_irreducible_of_alpha_pos`: Direct algebraic proof that `α > 0`, `μ₂, μ₃ ≥ 0`,
     and `v₁ > 0` force `M` to be irreducible (any block decomposition produces two orthogonal
     eigenvectors for the simple eigenvalue `α + β`).
3. **Section 3 (Theorem 3.3 — Bipartite, Proper Subgraph of `C₅`, and Rank-Nullity Bridges)**:
   - `lemma_bipartite_weyl_bound`: Step 1 bipartite elimination via Weyl's inequality (`λ₃(A) ≤ S < t`).
   - `graph5_proper_connected_subgraph_of_C5_is_P5`: Kernel-verified (`by decide`) proof that every
     proper connected spanning subgraph of `C₅` is isomorphic to `P₅`.
   - `lemma_P5_kernel_dim_le_1` & `lemma_P5_contradicts_two_orth_nullvecs`: Exact back-substitution
     proving `dim ker(M - β I₅) ≤ 1` whenever `G(M) ≅ P₅`, contradicting `{v₄, v₅} ⊆ ker(M - β I₅)`.
   - `lemma_C5_kernel_dim_le_2` & `lemma_C5_forces_mu2_mu3_pos`: Exact back-substitution proving
     `dim ker(M - β I₅) ≤ 2` whenever `G(M) ≅ C₅`, forcing `μ₂ > 0` and `μ₃ > 0` (hence `λ₂ = λ₃ = t`).
4. **Section 4 (Pentagram Derivation, Winding Lock, `g_t` Monotonicity & Equality Rigidity)**:
   - `lemma_pentagram_from_kkt_eigenvectors`: Derives `⟨p_k, p_{k+1}⟩ = 1`, the positive 3-term
     recursion `c₋ p_{k-1} + c₊ p_{k+1} = (t - d_k) p_k`, `‖p_k‖² = 1 / g_t(d_k)`, and
     `cos² φ_k = g_t(d_k) g_t(d_{k+1})` directly from the `C₅` eigen-equations and `M_{k,k+1} = 0`.
   - `lemma_pentagram_winding_angle_sum_2pi`: Uniform-sign winding-number lock forcing `∑ φ_k = 2π`.
   - `gtFun_strictMono_t` & `gtFun_strictAnti_x`: Strict monotonicity of `g_t(x) = (t - x)/(1 - x)`.
   - `theorem_equality_rigidity_diagonal`: Exact diagonal uniqueness `d = S e_k` at equality `t = t*(S)`.
-/

/-! ## Local Helpers -/

private theorem two_eq_one_add_one : (ofNat K 2 : K) = 1 + 1 := by
  rw [← ofNat_one, ← ofNat_add]

private theorem two_mul_eq_add (x : K) : ofNat K 2 * x = x + x := by
  rw [two_eq_one_add_one, right_distrib, one_mul']

/-- `5`-dimensional dot product. -/
def dot5 (u v : Fin 5 → K) : K :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 + u 4 * v 4

/-- `5 × 5` matrix-vector product `(A v)_i = ∑_j A i j * v j`. -/
def matVec5 (A : Fin 5 → Fin 5 → K) (v : Fin 5 → K) : Fin 5 → K :=
  fun i => A i 0 * v 0 + A i 1 * v 1 + A i 2 * v 2 + A i 3 * v 3 + A i 4 * v 4

/-- `5 × 5` matrix-matrix product `(A B)_{ij} = ∑_k A i k * B k j`. -/
def matMul5 (A B : Fin 5 → Fin 5 → K) : Fin 5 → Fin 5 → K :=
  fun i j => A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j + A i 4 * B 4 j

/-- `5`-dimensional trace `tr(A) = ∑_i A i i`. -/
def trace5 (A : Fin 5 → Fin 5 → K) : K :=
  A 0 0 + A 1 1 + A 2 2 + A 3 3 + A 4 4

/-- Scalar multiplication on `Fin 5 → K`. -/
def smul5 (c : K) (v : Fin 5 → K) : Fin 5 → K := fun i => c * v i

/-- Vector addition on `Fin 5 → K`. -/
def add5 (u v : Fin 5 → K) : Fin 5 → K := fun i => u i + v i

/-- KKT complementary matrix `M = α v₁ v₁ᵀ - μ₂ v₂ v₂ᵀ - μ₃ v₃ v₃ᵀ + β I₅`. -/
def M_kkt (α β μ2 μ3 : K) (v1 v2 v3 : Fin 5 → K) : Fin 5 → Fin 5 → K :=
  fun i j =>
    α * (v1 i * v1 j) - μ2 * (v2 i * v2 j) - μ3 * (v3 i * v3 j) + (if i = j then β else 0)

private theorem dot5_comm (u v : Fin 5 → K) : dot5 u v = dot5 v u := by
  unfold dot5
  simp only [OrderedField.mul_comm]

private theorem matVec5_add (A : Fin 5 → Fin 5 → K) (u v : Fin 5 → K) :
    matVec5 A (add5 u v) = add5 (matVec5 A u) (matVec5 A v) := by
  funext i; unfold matVec5 add5
  simp only [OrderedField.left_distrib]; ac_rfl

private theorem matVec5_smul (A : Fin 5 → Fin 5 → K) (c : K) (v : Fin 5 → K) :
    matVec5 A (smul5 c v) = smul5 c (matVec5 A v) := by
  funext i; unfold matVec5 smul5
  simp only [OrderedField.left_distrib]; ac_rfl

private theorem dot5_matVec5_symm {A : Fin 5 → Fin 5 → K}
    (hsymm : ∀ i j, A i j = A j i) (u v : Fin 5 → K) :
    dot5 u (matVec5 A v) = dot5 (matVec5 A u) v := by
  unfold dot5 matVec5
  simp only [OrderedField.left_distrib, right_distrib]
  have h01 := hsymm 0 1; have h02 := hsymm 0 2; have h03 := hsymm 0 3; have h04 := hsymm 0 4
  have h12 := hsymm 1 2; have h13 := hsymm 1 3; have h14 := hsymm 1 4
  have h23 := hsymm 2 3; have h24 := hsymm 2 4; have h34 := hsymm 3 4
  rw [← h01, ← h02, ← h03, ← h04, ← h12, ← h13, ← h14, ← h23, ← h24, ← h34]
  ac_rfl

/-! ## Part 1: Section 2 — `S = 0` Continuity Reduction -/

/-- Perturbed matrix `A_ε = (1 / (1 + ε)) (A + ε I₅)` used in Section 2 to reduce `S = 0` to `S > 0`. -/
def A_eps (ε : K) (A : Fin 5 → Fin 5 → K) : Fin 5 → Fin 5 → K :=
  fun i j => (A i j + (if i = j then ε else 0)) / (1 + ε)

/-- **Section 2 — Properties of `A_ε`**:
    For any `5 × 5` symmetric entrywise nonnegative trace-zero matrix `A` and any `ε > 0`,
    `A_ε` is symmetric, entrywise nonnegative, has trace `5ε / (1 + ε)`, and shifts every
    eigenpair `(λ, v)` of `A` to `((λ + ε) / (1 + ε), v)`. -/
theorem A_eps_trace_and_shift {ε : K} {A : Fin 5 → Fin 5 → K}
    (hε : 0 < ε) (hsymm : ∀ i j, A i j = A j i) (hnn : ∀ i j, 0 ≤ A i j)
    (htr0 : trace5 A = 0) :
    (∀ i j, A_eps ε A i j = A_eps ε A j i) ∧
    (∀ i j, 0 ≤ A_eps ε A i j) ∧
    trace5 (A_eps ε A) = ofNat K 5 * ε / (1 + ε) ∧
    (∀ (lam : K) (v : Fin 5 → K),
      matVec5 A v = smul5 lam v →
      matVec5 (A_eps ε A) v = smul5 ((lam + ε) / (1 + ε)) v) := by
  have h1ε : 0 < 1 + ε := add_pos zero_lt_one hε
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j; unfold A_eps
    by_cases hij : i = j
    · subst hij; rfl
    · have hji : j ≠ i := fun h => hij h.symm
      rw [if_neg hij, if_neg hji, hsymm i j]
  · intro i j; unfold A_eps
    apply div_nonneg _ h1ε
    by_cases hij : i = j
    · rw [if_pos hij]; exact add_nonneg (hnn i j) (le_of_lt hε)
    · rw [if_neg hij, add_zero]; exact hnn i j
  · unfold trace5 A_eps
    simp only [ite_true]
    rw [← add_div, ← add_div, ← add_div, ← add_div]
    have hnum : (A 0 0 + ε) + (A 1 1 + ε) + (A 2 2 + ε) + (A 3 3 + ε) + (A 4 4 + ε) =
        trace5 A + ofNat K 5 * ε := by
      unfold trace5
      have h5 : ofNat K 5 * ε = ε + ε + ε + ε + ε := by
        have h5eq : (ofNat K 5 : K) = 1 + 1 + 1 + 1 + 1 := by
          rw [← ofNat_one, ← ofNat_add, ← ofNat_add, ← ofNat_add, ← ofNat_add]
        rw [h5eq]; simp only [right_distrib, one_mul']
      rw [h5]; ac_rfl
    rw [hnum, htr0, zero_add']
  · intro lam v heig
    funext i
    have hi : A i 0 * v 0 + A i 1 * v 1 + A i 2 * v 2 + A i 3 * v 3 + A i 4 * v 4 = lam * v i :=
      congrFun heig i
    unfold matVec5 A_eps smul5
    have hdiv : ∀ a b : K, a / (1 + ε) * b = (a * b) / (1 + ε) := fun a b =>
      div_mul_eq_mul_div a (1 + ε) b
    simp only [hdiv]
    rw [← add_div, ← add_div, ← add_div, ← add_div]
    have hdiag :
        (A i 0 + (if i = 0 then ε else 0)) * v 0 +
        (A i 1 + (if i = 1 then ε else 0)) * v 1 +
        (A i 2 + (if i = 2 then ε else 0)) * v 2 +
        (A i 3 + (if i = 3 then ε else 0)) * v 3 +
        (A i 4 + (if i = 4 then ε else 0)) * v 4 =
        (A i 0 * v 0 + A i 1 * v 1 + A i 2 * v 2 + A i 3 * v 3 + A i 4 * v 4) + ε * v i := by
      rcases i with ⟨iv, hiv⟩
      match iv with
      | 0 =>
        change (A 0 0 + ε) * v 0 + (A 0 1 + 0) * v 1 + (A 0 2 + 0) * v 2 +
               (A 0 3 + 0) * v 3 + (A 0 4 + 0) * v 4 = _
        simp only [add_zero, right_distrib]; ac_rfl
      | 1 =>
        change (A 1 0 + 0) * v 0 + (A 1 1 + ε) * v 1 + (A 1 2 + 0) * v 2 +
               (A 1 3 + 0) * v 3 + (A 1 4 + 0) * v 4 = _
        simp only [add_zero, right_distrib]; ac_rfl
      | 2 =>
        change (A 2 0 + 0) * v 0 + (A 2 1 + 0) * v 1 + (A 2 2 + ε) * v 2 +
               (A 2 3 + 0) * v 3 + (A 2 4 + 0) * v 4 = _
        simp only [add_zero, right_distrib]; ac_rfl
      | 3 =>
        change (A 3 0 + 0) * v 0 + (A 3 1 + 0) * v 1 + (A 3 2 + 0) * v 2 +
               (A 3 3 + ε) * v 3 + (A 3 4 + 0) * v 4 = _
        simp only [add_zero, right_distrib]; ac_rfl
      | 4 =>
        change (A 4 0 + 0) * v 0 + (A 4 1 + 0) * v 1 + (A 4 2 + 0) * v 2 +
               (A 4 3 + 0) * v 3 + (A 4 4 + ε) * v 4 = _
        simp only [add_zero, right_distrib]; ac_rfl
    rw [hdiag, hi, ← right_distrib]

private theorem abs_bound_pos (x : K) : ∃ B : K, 0 ≤ B ∧ -B ≤ x ∧ x ≤ B := by
  rcases le_total (0 : K) x with hx | hx
  · refine ⟨x, hx, ?_, le_refl x⟩
    have h := neg_le_neg hx; rw [neg_zero] at h; exact le_trans h hx
  · refine ⟨-x, neg_nonneg_of_nonpos hx, by rw [neg_neg]; exact le_refl x, ?_⟩
    exact le_trans hx (neg_nonneg_of_nonpos hx)

/-- **Section 2 — Ordered-Field `S = 0` Continuity Limit Closure (Spector Bound)**:
    If `t` satisfies `Q((t + ε)/(1 + ε), 5ε/(1 + ε)) ≤ 0` for all sufficiently small `ε > 0`
    (specifically, all `ε > 0` with `9ε < 1`, i.e., `S_ε = 5ε/(1+ε) < 1/2`),
    then `Q(t, 0) ≤ 0` (equivalently `4 t² + 2 t - 1 ≤ 0`, Spector's `t ≤ (√5 - 1)/4`).
    Proved purely over any `OrderedField K` without assuming the Archimedean property! -/
theorem lemma_S0_spector_limit_closure {t : K}
    (hlim : ∀ ε : K, 0 < ε → ofNat K 9 * ε < 1 →
      Qpoly ((t + ε) / (1 + ε)) (ofNat K 5 * ε / (1 + ε)) ≤ 0) :
    Qpoly t 0 ≤ 0 := by
  -- Clear denominators: (1 + ε)³ * Q((t+ε)/(1+ε), 5ε/(1+ε)) = Q(t, 0) + c1*ε + c2*ε² + c3*ε³
  -- Let c0 = Q(t, 0). Suppose for contradiction c0 > 0.
  rcases le_total (Qpoly t 0) 0 with hle | hge
  · exact hle
  by_cases h0 : Qpoly t 0 = 0
  · rw [h0]; exact le_refl 0
  exfalso
  have hc0 : 0 < Qpoly t 0 := (lt_iff_le_not_le _ _).mpr ⟨hge, fun h => h0 (le_antisymm h hge)⟩
  -- Explicit expansion of P(ε) = 4*(1 - 4ε)*(t + ε)² + 2*(1 - 9ε)*(t + ε)*(1 + ε) - (1 - 4ε)*(1 + ε)²
  let c0 : K := Qpoly t 0
  -- Better: keep c1, c2, c3 exact and simple by factoring directly from the 3 terms!
  -- Actually, even simpler: bound |P(ε) - c0| directly using 0 < ε ≤ 1/10!
  -- Write P(ε) = 4*(1 - 4ε)*(t + ε)² + 2*(1 - 9ε)*(t + ε)*(1 + ε) - (1 - 4ε)*(1 + ε)²
  -- Notice P(ε) - Q(t, 0) = ε * R(ε) where R(ε) is a polynomial of degree 2 in ε!
  have hpoly : ∀ ε : K, 0 < ε →
      (1 + ε) * (1 + ε) * (1 + ε) * Qpoly ((t + ε) / (1 + ε)) (ofNat K 5 * ε / (1 + ε)) =
      ofNat K 4 * (1 - ofNat K 4 * ε) * ((t + ε) * (t + ε)) +
      ofNat K 2 * (1 - ofNat K 9 * ε) * (t + ε) * (1 + ε) -
      (1 - ofNat K 4 * ε) * ((1 + ε) * (1 + ε)) := by
    intro ε hε
    have h1ε : 0 < 1 + ε := add_pos zero_lt_one hε
    have h1ε_ne : 1 + ε ≠ 0 := ne_of_gt h1ε
    have h1m5 : (1 - ofNat K 5 * ε / (1 + ε)) * (1 + ε) = 1 - ofNat K 4 * ε := by
      rw [sub_mul, one_mul', div_mul_cancel h1ε_ne]
      have h5 : ofNat K 5 * ε = ε + ofNat K 4 * ε := by
        have h5eq : (ofNat K 5 : K) = 1 + ofNat K 4 := by rw [← ofNat_one, ← ofNat_add]
        rw [h5eq, right_distrib, one_mul']
      rw [h5]; simp only [OrderedField.sub_eq_add_neg, neg_add]
      calc 1 + ε + (-ε + -(ofNat K 4 * ε)) = (1 + -(ofNat K 4 * ε)) + (ε + -ε) := by ac_rfl
        _ = 1 + -(ofNat K 4 * ε) := by rw [add_neg_cancel', add_zero]
    have h1m10 : (1 - ofNat K 2 * (ofNat K 5 * ε / (1 + ε))) * (1 + ε) = 1 - ofNat K 9 * ε := by
      rw [sub_mul, one_mul', mul_div_assoc, div_mul_cancel h1ε_ne]
      have h25 : ofNat K 2 * (ofNat K 5 * ε) = ofNat K 10 * ε := by
        rw [← OrderedField.mul_assoc, ← ofNat_mul]
      have h10 : ofNat K 10 * ε = ε + ofNat K 9 * ε := by
        have h10eq : (ofNat K 10 : K) = 1 + ofNat K 9 := by rw [← ofNat_one, ← ofNat_add]
        rw [h10eq, right_distrib, one_mul']
      rw [h25, h10]; simp only [OrderedField.sub_eq_add_neg, neg_add]
      calc 1 + ε + (-ε + -(ofNat K 9 * ε)) = (1 + -(ofNat K 9 * ε)) + (ε + -ε) := by ac_rfl
        _ = 1 + -(ofNat K 9 * ε) := by rw [add_neg_cancel', add_zero]
    unfold Qpoly
    rw [mul_sub, OrderedField.left_distrib]
    have ht1 : (1 + ε) * (1 + ε) * (1 + ε) *
        (ofNat K 4 * (1 - ofNat K 5 * ε / (1 + ε)) * (((t + ε) / (1 + ε)) * ((t + ε) / (1 + ε)))) =
        ofNat K 4 * (1 - ofNat K 4 * ε) * ((t + ε) * (t + ε)) := by
      calc (1 + ε) * (1 + ε) * (1 + ε) *
            (ofNat K 4 * (1 - ofNat K 5 * ε / (1 + ε)) * (((t + ε) / (1 + ε)) * ((t + ε) / (1 + ε))))
          = ofNat K 4 * ((1 - ofNat K 5 * ε / (1 + ε)) * (1 + ε)) *
            ((((t + ε) / (1 + ε)) * (1 + ε)) * (((t + ε) / (1 + ε)) * (1 + ε))) := by ac_rfl
        _ = ofNat K 4 * (1 - ofNat K 4 * ε) * ((t + ε) * (t + ε)) := by
            rw [h1m5, div_mul_cancel h1ε_ne]
    have ht2 : (1 + ε) * (1 + ε) * (1 + ε) *
        (ofNat K 2 * (1 - ofNat K 2 * (ofNat K 5 * ε / (1 + ε))) * ((t + ε) / (1 + ε))) =
        ofNat K 2 * (1 - ofNat K 9 * ε) * (t + ε) * (1 + ε) := by
      calc (1 + ε) * (1 + ε) * (1 + ε) *
            (ofNat K 2 * (1 - ofNat K 2 * (ofNat K 5 * ε / (1 + ε))) * ((t + ε) / (1 + ε)))
          = ofNat K 2 * ((1 - ofNat K 2 * (ofNat K 5 * ε / (1 + ε))) * (1 + ε)) *
            (((t + ε) / (1 + ε)) * (1 + ε)) * (1 + ε) := by ac_rfl
        _ = ofNat K 2 * (1 - ofNat K 9 * ε) * (t + ε) * (1 + ε) := by
            rw [h1m10, div_mul_cancel h1ε_ne]
    have ht3 : (1 + ε) * (1 + ε) * (1 + ε) * (1 - ofNat K 5 * ε / (1 + ε)) =
        (1 - ofNat K 4 * ε) * ((1 + ε) * (1 + ε)) := by
      calc (1 + ε) * (1 + ε) * (1 + ε) * (1 - ofNat K 5 * ε / (1 + ε))
          = ((1 - ofNat K 5 * ε / (1 + ε)) * (1 + ε)) * ((1 + ε) * (1 + ε)) := by ac_rfl
        _ = (1 - ofNat K 4 * ε) * ((1 + ε) * (1 + ε)) := by rw [h1m5]
    rw [ht1, ht2, ht3]
  -- Now factor P(ε) - Q(t, 0) = ε * R(ε) explicitly!
  have hQ0 : Qpoly t 0 = ofNat K 4 * (t * t) + ofNat K 2 * t - 1 := by
    unfold Qpoly; simp only [mul_zero, sub_zero, mul_one]
  -- For any 0 < ε ≤ 1, bound each of the 3 differences cleanly:
  -- Diff1 = 4(1-4ε)(t+ε)² - 4t² = ε * (4*(2t + ε) - 16*(t + ε)²)
  -- Diff2 = 2(1-9ε)(t+ε)(1+ε) - 2t = ε * (2*(1 + t + ε) - 18*(t + ε)*(1 + ε))
  -- Diff3 = -((1-4ε)(1+ε)² - 1) = ε * (4*(1 + ε)² - (2 + ε))
  -- Choose B ≥ |t| + 1, so for 0 < ε ≤ 1, |t + ε| ≤ B, 1 + ε ≤ 2, etc.
  rcases abs_bound_pos t with ⟨Bt, hBt0, hBt_lo, hBt_hi⟩
  let B : K := Bt + 1
  have hB1 : 1 ≤ B := by
    have h := add_le_add_right (1 : K) hBt0; rwa [zero_add'] at h
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  -- Uniform lower bound M > 0 so that for all 0 < ε ≤ 1/10, P(ε) - Q(t,0) ≥ -M * ε:
  let M : K := ofNat K 100 * (B * B)
  have hM_pos : 0 < M := mul_pos (ofNat_pos (by omega)) (mul_pos hB_pos hB_pos)
  -- Pick ε = min(1/10, c0 / (2 * M)) using case split:
  let ε1 : K := 1 / ofNat K 10
  let ε2 : K := c0 / (ofNat K 2 * M)
  have hε1_pos : 0 < ε1 := div_pos zero_lt_one (ofNat_pos (by omega))
  have hε2_pos : 0 < ε2 := div_pos hc0 (mul_pos (ofNat_pos (by omega)) hM_pos)
  have ⟨ε, hε_pos, hε_le1, hε_le2⟩ : ∃ ε : K, 0 < ε ∧ ε ≤ ε1 ∧ ε ≤ ε2 := by
    rcases le_total ε1 ε2 with h | h
    · exact ⟨ε1, hε1_pos, le_refl _, h⟩
    · exact ⟨ε2, hε2_pos, h, le_refl _⟩
  have h9ε : ofNat K 9 * ε < 1 := by
    have hle : ofNat K 9 * ε ≤ ofNat K 9 * ε1 := mul_le_mul_of_nonneg_left hε_le1 (ofNat_nonneg 9)
    have hlt : ofNat K 9 * ε1 < 1 := by
      dsimp only [ε1]; rw [mul_div_assoc, mul_one, div_lt_iff (ofNat_pos (by omega)), one_mul']
      exact ofNat_lt_ofNat (by omega)
    exact lt_of_le_of_lt hle hlt
  have hε_le_one : ε ≤ 1 := by
    have h10 : ε1 ≤ 1 := by
      dsimp only [ε1]; rw [div_le_iff (ofNat_pos (by omega)), one_mul', ← ofNat_one]
      exact ofNat_le_ofNat (by omega)
    exact le_trans hε_le1 h10
  have hMε_lt : M * ε < c0 := by
    have h1 : M * ε ≤ M * ε2 := mul_le_mul_of_nonneg_left hε_le2 (le_of_lt hM_pos)
    have h2 : M * ε2 = c0 / ofNat K 2 := by
      dsimp only [ε2]
      have hM_ne : M ≠ 0 := ne_of_gt hM_pos
      have h2_ne : (ofNat K 2 : K) ≠ 0 := ofNat_ne_zero (by omega)
      rw [mul_div_assoc, div_eq_div_iff (mul_ne_zero h2_ne hM_ne) h2_ne]
      ac_rfl
    have h3 : c0 / ofNat K 2 < c0 := by
      rw [div_lt_iff (ofNat_pos (by omega))]
      have h2c : c0 * ofNat K 2 = c0 + c0 := by rw [OrderedField.mul_comm, two_mul_eq_add]
      rw [h2c]; have h := OrderedField.add_lt_add_left c0 hc0; rwa [add_zero] at h
    exact lt_of_le_of_lt (by rwa [h2] at h1) h3
  -- Bound each of the 3 pieces of P(ε) - Q(t,0) from below:
  -- Note: |t + ε| ≤ B, so (t + ε)² ≤ B²; |t| ≤ B; 0 ≤ ε ≤ 1 ≤ B; 1 + ε ≤ 2 ≤ 2B.
  have hte_hi : t + ε ≤ B := add_le_add hBt_hi hε_le_one
  have hte_lo : -B ≤ t + ε := by
    have h1 : -B ≤ -Bt := by
      dsimp only [B]; rw [neg_add]; have h := OrderedField.add_le_add_left (-Bt) (show -(1 : K) ≤ 0 by
        have := neg_le_neg (zero_le_one (K := K)); rwa [neg_zero] at this)
      rwa [add_zero] at h
    have h2 : -Bt ≤ t + ε := by
      have h := OrderedField.add_le_add_left t (le_of_lt hε_pos); rw [add_zero] at h
      exact le_trans hBt_lo h
    exact le_trans h1 h2
  have hte_sq : (t + ε) * (t + ε) ≤ B * B := by
    have h1 : 0 ≤ B - (t + ε) := sub_nonneg.mpr hte_hi
    have h2 : 0 ≤ B + (t + ε) := by
      have h := add_le_add_right B hte_lo; rwa [neg_add_cancel, OrderedField.add_comm] at h
    have hp := mul_le_mul_of_nonneg_left h2 h1
    rw [mul_zero] at hp
    have hid : (B - (t + ε)) * (B + (t + ε)) = B * B - (t + ε) * (t + ε) := by
      generalize (t + ε) = u
      simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib, neg_mul]
      calc B * B + -(u * B) + (B * u + -(u * u))
          = (B * B + -(u * u)) + (B * u + -(B * u)) := by ac_rfl
        _ = B * B + -(u * u) := by rw [add_neg_cancel', add_zero]
    rw [hid] at hp; exact sub_nonneg.mp hp
  have hB_le_B2 : B ≤ B * B := by
    have h := mul_le_mul_of_nonneg_right hB1 (le_of_lt hB_pos); rwa [one_mul'] at h
  have h1_le_B2 : 1 ≤ B * B := le_trans hB1 hB_le_B2
  have hB_neg_t : -B ≤ t := by
    have h1 : -B ≤ -Bt := by
      dsimp only [B]; rw [neg_add]; have h := OrderedField.add_le_add_left (-Bt) (show -(1 : K) ≤ 0 by
        have := neg_le_neg (zero_le_one (K := K)); rwa [neg_zero] at this)
      rwa [add_zero] at h
    exact le_trans h1 hBt_lo
  -- Piece 1: 4(1 - 4ε)(t + ε)² - 4t² = ε * (4*(2t + ε) - 16*(t + ε)²) ≥ ε * (-24 B²)
  have hp1 : -(ofNat K 24 * (B * B)) * ε ≤
      ofNat K 4 * (1 - ofNat K 4 * ε) * ((t + ε) * (t + ε)) - ofNat K 4 * (t * t) := by
    have hid : ofNat K 4 * (1 - ofNat K 4 * ε) * ((t + ε) * (t + ε)) - ofNat K 4 * (t * t) =
        ε * (ofNat K 8 * t + ofNat K 4 * ε - ofNat K 16 * ((t + ε) * (t + ε))) := by
      have h44 : ofNat K 4 * ofNat K 4 = ofNat K 16 := (ofNat_mul 4 4).symm
      have h42 : ofNat K 4 + ofNat K 4 = ofNat K 8 := (ofNat_add 4 4).symm
      simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
        mul_one, mul_neg, neg_mul]
      calc _
          = (ofNat K 4 * (t * t) + -(ofNat K 4 * (t * t))) +
            (ofNat K 4 + ofNat K 4) * (ε * t) + ofNat K 4 * (ε * ε) +
            -((ofNat K 4 * ofNat K 4) * (ε * (t * t))) + -((ofNat K 4 * ofNat K 4) * (ε * (t * ε))) +
            -((ofNat K 4 * ofNat K 4) * (ε * (ε * t))) + -((ofNat K 4 * ofNat K 4) * (ε * (ε * ε))) := by
              rw [right_distrib]; ac_rfl
        _ = ε * (ofNat K 8 * t) + ε * (ofNat K 4 * ε) +
            -(ε * (ofNat K 16 * (t * t))) + -(ε * (ofNat K 16 * (t * ε))) +
            -(ε * (ofNat K 16 * (ε * t))) + -(ε * (ofNat K 16 * (ε * ε))) := by
              rw [add_neg_cancel', zero_add', h42, h44]; ac_rfl
        _ = _ := by
              simp only [neg_add]; ac_rfl
    rw [hid, OrderedField.mul_comm (-(ofNat K 24 * (B * B))) ε]
    apply mul_le_mul_of_nonneg_left _ (le_of_lt hε_pos)
    have h8t : -(ofNat K 8 * (B * B)) ≤ ofNat K 8 * t := by
      have h1 : -(ofNat K 8 * B) ≤ ofNat K 8 * t := by
        have h := mul_le_mul_of_nonneg_left hB_neg_t (ofNat_nonneg 8); rwa [mul_neg] at h
      exact le_trans (neg_le_neg (mul_le_mul_of_nonneg_left hB_le_B2 (ofNat_nonneg 8))) h1
    have h16 : -(ofNat K 16 * (B * B)) ≤ -(ofNat K 16 * ((t + ε) * (t + ε))) :=
      neg_le_neg (mul_le_mul_of_nonneg_left hte_sq (ofNat_nonneg 16))
    have h4e : 0 ≤ ofNat K 4 * ε := le_of_lt (mul_pos (ofNat_pos (by omega)) hε_pos)
    have hsum := add_le_add (add_le_add h8t h4e) h16
    have hL : -(ofNat K 8 * (B * B)) + 0 + -(ofNat K 16 * (B * B)) = -(ofNat K 24 * (B * B)) := by
      rw [add_zero, ← neg_add, ← right_distrib, ← ofNat_add]
    simpa only [OrderedField.sub_eq_add_neg, hL] using hsum
  -- Piece 2: 2(1 - 9ε)(t + ε)(1 + ε) - 2t = ε * (2*(1 + t + ε) - 18*(t + ε)*(1 + ε)) ≥ ε * (-38 B²)
  have hp2 : -(ofNat K 38 * (B * B)) * ε ≤
      ofNat K 2 * (1 - ofNat K 9 * ε) * (t + ε) * (1 + ε) - ofNat K 2 * t := by
    have hid : ofNat K 2 * (1 - ofNat K 9 * ε) * (t + ε) * (1 + ε) - ofNat K 2 * t =
        ε * (ofNat K 2 * (1 + t + ε) - ofNat K 18 * ((t + ε) * (1 + ε))) := by
      have h29 : ofNat K 2 * ofNat K 9 = ofNat K 18 := (ofNat_mul 2 9).symm
      simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
        mul_one, mul_neg, neg_mul]
      calc _
          = (ofNat K 2 * t + -(ofNat K 2 * t)) +
            ofNat K 2 * ε + ofNat K 2 * (t * ε) + ofNat K 2 * (ε * ε) +
            -((ofNat K 2 * ofNat K 9) * (ε * t)) + -((ofNat K 2 * ofNat K 9) * (ε * ε)) +
            -((ofNat K 2 * ofNat K 9) * (ε * t * ε)) + -((ofNat K 2 * ofNat K 9) * (ε * ε * ε)) := by ac_rfl
        _ = ε * (ofNat K 2) + ε * (ofNat K 2 * t) + ε * (ofNat K 2 * ε) +
            -(ε * (ofNat K 18 * t)) + -(ε * (ofNat K 18 * ε)) +
            -(ε * (ofNat K 18 * t * ε)) + -(ε * (ofNat K 18 * ε * ε)) := by
              rw [add_neg_cancel', zero_add', h29]; ac_rfl
        _ = _ := by
              simp only [neg_add]; ac_rfl
    rw [hid, OrderedField.mul_comm (-(ofNat K 38 * (B * B))) ε]
    apply mul_le_mul_of_nonneg_left _ (le_of_lt hε_pos)
    have h2t : -(ofNat K 2 * (B * B)) ≤ ofNat K 2 * (1 + t + ε) := by
      have h1 : -B ≤ 1 + t + ε := by
        have hpos : 0 ≤ 1 + ε := le_of_lt (add_pos zero_lt_one hε_pos)
        have h := OrderedField.add_le_add_left t hpos; rw [add_zero] at h
        have heq : t + (1 + ε) = 1 + t + ε := by ac_rfl
        rw [heq] at h; exact le_trans hB_neg_t h
      have h2 := mul_le_mul_of_nonneg_left h1 (ofNat_nonneg 2); rw [mul_neg] at h2
      exact le_trans (neg_le_neg (mul_le_mul_of_nonneg_left hB_le_B2 (ofNat_nonneg 2))) h2
    have h18 : -(ofNat K 36 * (B * B)) ≤ -(ofNat K 18 * ((t + ε) * (1 + ε))) := by
      apply neg_le_neg
      have h1e_le2 : 1 + ε ≤ ofNat K 2 := by
        rw [two_eq_one_add_one]; exact OrderedField.add_le_add_left 1 hε_le_one
      have hprod : (t + ε) * (1 + ε) ≤ ofNat K 2 * (B * B) := by
        have h1 : (t + ε) * (1 + ε) ≤ B * (1 + ε) :=
          mul_le_mul_of_nonneg_right hte_hi (le_of_lt (add_pos zero_lt_one hε_pos))
        have h2 : B * (1 + ε) ≤ B * ofNat K 2 := mul_le_mul_of_nonneg_left h1e_le2 (le_of_lt hB_pos)
        have h3 : B * ofNat K 2 ≤ (B * B) * ofNat K 2 :=
          mul_le_mul_of_nonneg_right hB_le_B2 (ofNat_nonneg 2)
        have h4 := le_trans (le_trans h1 h2) h3
        rwa [OrderedField.mul_comm (B * B) (ofNat K 2)] at h4
      have hmul := mul_le_mul_of_nonneg_left hprod (ofNat_nonneg 18)
      have hR' : ofNat K 18 * (ofNat K 2 * (B * B)) = ofNat K 36 * (B * B) := by
        rw [← OrderedField.mul_assoc, ← ofNat_mul]
      rwa [hR'] at hmul
    have hsum := add_le_add h2t h18
    have hL : -(ofNat K 2 * (B * B)) + -(ofNat K 36 * (B * B)) = -(ofNat K 38 * (B * B)) := by
      rw [← neg_add, ← right_distrib, ← ofNat_add]
    simpa only [OrderedField.sub_eq_add_neg, hL] using hsum
  -- Piece 3: -((1 - 4ε)(1 + ε)² - 1) = ε * (4(1 + ε)² - (2 + ε)) ≥ ε * (-3 B²)
  have hp3 : -(ofNat K 3 * (B * B)) * ε ≤ -((1 - ofNat K 4 * ε) * ((1 + ε) * (1 + ε)) - 1) := by
    have hid : -((1 - ofNat K 4 * ε) * ((1 + ε) * (1 + ε)) - 1) =
        ε * (ofNat K 4 * ((1 + ε) * (1 + ε)) - (ofNat K 2 + ε)) := by
      have h2eq : (ofNat K 2 : K) = 1 + 1 := two_eq_one_add_one
      simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
        one_mul', mul_one, mul_neg, neg_mul, neg_add, neg_neg]
      rw [h2eq, OrderedField.left_distrib, mul_one, neg_add]
      calc _
          = (1 + -1) + (ofNat K 4 * ε + ofNat K 4 * (ε * ε) + ofNat K 4 * (ε * ε) +
            ofNat K 4 * (ε * (ε * ε)) + -ε + -ε + -(ε * ε)) := by ac_rfl
        _ = _ := by rw [add_neg_cancel', zero_add']; ac_rfl
    rw [hid, OrderedField.mul_comm (-(ofNat K 3 * (B * B))) ε]
    apply mul_le_mul_of_nonneg_left _ (le_of_lt hε_pos)
    have h4nn : 0 ≤ ofNat K 4 * ((1 + ε) * (1 + ε)) :=
      le_of_lt (mul_pos (ofNat_pos (by omega)) (mul_pos (add_pos zero_lt_one hε_pos) (add_pos zero_lt_one hε_pos)))
    have h2e : ofNat K 2 + ε ≤ ofNat K 3 * (B * B) := by
      have h1 : ofNat K 2 + ε ≤ ofNat K 3 := by
        have h3eq : (ofNat K 3 : K) = ofNat K 2 + 1 := rfl
        rw [h3eq]; exact OrderedField.add_le_add_left (ofNat K 2) hε_le_one
      have h2 : ofNat K 3 ≤ ofNat K 3 * (B * B) := by
        have h := mul_le_mul_of_nonneg_left h1_le_B2 (ofNat_nonneg 3); rwa [mul_one] at h
      exact le_trans h1 h2
    have hsum := add_le_add h4nn (neg_le_neg h2e)
    simpa only [zero_add', OrderedField.sub_eq_add_neg] using hsum
  -- Combine all three pieces: -(65 B²) * ε ≤ P(ε) - c0, and -M*ε ≤ -(65 B²)*ε
  have hdiff_ge : -(M * ε) ≤
      (1 + ε) * (1 + ε) * (1 + ε) * Qpoly ((t + ε) / (1 + ε)) (ofNat K 5 * ε / (1 + ε)) - c0 := by
    have hsum := add_le_add (add_le_add hp1 hp2) hp3
    have hL : -(ofNat K 24 * (B * B)) * ε + -(ofNat K 38 * (B * B)) * ε + -(ofNat K 3 * (B * B)) * ε =
        -(ofNat K 65 * (B * B) * ε) := by
      simp only [neg_mul, ← neg_add, ← right_distrib, ← ofNat_add]
    have hR : (ofNat K 4 * (1 - ofNat K 4 * ε) * ((t + ε) * (t + ε)) - ofNat K 4 * (t * t)) +
        (ofNat K 2 * (1 - ofNat K 9 * ε) * (t + ε) * (1 + ε) - ofNat K 2 * t) +
        -((1 - ofNat K 4 * ε) * ((1 + ε) * (1 + ε)) - 1) =
        (1 + ε) * (1 + ε) * (1 + ε) * Qpoly ((t + ε) / (1 + ε)) (ofNat K 5 * ε / (1 + ε)) - c0 := by
      rw [hpoly ε hε_pos]; dsimp only [c0]; rw [hQ0]
      simp only [OrderedField.sub_eq_add_neg, neg_add, neg_neg]; ac_rfl
    rw [hL, hR] at hsum
    have h65_le_100 : ofNat K 65 * (B * B) * ε ≤ M * ε := by
      dsimp only [M]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (ofNat_le_ofNat (by omega)) (sq_nonneg B)) (le_of_lt hε_pos)
    exact le_trans (neg_le_neg h65_le_100) hsum
  -- Hence P(ε) ≥ c0 - M*ε > 0, contradicting Qpoly ≤ 0!
  have hP_pos : 0 < (1 + ε) * (1 + ε) * (1 + ε) *
      Qpoly ((t + ε) / (1 + ε)) (ofNat K 5 * ε / (1 + ε)) := by
    have h1 : 0 < c0 - M * ε := sub_pos.mpr hMε_lt
    have h2 : c0 - M * ε ≤ (1 + ε) * (1 + ε) * (1 + ε) *
        Qpoly ((t + ε) / (1 + ε)) (ofNat K 5 * ε / (1 + ε)) := by
      have h := OrderedField.add_le_add_left c0 hdiff_ge
      have hR' : c0 + ((1 + ε) * (1 + ε) * (1 + ε) *
          Qpoly ((t + ε) / (1 + ε)) (ofNat K 5 * ε / (1 + ε)) - c0) =
          (1 + ε) * (1 + ε) * (1 + ε) *
          Qpoly ((t + ε) / (1 + ε)) (ofNat K 5 * ε / (1 + ε)) := by
        rw [OrderedField.add_comm, sub_add_cancel]
      rwa [hR', ← OrderedField.sub_eq_add_neg] at h
    exact lt_of_lt_of_le h1 h2
  have hQ_le := hlim ε hε_pos h9ε
  have h1ε3_pos : 0 < (1 + ε) * (1 + ε) * (1 + ε) :=
    mul_pos (mul_pos (add_pos zero_lt_one hε_pos) (add_pos zero_lt_one hε_pos))
      (add_pos zero_lt_one hε_pos)
  have hP_le : (1 + ε) * (1 + ε) * (1 + ε) *
      Qpoly ((t + ε) / (1 + ε)) (ofNat K 5 * ε / (1 + ε)) ≤ 0 := by
    have h := mul_le_mul_of_nonneg_left hQ_le (le_of_lt h1ε3_pos); rwa [mul_zero] at h
  exact not_le_of_lt hP_pos hP_le

/-! ## Part 2: Section 3 — Lemma 3.2 Full `5 × 5` KKT Structure & Irreducibility of `M` -/

/-- **Lemma 3.2(1) — Full `5 × 5` LICQ**:
    Suppose `A` has at least one off-diagonal edge `(p, q)` (`p ≠ q`, `A p q > 0`),
    at least one positive diagonal entry `i₀` (`A i₀ i₀ > 0`), and `v₁ > 0` entrywise.
    If scalars `c₁, c₂`, diagonal zero-entry multipliers `γ` (`A i i > 0 → γ i = 0`),
    and off-diagonal zero-entry multipliers `η` (`A i j > 0 → η i j = 0`) satisfy
    `c₁ v₁ v₁ᵀ + c₂ I₅ + diag(γ) + η = 0`, then `c₁ = 0`, `c₂ = 0`, `γ = 0`, and `η = 0`. -/
theorem lemma_kkt_licq_full_5x5 {A : Fin 5 → Fin 5 → K} {v1 : Fin 5 → K}
    {c1 c2 : K} {γ : Fin 5 → K} {η : Fin 5 → Fin 5 → K}
    {p q i0 : Fin 5}
    (hpq : p ≠ q) (hApq : 0 < A p q) (hAi0 : 0 < A i0 i0)
    (hv1 : ∀ i, 0 < v1 i)
    (hγ_supp : ∀ i, 0 < A i i → γ i = 0)
    (hη_supp : ∀ i j, i ≠ j → 0 < A i j → η i j = 0)
    (hcomb : ∀ i j, c1 * (v1 i * v1 j) + (if i = j then c2 + γ i else η i j) = 0) :
    c1 = 0 ∧ c2 = 0 ∧ (∀ i, γ i = 0) ∧ (∀ i j, i ≠ j → η i j = 0) := by
  have h1 := hcomb p q
  rw [if_neg hpq, hη_supp p q hpq hApq, add_zero] at h1
  have h2 := hcomb i0 i0
  rw [if_pos rfl, hγ_supp i0 hAi0, add_zero] at h2
  have ⟨hc1, hc2⟩ := lemma_kkt_licq (hv1 p) (hv1 q) (hv1 i0) h1 h2
  refine ⟨hc1, hc2, ?_, ?_⟩
  · intro i
    have hi := hcomb i i
    rwa [if_pos rfl, hc1, hc2, zero_mul, zero_add', zero_add'] at hi
  · intro i j hij
    have hij_eq := hcomb i j
    rwa [if_neg hij, hc1, zero_mul, zero_add'] at hij_eq

/-- **Lemma 3.2(2) — Exact Eigenaction, Nonvanishing & Commutativity of KKT Matrix `M`**:
    For an orthonormal `5`-frame `v : Fin 5 → (Fin 5 → K)` that diagonalizes `A`
    (`A v_a = λ_a v_a`), the KKT matrix `M = α v₀ v₀ᵀ - μ₂ v₁ v₁ᵀ - μ₃ v₂ v₂ᵀ + β I₅` satisfies:
    1. `M` is symmetric,
    2. `M v₀ = (α + β) v₀`, `M v₁ = (β - μ₂) v₁`, `M v₂ = (β - μ₃) v₂`, `M v₃ = β v₃`, `M v₄ = β v₄`,
    3. `M ≠ 0` whenever `μ₂ + μ₃ = 1`,
    4. `A M = M A` (whenever the completeness identity `∑_a v_a(i) v_a(j) = δ_{ij}` holds). -/
theorem lemma_kkt_M_eigenaction_and_commute
    {A : Fin 5 → Fin 5 → K} {v : Fin 5 → Fin 5 → K} {lam : Fin 5 → K}
    {α β μ2 μ3 : K}
    (horth : ∀ a b : Fin 5, dot5 (v a) (v b) = if a = b then 1 else 0)
    (heigA : ∀ a : Fin 5, matVec5 A (v a) = smul5 (lam a) (v a))
    (hsum : μ2 + μ3 = 1) :
    let M := M_kkt α β μ2 μ3 (v 0) (v 1) (v 2)
    (∀ i j, M i j = M j i) ∧
    (matVec5 M (v 0) = smul5 (α + β) (v 0)) ∧
    (matVec5 M (v 1) = smul5 (β - μ2) (v 1)) ∧
    (matVec5 M (v 2) = smul5 (β - μ3) (v 2)) ∧
    (matVec5 M (v 3) = smul5 β (v 3)) ∧
    (matVec5 M (v 4) = smul5 β (v 4)) ∧
    (∃ i j, M i j ≠ 0) ∧
    (∀ a : Fin 5, matVec5 (matMul5 A M) (v a) = matVec5 (matMul5 M A) (v a)) := by
  intro M
  have hsymm : ∀ i j, M i j = M j i := by
    intro i j; dsimp only [M]; unfold M_kkt
    by_cases hij : i = j
    · subst hij; rfl
    · have hji : j ≠ i := fun h => hij h.symm
      rw [if_neg hij, if_neg hji]
      simp only [OrderedField.mul_comm (v 0 i), OrderedField.mul_comm (v 1 i),
                 OrderedField.mul_comm (v 2 i)]
  -- General action of M on any vector w:
  have hact : ∀ w : Fin 5 → K, ∀ i : Fin 5,
      matVec5 M w i =
      α * dot5 (v 0) w * v 0 i - μ2 * dot5 (v 1) w * v 1 i -
      μ3 * dot5 (v 2) w * v 2 i + β * w i := by
    intro w i
    dsimp only [M]; unfold matVec5 M_kkt dot5
    have hdiag :
        (if i = 0 then β else 0) * w 0 + (if i = 1 then β else 0) * w 1 +
        (if i = 2 then β else 0) * w 2 + (if i = 3 then β else 0) * w 3 +
        (if i = 4 then β else 0) * w 4 = β * w i := by
      rcases i with ⟨iv, hiv⟩
      match iv with
      | 0 => change β * w 0 + 0 * w 1 + 0 * w 2 + 0 * w 3 + 0 * w 4 = β * w 0; simp only [zero_mul, add_zero]
      | 1 => change 0 * w 0 + β * w 1 + 0 * w 2 + 0 * w 3 + 0 * w 4 = β * w 1; simp only [zero_mul, zero_add', add_zero]
      | 2 => change 0 * w 0 + 0 * w 1 + β * w 2 + 0 * w 3 + 0 * w 4 = β * w 2; simp only [zero_mul, zero_add', add_zero]
      | 3 => change 0 * w 0 + 0 * w 1 + 0 * w 2 + β * w 3 + 0 * w 4 = β * w 3; simp only [zero_mul, zero_add', add_zero]
      | 4 => change 0 * w 0 + 0 * w 1 + 0 * w 2 + 0 * w 3 + β * w 4 = β * w 4; simp only [zero_mul, zero_add']
    rw [← hdiag]
    simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib, neg_mul, neg_add]
    ac_rfl
  have hm0 : matVec5 M (v 0) = smul5 (α + β) (v 0) := by
    funext i; rw [hact (v 0) i, horth 0 0, horth 1 0, horth 2 0]
    simp only [ite_true, show (1 : Fin 5) ≠ 0 by decide, show (2 : Fin 5) ≠ 0 by decide,
      ite_false, mul_one, mul_zero, zero_mul, sub_zero]
    unfold smul5; rw [right_distrib]
  have hm1 : matVec5 M (v 1) = smul5 (β - μ2) (v 1) := by
    funext i; rw [hact (v 1) i, horth 0 1, horth 1 1, horth 2 1]
    simp only [ite_true, show (0 : Fin 5) ≠ 1 by decide, show (2 : Fin 5) ≠ 1 by decide,
      ite_false, mul_one, mul_zero, zero_mul, zero_sub, sub_zero]
    unfold smul5; rw [sub_mul, OrderedField.sub_eq_add_neg, OrderedField.add_comm]
  have hm2 : matVec5 M (v 2) = smul5 (β - μ3) (v 2) := by
    funext i; rw [hact (v 2) i, horth 0 2, horth 1 2, horth 2 2]
    simp only [ite_true, show (0 : Fin 5) ≠ 2 by decide, show (1 : Fin 5) ≠ 2 by decide,
      ite_false, mul_one, mul_zero, zero_mul, sub_zero, zero_sub]
    unfold smul5; rw [sub_mul, OrderedField.sub_eq_add_neg, OrderedField.add_comm]
  have hm3 : matVec5 M (v 3) = smul5 β (v 3) := by
    funext i; rw [hact (v 3) i, horth 0 3, horth 1 3, horth 2 3]
    simp only [show (0 : Fin 5) ≠ 3 by decide, show (1 : Fin 5) ≠ 3 by decide,
      show (2 : Fin 5) ≠ 3 by decide, ite_false, mul_zero, zero_mul, sub_zero, zero_add']
    rfl
  have hm4 : matVec5 M (v 4) = smul5 β (v 4) := by
    funext i; rw [hact (v 4) i, horth 0 4, horth 1 4, horth 2 4]
    simp only [show (0 : Fin 5) ≠ 4 by decide, show (1 : Fin 5) ≠ 4 by decide,
      show (2 : Fin 5) ≠ 4 by decide, ite_false, mul_zero, zero_mul, sub_zero, zero_add']
    rfl
  -- M ≠ 0: if M = 0, then M v₃ = 0 ⇒ β = 0; M v₁ = 0 ⇒ -μ₂ = 0; M v₂ = 0 ⇒ -μ₃ = 0; contradicts μ₂ + μ₃ = 1!
  have hM_ne : ∃ i j, M i j ≠ 0 := by
    apply Classical.byContradiction
    intro hall
    have hM0 : ∀ i j, M i j = 0 := fun i j =>
      Classical.byContradiction (fun hne => hall ⟨i, j, hne⟩)
    have hmv0 : ∀ w : Fin 5 → K, matVec5 M w = (fun _ => 0) := by
      intro w; funext i; unfold matVec5
      simp only [hM0, zero_mul, add_zero]
    have hscal_zero : ∀ (c : K) (a : Fin 5), smul5 c (v a) = (fun _ => 0) → c = 0 := by
      intro c a hs
      have hdot : dot5 (v a) (smul5 c (v a)) = 0 := by
        rw [hs]; unfold dot5; simp only [mul_zero, add_zero]
      have hdot2 : dot5 (v a) (smul5 c (v a)) = c * dot5 (v a) (v a) := by
        unfold dot5 smul5; simp only [OrderedField.left_distrib]; ac_rfl
      rw [hdot2, horth a a, if_pos rfl, mul_one] at hdot
      exact hdot
    have hβ : β = 0 := hscal_zero β 3 (hm3.symm.trans (hmv0 (v 3)))
    have hμ2 : β - μ2 = 0 := hscal_zero (β - μ2) 1 (hm1.symm.trans (hmv0 (v 1)))
    have hμ3 : β - μ3 = 0 := hscal_zero (β - μ3) 2 (hm2.symm.trans (hmv0 (v 2)))
    rw [hβ, zero_sub] at hμ2 hμ3
    have h20 : μ2 = 0 := by have h := congrArg (fun x => -x) hμ2; rwa [neg_neg, neg_zero] at h
    have h30 : μ3 = 0 := by have h := congrArg (fun x => -x) hμ3; rwa [neg_neg, neg_zero] at h
    rw [h20, h30, add_zero] at hsum
    exact one_ne_zero hsum.symm
  -- Associativity of matVec5 with matMul5:
  have hmul_vec : ∀ (X Y : Fin 5 → Fin 5 → K) (w : Fin 5 → K),
      matVec5 (matMul5 X Y) w = matVec5 X (matVec5 Y w) := by
    intro X Y w; funext i; unfold matVec5 matMul5
    simp only [OrderedField.left_distrib, right_distrib]; ac_rfl
  have hcomm : ∀ a : Fin 5, matVec5 (matMul5 A M) (v a) = matVec5 (matMul5 M A) (v a) := by
    intro a
    rw [hmul_vec A M (v a), hmul_vec M A (v a), heigA a, matVec5_smul M (lam a) (v a)]
    rcases a with ⟨av, hav⟩
    match av with
    | 0 => change matVec5 A (matVec5 M (v 0)) = smul5 (lam 0) (matVec5 M (v 0)); rw [hm0, matVec5_smul A (α + β) (v 0), heigA 0]; funext i; unfold smul5; ac_rfl
    | 1 => change matVec5 A (matVec5 M (v 1)) = smul5 (lam 1) (matVec5 M (v 1)); rw [hm1, matVec5_smul A (β - μ2) (v 1), heigA 1]; funext i; unfold smul5; ac_rfl
    | 2 => change matVec5 A (matVec5 M (v 2)) = smul5 (lam 2) (matVec5 M (v 2)); rw [hm2, matVec5_smul A (β - μ3) (v 2), heigA 2]; funext i; unfold smul5; ac_rfl
    | 3 => change matVec5 A (matVec5 M (v 3)) = smul5 (lam 3) (matVec5 M (v 3)); rw [hm3, matVec5_smul A β (v 3), heigA 3]; funext i; unfold smul5; ac_rfl
    | 4 => change matVec5 A (matVec5 M (v 4)) = smul5 (lam 4) (matVec5 M (v 4)); rw [hm4, matVec5_smul A β (v 4), heigA 4]; funext i; unfold smul5; ac_rfl
  exact ⟨hsymm, hm0, hm1, hm2, hm3, hm4, hM_ne, hcomm⟩

/-- **Lemma 3.2(3a) — Elimination of `|C| = 2` Component When `α = 0`**:
    If `A|_C = diag(d₁, d₂)` with `d₁, d₂ ≤ S < t`, then no nonzero vector `(x₁, x₂) ∈ K²`
    can satisfy `d₁ x₁ = t x₁` and `d₂ x₂ = t x₂`. -/
theorem lemma_kkt_alpha_zero_comp2_impossible {d1 d2 S t x1 x2 : K}
    (hd1 : d1 ≤ S) (hd2 : d2 ≤ S) (hSt : S < t)
    (he1 : d1 * x1 = t * x1) (he2 : d2 * x2 = t * x2) :
    x1 = 0 ∧ x2 = 0 := by
  have h1 : (t - d1) * x1 = 0 := by
    rw [sub_mul, he1, sub_self]
  have h2 : (t - d2) * x2 = 0 := by
    rw [sub_mul, he2, sub_self]
  have htd1 : t - d1 ≠ 0 := ne_of_gt (sub_pos.mpr (lt_of_le_of_lt hd1 hSt))
  have htd2 : t - d2 ≠ 0 := ne_of_gt (sub_pos.mpr (lt_of_le_of_lt hd2 hSt))
  exact ⟨(mul_eq_zero_iff.mp h1).resolve_left htd1, (mul_eq_zero_iff.mp h2).resolve_left htd2⟩

/-- **Lemma 3.2(3b) — Elimination of `|C| = 3` Component When `α = 0`**:
    If `A|_C = B₂ ⊕ [d]` with `d ≥ 0`, `tr(B₂) = β₁ + β₂ ≥ 0`, `β₂ ≤ β₁`, `d + tr(B₂) ≤ S < t`,
    then BOTH `d < t` and `β₂ < t` (so `t` can have multiplicity at most `1` in `A|_C`,
    contradicting `dim(range(W|_C)) = 2`). -/
theorem lemma_kkt_alpha_zero_comp3_impossible {d β1 β2 s2 S t : K}
    (hd0 : 0 ≤ d) (hs20 : 0 ≤ s2) (hsum : d + s2 ≤ S) (hSt : S < t)
    (hord : β2 ≤ β1) (htr : β1 + β2 = s2) :
    d < t ∧ β2 < t := by
  have hd_le_S : d ≤ S := by
    have h := OrderedField.add_le_add_left d hs20; rw [add_zero] at h; exact le_trans h hsum
  have hs2_le_S : s2 ≤ S := by
    have h := add_le_add_right s2 hd0; rw [zero_add'] at h; exact le_trans h hsum
  have h2β2 : β2 + β2 ≤ s2 := by rw [← htr]; exact add_le_add hord (le_refl β2)
  have hβ2_le_S : β2 ≤ S := by
    rcases le_total (0 : K) β2 with h0 | h0
    · have h := OrderedField.add_le_add_left β2 h0; rw [add_zero] at h
      exact le_trans (le_trans h h2β2) hs2_le_S
    · exact le_trans h0 (le_trans hs20 hs2_le_S)
  exact ⟨lt_of_le_of_lt hd_le_S hSt, lt_of_le_of_lt hβ2_le_S hSt⟩

/-- **Lemma 3.2(4) — Irreducibility of `M` When `α > 0`**:
    When `α > 0`, `μ₂, μ₃ ≥ 0`, and `v₀ > 0` entrywise is the Perron eigenvector of `M`
    for `α + β`, `M` is irreducible: there is NO nonempty proper partition `P : Fin 5 → Bool`
    with `M i j = 0` whenever `P i ≠ P j`!
    Proof: restricting `v₀` to `P = true` gives a nonzero eigenvector `w₁` of `M` for `α + β`.
    By symmetry of `M`, `w₁` is orthogonal to `v₁, v₂, v₃, v₄` (whose eigenvalues are strictly
    smaller than `α + β`), so spectral completeness forces `w₁ = c · v₀`, contradicting
    `w₁(j) = 0` while `v₀(j) > 0` for `P j = false`! -/
theorem lemma_kkt_M_irreducible_of_alpha_pos
    {v : Fin 5 → Fin 5 → K} {α β μ2 μ3 : K}
    (hα : 0 < α) (hμ2 : 0 ≤ μ2) (hμ3 : 0 ≤ μ3)
    (hv0_pos : ∀ i, 0 < v 0 i)
    (horth : ∀ a b : Fin 5, dot5 (v a) (v b) = if a = b then 1 else 0)
    (hcomplete : ∀ w : Fin 5 → K, ∀ i : Fin 5,
      w i = dot5 w (v 0) * v 0 i + dot5 w (v 1) * v 1 i + dot5 w (v 2) * v 2 i +
            dot5 w (v 3) * v 3 i + dot5 w (v 4) * v 4 i)
    (P : Fin 5 → Bool) (hP_t : ∃ i, P i = true) (hP_f : ∃ j, P j = false) :
    let M := M_kkt α β μ2 μ3 (v 0) (v 1) (v 2)
    ¬ (∀ i j, P i ≠ P j → M i j = 0) := by
  intro M hblock
  -- Actually extract eigenaction directly without requiring μ2 + μ3 = 1:
  have hsymm : ∀ i j, M i j = M j i := by
    intro i j; dsimp only [M]; unfold M_kkt
    by_cases hij : i = j
    · subst hij; rfl
    · have hji : j ≠ i := fun h => hij h.symm
      rw [if_neg hij, if_neg hji]
      simp only [OrderedField.mul_comm (v 0 i), OrderedField.mul_comm (v 1 i),
                 OrderedField.mul_comm (v 2 i)]
  have hact : ∀ w : Fin 5 → K, ∀ i : Fin 5,
      matVec5 M w i =
      α * dot5 (v 0) w * v 0 i - μ2 * dot5 (v 1) w * v 1 i -
      μ3 * dot5 (v 2) w * v 2 i + β * w i := by
    intro w i; dsimp only [M]; unfold matVec5 M_kkt dot5
    have hdiag :
        (if i = 0 then β else 0) * w 0 + (if i = 1 then β else 0) * w 1 +
        (if i = 2 then β else 0) * w 2 + (if i = 3 then β else 0) * w 3 +
        (if i = 4 then β else 0) * w 4 = β * w i := by
      rcases i with ⟨iv, hiv⟩
      match iv with
      | 0 => change β * w 0 + 0 * w 1 + 0 * w 2 + 0 * w 3 + 0 * w 4 = β * w 0; simp only [zero_mul, add_zero]
      | 1 => change 0 * w 0 + β * w 1 + 0 * w 2 + 0 * w 3 + 0 * w 4 = β * w 1; simp only [zero_mul, zero_add', add_zero]
      | 2 => change 0 * w 0 + 0 * w 1 + β * w 2 + 0 * w 3 + 0 * w 4 = β * w 2; simp only [zero_mul, zero_add', add_zero]
      | 3 => change 0 * w 0 + 0 * w 1 + 0 * w 2 + β * w 3 + 0 * w 4 = β * w 3; simp only [zero_mul, zero_add', add_zero]
      | 4 => change 0 * w 0 + 0 * w 1 + 0 * w 2 + 0 * w 3 + β * w 4 = β * w 4; simp only [zero_mul, zero_add']
    rw [← hdiag]
    simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib, neg_mul, neg_add]
    ac_rfl
  have hm0 : matVec5 M (v 0) = smul5 (α + β) (v 0) := by
    funext i; rw [hact (v 0) i, horth 0 0, horth 1 0, horth 2 0]
    simp only [ite_true, show (1 : Fin 5) ≠ 0 by decide, show (2 : Fin 5) ≠ 0 by decide,
      ite_false, mul_one, mul_zero, zero_mul, sub_zero]
    unfold smul5; rw [right_distrib]
  have hm1 : matVec5 M (v 1) = smul5 (β - μ2) (v 1) := by
    funext i; rw [hact (v 1) i, horth 0 1, horth 1 1, horth 2 1]
    simp only [ite_true, show (0 : Fin 5) ≠ 1 by decide, show (2 : Fin 5) ≠ 1 by decide,
      ite_false, mul_one, mul_zero, zero_mul, zero_sub, sub_zero]
    unfold smul5; rw [sub_mul, OrderedField.sub_eq_add_neg, OrderedField.add_comm]
  have hm2 : matVec5 M (v 2) = smul5 (β - μ3) (v 2) := by
    funext i; rw [hact (v 2) i, horth 0 2, horth 1 2, horth 2 2]
    simp only [ite_true, show (0 : Fin 5) ≠ 2 by decide, show (1 : Fin 5) ≠ 2 by decide,
      ite_false, mul_one, mul_zero, zero_mul, sub_zero, zero_sub]
    unfold smul5; rw [sub_mul, OrderedField.sub_eq_add_neg, OrderedField.add_comm]
  have hm3 : matVec5 M (v 3) = smul5 β (v 3) := by
    funext i; rw [hact (v 3) i, horth 0 3, horth 1 3, horth 2 3]
    simp only [show (0 : Fin 5) ≠ 3 by decide, show (1 : Fin 5) ≠ 3 by decide,
      show (2 : Fin 5) ≠ 3 by decide, ite_false, mul_zero, zero_mul, sub_zero, zero_add']
    rfl
  have hm4 : matVec5 M (v 4) = smul5 β (v 4) := by
    funext i; rw [hact (v 4) i, horth 0 4, horth 1 4, horth 2 4]
    simp only [show (0 : Fin 5) ≠ 4 by decide, show (1 : Fin 5) ≠ 4 by decide,
      show (2 : Fin 5) ≠ 4 by decide, ite_false, mul_zero, zero_mul, sub_zero, zero_add']
    rfl
  -- Define restricted vector w₁ i := if P i then v 0 i else 0
  let w1 : Fin 5 → K := fun i => if P i then v 0 i else 0
  -- Prove M w1 = (α + β) w1 using block structure!
  have hw1_eig : matVec5 M w1 = smul5 (α + β) w1 := by
    funext i
    have hterm : ∀ j : Fin 5, M i j * w1 j = if P i then M i j * v 0 j else 0 := by
      intro j; dsimp only [w1]
      cases hPi : P i <;> cases hPj : P j
      · simp [mul_zero]
      · have hM0 : M i j = 0 := hblock i j (by rw [hPi, hPj]; decide)
        simp [hM0, zero_mul]
      · have hM0 : M i j = 0 := hblock i j (by rw [hPi, hPj]; decide)
        simp [hM0, zero_mul]
      · simp
    unfold matVec5 smul5
    simp only [hterm]
    dsimp only [w1]
    cases hPi : P i
    · simp only [Bool.false_eq_true, ite_false, add_zero, mul_zero]
    · simp only [ite_true]
      exact congrFun hm0 i
  -- Orthogonality of w1 to any eigenvector u with eigenvalue μ < α + β:
  have horth_eig : ∀ (u : Fin 5 → K) (μ : K),
      matVec5 M u = smul5 μ u → μ < α + β → dot5 w1 u = 0 := by
    intro u μ hu hlt
    have h1 : dot5 (matVec5 M w1) u = dot5 w1 (matVec5 M u) :=
      (dot5_matVec5_symm hsymm w1 u).symm
    rw [hw1_eig, hu] at h1
    have hL : dot5 (smul5 (α + β) w1) u = (α + β) * dot5 w1 u := by
      unfold dot5 smul5; simp only [OrderedField.left_distrib]; ac_rfl
    have hR : dot5 w1 (smul5 μ u) = μ * dot5 w1 u := by
      unfold dot5 smul5; simp only [OrderedField.left_distrib]; ac_rfl
    rw [hL, hR] at h1
    have hdiff : ((α + β) - μ) * dot5 w1 u = 0 := by rw [sub_mul, h1, sub_self]
    exact (mul_eq_zero_iff.mp hdiff).resolve_left (ne_of_gt (sub_pos.mpr hlt))
  have hlt1 : β - μ2 < α + β := by
    have h1 : β - μ2 ≤ β := by
      have h := OrderedField.add_le_add_left β (neg_le_neg hμ2)
      rwa [neg_zero, add_zero, ← OrderedField.sub_eq_add_neg] at h
    have h2 : β < α + β := by
      have h := add_lt_add_right β hα; rwa [zero_add'] at h
    exact lt_of_le_of_lt h1 h2
  have hlt2 : β - μ3 < α + β := by
    have h1 : β - μ3 ≤ β := by
      have h := OrderedField.add_le_add_left β (neg_le_neg hμ3)
      rwa [neg_zero, add_zero, ← OrderedField.sub_eq_add_neg] at h
    have h2 : β < α + β := by
      have h := add_lt_add_right β hα; rwa [zero_add'] at h
    exact lt_of_le_of_lt h1 h2
  have hlt3 : β < α + β := by
    have h := add_lt_add_right β hα; rwa [zero_add'] at h
  have hd1 := horth_eig (v 1) (β - μ2) hm1 hlt1
  have hd2 := horth_eig (v 2) (β - μ3) hm2 hlt2
  have hd3 := horth_eig (v 3) β hm3 hlt3
  have hd4 := horth_eig (v 4) β hm4 hlt3
  -- Completeness gives w1 = (dot5 w1 (v 0)) * v 0!
  have hw1_col : ∀ i, w1 i = dot5 w1 (v 0) * v 0 i := by
    intro i
    have hc := hcomplete w1 i
    rw [hd1, hd2, hd3, hd4] at hc
    simpa only [zero_mul, add_zero] using hc
  -- At j with P j = false: 0 = w1 j = dot5 w1 (v 0) * v 0 j ⇒ dot5 w1 (v 0) = 0
  rcases hP_f with ⟨j, hPj⟩
  have hj := hw1_col j
  dsimp only [w1] at hj
  rw [hPj] at hj
  simp only [Bool.false_eq_true, ite_false] at hj
  have hd0 : dot5 w1 (v 0) = 0 :=
    (mul_eq_zero_iff.mp hj.symm).resolve_right (ne_of_gt (hv0_pos j))
  -- At i with P i = true: v 0 i = w1 i = 0 * v 0 i = 0, contradicting v 0 i > 0!
  rcases hP_t with ⟨i, hPi⟩
  have hi := hw1_col i
  dsimp only [w1] at hi
  rw [hPi, hd0, zero_mul] at hi
  simp only [ite_true] at hi
  exact ne_of_gt (hv0_pos i) hi

/-! ## Part 3: Section 3 — Theorem 3.3 Bipartite, Proper Subgraph & Rank-Nullity Bridges -/

/-- **Theorem 3.3 Step 1 — Bipartite Elimination via Weyl's Inequality**:
    If `d_i ≥ 0`, `∑ d_i = S`, `λ₃(A₀) = 0`, and Weyl's inequality gives
    `λ₃(A) ≤ λ₃(A₀) + d_{i₀}` for some `i₀ : Fin 5`, then `λ₃(A) ≤ S < t`. -/
theorem lemma_bipartite_weyl_bound {d : Fin 5 → K} {S l3A0 l3A : K} {i0 : Fin 5}
    (hd0 : ∀ i, 0 ≤ d i) (hsum : d 0 + d 1 + d 2 + d 3 + d 4 = S)
    (hA0 : l3A0 = 0) (hweyl : l3A ≤ l3A0 + d i0) :
    l3A ≤ S := by
  rw [hA0, zero_add'] at hweyl
  have hdi0_le_S : d i0 ≤ S := by
    rw [← hsum]
    have h0 := hd0 0; have h1 := hd0 1; have h2 := hd0 2; have h3 := hd0 3; have h4 := hd0 4
    rcases i0 with ⟨iv, hiv⟩
    match iv with
    | 0 =>
      have h := OrderedField.add_le_add_left (d 0) (add_nonneg (add_nonneg (add_nonneg h1 h2) h3) h4)
      rw [add_zero] at h
      have heq : d 0 + (d 1 + d 2 + d 3 + d 4) = d 0 + d 1 + d 2 + d 3 + d 4 := by ac_rfl
      rwa [heq] at h
    | 1 =>
      have h := OrderedField.add_le_add_left (d 1) (add_nonneg (add_nonneg (add_nonneg h0 h2) h3) h4)
      rw [add_zero] at h
      have heq : d 1 + (d 0 + d 2 + d 3 + d 4) = d 0 + d 1 + d 2 + d 3 + d 4 := by ac_rfl
      rwa [heq] at h
    | 2 =>
      have h := OrderedField.add_le_add_left (d 2) (add_nonneg (add_nonneg (add_nonneg h0 h1) h3) h4)
      rw [add_zero] at h
      have heq : d 2 + (d 0 + d 1 + d 3 + d 4) = d 0 + d 1 + d 2 + d 3 + d 4 := by ac_rfl
      rwa [heq] at h
    | 3 =>
      have h := OrderedField.add_le_add_left (d 3) (add_nonneg (add_nonneg (add_nonneg h0 h1) h2) h4)
      rw [add_zero] at h
      have heq : d 3 + (d 0 + d 1 + d 2 + d 4) = d 0 + d 1 + d 2 + d 3 + d 4 := by ac_rfl
      rwa [heq] at h
    | 4 =>
      have h := OrderedField.add_le_add_left (d 4) (add_nonneg (add_nonneg (add_nonneg h0 h1) h2) h3)
      rw [add_zero] at h
      have heq : d 4 + (d 0 + d 1 + d 2 + d 3) = d 0 + d 1 + d 2 + d 3 + d 4 := by ac_rfl
      rwa [heq] at h
  exact le_trans hweyl hdi0_le_S

/-- Bitwise subgraph test on `10`-bit `5`-vertex graphs: `h ⊆ g`. -/
@[inline] def isSubgraph5 (h g : Nat) : Bool := (h &&& g) == h

/-- **Theorem 3.3 Step 3 — Kernel-Verified Proper Connected Subgraph of `C₅` is `P₅` (`by decide`)**:
    For every `5`-cycle `g ∈ Fin 1024`, EVERY connected proper spanning subgraph `h ⊊ ḡ`
    is isomorphic to the `5`-vertex path `P₅`! -/
theorem graph5_proper_connected_subgraph_of_C5_is_P5 :
    ∀ g h : Fin 1024,
      isC5 g.val = true →
      isSubgraph5 h.val (complement5 g.val) = true →
      h.val ≠ complement5 g.val →
      isConnected5 h.val = true →
      isP5 h.val = true := by
  have hall : allPow2 (fun g =>
      !(isC5 g) ||
      allPow2 (fun h =>
        !(isSubgraph5 h (complement5 g) && (h != complement5 g) && isConnected5 h) || isP5 h) 10 0)
      10 0 = true := by
    decide
  intro g h hg hsub hne hconn
  have h1 := allPow2_sound _ 10 0 g.val hall (Nat.zero_le _) g.isLt
  simp only [hg, Bool.not_true, Bool.false_or] at h1
  have h2 := allPow2_sound _ 10 0 h.val h1 (Nat.zero_le _) h.isLt
  have hneqB : (h.val != complement5 g.val) = true := bne_iff_ne.mpr hne
  simp only [hsub, hneqB, hconn, Bool.and_self, Bool.not_true, Bool.false_or] at h2
  exact h2

/-- **Theorem 3.3 Step 3 — Exact `P₅` Kernel Dimension `≤ 1` (Back-Substitution)**:
    For any `5 × 5` matrix `N` supported on the path `P₅` with strictly positive edges
    `N 0 1 = m₀ > 0`, `N 1 2 = m₁ > 0`, `N 2 3 = m₂ > 0`, `N 3 4 = m₃ > 0`
    (and all non-`P₅` off-diagonal entries `0`), ANY two nullvectors `u, w ∈ ker(N)` satisfy
    `u 0 • w = w 0 • u` (i.e., `dim ker(N) ≤ 1`). -/
theorem lemma_P5_kernel_dim_le_1 {N : Fin 5 → Fin 5 → K} {u w : Fin 5 → K}
    (hm0 : 0 < N 0 1) (hm1 : 0 < N 1 2) (hm2 : 0 < N 2 3) (hm3 : 0 < N 3 4)
    (h02 : N 0 2 = 0) (h03 : N 0 3 = 0) (h04 : N 0 4 = 0)
    (h13 : N 1 3 = 0) (h14 : N 1 4 = 0) (h24 : N 2 4 = 0)
    (h20 : N 2 0 = 0) (h30 : N 3 0 = 0) (h31 : N 3 1 = 0)
    (hu : matVec5 N u = (fun _ => 0)) (hw : matVec5 N w = (fun _ => 0)) :
    ∀ i : Fin 5, u 0 * w i = w 0 * u i := by
  have hstep : ∀ (x : Fin 5 → K), matVec5 N x = (fun _ => 0) →
      N 0 1 * x 1 = -(N 0 0 * x 0) ∧
      N 1 2 * x 2 = -(N 1 0 * x 0 + N 1 1 * x 1) ∧
      N 2 3 * x 3 = -(N 2 1 * x 1 + N 2 2 * x 2) ∧
      N 3 4 * x 4 = -(N 3 2 * x 2 + N 3 3 * x 3) := by
    intro x hx
    have r0 := congrFun hx 0; have r1 := congrFun hx 1
    have r2 := congrFun hx 2; have r3 := congrFun hx 3
    unfold matVec5 at r0 r1 r2 r3
    rw [h02, h03, h04] at r0; simp only [zero_mul, add_zero] at r0
    rw [h13, h14] at r1; simp only [zero_mul, add_zero] at r1
    rw [h20, h24] at r2; simp only [zero_mul, zero_add', add_zero] at r2
    rw [h30, h31] at r3; simp only [zero_mul, zero_add'] at r3
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (neg_eq_of_add_eq_zero r0).symm
    · exact (neg_eq_of_add_eq_zero r1).symm
    · exact (neg_eq_of_add_eq_zero r2).symm
    · exact (neg_eq_of_add_eq_zero r3).symm
  have ⟨hu1, hu2, hu3, hu4⟩ := hstep u hu
  have ⟨hw1, hw2, hw3, hw4⟩ := hstep w hw
  have hcancel : ∀ {c a b : K}, 0 < c → c * a = c * b → a = b := by
    intro c a b hc heq
    have h := congrArg (inv c * ·) heq
    rwa [← OrderedField.mul_assoc, ← OrderedField.mul_assoc, inv_mul_cancel (ne_of_gt hc),
         one_mul', one_mul'] at h
  have e0 : u 0 * w 0 = w 0 * u 0 := OrderedField.mul_comm _ _
  have e1 : u 0 * w 1 = w 0 * u 1 := by
    apply hcancel hm0
    calc N 0 1 * (u 0 * w 1) = u 0 * (N 0 1 * w 1) := by ac_rfl
      _ = u 0 * (-(N 0 0 * w 0)) := by rw [hw1]
      _ = w 0 * (-(N 0 0 * u 0)) := by simp only [mul_neg]; ac_rfl
      _ = w 0 * (N 0 1 * u 1) := by rw [← hu1]
      _ = N 0 1 * (w 0 * u 1) := by ac_rfl
  have e2 : u 0 * w 2 = w 0 * u 2 := by
    apply hcancel hm1
    calc N 1 2 * (u 0 * w 2) = u 0 * (N 1 2 * w 2) := by ac_rfl
      _ = u 0 * (-(N 1 0 * w 0 + N 1 1 * w 1)) := by rw [hw2]
      _ = -(N 1 0 * (u 0 * w 0) + N 1 1 * (u 0 * w 1)) := by
            rw [mul_neg, OrderedField.left_distrib]; congr 1; congr 1 <;> ac_rfl
      _ = -(N 1 0 * (w 0 * u 0) + N 1 1 * (w 0 * u 1)) := by rw [e0, e1]
      _ = w 0 * (-(N 1 0 * u 0 + N 1 1 * u 1)) := by
            rw [mul_neg, OrderedField.left_distrib]; congr 1; congr 1 <;> ac_rfl
      _ = w 0 * (N 1 2 * u 2) := by rw [← hu2]
      _ = N 1 2 * (w 0 * u 2) := by ac_rfl
  have e3 : u 0 * w 3 = w 0 * u 3 := by
    apply hcancel hm2
    calc N 2 3 * (u 0 * w 3) = u 0 * (N 2 3 * w 3) := by ac_rfl
      _ = u 0 * (-(N 2 1 * w 1 + N 2 2 * w 2)) := by rw [hw3]
      _ = -(N 2 1 * (u 0 * w 1) + N 2 2 * (u 0 * w 2)) := by
            rw [mul_neg, OrderedField.left_distrib]; congr 1; congr 1 <;> ac_rfl
      _ = -(N 2 1 * (w 0 * u 1) + N 2 2 * (w 0 * u 2)) := by rw [e1, e2]
      _ = w 0 * (-(N 2 1 * u 1 + N 2 2 * u 2)) := by
            rw [mul_neg, OrderedField.left_distrib]; congr 1; congr 1 <;> ac_rfl
      _ = w 0 * (N 2 3 * u 3) := by rw [← hu3]
      _ = N 2 3 * (w 0 * u 3) := by ac_rfl
  have e4 : u 0 * w 4 = w 0 * u 4 := by
    apply hcancel hm3
    calc N 3 4 * (u 0 * w 4) = u 0 * (N 3 4 * w 4) := by ac_rfl
      _ = u 0 * (-(N 3 2 * w 2 + N 3 3 * w 3)) := by rw [hw4]
      _ = -(N 3 2 * (u 0 * w 2) + N 3 3 * (u 0 * w 3)) := by
            rw [mul_neg, OrderedField.left_distrib]; congr 1; congr 1 <;> ac_rfl
      _ = -(N 3 2 * (w 0 * u 2) + N 3 3 * (w 0 * u 3)) := by rw [e2, e3]
      _ = w 0 * (-(N 3 2 * u 2 + N 3 3 * u 3)) := by
            rw [mul_neg, OrderedField.left_distrib]; congr 1; congr 1 <;> ac_rfl
      _ = w 0 * (N 3 4 * u 4) := by rw [← hu4]
      _ = N 3 4 * (w 0 * u 4) := by ac_rfl
  intro ⟨iv, hiv⟩
  match iv with
  | 0 => exact e0
  | 1 => exact e1
  | 2 => exact e2
  | 3 => exact e3
  | 4 => exact e4

/-- **Theorem 3.3 Step 3 Corollary — `P₅` Contradicts Two Orthonormal Nullvectors `v₄, v₅`**:
    Eliminates both the House graph (`G(M) = P₅`) and proper spanning trees of `C₅`! -/
theorem lemma_P5_contradicts_two_orth_nullvecs {N : Fin 5 → Fin 5 → K} {v4 v5 : Fin 5 → K}
    (hm0 : 0 < N 0 1) (hm1 : 0 < N 1 2) (hm2 : 0 < N 2 3) (hm3 : 0 < N 3 4)
    (h02 : N 0 2 = 0) (h03 : N 0 3 = 0) (h04 : N 0 4 = 0)
    (h13 : N 1 3 = 0) (h14 : N 1 4 = 0) (h24 : N 2 4 = 0)
    (h20 : N 2 0 = 0) (h30 : N 3 0 = 0) (h31 : N 3 1 = 0)
    (hv4 : matVec5 N v4 = (fun _ => 0)) (hv5 : matVec5 N v5 = (fun _ => 0))
    (hn4 : dot5 v4 v4 = 1) (hn5 : dot5 v5 v5 = 1) (horth : dot5 v4 v5 = 0) :
    False := by
  have hdep := lemma_P5_kernel_dim_le_1 hm0 hm1 hm2 hm3 h02 h03 h04 h13 h14 h24 h20 h30 h31 hv4 hv5
  -- First, v4 0 ≠ 0 (if v4 0 = 0, then by back-substitution with w = v4? No, directly from hdep with v5,
  -- or simply: dot5 (smul5 (v4 0) v5) v5 = v4 0 * 1 = dot5 (smul5 (v5 0) v4) v5 = v5 0 * 0 = 0 ⇒ v4 0 = 0!)
  have hv4_0 : v4 0 = 0 := by
    have h1 : dot5 (fun i => v4 0 * v5 i) v5 = dot5 (fun i => v5 0 * v4 i) v5 := by
      unfold dot5; simp only [hdep]
    have hL : dot5 (fun i => v4 0 * v5 i) v5 = v4 0 * dot5 v5 v5 := by
      unfold dot5; simp only [OrderedField.left_distrib]; ac_rfl
    have hR : dot5 (fun i => v5 0 * v4 i) v5 = v5 0 * dot5 v4 v5 := by
      unfold dot5; simp only [OrderedField.left_distrib]; ac_rfl
    rw [hL, hR, hn5, horth, mul_one, mul_zero] at h1
    exact h1
  -- Similarly v5 0 = 0:
  have hv5_0 : v5 0 = 0 := by
    have h1 : dot5 (fun i => v4 0 * v5 i) v4 = dot5 (fun i => v5 0 * v4 i) v4 := by
      unfold dot5; simp only [hdep]
    have hL : dot5 (fun i => v4 0 * v5 i) v4 = v4 0 * dot5 v5 v4 := by
      unfold dot5; simp only [OrderedField.left_distrib]; ac_rfl
    have hR : dot5 (fun i => v5 0 * v4 i) v4 = v5 0 * dot5 v4 v4 := by
      unfold dot5; simp only [OrderedField.left_distrib]; ac_rfl
    rw [hL, hR, dot5_comm v5 v4, horth, hn4, mul_zero, mul_one] at h1
    exact h1.symm
  -- Now v4 0 = 0 forces v4 = 0 by back-substitution, contradicting dot5 v4 v4 = 1!
  have hv4_zero : ∀ i, v4 i = 0 := by
    have hcancel : ∀ {c a : K}, 0 < c → c * a = 0 → a = 0 := fun hc h =>
      (mul_eq_zero_iff.mp h).resolve_left (ne_of_gt hc)
    have r0 := congrFun hv4 0; have r1 := congrFun hv4 1
    have r2 := congrFun hv4 2; have r3 := congrFun hv4 3
    unfold matVec5 at r0 r1 r2 r3
    rw [hv4_0, h02, h03, h04] at r0; simp only [mul_zero, zero_mul, zero_add', add_zero] at r0
    have z1 : v4 1 = 0 := hcancel hm0 r0
    rw [hv4_0, z1, h13, h14] at r1; simp only [mul_zero, zero_mul, zero_add', add_zero] at r1
    have z2 : v4 2 = 0 := hcancel hm1 r1
    rw [hv4_0, z1, z2, h20, h24] at r2; simp only [mul_zero, zero_mul, zero_add', add_zero] at r2
    have z3 : v4 3 = 0 := hcancel hm2 r2
    rw [hv4_0, z1, z2, z3, h30, h31] at r3; simp only [mul_zero, zero_add', add_zero] at r3
    have z4 : v4 4 = 0 := hcancel hm3 r3
    intro ⟨iv, hiv⟩
    match iv with
    | 0 => exact hv4_0
    | 1 => exact z1
    | 2 => exact z2
    | 3 => exact z3
    | 4 => exact z4
  have h01 : (0 : K) = 1 := by
    rw [← hn4]; unfold dot5; simp only [hv4_zero, mul_zero, add_zero]
  exact one_ne_zero h01.symm

/-- **Theorem 3.3 Step 4 — Exact `C₅` Kernel Dimension `≤ 2` (Back-Substitution)**:
    For any `5 × 5` matrix `N` supported on the `5`-cycle `C₅` with strictly positive edges
    `N 0 1 = m₀ > 0`, `N 1 2 = m₁ > 0`, `N 2 3 = m₂ > 0`, and non-edges
    `N 0 2 = N 0 3 = N 1 3 = N 1 4 = N 2 0 = N 2 4 = 0`, any vector `x ∈ ker(N)` with
    `x 0 = 0` and `x 4 = 0` must be identically zero (`x = 0`)! -/
theorem lemma_C5_kernel_zero_of_04 {N : Fin 5 → Fin 5 → K} {x : Fin 5 → K}
    (hm0 : 0 < N 0 1) (hm1 : 0 < N 1 2) (hm2 : 0 < N 2 3)
    (h02 : N 0 2 = 0) (h03 : N 0 3 = 0)
    (h13 : N 1 3 = 0) (h14 : N 1 4 = 0)
    (h20 : N 2 0 = 0) (h24 : N 2 4 = 0)
    (hx : matVec5 N x = (fun _ => 0)) (hx0 : x 0 = 0) (hx4 : x 4 = 0) :
    ∀ i : Fin 5, x i = 0 := by
  have hcancel : ∀ {c a : K}, 0 < c → c * a = 0 → a = 0 := fun hc h =>
    (mul_eq_zero_iff.mp h).resolve_left (ne_of_gt hc)
  have r0 := congrFun hx 0; have r1 := congrFun hx 1; have r2 := congrFun hx 2
  unfold matVec5 at r0 r1 r2
  rw [hx0, hx4, h02, h03] at r0; simp only [mul_zero, zero_mul, zero_add', add_zero] at r0
  have z1 : x 1 = 0 := hcancel hm0 r0
  rw [hx0, z1, hx4, h13, h14] at r1; simp only [mul_zero, zero_mul, zero_add', add_zero] at r1
  have z2 : x 2 = 0 := hcancel hm1 r1
  rw [hx0, z1, z2, hx4, h20, h24] at r2; simp only [mul_zero, zero_add', add_zero] at r2
  have z3 : x 3 = 0 := hcancel hm2 r2
  intro ⟨iv, hiv⟩
  match iv with
  | 0 => exact hx0
  | 1 => exact z1
  | 2 => exact z2
  | 3 => exact z3
  | 4 => exact hx4

/-- **Theorem 3.3 Step 4 — `C₅` Cannot Have Three Pairwise Orthonormal Nullvectors**:
    Any three vectors `u, w, z ∈ ker(N)` have a nontrivial linear combination with `(0, 4)`-entries
    both `0`, hence `a • u + b • w + c • z = 0` by `lemma_C5_kernel_zero_of_04`, contradicting
    pairwise orthonormality! In particular, for `N = M - β I₅` with `v₄, v₅ ∈ ker(N)`,
    neither `v₂` nor `v₃` can lie in `ker(N)`, forcing `μ₂ > 0`, `μ₃ > 0`, and `λ₂ = λ₃ = t`! -/
theorem lemma_C5_contradicts_three_orth_nullvecs {N : Fin 5 → Fin 5 → K}
    {u w z : Fin 5 → K}
    (hm0 : 0 < N 0 1) (hm1 : 0 < N 1 2) (hm2 : 0 < N 2 3)
    (h02 : N 0 2 = 0) (h03 : N 0 3 = 0)
    (h13 : N 1 3 = 0) (h14 : N 1 4 = 0)
    (h20 : N 2 0 = 0) (h24 : N 2 4 = 0)
    (hu : matVec5 N u = (fun _ => 0)) (hw : matVec5 N w = (fun _ => 0))
    (hz : matVec5 N z = (fun _ => 0))
    (hnu : dot5 u u = 1) (hnw : dot5 w w = 1) (hnz : dot5 z z = 1)
    (huw : dot5 u w = 0) (huz : dot5 u z = 0) (hwz : dot5 w z = 0) :
    False := by
  -- Construct a nontrivial linear combination `a • u + b • w + c • z` vanishing at indices 0 and 4:
  let a : K := w 0 * z 4 - w 4 * z 0
  let b : K := z 0 * u 4 - z 4 * u 0
  let c : K := u 0 * w 4 - u 4 * w 0
  have hlin_kill : ∀ (a' b' c' : K),
      a' * u 0 + b' * w 0 + c' * z 0 = 0 →
      a' * u 4 + b' * w 4 + c' * z 4 = 0 →
      a' = 0 ∧ b' = 0 ∧ c' = 0 := by
    intro a' b' c' h0 h4
    let comb : Fin 5 → K := fun i => a' * u i + b' * w i + c' * z i
    have hcomb_ker : matVec5 N comb = (fun _ => 0) := by
      have h1 : comb = add5 (add5 (smul5 a' u) (smul5 b' w)) (smul5 c' z) := rfl
      rw [h1, matVec5_add, matVec5_add, matVec5_smul, matVec5_smul, matVec5_smul, hu, hw, hz]
      funext i; unfold add5 smul5; simp only [mul_zero, add_zero]
    have hcomb0 : ∀ i, comb i = 0 :=
      lemma_C5_kernel_zero_of_04 hm0 hm1 hm2 h02 h03 h13 h14 h20 h24 hcomb_ker h0 h4
    have hdu : dot5 comb u = 0 := by unfold dot5; simp only [hcomb0, zero_mul, add_zero]
    have hdw : dot5 comb w = 0 := by unfold dot5; simp only [hcomb0, zero_mul, add_zero]
    have hdz : dot5 comb z = 0 := by unfold dot5; simp only [hcomb0, zero_mul, add_zero]
    have hdu' : dot5 comb u = a' * dot5 u u + b' * dot5 w u + c' * dot5 z u := by
      dsimp only [comb]; unfold dot5; simp only [OrderedField.left_distrib, right_distrib]; ac_rfl
    have hdw' : dot5 comb w = a' * dot5 u w + b' * dot5 w w + c' * dot5 z w := by
      dsimp only [comb]; unfold dot5; simp only [OrderedField.left_distrib, right_distrib]; ac_rfl
    have hdz' : dot5 comb z = a' * dot5 u z + b' * dot5 w z + c' * dot5 z z := by
      dsimp only [comb]; unfold dot5; simp only [OrderedField.left_distrib, right_distrib]; ac_rfl
    rw [hdu', hnu, dot5_comm w u, huw, dot5_comm z u, huz] at hdu
    rw [hdw', huw, hnw, dot5_comm z w, hwz] at hdw
    rw [hdz', huz, hwz, hnz] at hdz
    simp only [mul_one, mul_zero, add_zero, zero_add'] at hdu hdw hdz
    exact ⟨hdu, hdw, hdz⟩
  -- Check Cramer combination (a, b, c):
  have ha0 : a * u 0 + b * w 0 + c * z 0 = 0 := by
    dsimp only [a, b, c]
    simp only [OrderedField.sub_eq_add_neg, right_distrib, neg_mul]
    calc w 0 * z 4 * u 0 + -(w 4 * z 0 * u 0) +
          (z 0 * u 4 * w 0 + -(z 4 * u 0 * w 0)) +
          (u 0 * w 4 * z 0 + -(u 4 * w 0 * z 0))
        = (w 0 * z 4 * u 0 + -(w 0 * z 4 * u 0)) +
          (u 0 * w 4 * z 0 + -(u 0 * w 4 * z 0)) +
          (z 0 * u 4 * w 0 + -(z 0 * u 4 * w 0)) := by ac_rfl
      _ = 0 := by simp only [add_neg_cancel', add_zero]
  have ha4 : a * u 4 + b * w 4 + c * z 4 = 0 := by
    dsimp only [a, b, c]
    simp only [OrderedField.sub_eq_add_neg, right_distrib, neg_mul]
    calc w 0 * z 4 * u 4 + -(w 4 * z 0 * u 4) +
          (z 0 * u 4 * w 4 + -(z 4 * u 0 * w 4)) +
          (u 0 * w 4 * z 4 + -(u 4 * w 0 * z 4))
        = (w 0 * z 4 * u 4 + -(w 0 * z 4 * u 4)) +
          (z 0 * u 4 * w 4 + -(z 0 * u 4 * w 4)) +
          (u 0 * w 4 * z 4 + -(u 0 * w 4 * z 4)) := by ac_rfl
      _ = 0 := by simp only [add_neg_cancel', add_zero]
  have ⟨ha_z, hb_z, hc_z⟩ := hlin_kill a b c ha0 ha4
  -- Now all 2×2 minors of ((u 0, u 4), (w 0, w 4), (z 0, z 4)) vanish!
  -- Case 1: u 0 ≠ 0 ⇒ w 0 • u + (-u 0) • w vanishes at 0 and 4 (since c = u 0 w 4 - u 4 w 0 = 0)!
  by_cases hu0 : u 0 = 0
  · by_cases hu4 : u 4 = 0
    · have hu_all := lemma_C5_kernel_zero_of_04 hm0 hm1 hm2 h02 h03 h13 h14 h20 h24 hu hu0 hu4
      have h01 : (0 : K) = 1 := by rw [← hnu]; unfold dot5; simp only [hu_all, mul_zero, add_zero]
      exact one_ne_zero h01.symm
    · -- u 0 = 0, u 4 ≠ 0: from c = -u 4 * w 0 = 0 ⇒ w 0 = 0! Then w 4 • u - u 4 • w vanishes at 0 and 4!
      have hw0 : w 0 = 0 := by
        dsimp only [c] at hc_z; rw [hu0, zero_mul, zero_sub] at hc_z
        have h1 : u 4 * w 0 = 0 := by
          have h := congrArg (fun x => -x) hc_z; rwa [neg_neg, neg_zero] at h
        exact (mul_eq_zero_iff.mp h1).resolve_left hu4
      have ⟨_, h_neg_u4, _⟩ := hlin_kill (w 4) (-u 4) 0
        (by rw [hu0, hw0]; simp only [mul_zero, zero_mul, add_zero])
        (by rw [zero_mul, add_zero, neg_mul, OrderedField.mul_comm (w 4) (u 4), add_neg_cancel'])
      have hu4_z : u 4 = 0 := by
        have h := congrArg (fun x => -x) h_neg_u4; rwa [neg_neg, neg_zero] at h
      exact hu4 hu4_z
  · -- u 0 ≠ 0: w 0 • u + (-u 0) • w vanishes at 0 and 4 (since c = u 0 * w 4 - u 4 * w 0 = 0)!
    have h4_eq : w 0 * u 4 + (-u 0) * w 4 + 0 * z 4 = 0 := by
      rw [zero_mul, add_zero, neg_mul]
      have h1 : u 0 * w 4 = u 4 * w 0 := by
        have h := congrArg (· + u 4 * w 0) hc_z; rwa [sub_add_cancel, zero_add'] at h
      rw [h1, OrderedField.mul_comm (w 0) (u 4), add_neg_cancel']
    have ⟨_, h_neg_u0, _⟩ := hlin_kill (w 0) (-u 0) 0
      (by rw [zero_mul, add_zero, neg_mul, OrderedField.mul_comm (w 0) (u 0), add_neg_cancel'])
      h4_eq
    have hu0_z : u 0 = 0 := by
      have h := congrArg (fun x => -x) h_neg_u0; rwa [neg_neg, neg_zero] at h
    exact hu0 hu0_z

/-- **Theorem 3.3 Step 4 Corollary — `C₅` Support of `M` Forces `μ₂ > 0` and `μ₃ > 0`**: -/
theorem lemma_C5_forces_mu2_mu3_pos {v : Fin 5 → Fin 5 → K} {α β μ2 μ3 : K}
    (hμ2_nn : 0 ≤ μ2) (hμ3_nn : 0 ≤ μ3)
    (horth : ∀ a b : Fin 5, dot5 (v a) (v b) = if a = b then 1 else 0)
    (hm0 : 0 < M_kkt α β μ2 μ3 (v 0) (v 1) (v 2) 0 1)
    (hm1 : 0 < M_kkt α β μ2 μ3 (v 0) (v 1) (v 2) 1 2)
    (hm2 : 0 < M_kkt α β μ2 μ3 (v 0) (v 1) (v 2) 2 3)
    (h02 : M_kkt α β μ2 μ3 (v 0) (v 1) (v 2) 0 2 = 0)
    (h03 : M_kkt α β μ2 μ3 (v 0) (v 1) (v 2) 0 3 = 0)
    (h13 : M_kkt α β μ2 μ3 (v 0) (v 1) (v 2) 1 3 = 0)
    (h14 : M_kkt α β μ2 μ3 (v 0) (v 1) (v 2) 1 4 = 0)
    (h20 : M_kkt α β μ2 μ3 (v 0) (v 1) (v 2) 2 0 = 0)
    (h24 : M_kkt α β μ2 μ3 (v 0) (v 1) (v 2) 2 4 = 0) :
    0 < μ2 ∧ 0 < μ3 := by
  let M := M_kkt α β μ2 μ3 (v 0) (v 1) (v 2)
  let N : Fin 5 → Fin 5 → K := fun i j => M i j - (if i = j then β else 0)
  have hN_off : ∀ i j, i ≠ j → N i j = M i j := by
    intro i j hij; dsimp only [N]; rw [if_neg hij, sub_zero]
  have hN_act : ∀ w : Fin 5 → K, ∀ i : Fin 5,
      matVec5 N w i =
      α * dot5 (v 0) w * v 0 i - μ2 * dot5 (v 1) w * v 1 i - μ3 * dot5 (v 2) w * v 2 i := by
    intro w i
    have hN_eq : ∀ j : Fin 5, N i j =
        α * (v 0 i * v 0 j) - μ2 * (v 1 i * v 1 j) - μ3 * (v 2 i * v 2 j) :=
      fun j => add_sub_cancel _ _
    unfold matVec5 dot5
    simp only [hN_eq, OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib, neg_mul, neg_add]
    ac_rfl
  have hNv3 : matVec5 N (v 3) = (fun _ => 0) := by
    funext i; rw [hN_act (v 3) i, horth 0 3, horth 1 3, horth 2 3]
    simp only [show (0 : Fin 5) ≠ 3 by decide, show (1 : Fin 5) ≠ 3 by decide,
      show (2 : Fin 5) ≠ 3 by decide, ite_false, mul_zero, zero_mul, sub_zero]
  have hNv4 : matVec5 N (v 4) = (fun _ => 0) := by
    funext i; rw [hN_act (v 4) i, horth 0 4, horth 1 4, horth 2 4]
    simp only [show (0 : Fin 5) ≠ 4 by decide, show (1 : Fin 5) ≠ 4 by decide,
      show (2 : Fin 5) ≠ 4 by decide, ite_false, mul_zero, zero_mul, sub_zero]
  have hm0' : 0 < N 0 1 := by rw [hN_off 0 1 (by decide)]; exact hm0
  have hm1' : 0 < N 1 2 := by rw [hN_off 1 2 (by decide)]; exact hm1
  have hm2' : 0 < N 2 3 := by rw [hN_off 2 3 (by decide)]; exact hm2
  have h02' : N 0 2 = 0 := by rw [hN_off 0 2 (by decide)]; exact h02
  have h03' : N 0 3 = 0 := by rw [hN_off 0 3 (by decide)]; exact h03
  have h13' : N 1 3 = 0 := by rw [hN_off 1 3 (by decide)]; exact h13
  have h14' : N 1 4 = 0 := by rw [hN_off 1 4 (by decide)]; exact h14
  have h20' : N 2 0 = 0 := by rw [hN_off 2 0 (by decide)]; exact h20
  have h24' : N 2 4 = 0 := by rw [hN_off 2 4 (by decide)]; exact h24
  constructor
  · apply (lt_iff_le_not_le _ _).mpr
    refine ⟨hμ2_nn, fun hle => ?_⟩
    have hμ2_z : μ2 = 0 := le_antisymm hle hμ2_nn
    have hNv1 : matVec5 N (v 1) = (fun _ => 0) := by
      funext i; rw [hN_act (v 1) i, horth 0 1, horth 1 1, horth 2 1, hμ2_z]
      simp only [show (0 : Fin 5) ≠ 1 by decide, show (2 : Fin 5) ≠ 1 by decide,
        ite_true, ite_false, mul_zero, zero_mul, sub_zero]
    exact lemma_C5_contradicts_three_orth_nullvecs hm0' hm1' hm2' h02' h03' h13' h14' h20' h24'
      hNv1 hNv3 hNv4 (by rw [horth 1 1, if_pos rfl]) (by rw [horth 3 3, if_pos rfl])
      (by rw [horth 4 4, if_pos rfl]) (by rw [horth 1 3, if_neg (by decide)])
      (by rw [horth 1 4, if_neg (by decide)]) (by rw [horth 3 4, if_neg (by decide)])
  · apply (lt_iff_le_not_le _ _).mpr
    refine ⟨hμ3_nn, fun hle => ?_⟩
    have hμ3_z : μ3 = 0 := le_antisymm hle hμ3_nn
    have hNv2 : matVec5 N (v 2) = (fun _ => 0) := by
      funext i; rw [hN_act (v 2) i, horth 0 2, horth 1 2, horth 2 2, hμ3_z]
      simp only [show (0 : Fin 5) ≠ 2 by decide, show (1 : Fin 5) ≠ 2 by decide,
        ite_true, ite_false, mul_zero, zero_mul, sub_zero]
    exact lemma_C5_contradicts_three_orth_nullvecs hm0' hm1' hm2' h02' h03' h13' h14' h20' h24'
      hNv2 hNv3 hNv4 (by rw [horth 2 2, if_pos rfl]) (by rw [horth 3 3, if_pos rfl])
      (by rw [horth 4 4, if_pos rfl]) (by rw [horth 2 3, if_neg (by decide)])
      (by rw [horth 2 4, if_neg (by decide)]) (by rw [horth 3 4, if_neg (by decide)])

/-! ## Part 4: Section 4 — Pentagram Vector Bridge, Winding Lock, `g_t` Monotonicity & Equality Rigidity -/

/-- **Lemma 4.1 Direct Bridge from KKT Eigenvectors to Pentagram Vectors `p_k`**:
    Given `sα > 0` (`sα² = α`), `s2² = μ2`, `s3² = μ3`, strictly positive Perron eigenvector `v1`,
    `t`-eigenvectors `v2, v3` on `C₅` with edge weights `a_m, a_p > 0` at vertex `k` (diagonal `d`),
    and KKT complementarity `α v1(k) v1(k±1) = μ2 v2(k) v2(k±1) + μ3 v3(k) v3(k±1)`,
    the rescaled vectors `p_j := (s2 * v2(j) / (sα * v1(j)), s3 * v3(j) / (sα * v1(j)))` satisfy:
    1. `⟨p, p_m⟩ = 1` and `⟨p, p_p⟩ = 1`,
    2. `c_m p_m + c_p p_p = (t - d) p` with `c_m = a_m v1_m / v1`, `c_p = a_p v1_p / v1`, `c_m + c_p = 1 - d`,
    3. `‖p‖² = 1 / g_t(d) > 1`. -/
theorem lemma_pentagram_from_kkt_eigenvectors
    {sα s2 s3 α μ2 μ3 t d a_m a_p : K}
    {v1_m v1_0 v1_p v2_m v2_0 v2_p v3_m v3_0 v3_p : K}
    (hsα : 0 < sα) (hα : sα * sα = α) (hμ2 : s2 * s2 = μ2) (hμ3 : s3 * s3 = μ3)
    (hv1m : 0 < v1_m) (hv10 : 0 < v1_0) (hv1p : 0 < v1_p)
    (hdt : d < t) (ht1 : t < 1)
    (heig1 : a_m * v1_m + a_p * v1_p = (1 - d) * v1_0)
    (heig2 : a_m * v2_m + a_p * v2_p = (t - d) * v2_0)
    (heig3 : a_m * v3_m + a_p * v3_p = (t - d) * v3_0)
    (hcomp_m : α * (v1_0 * v1_m) = μ2 * (v2_0 * v2_m) + μ3 * (v3_0 * v3_m))
    (hcomp_p : α * (v1_0 * v1_p) = μ2 * (v2_0 * v2_p) + μ3 * (v3_0 * v3_p)) :
    let p_m : K × K := (s2 * v2_m / (sα * v1_m), s3 * v3_m / (sα * v1_m))
    let p_0 : K × K := (s2 * v2_0 / (sα * v1_0), s3 * v3_0 / (sα * v1_0))
    let p_p : K × K := (s2 * v2_p / (sα * v1_p), s3 * v3_p / (sα * v1_p))
    let c_m : K := a_m * v1_m / v1_0
    let c_p : K := a_p * v1_p / v1_0
    dot2 p_0 p_m = 1 ∧ dot2 p_0 p_p = 1 ∧
    add2 (smul2 c_m p_m) (smul2 c_p p_p) = smul2 (t - d) p_0 ∧
    c_m + c_p = 1 - d ∧
    normSq2 p_0 = 1 / gtFun t d ∧ 1 < normSq2 p_0 := by
  intro p_m p_0 p_p c_m c_p
  have hsα_ne : sα ≠ 0 := ne_of_gt hsα
  have hv1m_ne : v1_m ≠ 0 := ne_of_gt hv1m
  have hv10_ne : v1_0 ≠ 0 := ne_of_gt hv10
  have hv1p_ne : v1_p ≠ 0 := ne_of_gt hv1p
  have hd_m_ne : sα * v1_m ≠ 0 := mul_ne_zero hsα_ne hv1m_ne
  have hd_0_ne : sα * v1_0 ≠ 0 := mul_ne_zero hsα_ne hv10_ne
  have hd_p_ne : sα * v1_p ≠ 0 := mul_ne_zero hsα_ne hv1p_ne
  have hdot_m : dot2 p_0 p_m = 1 := by
    dsimp only [p_0, p_m]; unfold dot2
    rw [div_mul_div _ _ _ _ hd_0_ne hd_m_ne, div_mul_div _ _ _ _ hd_0_ne hd_m_ne, ← add_div]
    have hden : (sα * v1_0) * (sα * v1_m) = α * (v1_0 * v1_m) := by
      calc (sα * v1_0) * (sα * v1_m) = (sα * sα) * (v1_0 * v1_m) := by ac_rfl
        _ = α * (v1_0 * v1_m) := by rw [hα]
    have hnum : (s2 * v2_0) * (s2 * v2_m) + (s3 * v3_0) * (s3 * v3_m) =
        μ2 * (v2_0 * v2_m) + μ3 * (v3_0 * v3_m) := by
      have h1 : (s2 * v2_0) * (s2 * v2_m) = (s2 * s2) * (v2_0 * v2_m) := by ac_rfl
      have h2 : (s3 * v3_0) * (s3 * v3_m) = (s3 * s3) * (v3_0 * v3_m) := by ac_rfl
      rw [h1, h2, hμ2, hμ3]
    rw [hnum, hden, ← hcomp_m]
    exact div_self (by rw [← hden]; exact mul_ne_zero hd_0_ne hd_m_ne)
  have hdot_p : dot2 p_0 p_p = 1 := by
    dsimp only [p_0, p_p]; unfold dot2
    rw [div_mul_div _ _ _ _ hd_0_ne hd_p_ne, div_mul_div _ _ _ _ hd_0_ne hd_p_ne, ← add_div]
    have hden : (sα * v1_0) * (sα * v1_p) = α * (v1_0 * v1_p) := by
      calc (sα * v1_0) * (sα * v1_p) = (sα * sα) * (v1_0 * v1_p) := by ac_rfl
        _ = α * (v1_0 * v1_p) := by rw [hα]
    have hnum : (s2 * v2_0) * (s2 * v2_p) + (s3 * v3_0) * (s3 * v3_p) =
        μ2 * (v2_0 * v2_p) + μ3 * (v3_0 * v3_p) := by
      have h1 : (s2 * v2_0) * (s2 * v2_p) = (s2 * s2) * (v2_0 * v2_p) := by ac_rfl
      have h2 : (s3 * v3_0) * (s3 * v3_p) = (s3 * s3) * (v3_0 * v3_p) := by ac_rfl
      rw [h1, h2, hμ2, hμ3]
    rw [hnum, hden, ← hcomp_p]
    exact div_self (by rw [← hden]; exact mul_ne_zero hd_0_ne hd_p_ne)
  have hsum : c_m + c_p = 1 - d := by
    dsimp only [c_m, c_p]
    rw [← add_div, heig1, mul_div_cancel hv10_ne]
  have hcoord : ∀ (sc w_m w_0 w_p : K),
      a_m * w_m + a_p * w_p = (t - d) * w_0 →
      c_m * (sc * w_m / (sα * v1_m)) + c_p * (sc * w_p / (sα * v1_p)) =
      (t - d) * (sc * w_0 / (sα * v1_0)) := by
    intro sc w_m w_0 w_p hew
    dsimp only [c_m, c_p]
    have ht1' : (a_m * v1_m / v1_0) * (sc * w_m / (sα * v1_m)) =
        (sc * (a_m * w_m)) / (sα * v1_0) := by
      rw [div_mul_div _ _ _ _ hv10_ne hd_m_ne, div_eq_div_iff (mul_ne_zero hv10_ne hd_m_ne) hd_0_ne]
      ac_rfl
    have ht2' : (a_p * v1_p / v1_0) * (sc * w_p / (sα * v1_p)) =
        (sc * (a_p * w_p)) / (sα * v1_0) := by
      rw [div_mul_div _ _ _ _ hv10_ne hd_p_ne, div_eq_div_iff (mul_ne_zero hv10_ne hd_p_ne) hd_0_ne]
      ac_rfl
    rw [ht1', ht2', ← add_div, ← OrderedField.left_distrib, hew, mul_div_assoc]
    congr 1; ac_rfl
  have hrec : add2 (smul2 c_m p_m) (smul2 c_p p_p) = smul2 (t - d) p_0 := by
    unfold add2 smul2; dsimp only [p_m, p_0, p_p]
    exact Prod.ext (hcoord s2 v2_m v2_0 v2_p heig2) (hcoord s3 v3_m v3_0 v3_p heig3)
  have ⟨hnorm, hgt1⟩ := lemma_pentagram_norm hrec hdot_m hdot_p hsum hdt ht1
  exact ⟨hdot_m, hdot_p, hrec, hsum, hnorm, hgt1⟩

/-- **Lemma 4.1 Winding-Number Angle Sum Lock (`∑ φ_k = 2π`)**:
    Given `π > 0`, five angles `φ : Fin 5 → K` with `0 < φ k < π / 2`, and a uniform sign
    `s ∈ {1, -1}` such that `∑_{k=0}^4 (s * φ k) = ofInt K n * (2 * π)` for some integer `n : Int`,
    we MUST have `∑_{k=0}^4 φ k = 2 * π` (since `0 < ∑ φ_k < (5/2) π < 4 π` forces `|n| = 1`). -/
theorem lemma_pentagram_winding_angle_sum_2pi {pi : K} {φ : Fin 5 → K} {s : K} {n : Int}
    (hpi : 0 < pi)
    (hφ_pos : ∀ k, 0 < φ k) (hφ_lt : ∀ k, φ k < pi / ofNat K 2)
    (hs : s = 1 ∨ s = -(1 : K))
    (hwind : s * (φ 0 + φ 1 + φ 2 + φ 3 + φ 4) = ofInt K n * (ofNat K 2 * pi)) :
    φ 0 + φ 1 + φ 2 + φ 3 + φ 4 = ofNat K 2 * pi := by
  let Sφ : K := φ 0 + φ 1 + φ 2 + φ 3 + φ 4
  have hS_pos : 0 < Sφ :=
    add_pos (add_pos (add_pos (add_pos (hφ_pos 0) (hφ_pos 1)) (hφ_pos 2)) (hφ_pos 3)) (hφ_pos 4)
  have hS_lt : Sφ < ofNat K 4 * pi := by
    have h5 : Sφ < ofNat K 5 * (pi / ofNat K 2) := by
      have hsum_lt : Sφ < pi / ofNat K 2 + pi / ofNat K 2 + pi / ofNat K 2 +
          pi / ofNat K 2 + pi / ofNat K 2 :=
        add_lt_add (add_lt_add (add_lt_add (add_lt_add (hφ_lt 0) (hφ_lt 1)) (hφ_lt 2)) (hφ_lt 3)) (hφ_lt 4)
      have h5eq : ofNat K 5 * (pi / ofNat K 2) =
          pi / ofNat K 2 + pi / ofNat K 2 + pi / ofNat K 2 + pi / ofNat K 2 + pi / ofNat K 2 := by
        have h : (ofNat K 5 : K) = 1 + 1 + 1 + 1 + 1 := by
          rw [← ofNat_one, ← ofNat_add, ← ofNat_add, ← ofNat_add, ← ofNat_add]
        rw [h]; simp only [right_distrib, one_mul']
      rwa [h5eq]
    have h5_lt_4 : ofNat K 5 * (pi / ofNat K 2) < ofNat K 4 * pi := by
      rw [mul_div_assoc, div_lt_iff (ofNat_pos (by omega))]
      have hR : ofNat K 4 * pi * ofNat K 2 = ofNat K 8 * pi := by
        calc ofNat K 4 * pi * ofNat K 2 = (ofNat K 4 * ofNat K 2) * pi := by ac_rfl
          _ = ofNat K 8 * pi := by rw [← ofNat_mul]
      rw [hR]
      exact mul_lt_mul_of_pos_right (ofNat_lt_ofNat (by omega)) hpi
    exact lt_trans h5 h5_lt_4
  -- Reduce both signs s = 1 and s = -1 to `Sφ = ofNat K m * (2 * pi)` with `m : Nat`:
  have hpos_int : ∀ m : Nat, Sφ = ofNat K m * (ofNat K 2 * pi) → Sφ = ofNat K 2 * pi := by
    intro m hm
    match m with
    | 0 =>
      rw [ofNat_zero, zero_mul] at hm
      exact absurd hm (ne_of_gt hS_pos)
    | 1 =>
      rwa [ofNat_one, one_mul'] at hm
    | m' + 2 =>
      have hge : ofNat K 4 * pi ≤ ofNat K (m' + 2) * (ofNat K 2 * pi) := by
        have h2 : ofNat K 2 ≤ ofNat K (m' + 2) := ofNat_le_ofNat (by omega)
        have hmul := mul_le_mul_of_nonneg_right h2 (le_of_lt (mul_pos (ofNat_pos (K := K) (n := 2) (by omega)) hpi))
        have hL : ofNat K 2 * (ofNat K 2 * pi) = ofNat K 4 * pi := by
          rw [← OrderedField.mul_assoc, ← ofNat_mul]
        rwa [hL] at hmul
      rw [← hm] at hge
      exact absurd hge (not_le_of_lt hS_lt)
  have h2pi_pos : 0 < ofNat K 2 * pi := mul_pos (ofNat_pos (by omega)) hpi
  rcases hs with rfl | rfl
  · rw [one_mul'] at hwind
    cases n with
    | ofNat m =>
      exact hpos_int m (by simpa [ofInt] using hwind)
    | negSucc m =>
      have hneg : ofInt K (Int.negSucc m) * (ofNat K 2 * pi) < 0 := by
        change -(ofNat K (m + 1)) * (ofNat K 2 * pi) < 0
        rw [neg_mul]
        have hp : 0 < ofNat K (m + 1) * (ofNat K 2 * pi) := mul_pos (ofNat_pos (K := K) (n := m + 1) (by omega)) h2pi_pos
        have h := add_lt_add_right (-(ofNat K (m + 1) * (ofNat K 2 * pi))) hp
        rwa [zero_add', add_neg_cancel'] at h
      rw [← hwind] at hneg
      exact absurd (lt_trans hS_pos hneg) (lt_irrefl 0)
  · rw [neg_mul, one_mul'] at hwind
    have hS_eq : Sφ = -(ofInt K n) * (ofNat K 2 * pi) := by
      have h := congrArg (fun x => -x) hwind
      rwa [neg_neg, ← neg_mul] at h
    cases n with
    | ofNat m =>
      have hle : Sφ ≤ 0 := by
        rw [hS_eq]; change -(ofNat K m) * (ofNat K 2 * pi) ≤ 0
        rw [neg_mul]
        have hnn : 0 ≤ ofNat K m * (ofNat K 2 * pi) := by
          have h := mul_le_mul_of_nonneg_right (ofNat_nonneg (K := K) m) (le_of_lt h2pi_pos)
          rwa [zero_mul] at h
        have h := neg_le_neg hnn; rwa [neg_zero] at h
      exact absurd hle (not_le_of_lt hS_pos)
    | negSucc m =>
      have hpos_m : -(ofInt K (Int.negSucc m)) = ofNat K (m + 1) := by
        change -(-(ofNat K (m + 1))) = ofNat K (m + 1); exact neg_neg _
      rw [hpos_m] at hS_eq
      exact hpos_int (m + 1) hS_eq

/-- **Strict Monotonicity of `g_t(x) = (t - x) / (1 - x)` in `t`**:
    For `x < 1` and `t₁ < t₂`, `g_{t₁}(x) < g_{t₂}(x)` (drives `R(t)` strictly decreasing!). -/
theorem gtFun_strictMono_t {t1 t2 x : K} (hx1 : x < 1) (ht : t1 < t2) :
    gtFun t1 x < gtFun t2 x := by
  unfold gtFun
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  rw [div_lt_iff h1x, div_mul_cancel (ne_of_gt h1x)]
  have h := add_lt_add_right (-x) ht
  simpa only [OrderedField.sub_eq_add_neg] using h

/-- **Strict Anti-Monotonicity of `g_t(x) = (t - x) / (1 - x)` in `x`**:
    For `x₁ < x₂ < t < 1`, `g_t(x₂) < g_t(x₁)`. -/
theorem gtFun_strictAnti_x {t x1 x2 : K} (hx : x1 < x2) (hx2t : x2 < t) (ht1 : t < 1) :
    gtFun t x2 < gtFun t x1 := by
  unfold gtFun
  have h1x1 : 0 < 1 - x1 := sub_pos.mpr (lt_trans (lt_trans hx hx2t) ht1)
  have h1x2 : 0 < 1 - x2 := sub_pos.mpr (lt_trans hx2t ht1)
  rw [div_lt_iff h1x2, div_mul_eq_mul_div, lt_div_iff h1x1]
  -- Goal: (t - x2) * (1 - x1) < (t - x1) * (1 - x2)
  -- Diff = (t - x1)(1 - x2) - (t - x2)(1 - x1) = (1 - t)(x2 - x1) > 0!
  apply sub_pos.mp
  have hid : (t - x1) * (1 - x2) - (t - x2) * (1 - x1) = (1 - t) * (x2 - x1) := by
    simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
      one_mul', mul_one, mul_neg, neg_mul, neg_add, neg_neg]
    calc t + -x1 + (-(t * x2) + x1 * x2) + (-t + x2 + (t * x1 + -(x2 * x1)))
        = (x2 + -x1 + -(t * x2) + t * x1) + (t + -t) + (x1 * x2 + -(x1 * x2)) := by ac_rfl
      _ = x2 + -x1 + -(t * x2) + t * x1 := by simp only [add_neg_cancel', add_zero]
      _ = _ := by ac_rfl
  rw [hid]
  exact mul_pos (sub_pos.mpr ht1) (sub_pos.mpr hx)

/-- **Theorem 1.1 Equality Rigidity of the Diagonal Vector**:
    At equality `t = t*(S)` (`S ∈ (0, 1/2)`), if `Φ` is strictly convex on `Δ_S`,
    takes the constant value `2π` at all five simplex vertices `S e_k`, and satisfies
    `Φ d = 2π`, then `d = simplexVertex S k` for some `k : Fin 5` (i.e., `d` is a cyclic
    shift of `(S, 0, 0, 0, 0)`). -/
theorem theorem_equality_rigidity_diagonal {S pi2 : K} {Φ : (Fin 5 → K) → K}
    (hS : 0 < S)
    (hstrict : ∀ (u v : Fin 5 → K) (α : K),
      (∀ i, 0 ≤ u i) → (u 0 + u 1 + u 2 + u 3 + u 4 = S) →
      (∀ i, 0 ≤ v i) → (v 0 + v 1 + v 2 + v 3 + v 4 = S) →
      u ≠ v → 0 < α → α < 1 →
      Φ (mix5 α u v) < α * Φ u + (1 - α) * Φ v)
    (hvert : ∀ k : Fin 5, Φ (simplexVertex S k) = pi2)
    (d : Fin 5 → K) (hd0 : ∀ i, 0 ≤ d i) (hdsum : d 0 + d 1 + d 2 + d 3 + d 4 = S)
    (heq : Φ d = pi2) :
    ∃ k : Fin 5, d = simplexVertex S k :=
  ((lemma_simplex_vertex_max hS hstrict hvert d hd0 hdsum).2).mp heq

end EndToEndBridges

end Sniep5SharpBound
