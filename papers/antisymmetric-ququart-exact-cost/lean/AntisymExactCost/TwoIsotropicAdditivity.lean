import AntisymExactCost.RatBasic
import AntisymExactCost.MinimumCostLocus
import AntisymExactCost.CoherentTypeCorrection

/-!
# Entanglement of Formation Is Additive for Any Pair of Isotropic States (v1.7.0)

This module formalizes the core algebraic, rearrangement, conditional-fidelity,
formation-additivity, and sharp tracial log-Sobolev tensorization theorems of
*Entanglement of formation is additive for any pair of isotropic states*
(`papers/antisymmetric-ququart-exact-cost/two-isotropic-additivity/two-isotropic-additivity.tex`,
v1.7.0):

1. **Weighted Rearrangement Lemma (Lemma 1)**:
   - Polar-block AM–GM upper bound: from `f_i² ≤ u_i v_i` (`i = 1, 2`) and `w_1, w_2 ≥ 0`,
     `w₁ f₁ + w₂ f₂ ≤ ((w₁ u₁ + w₂ u₂) + (w₁ v₁ + w₂ v₂)) / 2`, hence bounded by the
     maximum of the two positive-semidefinite polar factors.
   - Affine minorant of squared `ℓ²` norm:
     `∑ (x'_k)² - (2 ∑ x_k x'_k - ∑ x_k²) = ∑ (x'_k - x_k)² ≥ 0` (equality at `x' = x`).
   - Weighted 2D marginal objective affine minorant:
     `a₁ ‖M₁'‖₂² + a₂ ‖M₂'‖₂² ≥ 2 (a₁ ⟨M₁, M₁'⟩ + a₂ ⟨M₂, M₂'⟩) - (a₁ ‖M₁‖₂² + a₂ ‖M₂‖₂²)`.
   - Full finite rearrangement inequality on `Fin n` for ANY dimension `n` and ANY bijection
     `π : Fin n → Fin n`: aligning nonincreasing `h` with nonincreasing `x` maximizes
     `∑_k h_k x_{π(k)}`.
   - Exact `(3, 4, 5)` orthogonal rotation identity (`verify_two_isotropic.py`):
     `d_i = (9 λ_i + 16 λ_j) / 25`, `d_j = (16 λ_i + 9 λ_j) / 25` preserves trace
     `d_i + d_j = λ_i + λ_j` and shrinks squared norm with exact gap `288 (λ_i - λ_j)² / 625`.
2. **Two-Factor Isotropic Formation Additivity (Theorem 1)**:
   - Diagonal conditional fidelity identity: for `D_{ab} = s_b c_{ab}` with `p_b = s_b²`,
     `(1 / d₁) ∑_b (∑_a D_{ab})² = ∑_b p_b ((∑_a c_{ab})² / d₁)`.
   - Conditional convex affine lower bound: `∑_b p_b h_b ≥ w₁ (∑_b p_b u_b) + b₁`.
   - Theorem 1 assembly: combining subadditivity `H(a,b) ≥ H(a|b) + H(b|a)`, one-site affine
     lower bounds, and weighted rearrangement yields
     `S(C* C) ≥ (w₁ f₁(C) + b₁) + (w₂ f₂(C) + b₂)`.
3. **Sharp Two-Factor Tracial Log-Sobolev Tensorization (Corollary)**:
   - Weighted energy rearrangement `E(C) ≥ E(D)` for `E(X) = t₁ (1 - f₁(X)) + t₂ (1 - f₂(X))`.
   - Sharp two-factor log-Sobolev tensorization `E(C) ≥ min(t₁ α₁, t₂ α₂) · Δ` from
     entropy subadditivity `Δ ≤ Δ₁ + Δ₂` and one-site inequalities `E_i ≥ α_i Δ_i`.
   - Equality attainment on product states.
-/

namespace AntisymExactCost

open OrderedField

local instance instGrindCommRingTwoIsotropicAdditivity {K : Type} [OrderedField K] :
    Lean.Grind.CommRing K := orderedFieldGrindCommRing

section TwoIsotropicCore

variable {K : Type} [OrderedField K]

private theorem ofNat_two_eq' : ofNat K 2 = (1 : K) + (1 : K) := by
  have : ofNat K (1 + 1) = ofNat K 1 + ofNat K 1 := ofNat_add 1 1
  rw [ofNat_one] at this; exact this

/-! ### 1. Weighted Rearrangement Lemma (Lemma 1) -/

/-- Polar-block AM–GM upper bound for the weighted two-factor isotropic fidelity (Lemma 1):
From `f₁² ≤ u₁ v₁`, `f₂² ≤ u₂ v₂` (`f_i, u_i, v_i ≥ 0`) and `w₁, w₂ ≥ 0`,
`w₁ f₁ + w₂ f₂ ≤ ((w₁ u₁ + w₂ u₂) + (w₁ v₁ + w₂ v₂)) / 2`, so at least one of the two
positive factors achieves at least `w₁ f₁ + w₂ f₂`. -/
theorem two_factor_polar_amgm {w1 w2 f1 f2 u1 u2 v1 v2 : K}
    (hw1 : (0 : K) ≤ w1) (hw2 : (0 : K) ≤ w2)
    (hf1 : (0 : K) ≤ f1) (hf2 : (0 : K) ≤ f2)
    (hu1 : (0 : K) ≤ u1) (hu2 : (0 : K) ≤ u2)
    (hv1 : (0 : K) ≤ v1) (hv2 : (0 : K) ≤ v2)
    (hcs1 : f1 * f1 ≤ u1 * v1) (hcs2 : f2 * f2 ≤ u2 * v2) :
    w1 * f1 + w2 * f2 ≤ ((w1 * u1 + w2 * u2) + (w1 * v1 + w2 * v2)) / ofNat K 2 ∧
    (w1 * f1 + w2 * f2 ≤ w1 * u1 + w2 * u2 ∨
     w1 * f1 + w2 * f2 ≤ w1 * v1 + w2 * v2) := by
  have h1 := polar_block_amgm_single hf1 hu1 hv1 hcs1
  have h2 := polar_block_amgm_single hf2 hu2 hv2 hcs2
  have hw1h := mul_le_mul_of_nonneg_left h1 hw1
  have hw2h := mul_le_mul_of_nonneg_left h2 hw2
  have hsum := add_le_add hw1h hw2h
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by decide : 0 < 2)
  have havg : w1 * f1 + w2 * f2 ≤ ((w1 * u1 + w2 * u2) + (w1 * v1 + w2 * v2)) / ofNat K 2 := by
    rw [le_div_iff h2pos]
    have hl : (w1 * f1 + w2 * f2) * ofNat K 2 = w1 * (ofNat K 2 * f1) + w2 * (ofNat K 2 * f2) := by grind
    have hr : w1 * (u1 + v1) + w2 * (u2 + v2) = (w1 * u1 + w2 * u2) + (w1 * v1 + w2 * v2) := by grind
    rw [hl, ← hr]; exact hsum
  refine ⟨havg, ?_⟩
  cases le_total (w1 * u1 + w2 * u2) (w1 * v1 + w2 * v2) with
  | inl huv =>
    right
    have hle : ((w1 * u1 + w2 * u2) + (w1 * v1 + w2 * v2)) / ofNat K 2 ≤ w1 * v1 + w2 * v2 := by
      rw [div_le_iff h2pos]
      have := add_le_add_right (w1 * v1 + w2 * v2) huv
      have hr : (w1 * v1 + w2 * v2) + (w1 * v1 + w2 * v2) = (w1 * v1 + w2 * v2) * ofNat K 2 := by
        rw [ofNat_two_eq']; grind
      rw [hr] at this; exact this
    exact le_trans havg hle
  | inr hvu =>
    left
    have hle : ((w1 * u1 + w2 * u2) + (w1 * v1 + w2 * v2)) / ofNat K 2 ≤ w1 * u1 + w2 * u2 := by
      rw [div_le_iff h2pos]
      have := add_le_add_left (w1 * u1 + w2 * u2) hvu
      have hr : (w1 * u1 + w2 * u2) + (w1 * u1 + w2 * u2) = (w1 * u1 + w2 * u2) * ofNat K 2 := by
        rw [ofNat_two_eq']; grind
      rw [hr] at this; exact this
    exact le_trans havg hle

/-- Exact affine minorant of the squared `ℓ²` norm (Lemma 1):
`∑ (x'_k)² - (2 ∑ x_k x'_k - ∑ x_k²) = ∑ (x'_k - x_k)² ≥ 0`, with equality at `x' = x`. -/
theorem l2_sq_affine_minorant {n : Nat} (x x' : Fin n → K) :
    fsum n (fun k => x' k * x' k) -
      (ofNat K 2 * fsum n (fun k => x k * x' k) - fsum n (fun k => x k * x k)) =
      fsum n (fun k => (x' k - x k) * (x' k - x k)) ∧
    ofNat K 2 * fsum n (fun k => x k * x' k) - fsum n (fun k => x k * x k) ≤
      fsum n (fun k => x' k * x' k) := by
  have hdiff : fsum n (fun k => x' k * x' k) -
      (ofNat K 2 * fsum n (fun k => x k * x' k) - fsum n (fun k => x k * x k)) =
      fsum n (fun k => (x' k - x k) * (x' k - x k)) := by
    rw [← fsum_mul_left, ← fsum_sub, ← fsum_sub]
    apply fsum_congr; intro k; rw [ofNat_two_eq']; grind
  have hnn : (0 : K) ≤ fsum n (fun k => (x' k - x k) * (x' k - x k)) :=
    fsum_nonneg (fun k => sq_nonneg (x' k - x k))
  refine ⟨hdiff, ?_⟩
  rw [← hdiff] at hnn
  have := add_le_add_right (ofNat K 2 * fsum n (fun k => x k * x' k) - fsum n (fun k => x k * x k)) hnn
  have hl : (0 : K) + (ofNat K 2 * fsum n (fun k => x k * x' k) - fsum n (fun k => x k * x k)) =
      ofNat K 2 * fsum n (fun k => x k * x' k) - fsum n (fun k => x k * x k) := by grind
  have hr : fsum n (fun k => x' k * x' k) -
      (ofNat K 2 * fsum n (fun k => x k * x' k) - fsum n (fun k => x k * x k)) +
      (ofNat K 2 * fsum n (fun k => x k * x' k) - fsum n (fun k => x k * x k)) =
      fsum n (fun k => x' k * x' k) := by grind
  rw [hl, hr] at this; exact this

/-- Weighted two-factor marginal objective affine minorant (Lemma 1):
For `a₁, a₂ ≥ 0` and marginals `M₁, M₁' : Fin n₁ → K`, `M₂, M₂' : Fin n₂ → K`,
`a₁ ‖M₁'‖₂² + a₂ ‖M₂'‖₂² ≥ 2 (a₁ ⟨M₁, M₁'⟩ + a₂ ⟨M₂, M₂'⟩) - (a₁ ‖M₁‖₂² + a₂ ‖M₂‖₂²)`,
with equality at `(M₁', M₂') = (M₁, M₂)`. -/
theorem weighted_marginal_affine_minorant {n1 n2 : Nat} {a1 a2 : K}
    (ha1 : (0 : K) ≤ a1) (ha2 : (0 : K) ≤ a2)
    (M1 M1' : Fin n1 → K) (M2 M2' : Fin n2 → K) :
    ofNat K 2 * (a1 * fsum n1 (fun k => M1 k * M1' k) + a2 * fsum n2 (fun k => M2 k * M2' k)) -
      (a1 * fsum n1 (fun k => M1 k * M1 k) + a2 * fsum n2 (fun k => M2 k * M2 k)) ≤
      a1 * fsum n1 (fun k => M1' k * M1' k) + a2 * fsum n2 (fun k => M2' k * M2' k) := by
  have h1 := mul_le_mul_of_nonneg_left (l2_sq_affine_minorant M1 M1').2 ha1
  have h2 := mul_le_mul_of_nonneg_left (l2_sq_affine_minorant M2 M2').2 ha2
  have hsum := add_le_add h1 h2
  have heq : a1 * (ofNat K 2 * fsum n1 (fun k => M1 k * M1' k) - fsum n1 (fun k => M1 k * M1 k)) +
      a2 * (ofNat K 2 * fsum n2 (fun k => M2 k * M2' k) - fsum n2 (fun k => M2 k * M2 k)) =
      ofNat K 2 * (a1 * fsum n1 (fun k => M1 k * M1' k) + a2 * fsum n2 (fun k => M2 k * M2' k)) -
      (a1 * fsum n1 (fun k => M1 k * M1 k) + a2 * fsum n2 (fun k => M2 k * M2 k)) := by grind
  rw [heq] at hsum; exact hsum

/-- Elementary 2-element rearrangement swap gain:
If `h₁ ≥ h₂` and `x₁ ≥ x₂`, then `h₁ x₂ + h₂ x₁ ≤ h₁ x₁ + h₂ x₂`. -/
theorem rearrangement_swap_gain {h1 h2 x1 x2 : K} (hh : h2 ≤ h1) (hx : x2 ≤ x1) :
    h1 * x2 + h2 * x1 ≤ h1 * x1 + h2 * x2 := by
  have hdh : (0 : K) ≤ h1 - h2 := by
    have := of_sub_le_sub_right h2 hh
    have h0 : h2 - h2 = (0 : K) := by grind
    rw [h0] at this; exact this
  have hdx : (0 : K) ≤ x1 - x2 := by
    have := of_sub_le_sub_right x2 hx
    have h0 : x2 - x2 = (0 : K) := by grind
    rw [h0] at this; exact this
  have hmul := of_mul_nonneg hdh hdx
  have := add_le_add_left (h1 * x2 + h2 * x1) hmul
  have hl : h1 * x2 + h2 * x1 + (0 : K) = h1 * x2 + h2 * x1 := by grind
  have hr : h1 * x2 + h2 * x1 + (h1 - h2) * (x1 - x2) = h1 * x1 + h2 * x2 := by grind
  rw [hl, hr] at this; exact this

/-- Helper: updating a single index `j : Fin n` in `fsum` changes the sum by `v - f j`. -/
private theorem fsum_update_diff {n : Nat} (f : Fin n → K) (j : Fin n) (v : K) :
    fsum n (fun k => if k = j then v else f k) = fsum n f + (v - f j) := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    simp only [fsum]
    cases j using Fin.lastCases with
    | last =>
      rw [if_pos rfl]
      have hinit : (fun i : Fin m => if i.castSucc = Fin.last m then v else f i.castSucc) =
          (fun i : Fin m => f i.castSucc) := by
        funext i
        have hne : i.castSucc ≠ Fin.last m := Fin.ne_of_lt (Fin.castSucc_lt_last i)
        rw [if_neg hne]
      rw [hinit]; grind
    | cast j' =>
      have hne_last : Fin.last m ≠ j'.castSucc := (Fin.ne_of_lt (Fin.castSucc_lt_last j')).symm
      rw [if_neg hne_last]
      have hinit : (fun i : Fin m => if i.castSucc = j'.castSucc then v else f i.castSucc) =
          (fun i : Fin m => if i = j' then v else f i.castSucc) := by
        funext i
        by_cases hij : i = j'
        · subst hij; rw [if_pos rfl, if_pos rfl]
        · have hne : i.castSucc ≠ j'.castSucc := fun h => hij (Fin.castSucc_inj.mp h)
          rw [if_neg hne, if_neg hij]
      rw [hinit, ih (fun i => f i.castSucc) j']; grind

/-- Full finite rearrangement inequality on `Fin n` (Lemma 1):
For ANY `n : Nat`, any nonincreasing sequences `h, x : Fin n → K`, and any bijection
`(π, πinv)` on `Fin n`, aligning `h` with `x` in the same order maximizes the inner product:
`∑_k h_k x_{π(k)} ≤ ∑_k h_k x_k`. -/
theorem rearrangement_inequality_fin :
    ∀ {n : Nat} (h x : Fin n → K) (π πinv : Fin n → Fin n),
      (∀ i, π (πinv i) = i) →
      (∀ i, πinv (π i) = i) →
      (∀ i j : Fin n, i.val ≤ j.val → h j ≤ h i) →
      (∀ i j : Fin n, i.val ≤ j.val → x j ≤ x i) →
      fsum n (fun k => h k * x (π k)) ≤ fsum n (fun k => h k * x k) := by
  intro n
  induction n with
  | zero =>
    intro h x π πinv _ _ _ _
    simp [fsum]; exact le_refl _
  | succ m ih =>
    intro h x π πinv hright hleft hh hx
    let L : Fin (m + 1) := Fin.last m
    let jL : Fin (m + 1) := πinv L
    have hπjL : π jL = L := hright L
    -- Define swapped bijection π' fixing L: π' L = L, π' jL = π L
    let π' : Fin (m + 1) → Fin (m + 1) := fun k =>
      if k = L then L else if k = jL then π L else π k
    let πinv' : Fin (m + 1) → Fin (m + 1) := fun k =>
      if k = L then L else if k = π L then jL else πinv k
    -- Step 1: swapping L and jL does not decrease the sum
    have hswap : fsum (m + 1) (fun k => h k * x (π k)) ≤ fsum (m + 1) (fun k => h k * x (π' k)) := by
      by_cases hjL : jL = L
      · have hπL : π L = L := by simpa [hjL] using hπjL
        have hπeq : π' = π := by
          funext k; dsimp only [π']
          by_cases hkL : k = L
          · rw [if_pos hkL, hkL, hπL]
          · rw [if_neg hkL, if_neg (by rw [hjL]; exact hkL)]
        rw [hπeq]; exact le_refl _
      · have hjL_lt : jL.val < m := by
          have hle : jL.val ≤ m := Nat.le_of_lt_succ jL.isLt
          have hne : jL.val ≠ m := fun heq => hjL (Fin.ext heq)
          omega
        let jL' : Fin m := ⟨jL.val, hjL_lt⟩
        have hjL_eq : jL = jL'.castSucc := Fin.ext rfl
        simp only [fsum]
        have hπ'L : π' L = L := by dsimp only [π']; rw [if_pos rfl]
        have hL_def : Fin.last m = L := rfl
        rw [hL_def, hπ'L]
        have hinit_eq : (fun i : Fin m => h i.castSucc * x (π' i.castSucc)) =
            (fun i : Fin m => if i = jL' then h jL'.castSucc * x (π L) else h i.castSucc * x (π i.castSucc)) := by
          funext i
          dsimp only [π']
          have hneL : i.castSucc ≠ L := Fin.ne_of_lt (Fin.castSucc_lt_last i)
          rw [if_neg hneL]
          by_cases hij : i = jL'
          · subst hij; rw [if_pos hjL_eq.symm, if_pos rfl]
          · have hne : i.castSucc ≠ jL := fun h => hij (Fin.castSucc_inj.mp (h.trans hjL_eq))
            rw [if_neg hne, if_neg hij]
        rw [hinit_eq, fsum_update_diff (fun i : Fin m => h i.castSucc * x (π i.castSucc)) jL' (h jL'.castSucc * x (π L))]
        have hπjL' : π jL'.castSucc = L := by rw [← hjL_eq, hπjL]
        rw [hπjL']
        have hgain := rearrangement_swap_gain
          (hh jL'.castSucc L (Nat.le_of_lt hjL_lt))
          (hx (π L) L (Nat.le_of_lt_succ (π L).isLt))
        have := add_le_add_right
          (fsum m (fun i : Fin m => h i.castSucc * x (π i.castSucc)) - h jL'.castSucc * x L) hgain
        have hLhs : h jL'.castSucc * x L + h L * x (π L) +
            (fsum m (fun i : Fin m => h i.castSucc * x (π i.castSucc)) - h jL'.castSucc * x L) =
            fsum m (fun i : Fin m => h i.castSucc * x (π i.castSucc)) + h L * x (π L) := by grind
        have hRhs : h jL'.castSucc * x (π L) + h L * x L +
            (fsum m (fun i : Fin m => h i.castSucc * x (π i.castSucc)) - h jL'.castSucc * x L) =
            (fsum m (fun i : Fin m => h i.castSucc * x (π i.castSucc)) +
              (h jL'.castSucc * x (π L) - h jL'.castSucc * x L)) + h L * x L := by grind
        rw [hLhs, hRhs] at this; exact this
    -- Step 2: π' fixes L, so restrict to Fin m via castSucc and apply IH
    have hπ'_lt : ∀ i : Fin m, (π' i.castSucc).val < m := by
      intro i
      have hne : π' i.castSucc ≠ L := by
        intro heq
        dsimp only [π'] at heq
        rw [if_neg (Fin.ne_of_lt (Fin.castSucc_lt_last i))] at heq
        by_cases hij : i.castSucc = jL
        · rw [if_pos hij] at heq
          have hLeq : L = jL := by
            have := congrArg πinv heq
            rw [hleft L] at this; exact this
          exact Fin.ne_of_lt (Fin.castSucc_lt_last i) (hij.trans hLeq.symm)
        · rw [if_neg hij] at heq
          have := congrArg πinv heq
          rw [hleft i.castSucc] at this
          exact hij this
      have hle : (π' i.castSucc).val ≤ m := Nat.le_of_lt_succ (π' i.castSucc).isLt
      have hne_val : (π' i.castSucc).val ≠ m := fun hv => hne (Fin.ext hv)
      omega
    have hπinv'_lt : ∀ i : Fin m, (πinv' i.castSucc).val < m := by
      intro i
      have hne : πinv' i.castSucc ≠ L := by
        intro heq
        dsimp only [πinv'] at heq
        rw [if_neg (Fin.ne_of_lt (Fin.castSucc_lt_last i))] at heq
        by_cases hiL : i.castSucc = π L
        · rw [if_pos hiL] at heq
          have hπL_eq : π L = L := by simpa [heq] using hπjL
          exact Fin.ne_of_lt (Fin.castSucc_lt_last i) (hiL.trans hπL_eq)
        · rw [if_neg hiL] at heq
          have := congrArg π heq
          rw [hright i.castSucc] at this
          exact hiL this
      have hle : (πinv' i.castSucc).val ≤ m := Nat.le_of_lt_succ (πinv' i.castSucc).isLt
      have hne_val : (πinv' i.castSucc).val ≠ m := fun hv => hne (Fin.ext hv)
      omega
    let σ : Fin m → Fin m := fun i => ⟨(π' i.castSucc).val, hπ'_lt i⟩
    let σinv : Fin m → Fin m := fun i => ⟨(πinv' i.castSucc).val, hπinv'_lt i⟩
    have hσ_cast : ∀ i : Fin m, (σ i).castSucc = π' i.castSucc := fun _ => Fin.ext rfl
    have hσinv_cast : ∀ i : Fin m, (σinv i).castSucc = πinv' i.castSucc := fun _ => Fin.ext rfl
    have hπ'_right : ∀ k, π' (πinv' k) = k := by
      intro k
      dsimp only [π', πinv']
      by_cases hkL : k = L
      · rw [if_pos hkL, if_pos rfl, hkL]
      · rw [if_neg hkL]
        by_cases hkπL : k = π L
        · rw [if_pos hkπL]
          by_cases hjL : jL = L
          · exfalso
            have hπL_eq : π L = L := by simpa [hjL] using hπjL
            exact hkL (hkπL.trans hπL_eq)
          · rw [if_neg hjL, if_pos rfl, hkπL]
        · rw [if_neg hkπL]
          have hneL : πinv k ≠ L := fun h => hkπL (by rw [← hright k, h])
          have hnejL : πinv k ≠ jL := fun h => hkL (by rw [← hright k, h, hπjL])
          rw [if_neg hneL, if_neg hnejL, hright k]
    have hπ'_left : ∀ k, πinv' (π' k) = k := by
      intro k
      dsimp only [π', πinv']
      by_cases hkL : k = L
      · rw [if_pos hkL, if_pos rfl, hkL]
      · rw [if_neg hkL]
        by_cases hkjL : k = jL
        · rw [if_pos hkjL]
          by_cases hπL : π L = L
          · exfalso
            have hjL_eq : jL = L := by
              have := congrArg πinv hπL
              rw [hleft L] at this; exact this.symm
            exact hkL (hkjL.trans hjL_eq)
          · rw [if_neg hπL, if_pos rfl, hkjL]
        · rw [if_neg hkjL]
          have hneL : π k ≠ L := fun h => hkjL (by rw [← hleft k, h])
          have hneπL : π k ≠ π L := fun h => hkL (by rw [← hleft k, h, hleft L])
          rw [if_neg hneL, if_neg hneπL, hleft k]
    have hσ_right : ∀ i : Fin m, σ (σinv i) = i := by
      intro i
      apply Fin.castSucc_inj.mp
      rw [hσ_cast, hσinv_cast, hπ'_right]
    have hσ_left : ∀ i : Fin m, σinv (σ i) = i := by
      intro i
      apply Fin.castSucc_inj.mp
      rw [hσinv_cast, hσ_cast, hπ'_left]
    have hih := ih (fun i => h i.castSucc) (fun i => x i.castSucc) σ σinv hσ_right hσ_left
      (fun i j hij => hh i.castSucc j.castSucc hij)
      (fun i j hij => hx i.castSucc j.castSucc hij)
    have hstep2 : fsum (m + 1) (fun k => h k * x (π' k)) ≤ fsum (m + 1) (fun k => h k * x k) := by
      simp only [fsum]
      have hL_def : Fin.last m = L := rfl
      have hπ'L : π' L = L := by dsimp only [π']; rw [if_pos rfl]
      rw [hL_def, hπ'L]
      have hinit : (fun i : Fin m => h i.castSucc * x (π' i.castSucc)) =
          (fun i : Fin m => h i.castSucc * x (σ i).castSucc) := by
        funext i; rw [hσ_cast]
      rw [hinit]
      exact add_le_add_right (h L * x L) hih
    exact le_trans hswap hstep2

/-- Exact `(3, 4, 5)` orthogonal rotation identity (`verify_two_isotropic.py`, Lemma 1):
Rotating eigenvalues `(li, lj)` by the `(3/5, 4/5)` Givens rotation produces diagonal
entries `d_i = (9 li + 16 lj) / 25`, `d_j = (16 li + 9 lj) / 25` that preserve
the trace `d_i + d_j = li + lj` and strictly shrink the squared norm by
`(288 / 625) (li - lj)² ≥ 0`. -/
theorem rotation_345_identities (li lj : K) :
    let di := (ofNat K 9 * li + ofNat K 16 * lj) / ofNat K 25
    let dj := (ofNat K 16 * li + ofNat K 9 * lj) / ofNat K 25
    di + dj = li + lj ∧
    (li * li + lj * lj) - (di * di + dj * dj) =
      (ofNat K 288 / ofNat K 625) * ((li - lj) * (li - lj)) ∧
    di * di + dj * dj ≤ li * li + lj * lj := by
  dsimp only
  have h25ne : ofNat K 25 ≠ (0 : K) := ne_of_gt (ofNat_pos (by decide : 0 < 25))
  have h625ne : ofNat K 625 ≠ (0 : K) := ne_of_gt (ofNat_pos (by decide : 0 < 625))
  have h625_eq : ofNat K 25 * ofNat K 25 = ofNat K 625 := by rw [← ofNat_mul]
  have htrace : (ofNat K 9 * li + ofNat K 16 * lj) / ofNat K 25 +
      (ofNat K 16 * li + ofNat K 9 * lj) / ofNat K 25 = li + lj := by
    apply of_mul_left_cancel h25ne
    have hL : ofNat K 25 * ((ofNat K 9 * li + ofNat K 16 * lj) / ofNat K 25 +
        (ofNat K 16 * li + ofNat K 9 * lj) / ofNat K 25) =
        (ofNat K 9 * li + ofNat K 16 * lj) / ofNat K 25 * ofNat K 25 +
        (ofNat K 16 * li + ofNat K 9 * lj) / ofNat K 25 * ofNat K 25 := by grind
    rw [hL, div_mul_cancel h25ne, div_mul_cancel h25ne]
    have h916 : ofNat K 9 + ofNat K 16 = ofNat K 25 := by rw [← ofNat_add]
    rw [← h916]; grind
  have hgap : (li * li + lj * lj) -
      (((ofNat K 9 * li + ofNat K 16 * lj) / ofNat K 25) *
       ((ofNat K 9 * li + ofNat K 16 * lj) / ofNat K 25) +
       ((ofNat K 16 * li + ofNat K 9 * lj) / ofNat K 25) *
       ((ofNat K 16 * li + ofNat K 9 * lj) / ofNat K 25)) =
      (ofNat K 288 / ofNat K 625) * ((li - lj) * (li - lj)) := by
    apply of_mul_left_cancel h625ne
    have hL : ofNat K 625 * ((li * li + lj * lj) -
        (((ofNat K 9 * li + ofNat K 16 * lj) / ofNat K 25) *
         ((ofNat K 9 * li + ofNat K 16 * lj) / ofNat K 25) +
         ((ofNat K 16 * li + ofNat K 9 * lj) / ofNat K 25) *
         ((ofNat K 16 * li + ofNat K 9 * lj) / ofNat K 25))) =
        ofNat K 625 * (li * li + lj * lj) -
        (((ofNat K 9 * li + ofNat K 16 * lj) / ofNat K 25 * ofNat K 25) *
         ((ofNat K 9 * li + ofNat K 16 * lj) / ofNat K 25 * ofNat K 25) +
         ((ofNat K 16 * li + ofNat K 9 * lj) / ofNat K 25 * ofNat K 25) *
         ((ofNat K 16 * li + ofNat K 9 * lj) / ofNat K 25 * ofNat K 25)) := by
      rw [← h625_eq]; grind
    have hR : ofNat K 625 * ((ofNat K 288 / ofNat K 625) * ((li - lj) * (li - lj))) =
        (ofNat K 288 / ofNat K 625 * ofNat K 625) * ((li - lj) * (li - lj)) := by grind
    rw [hL, div_mul_cancel h25ne, div_mul_cancel h25ne, hR, div_mul_cancel h625ne]
    have h1 : ofNat K 9 * ofNat K 9 = ofNat K 81 := by rw [← ofNat_mul]
    have h2 : ofNat K 16 * ofNat K 16 = ofNat K 256 := by rw [← ofNat_mul]
    have h3 : ofNat K 9 * ofNat K 16 = ofNat K 144 := by rw [← ofNat_mul]
    have h4 : ofNat K 81 + ofNat K 256 = ofNat K 337 := by rw [← ofNat_add]
    have h5 : ofNat K 337 + ofNat K 288 = ofNat K 625 := by rw [← ofNat_add]
    have h6 : ofNat K 144 + ofNat K 144 = ofNat K 288 := by rw [← ofNat_add]
    have h7 : ofNat K 288 + ofNat K 288 = ofNat K 576 := by rw [← ofNat_add]
    grind
  have hle : ((ofNat K 9 * li + ofNat K 16 * lj) / ofNat K 25) *
      ((ofNat K 9 * li + ofNat K 16 * lj) / ofNat K 25) +
      ((ofNat K 16 * li + ofNat K 9 * lj) / ofNat K 25) *
      ((ofNat K 16 * li + ofNat K 9 * lj) / ofNat K 25) ≤ li * li + lj * lj := by
    have hnn : (0 : K) ≤ (ofNat K 288 / ofNat K 625) * ((li - lj) * (li - lj)) :=
      of_mul_nonneg (le_of_lt (div_pos (ofNat_pos (by decide : 0 < 288))
        (ofNat_pos (by decide : 0 < 625)))) (sq_nonneg (li - lj))
    rw [← hgap] at hnn
    have := add_le_add_right
      (((ofNat K 9 * li + ofNat K 16 * lj) / ofNat K 25) *
       ((ofNat K 9 * li + ofNat K 16 * lj) / ofNat K 25) +
       ((ofNat K 16 * li + ofNat K 9 * lj) / ofNat K 25) *
       ((ofNat K 16 * li + ofNat K 9 * lj) / ofNat K 25)) hnn
    have hl : (0 : K) + (((ofNat K 9 * li + ofNat K 16 * lj) / ofNat K 25) *
        ((ofNat K 9 * li + ofNat K 16 * lj) / ofNat K 25) +
        ((ofNat K 16 * li + ofNat K 9 * lj) / ofNat K 25) *
        ((ofNat K 16 * li + ofNat K 9 * lj) / ofNat K 25)) =
        ((ofNat K 9 * li + ofNat K 16 * lj) / ofNat K 25) *
        ((ofNat K 9 * li + ofNat K 16 * lj) / ofNat K 25) +
        ((ofNat K 16 * li + ofNat K 9 * lj) / ofNat K 25) *
        ((ofNat K 16 * li + ofNat K 9 * lj) / ofNat K 25) := by grind
    have hr : (li * li + lj * lj) -
        (((ofNat K 9 * li + ofNat K 16 * lj) / ofNat K 25) *
         ((ofNat K 9 * li + ofNat K 16 * lj) / ofNat K 25) +
         ((ofNat K 16 * li + ofNat K 9 * lj) / ofNat K 25) *
         ((ofNat K 16 * li + ofNat K 9 * lj) / ofNat K 25)) +
        (((ofNat K 9 * li + ofNat K 16 * lj) / ofNat K 25) *
         ((ofNat K 9 * li + ofNat K 16 * lj) / ofNat K 25) +
         ((ofNat K 16 * li + ofNat K 9 * lj) / ofNat K 25) *
         ((ofNat K 16 * li + ofNat K 9 * lj) / ofNat K 25)) =
        li * li + lj * lj := by grind
    rw [hl, hr] at this; exact this
  exact ⟨htrace, hgap, hle⟩

/-! ### 2. Two-Factor Isotropic Formation Additivity (Theorem 1) -/

/-- Diagonal conditional fidelity identity (Theorem 1):
For a nonnegative matrix `D_{ab} = s_b c_{ab}` with marginal probabilities `p_b = s_b²`,
the first-factor fidelity decomposes as the `p_b`-weighted average of conditional fidelities:
`(1 / d₁) ∑_b (∑_a D_{ab})² = ∑_b p_b ((∑_a c_{ab})² / d₁)`. -/
theorem diagonal_conditional_fidelity_identity {d1 d2 : Nat} (hd1 : 0 < d1)
    (s : Fin d2 → K) (c : Fin d1 → Fin d2 → K) :
    fsum d2 (fun b : Fin d2 =>
      let row := fsum d1 (fun a : Fin d1 => s b * c a b)
      row * row) / ofNat K d1 =
    fsum d2 (fun b : Fin d2 =>
      (s b * s b) *
        ((fsum d1 (fun a : Fin d1 => c a b) * fsum d1 (fun a : Fin d1 => c a b)) / ofNat K d1)) := by
  have hd1_ne : ofNat K d1 ≠ (0 : K) := ne_of_gt (ofNat_pos hd1)
  apply of_mul_left_cancel hd1_ne
  have hL : ofNat K d1 * (fsum d2 (fun b : Fin d2 =>
      let row := fsum d1 (fun a : Fin d1 => s b * c a b)
      row * row) / ofNat K d1) =
      fsum d2 (fun b : Fin d2 =>
        let row := fsum d1 (fun a : Fin d1 => s b * c a b)
        row * row) := by
    have : ofNat K d1 * (fsum d2 (fun b : Fin d2 =>
        let row := fsum d1 (fun a : Fin d1 => s b * c a b)
        row * row) / ofNat K d1) =
        fsum d2 (fun b : Fin d2 =>
          let row := fsum d1 (fun a : Fin d1 => s b * c a b)
          row * row) / ofNat K d1 * ofNat K d1 := by grind
    rw [this, div_mul_cancel hd1_ne]
  rw [hL, ← fsum_mul_left]
  apply fsum_congr; intro b
  dsimp only
  rw [fsum_mul_left d1 (s b) (fun a : Fin d1 => c a b)]
  have hR : ofNat K d1 * ((s b * s b) *
      (fsum d1 (fun a : Fin d1 => c a b) * fsum d1 (fun a : Fin d1 => c a b) / ofNat K d1)) =
      (s b * s b) *
        (fsum d1 (fun a : Fin d1 => c a b) * fsum d1 (fun a : Fin d1 => c a b) / ofNat K d1 * ofNat K d1) := by grind
  rw [hR, div_mul_cancel hd1_ne]; grind

/-- Conditional convex affine lower bound (Theorem 1):
If `p_b ≥ 0`, `∑ p_b = 1`, and each conditional slice satisfies the one-site affine
lower bound `h_b ≥ w₁ u_b + b₁`, then `∑ p_b h_b ≥ w₁ (∑ p_b u_b) + b₁`. -/
theorem two_isotropic_conditional_convex_bound {d2 : Nat} {p h u : Fin d2 → K} {w1 b1 : K}
    (hp_nn : ∀ b, (0 : K) ≤ p b) (hp_sum : fsum d2 p = (1 : K))
    (hslice : ∀ b, w1 * u b + b1 ≤ h b) :
    w1 * fsum d2 (fun b => p b * u b) + b1 ≤ fsum d2 (fun b => p b * h b) :=
  convex_combination_lower_boundary hp_nn hp_sum hslice

/-- Two-factor isotropic formation additivity assembly (Theorem 1):
Combining `S(C* C) = H(a,b)`, subadditivity `H(a,b) ≥ H(a|b) + H(b|a)`, one-site affine
lower bounds `H(a|b) ≥ w₁ f₁(D) + b₁`, `H(b|a) ≥ w₂ f₂(D) + b₂`, and weighted rearrangement
`w₁ f₁(D) + w₂ f₂(D) ≥ w₁ f₁(C) + w₂ f₂(C)` yields
`S(C* C) ≥ (w₁ f₁(C) + b₁) + (w₂ f₂(C) + b₂)`. -/
theorem two_isotropic_formation_additivity
    {S_C H_ab H_a_b H_b_a w1 w2 b1 b2 f1_C f2_C f1_D f2_D : K}
    (hS : S_C = H_ab)
    (hsub : H_a_b + H_b_a ≤ H_ab)
    (h1 : w1 * f1_D + b1 ≤ H_a_b)
    (h2 : w2 * f2_D + b2 ≤ H_b_a)
    (hrearr : w1 * f1_C + w2 * f2_C ≤ w1 * f1_D + w2 * f2_D) :
    (w1 * f1_C + b1) + (w2 * f2_C + b2) ≤ S_C := by
  rw [hS]
  have h12 : (w1 * f1_D + b1) + (w2 * f2_D + b2) ≤ H_a_b + H_b_a := add_le_add h1 h2
  have hrearr' : (w1 * f1_C + b1) + (w2 * f2_C + b2) ≤ (w1 * f1_D + b1) + (w2 * f2_D + b2) := by
    have := add_le_add_right (b1 + b2) hrearr
    have hL : w1 * f1_C + w2 * f2_C + (b1 + b2) = (w1 * f1_C + b1) + (w2 * f2_C + b2) := by grind
    have hR : w1 * f1_D + w2 * f2_D + (b1 + b2) = (w1 * f1_D + b1) + (w2 * f2_D + b2) := by grind
    rw [hL, hR] at this; exact this
  exact le_trans (le_trans hrearr' h12) hsub

/-! ### 3. Sharp Two-Factor Tracial Log-Sobolev Tensorization (Corollary) -/

/-- Weighted energy rearrangement (Corollary):
For `E(X) = t₁ (1 - f₁(X)) + t₂ (1 - f₂(X))`, weighted rearrangement
`t₁ f₁(D) + t₂ f₂(D) ≥ t₁ f₁(C) + t₂ f₂(C)` implies `E(D) ≤ E(C)`. -/
theorem weighted_energy_rearrangement {t1 t2 f1_C f2_C f1_D f2_D : K}
    (hrearr : t1 * f1_C + t2 * f2_C ≤ t1 * f1_D + t2 * f2_D) :
    t1 * ((1 : K) - f1_D) + t2 * ((1 : K) - f2_D) ≤
    t1 * ((1 : K) - f1_C) + t2 * ((1 : K) - f2_C) := by
  have hsub := of_sub_le_sub_left (t1 + t2) hrearr
  have hL : t1 + t2 - (t1 * f1_D + t2 * f2_D) =
      t1 * ((1 : K) - f1_D) + t2 * ((1 : K) - f2_D) := by grind
  have hR : t1 + t2 - (t1 * f1_C + t2 * f2_C) =
      t1 * ((1 : K) - f1_C) + t2 * ((1 : K) - f2_C) := by grind
  rw [hL, hR] at hsub; exact hsub

/-- Minimum of two elements in an `OrderedField K`. -/
noncomputable def minVal (a b : K) : K :=
  @ite K (a ≤ b) (Classical.propDecidable _) a b

theorem minVal_le_left (a b : K) : minVal a b ≤ a := by
  unfold minVal
  by_cases h : a ≤ b
  · rw [if_pos h]; exact le_refl a
  · rw [if_neg h]
    cases le_total a b with
    | inl hab => exact absurd hab h
    | inr hba => exact hba

theorem minVal_le_right (a b : K) : minVal a b ≤ b := by
  unfold minVal
  by_cases h : a ≤ b
  · rw [if_pos h]; exact h
  · rw [if_neg h]; exact le_refl b

theorem minVal_nonneg {a b : K} (ha : (0 : K) ≤ a) (hb : (0 : K) ≤ b) :
    (0 : K) ≤ minVal a b := by
  unfold minVal
  by_cases h : a ≤ b
  · rw [if_pos h]; exact ha
  · rw [if_neg h]; exact hb

/-- Sharp two-factor tracial log-Sobolev tensorization (Corollary):
Given weighted energy `E(C) ≥ E(D) = t₁ E₁ + t₂ E₂` (`t₁, t₂ ≥ 0`), one-site log-Sobolev
inequalities `E₁ ≥ α₁ Δ₁`, `E₂ ≥ α₂ Δ₂` (`α₁, α₂ ≥ 0`, `Δ₁, Δ₂ ≥ 0`), and entropy
subadditivity `Δ ≤ Δ₁ + Δ₂`, we obtain:
`E(C) ≥ min(t₁ α₁, t₂ α₂) · Δ`. -/
theorem two_factor_log_sobolev_tensorization
    {E_C E_D t1 t2 E1 E2 α1 α2 Δ Δ1 Δ2 : K}
    (ht1 : (0 : K) ≤ t1) (ht2 : (0 : K) ≤ t2)
    (hα1 : (0 : K) ≤ α1) (hα2 : (0 : K) ≤ α2)
    (hΔ1 : (0 : K) ≤ Δ1) (hΔ2 : (0 : K) ≤ Δ2)
    (hrearr : E_D ≤ E_C)
    (hE : E_D = t1 * E1 + t2 * E2)
    (hLS1 : α1 * Δ1 ≤ E1) (hLS2 : α2 * Δ2 ≤ E2)
    (hsub : Δ ≤ Δ1 + Δ2) :
    minVal (t1 * α1) (t2 * α2) * Δ ≤ E_C := by
  have hm_nn : (0 : K) ≤ minVal (t1 * α1) (t2 * α2) :=
    minVal_nonneg (of_mul_nonneg ht1 hα1) (of_mul_nonneg ht2 hα2)
  have h1 : minVal (t1 * α1) (t2 * α2) * Δ ≤ minVal (t1 * α1) (t2 * α2) * (Δ1 + Δ2) :=
    mul_le_mul_of_nonneg_left hsub hm_nn
  have h2a : minVal (t1 * α1) (t2 * α2) * Δ1 ≤ (t1 * α1) * Δ1 :=
    mul_le_mul_of_nonneg_right (minVal_le_left _ _) hΔ1
  have h2b : minVal (t1 * α1) (t2 * α2) * Δ2 ≤ (t2 * α2) * Δ2 :=
    mul_le_mul_of_nonneg_right (minVal_le_right _ _) hΔ2
  have h3a : (t1 * α1) * Δ1 ≤ t1 * E1 := by
    have : (t1 * α1) * Δ1 = t1 * (α1 * Δ1) := by grind
    rw [this]; exact mul_le_mul_of_nonneg_left hLS1 ht1
  have h3b : (t2 * α2) * Δ2 ≤ t2 * E2 := by
    have : (t2 * α2) * Δ2 = t2 * (α2 * Δ2) := by grind
    rw [this]; exact mul_le_mul_of_nonneg_left hLS2 ht2
  have hsum : minVal (t1 * α1) (t2 * α2) * (Δ1 + Δ2) ≤ t1 * E1 + t2 * E2 := by
    have hexp : minVal (t1 * α1) (t2 * α2) * (Δ1 + Δ2) =
        minVal (t1 * α1) (t2 * α2) * Δ1 + minVal (t1 * α1) (t2 * α2) * Δ2 := by grind
    rw [hexp]
    exact add_le_add (le_trans h2a h3a) (le_trans h2b h3b)
  rw [← hE] at hsum
  exact le_trans (le_trans h1 hsum) hrearr

/-- Sharpness of the tensorized constant on product states (Corollary):
When `t₁ α₁ ≤ t₂ α₂`, a product state saturating the first factor (`E₁ = α₁ Δ₁`, `E₂ = 0`,
`Δ = Δ₁`) attains equality `t₁ E₁ + t₂ E₂ = min(t₁ α₁, t₂ α₂) · Δ`. -/
theorem two_factor_log_sobolev_sharp_product
    {t1 t2 α1 α2 Δ1 : K} (hle : t1 * α1 ≤ t2 * α2) :
    t1 * (α1 * Δ1) + t2 * (0 : K) = minVal (t1 * α1) (t2 * α2) * Δ1 := by
  unfold minVal
  rw [if_pos hle]; grind

end TwoIsotropicCore

end AntisymExactCost
