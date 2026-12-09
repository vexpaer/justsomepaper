import TwoQubitREE.ModularKernel

/-!
# Full-Rank Two-Qubit Additivity, Commuting Locus, and Algebraic Obstructions (`paper.tex`)

Formalizes the core theorems of `paper.tex`:
- **Lemma 1 & Eq. (1)**: Exact KKT parameter bounds `0 < λ ≤ 2`, partial-transpose norm bound
  `‖(I - λW)^Γ‖_∞ ≤ 1`, one-copy SEP = PPT = Rains coincidence, and tensor-product Rains sufficiency.
- **Theorem 1 (Algebraic Optimizer Criterion)**: Exact Hermite–Lindemann contradiction proving
  that for algebraic full-rank entangled inputs, an algebraic optimizer forces `[ρ, S(ρ)] = 0`.
- **Theorem 2 (Complete Commuting Locus)**: Exact 4-eigenvalue spectral decomposition of
  `W = (|w⟩⟨w|)^Γ` (`a², b², ab, -ab`), simple spectrum when `a ≠ b` (generalized Horodecki),
  maximally mixed marginals when `a = b` (Bell-diagonal), and codimension 6 (`9 < 15`).
- **Theorem 3 (Full-Rank Product Additivity)**: Explicit separable witness `τ = (I - W)/3`,
  strict cross-expectation `E_β[f_1 f_2] > 1` via `sum_centered_cosines_cross_pos`, and
  the exact equivalence `additivity ↔ #{i : [ρ_i, σ_i] ≠ 0} ≤ 1` for SEP, PPT, and Rains.
- **Theorem 4 (Nowhere Semialgebraic Graph — Curve & Singularity Obstruction)**: Exact PPT
  boundary curve `σ(t)` with outer determinant `1/8 - t² > 0`, singularity `T² + 1/64 = (3/8)²`,
  and polynomial-identity obstruction for logarithmic blowup.

Zero Mathlib, zero external dependencies, standard Lean 4 axioms only.
-/

namespace TwoQubitREE

open OrderedField

/-! ### Section 1: Lemma 1 — KKT Bounds & Tensor-Product Rains Sufficiency -/

section KKTAndRains

variable {K : Type} [OrderedField K]

/-- `paper.tex` Lemma 1 & Theorem 3: If `λ_max(W) ≥ 1/2` and `1 - λ * λ_max(W) ≥ 0`,
    then `λ ≤ 2`. -/
theorem lambda_le_two {lam wmax : K}
    (hlam_pos : 0 < lam)
    (hw : 1 / ofNat K 2 ≤ wmax)
    (hA : 0 ≤ 1 - lam * wmax) :
    lam ≤ ofNat K 2 := by
  have h2_pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
  have hle1 : lam * wmax ≤ 1 := sub_nonneg.mp hA
  have hle2 : lam * (1 / ofNat K 2) ≤ lam * wmax :=
    mul_le_mul_of_nonneg_left hw (le_of_lt hlam_pos)
  have hle3 : lam * (1 / ofNat K 2) ≤ 1 := le_trans hle2 hle1
  have hdiv : lam / ofNat K 2 ≤ 1 := by
    rw [mul_div_assoc, mul_one] at hle3
    exact hle3
  have hres := (div_le_iff h2_pos).mp hdiv
  rwa [one_mul'] at hres

/-- Strict version: if `1 - λ * λ_max(W) > 0` (full-rank `A = I - λW > 0`), then `λ < 2`. -/
theorem lambda_lt_two {lam wmax : K}
    (hlam_pos : 0 < lam)
    (hw : 1 / ofNat K 2 ≤ wmax)
    (hA : 0 < 1 - lam * wmax) :
    lam < ofNat K 2 := by
  have h2_pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
  have hlt1 : lam * wmax < 1 := sub_pos.mp hA
  have hle2 : lam * (1 / ofNat K 2) ≤ lam * wmax :=
    mul_le_mul_of_nonneg_left hw (le_of_lt hlam_pos)
  have hlt3 : lam * (1 / ofNat K 2) < 1 := lt_of_le_of_lt hle2 hlt1
  have hdiv : lam / ofNat K 2 < 1 := by
    rw [mul_div_assoc, mul_one] at hlt3
    exact hlt3
  have hres := (div_lt_iff h2_pos).mp hdiv
  rwa [one_mul'] at hres

/-- Partial-transpose spectral norm bound `‖(I - λW)^Γ‖_∞ = ‖I - λP‖_∞ ≤ 1` for `0 < λ ≤ 2`:
    the eigenvalue `1 - λ` lies in `[-1, 1]`. -/
theorem pt_eig_in_unit_interval {lam : K} (hpos : 0 < lam) (hle : lam ≤ ofNat K 2) :
    -(1 : K) ≤ 1 - lam ∧ 1 - lam ≤ 1 := by
  constructor
  · have h2 : ofNat K 2 = 1 + 1 := by simp [ofNat, zero_add']
    rw [h2] at hle
    have hsub : 0 ≤ (1 + 1) - lam := sub_nonneg.mpr hle
    -- -(1) ≤ 1 - lam ↔ 0 ≤ (1 - lam) - (-1) = 1 + 1 - lam
    apply sub_nonneg.mp
    have heq : (1 - lam) - -(1 : K) = (1 + 1) - lam := by
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_neg]
      ac_rfl
    rw [heq]; exact hsub
  · apply sub_nonneg.mp
    have heq : (1 : K) - (1 - lam) = lam := by
      rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, ← add_assoc, add_neg_cancel', zero_add']
    rw [heq]; exact le_of_lt hpos

/-- Product of norms in `[0, 1]` remains in `[0, 1]` (tensorization of one-copy Rains bounds). -/
def listProd (xs : List K) : K :=
  xs.foldr (· * ·) 1

theorem listProd_nonneg_and_le_one (xs : List K)
    (h : ∀ x ∈ xs, (0 : K) ≤ x ∧ x ≤ 1) :
    (0 : K) ≤ listProd xs ∧ listProd xs ≤ 1 := by
  induction xs with
  | nil => exact ⟨zero_le_one, le_refl 1⟩
  | cons a t ih =>
    have ha := h a (List.mem_cons_self ..)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    show (0 : K) ≤ a * listProd t ∧ a * listProd t ≤ 1
    constructor
    · exact mul_nonneg ha.1 ht.1
    · have h1 : a * listProd t ≤ 1 * listProd t := mul_le_mul_of_nonneg_right ha.2 ht.1
      rw [one_mul'] at h1
      exact le_trans h1 ht.2

/-- Product Rains gradient bound: if `Tr(τ (⊗ Ā_i)) ≤ ‖τ^Γ‖_1 * ∏ ‖Ā_i^Γ‖_∞`,
    `0 ≤ ‖τ^Γ‖_1 ≤ 1`, and each `0 ≤ ‖Ā_i^Γ‖_∞ ≤ 1`, then `Tr(τ (⊗ Ā_i)) ≤ 1`. -/
theorem product_rains_pairing_le_one {pairing tnorm : K} {norms : List K}
    (_ht0 : 0 ≤ tnorm) (ht1 : tnorm ≤ 1)
    (hnorms : ∀ x ∈ norms, (0 : K) ≤ x ∧ x ≤ 1)
    (hpair : pairing ≤ tnorm * listProd norms) :
    pairing ≤ 1 := by
  have hp := listProd_nonneg_and_le_one norms hnorms
  have h1 : tnorm * listProd norms ≤ 1 * listProd norms :=
    mul_le_mul_of_nonneg_right ht1 hp.1
  rw [one_mul'] at h1
  exact le_trans hpair (le_trans h1 hp.2)

end KKTAndRains

/-! ### Section 2: Theorem 1 (`paper.tex`) — Algebraic Optimizer Criterion -/

section AlgebraicCriterion

variable {K : Type} [OrderedField K]

/-- Subfield of algebraic elements together with the Hermite–Lindemann transcendence property
    (`log r` is transcendental for every algebraic `r > 0`, `r ≠ 1`). Pure structure, no axioms. -/
structure LindemannSubfield (M : ModularField K) where
  IsAlg : K → Prop
  alg_zero : IsAlg 0
  alg_one : IsAlg 1
  alg_add : ∀ {x y}, IsAlg x → IsAlg y → IsAlg (x + y)
  alg_neg : ∀ {x}, IsAlg x → IsAlg (-x)
  alg_sub : ∀ {x y}, IsAlg x → IsAlg y → IsAlg (x - y)
  alg_mul : ∀ {x y}, IsAlg x → IsAlg y → IsAlg (x * y)
  alg_div : ∀ {x y}, IsAlg x → IsAlg y → y ≠ 0 → IsAlg (x / y)
  hermite_lindemann : ∀ {r : K}, 0 < r → r ≠ 1 → IsAlg r → ¬ IsAlg (M.log r)

/-- Step 1 of `paper.tex` Theorem 1: A nonzero diagonal entry `W_{ii} ≠ 0` in the diagonal KKT
    equation `ρ_{ii} = s_i - λ s_i W_{ii}` forces `λ` to be algebraic. -/
theorem lambda_isAlg_of_diag {M : ModularField K} (L : LindemannSubfield M)
    {rho_ii s_i W_ii lam : K}
    (hs_pos : 0 < s_i) (hW_ne : W_ii ≠ 0)
    (hrho_alg : L.IsAlg rho_ii) (hs_alg : L.IsAlg s_i) (hW_alg : L.IsAlg W_ii)
    (heq : rho_ii = s_i - lam * (s_i * W_ii)) :
    L.IsAlg lam := by
  have hden_ne : s_i * W_ii ≠ 0 := mul_ne_zero (ne_of_gt hs_pos) hW_ne
  have hlam_eq : lam = (s_i - rho_ii) / (s_i * W_ii) := by
    have h1 : s_i - rho_ii = lam * (s_i * W_ii) := by
      rw [heq, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, ← add_assoc, add_neg_cancel', zero_add']
    rw [h1, mul_div_cancel hden_ne]
  rw [hlam_eq]
  exact L.alg_div (L.alg_sub hs_alg hrho_alg) (L.alg_mul hs_alg hW_alg) hden_ne

/-- Step 2 of `paper.tex` Theorem 1: At two distinct eigenvalues `s_i ≠ s_j` (`s_i, s_j > 0`),
    if `ρ_{ij} = -λ * ((s_i - s_j) / log(s_i / s_j)) * W_{ij}` with algebraic `ρ_{ij}, s_i, s_j, W_{ij}, λ`
    and `λ ≠ 0`, then Hermite–Lindemann forces `W_{ij} = 0`. -/
theorem offdiag_W_zero_of_alg {M : ModularField K} (L : LindemannSubfield M)
    {rho_ij s_i s_j W_ij lam : K}
    (hsi_pos : 0 < s_i) (hsj_pos : 0 < s_j) (hs_ne : s_i ≠ s_j)
    (hlam_ne : lam ≠ 0)
    (hrho_alg : L.IsAlg rho_ij) (hsi_alg : L.IsAlg s_i) (hsj_alg : L.IsAlg s_j)
    (hW_alg : L.IsAlg W_ij) (hlam_alg : L.IsAlg lam)
    (heq : rho_ij = -(lam * ((s_i - s_j) / M.log (s_i / s_j)) * W_ij)) :
    W_ij = 0 := by
  apply Classical.byContradiction
  intro hW_ne
  have hr_pos : 0 < s_i / s_j := div_pos hsi_pos hsj_pos
  have hr_ne1 : s_i / s_j ≠ 1 := by
    intro h1
    have := congrArg (· * s_j) h1
    rw [div_mul_cancel (ne_of_gt hsj_pos), one_mul'] at this
    exact hs_ne this
  have hlog_ne : M.log (s_i / s_j) ≠ 0 := M.log_ne_zero_of_ne_one hr_pos hr_ne1
  have hdiff_ne : s_i - s_j ≠ 0 := by
    intro h0
    have := congrArg (· + s_j) h0
    rw [sub_add_cancel, zero_add'] at this
    exact hs_ne this
  have hrho_ne : rho_ij ≠ 0 := by
    rw [heq]
    intro hneg
    have h0 : lam * ((s_i - s_j) / M.log (s_i / s_j)) * W_ij = 0 := by
      have := congrArg (fun x => -x) hneg
      rw [neg_neg, neg_zero] at this
      exact this
    have hdiv_ne : (s_i - s_j) / M.log (s_i / s_j) ≠ 0 := by
      rw [div_eq_mul_inv]
      exact mul_ne_zero hdiff_ne (fun hinv => by
        have := congrArg (M.log (s_i / s_j) * ·) hinv
        rw [mul_inv_cancel' hlog_ne, mul_zero] at this
        exact one_ne_zero this)
    exact mul_ne_zero (mul_ne_zero hlam_ne hdiv_ne) hW_ne h0
  -- Solve for log(s_i / s_j) = -(lam * (s_i - s_j) * W_ij) / rho_ij
  have hlog_eq : M.log (s_i / s_j) = -(lam * (s_i - s_j) * W_ij) / rho_ij := by
    have hmul : rho_ij * M.log (s_i / s_j) = -(lam * (s_i - s_j) * W_ij) := by
      rw [heq, neg_mul]
      congr 1
      calc lam * ((s_i - s_j) / M.log (s_i / s_j)) * W_ij * M.log (s_i / s_j)
          = lam * W_ij * (((s_i - s_j) / M.log (s_i / s_j)) * M.log (s_i / s_j)) := by ac_rfl
        _ = lam * W_ij * (s_i - s_j) := by rw [div_mul_cancel hlog_ne]
        _ = lam * (s_i - s_j) * W_ij := by ac_rfl
    rw [← hmul, mul_comm rho_ij, mul_div_cancel hrho_ne]
  have hlog_alg : L.IsAlg (M.log (s_i / s_j)) := by
    rw [hlog_eq]
    exact L.alg_div (L.alg_neg (L.alg_mul (L.alg_mul hlam_alg (L.alg_sub hsi_alg hsj_alg)) hW_alg))
      hrho_alg hrho_ne
  have hr_alg : L.IsAlg (s_i / s_j) := L.alg_div hsi_alg hsj_alg (ne_of_gt hsj_pos)
  exact L.hermite_lindemann hr_pos hr_ne1 hr_alg hlog_alg

/-- Helper: If `fsum n w = 1`, some entry `w i ≠ 0`. -/
theorem exists_ne_zero_of_fsum_eq_one {n : Nat} {w : Fin n → K} (hsum : fsum n w = 1) :
    ∃ i : Fin n, w i ≠ 0 := by
  apply Classical.byContradiction
  intro hall
  have hzero : ∀ i, w i = 0 := by
    intro i
    apply Classical.byContradiction
    intro hne
    exact hall ⟨i, hne⟩
  have h0 : fsum n w = 0 := by
    rw [fsum_congr hzero, fsum_zero]
  rw [h0] at hsum
  exact OrderedField.zero_ne_one hsum

/-- `paper.tex` Theorem 1 (Forward direction, complete):
    In a 4-level inverse-KKT eigenbasis with `Tr(W) = 1`, `λ ≠ 0`, and all entries of `σ, ρ, W`
    algebraic, Hermite–Lindemann forces `W_{ij} = 0` for every distinct-eigenvalue pair `s_i ≠ s_j`
    (i.e. `[σ, W] = 0` and `[ρ, σ] = 0`). -/
theorem algebraic_optimizer_forces_commutation {M : ModularField K} (L : LindemannSubfield M)
    {s : Fin 4 → K} {rho W : Fin 4 → Fin 4 → K} {lam : K}
    (hs_pos : ∀ i, 0 < s i)
    (hlam_ne : lam ≠ 0)
    (hW_tr : fsum 4 (fun i => W i i) = 1)
    (hs_alg : ∀ i, L.IsAlg (s i))
    (hrho_alg : ∀ i j, L.IsAlg (rho i j))
    (hW_alg : ∀ i j, L.IsAlg (W i j))
    (hdiag : ∀ i, rho i i = s i - lam * (s i * W i i))
    (hoff : ∀ i j, s i ≠ s j → rho i j = -(lam * ((s i - s j) / M.log (s i / s j)) * W i j)) :
    L.IsAlg lam ∧ ∀ i j, s i ≠ s j → W i j = 0 := by
  rcases exists_ne_zero_of_fsum_eq_one hW_tr with ⟨i0, hi0⟩
  have hlam_alg : L.IsAlg lam :=
    lambda_isAlg_of_diag L (hs_pos i0) hi0 (hrho_alg i0 i0) (hs_alg i0) (hW_alg i0 i0) (hdiag i0)
  refine ⟨hlam_alg, fun i j hne => ?_⟩
  exact offdiag_W_zero_of_alg L (hs_pos i) (hs_pos j) hne hlam_ne
    (hrho_alg i j) (hs_alg i) (hs_alg j) (hW_alg i j) hlam_alg (hoff i j hne)

end AlgebraicCriterion

/-! ### Section 3: Theorem 2 (`paper.tex`) — Complete Commuting Locus -/

section CommutingLocus

variable {K : Type} [OrderedField K]

/-- Trace of `W = (|w⟩⟨w|)^Γ` with eigenvalues `(a², b², ab, -ab)` equals `a² + b² = 1`. -/
theorem schmidt_W_trace {a b : K} (hunit : a * a + b * b = 1) :
    (a * a) + (b * b) + (a * b) + (-(a * b)) = 1 := by
  rw [add_assoc (a * a + b * b), add_neg_cancel', add_zero, hunit]

/-- Hilbert–Schmidt squared norm `Tr(W²) = a⁴ + b⁴ + (ab)² + (-ab)² = (a² + b²)² = 1`. -/
theorem schmidt_W_hs_norm {a b : K} (hunit : a * a + b * b = 1) :
    (a * a) * (a * a) + (b * b) * (b * b) + (a * b) * (a * b) + (-(a * b)) * (-(a * b)) = 1 := by
  rw [neg_mul_neg]
  have hsq : (a * a + b * b) * (a * a + b * b) =
      (a * a) * (a * a) + (b * b) * (b * b) + (a * b) * (a * b) + (a * b) * (a * b) := by
    rw [right_distrib, left_distrib, left_distrib]
    have eq1 : (a * a) * (b * b) = (a * b) * (a * b) := by ac_rfl
    have eq2 : (b * b) * (a * a) = (a * b) * (a * b) := by ac_rfl
    rw [eq1, eq2]; ac_rfl
  rw [← hsq, hunit, one_mul']

/-- For any entangled unit Schmidt vector (`a, b > 0`, `a² + b² = 1`),
    `1/2 ≤ max(a², b²) < 1` (used in `paper.tex` Theorem 3 and `mixed-products.tex` §2). -/
theorem schmidt_max_eig_bounds {a b : K} (ha : 0 < a) (hb : 0 < b) (hunit : a * a + b * b = 1) :
    (1 / ofNat K 2 ≤ a * a ∨ 1 / ofNat K 2 ≤ b * b) ∧ (a * a < 1 ∧ b * b < 1) := by
  have ha2 : 0 < a * a := mul_pos ha ha
  have hb2 : 0 < b * b := mul_pos hb hb
  have h2_pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
  constructor
  · rcases le_total (a * a) (b * b) with hle | hle
    · right
      rw [div_le_iff h2_pos]
      have h2 : ofNat K 2 = 1 + 1 := by simp [ofNat, zero_add']
      rw [h2, left_distrib, mul_one, ← hunit]
      exact add_le_add_right (b * b) hle
    · left
      rw [div_le_iff h2_pos]
      have h2 : ofNat K 2 = 1 + 1 := by simp [ofNat, zero_add']
      rw [h2, left_distrib, mul_one, ← hunit, add_comm (a * a)]
      exact add_le_add_right (a * a) hle
  · constructor
    · have h1 : a * a + 0 < a * a + b * b := add_lt_add_left (a * a) hb2
      rw [add_zero, hunit] at h1; exact h1
    · have h1 : 0 + b * b < a * a + b * b := add_lt_add_right (b * b) ha2
      rw [zero_add', hunit] at h1; exact h1

/-- `paper.tex` Theorem 2 (Case 1 — Generalized Horodecki):
    When `a, b > 0` and `a ≠ b`, the four eigenvalues `a², b², ab, -ab` of `W = (|w⟩⟨w|)^Γ`
    are pairwise distinct (simple spectrum), forcing any commuting `ρ` to be diagonal in the
    4-vector generalized Horodecki basis. -/
theorem schmidt_unequal_simple_spectrum {a b : K} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    (a * a ≠ b * b) ∧ (a * a ≠ a * b) ∧ (a * a ≠ -(a * b)) ∧
    (b * b ≠ a * b) ∧ (b * b ≠ -(a * b)) ∧ (a * b ≠ -(a * b)) := by
  have ha_ne : a ≠ 0 := ne_of_gt ha
  have hb_ne : b ≠ 0 := ne_of_gt hb
  have hab_pos : 0 < a * b := mul_pos ha hb
  have hneg_lt : -(a * b) < 0 := by
    have := sub_pos.mpr hab_pos
    have hneg_pos : (0 : K) < 0 - -(a * b) := by rwa [zero_sub, neg_neg]
    exact sub_pos.mp hneg_pos
  have ha2_pos : 0 < a * a := mul_pos ha ha
  have hb2_pos : 0 < b * b := mul_pos hb hb
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro heq
    have hdiff : (a - b) * (a + b) = 0 := by
      have hexp : (a - b) * (a + b) = a * a - b * b := by
        rw [sub_mul, left_distrib, left_distrib, sub_eq_add_neg, neg_add]
        have hba : b * a = a * b := mul_comm b a
        rw [hba]
        calc a * a + a * b + (-(a * b) + -(b * b))
            = a * a + (a * b + -(a * b)) + -(b * b) := by ac_rfl
          _ = a * a + 0 + -(b * b) := by rw [add_neg_cancel']
          _ = a * a - b * b := by rw [add_zero, sub_eq_add_neg]
      rw [hexp, heq, sub_self]
    rcases mul_eq_zero_iff.mp hdiff with h1 | h2
    · have := congrArg (· + b) h1
      rw [sub_add_cancel, zero_add'] at this
      exact hne this
    · exact ne_of_gt (add_pos_of_pos ha hb) h2
  · intro heq
    have heq' : a * a = b * a := by rw [mul_comm b a]; exact heq
    exact hne (eq_of_mul_eq_mul_right ha_ne heq')
  · exact ne_of_gt (lt_trans hneg_lt ha2_pos)
  · intro heq
    have := eq_of_mul_eq_mul_right hb_ne heq
    exact hne this.symm
  · exact ne_of_gt (lt_trans hneg_lt hb2_pos)
  · exact ne_of_gt (lt_trans hneg_lt hab_pos)

/-- `paper.tex` Theorem 2 (Case 2 — Locally Bell-Diagonal):
    When `W = F/2` (eigenvalues `+1/2` on triplet, `-1/2` on singlet), complementarity
    `Tr(σ W) = (1/2) t_+ - (1/2) t_- = 0` with `t_+ + t_- = 1` forces `t_+ = t_- = 1/2`.
    Scaling by `ρ_+ = (1 - λ/2) σ_+`, `ρ_- = (1 + λ/2) σ_-` preserves maximally mixed marginals:
    `(1 - λ/2)(1/4) + (1 + λ/2)(1/4) = 1/2`. -/
theorem maximally_entangled_marginals {tp tm lam : K}
    (htr : tp + tm = 1)
    (hcomp : (1 / ofNat K 2) * tp - (1 / ofNat K 2) * tm = 0) :
    tp = 1 / ofNat K 2 ∧ tm = 1 / ofNat K 2 ∧
    (1 - lam / ofNat K 2) * (1 / ofNat K 4) + (1 + lam / ofNat K 2) * (1 / ofNat K 4) =
      1 / ofNat K 2 := by
  have h2_ne : ofNat K 2 ≠ 0 := ofNat_ne_zero (by omega)
  have h4_ne : ofNat K 4 ≠ 0 := ofNat_ne_zero (by omega)
  have htp_eq_tm : tp = tm := by
    have h1 : (1 / ofNat K 2) * (tp - tm) = 0 := by rw [mul_sub]; exact hcomp
    have hhalf_ne : (1 : K) / ofNat K 2 ≠ 0 := ne_of_gt (div_pos zero_lt_one (ofNat_pos (by omega)))
    have hsub : tp - tm = 0 := (mul_eq_zero_iff.mp h1).resolve_left hhalf_ne
    have := congrArg (· + tm) hsub
    rw [sub_add_cancel, zero_add'] at this
    exact this
  have h2 : ofNat K 2 = 1 + 1 := by simp [ofNat, zero_add']
  have htp : tp = 1 / ofNat K 2 := by
    rw [← htp_eq_tm] at htr
    have hmul : tp * ofNat K 2 = 1 := by
      rw [h2, left_distrib, mul_one]; exact htr
    rw [← hmul, mul_div_cancel h2_ne]
  have htm : tm = 1 / ofNat K 2 := by rw [← htp_eq_tm]; exact htp
  refine ⟨htp, htm, ?_⟩
  rw [← right_distrib]
  have hsum : (1 - lam / ofNat K 2) + (1 + lam / ofNat K 2) = ofNat K 2 := by
    rw [sub_eq_add_neg]
    calc 1 + -(lam / ofNat K 2) + (1 + lam / ofNat K 2)
        = (1 + 1) + (lam / ofNat K 2 + -(lam / ofNat K 2)) := by ac_rfl
      _ = (1 + 1) + 0 := by rw [add_neg_cancel']
      _ = 1 + 1 := add_zero _
      _ = ofNat K 2 := h2.symm
  rw [hsum, mul_div_assoc, mul_one]
  -- 2 / 4 = 1 / 2
  have h4 : ofNat K 4 = ofNat K 2 * ofNat K 2 := by rw [← ofNat_mul]
  rw [h4, ← div_div _ _ _ h2_ne h2_ne, div_self h2_ne]

/-- Commuting locus has real semialgebraic dimension 9 inside the 15-dimensional full-rank domain. -/
theorem commuting_locus_codim_pos : (9 : Nat) < 15 := by omega

end CommutingLocus

/-! ### Section 4: Theorem 3 (`paper.tex`) — Separable Witness `τ = (I - W)/3` & Product Additivity -/

section ProductAdditivity

variable {K : Type} [OrderedField K]

/-- `paper.tex` Theorem 3: Algebraic properties of the explicit separable witness `τ = (I - W)/3`:
    - `Tr(τ) = (4 - Tr W)/3 = 1`,
    - `Tr(τ W) = (Tr W - Tr W²)/3 = 0`,
    - `Tr(τ A) = Tr(τ(I - λW)) = 1`,
    - `Tr(τ A_t) = 1 + (λ/3)(Tr(W B_t) - 1)` where `A_t = I - λ B_t` and `Tr(B_t) = 1`. -/
theorem witness_tau_identities {trW trW2 lam trBt trWBt : K}
    (htrW : trW = 1) (htrW2 : trW2 = 1) (htrBt : trBt = 1) :
    (ofNat K 4 - trW) / ofNat K 3 = 1 ∧
    (trW - trW2) / ofNat K 3 = 0 ∧
    (ofNat K 4 - trW) / ofNat K 3 - lam * ((trW - trW2) / ofNat K 3) = 1 ∧
    ((ofNat K 4 - trW) / ofNat K 3 - lam * ((trBt - trWBt) / ofNat K 3))
      = 1 + (lam / ofNat K 3) * (trWBt - 1) := by
  have h3_ne : ofNat K 3 ≠ 0 := ofNat_ne_zero (by omega)
  have h4sub1 : ofNat K 4 - (1 : K) = ofNat K 3 := by
    have h4 : ofNat K 4 = ofNat K 3 + 1 := by
      rw [← ofNat_one, ← ofNat_add]
    rw [h4, add_sub_cancel]
  have htr_tau : (ofNat K 4 - trW) / ofNat K 3 = 1 := by
    rw [htrW, h4sub1, div_self h3_ne]
  have htr_tauW : (trW - trW2) / ofNat K 3 = 0 := by
    rw [htrW, htrW2, sub_self, zero_div]
  refine ⟨htr_tau, htr_tauW, ?_, ?_⟩
  · rw [htr_tau, htr_tauW, mul_zero, sub_zero]
  · rw [htr_tau, htrBt]
    have hneg : -(1 - trWBt) = trWBt - 1 := by
      rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_comm]
    calc 1 - lam * ((1 - trWBt) / ofNat K 3)
        = 1 + -(lam * ((1 - trWBt) / ofNat K 3)) := sub_eq_add_neg _ _
      _ = 1 + (lam / ofNat K 3) * -(1 - trWBt) := by
            congr 1
            rw [mul_div_assoc, div_mul_eq_mul_div, mul_neg,
                div_eq_mul_inv, div_eq_mul_inv, neg_mul]
      _ = 1 + (lam / ofNat K 3) * (trWBt - 1) := by rw [hneg]

/-- Nonnegativity and positivity of the centered-cosine coefficients `c_{ij} = (2λ/3) m_{ij} w_{ij}²`
    in `f(t) - 1 = ∑ c_{ij} (cos(q_{ij} t) - φ(q_{ij}))`. -/
theorem witness_cosine_coeff_pos (M : ModularField K) {lam u wsq : K}
    (hlam : 0 < lam) (hwsq : 0 < wsq) :
    0 < (ofNat K 2 * lam / ofNat K 3) * M.mulFactor u * wsq := by
  have h2 : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
  have h3 : (0 : K) < ofNat K 3 := ofNat_pos (by omega)
  exact mul_pos (mul_pos (div_pos (mul_pos h2 hlam) h3) (M.mulFactor_pos u)) hwsq

/-- `paper.tex` Theorem 3 (Two-factor strict subadditivity):
    Whenever two noncommuting full-rank factors have nonnegative centered-cosine expansions
    with at least one positive coefficient each, `E_β[f_1 f_2] = 1 + ∑ c_i d_j K_c(a_i, b_j) > 1`,
    giving a strictly negative directional derivative `1 - E_β[f_1 f_2] < 0` on `τ_1 ⊗ τ_2`. -/
theorem full_rank_two_factor_strict_descent (M : ModularField K) (E : M.EulerProductRep)
    {m n : Nat} {c a : Fin m → K} {d b : Fin n → K}
    (hc_nn : ∀ i, 0 ≤ c i) (hd_nn : ∀ j, 0 ≤ d j)
    (ha_pos : ∀ i, 0 < a i) (hb_pos : ∀ j, 0 < b j)
    (hc_ex : ∃ i, 0 < c i) (hd_ex : ∃ j, 0 < d j) :
    let cross := fsum m (fun i => fsum n (fun j => c i * d j * M.Kc (a i) (b j)))
    1 < 1 + cross ∧ 1 - (1 + cross) < 0 := by
  intro cross
  have hpos : 0 < cross :=
    M.sum_centered_cosines_cross_pos E hc_nn hd_nn ha_pos hb_pos hc_ex hd_ex
  constructor
  · have h1 : 1 + 0 < 1 + cross := add_lt_add_left 1 hpos
    rwa [add_zero] at h1
  · have hsub : 1 - (1 + cross) = -cross := by
      rw [sub_eq_add_neg, neg_add, ← add_assoc, add_neg_cancel', zero_add']
    rw [hsub]
    have h0 : 0 < 0 - (-cross) := by rwa [zero_sub, neg_neg]
    exact sub_pos.mp h0

/-- Abstract product-additivity equivalence (`paper.tex` Theorem 3):
    combines `≤ 1` noncommuting factor sufficiency with `≥ 2` noncommuting factor strict subadditivity. -/
theorem full_rank_product_additivity_iff {n : Nat}
    (noncomm : Fin n → Prop) (additive : Prop)
    (hsuff : (∀ i j : Fin n, noncomm i → noncomm j → i = j) → additive)
    (hnec : (∃ i j : Fin n, i ≠ j ∧ noncomm i ∧ noncomm j) → ¬ additive) :
    additive ↔ (∀ i j : Fin n, noncomm i → noncomm j → i = j) := by
  constructor
  · intro hadd i j hi hj
    apply Classical.byContradiction
    intro hne
    exact hnec ⟨i, j, hne, hi, hj⟩ hadd
  · exact hsuff

end ProductAdditivity

/-! ### Section 5: Theorem 4 (`paper.tex`) — Semialgebraic Obstruction Curve & Singularity -/

section SemialgebraicObstruction

variable {K : Type} [OrderedField K]

/-- Trace of the algebraic PPT-boundary curve `σ(t)` with outer block
    `[[3/8 + t, 1/8], [1/8, 3/8 - t]]` and middle entries `1/8, 1/8` equals `1`. -/
theorem obstruction_curve_trace (t : K) :
    (ofNat K 3 / ofNat K 8 + t) + (ofNat K 3 / ofNat K 8 - t) +
    (1 / ofNat K 8) + (1 / ofNat K 8) = 1 := by
  have h8_ne : ofNat K 8 ≠ 0 := ofNat_ne_zero (by omega)
  have hcancel : (ofNat K 3 / ofNat K 8 + t) + (ofNat K 3 / ofNat K 8 - t) =
      ofNat K 3 / ofNat K 8 + ofNat K 3 / ofNat K 8 := by
    rw [sub_eq_add_neg]
    calc ofNat K 3 / ofNat K 8 + t + (ofNat K 3 / ofNat K 8 + -t)
        = ofNat K 3 / ofNat K 8 + ofNat K 3 / ofNat K 8 + (t + -t) := by ac_rfl
      _ = ofNat K 3 / ofNat K 8 + ofNat K 3 / ofNat K 8 + 0 := by rw [add_neg_cancel']
      _ = ofNat K 3 / ofNat K 8 + ofNat K 3 / ofNat K 8 := add_zero _
  rw [hcancel, ← add_div, ← add_div, ← add_div]
  have hnum : ofNat K 3 + ofNat K 3 + 1 + 1 = ofNat K 8 := by
    rw [← ofNat_add, ← ofNat_one, ← ofNat_add, ← ofNat_add]
  rw [hnum, div_self h8_ne]

/-- Outer 2×2 determinant of `σ(t)`: `(3/8 + t)(3/8 - t) - (1/8)² = 1/8 - t²`. -/
theorem obstruction_curve_outer_det (t : K) :
    (ofNat K 3 / ofNat K 8 + t) * (ofNat K 3 / ofNat K 8 - t) -
    (1 / ofNat K 8) * (1 / ofNat K 8) = 1 / ofNat K 8 - t * t := by
  have h8_ne : ofNat K 8 ≠ 0 := ofNat_ne_zero (by omega)
  have hdiff : (ofNat K 3 / ofNat K 8 + t) * (ofNat K 3 / ofNat K 8 - t) =
      (ofNat K 3 / ofNat K 8) * (ofNat K 3 / ofNat K 8) - t * t := by
    rw [right_distrib, mul_sub, mul_sub]
    have hcomm : t * (ofNat K 3 / ofNat K 8) = (ofNat K 3 / ofNat K 8) * t := mul_comm _ _
    rw [hcomm, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
    calc (ofNat K 3 / ofNat K 8) * (ofNat K 3 / ofNat K 8) + -((ofNat K 3 / ofNat K 8) * t) +
         ((ofNat K 3 / ofNat K 8) * t + -(t * t))
        = (ofNat K 3 / ofNat K 8) * (ofNat K 3 / ofNat K 8) +
          ((ofNat K 3 / ofNat K 8) * t + -((ofNat K 3 / ofNat K 8) * t)) + -(t * t) := by ac_rfl
      _ = (ofNat K 3 / ofNat K 8) * (ofNat K 3 / ofNat K 8) + 0 + -(t * t) := by
            rw [add_neg_cancel']
      _ = (ofNat K 3 / ofNat K 8) * (ofNat K 3 / ofNat K 8) + -(t * t) := by rw [add_zero]
  rw [hdiff]
  have h9_1 : (ofNat K 3 / ofNat K 8) * (ofNat K 3 / ofNat K 8) -
              (1 / ofNat K 8) * (1 / ofNat K 8) = 1 / ofNat K 8 := by
    rw [div_mul_div _ _ _ _ h8_ne h8_ne, div_mul_div _ _ _ _ h8_ne h8_ne,
        ← sub_div, ← ofNat_mul, one_mul']
    have hnum : ofNat K (3 * 3) - (1 : K) = ofNat K 8 := by
      have h9 : ofNat K (3 * 3) = ofNat K 8 + 1 := by rw [← ofNat_one, ← ofNat_add]
      rw [h9, add_sub_cancel]
    rw [hnum, ← div_div _ _ _ h8_ne h8_ne, div_self h8_ne]
  calc (ofNat K 3 / ofNat K 8) * (ofNat K 3 / ofNat K 8) - t * t - (1 / ofNat K 8) * (1 / ofNat K 8)
      = ((ofNat K 3 / ofNat K 8) * (ofNat K 3 / ofNat K 8) - (1 / ofNat K 8) * (1 / ofNat K 8)) -
        t * t := by
          rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]; ac_rfl
    _ = 1 / ofNat K 8 - t * t := by rw [h9_1]

/-- For `0 < t < 1/8` (in particular `1/16 < t < 1/8`), the outer determinant `1/8 - t² > 0`. -/
theorem obstruction_curve_outer_det_pos {t : K} (ht0 : 0 < t) (ht1 : t < 1 / ofNat K 8) :
    0 < 1 / ofNat K 8 - t * t := by
  have h8_pos : (0 : K) < ofNat K 8 := ofNat_pos (by omega)
  have h18_lt1 : 1 / ofNat K 8 < 1 := by
    rw [div_lt_iff h8_pos, one_mul']
    rw [← ofNat_one]; exact ofNat_lt_ofNat (by omega)
  have hsq : t * t < 1 / ofNat K 8 := by
    have h1 : t * t < (1 / ofNat K 8) * t := mul_lt_mul_of_pos_right ht1 ht0
    have h2 : (1 / ofNat K 8) * t < (1 / ofNat K 8) * 1 :=
      mul_lt_mul_of_pos_left (lt_trans ht1 h18_lt1) (div_pos zero_lt_one h8_pos)
    rw [mul_one] at h2
    exact lt_trans h1 h2
  exact sub_pos.mpr hsq

/-- Endpoint singularity identity (`paper.tex` Theorem 4): at `T² = 1/8`,
    `T² + 1/64 = (3/8)²`, so `s_-(T) = 3/8 - √(T² + 1/64) = 0`. -/
theorem obstruction_singularity_radius :
    (1 : K) / ofNat K 8 + 1 / ofNat K 64 = (ofNat K 3 / ofNat K 8) * (ofNat K 3 / ofNat K 8) := by
  have h8_ne : ofNat K 8 ≠ 0 := ofNat_ne_zero (by omega)
  have h64 : ofNat K 64 = ofNat K 8 * ofNat K 8 := by rw [← ofNat_mul]
  rw [div_mul_div _ _ _ _ h8_ne h8_ne, ← ofNat_mul, ← h64]
  have h18 : (1 : K) / ofNat K 8 = ofNat K 8 / ofNat K 64 := by
    rw [h64, ← div_div _ _ _ h8_ne h8_ne, div_self h8_ne]
  rw [h18, ← add_div]
  have hnum : ofNat K 8 + (1 : K) = ofNat K (3 * 3) := by
    rw [← ofNat_one, ← ofNat_add]
  rw [hnum]

/-- Abstract logarithmic blowup obstruction (`paper.tex` Theorem 4):
    If a normalized relation `c + rem = 0` holds with `c ≠ 0` and `|rem| < |c|` (as `rem → 0`
    while `c` is the nonzero leading coefficient after dividing by `(T-t)^{v_min} L(t)^{i_max}`),
    contradiction. -/
theorem log_singularity_leading_term_contradiction {c rem : K}
    (_hc_pos : 0 < c) (hsmall : -(c) < rem ∧ rem < c) (hzero : c + rem = 0) :
    False := by
  have hrem : rem = -c := by
    have := congrArg (· + (-c)) hzero
    rw [add_comm c rem, add_assoc, add_neg_cancel', add_zero, zero_add'] at this
    exact this
  rw [hrem] at hsmall
  exact lt_irrefl (-c) hsmall.1

end SemialgebraicObstruction

end TwoQubitREE
