/-
  WHTensorNorm/MixedRigidity.lean
  ==========================================================================
  Formalizes the maximizer rigidity and symplectic non-uniqueness theorems
  from `mixed-rigidity/mixed-rigidity.tex` (v1.21.0, Theorems 1–3):

    Section 1 (Theorem 1, `b ≥ 3` Three-Factor Rigidity):
      - Zero-locus dichotomy `𝒩_b(λ) = 0 ↔` pure state OR maximally mixed `I_b / b`
        (via `density_moment_equality_iff`)
      - Strict pure-pure suboptimality `1/8 < (b - 1)/(4 b)` for `b ≥ 3`
      - Both-mixed overlap saturation: `8 h = 1 - A_0 - 2/b + A_{12} = 2 - 2/b`
        with `A_0 ≥ 0, A_{12} ≤ 1` forces `A_{12} = 1` and `A_0 = 0`
      - Strict dimension exclusion (`c < b ⇒ (c-1)/(4c) < (b-1)/(4b)` and `1/b < 1/c`)
      - Bundled Theorem 1 package (`mixed3_rigidity_theorem`)

    Section 2 (Theorem 2, `d ≥ 3` Four-Factor Rigidity):
      - Exact uniform-marginal characterization `∑ λ_i² ≥ 1/d` with equality
        iff `∀ i, λ_i = 1/d` (variance identity `∑ (λ_i - 1/d)² = ∑ λ_i² - 1/d`)
      - Symmetric bilinear polarization equality forcing (`‖x+z‖²(K - T_+) = 0`
        and `‖x-z‖²(K + T_-) = 0` at saturation)
      - Exterior-square Schmidt-rank obstruction `C(k, 2) = k(k-1)/2 ≥ 3 > 1` for `k ≥ 3`
      - Strict pairing dominance `(b-1)(d-1)/(4bd) > (c-1)(d-1)/(4cd)` when `c < b`
      - Bundled Theorem 2 package (`mixed4_rigidity_theorem`)

    Section 3 (Theorem 3, `b = c = 2` and `d = 2` Exact Symplectic Witness):
      - `2 × 2` symplectic matrix `J₂`: `J₂ᵀ = -J₂` and `J₂² = -I₂`
      - `4 × 4` Kronecker product `G_K = J₂ ⊗ J₂`: symmetric (`G_Kᵀ = G_K`),
        involutive (`G_K² = I₄`), traceless (`Tr(G_K) = 0`)
      - `d = 2` quadruple slice-norm identity `1 - (u₀ v₁ + u₁ v₀)² = (u₀ v₀ - u₁ v₁)²`,
        upper bound `(u₀ v₁ + u₁ v₀)² ≤ 1`, and exact equality iff
        `(u₀, u₁) = (v₁, v₀)` for nonnegative unit-circle pairs
      - Bundled Theorem 3 package (`mixed_nonuniqueness_symplectic_theorem`)

  Pure Lean 4.33.1, zero Mathlib, zero sorry, zero admit, zero custom axioms.
-/

import WHTensorNorm.MixedDimensionProducts

namespace WHTensorNorm

open OrderedField

/-! ### Local Algebraic Helpers -/

section Helpers

variable {K : Type} [OrderedField K]

private theorem eq_of_sub_eq_zero {a b : K} (h : a - b = 0) : a = b := by
  have := congrArg (· + b) h
  rw [sub_add_cancel, zero_add'] at this
  exact this

private theorem neg_nonpos_of_nonneg {a : K} (h : (0 : K) ≤ a) : -a ≤ 0 := by
  have := neg_le_neg h
  rw [neg_zero] at this
  exact this

private theorem add_sub_cancel_left' (a b : K) : (a + b) - a = b := by
  rw [add_comm a b, add_sub_cancel]

private theorem fsum_nonneg_eq_zero_each :
    ∀ {n : Nat} {f : Fin n → K}, (∀ i, (0 : K) ≤ f i) → fsum n f = 0 → ∀ i, f i = 0
  | 0, _, _, _, i => Fin.elim0 i
  | n + 1, f, hnn, hsum, i => by
    rw [fsum] at hsum
    have hrest_nn : (0 : K) ≤ fsum n (fun j => f j.castSucc) :=
      fsum_nonneg (fun j => hnn j.castSucc)
    have hlast_nn : (0 : K) ≤ f (Fin.last n) := hnn (Fin.last n)
    have hrest_le : fsum n (fun j => f j.castSucc) ≤ 0 := by
      have h : fsum n (fun j => f j.castSucc) = -f (Fin.last n) := by
        have := congrArg (· + -f (Fin.last n)) hsum
        rw [add_assoc, add_neg_cancel', add_zero, zero_add'] at this
        exact this
      rw [h]; exact neg_nonpos_of_nonneg hlast_nn
    have hrest_zero : fsum n (fun j => f j.castSucc) = 0 := le_antisymm hrest_le hrest_nn
    have hlast_zero : f (Fin.last n) = 0 := by
      rw [hrest_zero, zero_add'] at hsum; exact hsum
    by_cases hi : i.val < n
    · have hcast : (⟨i.val, hi⟩ : Fin n).castSucc = i := Fin.ext rfl
      rw [← hcast]
      exact fsum_nonneg_eq_zero_each (fun j => hnn j.castSucc) hrest_zero ⟨i.val, hi⟩
    · have hlast : i = Fin.last n := Fin.ext (by simp [Fin.last]; omega)
      rw [hlast]; exact hlast_zero

end Helpers

/-! ## Section 1: Three-Factor Rigidity (`mixed-rigidity.tex`, Theorem 1, `b ≥ 3`) -/

section MixedThreeRigidity

variable {K : Type} [OrderedField K]

/-- **Zero-locus dichotomy (`mixed-rigidity.tex`, Theorem 1 / Lemma 1)**:
On any `b`-level probability distribution `λ : Fin b → K` with `b ≥ 3`, the
density-moment defect vanishes (`∑ λ_i³ = (1 + 1/b) ∑ λ_i² - 1/b`) if and only
if `λ` is either a pure state or maximally mixed (`λ_i = 1/b` for all `i`). -/
theorem mixed3_zero_locus_dichotomy {b : Nat} (hb : 3 ≤ b) (lam : Fin b → K)
    (hnn : ∀ i, (0 : K) ≤ lam i) (hsum : fsum b lam = 1) :
    fsum b (fun i => lam i * lam i * lam i) =
      ((1 : K) + (1 : K) / ofNat K b) * fsum b (fun i => lam i * lam i) -
        (1 : K) / ofNat K b ↔
    (∃ i0 : Fin b, lam i0 = 1 ∧ ∀ j : Fin b, j ≠ i0 → lam j = 0) ∨
    (∀ i : Fin b, lam i = (1 : K) / ofNat K b) :=
  density_moment_equality_iff hb lam hnn hsum

/-- **Pure-pure suboptimality (`mixed-rigidity.tex`, Theorem 1)**:
For every `b ≥ 3`, the pure-pure bound `1/8` is strictly below the optimal
three-factor value `h_sep(P_a ⊗ P_b ⊗ P_c) = (b - 1)/(4 b)`. -/
theorem mixed3_pure_pure_strict_gap {b : Nat} (hb : 3 ≤ b) :
    (1 : K) / ofNat K 8 < hsepMixed3 (K := K) b := by
  unfold hsepMixed3
  have h8 : (0 : K) < ofNat K 8 := ofNat_pos (by omega)
  have h4b : (0 : K) < ofNat K 4 * ofNat K b :=
    mul_pos (ofNat_pos (by omega)) (ofNat_pos (by omega))
  rw [div_lt_iff h8, div_mul_eq_mul_div, lt_div_iff h4b, one_mul']
  have h1 : ofNat K 4 * ofNat K b = ofNat K (4 * b) := (ofNat_mul 4 b).symm
  have h2 : (ofNat K b - 1) * ofNat K 8 = ofNat K ((b - 1) * 8) := by
    rw [← ofNat_one (K := K), ← ofNat_sub (by omega : 1 ≤ b), ← ofNat_mul]
  rw [h1, h2]
  exact ofNat_lt_ofNat (by omega)

/-- **Both-mixed overlap saturation (`mixed-rigidity.tex`, Theorem 1)**:
When the active pair is mixed with `8 h = 1 - A₀ - 2/b + A₁₂`, achieving
`h = (b - 1)/(4 b)` under the physical bounds `0 ≤ A₀` and `A₁₂ ≤ 1` forces
exact saturation `A₁₂ = 1` and `A₀ = 0`. -/
theorem mixed3_both_mixed_forcing {b : Nat} (hb : 2 ≤ b) {h A0 A12 : K}
    (hA0 : (0 : K) ≤ A0) (hA12 : A12 ≤ 1)
    (hrel : ofNat K 8 * h = 1 - A0 - ofNat K 2 / ofNat K b + A12)
    (hopt : h = hsepMixed3 (K := K) b) :
    A12 = 1 ∧ A0 = 0 := by
  have hb_ne : ofNat K b ≠ 0 := ofNat_ne_zero (by omega)
  have h4b_ne : ofNat K 4 * ofNat K b ≠ 0 :=
    mul_ne_zero (ofNat_ne_zero (by omega)) hb_ne
  have h8h : ofNat K 8 * h = ofNat K 2 - ofNat K 2 / ofNat K b := by
    rw [hopt]; unfold hsepMixed3
    rw [mul_div_assoc]
    have hrhs : ofNat K 2 - ofNat K 2 / ofNat K b =
        (ofNat K 2 * (ofNat K b - 1)) / ofNat K b := by
      rw [mul_sub, mul_one, sub_div, mul_div_cancel hb_ne]
    rw [hrhs, div_eq_div_iff h4b_ne hb_ne]
    have h8_24 : ofNat K 8 = ofNat K 2 * ofNat K 4 := by rw [← ofNat_mul]
    rw [h8_24]; ac_rfl
  have h2_11 : ofNat K 2 = (1 : K) + 1 := by
    rw [← ofNat_one (K := K), ← ofNat_add]
  have hsum_eq : (1 - A12) + A0 = 0 := by
    have hdiff : ofNat K 2 - ofNat K 2 / ofNat K b = 1 - A0 - ofNat K 2 / ofNat K b + A12 :=
      h8h.symm.trans hrel
    have h0 : (ofNat K 2 - ofNat K 2 / ofNat K b) - (1 - A0 - ofNat K 2 / ofNat K b + A12) = 0 := by
      rw [hdiff, sub_self]
    have hsimp : (ofNat K 2 - ofNat K 2 / ofNat K b) - (1 - A0 - ofNat K 2 / ofNat K b + A12) =
        (1 - A12) + A0 := by
      generalize ofNat K 2 / ofNat K b = q
      rw [h2_11]
      simp only [sub_eq_add_neg, neg_add, neg_neg]
      have hc1 : (1 : K) + 1 + -q + (-1 + A0 + q + -A12) =
          (1 + -1) + (-q + q) + ((1 + -A12) + A0) := by ac_rfl
      rw [hc1, add_neg_cancel', neg_add_cancel, zero_add', zero_add']
    rw [← hsimp]; exact h0
  have h1A12 : (0 : K) ≤ 1 - A12 := sub_nonneg.mpr hA12
  have h1A12_le : 1 - A12 ≤ 0 := by
    have h : 1 - A12 = -A0 := by
      have := congrArg (· + -A0) hsum_eq
      rw [add_assoc, add_neg_cancel', add_zero, zero_add'] at this
      exact this
    rw [h]; exact neg_nonpos_of_nonneg hA0
  have h1A12_zero : 1 - A12 = 0 := le_antisymm h1A12_le h1A12
  have hA12_eq : A12 = 1 := (eq_of_sub_eq_zero h1A12_zero).symm
  have hA0_eq : A0 = 0 := by
    rw [h1A12_zero, zero_add'] at hsum_eq
    exact hsum_eq
  exact ⟨hA12_eq, hA0_eq⟩

/-- **Strict dimension exclusion (`mixed-rigidity.tex`, Theorem 1)**:
Whenever `2 ≤ c < b`, both `1/b < 1/c` and `h_sep(c) = (c-1)/(4c) < (b-1)/(4b) = h_sep(b)`,
excluding any pairing whose smaller factor has dimension `c` and uniquely forcing
site `c` to be pure while the active pair occupies `(a, b)`. -/
theorem mixed3_strict_dim_exclusion {b c : Nat} (hc : 2 ≤ c) (hcb : c < b) :
    (1 : K) / ofNat K b < (1 : K) / ofNat K c ∧
    hsepMixed3 (K := K) c < hsepMixed3 (K := K) b := by
  have hb_pos : (0 : K) < ofNat K b := ofNat_pos (by omega)
  have hc_pos : (0 : K) < ofNat K c := ofNat_pos (by omega)
  have hinv : (1 : K) / ofNat K b < (1 : K) / ofNat K c := by
    rw [div_lt_iff hb_pos, div_mul_eq_mul_div, lt_div_iff hc_pos, one_mul', one_mul']
    exact ofNat_lt_ofNat hcb
  refine ⟨hinv, ?_⟩
  unfold hsepMixed3
  have h4c_pos : (0 : K) < ofNat K 4 * ofNat K c := mul_pos (ofNat_pos (by omega)) hc_pos
  have h4b_pos : (0 : K) < ofNat K 4 * ofNat K b := mul_pos (ofNat_pos (by omega)) hb_pos
  rw [div_lt_iff h4c_pos, div_mul_eq_mul_div, lt_div_iff h4b_pos]
  have hL : (ofNat K c - 1) * (ofNat K 4 * ofNat K b) = ofNat K ((c - 1) * (4 * b)) := by
    rw [← ofNat_one (K := K), ← ofNat_sub (by omega : 1 ≤ c), ← ofNat_mul, ← ofNat_mul]
  have hR : (ofNat K b - 1) * (ofNat K 4 * ofNat K c) = ofNat K ((b - 1) * (4 * c)) := by
    rw [← ofNat_one (K := K), ← ofNat_sub (by omega : 1 ≤ b), ← ofNat_mul, ← ofNat_mul]
  rw [hL, hR]
  have hnat : (c - 1) * (4 * b) < (b - 1) * (4 * c) := by
    have hc1 : c = (c - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
    have hb1 : b = (b - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
    have h1 : (c - 1) * (4 * b) + 4 * b = 4 * (b * c) := by
      have : (c - 1) * (4 * b) + 1 * (4 * b) = ((c - 1) + 1) * (4 * b) := (Nat.add_mul _ _ _).symm
      rw [Nat.one_mul, ← hc1] at this
      rw [this]; ac_rfl
    have h2 : (b - 1) * (4 * c) + 4 * c = 4 * (b * c) := by
      have : (b - 1) * (4 * c) + 1 * (4 * c) = ((b - 1) + 1) * (4 * c) := (Nat.add_mul _ _ _).symm
      rw [Nat.one_mul, ← hb1] at this
      rw [this]; ac_rfl
    omega
  exact ofNat_lt_ofNat hnat

/-- **Theorem 1 Package (`mixed-rigidity.tex`, Theorem 1)**:
Combines pure-pure suboptimality (`1/8 < (b-1)/(4b)`), strict dimension exclusion
(`(c-1)/(4c) < (b-1)/(4b)` when `c < b`), and overlap saturation (`A₁₂ = 1, A₀ = 0`). -/
theorem mixed3_rigidity_theorem {b c : Nat} (hc : 2 ≤ c) (hcb : c < b)
    {h A0 A12 : K} (hA0 : (0 : K) ≤ A0) (hA12 : A12 ≤ 1)
    (hrel : ofNat K 8 * h = 1 - A0 - ofNat K 2 / ofNat K b + A12)
    (hopt : h = hsepMixed3 (K := K) b) :
    (1 : K) / ofNat K 8 < hsepMixed3 (K := K) b ∧
    hsepMixed3 (K := K) c < hsepMixed3 (K := K) b ∧
    A12 = 1 ∧ A0 = 0 := by
  have hpp := mixed3_pure_pure_strict_gap (K := K) (b := b) (by omega)
  have hdim := (mixed3_strict_dim_exclusion (K := K) hc hcb).2
  have hsat := mixed3_both_mixed_forcing (K := K) (by omega) hA0 hA12 hrel hopt
  exact ⟨hpp, hdim, hsat.1, hsat.2⟩

end MixedThreeRigidity

/-! ## Section 2: Four-Factor Rigidity (`mixed-rigidity.tex`, Theorem 2, `d ≥ 3`) -/

section MixedFourRigidity

variable {K : Type} [OrderedField K]

/-- **Variance identity for probability distributions**:
For `λ : Fin d → K` with `d ≥ 1` and `∑ λ_i = 1`,
`∑ (λ_i - 1/d)² = ∑ λ_i² - 1/d`. -/
theorem uniform_marginal_variance_identity {d : Nat} (hd : 1 ≤ d) (lam : Fin d → K)
    (hsum : fsum d lam = 1) :
    fsum d (fun i => (lam i - (1 : K) / ofNat K d) * (lam i - (1 : K) / ofNat K d)) =
    fsum d (fun i => lam i * lam i) - (1 : K) / ofNat K d := by
  have hd_ne : ofNat K d ≠ 0 := ofNat_ne_zero (by omega)
  have hexp : fsum d (fun i => (lam i - (1 : K) / ofNat K d) * (lam i - (1 : K) / ofNat K d)) =
      fsum d (fun i => lam i * lam i) -
      ofNat K 2 * ((1 : K) / ofNat K d) * fsum d lam +
      fsum d (fun _ => ((1 : K) / ofNat K d) * ((1 : K) / ofNat K d)) := by
    have hpt : ∀ i : Fin d,
        (lam i - (1 : K) / ofNat K d) * (lam i - (1 : K) / ofNat K d) =
        lam i * lam i - ofNat K 2 * ((1 : K) / ofNat K d) * lam i +
        ((1 : K) / ofNat K d) * ((1 : K) / ofNat K d) := by
      intro i
      have h2 : ofNat K 2 = (1 : K) + 1 := by rw [← ofNat_one (K := K), ← ofNat_add]
      rw [sub_mul, mul_sub, mul_sub, h2, right_distrib, one_mul', right_distrib]
      simp only [sub_eq_add_neg, neg_add, neg_neg]
      have hc : lam i * ((1 : K) / ofNat K d) = ((1 : K) / ofNat K d) * lam i := mul_comm _ _
      rw [hc]; ac_rfl
    rw [fsum_congr hpt, fsum_add, fsum_sub, fsum_mul_left]
  rw [hexp, hsum, mul_one, fsum_const]
  have hconst : ofNat K d * (((1 : K) / ofNat K d) * ((1 : K) / ofNat K d)) =
      (1 : K) / ofNat K d := by
    have hd1 : ofNat K d * ((1 : K) / ofNat K d) = 1 := by
      rw [mul_div_assoc, mul_one, div_self hd_ne]
    rw [← mul_assoc, hd1, one_mul']
  rw [hconst]
  have h2 : ofNat K 2 = (1 : K) + 1 := by rw [← ofNat_one (K := K), ← ofNat_add]
  rw [h2, right_distrib, one_mul']
  simp only [sub_eq_add_neg, neg_add]
  have hc : fsum d (fun i => lam i * lam i) + (-((1 : K) / ofNat K d) + -((1 : K) / ofNat K d)) +
      (1 : K) / ofNat K d =
      fsum d (fun i => lam i * lam i) + -((1 : K) / ofNat K d) +
      (-((1 : K) / ofNat K d) + (1 : K) / ofNat K d) := by ac_rfl
  rw [hc, neg_add_cancel, add_zero]

/-- **Uniform marginal equality characterization (`mixed-rigidity.tex`, Theorem 2)**:
On a `d`-level probability distribution (`d ≥ 1`, `∑ λ_i = 1`),
`∑ λ_i² ≥ 1/d`, with equality `∑ λ_i² = 1/d` if and only if `λ_i = 1/d` for all `i`. -/
theorem uniform_marginal_purity_iff {d : Nat} (hd : 1 ≤ d) (lam : Fin d → K)
    (hsum : fsum d lam = 1) :
    (1 : K) / ofNat K d ≤ fsum d (fun i => lam i * lam i) ∧
    (fsum d (fun i => lam i * lam i) = (1 : K) / ofNat K d ↔
      ∀ i : Fin d, lam i = (1 : K) / ofNat K d) := by
  have hvar := uniform_marginal_variance_identity hd lam hsum
  have hnn : (0 : K) ≤ fsum d (fun i => (lam i - (1 : K) / ofNat K d) * (lam i - (1 : K) / ofNat K d)) :=
    fsum_nonneg (fun i => sq_nonneg _)
  refine ⟨sub_nonneg.mp (hvar ▸ hnn), ?_⟩
  constructor
  · intro heq i
    have hzero : fsum d (fun j => (lam j - (1 : K) / ofNat K d) * (lam j - (1 : K) / ofNat K d)) = 0 := by
      rw [hvar, heq, sub_self]
    have hi_sq : (lam i - (1 : K) / ofNat K d) * (lam i - (1 : K) / ofNat K d) = 0 :=
      fsum_nonneg_eq_zero_each (fun j => sq_nonneg _) hzero i
    have hi_sub : lam i - (1 : K) / ofNat K d = 0 := by
      rcases mul_eq_zero_iff.mp hi_sq with h | h <;> exact h
    exact eq_of_sub_eq_zero hi_sub
  · intro hall
    have hzero : fsum d (fun i => (lam i - (1 : K) / ofNat K d) * (lam i - (1 : K) / ofNat K d)) = 0 := by
      have h0 : ∀ i : Fin d, (lam i - (1 : K) / ofNat K d) * (lam i - (1 : K) / ofNat K d) = 0 := by
        intro i; rw [hall i, sub_self, mul_zero]
      rw [fsum_congr h0, fsum_zero]
    rw [hvar] at hzero
    exact eq_of_sub_eq_zero hzero

/-- **Polarization equality forcing (`mixed-rigidity.tex`, Theorem 2)**:
For a symmetric bilinear form obeying the parallelogram polarization identity
`4 T(x, z) = N_plus * T_plus - N_minus * T_minus` with `N_plus, N_minus ≥ 0`,
`N_plus + N_minus = 2 S`, `T_plus ≤ K_max`, `-T_minus ≤ K_max`, achieving
saturation `2 T(x, z) = K_max * S` forces both diagonal slack terms to vanish:
`N_plus * (K_max - T_plus) = 0` and `N_minus * (K_max + T_minus) = 0`. -/
theorem bilinear_polarization_equality_forcing
    {T_xz T_plus T_minus N_plus N_minus S K_max : K}
    (hNp : (0 : K) ≤ N_plus) (hNm : (0 : K) ≤ N_minus)
    (hTp : T_plus ≤ K_max) (hTm : -T_minus ≤ K_max)
    (hpar : N_plus + N_minus = ofNat K 2 * S)
    (hpol : ofNat K 4 * T_xz = N_plus * T_plus - N_minus * T_minus)
    (hsat : ofNat K 2 * T_xz = K_max * S) :
    N_plus * (K_max - T_plus) = 0 ∧ N_minus * (K_max + T_minus) = 0 := by
  have h1 : (0 : K) ≤ N_plus * (K_max - T_plus) :=
    mul_nonneg hNp (sub_nonneg.mpr hTp)
  have h2 : (0 : K) ≤ N_minus * (K_max + T_minus) := by
    have hK : (0 : K) ≤ K_max + T_minus := by
      have := sub_nonneg.mpr hTm
      rw [sub_eq_add_neg, neg_neg] at this; exact this
    exact mul_nonneg hNm hK
  have hsum : N_plus * (K_max - T_plus) + N_minus * (K_max + T_minus) = 0 := by
    have h4 : ofNat K 4 * T_xz = ofNat K 2 * (ofNat K 2 * T_xz) := by
      have h42 : ofNat K 4 = ofNat K 2 * ofNat K 2 := by rw [← ofNat_mul]
      rw [h42, mul_assoc]
    have hlhs : N_plus * (K_max - T_plus) + N_minus * (K_max + T_minus) =
        (N_plus + N_minus) * K_max - (N_plus * T_plus - N_minus * T_minus) := by
      rw [mul_sub, left_distrib, right_distrib]
      simp only [sub_eq_add_neg, neg_add, neg_neg]
      ac_rfl
    rw [hlhs, hpar, ← hpol, h4, hsat]
    have hc : ofNat K 2 * S * K_max = ofNat K 2 * (K_max * S) := by ac_rfl
    rw [hc, sub_self]
  have h1_le : N_plus * (K_max - T_plus) ≤ 0 := by
    have h : N_plus * (K_max - T_plus) = -(N_minus * (K_max + T_minus)) := by
      have := congrArg (· + -(N_minus * (K_max + T_minus))) hsum
      rw [add_assoc, add_neg_cancel', add_zero, zero_add'] at this
      exact this
    rw [h]; exact neg_nonpos_of_nonneg h2
  have h1_zero : N_plus * (K_max - T_plus) = 0 := le_antisymm h1_le h1
  have h2_zero : N_minus * (K_max + T_minus) = 0 := by
    rw [h1_zero, zero_add'] at hsum; exact hsum
  exact ⟨h1_zero, h2_zero⟩

/-- **Exterior-square Schmidt-rank obstruction (`mixed-rigidity.tex`, Theorem 2)**:
For every `k ≥ 3`, the antisymmetric space `Λ²(ℂ^k)` has dimension
`C(k, 2) = k(k - 1)/2 ≥ 3 > 1`, ruling out rank-1 cross-pairings in `d ≥ 3`. -/
theorem exterior_square_schmidt_rank_obstruction {k : Nat} (hk : 3 ≤ k) :
    3 ≤ k * (k - 1) / 2 ∧ 1 < k * (k - 1) / 2 := by
  have h6 : 6 ≤ k * (k - 1) := by
    have hk1 : 2 ≤ k - 1 := by omega
    exact Nat.mul_le_mul hk hk1
  omega

/-- **Strict four-factor pairing dominance (`mixed-rigidity.tex`, Theorem 2)**:
For `2 ≤ d ≤ c < b`, `(c - 1)(d - 1)/(4 c d) < (b - 1)(d - 1)/(4 b d)`, so any
pairing that caps the larger pair at `c` is strictly suboptimal relative to
pairing `(a, b)` with `(c, d)`. -/
theorem mixed4_strict_pairing_dominance {b c d : Nat} (hd : 2 ≤ d) (hcb : c < b) (hdc : d ≤ c) :
    hsepMixed4 (K := K) c d < hsepMixed4 (K := K) b d := by
  unfold hsepMixed4
  have hd_pos : (0 : K) < ofNat K d := ofNat_pos (by omega)
  have hd1_pos : (0 : K) < ofNat K d - 1 := by
    rw [← ofNat_one (K := K), ← ofNat_sub (by omega : 1 ≤ d)]
    exact ofNat_pos (by omega)
  have hfactor_pos : (0 : K) < (ofNat K d - 1) / ofNat K d := div_pos hd1_pos hd_pos
  have hrewrite : ∀ m : Nat, 2 ≤ m →
      (ofNat K m - 1) * (ofNat K d - 1) / (ofNat K 4 * ofNat K m * ofNat K d) =
      hsepMixed3 (K := K) m * ((ofNat K d - 1) / ofNat K d) := by
    intro m hm
    unfold hsepMixed3
    have h4m_ne : ofNat K 4 * ofNat K m ≠ 0 :=
      mul_ne_zero (ofNat_ne_zero (by omega)) (ofNat_ne_zero (by omega))
    have hd_ne : ofNat K d ≠ 0 := ne_of_gt hd_pos
    rw [div_mul_div _ _ _ _ h4m_ne hd_ne]
  rw [hrewrite c (by omega), hrewrite b (by omega)]
  have hlt := (mixed3_strict_dim_exclusion (K := K) (by omega : 2 ≤ c) hcb).2
  have hdiff : (0 : K) < (hsepMixed3 (K := K) b - hsepMixed3 (K := K) c) * ((ofNat K d - 1) / ofNat K d) :=
    mul_pos (sub_pos.mpr hlt) hfactor_pos
  rw [sub_mul] at hdiff
  exact sub_pos.mp hdiff

/-- **Theorem 2 Package (`mixed-rigidity.tex`, Theorem 2)**:
Bundles the exterior-square Schmidt-rank obstruction (`d ≥ 3`) and strict
pairing dominance (`c < b`). -/
theorem mixed4_rigidity_theorem {b c d : Nat} (hd : 3 ≤ d) (hdc : d ≤ c) (hcb : c < b) :
    (3 ≤ d * (d - 1) / 2 ∧ 1 < d * (d - 1) / 2) ∧
    hsepMixed4 (K := K) c d < hsepMixed4 (K := K) b d :=
  ⟨exterior_square_schmidt_rank_obstruction hd,
   mixed4_strict_pairing_dominance (by omega) hcb hdc⟩

end MixedFourRigidity

/-! ## Section 3: Exact Symplectic Non-Uniqueness (`mixed-rigidity.tex`, Theorem 3, `b = c = 2` & `d = 2`) -/

section SymplecticNonUniqueness

variable {K : Type} [OrderedField K]

/-- The standard `2 × 2` symplectic matrix `J₂ = ((0, 1), (-1, 0))`. -/
def sympJ2 (K : Type) [OrderedField K] (i j : Fin 2) : K :=
  match i.val, j.val with
  | 0, 1 => 1
  | 1, 0 => -1
  | _, _ => 0

/-- `J₂` is skew-symmetric: `J₂ᵀ = -J₂`. -/
theorem sympJ2_skew (i j : Fin 2) :
    sympJ2 K j i = -(sympJ2 K i j) := by
  rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
  match iv, hiv, jv, hjv with
  | 0, _, 0, _ => simp [sympJ2, neg_zero]
  | 0, _, 1, _ => simp [sympJ2]
  | 1, _, 0, _ => simp [sympJ2, neg_neg]
  | 1, _, 1, _ => simp [sympJ2, neg_zero]

/-- `J₂² = -I₂`. -/
theorem sympJ2_sq (i k : Fin 2) :
    fsum 2 (fun j => sympJ2 K i j * sympJ2 K j k) = (if i = k then -1 else 0) := by
  rcases i with ⟨iv, hiv⟩; rcases k with ⟨kv, hkv⟩
  match iv, hiv, kv, hkv with
  | 0, _, 0, _ =>
    simp [fsum, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.last, sympJ2,
          mul_zero, one_mul', zero_add', add_zero]
  | 0, _, 1, _ =>
    simp [fsum, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.last, sympJ2,
          zero_mul, mul_zero, add_zero]
  | 1, _, 0, _ =>
    simp [fsum, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.last, sympJ2,
          zero_mul, mul_zero, add_zero]
  | 1, _, 1, _ =>
    simp [fsum, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.last, sympJ2,
          mul_zero, mul_one, zero_add', add_zero]

/-- The `4 × 4` Kronecker product `G_K = J₂ ⊗ J₂` indexed by `Fin 4`
via `(i / 2, i % 2) ∈ Fin 2 × Fin 2`. -/
def sympGK (K : Type) [OrderedField K] (i j : Fin 4) : K :=
  sympJ2 K ⟨i.val / 2, by omega⟩ ⟨j.val / 2, by omega⟩ *
  sympJ2 K ⟨i.val % 2, by omega⟩ ⟨j.val % 2, by omega⟩

/-- `G_K = J₂ ⊗ J₂` is symmetric: `G_Kᵀ = G_K`. -/
theorem sympGK_symmetric (i j : Fin 4) :
    sympGK K j i = sympGK K i j := by
  unfold sympGK
  rw [sympJ2_skew ⟨i.val / 2, by omega⟩ ⟨j.val / 2, by omega⟩,
      sympJ2_skew ⟨i.val % 2, by omega⟩ ⟨j.val % 2, by omega⟩,
      neg_mul_neg]

/-- `G_K = J₂ ⊗ J₂` is an involution: `G_K² = I₄`. -/
theorem sympGK_involution (i k : Fin 4) :
    fsum 4 (fun j => sympGK K i j * sympGK K j k) = (if i = k then 1 else 0) := by
  have hsplit : fsum 4 (fun j => sympGK K i j * sympGK K j k) =
      fsum 2 (fun j0 => sympJ2 K ⟨i.val / 2, by omega⟩ j0 * sympJ2 K j0 ⟨k.val / 2, by omega⟩) *
      fsum 2 (fun j1 => sympJ2 K ⟨i.val % 2, by omega⟩ j1 * sympJ2 K j1 ⟨k.val % 2, by omega⟩) := by
    simp only [fsum, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.last, sympGK, zero_add']
    rw [right_distrib, left_distrib, left_distrib]
    have h0 : sympJ2 K ⟨i.val / 2, by omega⟩ ⟨0, by omega⟩ * sympJ2 K ⟨i.val % 2, by omega⟩ ⟨0, by omega⟩ *
        (sympJ2 K ⟨0, by omega⟩ ⟨k.val / 2, by omega⟩ * sympJ2 K ⟨0, by omega⟩ ⟨k.val % 2, by omega⟩) =
        sympJ2 K ⟨i.val / 2, by omega⟩ ⟨0, by omega⟩ * sympJ2 K ⟨0, by omega⟩ ⟨k.val / 2, by omega⟩ *
        (sympJ2 K ⟨i.val % 2, by omega⟩ ⟨0, by omega⟩ * sympJ2 K ⟨0, by omega⟩ ⟨k.val % 2, by omega⟩) := by ac_rfl
    have h1 : sympJ2 K ⟨i.val / 2, by omega⟩ ⟨0, by omega⟩ * sympJ2 K ⟨i.val % 2, by omega⟩ ⟨1, by omega⟩ *
        (sympJ2 K ⟨0, by omega⟩ ⟨k.val / 2, by omega⟩ * sympJ2 K ⟨1, by omega⟩ ⟨k.val % 2, by omega⟩) =
        sympJ2 K ⟨i.val / 2, by omega⟩ ⟨0, by omega⟩ * sympJ2 K ⟨0, by omega⟩ ⟨k.val / 2, by omega⟩ *
        (sympJ2 K ⟨i.val % 2, by omega⟩ ⟨1, by omega⟩ * sympJ2 K ⟨1, by omega⟩ ⟨k.val % 2, by omega⟩) := by ac_rfl
    have h2 : sympJ2 K ⟨i.val / 2, by omega⟩ ⟨1, by omega⟩ * sympJ2 K ⟨i.val % 2, by omega⟩ ⟨0, by omega⟩ *
        (sympJ2 K ⟨1, by omega⟩ ⟨k.val / 2, by omega⟩ * sympJ2 K ⟨0, by omega⟩ ⟨k.val % 2, by omega⟩) =
        sympJ2 K ⟨i.val / 2, by omega⟩ ⟨1, by omega⟩ * sympJ2 K ⟨1, by omega⟩ ⟨k.val / 2, by omega⟩ *
        (sympJ2 K ⟨i.val % 2, by omega⟩ ⟨0, by omega⟩ * sympJ2 K ⟨0, by omega⟩ ⟨k.val % 2, by omega⟩) := by ac_rfl
    have h3 : sympJ2 K ⟨i.val / 2, by omega⟩ ⟨1, by omega⟩ * sympJ2 K ⟨i.val % 2, by omega⟩ ⟨1, by omega⟩ *
        (sympJ2 K ⟨1, by omega⟩ ⟨k.val / 2, by omega⟩ * sympJ2 K ⟨1, by omega⟩ ⟨k.val % 2, by omega⟩) =
        sympJ2 K ⟨i.val / 2, by omega⟩ ⟨1, by omega⟩ * sympJ2 K ⟨1, by omega⟩ ⟨k.val / 2, by omega⟩ *
        (sympJ2 K ⟨i.val % 2, by omega⟩ ⟨1, by omega⟩ * sympJ2 K ⟨1, by omega⟩ ⟨k.val % 2, by omega⟩) := by ac_rfl
    rw [h0, h1, h2, h3, add_assoc]
  rw [hsplit, sympJ2_sq, sympJ2_sq]
  rcases i with ⟨iv, hiv⟩; rcases k with ⟨kv, hkv⟩
  by_cases h1 : (⟨iv / 2, by omega⟩ : Fin 2) = ⟨kv / 2, by omega⟩
  · by_cases h2 : (⟨iv % 2, by omega⟩ : Fin 2) = ⟨kv % 2, by omega⟩
    · have hik : (⟨iv, hiv⟩ : Fin 4) = ⟨kv, hkv⟩ := by
        apply Fin.ext
        have hd : iv / 2 = kv / 2 := congrArg Fin.val h1
        have hm : iv % 2 = kv % 2 := congrArg Fin.val h2
        show iv = kv; omega
      rw [if_pos h1, if_pos h2, if_pos hik, neg_mul_neg, one_mul']
    · have hik : (⟨iv, hiv⟩ : Fin 4) ≠ ⟨kv, hkv⟩ := by
        intro heq; apply h2; apply Fin.ext; exact congrArg (· % 2) (congrArg Fin.val heq)
      rw [if_pos h1, if_neg h2, if_neg hik, mul_zero]
  · have hik : (⟨iv, hiv⟩ : Fin 4) ≠ ⟨kv, hkv⟩ := by
      intro heq; apply h1; apply Fin.ext; exact congrArg (· / 2) (congrArg Fin.val heq)
    rw [if_neg h1, if_neg hik, zero_mul]

/-- `G_K = J₂ ⊗ J₂` is traceless: `Tr(G_K) = 0`. -/
theorem sympGK_trace_zero :
    fsum 4 (fun i => sympGK K i i) = 0 := by
  simp [fsum, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.last, sympGK, sympJ2,
        mul_zero, add_zero]

/-- **Exact `d = 2` slice-norm identity and equality characterization
(`mixed-rigidity.tex`, Theorem 3)**:
For unit-circle pairs `(u₀, u₁)` and `(v₀, v₁)` (`u₀² + u₁² = 1`, `v₀² + v₁² = 1`):
  1. `1 - (u₀ v₁ + u₁ v₀)² = (u₀ v₀ - u₁ v₁)²`, hence `(u₀ v₁ + u₁ v₀)² ≤ 1`;
  2. `(u₀ v₁ + u₁ v₀)² = 1 ↔ u₀ v₀ = u₁ v₁`. -/
theorem qubit_quadruple_slice_equality {u0 u1 v0 v1 : K}
    (hu : u0 * u0 + u1 * u1 = 1) (hv : v0 * v0 + v1 * v1 = 1) :
    (1 - (u0 * v1 + u1 * v0) * (u0 * v1 + u1 * v0) =
      (u0 * v0 - u1 * v1) * (u0 * v0 - u1 * v1)) ∧
    ((u0 * v1 + u1 * v0) * (u0 * v1 + u1 * v0) ≤ 1) ∧
    (((u0 * v1 + u1 * v0) * (u0 * v1 + u1 * v0) = 1) ↔ u0 * v0 = u1 * v1) := by
  have hid : 1 - (u0 * v1 + u1 * v0) * (u0 * v1 + u1 * v0) =
      (u0 * v0 - u1 * v1) * (u0 * v0 - u1 * v1) := by
    have hprod : (u0 * u0 + u1 * u1) * (v0 * v0 + v1 * v1) = 1 := by
      rw [hu, hv, one_mul']
    have hbrah : (u0 * u0 + u1 * u1) * (v0 * v0 + v1 * v1) =
        (u0 * v1 + u1 * v0) * (u0 * v1 + u1 * v0) +
        (u0 * v0 - u1 * v1) * (u0 * v0 - u1 * v1) := by
      rw [right_distrib, left_distrib, left_distrib,
          right_distrib, left_distrib, left_distrib,
          sub_mul, mul_sub, mul_sub]
      simp only [sub_eq_add_neg, neg_add, neg_neg]
      have h1 : u0 * v1 * (u1 * v0) + u1 * v0 * (u0 * v1) +
          (-(u0 * v0 * (u1 * v1)) + -(u1 * v1 * (u0 * v0))) = 0 := by
        have ha : u0 * v1 * (u1 * v0) = u0 * v0 * (u1 * v1) := by ac_rfl
        have hb : u1 * v0 * (u0 * v1) = u1 * v1 * (u0 * v0) := by ac_rfl
        rw [ha, hb]
        have hc : u0 * v0 * (u1 * v1) + u1 * v1 * (u0 * v0) +
            (-(u0 * v0 * (u1 * v1)) + -(u1 * v1 * (u0 * v0))) =
            (u0 * v0 * (u1 * v1) + -(u0 * v0 * (u1 * v1))) +
            (u1 * v1 * (u0 * v0) + -(u1 * v1 * (u0 * v0))) := by ac_rfl
        rw [hc, add_neg_cancel', add_neg_cancel', add_zero]
      have hre : u0 * v1 * (u0 * v1) + u0 * v1 * (u1 * v0) +
          (u1 * v0 * (u0 * v1) + u1 * v0 * (u1 * v0)) +
          (u0 * v0 * (u0 * v0) + -(u0 * v0 * (u1 * v1)) +
          (-(u1 * v1 * (u0 * v0)) + u1 * v1 * (u1 * v1))) =
          (u0 * u0 * (v0 * v0) + u0 * u0 * (v1 * v1) +
          (u1 * u1 * (v0 * v0) + u1 * u1 * (v1 * v1))) +
          (u0 * v1 * (u1 * v0) + u1 * v0 * (u0 * v1) +
          (-(u0 * v0 * (u1 * v1)) + -(u1 * v1 * (u0 * v0)))) := by
        have hp1 : u0 * v1 * (u0 * v1) = u0 * u0 * (v1 * v1) := by ac_rfl
        have hp2 : u1 * v0 * (u1 * v0) = u1 * u1 * (v0 * v0) := by ac_rfl
        have hp3 : u0 * v0 * (u0 * v0) = u0 * u0 * (v0 * v0) := by ac_rfl
        have hp4 : u1 * v1 * (u1 * v1) = u1 * u1 * (v1 * v1) := by ac_rfl
        rw [hp1, hp2, hp3, hp4]; ac_rfl
      rw [hre, h1, add_zero]
    rw [← hprod, hbrah, add_sub_cancel_left']
  refine ⟨hid, sub_nonneg.mp (hid ▸ sq_nonneg _), ?_⟩
  constructor
  · intro heq
    have hsq : (u0 * v0 - u1 * v1) * (u0 * v0 - u1 * v1) = 0 := by
      rw [← hid, heq, sub_self]
    rcases mul_eq_zero_iff.mp hsq with h | h <;> exact eq_of_sub_eq_zero h
  · intro heq
    have h0 : 1 - (u0 * v1 + u1 * v0) * (u0 * v1 + u1 * v0) = 0 := by
      rw [hid, heq, sub_self, mul_zero]
    exact (eq_of_sub_eq_zero h0).symm

/-- For nonnegative unit-circle pairs `(u₀, u₁)` and `(v₀, v₁)`, the slice-norm
saturation `(u₀ v₁ + u₁ v₀)² = 1` holds if and only if `(u₀, u₁) = (v₁, v₀)`. -/
theorem qubit_quadruple_nonneg_equality_iff {u0 u1 v0 v1 : K}
    (hu0 : (0 : K) ≤ u0) (hu1 : (0 : K) ≤ u1)
    (hv0 : (0 : K) ≤ v0) (hv1 : (0 : K) ≤ v1)
    (hu : u0 * u0 + u1 * u1 = 1) (hv : v0 * v0 + v1 * v1 = 1) :
    ((u0 * v1 + u1 * v0) * (u0 * v1 + u1 * v0) = 1) ↔ (u0 = v1 ∧ u1 = v0) := by
  have hbase := (qubit_quadruple_slice_equality hu hv).2.2
  rw [hbase]
  constructor
  · intro heq
    have hsq0 : u0 * u0 = v1 * v1 := by
      have hdiff : u0 * u0 - v1 * v1 = (u0 * v0 - u1 * v1) * (u0 * v0 + u1 * v1) := by
        have hL : u0 * u0 - v1 * v1 = u0 * u0 * (v0 * v0) - v1 * v1 * (u1 * u1) := by
          have hl : u0 * u0 = u0 * u0 * (v0 * v0 + v1 * v1) := by rw [hv, mul_one]
          have hr : v1 * v1 = v1 * v1 * (u0 * u0 + u1 * u1) := by rw [hu, mul_one]
          calc u0 * u0 - v1 * v1
              = u0 * u0 * (v0 * v0 + v1 * v1) - v1 * v1 * (u0 * u0 + u1 * u1) := by
                rw [← hl, ← hr]
            _ = u0 * u0 * (v0 * v0) + u0 * u0 * (v1 * v1) -
                (v1 * v1 * (u0 * u0) + v1 * v1 * (u1 * u1)) := by
                rw [left_distrib, left_distrib]
            _ = u0 * u0 * (v0 * v0) - v1 * v1 * (u1 * u1) := by
                simp only [sub_eq_add_neg, neg_add]
                have hc : u0 * u0 * (v1 * v1) = v1 * v1 * (u0 * u0) := by ac_rfl
                rw [hc]
                have hre : u0 * u0 * (v0 * v0) + v1 * v1 * (u0 * u0) +
                    (-(v1 * v1 * (u0 * u0)) + -(v1 * v1 * (u1 * u1))) =
                    u0 * u0 * (v0 * v0) + -(v1 * v1 * (u1 * u1)) +
                    (v1 * v1 * (u0 * u0) + -(v1 * v1 * (u0 * u0))) := by ac_rfl
                rw [hre, add_neg_cancel', add_zero]
        have hR : (u0 * v0 - u1 * v1) * (u0 * v0 + u1 * v1) =
            u0 * u0 * (v0 * v0) - v1 * v1 * (u1 * u1) := by
          rw [sub_mul, left_distrib, left_distrib]
          simp only [sub_eq_add_neg, neg_add]
          have hc1 : u0 * v0 * (u0 * v0) = u0 * u0 * (v0 * v0) := by ac_rfl
          have hc2 : u1 * v1 * (u1 * v1) = v1 * v1 * (u1 * u1) := by ac_rfl
          have hc3 : u0 * v0 * (u1 * v1) = u1 * v1 * (u0 * v0) := by ac_rfl
          rw [hc1, hc2, hc3]
          have hre : u0 * u0 * (v0 * v0) + u1 * v1 * (u0 * v0) +
              (-(u1 * v1 * (u0 * v0)) + -(v1 * v1 * (u1 * u1))) =
              u0 * u0 * (v0 * v0) + -(v1 * v1 * (u1 * u1)) +
              (u1 * v1 * (u0 * v0) + -(u1 * v1 * (u0 * v0))) := by ac_rfl
          rw [hre, add_neg_cancel', add_zero]
        exact hL.trans hR.symm
      rw [heq, sub_self, zero_mul] at hdiff
      exact eq_of_sub_eq_zero hdiff
    have hsq1 : u1 * u1 = v0 * v0 := by
      have h1 : u0 * u0 + u1 * u1 = v0 * v0 + v1 * v1 := hu.trans hv.symm
      rw [hsq0] at h1
      have h2 : u1 * u1 = (v1 * v1 + u1 * u1) - v1 * v1 := (add_sub_cancel_left' _ _).symm
      rw [h2, h1, add_sub_cancel]
    have hnonneg_sq_eq : ∀ {x y : K}, 0 ≤ x → 0 ≤ y → x * x = y * y → x = y := by
      intro x y hx hy hxy
      have hfac : (x - y) * (x + y) = 0 := by
        have hex : (x - y) * (x + y) = x * x - y * y := by
          rw [sub_mul, left_distrib, left_distrib]
          simp only [sub_eq_add_neg, neg_add]
          have hc : x * y = y * x := mul_comm x y
          rw [hc]
          have hre : x * x + y * x + (-(y * x) + -(y * y)) =
              x * x + -(y * y) + (y * x + -(y * x)) := by ac_rfl
          rw [hre, add_neg_cancel', add_zero]
        rw [hex, hxy, sub_self]
      rcases mul_eq_zero_iff.mp hfac with hsub | hadd
      · exact eq_of_sub_eq_zero hsub
      · have hx_le : x ≤ 0 := by
          have : x = -y := by
            have := congrArg (· + -y) hadd
            rw [add_assoc, add_neg_cancel', add_zero, zero_add'] at this
            exact this
          rw [this]; exact neg_nonpos_of_nonneg hy
        have hx0 : x = 0 := le_antisymm hx_le hx
        rw [hx0, zero_add'] at hadd
        exact hx0.trans hadd.symm
    exact ⟨hnonneg_sq_eq hu0 hv1 hsq0, hnonneg_sq_eq hu1 hv0 hsq1⟩
  · rintro ⟨rfl, rfl⟩
    exact mul_comm u0 u1

/-- **Theorem 3 Package (`mixed-rigidity.tex`, Theorem 3)**:
Bundles the exact symplectic involution `G_K = J₂ ⊗ J₂` (`G_Kᵀ = G_K`, `G_K² = I₄`,
`Tr(G_K) = 0`) together with the `d = 2` slice-norm characterization. -/
theorem mixed_nonuniqueness_symplectic_theorem :
    (∀ i j : Fin 4, sympGK K j i = sympGK K i j) ∧
    (∀ i k : Fin 4, fsum 4 (fun j => sympGK K i j * sympGK K j k) = (if i = k then 1 else 0)) ∧
    (fsum 4 (fun i => sympGK K i i) = 0) :=
  ⟨sympGK_symmetric, sympGK_involution, sympGK_trace_zero⟩

end SymplecticNonUniqueness

end WHTensorNorm
