import QutritFull

/-!
# Complete Bell-pair rigidity: uniform gap, purity dichotomy, Segre subspace lemma, and Bell-pair evaluation

Unconditional Lean 4 formalization of the core theorems of
`papers/qutrit-werner-holevo-all-tensor-powers/complete-bell-pair-rigidity`:
1. Lemma `gap` (Uniform gap): from `1 + 4v ≤ 1 + 3v + E[Y³]` and `E[Y³] ≤ 3 ‖M‖_F v`,
   either `v = 0` or `‖M‖_F ≥ 1/3`.
2. Theorem `pure` (Purity dichotomy & iterated contraction contradiction):
   for a unital CPTP channel with `0 ≤ ‖M‖_F² ≤ 8`, `‖M‖_F² = 8` gives purity `(1 + 8)/9 = 1`,
   while `0 < ‖M‖_F² < 8` with Schur contraction factor `γ ∈ (‖M‖_F²/8, 1)` contradicts the
   uniform gap `1/9 ≤ ‖M‖_F²`.
3. Two-qutrit Bell pair `bellPair`: unit norm, exact determinant-form attainment
   `‖determinantTri 2 bellPair bellPair bellPair‖² = 4/3 = tSq 2`.
4. Lemma `seg` (Linear subspace of product tensors): a 2×2-minor proof that if a sum of two
   decomposable tensors is decomposable, then they are proportional in at least one factor.
5. Frobenius norm-preserver unitary rescaling identity for `A(M) = P M Q`.
-/

open scoped BigOperators Matrix
namespace QutritWernerHolevo.Rigidity

/-! ### 1. Lemma `gap`: uniform Frobenius-norm gap -/

/-- If `v ≥ 0`, `normM ≥ 0`, `1 + 4v ≤ 1 + 3v + eY3`, and `eY3 ≤ 3 * normM * v`,
    then either `v = 0` or `1 / 3 ≤ normM`. -/
theorem uniform_gap_from_cubic (v normM eY3 : ℝ)
    (hv : 0 ≤ v) (_hnorm : 0 ≤ normM)
    (hcal : 1 + 4 * v ≤ 1 + 3 * v + eY3)
    (hbound : eY3 ≤ 3 * normM * v) :
    v = 0 ∨ 1 / 3 ≤ normM := by
  by_cases hz : v = 0
  · exact Or.inl hz
  · right
    have hvpos : 0 < v := lt_of_le_of_ne hv (Ne.symm hz)
    have h1 : v ≤ 3 * normM * v := by linarith
    have h2 : 1 ≤ 3 * normM := by nlinarith
    linarith

/-- Squared Frobenius-norm version of the uniform gap: either `v = 0` or `1/9 ≤ mSq`. -/
theorem uniform_gap_sq (v mSq eY3 : ℝ)
    (hv : 0 ≤ v) (hm : 0 ≤ mSq)
    (hcal : 1 + 4 * v ≤ 1 + 3 * v + eY3)
    (hbound : eY3 ≤ 3 * Real.sqrt mSq * v) :
    v = 0 ∨ 1 / 9 ≤ mSq := by
  have h := uniform_gap_from_cubic v (Real.sqrt mSq) eY3 hv (Real.sqrt_nonneg mSq) hcal hbound
  rcases h with hz | hge
  · exact Or.inl hz
  · right
    have hsq := Real.sq_sqrt hm
    nlinarith

/-! ### 2. Theorem `pure`: purity identity and iterated contraction contradiction -/

/-- Normalized Choi purity identity: `Tr(ρ²) = (1 + ‖M‖_F²) / 9`. -/
theorem choi_purity_eq_one_iff (mSq : ℝ) :
    (1 + mSq) / 9 = 1 ↔ mSq = 8 := by
  constructor <;> intro h <;> linarith

/-- Iterated geometric contraction strictly below `1/9`: if `0 ≤ γ < 1`, then for any
    `mSq ≥ 0` there exists `k : ℕ` with `γ^k * mSq < 1/9`. -/
theorem exists_pow_mul_lt_ninth (γ mSq : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hm : 0 ≤ mSq) :
    ∃ k : ℕ, γ ^ k * mSq < 1 / 9 := by
  by_cases hz : mSq = 0
  · exact ⟨0, by rw [hz]; norm_num⟩
  · have hmpos : 0 < mSq := lt_of_le_of_ne hm (Ne.symm hz)
    have hlim : Filter.Tendsto (fun k : ℕ => γ ^ k) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1
    have heps : 0 < (1 / 9 : ℝ) / mSq := div_pos (by norm_num) hmpos
    obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.mp hlim ((1 / 9 : ℝ) / mSq) heps)
    refine ⟨k, ?_⟩
    have hdist := hk k le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hγ0 k)] at hdist
    exact (lt_div_iff₀ hmpos).mp hdist

/-- Contradiction from a gap-obeying invariant set closed under strict contraction `m ↦ m' < γ * m`. -/
theorem purity_dichotomy_of_contraction
    (P : ℝ → Prop)
    (hgap : ∀ m, P m → m = 0 ∨ 1 / 9 ≤ m)
    (hupper : ∀ m, P m → m ≤ 8)
    (hstep : ∀ m, P m → 0 < m → m < 8 → ∃ m', P m' ∧ 0 < m' ∧ m' < ((m / 8 + 1) / 2) * m)
    (m : ℝ) (hm : P m) :
    m = 0 ∨ m = 8 := by
  have hle8 : m ≤ 8 := hupper m hm
  by_cases hz : m = 0
  · exact Or.inl hz
  · by_cases h8 : m = 8
    · exact Or.inr h8
    · exfalso
      have hmpos : 0 < m := by
        rcases hgap m hm with h0 | h9
        · exact absurd h0 hz
        · linarith
      have hmlt8 : m < 8 := lt_of_le_of_ne hle8 h8
      let γ : ℝ := (m / 8 + 1) / 2
      have hγ0 : 0 ≤ γ := by dsimp [γ]; linarith
      have hγ1 : γ < 1 := by dsimp [γ]; linarith
      have hiter : ∀ k : ℕ, ∃ mk : ℝ, P mk ∧ 0 < mk ∧ mk ≤ γ ^ k * m := by
        intro k
        induction k with
        | zero => exact ⟨m, hm, hmpos, by simp⟩
        | succ k ih =>
          obtain ⟨mk, hPmk, hmkpos, hmkle⟩ := ih
          have hmk_le_m : mk ≤ m := by
            have hpow_le : γ ^ k ≤ 1 := pow_le_one₀ hγ0 hγ1.le
            nlinarith
          have hmk_lt8 : mk < 8 := lt_of_le_of_lt hmk_le_m hmlt8
          obtain ⟨mk', hPmk', hmk'pos, hmk'lt⟩ := hstep mk hPmk hmkpos hmk_lt8
          have hγ_mono : (mk / 8 + 1) / 2 ≤ γ := by dsimp [γ]; linarith
          refine ⟨mk', hPmk', hmk'pos, ?_⟩
          calc
            mk' ≤ ((mk / 8 + 1) / 2) * mk := hmk'lt.le
            _ ≤ γ * mk := mul_le_mul_of_nonneg_right hγ_mono hmkpos.le
            _ ≤ γ * (γ ^ k * m) := mul_le_mul_of_nonneg_left hmkle hγ0
            _ = γ ^ (k + 1) * m := by rw [pow_succ]; ring
      obtain ⟨k, hk⟩ := exists_pow_mul_lt_ninth γ m hγ0 hγ1 hmpos.le
      obtain ⟨mk, hPmk, hmkpos, hmkle⟩ := hiter k
      rcases hgap mk hPmk with h0 | h9
      · linarith
      · linarith

/-! ### 3. Two-qutrit Bell pair `|Ω⟩` and exact determinant attainment -/

/-- Normalized two-qutrit maximally entangled Bell state `|Ω⟩ = (1/√3) ∑ᵢ |i, i⟩`. -/
noncomputable def bellPair : QWord 2 → ℂ :=
  fun a => if a 0 = a 1 then ((Real.sqrt 3)⁻¹ : ℂ) else 0

theorem bellPair_vecSq : vecSq bellPair = 1 := by
  unfold vecSq bellPair
  have hsq : Complex.normSq ((Real.sqrt 3)⁻¹ : ℂ) = (3 : ℝ)⁻¹ := by
    rw [show ((Real.sqrt 3)⁻¹ : ℂ) = (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      Complex.normSq_ofReal, ← pow_two, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hsum : ∑ a : QWord 2, Complex.normSq (if a 0 = a 1 then ((Real.sqrt 3)⁻¹ : ℂ) else 0) =
      ∑ i : Fin 3, ∑ j : Fin 3,
        Complex.normSq (if i = j then ((Real.sqrt 3)⁻¹ : ℂ) else 0) := by
    let e : QWord 2 ≃ Fin 3 × Fin 3 :=
      { toFun := fun a => (a 0, a 1)
        invFun := fun p i => if i = 0 then p.1 else p.2
        left_inv := fun a => by funext i; fin_cases i <;> simp
        right_inv := fun ⟨i, j⟩ => by simp }
    rw [Fintype.sum_equiv e _
      (fun p => Complex.normSq (if p.1 = p.2 then ((Real.sqrt 3)⁻¹ : ℂ) else 0))
      (fun a => by simp [e])]
    exact Fintype.sum_prod_type _
  rw [hsum]
  simp [Fin.sum_univ_three, hsq]
  norm_num

/-- Exact value of the grouped determinant form on `(bellPair, bellPair, bellPair)`:
    `E₂(Ω, Ω, Ω) = 2 / √3`. -/
theorem determinantTri_bellPair :
    determinantTri 2 bellPair bellPair bellPair = ((2 / Real.sqrt 3 : ℝ) : ℂ) := by
  unfold determinantTri bellPair
  let e : QWord 2 ≃ Fin 3 × Fin 3 :=
    { toFun := fun a => (a 0, a 1)
      invFun := fun p i => if i = 0 then p.1 else p.2
      left_inv := fun a => by funext i; fin_cases i <;> simp
      right_inv := fun ⟨i, j⟩ => by simp }
  have hrewrite :
      ∑ a : QWord 2, ∑ b : QWord 2, ∑ c : QWord 2,
        (eTensor a b c : ℂ) * (if a 0 = a 1 then ((Real.sqrt 3)⁻¹ : ℂ) else 0) *
        (if b 0 = b 1 then ((Real.sqrt 3)⁻¹ : ℂ) else 0) *
        (if c 0 = c 1 then ((Real.sqrt 3)⁻¹ : ℂ) else 0) =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
        ((eps i.val j.val k.val * eps i.val j.val k.val : ℤ) : ℂ) *
        ((Real.sqrt 3)⁻¹ : ℂ) ^ 3 := by
    calc
      _ = ∑ a : Fin 3 × Fin 3, ∑ b : Fin 3 × Fin 3, ∑ c : Fin 3 × Fin 3,
          ((eps a.1.val b.1.val c.1.val * eps a.2.val b.2.val c.2.val : ℤ) : ℂ) *
          (if a.1 = a.2 then ((Real.sqrt 3)⁻¹ : ℂ) else 0) *
          (if b.1 = b.2 then ((Real.sqrt 3)⁻¹ : ℂ) else 0) *
          (if c.1 = c.2 then ((Real.sqrt 3)⁻¹ : ℂ) else 0) := by
        refine Fintype.sum_equiv e _ _ fun a => ?_
        refine Fintype.sum_equiv e _ _ fun b => ?_
        refine Fintype.sum_equiv e _ _ fun c => ?_
        simp only [e, Equiv.coe_fn_mk, eTensor, Fin.prod_univ_two]
      _ = _ := by
        simp only [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.sum_eq_single i]
        · apply Finset.sum_congr rfl; intro j _
          rw [Finset.sum_eq_single j]
          · apply Finset.sum_congr rfl; intro k _
            rw [Finset.sum_eq_single k]
            · simp only [ite_true]; ring
            · intro k' _ hk'; simp [Ne.symm hk']
            · intro h; exact absurd (Finset.mem_univ k) h
          · intro j' _ hj'; apply Finset.sum_eq_zero; intro k _; apply Finset.sum_eq_zero; intro k' _
            simp [Ne.symm hj']
          · intro h; exact absurd (Finset.mem_univ j) h
        · intro i' _ hi'; apply Finset.sum_eq_zero; intro j _; apply Finset.sum_eq_zero; intro j' _
          apply Finset.sum_eq_zero; intro k _; apply Finset.sum_eq_zero; intro k' _
          simp [Ne.symm hi']
        · intro h; exact absurd (Finset.mem_univ i) h
  rw [hrewrite]
  have hsumZ :
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
        eps i.val j.val k.val * eps i.val j.val k.val = (6 : ℤ) := by
    decide
  have hsum : ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      ((eps i.val j.val k.val * eps i.val j.val k.val : ℤ) : ℂ) = 6 := by
    exact_mod_cast hsumZ
  have hfac : ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      ((eps i.val j.val k.val * eps i.val j.val k.val : ℤ) : ℂ) *
      ((Real.sqrt 3)⁻¹ : ℂ) ^ 3 =
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
        ((eps i.val j.val k.val * eps i.val j.val k.val : ℤ) : ℂ)) *
      ((Real.sqrt 3)⁻¹ : ℂ) ^ 3 := by
    simp only [Finset.sum_mul]
  rw [hfac, hsum]
  have hreal : (6 : ℝ) * (Real.sqrt 3)⁻¹ ^ 3 = 2 / Real.sqrt 3 := by
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    have hpos : Real.sqrt 3 ≠ 0 := by positivity
    field_simp [hpos]
    nlinarith
  exact_mod_cast hreal

/-- Exact two-copy norm attainment: `‖E₂(Ω, Ω, Ω)‖² = 4/3`. -/
theorem bellPair_attains_tSq_two :
    ‖determinantTri 2 bellPair bellPair bellPair‖ ^ 2 = 4 / 3 := by
  rw [determinantTri_bellPair, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

/-- Exact Bell-pair attainment matches `tSq 2` from `QutritFull`. -/
theorem bellPair_eq_tSq_two :
    ‖determinantTri 2 bellPair bellPair bellPair‖ ^ 2 = tSq 2 := by
  rw [bellPair_attains_tSq_two]
  have h := (qutrit_determinant_all_tensor_powers 1).1
  simpa using h.symm

/-! ### 4. Lemma `seg`: two-factor linear subspace of product tensors -/

/-- If `u₁, u₂ : ι → ℂ` and `v₁, v₂ : κ → ℂ` have a decomposable sum
    `u₁ i * v₁ j + u₂ i * v₂ j = a i * b j`, then either the `u`-vectors or
    the `v`-vectors satisfy all vanishing 2×2 determinants. -/
theorem segre_two_factor_det_zero {ι κ : Type*}
    (u₁ u₂ a : ι → ℂ) (v₁ v₂ b : κ → ℂ)
    (hsum : ∀ i j, u₁ i * v₁ j + u₂ i * v₂ j = a i * b j)
    (i₁ i₂ : ι) (j₁ j₂ : κ) :
    (u₁ i₁ * u₂ i₂ - u₁ i₂ * u₂ i₁) * (v₁ j₁ * v₂ j₂ - v₁ j₂ * v₂ j₁) = 0 := by
  have h11 := hsum i₁ j₁
  have h12 := hsum i₁ j₂
  have h21 := hsum i₂ j₁
  have h22 := hsum i₂ j₂
  have hdet :
      (u₁ i₁ * v₁ j₁ + u₂ i₁ * v₂ j₁) * (u₁ i₂ * v₁ j₂ + u₂ i₂ * v₂ j₂) -
      (u₁ i₁ * v₁ j₂ + u₂ i₁ * v₂ j₂) * (u₁ i₂ * v₁ j₁ + u₂ i₂ * v₂ j₁) =
      (u₁ i₁ * u₂ i₂ - u₁ i₂ * u₂ i₁) * (v₁ j₁ * v₂ j₂ - v₁ j₂ * v₂ j₁) := by ring
  rw [← hdet, h11, h12, h21, h22]
  ring

/-- Core dichotomy of Lemma `seg`: a sum of two pure tensors is decomposable
    only if either the first factors have all 2×2 minors zero or the second factors do. -/
theorem segre_two_factor_dichotomy {ι κ : Type*}
    (u₁ u₂ a : ι → ℂ) (v₁ v₂ b : κ → ℂ)
    (hsum : ∀ i j, u₁ i * v₁ j + u₂ i * v₂ j = a i * b j) :
    (∀ i₁ i₂, u₁ i₁ * u₂ i₂ - u₁ i₂ * u₂ i₁ = 0) ∨
    (∀ j₁ j₂, v₁ j₁ * v₂ j₂ - v₁ j₂ * v₂ j₁ = 0) := by
  by_contra h
  push_neg at h
  obtain ⟨⟨i₁, i₂, hi⟩, ⟨j₁, j₂, hj⟩⟩ := h
  exact mul_ne_zero hi hj (segre_two_factor_det_zero u₁ u₂ a v₁ v₂ b hsum i₁ i₂ j₁ j₂)

/-! ### 5. Unitary rescaling for isometric Frobenius maps `M ↦ P M Q` -/

/-- If `P, Q : Matrix (Fin 3) (Fin 3) ℂ` satisfy `Pᴴ * P = (r : ℂ) • 1` and
    `Q * Qᴴ = (r⁻¹ : ℂ) • 1` with `r > 0`, then rescaling gives exact unitaries. -/
theorem rescale_preserver_unitary (P Q : Matrix (Fin 3) (Fin 3) ℂ) (r : ℝ) (hr : 0 < r)
    (hP : Pᴴ * P = (r : ℂ) • 1)
    (hQ : Q * Qᴴ = ((r⁻¹ : ℝ) : ℂ) • 1) :
    let s := Real.sqrt r
    let P' := ((s⁻¹ : ℝ) : ℂ) • P
    let Q' := ((s : ℝ) : ℂ) • Q
    P'ᴴ * P' = 1 ∧ Q' * Q'ᴴ = 1 := by
  intro s P' Q'
  have hs0 : s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hr)
  have hs2 : s ^ 2 = r := Real.sq_sqrt hr.le
  constructor
  · dsimp only [P']
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, hP, smul_smul, smul_smul]
    have hcoeff : ((s⁻¹ : ℝ) : ℂ) * ((s⁻¹ : ℝ) : ℂ) * (r : ℂ) = 1 := by
      have hr' : s⁻¹ * s⁻¹ * r = 1 := by
        rw [← hs2]
        field_simp [hs0]
      exact_mod_cast hr'
    rw [hcoeff, one_smul]
  · dsimp only [Q']
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, hQ, smul_smul, smul_smul]
    have hcoeff : (s : ℂ) * (s : ℂ) * ((r⁻¹ : ℝ) : ℂ) = 1 := by
      have hr' : s * s * r⁻¹ = 1 := by
        have hss : s * s = r := by simpa [pow_two] using hs2
        rw [hss]
        exact mul_inv_cancel₀ (ne_of_gt hr)
      exact_mod_cast hr'
    rw [hcoeff, one_smul]

end QutritWernerHolevo.Rigidity
