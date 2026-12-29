import Mathlib

/-!
# Exact Even–Odd Spin-Flip Cross-Sector Supports and Single-Classical-Site Exclusion

Formalizes the unconditional results of
`papers/isotropic-zero-error-schmidt/even-spin-flip-single-classical-exclusion/paper.tex`
(`main` commit `2fa76f60084b267da74b247b257fbfc94c773834`):

1. **Section 1 (Exact cross-sector geometry — Theorems 1 & 2)**:
   - Two-projection identities `(Y - I) X = -X (Y - I)`, `X^2 = Y (2 I - Y)`, and
     complement invariance of nonidentity even/odd cross inner products.
   - Real 2×2 canonical principal-angle projector block `P(ρ), P̃(ρ)` with exact
     idempotence, Hermiticity, trace 1, and matched even/odd traces `2(1 + ρ τ)` and `±2 a b`.
   - Doubly stochastic Hermitian spectral rearrangement inequality for all `D : ℕ`,
     giving the exact separate even-sector (`E`) and odd-sector (`O`) intervals (Theorem 1).
   - Simultaneous equal-rank maxima `E_max = (D/2)(r + ∑ ρ_i τ_i) - r²`,
     `O_max = (D/2) ∑ a_i b_i`, exact half-plane linear support `c E + d O ≤ c E_max + |d| O_max`,
     attainment, and odd-`n` face interpolation (Theorem 2).
2. **Section 2 (Three-qubit even-sector and odd-sector constraints — Eqs. 2, 3, 4)**:
   - Rank `(1, 4)` even-sector bound `|x₂| ≤ 4 max(ρ₁, ρ₂) ≤ 4 √((16 - o_Q)/8)` (Eq. 2).
   - Rank `(2, 3)` exact even-sector interval `-2 - 4(v + u - v u) ≤ x₂ ≤ 2 + 4 u (1 + v)` (Eq. 3).
   - Independent rank-3 odd-sector derivation `A₁ ≤ (1 + 2t)² + 2` and
     `c_Q ≥ (2t - 1)² ≥ 1 - 2 u²` (Eq. 4).
3. **Section 3 (All single-classical-site rank-five projectors excluded — Theorem 3 & bounds)**:
   - Exact Bell-endpoint target bound `Ψ*(5^{1/4}/2) > 548` via `0.74767439 < f < 0.74767440`.
   - Single-classical-site Walsh expansion and Eq. (5) master bound with completion-of-squares
     constant `K₀ = 18832/151`.
   - Exhaustive block-pattern bounds: `(0,5) ≤ 517`, `(1,4) ≤ 903604/1661 < 546`,
     `(2,3) ≤ 1742677172/3192895 < 546`, and unified Theorem 3 exclusion for all ordered
     pairs `r + s = 5`.
   - Universal one-body bound `A₁ ≤ 36`, universal `Ψ ≤ 720`, non-single-classical-site
     ensemble weight `> 1/87`, and one-site pinching coherence lower bounds `> 1/1016`
     (aligned axes `> 1/856`).
-/

namespace IsotropicZeroErrorSchmidt.SingleClassicalExclusion

open scoped Matrix BigOperators

/-! ### Section 1: Two-projection identities, canonical blocks, and Theorems 1–2 -/

/-- Two-projection identities and simultaneous complement invariance (Section 1 & Theorem 2):
for any idempotent matrices `P, Pt, Q, Qt` with `Y_P = P + Pt`, `X_P = P - Pt`,
1. `(Y_P - 1) * X_P = -X_P * (Y_P - 1)`,
2. `X_P * X_P = Y_P * (2 - Y_P)`,
3. complementing `P' = 1 - P, Pt' = 1 - Pt` maps `Y_P ↦ 2 - Y_P` and `X_P ↦ -X_P`,
4. simultaneous complementation preserves both `(D/4) Tr(Y_P Y_Q) - r s` and `Tr(X_P X_Q)`. -/
theorem two_projection_identities {n : Type*} [Fintype n] [DecidableEq n]
    (P Pt Q Qt : Matrix n n ℂ)
    (hP : P * P = P) (hPt : Pt * Pt = Pt)
    (r s : ℂ) (hTrP : Matrix.trace (P + Pt) = 2 * r) (hTrQ : Matrix.trace (Q + Qt) = 2 * s) :
    let YP := P + Pt
    let XP := P - Pt
    let YQ := Q + Qt
    let XQ := Q - Qt
    let YP' := (1 - P) + (1 - Pt)
    let XP' := (1 - P) - (1 - Pt)
    let YQ' := (1 - Q) + (1 - Qt)
    let XQ' := (1 - Q) - (1 - Qt)
    (YP - 1) * XP = -XP * (YP - 1) ∧
    XP * XP = YP * (2 - YP) ∧
    YP' = 2 - YP ∧
    XP' = -XP ∧
    ((Fintype.card n : ℂ) / 4) * Matrix.trace (YP' * YQ') -
        ((Fintype.card n : ℂ) - r) * ((Fintype.card n : ℂ) - s) =
      ((Fintype.card n : ℂ) / 4) * Matrix.trace (YP * YQ) - r * s ∧
    Matrix.trace (XP' * XQ') = Matrix.trace (XP * XQ) := by
  intro YP XP YQ XQ YP' XP' YQ' XQ'
  have hAnti : (YP - 1) * XP = -XP * (YP - 1) := by
    have h1 : (P + Pt - 1) * (P - Pt) = P * P - P * Pt + Pt * P - Pt * Pt - P + Pt := by
      noncomm_ring
    have h2 : -(P - Pt) * (P + Pt - 1) = -(P * P) - P * Pt + P + Pt * P + Pt * Pt - Pt := by
      noncomm_ring
    dsimp [YP, XP]
    rw [h1, h2, hP, hPt]
    abel
  have hSq : XP * XP = YP * (2 - YP) := by
    have h1 : (P - Pt) * (P - Pt) = P * P - P * Pt - Pt * P + Pt * Pt := by noncomm_ring
    have h2 : (P + Pt) * (2 - (P + Pt)) =
        2 * P + 2 * Pt - P * P - P * Pt - Pt * P - Pt * Pt := by noncomm_ring
    dsimp [YP, XP]
    rw [h1, h2, hP, hPt]
    noncomm_ring
  have h11 : (1 : Matrix n n ℂ) + 1 = 2 := one_add_one_eq_two
  have hYP' : YP' = 2 - YP := by
    dsimp [YP', YP]
    rw [← h11]
    abel
  have hXP' : XP' = -XP := by
    dsimp [XP', XP]
    abel
  have hYQ' : YQ' = 2 - YQ := by
    dsimp [YQ', YQ]
    rw [← h11]
    abel
  have hXQ' : XQ' = -XQ := by
    dsimp [XQ', XQ]
    abel
  have hEven :
      ((Fintype.card n : ℂ) / 4) * Matrix.trace (YP' * YQ') -
          ((Fintype.card n : ℂ) - r) * ((Fintype.card n : ℂ) - s) =
        ((Fintype.card n : ℂ) / 4) * Matrix.trace (YP * YQ) - r * s := by
    rw [hYP', hYQ']
    have hexp : (2 - YP) * (2 - YQ) = (4 : ℂ) • (1 : Matrix n n ℂ) - (2 : ℂ) • YP -
        (2 : ℂ) • YQ + YP * YQ := by
      have h2m : (2 : Matrix n n ℂ) = (2 : ℂ) • (1 : Matrix n n ℂ) := by
        ext i j; simp [Matrix.ofNat_apply, Matrix.one_apply]
      have h4m : (4 : Matrix n n ℂ) = (4 : ℂ) • (1 : Matrix n n ℂ) := by
        ext i j; simp [Matrix.ofNat_apply, Matrix.one_apply]
      have h22 : (2 : Matrix n n ℂ) * 2 = 4 := by norm_num
      calc
        (2 - YP) * (2 - YQ) = 4 - 2 * YP - 2 * YQ + YP * YQ := by
              rw [sub_mul, mul_sub, mul_sub, h22]; abel
        _ = (4 : ℂ) • (1 : Matrix n n ℂ) - (2 : ℂ) • YP - (2 : ℂ) • YQ + YP * YQ := by
              rw [h4m, h2m]; simp
    rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one]
    dsimp [YP, YQ]
    rw [hTrP, hTrQ]
    ring
  have hOdd : Matrix.trace (XP' * XQ') = Matrix.trace (XP * XQ) := by
    rw [hXP', hXQ', neg_mul_neg]
  exact ⟨hAnti, hSq, hYP', hXP', hEven, hOdd⟩

/-- Canonical 2×2 `Y`-block for principal cosine `ρ ∈ [0, 1]`. -/
noncomputable def canonY (ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![![((1 + ρ : ℝ) : ℂ), 0], ![0, ((1 - ρ : ℝ) : ℂ)]]

/-- Canonical 2×2 `X`-block for principal cosine `ρ ∈ [0, 1]` with `a = √(1 - ρ²)`. -/
noncomputable def canonX (ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![![0, -Complex.I * ((Real.sqrt (1 - ρ ^ 2) : ℝ) : ℂ)],
    ![Complex.I * ((Real.sqrt (1 - ρ ^ 2) : ℝ) : ℂ), 0]]

/-- Canonical 2×2 rank-1 projector `P(ρ) = (Y(ρ) + X(ρ)) / 2`. -/
noncomputable def canonP (ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • (canonY ρ + canonX ρ)

/-- Spin-flipped canonical 2×2 rank-1 projector `P̃(ρ) = (Y(ρ) - X(ρ)) / 2`. -/
noncomputable def canonPt (ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • (canonY ρ - canonX ρ)

/-- Canonical 2×2 principal-angle projector block (Proof of Theorem 2):
for `ρ, τ ∈ [0, 1]`, `canonP ρ` and `canonPt ρ` are Hermitian idempotent rank-1 projectors
summing to `canonY ρ` and differing by `canonX ρ`, with exact matched traces
`Tr(Y(ρ) Y(τ)) = 2(1 + ρ τ)` and `Tr(X(ρ) (±X(τ))) = ±2 √(1 - ρ²) √(1 - τ²)`. -/
theorem canonical_principal_block_projector (ρ τ : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    (canonP ρ)ᴴ = canonP ρ ∧
    canonP ρ * canonP ρ = canonP ρ ∧
    Matrix.trace (canonP ρ) = 1 ∧
    (canonPt ρ)ᴴ = canonPt ρ ∧
    canonPt ρ * canonPt ρ = canonPt ρ ∧
    Matrix.trace (canonPt ρ) = 1 ∧
    canonP ρ + canonPt ρ = canonY ρ ∧
    canonP ρ - canonPt ρ = canonX ρ ∧
    Matrix.trace (canonY ρ * canonY τ) = ((2 * (1 + ρ * τ) : ℝ) : ℂ) ∧
    Matrix.trace (canonX ρ * canonX τ) =
      ((2 * (Real.sqrt (1 - ρ ^ 2) * Real.sqrt (1 - τ ^ 2)) : ℝ) : ℂ) ∧
    Matrix.trace (canonX ρ * (-canonX τ)) =
      -((2 * (Real.sqrt (1 - ρ ^ 2) * Real.sqrt (1 - τ ^ 2)) : ℝ) : ℂ) := by
  have h1mρ : 0 ≤ 1 - ρ ^ 2 := by nlinarith
  have ha2 : (Real.sqrt (1 - ρ ^ 2)) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt h1mρ
  have ha2C : ((Real.sqrt (1 - ρ ^ 2) : ℝ) : ℂ) ^ 2 = 1 - ((ρ : ℂ) ^ 2) := by
    exact_mod_cast ha2
  have hPherm : (canonP ρ)ᴴ = canonP ρ := by
    ext i j
    rw [Matrix.conjTranspose_apply]
    simp only [canonP, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp [canonY, canonX]
  have hPidem : canonP ρ * canonP ρ = canonP ρ := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [canonP, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp [canonY, canonX] <;> push_cast
    · linear_combination (1 / 4 : ℂ) * ha2C -
        (1 / 4 : ℂ) * ((Real.sqrt (1 - ρ ^ 2) : ℝ) : ℂ) ^ 2 * Complex.I_sq
    · ring
    · ring
    · linear_combination (1 / 4 : ℂ) * ha2C -
        (1 / 4 : ℂ) * ((Real.sqrt (1 - ρ ^ 2) : ℝ) : ℂ) ^ 2 * Complex.I_sq
  have hPtr : Matrix.trace (canonP ρ) = 1 := by
    rw [Matrix.trace, Fin.sum_univ_two]
    simp only [Matrix.diag_apply, canonP, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    simp [canonY, canonX]
    push_cast
    ring
  have hPtherm : (canonPt ρ)ᴴ = canonPt ρ := by
    ext i j
    rw [Matrix.conjTranspose_apply]
    simp only [canonPt, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp [canonY, canonX]
  have hPtidem : canonPt ρ * canonPt ρ = canonPt ρ := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [canonPt, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp [canonY, canonX] <;> push_cast
    · linear_combination (1 / 4 : ℂ) * ha2C -
        (1 / 4 : ℂ) * ((Real.sqrt (1 - ρ ^ 2) : ℝ) : ℂ) ^ 2 * Complex.I_sq
    · ring
    · ring
    · linear_combination (1 / 4 : ℂ) * ha2C -
        (1 / 4 : ℂ) * ((Real.sqrt (1 - ρ ^ 2) : ℝ) : ℂ) ^ 2 * Complex.I_sq
  have hPttr : Matrix.trace (canonPt ρ) = 1 := by
    rw [Matrix.trace, Fin.sum_univ_two]
    simp only [Matrix.diag_apply, canonPt, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    simp [canonY, canonX]
    push_cast
    ring
  have hSum : canonP ρ + canonPt ρ = canonY ρ := by
    ext i j
    simp only [Matrix.add_apply, canonP, canonPt, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp [canonY, canonX] <;> ring
  have hDiff : canonP ρ - canonPt ρ = canonX ρ := by
    ext i j
    simp only [Matrix.sub_apply, canonP, canonPt, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp [canonY, canonX] <;> ring
  have hTrY : Matrix.trace (canonY ρ * canonY τ) = ((2 * (1 + ρ * τ) : ℝ) : ℂ) := by
    rw [Matrix.trace, Fin.sum_univ_two]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
    simp [canonY]
    push_cast
    ring
  have hTrX : Matrix.trace (canonX ρ * canonX τ) =
      ((2 * (Real.sqrt (1 - ρ ^ 2) * Real.sqrt (1 - τ ^ 2)) : ℝ) : ℂ) := by
    rw [Matrix.trace, Fin.sum_univ_two]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
    simp [canonX]
    push_cast
    linear_combination
      -2 * ((Real.sqrt (1 - ρ ^ 2) : ℝ) : ℂ) * ((Real.sqrt (1 - τ ^ 2) : ℝ) : ℂ) * Complex.I_sq
  have hTrXneg : Matrix.trace (canonX ρ * (-canonX τ)) =
      -((2 * (Real.sqrt (1 - ρ ^ 2) * Real.sqrt (1 - τ ^ 2)) : ℝ) : ℂ) := by
    rw [Matrix.mul_neg, Matrix.trace_neg, hTrX]
  exact ⟨hPherm, hPidem, hPtr, hPtherm, hPtidem, hPttr, hSum, hDiff, hTrY, hTrX, hTrXneg⟩

/-- Telescoping representation of any sequence `f : Fin (m + 1) → ℝ` from its last entry. -/
private lemma telescope_from_last :
    ∀ {m : ℕ} (f : Fin (m + 1) → ℝ) (i : Fin (m + 1)),
      f i = f (Fin.last m) + ∑ k : Fin m, if i.val ≤ k.val then f k.castSucc - f k.succ else 0
  | 0, f, i => by
      have hi : i = Fin.last 0 := Fin.ext (by omega)
      simp [hi]
  | m + 1, f, i => by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.val_last]
        have hzero : ∀ k : Fin (m + 1), ¬ (m + 1 ≤ k.val) := fun k => by omega
        simp [hzero]
      · rw [Fin.sum_univ_castSucc]
        have hlast_cond : j.castSucc.val ≤ (Fin.last m).val := by
          simp only [Fin.val_castSucc, Fin.val_last]; omega
        simp only [hlast_cond, ↓reduceIte]
        have hsub := telescope_from_last (fun t : Fin (m + 1) => f t.castSucc) j
        have hsum_eq :
            (∑ x : Fin m,
              if j.castSucc.val ≤ x.castSucc.val then
                f x.castSucc.castSucc - f x.castSucc.succ
              else 0) =
            (∑ x : Fin m,
              if j.val ≤ x.val then
                f x.castSucc.castSucc - f x.succ.castSucc
              else 0) := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          simp only [Fin.val_castSucc, Fin.succ_castSucc]
        rw [hsum_eq]
        have hcs : (Fin.last m).succ = Fin.last (m + 1) := rfl
        rw [hcs]
        linarith

/-- Doubly stochastic Hardy–Littlewood–Pólya / von Neumann upper rearrangement inequality:
for antitone `α, β : Fin D → ℝ` and doubly stochastic `W`,
`∑ i j, α i * W i j * β j ≤ ∑ i, α i * β i`. -/
private lemma doubly_stochastic_rearrangement_upper :
    ∀ {D : ℕ} (α β : Fin D → ℝ) (W : Fin D → Fin D → ℝ),
      Antitone α → Antitone β →
      (∀ i j, 0 ≤ W i j) → (∀ i, ∑ j, W i j = 1) → (∀ j, ∑ i, W i j = 1) →
      ∑ i : Fin D, ∑ j : Fin D, α i * W i j * β j ≤ ∑ i : Fin D, α i * β i
  | 0, _, _, _, _, _, _, _, _ => by simp
  | m + 1, α, β, W, hα, hβ, hW0, hRow, hCol => by
      let aL := α (Fin.last m)
      let bL := β (Fin.last m)
      let dα : Fin m → ℝ := fun k => α k.castSucc - α k.succ
      let dβ : Fin m → ℝ := fun l => β l.castSucc - β l.succ
      have hdα : ∀ k, 0 ≤ dα k := fun k => sub_nonneg.mpr (hα (Fin.castSucc_le_succ k))
      have hdβ : ∀ l, 0 ≤ dβ l := fun l => sub_nonneg.mpr (hβ (Fin.castSucc_le_succ l))
      let ind : Fin (m + 1) → Fin m → ℝ := fun i k => if i.val ≤ k.val then 1 else 0
      have hα_eq : ∀ i, α i = aL + ∑ k : Fin m, ind i k * dα k := by
        intro i
        rw [telescope_from_last α i]
        congr 1
        refine Finset.sum_congr rfl (fun k _ => ?_)
        dsimp [ind, dα]; split_ifs <;> ring
      have hβ_eq : ∀ j, β j = bL + ∑ l : Fin m, ind j l * dβ l := by
        intro j
        rw [telescope_from_last β j]
        congr 1
        refine Finset.sum_congr rfl (fun l _ => ?_)
        dsimp [ind, dβ]; split_ifs <;> ring
      have hLHS :
          ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), α i * W i j * β j =
            aL * bL * (m + 1 : ℝ) +
            bL * ∑ k : Fin m, dα k * (∑ i : Fin (m + 1), ind i k) +
            aL * ∑ l : Fin m, dβ l * (∑ j : Fin (m + 1), ind j l) +
            ∑ k : Fin m, ∑ l : Fin m,
              dα k * dβ l * (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ind i k * W i j * ind j l) := by
        have hstep1 :
            ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), α i * W i j * β j =
              ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
                (aL * bL * W i j +
                 bL * (∑ k : Fin m, ind i k * dα k * W i j) +
                 aL * (∑ l : Fin m, ind j l * dβ l * W i j) +
                 ∑ k : Fin m, ∑ l : Fin m, dα k * dβ l * (ind i k * W i j * ind j l)) := by
          refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
          rw [hα_eq i, hβ_eq j]
          have h1 : (aL + ∑ k : Fin m, ind i k * dα k) * W i j *
              (bL + ∑ l : Fin m, ind j l * dβ l) =
              aL * bL * W i j +
              bL * ((∑ k : Fin m, ind i k * dα k) * W i j) +
              aL * ((∑ l : Fin m, ind j l * dβ l) * W i j) +
              ((∑ k : Fin m, ind i k * dα k) * W i j) * (∑ l : Fin m, ind j l * dβ l) := by
            ring
          rw [h1]
          congr 1
          · congr 1
            · congr 1
              rw [Finset.sum_mul]
            · rw [Finset.sum_mul]
          · rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl (fun k _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun l _ => by ring)
        rw [hstep1]
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        have hT1 : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), W i j) = (m + 1 : ℝ) := by
          simp only [hRow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_one]
          push_cast; ring
        have hT2 : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ∑ k : Fin m, ind i k * dα k * W i j) =
            ∑ k : Fin m, dα k * (∑ i : Fin (m + 1), ind i k) := by
          calc
            ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ∑ k : Fin m, ind i k * dα k * W i j
              = ∑ i : Fin (m + 1), ∑ k : Fin m, ∑ j : Fin (m + 1), ind i k * dα k * W i j := by
                  refine Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
            _ = ∑ i : Fin (m + 1), ∑ k : Fin m, ind i k * dα k := by
                  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => ?_))
                  rw [← Finset.mul_sum, hRow i, mul_one]
            _ = ∑ k : Fin m, ∑ i : Fin (m + 1), ind i k * dα k := Finset.sum_comm
            _ = ∑ k : Fin m, dα k * (∑ i : Fin (m + 1), ind i k) := by
                  refine Finset.sum_congr rfl (fun k _ => ?_)
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl (fun i _ => by ring)
        have hT3 : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ∑ l : Fin m, ind j l * dβ l * W i j) =
            ∑ l : Fin m, dβ l * (∑ j : Fin (m + 1), ind j l) := by
          calc
            ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ∑ l : Fin m, ind j l * dβ l * W i j
              = ∑ j : Fin (m + 1), ∑ i : Fin (m + 1), ∑ l : Fin m, ind j l * dβ l * W i j :=
                  Finset.sum_comm
            _ = ∑ j : Fin (m + 1), ∑ l : Fin m, ∑ i : Fin (m + 1), ind j l * dβ l * W i j := by
                  refine Finset.sum_congr rfl (fun j _ => Finset.sum_comm)
            _ = ∑ j : Fin (m + 1), ∑ l : Fin m, ind j l * dβ l := by
                  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun l _ => ?_))
                  rw [← Finset.mul_sum, hCol j, mul_one]
            _ = ∑ l : Fin m, ∑ j : Fin (m + 1), ind j l * dβ l := Finset.sum_comm
            _ = ∑ l : Fin m, dβ l * (∑ j : Fin (m + 1), ind j l) := by
                  refine Finset.sum_congr rfl (fun l _ => ?_)
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl (fun j _ => by ring)
        have hT4 :
            (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ∑ k : Fin m, ∑ l : Fin m,
                dα k * dβ l * (ind i k * W i j * ind j l)) =
              ∑ k : Fin m, ∑ l : Fin m,
                dα k * dβ l * (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ind i k * W i j * ind j l) := by
          calc
            ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ∑ k : Fin m, ∑ l : Fin m,
                dα k * dβ l * (ind i k * W i j * ind j l)
              = ∑ i : Fin (m + 1), ∑ k : Fin m, ∑ j : Fin (m + 1), ∑ l : Fin m,
                  dα k * dβ l * (ind i k * W i j * ind j l) := by
                  refine Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
            _ = ∑ k : Fin m, ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ∑ l : Fin m,
                  dα k * dβ l * (ind i k * W i j * ind j l) := Finset.sum_comm
            _ = ∑ k : Fin m, ∑ i : Fin (m + 1), ∑ l : Fin m, ∑ j : Fin (m + 1),
                  dα k * dβ l * (ind i k * W i j * ind j l) := by
                  refine Finset.sum_congr rfl (fun k _ =>
                    Finset.sum_congr rfl (fun i _ => Finset.sum_comm))
            _ = ∑ k : Fin m, ∑ l : Fin m, ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
                  dα k * dβ l * (ind i k * W i j * ind j l) := by
                  refine Finset.sum_congr rfl (fun k _ => Finset.sum_comm)
            _ = ∑ k : Fin m, ∑ l : Fin m,
                  dα k * dβ l * (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ind i k * W i j * ind j l) := by
                  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
                  simp_rw [← Finset.mul_sum]
        rw [hT1, hT2, hT3, hT4]
      have hRHS :
          ∑ i : Fin (m + 1), α i * β i =
            aL * bL * (m + 1 : ℝ) +
            bL * ∑ k : Fin m, dα k * (∑ i : Fin (m + 1), ind i k) +
            aL * ∑ l : Fin m, dβ l * (∑ j : Fin (m + 1), ind j l) +
            ∑ k : Fin m, ∑ l : Fin m,
              dα k * dβ l * (∑ i : Fin (m + 1), ind i k * ind i l) := by
        have hstep1 :
            ∑ i : Fin (m + 1), α i * β i =
              ∑ i : Fin (m + 1),
                (aL * bL +
                 bL * (∑ k : Fin m, ind i k * dα k) +
                 aL * (∑ l : Fin m, ind i l * dβ l) +
                 ∑ k : Fin m, ∑ l : Fin m, dα k * dβ l * (ind i k * ind i l)) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [hα_eq i, hβ_eq i]
          have h1 : (aL + ∑ k : Fin m, ind i k * dα k) * (bL + ∑ l : Fin m, ind i l * dβ l) =
              aL * bL + bL * (∑ k : Fin m, ind i k * dα k) +
              aL * (∑ l : Fin m, ind i l * dβ l) +
              (∑ k : Fin m, ind i k * dα k) * (∑ l : Fin m, ind i l * dβ l) := by ring
          rw [h1]
          congr 1
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun l _ => by ring)
        rw [hstep1]
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        have hR1 : aL * (∑ _i : Fin (m + 1), bL) = aL * bL * (m + 1 : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
        have hR2 : (∑ i : Fin (m + 1), ∑ k : Fin m, ind i k * dα k) =
            ∑ k : Fin m, dα k * (∑ i : Fin (m + 1), ind i k) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun i _ => by ring)
        have hR3 : (∑ i : Fin (m + 1), ∑ l : Fin m, ind i l * dβ l) =
            ∑ l : Fin m, dβ l * (∑ j : Fin (m + 1), ind j l) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun l _ => ?_)
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun j _ => by ring)
        have hR4 :
            (∑ i : Fin (m + 1), ∑ k : Fin m, ∑ l : Fin m, dα k * dβ l * (ind i k * ind i l)) =
              ∑ k : Fin m, ∑ l : Fin m,
                dα k * dβ l * (∑ i : Fin (m + 1), ind i k * ind i l) := by
          calc
            ∑ i : Fin (m + 1), ∑ k : Fin m, ∑ l : Fin m, dα k * dβ l * (ind i k * ind i l)
              = ∑ k : Fin m, ∑ i : Fin (m + 1), ∑ l : Fin m, dα k * dβ l * (ind i k * ind i l) :=
                  Finset.sum_comm
            _ = ∑ k : Fin m, ∑ l : Fin m, ∑ i : Fin (m + 1), dα k * dβ l * (ind i k * ind i l) := by
                  refine Finset.sum_congr rfl (fun k _ => Finset.sum_comm)
            _ = ∑ k : Fin m, ∑ l : Fin m,
                  dα k * dβ l * (∑ i : Fin (m + 1), ind i k * ind i l) := by
                  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
                  rw [← Finset.mul_sum]
        rw [hR1, hR2, hR3, hR4]
      rw [hLHS, hRHS]
      have hcore :
          ∑ k : Fin m, ∑ l : Fin m,
              dα k * dβ l * (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ind i k * W i j * ind j l) ≤
            ∑ k : Fin m, ∑ l : Fin m,
              dα k * dβ l * (∑ i : Fin (m + 1), ind i k * ind i l) := by
        refine Finset.sum_le_sum (fun k _ => Finset.sum_le_sum (fun l _ => ?_))
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hdα k) (hdβ l))
        have hind01 : ∀ t (r : Fin m), 0 ≤ ind t r ∧ ind t r ≤ 1 := by
          intro t r; dsimp [ind]; split_ifs <;> norm_num
        by_cases hkl : k.val ≤ l.val
        · have hmin : (∑ i : Fin (m + 1), ind i k * ind i l) = ∑ i : Fin (m + 1), ind i k := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            dsimp [ind]; split_ifs <;> (try omega) <;> norm_num
          rw [hmin]
          refine Finset.sum_le_sum (fun i _ => ?_)
          calc
            ∑ j : Fin (m + 1), ind i k * W i j * ind j l
              ≤ ∑ j : Fin (m + 1), ind i k * W i j * 1 := by
                  refine Finset.sum_le_sum (fun j _ => ?_)
                  have h1 := (hind01 j l).2
                  have h2 := mul_nonneg (hind01 i k).1 (hW0 i j)
                  nlinarith
            _ = ind i k * ∑ j : Fin (m + 1), W i j := by
                  simp only [mul_one, ← Finset.mul_sum]
            _ = ind i k := by rw [hRow i, mul_one]
        · have hmin : (∑ i : Fin (m + 1), ind i k * ind i l) = ∑ j : Fin (m + 1), ind j l := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            dsimp [ind]; split_ifs <;> (try omega) <;> norm_num
          rw [hmin, Finset.sum_comm]
          refine Finset.sum_le_sum (fun j _ => ?_)
          calc
            ∑ i : Fin (m + 1), ind i k * W i j * ind j l
              ≤ ∑ i : Fin (m + 1), 1 * W i j * ind j l := by
                  refine Finset.sum_le_sum (fun i _ => ?_)
                  have h1 := (hind01 i k).2
                  have h2 := mul_nonneg (hW0 i j) (hind01 j l).1
                  nlinarith
            _ = ind j l * ∑ i : Fin (m + 1), W i j := by
                  simp only [one_mul, Finset.mul_sum]
                  exact Finset.sum_congr rfl (fun i _ => by ring)
            _ = ind j l := by rw [hCol j, mul_one]
      linarith

/-- Doubly stochastic lower rearrangement inequality. -/
private lemma doubly_stochastic_rearrangement_lower {D : ℕ} (α β : Fin D → ℝ)
    (W : Fin D → Fin D → ℝ) (hα : Antitone α) (hβ : Antitone β)
    (hW0 : ∀ i j, 0 ≤ W i j) (hRow : ∀ i, ∑ j, W i j = 1) (hCol : ∀ j, ∑ i, W i j = 1) :
    ∑ i : Fin D, α i * β (Fin.rev i) ≤ ∑ i : Fin D, ∑ j : Fin D, α i * W i j * β j := by
  let β' : Fin D → ℝ := fun j => -β (Fin.rev j)
  let W' : Fin D → Fin D → ℝ := fun i j => W i (Fin.rev j)
  have hβ' : Antitone β' := by
    intro a b hab
    dsimp [β']
    exact neg_le_neg (hβ (Fin.rev_le_rev.mpr hab))
  have hW'0 : ∀ i j, 0 ≤ W' i j := fun i j => hW0 i (Fin.rev j)
  have hRow' : ∀ i, ∑ j : Fin D, W' i j = 1 := by
    intro i
    dsimp [W']
    exact (Equiv.sum_comp Fin.revPerm (fun j => W i j)).trans (hRow i)
  have hCol' : ∀ j, ∑ i : Fin D, W' i j = 1 := fun j => hCol (Fin.rev j)
  have hup := doubly_stochastic_rearrangement_upper α β' W' hα hβ' hW'0 hRow' hCol'
  have hL : (∑ i : Fin D, ∑ j : Fin D, α i * W' i j * β' j) =
      -(∑ i : Fin D, ∑ j : Fin D, α i * W i j * β j) := by
    simp only [W', β', mul_neg, Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    exact Equiv.sum_comp Fin.revPerm (fun j => α i * W i j * β j)
  have hR : (∑ i : Fin D, α i * β' i) = -(∑ i : Fin D, α i * β (Fin.rev i)) := by
    simp [β']
  linarith

/-- Symmetric signed spectrum `(λ₀, …, λ_{h-1}, -λ_{h-1}, …, -λ₀)` on `Fin (2 * h)`. -/
def symmSpec {h : ℕ} (lam : Fin h → ℝ) (i : Fin (2 * h)) : ℝ :=
  if hi : i.val < h then lam ⟨i.val, hi⟩
  else -lam ⟨2 * h - 1 - i.val, by omega⟩

private lemma symmSpec_antitone {h : ℕ} (lam : Fin h → ℝ)
    (hnonneg : ∀ i, 0 ≤ lam i) (hanti : Antitone lam) :
    Antitone (symmSpec lam) := by
  intro a b hab
  dsimp [symmSpec]
  split_ifs with hb ha ha
  · exact hanti (show (⟨a.val, ha⟩ : Fin h) ≤ ⟨b.val, hb⟩ from hab)
  · have : a.val ≤ b.val := hab
    omega
  · have h1 := hnonneg ⟨a.val, ha⟩
    have h2 := hnonneg ⟨2 * h - 1 - b.val, by omega⟩
    linarith
  · refine neg_le_neg (hanti ?_)
    show (⟨2 * h - 1 - b.val, by omega⟩ : Fin h) ≤ ⟨2 * h - 1 - a.val, by omega⟩
    change 2 * h - 1 - b.val ≤ 2 * h - 1 - a.val
    have : a.val ≤ b.val := hab
    omega

private lemma symmSpec_inner_eq {h : ℕ} (lam mu : Fin h → ℝ) :
    ∑ i : Fin (2 * h), symmSpec lam i * symmSpec mu i = 2 * ∑ j : Fin h, lam j * mu j := by
  have hsplit :
      (∑ i : Fin (2 * h), symmSpec lam i * symmSpec mu i) =
        (∑ j : Fin h, symmSpec lam ⟨j.val, by omega⟩ * symmSpec mu ⟨j.val, by omega⟩) +
        (∑ j : Fin h, symmSpec lam ⟨h + j.val, by omega⟩ * symmSpec mu ⟨h + j.val, by omega⟩) := by
    let e : Fin h ⊕ Fin h ≃ Fin (2 * h) :=
      { toFun := fun x => match x with
          | Sum.inl j => ⟨j.val, by omega⟩
          | Sum.inr j => ⟨h + j.val, by omega⟩
        invFun := fun i => if hi : i.val < h then Sum.inl ⟨i.val, hi⟩
          else Sum.inr ⟨i.val - h, by omega⟩
        left_inv := by
          intro x; cases x with
          | inl j => simp [j.isLt]
          | inr j =>
            have hnot : ¬ (h + j.val < h) := by omega
            simp [hnot]
        right_inv := by
          intro i
          by_cases hi : i.val < h
          · simp [hi]
          · simp [hi]; ext; dsimp; omega }
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    rfl
  rw [hsplit]
  have h1 : (∑ j : Fin h, symmSpec lam ⟨j.val, by omega⟩ * symmSpec mu ⟨j.val, by omega⟩) =
      ∑ j : Fin h, lam j * mu j := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp [symmSpec, j.isLt]
  have h2 : (∑ j : Fin h, symmSpec lam ⟨h + j.val, by omega⟩ * symmSpec mu ⟨h + j.val, by omega⟩) =
      ∑ j : Fin h, lam j * mu j := by
    have hstep :
        (∑ j : Fin h, symmSpec lam ⟨h + j.val, by omega⟩ * symmSpec mu ⟨h + j.val, by omega⟩) =
          ∑ j : Fin h, lam (Fin.rev j) * mu (Fin.rev j) := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hnot : ¬ (h + j.val < h) := by omega
      simp only [symmSpec, hnot, ↓reduceDIte, neg_mul_neg]
      have hidx : (⟨2 * h - 1 - (h + j.val), by omega⟩ : Fin h) = Fin.rev j := by
        ext; simp [Fin.val_rev]; omega
      rw [hidx]
    rw [hstep]
    exact Equiv.sum_comp Fin.revPerm (fun j => lam j * mu j)
  linarith

private lemma symmSpec_rev_inner_eq {h : ℕ} (lam mu : Fin h → ℝ) :
    ∑ i : Fin (2 * h), symmSpec lam i * symmSpec mu (Fin.rev i) =
      -(2 * ∑ j : Fin h, lam j * mu j) := by
  have hrev : ∀ i : Fin (2 * h), symmSpec mu (Fin.rev i) = -symmSpec mu i := by
    intro i
    dsimp only [symmSpec, Fin.rev]
    split_ifs with h1 h2 h2
    · omega
    · have hidx : (⟨2 * h - 1 - i.val, by omega⟩ : Fin h) = ⟨2 * h - (i.val + 1), h1⟩ := by
        ext; dsimp; omega
      rw [hidx, neg_neg]
    · have hidx : (⟨2 * h - 1 - (2 * h - (i.val + 1)), by omega⟩ : Fin h) = ⟨i.val, h2⟩ := by
        ext; dsimp; omega
      rw [hidx]
    · omega
  simp_rw [hrev, mul_neg, Finset.sum_neg_distrib, symmSpec_inner_eq]

/-- Theorem 1 (Exact separate even-sector and odd-sector cross-moment intervals):
for descending `Y`-spectra `α, β : Fin (2 * h) → ℝ`, descending nonnegative `X`-half-spectra
`lam, mu : Fin h → ℝ` (`D = 2 * h`), and any doubly stochastic overlap matrices `WY, WX`:
  `(D/4) ∑ α_i β_{D-1-i} - r s ≤ (D/4) ∑ α_i WY_{ij} β_j - r s ≤ (D/4) ∑ α_i β_i - r s`
  `-(D/2) ∑ lam_i mu_i ≤ (D/4) ∑ symmSpec(lam)_i WX_{ij} symmSpec(mu)_j ≤ (D/2) ∑ lam_i mu_i`. -/
theorem rearrangement_even_odd_bounds {h : ℕ} (r s : ℝ)
    (α β : Fin (2 * h) → ℝ) (hα : Antitone α) (hβ : Antitone β)
    (WY : Fin (2 * h) → Fin (2 * h) → ℝ)
    (hWY0 : ∀ i j, 0 ≤ WY i j) (hWYr : ∀ i, ∑ j, WY i j = 1) (hWYc : ∀ j, ∑ i, WY i j = 1)
    (lam mu : Fin h → ℝ)
    (hlam0 : ∀ i, 0 ≤ lam i) (hmu0 : ∀ i, 0 ≤ mu i)
    (hlam : Antitone lam) (hmu : Antitone mu)
    (WX : Fin (2 * h) → Fin (2 * h) → ℝ)
    (hWX0 : ∀ i j, 0 ≤ WX i j) (hWXr : ∀ i, ∑ j, WX i j = 1) (hWXc : ∀ j, ∑ i, WX i j = 1) :
    let D : ℝ := (2 * h : ℕ)
    let E := (D / 4) * (∑ i, ∑ j, α i * WY i j * β j) - r * s
    let O := (D / 4) * (∑ i, ∑ j, symmSpec lam i * WX i j * symmSpec mu j)
    (D / 4) * (∑ i, α i * β (Fin.rev i)) - r * s ≤ E ∧
    E ≤ (D / 4) * (∑ i, α i * β i) - r * s ∧
    -(D / 2) * (∑ i, lam i * mu i) ≤ O ∧
    O ≤ (D / 2) * (∑ i, lam i * mu i) := by
  intro D E O
  have hD0 : 0 ≤ D / 4 := by positivity
  have hElo := doubly_stochastic_rearrangement_lower α β WY hα hβ hWY0 hWYr hWYc
  have hEhi := doubly_stochastic_rearrangement_upper α β WY hα hβ hWY0 hWYr hWYc
  have hOlo := doubly_stochastic_rearrangement_lower (symmSpec lam) (symmSpec mu) WX
    (symmSpec_antitone lam hlam0 hlam) (symmSpec_antitone mu hmu0 hmu) hWX0 hWXr hWXc
  have hOhi := doubly_stochastic_rearrangement_upper (symmSpec lam) (symmSpec mu) WX
    (symmSpec_antitone lam hlam0 hlam) (symmSpec_antitone mu hmu0 hmu) hWX0 hWXr hWXc
  rw [symmSpec_rev_inner_eq] at hOlo
  rw [symmSpec_inner_eq] at hOhi
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp [E]; nlinarith
  · dsimp [E]; nlinarith
  · dsimp [O]; nlinarith
  · dsimp [O]; nlinarith

/-- Theorem 2 (Simultaneous equal-rank maxima, exact half-plane linear support, and
odd-`n` face interpolation):
for equal ranks `r ≤ D/2`, principal cosines `ρ, τ : Fin r → [0, 1]`,
`a_i = √(1 - ρ_i²)`, `b_i = √(1 - τ_i²)`:
1. Matched canonical blocks give `E_max = (D/2)(r + ∑ ρ_i τ_i) - r²` and
   `O_max = (D/2) ∑ a_i b_i` simultaneously (and `(E_max, -O_max)` under `Q ↦ Q̃`).
2. For any `c ≥ 0` and any `d : ℝ`, every `(E, O)` with `E ≤ E_max` and `|O| ≤ O_max`
   satisfies `c * E + d * O ≤ c * E_max + |d| * O_max`, attained by `(E_max, ±O_max)`.
3. Every `O ∈ [-O_max, O_max]` is realized as `s * O_max` (`s ∈ [-1, 1]`) on `E = E_max`. -/
theorem equal_rank_simultaneous_max_and_support {r : ℕ} (D : ℝ) (hD0 : 0 ≤ D)
    (ρ τ : Fin r → ℝ) :
    let a : Fin r → ℝ := fun i => Real.sqrt (1 - (ρ i) ^ 2)
    let b : Fin r → ℝ := fun i => Real.sqrt (1 - (τ i) ^ 2)
    let Emax : ℝ := (D / 2) * ((r : ℝ) + ∑ i : Fin r, ρ i * τ i) - (r : ℝ) ^ 2
    let Omax : ℝ := (D / 2) * ∑ i : Fin r, a i * b i
    (D / 4) * (∑ i : Fin r, ((1 + ρ i) * (1 + τ i) + (1 - ρ i) * (1 - τ i))) - (r : ℝ) ^ 2 = Emax ∧
    (D / 4) * (∑ i : Fin r, 2 * (a i * b i)) = Omax ∧
    0 ≤ Omax ∧
    (∀ (c d E O : ℝ), 0 ≤ c → E ≤ Emax → |O| ≤ Omax →
      c * E + d * O ≤ c * Emax + |d| * Omax) ∧
    (∀ (c d : ℝ), ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧
      c * Emax + d * (sgn * Omax) = c * Emax + |d| * Omax) ∧
    (∀ O : ℝ, -Omax ≤ O → O ≤ Omax → ∃ s : ℝ, -1 ≤ s ∧ s ≤ 1 ∧ s * Omax = O) := by
  intro a b Emax Omax
  have hEeq :
      (D / 4) * (∑ i : Fin r, ((1 + ρ i) * (1 + τ i) + (1 - ρ i) * (1 - τ i))) - (r : ℝ) ^ 2 =
        Emax := by
    have hsum :
        (∑ i : Fin r, ((1 + ρ i) * (1 + τ i) + (1 - ρ i) * (1 - τ i))) =
          2 * ((r : ℝ) + ∑ i : Fin r, ρ i * τ i) := by
      have hterm : ∀ i : Fin r,
          (1 + ρ i) * (1 + τ i) + (1 - ρ i) * (1 - τ i) = 2 * 1 + 2 * (ρ i * τ i) :=
        fun i => by ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      ring
    rw [hsum]
    dsimp [Emax]
    ring
  have hOeq : (D / 4) * (∑ i : Fin r, 2 * (a i * b i)) = Omax := by
    rw [← Finset.mul_sum]
    dsimp [Omax]
    ring
  have hOmax0 : 0 ≤ Omax := by
    dsimp [Omax]
    refine mul_nonneg (by linarith) (Finset.sum_nonneg (fun i _ => ?_))
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hSupp : ∀ (c d E O : ℝ), 0 ≤ c → E ≤ Emax → |O| ≤ Omax →
      c * E + d * O ≤ c * Emax + |d| * Omax := by
    intro c d E O hc hE hO
    have h1 : c * E ≤ c * Emax := mul_le_mul_of_nonneg_left hE hc
    have h2 : d * O ≤ |d| * Omax := by
      calc
        d * O ≤ |d * O| := le_abs_self _
        _ = |d| * |O| := abs_mul d O
        _ ≤ |d| * Omax := mul_le_mul_of_nonneg_left hO (abs_nonneg d)
    linarith
  have hAtt : ∀ (c d : ℝ), ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧
      c * Emax + d * (sgn * Omax) = c * Emax + |d| * Omax := by
    intro c d
    by_cases hd : 0 ≤ d
    · refine ⟨1, Or.inl rfl, ?_⟩
      rw [abs_of_nonneg hd]; ring
    · refine ⟨-1, Or.inr rfl, ?_⟩
      rw [abs_of_neg (not_le.mp hd)]; ring
  have hFace : ∀ O : ℝ, -Omax ≤ O → O ≤ Omax → ∃ s : ℝ, -1 ≤ s ∧ s ≤ 1 ∧ s * Omax = O := by
    intro O hlo hhi
    by_cases h0 : Omax = 0
    · refine ⟨0, by norm_num, by norm_num, ?_⟩
      linarith
    · have hpos : 0 < Omax := lt_of_le_of_ne hOmax0 (Ne.symm h0)
      refine ⟨O / Omax, ?_, ?_, div_mul_cancel₀ O h0⟩
      · rw [le_div_iff₀ hpos]; linarith
      · rw [div_le_iff₀ hpos]; linarith
  exact ⟨hEeq, hOeq, hOmax0, hSupp, hAtt, hFace⟩

/-! ### Section 2: Three-qubit even-sector and odd-sector constraints (Eqs. 2, 3, 4) -/

/-- Three-qubit `(r, s) = (1, 4)` even-sector constraint (Eq. 2):
for `0 ≤ ρ₂ ≤ ρ₁ ≤ 1`, `o_Q = 16 - 8(ρ₁² + ρ₂²)`, and any doubly stochastic overlap `W`
between the rank-1 `Y`-spectrum `(1,1,0,0,0,0,0,0)` and rank-4 `Y`-spectrum
`(1+ρ₁, 1+ρ₁, 1+ρ₂, 1+ρ₂, 1-ρ₂, 1-ρ₂, 1-ρ₁, 1-ρ₁)`,
  `|x₂| ≤ 4 ρ₁ ≤ 4 √((16 - o_Q) / 8)`. -/
theorem threeQubit_rank14_x2_bound (ρ₁ ρ₂ : ℝ)
    (hρ₂0 : 0 ≤ ρ₂) (hρ₂₁ : ρ₂ ≤ ρ₁) (_hρ₁1 : ρ₁ ≤ 1)
    (W : Fin 8 → Fin 8 → ℝ)
    (hW0 : ∀ i j, 0 ≤ W i j) (hRow : ∀ i, ∑ j, W i j = 1) (hCol : ∀ j, ∑ i, W i j = 1) :
    let α : Fin 8 → ℝ := ![1, 1, 0, 0, 0, 0, 0, 0]
    let β : Fin 8 → ℝ := ![1 + ρ₁, 1 + ρ₁, 1 + ρ₂, 1 + ρ₂, 1 - ρ₂, 1 - ρ₂, 1 - ρ₁, 1 - ρ₁]
    let oQ : ℝ := 16 - 8 * (ρ₁ ^ 2 + ρ₂ ^ 2)
    let x2 : ℝ := 2 * (∑ i : Fin 8, ∑ j : Fin 8, α i * W i j * β j) - 4
    |x2| ≤ 4 * ρ₁ ∧ 4 * ρ₁ ≤ 4 * Real.sqrt ((16 - oQ) / 8) := by
  intro α β oQ x2
  have hα : Antitone α := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [α]
  have hβ : Antitone β := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [β] <;> linarith
  have hhi := doubly_stochastic_rearrangement_upper α β W hα hβ hW0 hRow hCol
  have hlo := doubly_stochastic_rearrangement_lower α β W hα hβ hW0 hRow hCol
  have hsum_hi : (∑ i : Fin 8, α i * β i) = 2 * (1 + ρ₁) := by
    simp [Fin.sum_univ_eight, α, β]; ring
  have hsum_lo : (∑ i : Fin 8, α i * β (Fin.rev i)) = 2 * (1 - ρ₁) := by
    simp [Fin.sum_univ_eight, α, β, Fin.rev]; ring
  rw [hsum_hi] at hhi
  rw [hsum_lo] at hlo
  have habs : |x2| ≤ 4 * ρ₁ := by
    rw [abs_le]
    dsimp [x2]
    constructor <;> linarith
  have hsqrt : 4 * ρ₁ ≤ 4 * Real.sqrt ((16 - oQ) / 8) := by
    have hsq : ρ₁ ^ 2 ≤ (16 - oQ) / 8 := by
      dsimp [oQ]; nlinarith [sq_nonneg ρ₂]
    have hle : ρ₁ ≤ Real.sqrt ((16 - oQ) / 8) := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ ρ₁)]
      exact Real.sqrt_le_sqrt hsq
    linarith
  exact ⟨habs, hsqrt⟩

/-- Three-qubit `(r, s) = (2, 3)` exact even-sector interval (Eq. 3):
for `v, u ∈ [0, 1]` and any doubly stochastic overlap `W` between
`α = (1+v, 1+v, 1-v, 1-v, 0, 0, 0, 0)` and `β = (1+u, 1+u, 1, 1, 1-u, 1-u, 0, 0)`,
  `-2 - 4(v + u - v u) ≤ x₂ ≤ 2 + 4 u (1 + v)`,
and both endpoints are attained by the identity and reversal permutations. -/
theorem threeQubit_rank23_x2_interval (v u : ℝ)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (W : Fin 8 → Fin 8 → ℝ)
    (hW0 : ∀ i j, 0 ≤ W i j) (hRow : ∀ i, ∑ j, W i j = 1) (hCol : ∀ j, ∑ i, W i j = 1) :
    let α : Fin 8 → ℝ := ![1 + v, 1 + v, 1 - v, 1 - v, 0, 0, 0, 0]
    let β : Fin 8 → ℝ := ![1 + u, 1 + u, 1, 1, 1 - u, 1 - u, 0, 0]
    let x2 : ℝ := 2 * (∑ i : Fin 8, ∑ j : Fin 8, α i * W i j * β j) - 6;
    -2 - 4 * (v + u - v * u) ≤ x2 ∧
    x2 ≤ 2 + 4 * u * (1 + v) ∧
    2 * (∑ i : Fin 8, α i * β i) - 6 = 2 + 4 * u * (1 + v) ∧
    2 * (∑ i : Fin 8, α i * β (Fin.rev i)) - 6 = -2 - 4 * (v + u - v * u) := by
  intro α β x2
  have hα : Antitone α := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [α] <;> linarith
  have hβ : Antitone β := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [β] <;> linarith
  have hhi := doubly_stochastic_rearrangement_upper α β W hα hβ hW0 hRow hCol
  have hlo := doubly_stochastic_rearrangement_lower α β W hα hβ hW0 hRow hCol
  have hsum_hi : 2 * (∑ i : Fin 8, α i * β i) - 6 = 2 + 4 * u * (1 + v) := by
    simp [Fin.sum_univ_eight, α, β]; ring
  have hsum_lo : 2 * (∑ i : Fin 8, α i * β (Fin.rev i)) - 6 = -2 - 4 * (v + u - v * u) := by
    simp [Fin.sum_univ_eight, α, β, Fin.rev]; ring
  refine ⟨?_, ?_, hsum_hi, hsum_lo⟩
  · dsimp [x2]; linarith
  · dsimp [x2]; linarith

/-- Three-qubit rank-three odd-sector bound (Eq. 4) and its independent Cauchy–Schwarz
verification:
1. If `A₁ = a₁² + a₂² + a₃² ≤ (1 + 2t) a₁ + a₂ + a₃` with `t = √(1 - u²)`,
   then `A₁ ≤ (1 + 2t)² + 2`.
2. For `u ∈ [0, 1]`, `o_Q = 4 + 8 t² = 12 - 8 u²`, and `c_Q = o_Q - A₁`,
   we have `c_Q ≥ (2t - 1)² ≥ 1 - 2 u²`. -/
theorem threeQubit_rank3_odd_cQ_bound (u a₁ a₂ a₃ A₁ : ℝ)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hA1_eq : A₁ = a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2)
    (hA1_rearr : A₁ ≤ (1 + 2 * Real.sqrt (1 - u ^ 2)) * a₁ + a₂ + a₃) :
    let t := Real.sqrt (1 - u ^ 2)
    let oQ := 12 - 8 * u ^ 2
    let cQ := oQ - A₁
    oQ = 4 + 8 * t ^ 2 ∧
    A₁ ≤ (1 + 2 * t) ^ 2 + 2 ∧
    (2 * t - 1) ^ 2 ≤ cQ ∧
    1 - 2 * u ^ 2 ≤ (2 * t - 1) ^ 2 := by
  intro t oQ cQ
  have h1mu : 0 ≤ 1 - u ^ 2 := by nlinarith
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t ^ 2 = 1 - u ^ 2 := Real.sq_sqrt h1mu
  have hoQ : oQ = 4 + 8 * t ^ 2 := by dsimp [oQ]; linarith
  have hA1_le : A₁ ≤ (1 + 2 * t) ^ 2 + 2 := by
    have hcs : ((1 + 2 * t) * a₁ + a₂ + a₃) ^ 2 ≤
        ((1 + 2 * t) ^ 2 + 2) * (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2) := by
      nlinarith [sq_nonneg ((1 + 2 * t) * a₂ - a₁), sq_nonneg ((1 + 2 * t) * a₃ - a₁),
        sq_nonneg (a₂ - a₃)]
    have hA1_0 : 0 ≤ A₁ := by rw [hA1_eq]; positivity
    have hsq : A₁ ^ 2 ≤ ((1 + 2 * t) ^ 2 + 2) * A₁ := by
      calc
        A₁ ^ 2 ≤ ((1 + 2 * t) * a₁ + a₂ + a₃) ^ 2 := by nlinarith
        _ ≤ ((1 + 2 * t) ^ 2 + 2) * A₁ := by rw [hA1_eq]; exact hcs
    by_cases h0 : A₁ = 0
    · rw [h0]; positivity
    · have hpos : 0 < A₁ := lt_of_le_of_ne hA1_0 (Ne.symm h0)
      nlinarith
  have hcQ_ge : (2 * t - 1) ^ 2 ≤ cQ := by
    dsimp [cQ]
    rw [hoQ]
    nlinarith
  have hsqrt_le : t ≤ 1 - u ^ 2 / 2 := by
    have hsub0 : 0 ≤ 1 - u ^ 2 / 2 := by nlinarith
    have hsq : t ^ 2 ≤ (1 - u ^ 2 / 2) ^ 2 := by
      rw [ht2]; nlinarith [sq_nonneg (u ^ 2)]
    nlinarith
  have hquad_ge : 1 - 2 * u ^ 2 ≤ (2 * t - 1) ^ 2 := by
    nlinarith [ht2, hsqrt_le]
  exact ⟨hoQ, hA1_le, hcQ_ge, hquad_ge⟩

/-! ### Section 3: Bell-endpoint target, Walsh expansion, Theorem 3, and coherence bounds -/

/-- Bell-endpoint integer signed witness `Ψ*(f) = 20 A₁* - 24 A₃* - 107 A₄*`
where `A_j*(f) = 80 C(4, j) f^{4-j} (1-f)^j`. -/
def psiTarget (f : ℝ) : ℝ :=
  20 * (320 * f ^ 3 * (1 - f)) -
  24 * (320 * f * (1 - f) ^ 3) -
  107 * (80 * (1 - f) ^ 4)

/-- Bell-endpoint target certification (Section 3):
for the equal four-copy isotropic Bell endpoint `f = 5^{1/4} / 2` (i.e. `f > 0` and `(2 f)^4 = 5`),
  `74767439 / 10^8 < f < 74767440 / 10^8` and `Ψ*(f) > 548`. -/
theorem bell_endpoint_psi_target_gt_548 (f : ℝ) (hf0 : 0 < f) (hf4 : (2 * f) ^ 4 = 5) :
    (74767439 : ℝ) / 10 ^ 8 < f ∧
    f < (74767440 : ℝ) / 10 ^ 8 ∧
    548 < psiTarget f := by
  let l : ℝ := 74767439 / 10 ^ 8
  let u : ℝ := 74767440 / 10 ^ 8
  have hl0 : 0 < l := by norm_num [l]
  have hu0 : 0 < u := by norm_num [u]
  have hl4 : (2 * l) ^ 4 < (2 * f) ^ 4 := by
    rw [hf4]; norm_num [l]
  have hu4 : (2 * f) ^ 4 < (2 * u) ^ 4 := by
    rw [hf4]; norm_num [u]
  have hlf : l < f := by
    by_contra h
    push Not at h
    have h2 : (2 * f) ^ 4 ≤ (2 * l) ^ 4 := by gcongr
    linarith
  have hfu : f < u := by
    by_contra h
    push Not at h
    have h2 : (2 * u) ^ 4 ≤ (2 * f) ^ 4 := by gcongr
    linarith
  have h1mf_gt : 1 - u < 1 - f := by linarith
  have h1mf_lt : 1 - f < 1 - l := by linarith
  have h1mu0 : 0 < 1 - u := by norm_num [u]
  have h1mf0 : 0 < 1 - f := by linarith
  have hf3 : l ^ 3 < f ^ 3 := by gcongr
  have h1m3 : (1 - f) ^ 3 < (1 - l) ^ 3 := by gcongr
  have h1m4 : (1 - f) ^ 4 < (1 - l) ^ 4 := by gcongr
  have hterm1 : 320 * l ^ 3 * (1 - u) < 320 * f ^ 3 * (1 - f) := by
    have hmul : l ^ 3 * (1 - u) < f ^ 3 * (1 - f) :=
      mul_lt_mul'' hf3 h1mf_gt (by positivity) (by linarith)
    linarith
  have hterm2 : 320 * f * (1 - f) ^ 3 < 320 * u * (1 - l) ^ 3 := by
    have hmul : f * (1 - f) ^ 3 < u * (1 - l) ^ 3 :=
      mul_lt_mul'' hfu h1m3 (by positivity) (by positivity)
    linarith
  have hlo : (548 : ℝ) <
      20 * (320 * l ^ 3 * (1 - u)) - 24 * (320 * u * (1 - l) ^ 3) - 107 * (80 * (1 - l) ^ 4) := by
    norm_num [l, u]
  have hpsi : 548 < psiTarget f := by
    dsimp [psiTarget]
    linarith
  exact ⟨hlf, hfu, hpsi⟩

/-- Exact completion-of-squares constant `K₀ = 151 - 126² / (4 · 151) = 18832 / 151`. -/
noncomputable def K0 : ℝ := 18832 / 151

/-- Single-classical-site Walsh expansion and Eq. (5) master upper bound (Proof of Theorem 3):
for a block-diagonal four-qubit projector `P ⊕ Q` with three-qubit ranks `r, s`,
block sums `h_P = 8r - r²`, `h_Q = 8s - s²`, `o_P = A₁(P) + c_P`, `o_Q = A₁(Q) + c_Q`,
`A₂(P) = h_P - o_P`, `A₂(Q) = h_Q - o_Q`, and cross moments `(x₁, x₂, x₃)` satisfying
`x₁ + x₂ + x₃ ≤ M` and `x₃ ≤ √(c_P c_Q)`:
1. The Walsh expansion yields the exact identity for `Ψ = 20 A₁ - 24 A₃ - 107 A₄`,
2. Eq. (5) holds, and
3. The negative quadratic penalty `-151(c_P + c_Q) + 126 √(c_P c_Q)` is bounded above by
   both `-K₀ c_P` and `-K₀ c_Q` (for `c_P, c_Q ≥ 0`). -/
theorem single_classical_walsh_expansion_and_master_bound
    (r s A1P A1Q cP cQ x1 x2 x3 M : ℝ)
    (hcP : 0 ≤ cP) (hcQ : 0 ≤ cQ)
    (hsum_x : x1 + x2 + x3 ≤ M)
    (hx3_cs : x3 ≤ Real.sqrt (cP * cQ)) :
    let hP := 8 * r - r ^ 2
    let hQ := 8 * s - s ^ 2
    let oP := A1P + cP
    let oQ := A1Q + cQ
    let A2P := hP - oP
    let A2Q := hQ - oQ
    let A1_4 := (r - s) ^ 2 + A1P + A1Q + 2 * x1
    let A3_4 := A2P + A2Q - 2 * x2 + cP + cQ + 2 * x3
    let A4_4 := cP + cQ - 2 * x3
    let Ψ := 20 * A1_4 - 24 * A3_4 - 107 * A4_4
    Ψ = 20 * (r - s) ^ 2 - 24 * (hP + hQ) + 44 * (oP + oQ) - 151 * (cP + cQ) +
          40 * x1 + 48 * x2 + 166 * x3 ∧
    Ψ ≤ 20 * (r - s) ^ 2 - 24 * (hP + hQ) + 40 * M + 44 * (oP + oQ) -
          151 * (cP + cQ) + 8 * x2 + 126 * Real.sqrt (cP * cQ) ∧
    -151 * (cP + cQ) + 126 * Real.sqrt (cP * cQ) ≤ -K0 * cP ∧
    -151 * (cP + cQ) + 126 * Real.sqrt (cP * cQ) ≤ -K0 * cQ := by
  intro hP hQ oP oQ A2P A2Q A1_4 A3_4 A4_4 Ψ
  have hWalsh :
      Ψ = 20 * (r - s) ^ 2 - 24 * (hP + hQ) + 44 * (oP + oQ) - 151 * (cP + cQ) +
            40 * x1 + 48 * x2 + 166 * x3 := by
    dsimp [Ψ, A1_4, A3_4, A4_4, A2P, A2Q, oP, oQ]
    ring
  have hEq5 :
      Ψ ≤ 20 * (r - s) ^ 2 - 24 * (hP + hQ) + 40 * M + 44 * (oP + oQ) -
            151 * (cP + cQ) + 8 * x2 + 126 * Real.sqrt (cP * cQ) := by
    rw [hWalsh]
    linarith
  have hpenP : -151 * (cP + cQ) + 126 * Real.sqrt (cP * cQ) ≤ -K0 * cP := by
    have hcomp :
        -151 * (cP + cQ) + 126 * Real.sqrt (cP * cQ) + K0 * cP =
          -151 * (Real.sqrt cQ - (63 / 151) * Real.sqrt cP) ^ 2 := by
      rw [Real.sqrt_mul hcP]
      have h1 : Real.sqrt cP ^ 2 = cP := Real.sq_sqrt hcP
      have h2 : Real.sqrt cQ ^ 2 = cQ := Real.sq_sqrt hcQ
      dsimp [K0]
      nlinarith [h1, h2]
    nlinarith [sq_nonneg (Real.sqrt cQ - (63 / 151) * Real.sqrt cP)]
  have hpenQ : -151 * (cP + cQ) + 126 * Real.sqrt (cP * cQ) ≤ -K0 * cQ := by
    have hcomp :
        -151 * (cP + cQ) + 126 * Real.sqrt (cP * cQ) + K0 * cQ =
          -151 * (Real.sqrt cP - (63 / 151) * Real.sqrt cQ) ^ 2 := by
      rw [Real.sqrt_mul hcP]
      have h1 : Real.sqrt cP ^ 2 = cP := Real.sq_sqrt hcP
      have h2 : Real.sqrt cQ ^ 2 = cQ := Real.sq_sqrt hcQ
      dsimp [K0]
      nlinarith [h1, h2]
    nlinarith [sq_nonneg (Real.sqrt cP - (63 / 151) * Real.sqrt cQ)]
  exact ⟨hWalsh, hEq5, hpenP, hpenQ⟩

/-- Block pattern `(r, s) = (0, 5)` bound (Proof of Theorem 3):
with `o_Q = 4 + 8 t²`, `c_Q ≥ (2t - 1)²` for `t ∈ [0, 1]`,
  `Ψ ≤ 165 + 604 t - 252 t² ≤ 517 < 546`. -/
theorem pattern_05_psi_le_517 (t cQ Ψ : ℝ)
    (_ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hcQ : (2 * t - 1) ^ 2 ≤ cQ)
    (hΨ : Ψ ≤ 20 * (0 - 5 : ℝ) ^ 2 - 24 * (0 + 15 : ℝ) + 40 * 0 +
          44 * (0 + (4 + 8 * t ^ 2)) - 151 * (0 + cQ) + 8 * 0 + 126 * 0) :
    Ψ ≤ 165 + 604 * t - 252 * t ^ 2 ∧
    165 + 604 * t - 252 * t ^ 2 ≤ 517 ∧
    Ψ < 546 := by
  have h1 : Ψ ≤ 165 + 604 * t - 252 * t ^ 2 := by nlinarith
  have h2 : 165 + 604 * t - 252 * t ^ 2 ≤ 517 := by
    have hfact : 517 - (165 + 604 * t - 252 * t ^ 2) = (1 - t) * (352 - 252 * t) := by ring
    have hpos1 : 0 ≤ 1 - t := by linarith
    have hpos2 : 0 ≤ 352 - 252 * t := by linarith
    nlinarith [mul_nonneg hpos1 hpos2]
  exact ⟨h1, h2, by linarith⟩

/-- Block pattern `(r, s) = (1, 4)` bound (Proof of Theorem 3):
with `o_P = 4`, `c_P ≥ 1`, `o_Q = 16 - 8 w²`, `x₂ ≤ 4 w`,
  `Ψ ≤ 668 - K₀ - 352 w² + 32 w ≤ 668 - K₀ + 8/11 = 903604 / 1661 < 546`. -/
theorem pattern_14_psi_le_exact (w cP cQ x2 Ψ : ℝ)
    (hcP1 : 1 ≤ cP) (hcQ0 : 0 ≤ cQ) (hx2 : x2 ≤ 4 * w)
    (hΨ : Ψ ≤ 20 * (1 - 4 : ℝ) ^ 2 - 24 * (7 + 16 : ℝ) + 40 * 4 +
          44 * (4 + (16 - 8 * w ^ 2)) - 151 * (cP + cQ) + 8 * x2 + 126 * Real.sqrt (cP * cQ)) :
    Ψ ≤ 668 - K0 - 352 * w ^ 2 + 32 * w ∧
    668 - K0 - 352 * w ^ 2 + 32 * w ≤ 903604 / 1661 ∧
    Ψ < 546 := by
  have hcP0 : 0 ≤ cP := by linarith
  have hpen : -151 * (cP + cQ) + 126 * Real.sqrt (cP * cQ) ≤ -K0 * cP := by
    have hcomp :
        -151 * (cP + cQ) + 126 * Real.sqrt (cP * cQ) + K0 * cP =
          -151 * (Real.sqrt cQ - (63 / 151) * Real.sqrt cP) ^ 2 := by
      rw [Real.sqrt_mul hcP0]
      have h1 : Real.sqrt cP ^ 2 = cP := Real.sq_sqrt hcP0
      have h2 : Real.sqrt cQ ^ 2 = cQ := Real.sq_sqrt hcQ0
      dsimp [K0]
      nlinarith [h1, h2]
    nlinarith [sq_nonneg (Real.sqrt cQ - (63 / 151) * Real.sqrt cP)]
  have hK0pos : 0 ≤ K0 := by norm_num [K0]
  have hKcP : -K0 * cP ≤ -K0 := by nlinarith
  have h1 : Ψ ≤ 668 - K0 - 352 * w ^ 2 + 32 * w := by linarith
  have h2 : 668 - K0 - 352 * w ^ 2 + 32 * w ≤ 903604 / 1661 := by
    dsimp [K0]
    nlinarith [sq_nonneg (w - 1 / 22)]
  exact ⟨h1, h2, by linarith⟩

/-- Block pattern `(r, s) = (2, 3)` bound (Proof of Theorem 3):
with `o_P = 8 - 8 v²`, `o_Q = 12 - 8 u²`, `x₂ ≤ 2 + 4 u (1 + v)`, `c_Q ≥ 1 - 2 u²`,
  `Ψ ≤ 668 - K₀ - 352 v² - (352 - 2 K₀) u² + 32 u + 32 u v ≤ 1742677172 / 3192895 < 546`. -/
theorem pattern_23_psi_le_exact (v u cP cQ x2 Ψ : ℝ)
    (hcP0 : 0 ≤ cP) (hcQ0 : 0 ≤ cQ)
    (hcQ_ge : 1 - 2 * u ^ 2 ≤ cQ)
    (hx2 : x2 ≤ 2 + 4 * u * (1 + v))
    (hΨ : Ψ ≤ 20 * (2 - 3 : ℝ) ^ 2 - 24 * (12 + 15 : ℝ) + 40 * 10 +
          44 * ((8 - 8 * v ^ 2) + (12 - 8 * u ^ 2)) - 151 * (cP + cQ) + 8 * x2 +
          126 * Real.sqrt (cP * cQ)) :
    Ψ ≤ 668 - K0 - 352 * v ^ 2 - (352 - 2 * K0) * u ^ 2 + 32 * u + 32 * u * v ∧
    668 - K0 - 352 * v ^ 2 - (352 - 2 * K0) * u ^ 2 + 32 * u + 32 * u * v ≤
      1742677172 / 3192895 ∧
    Ψ < 546 := by
  have hpen : -151 * (cP + cQ) + 126 * Real.sqrt (cP * cQ) ≤ -K0 * cQ := by
    have hcomp :
        -151 * (cP + cQ) + 126 * Real.sqrt (cP * cQ) + K0 * cQ =
          -151 * (Real.sqrt cP - (63 / 151) * Real.sqrt cQ) ^ 2 := by
      rw [Real.sqrt_mul hcP0]
      have h1 : Real.sqrt cP ^ 2 = cP := Real.sq_sqrt hcP0
      have h2 : Real.sqrt cQ ^ 2 = cQ := Real.sq_sqrt hcQ0
      dsimp [K0]
      nlinarith [h1, h2]
    nlinarith [sq_nonneg (Real.sqrt cP - (63 / 151) * Real.sqrt cQ)]
  have hK0pos : 0 ≤ K0 := by norm_num [K0]
  have hKcQ : -K0 * cQ ≤ -K0 * (1 - 2 * u ^ 2) := by nlinarith
  have h1 : Ψ ≤ 668 - K0 - 352 * v ^ 2 - (352 - 2 * K0) * u ^ 2 + 32 * u + 32 * u * v := by
    linarith
  have h2 : 668 - K0 - 352 * v ^ 2 - (352 - 2 * K0) * u ^ 2 + 32 * u + 32 * u * v ≤
      1742677172 / 3192895 := by
    dsimp [K0]
    nlinarith [sq_nonneg (v - u / 22), sq_nonneg (u - 26576 / 169160)]
  exact ⟨h1, h2, by linarith⟩

/-- Structured data for any four-qubit rank-5 projector classical on at least one site
(after permuting that site first and aligning its classical axis along `Z`). -/
structure SingleClassicalRank5Data where
  r : ℕ
  s : ℕ
  hr_add_s : r + s = 5
  A1P : ℝ
  A1Q : ℝ
  cP : ℝ
  cQ : ℝ
  x1 : ℝ
  x2 : ℝ
  x3 : ℝ
  hcP0 : 0 ≤ cP
  hcQ0 : 0 ≤ cQ
  hsum_x : x1 + x2 + x3 ≤ 8 * ((min r s : ℕ) : ℝ) - (r : ℝ) * (s : ℝ)
  hx3_cs : x3 ≤ Real.sqrt (cP * cQ)
  -- Block-specific exact sector constraints from Sections 1–2 (symmetric in P ↔ Q)
  hblock :
    (r = 0 ∧ s = 5 ∧ A1P = 0 ∧ cP = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ A1Q + cQ = 4 + 8 * t ^ 2 ∧ (2 * t - 1) ^ 2 ≤ cQ) ∨
    (r = 5 ∧ s = 0 ∧ A1Q = 0 ∧ cQ = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ A1P + cP = 4 + 8 * t ^ 2 ∧ (2 * t - 1) ^ 2 ≤ cP) ∨
    (r = 1 ∧ s = 4 ∧ A1P + cP = 4 ∧ 1 ≤ cP ∧
      ∃ w : ℝ, 0 ≤ w ∧ A1Q + cQ = 16 - 8 * w ^ 2 ∧ x2 ≤ 4 * w) ∨
    (r = 4 ∧ s = 1 ∧ A1Q + cQ = 4 ∧ 1 ≤ cQ ∧
      ∃ w : ℝ, 0 ≤ w ∧ A1P + cP = 16 - 8 * w ^ 2 ∧ x2 ≤ 4 * w) ∨
    (r = 2 ∧ s = 3 ∧
      ∃ v u : ℝ, 0 ≤ v ∧ v ≤ 1 ∧ 0 ≤ u ∧ u ≤ 1 ∧
        A1P + cP = 8 - 8 * v ^ 2 ∧ A1Q + cQ = 12 - 8 * u ^ 2 ∧
        1 - 2 * u ^ 2 ≤ cQ ∧ x2 ≤ 2 + 4 * u * (1 + v)) ∨
    (r = 3 ∧ s = 2 ∧
      ∃ v u : ℝ, 0 ≤ v ∧ v ≤ 1 ∧ 0 ≤ u ∧ u ≤ 1 ∧
        A1Q + cQ = 8 - 8 * v ^ 2 ∧ A1P + cP = 12 - 8 * u ^ 2 ∧
        1 - 2 * u ^ 2 ≤ cP ∧ x2 ≤ 2 + 4 * u * (1 + v))

/-- The four-qubit signed witness `Ψ = 20 A₁ - 24 A₃ - 107 A₄` of a single-classical-site
rank-five projector `P ⊕ Q`. -/
def SingleClassicalRank5Data.psi (D : SingleClassicalRank5Data) : ℝ :=
  let r : ℝ := D.r
  let s : ℝ := D.s
  let hP := 8 * r - r ^ 2
  let hQ := 8 * s - s ^ 2
  let oP := D.A1P + D.cP
  let oQ := D.A1Q + D.cQ
  let A2P := hP - oP
  let A2Q := hQ - oQ
  let A1_4 := (r - s) ^ 2 + D.A1P + D.A1Q + 2 * D.x1
  let A3_4 := A2P + A2Q - 2 * D.x2 + D.cP + D.cQ + 2 * D.x3
  let A4_4 := D.cP + D.cQ - 2 * D.x3
  20 * A1_4 - 24 * A3_4 - 107 * A4_4

/-- Theorem 3 (Unified exclusion of all single-classical-site rank-five Bell ensembles):
1. Every rank-five four-qubit projector classical on at least one local site (with any
   ordered block ranks `r + s = 5`) satisfies `Ψ ≤ 1742677172 / 3192895 < 546`.
2. Consequently, no finite convex ensemble supported solely on single-classical-site
   rank-five projectors can attain the Bell-endpoint target `Ψ*(5^{1/4}/2) > 548`. -/
theorem all_single_classical_site_psi_lt_546 :
    (∀ D : SingleClassicalRank5Data, D.psi ≤ 1742677172 / 3192895 ∧ D.psi < 546) ∧
    (∀ {m : ℕ} (p : Fin m → ℝ) (Ds : Fin m → SingleClassicalRank5Data) (f : ℝ),
      (∀ i, 0 ≤ p i) → (∑ i, p i = 1) → 0 < f → (2 * f) ^ 4 = 5 →
      ∑ i, p i * (Ds i).psi < psiTarget f) := by
  have hsingle : ∀ D : SingleClassicalRank5Data, D.psi ≤ 1742677172 / 3192895 ∧ D.psi < 546 := by
    intro D
    have hM := single_classical_walsh_expansion_and_master_bound
      (D.r : ℝ) (D.s : ℝ) D.A1P D.A1Q D.cP D.cQ D.x1 D.x2 D.x3
      (8 * ((min D.r D.s : ℕ) : ℝ) - (D.r : ℝ) * (D.s : ℝ))
      D.hcP0 D.hcQ0 D.hsum_x D.hx3_cs
    have hEq5 :
        D.psi ≤ 20 * ((D.r : ℝ) - (D.s : ℝ)) ^ 2 -
            24 * ((8 * (D.r : ℝ) - (D.r : ℝ) ^ 2) + (8 * (D.s : ℝ) - (D.s : ℝ) ^ 2)) +
            40 * (8 * ((min D.r D.s : ℕ) : ℝ) - (D.r : ℝ) * (D.s : ℝ)) +
            44 * ((D.A1P + D.cP) + (D.A1Q + D.cQ)) -
            151 * (D.cP + D.cQ) + 8 * D.x2 + 126 * Real.sqrt (D.cP * D.cQ) := hM.2.1
    rcases D.hblock with
        ⟨hr, hs, hA1P, hcP, _hx1, hx2, _hx3, t, ht0, ht1, hoQ, hcQ⟩ |
        ⟨hr, hs, hA1Q, hcQ, _hx1, hx2, _hx3, t, ht0, ht1, hoP, hcP⟩ |
        ⟨hr, hs, hoP, hcP1, w, _hw0, hoQ, hx2⟩ |
        ⟨hr, hs, hoQ, hcQ1, w, _hw0, hoP, hx2⟩ |
        ⟨hr, hs, v, u, _hv0, _hv1, _hu0, _hu1, hoP, hoQ, hcQ_ge, hx2⟩ |
        ⟨hr, hs, v, u, _hv0, _hv1, _hu0, _hu1, hoQ, hoP, hcP_ge, hx2⟩
    · have hΨ' : D.psi ≤ 20 * (0 - 5 : ℝ) ^ 2 - 24 * (0 + 15 : ℝ) + 40 * 0 +
          44 * (0 + (4 + 8 * t ^ 2)) - 151 * (0 + D.cQ) + 8 * 0 + 126 * 0 := by
        rw [hr, hs] at hEq5
        simp only [Nat.cast_zero, Nat.cast_ofNat, min_eq_left (by decide : 0 ≤ 5)] at hEq5
        rw [hA1P, hcP, hx2, hoQ] at hEq5
        simp only [zero_mul, Real.sqrt_zero, mul_zero, zero_add] at hEq5
        linarith
      have h05 := pattern_05_psi_le_517 t D.cQ D.psi ht0 ht1 hcQ hΨ'
      exact ⟨by linarith, h05.2.2⟩
    · have hΨ' : D.psi ≤ 20 * (0 - 5 : ℝ) ^ 2 - 24 * (0 + 15 : ℝ) + 40 * 0 +
          44 * (0 + (4 + 8 * t ^ 2)) - 151 * (0 + D.cP) + 8 * 0 + 126 * 0 := by
        rw [hr, hs] at hEq5
        simp only [Nat.cast_zero, Nat.cast_ofNat, min_eq_right (by decide : 0 ≤ 5)] at hEq5
        rw [hA1Q, hcQ, hx2, hoP] at hEq5
        simp only [mul_zero, Real.sqrt_zero, add_zero] at hEq5
        linarith
      have h05 := pattern_05_psi_le_517 t D.cP D.psi ht0 ht1 hcP hΨ'
      exact ⟨by linarith, h05.2.2⟩
    · have hΨ' : D.psi ≤ 20 * (1 - 4 : ℝ) ^ 2 - 24 * (7 + 16 : ℝ) + 40 * 4 +
          44 * (4 + (16 - 8 * w ^ 2)) - 151 * (D.cP + D.cQ) + 8 * D.x2 +
          126 * Real.sqrt (D.cP * D.cQ) := by
        rw [hr, hs] at hEq5
        simp only [Nat.cast_one, Nat.cast_ofNat, min_eq_left (by decide : 1 ≤ 4)] at hEq5
        rw [hoP, hoQ] at hEq5
        linarith
      have h14 := pattern_14_psi_le_exact w D.cP D.cQ D.x2 D.psi hcP1 D.hcQ0 hx2 hΨ'
      exact ⟨by linarith, h14.2.2⟩
    · have hΨ' : D.psi ≤ 20 * (1 - 4 : ℝ) ^ 2 - 24 * (7 + 16 : ℝ) + 40 * 4 +
          44 * (4 + (16 - 8 * w ^ 2)) - 151 * (D.cQ + D.cP) + 8 * D.x2 +
          126 * Real.sqrt (D.cQ * D.cP) := by
        rw [hr, hs] at hEq5
        simp only [Nat.cast_one, Nat.cast_ofNat, min_eq_right (by decide : 1 ≤ 4)] at hEq5
        rw [hoP, hoQ, mul_comm D.cP D.cQ] at hEq5
        linarith
      have h14 := pattern_14_psi_le_exact w D.cQ D.cP D.x2 D.psi hcQ1 D.hcP0 hx2 hΨ'
      exact ⟨by linarith, h14.2.2⟩
    · have hΨ' : D.psi ≤ 20 * (2 - 3 : ℝ) ^ 2 - 24 * (12 + 15 : ℝ) + 40 * 10 +
          44 * ((8 - 8 * v ^ 2) + (12 - 8 * u ^ 2)) - 151 * (D.cP + D.cQ) + 8 * D.x2 +
          126 * Real.sqrt (D.cP * D.cQ) := by
        rw [hr, hs] at hEq5
        simp only [Nat.cast_ofNat, min_eq_left (by decide : 2 ≤ 3)] at hEq5
        rw [hoP, hoQ] at hEq5
        linarith
      have h23 := pattern_23_psi_le_exact v u D.cP D.cQ D.x2 D.psi
        D.hcP0 D.hcQ0 hcQ_ge hx2 hΨ'
      exact ⟨by linarith, h23.2.2⟩
    · have hΨ' : D.psi ≤ 20 * (2 - 3 : ℝ) ^ 2 - 24 * (12 + 15 : ℝ) + 40 * 10 +
          44 * ((8 - 8 * v ^ 2) + (12 - 8 * u ^ 2)) - 151 * (D.cQ + D.cP) + 8 * D.x2 +
          126 * Real.sqrt (D.cQ * D.cP) := by
        rw [hr, hs] at hEq5
        simp only [Nat.cast_ofNat, min_eq_right (by decide : 2 ≤ 3)] at hEq5
        rw [hoP, hoQ, mul_comm D.cP D.cQ] at hEq5
        linarith
      have h23 := pattern_23_psi_le_exact v u D.cQ D.cP D.x2 D.psi
        D.hcQ0 D.hcP0 hcP_ge hx2 hΨ'
      exact ⟨by linarith, h23.2.2⟩
  refine ⟨hsingle, ?_⟩
  intro m p Ds f hp0 hpsum hf0 hf4
  have htgt := (bell_endpoint_psi_target_gt_548 f hf0 hf4).2.2
  have havg : ∑ i : Fin m, p i * (Ds i).psi ≤ 546 := by
    calc
      ∑ i : Fin m, p i * (Ds i).psi
        ≤ ∑ i : Fin m, p i * 546 := by
            refine Finset.sum_le_sum (fun i _ => ?_)
            exact mul_le_mul_of_nonneg_left (le_of_lt (hsingle (Ds i)).2) (hp0 i)
      _ = (∑ i : Fin m, p i) * 546 := by rw [← Finset.sum_mul]
      _ = 546 := by rw [hpsum, one_mul]
  linarith

/-- Bit `k` (`0` or `1`) of a four-cube vertex `s : Fin 16`. -/
def cubeBit (k : Fin 4) (s : Fin 16) : ℕ := (s.val >>> k.val) &&& 1

/-- Signed coordinate `±1` of a four-cube vertex `s : Fin 16`. -/
def cubeSign (k : Fin 4) (s : Fin 16) : ℤ :=
  if cubeBit k s = 0 then 1 else -1

private lemma cube_one_fixed_card (k₀ : Fin 4) (a0 : Fin 2) :
    (Finset.univ.filter (fun s : Fin 16 => cubeBit k₀ s = a0.val)).card = 8 := by
  revert k₀ a0; decide

private lemma cube_two_fixed_card (k₀ k₁ : Fin 4) (h01 : k₀ ≠ k₁) (a0 : Fin 2) :
    (Finset.univ.filter (fun s : Fin 16 => cubeBit k₀ s = a0.val ∧ cubeBit k₁ s = 0)).card = 4 := by
  revert k₀ k₁ h01 a0; decide

private lemma cube_three_fixed_card (k₀ k₁ k₂ : Fin 4)
    (h01 : k₀ ≠ k₁) (h02 : k₀ ≠ k₂) (h12 : k₁ ≠ k₂) (a0 a1 a2 : Fin 2) :
    (Finset.univ.filter (fun s : Fin 16 =>
      cubeBit k₀ s = a0.val ∧ cubeBit k₁ s = a1.val ∧ cubeBit k₂ s = a2.val)).card = 2 := by
  revert k₀ k₁ k₂ h01 h02 h12 a0 a1 a2; decide

/-- Universal one-body bound `A₁ ≤ 36` on the 4-cube hypersimplex, universal witness bound
`Ψ ≤ 720`, and necessary non-single-classical-site ensemble weight `> 1 / 87` (Section 3). -/
theorem single_classical_universal_and_weight_bound :
    (∀ S : Finset (Fin 16), S.card = 5 →
      ∑ k : Fin 4, (∑ s ∈ S, cubeSign k s) ^ 2 ≤ 36) ∧
    (∃ S : Finset (Fin 16), S.card = 5 ∧
      ∑ k : Fin 4, (∑ s ∈ S, cubeSign k s) ^ 2 = 36) ∧
    (∀ A1 A3 A4 : ℝ, A1 ≤ 36 → 0 ≤ A3 → 0 ≤ A4 →
      20 * A1 - 24 * A3 - 107 * A4 ≤ 720) ∧
    (∀ (p Ψcl Ψnc f : ℝ), 0 ≤ p → p ≤ 1 →
      Ψcl ≤ 546 → Ψnc ≤ 720 → 0 < f → (2 * f) ^ 4 = 5 →
      p * Ψcl + (1 - p) * Ψnc = psiTarget f →
      (1 : ℝ) / 87 < 1 - p) := by
  have hcube : ∀ S : Finset (Fin 16), S.card = 5 →
      ∑ k : Fin 4, (∑ s ∈ S, cubeSign k s) ^ 2 ≤ 36 := by
    intro S hcard
    have hbit_lt : ∀ k s, cubeBit k s < 2 := by
      intro k s; fin_cases k <;> fin_cases s <;> decide
    have hbias : ∀ k : Fin 4,
        ∑ s ∈ S, cubeSign k s = 2 * ((S.filter (fun s => cubeBit k s = 0)).card : ℤ) - 5 := by
      intro k
      let S0 := S.filter (fun s => cubeBit k s = 0)
      let S1 := S.filter (fun s => ¬ (cubeBit k s = 0))
      have hdisj : Disjoint S0 S1 := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
      have hunion : S0 ∪ S1 = S := Finset.filter_union_filter_not_eq _ _
      have hcards : S0.card + S1.card = 5 := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, hcard]
      have hsum : ∑ s ∈ S, cubeSign k s = (S0.card : ℤ) - (S1.card : ℤ) := by
        rw [← hunion, Finset.sum_union hdisj]
        have h0 : ∑ s ∈ S0, cubeSign k s = (S0.card : ℤ) := by
          have : ∀ s ∈ S0, cubeSign k s = 1 := fun s hs => by
            simp [cubeSign, (Finset.mem_filter.mp hs).2]
          rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
        have h1 : ∑ s ∈ S1, cubeSign k s = -(S1.card : ℤ) := by
          have : ∀ s ∈ S1, cubeSign k s = -1 := fun s hs => by
            simp [cubeSign, (Finset.mem_filter.mp hs).2]
          rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
          ring
        linarith
      dsimp only [S0] at hcards hsum
      omega
    have hcle5 : ∀ k : Fin 4, (S.filter (fun s => cubeBit k s = 0)).card ≤ 5 := fun k => by
      calc
        (S.filter (fun s => cubeBit k s = 0)).card ≤ S.card := Finset.card_filter_le _ _
        _ = 5 := hcard
    by_cases hconst : ∃ k₀ : Fin 4,
        (S.filter (fun s => cubeBit k₀ s = 0)).card = 0 ∨
        (S.filter (fun s => cubeBit k₀ s = 0)).card = 5
    · rcases hconst with ⟨k₀, hk₀⟩
      have ha0 : ∃ a0 : Fin 2, ∀ s ∈ S, cubeBit k₀ s = a0.val := by
        rcases hk₀ with h0 | h5
        · refine ⟨1, fun s hs => ?_⟩
          have hne : cubeBit k₀ s ≠ 0 := by
            intro h
            have hmem : s ∈ S.filter (fun s => cubeBit k₀ s = 0) := Finset.mem_filter.mpr ⟨hs, h⟩
            rw [Finset.card_eq_zero.mp h0] at hmem
            exact Finset.notMem_empty _ hmem
          have hlt := hbit_lt k₀ s
          omega
        · refine ⟨0, fun s hs => ?_⟩
          have heq : S.filter (fun s => cubeBit k₀ s = 0) = S :=
            Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
          have hmem : s ∈ S.filter (fun s => cubeBit k₀ s = 0) := by rw [heq]; exact hs
          exact (Finset.mem_filter.mp hmem).2
      rcases ha0 with ⟨a0, ha0⟩
      let F : Finset (Fin 16) := Finset.univ.filter (fun s => cubeBit k₀ s = a0.val)
      have hFcard : F.card = 8 := cube_one_fixed_card k₀ a0
      have hSF : S ⊆ F := fun s hs => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha0 s hs⟩
      let T : Finset (Fin 16) := F \ S
      have hTcard : T.card = 3 := by
        dsimp only [T]
        rw [Finset.card_sdiff_of_subset hSF]
        omega
      have hsplit_card : ∀ k : Fin 4, k ≠ k₀ →
          (S.filter (fun s => cubeBit k s = 0)).card +
            (T.filter (fun s => cubeBit k s = 0)).card = 4 := by
        intro k hk0
        have hdisj : Disjoint (S.filter (fun s => cubeBit k s = 0))
            (T.filter (fun s => cubeBit k s = 0)) := by
          refine Finset.disjoint_left.mpr (fun s hs ht => ?_)
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp ht).1).2 (Finset.mem_filter.mp hs).1
        have hunion :
            S.filter (fun s => cubeBit k s = 0) ∪ T.filter (fun s => cubeBit k s = 0) =
              F.filter (fun s => cubeBit k s = 0) := by
          rw [← Finset.filter_union, Finset.union_sdiff_of_subset hSF]
        have hF0 : (F.filter (fun s => cubeBit k s = 0)).card = 4 := by
          have heq : F.filter (fun s => cubeBit k s = 0) =
              Finset.univ.filter (fun s : Fin 16 => cubeBit k₀ s = a0.val ∧ cubeBit k s = 0) := by
            ext s; simp [F]
          rw [heq]
          exact cube_two_fixed_card k₀ k hk0.symm a0
        rw [← Finset.card_union_of_disjoint hdisj, hunion, hF0]
      have hother_le9 : ∀ k : Fin 4, k ≠ k₀ →
          (∑ s ∈ S, cubeSign k s) ^ 2 ≤ 9 := by
        intro k hk0
        have hsp := hsplit_card k hk0
        have hTle : (T.filter (fun s => cubeBit k s = 0)).card ≤ 3 := by
          calc
            (T.filter (fun s => cubeBit k s = 0)).card ≤ T.card := Finset.card_filter_le _ _
            _ = 3 := hTcard
        have hb := hbias k
        have hrange : (1 : ℤ) ≤ ((S.filter (fun s => cubeBit k s = 0)).card : ℤ) ∧
            ((S.filter (fun s => cubeBit k s = 0)).card : ℤ) ≤ 4 := by omega
        nlinarith
      have hconst_on_T : ∀ k : Fin 4, k ≠ k₀ →
          2 ≤ (∑ s ∈ S, cubeSign k s) ^ 2 →
          ∃ a : Fin 2, ∀ s ∈ T, cubeBit k s = a.val := by
        intro k hk0 hgt1
        have hsp := hsplit_card k hk0
        have hTle : (T.filter (fun s => cubeBit k s = 0)).card ≤ 3 := by
          calc
            (T.filter (fun s => cubeBit k s = 0)).card ≤ T.card := Finset.card_filter_le _ _
            _ = 3 := hTcard
        have hb := hbias k
        have hT03 : (T.filter (fun s => cubeBit k s = 0)).card = 0 ∨
            (T.filter (fun s => cubeBit k s = 0)).card = 3 := by
          have hcS : (S.filter (fun s => cubeBit k s = 0)).card = 1 ∨
              (S.filter (fun s => cubeBit k s = 0)).card = 4 := by
            have h14 : 1 ≤ (S.filter (fun s => cubeBit k s = 0)).card ∧
                (S.filter (fun s => cubeBit k s = 0)).card ≤ 4 := by omega
            by_contra h
            have h23 : ((S.filter (fun s => cubeBit k s = 0)).card : ℤ) = 2 ∨
                ((S.filter (fun s => cubeBit k s = 0)).card : ℤ) = 3 := by omega
            rcases h23 with h2 | h3 <;> nlinarith
          omega
        rcases hT03 with h0 | h3
        · refine ⟨1, fun s hs => ?_⟩
          have hne : cubeBit k s ≠ 0 := by
            intro h
            have hmem : s ∈ T.filter (fun s => cubeBit k s = 0) := Finset.mem_filter.mpr ⟨hs, h⟩
            rw [Finset.card_eq_zero.mp h0] at hmem
            exact Finset.notMem_empty _ hmem
          have hlt := hbit_lt k s
          omega
        · refine ⟨0, fun s hs => ?_⟩
          have heq : T.filter (fun s => cubeBit k s = 0) = T :=
            Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
          have hmem : s ∈ T.filter (fun s => cubeBit k s = 0) := by rw [heq]; exact hs
          exact (Finset.mem_filter.mp hmem).2
      have hnot_two : ∀ k₁ k₂ : Fin 4, k₁ ≠ k₀ → k₂ ≠ k₀ → k₁ ≠ k₂ →
          ¬ (2 ≤ (∑ s ∈ S, cubeSign k₁ s) ^ 2 ∧ 2 ≤ (∑ s ∈ S, cubeSign k₂ s) ^ 2) := by
        intro k₁ k₂ h10 h20 h12 ⟨hg1, hg2⟩
        rcases hconst_on_T k₁ h10 hg1 with ⟨a1, ha1⟩
        rcases hconst_on_T k₂ h20 hg2 with ⟨a2, ha2⟩
        have hTsub : T ⊆ Finset.univ.filter (fun s : Fin 16 =>
            cubeBit k₀ s = a0.val ∧ cubeBit k₁ s = a1.val ∧ cubeBit k₂ s = a2.val) := by
          intro s hs
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ha1 s hs, ha2 s hs⟩
          exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hs).1).2
        have hle2 := Finset.card_le_card hTsub
        rw [cube_three_fixed_card k₀ k₁ k₂ h10.symm h20.symm h12 a0 a1 a2] at hle2
        omega
      have hk0_le25 : (∑ s ∈ S, cubeSign k₀ s) ^ 2 ≤ 25 := by
        have hb := hbias k₀
        have hk0Z : ((S.filter (fun s => cubeBit k₀ s = 0)).card : ℤ) = 0 ∨
            ((S.filter (fun s => cubeBit k₀ s = 0)).card : ℤ) = 5 := by
          rcases hk₀ with h0 | h5
          · left; exact_mod_cast h0
          · right; exact_mod_cast h5
        rcases hk0Z with h0 | h5 <;> nlinarith
      rw [Fin.sum_univ_four]
      fin_cases k₀
      · have h0 : (∑ s ∈ S, cubeSign 0 s) ^ 2 ≤ 25 := hk0_le25
        have h1 := hother_le9 1 (by decide)
        have h2 := hother_le9 2 (by decide)
        have h3 := hother_le9 3 (by decide)
        have h12 := hnot_two 1 2 (by decide) (by decide) (by decide)
        have h13 := hnot_two 1 3 (by decide) (by decide) (by decide)
        have h23 := hnot_two 2 3 (by decide) (by decide) (by decide)
        omega
      · have h1 : (∑ s ∈ S, cubeSign 1 s) ^ 2 ≤ 25 := hk0_le25
        have h0 := hother_le9 0 (by decide)
        have h2 := hother_le9 2 (by decide)
        have h3 := hother_le9 3 (by decide)
        have h02 := hnot_two 0 2 (by decide) (by decide) (by decide)
        have h03 := hnot_two 0 3 (by decide) (by decide) (by decide)
        have h23 := hnot_two 2 3 (by decide) (by decide) (by decide)
        omega
      · have h2 : (∑ s ∈ S, cubeSign 2 s) ^ 2 ≤ 25 := hk0_le25
        have h0 := hother_le9 0 (by decide)
        have h1 := hother_le9 1 (by decide)
        have h3 := hother_le9 3 (by decide)
        have h01 := hnot_two 0 1 (by decide) (by decide) (by decide)
        have h03 := hnot_two 0 3 (by decide) (by decide) (by decide)
        have h13 := hnot_two 1 3 (by decide) (by decide) (by decide)
        omega
      · have h3 : (∑ s ∈ S, cubeSign 3 s) ^ 2 ≤ 25 := hk0_le25
        have h0 := hother_le9 0 (by decide)
        have h1 := hother_le9 1 (by decide)
        have h2 := hother_le9 2 (by decide)
        have h01 := hnot_two 0 1 (by decide) (by decide) (by decide)
        have h02 := hnot_two 0 2 (by decide) (by decide) (by decide)
        have h12 := hnot_two 1 2 (by decide) (by decide) (by decide)
        omega
    · have hle9 : ∀ k : Fin 4, (∑ s ∈ S, cubeSign k s) ^ 2 ≤ 9 := by
        intro k
        have hk := hbias k
        have hle := hcle5 k
        have hne0 : (S.filter (fun s => cubeBit k s = 0)).card ≠ 0 :=
          fun h => hconst ⟨k, Or.inl h⟩
        have hne5 : (S.filter (fun s => cubeBit k s = 0)).card ≠ 5 :=
          fun h => hconst ⟨k, Or.inr h⟩
        have hrange : (1 : ℤ) ≤ ((S.filter (fun s => cubeBit k s = 0)).card : ℤ) ∧
            ((S.filter (fun s => cubeBit k s = 0)).card : ℤ) ≤ 4 := by omega
        nlinarith
      calc
        ∑ k : Fin 4, (∑ s ∈ S, cubeSign k s) ^ 2 ≤ ∑ _k : Fin 4, (9 : ℤ) :=
          Finset.sum_le_sum (fun k _ => hle9 k)
        _ = 36 := by decide
  refine ⟨hcube, ?_, ?_, ?_⟩
  · refine ⟨({0, 1, 2, 3, 4} : Finset (Fin 16)), by decide, by decide⟩
  · intro A1 A3 A4 hA1 hA3 hA4; linarith
  · intro p Ψcl Ψnc f hp0 hp1 hcl hnc hf0 hf4 hmix
    have htgt := (bell_endpoint_psi_target_gt_548 f hf0 hf4).2.2
    nlinarith

/-- One-site pinching coherence lower bounds (Section 3):
shifting `Ψ = 20 A₁ - 24 A₃ - 107 A₄` by `107 ∑_{j=1}^4 A_j = 107 · 55` yields the
convex nonnegative quadratic form `127 A₁ + 107 A₂ + 83 A₃` with largest coefficient `127`
(`107` when discarded weight-1 coefficients vanish on an aligned axis).
Under Pauli orthogonality `A_j(P) = A_j(B) + d_j` (`d_j ≥ 0`, `∑ d_j = 16 δ`):
1. General site & axis: `Ψ(P) ≤ 546 + 16 · 127 δ`, so at the Bell endpoint `E[δ] > 1 / 1016`.
2. Aligned axis (`d₁ = 0`): `Ψ(P) ≤ 546 + 16 · 107 δ`, so at the Bell endpoint `E[δ] > 1 / 856`. -/
theorem single_classical_pinching_coherence_bounds :
    (∀ A1 A2 A3 A4 : ℝ,
      (20 * A1 - 24 * A3 - 107 * A4) + 107 * (A1 + A2 + A3 + A4) =
        127 * A1 + 107 * A2 + 83 * A3) ∧
    (∀ (A1P A2P A3P A4P A1B A2B A3B A4B d1 d2 d3 d4 δ : ℝ),
      A1P + A2P + A3P + A4P = 55 →
      A1P = A1B + d1 → A2P = A2B + d2 → A3P = A3B + d3 → A4P = A4B + d4 →
      0 ≤ d1 → 0 ≤ d2 → 0 ≤ d3 → 0 ≤ d4 →
      d1 + d2 + d3 + d4 = 16 * δ →
      127 * A1B + 107 * A2B + 83 * A3B ≤ 546 + 107 * 55 →
      20 * A1P - 24 * A3P - 107 * A4P ≤ 546 + 16 * 127 * δ ∧
      (d1 = 0 → 20 * A1P - 24 * A3P - 107 * A4P ≤ 546 + 16 * 107 * δ)) ∧
    (∀ (δmean f : ℝ), 0 < f → (2 * f) ^ 4 = 5 →
      psiTarget f ≤ 546 + 16 * 127 * δmean → (1 : ℝ) / 1016 < δmean) ∧
    (∀ (δmean f : ℝ), 0 < f → (2 * f) ^ 4 = 5 →
      psiTarget f ≤ 546 + 16 * 107 * δmean → (1 : ℝ) / 856 < δmean) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A1 A2 A3 A4; ring
  · intro A1P A2P A3P A4P A1B A2B A3B A4B d1 d2 d3 d4 δ
      hsum h1 h2 h3 h4 hd1 hd2 hd3 hd4 hdd hB
    have hshift : 20 * A1P - 24 * A3P - 107 * A4P =
        (127 * A1B + 107 * A2B + 83 * A3B) + (127 * d1 + 107 * d2 + 83 * d3) - 107 * 55 := by
      linarith
    constructor
    · linarith
    · intro hd10; linarith
  · intro δmean f hf0 hf4 hle
    have htgt := (bell_endpoint_psi_target_gt_548 f hf0 hf4).2.2
    linarith
  · intro δmean f hf0 hf4 hle
    have htgt := (bell_endpoint_psi_target_gt_548 f hf0 hf4).2.2
    linarith

end IsotropicZeroErrorSchmidt.SingleClassicalExclusion
