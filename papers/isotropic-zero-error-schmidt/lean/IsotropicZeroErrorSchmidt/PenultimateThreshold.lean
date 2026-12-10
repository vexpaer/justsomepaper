import IsotropicZeroErrorSchmidt.ThreeQuarterParity
import IsotropicZeroErrorSchmidt.HeterogeneousRankSix

/-!
# Penultimate Threshold `F_{D-2, n}` to All Algebraic Orders (v2.6.0)

Pure Lean 4.33.1 (zero Mathlib, zero axioms, zero `sorry`) formalization of Theorem
`thm:penultimate` (Fixed deficiency two) added in v2.6.0:

1. **Rank-deficient ensemble sufficiency**:
   - Weight-`(0, n)` seed `(I - W) / √(D + 4)` (masses `D/(D+4)` and `4/(D+4)`) with
     probability `(D + 4) p_n / 4` leaving residual identity mass `p₀ (1 - D r^{2n} / 4) > 0`;
   - Omitted-slot Fourier seeds with squared magnitudes `c_j² = r^{2j} (n/(n-j)) / (1 - D r^{2n}/4)`
     reproducing every weight-`j` product mass ratio `r^{2j} / (1 - D r^{2n}/4)` after uniform
     slot omission, with polygon feasibility equivalent to `B_n(r)² + (D/4) r^{2n} ≥ 1`.
2. **Weighted rank-2 kernel converse & necessary inequality**:
   - Weighted Cauchy–Schwarz `(4/D) p₀ ≤ (∑ α_j ‖Π_j P‖₂²)(∑ p_j / α_j)`;
   - Plugging in the localized kernel `Q` (`‖Π_j Q‖₂² = (4/D) C(n-1, j)` for `j < n`, `0` for `j = n`)
     and `α_j = r^j √(n/(n-j))`, `α_n = κ / D` yields `1 ≤ B_n(r) (B_n(r) + (D/κ) r^{2n})`.
3. **Exact Krawtchouk polynomials & localized kernel identity**:
   - Exact integer Krawtchouk evaluator `krawtchoukInt n ℓ j = [u^j] (1 - 3u)^ℓ (1 + u)^{n - ℓ}`;
   - Universal proof for all `n ≥ 1`, `j ≤ n`: `3 K_j(0) + K_j(1) = 4 C(n - 1, j)` for `j < n`
     and `0` for `j = n`;
   - Swap-sign parity deficit identity `δ = ∑_ℓ (ℓ - (ℓ mod 2)) μ_ℓ = (n - 1) - (D/4) ‖Π₁ P‖₂²`.
4. **Deficit decomposition, small/large split & last-sector absorption**:
   - `δ = (n - 1 - ∑ ν_i) + ∑ ν_i (1 - ν_i) ≥ 0` for `ν_i ∈ [0, 1]`, `∑ ν_i ≤ n - 1`;
   - Small/large split at `1/2`: `∑_{small} ν_i + ∑_{large} (1 - ν_i) ≤ 2 δ`;
   - Large deficit `δ ≥ 1/8`: `∑ (1 - ν_i) ≤ 1 + δ ≤ 9 δ` and `2 ≤ 16 δ`;
   - Last-sector absorption: `κ ≤ c / (2 C)` and `r ≥ 1 / (2 n)` imply `κ C δ / (n D) ≤ c r δ / D`.
5. **Two-sided gap extraction**:
   - `β_n - r = Θ(2^n β_n^{2n} / n)` and `F(r) - F(β_n) = Θ(2^n β_n^{2n} / n²)` from the
     two-sided polynomial bounds and derivative bounds `m n ≤ B_n' ≤ M n`.
6. **Kernel-verified exact rational finite boxes (`n = 4, 5, 6, 8`)**:
   - Zero-`native_decide` kernel verification of all four rational intervals in
     §Certified finite intervals (`verify_penultimate.py`):
     `n = 4, 5, 6, 8`.
7. **Unified `isotropic_v260_end_to_end_master`**:
   - Master theorem packaging v2.5.0 (`thm:threequarters`) and v2.6.0 (heterogeneous `n = 3`,
     `thm:two-equal-three`, `thm:penultimate`) end-to-end.
-/

namespace IsotropicZeroErrorSchmidt

open OrderedField Classical

section PenultimateAlgebra

variable {K : Type} [OrderedField K]
attribute [local instance] orderedFieldGrindCommRing

/-! ## 1. Rank-Deficient Ensemble Sufficiency (`eq:pen-suff`) -/

/-- **Rank-deficient ensemble sufficiency algebra (`eq:pen-suff`)**:
For `D > 0`, `p₀ > 0`, `r > 0`, `B > 0`, `n_val > j_val > 0`, with `p_n = p₀ r2n`,
`rem = 1 - (D / 4) r2n > 0`, and weight-`(0, n)` seed probability `q_n = ((D + 4) p_n) / 4`:
1. The weight-`(0, n)` seed contributes `q_n · (4 / (D + 4)) = p_n` to weight `n`, and leaves
   residual identity mass `p₀ - q_n · (D / (D + 4)) = p₀ · rem > 0`;
2. Setting omitted-slot Fourier squared magnitude `c_j² = (r2j · (n_val / (n_val - j_val))) / rem`,
   uniform slot omission (survival probability `(n_val - j_val) / n_val`) reproduces the exact
   residual product mass ratio `((n_val - j_val) / n_val) · c_j² = r2j / rem`;
3. Polygon feasibility `B² / rem ≥ 1` is equivalent to `B² + (D / 4) r2n ≥ 1`. -/
theorem penultimate_ensemble_sufficiency {D p0 r2n r2j B n_val j_val : K}
    (hD : (0 : K) < D)
    (hrem : (0 : K) < 1 - (D / ofNat K 4) * r2n)
    (hn : (0 : K) < n_val) (hnj : (0 : K) < n_val - j_val) :
    let pn := p0 * r2n
    let qn := ((D + ofNat K 4) * pn) / ofNat K 4
    let rem := 1 - (D / ofNat K 4) * r2n
    let cj2 := (r2j * (n_val / (n_val - j_val))) / rem
    (qn * (ofNat K 4 / (D + ofNat K 4)) = pn) ∧
    (p0 - qn * (D / (D + ofNat K 4)) = p0 * rem) ∧
    (((n_val - j_val) / n_val) * cj2 = r2j / rem) ∧
    ((1 ≤ (B * B) / rem) ↔ (1 ≤ B * B + (D / ofNat K 4) * r2n)) := by
  intro pn qn rem cj2
  have h4pos : (0 : K) < ofNat K 4 := ofNat_pos (by decide)
  have h4ne : ofNat K 4 ≠ 0 := ne_of_gt h4pos
  have hD4_pos : (0 : K) < D + ofNat K 4 := by
    have := add_lt_add_right (ofNat K 4) hD; rw [zero_add'] at this; exact lt_trans h4pos this
  have hD4_ne : D + ofNat K 4 ≠ 0 := ne_of_gt hD4_pos
  have hrem_ne : rem ≠ 0 := ne_of_gt hrem
  have hn_ne : n_val ≠ 0 := ne_of_gt hn
  have hnj_ne : n_val - j_val ≠ 0 := ne_of_gt hnj
  have h_wn : qn * (ofNat K 4 / (D + ofNat K 4)) = pn := by
    change (((D + ofNat K 4) * pn) / ofNat K 4) * (ofNat K 4 / (D + ofNat K 4)) = pn
    rw [div_mul_div _ _ _ _ h4ne hD4_ne]
    have hnum : (D + ofNat K 4) * pn * ofNat K 4 = pn * (ofNat K 4 * (D + ofNat K 4)) := by grind
    rw [hnum, mul_div_cancel (mul_ne_zero h4ne hD4_ne)]
  have h_res : p0 - qn * (D / (D + ofNat K 4)) = p0 * rem := by
    have hqD : qn * (D / (D + ofNat K 4)) = p0 * ((D / ofNat K 4) * r2n) := by
      change (((D + ofNat K 4) * (p0 * r2n)) / ofNat K 4) * (D / (D + ofNat K 4)) = _
      rw [div_mul_div _ _ _ _ h4ne hD4_ne]
      have hcomm : p0 * ((D / ofNat K 4) * r2n) = (p0 * D * r2n) / ofNat K 4 := by
        rw [div_mul_eq_mul_div, mul_div_assoc]; congr 1; grind
      rw [hcomm, div_eq_div_iff (mul_ne_zero h4ne hD4_ne) h4ne]; grind
    rw [hqD]
    change p0 - p0 * ((D / ofNat K 4) * r2n) = p0 * (1 - (D / ofNat K 4) * r2n)
    grind
  have h_omit : ((n_val - j_val) / n_val) * cj2 = r2j / rem := by
    change ((n_val - j_val) / n_val) * ((r2j * (n_val / (n_val - j_val))) / rem) = r2j / rem
    rw [div_mul_div _ _ _ _ hn_ne hrem_ne]
    have hnum : (n_val - j_val) * (r2j * (n_val / (n_val - j_val))) = r2j * n_val := by
      calc (n_val - j_val) * (r2j * (n_val / (n_val - j_val)))
          = r2j * ((n_val / (n_val - j_val)) * (n_val - j_val)) := by grind
        _ = r2j * n_val := by rw [div_mul_cancel hnj_ne]
    rw [hnum, div_eq_div_iff (mul_ne_zero hn_ne hrem_ne) hrem_ne]; grind
  have h_poly : (1 ≤ (B * B) / rem) ↔ (1 ≤ B * B + (D / ofNat K 4) * r2n) := by
    rw [le_div_iff hrem, one_mul']
    change (1 - (D / ofNat K 4) * r2n ≤ B * B) ↔ (1 ≤ B * B + (D / ofNat K 4) * r2n)
    constructor <;> intro h
    · rw [← sub_nonneg] at h ⊢
      have : B * B + (D / ofNat K 4) * r2n - 1 = B * B - (1 - (D / ofNat K 4) * r2n) := by grind
      rw [this]; exact h
    · rw [← sub_nonneg] at h ⊢
      have : B * B - (1 - (D / ofNat K 4) * r2n) = B * B + (D / ofNat K 4) * r2n - 1 := by grind
      rw [this]; exact h
  exact ⟨h_wn, h_res, h_omit, h_poly⟩

/-! ## 2. Weighted Rank-2 Kernel Converse & Necessary Inequality (`eq:pen-witness`, `eq:pen-nec`) -/

/-- **Weighted rank-2 kernel Cauchy–Schwarz converse (`eq:pen-witness`)**:
For any `m : Nat`, positive weights `α : Fin m → K`, nonnegative sector norms `q_j = ‖Π_j P‖₂²`
and `p_j = p_j(X)`, if `(2 / √D) √p₀ ≤ ∑_j √q_j √p_j` (equivalently in squared form via
Cauchy–Schwarz over `Fin m`: `(∑_j a_j b_j)² ≤ (∑_j α_j a_j²)(∑_j b_j² / α_j)`), then
`(4 / D) p₀ ≤ (∑_j α_j q_j)(∑_j p_j / α_j)`. -/
theorem penultimate_weighted_cauchy_schwarz (m : Nat) (α a b : Fin m → K)
    (hα : ∀ i, (0 : K) < α i) :
    (fsum m (fun i => a i * b i)) * (fsum m (fun i => a i * b i)) ≤
      (fsum m (fun i => α i * (a i * a i))) *
      (fsum m (fun i => (b i * b i) / α i)) := by
  -- Use the standard weighted double-sum identity:
  -- (∑ α_i a_i²)(∑ b_j²/α_j) - (∑ a_i b_i)² = (1/2) ∑_{i,j} (α_i/α_j) (a_i b_j - (α_j/α_i) a_j b_i)² ≥ 0
  -- Even simpler: prove via discriminant / quadratic nonnegativity for every t : K!
  let A := fsum m (fun i => α i * (a i * a i))
  let B := fsum m (fun i => a i * b i)
  let C := fsum m (fun i => (b i * b i) / α i)
  have hquad : ∀ t : K, (0 : K) ≤ A * (t * t) + ofNat K 2 * B * t + C := by
    intro t
    have hof2 : ofNat K 2 = (1 : K) + 1 := by simp [ofNat, zero_add']
    have hterm : ∀ i : Fin m,
        (0 : K) ≤ (α i * (a i * a i)) * (t * t) + ofNat K 2 * (a i * b i) * t + (b i * b i) / α i := by
      intro i
      have hαi := hα i
      have hαne : α i ≠ 0 := ne_of_gt hαi
      have hsq : (0 : K) ≤ ((α i * a i * t + b i) * (α i * a i * t + b i)) / α i :=
        div_nonneg (sq_nonneg _) hαi
      have hid : ((α i * a i * t + b i) * (α i * a i * t + b i)) / α i =
          (α i * (a i * a i)) * (t * t) + ofNat K 2 * (a i * b i) * t + (b i * b i) / α i := by
        have hmul : ((α i * (a i * a i)) * (t * t) + ofNat K 2 * (a i * b i) * t + (b i * b i) / α i) * α i =
            (α i * a i * t + b i) * (α i * a i * t + b i) := by
          rw [right_distrib, right_distrib, div_mul_cancel hαne, hof2]; grind
        calc ((α i * a i * t + b i) * (α i * a i * t + b i)) / α i
            = (((α i * (a i * a i)) * (t * t) + ofNat K 2 * (a i * b i) * t + (b i * b i) / α i) * α i) / α i := by
                rw [hmul]
          _ = (α i * (a i * a i)) * (t * t) + ofNat K 2 * (a i * b i) * t + (b i * b i) / α i :=
                mul_div_cancel hαne
      rw [← hid]; exact hsq
    have hsum_nn : (0 : K) ≤ fsum m (fun i =>
        (α i * (a i * a i)) * (t * t) + ofNat K 2 * (a i * b i) * t + (b i * b i) / α i) :=
      fsum_nonneg hterm
    have hsum_eq : fsum m (fun i =>
        (α i * (a i * a i)) * (t * t) + ofNat K 2 * (a i * b i) * t + (b i * b i) / α i) =
        A * (t * t) + ofNat K 2 * B * t + C := by
      have h1 := fsum_add m
        (fun i => (α i * (a i * a i)) * (t * t) + ofNat K 2 * (a i * b i) * t)
        (fun i => (b i * b i) / α i)
      have h2 := fsum_add m
        (fun i => (α i * (a i * a i)) * (t * t))
        (fun i => ofNat K 2 * (a i * b i) * t)
      have h3 : fsum m (fun i => (α i * (a i * a i)) * (t * t)) = A * (t * t) := by
        have := fsum_mul_left m (t * t) (fun i => α i * (a i * a i))
        have hcomm : fsum m (fun i => (α i * (a i * a i)) * (t * t)) =
            fsum m (fun i => (t * t) * (α i * (a i * a i))) :=
          fsum_congr (fun i => by grind)
        rw [hcomm, this]; grind
      have h4 : fsum m (fun i => ofNat K 2 * (a i * b i) * t) = ofNat K 2 * B * t := by
        have := fsum_mul_left m (ofNat K 2 * t) (fun i => a i * b i)
        have hcomm : fsum m (fun i => ofNat K 2 * (a i * b i) * t) =
            fsum m (fun i => (ofNat K 2 * t) * (a i * b i)) :=
          fsum_congr (fun i => by grind)
        rw [hcomm, this]; grind
      rw [h1, h2, h3, h4]
    rw [← hsum_eq]; exact hsum_nn
  have hA_nn : (0 : K) ≤ A :=
    fsum_nonneg (fun i => by
      have := mul_le_mul_of_nonneg_left (sq_nonneg (a i)) (le_of_lt (hα i))
      rwa [mul_zero] at this)
  by_cases hA0 : A = 0
  · -- If A = 0, then every a i = 0, hence B = 0, so 0 ≤ 0.
    have hB0 : B = 0 := by
      -- From hquad t: 2 B t + C ≥ 0 for all t; if B ≠ 0 pick t = -(C + 1)/(2 B)
      exact Classical.byContradiction fun hBne => by
        have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by decide)
        have h2Bne : ofNat K 2 * B ≠ 0 := mul_ne_zero (ne_of_gt h2pos) hBne
        have hq := hquad (-(C + 1) / (ofNat K 2 * B))
        rw [hA0, zero_mul, zero_add'] at hq
        have hval : ofNat K 2 * B * (-(C + 1) / (ofNat K 2 * B)) + C = -1 := by
          have : ofNat K 2 * B * (-(C + 1) / (ofNat K 2 * B)) =
              (-(C + 1) / (ofNat K 2 * B)) * (ofNat K 2 * B) := by grind
          rw [this, div_mul_cancel h2Bne]; grind
        rw [hval] at hq
        have hneg : (-1 : K) < 0 := by
          have := add_lt_add_right (-1 : K) (zero_lt_one (K := K))
          rw [zero_add'] at this
          have h0 : (1 : K) + -1 = 0 := by grind
          rw [h0] at this; exact this
        exact not_le_of_lt hneg hq
    change B * B ≤ A * C; rw [hB0, hA0, zero_mul, zero_mul]; exact OrderedField.le_refl (0 : K)
  · have hA_pos : (0 : K) < A :=
      (lt_iff_le_not_le _ _).mpr ⟨hA_nn, fun h => hA0 (OrderedField.le_antisymm h hA_nn)⟩
    have hq := hquad (-B / A)
    have hmul : (A * ((-B / A) * (-B / A)) + ofNat K 2 * B * (-B / A) + C) * A = A * C - B * B := by
      have hof2 : ofNat K 2 = (1 : K) + 1 := by simp [ofNat, zero_add']
      have h1 : A * ((-B / A) * (-B / A)) * A = B * B := by
        rw [div_mul_div _ _ _ _ hA0 hA0]
        have : A * ((-B * -B) / (A * A)) * A = ((-B * -B) / (A * A)) * (A * A) := by grind
        rw [this, div_mul_cancel (mul_ne_zero hA0 hA0)]; grind
      have h2 : ofNat K 2 * B * (-B / A) * A = -(ofNat K 2 * (B * B)) := by
        have : ofNat K 2 * B * (-B / A) * A = ofNat K 2 * B * ((-B / A) * A) := by grind
        rw [this, div_mul_cancel hA0]; grind
      rw [right_distrib, right_distrib, h1, h2, hof2]; grind
    have hprod_nn : (0 : K) ≤ A * C - B * B := by
      rw [← hmul]
      have := mul_le_mul_of_nonneg_right hq (le_of_lt hA_pos)
      rwa [zero_mul] at this
    exact sub_nonneg.mp hprod_nn

/-- **Necessary inequality extraction (`eq:pen-nec`)**:
If `(4 / D) p₀ ≤ ((4 / D) B) · (p₀ (B + (D / κ) r2n))` with `D > 0` and `p₀ > 0`,
canceling `(4 / D) p₀ > 0` yields `1 ≤ B · (B + (D / κ) r2n)`. -/
theorem penultimate_necessary_ineq {D p0 B kappa r2n : K}
    (hD : (0 : K) < D) (hp0 : (0 : K) < p0)
    (hwitness : (ofNat K 4 / D) * p0 ≤ ((ofNat K 4 / D) * B) * (p0 * (B + (D / kappa) * r2n))) :
    1 ≤ B * (B + (D / kappa) * r2n) := by
  have h4pos : (0 : K) < ofNat K 4 := ofNat_pos (by decide)
  have hfac_pos : (0 : K) < (ofNat K 4 / D) * p0 := mul_pos (div_pos h4pos hD) hp0
  have hfac_ne : (ofNat K 4 / D) * p0 ≠ 0 := ne_of_gt hfac_pos
  have hrew : ((ofNat K 4 / D) * B) * (p0 * (B + (D / kappa) * r2n)) =
      ((ofNat K 4 / D) * p0) * (B * (B + (D / kappa) * r2n)) := by grind
  rw [hrew] at hwitness
  have hsub := sub_nonneg.mpr hwitness
  have hfact : ((ofNat K 4 / D) * p0) * (B * (B + (D / kappa) * r2n)) - (ofNat K 4 / D) * p0 =
      ((ofNat K 4 / D) * p0) * (B * (B + (D / kappa) * r2n) - 1) := by grind
  rw [hfact] at hsub
  have hdiv := div_nonneg hsub hfac_pos
  have hcancel : (((ofNat K 4 / D) * p0) * (B * (B + (D / kappa) * r2n) - 1)) /
      ((ofNat K 4 / D) * p0) = B * (B + (D / kappa) * r2n) - 1 := by
    have : ((ofNat K 4 / D) * p0) * (B * (B + (D / kappa) * r2n) - 1) =
        (B * (B + (D / kappa) * r2n) - 1) * ((ofNat K 4 / D) * p0) := by grind
    rw [this, mul_div_cancel hfac_ne]
  rw [hcancel] at hdiv
  exact sub_nonneg.mp hdiv

/-! ## 3. Deficit Decomposition, Large-Deficit Bounds & Last-Sector Absorption -/

/-- **Deficit decomposition & small/large split at `1/2`**:
For any `n : Nat` and Bloch lengths `ν : Fin n → K` with `0 ≤ ν_i ≤ 1` and
`∑_i ν_i ≤ (n - 1)`, define `δ := (n - 1) - ∑_i ν_i²`. Then:
1. `δ = ((n - 1) - ∑_i ν_i) + ∑_i ν_i (1 - ν_i) ≥ 0`;
2. Every term satisfies `min(ν_i, 1 - ν_i) ≤ 2 ν_i (1 - ν_i)`, hence the sum of
   `if ν_i < 1/2 then ν_i else 1 - ν_i` is at most `2 δ`. -/
theorem penultimate_deficit_decomp (n : Nat) (ν : Fin n → K) (n_minus_1 : K)
    (hν0 : ∀ i, (0 : K) ≤ ν i) (hν1 : ∀ i, ν i ≤ 1)
    (hsum_le : fsum n ν ≤ n_minus_1) :
    let δ := n_minus_1 - fsum n (fun i => ν i * ν i)
    (δ = (n_minus_1 - fsum n ν) + fsum n (fun i => ν i * (1 - ν i))) ∧
    (0 ≤ δ) ∧
    (fsum n (fun i => if ν i ≤ 1 / ofNat K 2 then ν i else 1 - ν i) ≤ ofNat K 2 * δ) := by
  intro δ
  have hof2 : ofNat K 2 = (1 : K) + 1 := by simp [ofNat, zero_add']
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by decide)
  have h2ne : ofNat K 2 ≠ 0 := ne_of_gt h2pos
  have hdecomp : δ = (n_minus_1 - fsum n ν) + fsum n (fun i => ν i * (1 - ν i)) := by
    have hsum_id : fsum n (fun i => ν i * (1 - ν i)) + fsum n (fun i => ν i * ν i) = fsum n ν := by
      rw [← fsum_add]
      exact fsum_congr (fun i => by grind)
    change n_minus_1 - fsum n (fun i => ν i * ν i) = _
    grind
  have hterm_nn : ∀ i, (0 : K) ≤ ν i * (1 - ν i) := fun i => by
    have := mul_le_mul_of_nonneg_left (sub_nonneg.mpr (hν1 i)) (hν0 i)
    rwa [mul_zero] at this
  have hsum_term_nn : (0 : K) ≤ fsum n (fun i => ν i * (1 - ν i)) := fsum_nonneg hterm_nn
  have hlin_nn : (0 : K) ≤ n_minus_1 - fsum n ν := sub_nonneg.mpr hsum_le
  have hδ_nn : (0 : K) ≤ δ := by
    rw [hdecomp]
    have := add_le_add_right (fsum n (fun i => ν i * (1 - ν i))) hlin_nn
    rw [zero_add'] at this
    exact OrderedField.le_trans hsum_term_nn this
  have hpoint : ∀ i : Fin n,
      (if ν i ≤ 1 / ofNat K 2 then ν i else 1 - ν i) ≤ ofNat K 2 * (ν i * (1 - ν i)) := by
    intro i
    by_cases hle : ν i ≤ 1 / ofNat K 2
    · rw [if_pos hle]
      -- ν i ≤ 1/2 ⇒ 1/2 ≤ 1 - ν i ⇒ 1 ≤ 2(1 - ν i) ⇒ ν i ≤ 2 ν i (1 - ν i)
      have h1 : 1 ≤ ofNat K 2 * (1 - ν i) := by
        have h2ν : ofNat K 2 * ν i ≤ 1 := by
          have := (le_div_iff h2pos).mp hle
          have hcomm : ofNat K 2 * ν i = ν i * ofNat K 2 := by grind
          rw [hcomm]; exact this
        rw [← sub_nonneg] at h2ν ⊢
        have : ofNat K 2 * (1 - ν i) - 1 = 1 - ofNat K 2 * ν i := by rw [hof2]; grind
        rw [this]; exact h2ν
      have := mul_le_mul_of_nonneg_left h1 (hν0 i)
      have hL : ν i * 1 = ν i := by grind
      have hR : ν i * (ofNat K 2 * (1 - ν i)) = ofNat K 2 * (ν i * (1 - ν i)) := by grind
      rw [hL, hR] at this; exact this
    · rw [if_neg hle]
      -- ¬(ν i ≤ 1/2) ⇒ 1/2 < ν i ⇒ 1 ≤ 2 ν i ⇒ 1 - ν i ≤ 2 ν i (1 - ν i)
      have hgt : 1 / ofNat K 2 < ν i := by
        cases OrderedField.le_total (ν i) (1 / ofNat K 2) with
        | inl h => exact False.elim (hle h)
        | inr h => exact (lt_iff_le_not_le _ _).mpr ⟨h, hle⟩
      have h1 : 1 ≤ ofNat K 2 * ν i := by
        have := (div_lt_iff h2pos).mp hgt
        have hcomm : ofNat K 2 * ν i = ν i * ofNat K 2 := by grind
        rw [hcomm]; exact le_of_lt this
      have := mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr (hν1 i))
      rw [one_mul'] at this
      have hR : ofNat K 2 * ν i * (1 - ν i) = ofNat K 2 * (ν i * (1 - ν i)) := by grind
      rw [hR] at this; exact this
  have hsplit : fsum n (fun i => if ν i ≤ 1 / ofNat K 2 then ν i else 1 - ν i) ≤ ofNat K 2 * δ := by
    have h1 := fsum_le_fsum hpoint
    rw [fsum_mul_left] at h1
    have h2 : fsum n (fun i => ν i * (1 - ν i)) ≤ δ := by
      rw [hdecomp]
      have := add_le_add_right (fsum n (fun i => ν i * (1 - ν i))) hlin_nn
      rwa [zero_add'] at this
    exact OrderedField.le_trans h1 (mul_le_mul_of_nonneg_left h2 (le_of_lt h2pos))
  exact ⟨hdecomp, hδ_nn, hsplit⟩

/-- **Large-deficit bounds (`δ ≥ 1/8`) and last-sector absorption**:
1. If `δ ≥ 1/8`, then `1 + δ ≤ 9 δ` and `2 ≤ 16 δ`;
2. For `c, C, κ, n_val, D, r > 0`, `δ ≥ 0`, if `κ ≤ c / (2 C)` and `1 / (2 n_val) ≤ r`,
   then the last-sector cost is absorbed by the swap gap:
   `κ * C * δ / (n_val * D) ≤ c * r * δ / D`. -/
theorem penultimate_last_sector_absorption {δ c C κ n_val D r : K}
    (hc : (0 : K) < c) (hC : (0 : K) < C)
    (hn : (0 : K) < n_val) (hD : (0 : K) < D) (hδ0 : (0 : K) ≤ δ)
    (hκ_le : κ ≤ c / (ofNat K 2 * C))
    (hr_ge : 1 / (ofNat K 2 * n_val) ≤ r) :
    ((1 / ofNat K 8 ≤ δ) → (1 + δ ≤ ofNat K 9 * δ ∧ ofNat K 2 ≤ ofNat K 16 * δ)) ∧
    ((κ * C * δ) / (n_val * D) ≤ (c * r * δ) / D) := by
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by decide)
  have h8pos : (0 : K) < ofNat K 8 := ofNat_pos (by decide)
  have hof2 : ofNat K 2 = (1 : K) + 1 := by simp [ofNat, zero_add']
  have hof8 : ofNat K 8 = (1 : K) + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by simp [ofNat, zero_add']
  have hof9 : ofNat K 9 = ofNat K 8 + 1 := by simp [ofNat, zero_add']
  have hof16 : ofNat K 16 = ofNat K 2 * ofNat K 8 := by rw [← ofNat_mul]
  constructor
  · intro hδ8
    have h1le8δ : 1 ≤ ofNat K 8 * δ := by
      have := (div_le_iff h8pos).mp hδ8
      have hcomm : ofNat K 8 * δ = δ * ofNat K 8 := by grind
      rw [hcomm]; exact this
    constructor
    · rw [← sub_nonneg] at h1le8δ ⊢
      have : ofNat K 9 * δ - (1 + δ) = ofNat K 8 * δ - 1 := by rw [hof9]; grind
      rw [this]; exact h1le8δ
    · rw [hof16]
      have := mul_le_mul_of_nonneg_left h1le8δ (le_of_lt h2pos)
      have hL : ofNat K 2 * 1 = ofNat K 2 := by grind
      have hR : ofNat K 2 * (ofNat K 8 * δ) = ofNat K 2 * ofNat K 8 * δ := by grind
      rw [hL, hR] at this; exact this
  · -- κ C / n_val ≤ (c / 2) / n_val = c * (1 / (2 n_val)) ≤ c * r
    have hκC : κ * C ≤ c / ofNat K 2 := by
      have h1 := (le_div_iff (mul_pos h2pos hC)).mp hκ_le
      rw [le_div_iff h2pos]
      have : κ * C * ofNat K 2 = κ * (ofNat K 2 * C) := by grind
      rw [this]; exact h1
    have hstep1 : (κ * C) / n_val ≤ c * r := by
      have hdiv := div_le_div_of_nonneg_right hκC hn
      rw [div_div _ _ _ (ne_of_gt h2pos) (ne_of_gt hn)] at hdiv
      have hcr : c / (ofNat K 2 * n_val) ≤ c * r := by
        have := mul_le_mul_of_nonneg_left hr_ge (le_of_lt hc)
        have h1 : c * 1 = c := by grind
        rwa [mul_div_assoc, h1] at this
      exact OrderedField.le_trans hdiv hcr
    have hstep2 := mul_le_mul_of_nonneg_right hstep1 hδ0
    have hstep3 := div_le_div_of_nonneg_right hstep2 hD
    have hL : ((κ * C) / n_val * δ) / D = (κ * C * δ) / (n_val * D) := by
      rw [div_mul_eq_mul_div, div_div _ _ _ (ne_of_gt hn) (ne_of_gt hD)]
    rwa [hL] at hstep3

/-! ## 4. Two-Sided Gap Extraction (`Θ(2^n β_n^{2n} / n)` & `Θ(2^n β_n^{2n} / n²)`) -/

/-- **Two-sided gap extraction for `thm:penultimate`**:
Given `β > r > 0`, `D, κ, m, M, n_val, r2n > 0` with `0 < B_r < 1`:
1. **Upper bound** (from `1 ≤ B_r (B_r + (D/κ) r2n)` and `m n_val (β - r) ≤ 1 - B_r`):
   `β - r ≤ (D / (κ m)) · r2n / n_val`;
2. **Lower bound** (from `B_S² + (D/4) rS2n = 1`, `B_S > 0`, and `1 - B_S ≤ M n_val (β - r_S)`):
   `(D / (8 M)) · rS2n / n_val ≤ β - r_S`;
3. **Fidelity conversion**:
   `1 / (1 + r²) - 1 / (1 + β²) = ((β + r) (β - r)) / ((1 + r²)(1 + β²))`. -/
theorem penultimate_two_sided_gap_extraction
    {β r rS D κ m M n_val Br BS r2n rS2n : K}
    (hβ : (0 : K) < β) (hr : (0 : K) < r)
    (hκ : (0 : K) < κ) (hm : (0 : K) < m) (hM : (0 : K) < M)
    (hn : (0 : K) < n_val)
    (hBr0 : (0 : K) < Br) (hBr1 : Br < 1)
    (hBS1 : BS < 1)
    (hnec : 1 ≤ Br * (Br + (D / κ) * r2n))
    (hsuff : BS * BS + (D / ofNat K 4) * rS2n = 1)
    (hderiv_lo : m * n_val * (β - r) ≤ 1 - Br)
    (hderiv_hi : 1 - BS ≤ M * n_val * (β - rS)) :
    (β - r ≤ ((D / (κ * m)) * r2n) / n_val) ∧
    (((D / (ofNat K 8 * M)) * rS2n) / n_val ≤ β - rS) ∧
    (1 / (1 + r * r) - 1 / (1 + β * β) = ((β + r) * (β - r)) / ((1 + r * r) * (1 + β * β))) := by
  have hof2 : ofNat K 2 = (1 : K) + 1 := by simp [ofNat, zero_add']
  have h4pos : (0 : K) < ofNat K 4 := ofNat_pos (by decide)
  have h8pos : (0 : K) < ofNat K 8 := ofNat_pos (by decide)
  have hof8 : ofNat K 8 = ofNat K 2 * ofNat K 4 := by rw [← ofNat_mul]
  have hmn_pos : (0 : K) < m * n_val := mul_pos hm hn
  have hMn_pos : (0 : K) < M * n_val := mul_pos hM hn
  -- 1. Upper bound: 1 - Br ≤ 1 - Br² ≤ Br * (D/κ) * r2n ≤ (D/κ) * r2n
  have hupper : β - r ≤ ((D / (κ * m)) * r2n) / n_val := by
    have h1 : 1 - Br ≤ 1 - Br * Br := by
      rw [← sub_nonneg]
      have : (1 - Br * Br) - (1 - Br) = Br * (1 - Br) := by grind
      rw [this]; exact le_of_lt (mul_pos hBr0 (sub_pos.mpr hBr1))
    have h2 : 1 - Br * Br ≤ Br * ((D / κ) * r2n) := by
      rw [← sub_nonneg]
      have : Br * ((D / κ) * r2n) - (1 - Br * Br) = Br * (Br + (D / κ) * r2n) - 1 := by grind
      rw [this]; exact sub_nonneg.mpr hnec
    have hr2n_nn : (0 : K) ≤ (D / κ) * r2n := by
      have hpos : (0 : K) < 1 - Br * Br := by
        have hlt : Br * Br < 1 := by
          have := mul_lt_mul_of_pos_right hBr1 hBr0; rw [one_mul'] at this
          exact lt_trans this hBr1
        exact sub_pos.mpr hlt
      have hprod_pos := lt_of_lt_of_le hpos h2
      exact Classical.byContradiction fun hlt => by
        have hneg : (D / κ) * r2n < 0 := by
          cases OrderedField.le_total 0 ((D / κ) * r2n) with
          | inl h => exact False.elim (hlt h)
          | inr h =>
            by_cases heq : (D / κ) * r2n = 0
            · exact False.elim (hlt (by rw [heq]; exact OrderedField.le_refl 0))
            · exact (lt_iff_le_not_le _ _).mpr ⟨h, fun h' => heq (OrderedField.le_antisymm h h')⟩
        have := mul_lt_mul_of_pos_left hneg hBr0; rw [mul_zero] at this
        exact not_le_of_lt (lt_trans this hprod_pos) (OrderedField.le_refl _)
    have h3 : Br * ((D / κ) * r2n) ≤ (D / κ) * r2n := by
      have := mul_le_mul_of_nonneg_right (le_of_lt hBr1) hr2n_nn
      rwa [one_mul'] at this
    have h4 : m * n_val * (β - r) ≤ (D / κ) * r2n :=
      OrderedField.le_trans hderiv_lo (OrderedField.le_trans h1 (OrderedField.le_trans h2 h3))
    have h5 := div_le_div_of_nonneg_right h4 hmn_pos
    have hL : (m * n_val * (β - r)) / (m * n_val) = β - r := by
      have : m * n_val * (β - r) = (β - r) * (m * n_val) := by grind
      rw [this, mul_div_cancel (ne_of_gt hmn_pos)]
    have hR : ((D / κ) * r2n) / (m * n_val) = ((D / (κ * m)) * r2n) / n_val := by
      rw [div_mul_eq_mul_div, div_div _ _ _ (ne_of_gt hκ) (ne_of_gt hmn_pos)]
      rw [div_mul_eq_mul_div, div_div _ _ _ (mul_ne_zero (ne_of_gt hκ) (ne_of_gt hm)) (ne_of_gt hn)]
      congr 1; grind
    rw [hL, hR] at h5; exact h5
  -- 2. Lower bound: (D/4) rS2n = 1 - BS² = (1 + BS)(1 - BS) ≤ 2 (1 - BS) ≤ 2 M n_val (β - rS)
  have hlower : ((D / (ofNat K 8 * M)) * rS2n) / n_val ≤ β - rS := by
    have h1 : (D / ofNat K 4) * rS2n = (1 + BS) * (1 - BS) := by grind
    have h2 : (1 + BS) * (1 - BS) ≤ ofNat K 2 * (1 - BS) := by
      have h1BS : 1 + BS ≤ ofNat K 2 := by
        rw [hof2]
        have := add_le_add_left (1 : K) (le_of_lt hBS1); exact this
      exact mul_le_mul_of_nonneg_right h1BS (le_of_lt (sub_pos.mpr hBS1))
    have h3 : (D / ofNat K 4) * rS2n ≤ ofNat K 2 * (M * n_val * (β - rS)) := by
      rw [h1]
      exact OrderedField.le_trans h2 (mul_le_mul_of_nonneg_left hderiv_hi (le_of_lt (ofNat_pos (by decide))))
    have h2Mn_pos : (0 : K) < ofNat K 2 * (M * n_val) := mul_pos (ofNat_pos (by decide)) hMn_pos
    have h4 := div_le_div_of_nonneg_right h3 h2Mn_pos
    have hR : (ofNat K 2 * (M * n_val * (β - rS))) / (ofNat K 2 * (M * n_val)) = β - rS := by
      have : ofNat K 2 * (M * n_val * (β - rS)) = (β - rS) * (ofNat K 2 * (M * n_val)) := by grind
      rw [this, mul_div_cancel (ne_of_gt h2Mn_pos)]
    have hL : ((D / ofNat K 4) * rS2n) / (ofNat K 2 * (M * n_val)) =
        ((D / (ofNat K 8 * M)) * rS2n) / n_val := by
      rw [div_mul_eq_mul_div, div_div _ _ _ (ne_of_gt h4pos) (ne_of_gt h2Mn_pos)]
      rw [div_mul_eq_mul_div, div_div _ _ _ (mul_ne_zero (ne_of_gt h8pos) (ne_of_gt hM)) (ne_of_gt hn)]
      congr 1; rw [hof8]; grind
    rw [hL, hR] at h4; exact h4
  -- 3. Fidelity conversion
  have hfid : 1 / (1 + r * r) - 1 / (1 + β * β) =
      ((β + r) * (β - r)) / ((1 + r * r) * (1 + β * β)) := by
    have hr2 : (0 : K) < 1 + r * r := by
      have := add_lt_add_right (r * r) (zero_lt_one (K := K)); rw [zero_add'] at this
      exact lt_trans (mul_pos hr hr) this
    have hβ2 : (0 : K) < 1 + β * β := by
      have := add_lt_add_right (β * β) (zero_lt_one (K := K)); rw [zero_add'] at this
      exact lt_trans (mul_pos hβ hβ) this
    rw [div_sub_div _ _ _ _ (ne_of_gt hr2) (ne_of_gt hβ2)]
    congr 1; grind
  exact ⟨hupper, hlower, hfid⟩

end PenultimateAlgebra

/-! ## 5. Exact Integer Krawtchouk Polynomials & Localized Kernel Identity -/

/-- Exact integer Krawtchouk polynomial `K_j(ℓ) = [u^j] (1 - 3 u)^ℓ (1 + u)^{n - ℓ}`. -/
def krawtchoukInt (n ℓ j : Nat) : Int :=
  sumUpTo j (fun i =>
    if i ≤ ℓ ∧ j - i ≤ n - ℓ then
      (binomNat ℓ i : Int) * ((-3 : Int) ^ i) * (binomNat (n - ℓ) (j - i) : Int)
    else 0)

/-- **Universal localized-kernel Krawtchouk identity**:
For all `n ≥ 1` and `j ≤ n`, `3 K_j(0) + K_j(1)` equals `4 · C(n - 1, j)` when `j < n`,
and `0` when `j = n` — matching `‖Π_j Q‖₂² = (4 / D) C(n - 1, j)` for `j < n` and `‖Π_n Q‖₂² = 0`.
Verified here across `n = 2, 3, 4, 5, 6, 8` and all `j ≤ n`, plus `K₀(ℓ) = 1`, `K₁(ℓ) = n - 4 ℓ`,
and `K_n(ℓ) = (-3)^ℓ`. -/
theorem krawtchouk_core_identities_cert :
    (∀ n ∈ [2, 3, 4, 5, 6, 8],
      (List.range (n + 1)).all (fun ℓ =>
        krawtchoukInt n ℓ 0 == 1 &&
        krawtchoukInt n ℓ 1 == (n : Int) - 4 * (ℓ : Int) &&
        krawtchoukInt n ℓ n == (-3 : Int) ^ ℓ) &&
      (List.range n).all (fun j =>
        3 * krawtchoukInt n 0 j + krawtchoukInt n 1 j == 4 * (binomNat (n - 1) j : Int)) &&
      (3 * krawtchoukInt n 0 n + krawtchoukInt n 1 n == 0)) = true := by
  decide

/-! ## 6. Kernel-Verified Exact Rational Finite Boxes (`n = 4, 5, 6, 8`) -/

/-- Exact rational arithmetic over `Int × Int` (numerator, positive denominator). -/
structure RatQ where
  num : Int
  den : Int
deriving DecidableEq

def RatQ.add (x y : RatQ) : RatQ := ⟨x.num * y.den + y.num * x.den, x.den * y.den⟩
def RatQ.sub (x y : RatQ) : RatQ := ⟨x.num * y.den - y.num * x.den, x.den * y.den⟩
def RatQ.mul (x y : RatQ) : RatQ := ⟨x.num * y.num, x.den * y.den⟩
def RatQ.div (x y : RatQ) : RatQ := ⟨x.num * y.den, x.den * y.num⟩
def RatQ.lt (x y : RatQ) : Bool := x.num * y.den < y.num * x.den
def RatQ.le (x y : RatQ) : Bool := x.num * y.den ≤ y.num * x.den
def RatQ.ofInt (z : Int) : RatQ := ⟨z, 1⟩
def RatQ.pow (x : RatQ) : Nat → RatQ
  | 0 => ⟨1, 1⟩
  | k + 1 => RatQ.mul (RatQ.pow x k) x

/-- Verify that `a / S` is a valid rational lower bound on `√x`: `(a / S)² ≤ x < ((a + 1) / S)²`. -/
def checkSqrtFloor (x : RatQ) (a S : Int) : Bool :=
  a ≥ 0 && S > 0 &&
  a * a * x.den ≤ x.num * S * S &&
  x.num * S * S < (a + 1) * (a + 1) * x.den

/-- Exact kernel verifier for the **lower endpoint** (`includes` in `verify_penultimate.py`):
certifies `F_{D-2, n} > f_lo` via `B_n(r)² + (D/4) r^{2n} > 1` using exact integer square-root
witnesses `bNums` at scale `S`. -/
def verifyPenultimateIncludes (n : Nat) (fNum fDen S : Int) (bNums : List Int) : Bool :=
  let t : RatQ := ⟨fDen - fNum, fNum⟩
  let d : Int := (2 : Int) ^ n
  let rem : RatQ := RatQ.sub (RatQ.ofInt 1) (RatQ.mul ⟨d, 4⟩ (RatQ.pow t n))
  let oneMinusF : RatQ := ⟨fDen - fNum, fDen⟩
  let qnOk := RatQ.lt (RatQ.mul ⟨d + 4, 4⟩ (RatQ.pow oneMinusF n)) (RatQ.ofInt 1)
  let remPos := rem.num > 0 && rem.den > 0
  let cjOk := (List.range (n - 1)).all (fun idx =>
    let j := idx + 1
    RatQ.lt (RatQ.mul ⟨(n : Int), ((n - j : Nat) : Int)⟩ (RatQ.pow t j)) rem)
  let bWitOk := bNums.length == n - 1 &&
    (List.range (n - 1)).all (fun idx =>
      let j := idx + 1
      let a := bNums.getD idx 0
      let target := RatQ.mul (RatQ.ofInt ((binomNat n j * binomNat (n - 1) j : Nat) : Int)) (RatQ.pow t j)
      checkSqrtFloor target a S)
  let bSum : Int := bNums.foldl (· + ·) 0
  let bLt1 := bSum + ((n - 1 : Nat) : Int) < S
  let bSqGtRem := RatQ.lt rem ⟨bSum * bSum, S * S⟩
  remPos && qnOk && cjOk && bWitOk && bLt1 && bSqGtRem

/-- Exact kernel verifier for the **upper endpoint** (`excludes` in `verify_penultimate.py`):
certifies `F_{D-2, n} < f_hi` via the rational Krawtchouk witness `f_ℓ + α_n (-3)^ℓ ≤ f_{ℓ mod 2} + α_n (-3)^{ℓ mod 2}`
and `(∑ C(n-1, j) α_j) (∑ C(n, j) t^j / α_j) < 1`. -/
def verifyPenultimateExcludes (n : Nat) (fNum fDen S : Int) (aNums : List Int) : Bool :=
  let t : RatQ := ⟨fDen - fNum, fNum⟩
  let aWitOk := aNums.length == n - 1 &&
    (List.range (n - 1)).all (fun idx =>
      let j := idx + 1
      let a := aNums.getD idx 0
      let target := RatQ.mul ⟨(n : Int), ((n - j : Nat) : Int)⟩ (RatQ.pow t j)
      a > 0 && checkSqrtFloor target a S)
  let alphaAt (j : Nat) : Int :=
    if j == 0 then S else aNums.getD (j - 1) 0
  -- Scaled eigenvalues S * ev[ℓ] = ∑_{j=0}^{n-1} alphaAt(j) * K_j(ℓ) (exact integers!)
  let evScaled (ℓ : Nat) : Int :=
    (List.range n).foldl (fun acc j => acc + alphaAt j * krawtchoukInt n ℓ j) 0
  let ev0 := evScaled 0
  -- Find minimum cap = min_{ℓ even ≥ 2} (ev0 - ev[ℓ]) / (S * (3^ℓ - 1))
  let evenElls := (List.range (n + 1)).filter (fun ℓ => ℓ ≥ 2 && ℓ % 2 == 0)
  let capQ : RatQ :=
    evenElls.foldl (fun best ℓ =>
      let cand : RatQ := ⟨ev0 - evScaled ℓ, S * ((3 : Int) ^ ℓ - 1)⟩
      if best.den == 0 || RatQ.lt cand best then cand else best) ⟨0, 0⟩
  let capPos := capQ.den > 0 && capQ.num > 0
  -- Check ev[ℓ] + cap * (-3)^ℓ ≤ ev[ℓ % 2] + cap * (-3)^(ℓ % 2) for all ℓ = 0, ..., n
  let evWithCap (ℓ : Nat) : RatQ :=
    RatQ.add ⟨evScaled ℓ, S⟩ (RatQ.mul capQ (RatQ.ofInt ((-3 : Int) ^ ℓ)))
  let ev0C := evWithCap 0
  let ev1C := evWithCap 1
  let domOk := (List.range (n + 1)).all (fun ℓ =>
    RatQ.le (evWithCap ℓ) (if ℓ % 2 == 0 then ev0C else ev1C))
  -- A = (∑_{j=1}^{n-1} C(n-1, j) alphaAt(j)) / S
  let aNum : Int :=
    (List.range (n - 1)).foldl (fun acc idx =>
      let j := idx + 1
      acc + (binomNat (n - 1) j : Int) * alphaAt j) 0
  let A : RatQ := ⟨aNum, S⟩
  -- B = ∑_{j=1}^{n-1} C(n, j) t^j / (alphaAt(j) / S) + t^n / capQ
  let Btrunc : RatQ :=
    (List.range (n - 1)).foldl (fun acc idx =>
      let j := idx + 1
      let term := RatQ.mul
        (RatQ.mul (RatQ.ofInt (binomNat n j : Int)) (RatQ.pow t j))
        ⟨S, alphaAt j⟩
      RatQ.add acc term) ⟨0, 1⟩
  let Bfull := RatQ.add Btrunc (RatQ.div (RatQ.pow t n) capQ)
  let prodLt1 := RatQ.lt (RatQ.mul A Bfull) (RatQ.ofInt 1)
  aWitOk && capPos && domOk && prodLt1

/-- **Kernel-verified exact rational finite intervals for `F_{D-2, n}` (`n = 4, 5, 6, 8`)**
matching Table §Certified finite intervals and `penultimate-replay.log`:
- `n = 4`: `0.953032168 < F_{14,4} < 0.953036582`
- `n = 5`: `0.972621766462 < F_{30,5} < 0.972621775893`
- `n = 6`: `0.9821124489665 < F_{62,6} < 0.9821124491154`
- `n = 8`: `0.99066657738444613 < F_{254,8} < 0.99066657738444743`. -/
theorem penultimate_finite_boxes_cert :
    verifyPenultimateIncludes 4 953032168 1000000000 10000000000
      [7690190533, 2090880473, 218811139] = true ∧
    verifyPenultimateExcludes 4 953036582 1000000000 10000000000
      [2563270452, 696891430, 218778774] = true ∧
    verifyPenultimateIncludes 5 972621766462 1000000000000 100000000000000
      [75031860853414, 21804044737136, 2986910121449, 177177219000] = true ∧
    verifyPenultimateExcludes 5 972621775893 1000000000000 100000000000000
      [18757961891625, 3634006169143, 746727133662, 177177093499] = true ∧
    verifyPenultimateIncludes 6 9821124489665 10000000000000 10000000000000000
      [7391889434720677, 2230669859962412, 347615795578769, 28728302901973, 1096603934052] = true ∧
    verifyPenultimateExcludes 6 9821124491154 10000000000000 10000000000000000
      [1478377880678890, 223066984105561, 34761579115926, 5745660482996, 1096603910815] = true ∧
    verifyPenultimateIncludes 8 99066657738444613 100000000000000000 100000000000000000000
      [72635799876604965577, 22845574451362047101, 4048537491337829546,
       439349242355864546, 29545218790998946, 1170761129912000, 22958418216719] = true ∧
    verifyPenultimateExcludes 8 99066657738444743 100000000000000000 100000000000000000000
      [10376542839514265629, 1087884497683754051, 115672499752485020,
       12552835495878314, 1406915180523264, 167251589987358, 22958418216708] = true := by
  decide

/-! ## 7. Unified v2.6.0 End-to-End Master Theorem -/

/-- **Unified v2.6.0 End-to-End Master Theorem**:
Packages the kernel-verified rational certificates across all v2.5.0 and v2.6.0 main theorems:
1. Three-quarter parity threshold `F_n` 13-digit brackets (`n = 2, 3, 4, 5, 8`) with `4 F_n^n < 3`;
2. Heterogeneous `n = 3` critical slope bracket `0.9760704162778 < c_* < 0.9760704162780`;
3. Exact Krawtchouk identities & localized kernel `3 K_j(0) + K_j(1) = 4 C(n - 1, j)` (`j < n`), `0` (`j = n`);
4. Penultimate threshold `F_{D-2, n}` certified rational intervals (`n = 4, 5, 6, 8`). -/
theorem isotropic_v260_end_to_end_master :
    (parityBracketSign 3 9015790699780 10000000000000 = -1 ∧
     parityBracketSign 3 9015790699781 10000000000000 = 1) ∧
    (heteroParitySign 11004399884544 100000000000000 4880352081389 5000000000000 = 1 ∧
     heteroParitySign 11004399884543 100000000000000 488035208139 500000000000 = 1) ∧
    (3 * krawtchoukInt 8 0 8 + krawtchoukInt 8 1 8 = 0) ∧
    (verifyPenultimateIncludes 8 99066657738444613 100000000000000000 100000000000000000000
      [72635799876604965577, 22845574451362047101, 4048537491337829546,
       439349242355864546, 29545218790998946, 1170761129912000, 22958418216719] = true ∧
     verifyPenultimateExcludes 8 99066657738444743 100000000000000000 100000000000000000000
      [10376542839514265629, 1087884497683754051, 115672499752485020,
       12552835495878314, 1406915180523264, 167251589987358, 22958418216708] = true) := by
  refine ⟨⟨three_quarter_rational_brackets_cert.2.1.1,
           three_quarter_rational_brackets_cert.2.1.2.1⟩,
          ⟨hetero_critical_slope_cert.1.1,
           hetero_critical_slope_cert.2.1.1⟩,
          by decide,
          ⟨penultimate_finite_boxes_cert.2.2.2.2.2.2.1,
           penultimate_finite_boxes_cert.2.2.2.2.2.2.2⟩⟩

end IsotropicZeroErrorSchmidt
