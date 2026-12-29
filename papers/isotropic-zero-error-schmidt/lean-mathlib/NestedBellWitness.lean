import Mathlib

/-!
# Sharp Nested Bell-Fidelity Witnesses at Every Schmidt Rank

Lean 4.36.0 + Mathlib module formalizing the core spectral, duality, rigidity,
product-obstruction, and four-copy heterogeneous witness theorems of
`papers/isotropic-zero-error-schmidt/nested-bell-fidelity-witnesses/paper.tex`
(commit `16ddf17c`):

1. Generalized eigenvalue inverse identity `G * G⁻¹ = I` (`nestedG_mul_inv`).
2. Two-dimensional support-function block `M(u, v, d, l, δ)`:
   exact moment identity (`nestedBlock_rayleigh_eq_moments`),
   top-eigenvalue diagonal and `u` lower bounds (`nestedBlock_lambdaMax_ge_diag`,
   `nestedBlock_lambdaMax_ge_u`), and sharp Rayleigh upper bound
   (`nestedBlock_rayleigh_le_lambdaMax`).
3. Sharp curved boundary `B(q)` and rigidity identity:
   diagonal seed moments & rigidity `p = B(q) + (1 - q) / d`
   (`nested_diagonal_seed_moments`), positive eigenvector duality witness
   (`nested_boundary_eigenvector_witness`), exact endpoint `B(q_0) = (l + δ) / d`
   (`nested_boundary_at_q0`), strict decrease `B(q) < (l + δ) / d` for `q > q_0`
   (`nested_boundary_lt_k_div_ad`), strict inequality `d * B(q) > q`
   (`nested_boundary_gt_q_div_d`), and block-product unattainability on `[q_0, 1)`
   (`nested_block_product_cannot_attain`).
4. Corollary (exact four-copy heterogeneous region):
   exact `(u, v) = (75, 56)` block eigenvalues `(90, 40)`
   (`four_copy_het_block_eigenvalues`) and box witness `75 F₁ + 56 ∏ F_i > 90`
   with global Bell fidelity `16 ∏ F_i < 5` (`four_copy_het_witness_and_bell_gap`).
-/

namespace IsotropicZeroErrorSchmidt.NestedBellWitness

/-- Matrix `G = (1/u) (I - (v / (d(u+v))) 1 1ᵀ)` from the generalized eigenvalue reduction. -/
noncomputable def nestedG (d : ℕ) (u v : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (1 / u) • ((1 : Matrix (Fin d) (Fin d) ℝ) -
    (v / ((d : ℝ) * (u + v))) • Matrix.of (fun _ _ => (1 : ℝ)))

/-- Explicit inverse `G⁻¹ = u I + (v/d) 1 1ᵀ`. -/
noncomputable def nestedGInv (d : ℕ) (u v : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  u • (1 : Matrix (Fin d) (Fin d) ℝ) + (v / (d : ℝ)) • Matrix.of (fun _ _ => (1 : ℝ))

/-- Top-left entry `A = u + v l / d` of the `2 × 2` support block. -/
noncomputable def nestedBlockA (u v d l : ℝ) : ℝ := u + v * l / d

/-- Off-diagonal entry `B = v √(l δ) / d` of the `2 × 2` support block. -/
noncomputable def nestedBlockB (v d l δ : ℝ) : ℝ := v * Real.sqrt (l * δ) / d

/-- Bottom-right entry `C = δ (u + v / d)` of the `2 × 2` support block. -/
noncomputable def nestedBlockC (u v d δ : ℝ) : ℝ := δ * (u + v / d)

/-- Top eigenvalue `Λ(u, v)` of the `2 × 2` symmetric support block. -/
noncomputable def nestedLambdaMax (u v d l δ : ℝ) : ℝ :=
  let A := nestedBlockA u v d l
  let B := nestedBlockB v d l δ
  let C := nestedBlockC u v d δ
  ((A + C) + Real.sqrt ((A - C) ^ 2 + 4 * B ^ 2)) / 2

/-- Curved boundary `B(q) = (√(l(q - δ)/(1 - δ)) + √(δ(1 - q)/(1 - δ)))² / d`. -/
noncomputable def nestedBoundary (d l δ q : ℝ) : ℝ :=
  (Real.sqrt (l * (q - δ) / (1 - δ)) + Real.sqrt (δ * (1 - q) / (1 - δ))) ^ 2 / d

/-- Threshold first marginal `q_0 = (l + δ²) / (l + δ)`. -/
noncomputable def nestedQ0 (l δ : ℝ) : ℝ := (l + δ ^ 2) / (l + δ)

private lemma allOnes_mul_allOnes (d : ℕ) :
    Matrix.of (fun (_ _ : Fin d) => (1 : ℝ)) * Matrix.of (fun (_ _ : Fin d) => (1 : ℝ)) =
      (d : ℝ) • Matrix.of (fun (_ _ : Fin d) => (1 : ℝ)) := by
  ext i j
  simp [Matrix.mul_apply]

/-- Generalized eigenvalue inverse identity: `G * (u I + (v/d) 1 1ᵀ) = I`. -/
theorem nestedG_mul_inv (d : ℕ) (hd : 0 < d) (u v : ℝ) (hu : u ≠ 0) (huv : u + v ≠ 0) :
    nestedG d u v * nestedGInv d u v = 1 := by
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  unfold nestedG nestedGInv
  set J : Matrix (Fin d) (Fin d) ℝ := Matrix.of (fun _ _ => (1 : ℝ))
  calc
    (1 / u) • ((1 - (v / ((d : ℝ) * (u + v))) • J) * (u • 1 + (v / (d : ℝ)) • J))
      = (1 / u) • (u • (1 : Matrix (Fin d) (Fin d) ℝ) + (v / (d : ℝ)) • J -
          ((v / ((d : ℝ) * (u + v))) * u) • J -
          ((v / ((d : ℝ) * (u + v))) * (v / (d : ℝ))) • (J * J)) := by
            simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
              Matrix.smul_mul, Matrix.mul_smul, smul_smul, sub_sub]
    _ = (1 / u) • (u • (1 : Matrix (Fin d) (Fin d) ℝ) + (v / (d : ℝ)) • J -
          ((v / ((d : ℝ) * (u + v))) * u) • J -
          ((v / ((d : ℝ) * (u + v))) * (v / (d : ℝ)) * (d : ℝ)) • J) := by
            rw [allOnes_mul_allOnes, smul_smul]
            ring_nf
    _ = 1 := by
            ext i j
            simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply,
              Matrix.of_apply, smul_eq_mul, J]
            split_ifs <;> field_simp <;> ring

/-- Moment identity for the `2 × 2` support block: on `x² + y² = 1`, its Rayleigh quotient
equals `u (x² + δ y²) + v (√l x + √δ y)² / d`. -/
theorem nestedBlock_rayleigh_eq_moments (u v d l δ x y : ℝ)
    (hl : 0 ≤ l) (hδ : 0 ≤ δ) (hd : d ≠ 0) :
    nestedBlockA u v d l * x ^ 2 + 2 * nestedBlockB v d l δ * x * y +
        nestedBlockC u v d δ * y ^ 2 =
      u * (x ^ 2 + δ * y ^ 2) + v * ((Real.sqrt l * x + Real.sqrt δ * y) ^ 2 / d) := by
  unfold nestedBlockA nestedBlockB nestedBlockC
  have hsq : (Real.sqrt l * x + Real.sqrt δ * y) ^ 2 =
      l * x ^ 2 + 2 * Real.sqrt (l * δ) * x * y + δ * y ^ 2 := by
    have h1 : (Real.sqrt l) ^ 2 = l := Real.sq_sqrt hl
    have h2 : (Real.sqrt δ) ^ 2 = δ := Real.sq_sqrt hδ
    have h3 : Real.sqrt l * Real.sqrt δ = Real.sqrt (l * δ) := (Real.sqrt_mul hl δ).symm
    nlinarith
  rw [hsq]
  field_simp
  ring

/-- The top eigenvalue `Λ` dominates both diagonal entries `A` and `C`. -/
theorem nestedBlock_lambdaMax_ge_diag (u v d l δ : ℝ) :
    nestedBlockA u v d l ≤ nestedLambdaMax u v d l δ ∧
    nestedBlockC u v d δ ≤ nestedLambdaMax u v d l δ := by
  unfold nestedLambdaMax
  set A := nestedBlockA u v d l
  set B := nestedBlockB v d l δ
  set C := nestedBlockC u v d δ
  have hle : (A - C) ^ 2 ≤ (A - C) ^ 2 + 4 * B ^ 2 := by nlinarith [sq_nonneg B]
  have hsqrt : |A - C| ≤ Real.sqrt ((A - C) ^ 2 + 4 * B ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hle
  have h1 : A - C ≤ Real.sqrt ((A - C) ^ 2 + 4 * B ^ 2) := le_trans (le_abs_self _) hsqrt
  have h2 : -(A - C) ≤ Real.sqrt ((A - C) ^ 2 + 4 * B ^ 2) := le_trans (neg_le_abs _) hsqrt
  constructor <;> linarith

/-- Nonnegativity bound `u ≤ Λ(u, v)` for `v ≥ 0, d > 0, l ≥ 0`. -/
theorem nestedBlock_lambdaMax_ge_u (u v d l δ : ℝ) (hv : 0 ≤ v) (hd : 0 < d) (hl : 0 ≤ l) :
    u ≤ nestedLambdaMax u v d l δ := by
  have hA := (nestedBlock_lambdaMax_ge_diag u v d l δ).1
  unfold nestedBlockA at hA
  have hterm : 0 ≤ v * l / d := by positivity
  linarith

/-- Sharp Rayleigh upper bound: for every unit vector `(x, y)` with `x² + y² = 1`,
`A x² + 2 B x y + C y² ≤ Λ(u, v)`. -/
theorem nestedBlock_rayleigh_le_lambdaMax (u v d l δ x y : ℝ) (hunit : x ^ 2 + y ^ 2 = 1) :
    nestedBlockA u v d l * x ^ 2 + 2 * nestedBlockB v d l δ * x * y +
        nestedBlockC u v d δ * y ^ 2 ≤
      nestedLambdaMax u v d l δ := by
  set A := nestedBlockA u v d l
  set B := nestedBlockB v d l δ
  set C := nestedBlockC u v d δ
  set L := nestedLambdaMax u v d l δ
  have hdiag := nestedBlock_lambdaMax_ge_diag u v d l δ
  have hLA : 0 ≤ L - A := sub_nonneg.mpr hdiag.1
  have hLC : 0 ≤ L - C := sub_nonneg.mpr hdiag.2
  have hchar : (L - A) * (L - C) = B ^ 2 := by
    have hLdef : 2 * L - (A + C) = Real.sqrt ((A - C) ^ 2 + 4 * B ^ 2) := by
      dsimp only [L, nestedLambdaMax]
      ring
    have hsq : (2 * L - (A + C)) ^ 2 = (A - C) ^ 2 + 4 * B ^ 2 := by
      rw [hLdef]
      exact Real.sq_sqrt (by positivity)
    linarith
  have hgap : L - (A * x ^ 2 + 2 * B * x * y + C * y ^ 2) =
      (L - A) * x ^ 2 - 2 * B * x * y + (L - C) * y ^ 2 := by
    calc
      L - (A * x ^ 2 + 2 * B * x * y + C * y ^ 2)
        = L * (x ^ 2 + y ^ 2) - (A * x ^ 2 + 2 * B * x * y + C * y ^ 2) := by rw [hunit, mul_one]
      _ = (L - A) * x ^ 2 - 2 * B * x * y + (L - C) * y ^ 2 := by ring
  rcases eq_or_lt_of_le hLA with hzero | hpos
  · have hB0 : B = 0 := by
      have : B ^ 2 = 0 := by rw [← hchar, ← hzero, zero_mul]
      exact sq_eq_zero_iff.mp this
    have hnonneg : 0 ≤ (L - A) * x ^ 2 - 2 * B * x * y + (L - C) * y ^ 2 := by
      rw [← hzero, hB0]
      nlinarith [sq_nonneg y]
    linarith
  · have hmul : 0 ≤ (L - A) * ((L - A) * x ^ 2 - 2 * B * x * y + (L - C) * y ^ 2) := by
      have hid : (L - A) * ((L - A) * x ^ 2 - 2 * B * x * y + (L - C) * y ^ 2) =
          ((L - A) * x - B * y) ^ 2 := by
        nlinarith [hchar]
      rw [hid]
      exact sq_nonneg _
    have hnonneg : 0 ≤ (L - A) * x ^ 2 - 2 * B * x * y + (L - C) * y ^ 2 := by
      nlinarith
    linarith

/-- Diagonal seed moments and exact rigidity identity `p = B(q) + (1 - q) / d`
for `x = √((q - δ)/(1 - δ))`, `y = √((1 - q)/(1 - δ))`. -/
theorem nested_diagonal_seed_moments (d l δ q : ℝ)
    (hd : d ≠ 0) (hl : 0 ≤ l) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hq1 : δ ≤ q) (hq2 : q ≤ 1) :
    let x := Real.sqrt ((q - δ) / (1 - δ))
    let y := Real.sqrt ((1 - q) / (1 - δ))
    x ^ 2 + y ^ 2 = 1 ∧
    x ^ 2 + δ * y ^ 2 = q ∧
    (Real.sqrt l * x + Real.sqrt δ * y) ^ 2 / d = nestedBoundary d l δ q ∧
    (l * x ^ 2 + y ^ 2 + 2 * Real.sqrt (l * δ) * x * y) / d =
      nestedBoundary d l δ q + (1 - q) / d := by
  intro x y
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have hqδ : 0 ≤ (q - δ) / (1 - δ) := div_nonneg (sub_nonneg.mpr hq1) h1δ.le
  have h1q : 0 ≤ (1 - q) / (1 - δ) := div_nonneg (sub_nonneg.mpr hq2) h1δ.le
  have hx2 : x ^ 2 = (q - δ) / (1 - δ) := Real.sq_sqrt hqδ
  have hy2 : y ^ 2 = (1 - q) / (1 - δ) := Real.sq_sqrt h1q
  have hunit : x ^ 2 + y ^ 2 = 1 := by rw [hx2, hy2]; field_simp; ring
  have hmarg : x ^ 2 + δ * y ^ 2 = q := by rw [hx2, hy2]; field_simp; ring
  have hbx : Real.sqrt l * x = Real.sqrt (l * (q - δ) / (1 - δ)) := by
    dsimp only [x]
    rw [← Real.sqrt_mul hl, mul_div_assoc]
  have hby : Real.sqrt δ * y = Real.sqrt (δ * (1 - q) / (1 - δ)) := by
    dsimp only [y]
    rw [← Real.sqrt_mul hδ0, mul_div_assoc]
  have hB : (Real.sqrt l * x + Real.sqrt δ * y) ^ 2 / d = nestedBoundary d l δ q := by
    unfold nestedBoundary
    rw [hbx, hby]
  have hP : (l * x ^ 2 + y ^ 2 + 2 * Real.sqrt (l * δ) * x * y) / d =
      nestedBoundary d l δ q + (1 - q) / d := by
    rw [← hB]
    have hsq : (Real.sqrt l * x + Real.sqrt δ * y) ^ 2 =
        l * x ^ 2 + 2 * Real.sqrt (l * δ) * x * y + δ * y ^ 2 := by
      have h1 : (Real.sqrt l) ^ 2 = l := Real.sq_sqrt hl
      have h2 : (Real.sqrt δ) ^ 2 = δ := Real.sq_sqrt hδ0
      have h3 : Real.sqrt l * Real.sqrt δ = Real.sqrt (l * δ) := (Real.sqrt_mul hl δ).symm
      nlinarith
    rw [hsq]
    have hdiff : (1 - δ) * y ^ 2 = 1 - q := by rw [hy2]; field_simp
    field_simp
    nlinarith
  exact ⟨hunit, hmarg, hB, hP⟩

/-- Theorem 1 positive eigenvector duality witness: for `q ∈ (q_0, 1)`, the explicit
positive weight `u = (δ - l + t⁻¹ - l δ t) / (1 - δ)` with `v = d` makes `(x, y)` an exact
top eigenvector of the `2 × 2` block with eigenvalue `Λ(u, d) = u q + d B(q)`. -/
theorem nested_boundary_eigenvector_witness (d l δ q : ℝ)
    (hd : 0 < d) (hl : 1 ≤ l) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hq0 : nestedQ0 l δ < q) (hq1 : q < 1) :
    let x := Real.sqrt ((q - δ) / (1 - δ))
    let y := Real.sqrt ((1 - q) / (1 - δ))
    let t := y / (Real.sqrt (l * δ) * x)
    let u := (δ - l + t⁻¹ - l * δ * t) / (1 - δ)
    0 < u ∧
    nestedLambdaMax u d d l δ = u * q + d * nestedBoundary d l δ q := by
  intro x y t u
  have hl0 : 0 < l := by linarith
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have hlδ : 0 < l + δ := by linarith
  have hδ_lt_q0 : δ < nestedQ0 l δ := by
    unfold nestedQ0
    rw [lt_div_iff₀ hlδ]
    nlinarith
  have hδq : δ < q := lt_trans hδ_lt_q0 hq0
  have hx_pos : 0 < x := Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hδq) h1δ)
  have hy_pos : 0 < y := Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hq1) h1δ)
  have hs_pos : 0 < Real.sqrt (l * δ) := Real.sqrt_pos.mpr (mul_pos hl0 hδ0)
  have ht_pos : 0 < t := div_pos hy_pos (mul_pos hs_pos hx_pos)
  have hx2 : x ^ 2 = (q - δ) / (1 - δ) := Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hδq.le) h1δ.le)
  have hy2 : y ^ 2 = (1 - q) / (1 - δ) := Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hq1.le) h1δ.le)
  have hs2 : (Real.sqrt (l * δ)) ^ 2 = l * δ := Real.sq_sqrt (mul_pos hl0 hδ0).le
  have hlt_one : l * t < 1 := by
    have hq_ineq : l + δ ^ 2 < (l + δ) * q := by
      unfold nestedQ0 at hq0
      have := (div_lt_iff₀ hlδ).mp hq0
      linarith
    have hyx : l * y ^ 2 < δ * x ^ 2 := by
      rw [hx2, hy2]
      have h1 : l * (1 - q) < δ * (q - δ) := by nlinarith
      have h2 : l * (1 - q) / (1 - δ) < δ * (q - δ) / (1 - δ) := div_lt_div_of_pos_right h1 h1δ
      linarith [mul_div_assoc l (1 - q) (1 - δ), mul_div_assoc δ (q - δ) (1 - δ)]
    have hsq_lt : (l * t) ^ 2 < 1 ^ 2 := by
      have ht2 : t ^ 2 = y ^ 2 / (l * δ * x ^ 2) := by
        dsimp only [t]
        rw [div_pow, mul_pow, hs2]
      rw [mul_pow, ht2]
      have hden : 0 < l * δ * x ^ 2 := by positivity
      rw [one_pow, ← mul_div_assoc, div_lt_one hden]
      nlinarith
    nlinarith
  have hu_pos : 0 < u := by
    have hnum : δ - l + t⁻¹ - l * δ * t = (1 - l * t) * (t⁻¹ + δ) := by
      field_simp
      ring
    dsimp only [u]
    rw [hnum]
    have h1lt : 0 < 1 - l * t := sub_pos.mpr hlt_one
    have htd : 0 < t⁻¹ + δ := add_pos (inv_pos.mpr ht_pos) hδ0
    exact div_pos (mul_pos h1lt htd) h1δ
  refine ⟨hu_pos, ?_⟩
  set A := nestedBlockA u d d l
  set B := nestedBlockB d d l δ
  set C := nestedBlockC u d d δ
  have hA_eq : A = u + l := by
    dsimp only [A, nestedBlockA]; field_simp
  have hB_eq : B = Real.sqrt (l * δ) := by
    dsimp only [B, nestedBlockB]; field_simp
  have hC_eq : C = δ * (u + 1) := by
    dsimp only [C, nestedBlockC]; field_simp
  set lam := u + l + l * δ * t
  have heig1 : A * x + B * y = lam * x := by
    rw [hA_eq, hB_eq]
    have hy_eq : y = Real.sqrt (l * δ) * x * t := by
      dsimp only [t]
      field_simp
    rw [hy_eq]
    nlinarith [hs2]
  have heig2 : B * x + C * y = lam * y := by
    rw [hB_eq, hC_eq]
    have hu_rel : (1 - δ) * u = δ - l + t⁻¹ - l * δ * t := by
      dsimp only [u]
      field_simp
    have hlam_alt : lam = t⁻¹ + δ * (u + 1) := by linarith
    rw [hlam_alt]
    have hbx : Real.sqrt (l * δ) * x = t⁻¹ * y := by
      dsimp only [t]
      field_simp
    nlinarith
  have hlam_gt_A : A < lam := by
    rw [hA_eq]
    have : 0 < l * δ * t := by positivity
    linarith
  have hlam_gt_C : C < lam := by
    have h1 : B * x = (lam - C) * y := by linarith
    have hBpos : 0 < B * x := by rw [hB_eq]; positivity
    nlinarith
  have hlam_eq_L : nestedLambdaMax u d d l δ = lam := by
    have hchar : (lam - A) * (lam - C) = B ^ 2 := by
      have h1 : (lam - A) * x = B * y := by linarith
      have h2 : (lam - C) * y = B * x := by linarith
      have hmul : (lam - A) * (lam - C) * (x * y) = B ^ 2 * (x * y) := by nlinarith
      exact mul_right_cancel₀ (mul_pos hx_pos hy_pos).ne' hmul
    have hpos_diff : 0 ≤ 2 * lam - (A + C) := by linarith
    have hsq_diff : (2 * lam - (A + C)) ^ 2 = (A - C) ^ 2 + 4 * B ^ 2 := by linarith
    have hsqrt_eq : Real.sqrt ((A - C) ^ 2 + 4 * B ^ 2) = 2 * lam - (A + C) := by
      rw [← hsq_diff, Real.sqrt_sq hpos_diff]
    unfold nestedLambdaMax
    change ((A + C) + Real.sqrt ((A - C) ^ 2 + 4 * B ^ 2)) / 2 = lam
    rw [hsqrt_eq]
    ring
  rw [hlam_eq_L]
  have hseed := nested_diagonal_seed_moments d l δ q hd.ne' hl0.le hδ0.le hδ1 hδq.le hq1.le
  rcases hseed with ⟨hunit, hmarg, hB, _⟩
  have hray : A * x ^ 2 + 2 * B * x * y + C * y ^ 2 = lam := by
    calc
      A * x ^ 2 + 2 * B * x * y + C * y ^ 2
        = x * (A * x + B * y) + y * (B * x + C * y) := by ring
      _ = x * (lam * x) + y * (lam * y) := by rw [heig1, heig2]
      _ = lam * (x ^ 2 + y ^ 2) := by ring
      _ = lam := by rw [hunit, mul_one]
  have hmom := nestedBlock_rayleigh_eq_moments u d d l δ x y hl0.le hδ0.le hd.ne'
  have hBmul : d * nestedBoundary d l δ q = (Real.sqrt l * x + Real.sqrt δ * y) ^ 2 := by
    rw [← hB]; field_simp
  rw [← hray, hmom, hmarg, hBmul]
  field_simp

/-- Exact endpoint value `B(q_0) = (l + δ) / d` (= `k / (a d)`). -/
theorem nested_boundary_at_q0 (d l δ : ℝ) (hd : d ≠ 0) (hl : 0 < l) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    nestedBoundary d l δ (nestedQ0 l δ) = (l + δ) / d := by
  have hlδ : 0 < l + δ := by linarith
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have h1 : l * (nestedQ0 l δ - δ) / (1 - δ) = l ^ 2 / (l + δ) := by
    unfold nestedQ0; field_simp; ring
  have h2 : δ * (1 - nestedQ0 l δ) / (1 - δ) = δ ^ 2 / (l + δ) := by
    unfold nestedQ0; field_simp; ring
  unfold nestedBoundary
  rw [h1, h2]
  have hs1 : Real.sqrt (l ^ 2 / (l + δ)) = l / Real.sqrt (l + δ) := by
    rw [Real.sqrt_div (sq_nonneg l), Real.sqrt_sq hl.le]
  have hs2 : Real.sqrt (δ ^ 2 / (l + δ)) = δ / Real.sqrt (l + δ) := by
    rw [Real.sqrt_div (sq_nonneg δ), Real.sqrt_sq hδ0.le]
  rw [hs1, hs2]
  have hs_pos : 0 < Real.sqrt (l + δ) := Real.sqrt_pos.mpr hlδ
  have hsq : (Real.sqrt (l + δ)) ^ 2 = l + δ := Real.sq_sqrt hlδ.le
  have hnum : (l / Real.sqrt (l + δ) + δ / Real.sqrt (l + δ)) ^ 2 = l + δ := by
    have : l / Real.sqrt (l + δ) + δ / Real.sqrt (l + δ) = (l + δ) / Real.sqrt (l + δ) := by ring
    rw [this, div_pow, hsq]
    field_simp
  rw [hnum]

/-- Strict decrease after `q_0`: for every `q ∈ (q_0, 1]`, `B(q) < (l + δ) / d = k / (a d)`. -/
theorem nested_boundary_lt_k_div_ad (d l δ q : ℝ)
    (hd : 0 < d) (hl : 0 < l) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hq0 : nestedQ0 l δ < q) (hq1 : q ≤ 1) :
    nestedBoundary d l δ q < (l + δ) / d := by
  have hlδ : 0 < l + δ := by linarith
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have hδ_lt_q0 : δ < nestedQ0 l δ := by
    unfold nestedQ0
    rw [lt_div_iff₀ hlδ]
    nlinarith
  have hδq : δ < q := lt_trans hδ_lt_q0 hq0
  set x := Real.sqrt ((q - δ) / (1 - δ))
  set y := Real.sqrt ((1 - q) / (1 - δ))
  have hseed := nested_diagonal_seed_moments d l δ q hd.ne' hl.le hδ0.le hδ1 hδq.le hq1
  rcases hseed with ⟨hunit, _, hB, _⟩
  rw [← hB]
  refine div_lt_div_of_pos_right ?_ hd
  have hcs : (Real.sqrt l * x + Real.sqrt δ * y) ^ 2 + (Real.sqrt δ * x - Real.sqrt l * y) ^ 2 =
      l + δ := by
    have h1 : (Real.sqrt l) ^ 2 = l := Real.sq_sqrt hl.le
    have h2 : (Real.sqrt δ) ^ 2 = δ := Real.sq_sqrt hδ0.le
    nlinarith [hunit]
  have hne : Real.sqrt δ * x ≠ Real.sqrt l * y := by
    intro heq
    have hsq_eq : δ * x ^ 2 = l * y ^ 2 := by
      have h := congrArg (fun z => z ^ 2) heq
      have h1 : (Real.sqrt l) ^ 2 = l := Real.sq_sqrt hl.le
      have h2 : (Real.sqrt δ) ^ 2 = δ := Real.sq_sqrt hδ0.le
      nlinarith
    have hx2 : x ^ 2 = (q - δ) / (1 - δ) := Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hδq.le) h1δ.le)
    have hy2 : y ^ 2 = (1 - q) / (1 - δ) := Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hq1) h1δ.le)
    rw [hx2, hy2] at hsq_eq
    have hlin : δ * (q - δ) = l * (1 - q) := by
      have := congrArg (fun z => z * (1 - δ)) hsq_eq
      field_simp at this
      linarith
    unfold nestedQ0 at hq0
    have := (div_lt_iff₀ hlδ).mp hq0
    linarith
  have hpos_sq : 0 < (Real.sqrt δ * x - Real.sqrt l * y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  linarith

/-- On `[q_0, 1)`, the curved boundary satisfies `d * B(q) > q`. -/
theorem nested_boundary_gt_q_div_d (d l δ q : ℝ)
    (hd : 0 < d) (hl : 1 ≤ l) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hq0 : nestedQ0 l δ ≤ q) (hq1 : q < 1) :
    q < d * nestedBoundary d l δ q := by
  have hl0 : 0 < l := by linarith
  have hlδ : 0 < l + δ := by linarith
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have hδ_lt_q0 : δ < nestedQ0 l δ := by
    unfold nestedQ0
    rw [lt_div_iff₀ hlδ]
    nlinarith
  have hδq : δ < q := lt_of_lt_of_le hδ_lt_q0 hq0
  set x := Real.sqrt ((q - δ) / (1 - δ))
  set y := Real.sqrt ((1 - q) / (1 - δ))
  have hx_pos : 0 < x := Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hδq) h1δ)
  have hy_pos : 0 < y := Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hq1) h1δ)
  have hs_pos : 0 < Real.sqrt (l * δ) := Real.sqrt_pos.mpr (mul_pos hl0 hδ0)
  have hseed := nested_diagonal_seed_moments d l δ q hd.ne' hl0.le hδ0.le hδ1 hδq.le hq1.le
  rcases hseed with ⟨_, hmarg, hB, _⟩
  have hdb : d * nestedBoundary d l δ q = (Real.sqrt l * x + Real.sqrt δ * y) ^ 2 := by
    rw [← hB]; field_simp
  rw [hdb, ← hmarg]
  have hsq : (Real.sqrt l * x + Real.sqrt δ * y) ^ 2 =
      l * x ^ 2 + 2 * Real.sqrt (l * δ) * x * y + δ * y ^ 2 := by
    have h1 : (Real.sqrt l) ^ 2 = l := Real.sq_sqrt hl0.le
    have h2 : (Real.sqrt δ) ^ 2 = δ := Real.sq_sqrt hδ0.le
    have h3 : Real.sqrt l * Real.sqrt δ = Real.sqrt (l * δ) := (Real.sqrt_mul hl0.le δ).symm
    nlinarith
  rw [hsq]
  have hcross : 0 < 2 * Real.sqrt (l * δ) * x * y := by positivity
  nlinarith [sq_nonneg x]

/-- Product-obstruction theorem: no block product (`b = q * p`) satisfying the boundary
rigidity relation `p = b + (1 - q) / d` can attain `b = B(q)` on `[q_0, 1)`. -/
theorem nested_block_product_cannot_attain (d l δ q p b : ℝ)
    (hd : 0 < d) (hl : 1 ≤ l) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hq0 : nestedQ0 l δ ≤ q) (hq1 : q < 1)
    (hprod : b = q * p) (hrigid : p = b + (1 - q) / d) :
    b ≠ nestedBoundary d l δ q := by
  intro hbeq
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.ne'
  have hbd : d * b = q := by
    have h1 : (1 - q) * (d * b) = (1 - q) * q := by
      rw [hrigid] at hprod
      have := congrArg (fun z => d * z) hprod
      field_simp at this
      linarith
    exact mul_left_cancel₀ h1q h1
  have hgt := nested_boundary_gt_q_div_d d l δ q hd hl hδ0 hδ1 hq0 hq1
  rw [← hbeq] at hgt
  linarith

/-- Corollary spectral evaluation: for `a = 2, d = 8, k = 5` (`l = 2, δ = 1/2`) and
`(u, v) = (75, 56)`, the `2 × 2` support block is `[[89, 7], [7, 41]]` with exact top
eigenvalue `90`. -/
theorem four_copy_het_block_eigenvalues :
    nestedBlockA 75 56 8 2 = 89 ∧
    nestedBlockB 56 8 2 (1 / 2) = 7 ∧
    nestedBlockC 75 56 8 (1 / 2) = 41 ∧
    nestedLambdaMax 75 56 8 2 (1 / 2) = 90 := by
  have hA : nestedBlockA 75 56 8 2 = 89 := by unfold nestedBlockA; norm_num
  have hB : nestedBlockB 56 8 2 (1 / 2) = 7 := by unfold nestedBlockB; norm_num
  have hC : nestedBlockC 75 56 8 (1 / 2) = 41 := by unfold nestedBlockC; norm_num
  refine ⟨hA, hB, hC, ?_⟩
  unfold nestedLambdaMax
  rw [hA, hB, hC]
  have hsqrt : Real.sqrt ((89 - 41 : ℝ) ^ 2 + 4 * 7 ^ 2) = 50 := by
    have : ((89 - 41 : ℝ) ^ 2 + 4 * 7 ^ 2) = 50 ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  rw [hsqrt]
  norm_num

/-- Corollary exact four-copy heterogeneous box witness: for every
`F₁ ∈ [0.98, 0.993]` and `F₂, F₃, F₄ ∈ [0.67, 0.68]`, the rank-5 necessary condition
`75 F₁ + 56 ∏ F_i ≤ 90` is strictly violated (`> 90`) even though `16 ∏ F_i < 5`. -/
theorem four_copy_het_witness_and_bell_gap (F₁ F₂ F₃ F₄ : ℝ)
    (h1l : (98 / 100 : ℝ) ≤ F₁) (h1u : F₁ ≤ 993 / 1000)
    (h2l : (67 / 100 : ℝ) ≤ F₂) (h2u : F₂ ≤ 68 / 100)
    (h3l : (67 / 100 : ℝ) ≤ F₃) (h3u : F₃ ≤ 68 / 100)
    (h4l : (67 / 100 : ℝ) ≤ F₄) (h4u : F₄ ≤ 68 / 100) :
    90 < 75 * F₁ + 56 * (F₁ * F₂ * F₃ * F₄) ∧
    16 * (F₁ * F₂ * F₃ * F₄) < 5 := by
  have hprod_lo : (98 / 100 : ℝ) * (67 / 100) * (67 / 100) * (67 / 100) ≤ F₁ * F₂ * F₃ * F₄ := by
    have h12 : (98 / 100 : ℝ) * (67 / 100) ≤ F₁ * F₂ :=
      mul_le_mul h1l h2l (by norm_num) (by linarith)
    have h123 : (98 / 100 : ℝ) * (67 / 100) * (67 / 100) ≤ F₁ * F₂ * F₃ :=
      mul_le_mul h12 h3l (by norm_num) (by nlinarith)
    exact mul_le_mul h123 h4l (by norm_num) (by nlinarith)
  have hprod_hi : F₁ * F₂ * F₃ * F₄ ≤ (993 / 1000 : ℝ) * (68 / 100) * (68 / 100) * (68 / 100) := by
    have h12 : F₁ * F₂ ≤ (993 / 1000 : ℝ) * (68 / 100) :=
      mul_le_mul h1u h2u (by linarith) (by norm_num)
    have h123 : F₁ * F₂ * F₃ ≤ (993 / 1000 : ℝ) * (68 / 100) * (68 / 100) :=
      mul_le_mul h12 h3u (by linarith) (by norm_num)
    exact mul_le_mul h123 h4u (by linarith) (by norm_num)
  constructor <;> linarith

end IsotropicZeroErrorSchmidt.NestedBellWitness
