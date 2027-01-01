import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

namespace NormalOrbitMonoids.Reference

open Matrix

/-- Exact complex square roots `√2, √3, √5` and `ζ = i√3`. -/
noncomputable def s2 : ℂ := (Real.sqrt 2 : ℂ)
noncomputable def s3 : ℂ := (Real.sqrt 3 : ℂ)
noncomputable def s5 : ℂ := (Real.sqrt 5 : ℂ)
noncomputable def zeta : ℂ := Complex.I * s3

private lemma hs2 : s2 ^ 2 = 2 := by
  unfold s2; exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

private lemma hs3 : s3 ^ 2 = 3 := by
  unfold s3; exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)

private lemma hs5 : s5 ^ 2 = 5 := by
  unfold s5; exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)

private lemma hs2_3 : s2 ^ 3 = 2 * s2 := by
  calc s2 ^ 3 = s2 ^ 2 * s2 := by ring
  _ = 2 * s2 := by rw [hs2]

private lemma hs2_4 : s2 ^ 4 = 4 := by
  calc s2 ^ 4 = (s2 ^ 2) ^ 2 := by ring
  _ = 4 := by rw [hs2]; norm_num

private lemma hs3_3 : s3 ^ 3 = 3 * s3 := by
  calc s3 ^ 3 = s3 ^ 2 * s3 := by ring
  _ = 3 * s3 := by rw [hs3]

private lemma hs3_4 : s3 ^ 4 = 9 := by
  calc s3 ^ 4 = (s3 ^ 2) ^ 2 := by ring
  _ = 9 := by rw [hs3]; norm_num

private lemma hs5_3 : s5 ^ 3 = 5 * s5 := by
  calc s5 ^ 3 = s5 ^ 2 * s5 := by ring
  _ = 5 * s5 := by rw [hs5]

private lemma hs5_4 : s5 ^ 4 = 25 := by
  calc s5 ^ 4 = (s5 ^ 2) ^ 2 := by ring
  _ = 25 := by rw [hs5]; norm_num

private lemma hI_3 : Complex.I ^ 3 = -Complex.I := by
  calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
  _ = -Complex.I := by rw [Complex.I_sq]; ring

private lemma hI_4 : Complex.I ^ 4 = 1 := by
  calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
  _ = 1 := by rw [Complex.I_sq]; norm_num

private lemma hstar_s2 : star s2 = s2 := by unfold s2; simp
private lemma hstar_s3 : star s3 = s3 := by unfold s3; simp
private lemma hstar_s5 : star s5 = s5 := by unfold s5; simp
private lemma hstar_I : star Complex.I = -Complex.I := by simp

local macro "rad_ring" : tactic =>
  `(tactic| (ring_nf;
    simp only [hs2, hs2_3, hs2_4, hs3, hs3_3, hs3_4, hs5, hs5_3, hs5_4,
      Complex.I_sq, hI_3, hI_4];
    ring_nf;
    simp only [hs2, hs2_3, hs2_4, hs3, hs3_3, hs3_4, hs5, hs5_3, hs5_4,
      Complex.I_sq, hI_3, hI_4];
    ring))

/-- Reference diagonal normal matrix `A₀ = diag(1, (4 + 5i√3)/13, (-1 + 2i√3)/13)`. -/
noncomputable def A0Ref : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![1, (4 + 5 * zeta) / 13, (-1 + 2 * zeta) / 13]

/-- Reference unit vector `v = (√(5/8), 1/2, √(1/8))ᵀ = (√2 √5 / 4, 1/2, √2 / 4)ᵀ`. -/
noncomputable def vRef : Fin 3 → ℂ
  | 0 => s2 * s5 / 4
  | 1 => 1 / 2
  | 2 => s2 / 4

/-- Rank-1 projection `v vᴴ`. -/
noncomputable def vvRef : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j => vRef i * star (vRef j)

/-- Reference reflection `R = I - 2 v vᴴ`. -/
noncomputable def RRef : Matrix (Fin 3) (Fin 3) ℂ :=
  1 - (2 : ℂ) • vvRef

noncomputable def C0Ref : Matrix (Fin 3) (Fin 3) ℂ := RRef * A0Ref * RRef
noncomputable def D0Ref : Matrix (Fin 3) (Fin 3) ℂ := A0Ref + C0Ref
noncomputable def ERef : Matrix (Fin 3) (Fin 3) ℂ :=
  ((1 : ℂ) / 23) • ((13 : ℂ) • (D0Refᴴ * D0Ref) - (4 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ))
noncomputable def FRef : Matrix (Fin 3) (Fin 3) ℂ := 1 - ERef
noncomputable def rhoRef : Matrix (Fin 3) (Fin 3) ℂ :=
  ((5 : ℂ) / 28) • vvRef + ((23 : ℂ) / 28) • (ERef - vvRef)

/-- Coordinate projections `P₁, P₂, P₃`. -/
def P1Ref : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![1, 0, 0]
def P2Ref : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![0, 1, 0]
def P3Ref : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![0, 0, 1]

/-- Reference tangent directions `η₁ = η₃ = -15 + 17i√3`, `η₂ = -9 + 5i√3`. -/
noncomputable def eta1Ref : ℂ := -15 + 17 * zeta
noncomputable def eta2Ref : ℂ := -9 + 5 * zeta

theorem vRef_norm_sq : ∑ i : Fin 3, star (vRef i) * vRef i = 1 := by
  simp only [Fin.sum_univ_three, vRef, star_div₀, star_mul, hstar_s2, hstar_s5,
    star_one, star_ofNat]
  rad_ring

private lemma RRef_entry :
    RRef = Matrix.of
      ![![-(1 : ℂ) / 4, -(s2 * s5) / 4, -s5 / 4],
        ![-(s2 * s5) / 4, 1 / 2, -s2 / 4],
        ![-s5 / 4, -s2 / 4, 3 / 4]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [RRef, vvRef, vRef, star_div₀, star_mul, hstar_s2, hstar_s5] <;>
    rad_ring

theorem RRef_hermitian : RRefᴴ = RRef := by
  rw [RRef_entry]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.conjTranspose_apply, star_div₀, star_mul, hstar_s2, hstar_s5] <;>
    ring

theorem RRef_sq : RRef * RRef = 1 := by
  rw [RRef_entry]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;>
    rad_ring

private lemma D0Ref_entry :
    D0Ref = Matrix.of
      ![![(16 : ℂ) / 13 + 15 * s3 * Complex.I / 52,
          s2 * s5 / 52 - s2 * s3 * s5 * Complex.I / 26,
          3 * s5 / 26 + s3 * s5 * Complex.I / 52],
        ![s2 * s5 / 52 - s2 * s3 * s5 * Complex.I / 26,
          1 + s3 * Complex.I / 2,
          15 * s2 / 52 - s2 * s3 * Complex.I / 13],
        ![3 * s5 / 26 + s3 * s5 * Complex.I / 52,
          15 * s2 / 52 - s2 * s3 * Complex.I / 13,
          3 / 13 + 15 * s3 * Complex.I / 52]] := by
  unfold D0Ref C0Ref
  rw [RRef_entry]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [A0Ref, zeta, Matrix.mul_apply, Fin.sum_univ_three] <;>
    rad_ring

private lemma ERef_entry :
    ERef = Matrix.of
      ![![(41 : ℂ) / 46,
          -(s2 * s5) / 92 - s2 * s3 * s5 * Complex.I / 92,
          3 * s5 / 23 + s3 * s5 * Complex.I / 46],
        ![-(s2 * s5) / 92 + s2 * s3 * s5 * Complex.I / 92,
          22 / 23,
          9 * s2 / 92 - 5 * s2 * s3 * Complex.I / 92],
        ![3 * s5 / 23 - s3 * s5 * Complex.I / 46,
          9 * s2 / 92 + 5 * s2 * s3 * Complex.I / 92,
          7 / 46]] := by
  unfold ERef
  rw [D0Ref_entry]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
      star_div₀, star_mul, hstar_s2, hstar_s3, hstar_s5, hstar_I] <;>
    rad_ring

theorem ERef_hermitian : ERefᴴ = ERef := by
  rw [ERef_entry]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.conjTranspose_apply, star_div₀, star_mul,
      hstar_s2, hstar_s3, hstar_s5, hstar_I] <;>
    ring

theorem ERef_idem : ERef * ERef = ERef := by
  rw [ERef_entry]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;>
    rad_ring

theorem D0Ref_spectral_decomp :
    D0Refᴴ * D0Ref = ((27 : ℂ) / 13) • ERef + ((4 : ℂ) / 13) • FRef := by
  unfold FRef ERef
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma rhoRef_entry :
    rhoRef = Matrix.of
      ![![(37 : ℂ) / 112,
          -5 * s2 * s5 / 56 - s2 * s3 * s5 * Complex.I / 112,
          3 * s5 / 112 + s3 * s5 * Complex.I / 56],
        ![-5 * s2 * s5 / 56 + s2 * s3 * s5 * Complex.I / 112,
          5 / 8,
          -5 * s2 * s3 * Complex.I / 112],
        ![3 * s5 / 112 - s3 * s5 * Complex.I / 56,
          5 * s2 * s3 * Complex.I / 112,
          5 / 112]] := by
  unfold rhoRef
  rw [ERef_entry]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [vvRef, vRef, star_div₀, star_mul, hstar_s2, hstar_s3, hstar_s5, hstar_I] <;>
    rad_ring

theorem rhoRef_hermitian : rhoRefᴴ = rhoRef := by
  rw [rhoRef_entry]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.conjTranspose_apply, star_div₀, star_mul,
      hstar_s2, hstar_s3, hstar_s5, hstar_I] <;>
    ring

theorem rhoRef_trace : Matrix.trace rhoRef = 1 := by
  rw [rhoRef_entry]
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three]
  norm_num

theorem ERef_mul_rhoRef : ERef * rhoRef = rhoRef := by
  rw [ERef_entry, rhoRef_entry]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;>
    rad_ring

/-- Exact vanishing of the first weighted response at the third left block `P₃`
(Section 1 of both the order-twelve and order-nine supplements). -/
theorem first_response_P3_zero :
    Matrix.trace (rhoRef * D0Refᴴ * P3Ref) = 0 := by
  rw [rhoRef_entry, D0Ref_entry]
  simp [P3Ref, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_three, star_div₀, star_mul, hstar_s2, hstar_s3, hstar_s5, hstar_I]
  rad_ring

/-- Exact normal linear `Φ`-responses `d = (153, 225, 153) / 182` (Section 3 of the main paper). -/
theorem normal_response_values :
    Matrix.trace (rhoRef * (D0Refᴴ * P1Ref + P1Refᴴ * D0Ref)) = 153 / 182 ∧
    Matrix.trace (rhoRef * (D0Refᴴ * P2Ref + P2Refᴴ * D0Ref)) = 225 / 182 ∧
    Matrix.trace (rhoRef * (D0Refᴴ * (RRef * P1Ref * RRef) +
      (RRef * P1Ref * RRef)ᴴ * D0Ref)) = 153 / 182 := by
  rw [rhoRef_entry, D0Ref_entry, RRef_entry]
  refine ⟨?_, ?_, ?_⟩
  · simp [P1Ref, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_three, star_div₀, star_mul, hstar_s2, hstar_s3, hstar_s5, hstar_I]
    rad_ring
  · simp [P2Ref, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_three, star_div₀, star_mul, hstar_s2, hstar_s3, hstar_s5, hstar_I]
    rad_ring
  · simp [P1Ref, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_three, star_div₀, star_mul, hstar_s2, hstar_s3, hstar_s5, hstar_I]
    rad_ring

/-- Exact vanishing of the tangential linear `Φ`-responses along `η₁, η₂, η₃`
(Section 3 of the main paper). -/
theorem tangential_response_zero :
    Matrix.trace (rhoRef * (D0Refᴴ * (eta1Ref • P1Ref) + (eta1Ref • P1Ref)ᴴ * D0Ref)) = 0 ∧
    Matrix.trace (rhoRef * (D0Refᴴ * (eta2Ref • P2Ref) + (eta2Ref • P2Ref)ᴴ * D0Ref)) = 0 ∧
    Matrix.trace (rhoRef * (D0Refᴴ * (eta1Ref • (RRef * P1Ref * RRef)) +
      (eta1Ref • (RRef * P1Ref * RRef))ᴴ * D0Ref)) = 0 := by
  rw [rhoRef_entry, D0Ref_entry, RRef_entry]
  refine ⟨?_, ?_, ?_⟩
  · simp [eta1Ref, zeta, P1Ref, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_three, star_div₀, star_mul,
      hstar_s2, hstar_s3, hstar_s5, hstar_I]
    rad_ring
  · simp [eta2Ref, zeta, P2Ref, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_three, star_div₀, star_mul,
      hstar_s2, hstar_s3, hstar_s5, hstar_I]
    rad_ring
  · simp [eta1Ref, zeta, P1Ref, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_three, star_div₀, star_mul,
      hstar_s2, hstar_s3, hstar_s5, hstar_I]
    rad_ring

/-- Exact main-paper `3 × 3` reduced Gram matrix `K`, weights `b`, and off-diagonal constant `κ`. -/
def bMain : Fin 3 → ℚ
  | 0 => 295
  | 1 => 43
  | 2 => 50

def KMain : Fin 3 → Fin 3 → ℚ
  | 0, 0 => 39 * 1058 / 98
  | 0, 1 => 39 * 50 / 98
  | 0, 2 => 39 * 43 / 98
  | 1, 0 => 39 * 50 / 98
  | 1, 1 => 39 * (-580) / 98
  | 1, 2 => 39 * 295 / 98
  | 2, 0 => 39 * 43 / 98
  | 2, 1 => 39 * 295 / 98
  | 2, 2 => 39 * 1058 / 98

def kappaMain : ℚ := 39 * 295 * 43 * 50 / 98

theorem main_K_offdiag_kappa (i j : Fin 3) (hij : i ≠ j) :
    KMain i j * bMain i * bMain j = kappaMain := by
  fin_cases i <;> fin_cases j <;> simp_all [KMain, bMain, kappaMain] <;> norm_num

end NormalOrbitMonoids.Reference
