import Mathlib

/-!
# Fixed-Rank Odd-Sector Geometry in All Qubit Dimensions and Parity-Coherence Obstruction

Unconditional Lean 4.36.0 + Mathlib formalization aligning
`papers/isotropic-zero-error-schmidt/fixed-rank-odd-sector-parity/paper.tex` (`2ffa6b82`):

1. **Theorem 1** (`fixedRank_oneBody_le_F`, `spinFlip_pair_proj_diff_even`,
   `spinFlip_pair_proj_diff_odd`, `even_ghz_paired_zero_local`, `fixedRank_interval_attained`):
   - All-rank one-body sector upper bound `‖a‖² ≤ F_n(s)` via Cauchy--Schwarz;
   - Exact diagonal-difference upper-endpoint constructions for both even (`T² = +I`) and
     odd (`T² = -I`, with exact cross-term cancellation) qubit counts;
   - Even-`n` GHZ paired orthonormal basis with zero local Pauli expectations (`A_1 = 0`);
   - Intermediate-value attainment of every value in `[0, F_n(s)]`.
2. **Corollary 1** (`fourCube_parity_dot`, `fourQubit_rank1_exact`,
   `fourQubit_rank2_upper_and_attained`, `fourQubit_rank3_upper_and_attained`,
   `fourQubit_parity_split_le_eight_u`, `fourQubit_rank5_upper_and_attained`,
   `fourQubit_rank5_endpoint_interior`):
   - Four-cube Hamming-parity inner-product structure (`0` within a parity class, `±2` across);
   - Exact attainable region `0 ≤ A_1 ≤ B_r(u)` for four-qubit projectors of ranks `1..5`,
     with a conceptual Parseval proof of the rank-5 corner bound `A_1 ≤ 16 + 4u` (zero brute force);
   - Strict interiority of the rank-5 Bell endpoint `(A_1*, O*)` inside the attainable region.
3. **Theorem 2** (`oddRank_concave_box_bound`, `oddRank_concave_box_sharp`,
   `parity_pinching_coherence_eq`, `fullWeight_pauli_trace_sq_le_An`,
   `endpoint_parity_coherence_bounds`):
   - Exact matrix pinching identity `δ_Q = (1/2) Tr(P - PQPQ) = 2 Tr(PRP - (PRP)²)`;
   - Unconditional odd-rank concave box-slice lower bound `t² + 2 δ_Q ≥ 1` for all `r = 2h + 1`
     and sharpness for every `|t| ≤ 1`;
   - Full-weight Pauli Cauchy--Schwarz `|Tr(PQ)|² ≤ A_n(P)`;
   - Quantitative Bell-endpoint bounds `A_4* < 0.324292`, `E[δ_Q] > 0.337854`, and
     normalized `E[δ_Q]/25 > 0.01351416`.
-/

namespace IsotropicZeroErrorSchmidt.FixedRankOddSector

open scoped BigOperators Matrix

/-! ## Section 1: All ranks and fixed spin-flip spectrum (Theorem 1) -/

/-- Theorem 1 (upper bound): If the Hermitian trace rearrangement gives
`‖a‖² ≤ ∑_i s_i (a · ε_i)`, then Cauchy--Schwarz yields `‖a‖² ≤ ‖∑_i s_i ε_i‖²`. -/
theorem fixedRank_oneBody_le_F {n r : ℕ}
    (a : Fin n → ℝ) (s : Fin r → ℝ) (eps : Fin r → Fin n → ℝ)
    (hrearr : ∑ j : Fin n, (a j) ^ 2 ≤ ∑ i : Fin r, s i * (∑ j : Fin n, a j * eps i j)) :
    ∑ j : Fin n, (a j) ^ 2 ≤ ∑ j : Fin n, (∑ i : Fin r, s i * eps i j) ^ 2 := by
  set A : ℝ := ∑ j : Fin n, (a j) ^ 2
  set F : ℝ := ∑ j : Fin n, (∑ i : Fin r, s i * eps i j) ^ 2
  have hA_nonneg : 0 ≤ A := Finset.sum_nonneg (fun j _ => sq_nonneg (a j))
  have hF_nonneg : 0 ≤ F := Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have hswap : (∑ i : Fin r, s i * (∑ j : Fin n, a j * eps i j)) =
      ∑ j : Fin n, a j * (∑ i : Fin r, s i * eps i j) := by
    calc
      ∑ i : Fin r, s i * (∑ j : Fin n, a j * eps i j)
          = ∑ i : Fin r, ∑ j : Fin n, a j * (s i * eps i j) := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun j _ => by ring)
      _ = ∑ j : Fin n, ∑ i : Fin r, a j * (s i * eps i j) := Finset.sum_comm
      _ = ∑ j : Fin n, a j * (∑ i : Fin r, s i * eps i j) := by
            refine Finset.sum_congr rfl (fun j _ => (Finset.mul_sum _ _ _).symm)
  have hle : A ≤ ∑ j : Fin n, a j * (∑ i : Fin r, s i * eps i j) := by
    simpa [A, hswap] using hrearr
  have hcs : (∑ j : Fin n, a j * (∑ i : Fin r, s i * eps i j)) ^ 2 ≤ A * F :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a (fun j => ∑ i : Fin r, s i * eps i j)
  have hA2 : A ^ 2 ≤ A * F := by
    calc
      A ^ 2 ≤ (∑ j : Fin n, a j * (∑ i : Fin r, s i * eps i j)) ^ 2 := by nlinarith
      _ ≤ A * F := hcs
  rcases eq_or_lt_of_le hA_nonneg with hA0 | hApos
  · rw [← hA0]; exact hF_nonneg
  · nlinarith

/-- Theorem 1 (even `n`, `T² = +I` upper-endpoint block): On an orthonormal pair `(e, Te)`,
`v = c e + d Te` and `Tv = d e + c Te` (`c² + d² = 1`, `c² - d² = s`) give orthogonal rank-1
projectors whose difference is exact diagonal `diag(s, -s)` with Frobenius norm² `2 s²`. -/
theorem spinFlip_pair_proj_diff_even (c d s : ℝ)
    (hnorm : c ^ 2 + d ^ 2 = 1) (hs : c ^ 2 - d ^ 2 = s) :
    let v : Fin 2 → ℝ := ![c, d]
    let tv : Fin 2 → ℝ := ![d, c]
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of (fun i j => v i * v j)
    let tP : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of (fun i j => tv i * tv j)
    P * P = P ∧ tP * tP = tP ∧
      P - tP = Matrix.diagonal ![s, -s] ∧
      Matrix.trace ((P - tP) * (P - tP)) = 2 * s ^ 2 := by
  intro v tv P tP
  have hc2 : (c ^ 2 + d ^ 2) * c ^ 2 = c ^ 2 := by rw [hnorm, one_mul]
  have hd2 : (c ^ 2 + d ^ 2) * d ^ 2 = d ^ 2 := by rw [hnorm, one_mul]
  have hcd : (c ^ 2 + d ^ 2) * (c * d) = c * d := by rw [hnorm, one_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, v, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith [hc2, hd2, hcd]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [tP, tv, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith [hc2, hd2, hcd]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, tP, v, tv, Matrix.diagonal] <;> linarith
  · simp [P, tP, v, tv, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
    nlinarith

/-- Theorem 1 (odd `n`, `T² = -I` upper-endpoint block): On an orthonormal 4-tuple
`(e, f, Te, Tf)`, `v₁ = c e + d Tf`, `v₂ = c f - d Te` and `Tv₁ = -d f + c Te`,
`Tv₂ = d e + c Tf` (`c² + d² = 1`, `c² - d² = s`) form orthonormal pairs whose rank-2 projector
difference is exact diagonal `diag(s, s, -s, -s)` (all cross terms cancel) with Frobenius
norm² `4 s²`. -/
theorem spinFlip_pair_proj_diff_odd (c d s : ℝ)
    (hnorm : c ^ 2 + d ^ 2 = 1) (hs : c ^ 2 - d ^ 2 = s) :
    let v1 : Fin 4 → ℝ := ![c, 0, 0, d]
    let v2 : Fin 4 → ℝ := ![0, c, -d, 0]
    let tv1 : Fin 4 → ℝ := ![0, -d, c, 0]
    let tv2 : Fin 4 → ℝ := ![d, 0, 0, c]
    let P : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of (fun i j => v1 i * v1 j + v2 i * v2 j)
    let tP : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of (fun i j => tv1 i * tv1 j + tv2 i * tv2 j)
    P * P = P ∧ tP * tP = tP ∧
      P - tP = Matrix.diagonal ![s, s, -s, -s] ∧
      Matrix.trace ((P - tP) * (P - tP)) = 4 * s ^ 2 := by
  intro v1 v2 tv1 tv2 P tP
  have hc2 : (c ^ 2 + d ^ 2) * c ^ 2 = c ^ 2 := by rw [hnorm, one_mul]
  have hd2 : (c ^ 2 + d ^ 2) * d ^ 2 = d ^ 2 := by rw [hnorm, one_mul]
  have hcd : (c ^ 2 + d ^ 2) * (c * d) = c * d := by rw [hnorm, one_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, v1, v2, Matrix.mul_apply, Fin.sum_univ_four] <;> nlinarith [hc2, hd2, hcd]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [tP, tv1, tv2, Matrix.mul_apply, Fin.sum_univ_four] <;> nlinarith [hc2, hd2, hcd]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, tP, v1, v2, tv1, tv2, Matrix.diagonal] <;> linarith
  · simp [P, tP, v1, v2, tv1, tv2, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four]
    nlinarith

/-- Theorem 1 (even `n ≥ 4` lower-endpoint paired GHZ basis): Given orthonormal vectors `h₁, h₂`
with vanishing diagonal and cross matrix elements for a local Pauli `M`, the paired vectors
`e' = (h₁ + i h₂)/√2` and `Te' = (h₁ - i h₂)/√2` are orthonormal and have zero `M`-expectation. -/
theorem even_ghz_paired_zero_local {d : ℕ}
    (h1 h2 : Fin d → ℂ) (M : Matrix (Fin d) (Fin d) ℂ)
    (hn1 : dotProduct (star h1) h1 = 1)
    (hn2 : dotProduct (star h2) h2 = 1)
    (h12 : dotProduct (star h1) h2 = 0)
    (h21 : dotProduct (star h2) h1 = 0)
    (hm11 : dotProduct (star h1) (M.mulVec h1) = 0)
    (hm22 : dotProduct (star h2) (M.mulVec h2) = 0)
    (hm12 : dotProduct (star h1) (M.mulVec h2) = 0)
    (hm21 : dotProduct (star h2) (M.mulVec h1) = 0) :
    let invSq2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
    let e' : Fin d → ℂ := invSq2 • (h1 + Complex.I • h2)
    let te' : Fin d → ℂ := invSq2 • (h1 - Complex.I • h2)
    dotProduct (star e') e' = 1 ∧
      dotProduct (star te') te' = 1 ∧
      dotProduct (star e') te' = 0 ∧
      dotProduct (star e') (M.mulVec e') = 0 ∧
      dotProduct (star te') (M.mulVec te') = 0 := by
  intro invSq2 e' te'
  have hinv_star : star invSq2 = invSq2 := by
    simp [invSq2]
  have hinv_sq : invSq2 * invSq2 = (2 : ℂ)⁻¹ := by
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
      intro h
      rw [h, zero_mul] at hsq
      norm_num at hsq
    calc
      invSq2 * invSq2 = (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ))⁻¹ := by
        simp [invSq2]
      _ = (2 : ℂ)⁻¹ := by rw [hsq]
  have hI_star : star Complex.I = -Complex.I := by simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [e', star_smul, star_add, hinv_star, hI_star,
      smul_dotProduct, dotProduct_smul, add_dotProduct, dotProduct_add,
      hn1, hn2, h12, h21]
    trans (invSq2 * invSq2) * (1 - Complex.I * Complex.I)
    · ring
    · rw [hinv_sq, Complex.I_mul_I]; norm_num
  · simp [te', star_smul, star_sub, hinv_star, hI_star,
      smul_dotProduct, dotProduct_smul, dotProduct_sub,
      hn1, hn2, h12, h21]
    trans (invSq2 * invSq2) * (1 - Complex.I * Complex.I)
    · ring
    · rw [hinv_sq, Complex.I_mul_I]; norm_num
  · simp [e', te', star_smul, star_add, hinv_star, hI_star,
      smul_dotProduct, dotProduct_smul, add_dotProduct, dotProduct_sub,
      hn1, hn2, h12, h21]
    right
    trans invSq2 * (1 + Complex.I * Complex.I)
    · ring
    · rw [Complex.I_mul_I]; ring
  · simp [e', star_smul, star_add, hinv_star, hI_star,
      Matrix.mulVec_smul, Matrix.mulVec_add,
      smul_dotProduct, dotProduct_smul, add_dotProduct, dotProduct_add,
      hm11, hm22, hm12, hm21]
  · simp [te', star_smul, star_sub, hinv_star, hI_star,
      Matrix.mulVec_smul, Matrix.mulVec_sub,
      smul_dotProduct, dotProduct_smul, dotProduct_sub,
      hm11, hm22, hm12, hm21]

/-- Theorem 1 (connectedness / interval filling): Any continuous path `γ : [0, 1] → ℝ` from
`γ(0) = 0` to `γ(1) = F` (`F ≥ 0`) attains every value `y ∈ [0, F]`. -/
theorem fixedRank_interval_attained (γ : ℝ → ℝ) (F y : ℝ)
    (hcont : ContinuousOn γ (Set.Icc 0 1))
    (h0 : γ 0 = 0) (h1 : γ 1 = F)
    (hy0 : 0 ≤ y) (hyF : y ≤ F) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, γ t = y := by
  have hmem : y ∈ Set.Icc (γ 0) (γ 1) := by
    rw [h0, h1]
    exact ⟨hy0, hyF⟩
  exact intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hcont hmem

/-! ## Section 2: Explicit four-qubit geometry through rank five (Corollary 1) -/

/-- A vertex of the 4-cube `{-1, 1}⁴`. -/
def FourCubeSign (v : Fin 4 → ℝ) : Prop :=
  ∀ j : Fin 4, v j = 1 ∨ v j = -1

/-- Hamming parity sign `∏_{j=0}^3 v_j ∈ {-1, 1}` on `{-1, 1}⁴`. -/
def parity4 (v : Fin 4 → ℝ) : ℝ :=
  v 0 * v 1 * v 2 * v 3

/-- Standard inner product on `ℝ⁴`. -/
def dot4 (v w : Fin 4 → ℝ) : ℝ :=
  ∑ j : Fin 4, v j * w j

/-- Squared Euclidean norm on `ℝ⁴`. -/
def normSq4 (v : Fin 4 → ℝ) : ℝ :=
  ∑ j : Fin 4, (v j) ^ 2

private lemma fourCubeSign_sq {v : Fin 4 → ℝ} (hv : FourCubeSign v) (j : Fin 4) :
    (v j) ^ 2 = 1 := by
  rcases hv j with h | h <;> rw [h] <;> norm_num

private lemma fourCubeSign_normSq {v : Fin 4 → ℝ} (hv : FourCubeSign v) :
    normSq4 v = 4 := by
  unfold normSq4
  simp [fourCubeSign_sq hv]

private lemma fourCubeSign_dot_self {v : Fin 4 → ℝ} (hv : FourCubeSign v) :
    dot4 v v = 4 := by
  unfold dot4
  have : ∀ j : Fin 4, v j * v j = 1 := fun j => by
    have := fourCubeSign_sq hv j
    nlinarith
  simp [this]

private lemma parity4_eq_one_or_neg_one {v : Fin 4 → ℝ} (hv : FourCubeSign v) :
    parity4 v = 1 ∨ parity4 v = -1 := by
  unfold parity4
  rcases hv 0 with h0 | h0 <;> rcases hv 1 with h1 | h1 <;>
    rcases hv 2 with h2 | h2 <;> rcases hv 3 with h3 | h3 <;>
    rw [h0, h1, h2, h3] <;> norm_num

/-- Four-cube parity inner-product dichotomy: For antipodal-distinct vertices `v, w ∈ {-1, 1}⁴`,
same Hamming parity implies `v · w = 0`, and opposite Hamming parity implies `v · w = ±2`. -/
theorem fourCube_parity_dot {v w : Fin 4 → ℝ}
    (hv : FourCubeSign v) (hw : FourCubeSign w)
    (hne : v ≠ w) (hant : v ≠ -w) :
    (parity4 v = parity4 w → dot4 v w = 0) ∧
      (parity4 v = -parity4 w → dot4 v w = 2 ∨ dot4 v w = -2) := by
  set e : Fin 4 → ℝ := fun j => v j * w j
  have he : ∀ j : Fin 4, e j = 1 ∨ e j = -1 := by
    intro j
    rcases hv j with h1 | h1 <;> rcases hw j with h2 | h2 <;>
      simp [e, h1, h2]
  have hnot_all_one : ¬ (e 0 = 1 ∧ e 1 = 1 ∧ e 2 = 1 ∧ e 3 = 1) := by
    intro hall
    apply hne
    ext j
    have hmul : v j * w j = 1 := by
      fin_cases j
      · exact hall.1
      · exact hall.2.1
      · exact hall.2.2.1
      · exact hall.2.2.2
    rcases hv j with h1 | h1 <;> rcases hw j with h2 | h2 <;>
      rw [h1, h2] at hmul ⊢ <;> linarith
  have hnot_all_neg : ¬ (e 0 = -1 ∧ e 1 = -1 ∧ e 2 = -1 ∧ e 3 = -1) := by
    intro hall
    apply hant
    ext j
    have hmul : v j * w j = -1 := by
      fin_cases j
      · exact hall.1
      · exact hall.2.1
      · exact hall.2.2.1
      · exact hall.2.2.2
    simp only [Pi.neg_apply]
    rcases hv j with h1 | h1 <;> rcases hw j with h2 | h2 <;>
      rw [h1, h2] at hmul ⊢ <;> linarith
  have hprod : parity4 v * parity4 w = e 0 * e 1 * e 2 * e 3 := by
    simp [parity4, e]; ring
  have hdot : dot4 v w = e 0 + e 1 + e 2 + e 3 := by
    simp [dot4, Fin.sum_univ_four, e]
  have hpv : parity4 v * parity4 v = 1 := by
    rcases parity4_eq_one_or_neg_one hv with h | h <;> rw [h] <;> norm_num
  have hpw : parity4 w * parity4 w = 1 := by
    rcases parity4_eq_one_or_neg_one hw with h | h <;> rw [h] <;> norm_num
  constructor
  · intro hsame
    have hp1 : e 0 * e 1 * e 2 * e 3 = 1 := by
      rw [← hprod, ← hsame, hpv]
    rw [hdot]
    rcases he 0 with h0 | h0 <;> rcases he 1 with h1 | h1 <;>
      rcases he 2 with h2 | h2 <;> rcases he 3 with h3 | h3
    all_goals
      simp only [h0, h1, h2, h3] at hnot_all_one hnot_all_neg hp1 ⊢
      first
      | (norm_num at hnot_all_one; done)
      | (norm_num at hnot_all_neg; done)
      | (norm_num at hp1; done)
      | norm_num
  · intro hopp
    have hpm1 : e 0 * e 1 * e 2 * e 3 = -1 := by
      rw [← hprod, hopp]; linarith [hpw]
    rw [hdot]
    rcases he 0 with h0 | h0 <;> rcases he 1 with h1 | h1 <;>
      rcases he 2 with h2 | h2 <;> rcases he 3 with h3 | h3
    all_goals
      rw [h0, h1, h2, h3] at hpm1 ⊢
      first
      | (norm_num at hpm1; done)
      | norm_num

private lemma normSq4_weighted_sum {r : ℕ} (s : Fin r → ℝ) (v : Fin r → Fin 4 → ℝ) :
    normSq4 (fun j => ∑ i : Fin r, s i * v i j) =
      ∑ i : Fin r, ∑ k : Fin r, s i * s k * dot4 (v i) (v k) := by
  unfold normSq4 dot4
  calc
    ∑ j : Fin 4, (∑ i : Fin r, s i * v i j) ^ 2
        = ∑ j : Fin 4, ∑ i : Fin r, ∑ k : Fin r, s i * s k * (v i j * v k j) := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun k _ => by ring)
    _ = ∑ i : Fin r, ∑ j : Fin 4, ∑ k : Fin r, s i * s k * (v i j * v k j) := Finset.sum_comm
    _ = ∑ i : Fin r, ∑ k : Fin r, ∑ j : Fin 4, s i * s k * (v i j * v k j) := by
          refine Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ = ∑ i : Fin r, ∑ k : Fin r, s i * s k * ∑ j : Fin 4, v i j * v k j := by
          refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => ?_))
          rw [Finset.mul_sum]

private lemma normSq4_same_parity_sum {r : ℕ} (S : Finset (Fin r))
    (s : Fin r → ℝ) (v : Fin r → Fin 4 → ℝ) (p : ℝ)
    (hv : ∀ i ∈ S, FourCubeSign (v i))
    (hdist : ∀ i ∈ S, ∀ k ∈ S, i ≠ k → v i ≠ v k ∧ v i ≠ -v k)
    (hpar : ∀ i ∈ S, parity4 (v i) = p) :
    normSq4 (fun j => ∑ i ∈ S, s i * v i j) = 4 * ∑ i ∈ S, (s i) ^ 2 := by
  unfold normSq4
  calc
    ∑ j : Fin 4, (∑ i ∈ S, s i * v i j) ^ 2
        = ∑ j : Fin 4, ∑ i ∈ S, ∑ k ∈ S, s i * s k * (v i j * v k j) := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun k _ => by ring)
    _ = ∑ i ∈ S, ∑ j : Fin 4, ∑ k ∈ S, s i * s k * (v i j * v k j) := Finset.sum_comm
    _ = ∑ i ∈ S, ∑ k ∈ S, ∑ j : Fin 4, s i * s k * (v i j * v k j) := by
          refine Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ = ∑ i ∈ S, ∑ k ∈ S, s i * s k * dot4 (v i) (v k) := by
          refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => ?_))
          rw [← Finset.mul_sum]; rfl
    _ = ∑ i ∈ S, (s i) ^ 2 * 4 := by
          refine Finset.sum_congr rfl (fun i hi => ?_)
          rw [Finset.sum_eq_single i]
          · rw [fourCubeSign_dot_self (hv i hi)]; ring
          · intro k hk hki
            have hne := hdist i hi k hk hki.symm
            have hdot0 : dot4 (v i) (v k) = 0 :=
              (fourCube_parity_dot (hv i hi) (hv k hk) hne.1 hne.2).1
                (by rw [hpar i hi, hpar k hk])
            rw [hdot0]; ring
          · intro hni; exact absurd hi hni
    _ = 4 * ∑ i ∈ S, (s i) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => by ring)

/-- Corollary 1 (rank 1): `‖s₁ v₁‖² = 4 u` for `u = s₁²`. -/
theorem fourQubit_rank1_exact (s1 : ℝ) (v1 : Fin 4 → ℝ) (hv1 : FourCubeSign v1) :
    normSq4 (fun j => s1 * v1 j) = 4 * s1 ^ 2 := by
  unfold normSq4
  calc
    ∑ j : Fin 4, (s1 * v1 j) ^ 2 = ∑ j : Fin 4, s1 ^ 2 * (v1 j) ^ 2 := by
      refine Finset.sum_congr rfl (fun j _ => by ring)
    _ = ∑ j : Fin 4, s1 ^ 2 * 1 := by
      refine Finset.sum_congr rfl (fun j _ => by rw [fourCubeSign_sq hv1 j])
    _ = 4 * s1 ^ 2 := by simp

/-- Corollary 1 (rank 2): For antipodal-distinct `v₁, v₂ ∈ {-1, 1}⁴` and `s₁, s₂ ≥ 0`,
`‖s₁ v₁ + s₂ v₂‖² ≤ 6 (s₁² + s₂²)`, attained for every `u ∈ [0, 2]` by `(1,1,1,1)` and
`(1,1,1,-1)` with equal weights `√(u/2)`. -/
theorem fourQubit_rank2_upper_and_attained :
    (∀ (s1 s2 : ℝ) (v1 v2 : Fin 4 → ℝ),
      0 ≤ s1 → 0 ≤ s2 → FourCubeSign v1 → FourCubeSign v2 →
      v1 ≠ v2 → v1 ≠ -v2 →
      normSq4 (fun j => s1 * v1 j + s2 * v2 j) ≤ 6 * (s1 ^ 2 + s2 ^ 2)) ∧
    (∀ u : ℝ, 0 ≤ u →
      let s := Real.sqrt (u / 2)
      let v1 : Fin 4 → ℝ := ![1, 1, 1, 1]
      let v2 : Fin 4 → ℝ := ![1, 1, 1, -1]
      FourCubeSign v1 ∧ FourCubeSign v2 ∧ v1 ≠ v2 ∧ v1 ≠ -v2 ∧
        s ^ 2 + s ^ 2 = u ∧
        normSq4 (fun j => s * v1 j + s * v2 j) = 6 * u) := by
  constructor
  · intro s1 s2 v1 v2 hs1 hs2 hv1 hv2 hne hant
    have hdot_le : dot4 v1 v2 ≤ 2 := by
      have hd := fourCube_parity_dot hv1 hv2 hne hant
      rcases parity4_eq_one_or_neg_one hv1 with h1 | h1 <;>
        rcases parity4_eq_one_or_neg_one hv2 with h2 | h2
      · rw [hd.1 (by rw [h1, h2])]; norm_num
      · rcases hd.2 (by rw [h1, h2]; norm_num) with h | h <;> linarith
      · rcases hd.2 (by rw [h1, h2]) with h | h <;> linarith
      · rw [hd.1 (by rw [h1, h2])]; norm_num
    have hexp : normSq4 (fun j => s1 * v1 j + s2 * v2 j) =
        4 * (s1 ^ 2 + s2 ^ 2) + 2 * s1 * s2 * dot4 v1 v2 := by
      unfold normSq4 dot4
      have h1 := fourCubeSign_sq hv1
      have h2 := fourCubeSign_sq hv2
      simp only [Fin.sum_univ_four]
      have h10 := h1 0; have h11 := h1 1; have h12 := h1 2; have h13 := h1 3
      have h20 := h2 0; have h21 := h2 1; have h22 := h2 2; have h23 := h2 3
      nlinarith
    rw [hexp]
    have h12 : 0 ≤ s1 * s2 := mul_nonneg hs1 hs2
    have hprod : 2 * s1 * s2 * dot4 v1 v2 ≤ 4 * s1 * s2 := by nlinarith
    nlinarith [sq_nonneg (s1 - s2)]
  · intro u hu s v1 v2
    have hsq : s ^ 2 = u / 2 := Real.sq_sqrt (by linarith)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j; fin_cases j <;> simp [v1]
    · intro j; fin_cases j <;> simp [v2]
    · intro h
      have := congrFun h 3
      simp [v1, v2] at this
      linarith
    · intro h
      have := congrFun h 0
      simp [v1, v2] at this
      linarith
    · linarith
    · unfold normSq4
      simp [Fin.sum_univ_four, v1, v2]
      nlinarith

/-- Corollary 1 (rank 3): For three antipodal-distinct vertices `v_i ∈ {-1, 1}⁴` and
`s_i ∈ [0, 1]` with `u = ∑ s_i²`:
- `‖∑ s_i v_i‖² ≤ (4 + 2√2) u` on `0 ≤ u ≤ 2`,
- `‖∑ s_i v_i‖² ≤ 4u + 4√(2(u-1))` on `2 ≤ u ≤ 3`,
and both branches are attained by `(1,1,1,1), (1,1,1,-1), (1,1,-1,1)`. -/
theorem fourQubit_rank3_upper_and_attained :
    (∀ (s : Fin 3 → ℝ) (v : Fin 3 → Fin 4 → ℝ),
      (∀ i, 0 ≤ s i ∧ s i ≤ 1) →
      (∀ i, FourCubeSign (v i)) →
      (∀ i k, i ≠ k → v i ≠ v k ∧ v i ≠ -v k) →
      let u := ∑ i : Fin 3, (s i) ^ 2
      (u ≤ 2 → normSq4 (fun j => ∑ i : Fin 3, s i * v i j) ≤ (4 + 2 * Real.sqrt 2) * u) ∧
      (2 ≤ u → normSq4 (fun j => ∑ i : Fin 3, s i * v i j) ≤ 4 * u + 4 * Real.sqrt (2 * (u - 1)))) ∧
    (∀ u : ℝ, 0 ≤ u → u ≤ 3 →
      let v1 : Fin 4 → ℝ := ![1, 1, 1, 1]
      let v2 : Fin 4 → ℝ := ![1, 1, 1, -1]
      let v3 : Fin 4 → ℝ := ![1, 1, -1, 1]
      (u ≤ 2 →
        let a := Real.sqrt (u / 2)
        let b := Real.sqrt (u / 4)
        a ^ 2 + b ^ 2 + b ^ 2 = u ∧
          normSq4 (fun j => a * v1 j + b * v2 j + b * v3 j) = (4 + 2 * Real.sqrt 2) * u) ∧
      (2 ≤ u →
        let b := Real.sqrt ((u - 1) / 2)
        (1 : ℝ) ^ 2 + b ^ 2 + b ^ 2 = u ∧
          normSq4 (fun j => 1 * v1 j + b * v2 j + b * v3 j) = 4 * u + 4 * Real.sqrt (2 * (u - 1)))) := by
  constructor
  · intro s v hs hv hdist u
    -- Helper: given a 1-vs-2 split (a alone, b and c of opposite parity), bound norm²
    have hsplit : ∀ (a b c : Fin 3), a ≠ b → a ≠ c → b ≠ c →
        parity4 (v b) = parity4 (v c) → parity4 (v a) = -parity4 (v b) →
        (u ≤ 2 → normSq4 (fun j => ∑ i : Fin 3, s i * v i j) ≤ (4 + 2 * Real.sqrt 2) * u) ∧
        (2 ≤ u → normSq4 (fun j => ∑ i : Fin 3, s i * v i j) ≤ 4 * u + 4 * Real.sqrt (2 * (u - 1))) := by
      intro a b c hab hac hbc hbc_par ha_par
      have huniv : (Finset.univ : Finset (Fin 3)) = {a, b, c} := by
        symm
        refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
        have h1 : a ∉ ({b, c} : Finset (Fin 3)) := by simp [hab, hac]
        have h2 : b ∉ ({c} : Finset (Fin 3)) := by simp [hbc]
        rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
          Finset.card_singleton]
        simp
      have hu_eq : u = (s a) ^ 2 + (s b) ^ 2 + (s c) ^ 2 := by
        simp [u, huniv, Finset.sum_insert, hab, hac, hbc]; ring
      have hdot_bc : dot4 (v b) (v c) = 0 :=
        (fourCube_parity_dot (hv b) (hv c) (hdist b c hbc).1 (hdist b c hbc).2).1 hbc_par
      have hdot_ab : dot4 (v a) (v b) ≤ 2 := by
        rcases (fourCube_parity_dot (hv a) (hv b) (hdist a b hab).1 (hdist a b hab).2).2 ha_par
          with h | h <;> linarith
      have hdot_ac : dot4 (v a) (v c) ≤ 2 := by
        have hpar_ac : parity4 (v a) = -parity4 (v c) := by rw [ha_par, hbc_par]
        rcases (fourCube_parity_dot (hv a) (hv c) (hdist a c hac).1 (hdist a c hac).2).2 hpar_ac
          with h | h <;> linarith
      have hsum_eq : ∀ j : Fin 4, (∑ i : Fin 3, s i * v i j) =
          s a * v a j + s b * v b j + s c * v c j := by
        intro j
        rw [huniv, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
        · ring
        · simp [hbc]
        · simp [hab, hac]
      have hexp : normSq4 (fun j => ∑ i : Fin 3, s i * v i j) =
          4 * u + 2 * s a * (s b * dot4 (v a) (v b) + s c * dot4 (v a) (v c)) := by
        have h0 : normSq4 (fun j => ∑ i : Fin 3, s i * v i j) =
            normSq4 (fun j => s a * v a j + s b * v b j + s c * v c j) := by
          unfold normSq4
          refine Finset.sum_congr rfl (fun j _ => by dsimp only; rw [hsum_eq j])
        rw [h0]
        have hda := fourCubeSign_normSq (hv a)
        have hdb := fourCubeSign_normSq (hv b)
        have hdc := fourCubeSign_normSq (hv c)
        have hsplit_sum : normSq4 (fun j => s a * v a j + s b * v b j + s c * v c j) =
            (s a) ^ 2 * normSq4 (v a) + (s b) ^ 2 * normSq4 (v b) + (s c) ^ 2 * normSq4 (v c) +
            2 * s a * s b * dot4 (v a) (v b) + 2 * s a * s c * dot4 (v a) (v c) +
            2 * s b * s c * dot4 (v b) (v c) := by
          unfold normSq4 dot4
          simp only [Fin.sum_univ_four]
          ring
        rw [hsplit_sum, hda, hdb, hdc, hdot_bc, hu_eq]
        ring
      set z : ℝ := (s a) ^ 2
      have hz0 : 0 ≤ z := sq_nonneg (s a)
      have hz1 : z ≤ 1 := by nlinarith [(hs a).1, (hs a).2]
      have huz : 0 ≤ u - z := by
        have : u - z = (s b) ^ 2 + (s c) ^ 2 := by linarith
        rw [this]; positivity
      have hcross_le : 2 * s a * (s b * dot4 (v a) (v b) + s c * dot4 (v a) (v c)) ≤
          4 * Real.sqrt (2 * z * (u - z)) := by
        have hstep1 : 2 * s a * (s b * dot4 (v a) (v b) + s c * dot4 (v a) (v c)) ≤
            4 * s a * (s b + s c) := by
          have hsa0 := (hs a).1
          have hsb0 := (hs b).1
          have hsc0 := (hs c).1
          have hb_le : s b * dot4 (v a) (v b) ≤ 2 * s b := by nlinarith
          have hc_le : s c * dot4 (v a) (v c) ≤ 2 * s c := by nlinarith
          nlinarith
        have hstep2 : s a * (s b + s c) ≤ Real.sqrt (2 * z * (u - z)) := by
          have hnonneg : 0 ≤ s a * (s b + s c) := by
            have := (hs a).1; have := (hs b).1; have := (hs c).1; positivity
          rw [← Real.sqrt_sq hnonneg]
          apply Real.sqrt_le_sqrt
          have : u - z = (s b) ^ 2 + (s c) ^ 2 := by linarith
          rw [this]
          have : (s b + s c) ^ 2 ≤ 2 * ((s b) ^ 2 + (s c) ^ 2) := by
            nlinarith [sq_nonneg (s b - s c)]
          nlinarith [sq_nonneg (s a)]
        linarith
      constructor
      · intro hu2
        have hprod_le : 2 * z * (u - z) ≤ 2 * (u / 2) ^ 2 := by
          nlinarith [sq_nonneg (z - u / 2)]
        have hrt : Real.sqrt (2 * z * (u - z)) ≤ Real.sqrt 2 * (u / 2) := by
          have hu0 : 0 ≤ u := by linarith
          calc
            Real.sqrt (2 * z * (u - z)) ≤ Real.sqrt (2 * (u / 2) ^ 2) :=
              Real.sqrt_le_sqrt hprod_le
            _ = Real.sqrt 2 * Real.sqrt ((u / 2) ^ 2) :=
              Real.sqrt_mul (by norm_num) _
            _ = Real.sqrt 2 * (u / 2) := by rw [Real.sqrt_sq (by linarith)]
        linarith
      · intro hu2
        have hprod_le : 2 * z * (u - z) ≤ 2 * (u - 1) := by
          have : (1 - z) * (u - 1 - z) ≥ 0 := by nlinarith
          nlinarith
        have hrt : Real.sqrt (2 * z * (u - z)) ≤ Real.sqrt (2 * (u - 1)) :=
          Real.sqrt_le_sqrt hprod_le
        linarith
    -- Now case split on parities of v 0, v 1, v 2
    rcases parity4_eq_one_or_neg_one (hv 0) with hp0 | hp0 <;>
      rcases parity4_eq_one_or_neg_one (hv 1) with hp1 | hp1 <;>
      rcases parity4_eq_one_or_neg_one (hv 2) with hp2 | hp2
    · -- all +1: orthogonal, norm² = 4u
      have hnorm_eq : normSq4 (fun j => ∑ i : Fin 3, s i * v i j) = 4 * u := by
        simpa [u] using normSq4_same_parity_sum Finset.univ s v 1
          (fun i _ => hv i) (fun i _ k _ hik => hdist i k hik)
          (fun i _ => by fin_cases i <;> assumption)
      have hu0 : 0 ≤ u := Finset.sum_nonneg (fun i _ => sq_nonneg (s i))
      constructor
      · intro _; rw [hnorm_eq]; have : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2; nlinarith
      · intro _; rw [hnorm_eq]; have : 0 ≤ Real.sqrt (2 * (u - 1)) := Real.sqrt_nonneg _; linarith
    · exact hsplit 2 0 1 (by decide) (by decide) (by decide) (by rw [hp0, hp1]) (by rw [hp2, hp0])
    · exact hsplit 1 0 2 (by decide) (by decide) (by decide) (by rw [hp0, hp2]) (by rw [hp1, hp0])
    · exact hsplit 0 1 2 (by decide) (by decide) (by decide) (by rw [hp1, hp2]) (by rw [hp0, hp1]; norm_num)
    · exact hsplit 0 1 2 (by decide) (by decide) (by decide) (by rw [hp1, hp2]) (by rw [hp0, hp1])
    · exact hsplit 1 0 2 (by decide) (by decide) (by decide) (by rw [hp0, hp2]) (by rw [hp1, hp0]; norm_num)
    · exact hsplit 2 0 1 (by decide) (by decide) (by decide) (by rw [hp0, hp1]) (by rw [hp2, hp0]; norm_num)
    · -- all -1: orthogonal, norm² = 4u
      have hnorm_eq : normSq4 (fun j => ∑ i : Fin 3, s i * v i j) = 4 * u := by
        simpa [u] using normSq4_same_parity_sum Finset.univ s v (-1)
          (fun i _ => hv i) (fun i _ k _ hik => hdist i k hik)
          (fun i _ => by fin_cases i <;> assumption)
      have hu0 : 0 ≤ u := Finset.sum_nonneg (fun i _ => sq_nonneg (s i))
      constructor
      · intro _; rw [hnorm_eq]; have : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2; nlinarith
      · intro _; rw [hnorm_eq]; have : 0 ≤ Real.sqrt (2 * (u - 1)) := Real.sqrt_nonneg _; linarith
  · intro u hu0 hu3 v1 v2 v3
    constructor
    · intro _ a b
      have ha2 : a ^ 2 = u / 2 := Real.sq_sqrt (by linarith)
      have hb2 : b ^ 2 = u / 4 := Real.sq_sqrt (by linarith)
      have hab : a * b = Real.sqrt 2 * u / 4 := by
        have hmul : a * b = Real.sqrt (u / 2 * (u / 4)) :=
          (Real.sqrt_mul (by linarith) (u / 4)).symm
        rw [hmul]
        have hrew : u / 2 * (u / 4) = 2 * (u / 4) ^ 2 := by ring
        rw [hrew, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by linarith)]
        ring
      refine ⟨by linarith, ?_⟩
      unfold normSq4
      simp [Fin.sum_univ_four, v1, v2, v3]
      nlinarith [ha2, hb2, hab]
    · intro hu2 b
      have hb2 : b ^ 2 = (u - 1) / 2 := Real.sq_sqrt (by linarith)
      have h2b : 2 * b = Real.sqrt (2 * (u - 1)) := by
        have h4 : (2 : ℝ) = Real.sqrt 4 := by norm_num
        calc
          2 * b = Real.sqrt 4 * Real.sqrt ((u - 1) / 2) := by rw [← h4]
          _ = Real.sqrt (4 * ((u - 1) / 2)) := (Real.sqrt_mul (by norm_num) _).symm
          _ = Real.sqrt (2 * (u - 1)) := by ring_nf
      refine ⟨by linarith, ?_⟩
      have hgoal : normSq4 (fun j => 1 * v1 j + b * v2 j + b * v3 j) = 4 + 8 * b + 8 * b ^ 2 := by
        unfold normSq4
        simp [Fin.sum_univ_four, v1, v2, v3]
        ring
      rw [hgoal]
      nlinarith [hb2, h2b]

/-- All-rank four-qubit bound `‖∑ s_i v_i‖² ≤ 8 u` via even/odd parity splitting
(`‖E + O‖² ≤ 2 (‖E‖² + ‖O‖²) = 8 u`), plus Corollary 1 rank-4 attainment. -/
theorem fourQubit_parity_split_le_eight_u :
    (∀ {r : ℕ} (s : Fin r → ℝ) (v : Fin r → Fin 4 → ℝ),
      (∀ i, FourCubeSign (v i)) →
      (∀ i k, i ≠ k → v i ≠ v k ∧ v i ≠ -v k) →
      normSq4 (fun j => ∑ i : Fin r, s i * v i j) ≤ 8 * ∑ i : Fin r, (s i) ^ 2) ∧
    (∀ u : ℝ, 0 ≤ u →
      let s := Real.sqrt (u / 4)
      let v0 : Fin 4 → ℝ := ![1, 1, 1, 1]
      let v1 : Fin 4 → ℝ := ![1, 1, 1, -1]
      let v2 : Fin 4 → ℝ := ![1, 1, -1, 1]
      let v3 : Fin 4 → ℝ := ![1, 1, -1, -1]
      4 * s ^ 2 = u ∧
        normSq4 (fun j => s * v0 j + s * v1 j + s * v2 j + s * v3 j) = 8 * u) := by
  constructor
  · intro r s v hv hdist
    let Eset : Finset (Fin r) := Finset.univ.filter (fun i => parity4 (v i) = 1)
    let Oset : Finset (Fin r) := Finset.univ.filter (fun i => parity4 (v i) ≠ 1)
    have hOpar : ∀ i ∈ Oset, parity4 (v i) = -1 := by
      intro i hi
      have hne : parity4 (v i) ≠ 1 := (Finset.mem_filter.mp hi).2
      rcases parity4_eq_one_or_neg_one (hv i) with h | h
      · exact absurd h hne
      · exact h
    have hsum_split : ∀ j : Fin 4,
        (∑ i : Fin r, s i * v i j) =
          (∑ i ∈ Eset, s i * v i j) + (∑ i ∈ Oset, s i * v i j) := by
      intro j
      exact (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i => parity4 (v i) = 1) (fun i => s i * v i j)).symm
    have hu_split : (∑ i : Fin r, (s i) ^ 2) =
        (∑ i ∈ Eset, (s i) ^ 2) + (∑ i ∈ Oset, (s i) ^ 2) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i => parity4 (v i) = 1) (fun i => (s i) ^ 2)).symm
    have hE : normSq4 (fun j => ∑ i ∈ Eset, s i * v i j) = 4 * ∑ i ∈ Eset, (s i) ^ 2 :=
      normSq4_same_parity_sum Eset s v 1
        (fun i _ => hv i) (fun i _ k _ hik => hdist i k hik)
        (fun i hi => (Finset.mem_filter.mp hi).2)
    have hO : normSq4 (fun j => ∑ i ∈ Oset, s i * v i j) = 4 * ∑ i ∈ Oset, (s i) ^ 2 :=
      normSq4_same_parity_sum Oset s v (-1)
        (fun i _ => hv i) (fun i _ k _ hik => hdist i k hik) hOpar
    have htri : normSq4 (fun j => ∑ i : Fin r, s i * v i j) ≤
        2 * normSq4 (fun j => ∑ i ∈ Eset, s i * v i j) +
        2 * normSq4 (fun j => ∑ i ∈ Oset, s i * v i j) := by
      unfold normSq4
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun j _ => ?_)
      dsimp only
      rw [hsum_split j]
      nlinarith [sq_nonneg ((∑ i ∈ Eset, s i * v i j) - (∑ i ∈ Oset, s i * v i j))]
    linarith
  · intro u hu s v0 v1 v2 v3
    have hs2 : s ^ 2 = u / 4 := Real.sq_sqrt (by linarith)
    refine ⟨by linarith, ?_⟩
    unfold normSq4
    simp [Fin.sum_univ_four, v0, v1, v2, v3]
    nlinarith

/-- Any same-parity family of antipodal-distinct vertices in `{-1, 1}⁴` has at most 4 elements. -/
private lemma fourCube_same_parity_card_le_four {r : ℕ} (S : Finset (Fin r))
    (v : Fin r → Fin 4 → ℝ) (p : ℝ)
    (hv : ∀ i ∈ S, FourCubeSign (v i))
    (hdist : ∀ i ∈ S, ∀ k ∈ S, i ≠ k → v i ≠ v k ∧ v i ≠ -v k)
    (hpar : ∀ i ∈ S, parity4 (v i) = p) :
    S.card ≤ 4 := by
  let f : Fin r → Bool × Bool := fun i =>
    (decide (v i 0 * v i 1 = 1), decide (v i 0 * v i 2 = 1))
  have hinj : Set.InjOn f S := by
    intro i hi k hk hfk
    by_contra hik
    have hne := hdist i hi k hk hik
    have h1 : decide (v i 0 * v i 1 = 1) = decide (v k 0 * v k 1 = 1) :=
      congrArg Prod.fst hfk
    have h2 : decide (v i 0 * v i 2 = 1) = decide (v k 0 * v k 2 = 1) :=
      congrArg Prod.snd hfk
    have hm1 : v i 0 * v i 1 = v k 0 * v k 1 := by
      rcases hv i hi 0 with hi0 | hi0 <;> rcases hv i hi 1 with hi1 | hi1 <;>
        rcases hv k hk 0 with hk0 | hk0 <;> rcases hv k hk 1 with hk1 | hk1 <;>
        simp [hi0, hi1, hk0, hk1] at h1 ⊢ <;> linarith
    have hm2 : v i 0 * v i 2 = v k 0 * v k 2 := by
      rcases hv i hi 0 with hi0 | hi0 <;> rcases hv i hi 2 with hi2 | hi2 <;>
        rcases hv k hk 0 with hk0 | hk0 <;> rcases hv k hk 2 with hk2 | hk2 <;>
        simp [hi0, hi2, hk0, hk2] at h2 ⊢ <;> linarith
    have hp : parity4 (v i) = parity4 (v k) := by rw [hpar i hi, hpar k hk]
    have hm3 : v i 0 * v i 3 = v k 0 * v k 3 := by
      have hi02 : (v i 0) ^ 2 = 1 := fourCubeSign_sq (hv i hi) 0
      have hk02 : (v k 0) ^ 2 = 1 := fourCubeSign_sq (hv k hk) 0
      have hi12 : (v i 1) ^ 2 = 1 := fourCubeSign_sq (hv i hi) 1
      have hk12 : (v k 1) ^ 2 = 1 := fourCubeSign_sq (hv k hk) 1
      have hi22 : (v i 2) ^ 2 = 1 := fourCubeSign_sq (hv i hi) 2
      have hk22 : (v k 2) ^ 2 = 1 := fourCubeSign_sq (hv k hk) 2
      have hp' : v i 0 * v i 1 * v i 2 * v i 3 = v k 0 * v k 1 * v k 2 * v k 3 := hp
      have hleft : (v i 0 * v i 1) * (v i 0 * v i 2) * (v i 0 * v i 1 * v i 2 * v i 3) =
          v i 0 * v i 3 := by
        calc
          (v i 0 * v i 1) * (v i 0 * v i 2) * (v i 0 * v i 1 * v i 2 * v i 3)
              = (v i 0) ^ 2 * (v i 1) ^ 2 * (v i 2) ^ 2 * (v i 0 * v i 3) := by ring
          _ = v i 0 * v i 3 := by rw [hi02, hi12, hi22]; ring
      have hright : (v k 0 * v k 1) * (v k 0 * v k 2) * (v k 0 * v k 1 * v k 2 * v k 3) =
          v k 0 * v k 3 := by
        calc
          (v k 0 * v k 1) * (v k 0 * v k 2) * (v k 0 * v k 1 * v k 2 * v k 3)
              = (v k 0) ^ 2 * (v k 1) ^ 2 * (v k 2) ^ 2 * (v k 0 * v k 3) := by ring
          _ = v k 0 * v k 3 := by rw [hk02, hk12, hk22]; ring
      rw [← hleft, ← hright, hp', hm1, hm2]
    rcases hv i hi 0 with hi0 | hi0 <;> rcases hv k hk 0 with hk0 | hk0
    · apply hne.1; ext j; fin_cases j <;> dsimp only
      · change v i 0 = v k 0; linarith
      · change v i 1 = v k 1; rw [hi0, hk0] at hm1; linarith
      · change v i 2 = v k 2; rw [hi0, hk0] at hm2; linarith
      · change v i 3 = v k 3; rw [hi0, hk0] at hm3; linarith
    · apply hne.2; ext j; fin_cases j <;> dsimp only
      · change v i 0 = -v k 0; linarith
      · change v i 1 = -v k 1; rw [hi0, hk0] at hm1; linarith
      · change v i 2 = -v k 2; rw [hi0, hk0] at hm2; linarith
      · change v i 3 = -v k 3; rw [hi0, hk0] at hm3; linarith
    · apply hne.2; ext j; fin_cases j <;> dsimp only
      · change v i 0 = -v k 0; linarith
      · change v i 1 = -v k 1; rw [hi0, hk0] at hm1; linarith
      · change v i 2 = -v k 2; rw [hi0, hk0] at hm2; linarith
      · change v i 3 = -v k 3; rw [hi0, hk0] at hm3; linarith
    · apply hne.1; ext j; fin_cases j <;> dsimp only
      · change v i 0 = v k 0; linarith
      · change v i 1 = v k 1; rw [hi0, hk0] at hm1; linarith
      · change v i 2 = v k 2; rw [hi0, hk0] at hm2; linarith
      · change v i 3 = v k 3; rw [hi0, hk0] at hm3; linarith
  have hcard : (S.image f).card ≤ Fintype.card (Bool × Bool) := Finset.card_le_univ _
  rw [Finset.card_image_of_injOn hinj] at hcard
  simpa using hcard

/-- Bessel's inequality for a pairwise-orthogonal family of 4-cube vertices:
`∑_{b ∈ B} (u · v_b)² ≤ 4 ‖u‖²`. -/
private lemma fourCube_bessel {r : ℕ} (B : Finset (Fin r))
    (u : Fin 4 → ℝ) (v : Fin r → Fin 4 → ℝ) (p : ℝ)
    (hv : ∀ b ∈ B, FourCubeSign (v b))
    (hdist : ∀ b ∈ B, ∀ c ∈ B, b ≠ c → v b ≠ v c ∧ v b ≠ -v c)
    (hpar : ∀ b ∈ B, parity4 (v b) = p) :
    ∑ b ∈ B, (dot4 u (v b)) ^ 2 ≤ 4 * normSq4 u := by
  let coeff : Fin r → ℝ := fun b => dot4 u (v b) / 4
  have hnonneg : 0 ≤ normSq4 (fun j => u j - ∑ b ∈ B, coeff b * v b j) :=
    Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have hexp : normSq4 (fun j => u j - ∑ b ∈ B, coeff b * v b j) =
      normSq4 u - 2 * (∑ b ∈ B, coeff b * dot4 u (v b)) +
        normSq4 (fun j => ∑ b ∈ B, coeff b * v b j) := by
    unfold normSq4 dot4
    have h1 : ∑ j : Fin 4, (u j - ∑ b ∈ B, coeff b * v b j) ^ 2 =
        (∑ j : Fin 4, (u j) ^ 2) -
        2 * (∑ j : Fin 4, u j * ∑ b ∈ B, coeff b * v b j) +
        (∑ j : Fin 4, (∑ b ∈ B, coeff b * v b j) ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    have h2 : ∑ j : Fin 4, u j * ∑ b ∈ B, coeff b * v b j =
        ∑ b ∈ B, coeff b * ∑ j : Fin 4, u j * v b j := by
      calc
        ∑ j : Fin 4, u j * ∑ b ∈ B, coeff b * v b j
            = ∑ j : Fin 4, ∑ b ∈ B, coeff b * (u j * v b j) := by
              refine Finset.sum_congr rfl (fun j _ => ?_)
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun b _ => by ring)
        _ = ∑ b ∈ B, ∑ j : Fin 4, coeff b * (u j * v b j) := Finset.sum_comm
        _ = ∑ b ∈ B, coeff b * ∑ j : Fin 4, u j * v b j := by
              refine Finset.sum_congr rfl (fun b _ => (Finset.mul_sum _ _ _).symm)
    rw [h1, h2]
  have horth : normSq4 (fun j => ∑ b ∈ B, coeff b * v b j) = 4 * ∑ b ∈ B, (coeff b) ^ 2 :=
    normSq4_same_parity_sum B coeff v p hv hdist hpar
  have hcomb : -2 * (∑ b ∈ B, coeff b * dot4 u (v b)) + 4 * (∑ b ∈ B, (coeff b) ^ 2) =
      -(∑ b ∈ B, (dot4 u (v b)) ^ 2) / 4 := by
    have hterm : ∀ b ∈ B, -2 * (coeff b * dot4 u (v b)) + 4 * (coeff b) ^ 2 =
        -((dot4 u (v b)) ^ 2) / 4 := by
      intro b _
      simp only [coeff]
      ring
    calc
      -2 * (∑ b ∈ B, coeff b * dot4 u (v b)) + 4 * (∑ b ∈ B, (coeff b) ^ 2)
          = ∑ b ∈ B, (-2 * (coeff b * dot4 u (v b)) + 4 * (coeff b) ^ 2) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      _ = ∑ b ∈ B, (-((dot4 u (v b)) ^ 2) / 4) := Finset.sum_congr rfl hterm
      _ = -(∑ b ∈ B, (dot4 u (v b)) ^ 2) / 4 := by
            rw [← Finset.sum_div, Finset.sum_neg_distrib]
  linarith

/-- Conceptual Parseval cross-term bound: for opposite-parity sets `A, B ⊆ Fin 5` with
`A.card ∈ {1, 2}` and `B.card ≤ 4` (with `A.card = 2 → B.card ≤ 3`),
`∑_{a ∈ A} ∑_{b ∈ B} s_a s_b (v_a · v_b) ≤ 8`. -/
private lemma fourCube_rank5_cross_le_eight (A B : Finset (Fin 5))
    (s : Fin 5 → ℝ) (v : Fin 5 → Fin 4 → ℝ) (pA pB : ℝ)
    (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1)
    (hv : ∀ i, FourCubeSign (v i))
    (hdist : ∀ i k, i ≠ k → v i ≠ v k ∧ v i ≠ -v k)
    (hpA : ∀ a ∈ A, parity4 (v a) = pA)
    (hpB : ∀ b ∈ B, parity4 (v b) = pB)
    (hopp : pA = -pB)
    (hdisj : Disjoint A B)
    (hcase : (A.card = 1 ∧ B.card = 4) ∨ (A.card = 2 ∧ B.card = 3)) :
    ∑ a ∈ A, ∑ b ∈ B, s a * s b * dot4 (v a) (v b) ≤ 8 := by
  have hdot_pm2 : ∀ a ∈ A, ∀ b ∈ B, dot4 (v a) (v b) = 2 ∨ dot4 (v a) (v b) = -2 := by
    intro a ha b hb
    have hab : a ≠ b := fun heq => Finset.disjoint_left.mp hdisj ha (heq ▸ hb)
    exact (fourCube_parity_dot (hv a) (hv b) (hdist a b hab).1 (hdist a b hab).2).2
      (by rw [hpA a ha, hpB b hb, hopp])
  rcases hcase with ⟨hA1, hB4⟩ | ⟨hA2, _hB3⟩
  · -- Case (1, 4): direct triangle bound 1 * 4 * 2 = 8
    have hle : ∑ a ∈ A, ∑ b ∈ B, s a * s b * dot4 (v a) (v b) ≤
        ∑ _a ∈ A, ∑ _b ∈ B, (2 : ℝ) := by
      refine Finset.sum_le_sum (fun a ha => Finset.sum_le_sum (fun b hb => ?_))
      have hsa := hs a
      have hsb := hs b
      rcases hdot_pm2 a ha b hb with h | h <;> rw [h] <;> nlinarith
    have hconst : (∑ _a ∈ A, ∑ _b ∈ B, (2 : ℝ)) = 8 := by
      simp [hA1, hB4]
      norm_num
    linarith
  · -- Case (2, 3): Parseval on u± = v a1 ± v a2 against B
    obtain ⟨a1, a2, ha12, hAeq⟩ := Finset.card_eq_two.mp hA2
    have ha1 : a1 ∈ A := by rw [hAeq]; simp
    have ha2 : a2 ∈ A := by rw [hAeq]; simp
    let P : Fin 5 → ℝ := fun b => (dot4 (v a1) (v b) + dot4 (v a2) (v b)) / 4
    let M : Fin 5 → ℝ := fun b => (dot4 (v a1) (v b) - dot4 (v a2) (v b)) / 4
    have hP_abs_sq : ∀ b ∈ B, |P b| = (P b) ^ 2 := by
      intro b hb
      rcases hdot_pm2 a1 ha1 b hb with h1 | h1 <;>
        rcases hdot_pm2 a2 ha2 b hb with h2 | h2 <;>
        simp [P, h1, h2] <;> norm_num
    have hM_abs_sq : ∀ b ∈ B, |M b| = (M b) ^ 2 := by
      intro b hb
      rcases hdot_pm2 a1 ha1 b hb with h1 | h1 <;>
        rcases hdot_pm2 a2 ha2 b hb with h2 | h2 <;>
        simp [M, h1, h2] <;> norm_num
    have hdot_a1a2 : dot4 (v a1) (v a2) = 0 :=
      (fourCube_parity_dot (hv a1) (hv a2) (hdist a1 a2 ha12).1 (hdist a1 a2 ha12).2).1
        (by rw [hpA a1 ha1, hpA a2 ha2])
    let up : Fin 4 → ℝ := fun j => v a1 j + v a2 j
    let um : Fin 4 → ℝ := fun j => v a1 j - v a2 j
    have hup_norm : normSq4 up = 8 := by
      unfold normSq4 up
      have h1 := fourCubeSign_sq (hv a1)
      have h2 := fourCubeSign_sq (hv a2)
      simp only [dot4, Fin.sum_univ_four] at hdot_a1a2 ⊢
      have h10 := h1 0; have h11 := h1 1; have h12 := h1 2; have h13 := h1 3
      have h20 := h2 0; have h21 := h2 1; have h22 := h2 2; have h23 := h2 3
      nlinarith
    have hum_norm : normSq4 um = 8 := by
      unfold normSq4 um
      have h1 := fourCubeSign_sq (hv a1)
      have h2 := fourCubeSign_sq (hv a2)
      simp only [dot4, Fin.sum_univ_four] at hdot_a1a2 ⊢
      have h10 := h1 0; have h11 := h1 1; have h12 := h1 2; have h13 := h1 3
      have h20 := h2 0; have h21 := h2 1; have h22 := h2 2; have h23 := h2 3
      nlinarith
    have hup_dot : ∀ b : Fin 5, dot4 up (v b) = 4 * P b := by
      intro b
      simp [dot4, up, P, Fin.sum_univ_four]; ring
    have hum_dot : ∀ b : Fin 5, dot4 um (v b) = 4 * M b := by
      intro b
      simp [dot4, um, M, Fin.sum_univ_four]; ring
    have hP_sum_le : ∑ b ∈ B, (P b) ^ 2 ≤ 2 := by
      have hbes := fourCube_bessel B up v pB (fun b _ => hv b)
        (fun b _ c _ hbc => hdist b c hbc) hpB
      rw [hup_norm] at hbes
      have hrew : ∑ b ∈ B, (dot4 up (v b)) ^ 2 = 16 * ∑ b ∈ B, (P b) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun b _ => by rw [hup_dot b]; ring)
      linarith
    have hM_sum_le : ∑ b ∈ B, (M b) ^ 2 ≤ 2 := by
      have hbes := fourCube_bessel B um v pB (fun b _ => hv b)
        (fun b _ c _ hbc => hdist b c hbc) hpB
      rw [hum_norm] at hbes
      have hrew : ∑ b ∈ B, (dot4 um (v b)) ^ 2 = 16 * ∑ b ∈ B, (M b) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun b _ => by rw [hum_dot b]; ring)
      linarith
    have hSP : |∑ b ∈ B, s b * P b| ≤ 2 := by
      calc
        |∑ b ∈ B, s b * P b| ≤ ∑ b ∈ B, |s b * P b| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ b ∈ B, |P b| := by
            refine Finset.sum_le_sum (fun b _ => ?_)
            rw [abs_mul, abs_of_nonneg (hs b).1]
            have hpb : 0 ≤ |P b| := abs_nonneg _
            nlinarith [(hs b).2]
        _ = ∑ b ∈ B, (P b) ^ 2 := Finset.sum_congr rfl hP_abs_sq
        _ ≤ 2 := hP_sum_le
    have hSM : |∑ b ∈ B, s b * M b| ≤ 2 := by
      calc
        |∑ b ∈ B, s b * M b| ≤ ∑ b ∈ B, |s b * M b| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ b ∈ B, |M b| := by
            refine Finset.sum_le_sum (fun b _ => ?_)
            rw [abs_mul, abs_of_nonneg (hs b).1]
            have hmb : 0 ≤ |M b| := abs_nonneg _
            nlinarith [(hs b).2]
        _ = ∑ b ∈ B, (M b) ^ 2 := Finset.sum_congr rfl hM_abs_sq
        _ ≤ 2 := hM_sum_le
    have hid : ∑ a ∈ A, ∑ b ∈ B, s a * s b * dot4 (v a) (v b) =
        2 * (s a1 + s a2) * (∑ b ∈ B, s b * P b) +
        2 * (s a1 - s a2) * (∑ b ∈ B, s b * M b) := by
      rw [hAeq, Finset.sum_pair ha12, ← Finset.sum_add_distrib,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      simp only [P, M]; ring
    rw [hid]
    have h1 : 2 * (s a1 + s a2) * (∑ b ∈ B, s b * P b) ≤ 4 * |s a1 + s a2| := by
      have habs : |(2 * (s a1 + s a2)) * (∑ b ∈ B, s b * P b)| ≤ 4 * |s a1 + s a2| := by
        rw [abs_mul, abs_mul]
        have h2 : |(2 : ℝ)| = 2 := by norm_num
        rw [h2]
        nlinarith [abs_nonneg (s a1 + s a2), hSP]
      exact (le_abs_self _).trans habs
    have h2 : 2 * (s a1 - s a2) * (∑ b ∈ B, s b * M b) ≤ 4 * |s a1 - s a2| := by
      have habs : |(2 * (s a1 - s a2)) * (∑ b ∈ B, s b * M b)| ≤ 4 * |s a1 - s a2| := by
        rw [abs_mul, abs_mul]
        have h2 : |(2 : ℝ)| = 2 := by norm_num
        rw [h2]
        nlinarith [abs_nonneg (s a1 - s a2), hSM]
      exact (le_abs_self _).trans habs
    have hsum_abs : |s a1 + s a2| + |s a1 - s a2| ≤ 2 := by
      have h10 := (hs a1).1; have h11 := (hs a1).2
      have h20 := (hs a2).1; have h21 := (hs a2).2
      rw [abs_of_nonneg (by linarith)]
      rcases le_total (s a1) (s a2) with h | h
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
    linarith

/-- Corollary 1 (rank 5): For any five antipodal-distinct vertices `v_i ∈ {-1, 1}⁴` and
`s_i ∈ [0, 1]` with `u = ∑ s_i²`:
`‖∑ s_i v_i‖² ≤ min(8 u, 16 + 4 u)`,
and both branches are attained (`0 ≤ u ≤ 4` by four equal-weight vertices + zero fifth weight;
`4 ≤ u ≤ 5` by four unit-weight vertices `(1,1,±1,±1)` plus `(1,-1,1,1)` with weight `√(u-4)`). -/
theorem fourQubit_rank5_upper_and_attained :
    (∀ (s : Fin 5 → ℝ) (v : Fin 5 → Fin 4 → ℝ),
      (∀ i, 0 ≤ s i ∧ s i ≤ 1) →
      (∀ i, FourCubeSign (v i)) →
      (∀ i k, i ≠ k → v i ≠ v k ∧ v i ≠ -v k) →
      let u := ∑ i : Fin 5, (s i) ^ 2
      normSq4 (fun j => ∑ i : Fin 5, s i * v i j) ≤ min (8 * u) (16 + 4 * u)) ∧
    (∀ u : ℝ, 4 ≤ u → u ≤ 5 →
      let s5 := Real.sqrt (u - 4)
      let v0 : Fin 4 → ℝ := ![1, 1, 1, 1]
      let v1 : Fin 4 → ℝ := ![1, 1, 1, -1]
      let v2 : Fin 4 → ℝ := ![1, 1, -1, 1]
      let v3 : Fin 4 → ℝ := ![1, 1, -1, -1]
      let v4 : Fin 4 → ℝ := ![1, -1, 1, 1]
      4 + s5 ^ 2 = u ∧
        normSq4 (fun j => v0 j + v1 j + v2 j + v3 j + s5 * v4 j) = 16 + 4 * u) := by
  constructor
  · intro s v hs hv hdist u
    refine le_min (fourQubit_parity_split_le_eight_u.1 s v hv hdist) ?_
    let Eset : Finset (Fin 5) := Finset.univ.filter (fun i => parity4 (v i) = 1)
    let Oset : Finset (Fin 5) := Finset.univ.filter (fun i => parity4 (v i) ≠ 1)
    have hOpar : ∀ i ∈ Oset, parity4 (v i) = -1 := by
      intro i hi
      rcases parity4_eq_one_or_neg_one (hv i) with h | h
      · exact absurd h (Finset.mem_filter.mp hi).2
      · exact h
    have hEcard : Eset.card ≤ 4 :=
      fourCube_same_parity_card_le_four Eset v 1 (fun i _ => hv i)
        (fun i _ k _ hik => hdist i k hik) (fun i hi => (Finset.mem_filter.mp hi).2)
    have hOcard : Oset.card ≤ 4 :=
      fourCube_same_parity_card_le_four Oset v (-1) (fun i _ => hv i)
        (fun i _ k _ hik => hdist i k hik) hOpar
    have hEOsum : Eset.card + Oset.card = 5 := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 5)))
        (p := fun i => parity4 (v i) = 1)
      simpa [Eset, Oset] using this
    have hdisj : Disjoint Eset Oset :=
      Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
    have hsum_split : ∀ j : Fin 4,
        (∑ i : Fin 5, s i * v i j) =
          (∑ i ∈ Eset, s i * v i j) + (∑ i ∈ Oset, s i * v i j) := by
      intro j
      exact (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i => parity4 (v i) = 1) (fun i => s i * v i j)).symm
    have hu_split : u = (∑ i ∈ Eset, (s i) ^ 2) + (∑ i ∈ Oset, (s i) ^ 2) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i => parity4 (v i) = 1) (fun i => (s i) ^ 2)).symm
    have hE : normSq4 (fun j => ∑ i ∈ Eset, s i * v i j) = 4 * ∑ i ∈ Eset, (s i) ^ 2 :=
      normSq4_same_parity_sum Eset s v 1 (fun i _ => hv i)
        (fun i _ k _ hik => hdist i k hik) (fun i hi => (Finset.mem_filter.mp hi).2)
    have hO : normSq4 (fun j => ∑ i ∈ Oset, s i * v i j) = 4 * ∑ i ∈ Oset, (s i) ^ 2 :=
      normSq4_same_parity_sum Oset s v (-1) (fun i _ => hv i)
        (fun i _ k _ hik => hdist i k hik) hOpar
    have hexp : normSq4 (fun j => ∑ i : Fin 5, s i * v i j) =
        4 * u + 2 * (∑ a ∈ Eset, ∑ b ∈ Oset, s a * s b * dot4 (v a) (v b)) := by
      have hsq : normSq4 (fun j => ∑ i : Fin 5, s i * v i j) =
          normSq4 (fun j => ∑ i ∈ Eset, s i * v i j) +
          normSq4 (fun j => ∑ i ∈ Oset, s i * v i j) +
          2 * (∑ j : Fin 4, (∑ a ∈ Eset, s a * v a j) * (∑ b ∈ Oset, s b * v b j)) := by
        unfold normSq4
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        dsimp only
        rw [hsum_split j]; ring
      have hcross_eq : ∑ j : Fin 4, (∑ a ∈ Eset, s a * v a j) * (∑ b ∈ Oset, s b * v b j) =
          ∑ a ∈ Eset, ∑ b ∈ Oset, s a * s b * dot4 (v a) (v b) := by
        calc
          ∑ j : Fin 4, (∑ a ∈ Eset, s a * v a j) * (∑ b ∈ Oset, s b * v b j)
              = ∑ j : Fin 4, ∑ a ∈ Eset, ∑ b ∈ Oset, s a * s b * (v a j * v b j) := by
                refine Finset.sum_congr rfl (fun j _ => ?_)
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl (fun a _ => ?_)
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun b _ => by ring)
          _ = ∑ a ∈ Eset, ∑ j : Fin 4, ∑ b ∈ Oset, s a * s b * (v a j * v b j) := Finset.sum_comm
          _ = ∑ a ∈ Eset, ∑ b ∈ Oset, ∑ j : Fin 4, s a * s b * (v a j * v b j) := by
                refine Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
          _ = ∑ a ∈ Eset, ∑ b ∈ Oset, s a * s b * dot4 (v a) (v b) := by
                refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
                rw [← Finset.mul_sum]; rfl
      rw [hsq, hE, hO, hcross_eq, hu_split]; ring
    have hcross_le : ∑ a ∈ Eset, ∑ b ∈ Oset, s a * s b * dot4 (v a) (v b) ≤ 8 := by
      have hcases : (Eset.card = 1 ∧ Oset.card = 4) ∨ (Eset.card = 2 ∧ Oset.card = 3) ∨
          (Oset.card = 1 ∧ Eset.card = 4) ∨ (Oset.card = 2 ∧ Eset.card = 3) := by omega
      rcases hcases with h | h | h | h
      · exact fourCube_rank5_cross_le_eight Eset Oset s v 1 (-1) hs hv hdist
          (fun i hi => (Finset.mem_filter.mp hi).2) hOpar (by norm_num) hdisj (Or.inl h)
      · exact fourCube_rank5_cross_le_eight Eset Oset s v 1 (-1) hs hv hdist
          (fun i hi => (Finset.mem_filter.mp hi).2) hOpar (by norm_num) hdisj (Or.inr h)
      · have hcomm : ∑ a ∈ Eset, ∑ b ∈ Oset, s a * s b * dot4 (v a) (v b) =
            ∑ b ∈ Oset, ∑ a ∈ Eset, s b * s a * dot4 (v b) (v a) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun a _ => ?_))
          have hdsym : dot4 (v a) (v b) = dot4 (v b) (v a) := by
            unfold dot4; refine Finset.sum_congr rfl (fun j _ => mul_comm _ _)
          rw [hdsym]; ring
        rw [hcomm]
        exact fourCube_rank5_cross_le_eight Oset Eset s v (-1) 1 hs hv hdist
          hOpar (fun i hi => (Finset.mem_filter.mp hi).2) (by norm_num) hdisj.symm (Or.inl h)
      · have hcomm : ∑ a ∈ Eset, ∑ b ∈ Oset, s a * s b * dot4 (v a) (v b) =
            ∑ b ∈ Oset, ∑ a ∈ Eset, s b * s a * dot4 (v b) (v a) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun a _ => ?_))
          have hdsym : dot4 (v a) (v b) = dot4 (v b) (v a) := by
            unfold dot4; refine Finset.sum_congr rfl (fun j _ => mul_comm _ _)
          rw [hdsym]; ring
        rw [hcomm]
        exact fourCube_rank5_cross_le_eight Oset Eset s v (-1) 1 hs hv hdist
          hOpar (fun i hi => (Finset.mem_filter.mp hi).2) (by norm_num) hdisj.symm (Or.inr h)
    linarith
  · intro u hu4 _hu5 s5 v0 v1 v2 v3 v4
    have hs5 : s5 ^ 2 = u - 4 := Real.sq_sqrt (by linarith)
    refine ⟨by linarith, ?_⟩
    unfold normSq4
    simp [Fin.sum_univ_four, v0, v1, v2, v3, v4]
    nlinarith

/-- Rank-five Bell endpoint interiority: For `f > 0` with `f⁴ = 5/16`,
`0.74767439 < f < 0.74767440`, and the target odd sectors `A₁* = 320 f³ (1-f)`,
`A₃* = 320 f (1-f)³`, `O* = A₁* + A₃*` satisfy `0 < A₁*`, `0 < A₃*`, `O* < 40`, and
`A₁* - A₃* < 32` (strictly inside the attainable rank-5 region). -/
theorem fourQubit_rank5_endpoint_interior (f : ℝ) (hf0 : 0 < f) (hf4 : f ^ 4 = 5 / 16) :
    (74767439 / 100000000 : ℝ) < f ∧ f < (74767440 / 100000000 : ℝ) ∧
      let A1 := 320 * f ^ 3 * (1 - f)
      let A3 := 320 * f * (1 - f) ^ 3
      0 < A1 ∧ 0 < A3 ∧ A1 + A3 < 40 ∧ A1 - A3 < 32 := by
  have hlo : (74767439 / 100000000 : ℝ) < f := by
    by_contra hle
    push Not at hle
    have h4 : f ^ 4 ≤ (74767439 / 100000000 : ℝ) ^ 4 :=
      pow_le_pow_left₀ hf0.le hle 4
    norm_num [hf4] at h4
  have hhi : f < (74767440 / 100000000 : ℝ) := by
    by_contra hge
    push Not at hge
    have h4 : (74767440 / 100000000 : ℝ) ^ 4 ≤ f ^ 4 :=
      pow_le_pow_left₀ (by norm_num) hge 4
    norm_num [hf4] at h4
  refine ⟨hlo, hhi, ?_⟩
  intro A1 A3
  have hf1 : 0 < 1 - f := by linarith
  have h1m_lo : (1 - 74767440 / 100000000 : ℝ) < 1 - f := by linarith
  have h1m_hi : 1 - f < (1 - 74767439 / 100000000 : ℝ) := by linarith
  have hf3_hi : f ^ 3 < (74767440 / 100000000 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ hhi hf0.le (by norm_num)
  have hf3_lo : (74767439 / 100000000 : ℝ) ^ 3 < f ^ 3 :=
    pow_lt_pow_left₀ hlo (by norm_num) (by norm_num)
  have h1m3_hi : (1 - f) ^ 3 < (1 - 74767439 / 100000000 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ h1m_hi hf1.le (by norm_num)
  have h1m3_lo : (1 - 74767440 / 100000000 : ℝ) ^ 3 < (1 - f) ^ 3 :=
    pow_lt_pow_left₀ h1m_lo (by norm_num) (by norm_num)
  have hA1_hi : A1 < 320 * (74767440 / 100000000 : ℝ) ^ 3 * (1 - 74767439 / 100000000) := by
    dsimp only [A1]
    have hmul : f ^ 3 * (1 - f) <
        (74767440 / 100000000 : ℝ) ^ 3 * (1 - 74767439 / 100000000) :=
      mul_lt_mul'' hf3_hi h1m_hi (pow_nonneg hf0.le 3) hf1.le
    linarith
  have hA3_hi : A3 < 320 * (74767440 / 100000000 : ℝ) * (1 - 74767439 / 100000000) ^ 3 := by
    dsimp only [A3]
    have hmul : f * (1 - f) ^ 3 <
        (74767440 / 100000000 : ℝ) * (1 - 74767439 / 100000000) ^ 3 :=
      mul_lt_mul'' hhi h1m3_hi hf0.le (pow_nonneg hf1.le 3)
    linarith
  have hA3_lo : 320 * (74767439 / 100000000 : ℝ) * (1 - 74767440 / 100000000) ^ 3 < A3 := by
    dsimp only [A3]
    have hmul : (74767439 / 100000000 : ℝ) * (1 - 74767440 / 100000000) ^ 3 <
        f * (1 - f) ^ 3 :=
      mul_lt_mul'' hlo h1m3_lo (by norm_num) (by norm_num)
    linarith
  refine ⟨by positivity, by positivity, ?_, ?_⟩
  · have hnum : 320 * (74767440 / 100000000 : ℝ) ^ 3 * (1 - 74767439 / 100000000) +
        320 * (74767440 / 100000000 : ℝ) * (1 - 74767439 / 100000000) ^ 3 < 40 := by norm_num
    linarith
  · have hnum : 320 * (74767440 / 100000000 : ℝ) ^ 3 * (1 - 74767439 / 100000000) -
        320 * (74767439 / 100000000 : ℝ) * (1 - 74767440 / 100000000) ^ 3 < 32 := by norm_num
    linarith

/-! ## Section 3: Sharp parity-coherence obstruction for odd rank (Theorem 2) -/

/-- Concave box-slice lemma: for any `x : Fin n → [0, 1]` and `h : ℤ` with
`h ≤ ∑ x_i ≤ h + 1`, `((∑ x_i) - h) * (h + 1 - ∑ x_i) ≤ ∑ x_i (1 - x_i)`. -/
private lemma concave_box_slice_aux {n : ℕ} (k : ℕ) :
    ∀ (x : Fin n → ℝ) (h : ℤ),
      (∀ i, 0 ≤ x i ∧ x i ≤ 1) →
      (h : ℝ) ≤ ∑ i : Fin n, x i →
      ∑ i : Fin n, x i ≤ (h : ℝ) + 1 →
      (Finset.univ.filter (fun i : Fin n => 0 < x i ∧ x i < 1)).card ≤ k →
      ((∑ i : Fin n, x i) - (h : ℝ)) * ((h : ℝ) + 1 - ∑ i : Fin n, x i) ≤
        ∑ i : Fin n, x i * (1 - x i) := by
  induction k with
  | zero =>
    intro x h hx hlo hhi hcard
    have h01 : ∀ i : Fin n, x i = 0 ∨ x i = 1 := by
      intro i
      have hnot : ¬ (0 < x i ∧ x i < 1) := by
        intro hmem
        have hpos : 0 < (Finset.univ.filter (fun i : Fin n => 0 < x i ∧ x i < 1)).card :=
          Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmem⟩⟩
        omega
      rcases eq_or_lt_of_le (hx i).1 with h0 | h0
      · exact Or.inl h0.symm
      · rcases eq_or_lt_of_le (hx i).2 with h1 | h1
        · exact Or.inr h1
        · exact absurd ⟨h0, h1⟩ hnot
    let m : ℕ := (Finset.univ.filter (fun i : Fin n => x i = 1)).card
    have hsum_eq : ∑ i : Fin n, x i = (m : ℝ) := by
      have : ∑ i : Fin n, x i = ∑ i ∈ Finset.univ.filter (fun i : Fin n => x i = 1), (1 : ℝ) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => x i = 1) x]
        have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => x i = 1), x i =
            ∑ _i ∈ Finset.univ.filter (fun i : Fin n => x i = 1), (1 : ℝ) :=
          Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2)
        have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ (x i = 1)), x i = 0 := by
          refine Finset.sum_eq_zero (fun i hi => ?_)
          rcases h01 i with h0 | h1'
          · exact h0
          · exact absurd h1' (Finset.mem_filter.mp hi).2
        rw [h1, h2, add_zero]
      rw [this, Finset.sum_const]
      simp [m]
    have hle_int : h ≤ (m : ℤ) := by
      have hr : (h : ℝ) ≤ ((m : ℤ) : ℝ) := by push_cast; linarith [hlo, hsum_eq]
      exact_mod_cast hr
    have hge_int : (m : ℤ) ≤ h + 1 := by
      have hr : ((m : ℤ) : ℝ) ≤ ((h + 1 : ℤ) : ℝ) := by push_cast; linarith [hhi, hsum_eq]
      exact_mod_cast hr
    have hzero : ((∑ i : Fin n, x i) - (h : ℝ)) * ((h : ℝ) + 1 - ∑ i : Fin n, x i) = 0 := by
      have hcases : (m : ℤ) = h ∨ (m : ℤ) = h + 1 := by omega
      rcases hcases with hm | hm
      · have hmr : (m : ℝ) = (h : ℝ) := by exact_mod_cast hm
        rw [hsum_eq, hmr]; ring
      · have hmr : (m : ℝ) = (h : ℝ) + 1 := by exact_mod_cast hm
        rw [hsum_eq, hmr]; ring
    rw [hzero]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hx i).1 (by linarith [(hx i).2]))
  | succ k ih =>
    intro x h hx hlo hhi hcard
    set F := Finset.univ.filter (fun i : Fin n => 0 < x i ∧ x i < 1)
    by_cases hle1 : F.card ≤ 1
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
      · exact ih x h hx hlo hhi (by rw [show Finset.univ.filter (fun i : Fin n => 0 < x i ∧ x i < 1) = F from rfl, h0]; exact Nat.zero_le k)
      · obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h1
        have hj_mem : 0 < x j ∧ x j < 1 := by
          have : j ∈ F := by rw [hj]; simp
          exact (Finset.mem_filter.mp this).2
        have hother : ∀ i : Fin n, i ≠ j → x i = 0 ∨ x i = 1 := by
          intro i hij
          have hnot : i ∉ F := by rw [hj]; simp [hij]
          have hnot' : ¬ (0 < x i ∧ x i < 1) := by
            intro hm; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hm⟩)
          rcases eq_or_lt_of_le (hx i).1 with h0' | h0'
          · exact Or.inl h0'.symm
          · rcases eq_or_lt_of_le (hx i).2 with h1' | h1'
            · exact Or.inr h1'
            · exact absurd ⟨h0', h1'⟩ hnot'
        let S1 := (Finset.univ.erase j).filter (fun i : Fin n => x i = 1)
        let m : ℕ := S1.card
        have hsum_eq : ∑ i : Fin n, x i = (m : ℝ) + x j := by
          rw [← Finset.add_sum_erase Finset.univ x (Finset.mem_univ j)]
          have herase : ∑ i ∈ Finset.univ.erase j, x i = (m : ℝ) := by
            rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase j) (fun i => x i = 1) x]
            have ha : ∑ i ∈ S1, x i = ∑ _i ∈ S1, (1 : ℝ) :=
              Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2)
            have hb : ∑ i ∈ (Finset.univ.erase j).filter (fun i => ¬ (x i = 1)), x i = 0 := by
              refine Finset.sum_eq_zero (fun i hi => ?_)
              have hij : i ≠ j := (Finset.mem_erase.mp (Finset.mem_filter.mp hi).1).1
              rcases hother i hij with h0' | h1'
              · exact h0'
              · exact absurd h1' (Finset.mem_filter.mp hi).2
            rw [ha, hb, add_zero, Finset.sum_const]
            simp [m]
          rw [herase]; ring
        have hlt1 : h < (m : ℤ) + 1 := by
          have hr : (h : ℝ) < (((m : ℤ) + 1 : ℤ) : ℝ) := by push_cast; linarith [hlo, hsum_eq, hj_mem.2]
          exact_mod_cast hr
        have hlt2 : (m : ℤ) < h + 1 := by
          have hr : ((m : ℤ) : ℝ) < ((h + 1 : ℤ) : ℝ) := by push_cast; linarith [hhi, hsum_eq, hj_mem.1]
          exact_mod_cast hr
        have hm_eq : (m : ℝ) = (h : ℝ) := by
          have : (m : ℤ) = h := by omega
          exact_mod_cast this
        have hconc_eq : ∑ i : Fin n, x i * (1 - x i) = x j * (1 - x j) := by
          rw [← Finset.add_sum_erase Finset.univ (fun i => x i * (1 - x i)) (Finset.mem_univ j)]
          have hz : ∑ i ∈ Finset.univ.erase j, x i * (1 - x i) = 0 := by
            refine Finset.sum_eq_zero (fun i hi => ?_)
            rcases hother i (Finset.mem_erase.mp hi).1 with h0' | h1'
            · rw [h0']; ring
            · rw [h1']; ring
          rw [hz, add_zero]
        rw [hsum_eq, hm_eq, hconc_eq]
        linarith
    · -- F.card ≥ 2: pick a ≠ b in F and push one to {0, 1}
      have hgt1 : 1 < F.card := by omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt1
      have ha_mem : 0 < x a ∧ x a < 1 := (Finset.mem_filter.mp ha).2
      have hb_mem : 0 < x b ∧ x b < 1 := (Finset.mem_filter.mp hb).2
      by_cases hsum_ab : x a + x b ≤ 1
      · let x' : Fin n → ℝ := fun i =>
          if i = a then x a + x b else if i = b then 0 else x i
        have hx' : ∀ i, 0 ≤ x' i ∧ x' i ≤ 1 := by
          intro i
          by_cases hia : i = a
          · subst hia; simp [x']; exact ⟨by linarith, hsum_ab⟩
          · by_cases hib : i = b
            · subst hib; simp [x', hab.symm]
            · simp [x', hia, hib]; exact hx i
        have hsum' : ∑ i : Fin n, x' i = ∑ i : Fin n, x i := by
          have ha_er := Finset.add_sum_erase Finset.univ x' (Finset.mem_univ a)
          have hb_er := Finset.add_sum_erase (Finset.univ.erase a) x'
            (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)
          have ha_er0 := Finset.add_sum_erase Finset.univ x (Finset.mem_univ a)
          have hb_er0 := Finset.add_sum_erase (Finset.univ.erase a) x
            (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)
          have hrest : ∑ i ∈ (Finset.univ.erase a).erase b, x' i =
              ∑ i ∈ (Finset.univ.erase a).erase b, x i := by
            refine Finset.sum_congr rfl (fun i hi => ?_)
            have hib : i ≠ b := (Finset.mem_erase.mp hi).1
            have hia : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
            simp [x', hia, hib]
          have hxa' : x' a = x a + x b := by simp [x']
          have hxb' : x' b = 0 := by simp [x', hab.symm]
          linarith
        have hconc' : ∑ i : Fin n, x' i * (1 - x' i) ≤ ∑ i : Fin n, x i * (1 - x i) := by
          have ha_er := Finset.add_sum_erase Finset.univ (fun i => x' i * (1 - x' i)) (Finset.mem_univ a)
          have hb_er := Finset.add_sum_erase (Finset.univ.erase a) (fun i => x' i * (1 - x' i))
            (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)
          have ha_er0 := Finset.add_sum_erase Finset.univ (fun i => x i * (1 - x i)) (Finset.mem_univ a)
          have hb_er0 := Finset.add_sum_erase (Finset.univ.erase a) (fun i => x i * (1 - x i))
            (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)
          have hrest : ∑ i ∈ (Finset.univ.erase a).erase b, x' i * (1 - x' i) =
              ∑ i ∈ (Finset.univ.erase a).erase b, x i * (1 - x i) := by
            refine Finset.sum_congr rfl (fun i hi => ?_)
            have hib : i ≠ b := (Finset.mem_erase.mp hi).1
            have hia : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
            simp [x', hia, hib]
          have hxa' : x' a = x a + x b := by simp [x']
          have hxb' : x' b = 0 := by simp [x', hab.symm]
          nlinarith [ha_mem.1, hb_mem.1]
        have hF'_ssub : Finset.univ.filter (fun i : Fin n => 0 < x' i ∧ x' i < 1) ⊂ F := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨?_, ?_⟩
          · intro i hi
            have hhi := (Finset.mem_filter.mp hi).2
            by_cases hia : i = a
            · subst hia; exact ha
            · by_cases hib : i = b
              · subst hib; simp [x', hab.symm] at hhi
              · simp [x', hia, hib] at hhi
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hhi⟩
          · intro heq
            have : b ∈ Finset.univ.filter (fun i : Fin n => 0 < x' i ∧ x' i < 1) := by
              rw [heq]; exact hb
            have hhb := (Finset.mem_filter.mp this).2
            simp [x', hab.symm] at hhb
        have hcard' : (Finset.univ.filter (fun i : Fin n => 0 < x' i ∧ x' i < 1)).card ≤ k := by
          have := Finset.card_lt_card hF'_ssub
          omega
        have hih := ih x' h hx' (by linarith) (by linarith) hcard'
        rw [hsum'] at hih
        linarith
      · push Not at hsum_ab
        let x' : Fin n → ℝ := fun i =>
          if i = a then 1 else if i = b then x a + x b - 1 else x i
        have hx' : ∀ i, 0 ≤ x' i ∧ x' i ≤ 1 := by
          intro i
          by_cases hia : i = a
          · subst hia; simp [x']
          · by_cases hib : i = b
            · subst hib; simp [x', hab.symm]; exact ⟨by linarith, by linarith [ha_mem.2, hb_mem.2]⟩
            · simp [x', hia, hib]; exact hx i
        have hsum' : ∑ i : Fin n, x' i = ∑ i : Fin n, x i := by
          have ha_er := Finset.add_sum_erase Finset.univ x' (Finset.mem_univ a)
          have hb_er := Finset.add_sum_erase (Finset.univ.erase a) x'
            (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)
          have ha_er0 := Finset.add_sum_erase Finset.univ x (Finset.mem_univ a)
          have hb_er0 := Finset.add_sum_erase (Finset.univ.erase a) x
            (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)
          have hrest : ∑ i ∈ (Finset.univ.erase a).erase b, x' i =
              ∑ i ∈ (Finset.univ.erase a).erase b, x i := by
            refine Finset.sum_congr rfl (fun i hi => ?_)
            have hib : i ≠ b := (Finset.mem_erase.mp hi).1
            have hia : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
            simp [x', hia, hib]
          have hxa' : x' a = 1 := by simp [x']
          have hxb' : x' b = x a + x b - 1 := by simp [x', hab.symm]
          linarith
        have hconc' : ∑ i : Fin n, x' i * (1 - x' i) ≤ ∑ i : Fin n, x i * (1 - x i) := by
          have ha_er := Finset.add_sum_erase Finset.univ (fun i => x' i * (1 - x' i)) (Finset.mem_univ a)
          have hb_er := Finset.add_sum_erase (Finset.univ.erase a) (fun i => x' i * (1 - x' i))
            (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)
          have ha_er0 := Finset.add_sum_erase Finset.univ (fun i => x i * (1 - x i)) (Finset.mem_univ a)
          have hb_er0 := Finset.add_sum_erase (Finset.univ.erase a) (fun i => x i * (1 - x i))
            (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)
          have hrest : ∑ i ∈ (Finset.univ.erase a).erase b, x' i * (1 - x' i) =
              ∑ i ∈ (Finset.univ.erase a).erase b, x i * (1 - x i) := by
            refine Finset.sum_congr rfl (fun i hi => ?_)
            have hib : i ≠ b := (Finset.mem_erase.mp hi).1
            have hia : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
            simp [x', hia, hib]
          have hxa' : x' a = 1 := by simp [x']
          have hxb' : x' b = x a + x b - 1 := by simp [x', hab.symm]
          nlinarith [ha_mem.2, hb_mem.2]
        have hF'_ssub : Finset.univ.filter (fun i : Fin n => 0 < x' i ∧ x' i < 1) ⊂ F := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨?_, ?_⟩
          · intro i hi
            have hhi := (Finset.mem_filter.mp hi).2
            by_cases hia : i = a
            · subst hia; simp [x'] at hhi
            · by_cases hib : i = b
              · subst hib; exact hb
              · simp [x', hia, hib] at hhi
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hhi⟩
          · intro heq
            have : a ∈ Finset.univ.filter (fun i : Fin n => 0 < x' i ∧ x' i < 1) := by
              rw [heq]; exact ha
            have hha := (Finset.mem_filter.mp this).2
            simp [x'] at hha
        have hcard' : (Finset.univ.filter (fun i : Fin n => 0 < x' i ∧ x' i < 1)).card ≤ k := by
          have := Finset.card_lt_card hF'_ssub
          omega
        have hih := ih x' h hx' (by linarith) (by linarith) hcard'
        rw [hsum'] at hih
        linarith

/-- Theorem 2 (odd-rank parity-coherence lower bound): For every odd rank `r = 2h + 1` and
compression eigenvalues `x_i ∈ [0, 1]`, with `t = 2 ∑ x_i - r` and `δ = 2 ∑ x_i (1 - x_i)`,
we have `t² + 2 δ ≥ 1`. -/
theorem oddRank_concave_box_bound (h : ℕ) (x : Fin (2 * h + 1) → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    let t : ℝ := 2 * (∑ i : Fin (2 * h + 1), x i) - (2 * h + 1 : ℝ)
    let δ : ℝ := 2 * ∑ i : Fin (2 * h + 1), x i * (1 - x i)
    1 ≤ t ^ 2 + 2 * δ := by
  intro t δ
  have hδ0 : 0 ≤ δ := by
    dsimp only [δ]
    exact mul_nonneg (by norm_num)
      (Finset.sum_nonneg (fun i _ => mul_nonneg (hx i).1 (by linarith [(hx i).2])))
  by_cases ht : 1 ≤ |t|
  · have ht2 : 1 ≤ t ^ 2 := by
      rw [← sq_abs]
      nlinarith
    linarith
  · push Not at ht
    have ht_bounds : -1 < t ∧ t < 1 := abs_lt.mp ht
    have hlo : ((h : ℤ) : ℝ) ≤ ∑ i : Fin (2 * h + 1), x i := by
      push_cast; dsimp only [t] at ht_bounds; linarith
    have hhi : ∑ i : Fin (2 * h + 1), x i ≤ ((h : ℤ) : ℝ) + 1 := by
      push_cast; dsimp only [t] at ht_bounds; linarith
    have hbox := concave_box_slice_aux (2 * h + 1) x (h : ℤ) hx hlo hhi
      (by simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin (2 * h + 1) => 0 < x i ∧ x i < 1)))
    have hident : (((∑ i : Fin (2 * h + 1), x i) - ((h : ℤ) : ℝ)) *
        (((h : ℤ) : ℝ) + 1 - ∑ i : Fin (2 * h + 1), x i)) = (1 - t ^ 2) / 4 := by
      push_cast; dsimp only [t]; ring
    rw [hident] at hbox
    dsimp only [δ]
    linarith

/-- Theorem 2 (sharpness): For every `h : ℕ` and every `t ∈ [-1, 1]`, there exists
`x : Fin (2h + 1) → [0, 1]` attaining `2 ∑ x_i - (2h + 1) = t` and `t² + 2 δ = 1`. -/
theorem oddRank_concave_box_sharp (h : ℕ) (t : ℝ) (ht0 : -1 ≤ t) (ht1 : t ≤ 1) :
    ∃ x : Fin (2 * h + 1) → ℝ,
      (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
      2 * (∑ i : Fin (2 * h + 1), x i) - (2 * h + 1 : ℝ) = t ∧
      t ^ 2 + 2 * (2 * ∑ i : Fin (2 * h + 1), x i * (1 - x i)) = 1 := by
  let x : Fin (2 * h + 1) → ℝ := fun i =>
    if i.val < h then 1 else if i.val = h then (1 + t) / 2 else 0
  refine ⟨x, ?_, ?_, ?_⟩
  · intro i
    dsimp only [x]
    split_ifs
    · exact ⟨by norm_num, by norm_num⟩
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by norm_num, by norm_num⟩
  · have hsum : ∑ i : Fin (2 * h + 1), x i = (h : ℝ) + (1 + t) / 2 := by
      let Slt : Finset (Fin (2 * h + 1)) := Finset.univ.filter (fun i => i.val < h)
      let i0 : Fin (2 * h + 1) := ⟨h, by omega⟩
      have hcard_lt : Slt.card = h := by
        have hbij : Slt.card = (Finset.range h).card := by
          refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
          · intro i hi
            exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
          · intro a _ b _ hab
            exact Fin.ext hab
          · intro m hm
            have hmh : m < h := Finset.mem_range.mp hm
            exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmh⟩, rfl⟩
        simpa using hbij
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (2 * h + 1) => i.val < h) x]
      have h1 : ∑ i ∈ Slt, x i = (h : ℝ) := by
        have : ∑ i ∈ Slt, x i = ∑ _i ∈ Slt, (1 : ℝ) :=
          Finset.sum_congr rfl (fun i hi => by
            have := (Finset.mem_filter.mp hi).2
            simp [x, this])
        rw [this, Finset.sum_const, hcard_lt]
        simp
      have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * h + 1) => ¬ (i.val < h)), x i =
          (1 + t) / 2 := by
        rw [Finset.sum_eq_single i0]
        · simp [x, i0]
        · intro b hb hbi
          have hnotlt : ¬ (b.val < h) := (Finset.mem_filter.mp hb).2
          have hne : b.val ≠ h := fun heq => hbi (Fin.ext heq)
          simp [x, hnotlt, hne]
        · intro hni
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i0, by simp [i0]⟩) hni
      rw [show Finset.univ.filter (fun i : Fin (2 * h + 1) => i.val < h) = Slt from rfl, h1, h2]
    rw [hsum]; ring
  · have hconc : ∑ i : Fin (2 * h + 1), x i * (1 - x i) = (1 - t ^ 2) / 4 := by
      let i0 : Fin (2 * h + 1) := ⟨h, by omega⟩
      rw [Finset.sum_eq_single i0]
      · simp [x, i0]; ring
      · intro b _ hbi
        have hne : b.val ≠ h := fun heq => hbi (Fin.ext heq)
        by_cases hlt : b.val < h
        · simp [x, hlt]
        · simp [x, hlt, hne]
      · intro hni; exact absurd (Finset.mem_univ i0) hni
    rw [hconc]; ring

/-- Theorem 2 (matrix pinching identities): For any orthogonal projector `P` (`P² = P`) and
involution `Q` (`Q² = 1`), with `E_Q(P) = (P + QPQ)/2` and `R = (1 + Q)/2`:
- `Tr((P - E_Q(P))²) = (1/2) Tr(P - PQPQ)`,
- `Tr(P Q) = 2 Tr(P R P) - Tr(P)`,
- `2 Tr(P R P - (P R P)²) = (1/2) Tr(P - PQPQ)`. -/
theorem parity_pinching_coherence_eq {d : ℕ}
    (P Q : Matrix (Fin d) (Fin d) ℂ)
    (hP2 : P * P = P) (hQ2 : Q * Q = 1) :
    let E : Matrix (Fin d) (Fin d) ℂ := ((2 : ℂ)⁻¹) • (P + Q * P * Q)
    let R : Matrix (Fin d) (Fin d) ℂ := ((2 : ℂ)⁻¹) • (1 + Q)
    Matrix.trace ((P - E) * (P - E)) = ((2 : ℂ)⁻¹) * Matrix.trace (P - P * Q * P * Q) ∧
      Matrix.trace (P * Q) = 2 * Matrix.trace (P * R * P) - Matrix.trace P ∧
      2 * Matrix.trace (P * R * P - (P * R * P) * (P * R * P)) =
        ((2 : ℂ)⁻¹) * Matrix.trace (P - P * Q * P * Q) := by
  intro E R
  have hQ_cyc : Matrix.trace (Q * P * Q * P) = Matrix.trace (P * Q * P * Q) := by
    calc
      Matrix.trace (Q * P * Q * P) = Matrix.trace ((Q * P * Q) * P) := rfl
      _ = Matrix.trace (P * (Q * P * Q)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (P * Q * P * Q) := by simp [Matrix.mul_assoc]
  have hQPQP : Matrix.trace (Q * P * Q * (Q * P * Q)) = Matrix.trace P := by
    have h1 : Q * P * Q * (Q * P * Q) = Q * P * Q := by
      calc
        Q * P * Q * (Q * P * Q) = Q * P * (Q * Q) * P * Q := by simp [Matrix.mul_assoc]
        _ = Q * (P * P) * Q := by rw [hQ2]; simp [Matrix.mul_assoc]
        _ = Q * P * Q := by rw [hP2]
    rw [h1]
    calc
      Matrix.trace (Q * P * Q) = Matrix.trace ((Q * P) * Q) := rfl
      _ = Matrix.trace (Q * (Q * P)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((Q * Q) * P) := by simp [Matrix.mul_assoc]
      _ = Matrix.trace P := by rw [hQ2, one_mul]
  have hPQPQP : Matrix.trace (P * Q * P * Q * P) = Matrix.trace (P * Q * P * Q) := by
    calc
      Matrix.trace (P * Q * P * Q * P) = Matrix.trace ((P * Q * P * Q) * P) := rfl
      _ = Matrix.trace (P * (P * Q * P * Q)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((P * P) * Q * P * Q) := by simp [Matrix.mul_assoc]
      _ = Matrix.trace (P * Q * P * Q) := by rw [hP2]
  have hPRP : P * R * P = ((2 : ℂ)⁻¹) • (P + P * Q * P) := by
    dsimp only [R]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_one, hP2]
  have hPQP : Matrix.trace (P * Q * P) = Matrix.trace (P * Q) := by
    calc
      Matrix.trace (P * Q * P) = Matrix.trace ((P * Q) * P) := rfl
      _ = Matrix.trace (P * (P * Q)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((P * P) * Q) := by simp [Matrix.mul_assoc]
      _ = Matrix.trace (P * Q) := by rw [hP2]
  have hPE : P - E = ((2 : ℂ)⁻¹) • (P - Q * P * Q) := by
    dsimp only [E]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hPE, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul]
    have hexp : (P - Q * P * Q) * (P - Q * P * Q) =
        P - P * Q * P * Q - Q * P * Q * P + Q * P * Q * (Q * P * Q) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hP2]
      simp [Matrix.mul_assoc, sub_eq_add_neg, add_assoc]
      abel
    rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
      hQ_cyc, hQPQP]
    simp only [smul_eq_mul]
    ring
  · rw [hPRP, Matrix.trace_smul, Matrix.trace_add, hPQP]
    simp only [smul_eq_mul]
    ring
  · rw [hPRP]
    have hsq : (((2 : ℂ)⁻¹) • (P + P * Q * P)) * (((2 : ℂ)⁻¹) • (P + P * Q * P)) =
        (((2 : ℂ)⁻¹ * (2 : ℂ)⁻¹)) • (P + P * Q * P + P * Q * P + P * Q * P * Q * P) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      congr 1
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hP2]
      have h1 : P * (P * Q * P) = P * Q * P := by
        calc
          P * (P * Q * P) = (P * P) * Q * P := by simp [Matrix.mul_assoc]
          _ = P * Q * P := by rw [hP2]
      have h2 : P * Q * P * P = P * Q * P := by
        calc
          P * Q * P * P = P * Q * (P * P) := by simp [Matrix.mul_assoc]
          _ = P * Q * P := by rw [hP2]
      have h3 : P * Q * P * (P * Q * P) = P * Q * P * Q * P := by
        calc
          P * Q * P * (P * Q * P) = P * Q * (P * P) * Q * P := by simp [Matrix.mul_assoc]
          _ = P * Q * P * Q * P := by rw [hP2]
      rw [h1, h2, h3]
      abel
    rw [hsq, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
      hPQPQP, Matrix.trace_sub]
    simp only [smul_eq_mul]
    ring

/-- Theorem 2 (first inequality): Expanding a product parity `Q` in the full-weight Pauli basis
with unit coefficient tensor `∑ u_α² = 1` gives `|Tr(PQ)|² = (∑ u_α c_α)² ≤ ∑ c_α² = A_n(P)`. -/
theorem fullWeight_pauli_trace_sq_le_An {N : ℕ} (u c : Fin N → ℝ)
    (hu : ∑ α : Fin N, (u α) ^ 2 = 1) :
    (∑ α : Fin N, u α * c α) ^ 2 ≤ ∑ α : Fin N, (c α) ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u c
  rw [hu, one_mul] at hcs
  exact hcs

/-- Quantitative rank-five Bell endpoint parity-coherence obstruction:
For `f > 0` with `f⁴ = 5/16` and `A₄* = 80 (1 - f)⁴`,
`A₄* < 0.324292`, `(1 - A₄*)/2 > 0.337854`, and `(1 - A₄*)/50 > 0.01351416`. -/
theorem endpoint_parity_coherence_bounds (f : ℝ) (hf0 : 0 < f) (hf4 : f ^ 4 = 5 / 16) :
    let A4 : ℝ := 80 * (1 - f) ^ 4
    A4 < (324292 / 1000000 : ℝ) ∧
      (337854 / 1000000 : ℝ) < (1 - A4) / 2 ∧
      (1351416 / 100000000 : ℝ) < (1 - A4) / 50 := by
  have hlo : (74767439 / 100000000 : ℝ) < f :=
    (fourQubit_rank5_endpoint_interior f hf0 hf4).1
  have hhi : f < (74767440 / 100000000 : ℝ) :=
    (fourQubit_rank5_endpoint_interior f hf0 hf4).2.1
  intro A4
  have h1m_nonneg : 0 ≤ 1 - f := by linarith
  have h1m_lt : 1 - f < (1 - 74767439 / 100000000 : ℝ) := by linarith
  have hpow : (1 - f) ^ 4 < (1 - 74767439 / 100000000 : ℝ) ^ 4 :=
    pow_lt_pow_left₀ h1m_lt h1m_nonneg (by norm_num)
  have hA4 : A4 < (324292 / 1000000 : ℝ) := by
    dsimp only [A4]
    have hnum : 80 * (1 - 74767439 / 100000000 : ℝ) ^ 4 < (324292 / 1000000 : ℝ) := by norm_num
    linarith
  exact ⟨hA4, by linarith, by linarith⟩

end IsotropicZeroErrorSchmidt.FixedRankOddSector
