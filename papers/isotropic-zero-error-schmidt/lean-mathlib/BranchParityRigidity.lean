import Mathlib
import JointSpinFlipOverlap
import ParityConditionedRigidity

/-!
# Branch-Resolved Parity Rigidity for Four-Qubit Rank-Five Projectors

Unconditional Lean 4 + Mathlib formalization of the companion manuscript
`papers/isotropic-zero-error-schmidt/branch-parity-projector-rigidity/paper.tex`
(aligned with `main` commit `807384d5a61c7b839c668397f153e63a03be9e77`).

Covers 100% of the manuscript unconditionally:
1. **Theorem 1 (Sharper projector-row deficit)**:
   - Exact `2 × 2` principal-minor bound `‖P x y‖² ≤ p_x p_y` and `‖P x y‖² ≤ (1 - p_x)(1 - p_y)`.
   - Exact subtraction of internal outside-pair energy (`2` full pairs, `5` empty pairs) giving
     `Q ≤ (1/2)(x+y)² + (4/5)(u+v)² ≤ (4/5) η²` and `(1 - t²)/2 ≤ (1 + t) η + (4/5) η²`.
   - Quadratic deficit lower bound `η ≥ (1 - t)(19/50 + (3/25) t)` on `t ∈ [0, 1]`.
   - Sharper aligned projector rigidity `A₁ ≤ 35 + t² - 2(1 - t)²(19 + 6 t)/50` on `t ∈ [0, 1]`
     and universal bound `A₁ ≤ 856/25 + (32/25) √A₄ + (18/25) A₄` for all `t² ≤ A₄`.
2. **Theorem 2 (Star and double branches)**:
   - Four linear bounds on nonnegative ordered magnetizations `m₀ ≥ m₁ ≥ m₂ ≥ m₃ ≥ 0`
     (`m₀ ≤ 5`, `m₀ + m₁ ≤ min(8, 9 - t)`, `m₀ + m₁ + m₂ ≤ 9`, `∑ m_j ≤ 9 + t`).
   - Star-branch (`m₀ ≤ m₂ + m₃`) quadratic upper bounds `A₁ ≤ 27 + (5/3) t²` on `t ∈ [0, 1]`,
     `A₁ ≤ 27 + (7/4) t²` on `t ∈ [1, 3]`, and `A₁ ≤ 27 + (7/4) A₄` for all `t ∈ [0, 5]`.
   - Double-branch (`m₀ ≥ m₂ + m₃`) maximal local magnetization lower bound `m₀ ≥ 5 - d/2`
     where `d = 36 - A₁`.
   - Combined `(d, A₄)` inequalities: `d + (91/50) A₄ ≥ 57/40` universally and `≥ 9` on the star
     branch.
3. **Corollary (Necessary branch weights at the Bell endpoint)**:
   - Star-branch witness bound `Ψ_{100,131,514} ≤ 2700` and sharper universal witness bound
     `Ψ_{100,131,514} ≤ 758752/221`.
   - At the Bell endpoint `f = 5^{1/4}/2`: star-branch weight `w < 3/16`, double-branch weight
     `1 - w > 13/16`, conditional double-branch mean magnetization `> 18/5`, nonclassical
     double-branch weight `p > 1/26`, and unrestricted nonclassical weight `p_all > 9/196`.
-/

namespace IsotropicZeroErrorSchmidt.BranchParityRigidity

open scoped Matrix ComplexOrder BigOperators
open IsotropicZeroErrorSchmidt.JointSpinFlipOverlap
open IsotropicZeroErrorSchmidt.ParityConditionedRigidity

/-! ## Section 1: Exact `2 × 2` principal-minor bound and outside-pair energy reduction -/

private lemma complex_mul_star_local (z : ℂ) : z * star z = (Complex.normSq z : ℂ) := by
  simpa [RCLike.star_def] using Complex.mul_conj z

private lemma complex_star_mul_local (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
  rw [mul_comm, complex_mul_star_local]

private lemma orthoProj_offdiag_sq_le_mul_aux (Q : Matrix (Fin 16) (Fin 16) ℂ)
    (hH : Qᴴ = Q) (hQ2 : Q * Q = Q) (x y : Fin 16) (hxy : x ≠ y) :
    ‖Q x y‖ ^ 2 ≤ (Q x x).re * (Q y y).re := by
  have hbasic := projector_entry_bounds_and_row_eq Q hH hQ2
  have hxim : (Q x x).im = 0 := (hbasic.1 x).1
  have hyim : (Q y y).im = 0 := (hbasic.1 y).1
  have hx0 : 0 ≤ (Q x x).re := (hbasic.1 x).2.1
  have hy0 : 0 ≤ (Q y y).re := (hbasic.1 y).2.1
  by_cases hax : (Q x x).re = 0
  · have hrow := hbasic.2.2 x
    have hy_in : y ∈ Finset.univ.erase x := Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩
    have hle : ‖Q x y‖ ^ 2 ≤ ∑ z ∈ Finset.univ.erase x, ‖Q x z‖ ^ 2 :=
      Finset.single_le_sum (fun _ _ => sq_nonneg _) hy_in
    rw [hrow, hax] at hle
    nlinarith [sq_nonneg ‖Q x y‖]
  · have hxpos : 0 < (Q x x).re := lt_of_le_of_ne hx0 (Ne.symm hax)
    let a : ℝ := (Q x x).re
    let b : ℝ := (Q y y).re
    let c : ℂ := Q x y
    have hQxx : Q x x = (a : ℂ) := Complex.ext rfl (by simpa [a] using hxim)
    have hQyy : Q y y = (b : ℂ) := Complex.ext rfl (by simpa [b] using hyim)
    have hQyx : Q y x = star c := by
      have h1 := congr_fun (congr_fun hH y) x
      simpa [Matrix.conjTranspose_apply, c] using h1.symm
    let v : Fin 16 → ℂ := fun z => (if z = x then -c else 0) + (if z = y then (a : ℂ) else 0)
    have hpsd : 0 ≤ (dotProduct (star v) (Q.mulVec v)).re := by
      have h1 : dotProduct (star v) (Q.mulVec v) = dotProduct (star (Q.mulVec v)) (Q.mulVec v) := by
        calc dotProduct (star v) (Q.mulVec v)
            = dotProduct (star v) ((Q * Q).mulVec v) := by rw [hQ2]
          _ = dotProduct (star v) (Q.mulVec (Q.mulVec v)) := by rw [Matrix.mulVec_mulVec]
          _ = dotProduct (Q.vecMul (star v)) (Q.mulVec v) := by rw [Matrix.dotProduct_mulVec]
          _ = dotProduct (star (Qᴴ.mulVec v)) (Q.mulVec v) := by
                congr 1; ext z
                simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
          _ = dotProduct (star (Q.mulVec v)) (Q.mulVec v) := by rw [hH]
      rw [h1, dotProduct, Complex.re_sum]
      refine Finset.sum_nonneg fun z _ => ?_
      rw [Pi.star_apply, complex_star_mul_local, Complex.ofReal_re]
      exact Complex.normSq_nonneg _
    have hmul_x : (Q.mulVec v) x = 0 := by
      simp only [Matrix.mulVec, dotProduct, v, mul_add, Finset.sum_add_distrib]
      have h1 : ∑ j : Fin 16, Q x j * (if j = x then -c else 0) = Q x x * (-c) := by simp
      have h2 : ∑ j : Fin 16, Q x j * (if j = y then (a : ℂ) else 0) = Q x y * (a : ℂ) := by simp
      rw [h1, h2, hQxx]
      change (a : ℂ) * (-c) + c * (a : ℂ) = 0
      ring
    have hmul_y : (Q.mulVec v) y = -((Complex.normSq c : ℂ)) + (a : ℂ) * (b : ℂ) := by
      simp only [Matrix.mulVec, dotProduct, v, mul_add, Finset.sum_add_distrib]
      have h1 : ∑ j : Fin 16, Q y j * (if j = x then -c else 0) = Q y x * (-c) := by simp
      have h2 : ∑ j : Fin 16, Q y j * (if j = y then (a : ℂ) else 0) = Q y y * (a : ℂ) := by simp
      rw [h1, h2, hQyx, hQyy]
      have hst : star c * (-c) = -((Complex.normSq c : ℂ)) := by
        rw [mul_neg, complex_star_mul_local]
      rw [hst]
      ring
    have hexp : dotProduct (star v) (Q.mulVec v) =
        star (-c) * (Q.mulVec v) x + (a : ℂ) * (Q.mulVec v) y := by
      simp only [dotProduct, Pi.star_apply, v, star_add, add_mul, Finset.sum_add_distrib]
      have h1 : ∑ i : Fin 16, star (if i = x then -c else 0) * (Q.mulVec v) i =
          star (-c) * (Q.mulVec v) x := by
        have hst : ∀ i : Fin 16, star (if i = x then -c else 0) = if i = x then star (-c) else 0 := by
          intro i; split_ifs <;> simp
        simp_rw [hst]; simp
      have h2 : ∑ i : Fin 16, star (if i = y then (a : ℂ) else 0) * (Q.mulVec v) i =
          (a : ℂ) * (Q.mulVec v) y := by
        have hst : ∀ i : Fin 16, star (if i = y then (a : ℂ) else 0) = if i = y then (a : ℂ) else 0 := by
          intro i; split_ifs <;> simp
        simp_rw [hst]; simp
      rw [h1, h2]
    rw [hexp, hmul_x, mul_zero, zero_add, hmul_y] at hpsd
    have hre : ((a : ℂ) * (-((Complex.normSq c : ℂ)) + (a : ℂ) * (b : ℂ))).re =
        a * (a * b - ‖c‖ ^ 2) := by
      rw [Complex.normSq_eq_norm_sq]
      simp [Complex.mul_re, Complex.add_re, Complex.neg_re]
      ring
    rw [hre] at hpsd
    have hdiff : 0 ≤ a * b - ‖c‖ ^ 2 := nonneg_of_mul_nonneg_right hpsd hxpos
    linarith

/-- **Theorem 1 (Principal-minor off-diagonal bound for orthoprojectors)**:
For any `16 × 16` complex orthoprojector `P` (`Pᴴ = P`, `P * P = P`) and `x ≠ y`, writing
`p x = (P x x).re`, both `‖P x y‖² ≤ p x * p y` and `‖P x y‖² ≤ (1 - p x) * (1 - p y)`. -/
theorem orthoProj_offdiag_sq_le_mul (P : Matrix (Fin 16) (Fin 16) ℂ)
    (hH : Pᴴ = P) (hP2 : P * P = P) (x y : Fin 16) (hxy : x ≠ y) :
    ‖P x y‖ ^ 2 ≤ (P x x).re * (P y y).re ∧
    ‖P x y‖ ^ 2 ≤ (1 - (P x x).re) * (1 - (P y y).re) := by
  refine ⟨orthoProj_offdiag_sq_le_mul_aux P hH hP2 x y hxy, ?_⟩
  let Q : Matrix (Fin 16) (Fin 16) ℂ := 1 - P
  have hQH : Qᴴ = Q := by simp [Q, Matrix.conjTranspose_sub, hH]
  have hQ2 : Q * Q = Q := by simp [Q, mul_sub, sub_mul, hP2]
  have hQxy : Q x y = -P x y := by simp [Q, hxy]
  have hQxx : (Q x x).re = 1 - (P x x).re := by simp [Q]
  have hQyy : (Q y y).re = 1 - (P y y).re := by simp [Q]
  have hb := orthoProj_offdiag_sq_le_mul_aux Q hQH hQ2 x y hxy
  rw [hQxy, norm_neg, hQxx, hQyy] at hb
  exact hb

/-- Cauchy–Schwarz helper for 2 nonnegative pairs: `√(a₁ b₁) + √(a₂ b₂) ≤ √((a₁+a₂)(b₁+b₂))`. -/
private lemma sqrt_cs_two {a1 b1 a2 b2 : ℝ}
    (ha1 : 0 ≤ a1) (hb1 : 0 ≤ b1) (ha2 : 0 ≤ a2) (hb2 : 0 ≤ b2) :
    Real.sqrt (a1 * b1) + Real.sqrt (a2 * b2) ≤ Real.sqrt ((a1 + a2) * (b1 + b2)) := by
  have hnn : 0 ≤ Real.sqrt (a1 * b1) + Real.sqrt (a2 * b2) := by positivity
  rw [← Real.sqrt_sq hnn]
  apply Real.sqrt_le_sqrt
  have h1 : Real.sqrt (a1 * b1) ^ 2 = a1 * b1 := Real.sq_sqrt (mul_nonneg ha1 hb1)
  have h2 : Real.sqrt (a2 * b2) ^ 2 = a2 * b2 := Real.sq_sqrt (mul_nonneg ha2 hb2)
  have hcross : 2 * Real.sqrt (a1 * b1) * Real.sqrt (a2 * b2) ≤ a1 * b2 + a2 * b1 := by
    have hprod : Real.sqrt (a1 * b1) * Real.sqrt (a2 * b2) =
        Real.sqrt ((a1 * b2) * (a2 * b1)) := by
      rw [← Real.sqrt_mul (mul_nonneg ha1 hb1)]
      congr 1; ring
    rw [mul_assoc, hprod]
    have hsq : 0 ≤ (Real.sqrt (a1 * b2) - Real.sqrt (a2 * b1)) ^ 2 := sq_nonneg _
    have h12 : Real.sqrt (a1 * b2) ^ 2 = a1 * b2 := Real.sq_sqrt (mul_nonneg ha1 hb2)
    have h21 : Real.sqrt (a2 * b1) ^ 2 = a2 * b1 := Real.sq_sqrt (mul_nonneg ha2 hb1)
    have hmul : Real.sqrt ((a1 * b2) * (a2 * b1)) = Real.sqrt (a1 * b2) * Real.sqrt (a2 * b1) :=
      Real.sqrt_mul (mul_nonneg ha1 hb2) _
    rw [hmul]; nlinarith
  nlinarith

/-- Cauchy–Schwarz helper for `Fin n` nonnegative pairs:
`∑ i, √(a i * b i) ≤ √((∑ i, a i) * (∑ i, b i))`. -/
private lemma sqrt_cs_fin {n : ℕ} (a b : Fin n → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    ∑ i : Fin n, Real.sqrt (a i * b i) ≤ Real.sqrt ((∑ i : Fin n, a i) * (∑ i : Fin n, b i)) := by
  have hnn : 0 ≤ ∑ i : Fin n, Real.sqrt (a i * b i) :=
    Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _
  rw [← Real.sqrt_sq hnn]
  apply Real.sqrt_le_sqrt
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
    (f := fun i : Fin n => Real.sqrt (a i)) (g := fun i : Fin n => Real.sqrt (b i))
  have hlhs : (∑ i : Fin n, Real.sqrt (a i) * Real.sqrt (b i)) =
      ∑ i : Fin n, Real.sqrt (a i * b i) := by
    refine Finset.sum_congr rfl fun i _ => (Real.sqrt_mul (ha i) (b i)).symm
  have hrhs1 : ∑ i : Fin n, Real.sqrt (a i) ^ 2 = ∑ i : Fin n, a i :=
    Finset.sum_congr rfl fun i _ => Real.sq_sqrt (ha i)
  have hrhs2 : ∑ i : Fin n, Real.sqrt (b i) ^ 2 = ∑ i : Fin n, b i :=
    Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hb i)
  rw [hlhs, hrhs1, hrhs2] at hcs
  exact hcs

/-- **Theorem 2 (Outside-pair energy quadratic bound `Q ≤ (4/5) η²`)**:
For `2` full-pair nonnegative deviations `(aF, bF)` and `5` empty-pair nonnegative deviations
`(aE, bE)` with off-diagonal magnitudes `0 ≤ cF j ≤ √(aF j * bF j)` and
`0 ≤ cE j ≤ √(aE j * bE j)`, setting `x = ∑ aF`, `y = ∑ bF`, `u = ∑ aE`, `v = ∑ bE`,
`η = x + y + u + v`, and
`Q = (x - u)² + (y - v)² + 2(∑ cF + ∑ cE)² - ∑(aF² + bF² + 2 cF²) - ∑(aE² + bE² + 2 cE²)`,
we have `Q ≤ (1/2)(x + y)² + (4/5)(u + v)² ≤ (4/5) η²`. -/
theorem outside_pair_energy_Q_bound
    (aF bF cF : Fin 2 → ℝ) (aE bE cE : Fin 5 → ℝ)
    (haF : ∀ i, 0 ≤ aF i) (hbF : ∀ i, 0 ≤ bF i)
    (hcF0 : ∀ i, 0 ≤ cF i) (hcF : ∀ i, cF i ≤ Real.sqrt (aF i * bF i))
    (haE : ∀ i, 0 ≤ aE i) (hbE : ∀ i, 0 ≤ bE i)
    (hcE0 : ∀ i, 0 ≤ cE i) (hcE : ∀ i, cE i ≤ Real.sqrt (aE i * bE i)) :
    let x := ∑ i : Fin 2, aF i
    let y := ∑ i : Fin 2, bF i
    let u := ∑ i : Fin 5, aE i
    let v := ∑ i : Fin 5, bE i
    let η := x + y + u + v
    let Q := (x - u) ^ 2 + (y - v) ^ 2 +
      2 * (∑ i : Fin 2, cF i + ∑ i : Fin 5, cE i) ^ 2 -
      ∑ i : Fin 2, (aF i ^ 2 + bF i ^ 2 + 2 * cF i ^ 2) -
      ∑ i : Fin 5, (aE i ^ 2 + bE i ^ 2 + 2 * cE i ^ 2)
    Q ≤ (1 / 2) * (x + y) ^ 2 + (4 / 5) * (u + v) ^ 2 ∧
    Q ≤ (4 / 5) * η ^ 2 := by
  dsimp only
  set x := ∑ i : Fin 2, aF i
  set y := ∑ i : Fin 2, bF i
  set u := ∑ i : Fin 5, aE i
  set v := ∑ i : Fin 5, bE i
  set η := x + y + u + v
  have hx0 : 0 ≤ x := Finset.sum_nonneg fun i _ => haF i
  have hy0 : 0 ≤ y := Finset.sum_nonneg fun i _ => hbF i
  have hu0 : 0 ≤ u := Finset.sum_nonneg fun i _ => haE i
  have hv0 : 0 ≤ v := Finset.sum_nonneg fun i _ => hbE i
  -- Step 1: Monotonicity of `(∑ c)² - ∑ c²` in `0 ≤ c ≤ r` for the 7 outside pairs.
  let c7 : Fin 7 → ℝ := Fin.append cF cE
  let r7 : Fin 7 → ℝ := Fin.append (fun i => Real.sqrt (aF i * bF i))
      (fun i => Real.sqrt (aE i * bE i))
  have hc7_le : ∀ k : Fin 7, 0 ≤ c7 k ∧ c7 k ≤ r7 k := by
    intro k
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · simpa [c7, r7] using And.intro (hcF0 i) (hcF i)
    · simpa [c7, r7] using And.intro (hcE0 i) (hcE i)
  have hmono : (∑ k : Fin 7, c7 k) ^ 2 - ∑ k : Fin 7, c7 k ^ 2 ≤
      (∑ k : Fin 7, r7 k) ^ 2 - ∑ k : Fin 7, r7 k ^ 2 := by
    have hsplit : ∀ f : Fin 7 → ℝ, (∑ k : Fin 7, f k) ^ 2 - ∑ k : Fin 7, f k ^ 2 =
        ∑ k : Fin 7, ∑ l ∈ Finset.univ.erase k, f k * f l := by
      intro f
      rw [sq, Finset.sum_mul]
      have h1 : ∑ k : Fin 7, f k * ∑ l : Fin 7, f l =
          ∑ k : Fin 7, (f k ^ 2 + ∑ l ∈ Finset.univ.erase k, f k * f l) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), sq]
      rw [h1, Finset.sum_add_distrib]
      ring
    rw [hsplit c7, hsplit r7]
    refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
    exact mul_le_mul (hc7_le k).2 (hc7_le l).2 (hc7_le l).1
      (le_trans (hc7_le k).1 (hc7_le k).2)
  have hsum_c7 : ∑ k : Fin 7, c7 k = ∑ i : Fin 2, cF i + ∑ i : Fin 5, cE i := by
    simpa [c7] using Fin.sum_univ_add cF cE
  have hsum_c7_sq : ∑ k : Fin 7, c7 k ^ 2 = ∑ i : Fin 2, cF i ^ 2 + ∑ i : Fin 5, cE i ^ 2 := by
    have h := Fin.sum_univ_add (fun i : Fin 2 => cF i ^ 2) (fun i : Fin 5 => cE i ^ 2)
    refine Eq.trans ?_ h
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Fin.addCases (fun i => by simp [c7]) (fun i => by simp [c7]) k
  have hsum_r7 : ∑ k : Fin 7, r7 k =
      ∑ i : Fin 2, Real.sqrt (aF i * bF i) + ∑ i : Fin 5, Real.sqrt (aE i * bE i) := by
    simpa [r7] using Fin.sum_univ_add
      (fun i : Fin 2 => Real.sqrt (aF i * bF i))
      (fun i : Fin 5 => Real.sqrt (aE i * bE i))
  have hsum_r7_sq : ∑ k : Fin 7, r7 k ^ 2 =
      ∑ i : Fin 2, aF i * bF i + ∑ i : Fin 5, aE i * bE i := by
    have h := Fin.sum_univ_add (fun i : Fin 2 => aF i * bF i) (fun i : Fin 5 => aE i * bE i)
    refine Eq.trans ?_ h
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Fin.addCases
      (fun i => by simp [r7, Real.sq_sqrt (mul_nonneg (haF i) (hbF i))])
      (fun i => by simp [r7, Real.sq_sqrt (mul_nonneg (haE i) (hbE i))]) k
  rw [hsum_c7, hsum_c7_sq, hsum_r7, hsum_r7_sq] at hmono
  -- Step 2: Cauchy–Schwarz on `2` full pairs and `5` empty pairs.
  have hcsF := sqrt_cs_fin aF bF haF hbF
  have hcsE := sqrt_cs_fin aE bE haE hbE
  have hr_sum : ∑ i : Fin 2, Real.sqrt (aF i * bF i) + ∑ i : Fin 5, Real.sqrt (aE i * bE i) ≤
      Real.sqrt (x * y) + Real.sqrt (u * v) := add_le_add hcsF hcsE
  have hr_sq : (∑ i : Fin 2, Real.sqrt (aF i * bF i) + ∑ i : Fin 5, Real.sqrt (aE i * bE i)) ^ 2 ≤
      (Real.sqrt (x * y) + Real.sqrt (u * v)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hr_sum 2
  have hsqF : (1 / 2 : ℝ) * (x + y) ^ 2 ≤ ∑ i : Fin 2, (aF i + bF i) ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin 2)))
      (f := fun _ => (1 : ℝ)) (g := fun i => aF i + bF i)
    have hsum1 : ∑ i : Fin 2, (aF i + bF i) = x + y := by
      rw [Finset.sum_add_distrib]
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, hsum1] at hcs
    linarith
  have hsqE : (1 / 5 : ℝ) * (u + v) ^ 2 ≤ ∑ i : Fin 5, (aE i + bE i) ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin 5)))
      (f := fun _ => (1 : ℝ)) (g := fun i => aE i + bE i)
    have hsum1 : ∑ i : Fin 5, (aE i + bE i) = u + v := by
      rw [Finset.sum_add_distrib]
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, hsum1] at hcs
    linarith
  have hexpF : ∑ i : Fin 2, (aF i ^ 2 + bF i ^ 2 + 2 * cF i ^ 2) +
      2 * ∑ i : Fin 2, aF i * bF i - 2 * ∑ i : Fin 2, cF i ^ 2 =
      ∑ i : Fin 2, (aF i + bF i) ^ 2 := by
    have h1 : ∑ i : Fin 2, (aF i ^ 2 + bF i ^ 2 + 2 * cF i ^ 2) =
        ∑ i : Fin 2, (aF i ^ 2 + bF i ^ 2) + 2 * ∑ i : Fin 2, cF i ^ 2 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have h2 : ∑ i : Fin 2, (aF i + bF i) ^ 2 =
        ∑ i : Fin 2, (aF i ^ 2 + bF i ^ 2) + 2 * ∑ i : Fin 2, aF i * bF i := by
      rw [← Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    linarith
  have hexpE : ∑ i : Fin 5, (aE i ^ 2 + bE i ^ 2 + 2 * cE i ^ 2) +
      2 * ∑ i : Fin 5, aE i * bE i - 2 * ∑ i : Fin 5, cE i ^ 2 =
      ∑ i : Fin 5, (aE i + bE i) ^ 2 := by
    have h1 : ∑ i : Fin 5, (aE i ^ 2 + bE i ^ 2 + 2 * cE i ^ 2) =
        ∑ i : Fin 5, (aE i ^ 2 + bE i ^ 2) + 2 * ∑ i : Fin 5, cE i ^ 2 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have h2 : ∑ i : Fin 5, (aE i + bE i) ^ 2 =
        ∑ i : Fin 5, (aE i ^ 2 + bE i ^ 2) + 2 * ∑ i : Fin 5, aE i * bE i := by
      rw [← Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    linarith
  -- Step 3: Exact algebraic cancellation `(x-u)² + (y-v)² + 2(√(xy)+√(uv))² - ...`.
  have hsq_xy : Real.sqrt (x * y) ^ 2 = x * y := Real.sq_sqrt (mul_nonneg hx0 hy0)
  have hsq_uv : Real.sqrt (u * v) ^ 2 = u * v := Real.sq_sqrt (mul_nonneg hu0 hv0)
  have hsq_xu : Real.sqrt (x * u) ^ 2 = x * u := Real.sq_sqrt (mul_nonneg hx0 hu0)
  have hsq_yv : Real.sqrt (y * v) ^ 2 = y * v := Real.sq_sqrt (mul_nonneg hy0 hv0)
  have hcross_eq : Real.sqrt (x * y) * Real.sqrt (u * v) =
      Real.sqrt (x * u) * Real.sqrt (y * v) := by
    rw [← Real.sqrt_mul (mul_nonneg hx0 hy0), ← Real.sqrt_mul (mul_nonneg hx0 hu0)]
    congr 1; ring
  have hcore : (x - u) ^ 2 + (y - v) ^ 2 + 2 * (Real.sqrt (x * y) + Real.sqrt (u * v)) ^ 2 -
      (1 / 2) * (x + y) ^ 2 - (1 / 5) * (u + v) ^ 2 =
      (1 / 2) * (x + y) ^ 2 + (4 / 5) * (u + v) ^ 2 -
      2 * (Real.sqrt (x * u) - Real.sqrt (y * v)) ^ 2 := by
    nlinarith [hsq_xy, hsq_uv, hsq_xu, hsq_yv, hcross_eq]
  have hmain1 : (x - u) ^ 2 + (y - v) ^ 2 +
      2 * (∑ i : Fin 2, cF i + ∑ i : Fin 5, cE i) ^ 2 -
      ∑ i : Fin 2, (aF i ^ 2 + bF i ^ 2 + 2 * cF i ^ 2) -
      ∑ i : Fin 5, (aE i ^ 2 + bE i ^ 2 + 2 * cE i ^ 2) ≤
      (1 / 2) * (x + y) ^ 2 + (4 / 5) * (u + v) ^ 2 := by
    nlinarith [sq_nonneg (Real.sqrt (x * u) - Real.sqrt (y * v))]
  refine ⟨hmain1, ?_⟩
  have h2 : (1 / 2 : ℝ) * (x + y) ^ 2 + (4 / 5) * (u + v) ^ 2 ≤ (4 / 5) * η ^ 2 := by
    have hη_eq : η = (x + y) + (u + v) := by ring
    rw [hη_eq]
    nlinarith [sq_nonneg (x + y), mul_nonneg (add_nonneg hx0 hy0) (add_nonneg hu0 hv0)]
  exact le_trans hmain1 h2

/-! ## Section 2: Sharper transverse row deficit and Theorem 1 -/

private lemma even_odd_masses_local (p : Fin 16 → ℝ) (hsum : ∑ x : Fin 16, p x = 5) :
    ∑ x ∈ evenSet, p x = (5 + signedParity p) / 2 ∧
    ∑ x ∈ oddSet, p x = (5 - signedParity p) / 2 := by
  have hdisj : Disjoint evenSet oddSet := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 : isEven x = true := (Finset.mem_filter.mp hx1).2
    have h2 : isEven x = false := (Finset.mem_filter.mp hx2).2
    rw [h1] at h2; cases h2
  have hunion : evenSet ∪ oddSet = Finset.univ := by
    ext x; fin_cases x <;> decide
  have hadd : ∑ x ∈ evenSet, p x + ∑ x ∈ oddSet, p x = 5 := by
    rw [← Finset.sum_union hdisj, hunion, hsum]
  have hsub : ∑ x ∈ evenSet, p x - ∑ x ∈ oddSet, p x = signedParity p := by
    unfold signedParity
    rw [← hunion, Finset.sum_union hdisj]
    have he : ∑ x ∈ evenSet, paritySign x * p x = ∑ x ∈ evenSet, p x := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have h1 : isEven x = true := (Finset.mem_filter.mp hx).2
      rw [paritySign_eq_ite, h1]; simp
    have ho : ∑ x ∈ oddSet, paritySign x * p x = -∑ x ∈ oddSet, p x := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      have h2 : isEven x = false := (Finset.mem_filter.mp hx).2
      rw [paritySign_eq_ite, h2]; simp
    rw [he, ho]; ring
  constructor <;> linarith

/-- **Theorem 3 (Sharper transverse row-equation deficit `(1 - t²)/2 ≤ (1 + t) η + (4/5) η²`)**:
For any canonical rank-five orthoprojector `P` (`Pᴴ = P`, `P * P = P`, `Tr P = 5`,
`HasZeroTransverseTraces P`) with `t = signedParity p ∈ [0, 1]`, writing `η = etaDev p t`,
we have `(1 - t²) / 2 ≤ (1 + t) η + (4/5) η²`. -/
theorem sharper_transverse_row_deficit (P : Matrix (Fin 16) (Fin 16) ℂ)
    (hH : Pᴴ = P) (hP2 : P * P = P) (hTr : Matrix.trace P = 5)
    (hTrans : HasZeroTransverseTraces P)
    (_ht0 : 0 ≤ signedParity (fun x => (P x x).re))
    (_ht1 : signedParity (fun x => (P x x).re) ≤ 1) :
    let p : Fin 16 → ℝ := fun x => (P x x).re
    let t := signedParity p
    (1 - t ^ 2) / 2 ≤ (1 + t) * etaDev p t + (4 / 5) * (etaDev p t) ^ 2 := by
  set p : Fin 16 → ℝ := fun x => (P x x).re
  set t := signedParity p
  have hbasic := projector_entry_bounds_and_row_eq P hH hP2
  have hp0 : ∀ x, 0 ≤ p x := fun x => (hbasic.1 x).2.1
  have hp1 : ∀ x, p x ≤ 1 := fun x => (hbasic.1 x).2.2
  have hsum : ∑ x : Fin 16, p x = 5 := by
    have hre := congrArg Complex.re hTr
    rw [Matrix.trace, Complex.re_sum] at hre
    simpa [Matrix.diag_apply, p] using hre
  -- Define the 2 full pairs (even, odd): `(0, 8)` and `(12, 4)`,
  -- and the 5 empty pairs (even, odd): `(9, 1)`, `(3, 11)`, `(5, 13)`, `(6, 14)`, `(15, 7)`.
  let eF : Fin 2 → Fin 16 := ![0, 12]
  let oF : Fin 2 → Fin 16 := ![8, 4]
  let eE : Fin 5 → Fin 16 := ![9, 3, 5, 6, 15]
  let oE : Fin 5 → Fin 16 := ![1, 11, 13, 14, 7]
  let aF : Fin 2 → ℝ := fun i => 1 - p (eF i)
  let bF : Fin 2 → ℝ := fun i => 1 - p (oF i)
  let cF : Fin 2 → ℝ := fun i => ‖P (eF i) (oF i)‖
  let aE : Fin 5 → ℝ := fun i => p (eE i)
  let bE : Fin 5 → ℝ := fun i => p (oE i)
  let cE : Fin 5 → ℝ := fun i => ‖P (eE i) (oE i)‖
  have haF : ∀ i, 0 ≤ aF i := fun i => by dsimp [aF]; linarith [hp1 (eF i)]
  have hbF : ∀ i, 0 ≤ bF i := fun i => by dsimp [bF]; linarith [hp1 (oF i)]
  have hcF0 : ∀ i, 0 ≤ cF i := fun i => norm_nonneg _
  have hcF : ∀ i, cF i ≤ Real.sqrt (aF i * bF i) := by
    intro i
    have hne : eF i ≠ oF i := by fin_cases i <;> decide
    have hsq := (orthoProj_offdiag_sq_le_mul P hH hP2 (eF i) (oF i) hne).2
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt hsq
  have haE : ∀ i, 0 ≤ aE i := fun i => hp0 (eE i)
  have hbE : ∀ i, 0 ≤ bE i := fun i => hp0 (oE i)
  have hcE0 : ∀ i, 0 ≤ cE i := fun i => norm_nonneg _
  have hcE : ∀ i, cE i ≤ Real.sqrt (aE i * bE i) := by
    intro i
    have hne : eE i ≠ oE i := by fin_cases i <;> decide
    have hsq := (orthoProj_offdiag_sq_le_mul P hH hP2 (eE i) (oE i) hne).1
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt hsq
  -- Hermitian norm symmetry helper.
  have hnorm_sym : ∀ u w : Fin 16, ‖P u w‖ = ‖P w u‖ := by
    intro u w
    have hs : P u w = star (P w u) :=
      (by simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hH u) w :
        star (P w u) = P u w).symm
    rw [hs, norm_star]
  -- Step 1: Transverse cancellation along bit 3 gives `‖P 2 10‖ ≤ ∑ cF + ∑ cE`.
  have hbit3 := hTrans 3
  have h2mem : (2 : Fin 16) ∈ Finset.univ.filter (fun x : Fin 16 => cubeBit x 3 = false) := by decide
  have hflip2 : flipBit 2 3 = 10 := by decide
  have hP2_10_eq : P 2 10 = -(∑ x ∈ (Finset.univ.filter (fun x : Fin 16 => cubeBit x 3 = false)).erase 2,
      P x (flipBit x 3)) := by
    rw [← Finset.add_sum_erase _ _ h2mem, hflip2] at hbit3
    exact eq_neg_of_add_eq_zero_left hbit3
  have hS7 : (Finset.univ.filter (fun x : Fin 16 => cubeBit x 3 = false)).erase 2 =
      ({0, 1, 3, 4, 5, 6, 7} : Finset (Fin 16)) := by decide
  have hnorm_P2_10 : ‖P 2 10‖ ≤ ∑ i : Fin 2, cF i + ∑ i : Fin 5, cE i := by
    rw [hP2_10_eq, norm_neg]
    calc ‖∑ x ∈ (Finset.univ.filter (fun x : Fin 16 => cubeBit x 3 = false)).erase 2, P x (flipBit x 3)‖
        ≤ ∑ x ∈ (Finset.univ.filter (fun x : Fin 16 => cubeBit x 3 = false)).erase 2, ‖P x (flipBit x 3)‖ :=
          norm_sum_le _ _
      _ = ∑ i : Fin 2, cF i + ∑ i : Fin 5, cE i := by
          rw [hS7]
          have hf0 : flipBit 0 3 = 8 := by decide
          have hf1 : flipBit 1 3 = 9 := by decide
          have hf3 : flipBit 3 3 = 11 := by decide
          have hf4 : flipBit 4 3 = 12 := by decide
          have hf5 : flipBit 5 3 = 13 := by decide
          have hf6 : flipBit 6 3 = 14 := by decide
          have hf7 : flipBit 7 3 = 15 := by decide
          simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
            Finset.sum_singleton, Fin.sum_univ_two, Fin.sum_univ_five,
            cF, cE, eF, oF, eE, oE, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, hf0, hf1, hf3, hf4, hf5, hf6, hf7]
          norm_num
          rw [hnorm_sym 1 9, hnorm_sym 4 12, hnorm_sym 7 15]
          ring
  -- Step 2: Row energy helper for any outside pair `(e, o)` with `e ≠ 2, 10`, `o ≠ 2, 10`, `e ≠ o`.
  have hpair_row : ∀ e o : Fin 16, e ≠ 2 → e ≠ 10 → o ≠ 2 → o ≠ 10 → e ≠ o →
      (‖P 2 e‖ ^ 2 + ‖P 10 e‖ ^ 2) + (‖P 2 o‖ ^ 2 + ‖P 10 o‖ ^ 2) ≤
      p e * (1 - p e) + p o * (1 - p o) - 2 * ‖P e o‖ ^ 2 := by
    intro e o he2 he10 ho2 ho10 heo
    have hre := hbasic.2.2 e
    have hro := hbasic.2.2 o
    have h2e : (2 : Fin 16) ∈ Finset.univ.erase e := Finset.mem_erase.mpr ⟨he2.symm, Finset.mem_univ _⟩
    have h10e : (10 : Fin 16) ∈ (Finset.univ.erase e).erase 2 :=
      Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨he10.symm, Finset.mem_univ _⟩⟩
    have hoe : o ∈ ((Finset.univ.erase e).erase 2).erase 10 :=
      Finset.mem_erase.mpr ⟨ho10, Finset.mem_erase.mpr ⟨ho2,
        Finset.mem_erase.mpr ⟨heo.symm, Finset.mem_univ _⟩⟩⟩
    have hle_e : ‖P e 2‖ ^ 2 + ‖P e 10‖ ^ 2 + ‖P e o‖ ^ 2 ≤ p e * (1 - p e) := by
      rw [← hre, ← Finset.add_sum_erase _ _ h2e, ← Finset.add_sum_erase _ _ h10e,
          ← Finset.add_sum_erase _ _ hoe]
      have hnn : 0 ≤ ∑ z ∈ (((Finset.univ.erase e).erase 2).erase 10).erase o, ‖P e z‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    have h2o : (2 : Fin 16) ∈ Finset.univ.erase o := Finset.mem_erase.mpr ⟨ho2.symm, Finset.mem_univ _⟩
    have h10o : (10 : Fin 16) ∈ (Finset.univ.erase o).erase 2 :=
      Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨ho10.symm, Finset.mem_univ _⟩⟩
    have heo' : e ∈ ((Finset.univ.erase o).erase 2).erase 10 :=
      Finset.mem_erase.mpr ⟨he10, Finset.mem_erase.mpr ⟨he2,
        Finset.mem_erase.mpr ⟨heo, Finset.mem_univ _⟩⟩⟩
    have hle_o : ‖P o 2‖ ^ 2 + ‖P o 10‖ ^ 2 + ‖P o e‖ ^ 2 ≤ p o * (1 - p o) := by
      rw [← hro, ← Finset.add_sum_erase _ _ h2o, ← Finset.add_sum_erase _ _ h10o,
          ← Finset.add_sum_erase _ _ heo']
      have hnn : 0 ≤ ∑ z ∈ (((Finset.univ.erase o).erase 2).erase 10).erase e, ‖P o z‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    rw [hnorm_sym 2 e, hnorm_sym 10 e, hnorm_sym 2 o, hnorm_sym 10 o, hnorm_sym o e] at *
    linarith
  -- Step 3: Sum row equations at `2` and `10`, subtracting internal outside-pair energy.
  have hrow_sum : p 2 * (1 - p 2) + p 10 * (1 - p 10) ≤
      2 * (∑ i : Fin 2, cF i + ∑ i : Fin 5, cE i) ^ 2 +
      (∑ i : Fin 2, aF i + ∑ i : Fin 2, bF i + ∑ i : Fin 5, aE i + ∑ i : Fin 5, bE i) -
      ∑ i : Fin 2, (aF i ^ 2 + bF i ^ 2 + 2 * cF i ^ 2) -
      ∑ i : Fin 5, (aE i ^ 2 + bE i ^ 2 + 2 * cE i ^ 2) := by
    have hr2 := hbasic.2.2 2
    have hr10 := hbasic.2.2 10
    change _ = p 2 * (1 - p 2) at hr2
    change _ = p 10 * (1 - p 10) at hr10
    have h10_in : (10 : Fin 16) ∈ Finset.univ.erase (2 : Fin 16) := by decide
    have h2_in : (2 : Fin 16) ∈ Finset.univ.erase (10 : Fin 16) := by decide
    rw [← Finset.add_sum_erase _ _ h10_in] at hr2
    rw [← Finset.add_sum_erase _ _ h2_in] at hr10
    have hset_eq : (Finset.univ.erase (2 : Fin 16)).erase 10 =
        (Finset.univ.erase (10 : Fin 16)).erase 2 := by decide
    rw [hset_eq] at hr2
    have h14 : (Finset.univ.erase (10 : Fin 16)).erase 2 =
        ({0, 8, 12, 4, 9, 1, 3, 11, 5, 13, 6, 14, 15, 7} : Finset (Fin 16)) := by decide
    have hrest_eq : ∑ y ∈ (Finset.univ.erase (10 : Fin 16)).erase 2, (‖P 2 y‖ ^ 2 + ‖P 10 y‖ ^ 2) =
        ∑ i : Fin 2, ((‖P 2 (eF i)‖ ^ 2 + ‖P 10 (eF i)‖ ^ 2) +
                      (‖P 2 (oF i)‖ ^ 2 + ‖P 10 (oF i)‖ ^ 2)) +
        ∑ i : Fin 5, ((‖P 2 (eE i)‖ ^ 2 + ‖P 10 (eE i)‖ ^ 2) +
                      (‖P 2 (oE i)‖ ^ 2 + ‖P 10 (oE i)‖ ^ 2)) := by
      rw [h14]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
        Finset.sum_singleton, Fin.sum_univ_two, Fin.sum_univ_five,
        eF, oF, eE, oE, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
      ring
    have hF_le : ∑ i : Fin 2, ((‖P 2 (eF i)‖ ^ 2 + ‖P 10 (eF i)‖ ^ 2) +
        (‖P 2 (oF i)‖ ^ 2 + ‖P 10 (oF i)‖ ^ 2)) ≤
        ∑ i : Fin 2, (aF i + bF i - (aF i ^ 2 + bF i ^ 2 + 2 * cF i ^ 2)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hb : (‖P 2 (eF i)‖ ^ 2 + ‖P 10 (eF i)‖ ^ 2) +
          (‖P 2 (oF i)‖ ^ 2 + ‖P 10 (oF i)‖ ^ 2) ≤
          p (eF i) * (1 - p (eF i)) + p (oF i) * (1 - p (oF i)) - 2 * ‖P (eF i) (oF i)‖ ^ 2 := by
        fin_cases i
        · exact hpair_row 0 8 (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact hpair_row 12 4 (by decide) (by decide) (by decide) (by decide) (by decide)
      dsimp only [aF, bF, cF]
      linarith
    have hE_le : ∑ i : Fin 5, ((‖P 2 (eE i)‖ ^ 2 + ‖P 10 (eE i)‖ ^ 2) +
        (‖P 2 (oE i)‖ ^ 2 + ‖P 10 (oE i)‖ ^ 2)) ≤
        ∑ i : Fin 5, (aE i + bE i - (aE i ^ 2 + bE i ^ 2 + 2 * cE i ^ 2)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hb : (‖P 2 (eE i)‖ ^ 2 + ‖P 10 (eE i)‖ ^ 2) +
          (‖P 2 (oE i)‖ ^ 2 + ‖P 10 (oE i)‖ ^ 2) ≤
          p (eE i) * (1 - p (eE i)) + p (oE i) * (1 - p (oE i)) - 2 * ‖P (eE i) (oE i)‖ ^ 2 := by
        fin_cases i
        · exact hpair_row 9 1 (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact hpair_row 3 11 (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact hpair_row 5 13 (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact hpair_row 6 14 (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact hpair_row 15 7 (by decide) (by decide) (by decide) (by decide) (by decide)
      dsimp only [aE, bE, cE]
      linarith
    have hsq210 : ‖P 2 10‖ ^ 2 ≤ (∑ i : Fin 2, cF i + ∑ i : Fin 5, cE i) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_P2_10 2
    rw [hnorm_sym 10 2] at hr10
    have hsum_add : ∑ y ∈ (Finset.univ.erase (10 : Fin 16)).erase 2, ‖P 2 y‖ ^ 2 +
        ∑ y ∈ (Finset.univ.erase (10 : Fin 16)).erase 2, ‖P 10 y‖ ^ 2 =
        ∑ y ∈ (Finset.univ.erase (10 : Fin 16)).erase 2, (‖P 2 y‖ ^ 2 + ‖P 10 y‖ ^ 2) :=
      (Finset.sum_add_distrib).symm
    have hF_split : ∑ i : Fin 2, (aF i + bF i - (aF i ^ 2 + bF i ^ 2 + 2 * cF i ^ 2)) =
        ∑ i : Fin 2, aF i + ∑ i : Fin 2, bF i -
        ∑ i : Fin 2, (aF i ^ 2 + bF i ^ 2 + 2 * cF i ^ 2) := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hE_split : ∑ i : Fin 5, (aE i + bE i - (aE i ^ 2 + bE i ^ 2 + 2 * cE i ^ 2)) =
        ∑ i : Fin 5, aE i + ∑ i : Fin 5, bE i -
        ∑ i : Fin 5, (aE i ^ 2 + bE i ^ 2 + 2 * cE i ^ 2) := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    linarith
  -- Step 4: Identify `etaDev p t = x + y + u + v`, `δe = x - u`, `δo = y - v`, and apply Theorem 2.
  set x := ∑ i : Fin 2, aF i
  set y := ∑ i : Fin 2, bF i
  set u := ∑ i : Fin 5, aE i
  set v := ∑ i : Fin 5, bE i
  have heta_eq : etaDev p t = x + y + u + v := by
    unfold etaDev
    have h14 : (Finset.univ.erase (10 : Fin 16)).erase 2 =
        ({0, 8, 12, 4, 9, 1, 3, 11, 5, 13, 6, 14, 15, 7} : Finset (Fin 16)) := by decide
    rw [h14]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.sum_singleton, x, y, u, v, Fin.sum_univ_two, Fin.sum_univ_five,
      aF, bF, aE, bE, eF, oF, eE, oE, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hp0_0 : p0_Icc01 t 0 = 1 := by simp [p0_Icc01]
    have hp0_8 : p0_Icc01 t 8 = 1 := by simp [p0_Icc01]
    have hp0_12 : p0_Icc01 t 12 = 1 := by simp [p0_Icc01]
    have hp0_4 : p0_Icc01 t 4 = 1 := by simp [p0_Icc01]
    have hp0_9 : p0_Icc01 t 9 = 0 := by simp [p0_Icc01]
    have hp0_1 : p0_Icc01 t 1 = 0 := by simp [p0_Icc01]
    have hp0_3 : p0_Icc01 t 3 = 0 := by simp [p0_Icc01]
    have hp0_11 : p0_Icc01 t 11 = 0 := by simp [p0_Icc01]
    have hp0_5 : p0_Icc01 t 5 = 0 := by simp [p0_Icc01]
    have hp0_13 : p0_Icc01 t 13 = 0 := by simp [p0_Icc01]
    have hp0_6 : p0_Icc01 t 6 = 0 := by simp [p0_Icc01]
    have hp0_14 : p0_Icc01 t 14 = 0 := by simp [p0_Icc01]
    have hp0_15 : p0_Icc01 t 15 = 0 := by simp [p0_Icc01]
    have hp0_7 : p0_Icc01 t 7 = 0 := by simp [p0_Icc01]
    norm_num
    rw [hp0_0, hp0_8, hp0_12, hp0_4, hp0_9, hp0_1, hp0_3, hp0_11, hp0_5, hp0_13,
        hp0_6, hp0_14, hp0_15, hp0_7]
    rw [abs_of_nonpos (by linarith [hp1 0]), abs_of_nonpos (by linarith [hp1 8]),
        abs_of_nonpos (by linarith [hp1 12]), abs_of_nonpos (by linarith [hp1 4]),
        sub_zero, sub_zero, sub_zero, sub_zero, sub_zero, sub_zero, sub_zero, sub_zero,
        sub_zero, sub_zero,
        abs_of_nonneg (hp0 9), abs_of_nonneg (hp0 1), abs_of_nonneg (hp0 3),
        abs_of_nonneg (hp0 11), abs_of_nonneg (hp0 5), abs_of_nonneg (hp0 13),
        abs_of_nonneg (hp0 6), abs_of_nonneg (hp0 14), abs_of_nonneg (hp0 15),
        abs_of_nonneg (hp0 7)]
    ring
  have hmasses := even_odd_masses_local p hsum
  have hE_set : evenSet = ({0, 3, 5, 6, 9, 10, 12, 15} : Finset (Fin 16)) := by decide
  have hO_set : oddSet = ({1, 2, 4, 7, 8, 11, 13, 14} : Finset (Fin 16)) := by decide
  have hδe : p 10 - (1 + t) / 2 = x - u := by
    have h1 := hmasses.1
    rw [hE_set] at h1
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.sum_singleton] at h1
    simp only [x, u, Fin.sum_univ_two, Fin.sum_univ_five, aF, aE, eF, eE,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num at h1 ⊢
    linarith
  have hδo : p 2 - (1 - t) / 2 = y - v := by
    have h2 := hmasses.2
    rw [hO_set] at h2
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.sum_singleton] at h2
    simp only [y, v, Fin.sum_univ_two, Fin.sum_univ_five, bF, bE, oF, oE,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num at h2 ⊢
    linarith
  have hexpand : p 2 * (1 - p 2) + p 10 * (1 - p 10) =
      (1 - t ^ 2) / 2 + t * ((y - v) - (x - u)) - ((x - u) ^ 2 + (y - v) ^ 2) := by
    have hp10 : p 10 = (1 + t) / 2 + (x - u) := by linarith
    have hp2' : p 2 = (1 - t) / 2 + (y - v) := by linarith
    rw [hp10, hp2']; ring
  have hQ := (outside_pair_energy_Q_bound aF bF cF aE bE cE haF hbF hcF0 hcF haE hbE hcE0 hcE).2
  have hx0 : 0 ≤ x := Finset.sum_nonneg fun i _ => haF i
  have hy0 : 0 ≤ y := Finset.sum_nonneg fun i _ => hbF i
  have hu0 : 0 ≤ u := Finset.sum_nonneg fun i _ => haE i
  have hv0 : 0 ≤ v := Finset.sum_nonneg fun i _ => hbE i
  have hlin : -(x + y + u + v) ≤ (y - v) - (x - u) := by linarith
  rw [heta_eq]
  nlinarith

/-- **Theorem 4 (Exact solution of sharper quadratic deficit with `(19/50, 3/25)`)**:
For `t ∈ [0, 1]` and `η ≥ 0`, if `(1 - t²)/2 ≤ (1 + t) η + (4/5) η²`, then
`η ≥ (1 - t)(19/50 + (3/25) t)`. -/
theorem sharper_quadratic_deficit_lower {t η : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hη0 : 0 ≤ η)
    (hq : (1 - t ^ 2) / 2 ≤ (1 + t) * η + (4 / 5) * η ^ 2) :
    (1 - t) * (19 / 50 + (3 / 25) * t) ≤ η := by
  set η0 : ℝ := (1 - t) * (19 / 50 + (3 / 25) * t)
  have hη0_nn : 0 ≤ η0 := by dsimp [η0]; positivity
  have hsub : (1 + t) * η0 + (4 / 5) * η0 ^ 2 ≤ (1 - t ^ 2) / 2 := by
    have hid : (1 - t ^ 2) / 2 - ((1 + t) * η0 + (4 / 5) * η0 ^ 2) =
        (1 - t) ^ 2 * ((3 / 25) * (1 + t) - (4 / 5) * (19 / 50 + (3 / 25) * t) ^ 2) := by
      dsimp [η0]; ring
    have hconc : (3 / 25 : ℝ) * (1 + t) - (4 / 5) * (19 / 50 + (3 / 25) * t) ^ 2 =
        (1 - t) * (56 / 12500) + t * (1 / 25) + (36 / 3125) * (t * (1 - t)) := by ring
    have hg : 0 ≤ (3 / 25 : ℝ) * (1 + t) - (4 / 5) * (19 / 50 + (3 / 25) * t) ^ 2 := by
      rw [hconc]
      have h1 : 0 ≤ t * (1 - t) := mul_nonneg ht0 (by linarith)
      nlinarith
    have hprod : 0 ≤ (1 - t) ^ 2 * ((3 / 25) * (1 + t) - (4 / 5) * (19 / 50 + (3 / 25) * t) ^ 2) :=
      mul_nonneg (sq_nonneg _) hg
    linarith
  by_contra hlt
  push Not at hlt
  have hstrict : (1 + t) * η + (4 / 5) * η ^ 2 < (1 + t) * η0 + (4 / 5) * η0 ^ 2 := by
    nlinarith
  linarith

/-- **Theorem 5 (Paper Theorem 1, sharper aligned projector deficit on `[0, 1]`)**:
Every `16 × 16` complex rank-five orthoprojector `P` with vanishing transverse one-body traces
and `t = |signedParity p| ≤ 1` satisfies
`A₁ ≤ 35 + t² - 2(1 - t)²(19 + 6 t)/50`. -/
theorem thm1_sharper_aligned_deficit_Icc01 (P : Matrix (Fin 16) (Fin 16) ℂ)
    (hH : Pᴴ = P) (hP2 : P * P = P) (hTr : Matrix.trace P = 5)
    (hTrans : HasZeroTransverseTraces P)
    (ht1 : |signedParity (fun x => (P x x).re)| ≤ 1) :
    let p : Fin 16 → ℝ := fun x => (P x x).re
    let t := |signedParity p|
    magNormSq p ≤ 35 + t ^ 2 - 2 * (1 - t) ^ 2 * (19 + 6 * t) / 50 := by
  set p : Fin 16 → ℝ := fun x => (P x x).re
  obtain ⟨π, c, hpar, hnorm, hm01, hm12, hm23⟩ := exists_cube_symm_canonical p
  have hsym := cube_symm_preserves_projector π c P hH hP2 hTr hTrans
  set P' : Matrix (Fin 16) (Fin 16) ℂ := Matrix.of fun x y => P (cubeAction π c x) (cubeAction π c y)
  set p' : Fin 16 → ℝ := fun x => (P' x x).re
  have hp'_eq : p' = fun y => p (cubeAction π c y) := rfl
  have hbasic := projector_entry_bounds_and_row_eq P' hsym.1 hsym.2.1
  have hsum' : ∑ x : Fin 16, p' x = 5 := by
    have hre := congrArg Complex.re hsym.2.2.1
    rw [Matrix.trace, Complex.re_sum] at hre
    simpa [Matrix.diag_apply, p', P'] using hre
  have ht0' : 0 ≤ signedParity p' := by rw [hp'_eq, hpar]; exact abs_nonneg _
  have ht1' : signedParity p' ≤ 1 := by rw [hp'_eq, hpar]; exact ht1
  have hgap := (canonical_diag_envelope_Icc01 p'
    (fun x => (hbasic.1 x).2.1) (fun x => (hbasic.1 x).2.2)
    hsum' ht0' ht1' hm01 hm12 hm23).2
  have hdef := sharper_transverse_row_deficit P' hsym.1 hsym.2.1 hsym.2.2.1
    hsym.2.2.2 ht0' ht1'
  have hη_nn : 0 ≤ etaDev p' (signedParity p') := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hη_lo := sharper_quadratic_deficit_lower ht0' ht1' hη_nn hdef
  have hbound' : magNormSq p' ≤ 35 + (signedParity p') ^ 2 -
      2 * (1 - signedParity p') ^ 2 * (19 + 6 * signedParity p') / 50 := by
    have h1 : 2 * (1 - signedParity p') *
        ((1 - signedParity p') * (19 / 50 + (3 / 25) * signedParity p')) ≤
        2 * (1 - signedParity p') * etaDev p' (signedParity p') :=
      mul_le_mul_of_nonneg_left hη_lo (by linarith)
    linarith
  rw [hp'_eq, hnorm, hpar] at hbound'
  exact hbound'

/-- **Theorem 6 (Paper Theorem 1, Eq. (1) — Sharper universal `A₁`–`A₄` bound)**:
For every `16 × 16` complex rank-five orthoprojector `P` with vanishing transverse one-body traces
and any `A₄ ≥ t²`, `A₁ ≤ 856/25 + (32/25) √A₄ + (18/25) A₄`. -/
theorem thm1_sharper_universal_A4 (P : Matrix (Fin 16) (Fin 16) ℂ)
    (hH : Pᴴ = P) (hP2 : P * P = P) (hTr : Matrix.trace P = 5)
    (hTrans : HasZeroTransverseTraces P)
    {A4 : ℝ} (hA4 : (signedParity (fun x => (P x x).re)) ^ 2 ≤ A4) :
    magNormSq (fun x => (P x x).re) ≤
      856 / 25 + (32 / 25) * Real.sqrt A4 + (18 / 25) * A4 := by
  set p : Fin 16 → ℝ := fun x => (P x x).re
  set t := |signedParity p|
  have ht0 : 0 ≤ t := abs_nonneg _
  have ht_sq : t ^ 2 ≤ A4 := by simpa [t, sq_abs] using hA4
  have htsqrt : t ≤ Real.sqrt A4 := by
    rw [← Real.sqrt_sq ht0]
    exact Real.sqrt_le_sqrt ht_sq
  by_cases h1 : t ≤ 1
  · have hrig := thm1_sharper_aligned_deficit_Icc01 P hH hP2 hTr hTrans h1
    have hexp : 35 + t ^ 2 - 2 * (1 - t) ^ 2 * (19 + 6 * t) / 50 =
        856 / 25 + (32 / 25) * t + (18 / 25) * t ^ 2 - (6 / 25) * t ^ 3 := by ring
    have hcub : 0 ≤ (6 / 25 : ℝ) * t ^ 3 := by positivity
    nlinarith
  · have hbasic := projector_entry_bounds_and_row_eq P hH hP2
    have hsum : ∑ x : Fin 16, p x = 5 := by
      have hre := congrArg Complex.re hTr
      rw [Matrix.trace, Complex.re_sum] at hre
      simpa [Matrix.diag_apply, p] using hre
    have henv := thm_diag_parity_envelope_upper p
      (fun x => (hbasic.1 x).2.1) (fun x => (hbasic.1 x).2.2) hsum
    have hF36 : diagEnvelope t ≤ 36 := by
      unfold diagEnvelope
      simp only [h1, ↓reduceIte]
      split_ifs with h3
      · have h1' : 1 < t := not_le.mp h1
        nlinarith [sq_nonneg (t - 2)]
      · have h3' : 3 < t := not_le.mp h3
        nlinarith [henv.2.1]
    have hA1_le_36 : magNormSq p ≤ 36 := le_trans henv.2.2 hF36
    have ht_ge1 : 1 ≤ t := le_of_not_ge h1
    have hsq_ge1 : 1 ≤ A4 := by nlinarith
    have hrt_ge1 : 1 ≤ Real.sqrt A4 := by linarith
    linarith

/-! ## Section 3: Star-branch and double-branch rigidity (Theorem 2) -/

/-- **Theorem 7 (Four linear bounds on aligned diagonal magnetizations)**:
For any diagonal contraction `p : Fin 16 → ℝ` with `0 ≤ p x ≤ 1` and `∑ p x = 5`, setting
`m j = mag p j` and `t = |signedParity p|`:
1. `m 0 ≤ 5`,
2. `m 0 + m 1 ≤ 8` and `m 0 + m 1 ≤ 9 - t`,
3. `m 0 + m 1 + m 2 ≤ 9`,
4. `m 0 + m 1 + m 2 + m 3 ≤ 9 + t`. -/
theorem ordered_mag_four_linear_bounds (p : Fin 16 → ℝ)
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∀ x, p x ≤ 1) (hsum : ∑ x : Fin 16, p x = 5) :
    let t := |signedParity p|
    mag p 0 ≤ 5 ∧
    mag p 0 + mag p 1 ≤ 8 ∧
    mag p 0 + mag p 1 ≤ 9 - t ∧
    mag p 0 + mag p 1 + mag p 2 ≤ 9 ∧
    mag p 0 + mag p 1 + mag p 2 + mag p 3 ≤ 9 + t := by
  set t := |signedParity p|
  -- 1. `mag p 0 ≤ 5`.
  have hm0 : mag p 0 ≤ 5 := by
    calc mag p 0 = ∑ x : Fin 16, p x * zVec x 0 := rfl
      _ ≤ ∑ x : Fin 16, p x * 1 := by
          refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hp0 x)
          fin_cases x <;> norm_num [zVec, cubeBit]
      _ = 5 := by simpa using hsum
  -- 2a. `mag p 0 + mag p 1 ≤ 8`.
  have hm01_8 : mag p 0 + mag p 1 ≤ 8 := by
    have hpt : ∀ x : Fin 16, p x * (zVec x 0 + zVec x 1) ≤
        if x ∈ ({0, 4, 8, 12} : Finset (Fin 16)) then 2 * p x else 0 := by
      intro x
      fin_cases x <;> simp [zVec, cubeBit] <;> linarith [hp0 _]
    have hsum_le : mag p 0 + mag p 1 ≤ ∑ x : Fin 16,
        if x ∈ ({0, 4, 8, 12} : Finset (Fin 16)) then 2 * p x else 0 := by
      have h1 : mag p 0 + mag p 1 = ∑ x : Fin 16, p x * (zVec x 0 + zVec x 1) := by
        unfold mag; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [h1]; exact Finset.sum_le_sum fun x _ => hpt x
    have h4 : ∑ x : Fin 16, (if x ∈ ({0, 4, 8, 12} : Finset (Fin 16)) then 2 * p x else 0) =
        2 * (p 0 + p 4 + p 8 + p 12) := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      simp [Finset.sum_insert, Finset.sum_singleton]; ring
    linarith [hp1 0, hp1 4, hp1 8, hp1 12]
  -- 2b. `mag p 0 + mag p 1 ≤ 9 - t` (both `+ signedParity p` and `- signedParity p` bounded by `9`).
  have hm01_plus : mag p 0 + mag p 1 + signedParity p ≤ 9 := by
    have hpt : ∀ x : Fin 16, p x * (zVec x 0 + zVec x 1 + paritySign x) ≤
        p x + (if x ∈ ({0, 12} : Finset (Fin 16)) then 2 * p x else 0) := by
      intro x
      fin_cases x <;> simp [zVec, paritySign, cubeBit, Fin.prod_univ_four] <;> linarith [hp0 _]
    have h1 : mag p 0 + mag p 1 + signedParity p =
        ∑ x : Fin 16, p x * (zVec x 0 + zVec x 1 + paritySign x) := by
      unfold mag signedParity; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    have h2 : ∑ x : Fin 16, (p x + if x ∈ ({0, 12} : Finset (Fin 16)) then 2 * p x else 0) =
        5 + 2 * (p 0 + p 12) := by
      rw [Finset.sum_add_distrib, hsum, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.univ_inter]
      simp [Finset.sum_insert, Finset.sum_singleton]; ring
    have hle := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hpt x
    linarith [hp1 0, hp1 12]
  have hm01_minus : mag p 0 + mag p 1 - signedParity p ≤ 9 := by
    have hpt : ∀ x : Fin 16, p x * (zVec x 0 + zVec x 1 - paritySign x) ≤
        p x + (if x ∈ ({4, 8} : Finset (Fin 16)) then 2 * p x else 0) := by
      intro x
      fin_cases x <;> simp [zVec, paritySign, cubeBit, Fin.prod_univ_four] <;> linarith [hp0 _]
    have h1 : mag p 0 + mag p 1 - signedParity p =
        ∑ x : Fin 16, p x * (zVec x 0 + zVec x 1 - paritySign x) := by
      unfold mag signedParity; rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    have h2 : ∑ x : Fin 16, (p x + if x ∈ ({4, 8} : Finset (Fin 16)) then 2 * p x else 0) =
        5 + 2 * (p 4 + p 8) := by
      rw [Finset.sum_add_distrib, hsum, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.univ_inter]
      simp [Finset.sum_insert, Finset.sum_singleton]; ring
    have hle := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hpt x
    linarith [hp1 4, hp1 8]
  have hm01_t : mag p 0 + mag p 1 ≤ 9 - t := by
    rcases le_or_gt 0 (signedParity p) with hs | hs
    · rw [show t = signedParity p from abs_of_nonneg hs]; linarith
    · rw [show t = -signedParity p from abs_of_neg hs]; linarith
  -- 3. `mag p 0 + mag p 1 + mag p 2 ≤ 9`.
  have hm012 : mag p 0 + mag p 1 + mag p 2 ≤ 9 := by
    have hpt : ∀ x : Fin 16, p x * (zVec x 0 + zVec x 1 + zVec x 2) ≤
        p x + (if x ∈ ({0, 8} : Finset (Fin 16)) then 2 * p x else 0) := by
      intro x
      fin_cases x <;> simp [zVec, cubeBit] <;> linarith [hp0 _]
    have h1 : mag p 0 + mag p 1 + mag p 2 =
        ∑ x : Fin 16, p x * (zVec x 0 + zVec x 1 + zVec x 2) := by
      unfold mag; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    have h2 : ∑ x : Fin 16, (p x + if x ∈ ({0, 8} : Finset (Fin 16)) then 2 * p x else 0) =
        5 + 2 * (p 0 + p 8) := by
      rw [Finset.sum_add_distrib, hsum, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.univ_inter]
      simp [Finset.sum_insert, Finset.sum_singleton]; ring
    have hle := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hpt x
    linarith [hp1 0, hp1 8]
  -- 4. `mag p 0 + mag p 1 + mag p 2 + mag p 3 ≤ 9 + t`.
  have hm0123 : mag p 0 + mag p 1 + mag p 2 + mag p 3 ≤ 9 + t := by
    have hpt : ∀ x : Fin 16, p x * (zVec x 0 + zVec x 1 + zVec x 2 + zVec x 3) ≤
        (if isEven x then 0 else 2 * p x) + (if x = 0 then 4 * p x else 0) := by
      intro x
      fin_cases x <;> simp [zVec, isEven, cubeBit] <;> linarith [hp0 _]
    have h1 : mag p 0 + mag p 1 + mag p 2 + mag p 3 =
        ∑ x : Fin 16, p x * (zVec x 0 + zVec x 1 + zVec x 2 + zVec x 3) := by
      unfold mag
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    have hmasses := even_odd_masses_local p hsum
    have h2 : ∑ x : Fin 16,
        ((if isEven x then (0 : ℝ) else 2 * p x) + (if x = 0 then 4 * p x else 0)) =
        2 * (∑ x ∈ oddSet, p x) + 4 * p 0 := by
      rw [Finset.sum_add_distrib]
      have ha : ∑ x : Fin 16, (if isEven x then (0 : ℝ) else 2 * p x) =
          2 * ∑ x ∈ oddSet, p x := by
        rw [Finset.mul_sum, oddSet, Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => by cases isEven x <;> simp
      have hb : ∑ x : Fin 16, (if x = 0 then 4 * p x else 0) = 4 * p 0 := by simp
      rw [ha, hb]
    have hle := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hpt x
    have hneg : -signedParity p ≤ t := neg_le_abs (signedParity p)
    linarith [hmasses.2, hp1 0]
  exact ⟨hm0, hm01_8, hm01_t, hm012, hm0123⟩

/-- Core algebraic reduction for the star polytope:
`m₁² + m₂² + m₃² + m₄² ≤ S²/3 + (2/3) d² + m₄²` with `S = m₁ + m₂ + m₃` and `d = m₁ - m₃`. -/
private lemma star_quad_reduction {m1 m2 m3 m4 : ℝ}
    (h12 : m2 ≤ m1) (h23 : m3 ≤ m2) (h34 : m4 ≤ m3) (hstar : m1 ≤ m3 + m4) :
    let S := m1 + m2 + m3
    let d := m1 - m3
    0 ≤ d ∧ d ≤ m4 ∧ d ≤ S - 3 * m4 ∧ 3 * m4 ≤ S ∧
    m1 ^ 2 + m2 ^ 2 + m3 ^ 2 + m4 ^ 2 ≤ S ^ 2 / 3 + (2 / 3) * d ^ 2 + m4 ^ 2 := by
  dsimp only
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
  have hprod : 0 ≤ (m1 - m2) * (m2 - m3) := mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- **Theorem 8 (Star polytope quadratic bound on `t ∈ [0, 1]`)**:
On the star polytope `m₁ ≥ m₂ ≥ m₃ ≥ m₄ ≥ 0`, `m₁ ≤ m₃ + m₄`, `m₁ + m₂ + m₃ ≤ 9`,
`m₁ + m₂ + m₃ + m₄ ≤ 9 + t` with `0 ≤ t ≤ 1`, we have `‖m‖² ≤ 27 + (5/3) t²`. -/
theorem star_polytope_quad_Icc01 {m1 m2 m3 m4 t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hm4 : 0 ≤ m4) (h34 : m4 ≤ m3) (h23 : m3 ≤ m2) (h12 : m2 ≤ m1)
    (hstar : m1 ≤ m3 + m4) (hS9 : m1 + m2 + m3 ≤ 9) (hS4 : m1 + m2 + m3 + m4 ≤ 9 + t) :
    m1 ^ 2 + m2 ^ 2 + m3 ^ 2 + m4 ^ 2 ≤ 27 + (5 / 3) * t ^ 2 := by
  obtain ⟨hd0, hdm4, hdS, h3m4, hred⟩ := star_quad_reduction h12 h23 h34 hstar
  set S := m1 + m2 + m3
  set d := m1 - m3
  have hS0 : 0 ≤ S := by linarith
  by_cases hm4t : m4 ≤ t
  · have h1 : S ^ 2 ≤ 9 ^ 2 := by nlinarith
    have h2 : d ^ 2 ≤ m4 ^ 2 := by nlinarith
    have h3 : m4 ^ 2 ≤ t ^ 2 := by nlinarith
    nlinarith
  · push Not at hm4t
    have hSu : S ≤ 9 + t - m4 := by linarith
    have hS_sq : S ^ 2 ≤ (9 + t - m4) ^ 2 := by nlinarith
    have h725 : (7 / 25 : ℝ) * (9 + t) ^ 2 ≤ 27 + (5 / 3) * t ^ 2 := by
      have hid : 27 + (5 / 3) * t ^ 2 - (7 / 25) * (9 + t) ^ 2 =
          (50 + (1 - t) * (274 - 104 * t)) / 75 := by ring
      have hpos : 0 ≤ (1 - t) * (274 - 104 * t) := mul_nonneg (by linarith) (by linarith)
      linarith
    by_cases h5 : 5 * m4 ≤ 9 + t
    · -- Convex quadratic `(9 + t - m4)²/3 + (5/3) m4²` on `m4 ∈ [t, (9 + t)/5]`.
      have h2 : d ^ 2 ≤ m4 ^ 2 := by nlinarith
      have hconv : (9 + t - m4) ^ 2 / 3 + (5 / 3) * m4 ^ 2 ≤
          max (27 + (5 / 3) * t ^ 2) ((7 / 25) * (9 + t) ^ 2) := by
        have hdiff : (m4 - t) * ((9 + t) / 5 - m4) ≥ 0 := mul_nonneg (by linarith) (by linarith)
        -- Linear interpolation on `[t, (9+t)/5]` lies above the convex quadratic.
        have hpos_len : 0 < (9 + t) / 5 - t := by linarith
        have hlin : ((9 + t) / 5 - t) * ((9 + t - m4) ^ 2 / 3 + (5 / 3) * m4 ^ 2) ≤
            ((9 + t) / 5 - m4) * (27 + (5 / 3) * t ^ 2) +
            (m4 - t) * ((7 / 25) * (9 + t) ^ 2) := by
          have hid : ((9 + t) / 5 - m4) * (27 + (5 / 3) * t ^ 2) +
              (m4 - t) * ((7 / 25) * (9 + t) ^ 2) -
              ((9 + t) / 5 - t) * ((9 + t - m4) ^ 2 / 3 + (5 / 3) * m4 ^ 2) =
              2 * ((9 + t) / 5 - t) * (m4 - t) * ((9 + t) / 5 - m4) := by ring
          nlinarith
        have hmax : ((9 + t) / 5 - m4) * (27 + (5 / 3) * t ^ 2) +
            (m4 - t) * ((7 / 25) * (9 + t) ^ 2) ≤
            ((9 + t) / 5 - t) * max (27 + (5 / 3) * t ^ 2) ((7 / 25) * (9 + t) ^ 2) := by
          have hA : ((9 + t) / 5 - m4) * (27 + (5 / 3) * t ^ 2) ≤
              ((9 + t) / 5 - m4) * max (27 + (5 / 3) * t ^ 2) ((7 / 25) * (9 + t) ^ 2) :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
          have hB : (m4 - t) * ((7 / 25) * (9 + t) ^ 2) ≤
              (m4 - t) * max (27 + (5 / 3) * t ^ 2) ((7 / 25) * (9 + t) ^ 2) :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)
          linarith
        nlinarith
      have hmax_eq : max (27 + (5 / 3) * t ^ 2) ((7 / 25) * (9 + t) ^ 2) = 27 + (5 / 3) * t ^ 2 :=
        max_eq_left h725
      rw [hmax_eq] at hconv
      nlinarith
    · -- `9 + t < 5 m4` and `4 m4 ≤ 9 + t`: use `d ≤ 9 + t - 4 m4`.
      push Not at h5
      have hd_le : d ≤ 9 + t - 4 * m4 := by linarith
      have hd_sq : d ^ 2 ≤ (9 + t - 4 * m4) ^ 2 := by nlinarith
      have hsub : (9 + t - m4) ^ 2 / 3 + (2 / 3) * (9 + t - 4 * m4) ^ 2 + m4 ^ 2 ≤
          (7 / 25) * (9 + t) ^ 2 := by
        have hid : (7 / 25) * (9 + t) ^ 2 -
            ((9 + t - m4) ^ 2 / 3 + (2 / 3) * (9 + t - 4 * m4) ^ 2 + m4 ^ 2) =
            (12 / 50) * (5 * m4 - (9 + t)) * (3 * (9 + t) - 10 * m4) := by ring
        have h4m4 : 4 * m4 ≤ 9 + t := by linarith
        have hpos : 0 ≤ (5 * m4 - (9 + t)) * (3 * (9 + t) - 10 * m4) :=
          mul_nonneg (by linarith) (by linarith)
        linarith
      nlinarith

/-- **Theorem 9 (Star polytope quadratic bound on `t ∈ [1, 3]`)**:
On the star polytope `m₁ ≥ m₂ ≥ m₃ ≥ m₄ ≥ 0`, `m₁ ≤ m₃ + m₄`, `m₁ + m₂ + m₃ ≤ 9`,
`m₁ + m₂ + m₃ + m₄ ≤ 9 + t` with `1 ≤ t ≤ 3`, we have `‖m‖² ≤ 27 + (7/4) t²`. -/
theorem star_polytope_quad_Icc13 {m1 m2 m3 m4 t : ℝ}
    (ht1 : 1 ≤ t) (ht3 : t ≤ 3)
    (hm4 : 0 ≤ m4) (h34 : m4 ≤ m3) (h23 : m3 ≤ m2) (h12 : m2 ≤ m1)
    (hstar : m1 ≤ m3 + m4) (hS9 : m1 + m2 + m3 ≤ 9) (hS4 : m1 + m2 + m3 + m4 ≤ 9 + t) :
    m1 ^ 2 + m2 ^ 2 + m3 ^ 2 + m4 ^ 2 ≤ 27 + (7 / 4) * t ^ 2 := by
  obtain ⟨hd0, hdm4, hdS, h3m4, hred⟩ := star_quad_reduction h12 h23 h34 hstar
  set S := m1 + m2 + m3
  set d := m1 - m3
  have hS0 : 0 ≤ S := by linarith
  by_cases hm4t : m4 ≤ t
  · have h1 : S ^ 2 ≤ 9 ^ 2 := by nlinarith
    by_cases h94 : 4 * m4 ≤ 9
    · have h2 : d ^ 2 ≤ m4 ^ 2 := by nlinarith
      have h3 : m4 ^ 2 ≤ t ^ 2 := by nlinarith
      nlinarith
    · push Not at h94
      have hd_le : d ≤ 9 - 3 * m4 := by linarith
      have hd_sq : d ^ 2 ≤ (9 - 3 * m4) ^ 2 := by nlinarith
      have hm4_le3 : m4 ≤ 3 := by linarith
      have hconc : (27 : ℝ) + (2 / 3) * (9 - 3 * m4) ^ 2 + m4 ^ 2 ≤ 27 + (7 / 4) * m4 ^ 2 := by
        have hid : (27 + (7 / 4) * m4 ^ 2) - (27 + (2 / 3) * (9 - 3 * m4) ^ 2 + m4 ^ 2) =
            (1 / 4) * (4 * m4 - 9) * (3 - m4) * 0 +
            ((3 - m4) * (27 / 64) + (4 * m4 - 9) * (9 / 4) +
             (21 / 16) * (4 * m4 - 9) * (3 - m4)) := by ring
        have hpos : 0 ≤ (4 * m4 - 9) * (3 - m4) := mul_nonneg (by linarith) (by linarith)
        linarith
      have h3 : m4 ^ 2 ≤ t ^ 2 := by nlinarith
      nlinarith
  · push Not at hm4t
    have hSu : S ≤ 9 + t - m4 := by linarith
    have hS_sq : S ^ 2 ≤ (9 + t - m4) ^ 2 := by nlinarith
    -- Exact tangent square `(3/100)(7 t - 12)² ≥ 0`!
    have h725 : (7 / 25 : ℝ) * (9 + t) ^ 2 ≤ 27 + (7 / 4) * t ^ 2 := by
      have hid : 27 + (7 / 4) * t ^ 2 - (7 / 25) * (9 + t) ^ 2 =
          (3 / 100) * (7 * t - 12) ^ 2 := by ring
      nlinarith [sq_nonneg (7 * t - 12)]
    by_cases h5 : 5 * m4 ≤ 9 + t
    · have h2 : d ^ 2 ≤ m4 ^ 2 := by nlinarith
      have hpos_len : 0 < (9 + t) / 5 - t := by linarith
      have hlin : ((9 + t) / 5 - t) * ((9 + t - m4) ^ 2 / 3 + (5 / 3) * m4 ^ 2) ≤
          ((9 + t) / 5 - m4) * (27 + (5 / 3) * t ^ 2) +
          (m4 - t) * ((7 / 25) * (9 + t) ^ 2) := by
        have hid : ((9 + t) / 5 - m4) * (27 + (5 / 3) * t ^ 2) +
            (m4 - t) * ((7 / 25) * (9 + t) ^ 2) -
            ((9 + t) / 5 - t) * ((9 + t - m4) ^ 2 / 3 + (5 / 3) * m4 ^ 2) =
            2 * ((9 + t) / 5 - t) * (m4 - t) * ((9 + t) / 5 - m4) := by ring
        have hprod : 0 ≤ (m4 - t) * ((9 + t) / 5 - m4) := mul_nonneg (by linarith) (by linarith)
        nlinarith
      have h53 : 27 + (5 / 3) * t ^ 2 ≤ 27 + (7 / 4) * t ^ 2 := by nlinarith [sq_nonneg t]
      have hbound : ((9 + t) / 5 - m4) * (27 + (5 / 3) * t ^ 2) +
          (m4 - t) * ((7 / 25) * (9 + t) ^ 2) ≤
          ((9 + t) / 5 - t) * (27 + (7 / 4) * t ^ 2) := by
        have hA : ((9 + t) / 5 - m4) * (27 + (5 / 3) * t ^ 2) ≤
            ((9 + t) / 5 - m4) * (27 + (7 / 4) * t ^ 2) :=
          mul_le_mul_of_nonneg_left h53 (by linarith)
        have hB : (m4 - t) * ((7 / 25) * (9 + t) ^ 2) ≤
            (m4 - t) * (27 + (7 / 4) * t ^ 2) :=
          mul_le_mul_of_nonneg_left h725 (by linarith)
        linarith
      nlinarith
    · push Not at h5
      have hd_le : d ≤ 9 + t - 4 * m4 := by linarith
      have hd_sq : d ^ 2 ≤ (9 + t - 4 * m4) ^ 2 := by nlinarith
      have hsub : (9 + t - m4) ^ 2 / 3 + (2 / 3) * (9 + t - 4 * m4) ^ 2 + m4 ^ 2 ≤
          (7 / 25) * (9 + t) ^ 2 := by
        have hid : (7 / 25) * (9 + t) ^ 2 -
            ((9 + t - m4) ^ 2 / 3 + (2 / 3) * (9 + t - 4 * m4) ^ 2 + m4 ^ 2) =
            (12 / 50) * (5 * m4 - (9 + t)) * (3 * (9 + t) - 10 * m4) := by ring
        have h4m4 : 4 * m4 ≤ 9 + t := by linarith
        have hpos : 0 ≤ (5 * m4 - (9 + t)) * (3 * (9 + t) - 10 * m4) :=
          mul_nonneg (by linarith) (by linarith)
        linarith
      nlinarith

/-- **Theorem 10 (Paper Theorem 2 — Star-branch `A₁` upper bound for all `t ∈ [0, 5]`)**:
For any diagonal contraction `p : Fin 16 → ℝ` (`0 ≤ p x ≤ 1`, `∑ p x = 5`) whose ordered
nonnegative magnetizations satisfy `m 0 ≥ m 1 ≥ m 2 ≥ m 3 ≥ 0` and the star condition
`m 0 ≤ m 2 + m 3`, we have `A₁ ≤ 27 + (7/4) t²` (where `t = |signedParity p|`) and hence
`A₁ ≤ 27 + (7/4) A₄` for every `A₄ ≥ t²`. -/
theorem thm2_star_branch_A1_bound (p : Fin 16 → ℝ)
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∀ x, p x ≤ 1) (hsum : ∑ x : Fin 16, p x = 5)
    (hm3 : 0 ≤ mag p 3) (h23 : mag p 3 ≤ mag p 2) (h12 : mag p 2 ≤ mag p 1)
    (h01 : mag p 1 ≤ mag p 0) (hstar : mag p 0 ≤ mag p 2 + mag p 3)
    {A4 : ℝ} (hA4 : (signedParity p) ^ 2 ≤ A4) :
    let t := |signedParity p|
    magNormSq p ≤ 27 + (7 / 4) * t ^ 2 ∧
    magNormSq p ≤ 27 + (7 / 4) * A4 := by
  set t := |signedParity p|
  have ht0 : 0 ≤ t := abs_nonneg _
  have ht_sq : t ^ 2 ≤ A4 := by simpa [t, sq_abs] using hA4
  have hnorm_eq : magNormSq p =
      mag p 0 ^ 2 + mag p 1 ^ 2 + mag p 2 ^ 2 + mag p 3 ^ 2 := by
    unfold magNormSq; simp [Fin.sum_univ_four]
  have hlin := ordered_mag_four_linear_bounds p hp0 hp1 hsum
  have hbound : magNormSq p ≤ 27 + (7 / 4) * t ^ 2 := by
    by_cases h1 : t ≤ 1
    · have hq := star_polytope_quad_Icc01 ht0 h1 hm3 h23 h12 h01 hstar hlin.2.2.2.1 hlin.2.2.2.2
      rw [hnorm_eq]; nlinarith [sq_nonneg t]
    · by_cases h3 : t ≤ 3
      · have hq := star_polytope_quad_Icc13 (le_of_not_ge h1) h3 hm3 h23 h12 h01 hstar
          hlin.2.2.2.1 hlin.2.2.2.2
        rw [hnorm_eq]; exact hq
      · have henv := thm_diag_parity_envelope_upper p hp0 hp1 hsum
        have hF36 : diagEnvelope t ≤ 36 := by
          unfold diagEnvelope
          simp only [h1, h3, ↓reduceIte]
          have h3' : 3 < t := not_le.mp h3
          nlinarith [henv.2.1]
        have hA1_36 : magNormSq p ≤ 36 := le_trans henv.2.2 hF36
        have ht3 : 3 ≤ t := le_of_not_ge h3
        nlinarith
  exact ⟨hbound, by linarith⟩

/-- **Theorem 11 (Paper Theorem 2 — Double-branch maximal magnetization lower bound)**:
For any diagonal contraction `p : Fin 16 → ℝ` (`0 ≤ p x ≤ 1`, `∑ p x = 5`) with ordered
nonnegative magnetizations `m 0 ≥ m 1 ≥ m 2 ≥ m 3 ≥ 0` in the double branch (`m 0 ≥ m 2 + m 3`),
writing `d = 36 - A₁`, we have `m 0 ≥ 5 - d / 2`. -/
theorem thm2_double_branch_m1_lower (p : Fin 16 → ℝ)
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∀ x, p x ≤ 1) (hsum : ∑ x : Fin 16, p x = 5)
    (hm3 : 0 ≤ mag p 3) (h23 : mag p 3 ≤ mag p 2) (h12 : mag p 2 ≤ mag p 1)
    (h01 : mag p 1 ≤ mag p 0) (hdbl : mag p 2 + mag p 3 ≤ mag p 0) :
    5 - (36 - magNormSq p) / 2 ≤ mag p 0 := by
  let S5 : Finset (Fin 16) := {0, 2, 4, 8, 12}
  let m0 := mag p 0
  let m1 := mag p 1
  let m2 := mag p 2
  let m3 := mag p 3
  -- Step 1: `m · (5, 3, 1, 1) ≥ ‖m‖² = A₁` by the bathtub inequality on `S5`.
  let score : Fin 16 → ℝ := fun x => m0 * zVec x 0 + m1 * zVec x 1 + m2 * zVec x 2 + m3 * zVec x 3
  let M : ℝ := min (score 2) (score 12)
  have hS5_ge : ∀ x ∈ S5, M ≤ score x := by
    intro x hx
    simp only [S5, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · refine le_trans (min_le_left _ _) ?_
      simp only [score, zVec, cubeBit]; norm_num; linarith
    · exact min_le_left _ _
    · refine le_trans (min_le_right _ _) ?_
      simp only [score, zVec, cubeBit]; norm_num; linarith
    · refine le_trans (min_le_right _ _) ?_
      simp only [score, zVec, cubeBit]; norm_num; linarith
    · exact min_le_right _ _
  have hS5_le : ∀ x ∉ S5, score x ≤ M := by
    intro x hx
    fin_cases x <;>
      first
      | exact absurd (by decide : _ ∈ S5) hx
      | (refine le_min ?_ ?_ <;> (simp only [score, zVec, cubeBit]; norm_num; linarith))
  have hbat : ∑ x : Fin 16, p x * score x ≤ ∑ x ∈ S5, score x := by
    have hdiff : ∑ x ∈ S5, score x - ∑ x : Fin 16, p x * score x =
        ∑ x ∈ S5, (1 - p x) * (score x - M) +
        ∑ x ∈ Finset.univ \ S5, p x * (M - score x) := by
      have hcard : (S5.card : ℝ) = 5 := by decide
      have hsum_split : ∑ x : Fin 16, p x * score x =
          ∑ x ∈ S5, p x * score x + ∑ x ∈ Finset.univ \ S5, p x * score x :=
        (Finset.sum_sdiff (Finset.subset_univ S5)).symm
      have hp_split : ∑ x ∈ S5, p x + ∑ x ∈ Finset.univ \ S5, p x = 5 := by
        rw [Finset.sum_sdiff (Finset.subset_univ S5), hsum]
      have hA : ∑ x ∈ S5, (1 - p x) * (score x - M) =
          ∑ x ∈ S5, score x - ∑ x ∈ S5, p x * score x -
          M * (5 - ∑ x ∈ S5, p x) := by
        have h1 : ∑ x ∈ S5, (1 - p x) * (score x - M) =
            ∑ x ∈ S5, (score x - p x * score x - M * (1 - p x)) :=
          Finset.sum_congr rfl fun x _ => by ring
        rw [h1, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
      have hB : ∑ x ∈ Finset.univ \ S5, p x * (M - score x) =
          M * ∑ x ∈ Finset.univ \ S5, p x - ∑ x ∈ Finset.univ \ S5, p x * score x := by
        have h1 : ∑ x ∈ Finset.univ \ S5, p x * (M - score x) =
            ∑ x ∈ Finset.univ \ S5, (M * p x - p x * score x) :=
          Finset.sum_congr rfl fun x _ => by ring
        rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
      linarith
    have h1 : 0 ≤ ∑ x ∈ S5, (1 - p x) * (score x - M) :=
      Finset.sum_nonneg fun x hx => mul_nonneg (by linarith [hp1 x]) (by linarith [hS5_ge x hx])
    have h2 : 0 ≤ ∑ x ∈ Finset.univ \ S5, p x * (M - score x) :=
      Finset.sum_nonneg fun x hx =>
        mul_nonneg (hp0 x) (by linarith [hS5_le x (Finset.mem_sdiff.mp hx).2])
    linarith
  have hLHS : ∑ x : Fin 16, p x * score x = magNormSq p := by
    have h1 : ∑ x : Fin 16, p x * score x =
        m0 * mag p 0 + m1 * mag p 1 + m2 * mag p 2 + m3 * mag p 3 := by
      unfold mag
      simp only [score, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; · congr 1; · congr 1
        · refine Finset.sum_congr rfl fun x _ => by ring
        · refine Finset.sum_congr rfl fun x _ => by ring
        · refine Finset.sum_congr rfl fun x _ => by ring
      · refine Finset.sum_congr rfl fun x _ => by ring
    rw [h1]; unfold magNormSq; simp [Fin.sum_univ_four, m0, m1, m2, m3]; ring
  have hRHS : ∑ x ∈ S5, score x = 5 * m0 + 3 * m1 + m2 + m3 := by
    simp only [S5, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.sum_singleton, score, zVec, cubeBit]
    norm_num; ring
  have hdot_ge : magNormSq p ≤ 5 * m0 + 3 * m1 + m2 + m3 := by linarith
  -- Step 2: `36 - (5 m0 + 3 m1 + m2 + m3) ≥ 2 (5 - m0)`.
  let s : Fin 16 → ℝ := fun x => 5 * zVec x 0 + 3 * zVec x 1 + zVec x 2 + zVec x 3
  have hs_dot : ∑ x : Fin 16, p x * s x = 5 * m0 + 3 * m1 + m2 + m3 := by
    unfold mag
    simp only [s, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    have h0 : ∑ x : Fin 16, p x * (5 * zVec x 0) = 5 * ∑ x : Fin 16, p x * zVec x 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
    have h1 : ∑ x : Fin 16, p x * (3 * zVec x 1) = 3 * ∑ x : Fin 16, p x * zVec x 1 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
    rw [h0, h1]
  have hs_S5 : ∑ x ∈ S5, s x = 36 := by
    simp only [S5, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.sum_singleton, s, zVec, cubeBit]
    norm_num
  have hpt_gap : ∀ x : Fin 16,
      (if x ∈ S5 then (1 - p x) * s x else -p x * s x) ≥
      (if x ∈ S5 then 4 * (1 - p x) else
        if cubeBit x 0 then 0 else -2 * p x) := by
    intro x
    fin_cases x <;>
      simp [S5, s, zVec, cubeBit] <;> linarith [hp0 _, hp1 _]
  have hgap_eq : 36 - (5 * m0 + 3 * m1 + m2 + m3) =
      ∑ x : Fin 16, (if x ∈ S5 then (1 - p x) * s x else -p x * s x) := by
    rw [← hs_S5, ← hs_dot]
    have h1 : ∑ x : Fin 16, (if x ∈ S5 then (1 - p x) * s x else -p x * s x) =
        ∑ x ∈ S5, (1 - p x) * s x + ∑ x ∈ Finset.univ \ S5, (-p x * s x) := by
      rw [← Finset.sum_sdiff (Finset.subset_univ S5)]
      congr 1
      · refine Finset.sum_congr rfl fun x hx => by simp [hx]
      · refine Finset.sum_congr rfl fun x hx => by simp [(Finset.mem_sdiff.mp hx).2]
    rw [h1]
    have h2 : ∑ x ∈ S5, (1 - p x) * s x = ∑ x ∈ S5, s x - ∑ x ∈ S5, p x * s x := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun x _ => by ring
    have h3 : ∑ x ∈ Finset.univ \ S5, (-p x * s x) = -(∑ x ∈ Finset.univ \ S5, p x * s x) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun x _ => by ring
    have h4 : ∑ x : Fin 16, p x * s x =
        ∑ x ∈ S5, p x * s x + ∑ x ∈ Finset.univ \ S5, p x * s x :=
      (Finset.sum_sdiff (Finset.subset_univ S5)).symm
    linarith
  have hlow_sum : ∑ x : Fin 16,
      (if x ∈ S5 then 4 * (1 - p x) else if cubeBit x 0 then 0 else -2 * p x) =
      2 * (5 - m0) + 2 * (p 6 + p 10 + p 14) := by
    have hm0_exp : m0 = ∑ x : Fin 16, p x * zVec x 0 := rfl
    have htot := hsum
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, S5, cubeBit, zVec] at hm0_exp htot ⊢
    norm_num at hm0_exp htot ⊢
    linarith
  have hge := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hpt_gap x
  linarith [hp0 6, hp0 10, hp0 14]

/-- **Theorem 12 (Paper Theorem 2 — Combined `(d, A₄)` inequalities)**:
For every `16 × 16` complex rank-five orthoprojector `P` with vanishing transverse one-body traces,
setting `p x = (P x x).re`, `d = 36 - magNormSq p`, and any `A₄ ≥ (signedParity p)²`:
1. Universally, `d + (91/50) A₄ ≥ 57/40`.
2. If the ordered nonnegative magnetizations lie in the star branch (`m 0 ≤ m 2 + m 3`), then
   `d + (91/50) A₄ ≥ 9`. -/
theorem thm2_combined_d_A4_bounds (P : Matrix (Fin 16) (Fin 16) ℂ)
    (hH : Pᴴ = P) (hP2 : P * P = P) (hTr : Matrix.trace P = 5)
    (hTrans : HasZeroTransverseTraces P)
    {A4 : ℝ} (hA4 : (signedParity (fun x => (P x x).re)) ^ 2 ≤ A4) :
    let p : Fin 16 → ℝ := fun x => (P x x).re
    let d := 36 - magNormSq p
    (57 / 40 : ℝ) ≤ d + (91 / 50) * A4 ∧
    (0 ≤ mag p 3 → mag p 3 ≤ mag p 2 → mag p 2 ≤ mag p 1 → mag p 1 ≤ mag p 0 →
      mag p 0 ≤ mag p 2 + mag p 3 → (9 : ℝ) ≤ d + (91 / 50) * A4) := by
  set p : Fin 16 → ℝ := fun x => (P x x).re
  set t := |signedParity p|
  have ht0 : 0 ≤ t := abs_nonneg _
  have ht_sq : t ^ 2 ≤ A4 := by simpa [t, sq_abs] using hA4
  have hbasic := projector_entry_bounds_and_row_eq P hH hP2
  have hsum : ∑ x : Fin 16, p x = 5 := by
    have hre := congrArg Complex.re hTr
    rw [Matrix.trace, Complex.re_sum] at hre
    simpa [Matrix.diag_apply, p] using hre
  refine ⟨?_, ?_⟩
  · by_cases h1 : t ≤ 1
    · have hrig := thm1_sharper_aligned_deficit_Icc01 P hH hP2 hTr hTrans h1
      have hid : 36 - (35 + t ^ 2 - 2 * (1 - t) ^ 2 * (19 + 6 * t) / 50) + (91 / 50) * t ^ 2 -
          57 / 40 = (t - 1 / 2) ^ 2 * (6 * t / 25 + 67 / 50) := by ring
      have hnn : 0 ≤ (t - 1 / 2) ^ 2 * (6 * t / 25 + 67 / 50) :=
        mul_nonneg (sq_nonneg _) (by linarith)
      nlinarith
    · have henv := thm_diag_parity_envelope_upper p
        (fun x => (hbasic.1 x).2.1) (fun x => (hbasic.1 x).2.2) hsum
      have hF36 : diagEnvelope t ≤ 36 := by
        unfold diagEnvelope
        simp only [h1, ↓reduceIte]
        split_ifs with h3
        · have h1' : 1 < t := not_le.mp h1
          nlinarith [sq_nonneg (t - 2)]
        · have h3' : 3 < t := not_le.mp h3
          nlinarith [henv.2.1]
      have hA1_36 : magNormSq p ≤ 36 := le_trans henv.2.2 hF36
      have ht_ge1 : 1 ≤ t := le_of_not_ge h1
      have hA4_ge1 : 1 ≤ A4 := by nlinarith
      linarith
  · intro hm3 h23 h12 h01 hstar
    have hst := (thm2_star_branch_A1_bound p
      (fun x => (hbasic.1 x).2.1) (fun x => (hbasic.1 x).2.2) hsum
      hm3 h23 h12 h01 hstar hA4).2
    have hA4_nn : 0 ≤ A4 := le_trans (sq_nonneg _) hA4
    linarith

/-! ## Section 4: Sharper universal & star witnesses and Bell-endpoint Corollary -/

/-- Sharper universal signed witness bound `V_sharp = 856 α / 25 + (32 α / 25)² / (4 (γ - 18 α / 25))`. -/
noncomputable def sharperWitnessV (α γ : ℝ) : ℝ :=
  856 * α / 25 + (32 * α / 25) ^ 2 / (4 * (γ - 18 * α / 25))

/-- **Theorem 13 (Paper Corollary — Star-branch and sharper universal witness bounds)**:
For any `16 × 16` complex rank-five orthoprojector `P` with vanishing transverse one-body traces,
`A₃ ≥ 0`, and `A₄ ≥ (signedParity p)²`:
1. At `(α, β, γ) = (100, 131, 514)`, `Ψ_{100,131,514} ≤ 758752 / 221` universally.
2. On the star branch (`m 0 ≥ m 1 ≥ m 2 ≥ m 3 ≥ 0` and `m 0 ≤ m 2 + m 3`),
   `Ψ_{100,131,514} ≤ 2700`. -/
theorem cor_sharper_universal_and_star_witness (P : Matrix (Fin 16) (Fin 16) ℂ)
    (hH : Pᴴ = P) (hP2 : P * P = P) (hTr : Matrix.trace P = 5)
    (hTrans : HasZeroTransverseTraces P)
    {A3 A4 : ℝ} (hA3 : 0 ≤ A3)
    (hA4 : (signedParity (fun x => (P x x).re)) ^ 2 ≤ A4) :
    let p : Fin 16 → ℝ := fun x => (P x x).re
    sharperWitnessV 100 514 = 758752 / 221 ∧
    psiWeighted 100 131 514 (magNormSq p) A3 A4 ≤ 758752 / 221 ∧
    (0 ≤ mag p 3 → mag p 3 ≤ mag p 2 → mag p 2 ≤ mag p 1 → mag p 1 ≤ mag p 0 →
      mag p 0 ≤ mag p 2 + mag p 3 →
      psiWeighted 100 131 514 (magNormSq p) A3 A4 ≤ 2700) := by
  set p : Fin 16 → ℝ := fun x => (P x x).re
  have hA4_nn : 0 ≤ A4 := le_trans (sq_nonneg _) hA4
  have hVval : sharperWitnessV 100 514 = 758752 / 221 := by
    unfold sharperWitnessV; norm_num
  refine ⟨hVval, ?_, ?_⟩
  · have hA1 := thm1_sharper_universal_A4 P hH hP2 hTr hTrans hA4
    set r := Real.sqrt A4
    have hr2 : r ^ 2 = A4 := Real.sq_sqrt hA4_nn
    have hsq : 0 ≤ 442 * (r - 64 / 442) ^ 2 := by positivity
    unfold psiWeighted
    nlinarith
  · intro hm3 h23 h12 h01 hstar
    have hbasic := projector_entry_bounds_and_row_eq P hH hP2
    have hsum : ∑ x : Fin 16, p x = 5 := by
      have hre := congrArg Complex.re hTr
      rw [Matrix.trace, Complex.re_sum] at hre
      simpa [Matrix.diag_apply, p] using hre
    have hst := (thm2_star_branch_A1_bound p
      (fun x => (hbasic.1 x).2.1) (fun x => (hbasic.1 x).2.2) hsum
      hm3 h23 h12 h01 hstar hA4).2
    unfold psiWeighted
    nlinarith

/-- **Theorem 14 (Paper Corollary — Bell-endpoint branch weights and conditional mean `m₁`)**:
For the Bell-endpoint parameter `f > 0` with `(2 f)⁴ = 5`, setting
`A₁* = 320 f³ (1 - f)`, `A₄* = 80 (1 - f)⁴`, `d* = 36 - A₁*`:
1. Any convex decomposition `d* + (91/50) A₄* ≥ 9 w + (57/40)(1 - w)` with `w ∈ [0, 1]`
   forces star-branch weight `w < 3/16` and double-branch weight `1 - w > 13/16`.
2. Consequently, any double-branch conditional deficit `d_B` with `(1 - w) d_B ≤ d*` satisfies
   `d_B < 14/5`, and hence the conditional mean maximal local magnetization satisfies
   `5 - d_B / 2 > 18/5`. -/
theorem cor_bell_endpoint_branch_weights_and_m1 {f w dB : ℝ}
    (hf0 : 0 < f) (hf4 : (2 * f) ^ 4 = 5)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hconv : 9 * w + (57 / 40 : ℝ) * (1 - w) ≤
      (36 - 320 * f ^ 3 * (1 - f)) + (91 / 50) * (80 * (1 - f) ^ 4))
    (hdB : (1 - w) * dB ≤ 36 - 320 * f ^ 3 * (1 - f)) :
    w < 3 / 16 ∧ (13 : ℝ) / 16 < 1 - w ∧ dB < 14 / 5 ∧ (18 : ℝ) / 5 < 5 - dB / 2 := by
  have hf_int := bell_endpoint_f_interval_and_targets hf0 hf4
  have hlo : (74767439 : ℝ) / 10 ^ 8 < f := hf_int.1
  have hhi : f < (74767440 : ℝ) / 10 ^ 8 := hf_int.2.1
  have h1m_lo : 1 - (74767440 : ℝ) / 10 ^ 8 < 1 - f := by linarith
  have h1m_hi : 1 - f < 1 - (74767439 : ℝ) / 10 ^ 8 := by linarith
  have hA1 : 320 * ((74767439 : ℝ) / 10 ^ 8) ^ 3 * (1 - (74767440 : ℝ) / 10 ^ 8) <
      320 * f ^ 3 * (1 - f) := by
    have h3 : ((74767439 : ℝ) / 10 ^ 8) ^ 3 < f ^ 3 :=
      pow_lt_pow_left₀ hlo (by norm_num) (by norm_num)
    have hmul := mul_lt_mul'' h3 h1m_lo (by norm_num) (by norm_num)
    linarith
  have hA4 : 80 * (1 - f) ^ 4 < 80 * (1 - (74767439 : ℝ) / 10 ^ 8) ^ 4 := by
    have h4 : (1 - f) ^ 4 < (1 - (74767439 : ℝ) / 10 ^ 8) ^ 4 :=
      pow_lt_pow_left₀ h1m_hi (by linarith) (by norm_num)
    linarith
  have hval_lt : (36 - 320 * f ^ 3 * (1 - f)) + (91 / 50) * (80 * (1 - f) ^ 4) <
      9 * (3 / 16 : ℝ) + (57 / 40) * (1 - 3 / 16) := by
    have hnum : (36 - 320 * ((74767439 : ℝ) / 10 ^ 8) ^ 3 * (1 - (74767440 : ℝ) / 10 ^ 8)) +
        (91 / 50) * (80 * (1 - (74767439 : ℝ) / 10 ^ 8) ^ 4) <
        9 * (3 / 16 : ℝ) + (57 / 40) * (1 - 3 / 16) := by norm_num
    linarith
  have hw_lt : w < 3 / 16 := by linarith
  have h1mw : (13 : ℝ) / 16 < 1 - w := by linarith
  have hd_star_lt : 36 - 320 * f ^ 3 * (1 - f) < (13 / 16 : ℝ) * (14 / 5) := by
    have hnum : 36 - 320 * ((74767439 : ℝ) / 10 ^ 8) ^ 3 * (1 - (74767440 : ℝ) / 10 ^ 8) <
        (13 / 16 : ℝ) * (14 / 5) := by norm_num
    linarith
  have hdB_lt : dB < 14 / 5 := by
    have hpos : 0 < 1 - w := by linarith
    by_contra hge
    push Not at hge
    have hmul : (13 / 16 : ℝ) * (14 / 5) < (1 - w) * dB := by nlinarith
    linarith
  exact ⟨hw_lt, h1mw, hdB_lt, by linarith⟩

/-- **Theorem 15 (Paper Corollary — Bell-endpoint nonclassical double-branch and total weights)**:
At `(α, β, γ) = (100, 131, 514)` with `U = 1988779/745`, `V_A = 2700`, `V = 758752/221`,
for the Bell-endpoint parameter `f > 0` with `(2 f)⁴ = 5`:
1. Any ensemble with star-branch weight `w < 3/16` and nonclassical double-branch weight `p`
   satisfying `Ψ* ≤ w V_A + (1 - w - p) U + p V` has `p > 1/26`.
2. Any ensemble with unrestricted nonclassical weight `p_all` satisfying
   `Ψ* ≤ (1 - p_all) U + p_all V` has `p_all > 9/196`. -/
theorem cor_bell_endpoint_nonclassical_double_and_all {f w p p_all : ℝ}
    (hf0 : 0 < f) (hf4 : (2 * f) ^ 4 = 5)
    (hw : w < 3 / 16)
    (hwt_dbl : psiWeighted 100 131 514 (320 * f ^ 3 * (1 - f)) (320 * f * (1 - f) ^ 3)
        (80 * (1 - f) ^ 4) ≤
      w * 2700 + (1 - w - p) * (1988779 / 745 : ℝ) + p * (758752 / 221 : ℝ))
    (hwt_all : psiWeighted 100 131 514 (320 * f ^ 3 * (1 - f)) (320 * f * (1 - f) ^ 3)
        (80 * (1 - f) ^ 4) ≤
      (1 - p_all) * (1988779 / 745 : ℝ) + p_all * (758752 / 221 : ℝ)) :
    (1 : ℝ) / 26 < p ∧ (9 : ℝ) / 196 < p_all := by
  have hPsi : (2704599 : ℝ) / 1000 <
      psiWeighted 100 131 514 (320 * f ^ 3 * (1 - f)) (320 * f * (1 - f) ^ 3)
        (80 * (1 - f) ^ 4) := by
    have hf_int := bell_endpoint_f_interval_and_targets hf0 hf4
    have hlo : (74767439 : ℝ) / 10 ^ 8 < f := hf_int.1
    have hhi : f < (74767440 : ℝ) / 10 ^ 8 := hf_int.2.1
    have h1m_lo : 1 - (74767440 : ℝ) / 10 ^ 8 < 1 - f := by linarith
    have h1m_hi : 1 - f < 1 - (74767439 : ℝ) / 10 ^ 8 := by linarith
    have hA1 : 320 * ((74767439 : ℝ) / 10 ^ 8) ^ 3 * (1 - (74767440 : ℝ) / 10 ^ 8) <
        320 * f ^ 3 * (1 - f) := by
      have h3 : ((74767439 : ℝ) / 10 ^ 8) ^ 3 < f ^ 3 :=
        pow_lt_pow_left₀ hlo (by norm_num) (by norm_num)
      have hmul := mul_lt_mul'' h3 h1m_lo (by norm_num) (by norm_num)
      linarith
    have hA3 : 320 * f * (1 - f) ^ 3 <
        320 * ((74767440 : ℝ) / 10 ^ 8) * (1 - (74767439 : ℝ) / 10 ^ 8) ^ 3 := by
      have h3 : (1 - f) ^ 3 < (1 - (74767439 : ℝ) / 10 ^ 8) ^ 3 :=
        pow_lt_pow_left₀ h1m_hi (by linarith) (by norm_num)
      have hmul := mul_lt_mul'' hhi h3 (le_of_lt hf0) (by nlinarith)
      linarith
    have hA4 : 80 * (1 - f) ^ 4 < 80 * (1 - (74767439 : ℝ) / 10 ^ 8) ^ 4 := by
      have h4 : (1 - f) ^ 4 < (1 - (74767439 : ℝ) / 10 ^ 8) ^ 4 :=
        pow_lt_pow_left₀ h1m_hi (by linarith) (by norm_num)
      linarith
    unfold psiWeighted
    have hnum : (2704599 : ℝ) / 1000 <
        100 * (320 * ((74767439 : ℝ) / 10 ^ 8) ^ 3 * (1 - (74767440 : ℝ) / 10 ^ 8)) -
        131 * (320 * ((74767440 : ℝ) / 10 ^ 8) * (1 - (74767439 : ℝ) / 10 ^ 8) ^ 3) -
        514 * (80 * (1 - (74767439 : ℝ) / 10 ^ 8) ^ 4) := by norm_num
    linarith
  constructor <;> linarith

end IsotropicZeroErrorSchmidt.BranchParityRigidity
