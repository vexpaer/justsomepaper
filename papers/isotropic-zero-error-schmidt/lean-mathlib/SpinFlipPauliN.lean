import Mathlib
import TwoSidedResolventWitness
import SpinFlipSpectral

/-!
Spin-Flip Rank Clipping (Part 2/7): General `n`-Qubit Pauli Algebra, Spin-Flip Expansion & Kernel Rank.
-/

open scoped Matrix
open Matrix
open IsotropicZeroErrorSchmidt.TwoSidedResolventWitness

noncomputable section

namespace IsotropicZeroErrorSchmidt.SpinFlipRankClipping

/-! ### General `n`-Qubit Pauli Algebra, Spin Flip, and Theorem 1 -/

abbrev QN (n : ℕ) := Fin n → Bool
abbrev MN (n : ℕ) := Matrix (QN n) (QN n) ℂ
abbrev WN (n : ℕ) := Fin n → Fin 4

/-- `n`-qubit Pauli word `pauliN n w = ⨂_{k} pauli1 (w k)`. -/
def pauliN (n : ℕ) (w : WN n) : MN n :=
  fun x y => ∏ k : Fin n, pauli1 (w k) (x k) (y k)

/-- Pauli weight of an `n`-qubit Pauli word. -/
def pauliWeightN (n : ℕ) (w : WN n) : ℕ :=
  (Finset.univ.filter (fun k : Fin n => w k ≠ 0)).card

/-- Single-site Pauli word on `n` qubits. -/
def pauliSiteN (n : ℕ) (k : Fin n) (a : Fin 4) : MN n :=
  pauliN n (Function.update (fun _ => 0) k a)

/-- `n`-qubit squared Frobenius / Hilbert–Schmidt norm. -/
def hsNormSqN (n : ℕ) (A : MN n) : ℝ :=
  ∑ x : QN n, ∑ y : QN n, ‖A x y‖ ^ 2

/-- `n`-qubit Pauli sector length `A_j(P) = ∑_{wt(w)=j} |Tr(P W)|²`. -/
def A_secN (n j : ℕ) (P : MN n) : ℝ :=
  ∑ w ∈ Finset.univ.filter (fun w : WN n => pauliWeightN n w = j),
    ‖(P * pauliN n w).trace‖ ^ 2

/-- Total odd Pauli sector weight `O(P) = ∑_{j odd} A_j(P)`. -/
def O_secN (n : ℕ) (P : MN n) : ℝ :=
  ∑ j ∈ (Finset.range (n + 1)).filter Odd, A_secN n j P

/-- All-`Y` spin-flip unitary `Y^{⊗ n}`. -/
def Y_all (n : ℕ) : MN n := pauliN n (fun _ => 2)

/-- Spin-flip map `P̃ = Y^{⊗ n} Pᵀ Y^{⊗ n}`. -/
def spinFlipN (n : ℕ) (P : MN n) : MN n := Y_all n * Pᵀ * Y_all n

private lemma pauli1_herm (a : Fin 4) : (pauli1 a)ᴴ = pauli1 a := by
  fin_cases a <;> ext i j <;> rw [Matrix.conjTranspose_apply] <;> cases i <;> cases j <;>
    simp [pauli1]

private lemma pauli1_Y_sq : pauli1 2 * pauli1 2 = (1 : Matrix Bool Bool ℂ) := by
  ext i j
  simp only [Matrix.mul_apply, Fintype.sum_bool]
  cases i <;> cases j <;> simp [pauli1]

private lemma pauli1_Y_trans_Y (a : Fin 4) :
    pauli1 2 * (pauli1 a)ᵀ * pauli1 2 = (if a = 0 then (1 : ℂ) else -1) • pauli1 a := by
  fin_cases a <;> ext i j <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
      Fintype.sum_bool] <;>
    cases i <;> cases j <;> simp [pauli1]

private lemma pauli1_orth (a b : Fin 4) :
    (∑ i : Bool, ∑ j : Bool, star (pauli1 a i j) * pauli1 b i j) =
      if a = b then 2 else 0 := by
  fin_cases a <;> fin_cases b <;> simp [pauli1] <;> norm_num

private lemma pauli1_comp (i j i' j' : Bool) :
    (∑ a : Fin 4, star (pauli1 a i j) * pauli1 a i' j') =
      if i = i' ∧ j = j' then 2 else 0 := by
  cases i <;> cases j <;> cases i' <;> cases j' <;>
    simp [Fin.sum_univ_four, pauli1] <;> norm_num

private lemma pauliN_mul_tensor (n : ℕ) (u v : WN n) :
    pauliN n u * pauliN n v =
      fun x y => ∏ k : Fin n, (pauli1 (u k) * pauli1 (v k)) (x k) (y k) := by
  ext x y
  rw [Matrix.mul_apply]
  unfold pauliN
  simp only [Matrix.mul_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.prod_mul_distrib]

lemma pauliN_herm (n : ℕ) (w : WN n) : (pauliN n w)ᴴ = pauliN n w := by
  ext x y
  rw [Matrix.conjTranspose_apply]
  unfold pauliN
  rw [star_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  have h := congr_fun (congr_fun (pauli1_herm (w k)) (x k)) (y k)
  simpa [Matrix.conjTranspose_apply] using h

private lemma Y_all_herm (n : ℕ) : (Y_all n)ᴴ = Y_all n := pauliN_herm n _

lemma Y_all_sq (n : ℕ) : Y_all n * Y_all n = 1 := by
  unfold Y_all
  rw [pauliN_mul_tensor]
  ext x y
  simp only [pauli1_Y_sq, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · simp only [h, ↓reduceIte]
    have hex : ∃ k : Fin n, x k ≠ y k := by
      by_contra hall; push Not at hall; exact h (funext hall)
    rcases hex with ⟨k, hk⟩
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

private lemma pauliN_spinFlip (n : ℕ) (w : WN n) :
    spinFlipN n (pauliN n w) = ((-1 : ℂ) ^ pauliWeightN n w) • pauliN n w := by
  unfold spinFlipN Y_all
  have htrans : (pauliN n w)ᵀ = fun x y => ∏ k : Fin n, (pauli1 (w k))ᵀ (x k) (y k) := by
    ext x y; simp [pauliN, Matrix.transpose_apply]
  have hmul1 : pauliN n (fun _ => 2) * (pauliN n w)ᵀ =
      fun x y => ∏ k : Fin n, (pauli1 2 * (pauli1 (w k))ᵀ) (x k) (y k) := by
    ext x y
    rw [Matrix.mul_apply, htrans]
    unfold pauliN
    simp only [Matrix.mul_apply]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.prod_mul_distrib]
  ext x y
  rw [Matrix.mul_apply, hmul1]
  unfold pauliN
  have hprod : (∑ z : QN n, (∏ k : Fin n, (pauli1 2 * (pauli1 (w k))ᵀ) (x k) (z k)) *
      (∏ k : Fin n, pauli1 2 (z k) (y k))) =
      ∏ k : Fin n, (pauli1 2 * (pauli1 (w k))ᵀ * pauli1 2) (x k) (y k) := by
    simp only [Matrix.mul_apply]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.prod_mul_distrib]
  rw [hprod]
  simp_rw [pauli1_Y_trans_Y, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]
  congr 1
  have hsign : (∏ k : Fin n, if w k = 0 then (1 : ℂ) else -1) =
      (-1 : ℂ) ^ pauliWeightN n w := by
    unfold pauliWeightN
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  exact hsign

private lemma pauliN_parseval (n : ℕ) (A : MN n) :
    ((2 : ℝ) ^ n) * hsNormSqN n A = ∑ w : WN n, ‖(A * pauliN n w).trace‖ ^ 2 := by
  have htr_sq : ∀ w : WN n, ((‖(A * pauliN n w).trace‖ ^ 2 : ℝ) : ℂ) =
      star ((A * pauliN n w).trace) * (A * pauliN n w).trace := fun w => by
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  have hC : ((∑ w : WN n, ‖(A * pauliN n w).trace‖ ^ 2 : ℝ) : ℂ) =
      (((2 : ℝ) ^ n * hsNormSqN n A : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp_rw [htr_sq]
    have htr_exp : ∀ w : WN n, (A * pauliN n w).trace =
        ∑ x : QN n, ∑ y : QN n, A x y * pauliN n w y x := fun w => by
      simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    simp_rw [htr_exp]
    have hstep : ∑ w : WN n,
        star (∑ x : QN n, ∑ y : QN n, A x y * pauliN n w y x) *
        (∑ x' : QN n, ∑ y' : QN n, A x' y' * pauliN n w y' x') =
        ∑ x : QN n, ∑ y : QN n, ∑ x' : QN n, ∑ y' : QN n,
          star (A x y) * A x' y' *
          (∑ w : WN n, star (pauliN n w y x) * pauliN n w y' x') := by
      have hterm : ∀ w : WN n,
          star (∑ x : QN n, ∑ y : QN n, A x y * pauliN n w y x) *
          (∑ x' : QN n, ∑ y' : QN n, A x' y' * pauliN n w y' x') =
          ∑ x : QN n, ∑ y : QN n, ∑ x' : QN n, ∑ y' : QN n,
            star (A x y) * A x' y' * (star (pauliN n w y x) * pauliN n w y' x') := by
        intro w
        rw [star_sum]
        simp_rw [star_sum, star_mul']
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y' _ => by ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y' _ => ?_
      rw [Finset.mul_sum]
    rw [hstep]
    have hcompN : ∀ y x y' x' : QN n,
        (∑ w : WN n, star (pauliN n w y x) * pauliN n w y' x') =
        if y = y' ∧ x = x' then ((2 : ℂ) ^ n) else 0 := by
      intro y x y' x'
      unfold pauliN
      have hprod : (∑ w : WN n, star (∏ k : Fin n, pauli1 (w k) (y k) (x k)) *
          (∏ k : Fin n, pauli1 (w k) (y' k) (x' k))) =
          ∏ k : Fin n, ∑ a : Fin 4, star (pauli1 a (y k) (x k)) * pauli1 a (y' k) (x' k) := by
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [star_prod, ← Finset.prod_mul_distrib]
      rw [hprod]
      simp_rw [pauli1_comp]
      by_cases h : y = y' ∧ x = x'
      · rcases h with ⟨rfl, rfl⟩
        simp
      · simp only [h, ↓reduceIte]
        have hex : ∃ k : Fin n, ¬ (y k = y' k ∧ x k = x' k) := by
          by_contra hall
          push Not at hall
          exact h ⟨funext fun k => (hall k).1, funext fun k => (hall k).2⟩
        rcases hex with ⟨k, hk⟩
        exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
    simp_rw [hcompN]
    have hcollapse : (∑ x : QN n, ∑ y : QN n, ∑ x' : QN n, ∑ y' : QN n,
        star (A x y) * A x' y' * (if y = y' ∧ x = x' then ((2 : ℂ) ^ n) else 0)) =
        ((2 : ℂ) ^ n) * ∑ x : QN n, ∑ y : QN n, star (A x y) * A x y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single y]
        · simp [mul_comm]
        · intro y' _ hy'; simp [Ne.symm hy']
        · intro hy; exact absurd (Finset.mem_univ y) hy
      · intro x' _ hx'
        refine Finset.sum_eq_zero fun y' _ => by simp [Ne.symm hx']
      · intro hx; exact absurd (Finset.mem_univ x) hx
    rw [hcollapse]
    simp only [hsNormSqN, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat,
      Complex.ofReal_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [Complex.star_def, Complex.conj_mul']
  have hre := congrArg Complex.re hC
  simpa only [Complex.ofReal_re] using hre.symm

/-- **Theorem 1c (Spin-flip odd-Pauli expansion and spectral properties)**:
For any `n ≥ 1` and any Hermitian orthogonal projector `P` on `n` qubits (`Pᴴ = P`, `P * P = P`),
setting `P̃ = spinFlipN n P`, `X = P - P̃`, `m k = ((P * pauliSiteN n k 3).trace).re`, and
`L = diagonal (fun x => ((2 / 2^n) * ∑ k, m k * (if x k then -1 else 1) : ℂ))`:
1. `P̃` is a Hermitian orthogonal projector with `P̃.trace = P.trace`.
2. `X` is Hermitian and `Y_all n * Xᵀ * Y_all n = -X`.
3. Every eigenvalue of `X` lies in `[-1, 1]`.
4. If `P` is locally `Z`-aligned (`(P * pauliSiteN n k 1).trace = 0` and
   `(P * pauliSiteN n k 2).trace = 0` for all `k`), then
   `hsNormSqN n (X - L) = (4 / 2^n) * (O_secN n P - A_secN n 1 P)`. -/
theorem spinflip_odd_pauli_expansion {n : ℕ} (P : MN n)
    (hPH : Pᴴ = P) (hP2 : P * P = P) :
    let Ptilde := spinFlipN n P
    let X := P - Ptilde
    let m : Fin n → ℝ := fun k => ((P * pauliSiteN n k 3).trace).re
    let diagL : QN n → ℝ := fun x =>
      (2 / (2 : ℝ) ^ n) * ∑ k : Fin n, m k * (if x k then (-1 : ℝ) else 1)
    let L : MN n := Matrix.diagonal (fun x => (diagL x : ℂ))
    (Ptildeᴴ = Ptilde ∧ Ptilde * Ptilde = Ptilde ∧ Ptilde.trace = P.trace) ∧
    (Xᴴ = X ∧ spinFlipN n X = -X) ∧
    (∀ hX : X.IsHermitian, ∀ i : QN n, |hX.eigenvalues i| ≤ 1) ∧
    ((∀ k : Fin n, (P * pauliSiteN n k 1).trace = 0 ∧ (P * pauliSiteN n k 2).trace = 0) →
      hsNormSqN n (X - L) = (4 / (2 : ℝ) ^ n) * (O_secN n P - A_secN n 1 P)) := by
  dsimp only
  set Ptilde : MN n := spinFlipN n P
  set X : MN n := P - Ptilde
  set m : Fin n → ℝ := fun k => ((P * pauliSiteN n k 3).trace).re
  set diagL : QN n → ℝ := fun x =>
    (2 / (2 : ℝ) ^ n) * ∑ k : Fin n, m k * (if x k then (-1 : ℝ) else 1)
  set L : MN n := Matrix.diagonal (fun x => (diagL x : ℂ))
  have hPT_herm : Pᵀᴴ = Pᵀ := by
    ext x y
    simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply]
    have h := congr_fun (congr_fun hPH y) x
    simpa [Matrix.conjTranspose_apply] using h
  have hPtildeH : Ptildeᴴ = Ptilde := by
    simp only [Ptilde, spinFlipN, Matrix.conjTranspose_mul, Y_all_herm, hPT_herm, Matrix.mul_assoc]
  have hPtilde2 : Ptilde * Ptilde = Ptilde := by
    simp only [Ptilde, spinFlipN]
    calc Y_all n * Pᵀ * Y_all n * (Y_all n * Pᵀ * Y_all n)
        = Y_all n * Pᵀ * (Y_all n * Y_all n) * Pᵀ * Y_all n := by simp [Matrix.mul_assoc]
      _ = Y_all n * (Pᵀ * Pᵀ) * Y_all n := by rw [Y_all_sq, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = Y_all n * (P * P)ᵀ * Y_all n := by rw [Matrix.transpose_mul]
      _ = Y_all n * Pᵀ * Y_all n := by rw [hP2]
  have hPtildeTr : Ptilde.trace = P.trace := by
    simp only [Ptilde, spinFlipN]
    rw [Matrix.trace_mul_comm (Y_all n * Pᵀ), ← Matrix.mul_assoc, Y_all_sq, Matrix.one_mul,
      Matrix.trace_transpose]
  have hXH : Xᴴ = X := by
    simp only [X, Matrix.conjTranspose_sub, hPH, hPtildeH]
  have hXflip : spinFlipN n X = -X := by
    have hY_T : (Y_all n)ᵀ = ((-1 : ℂ) ^ n) • Y_all n := by
      have h1 := pauliN_spinFlip n (fun _ => 2)
      have hwt : pauliWeightN n (fun _ => 2) = n := by
        unfold pauliWeightN; simp
      rw [hwt] at h1
      -- Y * Y^T * Y = (-1)^n Y => Y^T = Y * ((-1)^n Y) * Y = (-1)^n Y
      calc (Y_all n)ᵀ = 1 * (Y_all n)ᵀ * 1 := by simp
        _ = (Y_all n * Y_all n) * (Y_all n)ᵀ * (Y_all n * Y_all n) := by rw [Y_all_sq]
        _ = Y_all n * (Y_all n * (Y_all n)ᵀ * Y_all n) * Y_all n := by simp [Matrix.mul_assoc]
        _ = Y_all n * (((-1 : ℂ) ^ n) • Y_all n) * Y_all n := by simpa [spinFlipN, Y_all] using congrArg (fun M => Y_all n * M * Y_all n) h1
        _ = ((-1 : ℂ) ^ n) • (Y_all n * Y_all n * Y_all n) := by
          rw [Matrix.mul_smul, Matrix.smul_mul]
        _ = ((-1 : ℂ) ^ n) • Y_all n := by rw [Y_all_sq, Matrix.one_mul]
    have hPt_flip : spinFlipN n Ptilde = P := by
      simp only [spinFlipN, Ptilde, Matrix.transpose_mul, Matrix.transpose_transpose, hY_T,
        Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      have hsq1 : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
        rw [← mul_pow]; norm_num
      rw [hsq1, one_smul]
      calc Y_all n * (Y_all n * (P * Y_all n)) * Y_all n
          = (Y_all n * Y_all n) * P * (Y_all n * Y_all n) := by simp [Matrix.mul_assoc]
        _ = P := by rw [Y_all_sq, Matrix.one_mul, Matrix.mul_one]
    have hsub : spinFlipN n (P - Ptilde) = spinFlipN n P - spinFlipN n Ptilde := by
      simp only [spinFlipN, Matrix.transpose_sub, Matrix.mul_sub, Matrix.sub_mul]
    rw [show X = P - Ptilde from rfl, hsub, hPt_flip]
    simp [Ptilde]
  have heig_bound : ∀ hX : X.IsHermitian, ∀ i : QN n, |hX.eigenvalues i| ≤ 1 := by
    intro hX i
    let v : QN n → ℂ := fun x => (hX.eigenvectorUnitary : Matrix (QN n) (QN n) ℂ) x i
    have hv_norm : ∑ x : QN n, ‖v x‖ ^ 2 = 1 := by
      have hU_left : (hX.eigenvectorUnitary : Matrix (QN n) (QN n) ℂ)ᴴ *
          (hX.eigenvectorUnitary : Matrix (QN n) (QN n) ℂ) = 1 :=
        Matrix.mem_unitaryGroup_iff'.mp hX.eigenvectorUnitary.2
      have hentry := congr_fun (congr_fun hU_left i) i
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hentry
      have hre := congrArg Complex.re hentry
      simp only [Complex.one_re, Complex.re_sum] at hre
      rw [← hre]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hsq : star (v x) * v x = ((‖v x‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      rw [hsq, Complex.ofReal_re]
    have hproj_quad : ∀ Q : MN n, Qᴴ = Q → Q * Q = Q →
        0 ≤ (∑ x : QN n, star (v x) * (Q.mulVec v) x).re ∧
        (∑ x : QN n, star (v x) * (Q.mulVec v) x).re ≤ 1 := by
      intro Q hQH hQ2
      have hq1 : ∑ x : QN n, star (v x) * (Q.mulVec v) x =
          ((∑ x : QN n, ‖(Q.mulVec v) x‖ ^ 2 : ℝ) : ℂ) := by
        have hstep : ∑ x : QN n, star (v x) * (Q.mulVec v) x =
            ∑ y : QN n, star ((Q.mulVec v) y) * (Q.mulVec v) y := by
          have hQ2' : Q.mulVec v = Q.mulVec (Q.mulVec v) := by
            rw [Matrix.mulVec_mulVec, hQ2]
          conv_lhs =>
            arg 2; ext x
            rw [hQ2']
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, star_sum, star_mul', Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => ?_
          have hxy : Q x y = star (Q y x) := by
            have h := congr_fun (congr_fun hQH x) y
            simpa [Matrix.conjTranspose_apply] using h.symm
          rw [hxy]; ring
        rw [hstep, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      have hq2 : ∑ x : QN n, star (v x) * (((1 - Q).mulVec v) x) =
          ((∑ x : QN n, ‖((1 - Q).mulVec v) x‖ ^ 2 : ℝ) : ℂ) := by
        have h1QH : (1 - Q)ᴴ = 1 - Q := by simp [hQH]
        have h1Q2 : (1 - Q) * (1 - Q) = 1 - Q := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hQ2]; abel
        have hstep : ∑ x : QN n, star (v x) * ((1 - Q).mulVec v) x =
            ∑ y : QN n, star (((1 - Q).mulVec v) y) * ((1 - Q).mulVec v) y := by
          have hQ2' : (1 - Q).mulVec v = (1 - Q).mulVec ((1 - Q).mulVec v) := by
            rw [Matrix.mulVec_mulVec, h1Q2]
          conv_lhs =>
            arg 2; ext x
            rw [hQ2']
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, star_sum, star_mul', Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => ?_
          have hxy : (1 - Q) x y = star ((1 - Q) y x) := by
            have h := congr_fun (congr_fun h1QH x) y
            simpa [Matrix.conjTranspose_apply] using h.symm
          rw [hxy]; ring
        rw [hstep, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      have hsum1 : (∑ x : QN n, star (v x) * (Q.mulVec v) x) +
          (∑ x : QN n, star (v x) * ((1 - Q).mulVec v) x) = 1 := by
        rw [← Finset.sum_add_distrib]
        have : ∀ x : QN n, star (v x) * (Q.mulVec v) x + star (v x) * ((1 - Q).mulVec v) x =
            ((‖v x‖ ^ 2 : ℝ) : ℂ) := by
          intro x
          have hlin : (Q.mulVec v) x + ((1 - Q).mulVec v) x = v x := by
            have hadd := congr_fun (Matrix.add_mulVec Q (1 - Q) v) x
            simp only [Pi.add_apply, add_sub_cancel, Matrix.one_mulVec] at hadd
            exact hadd.symm
          calc star (v x) * (Q.mulVec v) x + star (v x) * ((1 - Q).mulVec v) x
              = star (v x) * ((Q.mulVec v) x + ((1 - Q).mulVec v) x) := by ring
            _ = star (v x) * v x := by rw [hlin]
            _ = ((‖v x‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        simp_rw [this, ← Complex.ofReal_sum, hv_norm, Complex.ofReal_one]
      have hre1 := congrArg Complex.re hq1
      have hre2 := congrArg Complex.re hq2
      have hreS := congrArg Complex.re hsum1
      simp only [Complex.ofReal_re, Complex.add_re, Complex.one_re] at hre1 hre2 hreS
      have hnn1 : 0 ≤ ∑ x : QN n, ‖(Q.mulVec v) x‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hnn2 : 0 ≤ ∑ x : QN n, ‖((1 - Q).mulVec v) x‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      exact ⟨by linarith, by linarith⟩
    have heig_val : (∑ x : QN n, star (v x) * (X.mulVec v) x).re = hX.eigenvalues i := by
      let U : Matrix (QN n) (QN n) ℂ := (hX.eigenvectorUnitary : Matrix (QN n) (QN n) ℂ)
      have hU : X = U * Matrix.diagonal (fun j => (hX.eigenvalues j : ℂ)) * Uᴴ := by
        simpa [U, Matrix.star_eq_conjTranspose, Function.comp_def] using hX.spectral_theorem
      have hU_left : Uᴴ * U = 1 :=
        Matrix.mem_unitaryGroup_iff'.mp hX.eigenvectorUnitary.2
      have hXv : X.mulVec v = (hX.eigenvalues i : ℂ) • v := by
        ext x
        have hspec' : X * U = U * Matrix.diagonal (fun j => (hX.eigenvalues j : ℂ)) := by
          have hmul := congrArg (fun M => M * U) hU
          rw [Matrix.mul_assoc (U * Matrix.diagonal (fun j => (hX.eigenvalues j : ℂ))),
            hU_left, Matrix.mul_one] at hmul
          exact hmul
        have hentry := congr_fun (congr_fun hspec' x) i
        rw [Matrix.mul_diagonal] at hentry
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, v, U,
          Pi.smul_apply, smul_eq_mul, mul_comm] using hentry
      rw [hXv]
      have : ∑ x : QN n, star (v x) * ((hX.eigenvalues i : ℂ) • v) x =
          (hX.eigenvalues i : ℂ) * ((∑ x : QN n, ‖v x‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [Complex.ofReal_pow, ← Complex.conj_mul', ← Complex.star_def]
        ring
      rw [this, hv_norm, Complex.ofReal_one, mul_one, Complex.ofReal_re]
    have hsplit_X : (∑ x : QN n, star (v x) * (X.mulVec v) x).re =
        (∑ x : QN n, star (v x) * (P.mulVec v) x).re -
        (∑ x : QN n, star (v x) * (Ptilde.mulVec v) x).re := by
      have : ∑ x : QN n, star (v x) * (X.mulVec v) x =
          (∑ x : QN n, star (v x) * (P.mulVec v) x) -
          (∑ x : QN n, star (v x) * (Ptilde.mulVec v) x) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hsub := congr_fun (Matrix.sub_mulVec P Ptilde v) x
        simp only [X, Pi.sub_apply] at hsub ⊢
        rw [hsub]; ring
      rw [this, Complex.sub_re]
    have hP_q := hproj_quad P hPH hP2
    have hPt_q := hproj_quad Ptilde hPtildeH hPtilde2
    rw [abs_le]
    constructor <;> linarith
  have hnorm_odd : (∀ k : Fin n, (P * pauliSiteN n k 1).trace = 0 ∧
      (P * pauliSiteN n k 2).trace = 0) →
      hsNormSqN n (X - L) = (4 / (2 : ℝ) ^ n) * (O_secN n P - A_secN n 1 P) := by
    intro halign
    have hDpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hDne : ((2 : ℝ) ^ n) ≠ 0 := ne_of_gt hDpos
    -- Compute (X * pauliN n w).trace and (L * pauliN n w).trace for every w
    have htr_Ptilde : ∀ w : WN n,
        (Ptilde * pauliN n w).trace = ((-1 : ℂ) ^ pauliWeightN n w) * (P * pauliN n w).trace := by
      intro w
      calc (Ptilde * pauliN n w).trace
          = ((Y_all n * Pᵀ * Y_all n) * pauliN n w).trace := rfl
        _ = (Pᵀ * (Y_all n * pauliN n w * Y_all n)).trace := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm (Y_all n)]
            simp [Matrix.mul_assoc]
        _ = ((Pᵀ * (Y_all n * pauliN n w * Y_all n))ᵀ).trace := (Matrix.trace_transpose _).symm
        _ = ((Y_all n * pauliN n w * Y_all n)ᵀ * P).trace := by
            rw [Matrix.transpose_mul, Matrix.transpose_transpose]
        _ = (P * (Y_all n * (pauliN n w)ᵀ * Y_all n)).trace := by
            -- Since Y_all n^T = (-1)^n Y_all n, two factors of (-1)^n cancel!
            rw [Matrix.trace_mul_comm]
            have hYT : (Y_all n)ᵀ = ((-1 : ℂ) ^ n) • Y_all n := by
              have h1 := pauliN_spinFlip n (fun _ => 2)
              have hwt : pauliWeightN n (fun _ => 2) = n := by unfold pauliWeightN; simp
              rw [hwt] at h1
              calc (Y_all n)ᵀ = 1 * (Y_all n)ᵀ * 1 := by simp
                _ = (Y_all n * Y_all n) * (Y_all n)ᵀ * (Y_all n * Y_all n) := by rw [Y_all_sq]
                _ = Y_all n * (Y_all n * (Y_all n)ᵀ * Y_all n) * Y_all n := by simp [Matrix.mul_assoc]
                _ = Y_all n * (((-1 : ℂ) ^ n) • Y_all n) * Y_all n := by
                  simpa [spinFlipN, Y_all] using congrArg (fun M => Y_all n * M * Y_all n) h1
                _ = ((-1 : ℂ) ^ n) • (Y_all n * Y_all n * Y_all n) := by
                  rw [Matrix.mul_smul, Matrix.smul_mul]
                _ = ((-1 : ℂ) ^ n) • Y_all n := by rw [Y_all_sq, Matrix.one_mul]
            have hM : (Y_all n * pauliN n w * Y_all n)ᵀ =
                Y_all n * (pauliN n w)ᵀ * Y_all n := by
              simp only [Matrix.transpose_mul, hYT, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
              have hsq1 : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by rw [← mul_pow]; norm_num
              rw [hsq1, one_smul, Matrix.mul_assoc]
            rw [hM]
        _ = (P * (((-1 : ℂ) ^ pauliWeightN n w) • pauliN n w)).trace := by
            rw [← spinFlipN, pauliN_spinFlip]
        _ = ((-1 : ℂ) ^ pauliWeightN n w) * (P * pauliN n w).trace := by
            simp [Matrix.trace_smul, smul_eq_mul]
    have hL_eq_sum : L = ((2 / (2 : ℝ) ^ n : ℝ) : ℂ) •
        ∑ k : Fin n, (m k : ℂ) • pauliSiteN n k 3 := by
      ext x y
      simp only [L, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
      by_cases hxy : x = y
      · subst hxy
        simp only [↓reduceIte, diagL, Complex.ofReal_mul, Complex.ofReal_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        have hpk : pauliSiteN n k 3 x x = if x k then (-1 : ℂ) else 1 := by
          unfold pauliSiteN pauliN
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), Function.update_self]
          have hrest : ∏ j ∈ Finset.univ.erase k,
              pauli1 (Function.update (fun _ : Fin n => (0 : Fin 4)) k 3 j) (x j) (x j) = 1 := by
            refine Finset.prod_eq_one fun j hj => ?_
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
            simp [pauli1]
          rw [hrest, mul_one]
          cases x k <;> simp [pauli1]
        rw [hpk]
        cases x k <;> simp
      · simp only [hxy, ↓reduceIte]
        have hzero : ∑ k : Fin n, (m k : ℂ) * pauliSiteN n k 3 x y = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          have hp0 : pauliSiteN n k 3 x y = 0 := by
            have hex : ∃ j : Fin n, x j ≠ y j := by
              by_contra hall; push Not at hall; exact hxy (funext hall)
            rcases hex with ⟨j, hj⟩
            unfold pauliSiteN pauliN
            refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
            by_cases hjk : j = k
            · subst hjk; rw [Function.update_self]
              cases hx : x j <;> cases hy : y j <;> simp_all [pauli1]
            · rw [Function.update_of_ne hjk]; simp [pauli1, hj]
          rw [hp0, mul_zero]
        rw [hzero, mul_zero]
    have htr_pauli_orth : ∀ u v : WN n,
        (pauliN n u * pauliN n v).trace = if u = v then ((2 : ℂ) ^ n) else 0 := by
      intro u v
      have h1 : (pauliN n u * pauliN n v).trace =
          ∑ x : QN n, ∑ y : QN n, star (pauliN n u x y) * pauliN n v x y := by
        calc (pauliN n u * pauliN n v).trace
            = ((pauliN n u)ᴴ * pauliN n v).trace := by rw [pauliN_herm]
          _ = ∑ x : QN n, ∑ y : QN n, star (pauliN n u x y) * pauliN n v x y := by
              simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
              rw [Finset.sum_comm]
      rw [h1]
      unfold pauliN
      have hprod : (∑ x : QN n, ∑ y : QN n,
          star (∏ k : Fin n, pauli1 (u k) (x k) (y k)) *
          (∏ k : Fin n, pauli1 (v k) (x k) (y k))) =
          ∏ k : Fin n, ∑ i : Bool, ∑ j : Bool, star (pauli1 (u k) i j) * pauli1 (v k) i j := by
        have hstep : ∀ x : QN n,
            (∑ y : QN n, star (∏ k : Fin n, pauli1 (u k) (x k) (y k)) *
              (∏ k : Fin n, pauli1 (v k) (x k) (y k))) =
            ∏ k : Fin n, ∑ j : Bool, star (pauli1 (u k) (x k) j) * pauli1 (v k) (x k) j := by
          intro x
          rw [Fintype.prod_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [star_prod, ← Finset.prod_mul_distrib]
        simp_rw [hstep, Fintype.prod_sum]
      rw [hprod]
      simp_rw [pauli1_orth]
      by_cases huv : u = v
      · subst huv; simp
      · simp only [huv, ↓reduceIte]
        have hex : ∃ k : Fin n, u k ≠ v k := by
          by_contra hall; push Not at hall; exact huv (funext hall)
        rcases hex with ⟨k, hk⟩
        exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
    have htr_L : ∀ w : WN n, (L * pauliN n w).trace =
        if pauliWeightN n w = 1 then 2 * (P * pauliN n w).trace else 0 := by
      intro w
      rw [hL_eq_sum, Matrix.smul_mul, Matrix.trace_smul, Finset.sum_mul, Matrix.trace_sum]
      simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      have hterm : ∀ k : Fin n, (pauliSiteN n k 3 * pauliN n w).trace =
          if Function.update (fun _ : Fin n => (0 : Fin 4)) k 3 = w then (2 : ℂ) ^ n else 0 :=
        fun k => htr_pauli_orth _ w
      simp_rw [hterm]
      by_cases hwt1 : pauliWeightN n w = 1
      · simp only [hwt1, ↓reduceIte]
        have hcard1 : (Finset.univ.filter (fun k : Fin n => w k ≠ 0)).card = 1 := hwt1
        rcases Finset.card_eq_one.mp hcard1 with ⟨k₀, hk₀⟩
        have hwk₀_ne : w k₀ ≠ 0 := by
          have : k₀ ∈ Finset.univ.filter (fun k : Fin n => w k ≠ 0) := by rw [hk₀]; simp
          exact (Finset.mem_filter.mp this).2
        have hw_other : ∀ k : Fin n, k ≠ k₀ → w k = 0 := by
          intro k hk
          by_contra hne
          have : k ∈ Finset.univ.filter (fun k : Fin n => w k ≠ 0) := by simp [hne]
          rw [hk₀, Finset.mem_singleton] at this
          exact hk this
        have hw_eq_upd : w = Function.update (fun _ : Fin n => (0 : Fin 4)) k₀ (w k₀) := by
          ext k
          by_cases h : k = k₀
          · subst h; simp
          · simp [Function.update_of_ne h, hw_other k h]
        have hfin : (w k₀ : Fin 4) = 1 ∨ w k₀ = 2 ∨ w k₀ = 3 := by
          have := (w k₀).isLt; omega
        rcases hfin with h1 | h2 | h3
        · have hno3 : ∀ k : Fin n, Function.update (fun _ : Fin n => (0 : Fin 4)) k 3 ≠ w := by
            intro k heq
            have hk0 := congr_fun heq k₀
            by_cases h : k₀ = k
            · subst h; simp [h1] at hk0
            · simp [Function.update_of_ne h, h1] at hk0
          have htr0 : (P * pauliN n w).trace = 0 := by
            rw [hw_eq_upd, h1]; exact (halign k₀).1
          simp [hno3, htr0]
        · have hno3 : ∀ k : Fin n, Function.update (fun _ : Fin n => (0 : Fin 4)) k 3 ≠ w := by
            intro k heq
            have hk0 := congr_fun heq k₀
            by_cases h : k₀ = k
            · subst h; simp [h2] at hk0
            · simp [Function.update_of_ne h, h2] at hk0
          have htr0 : (P * pauliN n w).trace = 0 := by
            rw [hw_eq_upd, h2]; exact (halign k₀).2
          simp [hno3, htr0]
        · have hw3 : w = Function.update (fun _ : Fin n => (0 : Fin 4)) k₀ 3 := by
            rw [hw_eq_upd, h3]
          rw [Finset.sum_eq_single k₀]
          · simp only [hw3, ↓reduceIte]
            have htr_real : (P * pauliSiteN n k₀ 3).trace = (m k₀ : ℂ) := by
              have hP_re : ((P * pauliSiteN n k₀ 3).trace).im = 0 := by
                have hconj : star ((P * pauliSiteN n k₀ 3).trace) = (P * pauliSiteN n k₀ 3).trace := by
                  unfold pauliSiteN
                  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, pauliN_herm, hPH,
                    Matrix.trace_mul_comm]
                have him := congrArg Complex.im hconj
                simp only [Complex.star_def, Complex.conj_im] at him
                linarith
              apply Complex.ext <;> simp [m, hP_re]
            have hD2 : ((2 / (2 : ℝ) ^ n : ℝ) : ℂ) * ((m k₀ : ℂ) * (2 : ℂ) ^ n) = 2 * (m k₀ : ℂ) := by
              push_cast
              have hDneC : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
              field_simp [hDneC]
            rw [hD2, ← htr_real, pauliSiteN]
          · intro k _ hk
            have hne : Function.update (fun _ : Fin n => (0 : Fin 4)) k 3 ≠ w := by
              intro heq
              have := congr_fun heq k
              rw [Function.update_self, hw3, Function.update_of_ne hk] at this
              exact absurd this (by decide)
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ k₀) h
      · simp only [hwt1, ↓reduceIte]
        have hno3 : ∀ k : Fin n, Function.update (fun _ : Fin n => (0 : Fin 4)) k 3 ≠ w := by
          intro k heq
          subst heq
          apply hwt1
          unfold pauliWeightN
          have hfilt : Finset.univ.filter
              (fun j : Fin n => Function.update (fun _ : Fin n => (0 : Fin 4)) k 3 j ≠ 0) = {k} := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            by_cases hjk : j = k
            · subst hjk; simp
            · simp [hjk]
          rw [hfilt, Finset.card_singleton]
        simp [hno3]
    have htr_XL : ∀ w : WN n,
        ‖((X - L) * pauliN n w).trace‖ ^ 2 =
        if Odd (pauliWeightN n w) ∧ pauliWeightN n w ≠ 1 then
          4 * ‖(P * pauliN n w).trace‖ ^ 2
        else 0 := by
      intro w
      have hlin : ((X - L) * pauliN n w).trace =
          (P * pauliN n w).trace - (Ptilde * pauliN n w).trace - (L * pauliN n w).trace := by
        simp only [X, Matrix.sub_mul, Matrix.trace_sub]
      rw [hlin, htr_Ptilde w, htr_L w]
      by_cases hodd : Odd (pauliWeightN n w)
      · have hneg1 : (-1 : ℂ) ^ pauliWeightN n w = -1 := Odd.neg_one_pow hodd
        rw [hneg1]
        by_cases h1 : pauliWeightN n w = 1
        · have hite1 : (if pauliWeightN n w = 1 then 2 * (P * pauliN n w).trace else 0) =
              2 * (P * pauliN n w).trace := ite_eq_left_of_eq_true _ _ (eq_true h1)
          have hite2 : (if Odd (pauliWeightN n w) ∧ pauliWeightN n w ≠ 1 then
              4 * ‖(P * pauliN n w).trace‖ ^ 2 else 0) = 0 :=
            ite_eq_right_of_eq_false _ _ (eq_false (by simp [h1]))
          rw [hite1, hite2]
          have h0 : (P * pauliN n w).trace - -1 * (P * pauliN n w).trace -
              2 * (P * pauliN n w).trace = 0 := by ring
          rw [h0]
          norm_num
        · have hite1 : (if pauliWeightN n w = 1 then 2 * (P * pauliN n w).trace else 0) = 0 :=
            ite_eq_right_of_eq_false _ _ (eq_false h1)
          have hite2 : (if Odd (pauliWeightN n w) ∧ pauliWeightN n w ≠ 1 then
              4 * ‖(P * pauliN n w).trace‖ ^ 2 else 0) = 4 * ‖(P * pauliN n w).trace‖ ^ 2 :=
            ite_eq_left_of_eq_true _ _ (eq_true ⟨hodd, h1⟩)
          rw [hite1, hite2]
          have h2 : (P * pauliN n w).trace - -1 * (P * pauliN n w).trace - 0 =
              2 * (P * pauliN n w).trace := by ring
          rw [h2, norm_mul, mul_pow]
          norm_num
      · have heven : Even (pauliWeightN n w) := Nat.not_odd_iff_even.mp hodd
        have hpos1 : (-1 : ℂ) ^ pauliWeightN n w = 1 := Even.neg_one_pow heven
        have hne1 : pauliWeightN n w ≠ 1 := fun h => hodd (by rw [h]; exact odd_one)
        rw [hpos1]
        simp [hodd, hne1]
    have hpars := pauliN_parseval n (X - L)
    simp_rw [htr_XL] at hpars
    have hsum_O : ∑ w : WN n,
        (if Odd (pauliWeightN n w) ∧ pauliWeightN n w ≠ 1 then 4 * ‖(P * pauliN n w).trace‖ ^ 2 else 0) =
        4 * (O_secN n P - A_secN n 1 P) := by
      have hO_eq' : O_secN n P =
          ∑ w ∈ Finset.univ.filter (fun w : WN n => Odd (pauliWeightN n w)),
            ‖(P * pauliN n w).trace‖ ^ 2 := by
        unfold O_secN A_secN
        rw [← Finset.sum_biUnion]
        · refine Finset.sum_congr ?_ fun _ _ => rfl
          ext w
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range, Finset.mem_univ,
            true_and]
          constructor
          · rintro ⟨j, ⟨_, hj⟩, rfl⟩; exact hj
          · intro hodd
            refine ⟨pauliWeightN n w, ⟨?_, hodd⟩, rfl⟩
            unfold pauliWeightN
            have hle : (Finset.univ.filter (fun k : Fin n => w k ≠ 0)).card ≤
                (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
            simp only [Finset.card_univ, Fintype.card_fin] at hle
            omega
        · intro j₁ _ j₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro w hw1 hw2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
          exact hne (hw1.symm.trans hw2)
      rw [hO_eq', A_secN, ← Finset.sum_filter]
      have hsub_set : Finset.univ.filter (fun w : WN n => pauliWeightN n w = 1) ⊆
          Finset.univ.filter (fun w : WN n => Odd (pauliWeightN n w)) := by
        intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        rw [hw]; exact odd_one
      rw [← Finset.sum_sdiff hsub_set, add_sub_cancel_right, Finset.mul_sum]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext w
      simp [and_comm]
    rw [hsum_O] at hpars
    have hmul : hsNormSqN n (X - L) = (4 / (2 : ℝ) ^ n) * (O_secN n P - A_secN n 1 P) := by
      field_simp [hDne]
      linarith
    exact hmul
  exact ⟨⟨hPtildeH, hPtilde2, hPtildeTr⟩, ⟨hXH, hXflip⟩, heig_bound, hnorm_odd⟩

/-- Helper: for any Hermitian matrix `X` on `ι` and any `μ : ℝ`, the number of eigenvalue indices
with `hX.eigenvalues i = μ` equals the `finrank` of `ker (X - μ • 1)`. -/
lemma hermitian_eig_count_eq_finrank_ker {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℂ) (hX : X.IsHermitian) (μ : ℝ) :
    (Finset.univ.filter (fun i : ι => hX.eigenvalues i = μ)).card =
      Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (X - (μ : ℂ) • (1 : Matrix ι ι ℂ)))) := by
  let U : Matrix ι ι ℂ := (hX.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU_left : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hX.eigenvectorUnitary.2
  have hU_right : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hX.eigenvectorUnitary.2
  have hspec : X = U * Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Matrix.star_eq_conjTranspose, Function.comp_def] using hX.spectral_theorem
  let D : Matrix ι ι ℂ := Matrix.diagonal (fun i => ((hX.eigenvalues i - μ : ℝ) : ℂ))
  have hconj : X - (μ : ℂ) • 1 = U * D * Uᴴ := by
    rw [hspec]
    have hdiag : Matrix.diagonal (fun _ : ι => (μ : ℂ)) = (μ : ℂ) • (1 : Matrix ι ι ℂ) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    have h1 : (μ : ℂ) • (1 : Matrix ι ι ℂ) = U * Matrix.diagonal (fun _ : ι => (μ : ℂ)) * Uᴴ := by
      rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU_right]
    rw [h1, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [D, hij, Complex.ofReal_sub]
  -- Conjugation by U gives a linear equivalence ker(D) ≃ₗ[ℂ] ker(X - μ • 1)
  let eU : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ) :=
    LinearEquiv.ofLinearMap (Matrix.toLin' U) (Matrix.toLin' Uᴴ)
      (by rw [← Matrix.toLin'_mul, hU_right, Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, hU_left, Matrix.toLin'_one])
  have hker_eq : LinearMap.ker (Matrix.toLin' (X - (μ : ℂ) • 1)) =
      (LinearMap.ker (Matrix.toLin' D)).map eU.toLinearMap := by
    ext v
    simp only [LinearMap.mem_ker, Submodule.mem_map, LinearEquiv.coe_coe, eU,
      LinearEquiv.coe_ofLinearMap, Matrix.toLin'_apply]
    constructor
    · intro hv
      refine ⟨Uᴴ.mulVec v, ?_, ?_⟩
      · have h1 : U.mulVec (D.mulVec (Uᴴ.mulVec v)) = 0 := by
          rw [hconj, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hv
          exact hv
        calc D.mulVec (Uᴴ.mulVec v)
            = (Uᴴ * U).mulVec (D.mulVec (Uᴴ.mulVec v)) := by rw [hU_left, Matrix.one_mulVec]
          _ = Uᴴ.mulVec (U.mulVec (D.mulVec (Uᴴ.mulVec v))) := by rw [← Matrix.mulVec_mulVec]
          _ = 0 := by rw [h1, Matrix.mulVec_zero]
      · rw [Matrix.mulVec_mulVec, hU_right, Matrix.one_mulVec]
    · rintro ⟨w, hw, rfl⟩
      calc (X - (μ : ℂ) • 1).mulVec (U.mulVec w)
          = ((U * D * Uᴴ) * U).mulVec w := by rw [hconj, Matrix.mulVec_mulVec]
        _ = (U * D * (Uᴴ * U)).mulVec w := by rw [Matrix.mul_assoc (U * D)]
        _ = (U * D).mulVec w := by rw [hU_left, Matrix.mul_one]
        _ = U.mulVec (D.mulVec w) := by rw [← Matrix.mulVec_mulVec]
        _ = 0 := by rw [hw, Matrix.mulVec_zero]
  have hfr_map : Module.finrank ℂ ((LinearMap.ker (Matrix.toLin' D)).map eU.toLinearMap) =
      Module.finrank ℂ (LinearMap.ker (Matrix.toLin' D)) :=
    (eU.submoduleMap _).finrank_eq.symm
  rw [hker_eq, hfr_map]
  -- Now ker(D) = {w : ι → ℂ | ∀ i, hX.eigenvalues i ≠ μ → w i = 0}
  let S : Finset ι := Finset.univ.filter (fun i : ι => hX.eigenvalues i = μ)
  let eS : (S → ℂ) ≃ₗ[ℂ] LinearMap.ker (Matrix.toLin' D) :=
    { toFun := fun f => ⟨fun i => if hi : i ∈ S then f ⟨i, hi⟩ else 0, by
        rw [LinearMap.mem_ker, Matrix.toLin'_apply]
        ext i
        simp only [D, Matrix.mulVec_diagonal, Pi.zero_apply]
        by_cases hi : i ∈ S
        · have heq : hX.eigenvalues i = μ := (Finset.mem_filter.mp hi).2
          simp [heq]
        · simp [hi]⟩
      map_add' := fun f g => by
        ext i; by_cases hi : i ∈ S <;> simp [hi]
      map_smul' := fun c f => by
        ext i; by_cases hi : i ∈ S <;> simp [hi]
      invFun := fun w => fun i => w.1 i.1
      left_inv := fun f => by ext ⟨i, hi⟩; simp [hi]
      right_inv := fun w => by
        ext i
        by_cases hi : i ∈ S
        · simp [hi]
        · simp only [hi, ↓reduceDIte]
          have hne : hX.eigenvalues i ≠ μ := by
            intro h; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have hwi := congr_fun (LinearMap.mem_ker.mp w.2) i
          simp only [Matrix.toLin'_apply, D, Matrix.mulVec_diagonal, Pi.zero_apply] at hwi
          have hneC : ((hX.eigenvalues i - μ : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne)
          exact (mul_eq_zero.mp hwi).resolve_left hneC |>.symm }
  rw [← eS.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]


end IsotropicZeroErrorSchmidt.SpinFlipRankClipping
