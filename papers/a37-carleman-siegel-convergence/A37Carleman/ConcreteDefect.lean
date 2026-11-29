import Mathlib.Algebra.BigOperators.Ring.Finset
import A37Carleman.ConcreteHierarchy

/-!
# Euclidean norms of concrete tensor powers

These identities give the dimension-independent bound for the actual
last-block defect of a truncated Carleman system.
-/

namespace A37Carleman

open scoped BigOperators Classical Matrix

variable {N : ℕ}

/-- Ordered tensor product of a family of vectors, in Euclidean coordinates. -/
noncomputable def mixedTensor {j : ℕ} (v : Fin j → EuclideanSpace ℂ (Fin N)) :
    EuclideanSpace ℂ (Fin j → Fin N) :=
  WithLp.toLp 2 (fun i => ∏ p : Fin j, v p (i p))

theorem mixedTensor_norm {j : ℕ} (v : Fin j → EuclideanSpace ℂ (Fin N)) :
    ‖mixedTensor v‖ = ∏ p : Fin j, ‖v p‖ := by
  classical
  have hs : ‖mixedTensor v‖ ^ 2 = (∏ p : Fin j, ‖v p‖) ^ 2 := by
    rw [euclid_norm_sq]
    change (∑ i : Fin j → Fin N, ‖∏ p : Fin j, v p (i p)‖ ^ 2) = _
    calc
      (∑ i : Fin j → Fin N, ‖∏ p : Fin j, v p (i p)‖ ^ 2) =
          ∑ i : Fin j → Fin N, ∏ p : Fin j, ‖v p (i p)‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [pow_two, norm_prod, Finset.prod_mul_distrib]
      _ = ∏ p : Fin j, ∑ a : Fin N, ‖v p a‖ ^ 2 :=
        (Fintype.prod_sum (fun p : Fin j => fun a : Fin N => ‖v p a‖ ^ 2)).symm
      _ = (∏ p : Fin j, ‖v p‖) ^ 2 := by
        simp_rw [← euclid_norm_sq]
        simp only [pow_two, Finset.prod_mul_distrib]
  have hp : 0 ≤ ∏ p : Fin j, ‖v p‖ :=
    Finset.prod_nonneg fun _ _ => norm_nonneg _
  nlinarith [norm_nonneg (mixedTensor v)]

theorem tensorPower_norm (x : EuclideanSpace ℂ (Fin N)) (j : ℕ) :
    ‖(WithLp.toLp 2 (tensorPower (fun a => x a) j) :
      EuclideanSpace ℂ (Fin j → Fin N))‖ = ‖x‖ ^ j := by
  change ‖mixedTensor (fun _ : Fin j => x)‖ = ‖x‖ ^ j
  rw [mixedTensor_norm]
  simp

/-- Two-letter tensor, using the pair indexing of the original quadratic term. -/
noncomputable def pairTensor (x : EuclideanSpace ℂ (Fin N)) :
    EuclideanSpace ℂ (Fin N × Fin N) :=
  WithLp.toLp 2 (fun q => x q.1 * x q.2)

theorem pairTensor_norm (x : EuclideanSpace ℂ (Fin N)) :
    ‖pairTensor x‖ = ‖x‖ ^ 2 := by
  have hs : ‖pairTensor x‖ ^ 2 = (‖x‖ ^ 2) ^ 2 := by
    rw [euclid_norm_sq, euclid_norm_sq x]
    change (∑ q : Fin N × Fin N, ‖x q.1 * x q.2‖ ^ 2) = _
    simp only [norm_mul, mul_pow, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, pow_two]
  nlinarith [norm_nonneg (pairTensor x), sq_nonneg ‖x‖]

noncomputable def quadraticEval (F : Matrix (Fin N) (Fin N × Fin N) ℂ)
    (x : EuclideanSpace ℂ (Fin N)) : EuclideanSpace ℂ (Fin N) :=
  matToEuclidCLM F (pairTensor x)

theorem quadraticEval_norm_le (F : Matrix (Fin N) (Fin N × Fin N) ℂ)
    (x : EuclideanSpace ℂ (Fin N)) :
    ‖quadraticEval F x‖ ≤ matOpNorm F * ‖x‖ ^ 2 := by
  unfold quadraticEval
  simpa only [pairTensor_norm] using matOpNorm_vec_le F (pairTensor x)

/-- Tensor with the vector g in slot r and x in every other slot. -/
noncomputable def oneSlotTensor {j : ℕ} (r : Fin j)
    (x g : EuclideanSpace ℂ (Fin N)) : EuclideanSpace ℂ (Fin j → Fin N) :=
  mixedTensor (fun p => if p = r then g else x)

theorem oneSlotTensor_apply {j : ℕ} (r : Fin j)
    (x g : EuclideanSpace ℂ (Fin N)) (i : Fin j → Fin N) :
    oneSlotTensor r x g i =
      (∏ p ∈ (Finset.univ : Finset (Fin j)).erase r, x (i p)) * g (i r) := by
  classical
  change (∏ p : Fin j, (if p = r then g else x) (i p)) = _
  rw [← Finset.prod_erase_mul Finset.univ (fun p : Fin j => (if p = r then g else x) (i p))
    (Finset.mem_univ r)]
  simp only [if_true, eq_self]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  rw [if_neg (Finset.mem_erase.mp hp).1]

theorem oneSlotTensor_norm {j : ℕ} (r : Fin j)
    (x g : EuclideanSpace ℂ (Fin N)) :
    ‖oneSlotTensor r x g‖ = ‖x‖ ^ (j - 1) * ‖g‖ := by
  classical
  unfold oneSlotTensor
  rw [mixedTensor_norm]
  rw [← Finset.prod_erase_mul Finset.univ
    (fun p : Fin j => ‖if p = r then g else x‖) (Finset.mem_univ r)]
  simp only [if_true, eq_self]
  have hprod : (∏ p ∈ (Finset.univ : Finset (Fin j)).erase r,
      ‖if p = r then g else x‖) = ∏ _p ∈ (Finset.univ : Finset (Fin j)).erase r, ‖x‖ := by
    apply Finset.prod_congr rfl
    intro p hp
    rw [if_neg (Finset.mem_erase.mp hp).1]
  simp only [hprod, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ r),
    Finset.card_univ, Fintype.card_fin]

/-- Actual top-degree defect: the sum of quadratic insertions into all slots. -/
noncomputable def topDegreeDefect (F : Matrix (Fin N) (Fin N × Fin N) ℂ)
    (x : EuclideanSpace ℂ (Fin N)) (j : ℕ) :
    EuclideanSpace ℂ (Fin j → Fin N) :=
  ∑ r : Fin j, oneSlotTensor r x (quadraticEval F x)

theorem topDegreeDefect_norm_le (F : Matrix (Fin N) (Fin N × Fin N) ℂ)
    (x : EuclideanSpace ℂ (Fin N)) {j : ℕ} (hj : 1 ≤ j) :
    ‖topDegreeDefect F x j‖ ≤ (j : ℝ) * matOpNorm F * ‖x‖ ^ (j + 1) := by
  unfold topDegreeDefect
  have hpow : j - 1 + 2 = j + 1 := by omega
  calc
    ‖∑ r : Fin j, oneSlotTensor r x (quadraticEval F x)‖ ≤
        ∑ r : Fin j, ‖oneSlotTensor r x (quadraticEval F x)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _r : Fin j, ‖x‖ ^ (j - 1) * (matOpNorm F * ‖x‖ ^ 2) := by
      apply Finset.sum_le_sum
      intro r _
      rw [oneSlotTensor_norm]
      exact mul_le_mul_of_nonneg_left (quadraticEval_norm_le F x) (by positivity)
    _ = (j : ℝ) * matOpNorm F * ‖x‖ ^ (j + 1) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← hpow, pow_add]
      ring

/-- The defect norm bound applies to the concrete superdiagonal block,
not an arbitrary input vector supplied to the abstract main theorem. -/
theorem topDegreeDefect_eq_block (F : Matrix (Fin N) (Fin N × Fin N) ℂ)
    (x : EuclideanSpace ℂ (Fin N)) (j : ℕ) :
    topDegreeDefect F x j =
      matToEuclidCLM (quadraticBlock F j)
        (WithLp.toLp 2 (tensorPower (fun a => x a) (j + 1))) := by
  classical
  ext i
  simp only [topDegreeDefect, WithLp.ofLp_sum, Finset.sum_apply, oneSlotTensor_apply]
  have hq : ∀ a : Fin N, quadraticEval F x a =
      ∑ q : Fin N × Fin N, F a q * (x q.1 * x q.2) := by
    intro a
    simp [quadraticEval, pairTensor, matToEuclidCLM, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  simp only [hq]
  change _ = (quadraticBlock F j).mulVec (tensorPower (fun a => x a) (j + 1)) i
  rw [quadraticBlock_tensorPower]

end A37Carleman
