import A37Carleman.ForestBlocks
import A37Carleman.TreeRootSplit

/-!
# Concrete inverse coefficients and majorant bound

The inverse coefficients are constructed recursively in degree. Only strictly
lower-degree coefficients appear in the nonlinear substitution sum. This
module derives the inverse coefficient and block norm bounds from that
construction; the two-sided composition identity is a separate obligation.
-/

namespace A37Carleman

open scoped BigOperators Classical Matrix

set_option maxHeartbeats 2000000

variable {N : ℕ}

/-- The tensor product of a forest depends only on its listed degrees. -/
theorem forestBlock_congr_on
    (P Q : (m : ℕ) → Matrix (Fin N) (Fin m → Fin N) ℂ)
    (c : List ℕ) (h : ∀ x ∈ c, P x = Q x) :
    forestBlock P c = forestBlock Q c := by
  induction c with
  | nil => rfl
  | cons m c ih =>
    simp only [forestBlock]
    rw [h m (by simp), ih (fun x hx => h x (by simp [hx]))]

/-- Composition blocks use only the degrees occurring in their compositions. -/
theorem compositionBlock_congr_on
    (P Q : (m : ℕ) → Matrix (Fin N) (Fin m → Fin N) ℂ)
    (a b : ℕ) (h : ∀ c ∈ compositions b a, ∀ x ∈ c, P x = Q x) :
    compositionBlock P a b = compositionBlock Q a b := by
  unfold compositionBlock
  congr 1
  apply List.map_congr_left
  intro c hc
  unfold forestTerm
  split_ifs
  · rw [forestBlock_congr_on P Q c (h c hc)]
  all_goals rfl

/-- The candidate inverse change of coordinates, computed from any forward
coefficient family. The guard makes well-foundedness explicit. -/
noncomputable def inverseCoefficient
    (P : (m : ℕ) → Matrix (Fin N) (Fin m → Fin N) ℂ) :
    (m : ℕ) → Matrix (Fin N) (Fin m → Fin N) ℂ
  | 0 => 0
  | 1 => Matrix.of fun a w => if a = w 0 then 1 else 0
  | n + 2 =>
    -(∑ r ∈ Finset.Icc 2 (n + 2), P r *
      compositionBlock
        (fun x => if hx : x < n + 2 then inverseCoefficient P x else 0) r (n + 2))
termination_by m => m
decreasing_by omega

theorem inverseCoefficient_zero
    (P : (m : ℕ) → Matrix (Fin N) (Fin m → Fin N) ℂ) :
    inverseCoefficient P 0 = 0 := by rw [inverseCoefficient]

theorem inverseCoefficient_one_norm_le
    (P : (m : ℕ) → Matrix (Fin N) (Fin m → Fin N) ℂ) :
    matOpNorm (inverseCoefficient P 1) ≤ 1 := by
  rw [inverseCoefficient]
  have hre : (Matrix.of fun i (j : Fin 1 → Fin N) => if i = j 0 then (1 : ℂ) else 0) =
      Matrix.reindex (Equiv.refl (Fin N)) tupleOneEquiv.symm (1 : Matrix (Fin N) (Fin N) ℂ) := by
    ext i j
    simp [tupleOneEquiv, Matrix.one_apply]
  rw [hre, matOpNorm_reindex]
  exact matOpNorm_one_le

/-- The guarded construction satisfies the unguarded concrete substitution
recurrence, since each part of a composition into at least two parts is smaller. -/
theorem inverseCoefficient_rec
    (P : (m : ℕ) → Matrix (Fin N) (Fin m → Fin N) ℂ)
    (m : ℕ) (hm : 2 ≤ m) :
    inverseCoefficient P m =
      -(∑ r ∈ Finset.Icc 2 m, P r * compositionBlock (inverseCoefficient P) r m) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  rw [inverseCoefficient]
  congr 1
  apply Finset.sum_congr rfl
  intro r hr
  apply congrArg (fun M => P r * M)
  apply compositionBlock_congr_on
  intro c hc x hx
  have hlt := mem_compositions_lt_of_ge_two (Finset.mem_Icc.mp hr).1 hc x hx
  simp [hlt]

/-- The concrete inverse coefficient norms satisfy the previously proved scalar
majorant recurrence. -/
theorem inverseCoefficient_norm_rec
    (P : (m : ℕ) → Matrix (Fin N) (Fin m → Fin N) ℂ)
    {R : ℝ} (hR : 0 ≤ R)
    (hP : ∀ r, 1 ≤ r → matOpNorm (P r) ≤ R ^ (r - 1))
    (m : ℕ) (hm : 2 ≤ m) :
    matOpNorm (inverseCoefficient P m) ≤
      ∑ r ∈ Finset.Icc 2 m, R ^ (r - 1) *
        compProdSum (fun x => matOpNorm (inverseCoefficient P x)) m r := by
  rw [inverseCoefficient_rec P m hm, matOpNorm_neg]
  apply le_trans (matOpNorm_sum_le _ _)
  apply Finset.sum_le_sum
  intro r hr
  calc
    _ ≤ matOpNorm (P r) * matOpNorm (compositionBlock (inverseCoefficient P) r m) :=
      matOpNorm_mul_le _ _
    _ ≤ R ^ (r - 1) * compProdSum (fun x => matOpNorm (inverseCoefficient P x)) m r := by
      apply mul_le_mul (hP r (by have := (Finset.mem_Icc.mp hr).1; omega))
      · exact compositionBlock_norm_le (inverseCoefficient P) _
          (fun x => matOpNorm_nonneg _) (fun x => le_rfl) r m
      · exact matOpNorm_nonneg _
      · exact pow_nonneg hR _

theorem inverseCoefficient_majorant
    (P : (m : ℕ) → Matrix (Fin N) (Fin m → Fin N) ℂ)
    {R : ℝ} (hR : 0 < R)
    (hP : ∀ r, 1 ≤ r → matOpNorm (P r) ≤ R ^ (r - 1)) :
    ∀ m, matOpNorm (inverseCoefficient P m) ≤ majorantCoeff R m := by
  have h := (inverse_carleman_block_bound hR
    (φ := fun m => matOpNorm (inverseCoefficient P m))
    (fun _ => matOpNorm_nonneg _) (inverseCoefficient_one_norm_le P)
    (inverseCoefficient_norm_rec P hR.le hP)).1
  intro m
  by_cases hm : m = 0
  · subst m
    rw [inverseCoefficient_zero, matOpNorm_zero]
    simp [majorantCoeff]
  · exact h m (by omega)

/-- The constructed candidate inverse blocks inherit the geometric majorant. -/
theorem inverseCompositionBlock_norm_le
    (P : (m : ℕ) → Matrix (Fin N) (Fin m → Fin N) ℂ)
    {R : ℝ} (hR : 0 < R)
    (hP : ∀ r, 1 ≤ r → matOpNorm (P r) ≤ R ^ (r - 1))
    {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    matOpNorm (compositionBlock (inverseCoefficient P) a b) ≤
      (3 / 2 : ℝ)^a * (6 * R)^(b - a) :=
  compositionBlock_majorant_le (inverseCoefficient P) hR
    (inverseCoefficient_majorant P hR hP) ha hab

/-- Specialize the bound to the actual forward Sylvester coefficients. -/
theorem concreteInverseBlock_norm_le {lam : Fin N → ℂ} {Δ ν : ℝ}
    (hD : IsDiophantine lam Δ ν) {s : ℕ}
    {F : Matrix (Fin N) (Fin N × Fin N) ℂ} (hF : IsColSparse s F)
    (hR : 0 < R_base Δ ν (matOpNorm F) s)
    {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    matOpNorm (compositionBlock (inverseCoefficient (psiCoefficient lam F)) a b) ≤
      (3 / 2 : ℝ)^a * (6 * R_base Δ ν (matOpNorm F) s)^(b - a) :=
  inverseCompositionBlock_norm_le (psiCoefficient lam F) hR
    (fun m hm => psiCoefficient_norm_le hD hF m hm) ha hab

/-- Candidate inverse finite matrix, assembled from the concrete inverse
recursion. -/
noncomputable def truncatedInverseMatrix (lam : Fin N → ℂ)
    (F : Matrix (Fin N) (Fin N × Fin N) ℂ) (k : ℕ) :
    Matrix (TruncatedIndex N k) (TruncatedIndex N k) ℂ :=
  assembleBlocks (compositionBlock (inverseCoefficient (psiCoefficient lam F)))

end A37Carleman
