import QutritFull
import QutritRigidityGap

/-!
# End-to-end unconditional rigidity bridges: calibration variance gap & all-copy Bell-product attainment

Unconditional Lean 4 formalization bridging `complete-bell-pair-rigidity` directly to
`QutritFull`:
1. **Unconditional site-variance gap** (`odd_norming_siteVariance_gap`): directly from
   `actual_calibration_gate` and `qutrit_determinant_all_tensor_powers`, for every `m`,
   every odd-copy norming triple `(x, y, z)`, and every physical site `j : Fin (2*m+1)`,
   either `v = 0` or `1 / 4 ≤ v` (hence `‖M‖_F² = 8v ≥ 2 > 1/9`).
2. **All-copy even Bell-product construction** (`bellProduct m : QWord (2*m) → ℂ`):
   unconditionally proved to be unit-norm (`bellProduct_vecSq`) and to attain
   `‖determinantTri (2*m) (bellProduct m) (bellProduct m) (bellProduct m)‖² = tSq (2*m)`
   for every `m : ℕ` (closing the reverse direction of Theorem `all`).
3. **All-copy odd alternating maximizer construction**: for every `m : ℕ`, tensoring
   the standard orthonormal qutrit basis `(e₀, e₁, e₂)` with `bellProduct m` attains
   `‖determinantTri (2*m+1) ...‖² = tSq (2*m+1)` (closing the reverse direction of the
   odd alternating theorem).
-/

open scoped BigOperators Matrix
namespace QutritWernerHolevo.RigidityEndToEnd

open QutritWernerHolevo
open QutritWernerHolevo.Rigidity

/-! ### 1. Unconditional site-variance gap from `QutritFull` -/

/-- Directly from `actual_calibration_gate` and `qutrit_determinant_all_tensor_powers`:
    at every site `j` of every odd-copy norming triple `(x, y, z)`, the site variance
    `v` satisfies `v = 0 ∨ 1 / 4 ≤ v` (strengthening Lemma `gap` to `8v ≥ 2`). -/
theorem odd_norming_siteVariance_gap (m : ℕ) (x y z : QWord (2 * m + 1) → ℂ)
    (hx : vecSq x = 1) (hy : vecSq y = 1) (hz : vecSq z = 1)
    (hmax : ‖determinantTri (2 * m + 1) x y z‖ ^ 2 = tSq (2 * m + 1))
    (j : Fin (2 * m + 1)) :
    let v := siteVariance ((((Real.sqrt 3)⁻¹ : ℝ) : ℂ) • normingRows m x y z) j
    v = 0 ∨ 1 / 4 ≤ v := by
  intro v
  have hgate := actual_calibration_gate m x y z hx hy hz hmax j
  obtain ⟨heven, hodd⟩ := qutrit_determinant_all_tensor_powers m
  have hratio : tSq (2 * m + 1) / tSq (2 * m) = 1 := by
    rw [heven, hodd]
    exact div_self (by positivity)
  change (tSq (2 * m + 1) / tSq (2 * m)) * (1 + 4 * v) ≤ 1 + 3 * v + 2 * v * Real.sqrt v at hgate
  rw [hratio, one_mul] at hgate
  have hv : 0 ≤ v := by
    dsimp only [v]
    rw [← actualSiteGram_variance]
    exact centeredGram_variance_nonneg _ (actualSiteGram_hermitian _ _)
  by_cases h0 : v = 0
  · exact Or.inl h0
  · right
    have hvpos : 0 < v := lt_of_le_of_ne hv (Ne.symm h0)
    have h1 : v ≤ 2 * v * Real.sqrt v := by linarith
    have h2 : 1 / 2 ≤ Real.sqrt v := by nlinarith
    have hsq := Real.sq_sqrt hv
    nlinarith

/-! ### 2. All-copy even Bell-product attainment for every `m : ℕ` -/

/-- The `m`-fold tensor product of two-qutrit maximally entangled Bell pairs
    `bellPair^{⊗ m}` on `2*m` qutrit sites. -/
noncomputable def bellProduct : (m : ℕ) → (QWord (2 * m) → ℂ)
  | 0 => fun _ => 1
  | m + 1 => joinedVec (2 * m) 2 (bellProduct m) bellPair

theorem bellProduct_vecSq (m : ℕ) : vecSq (bellProduct m) = 1 := by
  induction m with
  | zero =>
    unfold bellProduct vecSq
    simp
  | succ m ih =>
    unfold bellProduct
    rw [joinedVec_sq, ih, bellPair_vecSq, one_mul]

/-- Exact determinant-form modulus squared of `bellProduct m`:
    `‖E_{2m}(B, B, B)‖² = (4/3)^m = tSq (2*m)` for every `m : ℕ`. -/
theorem bellProduct_attains_tSq (m : ℕ) :
    ‖determinantTri (2 * m) (bellProduct m) (bellProduct m) (bellProduct m)‖ ^ 2 =
      tSq (2 * m) := by
  rw [(qutrit_determinant_all_tensor_powers m).1]
  induction m with
  | zero =>
    unfold bellProduct determinantTri eTensor
    simp
  | succ m ih =>
    change ‖determinantTri (2 * m + 2)
        (joinedVec (2 * m) 2 (bellProduct m) bellPair)
        (joinedVec (2 * m) 2 (bellProduct m) bellPair)
        (joinedVec (2 * m) 2 (bellProduct m) bellPair)‖ ^ 2 = (4 / 3 : ℝ) ^ (m + 1)
    rw [determinantTri_joined, norm_mul, mul_pow, ih, bellPair_attains_tSq_two, pow_succ]

/-! ### 3. All-copy odd alternating maximizer attainment for every `m : ℕ` -/

/-- Single-site computational basis vector `|k⟩` on `QWord 1`. -/
def basisOne (k : Fin 3) : QWord 1 → ℂ :=
  fun a => if a 0 = k then 1 else 0

theorem basisOne_vecSq (k : Fin 3) : vecSq (basisOne k) = 1 := by
  unfold vecSq basisOne
  let e : QWord 1 ≃ Fin 3 :=
    { toFun := fun a => a 0
      invFun := fun x _ => x
      left_inv := fun a => by funext i; fin_cases i; rfl
      right_inv := fun _ => rfl }
  rw [Fintype.sum_equiv e _ (fun x => Complex.normSq (if x = k then (1 : ℂ) else 0))
    (fun a => by simp [e])]
  rw [Finset.sum_eq_single k]
  · simp
  · intro x _ hx; simp [hx]
  · intro h; exact absurd (Finset.mem_univ k) h

theorem determinantTri_basisOne :
    determinantTri 1 (basisOne 0) (basisOne 1) (basisOne 2) = 1 := by
  unfold determinantTri basisOne eTensor
  let e : QWord 1 ≃ Fin 3 :=
    { toFun := fun a => a 0
      invFun := fun x _ => x
      left_inv := fun a => by funext i; fin_cases i; rfl
      right_inv := fun _ => rfl }
  calc
    _ = ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        (eps a.val b.val c.val : ℂ) * (if a = 0 then (1 : ℂ) else 0) *
        (if b = 1 then (1 : ℂ) else 0) * (if c = 2 then (1 : ℂ) else 0) := by
      refine Fintype.sum_equiv e _ _ fun a => ?_
      refine Fintype.sum_equiv e _ _ fun b => ?_
      refine Fintype.sum_equiv e _ _ fun c => ?_
      simp [e]
    _ = (eps 0 1 2 : ℂ) := by
      rw [Finset.sum_eq_single (0 : Fin 3)]
      · rw [Finset.sum_eq_single (1 : Fin 3)]
        · rw [Finset.sum_eq_single (2 : Fin 3)]
          · simp
          · intro c _ hc; simp [hc]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro b _ hb; apply Finset.sum_eq_zero; intro c _; simp [hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a _ ha; apply Finset.sum_eq_zero; intro b _; apply Finset.sum_eq_zero; intro c _
        simp [ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    _ = 1 := by norm_num [eps]

/-- Odd alternating maximizer triple `(bellProduct m ⊗ |0⟩, bellProduct m ⊗ |1⟩, bellProduct m ⊗ |2⟩)`
    is unit-norm and attains `tSq (2*m + 1)` for every `m : ℕ`. -/
theorem odd_bellProduct_attains_tSq (m : ℕ) :
    vecSq (joinedVec (2 * m) 1 (bellProduct m) (basisOne 0)) = 1 ∧
    vecSq (joinedVec (2 * m) 1 (bellProduct m) (basisOne 1)) = 1 ∧
    vecSq (joinedVec (2 * m) 1 (bellProduct m) (basisOne 2)) = 1 ∧
    ‖determinantTri (2 * m + 1)
      (joinedVec (2 * m) 1 (bellProduct m) (basisOne 0))
      (joinedVec (2 * m) 1 (bellProduct m) (basisOne 1))
      (joinedVec (2 * m) 1 (bellProduct m) (basisOne 2))‖ ^ 2 = tSq (2 * m + 1) := by
  refine ⟨by rw [joinedVec_sq, bellProduct_vecSq, basisOne_vecSq, one_mul],
    by rw [joinedVec_sq, bellProduct_vecSq, basisOne_vecSq, one_mul],
    by rw [joinedVec_sq, bellProduct_vecSq, basisOne_vecSq, one_mul], ?_⟩
  rw [determinantTri_joined, determinantTri_basisOne, mul_one, bellProduct_attains_tSq,
    (qutrit_determinant_all_tensor_powers m).1, (qutrit_determinant_all_tensor_powers m).2]

end QutritWernerHolevo.RigidityEndToEnd
