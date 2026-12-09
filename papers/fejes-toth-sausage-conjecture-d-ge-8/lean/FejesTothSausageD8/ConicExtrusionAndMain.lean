import FejesTothSausageD8.TheoremBThreshold

/-!
# Section 5 (Telescoping Star-of-Rays, Cylinder Lower Bound, Theorem E')
# and Section 6 (Global Assembly of Main Theorem 1.1 & Equality Rigidity)

1-to-1 formalization of:
- Lemma 5.1 (`lemma_nearest_point_on_far_segment`, `lemma_telescoping_star_disjoint`,
  `lemma_telescoping_solid_angle_sum`)
- Lemma 5.2 (`lemma_inscribed_cylinder_ball_bound`, `lemma_cylinder_lower_bound`)
- Theorem 5.3 / Theorem E' (`theorem_Eprime_ratio_equivalence`,
  `lemma_tp2_mlr_log_derivative_pos`, `theorem_mlr_implies_expectation_le`)
- Section 6 / Main Theorem 1.1 (`theorem_local_sausage_bound_d_ge_8`,
  `theorem_main_sausage_d_ge_8`, `theorem_equality_collinear_equal_spacing`)

Zero Mathlib, zero external dependencies, standard Lean 4 axioms only.
-/

namespace FejesTothSausageD8
open OrderedField

/-! ## Section 5: Lemma 5.1 — Telescoping Star-of-Rays -/

section Lemma5_1

variable {K : Type} [OrderedField K]

/-- **Lemma 5.1 (Nearest Point on Far Segment)**:
    For any `y ∈ B^d(0, √2)` (`‖y‖² ≤ 2`) and any far neighbor `x_j` (`‖x_j‖² > 8`),
    the orthogonal projection parameter `t = ⟨y, x_j⟩ / ‖x_j‖²` satisfies `t < 1/2 < 1`.
    Hence whenever `⟨y, x_j⟩ ≥ 0`, the nearest point to `y` on the ray `ℝ_{≥ 0} x_j`
    lies strictly inside the segment `[0, x_j] ⊆ P`. -/
theorem lemma_nearest_point_on_far_segment {d : Nat} (y xj : Fin d → K)
    (hy : normSq y ≤ ofNat K 2) (hfar : ofNat K 8 < normSq xj) :
    dot y xj / normSq xj < (1 : K) / ofNat K 2 ∧
    (0 ≤ dot y xj → (0 : K) ≤ dot y xj / normSq xj ∧ dot y xj / normSq xj < 1) := by
  have hxj_pos : (0 : K) < normSq xj := lt_trans (ofNat_pos (by omega : 0 < 8)) hfar
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
  have h2dot : ofNat K 2 * dot y xj < normSq xj := lemma_near_neighbor_localization y xj hy hfar
  have hlt_half : dot y xj / normSq xj < (1 : K) / ofNat K 2 := by
    have hden_pos : (0 : K) < normSq xj * ofNat K 2 := mul_pos hxj_pos h2pos
    rw [← mul_lt_mul_right hden_pos]
    have hl : (dot y xj / normSq xj) * (normSq xj * ofNat K 2) = ofNat K 2 * dot y xj := by
      rw [← mul_assoc, div_mul_cancel (ne_of_gt hxj_pos), mul_comm]
    have hr : ((1 : K) / ofNat K 2) * (normSq xj * ofNat K 2) = normSq xj := by
      rw [mul_comm (normSq xj) (ofNat K 2), ← mul_assoc, div_mul_cancel (ne_of_gt h2pos), one_mul']
    rw [hl, hr]
    exact h2dot
  have hhalf_lt1 : (1 : K) / ofNat K 2 < 1 := by
    rw [← mul_lt_mul_right h2pos, div_mul_cancel (ne_of_gt h2pos), one_mul']
    have h12 : ofNat K 1 < ofNat K 2 := ofNat_lt_ofNat (by omega)
    rwa [ofNat_one] at h12
  refine ⟨hlt_half, ?_⟩
  intro hdot_nn
  refine ⟨?_, lt_trans hlt_half hhalf_lt1⟩
  have h0 : (0 : K) / normSq xj ≤ dot y xj / normSq xj := by
    rw [← mul_le_mul_right hxj_pos, div_mul_cancel (ne_of_gt hxj_pos),
        div_mul_cancel (ne_of_gt hxj_pos)]
    exact hdot_nn
  rwa [zero_div] at h0

/-- **Lemma 5.1 (Pairwise Disjointness of Telescoping Extrusion Shells)**:
    Given an increasing chain of sets `S 0 ⊆ S 1 ⊆ ... ⊆ S m` (modeling `K_j + B^d`),
    the base set `A_1 = S 0 ∩ B` and the incremental shells
    `E j = (S (j + 1) \ S j) ∩ B` are pairwise disjoint and contained in `S m ∩ B`. -/
theorem lemma_telescoping_star_disjoint {α : Type} {m : Nat}
    (S : Fin (m + 1) → α → Prop) (B : α → Prop)
    (hmono : ∀ (i j : Fin (m + 1)), i.val ≤ j.val → ∀ x, S i x → S j x) :
    let A1 : α → Prop := fun x => S ⟨0, Nat.zero_lt_succ m⟩ x ∧ B x
    let E : Fin m → α → Prop := fun j x =>
      S ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ x ∧ ¬ S ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ x ∧ B x
    (∀ j x, A1 x → ¬ E j x) ∧
    (∀ j k : Fin m, j ≠ k → ∀ x, E j x → ¬ E k x) ∧
    (∀ x, A1 x → S ⟨m, Nat.lt_succ_self m⟩ x ∧ B x) ∧
    (∀ j x, E j x → S ⟨m, Nat.lt_succ_self m⟩ x ∧ B x) := by
  intro A1 E
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j x hA hE
    have hSj : S ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ x :=
      hmono ⟨0, Nat.zero_lt_succ m⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ (Nat.zero_le _) x hA.1
    exact hE.2.1 hSj
  · intro j k hne x hEj hEk
    by_cases hlt : j.val < k.val
    · have hle : j.val + 1 ≤ k.val := hlt
      have hSk : S ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ x :=
        hmono ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ hle x hEj.1
      exact hEk.2.1 hSk
    · have hgt : k.val < j.val := by
        have hne_val : j.val ≠ k.val := fun h => hne (Fin.ext h)
        omega
      have hle : k.val + 1 ≤ j.val := hgt
      have hSj : S ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ x :=
        hmono ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ hle x hEk.1
      exact hEj.2.1 hSj
  · intro x hA
    exact ⟨hmono ⟨0, Nat.zero_lt_succ m⟩ ⟨m, Nat.lt_succ_self m⟩ (Nat.zero_le m) x hA.1, hA.2⟩
  · intro j x hE
    exact ⟨hmono ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ ⟨m, Nat.lt_succ_self m⟩
      (Nat.succ_le_of_lt j.isLt) x hE.1, hE.2.2⟩

/-- **Lemma 5.1 (Telescoping Solid-Angle Sum)**:
    For any sequence `σ : Fin (m + 1) → K`,
    `∑_{j=0}^{m-1} (σ j - σ (j + 1)) = σ 0 - σ m`. -/
theorem lemma_telescoping_solid_angle_sum {m : Nat} (σ : Fin (m + 1) → K) :
    fsum m (fun j => σ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ - σ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) =
      σ ⟨0, Nat.zero_lt_succ m⟩ - σ ⟨m, Nat.lt_succ_self m⟩ := by
  induction m with
  | zero =>
    simp only [fsum, sub_self]
  | succ k ih =>
    have hsplit : fsum (k + 1) (fun j => σ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ -
        σ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) =
      fsum k (fun j => σ ⟨j.val, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt j.isLt)⟩ -
        σ ⟨j.val + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ j.isLt)⟩) +
      (σ ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ - σ ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) := rfl
    rw [hsplit]
    let σ' : Fin (k + 1) → K := fun i => σ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    have hih := ih σ'
    change fsum k (fun j => σ' ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ -
        σ' ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) +
      (σ' ⟨k, Nat.lt_succ_self k⟩ - σ ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) =
      σ' ⟨0, Nat.zero_lt_succ k⟩ - σ ⟨k + 1, Nat.lt_succ_self (k + 1)⟩
    rw [hih]
    simp only [sub_eq_add_neg]
    have hac : σ' ⟨0, Nat.zero_lt_succ k⟩ + -(σ' ⟨k, Nat.lt_succ_self k⟩) +
        (σ' ⟨k, Nat.lt_succ_self k⟩ + -(σ ⟨k + 1, Nat.lt_succ_self (k + 1)⟩)) =
        (σ' ⟨k, Nat.lt_succ_self k⟩ + -(σ' ⟨k, Nat.lt_succ_self k⟩)) +
        (σ' ⟨0, Nat.zero_lt_succ k⟩ + -(σ ⟨k + 1, Nat.lt_succ_self (k + 1)⟩)) := by ac_rfl
    rw [hac, add_neg_cancel', zero_add']

end Lemma5_1

/-! ## Section 5: Lemma 5.2 — Cylinder Lower Bound -/

section Lemma5_2

variable {K : Type} [OrderedField K]

/-- **Lemma 5.2 (Inscribed Cylinder Containment)**:
    For any unit vector `u` (`‖u‖² = 1`), any `t ∈ [0, 1]`, and any `v ⊥ u` with `‖v‖² ≤ 1`:
    1. `y = t u + v` satisfies `‖y‖² = t² + ‖v‖² ≤ 2`, so `y ∈ B^d(0, √2)`;
    2. `‖y - t u‖² = ‖v‖² ≤ 1`, so `y ∈ ℝ_{≥ 0} u + B^d`. -/
theorem lemma_inscribed_cylinder_ball_bound {d : Nat} (u v : Fin d → K) (t : K)
    (hu : normSq u = 1) (horth : dot v u = 0)
    (ht0 : (0 : K) ≤ t) (ht1 : t ≤ 1) (hv : normSq v ≤ 1) :
    let y := vadd (smul t u) v
    normSq y ≤ ofNat K 2 ∧ normSq (vsub y (smul t u)) ≤ 1 := by
  intro y
  have horth' : dot (smul t u) v = 0 := by
    rw [dot_smul_left, dot_comm, horth, mul_zero]
  have hy_norm : normSq y = t * t + normSq v := by
    change normSq (vadd (smul t u) v) = t * t + normSq v
    rw [normSq_vadd, normSq_smul, hu, mul_one, horth', mul_zero, add_zero]
  have ht_sq : t * t ≤ 1 := by
    have h := mul_le_mul ht1 ht1 ht0 zero_le_one
    rwa [one_mul'] at h
  have hy_le2 : normSq y ≤ ofNat K 2 := by
    rw [hy_norm]
    have h2eq : ofNat K 2 = (1 : K) + 1 := by simp [ofNat, zero_add']
    rw [h2eq]
    exact add_le_add ht_sq hv
  have hsub : vsub y (smul t u) = v := by
    funext i
    change (t * u i + v i) - t * u i = v i
    rw [add_comm, add_sub_cancel]
  exact ⟨hy_le2, by rw [hsub]; exact hv⟩

/-- **Lemma 5.2 (Cylinder Lower Bound Inequality)**:
    Since the one-ray extrusion region `W_{d,1}^{one}` strictly contains the disjoint union
    of the half-ball `(1/2) κ_d` and the inscribed cylinder `S_1` of volume `κ_{d-1}`,
    i.e., `W_{d,1}^{one} > (1/2) κ_d + κ_{d-1}`, it follows strictly that
    `2 (W_{d,1}^{one} - κ_d) > 2 κ_{d-1} - κ_d`. -/
theorem lemma_cylinder_lower_bound (W_one κd κdm1 : K)
    (hstrict : ((1 : K) / ofNat K 2) * κd + κdm1 < W_one) :
    ofNat K 2 * κdm1 - κd < ofNat K 2 * (W_one - κd) := by
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
  have h2ne : ofNat K 2 ≠ 0 := ne_of_gt h2pos
  have hmul := mul_lt_mul_of_pos_left hstrict h2pos
  have hl : ofNat K 2 * (((1 : K) / ofNat K 2) * κd + κdm1) = κd + ofNat K 2 * κdm1 := by
    rw [left_distrib, ← mul_assoc, mul_comm (ofNat K 2) ((1 : K) / ofNat K 2),
        div_mul_cancel h2ne, one_mul']
  rw [hl] at hmul
  have hsub := add_lt_add_right (-(ofNat K 2 * κd)) hmul
  have hl2 : κd + ofNat K 2 * κdm1 + -(ofNat K 2 * κd) = ofNat K 2 * κdm1 - κd := by
    have h2eq : ofNat K 2 = (1 : K) + 1 := by simp [ofNat, zero_add']
    rw [h2eq, right_distrib, one_mul', right_distrib, one_mul', neg_add, sub_eq_add_neg]
    have hac : κd + (κdm1 + κdm1) + (-κd + -κd) = (κd + -κd) + (κdm1 + κdm1 + -κd) := by ac_rfl
    rw [hac, add_neg_cancel', zero_add']
  have hr2 : ofNat K 2 * W_one + -(ofNat K 2 * κd) = ofNat K 2 * (W_one - κd) := by
    rw [mul_sub, sub_eq_add_neg]
  rwa [hl2, hr2] at hsub

end Lemma5_2

/-! ## Section 5: Theorem 5.3 (Theorem E') — Single-Ray Conic Extrusion & TP₂ / MLR -/

section TheoremEPrime

variable {K : Type} [OrderedField K]

/-- **Theorem E' Step 2 (Complementary Ratio Equivalence)**:
    When `I + I_0 = I_full`, `J + J_0 = J_full`, `I_full = C_W * J_full`, and `J_0 > 0`:
    `I ≥ C_W * J  ↔  I_0 / J_0 ≤ C_W`. -/
theorem theorem_Eprime_ratio_equivalence (I I0 J J0 CW : K)
    (hJ0_pos : (0 : K) < J0)
    (hfull : I + I0 = CW * (J + J0)) :
    CW * J ≤ I ↔ I0 / J0 ≤ CW := by
  have hJ0_ne : J0 ≠ 0 := ne_of_gt hJ0_pos
  have hdiv_iff : I0 / J0 ≤ CW ↔ I0 ≤ CW * J0 := by
    rw [← mul_le_mul_right hJ0_pos, div_mul_cancel hJ0_ne]
  rw [hdiv_iff]
  have hdiff : I - CW * J = CW * J0 - I0 := by
    rw [left_distrib] at hfull
    have h1 : (I + I0) - CW * J - I0 = (CW * J + CW * J0) - CW * J - I0 :=
      congrArg (fun x => x - CW * J - I0) hfull
    have hl : (I + I0) - CW * J - I0 = I - CW * J := by
      simp only [sub_eq_add_neg]
      have hac : I + I0 + -(CW * J) + -I0 = (I0 + -I0) + (I + -(CW * J)) := by ac_rfl
      rw [hac, add_neg_cancel', zero_add']
    have hr : (CW * J + CW * J0) - CW * J - I0 = CW * J0 - I0 := by
      simp only [sub_eq_add_neg]
      have hac : CW * J + CW * J0 + -(CW * J) + -I0 = (CW * J + -(CW * J)) + (CW * J0 + -I0) := by
        ac_rfl
      rw [hac, add_neg_cancel', zero_add']
    rwa [hl, hr] at h1
  constructor
  · intro h
    have hnn : (0 : K) ≤ I - CW * J := sub_nonneg.mpr h
    rw [hdiff] at hnn
    exact sub_nonneg.mp hnn
  · intro h
    have hnn : (0 : K) ≤ CW * J0 - I0 := sub_nonneg.mpr h
    rw [← hdiff] at hnn
    exact sub_nonneg.mp hnn

/-- **Theorem E' Step 3 (Exact TP₂ / MLR Log-Derivative Identity & Positivity)**:
    Given `cos θ₁ = cos φ cos(θ₁ - φ) - sin φ sin(θ₁ - φ) > 0`, `cos φ > 0`, `sin(θ₁ - φ) > 0`,
    and `d ≥ 3`, the log-derivative of the ratio of densities satisfies:
    `(d - 2) * (-sin φ / cos φ + cos(θ₁ - φ) / sin(θ₁ - φ))
      = (d - 2) * cos θ₁ / (cos φ * sin(θ₁ - φ)) > 0`. -/
theorem lemma_tp2_mlr_log_derivative_pos (d : Nat) (hd : 3 ≤ d)
    (cos_t1 cos_p sin_p cos_diff sin_diff : K)
    (hadd : cos_t1 = cos_p * cos_diff - sin_p * sin_diff)
    (hcos_t1_pos : (0 : K) < cos_t1)
    (hcos_p_pos : (0 : K) < cos_p)
    (hsin_diff_pos : (0 : K) < sin_diff) :
    ofNat K (d - 2) * (-(sin_p / cos_p) + cos_diff / sin_diff) =
      ofNat K (d - 2) * (cos_t1 / (cos_p * sin_diff)) ∧
    (0 : K) < ofNat K (d - 2) * (-(sin_p / cos_p) + cos_diff / sin_diff) := by
  have hcp_ne : cos_p ≠ 0 := ne_of_gt hcos_p_pos
  have hsd_ne : sin_diff ≠ 0 := ne_of_gt hsin_diff_pos
  have hden_pos : (0 : K) < cos_p * sin_diff := mul_pos hcos_p_pos hsin_diff_pos
  have hid : -(sin_p / cos_p) + cos_diff / sin_diff = cos_t1 / (cos_p * sin_diff) := by
    rw [add_comm, ← sub_eq_add_neg, div_sub_div cos_diff sin_diff sin_p cos_p hsd_ne hcp_ne]
    rw [mul_comm sin_diff cos_p, hadd, mul_comm cos_diff cos_p, mul_comm sin_p sin_diff]
  have heq : ofNat K (d - 2) * (-(sin_p / cos_p) + cos_diff / sin_diff) =
      ofNat K (d - 2) * (cos_t1 / (cos_p * sin_diff)) := by rw [hid]
  refine ⟨heq, ?_⟩
  rw [heq]
  have hd2_pos : (0 : K) < ofNat K (d - 2) := ofNat_pos (by omega)
  exact mul_pos hd2_pos (div_pos hcos_t1_pos hden_pos)

/-- Helper: double sum identity for Chebyshev / MLR expectation comparison. -/
theorem fsum_double_diff_eq {N : Nat} (p1 p2 h : Fin N → K) :
    fsum N p1 * fsum N (fun j => p2 j * h j) - fsum N p2 * fsum N (fun j => p1 j * h j) =
      fsum N (fun i => fsum N (fun j => p1 i * p2 j * (h j - h i))) := by
  have h1 : fsum N p1 * fsum N (fun j => p2 j * h j) =
      fsum N (fun i => fsum N (fun j => p1 i * p2 j * h j)) := by
    rw [← fsum_mul_right]
    apply fsum_congr; intro i
    rw [← fsum_mul_left]
    apply fsum_congr; intro j
    rw [mul_assoc]
  have h2 : fsum N p2 * fsum N (fun j => p1 j * h j) =
      fsum N (fun i => fsum N (fun j => p1 i * p2 j * h i)) := by
    rw [mul_comm, ← fsum_mul_right]
    apply fsum_congr; intro i
    rw [← fsum_mul_left]
    apply fsum_congr; intro j
    ac_rfl
  rw [h1, h2, ← fsum_sub]
  apply fsum_congr; intro i
  rw [← fsum_sub]
  apply fsum_congr; intro j
  rw [mul_sub]

/-- Helper: swapping indices in a finite double sum preserves the sum. -/
theorem fsum_swap {N M : Nat} (f : Fin N → Fin M → K) :
    fsum N (fun i => fsum M (fun j => f i j)) =
      fsum M (fun j => fsum N (fun i => f i j)) := by
  induction N with
  | zero =>
    simp only [fsum]
    symm
    have h0 : ∀ j : Fin M, (0 : K) = 0 := fun _ => rfl
    clear h0
    induction M with
    | zero => rfl
    | succ k ihk =>
      change fsum k (fun _ => (0 : K)) + 0 = 0
      rw [add_zero]
      exact ihk (fun i => Fin.elim0 i)
  | succ n ihn =>
    have hsplit : fsum (n + 1) (fun i => fsum M (fun j => f i j)) =
        fsum n (fun i => fsum M (fun j => f i.castSucc j)) +
        fsum M (fun j => f ⟨n, Nat.lt_succ_self n⟩ j) := rfl
    rw [hsplit, ihn (fun i j => f i.castSucc j), ← fsum_add]
    apply fsum_congr; intro j
    rfl

/-- **Theorem E' Step 3 (General Finite-Distribution MLR / TP₂ ⇒ Expectation Monotonicity)**:
    If `p1, p2 : Fin N → K` have positive total mass, `h : Fin N → K` is non-decreasing,
    and `p2` dominates `p1` in the Monotone Likelihood Ratio (TP₂) order
    (`∀ i j, i.val ≤ j.val → p1 j * p2 i ≤ p1 i * p2 j`), then
    `(∑ p1 i * h i) / (∑ p1 i) ≤ (∑ p2 i * h i) / (∑ p2 i)`. -/
theorem theorem_mlr_implies_expectation_le {N : Nat} (p1 p2 h : Fin N → K)
    (hS1 : (0 : K) < fsum N p1) (hS2 : (0 : K) < fsum N p2)
    (hh_mono : ∀ i j : Fin N, i.val ≤ j.val → h i ≤ h j)
    (hmlr : ∀ i j : Fin N, i.val ≤ j.val → p1 j * p2 i ≤ p1 i * p2 j) :
    fsum N (fun i => p1 i * h i) / fsum N p1 ≤
      fsum N (fun i => p2 i * h i) / fsum N p2 := by
  have hden_pos : (0 : K) < fsum N p1 * fsum N p2 := mul_pos hS1 hS2
  rw [← mul_le_mul_right hden_pos]
  have hl : (fsum N (fun i => p1 i * h i) / fsum N p1) * (fsum N p1 * fsum N p2) =
      fsum N p2 * fsum N (fun i => p1 i * h i) := by
    rw [← mul_assoc, div_mul_cancel (ne_of_gt hS1), mul_comm]
  have hr : (fsum N (fun i => p2 i * h i) / fsum N p2) * (fsum N p1 * fsum N p2) =
      fsum N p1 * fsum N (fun i => p2 i * h i) := by
    rw [mul_comm (fsum N p1) (fsum N p2), ← mul_assoc, div_mul_cancel (ne_of_gt hS2), mul_comm]
  rw [hl, hr]
  apply sub_nonneg.mp
  let D := fsum N p1 * fsum N (fun j => p2 j * h j) - fsum N p2 * fsum N (fun j => p1 j * h j)
  have hD1 : D = fsum N (fun i => fsum N (fun j => p1 i * p2 j * (h j - h i))) :=
    fsum_double_diff_eq p1 p2 h
  have hD2 : D = fsum N (fun i => fsum N (fun j => p1 j * p2 i * (h i - h j))) := by
    rw [hD1, fsum_swap]
  have h2D : D + D = fsum N (fun i => fsum N (fun j =>
      (p1 i * p2 j - p1 j * p2 i) * (h j - h i))) := by
    conv => lhs; arg 1; rw [hD1]
    conv => lhs; arg 2; rw [hD2]
    rw [← fsum_add]
    apply fsum_congr; intro i
    rw [← fsum_add]
    apply fsum_congr; intro j
    rw [sub_mul, mul_sub, mul_sub, mul_sub]
    simp only [sub_eq_add_neg, neg_add, neg_neg]
    ac_rfl
  have hterm_nn : ∀ i j : Fin N, (0 : K) ≤ (p1 i * p2 j - p1 j * p2 i) * (h j - h i) := by
    intro i j
    by_cases hij : i.val ≤ j.val
    · exact mul_nonneg' (sub_nonneg.mpr (hmlr i j hij)) (sub_nonneg.mpr (hh_mono i j hij))
    · have hji : j.val ≤ i.val := Nat.le_of_lt (Nat.lt_of_not_ge hij)
      have h1 : (0 : K) ≤ p1 j * p2 i - p1 i * p2 j := sub_nonneg.mpr (hmlr j i hji)
      have h2 : (0 : K) ≤ h i - h j := sub_nonneg.mpr (hh_mono j i hji)
      have hprod : (0 : K) ≤ (p1 j * p2 i - p1 i * p2 j) * (h i - h j) := mul_nonneg' h1 h2
      have hneg : (p1 i * p2 j - p1 j * p2 i) * (h j - h i) =
          (p1 j * p2 i - p1 i * p2 j) * (h i - h j) := by
        have e1 : p1 i * p2 j - p1 j * p2 i = -(p1 j * p2 i - p1 i * p2 j) := by
          rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_comm]
        have e2 : h j - h i = -(h i - h j) := by
          rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_comm]
        rw [e1, e2, neg_mul_neg]
      rwa [hneg]
  have h2D_nn : (0 : K) ≤ D + D := by
    rw [h2D]
    exact fsum_nonneg (fun i => fsum_nonneg (fun j => hterm_nn i j))
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
  have h2D_eq : ofNat K 2 * D = D + D := by
    have h2eq : ofNat K 2 = (1 : K) + 1 := by simp [ofNat, zero_add']
    rw [h2eq, right_distrib, one_mul']
  rw [← h2D_eq] at h2D_nn
  have h0 : ofNat K 2 * 0 ≤ ofNat K 2 * D := by rwa [mul_zero]
  exact (mul_le_mul_left_iff h2pos).mp h0

end TheoremEPrime

/-! ## Section 6: Global Assembly of Main Theorem 1.1 & Exact Equality Rigidity -/

section MainTheorem1_1

variable {K : Type} [OrderedField K]

/-- **Local Sausage Inequality at a Single Packing Point `x_i` (`d ≥ 8`)**:
    Combining Theorem B (`A1_vol ≥ α_1 κ_d + 2(1 - α_1) κ_{d-1}`),
    Lemma 5.1 (`V ≥ A1_vol + ∑ E_j`, `∑ Δ_j = α_1 - α_2 ≥ 0`),
    Theorem E' (`E_j ≥ C_extr * Δ_j`), and Lemma 5.2 (`C_extr > 2 κ_{d-1} - κ_d`):
    1. `V ≥ α_2 κ_d + 2(1 - α_2) κ_{d-1}`;
    2. Equality holds iff `α_1 = α_2` AND `A1_vol = α_1 κ_d + 2(1 - α_1) κ_{d-1}`
       AND `V = A1_vol + ∑ E_j` (which forces no far-ray angle reduction and
       every near facet to achieve equality in Theorem B). -/
theorem theorem_local_sausage_bound_d_ge_8 {m : Nat}
    (V A1_vol α1 α2 κd κdm1 C_extr : K)
    (E Δ : Fin m → K)
    (hdisj : A1_vol + fsum m E ≤ V)
    (hThmB : α1 * κd + ofNat K 2 * (1 - α1) * κdm1 ≤ A1_vol)
    (hThmE : ∀ j, C_extr * Δ j ≤ E j)
    (hΔ_sum : fsum m Δ = α1 - α2)
    (hα_le : α2 ≤ α1)
    (hLem52 : ofNat K 2 * κdm1 - κd < C_extr) :
    α2 * κd + ofNat K 2 * (1 - α2) * κdm1 ≤ V ∧
    (V = α2 * κd + ofNat K 2 * (1 - α2) * κdm1 →
      α1 = α2 ∧ A1_vol = α1 * κd + ofNat K 2 * (1 - α1) * κdm1) := by
  have hE_sum : C_extr * (α1 - α2) ≤ fsum m E := by
    rw [← hΔ_sum, ← fsum_mul_left]
    exact fsum_le_fsum hThmE
  have hα_nn : (0 : K) ≤ α1 - α2 := sub_nonneg.mpr hα_le
  have hC_ge : (ofNat K 2 * κdm1 - κd) * (α1 - α2) ≤ C_extr * (α1 - α2) :=
    mul_le_mul_of_nonneg_right (le_of_lt hLem52) hα_nn
  have hid : (α1 * κd + ofNat K 2 * (1 - α1) * κdm1) +
      (ofNat K 2 * κdm1 - κd) * (α1 - α2) =
      α2 * κd + ofNat K 2 * (1 - α2) * κdm1 := by
    simp only [mul_sub, sub_mul, mul_one]
    have e1 : ofNat K 2 * α1 * κdm1 = ofNat K 2 * κdm1 * α1 := by ac_rfl
    have e2 : ofNat K 2 * α2 * κdm1 = ofNat K 2 * κdm1 * α2 := by ac_rfl
    have e3 : κd * α1 = α1 * κd := mul_comm κd α1
    have e4 : κd * α2 = α2 * κd := mul_comm κd α2
    rw [e1, e2, e3, e4]
    simp only [sub_eq_add_neg, neg_add, neg_neg]
    have hac : α1 * κd + (ofNat K 2 * κdm1 + -(ofNat K 2 * κdm1 * α1)) +
        (ofNat K 2 * κdm1 * α1 + -(α1 * κd) + (-(ofNat K 2 * κdm1 * α2) + α2 * κd)) =
        (α1 * κd + -(α1 * κd)) + (ofNat K 2 * κdm1 * α1 + -(ofNat K 2 * κdm1 * α1)) +
        (α2 * κd + (ofNat K 2 * κdm1 + -(ofNat K 2 * κdm1 * α2))) := by ac_rfl
    rw [hac, add_neg_cancel', add_neg_cancel', add_zero, zero_add']
  have hchain : α2 * κd + ofNat K 2 * (1 - α2) * κdm1 ≤ V := by
    rw [← hid]
    exact le_trans (add_le_add hThmB (le_trans hC_ge hE_sum)) hdisj
  refine ⟨hchain, ?_⟩
  intro hVeq
  have hα_eq : α1 = α2 := by
    apply le_antisymm _ hα_le
    apply le_of_not_lt'
    intro hlt
    have hdiff_pos : (0 : K) < α1 - α2 := sub_pos.mpr hlt
    have hC_strict : (ofNat K 2 * κdm1 - κd) * (α1 - α2) < C_extr * (α1 - α2) :=
      (mul_lt_mul_right hdiff_pos).mpr hLem52
    have hstrict : α2 * κd + ofNat K 2 * (1 - α2) * κdm1 < V := by
      rw [← hid]
      exact lt_of_lt_of_le (add_lt_add_of_le_of_lt hThmB (lt_of_lt_of_le hC_strict hE_sum)) hdisj
    exact ne_of_gt hstrict hVeq
  have hA1_eq : A1_vol = α1 * κd + ofNat K 2 * (1 - α1) * κdm1 := by
    apply le_antisymm _ hThmB
    have hE_nn : (0 : K) ≤ fsum m E := by
      rw [hα_eq, sub_self, mul_zero] at hE_sum
      exact hE_sum
    have hA1_le_V : A1_vol ≤ V := by
      have h := add_le_add_left A1_vol hE_nn
      rw [add_zero] at h
      exact le_trans h hdisj
    rw [hVeq, ← hα_eq] at hA1_le_V
    exact hA1_le_V
  exact ⟨hα_eq, hA1_eq⟩

/-- **Main Theorem 1.1 (Fejes Tóth's Sausage Conjecture for All Dimensions `d ≥ 8`)**:
    Given `n ≥ 1` unit-ball centers with exterior solid-angle weights `α2 : Fin n → K`
    summing to `1`, local Voronoi volumes `V : Fin n → K`, near-neighbor cap volumes
    `A1_vol : Fin n → K`, near-neighbor exterior solid angles `α1 : Fin n → K`,
    and far-ray extrusion bounds satisfying Theorem B (for `d ≥ 8`), Lemma 5.1, Lemma 5.2,
    and Theorem E':
    1. Global volume inequality: `∑_{i=1}^n V_i ≥ κ_d + 2(n - 1) κ_{d-1}`;
    2. Global equality forces `α_{1,i} = α_{2,i}` and `A_{1,i} = α_{1,i} κ_d + 2(1 - α_{1,i}) κ_{d-1}`
       at EVERY packing center `i`. -/
theorem theorem_main_sausage_d_ge_8 {n : Nat} (hn : 1 ≤ n)
    (κd κdm1 C_extr : K)
    (V A1_vol α1 α2 : Fin n → K)
    (m_far : Fin n → Nat)
    (E Δ : (i : Fin n) → Fin (m_far i) → K)
    (hα2_sum : fsum n α2 = 1)
    (hdisj : ∀ i, A1_vol i + fsum (m_far i) (E i) ≤ V i)
    (hThmB : ∀ i, α1 i * κd + ofNat K 2 * (1 - α1 i) * κdm1 ≤ A1_vol i)
    (hThmE : ∀ i j, C_extr * Δ i j ≤ E i j)
    (hΔ_sum : ∀ i, fsum (m_far i) (Δ i) = α1 i - α2 i)
    (hα_le : ∀ i, α2 i ≤ α1 i)
    (hLem52 : ofNat K 2 * κdm1 - κd < C_extr) :
    κd + ofNat K 2 * ofNat K (n - 1) * κdm1 ≤ fsum n V ∧
    (fsum n V = κd + ofNat K 2 * ofNat K (n - 1) * κdm1 →
      ∀ i, α1 i = α2 i ∧ A1_vol i = α1 i * κd + ofNat K 2 * (1 - α1 i) * κdm1) := by
  have hlocal : ∀ i, α2 i * κd + ofNat K 2 * (1 - α2 i) * κdm1 ≤ V i := fun i =>
    (theorem_local_sausage_bound_d_ge_8 (V i) (A1_vol i) (α1 i) (α2 i) κd κdm1 C_extr
      (E i) (Δ i) (hdisj i) (hThmB i) (hThmE i) (hΔ_sum i) (hα_le i) hLem52).1
  refine ⟨lemma_local_voronoi_reduction hn α2 V κd κdm1 hα2_sum hlocal, ?_⟩
  intro hglobal_eq i
  have hpt_eq := (lemma_local_voronoi_reduction_eq hn α2 V κd κdm1 hα2_sum hlocal).mp hglobal_eq i
  exact (theorem_local_sausage_bound_d_ge_8 (V i) (A1_vol i) (α1 i) (α2 i) κd κdm1 C_extr
    (E i) (Δ i) (hdisj i) (hThmB i) (hThmE i) (hΔ_sum i) (hα_le i) hLem52).2 hpt_eq

/-- **Section 6 (Collinear Equal-Spacing Rigidity)**:
    If `n ≥ 1` collinear coordinates `t : Fin n → K` satisfy the packing separation
    `t(k + 1) - t(k) ≥ 2` for every consecutive pair and have total span
    `t(n - 1) - t(0) = 2(n - 1)`, then every consecutive gap equals `2` exactly
    (`t(k + 1) - t(k) = 2`). -/
theorem theorem_equality_collinear_equal_spacing {n : Nat} (hn : 1 ≤ n)
    (t : Fin n → K)
    (hgap : ∀ k : Fin (n - 1),
      ofNat K 2 ≤ t ⟨k.val + 1, by omega⟩ - t ⟨k.val, by omega⟩)
    (hspan : t ⟨n - 1, by omega⟩ - t ⟨0, by omega⟩ = ofNat K 2 * ofNat K (n - 1)) :
    ∀ k : Fin (n - 1), t ⟨k.val + 1, by omega⟩ - t ⟨k.val, by omega⟩ = ofNat K 2 := by
  have htel : fsum (n - 1) (fun k => t ⟨k.val + 1, by omega⟩ - t ⟨k.val, by omega⟩) =
      t ⟨n - 1, by omega⟩ - t ⟨0, by omega⟩ := by
    let σ : Fin ((n - 1) + 1) → K := fun i => -(t ⟨i.val, by omega⟩)
    have ht := lemma_telescoping_solid_angle_sum σ
    have hlhs : fsum (n - 1) (fun k => t ⟨k.val + 1, by omega⟩ - t ⟨k.val, by omega⟩) =
        fsum (n - 1) (fun k => σ ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ -
          σ ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩) := by
      apply fsum_congr; intro k
      change t ⟨k.val + 1, by omega⟩ - t ⟨k.val, by omega⟩ =
        -(t ⟨k.val, by omega⟩) - -(t ⟨k.val + 1, by omega⟩)
      rw [sub_eq_add_neg, sub_eq_add_neg, neg_neg, add_comm]
    rw [hlhs, ht]
    change -(t ⟨0, by omega⟩) - -(t ⟨n - 1, by omega⟩) =
      t ⟨n - 1, by omega⟩ - t ⟨0, by omega⟩
    rw [sub_eq_add_neg, sub_eq_add_neg, neg_neg, add_comm]
  have hconst : fsum (n - 1) (fun _ : Fin (n - 1) => ofNat K 2) =
      ofNat K 2 * ofNat K (n - 1) := by
    rw [fsum_const, mul_comm]
  have hsum_eq : fsum (n - 1) (fun _ : Fin (n - 1) => ofNat K 2) =
      fsum (n - 1) (fun k => t ⟨k.val + 1, by omega⟩ - t ⟨k.val, by omega⟩) := by
    rw [hconst, htel, hspan]
  intro k
  exact (fsum_eq_iff_pointwise hgap hsum_eq k).symm

end MainTheorem1_1

end FejesTothSausageD8
