import FejesTothSausageD8.RatBasic

/-!
# Section 2 (Local Voronoi Reduction & Near-Neighbor Gabriel Property)
# and Section 4 (Moreau Wall-Free Exterior Lemma / Theorems C & D)

1-to-1 formalization of:
- Lemma 2.1 (`lemma_local_voronoi_reduction`, `lemma_local_voronoi_reduction_eq`)
- Lemma 2.2(a) (`lemma_near_neighbor_localization`, `theorem_voronoi_ball_eq_near`)
- Lemma 2.2(b) (`lemma_gabriel_midpoint`, `lemma_gabriel_midpoint_strict`)
- Lemma 2.2(c) (`lemma_circumradius_lower_bound`, `lemma_angle_cos_sq_upper_bound`)
- Theorem 4.1 / Theorem CD (`theorem_CD_wall_free_exterior`)

All proofs hold over any `OrderedField K` and any finite dimension `d : Nat`,
with zero Mathlib and standard Lean 4 axioms only.
-/

namespace FejesTothSausageD8
open OrderedField

section SmallFieldHelpers

variable {K : Type} [OrderedField K]

theorem add_lt_add_of_lt_of_le {a b c d : K} (h1 : a < b) (h2 : c ≤ d) : a + c < b + d :=
  lt_of_lt_of_le (add_lt_add_right c h1) (add_le_add_left b h2)

theorem add_lt_add_of_le_of_lt {a b c d : K} (h1 : a ≤ b) (h2 : c < d) : a + c < b + d :=
  lt_of_le_of_lt (add_le_add_right c h1) (add_lt_add_left b h2)

theorem eq_of_sub_eq_zero {a b : K} (h : a - b = 0) : a = b := by
  have h1 : (a - b) + b = 0 + b := congrArg (· + b) h
  rw [sub_add_cancel, zero_add'] at h1
  exact h1

theorem sub_le_sub_left {a b : K} (h : a ≤ b) (c : K) : c - b ≤ c - a := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact add_le_add_left c (neg_le_neg h)

theorem le_sub_iff_add_le {a b c : K} : a ≤ b - c ↔ a + c ≤ b := by
  constructor
  · intro h
    have h1 := add_le_add_right c h
    rw [sub_add_cancel] at h1
    exact h1
  · intro h
    have h1 := sub_le_sub_right h c
    rw [add_sub_cancel] at h1
    exact h1

theorem lt_sub_iff_add_lt {a b c : K} : a < b - c ↔ a + c < b := by
  constructor
  · intro h
    have h1 := add_lt_add_right c h
    rw [sub_add_cancel] at h1
    exact h1
  · intro h
    have h1 := add_lt_add_right (-c) h
    rw [← sub_eq_add_neg, add_sub_cancel, ← sub_eq_add_neg] at h1
    exact h1

theorem eq_sub_iff_add_eq {a b c : K} : a = b - c ↔ a + c = b := by
  constructor
  · intro h; rw [h, sub_add_cancel]
  · intro h; rw [← h, add_sub_cancel]

theorem mul_nonneg' {a b : K} (ha : (0 : K) ≤ a) (hb : (0 : K) ≤ b) : (0 : K) ≤ a * b := by
  have h := mul_le_mul_of_nonneg_left hb ha
  rw [mul_zero] at h
  exact h

theorem mul_le_mul_left_iff {a b c : K} (hc : (0 : K) < c) : c * a ≤ c * b ↔ a ≤ b := by
  rw [mul_comm c a, mul_comm c b]
  exact mul_le_mul_right hc

theorem le_of_not_lt' {a b : K} (h : ¬ b < a) : a ≤ b := by
  cases le_total a b with
  | inl hab => exact hab
  | inr hba =>
    by_cases heq : a ≤ b
    · exact heq
    · exfalso; exact h ((lt_iff_le_not_le b a).mpr ⟨hba, heq⟩)

theorem diff_sq_eq (A B : K) : A * A - B * B = (A - B) * (A + B) := by
  rw [sub_mul, left_distrib, left_distrib, mul_comm B A]
  simp only [sub_eq_add_neg, neg_add]
  have h : A * A + A * B + (-(A * B) + -(B * B)) = (A * B + -(A * B)) + (A * A + -(B * B)) := by ac_rfl
  rw [h, add_neg_cancel', zero_add']

end SmallFieldHelpers

section EuclideanHelpers

variable {K : Type} [OrderedField K]

/-- Euclidean inner product on `K^d`. -/
def dot {d : Nat} (x y : Fin d → K) : K :=
  fsum d (fun i => x i * y i)

/-- Squared Euclidean norm on `K^d`. -/
def normSq {d : Nat} (x : Fin d → K) : K :=
  dot x x

/-- Vector addition on `K^d`. -/
def vadd {d : Nat} (x y : Fin d → K) : Fin d → K :=
  fun i => x i + y i

/-- Vector subtraction on `K^d`. -/
def vsub {d : Nat} (x y : Fin d → K) : Fin d → K :=
  fun i => x i - y i

/-- Scalar multiplication on `K^d`. -/
def smul {d : Nat} (c : K) (x : Fin d → K) : Fin d → K :=
  fun i => c * x i

theorem dot_comm {d : Nat} (x y : Fin d → K) : dot x y = dot y x := by
  unfold dot
  exact fsum_congr (fun i => mul_comm (x i) (y i))

theorem dot_vadd_left {d : Nat} (x y z : Fin d → K) :
    dot (vadd x y) z = dot x z + dot y z := by
  unfold dot vadd
  rw [← fsum_add]
  exact fsum_congr (fun i => right_distrib (x i) (y i) (z i))

theorem dot_vadd_right {d : Nat} (x y z : Fin d → K) :
    dot x (vadd y z) = dot x y + dot x z := by
  rw [dot_comm, dot_vadd_left, dot_comm y x, dot_comm z x]

theorem dot_vsub_left {d : Nat} (x y z : Fin d → K) :
    dot (vsub x y) z = dot x z - dot y z := by
  unfold dot vsub
  rw [← fsum_sub]
  exact fsum_congr (fun i => sub_mul (x i) (y i) (z i))

theorem dot_vsub_right {d : Nat} (x y z : Fin d → K) :
    dot x (vsub y z) = dot x y - dot x z := by
  rw [dot_comm, dot_vsub_left, dot_comm y x, dot_comm z x]

theorem dot_smul_left {d : Nat} (c : K) (x y : Fin d → K) :
    dot (smul c x) y = c * dot x y := by
  unfold dot smul
  rw [← fsum_mul_left]
  exact fsum_congr (fun i => mul_assoc c (x i) (y i))

theorem dot_smul_right {d : Nat} (c : K) (x y : Fin d → K) :
    dot x (smul c y) = c * dot x y := by
  rw [dot_comm, dot_smul_left, dot_comm y x]

theorem normSq_nonneg {d : Nat} (x : Fin d → K) : (0 : K) ≤ normSq x := by
  unfold normSq dot
  exact fsum_nonneg (fun i => sq_nonneg (x i))

theorem normSq_vadd {d : Nat} (x y : Fin d → K) :
    normSq (vadd x y) = normSq x + ofNat K 2 * dot x y + normSq y := by
  unfold normSq
  rw [dot_vadd_left, dot_vadd_right, dot_vadd_right, dot_comm y x]
  have h2 : ofNat K 2 = (1 : K) + 1 := by simp [ofNat, zero_add']
  rw [h2, right_distrib, one_mul']
  ac_rfl

theorem normSq_vsub {d : Nat} (x y : Fin d → K) :
    normSq (vsub x y) = normSq x - ofNat K 2 * dot x y + normSq y := by
  unfold normSq
  rw [dot_vsub_left, dot_vsub_right, dot_vsub_right, dot_comm y x]
  have h2 : ofNat K 2 = (1 : K) + 1 := by simp [ofNat, zero_add']
  rw [h2, right_distrib, one_mul']
  simp only [sub_eq_add_neg, neg_add, neg_neg]
  ac_rfl

theorem normSq_smul {d : Nat} (c : K) (x : Fin d → K) :
    normSq (smul c x) = c * c * normSq x := by
  unfold normSq
  rw [dot_smul_left, dot_smul_right, ← mul_assoc]

theorem dot_sq_le_normSq_mul {d : Nat} (x y : Fin d → K) :
    dot x y * dot x y ≤ normSq x * normSq y :=
  fsum_cauchy_schwarz x y

/-- Exact Euclidean parallelogram law in `K^d` for midpoint `p_j = (1/2) x_j`:
    `‖p_j - x_k‖² = (1/2)‖x_k‖² + (1/2)‖x_j - x_k‖² - (1/4)‖x_j‖²`. -/
theorem parallelogram_midpoint_identity {d : Nat} (xj xk : Fin d → K) :
    let half : K := (1 : K) / ofNat K 2
    let pj : Fin d → K := smul half xj
    normSq (vsub pj xk) =
      half * normSq xk + half * normSq (vsub xj xk) - (1 / ofNat K 4) * normSq xj := by
  intro half pj
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
  have h2ne : ofNat K 2 ≠ 0 := ne_of_gt h2pos
  have h4pos : (0 : K) < ofNat K 4 := ofNat_pos (by omega)
  have h4ne : ofNat K 4 ≠ 0 := ne_of_gt h4pos
  have h4eq : ofNat K 4 = ofNat K 2 * ofNat K 2 := ofNat_mul 2 2
  have hhalf_mul2 : half * ofNat K 2 = 1 := div_mul_cancel h2ne
  have h2_mul_half : ofNat K 2 * half = 1 := by rw [mul_comm, hhalf_mul2]
  have hhalf_sq : half * half = 1 / ofNat K 4 := by
    rw [eq_div_iff h4ne, h4eq]
    have hac : half * half * (ofNat K 2 * ofNat K 2) =
        (half * ofNat K 2) * (half * ofNat K 2) := by ac_rfl
    rw [hac, hhalf_mul2, one_mul']
  have h1 : normSq (vsub pj xk) =
      (1 / ofNat K 4) * normSq xj - dot xj xk + normSq xk := by
    rw [normSq_vsub, normSq_smul, dot_smul_left, hhalf_sq, ← mul_assoc, h2_mul_half, one_mul']
  have h2 : normSq (vsub xj xk) = normSq xj - ofNat K 2 * dot xj xk + normSq xk :=
    normSq_vsub xj xk
  rw [h1, h2]
  have hhalf_add : half + half = 1 := by
    have ht : ofNat K 2 = (1 : K) + 1 := by simp [ofNat, zero_add']
    calc half + half = (1 + 1) * half := by rw [right_distrib, one_mul']
      _ = ofNat K 2 * half := by rw [← ht]
      _ = 1 := h2_mul_half
  have h4_half : half - (1 / ofNat K 4) = 1 / ofNat K 4 := by
    have hq : (1 / ofNat K 4) * ofNat K 2 = half := by
      rw [eq_div_iff h2ne, mul_assoc, ← h4eq, div_mul_cancel h4ne]
    have hsum : (1 / ofNat K 4) + (1 / ofNat K 4) = half := by
      rw [eq_div_iff h2ne, right_distrib, hq, hhalf_add]
    rw [← hsum, add_sub_cancel]
  have hmul_sub : half * (normSq xj - ofNat K 2 * dot xj xk + normSq xk) =
      half * normSq xj - dot xj xk + half * normSq xk := by
    rw [left_distrib, mul_sub, ← mul_assoc, hhalf_mul2, one_mul']
  rw [hmul_sub]
  calc (1 / ofNat K 4) * normSq xj - dot xj xk + normSq xk
      = (half - 1 / ofNat K 4) * normSq xj - dot xj xk + (half + half) * normSq xk := by
          rw [h4_half, hhalf_add, one_mul']
    _ = half * normSq xj - (1 / ofNat K 4) * normSq xj - dot xj xk +
          (half * normSq xk + half * normSq xk) := by
          rw [sub_mul, right_distrib]
    _ = half * normSq xk + (half * normSq xj - dot xj xk + half * normSq xk) -
          (1 / ofNat K 4) * normSq xj := by
          simp only [sub_eq_add_neg]; ac_rfl

end EuclideanHelpers

/-! ## Section 2: Lemma 2.1 — Local Voronoi Reduction -/

section Lemma2_1

variable {K : Type} [OrderedField K]

/-- **Lemma 2.1 (Local Voronoi Reduction, inequality)**:
    If `∑_{i=1}^n α_i = 1` and `V_i ≥ α_i κ_d + 2(1 - α_i) κ_{d-1}` for every `i`,
    then `∑_{i=1}^n V_i ≥ κ_d + 2(n - 1) κ_{d-1}`. -/
theorem lemma_local_voronoi_reduction {n : Nat} (hn : 1 ≤ n)
    (α V : Fin n → K) (κd κdm1 : K)
    (hα_sum : fsum n α = 1)
    (hlocal : ∀ i, α i * κd + ofNat K 2 * (1 - α i) * κdm1 ≤ V i) :
    κd + ofNat K 2 * ofNat K (n - 1) * κdm1 ≤ fsum n V := by
  have hsum_le : fsum n (fun i => α i * κd + ofNat K 2 * (1 - α i) * κdm1) ≤ fsum n V :=
    fsum_le_fsum hlocal
  have hsum_eq : fsum n (fun i => α i * κd + ofNat K 2 * (1 - α i) * κdm1) =
      κd + ofNat K 2 * ofNat K (n - 1) * κdm1 := by
    rw [fsum_add, fsum_mul_right, hα_sum, one_mul']
    congr 1
    rw [fsum_mul_right, fsum_mul_left, fsum_sub, fsum_const, mul_one, hα_sum]
    have hsub : ofNat K n - 1 = ofNat K (n - 1) := by
      rw [← ofNat_one, ← ofNat_sub hn]
    rw [hsub]
  rw [← hsum_eq]
  exact hsum_le

/-- Helper: if `f i ≤ g i` for all `i` and `fsum n f = fsum n g`, then `f i = g i` for all `i`. -/
theorem fsum_eq_iff_pointwise {n : Nat} {f g : Fin n → K}
    (hle : ∀ i, f i ≤ g i) (heq : fsum n f = fsum n g) :
    ∀ i, f i = g i := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ m ih =>
    have hsplit : fsum (m + 1) f = fsum m (fun i => f i.castSucc) + f ⟨m, Nat.lt_succ_self m⟩ := rfl
    have hsplit' : fsum (m + 1) g = fsum m (fun i => g i.castSucc) + g ⟨m, Nat.lt_succ_self m⟩ := rfl
    rw [hsplit, hsplit'] at heq
    have hm_le : fsum m (fun i => f i.castSucc) ≤ fsum m (fun i => g i.castSucc) :=
      fsum_le_fsum (fun i => hle i.castSucc)
    have hlast_le : f ⟨m, Nat.lt_succ_self m⟩ ≤ g ⟨m, Nat.lt_succ_self m⟩ :=
      hle ⟨m, Nat.lt_succ_self m⟩
    have hm_eq : fsum m (fun i => f i.castSucc) = fsum m (fun i => g i.castSucc) := by
      apply le_antisymm hm_le
      apply le_of_not_lt'
      intro hlt
      have htot := add_lt_add_of_lt_of_le hlt hlast_le
      exact ne_of_lt htot heq
    have hlast_eq : f ⟨m, Nat.lt_succ_self m⟩ = g ⟨m, Nat.lt_succ_self m⟩ := by
      apply le_antisymm hlast_le
      apply le_of_not_lt'
      intro hlt
      have htot := add_lt_add_of_le_of_lt hm_le hlt
      exact ne_of_lt htot heq
    have ih_res := ih (fun i => hle i.castSucc) hm_eq
    intro i
    by_cases hi : i.val < m
    · exact ih_res ⟨i.val, hi⟩
    · have hval : i = ⟨m, Nat.lt_succ_self m⟩ :=
        Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp i.isLt) (Nat.not_lt.mp hi))
      rw [hval]
      exact hlast_eq

/-- **Lemma 2.1 (Local Voronoi Reduction, exact equality characterization)**:
    Equality holds in the global bound iff equality holds at every point `i`. -/
theorem lemma_local_voronoi_reduction_eq {n : Nat} (hn : 1 ≤ n)
    (α V : Fin n → K) (κd κdm1 : K)
    (hα_sum : fsum n α = 1)
    (hlocal : ∀ i, α i * κd + ofNat K 2 * (1 - α i) * κdm1 ≤ V i) :
    fsum n V = κd + ofNat K 2 * ofNat K (n - 1) * κdm1 ↔
      ∀ i, V i = α i * κd + ofNat K 2 * (1 - α i) * κdm1 := by
  have hsum_eq : fsum n (fun i => α i * κd + ofNat K 2 * (1 - α i) * κdm1) =
      κd + ofNat K 2 * ofNat K (n - 1) * κdm1 := by
    rw [fsum_add, fsum_mul_right, hα_sum, one_mul']
    congr 1
    rw [fsum_mul_right, fsum_mul_left, fsum_sub, fsum_const, mul_one, hα_sum]
    have hsub : ofNat K n - 1 = ofNat K (n - 1) := by
      rw [← ofNat_one, ← ofNat_sub hn]
    rw [hsub]
  constructor
  · intro heq i
    exact (fsum_eq_iff_pointwise hlocal (hsum_eq.trans heq.symm) i).symm
  · intro hpt
    rw [← hsum_eq]
    exact fsum_congr hpt

end Lemma2_1

/-! ## Section 2: Lemma 2.2 — Near-Neighbor Localization and Gabriel Property -/

section Lemma2_2

variable {K : Type} [OrderedField K]

/-- **Lemma 2.2(a) (Near-Neighbor Localization)**:
    If `‖y‖² ≤ 2` and `‖x_k‖² > 8` (`x_k ∈ C_far`), then `2 ⟨y, x_k⟩ < ‖x_k‖²`.
    Hence far-neighbor bisector constraints are automatically strict on `B^d(0, √2)`. -/
theorem lemma_near_neighbor_localization {d : Nat} (y xk : Fin d → K)
    (hy : normSq y ≤ ofNat K 2) (hfar : ofNat K 8 < normSq xk) :
    ofNat K 2 * dot y xk < normSq xk := by
  have hxk_pos : (0 : K) < normSq xk :=
    lt_trans (ofNat_pos (by omega : 0 < 8)) hfar
  have hcs : dot y xk * dot y xk ≤ normSq y * normSq xk := dot_sq_le_normSq_mul y xk
  have hsq : (ofNat K 2 * dot y xk) * (ofNat K 2 * dot y xk) < normSq xk * normSq xk := by
    have h4eq : ofNat K 2 * ofNat K 2 = ofNat K 4 := (ofNat_mul 2 2).symm
    have h8eq : ofNat K 4 * ofNat K 2 = ofNat K 8 := (ofNat_mul 4 2).symm
    have h1 : (ofNat K 2 * dot y xk) * (ofNat K 2 * dot y xk) =
        ofNat K 4 * (dot y xk * dot y xk) := by
      rw [← h4eq]; ac_rfl
    rw [h1]
    have h4pos : (0 : K) < ofNat K 4 := ofNat_pos (by omega)
    have h2 : ofNat K 4 * (dot y xk * dot y xk) ≤ ofNat K 4 * (normSq y * normSq xk) :=
      mul_le_mul_of_nonneg_left hcs (le_of_lt h4pos)
    have h3 : ofNat K 4 * (normSq y * normSq xk) ≤ ofNat K 8 * normSq xk := by
      rw [← h8eq, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_right hxk_pos).mpr hy) (le_of_lt h4pos)
    have h4 : ofNat K 8 * normSq xk < normSq xk * normSq xk :=
      (mul_lt_mul_right hxk_pos).mpr hfar
    exact lt_of_le_of_lt (le_trans h2 h3) h4
  apply lt_of_not_ge
  intro hge
  have hge_sq : normSq xk * normSq xk ≤ (ofNat K 2 * dot y xk) * (ofNat K 2 * dot y xk) :=
    mul_le_mul hge hge (le_of_lt hxk_pos) (le_trans (le_of_lt hxk_pos) hge)
  exact not_le_of_gt hsq hge_sq

/-- Corollary of Lemma 2.2(a): `D_0 ∩ B^d(0, √2) = D_0^{near} ∩ B^d(0, √2)`. -/
theorem theorem_voronoi_ball_eq_near {d m : Nat} (C : Fin m → Fin d → K)
    (y : Fin d → K) (hy : normSq y ≤ ofNat K 2) :
    (∀ k : Fin m, ofNat K 2 * dot y (C k) ≤ normSq (C k)) ↔
      (∀ k : Fin m, normSq (C k) ≤ ofNat K 8 → ofNat K 2 * dot y (C k) ≤ normSq (C k)) := by
  constructor
  · intro hall k _; exact hall k
  · intro hnear k
    by_cases h : normSq (C k) ≤ ofNat K 8
    · exact hnear k h
    · exact le_of_lt (lemma_near_neighbor_localization y (C k) hy (lt_of_not_ge h))

/-- **Lemma 2.2(b) (Gabriel Midpoint Containment)**:
    For `‖x_k‖² ≥ 4`, `‖x_j - x_k‖² ≥ 4`, and `‖x_j‖² = 4 d_j² ≤ 8`, the midpoint
    `p_j = (1/2) x_j` satisfies `‖p_j - x_k‖² ≥ 4 - d_j² ≥ 2 ≥ d_j² = ‖p_j‖²`. -/
theorem lemma_gabriel_midpoint {d : Nat} (xj xk : Fin d → K) (djSq : K)
    (hxj : normSq xj = ofNat K 4 * djSq)
    (hdj : djSq ≤ ofNat K 2)
    (hxk : ofNat K 4 ≤ normSq xk)
    (hsep : ofNat K 4 ≤ normSq (vsub xj xk)) :
    let pj : Fin d → K := smul ((1 : K) / ofNat K 2) xj
    normSq pj = djSq ∧
      ofNat K 4 - djSq ≤ normSq (vsub pj xk) ∧
      normSq pj ≤ normSq (vsub pj xk) := by
  intro pj
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
  have h2ne : ofNat K 2 ≠ 0 := ne_of_gt h2pos
  have h4pos : (0 : K) < ofNat K 4 := ofNat_pos (by omega)
  have h4ne : ofNat K 4 ≠ 0 := ne_of_gt h4pos
  have h4eq : ofNat K 4 = ofNat K 2 * ofNat K 2 := ofNat_mul 2 2
  have hhalf_sq : ((1 : K) / ofNat K 2) * ((1 : K) / ofNat K 2) = 1 / ofNat K 4 := by
    rw [eq_div_iff h4ne, h4eq]
    have hmul : ((1 : K) / ofNat K 2) * ofNat K 2 = 1 := div_mul_cancel h2ne
    have hac : ((1 : K) / ofNat K 2) * ((1 : K) / ofNat K 2) * (ofNat K 2 * ofNat K 2) =
        (((1 : K) / ofNat K 2) * ofNat K 2) * (((1 : K) / ofNat K 2) * ofNat K 2) := by ac_rfl
    rw [hac, hmul, one_mul']
  have hpj_norm : normSq pj = djSq := by
    change normSq (smul ((1 : K) / ofNat K 2) xj) = djSq
    rw [normSq_smul, hhalf_sq, hxj, ← mul_assoc, div_mul_cancel h4ne, one_mul']
  have hpara := parallelogram_midpoint_identity xj xk
  have hhalf_nonneg : (0 : K) ≤ (1 : K) / ofNat K 2 :=
    le_of_lt (div_pos zero_lt_one h2pos)
  have hhalf_4 : ((1 : K) / ofNat K 2) * ofNat K 4 = ofNat K 2 := by
    rw [h4eq, ← mul_assoc, div_mul_cancel h2ne, one_mul']
  have hterm1 : ofNat K 2 ≤ ((1 : K) / ofNat K 2) * normSq xk := by
    calc ofNat K 2 = ((1 : K) / ofNat K 2) * ofNat K 4 := hhalf_4.symm
      _ ≤ ((1 : K) / ofNat K 2) * normSq xk := mul_le_mul_of_nonneg_left hxk hhalf_nonneg
  have hterm2 : ofNat K 2 ≤ ((1 : K) / ofNat K 2) * normSq (vsub xj xk) := by
    calc ofNat K 2 = ((1 : K) / ofNat K 2) * ofNat K 4 := hhalf_4.symm
      _ ≤ ((1 : K) / ofNat K 2) * normSq (vsub xj xk) := mul_le_mul_of_nonneg_left hsep hhalf_nonneg
  have hsum4 : ofNat K 4 ≤ ((1 : K) / ofNat K 2) * normSq xk +
      ((1 : K) / ofNat K 2) * normSq (vsub xj xk) := by
    have : ofNat K 4 = ofNat K 2 + ofNat K 2 := ofNat_add 2 2
    rw [this]
    exact add_le_add hterm1 hterm2
  have hlast_term : (1 / ofNat K 4) * normSq xj = djSq := by
    rw [hxj, ← mul_assoc, div_mul_cancel h4ne, one_mul']
  have hmid : ofNat K 4 - djSq ≤ normSq (vsub pj xk) := by
    rw [hpara, hlast_term]
    exact sub_le_sub_right hsum4 djSq
  have h2le : djSq ≤ ofNat K 4 - djSq := by
    have : ofNat K 4 = ofNat K 2 + ofNat K 2 := ofNat_add 2 2
    rw [le_sub_iff_add_le, this]
    exact add_le_add hdj hdj
  exact ⟨hpj_norm, hmid, by rw [hpj_norm]; exact le_trans h2le hmid⟩

/-- **Lemma 2.2(b) (Strict Gabriel Midpoint Containment for `d_j² < 2`)**:
    When `d_j² < 2`, `‖p_j‖² < ‖p_j - x_k‖²` strictly, so `p_j` lies in the
    strict relative interior of `F_j`. -/
theorem lemma_gabriel_midpoint_strict {d : Nat} (xj xk : Fin d → K) (djSq : K)
    (hxj : normSq xj = ofNat K 4 * djSq)
    (hdj : djSq < ofNat K 2)
    (hxk : ofNat K 4 ≤ normSq xk)
    (hsep : ofNat K 4 ≤ normSq (vsub xj xk)) :
    let pj : Fin d → K := smul ((1 : K) / ofNat K 2) xj
    normSq pj < normSq (vsub pj xk) := by
  intro pj
  have ⟨hpj, hmid, _⟩ := lemma_gabriel_midpoint xj xk djSq hxj (le_of_lt hdj) hxk hsep
  rw [hpj]
  have h4eq : ofNat K 4 = ofNat K 2 + ofNat K 2 := ofNat_add 2 2
  have hlt : djSq < ofNat K 4 - djSq := by
    rw [lt_sub_iff_add_lt, h4eq]
    exact add_lt_add hdj hdj
  exact lt_of_lt_of_le hlt hmid

/-- Pure polynomial AM–GM core of Lemma 2.2(c):
    For `s ≥ 8`, `s² ≥ 4p`, and `0 ≤ d² ≤ 2`, `(s - 4d²)² ≥ (2 - d²)² p`. -/
theorem lemma_amgm_cosine_sq_core (s p dSq : K)
    (hs : ofNat K 8 ≤ s) (hsp : ofNat K 4 * p ≤ s * s)
    (hd0 : (0 : K) ≤ dSq) (hd2 : dSq ≤ ofNat K 2) :
    (ofNat K 2 - dSq) * (ofNat K 2 - dSq) * p ≤ (s - ofNat K 4 * dSq) * (s - ofNat K 4 * dSq) := by
  have h4pos : (0 : K) < ofNat K 4 := ofNat_pos (by omega)
  have hstep1 : ofNat K 4 * ((ofNat K 2 - dSq) * (ofNat K 2 - dSq) * p) ≤
      (ofNat K 2 - dSq) * (ofNat K 2 - dSq) * (s * s) := by
    have hsq_nn : (0 : K) ≤ (ofNat K 2 - dSq) * (ofNat K 2 - dSq) := sq_nonneg _
    have hrew : ofNat K 4 * ((ofNat K 2 - dSq) * (ofNat K 2 - dSq) * p) =
        (ofNat K 2 - dSq) * (ofNat K 2 - dSq) * (ofNat K 4 * p) := by ac_rfl
    rw [hrew]
    exact mul_le_mul_of_nonneg_left hsp hsq_nn
  have hdiff_id :
      ofNat K 4 * ((s - ofNat K 4 * dSq) * (s - ofNat K 4 * dSq)) -
        (ofNat K 2 - dSq) * (ofNat K 2 - dSq) * (s * s) =
      dSq * (s - ofNat K 8) * ((ofNat K 4 - dSq) * s - ofNat K 8 * dSq) := by
    have hA : ofNat K 4 * ((s - ofNat K 4 * dSq) * (s - ofNat K 4 * dSq)) =
        (ofNat K 2 * (s - ofNat K 4 * dSq)) * (ofNat K 2 * (s - ofNat K 4 * dSq)) := by
      have h4eq : ofNat K 4 = ofNat K 2 * ofNat K 2 := ofNat_mul 2 2
      let t := s - ofNat K 4 * dSq
      change ofNat K 4 * (t * t) = (ofNat K 2 * t) * (ofNat K 2 * t)
      rw [h4eq]; ac_rfl
    have hB : (ofNat K 2 - dSq) * (ofNat K 2 - dSq) * (s * s) =
        ((ofNat K 2 - dSq) * s) * ((ofNat K 2 - dSq) * s) := by ac_rfl
    rw [hA, hB, diff_sq_eq]
    have h24 : ofNat K 2 * ofNat K 4 = ofNat K 8 := (ofNat_mul 2 4).symm
    have h22 : ofNat K 2 + ofNat K 2 = ofNat K 4 := (ofNat_add 2 2).symm
    have hfac1 : ofNat K 2 * (s - ofNat K 4 * dSq) - (ofNat K 2 - dSq) * s =
        dSq * (s - ofNat K 8) := by
      rw [mul_sub, ← mul_assoc, h24, sub_mul, mul_sub, mul_comm dSq (ofNat K 8)]
      simp only [sub_eq_add_neg, neg_add, neg_neg]
      have h : ofNat K 2 * s + -(ofNat K 8 * dSq) + (-(ofNat K 2 * s) + dSq * s) =
          (ofNat K 2 * s + -(ofNat K 2 * s)) + (dSq * s + -(ofNat K 8 * dSq)) := by ac_rfl
      rw [h, add_neg_cancel', zero_add']
    have hfac2 : ofNat K 2 * (s - ofNat K 4 * dSq) + (ofNat K 2 - dSq) * s =
        (ofNat K 4 - dSq) * s - ofNat K 8 * dSq := by
      rw [mul_sub, ← mul_assoc, h24, sub_mul, sub_mul, ← h22, right_distrib]
      simp only [sub_eq_add_neg]; ac_rfl
    rw [hfac1, hfac2]
  have hstep2 : (ofNat K 2 - dSq) * (ofNat K 2 - dSq) * (s * s) ≤
      ofNat K 4 * ((s - ofNat K 4 * dSq) * (s - ofNat K 4 * dSq)) := by
    have hsub_nn : (0 : K) ≤ ofNat K 4 * ((s - ofNat K 4 * dSq) * (s - ofNat K 4 * dSq)) -
        (ofNat K 2 - dSq) * (ofNat K 2 - dSq) * (s * s) := by
      rw [hdiff_id]
      have hs8 : (0 : K) ≤ s - ofNat K 8 := sub_nonneg.mpr hs
      have h4m2 : ofNat K 2 ≤ ofNat K 4 - dSq := by
        have h4eq : ofNat K 4 = ofNat K 2 + ofNat K 2 := ofNat_add 2 2
        rw [le_sub_iff_add_le, h4eq]
        exact add_le_add_left (ofNat K 2) hd2
      have hterm_ge : ofNat K 8 * dSq ≤ (ofNat K 4 - dSq) * s := by
        have h28 : ofNat K 2 * ofNat K 8 = ofNat K 16 := (ofNat_mul 2 8).symm
        have h8d : ofNat K 8 * dSq ≤ ofNat K 16 := by
          have : ofNat K 8 * ofNat K 2 = ofNat K 16 := (ofNat_mul 8 2).symm
          rw [← this]
          exact mul_le_mul_of_nonneg_left hd2 (ofNat_nonneg 8)
        have hprod : ofNat K 16 ≤ (ofNat K 4 - dSq) * s := by
          rw [← h28]
          exact mul_le_mul h4m2 hs (ofNat_nonneg 8) (le_trans (ofNat_nonneg 2) h4m2)
        exact le_trans h8d hprod
      have hfac_nn : (0 : K) ≤ (ofNat K 4 - dSq) * s - ofNat K 8 * dSq :=
        sub_nonneg.mpr hterm_ge
      exact mul_nonneg' (mul_nonneg' hd0 hs8) hfac_nn
    exact sub_nonneg.mp hsub_nn
  have h4le : ofNat K 4 * ((ofNat K 2 - dSq) * (ofNat K 2 - dSq) * p) ≤
      ofNat K 4 * ((s - ofNat K 4 * dSq) * (s - ofNat K 4 * dSq)) :=
    le_trans hstep1 hstep2
  exact (mul_le_mul_left_iff h4pos).mp h4le

/-- Gram-projection circumradius lower bound in `K^d`:
    If `2 ⟨y, x_j⟩ = ‖x_j‖²` and `2 ⟨y, x_k⟩ = ‖x_k‖²`, with
    `D = ‖x_j‖² ‖x_k‖² - ⟨x_j, x_k⟩² > 0`, then
    `‖x_j‖² ‖x_k‖² ‖x_j - x_k‖² ≤ ‖y‖² · 4D`. -/
theorem gram_circumradius_ineq {d : Nat} (y xj xk : Fin d → K)
    (hyj : ofNat K 2 * dot y xj = normSq xj)
    (hyk : ofNat K 2 * dot y xk = normSq xk)
    (hD : (0 : K) < normSq xj * normSq xk - dot xj xk * dot xj xk) :
    normSq xj * normSq xk * normSq (vsub xj xk) ≤
      normSq y * (ofNat K 4 * (normSq xj * normSq xk - dot xj xk * dot xj xk)) := by
  let a := normSq xj
  let b := normSq xk
  let g := dot xj xk
  let D := a * b - g * g
  let u1 := a * b - b * g
  let u2 := a * b - a * g
  let v : Fin d → K := vsub (vsub (smul (ofNat K 2 * D) y) (smul u1 xj)) (smul u2 xk)
  have hv_nn : (0 : K) ≤ normSq v := normSq_nonneg v
  have hv_xj : dot v xj = 0 := by
    change dot (vsub (vsub (smul (ofNat K 2 * D) y) (smul u1 xj)) (smul u2 xk)) xj = 0
    rw [dot_vsub_left, dot_vsub_left, dot_smul_left, dot_smul_left, dot_smul_left, dot_comm xk xj]
    change ofNat K 2 * D * dot y xj - u1 * a - u2 * g = 0
    have h1 : ofNat K 2 * D * dot y xj = D * a := by
      have hac : ofNat K 2 * D * dot y xj = D * (ofNat K 2 * dot y xj) := by ac_rfl
      rw [hac, hyj]
    rw [h1]
    change (a * b - g * g) * a - (a * b - b * g) * a - (a * b - a * g) * g = 0
    rw [sub_mul, sub_mul, sub_mul]
    have e1 : g * g * a = a * g * g := by ac_rfl
    have e2 : b * g * a = a * b * g := by ac_rfl
    rw [e1, e2]
    simp only [sub_eq_add_neg, neg_add, neg_neg]
    have hre : a * b * a + -(a * g * g) + (-(a * b * a) + a * b * g) + (-(a * b * g) + a * g * g) =
        (a * b * a + -(a * b * a)) + (a * b * g + -(a * b * g)) + (a * g * g + -(a * g * g)) := by
      ac_rfl
    rw [hre, add_neg_cancel', add_neg_cancel', add_neg_cancel', add_zero, add_zero]
  have hv_xk : dot v xk = 0 := by
    change dot (vsub (vsub (smul (ofNat K 2 * D) y) (smul u1 xj)) (smul u2 xk)) xk = 0
    rw [dot_vsub_left, dot_vsub_left, dot_smul_left, dot_smul_left, dot_smul_left]
    change ofNat K 2 * D * dot y xk - u1 * g - u2 * b = 0
    have h1 : ofNat K 2 * D * dot y xk = D * b := by
      have hac : ofNat K 2 * D * dot y xk = D * (ofNat K 2 * dot y xk) := by ac_rfl
      rw [hac, hyk]
    rw [h1]
    change (a * b - g * g) * b - (a * b - b * g) * g - (a * b - a * g) * b = 0
    rw [sub_mul, sub_mul, sub_mul]
    have e1 : g * g * b = b * g * g := by ac_rfl
    have e2 : a * g * b = a * b * g := by ac_rfl
    rw [e1, e2]
    simp only [sub_eq_add_neg, neg_add, neg_neg]
    have hre : a * b * b + -(b * g * g) + (-(a * b * g) + b * g * g) + (-(a * b * b) + a * b * g) =
        (a * b * b + -(a * b * b)) + (a * b * g + -(a * b * g)) + (b * g * g + -(b * g * g)) := by
      ac_rfl
    rw [hre, add_neg_cancel', add_neg_cancel', add_neg_cancel', add_zero, add_zero]
  have hv_norm : normSq v = D * (normSq y * (ofNat K 4 * D) - a * b * normSq (vsub xj xk)) := by
    have hstep1 : normSq v = ofNat K 2 * D * dot v y := by
      change dot v (vsub (vsub (smul (ofNat K 2 * D) y) (smul u1 xj)) (smul u2 xk)) = _
      rw [dot_vsub_right, dot_vsub_right, dot_smul_right, dot_smul_right, dot_smul_right,
          hv_xj, hv_xk, mul_zero, mul_zero, sub_zero, sub_zero]
    have hstep2 : dot v y = (ofNat K 2 * D) * normSq y - u1 * dot xj y - u2 * dot xk y := by
      change dot (vsub (vsub (smul (ofNat K 2 * D) y) (smul u1 xj)) (smul u2 xk)) y = _
      rw [dot_vsub_left, dot_vsub_left, dot_smul_left, dot_smul_left, dot_smul_left]
      rfl
    rw [hstep1, hstep2]
    have h4eq : ofNat K 4 = ofNat K 2 * ofNat K 2 := ofNat_mul 2 2
    have h_y_xj : ofNat K 2 * dot xj y = a := by rw [dot_comm]; exact hyj
    have h_y_xk : ofNat K 2 * dot xk y = b := by rw [dot_comm]; exact hyk
    rw [mul_sub, mul_sub]
    have t1 : (ofNat K 2 * D) * ((ofNat K 2 * D) * normSq y) =
        D * (normSq y * (ofNat K 4 * D)) := by
      rw [h4eq]; ac_rfl
    have t2 : (ofNat K 2 * D) * (u1 * dot xj y) = D * (u1 * a) := by
      have hac : (ofNat K 2 * D) * (u1 * dot xj y) = D * (u1 * (ofNat K 2 * dot xj y)) := by ac_rfl
      rw [hac, h_y_xj]
    have t3 : (ofNat K 2 * D) * (u2 * dot xk y) = D * (u2 * b) := by
      have hac : (ofNat K 2 * D) * (u2 * dot xk y) = D * (u2 * (ofNat K 2 * dot xk y)) := by ac_rfl
      rw [hac, h_y_xk]
    rw [t1, t2, t3, ← mul_sub, ← mul_sub]
    congr 1
    rw [normSq_vsub]
    change normSq y * (ofNat K 4 * D) - u1 * a - u2 * b =
      normSq y * (ofNat K 4 * D) - a * b * (a - ofNat K 2 * g + b)
    have hsum_u : u1 * a + u2 * b = a * b * (a - ofNat K 2 * g + b) := by
      change (a * b - b * g) * a + (a * b - a * g) * b = a * b * (a - ofNat K 2 * g + b)
      rw [sub_mul, sub_mul, left_distrib, mul_sub]
      have h2eq : ofNat K 2 = (1 : K) + 1 := by simp [ofNat, zero_add']
      rw [h2eq, right_distrib, one_mul', left_distrib]
      have e1 : b * g * a = a * b * g := by ac_rfl
      have e2 : a * g * b = a * b * g := by ac_rfl
      rw [e1, e2]
      simp only [sub_eq_add_neg, neg_add]; ac_rfl
    rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← neg_add, hsum_u, ← sub_eq_add_neg]
  rw [hv_norm] at hv_nn
  have hinner : (0 : K) ≤ normSq y * (ofNat K 4 * D) - a * b * normSq (vsub xj xk) := by
    apply le_of_not_lt'
    intro hlt
    have hprod_neg : D * (normSq y * (ofNat K 4 * D) - a * b * normSq (vsub xj xk)) < 0 := by
      have h := mul_lt_mul_of_pos_left hlt hD
      rw [mul_zero] at h
      exact h
    exact not_le_of_gt hprod_neg hv_nn
  exact sub_nonneg.mp hinner

/-- **Lemma 2.2(c) (Circumradius Lower Bound on `∂_{H_j} F_j`)**:
    For any `y ∈ H_j ∩ H_k` (`2⟨y, x_j⟩ = ‖x_j‖² = 4 d_j²`, `2⟨y, x_k⟩ = ‖x_k‖²`)
    with `d_j² ∈ [1, 2]`, `‖x_k‖² ≥ 4`, `‖x_j - x_k‖² ≥ 4`, and non-collinear `x_j, x_k` (`D > 0`):
    `‖y‖² · (4 - d_j²) ≥ 4`, i.e., `‖y‖ ≥ 2 / √(4 - d_j²)`. -/
theorem lemma_circumradius_lower_bound {d : Nat} (y xj xk : Fin d → K) (djSq : K)
    (hxj : normSq xj = ofNat K 4 * djSq)
    (hdj1 : (1 : K) ≤ djSq) (hdj2 : djSq ≤ ofNat K 2)
    (hxk : ofNat K 4 ≤ normSq xk) (hsep : ofNat K 4 ≤ normSq (vsub xj xk))
    (hyj : ofNat K 2 * dot y xj = normSq xj)
    (hyk : ofNat K 2 * dot y xk = normSq xk)
    (hD : (0 : K) < normSq xj * normSq xk - dot xj xk * dot xj xk) :
    ofNat K 4 ≤ normSq y * (ofNat K 4 - djSq) := by
  let a := normSq xj
  let b := normSq xk
  let c := normSq (vsub xj xk)
  let g := dot xj xk
  let D := a * b - g * g
  have h2g : ofNat K 2 * g = a + b - c := by
    have hsub : c = a - ofNat K 2 * g + b := normSq_vsub xj xk
    have h1 : c + ofNat K 2 * g = a + b := by
      rw [hsub]
      simp only [sub_eq_add_neg]
      have hac : a + -(ofNat K 2 * g) + b + ofNat K 2 * g =
          (ofNat K 2 * g + -(ofNat K 2 * g)) + (a + b) := by ac_rfl
      rw [hac, add_neg_cancel', zero_add']
    rw [eq_sub_iff_add_eq, add_comm]
    exact h1
  have h4D_eq : ofNat K 4 * D = ofNat K 4 * (b * c) - (b + c - a) * (b + c - a) := by
    have h4g : ofNat K 4 * (g * g) = (ofNat K 2 * g) * (ofNat K 2 * g) := by
      have h4eq : ofNat K 4 = ofNat K 2 * ofNat K 2 := ofNat_mul 2 2
      rw [h4eq]; ac_rfl
    have h4D_1 : ofNat K 4 * D = ofNat K 4 * (a * b) - (a + b - c) * (a + b - c) := by
      change ofNat K 4 * (a * b - g * g) = ofNat K 4 * (a * b) - (a + b - c) * (a + b - c)
      rw [mul_sub, h4g, h2g]
    rw [h4D_1]
    have hdiff_sq : (b + c - a) * (b + c - a) - (a + b - c) * (a + b - c) =
        ofNat K 4 * (b * c) - ofNat K 4 * (a * b) := by
      rw [diff_sq_eq]
      have h1 : (b + c - a) - (a + b - c) = ofNat K 2 * (c - a) := by
        have h2eq : ofNat K 2 = (1 : K) + 1 := by simp [ofNat, zero_add']
        rw [h2eq, right_distrib, one_mul']
        simp only [sub_eq_add_neg, neg_add, neg_neg]
        have hac : b + c + -a + (-a + -b + c) = (b + -b) + (c + -a + (c + -a)) := by ac_rfl
        rw [hac, add_neg_cancel', zero_add']
      have h2 : (b + c - a) + (a + b - c) = ofNat K 2 * b := by
        have h2eq : ofNat K 2 = (1 : K) + 1 := by simp [ofNat, zero_add']
        rw [h2eq, right_distrib, one_mul']
        simp only [sub_eq_add_neg]
        have hac : b + c + -a + (a + b + -c) = (a + -a) + (c + -c) + (b + b) := by ac_rfl
        rw [hac, add_neg_cancel', add_neg_cancel', add_zero, zero_add']
      rw [h1, h2]
      have h4eq : ofNat K 4 = ofNat K 2 * ofNat K 2 := ofNat_mul 2 2
      rw [h4eq, ← mul_sub]
      have hac : ofNat K 2 * (c - a) * (ofNat K 2 * b) =
          ofNat K 2 * ofNat K 2 * (b * (c - a)) := by ac_rfl
      rw [hac, mul_sub, mul_comm b a]
    have hre : ofNat K 4 * (a * b) - (a + b - c) * (a + b - c) -
        (ofNat K 4 * (b * c) - (b + c - a) * (b + c - a)) = 0 := by
      have hac : ofNat K 4 * (a * b) - (a + b - c) * (a + b - c) -
          (ofNat K 4 * (b * c) - (b + c - a) * (b + c - a)) =
          ((b + c - a) * (b + c - a) - (a + b - c) * (a + b - c)) -
          (ofNat K 4 * (b * c) - ofNat K 4 * (a * b)) := by
        simp only [sub_eq_add_neg, neg_add, neg_neg]; ac_rfl
      rw [hac, hdiff_sq, sub_self]
    exact eq_of_sub_eq_zero hre
  have hs8 : ofNat K 8 ≤ b + c := by
    have : ofNat K 8 = ofNat K 4 + ofNat K 4 := ofNat_add 4 4
    rw [this]; exact add_le_add hxk hsep
  have hsp : ofNat K 4 * (b * c) ≤ (b + c) * (b + c) := by
    have hdiff : (b + c) * (b + c) - ofNat K 4 * (b * c) = (b - c) * (b - c) := by
      have h2eq : ofNat K 2 = (1 : K) + 1 := by simp [ofNat, zero_add']
      have h4eq : ofNat K 4 = ofNat K 2 + ofNat K 2 := ofNat_add 2 2
      rw [left_distrib, right_distrib, right_distrib, sub_mul, mul_sub, mul_sub]
      rw [mul_comm c b, h4eq, right_distrib, h2eq, right_distrib, one_mul']
      simp only [sub_eq_add_neg, neg_add, neg_neg]
      have hac : b * b + b * c + (b * c + c * c) + (-(b * c) + -(b * c) + (-(b * c) + -(b * c))) =
          (b * c + -(b * c)) + (b * c + -(b * c)) + (b * b + -(b * c) + (-(b * c) + c * c)) := by
        ac_rfl
      rw [hac, add_neg_cancel', add_zero, zero_add']
    exact sub_nonneg.mp (by rw [hdiff]; exact sq_nonneg _)
  have hd0 : (0 : K) ≤ djSq := le_trans zero_le_one hdj1
  have hamgm := lemma_amgm_cosine_sq_core (b + c) (b * c) djSq hs8 hsp hd0 hdj2
  have h4D_le : ofNat K 4 * D ≤ b * c * (djSq * (ofNat K 4 - djSq)) := by
    rw [h4D_eq]
    have ha_eq : a = ofNat K 4 * djSq := hxj
    rw [ha_eq]
    have hpoly : ofNat K 4 * (b * c) - (ofNat K 2 - djSq) * (ofNat K 2 - djSq) * (b * c) =
        b * c * (djSq * (ofNat K 4 - djSq)) := by
      have h4eq : ofNat K 4 = ofNat K 2 * ofNat K 2 := ofNat_mul 2 2
      have h2eq : ofNat K 2 + ofNat K 2 = ofNat K 4 := (ofNat_add 2 2).symm
      rw [← sub_mul, mul_comm (ofNat K 4 - (ofNat K 2 - djSq) * (ofNat K 2 - djSq)) (b * c)]
      congr 1
      rw [sub_mul, mul_sub, mul_sub, ← h4eq, mul_sub, mul_comm djSq (ofNat K 2)]
      simp only [sub_eq_add_neg, neg_add, neg_neg]
      have hac : ofNat K 4 + (-(ofNat K 4) + ofNat K 2 * djSq + (ofNat K 2 * djSq + -(djSq * djSq))) =
          (ofNat K 4 + -(ofNat K 4)) + ((ofNat K 2 * djSq + ofNat K 2 * djSq) + -(djSq * djSq)) := by
        ac_rfl
      rw [hac, add_neg_cancel', zero_add', ← right_distrib, h2eq, mul_comm (ofNat K 4) djSq]
    rw [← hpoly]
    exact sub_le_sub_left hamgm (ofNat K 4 * (b * c))
  have hgram : a * b * c ≤ normSq y * (ofNat K 4 * D) :=
    gram_circumradius_ineq y xj xk hyj hyk hD
  have hchain : a * b * c ≤ normSq y * (b * c * (djSq * (ofNat K 4 - djSq))) :=
    le_trans hgram (mul_le_mul_of_nonneg_left h4D_le (normSq_nonneg y))
  have hb_pos : (0 : K) < b := lt_of_lt_of_le (ofNat_pos (by omega : 0 < 4)) hxk
  have hc_pos : (0 : K) < c := lt_of_lt_of_le (ofNat_pos (by omega : 0 < 4)) hsep
  have hd_pos : (0 : K) < djSq := lt_of_lt_of_le zero_lt_one hdj1
  have hfac_pos : (0 : K) < b * c * djSq := mul_pos (mul_pos hb_pos hc_pos) hd_pos
  have hlhs : a * b * c = (b * c * djSq) * ofNat K 4 := by
    have ha_eq : a = ofNat K 4 * djSq := hxj
    rw [ha_eq]; ac_rfl
  have hrhs : normSq y * (b * c * (djSq * (ofNat K 4 - djSq))) =
      (b * c * djSq) * (normSq y * (ofNat K 4 - djSq)) := by ac_rfl
  rw [hlhs, hrhs] at hchain
  exact (mul_le_mul_left_iff hfac_pos).mp hchain

/-- **Lemma 2.2(c) (Angle Cosine-Squared Upper Bound)**:
    Under the hypotheses of `lemma_circumradius_lower_bound`,
    `cos² ∠(y, u_j) = d_j² / ‖y‖² ≤ d_j² (1 - d_j² / 4)`. -/
theorem lemma_angle_cos_sq_upper_bound {d : Nat} (y xj xk : Fin d → K) (djSq : K)
    (hxj : normSq xj = ofNat K 4 * djSq)
    (hdj1 : (1 : K) ≤ djSq) (hdj2 : djSq ≤ ofNat K 2)
    (hxk : ofNat K 4 ≤ normSq xk) (hsep : ofNat K 4 ≤ normSq (vsub xj xk))
    (hyj : ofNat K 2 * dot y xj = normSq xj)
    (hyk : ofNat K 2 * dot y xk = normSq xk)
    (hD : (0 : K) < normSq xj * normSq xk - dot xj xk * dot xj xk) :
    djSq / normSq y ≤ djSq * (1 - djSq / ofNat K 4) := by
  have hcirc := lemma_circumradius_lower_bound y xj xk djSq hxj hdj1 hdj2 hxk hsep hyj hyk hD
  have h4pos : (0 : K) < ofNat K 4 := ofNat_pos (by omega)
  have h4ne : ofNat K 4 ≠ 0 := ne_of_gt h4pos
  have h4md_pos : (0 : K) < ofNat K 4 - djSq := by
    have : ofNat K 2 < ofNat K 4 := ofNat_lt_ofNat (by omega)
    exact sub_pos.mpr (lt_of_le_of_lt hdj2 this)
  have hy_pos : (0 : K) < normSq y := by
    apply lt_of_not_ge
    intro hyle
    have hprod : normSq y * (ofNat K 4 - djSq) ≤ 0 := by
      have : normSq y * (ofNat K 4 - djSq) ≤ 0 * (ofNat K 4 - djSq) :=
        (mul_le_mul_right h4md_pos).mpr hyle
      rw [zero_mul] at this; exact this
    exact not_le_of_gt h4pos (le_trans hcirc hprod)
  have hd_pos : (0 : K) < djSq := lt_of_lt_of_le zero_lt_one hdj1
  have hden_pos : (0 : K) < ofNat K 4 * normSq y := mul_pos h4pos hy_pos
  rw [← mul_le_mul_right hden_pos]
  have hlhs : (djSq / normSq y) * (ofNat K 4 * normSq y) = djSq * ofNat K 4 := by
    rw [mul_comm (ofNat K 4) (normSq y), ← mul_assoc, div_mul_cancel (ne_of_gt hy_pos)]
  have hrhs : djSq * (1 - djSq / ofNat K 4) * (ofNat K 4 * normSq y) =
      djSq * (normSq y * (ofNat K 4 - djSq)) := by
    rw [mul_assoc, ← mul_assoc (1 - djSq / ofNat K 4) (ofNat K 4) (normSq y),
        sub_mul, one_mul', div_mul_cancel h4ne, mul_comm (ofNat K 4 - djSq) (normSq y)]
  rw [hlhs, hrhs]
  exact mul_le_mul_of_nonneg_left hcirc (le_of_lt hd_pos)

end Lemma2_2

/-! ## Section 4: Theorem 4.1 (Theorem CD) — Moreau Wall-Free Exterior Lemma -/

section TheoremCD

variable {K : Type} [OrderedField K]

/-- **Theorem 4.1 / Theorem CD (Moreau Wall-Free Exterior Lemma)**:
    Given Moreau's orthogonal cone decomposition `y = y_{K_1} + y_{N_1}` with
    `⟨y_{K_1}, y_{N_1}⟩ = 0`, `‖y‖² ≤ 2`, `‖y_{N_1}‖² > 1` (i.e., `y ∉ K_1 + B^d`),
    and `⟨y_{N_1}, x_j⟩ ≤ 0` for all `x_j ∈ C_near` (`‖x_j‖² ≥ 4`):
    1. `‖y_{K_1}‖² < 1`;
    2. For every `x_k ∈ C`, `2 ⟨y, x_k⟩ < ‖x_k‖²` strictly, so `y ∈ D_0 ∩ B^d(0, √2)`. -/
theorem theorem_CD_wall_free_exterior {d m : Nat}
    (C : Fin m → Fin d → K)
    (hpack : ∀ k : Fin m, ofNat K 4 ≤ normSq (C k))
    (y yK yN : Fin d → K)
    (hdecomp : y = vadd yK yN)
    (horth : dot yK yN = 0)
    (hy_ball : normSq y ≤ ofNat K 2)
    (hy_ext : (1 : K) < normSq yN)
    (hpolar : ∀ k : Fin m, normSq (C k) ≤ ofNat K 8 → dot yN (C k) ≤ 0) :
    normSq yK < 1 ∧ ∀ k : Fin m, ofNat K 2 * dot y (C k) < normSq (C k) := by
  have hpyth : normSq y = normSq yK + normSq yN := by
    rw [hdecomp, normSq_vadd, horth, mul_zero, add_zero]
  have hyK_lt1 : normSq yK < 1 := by
    have h2eq : ofNat K 2 = (1 : K) + 1 := by simp [ofNat, zero_add']
    have h1 : normSq yK + normSq yN ≤ 1 + 1 := by rw [← hpyth, ← h2eq]; exact hy_ball
    apply lt_of_not_ge
    intro hge
    have hgt : (1 : K) + 1 < normSq yK + normSq yN := add_lt_add_of_le_of_lt hge hy_ext
    exact not_le_of_gt hgt h1
  refine ⟨hyK_lt1, ?_⟩
  intro k
  by_cases hnear : normSq (C k) ≤ ofNat K 8
  · have hdot : dot y (C k) ≤ dot yK (C k) := by
      rw [hdecomp, dot_vadd_left]
      have h := add_le_add_left (dot yK (C k)) (hpolar k hnear)
      rw [add_zero] at h
      exact h
    have hxk_ge4 : ofNat K 4 ≤ normSq (C k) := hpack k
    have hxk_pos : (0 : K) < normSq (C k) :=
      lt_of_lt_of_le (ofNat_pos (by omega : 0 < 4)) hxk_ge4
    have h2yK_lt : ofNat K 2 * dot yK (C k) < normSq (C k) := by
      have hcs := dot_sq_le_normSq_mul yK (C k)
      have h4pos : (0 : K) < ofNat K 4 := ofNat_pos (by omega)
      have h4eq : ofNat K 2 * ofNat K 2 = ofNat K 4 := (ofNat_mul 2 2).symm
      have hsq : (ofNat K 2 * dot yK (C k)) * (ofNat K 2 * dot yK (C k)) <
          normSq (C k) * normSq (C k) := by
        have hrew : (ofNat K 2 * dot yK (C k)) * (ofNat K 2 * dot yK (C k)) =
            ofNat K 4 * (dot yK (C k) * dot yK (C k)) := by
          rw [← h4eq]; ac_rfl
        rw [hrew]
        have h1 : ofNat K 4 * (dot yK (C k) * dot yK (C k)) ≤
            ofNat K 4 * (normSq yK * normSq (C k)) :=
          mul_le_mul_of_nonneg_left hcs (le_of_lt h4pos)
        have h2 : ofNat K 4 * (normSq yK * normSq (C k)) < ofNat K 4 * normSq (C k) := by
          have hlt1 : normSq yK * normSq (C k) < 1 * normSq (C k) :=
            (mul_lt_mul_right hxk_pos).mpr hyK_lt1
          rw [one_mul'] at hlt1
          exact mul_lt_mul_of_pos_left hlt1 h4pos
        have h3 : ofNat K 4 * normSq (C k) ≤ normSq (C k) * normSq (C k) :=
          (mul_le_mul_right hxk_pos).mpr hxk_ge4
        exact lt_of_lt_of_le (lt_of_le_of_lt h1 h2) h3
      apply lt_of_not_ge
      intro hge
      have hge_sq : normSq (C k) * normSq (C k) ≤
          (ofNat K 2 * dot yK (C k)) * (ofNat K 2 * dot yK (C k)) :=
        mul_le_mul hge hge (le_of_lt hxk_pos) (le_trans (le_of_lt hxk_pos) hge)
      exact not_le_of_gt hsq hge_sq
    have h2dot : ofNat K 2 * dot y (C k) ≤ ofNat K 2 * dot yK (C k) :=
      mul_le_mul_of_nonneg_left hdot (ofNat_nonneg 2)
    exact lt_of_le_of_lt h2dot h2yK_lt
  · exact lemma_near_neighbor_localization y (C k) hy_ball (lt_of_not_ge hnear)

end TheoremCD

end FejesTothSausageD8
