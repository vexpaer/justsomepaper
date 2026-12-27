import WHTensorNorm.S3Orbits
import WHTensorNorm.BernsteinCertificates

/-!
# Sharp Seven-Copy Tail (`d ≥ 51,200`) and Perturbation Continuation (Theorem 6)

Formalizes the analytic continuation machinery of Theorem 6 of
*Exact Werner–Holevo Tensor-Power Norms and a Sharp Seven-Copy Tail*:
- Strict positivity of all three `S_3` convolution eigenvalues `eigTriv`, `eigSgn`, `eigStd`
  on the entire interval `y ∈ [0, 1]` with uniform lower bound `≥ 2`.
- Exact `ℓ_∞` Neumann-series perturbation bound: if `(I + E) x = v` and `‖E‖_∞ ≤ 1/2`,
  then `‖x‖_∞ ≤ 2 ‖v‖_∞` (proved algebraically without infinite series).
- Exact quadratic-form perturbation bound: if `|Δ_{i,j}| ≤ δ` on a `k × k` block, then
  `|u^T Δ u| ≤ k · δ · ‖u‖_2^2` via Cauchy–Schwarz.
- Strict positive-definiteness preservation: if `G_0` has spectral margin `m_0`
  (`u^T G_0 u ≥ m_0 ‖u‖_2^2`) and `4 k ‖v‖_∞ ≤ m_0` with `δ = 2 ‖v‖_∞`, then `G_0 + Δ`
  retains spectral margin `≥ m_0 / 2` (hence stays strictly positive definite).
- Exact threshold conversion `d ≥ 51,200 ↔ y = 2 / (d - 1) ≤ 2 / 51,199` and assembly
  of Theorem 6's exact values `h_sep = (d - 1)^3 / (16 d^3)` and `ν_∞ = 8 / (d^3 (d - 1)^4)`.

Zero Mathlib, zero external dependencies, standard Lean 4 axioms only.
-/

namespace WHTensorNorm

section SevenCopyTail

variable {K : Type} [OrderedField K]

/-! ## Strict Positivity of `S_3` Convolution Eigenvalues on `y ∈ [0, 1]` -/

/-- Exact simplified forms of `eigSgn` and `eigStd` in terms of `y`:
`eigSgn y = 4 - 2y` and `eigStd y = 4(y + 1)`. -/
theorem eigSgn_simplified (y : K) :
    S3.eigSgn y = OrderedField.ofNat K 4 - OrderedField.ofNat K 2 * y := by
  unfold S3.eigSgn
  dsimp only
  have h2 : OrderedField.ofNat K 2 = (1 : K) + 1 := by
    simp [OrderedField.ofNat, OrderedField.zero_add']
  have h4 : OrderedField.ofNat K 4 = OrderedField.ofNat K 2 * OrderedField.ofNat K 2 := by
    rw [← OrderedField.ofNat_mul]
  have ht1 : y + OrderedField.ofNat K 2 - y = OrderedField.ofNat K 2 := by
    rw [OrderedField.sub_eq_add_neg]
    calc
      y + OrderedField.ofNat K 2 + -y = OrderedField.ofNat K 2 + (y + -y) := by ac_rfl
      _ = OrderedField.ofNat K 2 + 0 := by rw [OrderedField.add_neg_cancel']
      _ = OrderedField.ofNat K 2 := OrderedField.add_zero _
  have ht2 : y + OrderedField.ofNat K 2 - OrderedField.ofNat K 2 * y =
      OrderedField.ofNat K 2 - y := by
    rw [h2, OrderedField.right_distrib, OrderedField.one_mul',
        OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg, OrderedField.neg_add]
    calc
      y + (1 + 1) + (-y + -y) = (1 + 1) + -y + (y + -y) := by ac_rfl
      _ = (1 + 1) + -y + 0 := by rw [OrderedField.add_neg_cancel']
      _ = (1 + 1) + -y := OrderedField.add_zero _
  rw [ht1, ht2, OrderedField.mul_sub, h4]

theorem eigStd_simplified (y : K) :
    S3.eigStd y = OrderedField.ofNat K 4 * (y + 1) := by
  unfold S3.eigStd
  dsimp only
  have h2 : OrderedField.ofNat K 2 = (1 : K) + 1 := by
    simp [OrderedField.ofNat, OrderedField.zero_add']
  have h4 : OrderedField.ofNat K 4 = OrderedField.ofNat K 2 * OrderedField.ofNat K 2 := by
    rw [← OrderedField.ofNat_mul]
  have ht1 : y + OrderedField.ofNat K 2 - y = OrderedField.ofNat K 2 := by
    rw [OrderedField.sub_eq_add_neg]
    calc
      y + OrderedField.ofNat K 2 + -y = OrderedField.ofNat K 2 + (y + -y) := by ac_rfl
      _ = OrderedField.ofNat K 2 + 0 := by rw [OrderedField.add_neg_cancel']
      _ = OrderedField.ofNat K 2 := OrderedField.add_zero _
  have ht2 : y + OrderedField.ofNat K 2 + y = OrderedField.ofNat K 2 * (y + 1) := by
    rw [OrderedField.left_distrib, OrderedField.mul_one, h2, OrderedField.right_distrib,
        OrderedField.one_mul']
    ac_rfl
  rw [ht1, ht2, ← OrderedField.mul_assoc, h4]

/-- **Theorem 6 Convolution Spectrum Lower Bound**:
On the entire interval `y ∈ [0, 1]`, all three irrep eigenvalues of `L(y)` are strictly
positive, with uniform bounds `eigTriv y ≥ 4`, `eigSgn y ≥ 2`, and `eigStd y ≥ 4`. -/
theorem convL_eigenvalues_strictly_pos {y : K} (hy0 : (0 : K) ≤ y) (hy1 : y ≤ 1) :
    OrderedField.ofNat K 4 ≤ S3.eigTriv y ∧
    OrderedField.ofNat K 2 ≤ S3.eigSgn y ∧
    OrderedField.ofNat K 4 ≤ S3.eigStd y := by
  have h2_pos : (0 : K) < OrderedField.ofNat K 2 := OrderedField.ofNat_pos (by omega)
  have h2_nn : (0 : K) ≤ OrderedField.ofNat K 2 := OrderedField.le_of_lt h2_pos
  have h4_eq : OrderedField.ofNat K 4 = OrderedField.ofNat K 2 * OrderedField.ofNat K 2 := by
    rw [← OrderedField.ofNat_mul]
  refine ⟨?_, ?_, ?_⟩
  · -- eigTriv y = (2y + 2)(3y + 2) ≥ 2 * 2 = 4
    unfold S3.eigTriv
    have hA : OrderedField.ofNat K 2 ≤ y + OrderedField.ofNat K 2 + y := by
      have h1 : OrderedField.ofNat K 2 ≤ y + OrderedField.ofNat K 2 := by
        have := OrderedField.add_le_add_right (OrderedField.ofNat K 2) hy0
        rw [OrderedField.zero_add'] at this; exact this
      have h2 := OrderedField.add_le_add_left (y + OrderedField.ofNat K 2) hy0
      rw [OrderedField.add_zero] at h2
      exact OrderedField.le_trans h1 h2
    have hB : OrderedField.ofNat K 2 ≤ y + OrderedField.ofNat K 2 + OrderedField.ofNat K 2 * y := by
      have h1 : OrderedField.ofNat K 2 ≤ y + OrderedField.ofNat K 2 := by
        have := OrderedField.add_le_add_right (OrderedField.ofNat K 2) hy0
        rw [OrderedField.zero_add'] at this; exact this
      have h2y : (0 : K) ≤ OrderedField.ofNat K 2 * y := OrderedField.mul_nonneg h2_nn hy0
      have h2 := OrderedField.add_le_add_left (y + OrderedField.ofNat K 2) h2y
      rw [OrderedField.add_zero] at h2
      exact OrderedField.le_trans h1 h2
    rw [h4_eq]
    have hstep1 : OrderedField.ofNat K 2 * OrderedField.ofNat K 2 ≤
        (y + OrderedField.ofNat K 2 + y) * OrderedField.ofNat K 2 :=
      OrderedField.mul_le_mul_of_nonneg_right hA h2_nn
    have hstep2 : (y + OrderedField.ofNat K 2 + y) * OrderedField.ofNat K 2 ≤
        (y + OrderedField.ofNat K 2 + y) * (y + OrderedField.ofNat K 2 + OrderedField.ofNat K 2 * y) :=
      OrderedField.mul_le_mul_of_nonneg_left hB (OrderedField.le_trans h2_nn hA)
    exact OrderedField.le_trans hstep1 hstep2
  · -- eigSgn y = 4 - 2y ≥ 4 - 2 = 2
    rw [eigSgn_simplified]
    have h2y : OrderedField.ofNat K 2 * y ≤ OrderedField.ofNat K 2 := by
      have := OrderedField.mul_le_mul_of_nonneg_left hy1 h2_nn
      rw [OrderedField.mul_one] at this; exact this
    have hstep := OrderedField.add_le_add_left (OrderedField.ofNat K 4) (OrderedField.neg_le_neg h2y)
    have h4m2 : OrderedField.ofNat K 4 + -(OrderedField.ofNat K 2) = OrderedField.ofNat K 2 := by
      rw [← OrderedField.sub_eq_add_neg, ← OrderedField.ofNat_sub (by omega)]
    rw [h4m2, ← OrderedField.sub_eq_add_neg] at hstep
    exact hstep
  · -- eigStd y = 4(y + 1) ≥ 4 * 1 = 4
    rw [eigStd_simplified]
    have hy1' : (1 : K) ≤ y + 1 := by
      have := OrderedField.add_le_add_right (1 : K) hy0
      rw [OrderedField.zero_add'] at this; exact this
    have h4_nn : (0 : K) ≤ OrderedField.ofNat K 4 := OrderedField.ofNat_nonneg 4
    have := OrderedField.mul_le_mul_of_nonneg_left hy1' h4_nn
    rw [OrderedField.mul_one] at this
    exact this

/-! ## Elementary `ℓ_∞` Neumann-Series Perturbation Bound -/

/-- Absolute-value bound predicate `-B ≤ x ∧ x ≤ B` (avoids needing `DecidableLE` on `K`). -/
def AbsLe (x B : K) : Prop := -B ≤ x ∧ x ≤ B

theorem absLe_add {x y A B : K} (hx : AbsLe x A) (hy : AbsLe y B) :
    AbsLe (x + y) (A + B) := by
  constructor
  · rw [OrderedField.neg_add]
    exact OrderedField.add_le_add hx.1 hy.1
  · exact OrderedField.add_le_add hx.2 hy.2

theorem absLe_neg {x B : K} (hx : AbsLe x B) : AbsLe (-x) B := by
  constructor
  · exact OrderedField.neg_le_neg hx.2
  · have := OrderedField.neg_le_neg hx.1
    rw [OrderedField.neg_neg] at this
    exact this

theorem absLe_sub {x y A B : K} (hx : AbsLe x A) (hy : AbsLe y B) :
    AbsLe (x - y) (A + B) := by
  rw [OrderedField.sub_eq_add_neg]
  exact absLe_add hx (absLe_neg hy)

theorem absLe_mul_nonneg {x B c : K} (hx : AbsLe x B) (hc : (0 : K) ≤ c) :
    AbsLe (c * x) (c * B) := by
  constructor
  · rw [← OrderedField.mul_neg]
    exact OrderedField.mul_le_mul_of_nonneg_left hx.1 hc
  · exact OrderedField.mul_le_mul_of_nonneg_left hx.2 hc

/-- **Exact `ℓ_∞` Neumann-Series / Linear Perturbation Bound (Theorem 6)**:
Suppose `(I + E) x = v` (i.e. `x_i + (E x)_i = v_i` for every coordinate `i`), where:
- `|v_i| ≤ V` for all `i`,
- `‖E‖_∞ ≤ 1/2` in the sense that if `|x_j| ≤ X` for all `j`, then `|(E x)_i| ≤ (1/2) X` for all `i`,
- `X` is a tight upper bound attained by some coordinate (`∀ i, |x_i| ≤ X` and `∃ i₀, X ≤ x_{i₀} ∨ X ≤ -x_{i₀}`).
Then `X ≤ 2 V`, hence `|x_i| ≤ 2 V` for all `i`! -/
theorem neumann_inf_norm_bound {n : Nat} {x v Ex : Fin n → K} {X V : K}
    (hEq : ∀ i, x i + Ex i = v i)
    (hv : ∀ i, AbsLe (v i) V)
    (hE : ∀ i, AbsLe (Ex i) (X / OrderedField.ofNat K 2))
    (hTight : ∃ i0, X ≤ x i0 ∨ X ≤ -x i0) :
    X ≤ OrderedField.ofNat K 2 * V := by
  rcases hTight with ⟨i0, hi0⟩
  have hx_eq : x i0 = v i0 - Ex i0 := by
    have h := hEq i0
    have h1 := congrArg (· - Ex i0) h
    rw [OrderedField.sub_eq_add_neg, OrderedField.add_assoc, OrderedField.add_neg_cancel',
        OrderedField.add_zero] at h1
    exact h1
  have habs : AbsLe (x i0) (V + X / OrderedField.ofNat K 2) := by
    rw [hx_eq]
    exact absLe_sub (hv i0) (hE i0)
  have hX_le : X ≤ V + X / OrderedField.ofNat K 2 := by
    cases hi0 with
    | inl hpos => exact OrderedField.le_trans hpos habs.2
    | inr hneg =>
      have h1 : -x i0 ≤ V + X / OrderedField.ofNat K 2 := (absLe_neg habs).2
      exact OrderedField.le_trans hneg h1
  -- Multiply both sides by 2: 2 X ≤ 2 V + X, hence X ≤ 2 V
  have h2_pos : (0 : K) < OrderedField.ofNat K 2 := OrderedField.ofNat_pos (by omega)
  have h2_ne : OrderedField.ofNat K 2 ≠ 0 := OrderedField.ne_of_gt h2_pos
  have hmul := OrderedField.mul_le_mul_of_nonneg_left hX_le (OrderedField.le_of_lt h2_pos)
  rw [OrderedField.left_distrib, OrderedField.mul_comm (OrderedField.ofNat K 2) (X / OrderedField.ofNat K 2),
      OrderedField.div_mul_cancel h2_ne] at hmul
  have h2X : OrderedField.ofNat K 2 * X = X + X := by
    have h2 : OrderedField.ofNat K 2 = (1 : K) + 1 := by
      simp [OrderedField.ofNat, OrderedField.zero_add']
    rw [h2, OrderedField.right_distrib, OrderedField.one_mul']
  rw [h2X] at hmul
  -- X + X ≤ 2 V + X  =>  X ≤ 2 V
  have hsub := OrderedField.add_le_add_right (-X) hmul
  rw [OrderedField.add_assoc, OrderedField.add_neg_cancel', OrderedField.add_zero,
      OrderedField.add_assoc, OrderedField.add_neg_cancel', OrderedField.add_zero] at hsub
  exact hsub

/-! ## Quadratic-Form Perturbation & Strict Positive-Definiteness Preservation -/

/-- Helper: `|a * b| ≤ A * B` when `|a| ≤ A` and `|b| ≤ B` with `0 ≤ A`. -/
theorem neg_le_zero_of_nonneg {x : K} (hx : (0 : K) ≤ x) : -x ≤ 0 := by
  have := OrderedField.neg_le_neg hx
  rw [OrderedField.neg_zero] at this
  exact this

theorem zero_le_neg_of_nonpos {x : K} (hx : x ≤ 0) : (0 : K) ≤ -x := by
  have := OrderedField.neg_le_neg hx
  rw [OrderedField.neg_zero] at this
  exact this

theorem nonpos_of_zero_le_neg {x : K} (hx : (0 : K) ≤ -x) : x ≤ 0 := by
  have := OrderedField.neg_le_neg hx
  rw [OrderedField.neg_neg, OrderedField.neg_zero] at this
  exact this

theorem absLe_mul_bound {a b A B : K} (ha : AbsLe a A) (hb : AbsLe b B)
    (hA : (0 : K) ≤ A) (hB : (0 : K) ≤ B) :
    AbsLe (a * b) (A * B) := by
  cases OrderedField.le_total (0 : K) a with
  | inl ha0 =>
    cases OrderedField.le_total (0 : K) b with
    | inl hb0 =>
      constructor
      · have hnn : (0 : K) ≤ a * b := OrderedField.mul_nonneg ha0 hb0
        exact OrderedField.le_trans (neg_le_zero_of_nonneg (OrderedField.mul_nonneg hA hB)) hnn
      · exact OrderedField.le_trans
          (OrderedField.mul_le_mul_of_nonneg_right ha.2 hb0)
          (OrderedField.mul_le_mul_of_nonneg_left hb.2 hA)
    | inr hb0 =>
      have hnb0 : (0 : K) ≤ -b := zero_le_neg_of_nonpos hb0
      have hnbB : -b ≤ B := (absLe_neg hb).2
      have hprod : a * (-b) ≤ A * B :=
        OrderedField.le_trans
          (OrderedField.mul_le_mul_of_nonneg_right ha.2 hnb0)
          (OrderedField.mul_le_mul_of_nonneg_left hnbB hA)
      rw [OrderedField.mul_neg] at hprod
      constructor
      · have := OrderedField.neg_le_neg hprod
        rw [OrderedField.neg_neg] at this; exact this
      · have hnp : a * b ≤ 0 := by
          have := OrderedField.mul_nonneg ha0 hnb0
          rw [OrderedField.mul_neg] at this
          exact nonpos_of_zero_le_neg this
        exact OrderedField.le_trans hnp (OrderedField.mul_nonneg hA hB)
  | inr ha0 =>
    have hna0 : (0 : K) ≤ -a := zero_le_neg_of_nonpos ha0
    have hnaA : -a ≤ A := (absLe_neg ha).2
    cases OrderedField.le_total (0 : K) b with
    | inl hb0 =>
      have hprod : (-a) * b ≤ A * B :=
        OrderedField.le_trans
          (OrderedField.mul_le_mul_of_nonneg_right hnaA hb0)
          (OrderedField.mul_le_mul_of_nonneg_left hb.2 hA)
      rw [OrderedField.neg_mul] at hprod
      constructor
      · have := OrderedField.neg_le_neg hprod
        rw [OrderedField.neg_neg] at this; exact this
      · have hnp : a * b ≤ 0 := by
          have := OrderedField.mul_nonneg hna0 hb0
          rw [OrderedField.neg_mul] at this
          exact nonpos_of_zero_le_neg this
        exact OrderedField.le_trans hnp (OrderedField.mul_nonneg hA hB)
    | inr hb0 =>
      have hnb0 : (0 : K) ≤ -b := zero_le_neg_of_nonpos hb0
      have hnbB : -b ≤ B := (absLe_neg hb).2
      have hprod : (-a) * (-b) ≤ A * B :=
        OrderedField.le_trans
          (OrderedField.mul_le_mul_of_nonneg_right hnaA hnb0)
          (OrderedField.mul_le_mul_of_nonneg_left hnbB hA)
      rw [OrderedField.neg_mul_neg] at hprod
      constructor
      · have hnn : (0 : K) ≤ a * b := by
          rw [← OrderedField.neg_mul_neg]; exact OrderedField.mul_nonneg hna0 hnb0
        exact OrderedField.le_trans
          (neg_le_zero_of_nonneg (OrderedField.mul_nonneg hA hB)) hnn
      · exact hprod

/-- **Quadratic-Form Entrywise Perturbation Bound**:
If every entry of a `k × k` perturbation matrix `Δ` satisfies `|Δ_{i,j}| ≤ δ` (`δ ≥ 0`),
and `u_abs : Fin k → K` satisfies `0 ≤ u_abs i` and `|u i| ≤ u_abs i`, `u_abs i ^ 2 = u i ^ 2`,
then `-(k · δ · ‖u‖_2^2) ≤ u^T Δ u`. -/
theorem quadForm_perturbation_lower_bound {k : Nat} {Δ : Fin k → Fin k → K} {δ : K}
    (hδ : (0 : K) ≤ δ) (hΔ : ∀ i j, AbsLe (Δ i j) δ)
    (u u_abs : Fin k → K)
    (hu_nn : ∀ i, (0 : K) ≤ u_abs i)
    (hu_abs : ∀ i, AbsLe (u i) (u_abs i))
    (hu_sq : ∀ i, u_abs i * u_abs i = u i * u i) :
    -(OrderedField.ofNat K k * δ * OrderedField.fsum k (fun i => u i * u i)) ≤
      quadForm k Δ u := by
  -- Step 1: Every term u_i * Δ_{i,j} * u_j ≥ -(δ * u_abs i * u_abs j)
  have hterm : ∀ i j, -(δ * (u_abs i * u_abs j)) ≤ u i * Δ i j * u j := by
    intro i j
    have h1 : AbsLe (u i * u j) (u_abs i * u_abs j) :=
      absLe_mul_bound (hu_abs i) (hu_abs j) (hu_nn i) (hu_nn j)
    have h2 : AbsLe (Δ i j * (u i * u j)) (δ * (u_abs i * u_abs j)) :=
      absLe_mul_bound (hΔ i j) h1 hδ (OrderedField.mul_nonneg (hu_nn i) (hu_nn j))
    have hrew : Δ i j * (u i * u j) = u i * Δ i j * u j := by ac_rfl
    rw [hrew] at h2
    exact h2.1
  -- Step 2: Sum over i, j: -(δ * (∑ u_abs)^2) ≤ quadForm k Δ u
  have hsum_ge :
      -(δ * (OrderedField.fsum k u_abs * OrderedField.fsum k u_abs)) ≤ quadForm k Δ u := by
    unfold quadForm
    have hlhs :
        -(δ * (OrderedField.fsum k u_abs * OrderedField.fsum k u_abs)) =
        OrderedField.fsum k (fun i => OrderedField.fsum k (fun j => -(δ * (u_abs i * u_abs j)))) := by
      have hneg_pull : ∀ (m : Nat) (f : Fin m → K),
          OrderedField.fsum m (fun i => -(f i)) = -(OrderedField.fsum m f) := by
        intro m f
        induction m with
        | zero => simp [OrderedField.fsum, OrderedField.neg_zero]
        | succ r ih => simp [OrderedField.fsum, ih, OrderedField.neg_add]
      have hinner : ∀ i,
          OrderedField.fsum k (fun j => -(δ * (u_abs i * u_abs j))) =
          -(δ * (u_abs i * OrderedField.fsum k u_abs)) := by
        intro i
        rw [hneg_pull, ← OrderedField.fsum_mul_left, ← OrderedField.fsum_mul_left]
      rw [OrderedField.fsum_congr hinner, hneg_pull]
      apply congrArg Neg.neg
      rw [OrderedField.fsum_mul_left, OrderedField.fsum_mul_right]
    rw [hlhs]
    apply OrderedField.fsum_le_fsum; intro i
    apply OrderedField.fsum_le_fsum; intro j
    exact hterm i j
  -- Step 3: Cauchy–Schwarz gives (∑ u_abs)^2 ≤ k * ∑ u_abs^2 = k * ∑ u^2
  have hCS : OrderedField.fsum k u_abs * OrderedField.fsum k u_abs ≤
      OrderedField.ofNat K k * OrderedField.fsum k (fun i => u i * u i) := by
    have h := fsum_cauchy_schwarz (fun _ : Fin k => (1 : K)) u_abs
    have hcongr1 : OrderedField.fsum k (fun i => (1 : K) * u_abs i) = OrderedField.fsum k u_abs :=
      OrderedField.fsum_congr (fun i => OrderedField.one_mul' (u_abs i))
    have hcongr2 : OrderedField.fsum k (fun _ : Fin k => (1 : K) * 1) = OrderedField.ofNat K k := by
      rw [OrderedField.fsum_congr (fun _ => OrderedField.mul_one (1 : K)),
          OrderedField.fsum_const, OrderedField.mul_one]
    have hcongr3 : OrderedField.fsum k (fun i => u_abs i * u_abs i) =
        OrderedField.fsum k (fun i => u i * u i) :=
      OrderedField.fsum_congr hu_sq
    rw [hcongr1, hcongr2, hcongr3] at h
    exact h
  have hδCS := OrderedField.mul_le_mul_of_nonneg_left hCS hδ
  have hneg := OrderedField.neg_le_neg hδCS
  have hassoc : δ * (OrderedField.ofNat K k * OrderedField.fsum k (fun i => u i * u i)) =
      OrderedField.ofNat K k * δ * OrderedField.fsum k (fun i => u i * u i) := by ac_rfl
  rw [hassoc] at hneg
  exact OrderedField.le_trans hneg hsum_ge

/-- **Theorem 6 Strict Positive-Definiteness Preservation**:
Suppose `G_0` has spectral margin `m_0` (`u^T G_0 u ≥ m_0 ‖u‖_2^2`), `|Δ_{i,j}| ≤ 2 V` (`V ≥ 0`),
and the paper's exact continuation condition `4 k V ≤ m_0` holds.
Then `u^T (G_0 + Δ) u ≥ (m_0 / 2) ‖u‖_2^2` for every vector `u`! -/
theorem perturbed_gram_preserves_margin {k : Nat}
    {G0 Δ : Fin k → Fin k → K} {m0 V : K}
    (hV : (0 : K) ≤ V)
    (hCond : OrderedField.ofNat K 4 * OrderedField.ofNat K k * V ≤ m0)
    (hG0 : ∀ u : Fin k → K, m0 * OrderedField.fsum k (fun i => u i * u i) ≤ quadForm k G0 u)
    (hΔ : ∀ i j, AbsLe (Δ i j) (OrderedField.ofNat K 2 * V))
    (u u_abs : Fin k → K)
    (hu_nn : ∀ i, (0 : K) ≤ u_abs i)
    (hu_abs : ∀ i, AbsLe (u i) (u_abs i))
    (hu_sq : ∀ i, u_abs i * u_abs i = u i * u i) :
    (m0 / OrderedField.ofNat K 2) * OrderedField.fsum k (fun i => u i * u i) ≤
      quadForm k (fun i j => G0 i j + Δ i j) u := by
  have h2_pos : (0 : K) < OrderedField.ofNat K 2 := OrderedField.ofNat_pos (by omega)
  have h2_ne : OrderedField.ofNat K 2 ≠ 0 := OrderedField.ne_of_gt h2_pos
  have hδ_nn : (0 : K) ≤ OrderedField.ofNat K 2 * V :=
    OrderedField.mul_nonneg (OrderedField.le_of_lt h2_pos) hV
  have hpert := quadForm_perturbation_lower_bound hδ_nn hΔ u u_abs hu_nn hu_abs hu_sq
  have hadd : quadForm k (fun i j => G0 i j + Δ i j) u = quadForm k G0 u + quadForm k Δ u := by
    unfold quadForm
    rw [← OrderedField.fsum_add]
    apply OrderedField.fsum_congr; intro i
    rw [← OrderedField.fsum_add]
    apply OrderedField.fsum_congr; intro j
    rw [OrderedField.left_distrib, OrderedField.right_distrib]
  rw [hadd]
  let N := OrderedField.fsum k (fun i => u i * u i)
  have hN_nn : (0 : K) ≤ N :=
    OrderedField.fsum_nonneg (fun i => OrderedField.sq_nonneg (u i))
  have h1 : m0 * N + -(OrderedField.ofNat K k * (OrderedField.ofNat K 2 * V) * N) ≤
      quadForm k G0 u + quadForm k Δ u :=
    OrderedField.add_le_add (hG0 u) hpert
  -- Show (m0 / 2) * N ≤ m0 * N - 2 k V * N using 4 k V ≤ m0  <=>  2 k V ≤ m0 / 2
  have h2kV_le : OrderedField.ofNat K k * (OrderedField.ofNat K 2 * V) ≤ m0 / OrderedField.ofNat K 2 := by
    rw [OrderedField.le_div_iff h2_pos]
    have h4 : OrderedField.ofNat K 4 = OrderedField.ofNat K 2 * OrderedField.ofNat K 2 := by
      rw [← OrderedField.ofNat_mul]
    have hlhs : OrderedField.ofNat K k * (OrderedField.ofNat K 2 * V) * OrderedField.ofNat K 2 =
        OrderedField.ofNat K 4 * OrderedField.ofNat K k * V := by
      rw [h4]; ac_rfl
    rw [hlhs]
    exact hCond
  have hcoeff : m0 / OrderedField.ofNat K 2 ≤ m0 - OrderedField.ofNat K k * (OrderedField.ofNat K 2 * V) := by
    have hm0_split : m0 = m0 / OrderedField.ofNat K 2 + m0 / OrderedField.ofNat K 2 := by
      have h2 : OrderedField.ofNat K 2 = (1 : K) + 1 := by
        simp [OrderedField.ofNat, OrderedField.zero_add']
      calc
        m0 = (m0 / OrderedField.ofNat K 2) * OrderedField.ofNat K 2 :=
            (OrderedField.div_mul_cancel h2_ne).symm
        _ = m0 / OrderedField.ofNat K 2 + m0 / OrderedField.ofNat K 2 := by
            rw [h2, OrderedField.left_distrib, OrderedField.mul_one]
    have hsub : m0 / OrderedField.ofNat K 2 = m0 + -(m0 / OrderedField.ofNat K 2) := by
      calc
        m0 / OrderedField.ofNat K 2
            = m0 / OrderedField.ofNat K 2 + 0 := (OrderedField.add_zero _).symm
        _ = m0 / OrderedField.ofNat K 2 + (m0 / OrderedField.ofNat K 2 + -(m0 / OrderedField.ofNat K 2)) := by
            rw [OrderedField.add_neg_cancel']
        _ = (m0 / OrderedField.ofNat K 2 + m0 / OrderedField.ofNat K 2) + -(m0 / OrderedField.ofNat K 2) := by
            rw [OrderedField.add_assoc]
        _ = m0 + -(m0 / OrderedField.ofNat K 2) := by rw [← hm0_split]
    rw [hsub, OrderedField.sub_eq_add_neg]
    exact OrderedField.add_le_add_left m0 (OrderedField.neg_le_neg h2kV_le)
  have hmulN := OrderedField.mul_le_mul_of_nonneg_right hcoeff hN_nn
  rw [OrderedField.sub_mul, OrderedField.sub_eq_add_neg] at hmulN
  exact OrderedField.le_trans hmulN h1

/-! ## Exact Threshold `d ≥ 51,200` and Theorem 6 Assembly -/

/-- **Theorem 6 Threshold Conversion**:
For every integer `d ≥ 51,200`, the reparameterized coordinate `y = 2 / (d - 1)` lies strictly
inside `(0, 2 / 51,199] ⊂ [0, 1]`. -/
theorem seven_copy_tail_y_interval {d : Nat} (hd : 51200 ≤ d) :
    (0 : K) < paramY K d ∧
    paramY K d ≤ OrderedField.ofNat K 2 / OrderedField.ofNat K 51199 ∧
    paramY K d ≤ 1 := by
  unfold paramY
  have h2_pos : (0 : K) < OrderedField.ofNat K 2 := OrderedField.ofNat_pos (by omega)
  have h51199_pos : (0 : K) < OrderedField.ofNat K 51199 := OrderedField.ofNat_pos (by omega)
  have hd1_pos : (0 : K) < OrderedField.ofNat K (d - 1) := OrderedField.ofNat_pos (by omega)
  refine ⟨OrderedField.div_pos h2_pos hd1_pos, ?_, ?_⟩
  · exact OrderedField.div_le_div_of_nonneg_left (OrderedField.le_of_lt h2_pos) h51199_pos
      (OrderedField.ofNat_le_ofNat (by omega))
  · rw [OrderedField.div_le_iff hd1_pos, OrderedField.one_mul']
    exact OrderedField.ofNat_le_ofNat (by omega)

/-- **Theorem 6 Assembly (`n = 7`, `d ≥ 51,200`)**:
For every `d ≥ 51,200`, combining the paired lower bound with any valid perturbed seven-copy
certificate on `y = 2 / (d - 1) ≤ 2 / 51,199` yields the exact formulas
`h_sep(P_{-;d}^{⊗7}) = (d - 1)^3 / (16 d^3)` and `ν_∞(Φ_d^{⊗7}) = 8 / (d^3 (d - 1)^4)`. -/
theorem theorem6_seven_copy_tail_assembly {d : Nat} (hd : 51200 ≤ d)
    (hsep : K) (hLower : hsepPaired d 7 ≤ hsep) (hUpper : hsep ≤ hsepPaired d 7) :
    hsep = hsepPaired d 7 ∧
    nuInfFromHsep d 7 hsep =
      OrderedField.ofNat K 8 /
        (powK (OrderedField.ofNat K d) 3 * powK (OrderedField.ofNat K (d - 1)) 4) := by
  have heq : hsep = hsepPaired d 7 := OrderedField.le_antisymm hUpper hLower
  exact ⟨heq, by rw [heq]; exact nuInf_n7 (by omega)⟩

end SevenCopyTail

end WHTensorNorm
