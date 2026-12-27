import AntisymTwoCopySep.RatBasic

namespace AntisymTwoCopySep

namespace ConverseBounds

open OrderedField

variable {K : Type} [OrderedField K]

/-!
# Converse Bounds (Sections 3, 5, 6, 7, 8)

This module formalizes all converse bounds in *Exact Two-Copy Separable Distillation of
Antisymmetric States*:

1. **Global parameters & identities** (`K₀`, `N₀`, `v`, `B`, `Q`, `f`, and equal-dimension
   specializations `P_B`, `Q_eq`, `v_eq`, `f_eq`).
2. **Branch charge `C₁` and global budget** (eqs. (5)–(7)).
3. **Exact rank-two converse** for unequal dimensions (eq. (13), Theorem 3) and equal
   dimensions (eq. (1), Theorem 2).
4. **Maximally entangled ranks 3 and 4 converse** (`p ≤ r / (K₀ (2r - 4))`, Section 5,
   Theorems 2 & 3).
5. **Supporting-line expected pure entanglement converse** for all `d, e ≥ 3` (eq. (14),
   Theorems 1 & 3), including `(3, 3)`, `{3, 4}`, `{3, 5}`, and `B`.
6. **Strict superadditivity** over single-copy `1/(d-1) + 1/(e-1)` for all `d, e ≥ 3`.
7. **One input of dimension two** (`d = 2, e ≥ 3`, exact yield `1 + 1/(e-1)`, Section 7).
8. **One-way LOCC arbitrary-copy monogamy bound** (`p ≤ 1/(d-1)`, Section 8 Proposition).
-/

/-! ## Section 1: Dimension Parameters -/

/-- `D = min d e`. -/
def DNat (d e : Nat) : Nat := min d e

/-- `K₀ = (d - 1)(e - 1)`. -/
def K0Nat (d e : Nat) : Nat := (d - 1) * (e - 1)

/-- `N₀ = d e (d - 1)(e - 1)`. -/
def N0Nat (d e : Nat) : Nat := d * e * K0Nat d e

/-- `K₀` embedded in `K`. -/
def K0 (K : Type) [OrderedField K] (d e : Nat) : K := ofNat K (K0Nat d e)

/-- `N₀` embedded in `K`. -/
def N0 (K : Type) [OrderedField K] (d e : Nat) : K := ofNat K (N0Nat d e)

/-- `v = 1 - 2/D`. -/
def vParam (K : Type) [OrderedField K] (d e : Nat) : K :=
  1 - ofNat K 2 / ofNat K (DNat d e)

/-- `B = (d + e - 2/D) / K₀`. -/
def BParam (K : Type) [OrderedField K] (d e : Nat) : K :=
  (ofNat K (d + e) - ofNat K 2 / ofNat K (DNat d e)) / K0 K d e

/-- `Q = (de - 1) / K₀`. -/
def QParam (K : Type) [OrderedField K] (d e : Nat) : K :=
  ofNat K (d * e - 1) / K0 K d e

/-- `f = 2 (1 - 1/D) / K₀`. -/
def fParam (K : Type) [OrderedField K] (d e : Nat) : K :=
  ofNat K 2 * (1 - 1 / ofNat K (DNat d e)) / K0 K d e

/-- Equal-dimension `P_B = 2(d + 1) / (d (d - 1))`. -/
def PB (K : Type) [OrderedField K] (d : Nat) : K :=
  ofNat K (2 * (d + 1)) / ofNat K (d * (d - 1))

/-- Equal-dimension `Q_eq = (d + 1) / (d - 1)`. -/
def QEq (K : Type) [OrderedField K] (d : Nat) : K :=
  ofNat K (d + 1) / ofNat K (d - 1)

/-- Equal-dimension `f_eq = 2 / (d (d - 1))`. -/
def fEq (K : Type) [OrderedField K] (d : Nat) : K :=
  ofNat K 2 / ofNat K (d * (d - 1))

theorem DNat_ge_three {d e : Nat} (hd : 3 ≤ d) (he : 3 ≤ e) : 3 ≤ DNat d e := by
  unfold DNat; omega

theorem K0_pos {d e : Nat} (hd : 2 ≤ d) (he : 2 ≤ e) : (0 : K) < K0 K d e := by
  unfold K0 K0Nat
  exact ofNat_pos (Nat.mul_pos (by omega) (by omega))

theorem N0_pos {d e : Nat} (hd : 2 ≤ d) (he : 2 ≤ e) : (0 : K) < N0 K d e := by
  unfold N0 N0Nat K0Nat
  exact ofNat_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.mul_pos (by omega) (by omega)))

theorem N0_eq_de_mul_K0 (d e : Nat) :
    N0 K d e = ofNat K (d * e) * K0 K d e := by
  unfold N0 K0 N0Nat
  exact ofNat_mul (d * e) (K0Nat d e)

theorem vParam_nonneg {d e : Nat} (hd : 2 ≤ d) (he : 2 ≤ e) :
    (0 : K) ≤ vParam K d e := by
  unfold vParam
  have hD : 2 ≤ DNat d e := by unfold DNat; omega
  have hDpos : (0 : K) < ofNat K (DNat d e) := ofNat_pos (by omega)
  have h2leD : ofNat K 2 ≤ ofNat K (DNat d e) := ofNat_le_ofNat hD
  have hdiv : ofNat K 2 / ofNat K (DNat d e) ≤ 1 := by
    rw [div_le_iff hDpos, one_mul']; exact h2leD
  exact sub_nonneg.mpr hdiv

theorem vParam_pos {d e : Nat} (hd : 3 ≤ d) (he : 3 ≤ e) :
    (0 : K) < vParam K d e := by
  unfold vParam
  have hD : 3 ≤ DNat d e := DNat_ge_three hd he
  have hDpos : (0 : K) < ofNat K (DNat d e) := ofNat_pos (by omega)
  have h2ltD : ofNat K 2 < ofNat K (DNat d e) := ofNat_lt_ofNat (by omega)
  have hdiv : ofNat K 2 / ofNat K (DNat d e) < 1 := by
    have hmul : ofNat K 2 / ofNat K (DNat d e) * ofNat K (DNat d e) < 1 * ofNat K (DNat d e) := by
      rw [div_mul_cancel (ne_of_gt hDpos), one_mul']; exact h2ltD
    exact (mul_lt_mul_right hDpos).mp hmul
  exact sub_pos.mpr hdiv

theorem BParam_eq_PB {d : Nat} (hd : 3 ≤ d) : BParam K d d = PB K d := by
  unfold BParam PB K0 K0Nat DNat
  simp only [Nat.min_self]
  have hdpos : (0 : K) < ofNat K d := ofNat_pos (by omega)
  have hdm1pos : (0 : K) < ofNat K (d - 1) := ofNat_pos (by omega)
  have hdne : ofNat K d ≠ 0 := ne_of_gt hdpos
  have hdm1ne : ofNat K (d - 1) ≠ 0 := ne_of_gt hdm1pos
  have hK0ne : ofNat K ((d - 1) * (d - 1)) ≠ 0 := ne_of_gt (ofNat_pos (Nat.mul_pos (by omega) (by omega)))
  have hddm1ne : ofNat K (d * (d - 1)) ≠ 0 := ne_of_gt (ofNat_pos (Nat.mul_pos (by omega) (by omega)))
  rw [div_eq_div_iff hK0ne hddm1ne]
  have hsub : ofNat K (d + d) - ofNat K 2 / ofNat K d =
      ofNat K (2 * (d + 1) * (d - 1)) / ofNat K d := by
    rw [eq_div_iff hdne, sub_mul, div_mul_cancel hdne]
    have hnat : (d + d) * d = 2 * (d + 1) * (d - 1) + 2 := by
      cases d with
      | zero => omega
      | succ k => simp [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]; omega
    have h1 : ofNat K (d + d) * ofNat K d = ofNat K ((d + d) * d) := (ofNat_mul _ _).symm
    rw [h1, hnat, ofNat_add, add_sub_cancel]
  rw [hsub, div_mul_eq_mul_div, div_eq_iff hdne]
  have hL : ofNat K (2 * (d + 1) * (d - 1)) * ofNat K (d * (d - 1)) =
      ofNat K (2 * (d + 1) * (d - 1) * (d * (d - 1))) := (ofNat_mul _ _).symm
  have hR : ofNat K (2 * (d + 1)) * ofNat K ((d - 1) * (d - 1)) * ofNat K d =
      ofNat K (2 * (d + 1) * ((d - 1) * (d - 1)) * d) := by
    rw [← ofNat_mul, ← ofNat_mul]
  rw [hL, hR]
  congr 1; ac_rfl

theorem QParam_eq_QEq {d : Nat} (hd : 2 ≤ d) : QParam K d d = QEq K d := by
  unfold QParam QEq K0 K0Nat
  have hK0ne : ofNat K ((d - 1) * (d - 1)) ≠ 0 := ne_of_gt (ofNat_pos (Nat.mul_pos (by omega) (by omega)))
  have hdm1ne : ofNat K (d - 1) ≠ 0 := ne_of_gt (ofNat_pos (by omega))
  rw [div_eq_div_iff hK0ne hdm1ne]
  rw [← ofNat_mul, ← ofNat_mul]
  congr 1
  cases d with
  | zero => omega
  | succ k =>
    simp [Nat.add_mul, Nat.mul_add]
    have h2 : (k + 1) * (k + 1) - 1 = k * (k + 2) := by
      have : (k + 1) * (k + 1) = k * (k + 2) + 1 := by
        simp [Nat.add_mul, Nat.mul_add]; omega
      omega
    have h1 : ((k + 1) * (k + 1) - 1) * k = (k + 2) * (k * k) := by
      rw [h2]; ac_rfl
    have h1' : (k + 1) * (k + 1) - 1 = k * k + 2 * k := by
      rw [h2, Nat.mul_add]; omega
    simp [Nat.add_mul, Nat.mul_add] at h1 ⊢
    omega

theorem fParam_eq_fEq {d : Nat} (hd : 2 ≤ d) : fParam K d d = fEq K d := by
  unfold fParam fEq K0 K0Nat DNat
  simp only [Nat.min_self]
  have hdne : ofNat K d ≠ 0 := ne_of_gt (ofNat_pos (by omega))
  have hK0ne : ofNat K ((d - 1) * (d - 1)) ≠ 0 := ne_of_gt (ofNat_pos (Nat.mul_pos (by omega) (by omega)))
  have hddm1ne : ofNat K (d * (d - 1)) ≠ 0 := ne_of_gt (ofNat_pos (Nat.mul_pos (by omega) (by omega)))
  have h1sub : (1 : K) - 1 / ofNat K d = ofNat K (d - 1) / ofNat K d := by
    rw [eq_div_iff hdne, sub_mul, one_mul', div_mul_cancel hdne]
    have hnat : ofNat K d = ofNat K (d - 1) + 1 := by
      rw [← ofNat_one, ← ofNat_add]; congr 1; omega
    rw [hnat, add_sub_cancel]
  rw [h1sub, mul_div_assoc, div_eq_div_iff hK0ne hddm1ne, div_mul_eq_mul_div, div_eq_iff hdne]
  rw [← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul]
  congr 1; ac_rfl

/-! ## Section 2: Branch Charge `C₁` and Global Budget (eqs. (5)–(7)) -/

/-- **Equation (6) Branch Charge Identity**:
For `p = (u - X + R) / N₀` and `v = 1 - 2/D`, the branch charge
`C₁ = (X - (2/D) R) / N₀` equals `u / N₀ - p + v * (R / N₀)`. -/
theorem branchCharge_eq {d e : Nat} (hd : 2 ≤ d) (he : 2 ≤ e)
    (u X R p : K)
    (hp : p = (u - X + R) / N0 K d e) :
    (X - (ofNat K 2 / ofNat K (DNat d e)) * R) / N0 K d e =
      u / N0 K d e - p + vParam K d e * (R / N0 K d e) := by
  have hN0ne : N0 K d e ≠ 0 := ne_of_gt (N0_pos hd he)
  unfold vParam
  rw [hp, mul_div_assoc, ← sub_div, ← add_div]
  congr 1
  simp only [OrderedField.sub_eq_add_neg, right_distrib, one_mul', neg_add, neg_neg, neg_mul]
  have hre : u + (-u + X + -R) + (R + -(ofNat K 2 / ofNat K (DNat d e) * R)) =
      (X + -(ofNat K 2 / ofNat K (DNat d e) * R)) + (u + -u) + (R + -R) := by ac_rfl
  rw [hre, add_neg_cancel', add_neg_cancel', add_zero, add_zero]

/-- **Branch Charge Nonnegativity (Section 3 & Section 6)**:
If `X ≥ (2/D) R`, then `C₁ = (X - (2/D) R) / N₀ ≥ 0`. -/
theorem branchCharge_nonneg {d e : Nat} (hd : 2 ≤ d) (he : 2 ≤ e)
    (X R : K) (hX : (ofNat K 2 / ofNat K (DNat d e)) * R ≤ X) :
    (0 : K) ≤ (X - (ofNat K 2 / ofNat K (DNat d e)) * R) / N0 K d e :=
  div_nonneg (sub_nonneg.mpr hX) (N0_pos hd he)

/-- **Equation (7) Global Charge Budget**:
Given totals `∑ u = (de)²`, `∑ R = de`, `∑ X = de(d + e)` (eq. (5)),
`(∑ X - (2/D) ∑ R) / N₀ = B`. -/
theorem global_charge_budget {d e : Nat} (hd : 2 ≤ d) (he : 2 ≤ e)
    (sumX sumR : K)
    (hX : sumX = ofNat K (d * e * (d + e)))
    (hR : sumR = ofNat K (d * e)) :
    (sumX - (ofNat K 2 / ofNat K (DNat d e)) * sumR) / N0 K d e = BParam K d e := by
  unfold BParam
  rw [hX, hR, N0_eq_de_mul_K0]
  have hdene : ofNat K (d * e) ≠ 0 := ne_of_gt (ofNat_pos (Nat.mul_pos (by omega) (by omega)))
  have hK0ne : K0 K d e ≠ 0 := ne_of_gt (K0_pos hd he)
  rw [div_eq_div_iff (mul_ne_zero hdene hK0ne) hK0ne]
  have hXfac : ofNat K (d * e * (d + e)) = ofNat K (d * e) * ofNat K (d + e) := ofNat_mul _ _
  rw [hXfac]
  have hnum : ofNat K (d * e) * ofNat K (d + e) -
      ofNat K 2 / ofNat K (DNat d e) * ofNat K (d * e) =
      ofNat K (d * e) * (ofNat K (d + e) - ofNat K 2 / ofNat K (DNat d e)) := by
    rw [mul_sub, OrderedField.mul_comm (ofNat K (d * e)) (ofNat K 2 / ofNat K (DNat d e))]
  rw [hnum]; ac_rfl

/-! ## Section 3: Exact Rank-Two Converse (eqs. (8), (13), (1)) -/

/-- **Equation (8) Fundamental Rank-Two Charge Bound**:
If `u_s ≥ N₀ p (1 + c)`, `C₁_s = u_s/N₀ - p + v (R_s/N₀)`, `C₁_f ≥ 0`, and
`C₁_s + C₁_f = B`, then `c p + v (R_s / N₀) ≤ B`. -/
theorem rank_two_charge_bound {d e : Nat} (hd : 2 ≤ d) (he : 2 ≤ e)
    (c p u_s R_s C1_s C1_f : K)
    (hres : N0 K d e * p * (1 + c) ≤ u_s)
    (hC1s : C1_s = u_s / N0 K d e - p + vParam K d e * (R_s / N0 K d e))
    (hC1f : 0 ≤ C1_f)
    (hsum : C1_s + C1_f = BParam K d e) :
    c * p + vParam K d e * (R_s / N0 K d e) ≤ BParam K d e := by
  have hN0pos : (0 : K) < N0 K d e := N0_pos hd he
  have hN0ne : N0 K d e ≠ 0 := ne_of_gt hN0pos
  have hu : p * (1 + c) ≤ u_s / N0 K d e := by
    rw [le_div_iff hN0pos]
    rwa [OrderedField.mul_comm (p * (1 + c)), ← OrderedField.mul_assoc]
  have hcp : c * p ≤ u_s / N0 K d e - p := by
    have h1 : p * (1 + c) - p = c * p := by
      rw [OrderedField.left_distrib, mul_one, OrderedField.mul_comm p c,
        OrderedField.add_comm, add_sub_cancel]
    rw [← h1]
    exact sub_le_sub_right hu p
  have hleC1s : c * p + vParam K d e * (R_s / N0 K d e) ≤ C1_s := by
    rw [hC1s]
    exact add_le_add_right _ hcp
  have hC1sle : C1_s ≤ BParam K d e := by
    rw [← hsum]
    have := OrderedField.add_le_add_left C1_s hC1f
    rwa [add_zero] at this
  exact le_trans hleC1s hC1sle

/-- **Failure Overlap Bound `(1 + c) p ≤ Q + R_s / N₀` (Section 3 & Section 6)**:
From `u_s + u_f = (de)²`, `R_s + R_f = de`, `u_f ≥ R_f`, and `N₀ p (1 + c) ≤ u_s`,
we get `(1 + c) p ≤ Q + R_s / N₀`. -/
theorem rank_two_failure_overlap_bound {d e : Nat} (hd : 2 ≤ d) (he : 2 ≤ e)
    (c p u_s u_f R_s R_f : K)
    (hres : N0 K d e * p * (1 + c) ≤ u_s)
    (hu_tot : u_s + u_f = ofNat K (d * e * (d * e)))
    (hR_tot : R_s + R_f = ofNat K (d * e))
    (huf_ge : R_f ≤ u_f) :
    (1 + c) * p ≤ QParam K d e + R_s / N0 K d e := by
  have hN0pos : (0 : K) < N0 K d e := N0_pos hd he
  have hN0ne : N0 K d e ≠ 0 := ne_of_gt hN0pos
  -- u_s = (de)² - u_f ≤ (de)² - R_f = (de)² - de + R_s = de(de - 1) + R_s
  have hus_le : u_s ≤ ofNat K (d * e * (d * e - 1)) + R_s := by
    have hnat : d * e * (d * e) = d * e * (d * e - 1) + d * e := by
      have hde1 : 1 ≤ d * e := Nat.mul_pos (by omega) (by omega)
      have hsub : d * e - 1 + 1 = d * e := by omega
      have hmul := congrArg (fun m => d * e * m) hsub
      rw [Nat.mul_add, Nat.mul_one] at hmul
      exact hmul.symm
    have h1 : u_s + R_f ≤ ofNat K (d * e * (d * e)) := by
      rw [← hu_tot]
      exact OrderedField.add_le_add_left u_s huf_ge
    have h2 : ofNat K (d * e * (d * e)) = ofNat K (d * e * (d * e - 1)) + (R_s + R_f) := by
      rw [hnat, ofNat_add, hR_tot]
    rw [h2, ← OrderedField.add_assoc] at h1
    exact le_of_add_le_add_right h1
  have hN0le : N0 K d e * ((1 + c) * p) ≤ ofNat K (d * e * (d * e - 1)) + R_s := by
    have hre : N0 K d e * ((1 + c) * p) = N0 K d e * p * (1 + c) := by ac_rfl
    rw [hre]
    exact le_trans hres hus_le
  have hdiv : (1 + c) * p ≤ (ofNat K (d * e * (d * e - 1)) + R_s) / N0 K d e := by
    rw [le_div_iff hN0pos, OrderedField.mul_comm]
    exact hN0le
  have hQ : ofNat K (d * e * (d * e - 1)) / N0 K d e = QParam K d e := by
    unfold QParam
    rw [ofNat_mul, N0_eq_de_mul_K0]
    have hdene : ofNat K (d * e) ≠ 0 := ne_of_gt (ofNat_pos (Nat.mul_pos (by omega) (by omega)))
    have hK0ne : K0 K d e ≠ 0 := ne_of_gt (K0_pos hd he)
    rw [div_eq_div_iff (mul_ne_zero hdene hK0ne) hK0ne]; ac_rfl
  rw [add_div, hQ] at hdiv
  exact hdiv

/-- **Theorem 3 (`t:unequal`, eq. (13)) Exact Rank-Two Converse**:
For `d, e ≥ 3` and concurrence `c > 0`, any separable distillation probability `p ≤ 1`
satisfying (8) and `(1 + c) p ≤ Q + R_s / N₀` with `R_s ≥ 0` obeys all three bounds in (13). -/
theorem rank_two_converse_unequal {d e : Nat} (hd : 3 ≤ d) (he : 3 ≤ e)
    (c p R_s : K)
    (hc : 0 < c)
    (hp1 : p ≤ 1)
    (hRs : 0 ≤ R_s)
    (h8 : c * p + vParam K d e * (R_s / N0 K d e) ≤ BParam K d e)
    (hfail : (1 + c) * p ≤ QParam K d e + R_s / N0 K d e) :
    p ≤ 1 ∧
    p ≤ BParam K d e / c ∧
    p ≤ (BParam K d e + vParam K d e * QParam K d e) /
        (vParam K d e + (1 + vParam K d e) * c) := by
  have hv : (0 : K) ≤ vParam K d e := vParam_nonneg (by omega) (by omega)
  have hN0pos : (0 : K) < N0 K d e := N0_pos (by omega) (by omega)
  refine ⟨hp1, ?_, ?_⟩
  · -- p ≤ B / c
    rw [le_div_iff hc, OrderedField.mul_comm]
    have hvR : (0 : K) ≤ vParam K d e * (R_s / N0 K d e) :=
      mul_nonneg hv (div_nonneg hRs hN0pos)
    have hle : c * p ≤ c * p + vParam K d e * (R_s / N0 K d e) := by
      have := OrderedField.add_le_add_left (c * p) hvR
      rwa [add_zero] at this
    exact le_trans hle h8
  · -- p ≤ (B + v Q) / (v + (1 + v) c)
    have hden_pos : (0 : K) < vParam K d e + (1 + vParam K d e) * c := by
      have h1v : (0 : K) < 1 + vParam K d e := add_pos_of_pos_of_nonneg zero_lt_one hv
      exact add_pos_of_nonneg_of_pos hv (mul_pos h1v hc)
    rw [le_div_iff hden_pos]
    have hmul : vParam K d e * ((1 + c) * p) ≤ vParam K d e * (QParam K d e + R_s / N0 K d e) :=
      mul_le_mul_of_nonneg_left hfail hv
    have hadd := add_le_add h8 hmul
    have hL : c * p + vParam K d e * (R_s / N0 K d e) + vParam K d e * ((1 + c) * p) =
        p * (vParam K d e + (1 + vParam K d e) * c) + vParam K d e * (R_s / N0 K d e) := by
      simp only [OrderedField.left_distrib, right_distrib, one_mul']; ac_rfl
    have hR : BParam K d e + vParam K d e * (QParam K d e + R_s / N0 K d e) =
        (BParam K d e + vParam K d e * QParam K d e) + vParam K d e * (R_s / N0 K d e) := by
      rw [OrderedField.left_distrib, OrderedField.add_assoc]
    rw [hL, hR] at hadd
    exact le_of_add_le_add_right hadd

/-- **Algebraic Equivalence of Third Branch in Equal Dimensions (eq. (13) → eq. (1))**:
At `d = e ≥ 3`, `(B + v Q) / (v + (1 + v) c) = d(d + 1) / ((d - 1)(d - 2 + 2(d - 1) c))`. -/
theorem third_branch_equal_eq {d : Nat} (hd : 3 ≤ d) (c : K) (hc : 0 < c) :
    (BParam K d d + vParam K d d * QParam K d d) /
      (vParam K d d + (1 + vParam K d d) * c) =
    ofNat K (d * (d + 1)) /
      (ofNat K (d - 1) * (ofNat K (d - 2) + ofNat K (2 * (d - 1)) * c)) := by
  rw [BParam_eq_PB hd, QParam_eq_QEq (by omega)]
  unfold PB QEq vParam DNat
  simp only [Nat.min_self]
  have hdpos : (0 : K) < ofNat K d := ofNat_pos (by omega)
  have hdm1pos : (0 : K) < ofNat K (d - 1) := ofNat_pos (by omega)
  have hdm2pos : (0 : K) < ofNat K (d - 2) := ofNat_pos (by omega)
  have hdne : ofNat K d ≠ 0 := ne_of_gt hdpos
  have hdm1ne : ofNat K (d - 1) ≠ 0 := ne_of_gt hdm1pos
  have hddm1ne : ofNat K (d * (d - 1)) ≠ 0 := ne_of_gt (ofNat_pos (Nat.mul_pos (by omega) (by omega)))
  have hv_eq : (1 : K) - ofNat K 2 / ofNat K d = ofNat K (d - 2) / ofNat K d := by
    rw [eq_div_iff hdne, sub_mul, one_mul', div_mul_cancel hdne]
    have hnat : ofNat K d = ofNat K (d - 2) + ofNat K 2 := by
      rw [← ofNat_add]; congr 1; omega
    rw [hnat, add_sub_cancel]
  have h1v_eq : (1 : K) + (1 - ofNat K 2 / ofNat K d) = ofNat K (2 * (d - 1)) / ofNat K d := by
    rw [hv_eq, eq_div_iff hdne, right_distrib, one_mul', div_mul_cancel hdne, ← ofNat_add]
    congr 1; omega
  rw [h1v_eq, hv_eq]
  have hnum : ofNat K (2 * (d + 1)) / ofNat K (d * (d - 1)) +
      ofNat K (d - 2) / ofNat K d * (ofNat K (d + 1) / ofNat K (d - 1)) =
      ofNat K (d * (d + 1)) / ofNat K (d * (d - 1)) := by
    have hmul : ofNat K (d - 2) / ofNat K d * (ofNat K (d + 1) / ofNat K (d - 1)) =
        ofNat K ((d - 2) * (d + 1)) / ofNat K (d * (d - 1)) := by
      rw [div_mul_div _ _ _ _ hdne hdm1ne, ← ofNat_mul, ← ofNat_mul]
    rw [hmul, ← add_div, ← ofNat_add]
    congr 2
    have : 2 * (d + 1) + (d - 2) * (d + 1) = (2 + (d - 2)) * (d + 1) := (Nat.add_mul 2 (d - 2) (d + 1)).symm
    rw [this]; congr 1; omega
  have hden : ofNat K (d - 2) / ofNat K d + ofNat K (2 * (d - 1)) / ofNat K d * c =
      (ofNat K (d - 2) + ofNat K (2 * (d - 1)) * c) / ofNat K d := by
    rw [div_mul_eq_mul_div, ← add_div]
  rw [hnum, hden]
  have hdenL_pos : (0 : K) < (ofNat K (d - 2) + ofNat K (2 * (d - 1)) * c) / ofNat K d :=
    div_pos (add_pos_of_pos_of_nonneg hdm2pos (le_of_lt (mul_pos (ofNat_pos (by omega)) hc))) hdpos
  have hdenR_pos : (0 : K) < ofNat K (d - 1) * (ofNat K (d - 2) + ofNat K (2 * (d - 1)) * c) :=
    mul_pos hdm1pos (add_pos_of_pos_of_nonneg hdm2pos (le_of_lt (mul_pos (ofNat_pos (by omega)) hc)))
  rw [div_eq_div_iff (ne_of_gt hdenL_pos) (ne_of_gt hdenR_pos)]
  rw [div_mul_eq_mul_div, mul_div_assoc, div_eq_div_iff hddm1ne hdne]
  have hfac : ofNat K (d * (d - 1)) = ofNat K d * ofNat K (d - 1) := ofNat_mul _ _
  rw [hfac]; ac_rfl

/-- **Theorem 2 (`t:fixed`, eq. (1)) Exact Rank-Two Converse (Equal Dimensions)**:
For `d ≥ 3` and concurrence `c > 0`, any separable distillation probability `p ≤ 1`
satisfies all three upper bounds in eq. (1). -/
theorem rank_two_converse_equal {d : Nat} (hd : 3 ≤ d)
    (c p R_s : K)
    (hc : 0 < c)
    (hp1 : p ≤ 1)
    (hRs : 0 ≤ R_s)
    (h8 : c * p + vParam K d d * (R_s / N0 K d d) ≤ BParam K d d)
    (hfail : (1 + c) * p ≤ QParam K d d + R_s / N0 K d d) :
    p ≤ 1 ∧
    p ≤ PB K d / c ∧
    p ≤ ofNat K (d * (d + 1)) /
        (ofNat K (d - 1) * (ofNat K (d - 2) + ofNat K (2 * (d - 1)) * c)) := by
  obtain ⟨h1, h2, h3⟩ := rank_two_converse_unequal hd hd c p R_s hc hp1 hRs h8 hfail
  rw [BParam_eq_PB hd] at h2
  rw [third_branch_equal_eq hd c hc] at h3
  exact ⟨h1, h2, h3⟩

/-! ## Section 4: Maximally Entangled Ranks 3 & 4 Converse (Section 5) -/

/-- **Section 5 & Theorem 3 Maximally Entangled Rank-`r` Converse (`r ≥ 3`)**:
If every successful leaf satisfies `R_k ≥ (2r - 4) * (N₀ p_k / r)` (from Lemma 2 + Schur
complement + AM–GM) and `∑ R_k ≤ de`, then `p_total ≤ r / (K₀ (2r - 4))`. -/
theorem rank_ge_three_converse_unequal {d e r : Nat} (hd : 2 ≤ d) (he : 2 ≤ e) (hr : 3 ≤ r)
    (p_total R_s : K)
    (hlower : ofNat K (2 * r - 4) * (N0 K d e * p_total / ofNat K r) ≤ R_s)
    (hR_le : R_s ≤ ofNat K (d * e)) :
    p_total ≤ ofNat K r / (K0 K d e * ofNat K (2 * r - 4)) := by
  have hr_pos : (0 : K) < ofNat K r := ofNat_pos (by omega)
  have h2r_pos : (0 : K) < ofNat K (2 * r - 4) := ofNat_pos (by omega)
  have hK0_pos : (0 : K) < K0 K d e := K0_pos hd he
  have hde_pos : (0 : K) < ofNat K (d * e) := ofNat_pos (Nat.mul_pos (by omega) (by omega))
  have hchain : ofNat K (2 * r - 4) * (N0 K d e * p_total / ofNat K r) ≤ ofNat K (d * e) :=
    le_trans hlower hR_le
  rw [mul_div_assoc, div_le_iff hr_pos] at hchain
  rw [N0_eq_de_mul_K0] at hchain
  have hLHS : ofNat K (2 * r - 4) * (ofNat K (d * e) * K0 K d e * p_total) =
      (p_total * (K0 K d e * ofNat K (2 * r - 4))) * ofNat K (d * e) := by ac_rfl
  have hRHS : ofNat K (d * e) * ofNat K r = ofNat K r * ofNat K (d * e) := by ac_rfl
  rw [hLHS, hRHS] at hchain
  have hcancel : p_total * (K0 K d e * ofNat K (2 * r - 4)) ≤ ofNat K r :=
    (mul_le_mul_right hde_pos).mp hchain
  exact (le_div_iff (mul_pos hK0_pos h2r_pos)).mpr hcancel

/-- **Theorem 2 & 3 Rank-3 Specialization**: `p_total ≤ 3 / (2 K₀)`. -/
theorem rank_three_converse_unequal {d e : Nat} (hd : 2 ≤ d) (he : 2 ≤ e)
    (p_total R_s : K)
    (hlower : ofNat K 2 * (N0 K d e * p_total / ofNat K 3) ≤ R_s)
    (hR_le : R_s ≤ ofNat K (d * e)) :
    p_total ≤ ofNat K 3 / (ofNat K 2 * K0 K d e) := by
  have h := rank_ge_three_converse_unequal (r := 3) hd he (by omega) p_total R_s hlower hR_le
  rwa [OrderedField.mul_comm (K0 K d e)] at h

/-- **Theorem 2 & 3 Rank-4 Specialization**: `p_total ≤ 1 / K₀`. -/
theorem rank_four_converse_unequal {d e : Nat} (hd : 2 ≤ d) (he : 2 ≤ e)
    (p_total R_s : K)
    (hlower : ofNat K 4 * (N0 K d e * p_total / ofNat K 4) ≤ R_s)
    (hR_le : R_s ≤ ofNat K (d * e)) :
    p_total ≤ 1 / K0 K d e := by
  have h := rank_ge_three_converse_unequal (r := 4) hd he (by omega) p_total R_s hlower hR_le
  have h4ne : ofNat K 4 ≠ (0 : K) := ne_of_gt (ofNat_pos (by omega))
  have hK0ne : K0 K d e ≠ (0 : K) := ne_of_gt (K0_pos hd he)
  have heq : ofNat K 4 / (K0 K d e * ofNat K 4) = 1 / K0 K d e := by
    rw [div_eq_div_iff (mul_ne_zero hK0ne h4ne) hK0ne, one_mul', OrderedField.mul_comm]
  rwa [heq] at h

/-! ## Section 5: Supporting-Line Expected Pure Entropy Converse (Theorems 1 & 3, eq. (14)) -/

/-- The nonnegative weight `b(D, t) = max(0, 3t - 2 - (4t - 2)/D)` from Section 6. -/
noncomputable def bWeight (K : Type) [OrderedField K] (d e : Nat) (t : K) : K :=
  open Classical in
  if (0 : K) ≤ ofNat K 3 * t - ofNat K 2 - (ofNat K 4 * t - ofNat K 2) / ofNat K (DNat d e)
  then ofNat K 3 * t - ofNat K 2 - (ofNat K 4 * t - ofNat K 2) / ofNat K (DNat d e)
  else 0

theorem bWeight_nonneg (d e : Nat) (t : K) : (0 : K) ≤ bWeight K d e t := by
  unfold bWeight
  split
  · assumption
  · exact le_refl 0

theorem bWeight_ge_raw (d e : Nat) (t : K) :
    ofNat K 3 * t - ofNat K 2 - (ofNat K 4 * t - ofNat K 2) / ofNat K (DNat d e) ≤
      bWeight K d e t := by
  unfold bWeight
  split
  · exact le_refl _
  · rename_i h
    rcases OrderedField.le_total 0 (ofNat K 3 * t - ofNat K 2 - (ofNat K 4 * t - ofNat K 2) / ofNat K (DNat d e)) with hge | hle
    · exact absurd hge h
    · exact hle

/-- **Unscored-Leaf Nonnegativity of Supporting-Line Cost (Section 6)**:
For `1/2 ≤ t ≤ 1`, `b = bWeight K d e t`, and any leaf with `p = (u - X + R) / N₀`,
`u ≥ R ≥ 0`, `X ≥ (2/D) R`, the branch cost `t u / N₀ + (1 - 2t) p + b R / N₀` is `≥ 0`. -/
theorem supporting_line_cost_nonneg {d e : Nat} (hd : 2 ≤ d) (he : 2 ≤ e)
    (t u X R p : K)
    (ht_lo : 1 / ofNat K 2 ≤ t)
    (ht_hi : t ≤ 1)
    (hR0 : 0 ≤ R)
    (huR : R ≤ u)
    (hXR : (ofNat K 2 / ofNat K (DNat d e)) * R ≤ X)
    (hp : p = (u - X + R) / N0 K d e) :
    0 ≤ t * (u / N0 K d e) + (1 - ofNat K 2 * t) * p + bWeight K d e t * (R / N0 K d e) := by
  have hN0pos : (0 : K) < N0 K d e := N0_pos hd he
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
  have h1mt : (0 : K) ≤ 1 - t := sub_nonneg.mpr ht_hi
  have h2tm1 : (0 : K) ≤ ofNat K 2 * t - 1 := by
    have h1 : (1 : K) ≤ ofNat K 2 * t := by
      have := (div_le_iff h2pos).mp ht_lo
      rwa [OrderedField.mul_comm] at this
    exact sub_nonneg.mpr h1
  rw [hp, mul_div_assoc, mul_div_assoc, mul_div_assoc, ← add_div, ← add_div]
  apply div_nonneg _ hN0pos
  -- Rewrite numerator as (1 - t) u + (2t - 1) X + (1 - 2t + b) R
  have hnum : t * u + (1 - ofNat K 2 * t) * (u - X + R) + bWeight K d e t * R =
      (1 - t) * u + (ofNat K 2 * t - 1) * X + (1 - ofNat K 2 * t + bWeight K d e t) * R := by
    have h2 : ofNat K 2 = (1 : K) + 1 := by simp [ofNat, zero_add']
    rw [h2]
    simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
      one_mul', mul_neg, neg_mul, neg_add, neg_neg]
    refine Eq.trans (b :=
      (u + -(t * u)) + (t * u + -(t * u)) +
      (t * X + t * X + -X) +
      (R + -(t * R) + -(t * R) + bWeight K d e t * R)) ?_ ?_
    · ac_rfl
    · rw [add_neg_cancel', add_zero]; ac_rfl
  rw [hnum]
  have hterm1 : (1 - t) * R ≤ (1 - t) * u := mul_le_mul_of_nonneg_left huR h1mt
  have hterm2 : (ofNat K 2 * t - 1) * ((ofNat K 2 / ofNat K (DNat d e)) * R) ≤
      (ofNat K 2 * t - 1) * X := mul_le_mul_of_nonneg_left hXR h2tm1
  have hsum : ((1 - t) + (ofNat K 2 * t - 1) * (ofNat K 2 / ofNat K (DNat d e)) +
      (1 - ofNat K 2 * t + bWeight K d e t)) * R ≤
      (1 - t) * u + (ofNat K 2 * t - 1) * X + (1 - ofNat K 2 * t + bWeight K d e t) * R := by
    have hL : ((1 - t) + (ofNat K 2 * t - 1) * (ofNat K 2 / ofNat K (DNat d e)) +
        (1 - ofNat K 2 * t + bWeight K d e t)) * R =
        (1 - t) * R + (ofNat K 2 * t - 1) * ((ofNat K 2 / ofNat K (DNat d e)) * R) +
        (1 - ofNat K 2 * t + bWeight K d e t) * R := by
      simp only [right_distrib, OrderedField.mul_assoc]
    rw [hL]
    exact add_le_add_right _ (add_le_add hterm1 hterm2)
  have hcoeff : (0 : K) ≤
      (1 - t) + (ofNat K 2 * t - 1) * (ofNat K 2 / ofNat K (DNat d e)) +
      (1 - ofNat K 2 * t + bWeight K d e t) := by
    have hraw := bWeight_ge_raw (K := K) d e t
    have hdiff : (1 - t) + (ofNat K 2 * t - 1) * (ofNat K 2 / ofNat K (DNat d e)) +
        (1 - ofNat K 2 * t + bWeight K d e t) =
        bWeight K d e t -
        (ofNat K 3 * t - ofNat K 2 - (ofNat K 4 * t - ofNat K 2) / ofNat K (DNat d e)) := by
      have h2 : ofNat K 2 = (1 : K) + 1 := by simp [ofNat, zero_add']
      have h3 : ofNat K 3 = (1 : K) + 1 + 1 := by simp [ofNat, zero_add']
      have h4 : ofNat K 4 = (1 : K) + 1 + 1 + 1 := by simp [ofNat, zero_add']
      have hmul2 : (ofNat K 2 * t - 1) * (ofNat K 2 / ofNat K (DNat d e)) =
          (ofNat K 4 * t - ofNat K 2) / ofNat K (DNat d e) := by
        rw [mul_div_assoc]
        congr 1
        rw [sub_mul, one_mul']
        have : ofNat K 2 * t * ofNat K 2 = (ofNat K 2 * ofNat K 2) * t := by ac_rfl
        rw [this, ← ofNat_mul]
      rw [hmul2, h2, h3, h4]
      simp only [OrderedField.sub_eq_add_neg, right_distrib, one_mul', neg_add, neg_neg]
      ac_rfl
    rw [hdiff]
    exact sub_nonneg.mpr hraw
  exact le_trans (mul_nonneg hcoeff hR0) hsum

/-- **Scored-Leaf Domination of Supporting-Line Cost (Section 6)**:
On any pure entangled leaf with `N₀ p s ≤ u`, `H ≤ t s + (1 - 2t)`, `p ≥ 0`, `R ≥ 0`, `t ≥ 0`,
we have `p H ≤ t u / N₀ + (1 - 2t) p + b R / N₀`. -/
theorem supporting_line_cost_dominates_scored {d e : Nat} (hd : 2 ≤ d) (he : 2 ≤ e)
    (t p s H u R : K)
    (ht0 : 0 ≤ t)
    (hp0 : 0 ≤ p)
    (hR0 : 0 ≤ R)
    (hres : N0 K d e * p * s ≤ u)
    (hH : H ≤ t * s + (1 - ofNat K 2 * t)) :
    p * H ≤ t * (u / N0 K d e) + (1 - ofNat K 2 * t) * p + bWeight K d e t * (R / N0 K d e) := by
  have hN0pos : (0 : K) < N0 K d e := N0_pos hd he
  have h1 : p * H ≤ p * (t * s + (1 - ofNat K 2 * t)) :=
    mul_le_mul_of_nonneg_left hH hp0
  have h2 : p * (t * s + (1 - ofNat K 2 * t)) = t * (p * s) + (1 - ofNat K 2 * t) * p := by
    rw [OrderedField.left_distrib]; ac_rfl
  have hps : p * s ≤ u / N0 K d e := by
    rw [le_div_iff hN0pos]
    rwa [OrderedField.mul_comm (p * s), ← OrderedField.mul_assoc]
  have h3 : t * (p * s) ≤ t * (u / N0 K d e) := mul_le_mul_of_nonneg_left hps ht0
  have hbR : (0 : K) ≤ bWeight K d e t * (R / N0 K d e) :=
    mul_nonneg (bWeight_nonneg d e t) (div_nonneg hR0 hN0pos)
  have h4 : t * (u / N0 K d e) + (1 - ofNat K 2 * t) * p ≤
      t * (u / N0 K d e) + (1 - ofNat K 2 * t) * p + bWeight K d e t * (R / N0 K d e) := by
    have := OrderedField.add_le_add_left (t * (u / N0 K d e) + (1 - ofNat K 2 * t) * p) hbR
    rwa [add_zero] at this
  rw [h2] at h1
  exact le_trans h1 (le_trans (add_le_add_right _ h3) h4)

/-- **Global Supporting-Line Yield Formula (Section 6)**:
Summing `t u / N₀ + (1 - 2t) p + b R / N₀` over an entire instrument with totals
`∑ u = (de)²`, `∑ p = 1`, `∑ R = de` gives `1 + t (de / K₀ - 2) + b / K₀`. -/
theorem supporting_line_global_sum {d e : Nat} (hd : 2 ≤ d) (he : 2 ≤ e)
    (t : K) :
    t * (ofNat K (d * e * (d * e)) / N0 K d e) + (1 - ofNat K 2 * t) * 1 +
      bWeight K d e t * (ofNat K (d * e) / N0 K d e) =
    1 + t * (ofNat K (d * e) / K0 K d e - ofNat K 2) + bWeight K d e t / K0 K d e := by
  have hdene : ofNat K (d * e) ≠ (0 : K) := ne_of_gt (ofNat_pos (Nat.mul_pos (by omega) (by omega)))
  have hK0ne : K0 K d e ≠ (0 : K) := ne_of_gt (K0_pos hd he)
  have hu : ofNat K (d * e * (d * e)) / N0 K d e = ofNat K (d * e) / K0 K d e := by
    rw [ofNat_mul, N0_eq_de_mul_K0, div_eq_div_iff (mul_ne_zero hdene hK0ne) hK0ne]; ac_rfl
  have hR : ofNat K (d * e) / N0 K d e = 1 / K0 K d e := by
    rw [N0_eq_de_mul_K0, div_eq_div_iff (mul_ne_zero hdene hK0ne) hK0ne, one_mul', OrderedField.mul_comm]
  rw [hu, hR, mul_one, mul_div_assoc (bWeight K d e t), mul_one, mul_sub]
  simp only [OrderedField.sub_eq_add_neg]; ac_rfl

/-- **Theorem 1 & Theorem 3 `(3, 3)` Yield Specialization**:
At `d = e = 3`, for any `t` with `1/2 ≤ t ≤ 4/5` (in particular `t = log₂(3/2)`),
`bWeight 3 3 t = 0` and the global bound equals `1 + t / 4`. -/
theorem yield_bound_3_3 (t : K) (ht : t ≤ ofNat K 4 / ofNat K 5) :
    bWeight K 3 3 t = 0 ∧
    1 + t * (ofNat K (3 * 3) / K0 K 3 3 - ofNat K 2) + bWeight K 3 3 t / K0 K 3 3 =
      1 + t / ofNat K 4 := by
  have h3pos : (0 : K) < ofNat K 3 := ofNat_pos (by omega)
  have h4pos : (0 : K) < ofNat K 4 := ofNat_pos (by omega)
  have h5pos : (0 : K) < ofNat K 5 := ofNat_pos (by omega)
  have h3ne : ofNat K 3 ≠ (0 : K) := ne_of_gt h3pos
  have h4ne : ofNat K 4 ≠ (0 : K) := ne_of_gt h4pos
  have hraw : ofNat K 3 * t - ofNat K 2 - (ofNat K 4 * t - ofNat K 2) / ofNat K 3 =
      (ofNat K 5 * t - ofNat K 4) / ofNat K 3 := by
    rw [eq_div_iff h3ne, sub_mul, div_mul_cancel h3ne, sub_mul]
    have h9 : ofNat K 3 * t * ofNat K 3 = ofNat K 9 * t := by
      have : ofNat K 3 * t * ofNat K 3 = (ofNat K 3 * ofNat K 3) * t := by ac_rfl
      rw [this, ← ofNat_mul]
    have h6 : ofNat K 2 * ofNat K 3 = ofNat K 6 := (ofNat_mul 2 3).symm
    rw [h9, h6]
    have h54 : ofNat K 9 = ofNat K 5 + ofNat K 4 := ofNat_add 5 4
    have h42 : ofNat K 6 = ofNat K 4 + ofNat K 2 := ofNat_add 4 2
    rw [h54, h42, right_distrib]
    simp only [OrderedField.sub_eq_add_neg, neg_add, neg_neg]
    refine Eq.trans (b :=
      (ofNat K 5 * t + -(ofNat K 4)) +
      (ofNat K 4 * t + -(ofNat K 4 * t)) +
      (ofNat K 2 + -(ofNat K 2))) ?_ ?_
    · ac_rfl
    · rw [add_neg_cancel', add_neg_cancel', add_zero, add_zero]
  have hb0 : bWeight K 3 3 t = 0 := by
    unfold bWeight
    open Classical in
    change (if (0 : K) ≤ ofNat K 3 * t - ofNat K 2 - (ofNat K 4 * t - ofNat K 2) / ofNat K 3 then _ else 0) = 0
    rw [hraw]
    have h5t : ofNat K 5 * t ≤ ofNat K 4 := by
      have := (le_div_iff h5pos).mp ht
      rwa [OrderedField.mul_comm] at this
    have hle0 : (ofNat K 5 * t - ofNat K 4) / ofNat K 3 ≤ 0 := by
      rw [div_le_iff h3pos, zero_mul]
      have := sub_nonneg.mpr h5t
      have hneg := neg_le_neg this
      rw [neg_zero] at hneg
      have heq : -(ofNat K 4 - ofNat K 5 * t) = ofNat K 5 * t - ofNat K 4 := by
        simp only [OrderedField.sub_eq_add_neg, neg_add, neg_neg]; ac_rfl
      rwa [heq] at hneg
    split
    · rename_i hge0
      have h0 : (ofNat K 5 * t - ofNat K 4) / ofNat K 3 = 0 := le_antisymm hle0 hge0
      change ofNat K 3 * t - ofNat K 2 - (ofNat K 4 * t - ofNat K 2) / ofNat K 3 = 0
      rw [hraw]; exact h0
    · rfl
  refine ⟨hb0, ?_⟩
  rw [hb0, zero_div, add_zero]
  have hK0 : K0 K 3 3 = ofNat K 4 := rfl
  rw [hK0]
  have hfrac : ofNat K (3 * 3) / ofNat K 4 - ofNat K 2 = 1 / ofNat K 4 := by
    rw [eq_div_iff h4ne, sub_mul, div_mul_cancel h4ne, ← ofNat_mul]
    have h9 : ofNat K 9 = ofNat K 1 + ofNat K 8 := ofNat_add 1 8
    rw [show (3 * 3 : Nat) = 9 from rfl, show (2 * 4 : Nat) = 8 from rfl, h9, add_sub_cancel]
    exact ofNat_one
  rw [hfrac, mul_div_assoc, mul_one]

/-- **Theorem 3 `{3, 4}` Yield Specialization**:
At `(3, 4)` (or symmetrically `(4, 3)`), choosing `t = 3/5` gives `bWeight = 0` and
global bound `= 1`. -/
theorem yield_bound_3_4 :
    bWeight K 3 4 (ofNat K 3 / ofNat K 5) = 0 ∧
    1 + (ofNat K 3 / ofNat K 5) * (ofNat K (3 * 4) / K0 K 3 4 - ofNat K 2) +
      bWeight K 3 4 (ofNat K 3 / ofNat K 5) / K0 K 3 4 = 1 := by
  have h3pos : (0 : K) < ofNat K 3 := ofNat_pos (by omega)
  have h5pos : (0 : K) < ofNat K 5 := ofNat_pos (by omega)
  have h15pos : (0 : K) < ofNat K 15 := ofNat_pos (by omega)
  have h6ne : ofNat K 6 ≠ (0 : K) := ne_of_gt (ofNat_pos (by omega))
  have h3ne : ofNat K 3 ≠ (0 : K) := ne_of_gt h3pos
  have h5ne : ofNat K 5 ≠ (0 : K) := ne_of_gt h5pos
  have hb0 : bWeight K 3 4 (ofNat K 3 / ofNat K 5) = 0 := by
    unfold bWeight
    open Classical in
    change (if (0 : K) ≤ ofNat K 3 * (ofNat K 3 / ofNat K 5) - ofNat K 2 -
        (ofNat K 4 * (ofNat K 3 / ofNat K 5) - ofNat K 2) / ofNat K 3 then _ else 0) = 0
    have hmul : (ofNat K 3 * (ofNat K 3 / ofNat K 5) - ofNat K 2 -
        (ofNat K 4 * (ofNat K 3 / ofNat K 5) - ofNat K 2) / ofNat K 3) * ofNat K 15 < 0 * ofNat K 15 := by
      have h15 : ofNat K 15 = ofNat K 5 * ofNat K 3 := ofNat_mul 5 3
      rw [zero_mul, sub_mul, sub_mul]
      have t1 : ofNat K 3 * (ofNat K 3 / ofNat K 5) * ofNat K 15 = ofNat K 27 := by
        rw [h15, mul_div_assoc, div_mul_eq_mul_div,
          show ofNat K 3 * ofNat K 3 * (ofNat K 5 * ofNat K 3) = (ofNat K 3 * ofNat K 3 * ofNat K 3) * ofNat K 5 by ac_rfl,
          mul_div_cancel h5ne, ← ofNat_mul, ← ofNat_mul]
      have t2 : ofNat K 2 * ofNat K 15 = ofNat K 30 := (ofNat_mul 2 15).symm
      have t3 : (ofNat K 4 * (ofNat K 3 / ofNat K 5) - ofNat K 2) / ofNat K 3 * ofNat K 15 = ofNat K 2 := by
        rw [h15, div_mul_eq_mul_div,
          show (ofNat K 4 * (ofNat K 3 / ofNat K 5) - ofNat K 2) * (ofNat K 5 * ofNat K 3) =
            ((ofNat K 4 * (ofNat K 3 / ofNat K 5) - ofNat K 2) * ofNat K 5) * ofNat K 3 by ac_rfl,
          mul_div_cancel h3ne, sub_mul, mul_div_assoc, div_mul_cancel h5ne, ← ofNat_mul, ← ofNat_mul]
        have h12 : ofNat K 12 = ofNat K 2 + ofNat K 10 := by rw [← ofNat_add]
        rw [show (4 * 3 : Nat) = 12 from rfl, show (2 * 5 : Nat) = 10 from rfl, h12, add_sub_cancel]
      rw [t1, t2, t3]
      have hsub : ofNat K 27 - ofNat K 30 - ofNat K 2 < 0 := by
        have hlt : ofNat K 27 < ofNat K 32 := ofNat_lt_ofNat (by omega)
        have h32 : ofNat K 32 = ofNat K 30 + ofNat K 2 := by rw [← ofNat_add]
        rw [h32] at hlt
        have hpos : (0 : K) < (ofNat K 30 + ofNat K 2) - ofNat K 27 := sub_pos.mpr hlt
        have hneg := neg_lt_neg hpos
        rw [neg_zero] at hneg
        have heq : -((ofNat K 30 + ofNat K 2) - ofNat K 27) = ofNat K 27 - ofNat K 30 - ofNat K 2 := by
          simp only [OrderedField.sub_eq_add_neg, neg_add, neg_neg]; ac_rfl
        rwa [heq] at hneg
      exact hsub
    have hneg := (mul_lt_mul_right h15pos).mp hmul
    split
    · rename_i hge; exact absurd (lt_of_le_of_lt hge hneg) (lt_irrefl 0)
    · rfl
  refine ⟨hb0, ?_⟩
  rw [hb0, zero_div, add_zero]
  have hK0 : K0 K 3 4 = ofNat K 6 := rfl
  rw [hK0]
  have h12 : ofNat K (3 * 4) / ofNat K 6 = ofNat K 2 := by
    rw [div_eq_iff h6ne, ← ofNat_mul]
  rw [h12, sub_self, mul_zero, add_zero]

/-- **Theorem 3 `{3, 5}` Yield Specialization**:
At `(3, 5)` (or symmetrically `(5, 3)`), choosing `t = 4/5` gives `bWeight = 0` and
global bound `= 9/10`. -/
theorem yield_bound_3_5 :
    bWeight K 3 5 (ofNat K 4 / ofNat K 5) = 0 ∧
    1 + (ofNat K 4 / ofNat K 5) * (ofNat K (3 * 5) / K0 K 3 5 - ofNat K 2) +
      bWeight K 3 5 (ofNat K 4 / ofNat K 5) / K0 K 3 5 = ofNat K 9 / ofNat K 10 := by
  have h3ne : ofNat K 3 ≠ (0 : K) := ne_of_gt (ofNat_pos (by omega))
  have h5ne : ofNat K 5 ≠ (0 : K) := ne_of_gt (ofNat_pos (by omega))
  have h8ne : ofNat K 8 ≠ (0 : K) := ne_of_gt (ofNat_pos (by omega))
  have h10ne : ofNat K 10 ≠ (0 : K) := ne_of_gt (ofNat_pos (by omega))
  have h15ne : ofNat K 15 ≠ (0 : K) := ne_of_gt (ofNat_pos (by omega))
  have hb0 : bWeight K 3 5 (ofNat K 4 / ofNat K 5) = 0 := by
    unfold bWeight
    open Classical in
    change (if (0 : K) ≤ ofNat K 3 * (ofNat K 4 / ofNat K 5) - ofNat K 2 -
        (ofNat K 4 * (ofNat K 4 / ofNat K 5) - ofNat K 2) / ofNat K 3 then _ else 0) = 0
    have hzero : ofNat K 3 * (ofNat K 4 / ofNat K 5) - ofNat K 2 -
        (ofNat K 4 * (ofNat K 4 / ofNat K 5) - ofNat K 2) / ofNat K 3 = 0 := by
      have hmul : (ofNat K 3 * (ofNat K 4 / ofNat K 5) - ofNat K 2 -
          (ofNat K 4 * (ofNat K 4 / ofNat K 5) - ofNat K 2) / ofNat K 3) * ofNat K 15 = 0 := by
        have h15 : ofNat K 15 = ofNat K 5 * ofNat K 3 := ofNat_mul 5 3
        rw [sub_mul, sub_mul]
        have t1 : ofNat K 3 * (ofNat K 4 / ofNat K 5) * ofNat K 15 = ofNat K 36 := by
          rw [h15, mul_div_assoc, div_mul_eq_mul_div,
            show ofNat K 3 * ofNat K 4 * (ofNat K 5 * ofNat K 3) = (ofNat K 3 * ofNat K 4 * ofNat K 3) * ofNat K 5 by ac_rfl,
            mul_div_cancel h5ne, ← ofNat_mul, ← ofNat_mul]
        have t2 : ofNat K 2 * ofNat K 15 = ofNat K 30 := (ofNat_mul 2 15).symm
        have t3 : (ofNat K 4 * (ofNat K 4 / ofNat K 5) - ofNat K 2) / ofNat K 3 * ofNat K 15 = ofNat K 6 := by
          rw [h15, div_mul_eq_mul_div,
            show (ofNat K 4 * (ofNat K 4 / ofNat K 5) - ofNat K 2) * (ofNat K 5 * ofNat K 3) =
              ((ofNat K 4 * (ofNat K 4 / ofNat K 5) - ofNat K 2) * ofNat K 5) * ofNat K 3 by ac_rfl,
            mul_div_cancel h3ne, sub_mul, mul_div_assoc, div_mul_cancel h5ne, ← ofNat_mul, ← ofNat_mul]
          have h16 : ofNat K 16 = ofNat K 6 + ofNat K 10 := by rw [← ofNat_add]
          rw [show (4 * 4 : Nat) = 16 from rfl, show (2 * 5 : Nat) = 10 from rfl, h16, add_sub_cancel]
        rw [t1, t2, t3]
        have h36 : ofNat K 36 = ofNat K 6 + ofNat K 30 := by rw [← ofNat_add]
        rw [h36, add_sub_cancel, sub_self]
      rcases mul_eq_zero_iff.mp hmul with h | h
      · exact h
      · exact absurd h h15ne
    split
    · exact hzero
    · rfl
  refine ⟨hb0, ?_⟩
  rw [hb0, zero_div, add_zero]
  have hK0 : K0 K 3 5 = ofNat K 8 := rfl
  rw [hK0]
  rw [eq_div_iff h10ne, right_distrib, one_mul']
  have hmul : (ofNat K 4 / ofNat K 5) * (ofNat K (3 * 5) / ofNat K 8 - ofNat K 2) * ofNat K 10 = -(1 : K) := by
    have h40 : ofNat K 4 / ofNat K 5 * ofNat K 10 = ofNat K 8 := by
      rw [div_mul_eq_mul_div, ← ofNat_mul, div_eq_iff h5ne, ← ofNat_mul]
    have hre : ofNat K 4 / ofNat K 5 * (ofNat K (3 * 5) / ofNat K 8 - ofNat K 2) * ofNat K 10 =
        (ofNat K 4 / ofNat K 5 * ofNat K 10) * (ofNat K (3 * 5) / ofNat K 8 - ofNat K 2) := by ac_rfl
    rw [hre, h40, mul_sub, OrderedField.mul_comm (ofNat K 8) (ofNat K (3 * 5) / ofNat K 8),
      div_mul_cancel h8ne, ← ofNat_mul]
    have h16 : ofNat K (8 * 2) = ofNat K 15 + 1 := by rw [← ofNat_one, ← ofNat_add]
    rw [show (3 * 5 : Nat) = 15 from rfl, h16]
    simp only [OrderedField.sub_eq_add_neg, neg_add]
    refine Eq.trans (b := -1 + (ofNat K 15 + -(ofNat K 15))) ?_ ?_
    · ac_rfl
    · rw [add_neg_cancel', add_zero]
  rw [hmul]
  have h10 : ofNat K 10 = ofNat K 9 + 1 := by rw [← ofNat_one, ← ofNat_add]
  rw [h10, OrderedField.add_assoc, add_neg_cancel', add_zero]

/-- **Theorem 1 & Theorem 3 General `B` Specialization (`t = 1`)**:
For all `d, e ≥ 3`, setting `t = 1` gives `bWeight = v` and global bound `= BParam K d e`. -/
theorem yield_bound_general_B {d e : Nat} (hd : 3 ≤ d) (he : 3 ≤ e) :
    bWeight K d e 1 = vParam K d e ∧
    1 + 1 * (ofNat K (d * e) / K0 K d e - ofNat K 2) + bWeight K d e 1 / K0 K d e =
      BParam K d e := by
  have hDpos : (0 : K) < ofNat K (DNat d e) := ofNat_pos (by unfold DNat; omega)
  have hDne : ofNat K (DNat d e) ≠ 0 := ne_of_gt hDpos
  have hK0ne : K0 K d e ≠ 0 := ne_of_gt (K0_pos (by omega) (by omega))
  have hraw : ofNat K 3 * (1 : K) - ofNat K 2 -
      (ofNat K 4 * (1 : K) - ofNat K 2) / ofNat K (DNat d e) = vParam K d e := by
    unfold vParam
    rw [mul_one, mul_one]
    have h32 : ofNat K 3 - ofNat K 2 = (1 : K) := by
      have : ofNat K 3 = ofNat K 1 + ofNat K 2 := ofNat_add 1 2
      rw [this, add_sub_cancel, ofNat_one]
    have h42 : ofNat K 4 - ofNat K 2 = ofNat K 2 := by
      have : ofNat K 4 = ofNat K 2 + ofNat K 2 := ofNat_add 2 2
      rw [this, add_sub_cancel]
    rw [h32, h42]
  have hb : bWeight K d e 1 = vParam K d e := by
    unfold bWeight
    rw [hraw]
    split
    · rfl
    · rename_i h; exact absurd (vParam_nonneg (by omega) (by omega)) h
  refine ⟨hb, ?_⟩
  rw [hb, one_mul']
  unfold BParam vParam
  rw [eq_div_iff hK0ne]
  simp only [right_distrib, OrderedField.sub_eq_add_neg, neg_mul]
  rw [div_mul_cancel hK0ne, div_mul_cancel hK0ne, one_mul']
  have hK0_id : ofNat K (d * e) + -(ofNat K 2 * K0 K d e) + K0 K d e + 1 = ofNat K (d + e) := by
    unfold K0 K0Nat
    have hnat : d * e + 1 = (d + e) + (d - 1) * (e - 1) := by
      cases d with
      | zero => omega
      | succ d' =>
        cases e with
        | zero => omega
        | succ e' =>
          simp [Nat.add_mul, Nat.mul_add]; omega
    have h2 : ofNat K 2 * ofNat K ((d - 1) * (e - 1)) =
        ofNat K ((d - 1) * (e - 1)) + ofNat K ((d - 1) * (e - 1)) := by
      simp [ofNat, zero_add', right_distrib, one_mul']
    rw [h2, neg_add]
    have hde1 : ofNat K (d * e) + 1 = ofNat K (d + e) + ofNat K ((d - 1) * (e - 1)) := by
      rw [← ofNat_one, ← ofNat_add, hnat, ofNat_add]
    refine Eq.trans (b :=
      (ofNat K (d * e) + 1) + -(ofNat K ((d - 1) * (e - 1))) +
      (ofNat K ((d - 1) * (e - 1)) + -(ofNat K ((d - 1) * (e - 1))))) ?_ ?_
    · ac_rfl
    · rw [hde1, add_neg_cancel', add_zero]
      have hre : ofNat K (d + e) + ofNat K ((d - 1) * (e - 1)) + -(ofNat K ((d - 1) * (e - 1))) =
          ofNat K (d + e) + (ofNat K ((d - 1) * (e - 1)) + -(ofNat K ((d - 1) * (e - 1)))) := by ac_rfl
      rw [hre, add_neg_cancel', add_zero]
  refine Eq.trans (b :=
    (ofNat K (d * e) + -(ofNat K 2 * K0 K d e) + K0 K d e + 1) +
    -(ofNat K 2 / ofNat K (DNat d e))) ?_ ?_
  · ac_rfl
  · rw [hK0_id]

/-! ## Section 6: Strict Superadditivity (Theorems 1 & 3) -/

/-- **Strict Superadditivity of `B` over `1/(d-1) + 1/(e-1)` (Theorem 3)**:
For all `d, e ≥ 3`, `B - (1/(d-1) + 1/(e-1)) = (2 - 2/D) / K₀ > 0`. -/
theorem strict_superadditivity_B {d e : Nat} (hd : 3 ≤ d) (he : 3 ≤ e) :
    1 / ofNat K (d - 1) + 1 / ofNat K (e - 1) < BParam K d e := by
  have hK0pos : (0 : K) < K0 K d e := K0_pos (by omega) (by omega)
  have hK0ne : K0 K d e ≠ 0 := ne_of_gt hK0pos
  have hdm1ne : ofNat K (d - 1) ≠ (0 : K) := ne_of_gt (ofNat_pos (by omega))
  have hem1ne : ofNat K (e - 1) ≠ (0 : K) := ne_of_gt (ofNat_pos (by omega))
  have hDpos : (0 : K) < ofNat K (DNat d e) := ofNat_pos (by unfold DNat; omega)
  have hsum : 1 / ofNat K (d - 1) + 1 / ofNat K (e - 1) =
      ofNat K (d + e - 2) / K0 K d e := by
    unfold K0 K0Nat
    rw [ofNat_mul, div_add_div _ _ _ _ hdm1ne hem1ne, one_mul', one_mul', ← ofNat_add]
    congr 2; omega
  rw [hsum]
  unfold BParam
  have hdiff : (ofNat K (d + e) - ofNat K 2 / ofNat K (DNat d e)) - ofNat K (d + e - 2) =
      ofNat K 2 - ofNat K 2 / ofNat K (DNat d e) := by
    have hnat : ofNat K (d + e) = ofNat K (d + e - 2) + ofNat K 2 := by
      rw [← ofNat_add]; congr 1; omega
    rw [hnat]
    simp only [OrderedField.sub_eq_add_neg]
    refine Eq.trans (b :=
      (ofNat K 2 + -(ofNat K 2 / ofNat K (DNat d e))) +
      (ofNat K (d + e - 2) + -(ofNat K (d + e - 2)))) ?_ ?_
    · ac_rfl
    · rw [add_neg_cancel', add_zero]
  have hpos_num : (0 : K) < ofNat K 2 - ofNat K 2 / ofNat K (DNat d e) := by
    have h1 : ofNat K 2 / ofNat K (DNat d e) < ofNat K 2 := by
      have hDgt1 : (1 : K) < ofNat K (DNat d e) := by
        rw [← ofNat_one]; exact ofNat_lt_ofNat (by unfold DNat; omega)
      have hmul : ofNat K 2 / ofNat K (DNat d e) * ofNat K (DNat d e) <
          ofNat K 2 * ofNat K (DNat d e) := by
        rw [div_mul_cancel (ne_of_gt hDpos)]
        have := mul_lt_mul_of_pos_left hDgt1 (ofNat_pos (K := K) (n := 2) (by omega))
        rwa [mul_one] at this
      exact (mul_lt_mul_right hDpos).mp hmul
    exact sub_pos.mpr h1
  have hlt : ofNat K (d + e - 2) < ofNat K (d + e) - ofNat K 2 / ofNat K (DNat d e) :=
    sub_pos.mp (hdiff ▸ hpos_num)
  have hmul := mul_lt_mul_of_pos_right hlt (inv_pos hK0pos)
  rwa [← div_eq_mul_inv, ← div_eq_mul_inv] at hmul

/-- **Strict Superadditivity in Equal Dimensions (`d ≥ 3`, Theorem 1)**:
`2 / (d - 1) < P_B(d) = 2(d + 1) / (d (d - 1))`. -/
theorem strict_superadditivity_equal {d : Nat} (hd : 3 ≤ d) :
    ofNat K 2 / ofNat K (d - 1) < PB K d := by
  have h := strict_superadditivity_B (K := K) hd hd
  rw [BParam_eq_PB hd] at h
  have h2 : (1 : K) / ofNat K (d - 1) + 1 / ofNat K (d - 1) = ofNat K 2 / ofNat K (d - 1) := by
    rw [← add_div]
    have : (1 : K) + 1 = ofNat K 2 := by simp [ofNat, zero_add']
    rw [this]
  rwa [h2] at h

/-- **Strict Superadditivity at `(3, 3)`**: for any `t > 0`, `2 / (3 - 1) = 1 < 1 + t / 4`. -/
theorem strict_superadditivity_3_3 (t : K) (ht : 0 < t) :
    1 / ofNat K (3 - 1) + 1 / ofNat K (3 - 1) < 1 + t / ofNat K 4 := by
  have h2ne : ofNat K 2 ≠ (0 : K) := ne_of_gt (ofNat_pos (by omega))
  have h1 : (1 : K) / ofNat K (3 - 1) + 1 / ofNat K (3 - 1) = 1 := by
    rw [show (3 - 1 : Nat) = 2 from rfl, ← add_div]
    have : (1 : K) + 1 = ofNat K 2 := by simp [ofNat, zero_add']
    rw [this, div_self h2ne]
  rw [h1]
  have hpos : (0 : K) < t / ofNat K 4 := div_pos ht (ofNat_pos (by omega))
  have := OrderedField.add_lt_add_left (1 : K) hpos
  rwa [add_zero] at this

/-- **Strict Superadditivity at `{3, 4}`**: `1/2 + 1/3 < 1`. -/
theorem strict_superadditivity_3_4 :
    (1 : K) / ofNat K (3 - 1) + 1 / ofNat K (4 - 1) < 1 := by
  have h2ne : ofNat K 2 ≠ (0 : K) := ne_of_gt (ofNat_pos (by omega))
  have h3ne : ofNat K 3 ≠ (0 : K) := ne_of_gt (ofNat_pos (by omega))
  have h6pos : (0 : K) < ofNat K 6 := ofNat_pos (by omega)
  rw [show (3 - 1 : Nat) = 2 from rfl, show (4 - 1 : Nat) = 3 from rfl,
      div_add_div _ _ _ _ h2ne h3ne, one_mul', one_mul', ← ofNat_add, ← ofNat_mul]
  have h56 : ofNat K 5 < ofNat K 6 := ofNat_lt_ofNat (by omega)
  have hmul : ofNat K 5 / ofNat K 6 * ofNat K 6 < 1 * ofNat K 6 := by
    rw [div_mul_cancel (ne_of_gt h6pos), one_mul']; exact h56
  exact (mul_lt_mul_right h6pos).mp hmul

/-- **Strict Superadditivity at `{3, 5}`**: `1/2 + 1/4 < 9/10`. -/
theorem strict_superadditivity_3_5 :
    (1 : K) / ofNat K (3 - 1) + 1 / ofNat K (5 - 1) < ofNat K 9 / ofNat K 10 := by
  have h2ne : ofNat K 2 ≠ (0 : K) := ne_of_gt (ofNat_pos (by omega))
  have h4ne : ofNat K 4 ≠ (0 : K) := ne_of_gt (ofNat_pos (by omega))
  have h8pos : (0 : K) < ofNat K 8 := ofNat_pos (by omega)
  have h10pos : (0 : K) < ofNat K 10 := ofNat_pos (by omega)
  rw [show (3 - 1 : Nat) = 2 from rfl, show (5 - 1 : Nat) = 4 from rfl,
      div_add_div _ _ _ _ h2ne h4ne, one_mul', one_mul', ← ofNat_add, ← ofNat_mul]
  have h60 : ofNat K 6 * ofNat K 10 < ofNat K 9 * ofNat K 8 := by
    rw [← ofNat_mul, ← ofNat_mul]; exact ofNat_lt_ofNat (by omega)
  have h1 : ofNat K 6 / ofNat K 8 * ofNat K 8 * ofNat K 10 <
      ofNat K 9 / ofNat K 10 * ofNat K 8 * ofNat K 10 := by
    rw [div_mul_cancel (ne_of_gt h8pos)]
    have hR : ofNat K 9 / ofNat K 10 * ofNat K 8 * ofNat K 10 =
        ofNat K 9 / ofNat K 10 * ofNat K 10 * ofNat K 8 := by ac_rfl
    rw [hR, div_mul_cancel (ne_of_gt h10pos)]
    exact h60
  exact (mul_lt_mul_right h8pos).mp ((mul_lt_mul_right h10pos).mp h1)

/-! ## Section 7: One Input of Dimension Two (`d = 2, e ≥ 3`) -/

/-- **Section 7 (`d = 2, e ≥ 3`) Expected Pure Entropy Converse**:
With `N₀ = 2 e (e - 1)`, if every pure leaf satisfies `p_k H_k ≤ p_k + R_k / N₀`,
`∑ p_k ≤ 1`, and `∑ R_k ≤ 2 e`, then `∑ p_k H_k ≤ 1 + 1 / (e - 1)`. -/
theorem yield_converse_d2_e {e n : Nat} (he : 3 ≤ e)
    (p H R : Fin n → K)
    (hleaf : ∀ k, p k * H k ≤ p k + R k / N0 K 2 e)
    (hp_sum : fsum n p ≤ 1)
    (hR_sum : fsum n R ≤ ofNat K (2 * e)) :
    fsum n (fun k => p k * H k) ≤ 1 + 1 / ofNat K (e - 1) := by
  have hN0pos : (0 : K) < N0 K 2 e := N0_pos (by omega) (by omega)
  have h1 : fsum n (fun k => p k * H k) ≤ fsum n (fun k => p k + R k / N0 K 2 e) :=
    fsum_le_fsum hleaf
  rw [fsum_add] at h1
  have hRdiv : fsum n (fun k => R k / N0 K 2 e) = fsum n R / N0 K 2 e := by
    have hlin : fsum n (fun k => R k / N0 K 2 e) =
        (1 / N0 K 2 e) * fsum n R := by
      rw [← fsum_mul_left]
      apply fsum_congr; intro k
      rw [div_mul_eq_mul_div, one_mul']
    rw [hlin, div_mul_eq_mul_div, one_mul']
  rw [hRdiv] at h1
  have hRle : fsum n R / N0 K 2 e ≤ ofNat K (2 * e) / N0 K 2 e :=
    div_le_div_of_nonneg_right hR_sum hN0pos
  have hval : ofNat K (2 * e) / N0 K 2 e = 1 / ofNat K (e - 1) := by
    rw [N0_eq_de_mul_K0]
    have hK0 : K0 K 2 e = ofNat K (e - 1) := by
      unfold K0 K0Nat; simp
    rw [hK0]
    have h2ene : ofNat K (2 * e) ≠ (0 : K) := ne_of_gt (ofNat_pos (by omega))
    have hem1ne : ofNat K (e - 1) ≠ (0 : K) := ne_of_gt (ofNat_pos (by omega))
    rw [div_eq_div_iff (mul_ne_zero h2ene hem1ne) hem1ne, one_mul', OrderedField.mul_comm]
  rw [hval] at hRle
  exact le_trans h1 (add_le_add hp_sum hRle)

/-! ## Section 8: One-Way LOCC Arbitrary-Copy Proposition -/

/-- **Section 8 Proposition (One-Way LOCC Arbitrary-Copy Monogamy Bound)**:
Given a `(d - 1)`-symmetric extension of `α_d^{⊗ n}` where all `d - 1` Bob marginals
succeed with equal probability `p` and pairwise-exclusive success flags imply
`∑_{j=1}^{d-1} p_j ≤ 1`, we have `(d - 1) p ≤ 1`, i.e., `p ≤ 1 / (d - 1)`. -/
theorem one_way_locc_monogamy_bound {d : Nat} (hd : 2 ≤ d) (p : K)
    (p_marg : Fin (d - 1) → K)
    (hsym : ∀ j, p_marg j = p)
    (hexcl : fsum (d - 1) p_marg ≤ 1) :
    p ≤ 1 / ofNat K (d - 1) := by
  have hdm1pos : (0 : K) < ofNat K (d - 1) := ofNat_pos (by omega)
  have hsum : fsum (d - 1) p_marg = ofNat K (d - 1) * p := by
    have : fsum (d - 1) p_marg = fsum (d - 1) (fun _ => p) := fsum_congr hsym
    rw [this, fsum_const]
  rw [hsum, OrderedField.mul_comm] at hexcl
  exact (le_div_iff hdm1pos).mpr hexcl

end ConverseBounds

end AntisymTwoCopySep
