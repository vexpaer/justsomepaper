import TwoQubitREE.RatBasic

/-!
# Modular Density, Characteristic Function φ(u) = u / sinh u, and Strictly Totally Positive Kernels

Formalizes the modular covariance kernel infrastructure shared across all three manuscripts of
`papers/two-qubit-ree-additivity/`:
- `paper.tex` Eq. (2)–(3): modular density `β(t) = π/(2+2 cosh πt)`, Fourier transform `φ(u) = u/sinh u`,
  divided-difference factor `m(u) = sinh(u)/u = 1/φ(u)`, Euler-product strict positive covariance
  `K_c(a, b) > 0`, positive variance `(1 + φ(2a))/2 - φ(a)^2 > 0`, and positive cross-covariance
  of finite sums of centered cosines.
- `mixed-products.tex` §1: cosine and sine covariance kernels `K_c`, `K_s`, positivity `K_s(a, b) > 0`,
  exact Cauchy determinant identity & strict positivity, Schur complement identity for the centered
  kernel `H(x,y) - H(x,0)H(0,y)`, and full-column-rank non-orthogonality for 2×2 systems.

Zero Mathlib, zero external dependencies, standard Lean 4 axioms only.
-/

namespace TwoQubitREE

open OrderedField

section OrderedFieldHelpers

variable {K : Type} [OrderedField K]

theorem add_pos_of_pos {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by
  have h1 : 0 + b < a + b := add_lt_add_right b ha
  rw [zero_add'] at h1
  exact lt_trans hb h1

theorem add_pos_of_nonneg_of_pos {a b : K} (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b := by
  have h1 : 0 + b ≤ a + b := add_le_add_right b ha
  rw [zero_add'] at h1
  exact lt_of_lt_of_le hb h1

theorem add_pos_of_pos_of_nonneg {a b : K} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  rw [add_comm]; exact add_pos_of_nonneg_of_pos hb ha

theorem eq_of_mul_eq_mul_right {a b c : K} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  have h1 : (a * c) * inv c = (b * c) * inv c := congrArg (· * inv c) h
  rw [mul_assoc, mul_assoc, mul_inv_cancel' hc, mul_one, mul_one] at h1
  exact h1

theorem lt_trichotomy (a b : K) : a < b ∨ a = b ∨ b < a := by
  rcases le_total a b with hab | hba
  · rcases le_total b a with hba' | hna
    · exact Or.inr (Or.inl (le_antisymm hab hba'))
    · by_cases heq : a = b
      · exact Or.inr (Or.inl heq)
      · exact Or.inl (lt_of_not_le (fun hba'' => heq (le_antisymm hab hba'')))
  · by_cases heq : a = b
    · exact Or.inr (Or.inl heq)
    · exact Or.inr (Or.inr (lt_of_not_le (fun hab'' => heq (le_antisymm hab'' hba))))

theorem mul_lt_one_of_pos {a b : K} (_ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1) :
    a * b < 1 := by
  have h1 : a * b < 1 * b := mul_lt_mul_of_pos_right ha1 hb
  rw [one_mul'] at h1
  exact lt_trans h1 hb1

theorem mul_lt_one_of_nonneg {a b : K} (_ha : 0 ≤ a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1) :
    a * b < 1 := by
  have h1 : a * b < 1 * b := mul_lt_mul_of_pos_right ha1 hb
  rw [one_mul'] at h1
  exact lt_trans h1 hb1

end OrderedFieldHelpers

/-- Ordered field equipped with modular logarithm and characteristic function `φ(u) = u / sinh u`.
    This is a pure algebraic/analytic interface structure (not Lean axioms). -/
structure ModularField (K : Type) [OrderedField K] where
  log : K → K
  sinh : K → K
  cosh : K → K
  phi : K → K
  log_one : log 1 = 0
  log_mul : ∀ {x y : K}, 0 < x → 0 < y → log (x * y) = log x + log y
  log_div : ∀ {x y : K}, 0 < x → 0 < y → log (x / y) = log x - log y
  log_strictMono : ∀ {x y : K}, 0 < x → x < y → log x < log y
  phi_zero : phi 0 = 1
  phi_even : ∀ u : K, phi (-u) = phi u
  phi_pos : ∀ u : K, 0 < phi u
  phi_lt_one : ∀ {u : K}, 0 < u → phi u < 1
  phi_strictAnti : ∀ {a b : K}, 0 ≤ a → a < b → phi b < phi a
  sinh_pos : ∀ {u : K}, 0 < u → 0 < sinh u
  cosh_gt_one : ∀ {u : K}, 0 < u → 1 < cosh u
  phi_eq_div_sinh : ∀ {u : K}, u ≠ 0 → phi u = u / sinh u

namespace ModularField

variable {K : Type} [OrderedField K] (M : ModularField K)

/-- Divided-difference multiplier `m(u) = sinh(u)/u = 1/φ(u)` (extended by 1 at 0). -/
def mulFactor (u : K) : K := 1 / M.phi u

theorem mulFactor_zero : M.mulFactor 0 = 1 := by
  unfold mulFactor
  rw [M.phi_zero, div_one]

theorem mulFactor_even (u : K) : M.mulFactor (-u) = M.mulFactor u := by
  unfold mulFactor
  rw [M.phi_even]

theorem mulFactor_pos (u : K) : 0 < M.mulFactor u := by
  unfold mulFactor
  exact div_pos zero_lt_one (M.phi_pos u)

theorem mulFactor_mul_phi (u : K) : M.mulFactor u * M.phi u = 1 := by
  unfold mulFactor
  exact div_mul_cancel (ne_of_gt (M.phi_pos u))

theorem phi_mul_mulFactor (u : K) : M.phi u * M.mulFactor u = 1 := by
  rw [mul_comm]; exact M.mulFactor_mul_phi u

theorem mulFactor_gt_one {u : K} (hu : 0 < u) : 1 < M.mulFactor u := by
  unfold mulFactor
  rw [lt_div_iff (M.phi_pos u), one_mul']
  exact M.phi_lt_one hu

theorem log_inv {x : K} (hx : 0 < x) : M.log (1 / x) = -M.log x := by
  rw [M.log_div zero_lt_one hx, M.log_one, zero_sub]

theorem log_pos_of_gt_one {x : K} (hx : 1 < x) : 0 < M.log x := by
  rw [← M.log_one]
  exact M.log_strictMono zero_lt_one hx

theorem log_ne_zero_of_ne_one {x : K} (hx : 0 < x) (hne : x ≠ 1) : M.log x ≠ 0 := by
  rcases lt_trichotomy x 1 with hlt | heq | hgt
  · have h : M.log x < 0 := by rw [← M.log_one]; exact M.log_strictMono hx hlt
    exact ne_of_lt h
  · exact absurd heq hne
  · exact ne_of_gt (M.log_pos_of_gt_one hgt)

/-- Cosine covariance kernel `K_c(a, b) = (φ(a+b) + φ(a-b))/2 - φ(a)φ(b)`
    (`paper.tex` Eq. (3), `mixed-products.tex` §1). -/
def Kc (a b : K) : K :=
  (M.phi (a + b) + M.phi (a - b)) / ofNat K 2 - M.phi a * M.phi b

/-- Sine covariance kernel `K_s(a, b) = (φ(a-b) - φ(a+b))/2` (`mixed-products.tex` §1). -/
def Ks (a b : K) : K :=
  (M.phi (a - b) - M.phi (a + b)) / ofNat K 2

theorem Kc_symm (a b : K) : M.Kc a b = M.Kc b a := by
  unfold Kc
  have h1 : b + a = a + b := add_comm b a
  have h2 : M.phi (b - a) = M.phi (a - b) := by
    have : b - a = -(a - b) := by rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_comm]
    rw [this, M.phi_even]
  rw [h1, h2, mul_comm (M.phi b)]

theorem Ks_symm (a b : K) : M.Ks a b = M.Ks b a := by
  unfold Ks
  have h1 : b + a = a + b := add_comm b a
  have h2 : M.phi (b - a) = M.phi (a - b) := by
    have : b - a = -(a - b) := by rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_comm]
    rw [this, M.phi_even]
  rw [h1, h2]

theorem Kc_diag (a : K) :
    M.Kc a a = (1 + M.phi (a + a)) / ofNat K 2 - M.phi a * M.phi a := by
  unfold Kc
  rw [sub_self, M.phi_zero, add_comm]

/-- Helper: `0 < ofNat K 2`. -/
theorem two_pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)

/-- Positivity of the sine covariance kernel `K_s(a, b) > 0` for all `a, b > 0`
    (`mixed-products.tex` §1), proved directly from `φ` evenness and strict antitonicity. -/
theorem Ks_pos {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < M.Ks a b := by
  unfold Ks
  have hlt : M.phi (a + b) < M.phi (a - b) := by
    rcases le_total b a with hba | hab
    · have h0 : 0 ≤ a - b := sub_nonneg.mpr hba
      have h1 : a - b < a + b := by
        have hpos : (0 : K) < b + b := add_pos_of_pos hb hb
        have hsub : (a + b) - (a - b) = b + b := by
          rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]
          calc a + b + (-a + b) = (a + -a) + (b + b) := by ac_rfl
            _ = 0 + (b + b) := by rw [add_neg_cancel']
            _ = b + b := zero_add' _
        exact sub_pos.mp (hsub ▸ hpos)
      exact M.phi_strictAnti h0 h1
    · have h0 : 0 ≤ b - a := sub_nonneg.mpr hab
      have h1 : b - a < a + b := by
        have hpos : (0 : K) < a + a := add_pos_of_pos ha ha
        have hsub : (a + b) - (b - a) = a + a := by
          rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]
          calc a + b + (-b + a) = (b + -b) + (a + a) := by ac_rfl
            _ = 0 + (a + a) := by rw [add_neg_cancel']
            _ = a + a := zero_add' _
        exact sub_pos.mp (hsub ▸ hpos)
      have hev : M.phi (a - b) = M.phi (b - a) := by
        have : a - b = -(b - a) := by rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_comm]
        rw [this, M.phi_even]
      rw [hev]
      exact M.phi_strictAnti h0 h1
  exact div_pos (sub_pos.mpr hlt) two_pos

/-- Euler-product representation of `φ(u) = E[e^{-u^2 V}]` (`paper.tex` proof of Eq. (3)),
    capturing strict positivity of `cosh(2abV) > 1` and same-direction (Harris/Chebyshev) covariance. -/
structure EulerProductRep (M : ModularField K) where
  ev : (K → K) → K
  expNeg : K → K → K
  coshTerm : K → K → K → K
  phi_eq_ev : ∀ u : K, M.phi u = ev (expNeg u)
  avg_phi_eq_ev : ∀ a b : K,
    (M.phi (a + b) + M.phi (a - b)) / ofNat K 2 =
      ev (fun v => expNeg a v * expNeg b v * coshTerm a b v)
  ev_cosh_strict_gt : ∀ {a b : K}, 0 < a → 0 < b →
    ev (fun v => expNeg a v * expNeg b v) <
      ev (fun v => expNeg a v * expNeg b v * coshTerm a b v)
  same_dir_cov : ∀ {a b : K}, 0 < a → 0 < b →
    ev (expNeg a) * ev (expNeg b) ≤ ev (fun v => expNeg a v * expNeg b v)

/-- `paper.tex` Eq. (3): Strict positive covariance `(φ(a+b) + φ(a-b))/2 - φ(a)φ(b) > 0`
    for all `a, b > 0`. -/
theorem strict_positive_covariance (E : EulerProductRep M) {a b : K} (ha : 0 < a) (hb : 0 < b) :
    0 < M.Kc a b := by
  unfold Kc
  rw [E.avg_phi_eq_ev a b, E.phi_eq_ev a, E.phi_eq_ev b]
  have h1 := E.same_dir_cov ha hb
  have h2 := E.ev_cosh_strict_gt ha hb
  exact sub_pos.mpr (lt_of_le_of_lt h1 h2)

/-- Strict positive variance of centered cosine under `β(t)`:
    `(1 + φ(2a))/2 - φ(a)^2 > 0` for all `a > 0`. -/
theorem centered_cosine_variance_pos (E : EulerProductRep M) {a : K} (ha : 0 < a) :
    0 < (1 + M.phi (a + a)) / ofNat K 2 - M.phi a * M.phi a := by
  rw [← M.Kc_diag a]
  exact M.strict_positive_covariance E ha ha

/-- `all-ranks.tex` rank-3 example gap positivity: `(1 + φ(2a)) / (2 φ(a)^2) > 1` for all `a > 0`. -/
theorem var_over_phi_sq_gt_one (E : EulerProductRep M) {a : K} (ha : 0 < a) :
    1 < (1 + M.phi (a + a)) / (ofNat K 2 * (M.phi a * M.phi a)) := by
  have hvar := M.centered_cosine_variance_pos E ha
  have hphi_pos : 0 < M.phi a * M.phi a := mul_pos (M.phi_pos a) (M.phi_pos a)
  have h2_pos : (0 : K) < ofNat K 2 := two_pos
  have hden_pos : 0 < ofNat K 2 * (M.phi a * M.phi a) := mul_pos h2_pos hphi_pos
  have hlt : M.phi a * M.phi a < (1 + M.phi (a + a)) / ofNat K 2 := sub_pos.mp hvar
  have hmul : (M.phi a * M.phi a) * ofNat K 2 < 1 + M.phi (a + a) := (lt_div_iff h2_pos).mp hlt
  rw [lt_div_iff hden_pos, one_mul', mul_comm (ofNat K 2)]
  exact hmul

/-- Helper: finite sum of nonnegative terms with at least one strictly positive term is strictly positive. -/
theorem fsum_pos_of_exists_pos {n : Nat} {f : Fin n → K}
    (hnonneg : ∀ i, (0 : K) ≤ f i) (hex : ∃ i, (0 : K) < f i) :
    0 < fsum n f := by
  induction n with
  | zero =>
    rcases hex with ⟨i, _⟩
    exact Fin.elim0 i
  | succ k ih =>
    rcases hex with ⟨i, hi⟩
    by_cases hlast : i.val = k
    · have hi_eq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hlast
      rw [hi_eq] at hi
      have hrest : (0 : K) ≤ fsum k (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) :=
        fsum_nonneg (fun j => hnonneg _)
      show 0 < fsum k (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) + f ⟨k, Nat.lt_succ_self k⟩
      exact add_pos_of_nonneg_of_pos hrest hi
    · have hilt : i.val < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) hlast
      have hrest : 0 < fsum k (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) :=
        ih (fun j => hnonneg _) ⟨⟨i.val, hilt⟩, hi⟩
      have hlast_nn : (0 : K) ≤ f ⟨k, Nat.lt_succ_self k⟩ := hnonneg _
      show 0 < fsum k (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) + f ⟨k, Nat.lt_succ_self k⟩
      exact add_pos_of_pos_of_nonneg hrest hlast_nn

/-- `paper.tex` Theorem 3 core cross-expectation:
    For two finite positive-coefficient sums of centered cosines at positive frequencies,
    `∑_i ∑_j c_i d_j K_c(a_i, b_j) > 0`, hence `E_β[f_1 f_2] = 1 + ∑ c_i d_j K_c(a_i, b_j) > 1`. -/
theorem sum_centered_cosines_cross_pos (E : EulerProductRep M)
    {m n : Nat} {c a : Fin m → K} {d b : Fin n → K}
    (hc_nn : ∀ i, 0 ≤ c i) (hd_nn : ∀ j, 0 ≤ d j)
    (ha_pos : ∀ i, 0 < a i) (hb_pos : ∀ j, 0 < b j)
    (hc_ex : ∃ i, 0 < c i) (hd_ex : ∃ j, 0 < d j) :
    0 < fsum m (fun i => fsum n (fun j => c i * d j * M.Kc (a i) (b j))) := by
  apply fsum_pos_of_exists_pos
  · intro i
    apply fsum_nonneg
    intro j
    exact mul_nonneg (mul_nonneg (hc_nn i) (hd_nn j))
      (le_of_lt (M.strict_positive_covariance E (ha_pos i) (hb_pos j)))
  · rcases hc_ex with ⟨i0, hi0⟩
    rcases hd_ex with ⟨j0, hj0⟩
    refine ⟨i0, fsum_pos_of_exists_pos ?_ ⟨j0, ?_⟩⟩
    · intro j
      exact mul_nonneg (mul_nonneg (hc_nn i0) (hd_nn j))
        (le_of_lt (M.strict_positive_covariance E (ha_pos i0) (hb_pos j)))
    · exact mul_pos (mul_pos hi0 hj0) (M.strict_positive_covariance E (ha_pos i0) (hb_pos j0))

end ModularField

/-! ### Exact Cauchy Determinants, Schur Complement STP, and Full Column Rank (`mixed-products.tex` §1) -/

section STPMatrices

variable {K : Type} [OrderedField K]

/-- 2×2 determinant. -/
def det2 (a b c d : K) : K := a * d - b * c

/-- 3×3 determinant (row-expanded along row 1). -/
def det3 (a11 a12 a13 a21 a22 a23 a31 a32 a33 : K) : K :=
  a11 * det2 a22 a23 a32 a33
  - a12 * det2 a21 a23 a31 a33
  + a13 * det2 a21 a22 a31 a32

/-- Cauchy kernel entry `(1 - x y)^{-1}`. -/
def cauchyEntry (x y : K) : K := 1 / (1 - x * y)

/-- Exact 2×2 Cauchy determinant identity (`mixed-products.tex` §1):
    `det_2 [1/(1 - x_i y_j)] = (x_2 - x_1)(y_2 - y_1) / ∏(1 - x_i y_j)`. -/
theorem cauchy_det2_eq {x1 x2 y1 y2 : K}
    (h11 : 1 - x1 * y1 ≠ 0) (h12 : 1 - x1 * y2 ≠ 0)
    (h21 : 1 - x2 * y1 ≠ 0) (h22 : 1 - x2 * y2 ≠ 0) :
    det2 (cauchyEntry x1 y1) (cauchyEntry x1 y2)
         (cauchyEntry x2 y1) (cauchyEntry x2 y2)
    = ((x2 - x1) * (y2 - y1)) /
      (((1 - x1 * y1) * (1 - x2 * y2)) * ((1 - x1 * y2) * (1 - x2 * y1))) := by
  unfold det2 cauchyEntry
  have hd1 : (1 - x1 * y1) * (1 - x2 * y2) ≠ 0 := mul_ne_zero h11 h22
  have hd2 : (1 - x1 * y2) * (1 - x2 * y1) ≠ 0 := mul_ne_zero h12 h21
  have hprod : ((1 - x1 * y1) * (1 - x2 * y2)) * ((1 - x1 * y2) * (1 - x2 * y1)) ≠ 0 :=
    mul_ne_zero hd1 hd2
  apply eq_of_mul_eq_mul_right hprod
  rw [div_mul_cancel hprod, sub_mul]
  have t1 : (1 / (1 - x1 * y1) * (1 / (1 - x2 * y2))) *
            (((1 - x1 * y1) * (1 - x2 * y2)) * ((1 - x1 * y2) * (1 - x2 * y1)))
          = (1 - x1 * y2) * (1 - x2 * y1) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, one_mul', one_mul', ← mul_assoc]
    have hinv : inv (1 - x1 * y1) * inv (1 - x2 * y2) * ((1 - x1 * y1) * (1 - x2 * y2)) = 1 := by
      calc inv (1 - x1 * y1) * inv (1 - x2 * y2) * ((1 - x1 * y1) * (1 - x2 * y2))
          = (inv (1 - x1 * y1) * (1 - x1 * y1)) * (inv (1 - x2 * y2) * (1 - x2 * y2)) := by
              ac_rfl
        _ = 1 * 1 := by rw [inv_mul_cancel h11, inv_mul_cancel h22]
        _ = 1 := one_mul' 1
    rw [hinv, one_mul']
  have t2 : (1 / (1 - x1 * y2) * (1 / (1 - x2 * y1))) *
            (((1 - x1 * y1) * (1 - x2 * y2)) * ((1 - x1 * y2) * (1 - x2 * y1)))
          = (1 - x1 * y1) * (1 - x2 * y2) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, one_mul', one_mul']
    rw [mul_comm ((1 - x1 * y1) * (1 - x2 * y2)) ((1 - x1 * y2) * (1 - x2 * y1)), ← mul_assoc]
    have hinv : inv (1 - x1 * y2) * inv (1 - x2 * y1) * ((1 - x1 * y2) * (1 - x2 * y1)) = 1 := by
      calc inv (1 - x1 * y2) * inv (1 - x2 * y1) * ((1 - x1 * y2) * (1 - x2 * y1))
          = (inv (1 - x1 * y2) * (1 - x1 * y2)) * (inv (1 - x2 * y1) * (1 - x2 * y1)) := by
              ac_rfl
        _ = 1 * 1 := by rw [inv_mul_cancel h12, inv_mul_cancel h21]
        _ = 1 := one_mul' 1
    rw [hinv, one_mul']
  rw [t1, t2]
  have hexp1 : (1 - x1 * y2) * (1 - x2 * y1) =
      1 + -(x2 * y1) + -(x1 * y2) + x1 * y2 * (x2 * y1) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, right_distrib, left_distrib, left_distrib,
        one_mul', mul_one, mul_neg, neg_mul, mul_neg, neg_neg, one_mul']
    ac_rfl
  have hexp2 : (1 - x1 * y1) * (1 - x2 * y2) =
      1 + -(x2 * y2) + -(x1 * y1) + x1 * y1 * (x2 * y2) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, right_distrib, left_distrib, left_distrib,
        one_mul', mul_one, mul_neg, neg_mul, mul_neg, neg_neg, one_mul']
    ac_rfl
  have hprod_eq : x1 * y2 * (x2 * y1) = x1 * y1 * (x2 * y2) := by ac_rfl
  rw [hexp1, hexp2, hprod_eq]
  have hcancel : ∀ A B C D E F : K,
      (A + B + C + F) - (A + D + E + F) = (B - D) + (C - E) := by
    intro A B C D E F
    rw [sub_eq_add_neg, neg_add, neg_add, neg_add]
    rw [sub_eq_add_neg B D, sub_eq_add_neg C E]
    have hA : A + (-A) = 0 := add_neg_cancel' A
    have hF : F + (-F) = 0 := add_neg_cancel' F
    calc A + B + C + F + (-A + -D + -E + -F)
        = (A + -A) + (F + -F) + (B + -D) + (C + -E) := by ac_rfl
      _ = 0 + 0 + (B + -D) + (C + -E) := by rw [hA, hF]
      _ = (B + -D) + (C + -E) := by rw [zero_add', zero_add']
  rw [hcancel]
  rw [sub_eq_add_neg, sub_eq_add_neg, neg_neg, neg_neg]
  rw [sub_eq_add_neg x2 x1, sub_eq_add_neg y2 y1,
      right_distrib, left_distrib, left_distrib, neg_mul_neg, mul_neg, neg_mul]
  ac_rfl

/-- Strict positivity of 2×2 Cauchy determinant on `0 ≤ x1 < x2 < 1`, `0 < y1 < y2 < 1`. -/
theorem cauchy_det2_pos {x1 x2 y1 y2 : K}
    (hx1 : 0 ≤ x1) (hx12 : x1 < x2) (hx2 : x2 < 1)
    (hy1 : 0 < y1) (hy12 : y1 < y2) (hy2 : y2 < 1) :
    0 < det2 (cauchyEntry x1 y1) (cauchyEntry x1 y2)
             (cauchyEntry x2 y1) (cauchyEntry x2 y2) := by
  have hx1_lt1 : x1 < 1 := lt_trans hx12 hx2
  have hy1_lt1 : y1 < 1 := lt_trans hy12 hy2
  have hx2_pos : 0 < x2 := lt_of_le_of_lt hx1 hx12
  have hy2_pos : 0 < y2 := lt_trans hy1 hy12
  have h11 : 0 < 1 - x1 * y1 := sub_pos.mpr (mul_lt_one_of_nonneg hx1 hx1_lt1 hy1 hy1_lt1)
  have h12 : 0 < 1 - x1 * y2 := sub_pos.mpr (mul_lt_one_of_nonneg hx1 hx1_lt1 hy2_pos hy2)
  have h21 : 0 < 1 - x2 * y1 := sub_pos.mpr (mul_lt_one_of_pos hx2_pos hx2 hy1 hy1_lt1)
  have h22 : 0 < 1 - x2 * y2 := sub_pos.mpr (mul_lt_one_of_pos hx2_pos hx2 hy2_pos hy2)
  rw [cauchy_det2_eq (ne_of_gt h11) (ne_of_gt h12) (ne_of_gt h21) (ne_of_gt h22)]
  exact div_pos (mul_pos (sub_pos.mpr hx12) (sub_pos.mpr hy12))
    (mul_pos (mul_pos h11 h22) (mul_pos h12 h21))

/-- Schur complement identity (1×1 centered kernel): `H11 - H10 H01 = det2 1 H01 H10 H11`. -/
theorem schur_centered_det1 (H01 H10 H11 : K) :
    H11 - H10 * H01 = det2 1 H01 H10 H11 := by
  unfold det2
  rw [one_mul', mul_comm H10 H01]

/-- Schur complement identity (2×2 centered kernel, `mixed-products.tex` §1):
    `det_2 [H_ij - H_i0 H_0j] = det_3 [[1, H01, H02], [H10, H11, H12], [H20, H21, H22]]`. -/
theorem schur_centered_det2 (H01 H02 H10 H11 H12 H20 H21 H22 : K) :
    det2 (H11 - H10 * H01) (H12 - H10 * H02)
         (H21 - H20 * H01) (H22 - H20 * H02)
    = det3 1 H01 H02 H10 H11 H12 H20 H21 H22 := by
  unfold det3 det2
  rw [one_mul']
  have expand_prod : ∀ a b c d : K,
      (a - b) * (c - d) = a * c + -(a * d) + -(b * c) + b * d := by
    intro a b c d
    rw [sub_eq_add_neg, sub_eq_add_neg, right_distrib, left_distrib, left_distrib,
        neg_mul_neg, mul_neg, neg_mul]
    ac_rfl
  rw [expand_prod H11 (H10 * H01) H22 (H20 * H02),
      expand_prod H12 (H10 * H02) H21 (H20 * H01)]
  have hsame : (H10 * H01) * (H20 * H02) = (H10 * H02) * (H20 * H01) := by ac_rfl
  rw [hsame]
  rw [sub_eq_add_neg (H11 * H22) (H12 * H21),
      sub_eq_add_neg (H10 * H22) (H12 * H20),
      sub_eq_add_neg (H10 * H21) (H11 * H20)]
  rw [left_distrib H01, left_distrib H02, mul_neg, mul_neg]
  rw [sub_eq_add_neg _ (H01 * (H10 * H22) + -(H01 * (H12 * H20))),
      neg_add, neg_neg]
  rw [sub_eq_add_neg (H11 * H22 + -(H11 * (H20 * H02)) + -(H10 * H01 * H22) + (H10 * H02) * (H20 * H01))]
  rw [neg_add, neg_add, neg_add, neg_neg, neg_neg]
  have hcancel : (H10 * H02) * (H20 * H01) + -((H10 * H02) * (H20 * H01)) = 0 :=
    add_neg_cancel' _
  calc H11 * H22 + -(H11 * (H20 * H02)) + -(H10 * H01 * H22) + (H10 * H02) * (H20 * H01) +
       (-(H12 * H21) + H12 * (H20 * H01) + H10 * H02 * H21 + -((H10 * H02) * (H20 * H01)))
      = ((H10 * H02) * (H20 * H01) + -((H10 * H02) * (H20 * H01))) +
        (H11 * H22 + -(H12 * H21)) +
        (-(H01 * (H10 * H22)) + H01 * (H12 * H20)) +
        (H02 * (H10 * H21) + -(H02 * (H11 * H20))) := by
          have eq1 : H11 * (H20 * H02) = H02 * (H11 * H20) := by ac_rfl
          have eq2 : H10 * H01 * H22 = H01 * (H10 * H22) := by ac_rfl
          have eq3 : H12 * (H20 * H01) = H01 * (H12 * H20) := by ac_rfl
          have eq4 : H10 * H02 * H21 = H02 * (H10 * H21) := by ac_rfl
          rw [eq1, eq2, eq3, eq4]; ac_rfl
    _ = 0 + (H11 * H22 + -(H12 * H21)) +
        (-(H01 * (H10 * H22)) + H01 * (H12 * H20)) +
        (H02 * (H10 * H21) + -(H02 * (H11 * H20))) := by rw [hcancel]
    _ = H11 * H22 + -(H12 * H21) + (-(H01 * (H10 * H22)) + H01 * (H12 * H20)) +
        (H02 * (H10 * H21) + -(H02 * (H11 * H20))) := by rw [zero_add']

/-- Full-column-rank non-orthogonality for 2×2 nonsingular kernel matrix (`mixed-products.tex` §2):
    if `det_2 M ≠ 0` and `M v = 0`, then `v = 0`. -/
theorem stp_non_orthogonal_2x2 {a b c d v1 v2 : K}
    (hdet : det2 a b c d ≠ 0)
    (hrow1 : a * v1 + b * v2 = 0)
    (hrow2 : c * v1 + d * v2 = 0) :
    v1 = 0 ∧ v2 = 0 := by
  have hv1 : det2 a b c d * v1 = 0 := by
    unfold det2
    calc (a * d - b * c) * v1
        = d * (a * v1 + b * v2) - b * (c * v1 + d * v2) := by
            rw [sub_mul, left_distrib, left_distrib, sub_eq_add_neg, sub_eq_add_neg, neg_add]
            have eq1 : d * (b * v2) = b * (d * v2) := by ac_rfl
            have eq2 : a * d * v1 = d * (a * v1) := by ac_rfl
            have eq3 : b * c * v1 = b * (c * v1) := by ac_rfl
            rw [eq1, eq2, eq3]
            calc d * (a * v1) + -(b * (c * v1))
                = d * (a * v1) + 0 + -(b * (c * v1)) := by rw [add_zero]
              _ = d * (a * v1) + (b * (d * v2) + -(b * (d * v2))) + -(b * (c * v1)) := by
                    rw [add_neg_cancel']
              _ = d * (a * v1) + b * (d * v2) + (-(b * (c * v1)) + -(b * (d * v2))) := by ac_rfl
      _ = d * 0 - b * 0 := by rw [hrow1, hrow2]
      _ = 0 := by rw [mul_zero, mul_zero, sub_self]
  have hv2 : det2 a b c d * v2 = 0 := by
    unfold det2
    calc (a * d - b * c) * v2
        = a * (c * v1 + d * v2) - c * (a * v1 + b * v2) := by
            rw [sub_mul, left_distrib, left_distrib, sub_eq_add_neg, sub_eq_add_neg, neg_add]
            have eq1 : a * (c * v1) = c * (a * v1) := by ac_rfl
            have eq2 : a * d * v2 = a * (d * v2) := by ac_rfl
            have eq3 : b * c * v2 = c * (b * v2) := by ac_rfl
            rw [eq1, eq2, eq3]
            calc a * (d * v2) + -(c * (b * v2))
                = a * (d * v2) + 0 + -(c * (b * v2)) := by rw [add_zero]
              _ = a * (d * v2) + (c * (a * v1) + -(c * (a * v1))) + -(c * (b * v2)) := by
                    rw [add_neg_cancel']
              _ = c * (a * v1) + a * (d * v2) + (-(c * (a * v1)) + -(c * (b * v2))) := by ac_rfl
      _ = a * 0 - c * 0 := by rw [hrow1, hrow2]
      _ = 0 := by rw [mul_zero, mul_zero, sub_self]
  constructor
  · exact (mul_eq_zero_iff.mp hv1).resolve_left hdet
  · exact (mul_eq_zero_iff.mp hv2).resolve_left hdet

end STPMatrices

end TwoQubitREE
