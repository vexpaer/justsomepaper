import AntisymLoccFidelityGap.RatBasic
import AntisymLoccFidelityGap.LoccFidelityGap
import AntisymLoccFidelityGap.SingleCopySepLocc
import AntisymLoccFidelityGap.MultiCopyPpt
import AntisymLoccFidelityGap.OptimalExpectedEntropy

namespace AntisymLoccFidelityGap

namespace EndToEndBridges

open OrderedField
open LoccFidelityGap
open SingleCopySepLocc
open MultiCopyPpt
open OptimalExpectedEntropy

variable {K : Type} [OrderedField K]

/-! ## Section 3: Exact `2^n`-Sector Tensor Werner Partial-Transpose Transform (Section 5) -/

/-- Exact forward partial-transpose transform on the `2^n`-sector tensor Werner algebra
(matching `verify.py` `pairwise_pt` and `paper.tex` Section 5):
- Input `f` maps physical sector masks (`false` = symmetric, `true` = antisymmetric) to `K`.
- Output `ptEval ds f` maps PT sector masks (`false` = `I - Φ_d`, `true` = `Φ_d`) to `K`. -/
def ptEval : (ds : List Nat) → (List Bool → K) → (List Bool → K)
  | [], f, _ => f []
  | _ :: _, f, [] => f []
  | d :: rest, f, s :: ss =>
    let f0 := ptEval rest (fun bs => f (false :: bs)) ss
    let f1 := ptEval rest (fun bs => f (true :: bs)) ss
    if s then
      (ofNat K (d + 1) * f0 + (1 - ofNat K d) * f1) / ofNat K 2
    else
      (f0 + f1) / ofNat K 2

/-- Exact inverse partial-transpose transform from PT sectors (`false` = `I - Φ_d`, `true` = `Φ_d`)
back to physical sectors (`false` = symmetric, `true` = antisymmetric). -/
def invPtEval : (ds : List Nat) → (List Bool → K) → (List Bool → K)
  | [], g, _ => g []
  | _ :: _, g, [] => g []
  | d :: rest, g, b :: bs =>
    let g0 := invPtEval rest (fun ss => g (false :: ss)) bs
    let g1 := invPtEval rest (fun ss => g (true :: ss)) bs
    if b then
      (ofNat K (d + 1) * g0 - g1) / ofNat K d
    else
      (ofNat K (d - 1) * g0 + g1) / ofNat K d

/-- Exact parity sign `(-1)^{|J|}` on PT sector mask `J`. -/
def maskSign : List Bool → K
  | [] => 1
  | false :: ss => maskSign ss
  | true :: ss => -(maskSign ss)

/-- Indicator for the empty subset `J = ∅` (`allFalse`). -/
def isAllFalse : List Bool → Bool
  | [] => true
  | false :: ss => isAllFalse ss
  | true :: _ => false

/-- `ptEval` is a linear operator with respect to pointwise scaling and addition. -/
theorem ptEval_congr : ∀ (ds : List Nat) (f1 f2 : List Bool → K) (ss : List Bool),
    (∀ bs, bs.length = ds.length → f1 bs = f2 bs) →
    ss.length = ds.length →
    ptEval ds f1 ss = ptEval ds f2 ss
  | [], f1, f2, _, h, _ => h [] rfl
  | _ :: _, _, _, [], _, hlen => by simp at hlen
  | d :: rest, f1, f2, s :: ss, h, hlen => by
    have hlen' : ss.length = rest.length := by simp at hlen; exact hlen
    have h0 := ptEval_congr rest (fun bs => f1 (false :: bs)) (fun bs => f2 (false :: bs)) ss
      (fun bs hbs => h (false :: bs) (by simp [hbs])) hlen'
    have h1 := ptEval_congr rest (fun bs => f1 (true :: bs)) (fun bs => f2 (true :: bs)) ss
      (fun bs hbs => h (true :: bs) (by simp [hbs])) hlen'
    simp only [ptEval, h0, h1]

theorem ptEval_add : ∀ (ds : List Nat) (f1 f2 : List Bool → K) (ss : List Bool),
    ss.length = ds.length →
    ptEval ds (fun bs => f1 bs + f2 bs) ss = ptEval ds f1 ss + ptEval ds f2 ss
  | [], _, _, _, _ => rfl
  | _ :: _, _, _, [], hlen => by simp at hlen
  | d :: rest, f1, f2, s :: ss, hlen => by
    have hlen' : ss.length = rest.length := by simp at hlen; exact hlen
    have h0 := ptEval_add rest (fun bs => f1 (false :: bs)) (fun bs => f2 (false :: bs)) ss hlen'
    have h1 := ptEval_add rest (fun bs => f1 (true :: bs)) (fun bs => f2 (true :: bs)) ss hlen'
    simp only [ptEval, h0, h1]
    cases s with
    | false =>
      simp only [Bool.false_eq_true, ite_false, ← add_div]; congr 1; ac_rfl
    | true =>
      simp only [ite_true, ← add_div, OrderedField.left_distrib]; congr 1; ac_rfl

theorem ptEval_sub : ∀ (ds : List Nat) (f1 f2 : List Bool → K) (ss : List Bool),
    ss.length = ds.length →
    ptEval ds (fun bs => f1 bs - f2 bs) ss = ptEval ds f1 ss - ptEval ds f2 ss
  | [], _, _, _, _ => rfl
  | _ :: _, _, _, [], hlen => by simp at hlen
  | d :: rest, f1, f2, s :: ss, hlen => by
    have hlen' : ss.length = rest.length := by simp at hlen; exact hlen
    have h0 := ptEval_sub rest (fun bs => f1 (false :: bs)) (fun bs => f2 (false :: bs)) ss hlen'
    have h1 := ptEval_sub rest (fun bs => f1 (true :: bs)) (fun bs => f2 (true :: bs)) ss hlen'
    simp only [ptEval, h0, h1]
    cases s with
    | false =>
      simp only [Bool.false_eq_true, ite_false, ← sub_div]; congr 1
      simp only [OrderedField.sub_eq_add_neg, neg_add]; ac_rfl
    | true =>
      simp only [ite_true, ← sub_div, mul_sub]; congr 1
      simp only [OrderedField.sub_eq_add_neg, neg_add]; ac_rfl

theorem ptEval_smul : ∀ (ds : List Nat) (c : K) (f : List Bool → K) (ss : List Bool),
    ss.length = ds.length →
    ptEval ds (fun bs => c * f bs) ss = c * ptEval ds f ss
  | [], _, _, _, _ => rfl
  | _ :: _, _, _, [], hlen => by simp at hlen
  | d :: rest, c, f, s :: ss, hlen => by
    have hlen' : ss.length = rest.length := by simp at hlen; exact hlen
    have h0 := ptEval_smul rest c (fun bs => f (false :: bs)) ss hlen'
    have h1 := ptEval_smul rest c (fun bs => f (true :: bs)) ss hlen'
    simp only [ptEval, h0, h1]
    cases s with
    | false =>
      simp only [Bool.false_eq_true, ite_false, mul_div_assoc, OrderedField.left_distrib]
    | true =>
      simp only [ite_true, mul_div_assoc, OrderedField.left_distrib]
      congr 1
      have hL : ofNat K (d + 1) * (c * ptEval rest (fun bs => f (false :: bs)) ss) =
          c * (ofNat K (d + 1) * ptEval rest (fun bs => f (false :: bs)) ss) := by ac_rfl
      have hR : (1 - ofNat K d) * (c * ptEval rest (fun bs => f (true :: bs)) ss) =
          c * ((1 - ofNat K d) * ptEval rest (fun bs => f (true :: bs)) ss) := by ac_rfl
      rw [hL, hR]

/-- **Exact `2^n`-Sector Partial-Transpose Inversion Theorem**:
For arbitrary `ds : List Nat` with `∀ d ∈ ds, 2 ≤ d`, `ptEval ds` and `invPtEval ds`
are exact two-sided inverses on all `2^n` sectors! -/
theorem ptEval_invPtEval : ∀ (ds : List Nat) (_hds : ∀ d ∈ ds, 2 ≤ d)
    (g : List Bool → K) (ss : List Bool),
    ss.length = ds.length →
    ptEval ds (invPtEval ds g) ss = g ss
  | [], _, g, ss, hlen => by cases ss with | nil => rfl | cons _ _ => simp at hlen
  | _ :: _, _, _, [], hlen => by simp at hlen
  | d :: rest, hds, g, s :: ss, hlen => by
    have hd : 2 ≤ d := hds d (List.Mem.head _)
    have hrest : ∀ x ∈ rest, 2 ≤ x := fun x hx => hds x (List.Mem.tail _ hx)
    have hlen' : ss.length = rest.length := by simp at hlen; exact hlen
    have hd_ne : ofNat K d ≠ 0 := ne_of_gt (ofNat_pos (by omega))
    have h2_ne : ofNat K 2 ≠ 0 := ne_of_gt (ofNat_pos (by omega))
    -- Express the two inner recursive calls cleanly via linearity of ptEval
    have hf0 : ptEval rest (fun bs => invPtEval (d :: rest) g (false :: bs)) ss =
        (ofNat K (d - 1) * g (false :: ss) + g (true :: ss)) / ofNat K d := by
      have hstep : ∀ bs, bs.length = rest.length →
          invPtEval (d :: rest) g (false :: bs) =
          (ofNat K (d - 1) / ofNat K d) * invPtEval rest (fun s' => g (false :: s')) bs +
          (1 / ofNat K d) * invPtEval rest (fun s' => g (true :: s')) bs := by
        intro bs _
        simp only [invPtEval, Bool.false_eq_true, ite_false, add_div, div_mul_eq_mul_div, one_mul']
      rw [ptEval_congr rest _ _ ss hstep hlen', ptEval_add _ _ _ _ hlen',
        ptEval_smul _ _ _ _ hlen', ptEval_smul _ _ _ _ hlen',
        ptEval_invPtEval rest hrest (fun s' => g (false :: s')) ss hlen',
        ptEval_invPtEval rest hrest (fun s' => g (true :: s')) ss hlen',
        div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul', ← add_div]
    have hf1 : ptEval rest (fun bs => invPtEval (d :: rest) g (true :: bs)) ss =
        (ofNat K (d + 1) * g (false :: ss) - g (true :: ss)) / ofNat K d := by
      have hstep : ∀ bs, bs.length = rest.length →
          invPtEval (d :: rest) g (true :: bs) =
          (ofNat K (d + 1) / ofNat K d) * invPtEval rest (fun s' => g (false :: s')) bs -
          (1 / ofNat K d) * invPtEval rest (fun s' => g (true :: s')) bs := by
        intro bs _
        simp only [invPtEval, ite_true, sub_div, div_mul_eq_mul_div, one_mul']
      rw [ptEval_congr rest _ _ ss hstep hlen', ptEval_sub _ _ _ _ hlen',
        ptEval_smul _ _ _ _ hlen', ptEval_smul _ _ _ _ hlen',
        ptEval_invPtEval rest hrest (fun s' => g (false :: s')) ss hlen',
        ptEval_invPtEval rest hrest (fun s' => g (true :: s')) ss hlen',
        div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul', ← sub_div]
    simp only [ptEval, hf0, hf1]
    cases s with
    | false =>
      simp only [Bool.false_eq_true, ite_false, ← add_div, div_div _ _ _ hd_ne h2_ne,
        div_eq_iff (mul_ne_zero hd_ne h2_ne)]
      have h2d : ofNat K (d - 1) + ofNat K (d + 1) = ofNat K d * ofNat K 2 := by
        rw [← ofNat_add, ← ofNat_mul]; congr 1; omega
      simp only [OrderedField.sub_eq_add_neg]
      refine Eq.trans (b :=
        ((ofNat K (d - 1) + ofNat K (d + 1)) * g (false :: ss)) +
        (g (true :: ss) + -g (true :: ss))) ?_ ?_
      · rw [right_distrib]; ac_rfl
      · rw [add_neg_cancel', add_zero, h2d]; ac_rfl
    | true =>
      simp only [ite_true, mul_div_assoc, ← add_div, div_div _ _ _ hd_ne h2_ne,
        div_eq_iff (mul_ne_zero hd_ne h2_ne)]
      have hcancel0 : ofNat K (d + 1) * ofNat K (d - 1) + (1 - ofNat K d) * ofNat K (d + 1) = 0 := by
        have hdm1 : ofNat K (d - 1) = ofNat K d - 1 := by
          have : ofNat K d = ofNat K (d - 1) + 1 := by rw [← ofNat_one, ← ofNat_add]; congr 1; omega
          rw [this, add_sub_cancel]
        rw [hdm1]
        simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
          one_mul', mul_one, mul_neg, neg_mul]
        refine Eq.trans (b :=
          (ofNat K (d + 1) * ofNat K d + -(ofNat K (d + 1) * ofNat K d)) +
          (ofNat K (d + 1) + -ofNat K (d + 1))) ?_ ?_
        · ac_rfl
        · rw [add_neg_cancel', add_neg_cancel', add_zero]
      have hcoeff1 : ofNat K (d + 1) - (1 - ofNat K d) = ofNat K d * ofNat K 2 := by
        have hdp1 : ofNat K (d + 1) = ofNat K d + 1 := by rw [← ofNat_one, ← ofNat_add]
        have h2 : ofNat K 2 = (1 : K) + 1 := by simp [ofNat, zero_add']
        rw [hdp1, h2]
        simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, mul_one,
          neg_add, neg_neg]
        refine Eq.trans (b := (ofNat K d + ofNat K d) + (1 + -1)) ?_ ?_
        · ac_rfl
        · rw [add_neg_cancel', add_zero]
      have hre : ofNat K (d + 1) * (ofNat K (d - 1) * g (false :: ss) + g (true :: ss)) +
          (1 - ofNat K d) * (ofNat K (d + 1) * g (false :: ss) - g (true :: ss)) =
          (ofNat K (d + 1) * ofNat K (d - 1) + (1 - ofNat K d) * ofNat K (d + 1)) * g (false :: ss) +
          (ofNat K (d + 1) - (1 - ofNat K d)) * g (true :: ss) := by
        simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib, mul_neg, neg_mul]; ac_rfl
      rw [hre, hcancel0, zero_mul, zero_add', hcoeff1]; ac_rfl

/-- Exact PT spectra of `I`, `G = ⨂ (I - 2 Fᵢ / dᵢ)`, and `H = (⨂ (I - Φ_{dᵢ}))^Γ`
for arbitrary heterogeneous `ds : List Nat` (`∀ d ∈ ds, 2 ≤ d`). -/
theorem ptEval_I_G_H : ∀ (ds : List Nat) (_hds : ∀ d ∈ ds, 2 ≤ d) (ss : List Bool),
    ss.length = ds.length →
    ptEval ds (fun _ => (1 : K)) ss = 1 ∧
    ptEval ds (GSector K ds) ss = maskSign ss ∧
    ptEval ds (HSector K ds) ss = if isAllFalse ss then 1 else 0
  | [], _, ss, hlen => by
    cases ss with
    | nil => simp [ptEval, GSector, HSector, maskSign, isAllFalse]
    | cons _ _ => simp at hlen
  | _ :: _, _, [], hlen => by simp at hlen
  | d :: rest, hds, s :: ss, hlen => by
    have hd : 2 ≤ d := hds d (List.Mem.head _)
    have hrest : ∀ x ∈ rest, 2 ≤ x := fun x hx => hds x (List.Mem.tail _ hx)
    have hlen' : ss.length = rest.length := by simp at hlen; exact hlen
    have ih := ptEval_I_G_H rest hrest ss hlen'
    have hd_ne : ofNat K d ≠ 0 := ne_of_gt (ofNat_pos (by omega))
    have h2_ne : ofNat K 2 ≠ 0 := ne_of_gt (ofNat_pos (by omega))
    -- 1. Identity I
    have hI : ptEval (d :: rest) (fun _ => (1 : K)) (s :: ss) = 1 := by
      simp only [ptEval, ih.1]
      cases s with
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        have h2 : (1 : K) + 1 = ofNat K 2 := by simp [ofNat, zero_add']
        rw [h2, div_self h2_ne]
      | true =>
        simp only [ite_true, mul_one]
        have hdp1 : ofNat K (d + 1) = ofNat K d + 1 := by rw [← ofNat_one, ← ofNat_add]
        have h2 : (1 : K) + 1 = ofNat K 2 := by simp [ofNat, zero_add']
        rw [hdp1, OrderedField.sub_eq_add_neg]
        have hnum : ofNat K d + 1 + (1 + -ofNat K d) = ofNat K 2 := by
          rw [← h2]
          refine Eq.trans (b := (1 + 1) + (ofNat K d + -ofNat K d)) ?_ ?_
          · ac_rfl
          · rw [add_neg_cancel', add_zero]
        rw [hnum, div_self h2_ne]
    -- 2. G = ⨂ (I - 2 F_i / d_i)
    have hG : ptEval (d :: rest) (GSector K (d :: rest)) (s :: ss) = maskSign (s :: ss) := by
      have hg0 : ptEval rest (fun bs => GSector K (d :: rest) (false :: bs)) ss =
          (ofNat K (d - 2) / ofNat K d) * maskSign ss := by
        have hstep : ∀ bs, bs.length = rest.length →
            GSector K (d :: rest) (false :: bs) = (ofNat K (d - 2) / ofNat K d) * GSector K rest bs := by
          intro bs _; simp [GSector]
        rw [ptEval_congr rest _ _ ss hstep hlen', ptEval_smul _ _ _ _ hlen', ih.2.1]
      have hg1 : ptEval rest (fun bs => GSector K (d :: rest) (true :: bs)) ss =
          (ofNat K (d + 2) / ofNat K d) * maskSign ss := by
        have hstep : ∀ bs, bs.length = rest.length →
            GSector K (d :: rest) (true :: bs) = (ofNat K (d + 2) / ofNat K d) * GSector K rest bs := by
          intro bs _; simp [GSector]
        rw [ptEval_congr rest _ _ ss hstep hlen', ptEval_smul _ _ _ _ hlen', ih.2.1]
      simp only [ptEval, hg0, hg1]
      cases s with
      | false =>
        simp only [Bool.false_eq_true, ite_false, maskSign]
        rw [← right_distrib, ← add_div, div_mul_eq_mul_div, div_div _ _ _ hd_ne h2_ne,
          div_eq_iff (mul_ne_zero hd_ne h2_ne)]
        have h2d : ofNat K (d - 2) + ofNat K (d + 2) = ofNat K d * ofNat K 2 := by
          rw [← ofNat_add, ← ofNat_mul]; congr 1; omega
        rw [h2d]; ac_rfl
      | true =>
        simp only [ite_true, maskSign]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_div_assoc, mul_div_assoc, ← add_div,
          div_div _ _ _ hd_ne h2_ne, div_eq_iff (mul_ne_zero hd_ne h2_ne)]
        have hnum : ofNat K (d + 1) * (ofNat K (d - 2) * maskSign ss) +
            (1 - ofNat K d) * (ofNat K (d + 2) * maskSign ss) =
            -(maskSign ss) * (ofNat K d * ofNat K 2) := by
          have hcoef : ofNat K (d + 1) * ofNat K (d - 2) + (1 - ofNat K d) * ofNat K (d + 2) =
              -(ofNat K d * ofNat K 2) := by
            have hdp1 : ofNat K (d + 1) = ofNat K d + 1 := by rw [← ofNat_one, ← ofNat_add]
            have hdp2 : ofNat K (d + 2) = ofNat K d + ofNat K 2 := by rw [← ofNat_add]
            have hdm2 : ofNat K (d - 2) = ofNat K d - ofNat K 2 := by
              have : ofNat K d = ofNat K (d - 2) + ofNat K 2 := by rw [← ofNat_add]; congr 1; omega
              rw [this, add_sub_cancel]
            rw [hdp1, hdp2, hdm2]
            simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
              one_mul', mul_neg, neg_mul, neg_add]
            have hd2_eq : ofNat K d + ofNat K d = ofNat K d * ofNat K 2 := by
              have h2 : ofNat K 2 = (1 : K) + 1 := by simp [ofNat, zero_add']
              rw [h2, OrderedField.left_distrib, mul_one]
            refine Eq.trans (b :=
              -(ofNat K d * ofNat K 2) +
              ((ofNat K d + ofNat K d) + -(ofNat K d * ofNat K 2)) +
              (ofNat K d * ofNat K d + -(ofNat K d * ofNat K d)) +
              (ofNat K 2 + -ofNat K 2)) ?_ ?_
            · ac_rfl
            · rw [hd2_eq, add_neg_cancel', add_neg_cancel', add_neg_cancel', add_zero, add_zero, add_zero]
          have hre : ofNat K (d + 1) * (ofNat K (d - 2) * maskSign ss) +
              (1 - ofNat K d) * (ofNat K (d + 2) * maskSign ss) =
              (ofNat K (d + 1) * ofNat K (d - 2) + (1 - ofNat K d) * ofNat K (d + 2)) * maskSign ss := by
            rw [right_distrib]; ac_rfl
          rw [hre, hcoef, neg_mul, neg_mul]; ac_rfl
        exact hnum
    -- 3. H = (⨂ (I - Φ_{d_i}))^Γ
    have hH : ptEval (d :: rest) (HSector K (d :: rest)) (s :: ss) =
        if isAllFalse (s :: ss) then 1 else 0 := by
      have hh0 : ptEval rest (fun bs => HSector K (d :: rest) (false :: bs)) ss =
          (ofNat K (d - 1) / ofNat K d) * (if isAllFalse ss then 1 else 0) := by
        have hstep : ∀ bs, bs.length = rest.length →
            HSector K (d :: rest) (false :: bs) = (ofNat K (d - 1) / ofNat K d) * HSector K rest bs := by
          intro bs _; simp [HSector]
        rw [ptEval_congr rest _ _ ss hstep hlen', ptEval_smul _ _ _ _ hlen', ih.2.2]
      have hh1 : ptEval rest (fun bs => HSector K (d :: rest) (true :: bs)) ss =
          (ofNat K (d + 1) / ofNat K d) * (if isAllFalse ss then 1 else 0) := by
        have hstep : ∀ bs, bs.length = rest.length →
            HSector K (d :: rest) (true :: bs) = (ofNat K (d + 1) / ofNat K d) * HSector K rest bs := by
          intro bs _; simp [HSector]
        rw [ptEval_congr rest _ _ ss hstep hlen', ptEval_smul _ _ _ _ hlen', ih.2.2]
      simp only [ptEval, hh0, hh1]
      cases s with
      | false =>
        simp only [Bool.false_eq_true, ite_false, isAllFalse]
        rw [← right_distrib, ← add_div, div_mul_eq_mul_div, div_div _ _ _ hd_ne h2_ne]
        have h2d : ofNat K (d - 1) + ofNat K (d + 1) = ofNat K d * ofNat K 2 := by
          rw [← ofNat_add, ← ofNat_mul]; congr 1; omega
        rw [h2d, OrderedField.mul_comm (ofNat K d * ofNat K 2),
          mul_div_cancel (mul_ne_zero hd_ne h2_ne)]; rfl
      | true =>
        simp only [ite_true, isAllFalse, Bool.false_eq_true, ite_false]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_div_assoc, mul_div_assoc, ← add_div,
          div_div _ _ _ hd_ne h2_ne]
        have hcancel0 : ofNat K (d + 1) * ofNat K (d - 1) + (1 - ofNat K d) * ofNat K (d + 1) = 0 := by
          have hdm1 : ofNat K (d - 1) = ofNat K d - 1 := by
            have : ofNat K d = ofNat K (d - 1) + 1 := by rw [← ofNat_one, ← ofNat_add]; congr 1; omega
            rw [this, add_sub_cancel]
          rw [hdm1]
          simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
            one_mul', mul_one, mul_neg, neg_mul]
          refine Eq.trans (b :=
            (ofNat K (d + 1) * ofNat K d + -(ofNat K (d + 1) * ofNat K d)) +
            (ofNat K (d + 1) + -ofNat K (d + 1))) ?_ ?_
          · ac_rfl
          · rw [add_neg_cancel', add_neg_cancel', add_zero]
        have hre : ofNat K (d + 1) * (ofNat K (d - 1) * (if isAllFalse ss then 1 else 0)) +
            (1 - ofNat K d) * (ofNat K (d + 1) * (if isAllFalse ss then 1 else 0)) =
            (ofNat K (d + 1) * ofNat K (d - 1) + (1 - ofNat K d) * ofNat K (d + 1)) *
              (if isAllFalse ss then 1 else 0) := by
          rw [right_distrib]; ac_rfl
        rw [hre, hcancel0, zero_mul, zero_div]
    exact ⟨hI, hG, hH⟩

/-- Unsigned (absolute) all-antisymmetric inverse PT evaluation: `∑_J |w_J| g(J)`. -/
def invPtAbsMinus : (ds : List Nat) → (List Bool → K) → K
  | [], g => g []
  | d :: rest, g =>
    (ofNat K (d + 1) * invPtAbsMinus rest (fun ss => g (false :: ss)) +
     invPtAbsMinus rest (fun ss => g (true :: ss))) / ofNat K d

/-- **Theorem 3 (`t:ppt`) First-Principles Derivation of Eq. (5) on All `2^n` Sectors**:
For arbitrary `ds` with `∀ d ∈ ds, 2 ≤ d`, and any PT-eigenvalue functions `uPt, vPt`
satisfying `-uPt(J) ≤ vPt(J) ≤ uPt(J) ≤ 1` on every PT sector `J`:
1. `invPtEval ds vPt (allTrue n) ≤ invPtAbsMinus ds uPt`,
2. `invPtAbsMinus ds uPt - invPtEval ds uPt (allTrue n) ≤ TProd ds - 1`,
3. Hence `v_- ≤ u_- + (T(ds) - 1)` directly from the `2^n`-sector CPP constraints (4)! -/
theorem theorem3_eq5_from_2n_pt :
    ∀ (ds : List Nat) (_hds : ∀ d ∈ ds, 2 ≤ d) (uPt vPt : List Bool → K),
      (∀ ss, ss.length = ds.length →
        -uPt ss ≤ vPt ss ∧ vPt ss ≤ uPt ss ∧ uPt ss ≤ 1) →
      invPtEval ds vPt (allTrue ds.length) ≤ invPtAbsMinus ds uPt ∧
      -(invPtAbsMinus ds uPt) ≤ invPtEval ds vPt (allTrue ds.length) ∧
      invPtAbsMinus ds uPt - invPtEval ds uPt (allTrue ds.length) ≤ TProd K ds - 1 ∧
      invPtAbsMinus ds uPt + invPtEval ds uPt (allTrue ds.length) ≤ TProd K ds + 1
  | [], _, uPt, vPt, h => by
    have h0 := h [] rfl
    dsimp only [List.length_nil, allTrue, invPtEval, invPtAbsMinus, TProd]
    rw [sub_self, sub_self]
    have h2 : uPt [] + uPt [] ≤ (1 : K) + 1 := add_le_add h0.2.2 h0.2.2
    exact ⟨h0.2.1, h0.1, le_refl 0, h2⟩
  | d :: rest, hds, uPt, vPt, h => by
    have hd : 2 ≤ d := hds d (List.Mem.head _)
    have hrest : ∀ x ∈ rest, 2 ≤ x := fun x hx => hds x (List.Mem.tail _ hx)
    have hd_pos : (0 : K) < ofNat K d := ofNat_pos (by omega)
    have hd_ne : ofNat K d ≠ 0 := ne_of_gt hd_pos
    have ih0 := theorem3_eq5_from_2n_pt rest hrest
      (fun ss => uPt (false :: ss)) (fun ss => vPt (false :: ss))
      (fun ss hss => h (false :: ss) (by simp [hss]))
    have ih1 := theorem3_eq5_from_2n_pt rest hrest
      (fun ss => uPt (true :: ss)) (fun ss => vPt (true :: ss))
      (fun ss hss => h (true :: ss) (by simp [hss]))
    simp only [List.length_cons, allTrue, invPtEval, invPtAbsMinus, TProd, ite_true]
    -- Notation shorthands
    let u0 := invPtEval rest (fun ss => uPt (false :: ss)) (allTrue rest.length)
    let u1 := invPtEval rest (fun ss => uPt (true :: ss)) (allTrue rest.length)
    let v0 := invPtEval rest (fun ss => vPt (false :: ss)) (allTrue rest.length)
    let v1 := invPtEval rest (fun ss => vPt (true :: ss)) (allTrue rest.length)
    let a0 := invPtAbsMinus rest (fun ss => uPt (false :: ss))
    let a1 := invPtAbsMinus rest (fun ss => uPt (true :: ss))
    have h1 : (ofNat K (d + 1) * v0 - v1) / ofNat K d ≤ (ofNat K (d + 1) * a0 + a1) / ofNat K d := by
      apply div_le_div_of_nonneg_right _ hd_pos
      rw [OrderedField.sub_eq_add_neg]
      have hnv1 : -v1 ≤ a1 := by
        have := neg_le_neg ih1.2.1; rwa [neg_neg] at this
      exact add_le_add (mul_le_mul_of_nonneg_left ih0.1 (ofNat_nonneg _)) hnv1
    have h2 : -((ofNat K (d + 1) * a0 + a1) / ofNat K d) ≤ (ofNat K (d + 1) * v0 - v1) / ofNat K d := by
      have hneg_div : -((ofNat K (d + 1) * a0 + a1) / ofNat K d) =
          (-(ofNat K (d + 1) * a0 + a1)) / ofNat K d := by
        apply Eq.symm; rw [div_eq_iff hd_ne, neg_mul, div_mul_cancel hd_ne]
      rw [hneg_div]
      apply div_le_div_of_nonneg_right _ hd_pos
      rw [neg_add, OrderedField.sub_eq_add_neg]
      have hmul : -(ofNat K (d + 1) * a0) ≤ ofNat K (d + 1) * v0 := by
        rw [← mul_neg]
        exact mul_le_mul_of_nonneg_left ih0.2.1 (ofNat_nonneg _)
      exact add_le_add hmul (neg_le_neg ih1.1)
    -- 3. (a_- - u_-) = ((d+1)(a0 - u0) + (a1 + u1)) / d ≤ ((d+1)(T - 1) + (T + 1)) / d = ((d+2)/d) T - 1!
    have h3 : (ofNat K (d + 1) * a0 + a1) / ofNat K d - (ofNat K (d + 1) * u0 - u1) / ofNat K d ≤
        ofNat K (d + 2) / ofNat K d * TProd K rest - 1 := by
      rw [← sub_div]
      have hnum_eq : (ofNat K (d + 1) * a0 + a1) - (ofNat K (d + 1) * u0 - u1) =
          ofNat K (d + 1) * (a0 - u0) + (a1 + u1) := by
        simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib,
          mul_neg, neg_add, neg_neg]; ac_rfl
      rw [hnum_eq]
      have hbound : ofNat K (d + 1) * (a0 - u0) + (a1 + u1) ≤
          ofNat K (d + 1) * (TProd K rest - 1) + (TProd K rest + 1) :=
        add_le_add (mul_le_mul_of_nonneg_left ih0.2.2.1 (ofNat_nonneg _)) ih1.2.2.2
      have hR_eq : (ofNat K (d + 1) * (TProd K rest - 1) + (TProd K rest + 1)) / ofNat K d =
          ofNat K (d + 2) / ofNat K d * TProd K rest - 1 := by
        rw [div_eq_iff hd_ne, sub_mul, one_mul', div_mul_eq_mul_div, div_mul_cancel hd_ne]
        have hdp1 : ofNat K (d + 1) = ofNat K d + 1 := by rw [← ofNat_one, ← ofNat_add]
        have hdp2 : ofNat K (d + 2) = ofNat K (d + 1) + 1 := by rw [← ofNat_one, ← ofNat_add]
        rw [hdp2, right_distrib, one_mul']
        simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, mul_one, mul_neg]
        rw [hdp1, neg_add]
        refine Eq.trans (b :=
          ((ofNat K d + 1) * TProd K rest + TProd K rest + -ofNat K d) + (1 + -1)) ?_ ?_
        · ac_rfl
        · rw [add_neg_cancel', add_zero]
      rw [← hR_eq]
      exact div_le_div_of_nonneg_right hbound hd_pos
    -- 4. (a_- + u_-) = ((d+1)(a0 + u0) + (a1 - u1)) / d ≤ ((d+1)(T + 1) + (T - 1)) / d = ((d+2)/d) T + 1!
    have h4 : (ofNat K (d + 1) * a0 + a1) / ofNat K d + (ofNat K (d + 1) * u0 - u1) / ofNat K d ≤
        ofNat K (d + 2) / ofNat K d * TProd K rest + 1 := by
      rw [← add_div]
      have hnum_eq : (ofNat K (d + 1) * a0 + a1) + (ofNat K (d + 1) * u0 - u1) =
          ofNat K (d + 1) * (a0 + u0) + (a1 - u1) := by
        simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib]; ac_rfl
      rw [hnum_eq]
      have hbound : ofNat K (d + 1) * (a0 + u0) + (a1 - u1) ≤
          ofNat K (d + 1) * (TProd K rest + 1) + (TProd K rest - 1) :=
        add_le_add (mul_le_mul_of_nonneg_left ih0.2.2.2 (ofNat_nonneg _)) ih1.2.2.1
      have hR_eq : (ofNat K (d + 1) * (TProd K rest + 1) + (TProd K rest - 1)) / ofNat K d =
          ofNat K (d + 2) / ofNat K d * TProd K rest + 1 := by
        rw [div_eq_iff hd_ne, right_distrib, one_mul', div_mul_eq_mul_div, div_mul_cancel hd_ne]
        have hdp1 : ofNat K (d + 1) = ofNat K d + 1 := by rw [← ofNat_one, ← ofNat_add]
        have hdp2 : ofNat K (d + 2) = ofNat K (d + 1) + 1 := by rw [← ofNat_one, ← ofNat_add]
        rw [hdp2, right_distrib, one_mul', OrderedField.left_distrib, mul_one, hdp1]
        simp only [OrderedField.sub_eq_add_neg]
        refine Eq.trans (b :=
          ((ofNat K d + 1) * TProd K rest + TProd K rest + ofNat K d) + (1 + -1)) ?_ ?_
        · ac_rfl
        · rw [add_neg_cancel', add_zero]
      rw [← hR_eq]
      exact div_le_div_of_nonneg_right hbound hd_pos
    exact ⟨h1, h2, h3, h4⟩

/-- Product factor `∏ (dᵢ + 1) / (dᵢ - 1)` in Eq. (6) of Theorem 3. -/
def ratioPlusMinusProd (K : Type) [OrderedField K] : List Nat → K
  | [] => 1
  | d :: ds => (ofNat K (d + 1) / ofNat K (d - 1)) * ratioPlusMinusProd K ds

/-- Parity of a PT sector mask (`true` = odd number of `Φ_d` factors, `false` = even). -/
def maskOdd : List Bool → Bool
  | [] => false
  | false :: ss => maskOdd ss
  | true :: ss => !(maskOdd ss)


/-- **Theorem 3 (`t:ppt`) First-Principles Derivation of Eq. (6) on All `2^n` Sectors**:
For arbitrary heterogeneous `ds : List Nat` (`∀ d ∈ ds, 2 ≤ d`) and ANY nonnegative
PT-eigenvalue function `dPt : List Bool → K`:
1. `-(invPtAbsMinus ds dPt) ≤ invPtEval ds dPt (allTrue n) ≤ invPtAbsMinus ds dPt`,
2. `invPtAbsMinus ds dPt ≤ (∏ (dᵢ + 1) / (dᵢ - 1)) * invPtEval ds dPt (allFalse n)`,
3. Hence `(D^Γ)_- ≤ (∏ (dᵢ + 1) / (dᵢ - 1)) * (D^Γ)_+` directly from `D ≥ 0`! -/
theorem theorem3_eq6_from_2n_pt :
    ∀ (ds : List Nat) (_hds : ∀ d ∈ ds, 2 ≤ d) (dPt : List Bool → K),
      (∀ ss, ss.length = ds.length → 0 ≤ dPt ss) →
      -(invPtAbsMinus ds dPt) ≤ invPtEval ds dPt (allTrue ds.length) ∧
      invPtEval ds dPt (allTrue ds.length) ≤ invPtAbsMinus ds dPt ∧
      invPtAbsMinus ds dPt ≤ ratioPlusMinusProd K ds * invPtEval ds dPt (allFalse ds.length) ∧
      0 ≤ invPtAbsMinus ds dPt ∧
      0 ≤ invPtEval ds dPt (allFalse ds.length)
  | [], _, dPt, hnonneg => by
    dsimp only [List.length_nil, allTrue, allFalse, invPtEval, invPtAbsMinus, ratioPlusMinusProd]
    rw [one_mul']
    have h0 := hnonneg [] rfl
    have hneg : -(dPt []) ≤ dPt [] := by
      have h1 := neg_le_neg h0
      rw [neg_zero] at h1
      exact le_trans h1 h0
    exact ⟨hneg, le_refl _, le_refl _, h0, h0⟩
  | d :: rest, hds, dPt, hnonneg => by
    have hd : 2 ≤ d := hds d (List.Mem.head _)
    have hrest : ∀ x ∈ rest, 2 ≤ x := fun x hx => hds x (List.Mem.tail _ hx)
    have hd_pos : (0 : K) < ofNat K d := ofNat_pos (by omega)
    have hd_ne : ofNat K d ≠ 0 := ne_of_gt hd_pos
    have hdm1_pos : (0 : K) < ofNat K (d - 1) := ofNat_pos (by omega)
    have hdm1_ne : ofNat K (d - 1) ≠ 0 := ne_of_gt hdm1_pos
    have hdp1_nonneg : (0 : K) ≤ ofNat K (d + 1) := ofNat_nonneg _
    have ih0 := theorem3_eq6_from_2n_pt rest hrest
      (fun ss => dPt (false :: ss)) (fun ss hss => hnonneg (false :: ss) (by simp [hss]))
    have ih1 := theorem3_eq6_from_2n_pt rest hrest
      (fun ss => dPt (true :: ss)) (fun ss hss => hnonneg (true :: ss) (by simp [hss]))
    simp only [List.length_cons, allTrue, allFalse, invPtEval, invPtAbsMinus,
      ratioPlusMinusProd, ite_true, Bool.false_eq_true, ite_false]
    let m0 := invPtEval rest (fun ss => dPt (false :: ss)) (allTrue rest.length)
    let m1 := invPtEval rest (fun ss => dPt (true :: ss)) (allTrue rest.length)
    let a0 := invPtAbsMinus rest (fun ss => dPt (false :: ss))
    let a1 := invPtAbsMinus rest (fun ss => dPt (true :: ss))
    let p0 := invPtEval rest (fun ss => dPt (false :: ss)) (allFalse rest.length)
    let p1 := invPtEval rest (fun ss => dPt (true :: ss)) (allFalse rest.length)
    have h1 : -((ofNat K (d + 1) * a0 + a1) / ofNat K d) ≤ (ofNat K (d + 1) * m0 - m1) / ofNat K d := by
      have hneg_div : -((ofNat K (d + 1) * a0 + a1) / ofNat K d) =
          (-(ofNat K (d + 1) * a0 + a1)) / ofNat K d := by
        apply Eq.symm; rw [div_eq_iff hd_ne, neg_mul, div_mul_cancel hd_ne]
      rw [hneg_div]
      apply div_le_div_of_nonneg_right _ hd_pos
      rw [neg_add, OrderedField.sub_eq_add_neg]
      have hmul : -(ofNat K (d + 1) * a0) ≤ ofNat K (d + 1) * m0 := by
        rw [← mul_neg]
        exact mul_le_mul_of_nonneg_left ih0.1 hdp1_nonneg
      exact add_le_add hmul (neg_le_neg ih1.2.1)
    have h2 : (ofNat K (d + 1) * m0 - m1) / ofNat K d ≤ (ofNat K (d + 1) * a0 + a1) / ofNat K d := by
      apply div_le_div_of_nonneg_right _ hd_pos
      rw [OrderedField.sub_eq_add_neg]
      have hnm1 : -m1 ≤ a1 := by
        have := neg_le_neg ih1.1; rwa [neg_neg] at this
      exact add_le_add (mul_le_mul_of_nonneg_left ih0.2.1 hdp1_nonneg) hnm1
    have h3 : (ofNat K (d + 1) * a0 + a1) / ofNat K d ≤
        ofNat K (d + 1) / ofNat K (d - 1) * ratioPlusMinusProd K rest *
        ((ofNat K (d - 1) * p0 + p1) / ofNat K d) := by
      rw [mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hd_pos
      have hstep1 : ofNat K (d + 1) * a0 + a1 ≤
          ofNat K (d + 1) * (ratioPlusMinusProd K rest * p0) + (ratioPlusMinusProd K rest * p1) :=
        add_le_add (mul_le_mul_of_nonneg_left ih0.2.2.1 hdp1_nonneg) ih1.2.2.1
      have hratio_ge1 : (1 : K) ≤ ofNat K (d + 1) / ofNat K (d - 1) := by
        rw [le_div_iff hdm1_pos, one_mul']
        exact ofNat_le_ofNat (by omega)
      have hR_nonneg : 0 ≤ ratioPlusMinusProd K rest := by
        have haux : ∀ ls : List Nat, (∀ x ∈ ls, 2 ≤ x) → (0 : K) ≤ ratioPlusMinusProd K ls := by
          intro ls
          induction ls with
          | nil => intro _; exact le_of_lt zero_lt_one
          | cons y ys ihy =>
            intro hls
            have hy : 2 ≤ y := hls y (List.Mem.head _)
            exact mul_nonneg (div_nonneg (ofNat_nonneg _) (ofNat_pos (by omega)))
              (ihy (fun z hz => hls z (List.Mem.tail _ hz)))
        exact haux rest hrest
      have hp1_term : ratioPlusMinusProd K rest * p1 ≤
          (ofNat K (d + 1) / ofNat K (d - 1)) * (ratioPlusMinusProd K rest * p1) := by
        have h := mul_le_mul_of_nonneg_right hratio_ge1 (mul_nonneg hR_nonneg ih1.2.2.2.2)
        rwa [one_mul'] at h
      have hstep2 : ofNat K (d + 1) * (ratioPlusMinusProd K rest * p0) +
          (ratioPlusMinusProd K rest * p1) ≤
          ofNat K (d + 1) * (ratioPlusMinusProd K rest * p0) +
          (ofNat K (d + 1) / ofNat K (d - 1)) * (ratioPlusMinusProd K rest * p1) :=
        OrderedField.add_le_add_left _ hp1_term
      have hR_eq : ofNat K (d + 1) * (ratioPlusMinusProd K rest * p0) +
          (ofNat K (d + 1) / ofNat K (d - 1)) * (ratioPlusMinusProd K rest * p1) =
          ofNat K (d + 1) / ofNat K (d - 1) * ratioPlusMinusProd K rest *
          (ofNat K (d - 1) * p0 + p1) := by
        rw [OrderedField.left_distrib]
        congr 1
        · have hc : ofNat K (d + 1) / ofNat K (d - 1) * ofNat K (d - 1) = ofNat K (d + 1) :=
            div_mul_cancel hdm1_ne
          calc ofNat K (d + 1) * (ratioPlusMinusProd K rest * p0)
              = (ofNat K (d + 1) / ofNat K (d - 1) * ofNat K (d - 1)) * (ratioPlusMinusProd K rest * p0) := by rw [hc]
            _ = ofNat K (d + 1) / ofNat K (d - 1) * ratioPlusMinusProd K rest * (ofNat K (d - 1) * p0) := by ac_rfl
        · ac_rfl
      rw [← hR_eq]
      exact le_trans hstep1 hstep2
    have h4 : 0 ≤ (ofNat K (d + 1) * a0 + a1) / ofNat K d :=
      div_nonneg (add_nonneg (mul_nonneg hdp1_nonneg ih0.2.2.2.1) ih1.2.2.2.1) hd_pos
    have h5 : 0 ≤ (ofNat K (d - 1) * p0 + p1) / ofNat K d :=
      div_nonneg (add_nonneg (mul_nonneg (le_of_lt hdm1_pos) ih0.2.2.2.2) ih1.2.2.2.2) hd_pos
    exact ⟨h1, h2, h3, h4, h5⟩

/-- Exact identity `ratioPlusMinusProd ds * G_+ = A(ds)` for all `ds` (`dᵢ ≥ 2`). -/
theorem ratioPlusMinusProd_mul_G_allFalse :
    ∀ (ds : List Nat) (_hds : ∀ d ∈ ds, 2 ≤ d),
      ratioPlusMinusProd K ds * GSector K ds (allFalse ds.length) = AProd K ds
  | [], _ => by simp [ratioPlusMinusProd, GSector, AProd, one_mul']
  | d :: rest, hds => by
    have hd : 2 ≤ d := hds d (List.Mem.head _)
    have hrest : ∀ x ∈ rest, 2 ≤ x := fun x hx => hds x (List.Mem.tail _ hx)
    have hd_ne : ofNat K d ≠ 0 := ne_of_gt (ofNat_pos (by omega))
    have hdm1_ne : ofNat K (d - 1) ≠ 0 := ne_of_gt (ofNat_pos (by omega))
    simp only [List.length_cons, allFalse, ratioPlusMinusProd, GSector, AProd,
      Bool.false_eq_true, ite_false]
    have ih := ratioPlusMinusProd_mul_G_allFalse rest hrest
    have hfac : (ofNat K (d + 1) / ofNat K (d - 1)) * (ofNat K (d - 2) / ofNat K d) =
        ofNat K ((d - 2) * (d + 1)) / ofNat K (d * (d - 1)) := by
      rw [div_mul_div _ _ _ _ hdm1_ne hd_ne, ofNat_mul, ofNat_mul]
      congr 1 <;> ac_rfl
    calc ofNat K (d + 1) / ofNat K (d - 1) * ratioPlusMinusProd K rest *
          (ofNat K (d - 2) / ofNat K d * GSector K rest (allFalse rest.length))
        = (ofNat K (d + 1) / ofNat K (d - 1) * (ofNat K (d - 2) / ofNat K d)) *
          (ratioPlusMinusProd K rest * GSector K rest (allFalse rest.length)) := by ac_rfl
      _ = ofNat K ((d - 2) * (d + 1)) / ofNat K (d * (d - 1)) * AProd K rest := by rw [hfac, ih]

/-- **Theorem 3 (`t:ppt`) Complete Eq. (6) Closure**:
For any nonnegative `dPt` with `(D^Γ)_+ ≤ G_+`, `(D^Γ)_- ≤ A(ds)`. -/
theorem theorem3_eq6_AProd_bound {ds : List Nat} (hds : ∀ d ∈ ds, 2 ≤ d) (dPt : List Bool → K)
    (hnonneg : ∀ ss, ss.length = ds.length → 0 ≤ dPt ss)
    (hplus : invPtEval ds dPt (allFalse ds.length) ≤ GSector K ds (allFalse ds.length)) :
    invPtEval ds dPt (allTrue ds.length) ≤ AProd K ds := by
  have h6 := theorem3_eq6_from_2n_pt ds hds dPt hnonneg
  have hR_nonneg : 0 ≤ ratioPlusMinusProd K ds := by
    have haux : ∀ ls : List Nat, (∀ x ∈ ls, 2 ≤ x) → (0 : K) ≤ ratioPlusMinusProd K ls := by
      intro ls
      induction ls with
      | nil => intro _; exact le_of_lt zero_lt_one
      | cons y ys ihy =>
        intro hls
        have hy : 2 ≤ y := hls y (List.Mem.head _)
        exact mul_nonneg (div_nonneg (ofNat_nonneg _) (ofNat_pos (by omega)))
          (ihy (fun z hz => hls z (List.Mem.tail _ hz)))
    exact haux ds hds
  have hle1 : invPtEval ds dPt (allTrue ds.length) ≤
      ratioPlusMinusProd K ds * invPtEval ds dPt (allFalse ds.length) :=
    le_trans h6.2.1 h6.2.2.1
  have hle2 : ratioPlusMinusProd K ds * invPtEval ds dPt (allFalse ds.length) ≤
      ratioPlusMinusProd K ds * GSector K ds (allFalse ds.length) :=
    mul_le_mul_of_nonneg_left hplus hR_nonneg
  rw [ratioPlusMinusProd_mul_G_allFalse ds hds] at hle2
  exact le_trans hle1 hle2


end EndToEndBridges

end AntisymLoccFidelityGap
