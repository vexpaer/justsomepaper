import OddGramian.Field
import OddGramian.RingNorm

namespace OddGramian

structure Poly (K : Type) where
  coeff : Nat → K

namespace Poly

@[ext]
theorem ext {K : Type} {p q : Poly K} (h : ∀ i, p.coeff i = q.coeff i) : p = q := by
  cases p; cases q; simp only [mk.injEq]; funext i; exact h i

section Ops

variable {K : Type} [LinOrderedField K]

def C (a : K) : Poly K := ⟨fun i => if i = 0 then a else 0⟩
def X : Poly K := ⟨fun i => if i = 1 then 1 else 0⟩
def Xpow (k : Nat) : Poly K := ⟨fun i => if i = k then 1 else 0⟩

def add (p q : Poly K) : Poly K := ⟨fun i => p.coeff i + q.coeff i⟩
def neg (p : Poly K) : Poly K := ⟨fun i => -p.coeff i⟩
def sub (p q : Poly K) : Poly K := add p (neg q)
def smul (c : K) (p : Poly K) : Poly K := ⟨fun i => c * p.coeff i⟩
def mulX (p : Poly K) : Poly K := ⟨fun i => match i with | 0 => 0 | k + 1 => p.coeff k⟩
def mulLinear (p : Poly K) (a : K) : Poly K := sub (mulX p) (smul a p)

def mul (p q : Poly K) : Poly K :=
  ⟨fun k => finSum (fun i : Fin (k + 1) => p.coeff i.val * q.coeff (k - i.val))⟩

def deriv (p : Poly K) : Poly K :=
  ⟨fun i => natCast (i + 1) * p.coeff (i + 1)⟩

def eval (p : Poly K) (d : Nat) (x : K) : K :=
  finSum (fun i : Fin (d + 1) => p.coeff i.val * x ^ i.val)

@[simp] theorem C_coeff_zero (a : K) : (C a).coeff 0 = a := rfl
@[simp] theorem C_coeff_succ (a : K) (k : Nat) : (C a).coeff (k + 1) = 0 := rfl
@[simp] theorem Xpow_coeff (k i : Nat) : (Xpow k : Poly K).coeff i = if i = k then 1 else 0 := rfl
@[simp] theorem add_coeff (p q : Poly K) (i : Nat) : (add p q).coeff i = p.coeff i + q.coeff i := rfl
@[simp] theorem neg_coeff (p : Poly K) (i : Nat) : (neg p).coeff i = -p.coeff i := rfl
@[simp] theorem sub_coeff (p q : Poly K) (i : Nat) : (sub p q).coeff i = p.coeff i - q.coeff i := rfl
@[simp] theorem smul_coeff (c : K) (p : Poly K) (i : Nat) : (smul c p).coeff i = c * p.coeff i := rfl
@[simp] theorem mulX_coeff_zero (p : Poly K) : (mulX p).coeff 0 = 0 := rfl
@[simp] theorem mulX_coeff_succ (p : Poly K) (k : Nat) : (mulX p).coeff (k + 1) = p.coeff k := rfl
@[simp] theorem deriv_coeff (p : Poly K) (i : Nat) : (deriv p).coeff i = natCast (i + 1) * p.coeff (i + 1) := rfl

theorem mulLinear_coeff_zero (p : Poly K) (a : K) :
    (mulLinear p a).coeff 0 = -(a * p.coeff 0) := by
  simp [mulLinear, sub_eq_add_neg, zero_add]

theorem mulLinear_coeff_succ (p : Poly K) (a : K) (k : Nat) :
    (mulLinear p a).coeff (k + 1) = p.coeff k - a * p.coeff (k + 1) := by
  simp [mulLinear, sub_eq_add_neg]

def prodLinear {m : Nat} (r : Fin m → K) : Poly K :=
  match m with
  | 0 => C 1
  | k + 1 => mulLinear (prodLinear (fun i : Fin k => r ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                       (r ⟨k, Nat.lt_succ_self k⟩)

theorem prodLinear_coeff_gt {m : Nat} (r : Fin m → K) :
    ∀ j, m < j → (prodLinear r).coeff j = 0 := by
  induction m with
  | zero =>
    intro j hj
    cases j with
    | zero => contradiction
    | succ k => simp [prodLinear]
  | succ k ih =>
    intro j hj
    cases j with
    | zero => contradiction
    | succ j' =>
      unfold prodLinear
      rw [mulLinear_coeff_succ]
      have hj1 : k < j' := Nat.lt_of_succ_lt_succ hj
      have hj2 : k < j' + 1 := Nat.lt_trans hj1 (Nat.lt_succ_self j')
      rw [ih _ j' hj1, ih _ (j' + 1) hj2, mul_zero, sub_self]

theorem prodLinear_coeff_top {m : Nat} (r : Fin m → K) :
    (prodLinear r).coeff m = 1 := by
  induction m with
  | zero => simp [prodLinear]
  | succ k ih =>
    unfold prodLinear
    rw [mulLinear_coeff_succ, ih, prodLinear_coeff_gt _ (k + 1) (Nat.lt_succ_self k),
        mul_zero, sub_eq_add_neg, neg_zero, add_zero]

theorem prodLinear_coeff_sub1 {m : Nat} (r : Fin m → K) (hm : 1 ≤ m) :
    (prodLinear r).coeff (m - 1) = - finSum r := by
  induction m with
  | zero => contradiction
  | succ k ih =>
    cases k with
    | zero =>
      unfold prodLinear
      rw [Nat.succ_sub_one, mulLinear_coeff_zero]
      simp [prodLinear, finSum, zero_add, mul_one]
    | succ k' =>
      unfold prodLinear
      rw [Nat.succ_sub_one, mulLinear_coeff_succ]
      have ih' := ih (fun i => r ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (Nat.succ_pos k')
      rw [Nat.succ_sub_one] at ih'
      rw [ih', prodLinear_coeff_top, mul_one, sub_eq_add_neg]
      change -(finSum fun i : Fin (k' + 1) => r ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
             -r ⟨k' + 1, Nat.lt_succ_self (k' + 1)⟩ = -finSum r
      have hf : finSum r = (finSum fun i : Fin (k' + 1) => r ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
                           r ⟨k' + 1, Nat.lt_succ_self (k' + 1)⟩ := rfl
      rw [hf, neg_add]

theorem prodLinear_coeff_sub2 {m : Nat} (r : Fin m → K) (hm : 2 ≤ m) :
    (2 : K) * (prodLinear r).coeff (m - 2) =
      finSum r * finSum r - finSum (fun i => r i * r i) := by
  induction m with
  | zero => contradiction
  | succ k ih =>
    cases k with
    | zero => contradiction
    | succ k' =>
      cases k' with
      | zero =>
        -- m = 2
        unfold prodLinear
        change (2 : K) * (mulLinear (mulLinear (C 1) (r ⟨0, by decide⟩)) (r ⟨1, by decide⟩)).coeff 0 = _
        rw [mulLinear_coeff_zero, mulLinear_coeff_zero, C_coeff_zero, mul_one, mul_neg, mul_neg, mul_neg, neg_neg]
        have hs : finSum r = r ⟨0, by decide⟩ + r ⟨1, by decide⟩ := by
          change ((0 : K) + r ⟨0, by decide⟩) + r ⟨1, by decide⟩ = _
          rw [zero_add]
        have hq : finSum (fun i => r i * r i) =
            r ⟨0, by decide⟩ * r ⟨0, by decide⟩ + r ⟨1, by decide⟩ * r ⟨1, by decide⟩ := by
          change ((0 : K) + r ⟨0, by decide⟩ * r ⟨0, by decide⟩) + r ⟨1, by decide⟩ * r ⟨1, by decide⟩ = _
          rw [zero_add]
        rw [hs, hq]
        let env : Nat → K := fun n => match n with | 0 => r ⟨0, by decide⟩ | _ => r ⟨1, by decide⟩
        have h2 : (2 : K) = intCast 2 := rfl
        rw [h2]
        exact RingNorm.eq_of_normR env
          (.mul (.const 2) (.mul (.var 1) (.var 0)))
          (.add (.mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1)))
                (.neg (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))))
          rfl
      | succ k'' =>
        -- m = k'' + 3
        let rPrev : Fin (k'' + 2) → K := fun i => r ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        let a : K := r ⟨k'' + 2, Nat.lt_succ_self (k'' + 2)⟩
        have ih' := ih rPrev (Nat.le_add_left 2 k'')
        change (2 : K) * (mulLinear (prodLinear rPrev) a).coeff (k'' + 1) = _
        rw [mulLinear_coeff_succ]
        have hc1 : (prodLinear rPrev).coeff (k'' + 1) = - finSum rPrev :=
          prodLinear_coeff_sub1 rPrev (Nat.succ_pos (k'' + 1))
        change (2 : K) * (prodLinear rPrev).coeff k'' = _ at ih'
        rw [hc1, mul_sub, ih']
        have hs : finSum r = finSum rPrev + a := rfl
        have hq : finSum (fun i => r i * r i) = finSum (fun i => rPrev i * rPrev i) + a * a := rfl
        rw [hs, hq]
        let env : Nat → K := fun n => match n with
          | 0 => finSum rPrev
          | 1 => finSum (fun i => rPrev i * rPrev i)
          | _ => a
        have h2 : (2 : K) = intCast 2 := rfl
        rw [h2]
        exact RingNorm.eq_of_normR env
          (.add (.add (.mul (.var 0) (.var 0)) (.neg (.var 1)))
                (.neg (.mul (.const 2) (.mul (.var 2) (.neg (.var 0))))))
          (.add (.mul (.add (.var 0) (.var 2)) (.add (.var 0) (.var 2)))
                (.neg (.add (.var 1) (.mul (.var 2) (.var 2)))))
          rfl

theorem prodLinear_eq_Xpow_of_all_zero {m : Nat} (r : Fin m → K) (hr : ∀ i, r i = 0) :
    prodLinear r = Xpow m := by
  induction m with
  | zero =>
    ext i; cases i <;> simp [prodLinear]
  | succ k ih =>
    unfold prodLinear
    rw [ih _ (fun i => hr _)]
    rw [hr ⟨k, Nat.lt_succ_self k⟩]
    ext i
    cases i with
    | zero => rw [mulLinear_coeff_zero, zero_mul, neg_zero]; rfl
    | succ j =>
      rw [mulLinear_coeff_succ, zero_mul, sub_eq_add_neg, neg_zero, add_zero]; simp [Xpow_coeff]

/-- Universal Newton-identity obstruction: if a monic degree-m polynomial has
    vanishing (m-1) and (m-2) coefficients yet some nonzero lower coefficient,
    it cannot split into linear factors over any linearly ordered field K. -/
theorem not_prodLinear_of_vanishing_top2 {m : Nat} (hm : 2 ≤ m) (P : Poly K)
    (hc1 : P.coeff (m - 1) = 0) (hc2 : P.coeff (m - 2) = 0)
    (hnz : ∃ j, j < m ∧ P.coeff j ≠ 0) :
    ∀ r : Fin m → K, P ≠ prodLinear r := by
  intro r hEq
  have hr1 : finSum r = 0 := by
    have h := prodLinear_coeff_sub1 r (Nat.le_trans (by decide : 1 ≤ 2) hm)
    rw [← hEq, hc1] at h
    have h' := congrArg (- ·) h.symm
    change -(-finSum r) = -(0 : K) at h'
    rwa [neg_zero, neg_neg] at h'
  have hr2 : finSum (fun i => r i * r i) = 0 := by
    have h := prodLinear_coeff_sub2 r hm
    rw [← hEq, hc2, hr1, mul_zero, zero_mul, sub_eq_add_neg, zero_add] at h
    have h' := congrArg (- ·) h.symm
    change -(-finSum (fun i => r i * r i)) = -(0 : K) at h'
    rwa [neg_zero, neg_neg] at h'
  have hall : ∀ i, r i = 0 := (finSum_sq_eq_zero_iff r).mp hr2
  have hX : prodLinear r = Xpow m := prodLinear_eq_Xpow_of_all_zero r hall
  rcases hnz with ⟨j, hj, hpj⟩
  have h0 : P.coeff j = 0 := by
    rw [hEq, hX, Xpow_coeff, ite_eq_right]
    intro hjeq
    exact absurd hjeq (Nat.ne_of_lt hj)
  exact hpj h0


def cubicDisc (b c d : K) : K :=
  b * b * c * c - 4 * c * c * c - 4 * b * b * b * d - 27 * d * d + 18 * b * c * d

private def shiftE0 : RingNorm.RExpr := .var 0
private def shiftE1 : RingNorm.RExpr := .var 1
private def shiftE2 : RingNorm.RExpr := .var 2
private def shiftEb : RingNorm.RExpr := .sub shiftE0 (.mul (.const 3) shiftE2)
private def shiftEc : RingNorm.RExpr :=
  .add (.sub shiftE1 (.mul (.mul (.const 2) shiftE0) shiftE2)) (.mul (.mul (.const 3) shiftE2) shiftE2)
private def shiftEd : RingNorm.RExpr :=
  .sub (.add (.mul (.neg shiftE1) shiftE2) (.mul (.mul shiftE0 shiftE2) shiftE2))
       (.mul (.mul shiftE2 shiftE2) shiftE2)

private def shiftLhs : RingNorm.RExpr :=
  .add (.add (.sub (.sub (.mul (.mul (.mul shiftEb shiftEb) shiftEc) shiftEc)
    (.mul (.mul (.mul (.const 4) shiftEc) shiftEc) shiftEc))
    (.mul (.mul (.mul (.mul (.const 4) shiftEb) shiftEb) shiftEb) shiftEd))
    (.neg (.mul (.mul (.const 27) shiftEd) shiftEd)))
    (.mul (.mul (.mul (.const 18) shiftEb) shiftEc) shiftEd)

private def shiftRhs : RingNorm.RExpr :=
  .mul (.mul (.sub (.mul shiftE0 shiftE0) (.mul (.const 4) shiftE1)) shiftE1) shiftE1

private theorem shift_norm_eq : RingNorm.normR shiftLhs = RingNorm.normR shiftRhs := rfl

theorem cubicDisc_shift (b1 c1 t : K) :
    cubicDisc (b1 - 3 * t) (c1 - 2 * b1 * t + 3 * t * t) (-c1 * t + b1 * t * t - t * t * t) =
      (b1 * b1 - 4 * c1) * c1 * c1 := by
  let env : Nat → K := fun n => match n with | 0 => b1 | 1 => c1 | _ => t
  have h2 : (2 : K) = intCast 2 := rfl
  have h3 : (3 : K) = intCast 3 := rfl
  have h4 : (4 : K) = intCast 4 := rfl
  have h18 : (18 : K) = intCast 18 := rfl
  have h27 : (27 : K) = intCast 27 := rfl
  unfold cubicDisc
  rw [h2, h3, h4, h18, h27]
  exact RingNorm.eq_of_normR env shiftLhs shiftRhs shift_norm_eq

theorem cubicDisc_of_roots (r0 r1 r2 : K) :
    cubicDisc (-(r0 + r1 + r2)) (r0 * r1 + r0 * r2 + r1 * r2) (-(r0 * r1 * r2)) =
      ((r0 - r1) * (r0 - r2) * (r1 - r2)) * ((r0 - r1) * (r0 - r2) * (r1 - r2)) := by
  let a := r0 - r2
  let b0 := r1 - r2
  let b1 := -(a + b0)
  let c1 := a * b0
  let env3 : Nat → K := fun n => match n with | 0 => r0 | 1 => r1 | _ => r2
  have h2 : (2 : K) = intCast 2 := rfl
  have h3 : (3 : K) = intCast 3 := rfl
  have h4 : (4 : K) = intCast 4 := rfl
  have hb : -(r0 + r1 + r2) = b1 - 3 * r2 := by
    rw [h3]
    let ea : RingNorm.RExpr := .sub (.var 0) (.var 2)
    let eb0 : RingNorm.RExpr := .sub (.var 1) (.var 2)
    exact RingNorm.eq_of_normR env3
      (.neg (.add (.add (.var 0) (.var 1)) (.var 2)))
      (.sub (.neg (.add ea eb0)) (.mul (.const 3) (.var 2))) rfl
  have hc : r0 * r1 + r0 * r2 + r1 * r2 = c1 - 2 * b1 * r2 + 3 * r2 * r2 := by
    rw [h2, h3]
    let ea : RingNorm.RExpr := .sub (.var 0) (.var 2)
    let eb0 : RingNorm.RExpr := .sub (.var 1) (.var 2)
    let eb1 : RingNorm.RExpr := .neg (.add ea eb0)
    let ec1 : RingNorm.RExpr := .mul ea eb0
    exact RingNorm.eq_of_normR env3
      (.add (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))) (.mul (.var 1) (.var 2)))
      (.add (.sub ec1 (.mul (.mul (.const 2) eb1) (.var 2))) (.mul (.mul (.const 3) (.var 2)) (.var 2))) rfl
  have hd : -(r0 * r1 * r2) = -c1 * r2 + b1 * r2 * r2 - r2 * r2 * r2 := by
    let ea : RingNorm.RExpr := .sub (.var 0) (.var 2)
    let eb0 : RingNorm.RExpr := .sub (.var 1) (.var 2)
    let eb1 : RingNorm.RExpr := .neg (.add ea eb0)
    let ec1 : RingNorm.RExpr := .mul ea eb0
    exact RingNorm.eq_of_normR env3
      (.neg (.mul (.mul (.var 0) (.var 1)) (.var 2)))
      (.sub (.add (.mul (.neg ec1) (.var 2)) (.mul (.mul eb1 (.var 2)) (.var 2)))
            (.mul (.mul (.var 2) (.var 2)) (.var 2))) rfl
  rw [hb, hc, hd, cubicDisc_shift]
  have hdiff : r0 - r1 = a - b0 := by
    exact RingNorm.eq_of_normR env3
      (.sub (.var 0) (.var 1))
      (.sub (.sub (.var 0) (.var 2)) (.sub (.var 1) (.var 2))) rfl
  rw [hdiff]
  let env2 : Nat → K := fun n => match n with | 0 => a | _ => b0
  rw [h4]
  exact RingNorm.eq_of_normR env2
    (.mul (.mul (.sub (.mul (.neg (.add (.var 0) (.var 1))) (.neg (.add (.var 0) (.var 1))))
                      (.mul (.const 4) (.mul (.var 0) (.var 1))))
                (.mul (.var 0) (.var 1)))
          (.mul (.var 0) (.var 1)))
    (.mul (.mul (.mul (.sub (.var 0) (.var 1)) (.var 0)) (.var 1))
          (.mul (.mul (.sub (.var 0) (.var 1)) (.var 0)) (.var 1)))
    rfl

theorem not_prodLinear_three_of_cubicDisc_neg (P : Poly K)
    (hneg : cubicDisc (P.coeff 2) (P.coeff 1) (P.coeff 0) < 0) :
    ∀ r : Fin 3 → K, P ≠ prodLinear r := by
  intro r hEq
  let r0 := r ⟨0, by decide⟩
  let r1 := r ⟨1, by decide⟩
  let r2 := r ⟨2, by decide⟩
  have hc2 : P.coeff 2 = -(r0 + r1 + r2) := by
    rw [hEq]
    have h := prodLinear_coeff_sub1 r (by decide)
    rw [show (3 - 1 : Nat) = 2 from rfl] at h
    rw [h]; congr 1
    unfold finSum; unfold finSum; unfold finSum; unfold finSum
    rw [zero_add, add_assoc]
  have hc1 : P.coeff 1 = r0 * r1 + r0 * r2 + r1 * r2 := by
    rw [hEq]
    change (mulLinear (mulLinear (mulLinear (C 1) r0) r1) r2).coeff 1 = _
    rw [mulLinear_coeff_succ, mulLinear_coeff_zero, mulLinear_coeff_zero, C_coeff_zero, mul_one]
    rw [mulLinear_coeff_succ, mulLinear_coeff_succ, mulLinear_coeff_zero, C_coeff_zero, C_coeff_succ]
    rw [mul_one, mul_zero, sub_eq_add_neg (1 : K) 0, neg_zero, add_zero, sub_eq_add_neg, sub_eq_add_neg]
    let env : Nat → K := fun n => match n with | 0 => r0 | 1 => r1 | _ => r2
    exact RingNorm.eq_of_normR env
      (.add (.neg (.mul (.var 1) (.neg (.var 0))))
            (.neg (.mul (.var 2) (.add (.neg (.var 0)) (.neg (.mul (.var 1) (.const 1)))))))
      (.add (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))) (.mul (.var 1) (.var 2)))
      rfl
  have hc0 : P.coeff 0 = -(r0 * r1 * r2) := by
    rw [hEq]
    change (mulLinear (mulLinear (mulLinear (C 1) r0) r1) r2).coeff 0 = _
    rw [mulLinear_coeff_zero, mulLinear_coeff_zero, mulLinear_coeff_zero, C_coeff_zero, mul_one]
    let env : Nat → K := fun n => match n with | 0 => r0 | 1 => r1 | _ => r2
    exact RingNorm.eq_of_normR env
      (.neg (.mul (.var 2) (.neg (.mul (.var 1) (.neg (.var 0))))))
      (.neg (.mul (.mul (.var 0) (.var 1)) (.var 2)))
      rfl
  rw [hc2, hc1, hc0, cubicDisc_of_roots] at hneg
  have hsq : (0 : K) ≤ ((r0 - r1) * (r0 - r2) * (r1 - r2)) * ((r0 - r1) * (r0 - r2) * (r1 - r2)) := by
    rcases LinOrderedField.le_total 0 ((r0 - r1) * (r0 - r2) * (r1 - r2)) with h | h
    · exact LinOrderedField.mul_nonneg _ _ h h
    · have hn : (0 : K) ≤ -((r0 - r1) * (r0 - r2) * (r1 - r2)) := by
        have h1 : (-((r0 - r1) * (r0 - r2) * (r1 - r2))) + ((r0 - r1) * (r0 - r2) * (r1 - r2)) ≤
            (-((r0 - r1) * (r0 - r2) * (r1 - r2))) + 0 :=
          LinOrderedField.add_le_add_left _ _ (-((r0 - r1) * (r0 - r2) * (r1 - r2))) h
        rwa [neg_add_cancel, add_zero] at h1
      have h2 : (0 : K) ≤ (-((r0 - r1) * (r0 - r2) * (r1 - r2))) * (-((r0 - r1) * (r0 - r2) * (r1 - r2))) :=
        LinOrderedField.mul_nonneg _ _ hn hn
      rwa [neg_mul_neg] at h2
  exact ((LinOrderedField.lt_iff_le_not_le _ _).mp hneg).2 hsq

end Ops

end Poly

end OddGramian
