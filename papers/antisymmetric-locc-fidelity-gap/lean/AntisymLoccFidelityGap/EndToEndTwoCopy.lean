import AntisymLoccFidelityGap.EndToEndPptTransform

namespace AntisymLoccFidelityGap

namespace EndToEndBridges

open OrderedField
open LoccFidelityGap
open SingleCopySepLocc
open MultiCopyPpt
open OptimalExpectedEntropy

variable {K : Type} [OrderedField K]

/-! ## Section 4: Two-Copy Crossing & Full Corollary 2 Exact PT Closure (Section 5.1) -/

/-- Exact bridge between general `KThreshold K [d, d]` and explicit `twoCopyCrossing K d`:
for all `d ≥ 3`, `KThreshold K [d, d] = d + 1 + 1 / (d² - d - 1)`. -/
private theorem twoCopyCrossing_nat_id (d : Nat) (hd : 3 ≤ d) :
    d * d - d - 1 + (d + 1) * (d - 1) * (d - 1) = (d + 1) * (d * d - d - 1) + 1 := by
  obtain ⟨p, rfl⟩ : ∃ p, d = p + 3 := ⟨d - 3, by omega⟩
  have h1 : (p + 3) * (p + 3) - (p + 3) - 1 = p * p + 5 * p + 5 := by
    have : (p + 3) * (p + 3) = p * p + 5 * p + 5 + (p + 3) + 1 := by grind
    omega
  have h2 : p + 3 - 1 = p + 2 := by omega
  rw [h1, h2]
  grind

private theorem corollary2_hc_nat_id (d : Nat) (hd : 3 ≤ d) :
    8 * d * (d * d - 1) = 8 * d + 8 * (d * d * d - 2 * d) := by
  obtain ⟨p, rfl⟩ : ∃ p, d = p + 3 := ⟨d - 3, by omega⟩
  have h1 : (p + 3) * (p + 3) - 1 = p * p + 6 * p + 8 := by
    have : (p + 3) * (p + 3) = p * p + 6 * p + 8 + 1 := by grind
    omega
  have h2 : (p + 3) * (p + 3) * (p + 3) - 2 * (p + 3) = p * p * p + 9 * p * p + 25 * p + 21 := by
    have : (p + 3) * (p + 3) * (p + 3) = p * p * p + 9 * p * p + 25 * p + 21 + 2 * (p + 3) := by grind
    omega
  rw [h1, h2]
  grind

theorem twoCopyCrossing_eq_KThreshold {d : Nat} (hd : 3 ≤ d) :
    KThreshold K [d, d] = twoCopyCrossing K d := by
  unfold KThreshold twoCopyCrossing
  simp only [TProd, AProd, mul_one]
  have hd_pos : (0 : K) < ofNat K d := ofNat_pos (by omega)
  have hdm1_pos : (0 : K) < ofNat K (d - 1) := ofNat_pos (by omega)
  have hd_ne : ofNat K d ≠ 0 := ne_of_gt hd_pos
  have hdm1_ne : ofNat K (d - 1) ≠ 0 := ne_of_gt hdm1_pos
  have hd2_ne : ofNat K (d * d) ≠ 0 := ne_of_gt (ofNat_pos (Nat.mul_pos (by omega) (by omega)))
  have hddm1_ne : ofNat K (d * (d - 1)) ≠ 0 := ne_of_gt (ofNat_pos (Nat.mul_pos (by omega) (by omega)))
  have hd2dm1_ne : ofNat K (d * d - d - 1) ≠ 0 := ne_of_gt (ofNat_pos (by
    have : 3 * d ≤ d * d := Nat.mul_le_mul_right d hd; omega))
  -- Compute T([d, d]) - 1 = 4(d + 1) / d² and 1 - A([d, d]) = 4(d² - d - 1) / (d² (d - 1)²)
  have hT_eq : ofNat K (d + 2) / ofNat K d * (ofNat K (d + 2) / ofNat K d) =
      ofNat K ((d + 2) * (d + 2)) / ofNat K (d * d) := by
    rw [div_mul_div _ _ _ _ hd_ne hd_ne, ← ofNat_mul, ← ofNat_mul]
  have hA_eq : ofNat K ((d - 2) * (d + 1)) / ofNat K (d * (d - 1)) *
      (ofNat K ((d - 2) * (d + 1)) / ofNat K (d * (d - 1))) =
      ofNat K (((d - 2) * (d + 1)) * ((d - 2) * (d + 1))) /
      ofNat K ((d * (d - 1)) * (d * (d - 1))) := by
    rw [div_mul_div _ _ _ _ hddm1_ne hddm1_ne, ← ofNat_mul, ← ofNat_mul]
  rw [hT_eq, hA_eq]
  have hnum_eq : ofNat K ((d + 2) * (d + 2)) / ofNat K (d * d) - 1 =
      ofNat K (4 * (d + 1)) / ofNat K (d * d) := by
    rw [← div_self hd2_ne, ← sub_div]
    congr 1
    have hnat : (d + 2) * (d + 2) = 4 * (d + 1) + d * d := by
      obtain ⟨p, rfl⟩ : ∃ p, d = p + 3 := ⟨d - 3, by omega⟩
      simp [Nat.add_mul, Nat.mul_add]; omega
    rw [hnat, ofNat_add, add_sub_cancel]
  have hden_ne : ofNat K ((d * (d - 1)) * (d * (d - 1))) ≠ 0 :=
    ne_of_gt (ofNat_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega))
      (Nat.mul_pos (by omega) (by omega))))
  have hden_eq : 1 - ofNat K (((d - 2) * (d + 1)) * ((d - 2) * (d + 1))) /
      ofNat K ((d * (d - 1)) * (d * (d - 1))) =
      ofNat K (4 * (d * d - d - 1)) / ofNat K ((d * (d - 1)) * (d * (d - 1))) := by
    rw [← div_self hden_ne, ← sub_div]
    congr 1
    have hnat : (d * (d - 1)) * (d * (d - 1)) =
        4 * (d * d - d - 1) + ((d - 2) * (d + 1)) * ((d - 2) * (d + 1)) := by
      obtain ⟨p, rfl⟩ : ∃ p, d = p + 3 := ⟨d - 3, by omega⟩
      grind
    rw [hnat, ofNat_add, add_sub_cancel]
  have hsplit_TA :
      (ofNat K ((d + 2) * (d + 2)) / ofNat K (d * d) -
        ofNat K (((d - 2) * (d + 1)) * ((d - 2) * (d + 1))) /
          ofNat K ((d * (d - 1)) * (d * (d - 1)))) /
      (1 - ofNat K (((d - 2) * (d + 1)) * ((d - 2) * (d + 1))) /
        ofNat K ((d * (d - 1)) * (d * (d - 1)))) =
      1 + (ofNat K ((d + 2) * (d + 2)) / ofNat K (d * d) - 1) /
      (1 - ofNat K (((d - 2) * (d + 1)) * ((d - 2) * (d + 1))) /
        ofNat K ((d * (d - 1)) * (d * (d - 1)))) := by
    have hD_ne : 1 - ofNat K (((d - 2) * (d + 1)) * ((d - 2) * (d + 1))) /
        ofNat K ((d * (d - 1)) * (d * (d - 1))) ≠ 0 := by
      rw [hden_eq]
      exact ne_of_gt (div_pos (ofNat_pos (Nat.mul_pos (by omega) (by
        have : 3 * d ≤ d * d := Nat.mul_le_mul_right d hd; omega)))
        (ofNat_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega))
          (Nat.mul_pos (by omega) (by omega)))))
    have hnum_split :
        ofNat K ((d + 2) * (d + 2)) / ofNat K (d * d) -
          ofNat K (((d - 2) * (d + 1)) * ((d - 2) * (d + 1))) /
            ofNat K ((d * (d - 1)) * (d * (d - 1))) =
        (1 - ofNat K (((d - 2) * (d + 1)) * ((d - 2) * (d + 1))) /
          ofNat K ((d * (d - 1)) * (d * (d - 1)))) +
        (ofNat K ((d + 2) * (d + 2)) / ofNat K (d * d) - 1) := by
      simp only [OrderedField.sub_eq_add_neg]
      refine Eq.trans (b :=
        (ofNat K ((d + 2) * (d + 2)) / ofNat K (d * d) +
          -(ofNat K (((d - 2) * (d + 1)) * ((d - 2) * (d + 1))) /
            ofNat K ((d * (d - 1)) * (d * (d - 1))))) + (1 + -1)) ?_ ?_
      · rw [add_neg_cancel', add_zero]
      · ac_rfl
    rw [hnum_split, add_div, div_self hD_ne]
  rw [hsplit_TA, hnum_eq, hden_eq]
  -- Now: 1 + (4(d+1)/d²) / (4(d²-d-1)/(d²(d-1)²)) = (d+1) + 1/(d²-d-1)
  have h4ddm1_ne : ofNat K (4 * (d * d - d - 1)) ≠ 0 :=
    ne_of_gt (ofNat_pos (Nat.mul_pos (by omega) (by
      have : 3 * d ≤ d * d := Nat.mul_le_mul_right d hd; omega)))
  have hfrac : (ofNat K (4 * (d + 1)) / ofNat K (d * d)) /
      (ofNat K (4 * (d * d - d - 1)) / ofNat K ((d * (d - 1)) * (d * (d - 1)))) =
      ofNat K ((d + 1) * (d - 1) * (d - 1)) / ofNat K (d * d - d - 1) := by
    rw [div_div_div_eq _ _ _ _ hd2_ne hden_ne h4ddm1_ne,
      div_eq_div_iff (mul_ne_zero hd2_ne h4ddm1_ne) hd2dm1_ne,
      ← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul]
    congr 1
    cases d with
    | zero => omega
    | succ k =>
      cases k with
      | zero => omega
      | succ n => simp [Nat.add_mul, Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]; omega
  rw [hfrac]
  -- 1 + (d+1)(d-1)² / (d²-d-1) = (d+1) + 1 / (d²-d-1)
  rw [one_add_div_eq _ _ hd2dm1_ne, add_div_eq_add_div_of_same_den _ _ _ hd2dm1_ne]
  congr 1
  rw [← ofNat_add, ← ofNat_mul, ← ofNat_one, ← ofNat_add]
  congr 1
  exact twoCopyCrossing_nat_id d hd
where
  add_div_eq_add_div_of_same_den (a b c : K) (hc : c ≠ 0) :
      a + b / c = (a * c + b) / c := by
    apply Eq.symm; rw [div_eq_iff hc, right_distrib, div_mul_cancel hc]
  one_add_div_eq (a b : K) (hb : b ≠ 0) :
      1 + a / b = (b + a) / b := by
    rw [add_div, div_self hb]
  div_div_div_eq (a b c e : K) (hb : b ≠ 0) (he : e ≠ 0) (hc : c ≠ 0) :
      (a / b) / (c / e) = (a * e) / (b * c) := by
    have hce : c / e ≠ 0 := by
      intro h0
      have h1 : c = 0 := by
        have := congrArg (· * e) h0
        rwa [div_mul_cancel he, zero_mul] at this
      exact hc h1
    rw [div_eq_iff hce, div_mul_div _ _ _ _ (mul_ne_zero hb hc) he,
      div_eq_div_iff hb (mul_ne_zero (mul_ne_zero hb hc) he)]
    ac_rfl

/-- Symmetric-sector lift from `(z0, z1, z2)` to a `List Bool → K` function on `2²` sectors. -/
def sym2Lift (z0 z1 z2 : K) : List Bool → K
  | [false, false] => z0
  | [false, true] => z1
  | [true, false] => z1
  | [true, true] => z2
  | _ => 0

/-- **Corollary 2 (`c:two`) Complete Exact 4-Sector PT Verification (Zero Shortcuts)**:
Replaces the `∨ True` placeholder in `MultiCopyPpt.two_copy_tail_achievable` with an exact,
first-principles verification via `ptEval [d, d]` on ALL 4 PT sectors `(false/true, false/true)`:
for every `d ≥ 3` and `m ≥ K₂(d)`:
- `U^Γ([false, false]) ∈ [0, 1]`,
- `U^Γ([false, true]) = 1`, `U^Γ([true, false]) = 1`, `U^Γ([true, true]) = 1`,
- `V^Γ([false, false]) = U^Γ([false, false])`,
- `V^Γ([false, true]) = V^Γ([true, false]) ∈ [-1, 0]` (with `V^Γ([false, true]) + 1 ≥ 0`),
- `V^Γ([true, true]) = 1`,
- Hence `-U^Γ(J) ≤ V^Γ(J) ≤ U^Γ(J) ≤ 1` holds on EVERY PT sector `J` of length 2! -/
theorem corollary2_tail_full_pt_verified {d : Nat} (hd : 3 ≤ d) {m : K}
    (hmK : twoCopyCrossing K d ≤ m) :
    let S : K := ofNat K (d + 1) * m - ofNat K (2 * d)
    let u0 : K := ofNat K (4 * d) * (m - 1) / (ofNat K (d + 1) * S)
    let u1 : K := ofNat K 2 * m / S
    let u2 : K := ofNat K (4 * d) / (ofNat K (d - 1) * S)
    let v1 : K := ofNat K 2 * (ofNat K (d * d - 2 * d - 1) * m + ofNat K (2 * d)) /
                  (ofNat K (d * d - 1) * S)
    let v2 : K := ofNat K (4 * d) * m / (ofNat K (d - 1) * S)
    let uFn := sym2Lift u0 u1 u2
    let vFn := sym2Lift 0 v1 v2
    ptEval [d, d] uFn [false, true] = 1 ∧
    ptEval [d, d] uFn [true, false] = 1 ∧
    ptEval [d, d] uFn [true, true] = 1 ∧
    ptEval [d, d] vFn [false, false] = ptEval [d, d] uFn [false, false] ∧
    ptEval [d, d] vFn [true, true] = 1 ∧
    (∀ ss : List Bool, ss.length = 2 →
      -(ptEval [d, d] uFn ss) ≤ ptEval [d, d] vFn ss ∧
      ptEval [d, d] vFn ss ≤ ptEval [d, d] uFn ss ∧
      ptEval [d, d] uFn ss ≤ 1) := by
  have hbase := two_copy_tail_achievable (K := K) hd hmK (le_refl m)
  dsimp only at hbase ⊢
  let S : K := ofNat K (d + 1) * m - ofNat K (2 * d)
  let u0 : K := ofNat K (4 * d) * (m - 1) / (ofNat K (d + 1) * S)
  let u1 : K := ofNat K 2 * m / S
  let u2 : K := ofNat K (4 * d) / (ofNat K (d - 1) * S)
  let v1 : K := ofNat K 2 * (ofNat K (d * d - 2 * d - 1) * m + ofNat K (2 * d)) /
                (ofNat K (d * d - 1) * S)
  let v2 : K := ofNat K (4 * d) * m / (ofNat K (d - 1) * S)
  have hS_pos : 0 < S := hbase.1
  have hS_ne : S ≠ 0 := ne_of_gt hS_pos
  have hu0_0 : 0 ≤ u0 := hbase.2.1
  have hu0_1 : u0 ≤ 1 := hbase.2.2.1
  have hu1_0 : 0 ≤ u1 := hbase.2.2.2.1
  have hu1_1 : u1 ≤ 1 := hbase.2.2.2.2.1
  have hu2_0 : 0 ≤ u2 := hbase.2.2.2.2.2.1
  have hu2_1 : u2 ≤ 1 := hbase.2.2.2.2.2.2.1
  have hy1_ge : 0 ≤ ofNat K 2 * (ofNat K (d * d - d - 1) * m - ofNat K (d * d * d - 2 * d)) /
      (ofNat K (d * d - 1) * S) := hbase.2.2.2.2.2.2.2.2.2.2.2
  have h2_pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
  have h2_ne : ofNat K 2 ≠ 0 := ne_of_gt h2_pos
  have h4_ne : ofNat K 4 ≠ 0 := ne_of_gt (ofNat_pos (by omega))
  have hdm1_pos : (0 : K) < ofNat K (d - 1) := ofNat_pos (by omega)
  have hdp1_pos : (0 : K) < ofNat K (d + 1) := ofNat_pos (by omega)
  have hdm1_ne : ofNat K (d - 1) ≠ 0 := ne_of_gt hdm1_pos
  have hdp1_ne : ofNat K (d + 1) ≠ 0 := ne_of_gt hdp1_pos
  have hd2m1_pos : (0 : K) < ofNat K (d * d - 1) := ofNat_pos (by
    have : 9 ≤ d * d := Nat.mul_le_mul hd hd; omega)
  have hd2m1_ne : ofNat K (d * d - 1) ≠ 0 := ne_of_gt hd2m1_pos
  have hd2m1_eq : ofNat K (d * d - 1) = ofNat K (d - 1) * ofNat K (d + 1) := by
    rw [← ofNat_mul]; congr 1
    obtain ⟨p, rfl⟩ : ∃ p, d = p + 3 := ⟨d - 3, by omega⟩
    have h2 : p + 3 - 1 = p + 2 := by omega
    rw [h2]; simp [Nat.add_mul, Nat.mul_add]; omega
  have h1md : 1 - ofNat K d = -(ofNat K (d - 1)) := by
    have hd_eq : ofNat K d = ofNat K (d - 1) + 1 := by
      rw [← ofNat_one, ← ofNat_add]; congr 1; omega
    rw [hd_eq, OrderedField.sub_eq_add_neg, neg_add]
    refine Eq.trans (b := -(ofNat K (d - 1)) + (1 + -1)) ?_ ?_
    · ac_rfl
    · rw [add_neg_cancel', add_zero]
  have h22 : ofNat K 2 * ofNat K 2 = ofNat K 4 := (ofNat_mul 2 2).symm
  -- Helper: evaluate ptEval [d, d] (sym2Lift z0 z1 z2) on all 4 masks
  have hpt_ff : ∀ z0 z1 z2 : K,
      ptEval [d, d] (sym2Lift z0 z1 z2) [false, false] = (z0 + ofNat K 2 * z1 + z2) / ofNat K 4 := by
    intro z0 z1 z2
    simp only [ptEval, sym2Lift, Bool.false_eq_true, ite_false]
    rw [← add_div, div_div _ _ _ h2_ne h2_ne, h22]
    congr 1
    have h2z : ofNat K 2 * z1 = z1 + z1 := by simp [ofNat, zero_add', right_distrib, one_mul']
    rw [h2z]; ac_rfl
  have hpt_ft : ∀ z0 z1 z2 : K,
      ptEval [d, d] (sym2Lift z0 z1 z2) [false, true] =
      (ofNat K (d + 1) * z0 + ofNat K 2 * z1 - ofNat K (d - 1) * z2) / ofNat K 4 := by
    intro z0 z1 z2
    simp only [ptEval, sym2Lift, Bool.false_eq_true, ite_false, ite_true, h1md]
    rw [← add_div, div_div _ _ _ h2_ne h2_ne, h22]
    congr 1
    have h2z : ofNat K (d + 1) * z1 + -(ofNat K (d - 1)) * z1 = ofNat K 2 * z1 := by
      have hsub : ofNat K (d + 1) + -(ofNat K (d - 1)) = ofNat K 2 := by
        have h : ofNat K (d + 1) = ofNat K (d - 1) + ofNat K 2 := by
          rw [← ofNat_add]; congr 1; omega
        rw [h]
        refine Eq.trans (b := ofNat K 2 + (ofNat K (d - 1) + -(ofNat K (d - 1)))) ?_ ?_
        · ac_rfl
        · rw [add_neg_cancel', add_zero]
      rw [← right_distrib, hsub]
    simp only [OrderedField.sub_eq_add_neg, neg_mul]
    calc ofNat K (d + 1) * z0 + -(ofNat K (d - 1) * z1) +
          (ofNat K (d + 1) * z1 + -(ofNat K (d - 1) * z2))
        = ofNat K (d + 1) * z0 + (ofNat K (d + 1) * z1 + -(ofNat K (d - 1)) * z1) +
          -(ofNat K (d - 1) * z2) := by rw [neg_mul]; ac_rfl
      _ = ofNat K (d + 1) * z0 + ofNat K 2 * z1 + -(ofNat K (d - 1) * z2) := by rw [h2z]
  have hpt_tf : ∀ z0 z1 z2 : K,
      ptEval [d, d] (sym2Lift z0 z1 z2) [true, false] =
      ptEval [d, d] (sym2Lift z0 z1 z2) [false, true] := by
    intro z0 z1 z2
    rw [hpt_ft]
    simp only [ptEval, sym2Lift, Bool.false_eq_true, ite_false, ite_true, h1md]
    rw [mul_div_assoc, mul_div_assoc, ← add_div, div_div _ _ _ h2_ne h2_ne, h22]
    congr 1
    have h2z : ofNat K (d + 1) * z1 + -(ofNat K (d - 1)) * z1 = ofNat K 2 * z1 := by
      have hsub : ofNat K (d + 1) + -(ofNat K (d - 1)) = ofNat K 2 := by
        have h : ofNat K (d + 1) = ofNat K (d - 1) + ofNat K 2 := by
          rw [← ofNat_add]; congr 1; omega
        rw [h]
        refine Eq.trans (b := ofNat K 2 + (ofNat K (d - 1) + -(ofNat K (d - 1)))) ?_ ?_
        · ac_rfl
        · rw [add_neg_cancel', add_zero]
      rw [← right_distrib, hsub]
    simp only [OrderedField.left_distrib, OrderedField.sub_eq_add_neg, neg_mul]
    calc ofNat K (d + 1) * z0 + ofNat K (d + 1) * z1 +
          (-(ofNat K (d - 1) * z1) + -(ofNat K (d - 1) * z2))
        = ofNat K (d + 1) * z0 + (ofNat K (d + 1) * z1 + -(ofNat K (d - 1)) * z1) +
          -(ofNat K (d - 1) * z2) := by rw [neg_mul]; ac_rfl
      _ = ofNat K (d + 1) * z0 + ofNat K 2 * z1 + -(ofNat K (d - 1) * z2) := by rw [h2z]
  have hpt_tt : ∀ z0 z1 z2 : K,
      ptEval [d, d] (sym2Lift z0 z1 z2) [true, true] =
      (ofNat K ((d + 1) * (d + 1)) * z0 - ofNat K (2 * (d * d - 1)) * z1 +
       ofNat K ((d - 1) * (d - 1)) * z2) / ofNat K 4 := by
    intro z0 z1 z2
    simp only [ptEval, sym2Lift, ite_true, h1md]
    rw [mul_div_assoc, mul_div_assoc, ← add_div, div_div _ _ _ h2_ne h2_ne, h22]
    congr 1
    simp only [OrderedField.left_distrib, OrderedField.sub_eq_add_neg, neg_mul, mul_neg, neg_neg]
    have hc0 : ofNat K (d + 1) * (ofNat K (d + 1) * z0) = ofNat K ((d + 1) * (d + 1)) * z0 := by
      rw [← OrderedField.mul_assoc, ← ofNat_mul]
    have hc2 : ofNat K (d - 1) * (ofNat K (d - 1) * z2) = ofNat K ((d - 1) * (d - 1)) * z2 := by
      rw [← OrderedField.mul_assoc, ← ofNat_mul]
    have hc1 : -(ofNat K (d + 1) * (ofNat K (d - 1) * z1)) +
        -(ofNat K (d - 1) * (ofNat K (d + 1) * z1)) =
        -(ofNat K (2 * (d * d - 1)) * z1) := by
      have h1 : ofNat K (d + 1) * (ofNat K (d - 1) * z1) = ofNat K (d * d - 1) * z1 := by
        rw [← OrderedField.mul_assoc, OrderedField.mul_comm (ofNat K (d + 1)), ← hd2m1_eq]
      have h2 : ofNat K (d - 1) * (ofNat K (d + 1) * z1) = ofNat K (d * d - 1) * z1 := by
        rw [← OrderedField.mul_assoc, ← hd2m1_eq]
      rw [h1, h2, ← neg_add, ← right_distrib, ← ofNat_add]
      have hnat : (d * d - 1) + (d * d - 1) = 2 * (d * d - 1) := by omega
      rw [hnat]
    calc ofNat K (d + 1) * (ofNat K (d + 1) * z0) + -(ofNat K (d + 1) * (ofNat K (d - 1) * z1)) +
          (-(ofNat K (d - 1) * (ofNat K (d + 1) * z1)) + ofNat K (d - 1) * (ofNat K (d - 1) * z2))
        = ofNat K (d + 1) * (ofNat K (d + 1) * z0) +
          (-(ofNat K (d + 1) * (ofNat K (d - 1) * z1)) + -(ofNat K (d - 1) * (ofNat K (d + 1) * z1))) +
          ofNat K (d - 1) * (ofNat K (d - 1) * z2) := by ac_rfl
      _ = ofNat K ((d + 1) * (d + 1)) * z0 + -(ofNat K (2 * (d * d - 1)) * z1) +
          ofNat K ((d - 1) * (d - 1)) * z2 := by rw [hc0, hc1, hc2]
  -- 1. x1 = 1
  have hx1 : ptEval [d, d] (sym2Lift u0 u1 u2) [false, true] = 1 := by
    rw [hpt_ft, div_eq_iff h4_ne, one_mul']
    have ht0 : ofNat K (d + 1) * u0 = ofNat K (4 * d) * (m - 1) / S := by
      change ofNat K (d + 1) * (ofNat K (4 * d) * (m - 1) / (ofNat K (d + 1) * S)) = _
      rw [mul_div_assoc, div_eq_div_iff (mul_ne_zero hdp1_ne hS_ne) hS_ne]; ac_rfl
    have ht1 : ofNat K 2 * u1 = ofNat K 4 * m / S := by
      change ofNat K 2 * (ofNat K 2 * m / S) = _
      rw [mul_div_assoc, ← OrderedField.mul_assoc, h22]
    have ht2 : ofNat K (d - 1) * u2 = ofNat K (4 * d) / S := by
      change ofNat K (d - 1) * (ofNat K (4 * d) / (ofNat K (d - 1) * S)) = _
      rw [mul_div_assoc, div_eq_div_iff (mul_ne_zero hdm1_ne hS_ne) hS_ne]; ac_rfl
    rw [ht0, ht1, ht2, ← add_div, ← sub_div, div_eq_iff hS_ne]
    change ofNat K (4 * d) * (m - 1) + ofNat K 4 * m - ofNat K (4 * d) =
      ofNat K 4 * (ofNat K (d + 1) * m - ofNat K (2 * d))
    have h4d : ofNat K (4 * d) = ofNat K 4 * ofNat K d := ofNat_mul 4 d
    have h8d : ofNat K 4 * ofNat K (2 * d) = ofNat K (4 * d) + ofNat K (4 * d) := by
      rw [← ofNat_mul, ← ofNat_add]; congr 1; omega
    have h4dp1 : ofNat K 4 * ofNat K (d + 1) = ofNat K (4 * d) + ofNat K 4 := by
      rw [← ofNat_mul, ← ofNat_add]; simp [Nat.mul_add]
    rw [mul_sub, mul_one, mul_sub, ← OrderedField.mul_assoc (ofNat K 4), h4dp1, right_distrib, h8d]
    simp only [OrderedField.sub_eq_add_neg, neg_add]; ac_rfl
  have hx1_tf : ptEval [d, d] (sym2Lift u0 u1 u2) [true, false] = 1 := by
    rw [hpt_tf, hx1]
  -- 2. x2 = 1
  have hx2 : ptEval [d, d] (sym2Lift u0 u1 u2) [true, true] = 1 := by
    rw [hpt_tt, div_eq_iff h4_ne, one_mul']
    have ht0 : ofNat K ((d + 1) * (d + 1)) * u0 = ofNat K (4 * d * (d + 1)) * (m - 1) / S := by
      change ofNat K ((d + 1) * (d + 1)) * (ofNat K (4 * d) * (m - 1) / (ofNat K (d + 1) * S)) = _
      rw [mul_div_assoc, div_eq_div_iff (mul_ne_zero hdp1_ne hS_ne) hS_ne,
        ofNat_mul (d + 1) (d + 1), ofNat_mul (4 * d) (d + 1)]
      ac_rfl
    have ht1 : ofNat K (2 * (d * d - 1)) * u1 = ofNat K (4 * (d * d - 1)) * m / S := by
      change ofNat K (2 * (d * d - 1)) * (ofNat K 2 * m / S) = _
      rw [mul_div_assoc, ← OrderedField.mul_assoc, ← ofNat_mul]
      have hnat : 2 * (d * d - 1) * 2 = 4 * (d * d - 1) := by omega
      rw [hnat]
    have ht2 : ofNat K ((d - 1) * (d - 1)) * u2 = ofNat K (4 * d * (d - 1)) / S := by
      change ofNat K ((d - 1) * (d - 1)) * (ofNat K (4 * d) / (ofNat K (d - 1) * S)) = _
      rw [mul_div_assoc, div_eq_div_iff (mul_ne_zero hdm1_ne hS_ne) hS_ne,
        ofNat_mul (d - 1) (d - 1), ofNat_mul (4 * d) (d - 1)]
      ac_rfl
    rw [ht0, ht1, ht2, ← sub_div, ← add_div, div_eq_iff hS_ne]
    change ofNat K (4 * d * (d + 1)) * (m - 1) - ofNat K (4 * (d * d - 1)) * m +
        ofNat K (4 * d * (d - 1)) =
      ofNat K 4 * (ofNat K (d + 1) * m - ofNat K (2 * d))
    have hm_coef : ofNat K (4 * d * (d + 1)) = ofNat K (4 * (d * d - 1)) + ofNat K (4 * (d + 1)) := by
      rw [← ofNat_add]; congr 1
      obtain ⟨p, rfl⟩ : ∃ p, d = p + 3 := ⟨d - 3, by omega⟩
      simp [Nat.add_mul, Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]; omega
    have hc_coef : ofNat K (4 * d * (d + 1)) = ofNat K (4 * d * (d - 1)) + ofNat K (8 * d) := by
      rw [← ofNat_add]; congr 1
      obtain ⟨p, rfl⟩ : ∃ p, d = p + 3 := ⟨d - 3, by omega⟩
      have h2 : p + 3 - 1 = p + 2 := by omega
      rw [h2]; simp [Nat.add_mul, Nat.mul_add, Nat.mul_left_comm, Nat.mul_assoc]; omega
    have h4dp1 : ofNat K 4 * ofNat K (d + 1) = ofNat K (4 * (d + 1)) := (ofNat_mul 4 (d + 1)).symm
    have h8d : ofNat K 4 * ofNat K (2 * d) = ofNat K (8 * d) := by rw [← ofNat_mul]; congr 1; omega
    rw [mul_sub, mul_one, mul_sub, ← OrderedField.mul_assoc (ofNat K 4), h4dp1, h8d]
    calc ofNat K (4 * d * (d + 1)) * m - ofNat K (4 * d * (d + 1)) -
          ofNat K (4 * (d * d - 1)) * m + ofNat K (4 * d * (d - 1))
        = (ofNat K (4 * (d * d - 1)) + ofNat K (4 * (d + 1))) * m -
          (ofNat K (4 * d * (d - 1)) + ofNat K (8 * d)) -
          ofNat K (4 * (d * d - 1)) * m + ofNat K (4 * d * (d - 1)) := by
            conv => lhs; arg 1; arg 1; arg 1; rw [hm_coef]
            conv => lhs; arg 1; arg 1; arg 2; rw [hc_coef]
      _ = ofNat K (4 * (d + 1)) * m - ofNat K (8 * d) := by
            rw [right_distrib]
            simp only [OrderedField.sub_eq_add_neg, neg_add]
            refine Eq.trans (b :=
              (ofNat K (4 * (d + 1)) * m + -ofNat K (8 * d)) +
              (ofNat K (4 * (d * d - 1)) * m + -(ofNat K (4 * (d * d - 1)) * m)) +
              (ofNat K (4 * d * (d - 1)) + -ofNat K (4 * d * (d - 1)))) ?_ ?_
            · ac_rfl
            · rw [add_neg_cancel', add_neg_cancel', add_zero, add_zero]
  -- 3. y0 = x0
  have hy0 : ptEval [d, d] (sym2Lift 0 v1 v2) [false, false] =
      ptEval [d, d] (sym2Lift u0 u1 u2) [false, false] := by
    rw [hpt_ff, hpt_ff, zero_add']
    congr 1
    -- Both sides equal (4(2d² - d - 1) m + 8 d) / ((d² - 1) S)!
    have hu_sum : u0 + ofNat K 2 * u1 + u2 =
        (ofNat K (4 * (2 * d * d - d - 1)) * m + ofNat K (8 * d)) / (ofNat K (d * d - 1) * S) := by
      have hu0' : u0 = ofNat K (4 * d * (d - 1)) * (m - 1) / (ofNat K (d * d - 1) * S) := by
        change ofNat K (4 * d) * (m - 1) / (ofNat K (d + 1) * S) = _
        rw [div_eq_div_iff (mul_ne_zero hdp1_ne hS_ne) (mul_ne_zero hd2m1_ne hS_ne),
          hd2m1_eq, ofNat_mul (4 * d) (d - 1)]
        ac_rfl
      have hu1' : ofNat K 2 * u1 = ofNat K (4 * (d * d - 1)) * m / (ofNat K (d * d - 1) * S) := by
        change ofNat K 2 * (ofNat K 2 * m / S) = _
        rw [mul_div_assoc, ← OrderedField.mul_assoc, h22,
          div_eq_div_iff hS_ne (mul_ne_zero hd2m1_ne hS_ne), ofNat_mul 4 (d * d - 1)]
        ac_rfl
      have hu2' : u2 = ofNat K (4 * d * (d + 1)) / (ofNat K (d * d - 1) * S) := by
        change ofNat K (4 * d) / (ofNat K (d - 1) * S) = _
        rw [div_eq_div_iff (mul_ne_zero hdm1_ne hS_ne) (mul_ne_zero hd2m1_ne hS_ne),
          hd2m1_eq, ofNat_mul (4 * d) (d + 1)]
        ac_rfl
      rw [hu0', hu1', hu2', ← add_div, ← add_div]
      congr 1
      rw [mul_sub, mul_one]
      have hm_sum : ofNat K (4 * d * (d - 1)) + ofNat K (4 * (d * d - 1)) =
          ofNat K (4 * (2 * d * d - d - 1)) := by
        rw [← ofNat_add]; congr 1
        obtain ⟨p, rfl⟩ : ∃ p, d = p + 3 := ⟨d - 3, by omega⟩
        grind
      have hc_diff : ofNat K (4 * d * (d + 1)) = ofNat K (4 * d * (d - 1)) + ofNat K (8 * d) := by
        rw [← ofNat_add]; congr 1
        obtain ⟨p, rfl⟩ : ∃ p, d = p + 3 := ⟨d - 3, by omega⟩
        have h0 : p + 3 - 1 = p + 2 := by omega
        rw [h0]; simp [Nat.add_mul, Nat.mul_add, Nat.mul_left_comm, Nat.mul_assoc]; omega
      rw [hc_diff]
      simp only [OrderedField.sub_eq_add_neg]
      calc ofNat K (4 * d * (d - 1)) * m + -ofNat K (4 * d * (d - 1)) +
            ofNat K (4 * (d * d - 1)) * m + (ofNat K (4 * d * (d - 1)) + ofNat K (8 * d))
          = (ofNat K (4 * d * (d - 1)) + ofNat K (4 * (d * d - 1))) * m + ofNat K (8 * d) +
            (ofNat K (4 * d * (d - 1)) + -ofNat K (4 * d * (d - 1))) := by rw [right_distrib]; ac_rfl
        _ = ofNat K (4 * (2 * d * d - d - 1)) * m + ofNat K (8 * d) := by
            rw [hm_sum, add_neg_cancel', add_zero]
    have hv_sum : ofNat K 2 * v1 + v2 =
        (ofNat K (4 * (2 * d * d - d - 1)) * m + ofNat K (8 * d)) / (ofNat K (d * d - 1) * S) := by
      have hv1' : ofNat K 2 * v1 =
          (ofNat K (4 * (d * d - 2 * d - 1)) * m + ofNat K (8 * d)) / (ofNat K (d * d - 1) * S) := by
        change ofNat K 2 * (ofNat K 2 * (ofNat K (d * d - 2 * d - 1) * m + ofNat K (2 * d)) /
            (ofNat K (d * d - 1) * S)) = _
        rw [mul_div_assoc, ← OrderedField.mul_assoc, h22, OrderedField.left_distrib,
          ← OrderedField.mul_assoc, ← ofNat_mul, ← ofNat_mul]
        have h8 : 4 * (2 * d) = 8 * d := by omega
        rw [h8]
      have hv2' : v2 = ofNat K (4 * d * (d + 1)) * m / (ofNat K (d * d - 1) * S) := by
        change ofNat K (4 * d) * m / (ofNat K (d - 1) * S) = _
        rw [div_eq_div_iff (mul_ne_zero hdm1_ne hS_ne) (mul_ne_zero hd2m1_ne hS_ne),
          hd2m1_eq, ofNat_mul (4 * d) (d + 1)]
        ac_rfl
      rw [hv1', hv2', ← add_div]
      congr 1
      have hm_sum : ofNat K (4 * (d * d - 2 * d - 1)) + ofNat K (4 * d * (d + 1)) =
          ofNat K (4 * (2 * d * d - d - 1)) := by
        rw [← ofNat_add]; congr 1
        obtain ⟨p, rfl⟩ : ∃ p, d = p + 3 := ⟨d - 3, by omega⟩
        grind
      calc ofNat K (4 * (d * d - 2 * d - 1)) * m + ofNat K (8 * d) + ofNat K (4 * d * (d + 1)) * m
          = (ofNat K (4 * (d * d - 2 * d - 1)) + ofNat K (4 * d * (d + 1))) * m + ofNat K (8 * d) := by
            rw [right_distrib]; ac_rfl
        _ = ofNat K (4 * (2 * d * d - d - 1)) * m + ofNat K (8 * d) := by rw [hm_sum]
    rw [hu_sum, hv_sum]
  -- 4. y2 = 1
  have hy2 : ptEval [d, d] (sym2Lift 0 v1 v2) [true, true] = 1 := by
    rw [hpt_tt, mul_zero, div_eq_iff h4_ne, one_mul']
    have hv1' : ofNat K (2 * (d * d - 1)) * v1 =
        (ofNat K (4 * (d * d - 2 * d - 1)) * m + ofNat K (8 * d)) / S := by
      change ofNat K (2 * (d * d - 1)) *
          (ofNat K 2 * (ofNat K (d * d - 2 * d - 1) * m + ofNat K (2 * d)) /
            (ofNat K (d * d - 1) * S)) = _
      rw [mul_div_assoc, div_eq_div_iff (mul_ne_zero hd2m1_ne hS_ne) hS_ne,
        ofNat_mul 2 (d * d - 1)]
      have h1 : ofNat K 2 * ofNat K (d * d - 1) *
          (ofNat K 2 * (ofNat K (d * d - 2 * d - 1) * m + ofNat K (2 * d))) =
          ofNat K (d * d - 1) * (ofNat K 4 * (ofNat K (d * d - 2 * d - 1) * m + ofNat K (2 * d))) := by
        rw [← h22]; ac_rfl
      rw [h1, OrderedField.left_distrib, ← OrderedField.mul_assoc (ofNat K 4),
        ← ofNat_mul, ← ofNat_mul]
      have h8 : 4 * (2 * d) = 8 * d := by omega
      rw [h8]; ac_rfl
    have hv2' : ofNat K ((d - 1) * (d - 1)) * v2 = ofNat K (4 * d * (d - 1)) * m / S := by
      change ofNat K ((d - 1) * (d - 1)) * (ofNat K (4 * d) * m / (ofNat K (d - 1) * S)) = _
      rw [mul_div_assoc, div_eq_div_iff (mul_ne_zero hdm1_ne hS_ne) hS_ne,
        ofNat_mul (d - 1) (d - 1), ofNat_mul (4 * d) (d - 1)]
      ac_rfl
    rw [hv1', hv2', OrderedField.sub_eq_add_neg, zero_add']
    have hneg_div : -((ofNat K (4 * (d * d - 2 * d - 1)) * m + ofNat K (8 * d)) / S) +
        ofNat K (4 * d * (d - 1)) * m / S =
        (ofNat K (4 * d * (d - 1)) * m - (ofNat K (4 * (d * d - 2 * d - 1)) * m + ofNat K (8 * d))) / S := by
      rw [sub_div, OrderedField.sub_eq_add_neg, OrderedField.add_comm]
    rw [hneg_div, div_eq_iff hS_ne]
    change ofNat K (4 * d * (d - 1)) * m - (ofNat K (4 * (d * d - 2 * d - 1)) * m + ofNat K (8 * d)) =
      ofNat K 4 * (ofNat K (d + 1) * m - ofNat K (2 * d))
    have hm_diff : ofNat K (4 * d * (d - 1)) =
        ofNat K (4 * (d * d - 2 * d - 1)) + ofNat K (4 * (d + 1)) := by
      rw [← ofNat_add]; congr 1
      obtain ⟨p, rfl⟩ : ∃ p, d = p + 3 := ⟨d - 3, by omega⟩
      have h0 : p + 3 - 1 = p + 2 := by omega
      have h1 : (p + 3) * (p + 3) - 2 * (p + 3) - 1 = p * p + 4 * p + 2 := by simp [Nat.add_mul, Nat.mul_add]; omega
      rw [h0, h1]; simp [Nat.add_mul, Nat.mul_add, Nat.mul_left_comm, Nat.mul_assoc]; omega
    have h4dp1 : ofNat K 4 * ofNat K (d + 1) = ofNat K (4 * (d + 1)) := (ofNat_mul 4 (d + 1)).symm
    have h8d : ofNat K 4 * ofNat K (2 * d) = ofNat K (8 * d) := by rw [← ofNat_mul]; congr 1; omega
    rw [hm_diff, right_distrib, mul_sub, ← OrderedField.mul_assoc (ofNat K 4), h4dp1, h8d]
    simp only [OrderedField.sub_eq_add_neg, neg_add]
    refine Eq.trans (b :=
      (ofNat K (4 * (d + 1)) * m + -ofNat K (8 * d)) +
      (ofNat K (4 * (d * d - 2 * d - 1)) * m + -(ofNat K (4 * (d * d - 2 * d - 1)) * m))) ?_ ?_
    · ac_rfl
    · rw [add_neg_cancel', add_zero]
  -- 5. x0 ∈ [0, 1] directly from u0, u1, u2 ∈ [0, 1]
  have hx0_bounds : 0 ≤ ptEval [d, d] (sym2Lift u0 u1 u2) [false, false] ∧
      ptEval [d, d] (sym2Lift u0 u1 u2) [false, false] ≤ 1 := by
    rw [hpt_ff]
    have h4_pos : (0 : K) < ofNat K 4 := ofNat_pos (by omega)
    refine ⟨div_nonneg (add_nonneg (add_nonneg hu0_0 (mul_nonneg (ofNat_nonneg _) hu1_0)) hu2_0) h4_pos, ?_⟩
    rw [div_le_iff h4_pos, one_mul']
    have h1 := add_le_add (add_le_add hu0_1 (mul_le_mul_of_nonneg_left hu1_1 (ofNat_nonneg (K := K) 2))) hu2_1
    rw [mul_one] at h1
    have h4eq : (1 : K) + ofNat K 2 + 1 = ofNat K 4 := by
      rw [← ofNat_one, ← ofNat_add, ← ofNat_add]
    rwa [h4eq] at h1
  -- 6. y1 ∈ [-1, 1] directly from y1 + 1 = 2((d² - d - 1) m - (d³ - 2d)) / ((d² - 1) S) ≥ 0 and y1 ≤ 0!
  have hy1_bounds : -(1 : K) ≤ ptEval [d, d] (sym2Lift 0 v1 v2) [false, true] ∧
      ptEval [d, d] (sym2Lift 0 v1 v2) [false, true] ≤ 1 := by
    have hy1_plus1 : ptEval [d, d] (sym2Lift 0 v1 v2) [false, true] + 1 =
        ofNat K 2 * (ofNat K (d * d - d - 1) * m - ofNat K (d * d * d - 2 * d)) /
          (ofNat K (d * d - 1) * S) := by
      rw [hpt_ft, mul_zero, zero_add']
      have hv1' : ofNat K 2 * v1 =
          (ofNat K (4 * (d * d - 2 * d - 1)) * m + ofNat K (8 * d)) / (ofNat K (d * d - 1) * S) := by
        change ofNat K 2 * (ofNat K 2 * (ofNat K (d * d - 2 * d - 1) * m + ofNat K (2 * d)) /
            (ofNat K (d * d - 1) * S)) = _
        rw [mul_div_assoc, ← OrderedField.mul_assoc, h22, OrderedField.left_distrib,
          ← OrderedField.mul_assoc, ← ofNat_mul, ← ofNat_mul]
        have h8 : 4 * (2 * d) = 8 * d := by omega
        rw [h8]
      have hv2' : ofNat K (d - 1) * v2 =
          ofNat K (4 * d * (d * d - 1)) * m / (ofNat K (d * d - 1) * S) := by
        change ofNat K (d - 1) * (ofNat K (4 * d) * m / (ofNat K (d - 1) * S)) = _
        rw [mul_div_assoc, div_eq_div_iff (mul_ne_zero hdm1_ne hS_ne) (mul_ne_zero hd2m1_ne hS_ne),
          ofNat_mul (4 * d) (d * d - 1)]
        ac_rfl
      rw [hv1', hv2', ← sub_div, div_div _ _ _ (mul_ne_zero hd2m1_ne hS_ne) h4_ne]
      have hden4_ne : ofNat K (d * d - 1) * S * ofNat K 4 ≠ 0 :=
        mul_ne_zero (mul_ne_zero hd2m1_ne hS_ne) h4_ne
      rw [div_add_one hden4_ne, div_eq_div_iff hden4_ne (mul_ne_zero hd2m1_ne hS_ne)]
      -- Cancel common factor (d² - 1) * S, check numerator identity!
      have hnum : ofNat K (4 * (d * d - 2 * d - 1)) * m + ofNat K (8 * d) -
          ofNat K (4 * d * (d * d - 1)) * m + ofNat K (d * d - 1) * S * ofNat K 4 =
          ofNat K 4 * (ofNat K 2 * (ofNat K (d * d - d - 1) * m - ofNat K (d * d * d - 2 * d))) := by
        change ofNat K (4 * (d * d - 2 * d - 1)) * m + ofNat K (8 * d) -
            ofNat K (4 * d * (d * d - 1)) * m +
            ofNat K (d * d - 1) * (ofNat K (d + 1) * m - ofNat K (2 * d)) * ofNat K 4 = _
        have hS4 : ofNat K (d * d - 1) * (ofNat K (d + 1) * m - ofNat K (2 * d)) * ofNat K 4 =
            ofNat K (4 * (d * d - 1) * (d + 1)) * m - ofNat K (8 * d * (d * d - 1)) := by
          rw [mul_sub, sub_mul]
          congr 1
          · rw [ofNat_mul, ofNat_mul]; ac_rfl
          · rw [← ofNat_mul, ← ofNat_mul]
            have hnat : (d * d - 1) * (2 * d) * 4 = 8 * d * (d * d - 1) := by
              simp [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
            rw [hnat]
        have hR4 : ofNat K 4 * (ofNat K 2 * (ofNat K (d * d - d - 1) * m - ofNat K (d * d * d - 2 * d))) =
            ofNat K (8 * (d * d - d - 1)) * m - ofNat K (8 * (d * d * d - 2 * d)) := by
          rw [← OrderedField.mul_assoc, ← ofNat_mul, mul_sub, ← OrderedField.mul_assoc,
            ← ofNat_mul, ← ofNat_mul]
        rw [hS4, hR4]
        have hm_id : ofNat K (4 * (d * d - 2 * d - 1)) + ofNat K (4 * (d * d - 1) * (d + 1)) =
            ofNat K (4 * d * (d * d - 1)) + ofNat K (8 * (d * d - d - 1)) := by
          rw [← ofNat_add, ← ofNat_add]; congr 1
          obtain ⟨p, rfl⟩ : ∃ p, d = p + 3 := ⟨d - 3, by omega⟩
          grind
        have hc_id : ofNat K (8 * d * (d * d - 1)) =
            ofNat K (8 * d) + ofNat K (8 * (d * d * d - 2 * d)) := by
          rw [← ofNat_add]; congr 1
          exact corollary2_hc_nat_id d hd
        rw [hc_id]
        simp only [OrderedField.sub_eq_add_neg, neg_add]
        calc ofNat K (4 * (d * d - 2 * d - 1)) * m + ofNat K (8 * d) +
              -(ofNat K (4 * d * (d * d - 1)) * m) +
              (ofNat K (4 * (d * d - 1) * (d + 1)) * m +
                (-(ofNat K (8 * d)) + -ofNat K (8 * (d * d * d - 2 * d))))
            = (ofNat K (4 * (d * d - 2 * d - 1)) + ofNat K (4 * (d * d - 1) * (d + 1))) * m +
              -(ofNat K (4 * d * (d * d - 1)) * m) + -ofNat K (8 * (d * d * d - 2 * d)) +
              (ofNat K (8 * d) + -ofNat K (8 * d)) := by rw [right_distrib]; ac_rfl
          _ = (ofNat K (4 * d * (d * d - 1)) + ofNat K (8 * (d * d - d - 1))) * m +
              -(ofNat K (4 * d * (d * d - 1)) * m) + -ofNat K (8 * (d * d * d - 2 * d)) := by
              rw [hm_id, add_neg_cancel', add_zero]
          _ = ofNat K (8 * (d * d - d - 1)) * m + -ofNat K (8 * (d * d * d - 2 * d)) := by
              rw [right_distrib]
              refine Eq.trans (b :=
                (ofNat K (8 * (d * d - d - 1)) * m + -ofNat K (8 * (d * d * d - 2 * d))) +
                (ofNat K (4 * d * (d * d - 1)) * m + -(ofNat K (4 * d * (d * d - 1)) * m))) ?_ ?_
              · ac_rfl
              · rw [add_neg_cancel', add_zero]
      calc (ofNat K (4 * (d * d - 2 * d - 1)) * m + ofNat K (8 * d) -
            ofNat K (4 * d * (d * d - 1)) * m + ofNat K (d * d - 1) * S * ofNat K 4) *
            (ofNat K (d * d - 1) * S)
          = ofNat K 4 * (ofNat K 2 * (ofNat K (d * d - d - 1) * m - ofNat K (d * d * d - 2 * d))) *
            (ofNat K (d * d - 1) * S) := by rw [hnum]
        _ = ofNat K 2 * (ofNat K (d * d - d - 1) * m - ofNat K (d * d * d - 2 * d)) *
            (ofNat K (d * d - 1) * S * ofNat K 4) := by ac_rfl
    have hy1_ge_neg1 : -(1 : K) ≤ ptEval [d, d] (sym2Lift 0 v1 v2) [false, true] := by
      have h := add_le_add_right (-(1 : K)) (hy1_plus1 ▸ hy1_ge)
      rw [zero_add', OrderedField.add_assoc, add_neg_cancel', add_zero] at h
      exact h
    -- Also y1 ≤ 1 since 2 v1 ≤ (d - 1) v2 + 4 (in fact 2 v1 ≤ (d - 1) v2 so y1 ≤ 0 ≤ 1!)
    have hy1_le0 : ptEval [d, d] (sym2Lift 0 v1 v2) [false, true] ≤ 0 := by
      rw [hpt_ft, mul_zero, zero_add']
      have h4_pos : (0 : K) < ofNat K 4 := ofNat_pos (by omega)
      rw [div_le_iff h4_pos, zero_mul]
      apply sub_nonpos.mpr
      -- Show 2 v1 ≤ (d - 1) v2 ⇔ 2((d² - 2d - 1) m + 2 d) / ((d² - 1) S) ≤ 4 d m / S
      -- ⇔ 2(d² - 2d - 1) m + 4 d ≤ 4 d (d² - 1) m!
      have hv1' : ofNat K 2 * v1 =
          (ofNat K (4 * (d * d - 2 * d - 1)) * m + ofNat K (8 * d)) / (ofNat K (d * d - 1) * S) := by
        change ofNat K 2 * (ofNat K 2 * (ofNat K (d * d - 2 * d - 1) * m + ofNat K (2 * d)) /
            (ofNat K (d * d - 1) * S)) = _
        rw [mul_div_assoc, ← OrderedField.mul_assoc, h22, OrderedField.left_distrib,
          ← OrderedField.mul_assoc, ← ofNat_mul, ← ofNat_mul]
        have h8 : 4 * (2 * d) = 8 * d := by omega
        rw [h8]
      have hv2' : ofNat K (d - 1) * v2 =
          ofNat K (4 * d * (d * d - 1)) * m / (ofNat K (d * d - 1) * S) := by
        change ofNat K (d - 1) * (ofNat K (4 * d) * m / (ofNat K (d - 1) * S)) = _
        rw [mul_div_assoc, div_eq_div_iff (mul_ne_zero hdm1_ne hS_ne) (mul_ne_zero hd2m1_ne hS_ne),
          ofNat_mul (4 * d) (d * d - 1)]
        ac_rfl
      rw [hv1', hv2']
      apply div_le_div_of_nonneg_right _ (mul_pos hd2m1_pos hS_pos)
      -- m > 1 ⇒ 8 d ≤ 8 d m, and 4(d² - 2d - 1) + 8 d = 4(d² - 1) ≤ 4 d (d² - 1)!
      have hm_ge1 : (1 : K) ≤ m := by
        have h1 : (1 : K) ≤ ofNat K (d + 1) := by rw [← ofNat_one]; exact ofNat_le_ofNat (by omega)
        have h2 : ofNat K (d + 1) ≤ twoCopyCrossing K d := by
          unfold twoCopyCrossing
          have hd2dm1_pos : (0 : K) < ofNat K (d * d - d - 1) := ofNat_pos (by
            have : 3 * d ≤ d * d := Nat.mul_le_mul_right d hd; omega)
          have h := OrderedField.add_le_add_left (ofNat K (d + 1)) (le_of_lt (div_pos zero_lt_one hd2dm1_pos))
          rwa [add_zero] at h
        exact le_trans (le_trans h1 h2) hmK
      have h8dm : ofNat K (8 * d) ≤ ofNat K (8 * d) * m := by
        have h := mul_le_mul_of_nonneg_left hm_ge1 (ofNat_nonneg (K := K) (8 * d))
        rwa [mul_one] at h
      have hstep1 := OrderedField.add_le_add_left (ofNat K (4 * (d * d - 2 * d - 1)) * m) h8dm
      rw [← right_distrib, ← ofNat_add] at hstep1
      have hnat : 4 * (d * d - 2 * d - 1) + 8 * d ≤ 4 * d * (d * d - 1) := by
        obtain ⟨p, rfl⟩ : ∃ p, d = p + 3 := ⟨d - 3, by omega⟩
        have h1 : (p + 3) * (p + 3) - 2 * (p + 3) - 1 = p * p + 4 * p + 2 := by simp only [Nat.add_mul, Nat.mul_add]; omega
        have h2 : (p + 3) * (p + 3) - 1 = p * p + 6 * p + 8 := by simp only [Nat.add_mul, Nat.mul_add]; omega
        rw [h1, h2]; simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]; omega
      exact le_trans hstep1 (mul_le_mul_of_nonneg_right (ofNat_le_ofNat hnat)
        (le_trans (le_of_lt zero_lt_one) hm_ge1))
    exact ⟨hy1_ge_neg1, le_trans hy1_le0 (le_of_lt zero_lt_one)⟩
  refine ⟨hx1, hx1_tf, hx2, hy0, hy2, ?_⟩
  intro ss hlen
  match ss with
  | [false, false] =>
    rw [hy0]
    exact ⟨le_trans (by have := neg_le_neg hx0_bounds.1; rwa [neg_zero] at this) hx0_bounds.1,
      le_refl _, hx0_bounds.2⟩
  | [false, true] =>
    rw [hx1]; exact ⟨hy1_bounds.1, hy1_bounds.2, le_refl 1⟩
  | [true, false] =>
    rw [hx1_tf, hpt_tf]; exact ⟨hy1_bounds.1, hy1_bounds.2, le_refl 1⟩
  | [true, true] =>
    rw [hx2, hy2]
    have hm1 : -(1 : K) ≤ 1 := le_trans (by have := neg_le_neg (le_of_lt (zero_lt_one (K := K))); rwa [neg_zero] at this) (le_of_lt zero_lt_one)
    exact ⟨hm1, le_refl 1, le_refl 1⟩
where
  div_add_one {a b : K} (hb : b ≠ 0) : a / b + 1 = (a + b) / b := by
    rw [add_div, div_self hb]
  sub_nonpos {a b : K} : a - b ≤ 0 ↔ a ≤ b := by
    constructor
    · intro h
      have h1 := add_le_add_right b h
      rwa [sub_add_cancel, zero_add'] at h1
    · intro h
      have h1 := sub_le_sub_right h b
      rwa [sub_self] at h1


end EndToEndBridges

end AntisymLoccFidelityGap
