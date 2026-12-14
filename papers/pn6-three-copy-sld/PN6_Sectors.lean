import Mathlib
import PN6_BridgeBase
import PN6_OrbitA
import PN6_OrbitB

open Matrix
open scoped BigOperators Kronecker

namespace PN6ThreeCopySLD

noncomputable section

namespace MeasurementBridge

/-! ## 4. Assembly of all eight orthogonal support sectors

A pair component is embedded with the spectator digit fixed. Its weight is
one when the spectator is 3, and one half otherwise. Consequently the
all-active sector is the half-sum of the three embedded pair certificates.
-/

def aLocal (k : Fin 3) (a : Fin 64) : Fin 3 :=
  ⟨copyDigit k a % 3, Nat.mod_lt _ (by decide)⟩

def bLocal (k : Fin 3) (a : Fin 64) : Fin 9 :=
  ⟨3 * (copyRest k a / 4 % 3) + copyRest k a % 4 % 3, by omega⟩

def inSingle (k : Fin 3) (a : Fin 64) : Prop :=
  copyDigit k a < 3 ∧ copyRest k a = 15

def inPair (k : Fin 3) (s : Fin 4) (a : Fin 64) : Prop :=
  copyDigit k a = s.val ∧ copyRest k a / 4 < 3 ∧ copyRest k a % 4 < 3

instance (k : Fin 3) (a : Fin 64) : Decidable (inSingle k a) :=
  by unfold inSingle; infer_instance

instance (k : Fin 3) (s : Fin 4) (a : Fin 64) : Decidable (inPair k s a) :=
  by unfold inPair; infer_instance

def sectorA20 (k : Fin 3) (i j : Fin 3) (a b : Fin 64) : Int :=
  if inSingle k a ∧ inSingle k b then
    targetA (3*i.val+(aLocal k a).val) (3*j.val+(aLocal k b).val)
  else 0

def sectorB20 (k : Fin 3) (s : Fin 4) (i j : Fin 3) (a b : Fin 64) : Int :=
  if inPair k s a ∧ inPair k s b then
    (if s.val = 3 then 2 else 1) *
    targetB (9*i.val+(bLocal k a).val) (9*j.val+(bLocal k b).val)
  else 0

/-- Remaining scalar identity: the all-inactive sector has weight 9,
and each two-active sector has an additional weight 3. -/
def diagonalWeight20 (a : Fin 64) : Int :=
  if a.val = 63 then 9
  else if inPair 0 3 a ∨ inPair 1 3 a ∨ inPair 2 3 a then 3 else 0

def sectorZero20 (i j : Fin 3) (a b : Fin 64) : Int :=
  if i = j ∧ a = b then diagonalWeight20 a else 0

private lemma h20_inactive_left {i j : Fin 3} {b : Nat} (hb : b < 3) :
    H20 (4 * i.val + 3) (4 * j.val + b) = 0 :=
  (show ∀ i j b : Fin 3, H20 (4 * i.val + 3) (4 * j.val + b.val) = 0 by decide) i j ⟨b, hb⟩

private lemma h20_inactive_right {i j : Fin 3} {a : Nat} (ha : a < 3) :
    H20 (4 * i.val + a) (4 * j.val + 3) = 0 :=
  (show ∀ i j a : Fin 3, H20 (4 * i.val + a.val) (4 * j.val + 3) = 0 by decide) i j ⟨a, ha⟩

private lemma h20_inactive_both (i j : Fin 3) :
    H20 (4 * i.val + 3) (4 * j.val + 3) = if i = j then 3 else 0 := by
  revert i j; decide

private lemma targetA_eq_h20 {i j : Fin 3} {a b : Nat} (ha : a < 3) (hb : b < 3) :
    targetA (3 * i.val + a) (3 * j.val + b) =
      H20 (4 * i.val + a) (4 * j.val + b) + (if i = j ∧ a = b then 6 else 0) :=
  (show ∀ i j a b : Fin 3,
    targetA (3 * i.val + a.val) (3 * j.val + b.val) =
      H20 (4 * i.val + a.val) (4 * j.val + b.val) + (if i = j ∧ a.val = b.val then 6 else 0) by
    decide) i j ⟨a, ha⟩ ⟨b, hb⟩

private lemma two_mul_targetB_eq_h20 {i j : Fin 3} {a0 a1 b0 b1 : Nat}
    (ha0 : a0 < 3) (ha1 : a1 < 3) (hb0 : b0 < 3) (hb1 : b1 < 3) :
    2 * targetB (9 * i.val + (3 * a0 + a1)) (9 * j.val + (3 * b0 + b1)) =
      (if a1 = b1 then H20 (4 * i.val + a0) (4 * j.val + b0) else 0) +
      (if a0 = b0 then H20 (4 * i.val + a1) (4 * j.val + b1) else 0) :=
  (show ∀ i j a0 a1 b0 b1 : Fin 3,
    2 * targetB (9 * i.val + (3 * a0.val + a1.val)) (9 * j.val + (3 * b0.val + b1.val)) =
      (if a1.val = b1.val then H20 (4 * i.val + a0.val) (4 * j.val + b0.val) else 0) +
      (if a0.val = b0.val then H20 (4 * i.val + a1.val) (4 * j.val + b1.val) else 0) by
    decide) i j ⟨a0, ha0⟩ ⟨a1, ha1⟩ ⟨b0, hb0⟩ ⟨b1, hb1⟩

private lemma sum_sectorB20 (k : Fin 3) (i j : Fin 3) (a b : Fin 64) :
    (∑ s : Fin 4, sectorB20 k s i j a b) =
    if copyDigit k a = copyDigit k b ∧
       copyRest k a / 4 < 3 ∧ copyRest k a % 4 < 3 ∧
       copyRest k b / 4 < 3 ∧ copyRest k b % 4 < 3 then
      (if copyDigit k a = 3 then 2 else 1) *
        targetB (9 * i.val + (bLocal k a).val) (9 * j.val + (bLocal k b).val)
    else 0 := by
  have hda : copyDigit k a < 4 := by
    have := a.isLt; fin_cases k <;> simp [copyDigit] <;> omega
  rw [Fin.sum_univ_four]
  unfold sectorB20 inPair
  have h0 : (0 : Fin 4).val = 0 := rfl
  have h1 : (1 : Fin 4).val = 1 := rfl
  have h2 : (2 : Fin 4).val = 2 := rfl
  have h3 : (3 : Fin 4).val = 3 := rfl
  simp only [h0, h1, h2, h3]
  have hcase : copyDigit k a = 0 ∨ copyDigit k a = 1 ∨ copyDigit k a = 2 ∨ copyDigit k a = 3 := by
    omega
  rcases hcase with hc | hc | hc | hc <;> simp [hc] <;> split_ifs <;> omega

set_option maxHeartbeats 800000 in
/-- Entrywise sector assembly checked algebraically across all eight orthogonal
support sectors, before taking square roots of any weights. No separability or
positivity premise is needed. -/
theorem threeCopy_sector_assembly (i j : Fin 3) :
    ∀ a b : Fin 64,
      threeCopyH20 i j a b =
      sectorZero20 i j a b + (∑ k : Fin 3, sectorA20 k i j a b) +
        ∑ k : Fin 3, ∑ s : Fin 4, sectorB20 k s i j a b := by
  intro a b
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  simp_rw [sum_sectorB20]
  have haLt := a.isLt
  have hbLt := b.isLt
  set a0 := a.val / 16
  set a1 := a.val / 4 % 4
  set a2 := a.val % 4
  set b0 := b.val / 16
  set b1 := b.val / 4 % 4
  set b2 := b.val % 4
  have ha04 : a0 < 4 := by omega
  have ha14 : a1 < 4 := by omega
  have ha24 : a2 < 4 := by omega
  have hb04 : b0 < 4 := by omega
  have hb14 : b1 < 4 := by omega
  have hb24 : b2 < 4 := by omega
  have hab_iff : a = b ↔ a0 = b0 ∧ a1 = b1 ∧ a2 = b2 := by
    rw [Fin.ext_iff]; omega
  have hcd : copyDigit 0 a = a0 ∧ copyDigit 1 a = a1 ∧ copyDigit 2 a = a2 ∧
             copyDigit 0 b = b0 ∧ copyDigit 1 b = b1 ∧ copyDigit 2 b = b2 := by
    simp [copyDigit, a0, a1, a2, b0, b1, b2]
  have hcr : copyRest 0 a / 4 = a1 ∧ copyRest 0 a % 4 = a2 ∧
             copyRest 1 a / 4 = a0 ∧ copyRest 1 a % 4 = a2 ∧
             copyRest 2 a / 4 = a0 ∧ copyRest 2 a % 4 = a1 ∧
             copyRest 0 b / 4 = b1 ∧ copyRest 0 b % 4 = b2 ∧
             copyRest 1 b / 4 = b0 ∧ copyRest 1 b % 4 = b2 ∧
             copyRest 2 b / 4 = b0 ∧ copyRest 2 b % 4 = b1 := by
    simp only [copyRest, Fin.val_zero, Fin.val_one, Fin.val_two]; omega
  have hcr15 : (copyRest 0 a = 15 ↔ a1 = 3 ∧ a2 = 3) ∧
               (copyRest 1 a = 15 ↔ a0 = 3 ∧ a2 = 3) ∧
               (copyRest 2 a = 15 ↔ a0 = 3 ∧ a1 = 3) ∧
               (copyRest 0 b = 15 ↔ b1 = 3 ∧ b2 = 3) ∧
               (copyRest 1 b = 15 ↔ b0 = 3 ∧ b2 = 3) ∧
               (copyRest 2 b = 15 ↔ b0 = 3 ∧ b1 = 3) := by
    simp only [copyRest, Fin.val_zero, Fin.val_one, Fin.val_two]; omega
  have h63 : a.val = 63 ↔ a0 = 3 ∧ a1 = 3 ∧ a2 = 3 := by omega
  simp only [threeCopyH20, sectorZero20, diagonalWeight20, sectorA20, inSingle, inPair,
    aLocal, bLocal, hcd, hcr, hcr15, h63, hab_iff]
  change (if a1 = b1 ∧ a2 = b2 then H20 (4 * i.val + a0) (4 * j.val + b0) else 0) +
         (if a0 = b0 ∧ a2 = b2 then H20 (4 * i.val + a1) (4 * j.val + b1) else 0) +
         (if a0 = b0 ∧ a1 = b1 then H20 (4 * i.val + a2) (4 * j.val + b2) else 0) = _
  by_cases hpat : (a0 < 3 ↔ b0 < 3) ∧ (a1 < 3 ↔ b1 < 3) ∧ (a2 < 3 ↔ b2 < 3)
  · rcases (show a0 < 3 ∨ a0 = 3 by omega) with ha0 | ha0 <;>
    rcases (show a1 < 3 ∨ a1 = 3 by omega) with ha1 | ha1 <;>
    rcases (show a2 < 3 ∨ a2 = 3 by omega) with ha2 | ha2
    · -- Sector (012, 012, 012)
      have hb0 : b0 < 3 := hpat.1.mp ha0
      have hb1 : b1 < 3 := hpat.2.1.mp ha1
      have hb2 : b2 < 3 := hpat.2.2.mp ha2
      have h0 := two_mul_targetB_eq_h20 (i := i) (j := j) ha1 ha2 hb1 hb2
      have h1 := two_mul_targetB_eq_h20 (i := i) (j := j) ha0 ha2 hb0 hb2
      have h2 := two_mul_targetB_eq_h20 (i := i) (j := j) ha0 ha1 hb0 hb1
      simp only [Nat.mod_eq_of_lt ha0, Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt ha2,
        Nat.mod_eq_of_lt hb0, Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hb2,
        ha0, ha1, ha2, hb0, hb1, hb2,
        show a0 ≠ 3 by omega, show a1 ≠ 3 by omega, show a2 ≠ 3 by omega,
        ite_false, and_true, true_and, and_false, false_and, add_zero, one_mul]
      by_cases e0 : a0 = b0 <;> by_cases e1 : a1 = b1 <;> by_cases e2 : a2 = b2 <;>
        simp only [e0, e1, e2, ite_true, ite_false, and_self, and_false, and_true] at h0 h1 h2 ⊢ <;> omega
    · -- Sector (012, 012, 3)
      have hb0 : b0 < 3 := hpat.1.mp ha0
      have hb1 : b1 < 3 := hpat.2.1.mp ha1
      have hb2 : b2 = 3 := by omega
      have h2 := two_mul_targetB_eq_h20 (i := i) (j := j) ha0 ha1 hb0 hb1
      have h3 := h20_inactive_both i j
      simp only [ha2, hb2, Nat.mod_eq_of_lt ha0, Nat.mod_eq_of_lt ha1,
        Nat.mod_eq_of_lt hb0, Nat.mod_eq_of_lt hb1,
        ha0, ha1, hb0, hb1, show ¬(3 < 3) by omega,
        show a0 ≠ 3 by omega, show a1 ≠ 3 by omega,
        ite_true, ite_false, and_true, true_and, and_false, false_and,
        add_zero, zero_add, h3]
      by_cases hij : i = j <;> by_cases e0 : a0 = b0 <;> by_cases e1 : a1 = b1 <;>
        simp only [hij, e0, e1, ite_true, ite_false, and_self, and_false, and_true] at h2 ⊢ <;> omega
    · -- Sector (012, 3, 012)
      have hb0 : b0 < 3 := hpat.1.mp ha0
      have hb1 : b1 = 3 := by omega
      have hb2 : b2 < 3 := hpat.2.2.mp ha2
      have h1 := two_mul_targetB_eq_h20 (i := i) (j := j) ha0 ha2 hb0 hb2
      have h3 := h20_inactive_both i j
      simp only [ha1, hb1, Nat.mod_eq_of_lt ha0, Nat.mod_eq_of_lt ha2,
        Nat.mod_eq_of_lt hb0, Nat.mod_eq_of_lt hb2,
        ha0, ha2, hb0, hb2, show ¬(3 < 3) by omega,
        show a0 ≠ 3 by omega, show a2 ≠ 3 by omega,
        ite_true, ite_false, and_true, true_and, and_false, false_and, or_false,
        add_zero, zero_add, h3]
      by_cases hij : i = j <;> by_cases e0 : a0 = b0 <;> by_cases e2 : a2 = b2 <;>
        simp only [hij, e0, e2, ite_true, ite_false, and_self, and_false, and_true] at h1 ⊢ <;> omega
    · -- Sector (012, 3, 3)
      have hb0 : b0 < 3 := hpat.1.mp ha0
      have hb1 : b1 = 3 := by omega
      have hb2 : b2 = 3 := by omega
      have hA := targetA_eq_h20 (i := i) (j := j) ha0 hb0
      have h3 := h20_inactive_both i j
      simp only [ha1, ha2, hb1, hb2, Nat.mod_eq_of_lt ha0, Nat.mod_eq_of_lt hb0,
        ha0, hb0, show ¬(3 < 3) by omega, show a0 ≠ 3 by omega,
        ite_true, ite_false, and_true, and_false, false_and, or_self,
        add_zero, h3, hA]
      by_cases hij : i = j <;> by_cases e0 : a0 = b0 <;>
        simp only [hij, e0, ite_true, ite_false, and_self, and_false, false_and] <;> omega
    · -- Sector (3, 012, 012)
      have hb0 : b0 = 3 := by omega
      have hb1 : b1 < 3 := hpat.2.1.mp ha1
      have hb2 : b2 < 3 := hpat.2.2.mp ha2
      have h0 := two_mul_targetB_eq_h20 (i := i) (j := j) ha1 ha2 hb1 hb2
      have h3 := h20_inactive_both i j
      simp only [ha0, hb0, Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt ha2,
        Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hb2,
        ha1, ha2, hb1, hb2, show ¬(3 < 3) by omega,
        show a1 ≠ 3 by omega, show a2 ≠ 3 by omega,
        ite_true, ite_false, and_true, true_and, and_false, false_and, or_false,
        add_zero, h3]
      by_cases hij : i = j <;> by_cases e1 : a1 = b1 <;> by_cases e2 : a2 = b2 <;>
        simp only [hij, e1, e2, ite_true, ite_false, and_self, and_false, and_true] at h0 ⊢ <;> omega
    · -- Sector (3, 012, 3)
      have hb0 : b0 = 3 := by omega
      have hb1 : b1 < 3 := hpat.2.1.mp ha1
      have hb2 : b2 = 3 := by omega
      have hA := targetA_eq_h20 (i := i) (j := j) ha1 hb1
      have h3 := h20_inactive_both i j
      simp only [ha0, ha2, hb0, hb2, Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1,
        ha1, hb1, show ¬(3 < 3) by omega, show a1 ≠ 3 by omega,
        ite_true, ite_false, and_true, true_and, and_false, false_and, or_self,
        add_zero, zero_add, h3, hA]
      by_cases hij : i = j <;> by_cases e1 : a1 = b1 <;>
        simp only [hij, e1, ite_true, ite_false, and_self, and_false, false_and] <;> omega
    · -- Sector (3, 3, 012)
      have hb0 : b0 = 3 := by omega
      have hb1 : b1 = 3 := by omega
      have hb2 : b2 < 3 := hpat.2.2.mp ha2
      have hA := targetA_eq_h20 (i := i) (j := j) ha2 hb2
      have h3 := h20_inactive_both i j
      simp only [ha0, ha1, hb0, hb1, Nat.mod_eq_of_lt ha2, Nat.mod_eq_of_lt hb2,
        ha2, hb2, show ¬(3 < 3) by omega, show a2 ≠ 3 by omega,
        ite_true, ite_false, and_true, true_and, and_false, false_and, or_self,
        add_zero, zero_add, h3, hA]
      by_cases hij : i = j <;> by_cases e2 : a2 = b2 <;>
        simp only [hij, e2, ite_true, ite_false, and_self, and_false, false_and] <;> omega
    · -- Sector (3, 3, 3)
      have hb0 : b0 = 3 := by omega
      have hb1 : b1 = 3 := by omega
      have hb2 : b2 = 3 := by omega
      have h3 := h20_inactive_both i j
      simp only [ha0, ha1, ha2, hb0, hb1, hb2, show ¬(3 < 3) by omega,
        ite_true, ite_false, and_true, and_false, or_self, add_zero, h3]
      by_cases hij : i = j <;> simp [hij]
  · -- Off-diagonal sector: a and b lie in different sectors, so both sides vanish
    clear hcd hcr hcr15 h63 hab_iff
    have hL0 : (if a1 = b1 ∧ a2 = b2 then H20 (4 * i.val + a0) (4 * j.val + b0) else 0) = 0 := by
      split_ifs with h
      · rcases (show (a0 = 3 ∧ b0 < 3) ∨ (a0 < 3 ∧ b0 = 3) by omega) with ⟨ha3, hb⟩ | ⟨ha, hb3⟩
        · rw [ha3]; exact h20_inactive_left hb
        · rw [hb3]; exact h20_inactive_right ha
      · rfl
    have hL1 : (if a0 = b0 ∧ a2 = b2 then H20 (4 * i.val + a1) (4 * j.val + b1) else 0) = 0 := by
      split_ifs with h
      · rcases (show (a1 = 3 ∧ b1 < 3) ∨ (a1 < 3 ∧ b1 = 3) by omega) with ⟨ha3, hb⟩ | ⟨ha, hb3⟩
        · rw [ha3]; exact h20_inactive_left hb
        · rw [hb3]; exact h20_inactive_right ha
      · rfl
    have hL2 : (if a0 = b0 ∧ a1 = b1 then H20 (4 * i.val + a2) (4 * j.val + b2) else 0) = 0 := by
      split_ifs with h
      · rcases (show (a2 = 3 ∧ b2 < 3) ∨ (a2 < 3 ∧ b2 = 3) by omega) with ⟨ha3, hb⟩ | ⟨ha, hb3⟩
        · rw [ha3]; exact h20_inactive_left hb
        · rw [hb3]; exact h20_inactive_right ha
      · rfl
    rw [hL0, hL1, hL2]
    have hneq : ¬(a0 = b0 ∧ a1 = b1 ∧ a2 = b2) := by omega
    have hZ : ¬(i = j ∧ a0 = b0 ∧ a1 = b1 ∧ a2 = b2) := fun h => hneq h.2
    have hA0 : ¬((a0 < 3 ∧ a1 = 3 ∧ a2 = 3) ∧ (b0 < 3 ∧ b1 = 3 ∧ b2 = 3)) :=
      fun ⟨⟨ha0, ha1, ha2⟩, ⟨hb0, hb1, hb2⟩⟩ => hpat ⟨by omega, by omega, by omega⟩
    have hA1 : ¬((a1 < 3 ∧ a0 = 3 ∧ a2 = 3) ∧ (b1 < 3 ∧ b0 = 3 ∧ b2 = 3)) :=
      fun ⟨⟨ha1, ha0, ha2⟩, ⟨hb1, hb0, hb2⟩⟩ => hpat ⟨by omega, by omega, by omega⟩
    have hA2 : ¬((a2 < 3 ∧ a0 = 3 ∧ a1 = 3) ∧ (b2 < 3 ∧ b0 = 3 ∧ b1 = 3)) :=
      fun ⟨⟨ha2, ha0, ha1⟩, ⟨hb2, hb0, hb1⟩⟩ => hpat ⟨by omega, by omega, by omega⟩
    have hB0 : ¬(a0 = b0 ∧ a1 < 3 ∧ a2 < 3 ∧ b1 < 3 ∧ b2 < 3) :=
      fun ⟨h0, ha1, ha2, hb1, hb2⟩ => hpat ⟨by omega, by omega, by omega⟩
    have hB1 : ¬(a1 = b1 ∧ a0 < 3 ∧ a2 < 3 ∧ b0 < 3 ∧ b2 < 3) :=
      fun ⟨h1, ha0, ha2, hb0, hb2⟩ => hpat ⟨by omega, by omega, by omega⟩
    have hB2 : ¬(a2 = b2 ∧ a0 < 3 ∧ a1 < 3 ∧ b0 < 3 ∧ b1 < 3) :=
      fun ⟨h2, ha0, ha1, hb0, hb1⟩ => hpat ⟨by omega, by omega, by omega⟩
    simp only [hZ, hA0, hA1, hA2, hB0, hB1, hB2, ite_false, add_zero]

abbrev FullOrbitIndex :=
  (Fin 3 × Fin 64) ⊕ ((Fin 3 × AOrbitIndex) ⊕ (Fin 3 × Fin 4 × BOrbitIndex))

def zeroU (g : Fin 3 × Fin 64) (i : Fin 3) : ℝ :=
  if g.1 = i then Real.sqrt ((diagonalWeight20 g.2 : ℝ) / 20) else 0

def zeroV (g : Fin 3 × Fin 64) (a : Fin 64) : ℝ := if g.2 = a then 1 else 0

def embeddedAV (k : Fin 3) (g : AOrbitIndex) (a : Fin 64) : ℝ :=
  if inSingle k a then aRealV g (aLocal k a) else 0

def pairWeight (s : Fin 4) : ℝ := if s.val = 3 then 1 else 1/2

def embeddedBU (s : Fin 4) (g : BOrbitIndex) (i : Fin 3) : ℝ :=
  Real.sqrt (pairWeight s) * bRealU g i

def embeddedBV (k : Fin 3) (s : Fin 4) (g : BOrbitIndex) (a : Fin 64) : ℝ :=
  if inPair k s a then bRealV g (bLocal k a) else 0

def fullU (g : FullOrbitIndex) (i : Fin 3) : ℝ :=
  match g with
  | Sum.inl n => zeroU n i
  | Sum.inr (Sum.inl (_, h)) => aRealU h i
  | Sum.inr (Sum.inr (_, s, h)) => embeddedBU s h i

def fullV (g : FullOrbitIndex) (a : Fin 64) : ℝ :=
  match g with
  | Sum.inl n => zeroV n a
  | Sum.inr (Sum.inl (k, h)) => embeddedAV k h a
  | Sum.inr (Sum.inr (k, s, h)) => embeddedBV k s h a

theorem zeroSectorFactorization (i j : Fin 3) (a b : Fin 64) :
    (∑ g : Fin 3 × Fin 64, (zeroU g i * zeroV g a) *
      (zeroU g j * zeroV g b)) =
      (sectorZero20 i j a b : ℝ) / 20 := by
  have hw : 0 ≤ (diagonalWeight20 a : ℝ) / 20 := by
    unfold diagonalWeight20
    split_ifs <;> norm_num
  rw [Finset.sum_eq_single (i,a)]
  · by_cases hij : i = j
    · subst j
      by_cases hab : a = b
      · subst b
        simp only [zeroU, zeroV, sectorZero20, ite_true, and_self, mul_one]
        rw [← pow_two, Real.sq_sqrt hw]
      · simp [zeroU, zeroV, sectorZero20, hab]
    · simp [zeroU, zeroV, sectorZero20, hij]
  · intro g _ hne
    by_cases hi : g.1 = i
    · have ha : g.2 ≠ a := by
        intro ha
        exact hne (Prod.ext hi ha)
      simp [zeroV, ha]
    · simp [zeroU, hi]
  · simp

theorem embeddedAFactorization (k : Fin 3) (i j : Fin 3) (a b : Fin 64) :
    (∑ g : AOrbitIndex,
      (aRealU g i * embeddedAV k g a) * (aRealU g j * embeddedAV k g b)) =
      (sectorA20 k i j a b : ℝ) / 20 := by
  by_cases ha : inSingle k a <;> by_cases hb : inSingle k b
  · simpa [embeddedAV, sectorA20, ha, hb] using
      aRealFactorization i (aLocal k a) j (aLocal k b)
  · simp [embeddedAV, sectorA20, ha, hb]
  · simp [embeddedAV, sectorA20, ha, hb]
  · simp [embeddedAV, sectorA20, ha, hb]

theorem embeddedBFactorization (k : Fin 3) (s : Fin 4)
    (i j : Fin 3) (a b : Fin 64) :
    (∑ g : BOrbitIndex,
      (embeddedBU s g i * embeddedBV k s g a) *
      (embeddedBU s g j * embeddedBV k s g b)) =
      (sectorB20 k s i j a b : ℝ) / 20 := by
  by_cases ha : inPair k s a <;> by_cases hb : inPair k s b
  · have hw : 0 ≤ pairWeight s := by
      unfold pairWeight
      split_ifs <;> norm_num
    have hterm (g : BOrbitIndex) :
        (embeddedBU s g i * embeddedBV k s g a) *
        (embeddedBU s g j * embeddedBV k s g b) =
        pairWeight s * ((bRealU g i * bRealV g (bLocal k a)) *
          (bRealU g j * bRealV g (bLocal k b))) := by
      simp only [embeddedBU, embeddedBV, ha, hb, ite_true]
      calc
        _ = (Real.sqrt (pairWeight s))^2 *
          ((bRealU g i * bRealV g (bLocal k a)) *
            (bRealU g j * bRealV g (bLocal k b))) := by ring
        _ = _ := by rw [Real.sq_sqrt hw]
    rw [Finset.sum_congr rfl (fun g _ => hterm g), ← Finset.mul_sum,
      bRealFactorization]
    by_cases h : s.val = 3 <;>
      simp [pairWeight, sectorB20, ha, hb, h] <;> ring
  · simp [embeddedBU, embeddedBV, sectorB20, ha, hb]
  · simp [embeddedBU, embeddedBV, sectorB20, ha, hb]
  · simp [embeddedBU, embeddedBV, sectorB20, ha, hb]

/-- The complete three-copy Gram admits an explicit real product
decomposition on the parameter/support bipartition. -/
theorem fullSectorFactorization (i j : Fin 3) (a b : Fin 64) :
    (∑ g : FullOrbitIndex, (fullU g i * fullV g a) * (fullU g j * fullV g b)) =
      threeCopyGram (i,a) (j,b) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  change (∑ g : Fin 3 × Fin 64, (zeroU g i * zeroV g a) * (zeroU g j * zeroV g b)) +
      ((∑ g : Fin 3 × AOrbitIndex,
        (aRealU g.2 i * embeddedAV g.1 g.2 a) *
        (aRealU g.2 j * embeddedAV g.1 g.2 b)) +
       (∑ g : Fin 3 × Fin 4 × BOrbitIndex,
        (embeddedBU g.2.1 g.2.2 i * embeddedBV g.1 g.2.1 g.2.2 a) *
        (embeddedBU g.2.1 g.2.2 j * embeddedBV g.1 g.2.1 g.2.2 b))) = _
  rw [zeroSectorFactorization, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have ha : (∑ k : Fin 3, ∑ g : AOrbitIndex,
      (aRealU g i * embeddedAV k g a) * (aRealU g j * embeddedAV k g b)) =
      ∑ k : Fin 3, (sectorA20 k i j a b : ℝ) / 20 := by
    apply Finset.sum_congr rfl
    intro k _
    exact embeddedAFactorization k i j a b
  have hb : (∑ k : Fin 3, ∑ g : Fin 4 × BOrbitIndex,
      (embeddedBU g.1 g.2 i * embeddedBV k g.1 g.2 a) *
      (embeddedBU g.1 g.2 j * embeddedBV k g.1 g.2 b)) =
      ∑ k : Fin 3, ∑ s : Fin 4, (sectorB20 k s i j a b : ℝ) / 20 := by
    apply Finset.sum_congr rfl
    intro k _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro s _
    exact embeddedBFactorization k s i j a b
  rw [ha, hb]
  simp_rw [← Finset.sum_div]
  have h := threeCopy_sector_assembly i j a b
  change _ = (threeCopyH20 i j a b : ℝ) / 20
  rw [h]
  push_cast
  ring

/-- Reindex the finite explicit factor family by Fin M, as required by
the measurement-construction theorem. -/
theorem exists_threeCopy_productFactorization :
    ∃ (M : ℕ) (u : Fin M → Fin 3 → ℝ) (v : Fin M → Fin 64 → ℝ),
      productFactorMatrix u v * (productFactorMatrix u v)ᴴ = threeCopyGram := by
  let e := (Fintype.equivFin FullOrbitIndex).symm
  refine ⟨Fintype.card FullOrbitIndex, fun g => fullU (e g),
    fun g => fullV (e g), ?_⟩
  ext r c
  rcases r with ⟨i,a⟩
  rcases c with ⟨j,b⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, productFactorMatrix,
    star_trivial]
  calc
    (∑ g : Fin (Fintype.card FullOrbitIndex),
        (fullU (e g) i * fullV (e g) a) * (fullU (e g) j * fullV (e g) b)) =
      ∑ g : FullOrbitIndex,
        (fullU g i * fullV g a) * (fullU g j * fullV g b) :=
      Equiv.sum_comp e (fun g =>
        (fullU g i * fullV g a) * (fullU g j * fullV g b))
    _ = threeCopyGram (i,a) (j,b) := fullSectorFactorization i j a b

end MeasurementBridge

end

end PN6ThreeCopySLD
