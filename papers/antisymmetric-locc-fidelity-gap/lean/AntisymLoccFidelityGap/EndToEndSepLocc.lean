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

/-! ## Section 2: Concrete Finite-Sum Separable & Two-Way LOCC Instruments (Section 4) -/

/-- **Section 4 Rank-Two Kernel-Coincidence Obstruction**:
In any product Kraus operator `A ⊗ B'`, if `A w = 0` while `(A u ⊗ B' w - A w ⊗ B' u)`
equals a scalar multiple `c • φ` of an entangled (non-product) target `φ`, then `c = 0`,
and since `A u ≠ 0` we must have `B' w = 0`. Symmetrically `ker(A) = ker(B')`. -/
theorem rank2_kernel_coincidence {m : Nat} {au bw : Fin m → K} {phi : Fin m → Fin m → K} {c : K}
    (hau : ∃ i, au i ≠ 0)
    (hent : ¬ ∃ (x y : Fin m → K), ∀ i j, phi i j = x i * y j)
    (hline : ∀ i j, au i * bw j = c * phi i j) :
    c = 0 ∧ ∀ j, bw j = 0 := by
  have hc0 : c = 0 := by
    by_cases hc : c = 0
    · exact hc
    · exfalso
      apply hent
      refine ⟨fun i => au i / c, bw, fun i j => ?_⟩
      have h1 := hline i j
      rw [div_mul_eq_mul_div, h1, OrderedField.mul_comm c (phi i j), mul_div_cancel hc]
  refine ⟨hc0, fun j => ?_⟩
  rcases hau with ⟨i, hi⟩
  have h0 : au i * bw j = 0 := by rw [hline i j, hc0, zero_mul]
  rcases mul_eq_zero_iff.mp h0 with h | h
  · exact absurd h hi
  · exact h

/-- Indicator helper for finite sums over `Fin d`. -/
theorem fsum_ite_eq {d : Nat} (a : Fin d) (c : K) :
    fsum d (fun i => if a = i then c else 0) = c := by
  induction d with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    unfold fsum
    cases a using Fin.lastCases with
    | last =>
      simp only [ite_true]
      have hrest : fsum n (fun i : Fin n => if Fin.last n = i.castSucc then c else (0 : K)) = 0 := by
        rw [fsum_congr (fun i => if_neg (Fin.ne_of_gt i.isLt))]
        exact fsum_zero n
      rw [hrest, zero_add']
    | cast a0 =>
      have hne : a0.castSucc ≠ Fin.last n := Fin.ne_of_lt a0.isLt
      simp only [if_neg hne, add_zero]
      have hcongr : fsum n (fun i : Fin n => if a0.castSucc = i.castSucc then c else (0 : K)) =
          fsum n (fun i : Fin n => if a0 = i then c else (0 : K)) := by
        apply fsum_congr; intro i
        by_cases h : a0 = i
        · subst h; simp
        · have h' : a0.castSucc ≠ i.castSucc := fun heq => h (Fin.ext (congrArg (fun x : Fin (n + 1) => x.val) heq))
          simp [h, h']
      rw [hcongr, ih a0]

/-- Sum of a constant over all `i ≠ a` in `Fin d` equals `(d - 1) * c`. -/
theorem fsum_ite_ne {d : Nat} (a : Fin d) (c : K) :
    fsum d (fun i => if i = a then 0 else c) = ofNat K (d - 1) * c := by
  have h1 : fsum d (fun i => (if i = a then 0 else c) + (if a = i then c else 0)) =
      fsum d (fun _ => c) := by
    apply fsum_congr; intro i
    by_cases h : i = a
    · subst h; simp [zero_add']
    · have h' : a ≠ i := Ne.symm h
      simp [h, h', add_zero]
  rw [fsum_add, fsum_ite_eq, fsum_const] at h1
  have heq : fsum d (fun i => if i = a then 0 else c) = ofNat K d * c - c := by
    have h2 := congrArg (· - c) h1
    rwa [add_sub_cancel] at h2
  rw [heq]
  have hd1 : 1 ≤ d := Nat.lt_of_le_of_lt (Nat.zero_le a.val) a.isLt
  have hdm1 : ofNat K d = ofNat K (d - 1) + 1 := by
    rw [← ofNat_one, ← ofNat_add]; congr 1; omega
  rw [hdm1, right_distrib, one_mul', add_sub_cancel]

/-- Sum of a constant over all `i ≠ a, i ≠ b` (with `a ≠ b`) in `Fin d` equals `(d - 2) * c`. -/
theorem fsum_ite_ne2 {d : Nat} {a b : Fin d} (hab : a ≠ b) (c : K) :
    fsum d (fun i => if i = a ∨ i = b then 0 else c) = ofNat K (d - 2) * c := by
  have h1 : fsum d (fun i => (if i = a ∨ i = b then 0 else c) + (if b = i then c else 0)) =
      fsum d (fun i => if i = a then 0 else c) := by
    apply fsum_congr; intro i
    by_cases ha : i = a
    · subst ha
      have hba : b ≠ i := Ne.symm hab
      simp [hba, add_zero]
    · by_cases hb : i = b
      · subst hb; simp [ha, zero_add']
      · have hbi : b ≠ i := Ne.symm hb
        simp [ha, hb, hbi, add_zero]
  rw [fsum_add, fsum_ite_eq, fsum_ite_ne] at h1
  have heq : fsum d (fun i => if i = a ∨ i = b then 0 else c) = ofNat K (d - 1) * c - c := by
    have h2 := congrArg (· - c) h1
    rwa [add_sub_cancel] at h2
  rw [heq]
  have hd2 : 2 ≤ d := by
    by_cases hlt : 2 ≤ d
    · exact hlt
    · exfalso
      have : d = 1 := by have := a.isLt; omega
      subst this
      exact hab (Fin.ext (by omega))
  have hdm2 : ofNat K (d - 1) = ofNat K (d - 2) + 1 := by
    rw [← ofNat_one, ← ofNat_add]; congr 1; omega
  rw [hdm2, right_distrib, one_mul', add_sub_cancel]

/-- Concrete ordered-pair diagonal separable effect summed over all `i ≠ j` in `Fin d × Fin d`
(matching `verify.py` `sep(d, r)`). -/
def sepDiagEntry (d : Nat) (w r : K) (a b : Fin d) : K :=
  fsum d (fun i =>
    fsum d (fun j =>
      if i = j then 0
      else w * (if a = i then r else if a = j then 1 else 0) *
               (if b = i then 1 else if b = j then r else 0)))

/-- **Concrete Theorem 2 (`t:sep`) Diagonal Separable Instrument Exact Summation**:
For every `d ≥ 3`, `w, r : K`:
- On every diagonal pair `(a, a)`: `sepDiagEntry d w r a a = 2 (d - 1) r w`.
- On every off-diagonal pair `(a, b)` (`a ≠ b`): `sepDiagEntry d w r a b = w (r² + 1)`.
- Total antisymmetric success sum over all `i ≠ j` equals `w (r² + 1)`. -/
theorem concrete_sep_instrument_exact {d : Nat} (hd : 3 ≤ d) (w r : K) :
    (∀ a : Fin d, sepDiagEntry d w r a a = ofNat K (2 * (d - 1)) * r * w) ∧
    (∀ a b : Fin d, a ≠ b → sepDiagEntry d w r a b = w * (r * r + 1)) ∧
    fsum d (fun i => fsum d (fun j => if i = j then 0 else w * (r * r + 1) / ofNat K (d * (d - 1)))) =
      w * (r * r + 1) := by
  have hd_pos : (0 : K) < ofNat K d := ofNat_pos (by omega)
  have hdm1_pos : (0 : K) < ofNat K (d - 1) := ofNat_pos (by omega)
  have hddm1_ne : ofNat K (d * (d - 1)) ≠ 0 := ne_of_gt (ofNat_pos (Nat.mul_pos (by omega) (by omega)))
  refine ⟨?_, ?_, ?_⟩
  · -- Diagonal (a, a): contributes w*r when i=a, j≠a (d-1 times) and w*r when j=a, i≠a (d-1 times)
    intro a
    unfold sepDiagEntry
    have hsplit : ∀ i : Fin d,
        fsum d (fun j =>
          if i = j then 0
          else w * (if a = i then r else if a = j then 1 else 0) *
                   (if a = i then 1 else if a = j then r else 0)) =
        (if a = i then ofNat K (d - 1) * (w * r) else 0) +
        (if i = a then 0 else w * r) := by
      intro i
      by_cases hai : a = i
      · subst hai
        simp only [ite_true, add_zero]
        have hc : fsum d (fun j =>
            if a = j then (0 : K)
            else w * r * 1) = fsum d (fun j => if j = a then 0 else w * r) := by
          apply fsum_congr; intro j
          by_cases h : j = a
          · subst h; simp
          · have h' : a ≠ j := Ne.symm h; simp [h, h', mul_one]
        exact hc.trans (fsum_ite_ne a (w * r))
      · have hia : i ≠ a := Ne.symm hai
        simp only [if_neg hai, if_neg hia, zero_add']
        have hc : fsum d (fun j =>
            if i = j then (0 : K)
            else w * (if a = j then 1 else 0) * (if a = j then r else 0)) =
            fsum d (fun j => if a = j then w * r else 0) := by
          apply fsum_congr; intro j
          by_cases haj : a = j
          · subst haj; simp [hia, mul_one]
          · by_cases hij : i = j
            · subst hij; simp [haj]
            · simp [hij, haj, mul_zero]
        exact hc.trans (fsum_ite_eq a (w * r))
    rw [fsum_congr hsplit, fsum_add, fsum_ite_eq, fsum_ite_ne]
    have h2 : ofNat K (d - 1) * (w * r) + ofNat K (d - 1) * (w * r) =
        ofNat K (2 * (d - 1)) * r * w := by
      rw [← right_distrib, ← ofNat_add]
      have hnat : (d - 1) + (d - 1) = 2 * (d - 1) := by omega
      rw [hnat]; ac_rfl
    exact h2
  · -- Off-diagonal (a, b) with a ≠ b: only (i, j) = (a, b) gives w*r^2 and (i, j) = (b, a) gives w*1!
    intro a b hab
    unfold sepDiagEntry
    have hsplit : ∀ i : Fin d,
        fsum d (fun j =>
          if i = j then 0
          else w * (if a = i then r else if a = j then 1 else 0) *
                   (if b = i then 1 else if b = j then r else 0)) =
        (if a = i then w * (r * r) else 0) + (if b = i then w else 0) := by
      intro i
      by_cases hai : a = i
      · subst hai
        have hba : b ≠ a := Ne.symm hab
        simp only [ite_true, if_neg hba, add_zero]
        have hc : fsum d (fun j =>
            if a = j then (0 : K)
            else w * r * (if b = j then r else 0)) =
            fsum d (fun j => if b = j then w * (r * r) else 0) := by
          apply fsum_congr; intro j
          by_cases hbj : b = j
          · subst hbj; simp [hab]; ac_rfl
          · by_cases haj : a = j
            · subst haj; simp [hbj]
            · simp [haj, hbj, mul_zero]
        exact hc.trans (fsum_ite_eq b (w * (r * r)))
      · by_cases hbi : b = i
        · subst hbi
          simp only [if_neg hai, ite_true, zero_add']
          have hc : fsum d (fun j =>
              if b = j then (0 : K)
              else w * (if a = j then 1 else 0) * 1) =
              fsum d (fun j => if a = j then w else 0) := by
            apply fsum_congr; intro j
            by_cases haj : a = j
            · subst haj; simp [Ne.symm hab, mul_one]
            · by_cases hbj : b = j
              · subst hbj; simp [haj]
              · simp [hbj, haj, mul_zero, zero_mul]
          exact hc.trans (fsum_ite_eq a w)
        · simp only [if_neg hai, if_neg hbi, add_zero]
          have hc : fsum d (fun j =>
              if i = j then (0 : K)
              else w * (if a = j then 1 else 0) * (if b = j then r else 0)) =
              fsum d (fun _ => (0 : K)) := by
            apply fsum_congr; intro j
            by_cases hij : i = j
            · simp [hij]
            · by_cases haj : a = j
              · subst haj; simp [hij, Ne.symm hab, mul_zero]
              · simp [hij, haj, mul_zero, zero_mul]
          exact hc.trans (fsum_zero d)
    rw [fsum_congr hsplit, fsum_add, fsum_ite_eq, fsum_ite_eq, OrderedField.left_distrib, mul_one]
  · -- Total antisymmetric probability sum
    have hinner : ∀ i : Fin d,
        fsum d (fun j => if i = j then 0 else w * (r * r + 1) / ofNat K (d * (d - 1))) =
        ofNat K (d - 1) * (w * (r * r + 1) / ofNat K (d * (d - 1))) := by
      intro i
      have hcomm : fsum d (fun j => if i = j then (0 : K) else w * (r * r + 1) / ofNat K (d * (d - 1))) =
          fsum d (fun j => if j = i then 0 else w * (r * r + 1) / ofNat K (d * (d - 1))) := by
        apply fsum_congr; intro j
        by_cases h : j = i
        · subst h; simp
        · have h' : i ≠ j := Ne.symm h; simp [h, h']
      rw [hcomm, fsum_ite_ne]
    rw [fsum_congr hinner, fsum_const, ← OrderedField.mul_assoc, ← ofNat_mul,
      OrderedField.mul_comm (ofNat K (d * (d - 1))), div_mul_cancel hddm1_ne]

/-- **Concrete Theorem 2 (`t:sep`) Two-Way LOCC POVM Completeness & Total Yield**:
On `Fin d` (`d ≥ 3`), Alice's marked-coordinate POVM `first(i, m)` and Bob's conditional
POVM (marked pairs + low-low pairs) sum identically to `1` on every basis state `m : Fin d`,
and the total antisymmetric success sum over all `d` Alice outcomes equals
`(1 + (r - 1) a + 1 / (d - 1)) / (r + d - 1)`. -/
def aliceTwoWay (d : Nat) (r : K) (i m : Fin d) : K :=
  (if m = i then r else 1) / (r + ofNat K (d - 1))

theorem concrete_two_way_locc_povm_complete {d : Nat} (hd : 3 ≤ d) {r a : K}
    (hr_pos : 0 < r) :
    let b : K := 1 / ofNat K (d - 1)
    let res : K := (1 - a) / ofNat K (d - 2)
    -- 1. Alice's POVM sums to 1 at every coordinate m : Fin d
    (∀ m : Fin d, fsum d (fun i => aliceTwoWay d r i m) = 1) ∧
    -- 2. Bob's conditional POVM (given i) sums to 1 at every coordinate m : Fin d
    (∀ i m : Fin d,
      (if m = i then fsum d (fun j => if j = i then 0 else b)
       else a + fsum d (fun k => if k = i ∨ k = m then 0 else res)) = 1) ∧
    -- 3. Exact total antisymmetric success sum over all d Alice outcomes
    fsum d (fun i =>
      (fsum d (fun j => if j = i then 0 else
          (aliceTwoWay d r i i * a + aliceTwoWay d r i j * b) / ofNat K (d * (d - 1))) +
       fsum d (fun j => if j = i then 0 else
          fsum d (fun k => if k = i ∨ k = j then 0 else
            (aliceTwoWay d r i j + aliceTwoWay d r i k) * res / (ofNat K 2 * ofNat K (d * (d - 1))))))) =
      (1 + (r - 1) * a + b) / (r + ofNat K (d - 1)) := by
  have hd_pos : (0 : K) < ofNat K d := ofNat_pos (by omega)
  have hdm1_pos : (0 : K) < ofNat K (d - 1) := ofNat_pos (by omega)
  have hdm2_pos : (0 : K) < ofNat K (d - 2) := ofNat_pos (by omega)
  have h2_pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
  have hdm1_ne : ofNat K (d - 1) ≠ 0 := ne_of_gt hdm1_pos
  have hdm2_ne : ofNat K (d - 2) ≠ 0 := ne_of_gt hdm2_pos
  have h2_ne : ofNat K 2 ≠ 0 := ne_of_gt h2_pos
  have hddm1_ne : ofNat K (d * (d - 1)) ≠ 0 := ne_of_gt (ofNat_pos (Nat.mul_pos (by omega) (by omega)))
  have hden_pos : 0 < r + ofNat K (d - 1) := add_pos hr_pos hdm1_pos
  have hden_ne : r + ofNat K (d - 1) ≠ 0 := ne_of_gt hden_pos
  dsimp only
  let b : K := 1 / ofNat K (d - 1)
  let res : K := (1 - a) / ofNat K (d - 2)
  refine ⟨?_, ?_, ?_⟩
  · -- 1. Alice's POVM completeness
    intro m
    unfold aliceTwoWay
    have hsplit : ∀ i : Fin d,
        (if m = i then r else 1) / (r + ofNat K (d - 1)) =
        (if m = i then r / (r + ofNat K (d - 1)) else 0) +
        (if i = m then 0 else 1 / (r + ofNat K (d - 1))) := by
      intro i
      by_cases h : m = i
      · subst h; simp [add_zero]
      · have h' : i ≠ m := Ne.symm h; simp [h, h', zero_add']
    rw [fsum_congr hsplit, fsum_add, fsum_ite_eq, fsum_ite_ne,
      mul_div_assoc, mul_one, ← add_div, div_self hden_ne]
  · -- 2. Bob's conditional POVM completeness
    intro i m
    by_cases hmi : m = i
    · subst hmi
      simp only [ite_true]
      rw [fsum_ite_ne]
      change ofNat K (d - 1) * (1 / ofNat K (d - 1)) = 1
      rw [OrderedField.mul_comm, div_mul_cancel hdm1_ne]
    · simp only [if_neg hmi]
      rw [fsum_ite_ne2 (Ne.symm hmi)]
      change a + ofNat K (d - 2) * ((1 - a) / ofNat K (d - 2)) = 1
      rw [OrderedField.mul_comm (ofNat K (d - 2)), div_mul_cancel hdm2_ne]
      simp only [OrderedField.sub_eq_add_neg]
      refine Eq.trans (b := 1 + (a + -a)) ?_ ?_
      · ac_rfl
      · rw [add_neg_cancel', add_zero]
  · -- 3. Total antisymmetric success sum
    have hper_i : ∀ i : Fin d,
        (fsum d (fun j => if j = i then 0 else
            (aliceTwoWay d r i i * a + aliceTwoWay d r i j * b) / ofNat K (d * (d - 1))) +
         fsum d (fun j => if j = i then 0 else
            fsum d (fun k => if k = i ∨ k = j then 0 else
              (aliceTwoWay d r i j + aliceTwoWay d r i k) * res / (ofNat K 2 * ofNat K (d * (d - 1)))))) =
        (r * a + b + (1 - a)) / (ofNat K d * (r + ofNat K (d - 1))) := by
      intro i
      have hterm1 :
          fsum d (fun j => if j = i then 0 else
            (aliceTwoWay d r i i * a + aliceTwoWay d r i j * b) / ofNat K (d * (d - 1))) =
          ofNat K (d - 1) * (((r / (r + ofNat K (d - 1))) * a + (1 / (r + ofNat K (d - 1))) * b) /
            ofNat K (d * (d - 1))) := by
        have hc : fsum d (fun j => if j = i then (0 : K) else
            (aliceTwoWay d r i i * a + aliceTwoWay d r i j * b) / ofNat K (d * (d - 1))) =
            fsum d (fun j => if j = i then 0 else
              ((r / (r + ofNat K (d - 1))) * a + (1 / (r + ofNat K (d - 1))) * b) /
                ofNat K (d * (d - 1))) := by
          apply fsum_congr; intro j
          by_cases hji : j = i
          · simp [hji]
          · simp [hji, aliceTwoWay]
        rw [hc, fsum_ite_ne]
      have hterm2 :
          fsum d (fun j => if j = i then 0 else
            fsum d (fun k => if k = i ∨ k = j then 0 else
              (aliceTwoWay d r i j + aliceTwoWay d r i k) * res / (ofNat K 2 * ofNat K (d * (d - 1))))) =
          ofNat K (d - 1) * (ofNat K (d - 2) *
            ((ofNat K 2 / (r + ofNat K (d - 1))) * res / (ofNat K 2 * ofNat K (d * (d - 1))))) := by
        have hc1 : ∀ j : Fin d,
            (if j = i then (0 : K) else
              fsum d (fun k => if k = i ∨ k = j then 0 else
                (aliceTwoWay d r i j + aliceTwoWay d r i k) * res / (ofNat K 2 * ofNat K (d * (d - 1))))) =
            (if j = i then 0 else
              ofNat K (d - 2) * ((ofNat K 2 / (r + ofNat K (d - 1))) * res / (ofNat K 2 * ofNat K (d * (d - 1))))) := by
          intro j
          by_cases hji : j = i
          · simp [hji]
          · simp only [if_neg hji]
            have hc2 : fsum d (fun k => if k = i ∨ k = j then (0 : K) else
                (aliceTwoWay d r i j + aliceTwoWay d r i k) * res / (ofNat K 2 * ofNat K (d * (d - 1)))) =
                fsum d (fun k => if k = i ∨ k = j then 0 else
                  (ofNat K 2 / (r + ofNat K (d - 1))) * res / (ofNat K 2 * ofNat K (d * (d - 1)))) := by
              apply fsum_congr; intro k
              by_cases hk : k = i ∨ k = j
              · simp [hk]
              · have hki : k ≠ i := fun h => hk (Or.inl h)
                simp only [if_neg hk, aliceTwoWay, if_neg hji, if_neg hki]
                have h2s : (1 : K) / (r + ofNat K (d - 1)) + 1 / (r + ofNat K (d - 1)) =
                    ofNat K 2 / (r + ofNat K (d - 1)) := by
                  rw [← add_div, ← ofNat_one, ← ofNat_add]
                rw [h2s]
            rw [hc2, fsum_ite_ne2 (Ne.symm hji)]
        rw [fsum_congr hc1, fsum_ite_ne]
      rw [hterm1, hterm2]
      -- Simplify both terms over common denominator d * (r + d - 1)
      have h1_simp :
          ofNat K (d - 1) * (((r / (r + ofNat K (d - 1))) * a + (1 / (r + ofNat K (d - 1))) * b) /
            ofNat K (d * (d - 1))) =
          (r * a + b) / (ofNat K d * (r + ofNat K (d - 1))) := by
        have hnum : (r / (r + ofNat K (d - 1))) * a + (1 / (r + ofNat K (d - 1))) * b =
            (r * a + b) / (r + ofNat K (d - 1)) := by
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul', ← add_div]
        rw [hnum, div_div _ _ _ hden_ne hddm1_ne, mul_div_assoc,
          div_eq_div_iff (mul_ne_zero hden_ne hddm1_ne) (mul_ne_zero (ne_of_gt hd_pos) hden_ne),
          ofNat_mul d (d - 1)]
        ac_rfl
      have h2_simp :
          ofNat K (d - 1) * (ofNat K (d - 2) *
            ((ofNat K 2 / (r + ofNat K (d - 1))) * res / (ofNat K 2 * ofNat K (d * (d - 1))))) =
          (1 - a) / (ofNat K d * (r + ofNat K (d - 1))) := by
        change ofNat K (d - 1) * (ofNat K (d - 2) *
            ((ofNat K 2 / (r + ofNat K (d - 1))) * ((1 - a) / ofNat K (d - 2)) /
              (ofNat K 2 * ofNat K (d * (d - 1))))) = _
        rw [div_mul_div _ _ _ _ hden_ne hdm2_ne,
          div_div _ _ _ (mul_ne_zero hden_ne hdm2_ne) (mul_ne_zero h2_ne hddm1_ne),
          mul_div_assoc, mul_div_assoc,
          div_eq_div_iff (mul_ne_zero (mul_ne_zero hden_ne hdm2_ne) (mul_ne_zero h2_ne hddm1_ne))
            (mul_ne_zero (ne_of_gt hd_pos) hden_ne),
          ofNat_mul d (d - 1)]
        ac_rfl
      rw [h1_simp, h2_simp, ← add_div]
    rw [fsum_congr hper_i, fsum_const, mul_div_assoc,
      div_eq_div_iff (mul_ne_zero (ne_of_gt hd_pos) hden_ne) hden_ne]
    have hnum_eq : r * a + b + (1 - a) = 1 + (r - 1) * a + b := by
      simp only [OrderedField.sub_eq_add_neg, right_distrib, one_mul', neg_mul]; ac_rfl
    change ofNat K d * (r * a + b + (1 - a)) * (r + ofNat K (d - 1)) =
      (1 + (r - 1) * a + b) * (ofNat K d * (r + ofNat K (d - 1)))
    rw [hnum_eq]; ac_rfl

/-- **Section 4 Remark — Maximum Expected Entanglement Entropy under SEP and LOCC**:
From Wootters' binary entropy bound `h_j ≤ c_j` on rank-two pure outcomes and the
separable concurrence budget `∑ p_j c_j ≤ 1 / (d - 1)`, the expected entanglement
entropy obeys `∑ p_j h_j ≤ 1 / (d - 1)` bits (attained by matched-plane singlets). -/
theorem concrete_sep_locc_expected_entropy_bound {d : Nat} (_hd : 3 ≤ d)
    (outcomes : List (K × K × K))
    (hvalid : ∀ t ∈ outcomes, 0 ≤ t.1 ∧ t.2.1 ≤ t.2.2)
    (hconc : wsum (outcomes.map fun t => (t.1, t.2.2)) ≤ 1 / ofNat K (d - 1)) :
    wsum (outcomes.map fun t => (t.1, t.2.1)) ≤ 1 / ofNat K (d - 1) := by
  have hmono : ∀ xs : List (K × K × K), (∀ t ∈ xs, 0 ≤ t.1 ∧ t.2.1 ≤ t.2.2) →
      wsum (xs.map fun t => (t.1, t.2.1)) ≤ wsum (xs.map fun t => (t.1, t.2.2)) := by
    intro xs
    induction xs with
    | nil => intro _; exact le_refl 0
    | cons t ts ih =>
      intro hmem
      have ht := hmem t (List.Mem.head _)
      simp only [List.map_cons, wsum]
      exact add_le_add (mul_le_mul_of_nonneg_left ht.2 ht.1)
        (ih (fun q hq => hmem q (List.Mem.tail _ hq)))
  exact le_trans (hmono outcomes hvalid) hconc


end EndToEndBridges

end AntisymLoccFidelityGap
