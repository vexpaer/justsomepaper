import MO338730Formal.F2LinAlg

/-!
# Chord Diagrams, Helfgott's Matrix A'(w), and Signed Ribbon Graph Kernel Bijection (Theorem 2)

Pure Lean 4.36.0 (zero Mathlib) formalization of:
1. Double-occurrence words / chord diagrams `w : ChordDiagram n` of length `2 * n`.
2. Helfgott's Problem 2 integer matrix `A'(w)` (`countBetween w i j`) and exact proof
   that `A'(w) mod 2 = interlaces w` (`countBetween_mod_two`).
3. Signed ribbon graph flag involutions `tau1` (circle arcs) and `tau2` (twisted/untwisted
   ribbon sides) on `Fin (4 * n)`, and `IsBoundaryColoring w d`.
4. **Theorem 2**: Explicit mutual inverses (`kerToColoring` / `coloringToKer`) between
   `ker_F2(M(w) + diag d)` and `IsBoundaryColoring w d`.
-/

namespace MO338730Formal

/-- A chord diagram (double-occurrence word) of size `n` on `2 * n` circle positions:
    each letter `i : Fin n` occurs at two positions `lo i < hi i` in `Fin (2 * n)`,
    and `letterAt` assigns to every position its unique letter. -/
structure ChordDiagram (n : Nat) where
  lo : Fin n → Fin (2 * n)
  hi : Fin n → Fin (2 * n)
  letterAt : Fin (2 * n) → Fin n
  lo_lt_hi : ∀ i : Fin n, (lo i).val < (hi i).val
  letter_lo : ∀ i : Fin n, letterAt (lo i) = i
  letter_hi : ∀ i : Fin n, letterAt (hi i) = i
  pos_eq_lo_or_hi : ∀ (t : Fin (2 * n)) (i : Fin n), letterAt t = i → t = lo i ∨ t = hi i

/-- Helfgott's Problem 2 matrix entry `a'_{i, j}`:
    for `i = j`, `0`; for `i ≠ j`, the number of occurrences of `j` strictly between `lo i` and `hi i`. -/
def countBetween {n : Nat} (w : ChordDiagram n) (i j : Fin n) : Nat :=
  if i = j then 0
  else
    (if (w.lo i).val < (w.lo j).val ∧ (w.lo j).val < (w.hi i).val then 1 else 0) +
    (if (w.lo i).val < (w.hi j).val ∧ (w.hi j).val < (w.hi i).val then 1 else 0)

/-- Interlacing adjacency matrix `M(w)` over `F₂`:
    `true` iff `lo i < lo j < hi i < hi j` or `lo j < lo i < hi j < hi i`. -/
def interlaces {n : Nat} (w : ChordDiagram n) (i j : Fin n) : Bool :=
  decide (
    ((w.lo i).val < (w.lo j).val ∧ (w.lo j).val < (w.hi i).val ∧ (w.hi i).val < (w.hi j).val) ∨
    ((w.lo j).val < (w.lo i).val ∧ (w.lo i).val < (w.hi j).val ∧ (w.hi j).val < (w.hi i).val)
  )

theorem lo_ne_lo {n : Nat} (w : ChordDiagram n) {i j : Fin n} (h : i ≠ j) :
    (w.lo i).val ≠ (w.lo j).val := by
  intro heq
  have := congrArg w.letterAt (Fin.ext heq)
  rw [w.letter_lo, w.letter_lo] at this
  exact h this

theorem lo_ne_hi {n : Nat} (w : ChordDiagram n) {i j : Fin n} (h : i ≠ j) :
    (w.lo i).val ≠ (w.hi j).val := by
  intro heq
  have := congrArg w.letterAt (Fin.ext heq)
  rw [w.letter_lo, w.letter_hi] at this
  exact h this

theorem hi_ne_lo {n : Nat} (w : ChordDiagram n) {i j : Fin n} (h : i ≠ j) :
    (w.hi i).val ≠ (w.lo j).val := by
  intro heq
  have := congrArg w.letterAt (Fin.ext heq)
  rw [w.letter_hi, w.letter_lo] at this
  exact h this

theorem hi_ne_hi {n : Nat} (w : ChordDiagram n) {i j : Fin n} (h : i ≠ j) :
    (w.hi i).val ≠ (w.hi j).val := by
  intro heq
  have := congrArg w.letterAt (Fin.ext heq)
  rw [w.letter_hi, w.letter_hi] at this
  exact h this

/-- `A'(w) mod 2 = M(w)`: `countBetween w i j` is odd iff `i` and `j` interlace. -/
theorem countBetween_mod_two {n : Nat} (w : ChordDiagram n) (i j : Fin n) :
    decide (countBetween w i j % 2 = 1) = interlaces w i j := by
  unfold countBetween interlaces
  by_cases hij : i = j
  · subst hij
    have hlt := w.lo_lt_hi i
    have hnot : ¬(((w.lo i).val < (w.lo i).val ∧ (w.lo i).val < (w.hi i).val ∧ (w.hi i).val < (w.hi i).val) ∨
                  ((w.lo i).val < (w.lo i).val ∧ (w.lo i).val < (w.hi i).val ∧ (w.hi i).val < (w.hi i).val)) := by
      omega
    simp only [ite_true]; rw [decide_eq_false hnot]
    rfl
  · simp only [hij, ite_false]
    have hi := w.lo_lt_hi i
    have hj := w.lo_lt_hi j
    have h1 := lo_ne_lo w hij
    have h2 := lo_ne_hi w hij
    have h3 := hi_ne_lo w hij
    have h4 := hi_ne_hi w hij
    by_cases ha : (w.lo i).val < (w.lo j).val ∧ (w.lo j).val < (w.hi i).val <;>
    by_cases hb : (w.lo i).val < (w.hi j).val ∧ (w.hi j).val < (w.hi i).val
    · have hnot : ¬(((w.lo i).val < (w.lo j).val ∧ (w.lo j).val < (w.hi i).val ∧ (w.hi i).val < (w.hi j).val) ∨
                    ((w.lo j).val < (w.lo i).val ∧ (w.lo i).val < (w.hi j).val ∧ (w.hi j).val < (w.hi i).val)) := by
        omega
      rw [decide_eq_false hnot]; simp [ha, hb]
    · have hyes : ((w.lo i).val < (w.lo j).val ∧ (w.lo j).val < (w.hi i).val ∧ (w.hi i).val < (w.hi j).val) ∨
                  ((w.lo j).val < (w.lo i).val ∧ (w.lo i).val < (w.hi j).val ∧ (w.hi j).val < (w.hi i).val) := by
        left; omega
      rw [decide_eq_true hyes]; simp [ha, hb]
    · have hyes : ((w.lo i).val < (w.lo j).val ∧ (w.lo j).val < (w.hi i).val ∧ (w.hi i).val < (w.hi j).val) ∨
                  ((w.lo j).val < (w.lo i).val ∧ (w.lo i).val < (w.hi j).val ∧ (w.hi j).val < (w.hi i).val) := by
        right; omega
      rw [decide_eq_true hyes]; simp [ha, hb]
    · have hnot : ¬(((w.lo i).val < (w.lo j).val ∧ (w.lo j).val < (w.hi i).val ∧ (w.hi i).val < (w.hi j).val) ∨
                    ((w.lo j).val < (w.lo i).val ∧ (w.lo i).val < (w.hi j).val ∧ (w.hi j).val < (w.hi i).val)) := by
        omega
      rw [decide_eq_false hnot]; simp [ha, hb]

/-! ### Signed Ribbon Graph Involutions on `Fin (4 * n)` -/

/-- Circle-arc involution `tau1` on `4 * n` flags (`2 * t` is `(t, -)`, `2 * t + 1` is `(t, +)`):
    pairs `(t, +)` with `((t + 1) % (2 * n), -)`. -/
def tau1 {n : Nat} (u : Fin (4 * n)) : Fin (4 * n) :=
  let t := u.val / 2
  if u.val % 2 = 1 then
    ⟨2 * ((t + 1) % (2 * n)), by
      have hu := u.isLt
      have hpos : 0 < 2 * n := by omega
      have hmod := Nat.mod_lt (t + 1) hpos
      omega⟩
  else
    ⟨2 * (if t = 0 then 2 * n - 1 else t - 1) + 1, by
      have hu := u.isLt
      by_cases ht : t = 0 <;> simp [ht] <;> omega⟩

/-- Ribbon-side involution `tau2` on `4 * n` flags for `(w, d)`:
    at endpoint `t` of letter `i = w.letterAt t`, let `other` be the opposite endpoint of `i`.
    If `d i = false` (untwisted): `(t, -) <-> (other, +)` and `(t, +) <-> (other, -)`.
    If `d i = true`  (twisted):   `(t, -) <-> (other, -)` and `(t, +) <-> (other, +)`. -/
def tau2 {n : Nat} (w : ChordDiagram n) (d : Fin n → Bool) (u : Fin (4 * n)) : Fin (4 * n) :=
  let t : Fin (2 * n) := ⟨u.val / 2, by have := u.isLt; omega⟩
  let side := u.val % 2
  let i := w.letterAt t
  let other : Fin (2 * n) := if t = w.lo i then w.hi i else w.lo i
  let newSide := if d i then side else 1 - side
  ⟨2 * other.val + newSide, by
    have ho := other.isLt
    have hs : side ≤ 1 := by omega
    have hns : newSide ≤ 1 := by
      dsimp only [newSide]
      cases d i <;> simp <;> omega
    omega⟩

/-- A normalized boundary coloring of `(w, d)` is a function `f : Fin (4 * n) → Bool`
    invariant under `tau1` and `tau2` and vanishing at flag `0` (when `n > 0`). -/
def IsBoundaryColoring {n : Nat} (w : ChordDiagram n) (d : Fin n → Bool)
    (f : Fin (4 * n) → Bool) : Prop :=
  (∀ u : Fin (4 * n), f (tau1 u) = f u) ∧
  (∀ u : Fin (4 * n), f (tau2 w d u) = f u) ∧
  (∀ h0 : 0 < 4 * n, f ⟨0, h0⟩ = false)

/-! ### Prefix-XOR on the Circle and Kernel–Boundary Bijection (Theorem 2) -/

/-- Prefix XOR of `x (w.letterAt s)` for `s < k`. -/
def prefixXor {n : Nat} (w : ChordDiagram n) (x : Fin n → Bool) : Nat → Bool
  | 0 => false
  | k + 1 =>
    if h : k < 2 * n then
      xor (prefixXor w x k) (x (w.letterAt ⟨k, h⟩))
    else
      prefixXor w x k

/-- Helper: XOR of `g s` for `s ∈ [a, a + len)`. -/
def rangeXor (g : Nat → Bool) : Nat → Nat → Bool
  | _, 0 => false
  | a, len + 1 => xor (rangeXor g a len) (g (a + len))

theorem prefixXor_add {n : Nat} (w : ChordDiagram n) (x : Fin n → Bool) (a : Nat) :
    ∀ len : Nat, a + len ≤ 2 * n →
      prefixXor w x (a + len) =
      xor (prefixXor w x a) (rangeXor (fun s => if h : s < 2 * n then x (w.letterAt ⟨s, h⟩) else false) a len)
  | 0, _ => by simp [rangeXor]
  | len + 1, hle => by
    have hlt : a + len < 2 * n := by omega
    have h1 : a + (len + 1) = (a + len) + 1 := by omega
    rw [h1]
    simp only [prefixXor, hlt, dite_true, rangeXor]
    rw [prefixXor_add w x a len (by omega), xor_assoc_b]

/-- Parity of the number of endpoints of letter `j` in `[a, b)`. -/
def endpointsInRange {n : Nat} (w : ChordDiagram n) (a b : Nat) (j : Fin n) : Bool :=
  xor (decide (a ≤ (w.lo j).val ∧ (w.lo j).val < b))
      (decide (a ≤ (w.hi j).val ∧ (w.hi j).val < b))

theorem xorList_map_xor {α : Type} (f g : α → Bool) :
    ∀ L : List α, xorList (L.map fun x => xor (f x) (g x)) = xor (xorList (L.map f)) (xorList (L.map g))
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, xorList, xorList_map_xor f g xs]
    cases f x <;> cases g x <;> cases xorList (xs.map f) <;> cases xorList (xs.map g) <;> rfl

theorem xorList_finRange_single {n : Nat} (i : Fin n) (val : Bool) :
    xorList ((List.finRange n).map fun j => decide (j = i) && val) = val := by
  have hgen : ∀ (L : List (Fin n)), L.Nodup →
      xorList (L.map fun j => decide (j = i) && val) = if i ∈ L then val else false := by
    intro L hnd
    induction L with
    | nil => rfl
    | cons x xs ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, xorList, ih hnd.2]
      by_cases hxi : x = i
      · subst hxi
        have hnot : x ∉ xs := hnd.1
        simp [hnot]
      · have hne : decide (x = i) = false := by simp [hxi]
        simp [hne, List.mem_cons, Ne.symm hxi]
  rw [hgen (List.finRange n) (List.nodup_finRange n)]
  simp [List.mem_finRange]

theorem rangeXor_eq_endpoints {n : Nat} (w : ChordDiagram n) (x : Fin n → Bool) (a : Nat) :
    ∀ len : Nat, a + len ≤ 2 * n →
      rangeXor (fun s => if h : s < 2 * n then x (w.letterAt ⟨s, h⟩) else false) a len =
      xorList ((List.finRange n).map fun j => endpointsInRange w a (a + len) j && x j)
  | 0, _ => by
    simp only [rangeXor, Nat.add_zero]
    symm
    apply xorList_all_false
    intro b hb
    rw [List.mem_map] at hb
    rcases hb with ⟨j, _, rfl⟩
    have h1 : ¬ (a ≤ (w.lo j).val ∧ (w.lo j).val < a) := by omega
    have h2 : ¬ (a ≤ (w.hi j).val ∧ (w.hi j).val < a) := by omega
    simp [endpointsInRange, h1, h2]
  | len + 1, hle => by
    have hlt : a + len < 2 * n := by omega
    let t : Fin (2 * n) := ⟨a + len, hlt⟩
    let i := w.letterAt t
    simp only [rangeXor, hlt, dite_true]
    rw [rangeXor_eq_endpoints w x a len (by omega)]
    have hstep : ∀ j : Fin n,
        (endpointsInRange w a (a + (len + 1)) j && x j) =
        xor (endpointsInRange w a (a + len) j && x j) (decide (j = i) && x i) := by
      intro j
      have hne_both : ¬ ((w.lo j).val = a + len ∧ (w.hi j).val = a + len) := by
        have := w.lo_lt_hi j; omega
      by_cases hji : j = i
      · subst hji
        have hor := w.pos_eq_lo_or_hi t i rfl
        rcases hor with hteq | hteq
        · have hlov : (w.lo i).val = a + len := (congrArg Fin.val hteq).symm
          have hhiv : (w.hi i).val ≠ a + len := by omega
          have hlo1 : ¬ (a ≤ (w.lo i).val ∧ (w.lo i).val < a + len) := by omega
          have hlo2 : a ≤ (w.lo i).val ∧ (w.lo i).val < a + (len + 1) := by omega
          have hhi_iff : decide (a ≤ (w.hi i).val ∧ (w.hi i).val < a + (len + 1)) =
                         decide (a ≤ (w.hi i).val ∧ (w.hi i).val < a + len) := by
            apply decide_eq_decide.mpr; omega
          unfold endpointsInRange; rw [decide_eq_false hlo1, decide_eq_true hlo2, hhi_iff]
          cases decide (a ≤ (w.hi i).val ∧ (w.hi i).val < a + len) <;> cases x i <;> simp
        · have hhiv : (w.hi i).val = a + len := (congrArg Fin.val hteq).symm
          have hlov : (w.lo i).val ≠ a + len := by omega
          have hhi1 : ¬ (a ≤ (w.hi i).val ∧ (w.hi i).val < a + len) := by omega
          have hhi2 : a ≤ (w.hi i).val ∧ (w.hi i).val < a + (len + 1) := by omega
          have hlo_iff : decide (a ≤ (w.lo i).val ∧ (w.lo i).val < a + (len + 1)) =
                         decide (a ≤ (w.lo i).val ∧ (w.lo i).val < a + len) := by
            apply decide_eq_decide.mpr; omega
          unfold endpointsInRange; rw [decide_eq_false hhi1, decide_eq_true hhi2, hlo_iff]
          cases decide (a ≤ (w.lo i).val ∧ (w.lo i).val < a + len) <;> cases x i <;> simp
      · have hlov : (w.lo j).val ≠ a + len := by
          intro heq
          have := congrArg w.letterAt (Fin.ext heq : w.lo j = t)
          rw [w.letter_lo] at this
          exact hji this
        have hhiv : (w.hi j).val ≠ a + len := by
          intro heq
          have := congrArg w.letterAt (Fin.ext heq : w.hi j = t)
          rw [w.letter_hi] at this
          exact hji this
        have hlo_iff : decide (a ≤ (w.lo j).val ∧ (w.lo j).val < a + (len + 1)) =
                       decide (a ≤ (w.lo j).val ∧ (w.lo j).val < a + len) := by
          apply decide_eq_decide.mpr; omega
        have hhi_iff : decide (a ≤ (w.hi j).val ∧ (w.hi j).val < a + (len + 1)) =
                       decide (a ≤ (w.hi j).val ∧ (w.hi j).val < a + len) := by
          apply decide_eq_decide.mpr; omega
        simp [endpointsInRange, hlo_iff, hhi_iff, hji]
    have hmap : ((List.finRange n).map fun j => endpointsInRange w a (a + (len + 1)) j && x j) =
                ((List.finRange n).map fun j =>
                  xor (endpointsInRange w a (a + len) j && x j) (decide (j = i) && x i)) :=
      List.map_congr_left (fun j _ => hstep j)
    rw [hmap, xorList_map_xor, xorList_finRange_single i (x i)]

/-- Full circle prefix XOR vanishes: `prefixXor w x (2 * n) = false`. -/
theorem prefixXor_full {n : Nat} (w : ChordDiagram n) (x : Fin n → Bool) :
    prefixXor w x (2 * n) = false := by
  have h := prefixXor_add w x 0 (2 * n) (by omega)
  simp only [Nat.zero_add, prefixXor, false_xor_b] at h
  rw [h, rangeXor_eq_endpoints w x 0 (2 * n) (by omega)]
  apply xorList_all_false
  intro b hb
  rw [List.mem_map] at hb
  rcases hb with ⟨j, _, rfl⟩
  have h1 : 0 ≤ (w.lo j).val ∧ (w.lo j).val < 2 * n := ⟨Nat.zero_le _, (w.lo j).isLt⟩
  have h2 : 0 ≤ (w.hi j).val ∧ (w.hi j).val < 2 * n := ⟨Nat.zero_le _, (w.hi j).isLt⟩
  simp [endpointsInRange, h1, h2]

/-- Key interval identity: XOR between `(lo i).val + 1` and `(hi i).val` equals `interlaces w i j`. -/
theorem endpointsInRange_eq_interlaces {n : Nat} (w : ChordDiagram n) (i j : Fin n) :
    endpointsInRange w ((w.lo i).val + 1) (w.hi i).val j = interlaces w i j := by
  unfold endpointsInRange interlaces
  have hi := w.lo_lt_hi i
  have hj := w.lo_lt_hi j
  by_cases hij : i = j
  · subst hij
    have h1 : ¬ ((w.lo i).val + 1 ≤ (w.lo i).val ∧ (w.lo i).val < (w.hi i).val) := by omega
    have h2 : ¬ ((w.lo i).val + 1 ≤ (w.hi i).val ∧ (w.hi i).val < (w.hi i).val) := by omega
    have h3 : ¬ (((w.lo i).val < (w.lo i).val ∧ (w.lo i).val < (w.hi i).val ∧ (w.hi i).val < (w.hi i).val) ∨
                 ((w.lo i).val < (w.lo i).val ∧ (w.lo i).val < (w.hi i).val ∧ (w.hi i).val < (w.hi i).val)) := by omega
    rw [decide_eq_false h1, decide_eq_false h2, decide_eq_false h3]; rfl
  · have h1 := lo_ne_lo w hij
    have h2 := lo_ne_hi w hij
    have h3 := hi_ne_lo w hij
    have h4 := hi_ne_hi w hij
    by_cases ha : (w.lo i).val + 1 ≤ (w.lo j).val ∧ (w.lo j).val < (w.hi i).val <;>
    by_cases hb : (w.lo i).val + 1 ≤ (w.hi j).val ∧ (w.hi j).val < (w.hi i).val
    · have hnot : ¬(((w.lo i).val < (w.lo j).val ∧ (w.lo j).val < (w.hi i).val ∧ (w.hi i).val < (w.hi j).val) ∨
                    ((w.lo j).val < (w.lo i).val ∧ (w.lo i).val < (w.hi j).val ∧ (w.hi j).val < (w.hi i).val)) := by omega
      rw [decide_eq_true ha, decide_eq_true hb, decide_eq_false hnot]; rfl
    · have hyes : ((w.lo i).val < (w.lo j).val ∧ (w.lo j).val < (w.hi i).val ∧ (w.hi i).val < (w.hi j).val) ∨
                  ((w.lo j).val < (w.lo i).val ∧ (w.lo i).val < (w.hi j).val ∧ (w.hi j).val < (w.hi i).val) := by
        left; omega
      rw [decide_eq_true ha, decide_eq_false hb, decide_eq_true hyes]; rfl
    · have hyes : ((w.lo i).val < (w.lo j).val ∧ (w.lo j).val < (w.hi i).val ∧ (w.hi i).val < (w.hi j).val) ∨
                  ((w.lo j).val < (w.lo i).val ∧ (w.lo i).val < (w.hi j).val ∧ (w.hi j).val < (w.hi i).val) := by
        right; omega
      rw [decide_eq_false ha, decide_eq_true hb, decide_eq_true hyes]; rfl
    · have hnot : ¬(((w.lo i).val < (w.lo j).val ∧ (w.lo j).val < (w.hi i).val ∧ (w.hi i).val < (w.hi j).val) ∨
                    ((w.lo j).val < (w.lo i).val ∧ (w.lo i).val < (w.hi j).val ∧ (w.hi j).val < (w.hi i).val)) := by omega
      rw [decide_eq_false ha, decide_eq_false hb, decide_eq_false hnot]; rfl

theorem prefixXor_hi_eq {n : Nat} (w : ChordDiagram n) (x : Fin n → Bool) (i : Fin n) :
    prefixXor w x (w.hi i).val =
    xor (prefixXor w x ((w.lo i).val + 1)) (matVec (interlaces w) x i) := by
  have hlt := w.lo_lt_hi i
  have hhi := (w.hi i).isLt
  have hlen : ((w.lo i).val + 1) + ((w.hi i).val - ((w.lo i).val + 1)) = (w.hi i).val := by omega
  have hadd := prefixXor_add w x ((w.lo i).val + 1) ((w.hi i).val - ((w.lo i).val + 1)) (by omega)
  rw [hlen] at hadd
  rw [hadd, rangeXor_eq_endpoints w x ((w.lo i).val + 1) ((w.hi i).val - ((w.lo i).val + 1)) (by omega)]
  rw [hlen]
  unfold matVec
  congr 1
  congr 1
  apply List.map_congr_left
  intro j _
  rw [endpointsInRange_eq_interlaces w i j]

theorem matVec_addDiag {n : Nat} (w : ChordDiagram n) (d x : Fin n → Bool) (i : Fin n) :
    matVec (addDiag (interlaces w) d) x i = xor (matVec (interlaces w) x i) (d i && x i) := by
  unfold matVec
  have hstep : ∀ j : Fin n,
      (addDiag (interlaces w) d i j && x j) =
      xor (interlaces w i j && x j) (decide (j = i) && (d i && x i)) := by
    intro j
    by_cases hji : j = i
    · subst hji
      simp only [addDiag, ite_true, decide_true, Bool.true_and]
      cases interlaces w j j <;> cases d j <;> cases x j <;> rfl
    · have hij : i ≠ j := Ne.symm hji
      simp [addDiag, hij, hji]
  have hmap : ((List.finRange n).map fun j => addDiag (interlaces w) d i j && x j) =
              ((List.finRange n).map fun j => xor (interlaces w i j && x j) (decide (j = i) && (d i && x i))) :=
    List.map_congr_left (fun j _ => hstep j)
  rw [hmap, xorList_map_xor, xorList_finRange_single i (d i && x i)]

/-- Forward map of Theorem 2: from `x ∈ ker(M(w) + diag d)` to a normalized boundary coloring. -/
def kerToColoring {n : Nat} (w : ChordDiagram n) (x : Fin n → Bool) (u : Fin (4 * n)) : Bool :=
  if u.val % 2 = 0 then
    prefixXor w x (u.val / 2)
  else
    prefixXor w x (u.val / 2 + 1)

theorem kerToColoring_even {n : Nat} (w : ChordDiagram n) (x : Fin n → Bool) (k : Nat) (hk : 2 * k < 4 * n) :
    kerToColoring w x ⟨2 * k, hk⟩ = prefixXor w x k := by
  unfold kerToColoring
  have hm : (2 * k) % 2 = 0 := by omega
  have hd : (2 * k) / 2 = k := by omega
  simp only [hm, ite_true, hd]

theorem kerToColoring_odd {n : Nat} (w : ChordDiagram n) (x : Fin n → Bool) (k : Nat) (hk : 2 * k + 1 < 4 * n) :
    kerToColoring w x ⟨2 * k + 1, hk⟩ = prefixXor w x (k + 1) := by
  unfold kerToColoring
  have hm : (2 * k + 1) % 2 ≠ 0 := by omega
  have hd : (2 * k + 1) / 2 = k := by omega
  simp only [hm, ite_false, hd]

/-- Backward map of Theorem 2: recover `x` from a boundary coloring `f` via jump across `lo i`. -/
def coloringToKer {n : Nat} (w : ChordDiagram n) (f : Fin (4 * n) → Bool) (i : Fin n) : Bool :=
  xor (f ⟨2 * (w.lo i).val + 1, by have := (w.lo i).isLt; omega⟩)
      (f ⟨2 * (w.lo i).val, by have := (w.lo i).isLt; omega⟩)

/-- Helper: evaluate `tau2` on an explicit `(t, side)` flag. -/
theorem tau2_eval {n : Nat} (w : ChordDiagram n) (d : Fin n → Bool) (t : Fin (2 * n)) (side : Nat)
    (hs : side ≤ 1) (h : 2 * t.val + side < 4 * n) :
    tau2 w d ⟨2 * t.val + side, h⟩ =
    ⟨2 * (if t = w.lo (w.letterAt t) then w.hi (w.letterAt t) else w.lo (w.letterAt t)).val +
       (if d (w.letterAt t) then side else 1 - side), by
      have ho : (if t = w.lo (w.letterAt t) then w.hi (w.letterAt t) else w.lo (w.letterAt t)).val < 2 * n :=
        Fin.isLt _
      have hns : (if d (w.letterAt t) then side else 1 - side) ≤ 1 := by
        cases d (w.letterAt t) <;> simp <;> omega
      omega⟩ := by
  apply Fin.ext
  dsimp only [tau2]
  have hdiv : (2 * t.val + side) / 2 = t.val := by omega
  have hmod : (2 * t.val + side) % 2 = side := by omega
  have hfin : (⟨(2 * t.val + side) / 2, by have := t.isLt; omega⟩ : Fin (2 * n)) = t := Fin.ext hdiv
  rw [hfin, hmod]

/-- **Theorem 2a**: Every `x ∈ ker(M(w) + diag d)` maps to a valid `IsBoundaryColoring w d`. -/
theorem kerToColoring_valid {n : Nat} (w : ChordDiagram n) (d x : Fin n → Bool)
    (hker : matVec (addDiag (interlaces w) d) x = vecZero n) :
    IsBoundaryColoring w d (kerToColoring w x) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Invariant under `tau1`
    intro u
    have hu := u.isLt
    by_cases hodd : u.val % 2 = 1
    · have hu_eq : u = ⟨2 * (u.val / 2) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hu_eq, kerToColoring_odd]
      have htau : @tau1 n ⟨2 * (u.val / 2) + 1, by omega⟩ =
          ⟨2 * ((u.val / 2 + 1) % (2 * n)), by
            have hpos : 0 < 2 * n := by omega
            have hmod := Nat.mod_lt (u.val / 2 + 1) hpos
            omega⟩ := by
        apply Fin.ext
        unfold tau1
        have hm : (2 * (u.val / 2) + 1) % 2 = 1 := by omega
        have hd : (2 * (u.val / 2) + 1) / 2 = u.val / 2 := by omega
        simp only [hm, hd, ite_true]
      rw [htau, kerToColoring_even]
      by_cases hwrap : u.val / 2 + 1 = 2 * n
      · rw [hwrap, Nat.mod_self, prefixXor, prefixXor_full]
      · have hlt : u.val / 2 + 1 < 2 * n := by omega
        rw [Nat.mod_eq_of_lt hlt]
    · have heven : u.val % 2 = 0 := by omega
      have hu_eq : u = ⟨2 * (u.val / 2), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hu_eq, kerToColoring_even]
      have htau : @tau1 n ⟨2 * (u.val / 2), by omega⟩ =
          ⟨2 * (if u.val / 2 = 0 then 2 * n - 1 else u.val / 2 - 1) + 1, by
            by_cases h0 : u.val / 2 = 0 <;> simp [h0] <;> omega⟩ := by
        apply Fin.ext
        unfold tau1
        have hm : (2 * (u.val / 2)) % 2 ≠ 1 := by omega
        have hd : (2 * (u.val / 2)) / 2 = u.val / 2 := by omega
        simp only [hm, hd, ite_false]
      rw [htau, kerToColoring_odd]
      by_cases h0 : u.val / 2 = 0
      · simp only [h0, ite_true]
        have h1 : 2 * n - 1 + 1 = 2 * n := by omega
        rw [h1, prefixXor_full, prefixXor]
      · simp only [h0, ite_false]
        have h1 : u.val / 2 - 1 + 1 = u.val / 2 := by omega
        rw [h1]
  · -- Invariant under `tau2`
    intro u
    have hu := u.isLt
    let t : Fin (2 * n) := ⟨u.val / 2, by omega⟩
    let i := w.letterAt t
    have hki : xor (matVec (interlaces w) x i) (d i && x i) = false := by
      have h0 := congrFun hker i
      rw [matVec_addDiag] at h0
      exact h0
    have hmv : matVec (interlaces w) x i = (d i && x i) := by
      cases ha : matVec (interlaces w) x i <;> cases hb : (d i && x i) <;>
        simp [ha, hb] at hki ⊢
    have hhi_val := prefixXor_hi_eq w x i
    rw [hmv] at hhi_val
    have hlo_step : prefixXor w x ((w.lo i).val + 1) = xor (prefixXor w x (w.lo i).val) (x i) := by
      have hlt := (w.lo i).isLt
      simp only [prefixXor, hlt, dite_true, w.letter_lo]
    have hhi_step : prefixXor w x ((w.hi i).val + 1) = xor (prefixXor w x (w.hi i).val) (x i) := by
      have hlt := (w.hi i).isLt
      simp only [prefixXor, hlt, dite_true, w.letter_hi]
    have ht_or := w.pos_eq_lo_or_hi t i rfl
    rcases ht_or with htlo | hthi
    · have htlo_v : u.val / 2 = (w.lo i).val := congrArg Fin.val htlo
      by_cases hside : u.val % 2 = 0
      · have hu_eq : u = ⟨2 * (w.lo i).val + 0, by have := (w.lo i).isLt; omega⟩ := Fin.ext (by dsimp; omega)
        rw [hu_eq, tau2_eval w d (w.lo i) 0 (by omega) (by have := (w.lo i).isLt; omega)]
        simp only [w.letter_lo, ite_true]
        have hev : kerToColoring w x ⟨2 * (w.lo i).val + 0, by have := (w.lo i).isLt; omega⟩ =
            prefixXor w x (w.lo i).val := kerToColoring_even w x (w.lo i).val (by have := (w.lo i).isLt; omega)
        rw [hev]
        by_cases hdi : d i = true
        · simp only [hdi, ite_true, Nat.add_zero]
          rw [kerToColoring_even, hhi_val, hlo_step, hdi]
          cases prefixXor w x (w.lo i).val <;> cases x i <;> rfl
        · have hdif : d i = false := by cases h : d i <;> simp [h] at hdi ⊢
          simp only [hdif, Bool.false_eq_true, ite_false, Nat.sub_zero]
          rw [kerToColoring_odd, hhi_step, hhi_val, hlo_step, hdif]
          cases prefixXor w x (w.lo i).val <;> cases x i <;> rfl
      · have hu_eq : u = ⟨2 * (w.lo i).val + 1, by have := (w.lo i).isLt; omega⟩ := Fin.ext (by dsimp; omega)
        rw [hu_eq, tau2_eval w d (w.lo i) 1 (by omega) (by have := (w.lo i).isLt; omega)]
        simp only [w.letter_lo, ite_true]
        rw [kerToColoring_odd]
        by_cases hdi : d i = true
        · simp only [hdi, ite_true]
          rw [kerToColoring_odd, hhi_step, hhi_val, hdi]
          cases prefixXor w x ((w.lo i).val + 1) <;> cases x i <;> rfl
        · have hdif : d i = false := by cases h : d i <;> simp [h] at hdi ⊢
          simp only [hdif, Bool.false_eq_true, ite_false, Nat.sub_self, Nat.add_zero]
          rw [kerToColoring_even, hhi_val, hdif]
          simp
    · have hthi_v : u.val / 2 = (w.hi i).val := congrArg Fin.val hthi
      have hne_lo : w.hi i ≠ w.lo i := by
        intro heq; have := congrArg Fin.val heq; have := w.lo_lt_hi i; omega
      by_cases hside : u.val % 2 = 0
      · have hu_eq : u = ⟨2 * (w.hi i).val + 0, by have := (w.hi i).isLt; omega⟩ := Fin.ext (by dsimp; omega)
        rw [hu_eq, tau2_eval w d (w.hi i) 0 (by omega) (by have := (w.hi i).isLt; omega)]
        simp only [w.letter_hi, hne_lo, ite_false]
        have hev : kerToColoring w x ⟨2 * (w.hi i).val + 0, by have := (w.hi i).isLt; omega⟩ =
            prefixXor w x (w.hi i).val := kerToColoring_even w x (w.hi i).val (by have := (w.hi i).isLt; omega)
        rw [hev]
        by_cases hdi : d i = true
        · simp only [hdi, ite_true, Nat.add_zero]
          rw [kerToColoring_even, hhi_val, hlo_step, hdi]
          cases prefixXor w x (w.lo i).val <;> cases x i <;> rfl
        · have hdif : d i = false := by cases h : d i <;> simp [h] at hdi ⊢
          simp only [hdif, Bool.false_eq_true, ite_false, Nat.sub_zero]
          rw [kerToColoring_odd, hhi_val, hdif]
          simp
      · have hu_eq : u = ⟨2 * (w.hi i).val + 1, by have := (w.hi i).isLt; omega⟩ := Fin.ext (by dsimp; omega)
        rw [hu_eq, tau2_eval w d (w.hi i) 1 (by omega) (by have := (w.hi i).isLt; omega)]
        simp only [w.letter_hi, hne_lo, ite_false]
        rw [kerToColoring_odd]
        by_cases hdi : d i = true
        · simp only [hdi, ite_true]
          rw [kerToColoring_odd, hhi_step, hhi_val, hdi]
          cases prefixXor w x ((w.lo i).val + 1) <;> cases x i <;> rfl
        · have hdif : d i = false := by cases h : d i <;> simp [h] at hdi ⊢
          simp only [hdif, Bool.false_eq_true, ite_false, Nat.sub_self, Nat.add_zero]
          rw [kerToColoring_even, hhi_step, hhi_val, hlo_step, hdif]
          cases prefixXor w x (w.lo i).val <;> cases x i <;> rfl
  · -- Vanishes at flag `0`
    intro h0
    simp [kerToColoring, prefixXor]

/-- **Theorem 2b (Left Inverse / Injectivity)**: `coloringToKer w (kerToColoring w x) = x`. -/
theorem coloringToKer_left_inv {n : Nat} (w : ChordDiagram n) (x : Fin n → Bool) :
    coloringToKer w (kerToColoring w x) = x := by
  funext i
  unfold coloringToKer
  rw [kerToColoring_odd, kerToColoring_even]
  have hlt := (w.lo i).isLt
  simp only [prefixXor, hlt, dite_true, w.letter_lo]
  cases prefixXor w x (w.lo i).val <;> cases x i <;> rfl

/-- Helper: For any `IsBoundaryColoring w d f`, `f` jumps by `coloringToKer w f (w.letterAt t)`
    across EVERY circle position `t` (both `lo` and `hi`). -/
theorem boundaryColoring_jump {n : Nat} (w : ChordDiagram n) (d : Fin n → Bool)
    (f : Fin (4 * n) → Bool) (hf : IsBoundaryColoring w d f) (t : Fin (2 * n)) :
    xor (f ⟨2 * t.val + 1, by have := t.isLt; omega⟩)
        (f ⟨2 * t.val, by have := t.isLt; omega⟩) =
    coloringToKer w f (w.letterAt t) := by
  have hor := w.pos_eq_lo_or_hi t (w.letterAt t) rfl
  rcases hor with htlo | hthi
  · have hv : t.val = (w.lo (w.letterAt t)).val := congrArg Fin.val htlo
    unfold coloringToKer
    congr 2 <;> exact Fin.ext (by dsimp; omega)
  · have hv : t.val = (w.hi (w.letterAt t)).val := congrArg Fin.val hthi
    let i := w.letterAt t
    have hne : w.hi i ≠ w.lo i := by
      intro heq; have := congrArg Fin.val heq; have := w.lo_lt_hi i; omega
    have ht0 := hf.2.1 ⟨2 * (w.hi i).val + 0, by have := (w.hi i).isLt; omega⟩
    have ht1 := hf.2.1 ⟨2 * (w.hi i).val + 1, by have := (w.hi i).isLt; omega⟩
    rw [tau2_eval w d (w.hi i) 0 (by omega) (by have := (w.hi i).isLt; omega)] at ht0
    rw [tau2_eval w d (w.hi i) 1 (by omega) (by have := (w.hi i).isLt; omega)] at ht1
    simp only [w.letter_hi, hne, ite_false] at ht0 ht1
    have hfeq0 : f ⟨2 * t.val, by have := t.isLt; omega⟩ =
        f ⟨2 * (w.hi i).val, by have := (w.hi i).isLt; omega⟩ := by
      congr 1; exact Fin.ext (by dsimp [i]; omega)
    have hfeq1 : f ⟨2 * t.val + 1, by have := t.isLt; omega⟩ =
        f ⟨2 * (w.hi i).val + 1, by have := (w.hi i).isLt; omega⟩ := by
      congr 1; exact Fin.ext (by dsimp [i]; omega)
    rw [hfeq0, hfeq1]
    unfold coloringToKer
    cases hdi : d i
    · simp only [hdi, Bool.false_eq_true, ite_false, Nat.sub_zero, Nat.sub_self, Nat.add_zero] at ht0 ht1
      rw [← ht0, ← ht1, xor_comm_b]
    · simp only [hdi, ite_true, Nat.add_zero] at ht0 ht1
      rw [← ht0, ← ht1]

/-- **Theorem 2c (Right Inverse & Surjectivity)**: Every `IsBoundaryColoring w d f` is
    recovered by `kerToColoring w (coloringToKer w f)`. -/
theorem kerToColoring_right_inv {n : Nat} (w : ChordDiagram n) (d : Fin n → Bool)
    (f : Fin (4 * n) → Bool) (hf : IsBoundaryColoring w d f) :
    kerToColoring w (coloringToKer w f) = f := by
  let x := coloringToKer w f
  have hpref : ∀ (k : Nat) (hk : k < 2 * n), prefixXor w x k = f ⟨2 * k, by omega⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      simp only [prefixXor]
      exact (hf.2.2 (by omega)).symm
    | succ k ih =>
      intro hk
      have hk' : k < 2 * n := by omega
      simp only [prefixXor, hk', dite_true]
      rw [ih hk']
      have hj := boundaryColoring_jump w d f hf ⟨k, hk'⟩
      have htau1 := hf.1 ⟨2 * k + 1, by omega⟩
      have htau1_eq : @tau1 n ⟨2 * k + 1, by omega⟩ = ⟨2 * (k + 1), by omega⟩ := by
        apply Fin.ext
        unfold tau1
        have hm1 : (2 * k + 1) % 2 = 1 := by omega
        have hd1 : (2 * k + 1) / 2 = k := by omega
        have hmod : (k + 1) % (2 * n) = k + 1 := Nat.mod_eq_of_lt hk
        simp only [hm1, hd1, hmod, ite_true]
      rw [htau1_eq] at htau1
      change xor (f ⟨2 * k, by omega⟩) (coloringToKer w f (w.letterAt ⟨k, hk'⟩)) = f ⟨2 * (k + 1), by omega⟩
      rw [← hj, ← htau1]
      cases f ⟨2 * k, by omega⟩ <;> cases f ⟨2 * (k + 1), by omega⟩ <;> rfl
  funext u
  have hu := u.isLt
  by_cases heven : u.val % 2 = 0
  · have hu_eq : u = ⟨2 * (u.val / 2), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hu_eq, kerToColoring_even]
    exact hpref (u.val / 2) (by omega)
  · have hu_eq : u = ⟨2 * (u.val / 2) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hu_eq, kerToColoring_odd]
    have hk : u.val / 2 < 2 * n := by omega
    simp only [prefixXor, hk, dite_true]
    rw [hpref (u.val / 2) hk]
    have hj := boundaryColoring_jump w d f hf ⟨u.val / 2, hk⟩
    change xor (f ⟨2 * (u.val / 2), by omega⟩) (coloringToKer w f (w.letterAt ⟨u.val / 2, hk⟩)) =
      f ⟨2 * (u.val / 2) + 1, by omega⟩
    rw [← hj]
    cases f ⟨2 * (u.val / 2), by omega⟩ <;> cases f ⟨2 * (u.val / 2) + 1, by omega⟩ <;> rfl

/-- **Theorem 2d**: For every `IsBoundaryColoring w d f`, `coloringToKer w f` lies in
    `ker_F2(M(w) + diag d)`. -/
theorem coloringToKer_in_ker {n : Nat} (w : ChordDiagram n) (d : Fin n → Bool)
    (f : Fin (4 * n) → Bool) (hf : IsBoundaryColoring w d f) :
    matVec (addDiag (interlaces w) d) (coloringToKer w f) = vecZero n := by
  let x := coloringToKer w f
  have hinv : kerToColoring w x = f := kerToColoring_right_inv w d f hf
  funext i
  change matVec (addDiag (interlaces w) d) x i = vecZero n i
  rw [matVec_addDiag, vecZero]
  have htau2 := hf.2.1 ⟨2 * (w.lo i).val + 0, by have := (w.lo i).isLt; omega⟩
  rw [tau2_eval w d (w.lo i) 0 (by omega) (by have := (w.lo i).isLt; omega)] at htau2
  simp only [w.letter_lo, ite_true] at htau2
  rw [← hinv] at htau2
  have hhi_val := prefixXor_hi_eq w x i
  have hlo_step : prefixXor w x ((w.lo i).val + 1) = xor (prefixXor w x (w.lo i).val) (x i) := by
    have hlt := (w.lo i).isLt
    simp only [prefixXor, hlt, dite_true, w.letter_lo]
  have hhi_step : prefixXor w x ((w.hi i).val + 1) = xor (prefixXor w x (w.hi i).val) (x i) := by
    have hlt := (w.hi i).isLt
    simp only [prefixXor, hlt, dite_true, w.letter_hi]
  have hev_lo : kerToColoring w x ⟨2 * (w.lo i).val + 0, by have := (w.lo i).isLt; omega⟩ =
      prefixXor w x (w.lo i).val := kerToColoring_even w x (w.lo i).val (by have := (w.lo i).isLt; omega)
  rw [hev_lo] at htau2
  cases hdi : d i
  · simp only [hdi, Bool.false_eq_true, ite_false, Nat.sub_zero, Bool.false_and, xor_false_b] at htau2 ⊢
    rw [kerToColoring_odd, hhi_step, hhi_val, hlo_step] at htau2
    cases hpx : prefixXor w x (w.lo i).val <;> cases hxi : x i <;> cases hmv : matVec (interlaces w) x i <;>
      simp [hpx, hxi, hmv] at htau2 ⊢
  · simp only [hdi, ite_true, Nat.add_zero, Bool.true_and] at htau2 ⊢
    rw [kerToColoring_even, hhi_val, hlo_step] at htau2
    cases hpx : prefixXor w x (w.lo i).val <;> cases hxi : x i <;> cases hmv : matVec (interlaces w) x i <;>
      simp [hpx, hxi, hmv] at htau2 ⊢

end MO338730Formal

#print axioms MO338730Formal.countBetween_mod_two
#print axioms MO338730Formal.kerToColoring_valid
#print axioms MO338730Formal.coloringToKer_left_inv
#print axioms MO338730Formal.kerToColoring_right_inv
#print axioms MO338730Formal.coloringToKer_in_ker
