import Std

/-!
# Erdős Problem #845: Basic Definitions and Elementary Arithmetic

Defines `(p, q)`-smooth denominations `q^i * p^j`, valid `(p, q)`-representations with
multiplicity at most `q - 1` (which for `q = 2` means distinct `2^i * p^j` summands),
base-`q` expansion, and coprime modular arithmetic helpers.
-/

namespace Erdos845

/-- A `(p, q)`-denomination is a number of the form `q^i * p^j`. -/
def IsPQDenom (p q w : Nat) : Prop :=
  ∃ i j : Nat, w = q ^ i * p ^ j

/-- A valid `(p, q)`-representation of `n` is a list of `(p, q)`-denominations summing to `n`
    in which each denomination appears at most `q - 1` times. -/
def IsPQRep (p q n : Nat) (S : List Nat) : Prop :=
  (∀ w ∈ S, IsPQDenom p q w) ∧
  (∀ w : Nat, S.count w ≤ q - 1) ∧
  S.sum = n

/-- Distinct `3`-smooth representation (`p = 3, q = 2`). -/
def Is3Smooth (w : Nat) : Prop :=
  IsPQDenom 3 2 w

def IsDistinct3SmoothRep (n : Nat) (S : List Nat) : Prop :=
  S.Nodup ∧ (∀ w ∈ S, Is3Smooth w) ∧ S.sum = n

/-- Sum of a replicated list of `Nat`. -/
theorem sum_replicate (n a : Nat) : (List.replicate n a).sum = n * a := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.sum_cons, ih, Nat.succ_mul, Nat.add_comm]

/-- Every element of a `List Nat` is at most its sum. -/
theorem le_sum_of_mem {a : Nat} {L : List Nat} (h : a ∈ L) : a ≤ L.sum := by
  induction L with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h'
    · omega
    · have := ih h'; omega

/-- A list has `count w ≤ 1` for all `w` iff it is `Nodup`. -/
theorem nodup_iff_count_le_one {α : Type} [BEq α] [LawfulBEq α] (L : List α) :
    L.Nodup ↔ ∀ x : α, L.count x ≤ 1 := by
  induction L with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons, ih]
    constructor
    · rintro ⟨ha, has⟩ x
      rw [List.count_cons]
      by_cases hxa : a == x
      · have heq : a = x := eq_of_beq hxa
        subst heq
        have h0 : as.count a = 0 := List.count_eq_zero.mpr ha
        simp [h0]
      · simp [hxa, has x]
    · intro h
      refine ⟨?_, fun x => ?_⟩
      · have ha := h a
        rw [List.count_cons_self] at ha
        exact List.count_eq_zero.mp (by omega)
      · have hx := h x
        rw [List.count_cons] at hx
        split at hx <;> omega

theorem isPQRep_two_iff_nodup (p n : Nat) (S : List Nat) :
    IsPQRep p 2 n S ↔ S.Nodup ∧ (∀ w ∈ S, IsPQDenom p 2 w) ∧ S.sum = n := by
  unfold IsPQRep
  rw [nodup_iff_count_le_one]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩, fun ⟨h2, h1, h3⟩ => ⟨h1, h2, h3⟩⟩

theorem isDistinct3SmoothRep_iff (n : Nat) (S : List Nat) :
    IsDistinct3SmoothRep n S ↔ IsPQRep 3 2 n S :=
  (isPQRep_two_iff_nodup 3 n S).symm

/-! ### List minimum / maximum bounds -/

def AllGe (lo : Nat) (S : List Nat) : Prop := ∀ w ∈ S, lo ≤ w
def AllLt (hi : Nat) (S : List Nat) : Prop := ∀ w ∈ S, w < hi
def AllLe (hi : Nat) (S : List Nat) : Prop := ∀ w ∈ S, w ≤ hi

/-! ### Base-`q` expansion of any natural number into a valid `(p, q)`-representation -/

/-- Expand `m` in base `q` starting at scale `q^k`, returning a list of powers `q^i` (`i ≥ k`)
    each occurring at most `q - 1` times and summing to `q^k * m`. -/
def baseQRep (q : Nat) (hq : 2 ≤ q) (k : Nat) (m : Nat) : List Nat :=
  if _hm : m = 0 then []
  else List.replicate (m % q) (q ^ k) ++ baseQRep q hq (k + 1) (m / q)
termination_by m
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero _hm) (by omega)

theorem baseQRep_sum (q : Nat) (hq : 2 ≤ q) : ∀ (m k : Nat),
    (baseQRep q hq k m).sum = q ^ k * m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro k
    unfold baseQRep
    by_cases hm : m = 0
    · simp [hm]
    · simp only [hm, ↓reduceDIte, List.sum_append, sum_replicate]
      have hlt : m / q < m := Nat.div_lt_self (Nat.pos_of_ne_zero hm) (by omega)
      rw [ih (m / q) hlt (k + 1), Nat.pow_succ]
      have hdiv : m % q + q * (m / q) = m := Nat.mod_add_div m q
      calc (m % q) * q ^ k + q ^ k * q * (m / q)
          = q ^ k * (m % q) + q ^ k * (q * (m / q)) := by
            rw [Nat.mul_comm (m % q), Nat.mul_assoc]
        _ = q ^ k * (m % q + q * (m / q)) := (Nat.mul_add ..).symm
        _ = q ^ k * m := by rw [hdiv]

theorem baseQRep_mem (q : Nat) (hq : 2 ≤ q) : ∀ (m k w : Nat),
    w ∈ baseQRep q hq k m → ∃ i : Nat, k ≤ i ∧ w = q ^ i := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro k w hw
    unfold baseQRep at hw
    by_cases hm : m = 0
    · simp [hm] at hw
    · simp only [hm, ↓reduceDIte, List.mem_append] at hw
      rcases hw with hw1 | hw2
      · exact ⟨k, Nat.le_refl k, List.eq_of_mem_replicate hw1⟩
      · have hlt : m / q < m := Nat.div_lt_self (Nat.pos_of_ne_zero hm) (by omega)
        obtain ⟨i, hi, rfl⟩ := ih (m / q) hlt (k + 1) w hw2
        exact ⟨i, by omega, rfl⟩

theorem pow_strictMono {q : Nat} (hq : 2 ≤ q) {a b : Nat} (h : a < b) : q ^ a < q ^ b := by
  induction h with
  | refl =>
    rw [Nat.pow_succ]
    have hpos : 0 < q ^ a := Nat.pow_pos (by omega)
    calc q ^ a = q ^ a * 1 := (Nat.mul_one _).symm
      _ < q ^ a * q := Nat.mul_lt_mul_of_pos_left (by omega) hpos
  | @step c _ ih =>
    rw [Nat.pow_succ]
    have hpos : 0 < q ^ c := Nat.pow_pos (by omega)
    calc q ^ a < q ^ c := ih
      _ = q ^ c * 1 := (Nat.mul_one _).symm
      _ < q ^ c * q := Nat.mul_lt_mul_of_pos_left (by omega) hpos

theorem baseQRep_count (q : Nat) (hq : 2 ≤ q) : ∀ (m k w : Nat),
    (baseQRep q hq k m).count w ≤ q - 1 := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro k w
    unfold baseQRep
    by_cases hm : m = 0
    · simp [hm]
    · simp only [hm, ↓reduceDIte, List.count_append]
      have hlt : m / q < m := Nat.div_lt_self (Nat.pos_of_ne_zero hm) (by omega)
      by_cases hw : w = q ^ k
      · subst hw
        have h0 : (baseQRep q hq (k + 1) (m / q)).count (q ^ k) = 0 := by
          apply List.count_eq_zero.mpr
          intro hmem
          obtain ⟨i, hi, heq⟩ := baseQRep_mem q hq (m / q) (k + 1) (q ^ k) hmem
          have hltp := pow_strictMono hq (show k < i by omega)
          omega
        rw [h0, Nat.add_zero, List.count_replicate_self]
        have hmod : m % q < q := Nat.mod_lt m (by omega)
        omega
      · have h0 : (List.replicate (m % q) (q ^ k)).count w = 0 := by
          apply List.count_eq_zero.mpr
          intro hmem
          exact hw (List.eq_of_mem_replicate hmem)
        rw [h0, Nat.zero_add]
        exact ih (m / q) hlt (k + 1) w

theorem baseQRep_lt_bound (q : Nat) (hq : 2 ≤ q) {m k B : Nat} (hB : m < q ^ B) :
    ∀ w ∈ baseQRep q hq k m, w < q ^ (k + B) := by
  intro w hw
  obtain ⟨i, _, rfl⟩ := baseQRep_mem q hq m k w hw
  have hle : q ^ i ≤ (baseQRep q hq k m).sum := le_sum_of_mem hw
  rw [baseQRep_sum] at hle
  have hlt : q ^ k * m < q ^ (k + B) := by
    rw [Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_left hB (Nat.pow_pos (by omega))
  exact Nat.lt_of_le_of_lt hle hlt

/-! ### Coprime modular arithmetic helpers -/

theorem dvd_sub_of_mod_eq {x y m : Nat} (hle : y ≤ x) (h : x % m = y % m) : m ∣ x - y := by
  refine ⟨x / m - y / m, ?_⟩
  have hx := Nat.div_add_mod x m
  have hy := Nat.div_add_mod y m
  rw [Nat.mul_sub]
  omega

theorem coprime_pow_left {a b : Nat} (h : Nat.Coprime a b) (k : Nat) : Nat.Coprime (a ^ k) b :=
  Nat.Coprime.pow_left k h

theorem coprime_pow_right {a b : Nat} (h : Nat.Coprime a b) (k : Nat) : Nat.Coprime a (b ^ k) :=
  Nat.Coprime.pow_right k h

/-- Existence of a modular inverse for coprime `a` and `m ≥ 1`. -/
theorem exists_mod_inv {a m : Nat} (hm : 0 < m) (hcop : Nat.Coprime a m) :
    ∃ x : Nat, x < m ∧ (a * x) % m = 1 % m := by
  have hinj : ∀ x y : Fin m, (a * x.val) % m = (a * y.val) % m → x = y := by
    intro x y heq
    apply Fin.ext
    by_cases hle : x.val ≤ y.val
    · have hdvd : m ∣ a * (y.val - x.val) := by
        rw [Nat.mul_sub]
        have h1 : a * x.val ≤ a * y.val := Nat.mul_le_mul_left a hle
        exact dvd_sub_of_mod_eq h1 heq.symm
      have hdvd2 : m ∣ y.val - x.val := (Nat.Coprime.symm hcop).dvd_of_dvd_mul_left hdvd
      have hlt : y.val - x.val < m := by have := y.isLt; omega
      have h0 : y.val - x.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd2 hlt
      omega
    · have hdvd : m ∣ a * (x.val - y.val) := by
        rw [Nat.mul_sub]
        have h1 : a * y.val ≤ a * x.val := Nat.mul_le_mul_left a (by omega)
        exact dvd_sub_of_mod_eq h1 heq
      have hdvd2 : m ∣ x.val - y.val := (Nat.Coprime.symm hcop).dvd_of_dvd_mul_left hdvd
      have hlt : x.val - y.val < m := by have := x.isLt; omega
      have h0 : x.val - y.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd2 hlt
      omega
  let img : List (Fin m) := (List.finRange m).map (fun x => ⟨(a * x.val) % m, Nat.mod_lt _ hm⟩)
  have himg_nd : img.Nodup := by
    have haux : ∀ (L : List (Fin m)), L.Nodup →
        (L.map (fun x => (⟨(a * x.val) % m, Nat.mod_lt _ hm⟩ : Fin m))).Nodup := by
      intro L hL; induction L with
      | nil => exact List.nodup_nil
      | cons x xs ih =>
        have ⟨hx, hxs⟩ := List.nodup_cons.mp hL
        rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hxs⟩
        intro hm'
        obtain ⟨y, hy, hye⟩ := List.mem_map.mp hm'
        have hxy : y = x := hinj y x (congrArg Fin.val hye)
        exact hx (hxy ▸ hy)
    exact haux _ (List.nodup_finRange m)
  have hlen : img.length = m := by simp [img]
  have hmem_all : ∀ z : Fin m, z ∈ img := by
    intro z
    apply Classical.byContradiction
    intro hz
    have hnd' : (z :: img).Nodup := List.nodup_cons.mpr ⟨hz, himg_nd⟩
    have hle : ∀ (A B : List (Fin m)), A.Nodup → (∀ u ∈ A, u ∈ B) → A.length ≤ B.length := by
      intro A; induction A with
      | nil => intro _ _ _; exact Nat.zero_le _
      | cons u us ih =>
        intro B hAnd hAB
        have ⟨hu, hus⟩ := List.nodup_cons.mp hAnd
        have huB := hAB u (List.mem_cons_self ..)
        have hsub : ∀ v ∈ us, v ∈ B.erase u := by
          intro v hv
          have hvu : v ≠ u := fun h => hu (h ▸ hv)
          have hvB := hAB v (List.mem_cons_of_mem u hv)
          clear hAnd hus hAB huB ih
          induction B with
          | nil => simp at hvB
          | cons b bs ihB =>
            by_cases hbu : b = u
            · subst hbu; simp only [List.erase_cons_head]
              rcases List.mem_cons.mp hvB with rfl | h
              · exact False.elim (hvu rfl)
              · exact h
            · have hbeq : (b == u) = false := beq_false_of_ne hbu
              simp only [List.erase_cons_tail (a := u) (b := b) (by simp [hbeq])]
              rcases List.mem_cons.mp hvB with rfl | h
              · exact List.mem_cons_self ..
              · exact List.mem_cons_of_mem b (ihB h)
        have hrec := ih (B.erase u) hus hsub
        have helen : (B.erase u).length + 1 = B.length := by
          clear hAnd hus hAB hsub hrec ih
          induction B with
          | nil => simp at huB
          | cons b bs ihB =>
            by_cases hbu : b = u
            · subst hbu; simp [List.erase_cons_head]
            · have hbeq : (b == u) = false := beq_false_of_ne hbu
              simp only [List.erase_cons_tail (a := u) (b := b) (by simp [hbeq]), List.length_cons]
              rcases List.mem_cons.mp huB with rfl | h
              · exact False.elim (hbu rfl)
              · have := ihB h; omega
        simp only [List.length_cons]; omega
    have h1 := hle (z :: img) (List.finRange m) hnd' (fun u _ => List.mem_finRange u)
    simp only [List.length_cons, hlen, List.length_finRange] at h1
    omega
  obtain ⟨x, _, hx⟩ := List.mem_map.mp (hmem_all ⟨1 % m, Nat.mod_lt 1 hm⟩)
  exact ⟨x.val, x.isLt, congrArg Fin.val hx⟩

/-- Solving `a * x ≡ r (mod m)` uniquely in `{0, ..., m-1}` when `Coprime a m`. -/
theorem exists_unique_mod_mul {a m : Nat} (hm : 0 < m) (hcop : Nat.Coprime a m) (r : Nat) :
    ∃ x : Nat, x < m ∧ (a * x) % m = r % m := by
  obtain ⟨inv, _, hinv⟩ := exists_mod_inv hm hcop
  refine ⟨(inv * r) % m, Nat.mod_lt _ hm, ?_⟩
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
      Nat.mul_mod (a * inv), hinv, ← Nat.mul_mod, Nat.one_mul]

/-- Unique exponent representation: for `q ≥ 2` and `a ≥ 1`, there is a least `e` with `q^e ≥ a`. -/
def ceilLog (q a : Nat) : Nat :=
  if hq : 2 ≤ q then
    if ha : a ≤ 1 then 0
    else 1 + ceilLog q ((a + q - 1) / q)
  else 0
termination_by a
decreasing_by
  have : (a + q - 1) / q < a := by
    rw [Nat.div_lt_iff_lt_mul (by omega), Nat.mul_comm a q]
    have hmul : q * 2 ≤ q * a := Nat.mul_le_mul_left q (by omega)
    have hmul2 : 2 * a ≤ q * a := Nat.mul_le_mul_right a hq
    omega
  exact this

theorem le_pow_ceilLog {q : Nat} (hq : 2 ≤ q) : ∀ a : Nat, a ≤ q ^ ceilLog q a := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    unfold ceilLog
    simp only [hq, ↓reduceDIte]
    by_cases ha : a ≤ 1
    · simp [ha]
    · simp only [ha, ↓reduceDIte]
      have hlt : (a + q - 1) / q < a := by
        rw [Nat.div_lt_iff_lt_mul (by omega), Nat.mul_comm a q]
        have hmul : q * 2 ≤ q * a := Nat.mul_le_mul_left q (by omega)
        have hmul2 : 2 * a ≤ q * a := Nat.mul_le_mul_right a hq
        omega
      have hrec := ih _ hlt
      rw [Nat.add_comm 1, Nat.pow_succ, Nat.mul_comm _ q]
      have hdiv : a ≤ q * ((a + q - 1) / q) := by
        have h1 := Nat.div_add_mod (a + q - 1) q
        have h2 := Nat.mod_lt (a + q - 1) (by omega : 0 < q)
        omega
      exact Nat.le_trans hdiv (Nat.mul_le_mul_left q hrec)

theorem pow_ceilLog_pred_lt {q : Nat} (hq : 2 ≤ q) : ∀ a : Nat, 1 < a →
    q ^ (ceilLog q a - 1) < a := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro ha1
    unfold ceilLog
    simp only [hq, ↓reduceDIte, show ¬ a ≤ 1 by omega, ↓reduceDIte]
    have hsub : 1 + ceilLog q ((a + q - 1) / q) - 1 = ceilLog q ((a + q - 1) / q) := by omega
    rw [hsub]
    by_cases hsmall : (a + q - 1) / q ≤ 1
    · have h0 : ceilLog q ((a + q - 1) / q) = 0 := by
        unfold ceilLog; simp [hq, hsmall]
      rw [h0, Nat.pow_zero]; exact ha1
    · have hlt : (a + q - 1) / q < a := by
        rw [Nat.div_lt_iff_lt_mul (by omega), Nat.mul_comm a q]
        have hmul : q * 2 ≤ q * a := Nat.mul_le_mul_left q (by omega)
        have hmul2 : 2 * a ≤ q * a := Nat.mul_le_mul_right a hq
        omega
      have hrec := ih _ hlt (by omega)
      have hpos : 1 ≤ ceilLog q ((a + q - 1) / q) := by
        unfold ceilLog; simp [hq, hsmall]
      have hpow : q ^ ceilLog q ((a + q - 1) / q) = q * q ^ (ceilLog q ((a + q - 1) / q) - 1) := by
        have heq : ceilLog q ((a + q - 1) / q) = (ceilLog q ((a + q - 1) / q) - 1) + 1 := by omega
        conv => lhs; rw [heq, Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
      have h1 : q ^ (ceilLog q ((a + q - 1) / q) - 1) + 1 ≤ (a + q - 1) / q := hrec
      have hmul : q * (q ^ (ceilLog q ((a + q - 1) / q) - 1) + 1) ≤ q * ((a + q - 1) / q) :=
        Nat.mul_le_mul_left q h1
      have hdiv_le : q * ((a + q - 1) / q) ≤ a + q - 1 := Nat.mul_div_le (a + q - 1) q
      rw [Nat.mul_add, Nat.mul_one] at hmul
      omega

theorem ceilLog_le_of_le_pow {q : Nat} (hq : 2 ≤ q) {a k : Nat} (h : a ≤ q ^ k) :
    ceilLog q a ≤ k := by
  by_cases ha : a ≤ 1
  · unfold ceilLog; simp [hq, ha]
  · apply Classical.byContradiction
    intro hgt
    have hk : k ≤ ceilLog q a - 1 := by omega
    have h1 : q ^ k ≤ q ^ (ceilLog q a - 1) := Nat.pow_le_pow_right (by omega) hk
    have h2 : q ^ (ceilLog q a - 1) < a := pow_ceilLog_pred_lt hq a (by omega)
    omega

end Erdos845
