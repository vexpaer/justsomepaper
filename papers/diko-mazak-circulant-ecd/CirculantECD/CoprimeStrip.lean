/-
  CirculantECD/CoprimeStrip.lean


  Explicit small-support 3-ecd constructions for:
    1. Case 1a (`one_Q`): C_n(1, b) with gcd(n, b) = 1 and b % 2 = t % 2 (support 4)
    2. C_n(1, 2) for odd n ≥ 7 (support 4; Diko & Mazák Theorem 20 / Fig. 1)
    3. C_n(1, 3) for odd n ≥ 7, 3 ∤ n (support ≤ 6; Diko & Mazák Theorem 20 / Fig. 2)
    4. C_17(1, 4) unique finite exception (support 8)
-/
import CirculantECD.Basic


namespace CirculantECD


/-! ### Helper for bounding `SupportCount4` via an explicit finite cover -/


private theorem filter_lt_le_succ (k : Nat) (l : List Nat) :
    (l.filter (fun x => decide (x < k))).length ≤ (l.filter (fun x => decide (x < k + 1))).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons]
    by_cases h1 : a < k
    · have h2 : a < k + 1 := by omega
      simp [h1, h2]; omega
    · by_cases h2 : a < k + 1
      · simp [h1, h2]; omega
      · simp [h1, h2]; omega


private theorem filter_lt_step (k : Nat) (l : List Nat) :
    (l.filter (fun x => decide (x < k))).length + (if k ∈ l then 1 else 0) ≤
    (l.filter (fun x => decide (x < k + 1))).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    by_cases hak : a = k
    · subst hak
      have h1 : decide (a < a) = false := by simp
      have h2 : decide (a < a + 1) = true := by simp
      have hmem : a ∈ a :: t := List.mem_cons_self
      simp only [List.filter_cons, h1, h2, hmem, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have := filter_lt_le_succ a t
      omega
    · have hmem : (k ∈ a :: t) ↔ (k ∈ t) := by
        simp [List.mem_cons, Ne.symm hak]
      have hif : (if k ∈ a :: t then 1 else 0) = (if k ∈ t then 1 else 0) := by
        by_cases ht : k ∈ t <;> simp [hmem, ht]
      rw [hif]
      simp only [List.filter_cons]
      by_cases ha1 : a < k
      · have ha2 : a < k + 1 := by omega
        simp [ha1, ha2]; omega
      · have ha2 : ¬ (a < k + 1) := by omega
        simp [ha1, ha2]; omega


theorem sumRange_indicator_le_card (n : Nat) (P : Nat → Bool) (S : List Nat)
    (hcov : ∀ v, v < n → P v = true → v ∈ S) :
    sumRange n (fun v => if P v then 1 else 0) ≤ S.length := by
  have hgen : ∀ m, m ≤ n →
      sumRange m (fun v => if P v then 1 else 0) ≤ (S.filter (fun x => decide (x < m))).length := by
    intro m hm
    induction m with
    | zero => simp [sumRange]
    | succ k ih =>
      simp only [sumRange]
      have hih := ih (by omega)
      have hstep := filter_lt_step k S
      by_cases hPk : P k = true
      · have hmem : k ∈ S := hcov k (by omega) hPk
        simp only [hPk, hmem, ↓reduceIte] at hstep ⊢
        omega
      · have hPkf : P k = false := by cases h : P k <;> simp_all
        simp only [hPkf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        omega
  have h1 := hgen n (Nat.le_refl n)
  have h2 : (S.filter (fun x => decide (x < n))).length ≤ S.length := List.length_filter_le _ _
  omega


/-! ### Helper for local `ClassOkAt` checks on 4 explicit colours -/


theorem classOkAt_0213 (c1a c1b c2a c2b : Nat)
    (h1 : (c1a = 0 ∧ c1b = 2) ∨ (c1a = 2 ∧ c1b = 0))
    (h2 : (c2a = 1 ∧ c2b = 3) ∨ (c2a = 3 ∧ c2b = 1))
    (cl : Nat) (hcl : cl < 3) :
    ClassOkAt [c1a, c1b, c2a, c2b] cl := by
  rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  (match cl with
   | 0 => right; decide
   | 1 => right; decide
   | 2 => left; decide
   | _ + 3 => omega)


theorem classOkAt_with_45 (c1a c1b c2a c2b : Nat)
    (h1 : (c1a = 4 ∧ (c1b = 0 ∨ c1b = 2)) ∨ ((c1a = 0 ∨ c1a = 2) ∧ c1b = 4))
    (h2 : (c2a = 5 ∧ (c2b = 1 ∨ c2b = 3)) ∨ ((c2a = 1 ∨ c2a = 3) ∧ c2b = 5))
    (hmatch : (if c1a == 4 then c1b else c1a) / 2 = (if c2a == 5 then c2b else c2a) / 2)
    (cl : Nat) (hcl : cl < 3) :
    ClassOkAt [c1a, c1b, c2a, c2b] cl := by
  rcases h1 with ⟨rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl⟩ <;>
  rcases h2 with ⟨rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl⟩ <;>
  simp at hmatch <;>
  (match cl with
   | 0 => first | (right; decide) | (left; decide)
   | 1 => first | (right; decide) | (left; decide)
   | 2 => first | (right; decide) | (left; decide)
   | _ + 3 => omega)


theorem classOkAt_list_dec (x0 x1 x2 x3 : Nat) (cl : Nat)
    (h0 : ClassOkAt [x0, x1, x2, x3] 0)
    (h1 : ClassOkAt [x0, x1, x2, x3] 1)
    (h2 : ClassOkAt [x0, x1, x2, x3] 2)
    (hcl : cl < 3) : ClassOkAt [x0, x1, x2, x3] cl := by
  match cl with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | _ + 3 => omega


/-! ### 1. Case 1a (`one_Q`): `b % 2 = t % 2`, support 4 -/


def oneQ_col1 (b u : Nat) : Nat :=
  if u == 0 || u == b then 4
  else if u < b then 2 * ((u - 1) % 2)
  else 2 * ((u - b - 1) % 2)


def oneQ_colB (n t u : Nat) : Nat :=
  let p := (u * t) % n
  if p == 0 || p == t then 5
  else if p < t then 2 * ((t - 1 - p) % 2) + 1
  else 2 * ((p - t - 1) % 2) + 1


/-- Helper: `(v * t) % n` shifted backward by `b` gives `((v * t) % n + n - 1) % n`. -/
theorem stepB_pred_coord {n b t v : Nat} (hn : n > 0) (hb : b < n) (hbt : (b * t) % n = 1) :
    (((v + n - b) % n) * t) % n = ((v * t) % n + n - 1) % n := by
  have h1 : (t * b) % n = 1 := by rw [Nat.mul_comm]; exact hbt
  have hn1 : 1 < n := by
    by_cases h1n : n = 1
    · subst h1n; rw [Nat.mod_one] at hbt; omega
    · omega
  have h2 := mod_mul_sub_eq hn hb hn1 h1 (v := v)
  rw [Nat.mul_comm t ((v + n - b) % n), Nat.mul_comm t v] at h2
  exact h2


/-- Case 1a (Theorem 19 of Diko & Mazák): `C_n(1, b)` with `b % 2 = t % 2` has a 3-ecd
    with class-2 support of size 4. -/
theorem one_Q_small_3ecd {n b t : Nat}
    (hn : n ≥ 7) (hodd : n % 2 = 1)
    (hb_lo : 2 ≤ b) (hb_hi : 2 * b < n)
    (ht_lo : 2 ≤ t) (ht_hi : t < n)
    (hbt : (b * t) % n = 1) (hpar : b % 2 = t % 2) :
    HasSmallSupport3Ecd4 n 1 b 4 := by
  have ht_le : t ≤ n - 2 := by
    by_cases hlast : t = n - 1
    · exfalso
      have hbt' : (b * (n - 1)) % n = 1 := hlast ▸ hbt
      have h2 : (1 + b) % n = 0 := by
        calc (1 + b) % n = ((b * (n - 1)) % n + b) % n := by rw [hbt']
          _ = (b * (n - 1) + b) % n := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          _ = 0 := by
            have heq : b * (n - 1) + b = b * n := by
              calc b * (n - 1) + b = b * (n - 1) + b * 1 := by simp
                _ = b * (n - 1 + 1) := (Nat.mul_add b (n - 1) 1).symm
                _ = b * n := by congr 1; omega
            rw [heq, Nat.mul_mod_left]
      have hlt : 1 + b < n := by omega
      rw [Nat.mod_eq_of_lt hlt] at h2
      omega
    · omega
  refine ⟨oneQ_col1 b, oneQ_colB n t, ⟨?_, ?_⟩, 2, by omega, ?_⟩
  · intro u _
    constructor
    · unfold oneQ_col1; split <;> (try split) <;> omega
    · unfold oneQ_colB; dsimp only; split <;> (try split) <;> omega
  · intro v hv cl hcl
    have hpredB := stepB_pred_coord (by omega : n > 0) (by omega : b < n) hbt (v := v)
    let p := (v * t) % n
    have hp_lt : p < n := Nat.mod_lt _ (by omega)
    have hpb : (p * b) % n = v := by
      calc ((v * t) % n * b) % n
          = (v * t * b) % n := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        _ = (v * (b * t)) % n := by rw [Nat.mul_assoc, Nat.mul_comm t b]
        _ = ((v % n) * ((b * t) % n)) % n := Nat.mul_mod _ _ _
        _ = v := by rw [hbt, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hv]
    have hp0 : p = 0 ↔ v = 0 := by
      constructor
      · intro h; rw [h, Nat.zero_mul, Nat.zero_mod] at hpb; exact hpb.symm
      · intro h; subst h; simp [p]
    have hp1 : p = 1 ↔ v = b := by
      constructor
      · intro h; rw [h, Nat.one_mul, Nat.mod_eq_of_lt (by omega)] at hpb; exact hpb.symm
      · intro h; subst h; exact hbt
    have hpt : p = t ↔ v = 1 := by
      constructor
      · intro h; rw [h, Nat.mul_comm, hbt] at hpb; exact hpb.symm
      · intro h; subst h; simp [p, Nat.mod_eq_of_lt ht_hi]
    have hpt1 : p = t + 1 ↔ v = b + 1 := by
      constructor
      · intro h
        rw [h] at hpb
        have h2 : ((t + 1) * b) % n = b + 1 := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm t b, Nat.add_mod, hbt,
              Nat.mod_eq_of_lt (by omega : b < n), Nat.mod_eq_of_lt (by omega : 1 + b < n)]
          omega
        rw [h2] at hpb; exact hpb.symm
      · intro h; subst h
        change ((b + 1) * t) % n = t + 1
        rw [Nat.add_mul, Nat.one_mul, Nat.add_mod, hbt,
            Nat.mod_eq_of_lt ht_hi, Nat.mod_eq_of_lt (by omega : 1 + t < n)]
        omega
    unfold inc4
    by_cases hv0 : v = 0
    · rw [hv0]
      have hpv : (0 * t) % n = 0 := by simp
      have hpred1 : (0 + n - 1) % n = n - 1 := by
        have : 0 + n - 1 = n - 1 := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
      have hpredb : ((0 + n - b) % n * t) % n = n - 1 := by
        have h := stepB_pred_coord (by omega : n > 0) (by omega : b < n) hbt (v := 0)
        rw [h, hpv]
        have : 0 + n - 1 = n - 1 := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
      rw [hpred1]
      apply classOkAt_with_45 _ _ _ _ _ _ _ cl hcl
      · left; refine ⟨by unfold oneQ_col1; simp, ?_⟩
        unfold oneQ_col1
        have hne : (n - 1 == 0 || n - 1 == b) = false := by simp; omega
        have hlt : ¬ (n - 1 < b) := by omega
        simp only [hne, Bool.false_eq_true, ↓reduceIte, hlt]; omega
      · left; refine ⟨by unfold oneQ_colB; simp, ?_⟩
        unfold oneQ_colB; dsimp only; rw [hpredb]
        have hne : (n - 1 == 0 || n - 1 == t) = false := by simp; omega
        have hlt : ¬ (n - 1 < t) := by omega
        simp only [hne, Bool.false_eq_true, ↓reduceIte, hlt]; omega
      · unfold oneQ_col1 oneQ_colB; dsimp only; rw [hpv, hpredb]
        have h1 : (n - 1 == 0 || n - 1 == b) = false := by simp; omega
        have h2 : ¬ (n - 1 < b) := by omega
        have h3 : (n - 1 == 0 || n - 1 == t) = false := by simp; omega
        have h4 : ¬ (n - 1 < t) := by omega
        simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte, h1, h2, h3, h4, Bool.false_eq_true]
        omega
    · by_cases hv1 : v = 1
      · rw [hv1]
        have hpv : (1 * t) % n = t := by rw [Nat.one_mul, Nat.mod_eq_of_lt ht_hi]
        have hpred1 : (1 + n - 1) % n = 0 := by
          have : 1 + n - 1 = n := by omega
          rw [this, Nat.mod_self]
        have hpredb : ((1 + n - b) % n * t) % n = t - 1 := by
          have h := stepB_pred_coord (by omega : n > 0) (by omega : b < n) hbt (v := 1)
          rw [h, hpv]
          have : t + n - 1 = (t - 1) + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hpred1]
        have h1ne : (1 == 0 || 1 == b) = false := by simp; omega
        have h1lt : 1 < b := by omega
        have hc1_1 : oneQ_col1 b 1 = 0 := by unfold oneQ_col1; simp only [h1ne, Bool.false_eq_true, ↓reduceIte, h1lt]
        have hc1_0 : oneQ_col1 b 0 = 4 := by unfold oneQ_col1; simp
        have hcb_1 : oneQ_colB n t 1 = 5 := by unfold oneQ_colB; dsimp only; rw [hpv]; simp
        have hcb_p : oneQ_colB n t ((1 + n - b) % n) = 1 := by
          unfold oneQ_colB; dsimp only; rw [hpredb]
          have hne : (t - 1 == 0 || t - 1 == t) = false := by simp; omega
          have hlt : t - 1 < t := by omega
          simp [hne, hlt]
        rw [hc1_1, hc1_0, hcb_1, hcb_p]
        apply classOkAt_list_dec _ _ _ _ cl (by right; decide) (by left; decide) (by right; decide) hcl
      · by_cases hvb : v = b
        · rw [hvb]
          have hpv : (b * t) % n = 1 := hbt
          have hpred1 : (b + n - 1) % n = b - 1 := by
            have : b + n - 1 = (b - 1) + n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hpredb : ((b + n - b) % n * t) % n = 0 := by
            have h := stepB_pred_coord (by omega : n > 0) (by omega : b < n) hbt (v := b)
            rw [h, hpv]
            have : 1 + n - 1 = n := by omega
            rw [this, Nat.mod_self]
          rw [hpred1]
          have hc1_b : oneQ_col1 b b = 4 := by unfold oneQ_col1; simp
          have hc1_p : oneQ_col1 b (b - 1) = 2 * ((b - 2) % 2) := by
            unfold oneQ_col1
            have hne : (b - 1 == 0 || b - 1 == b) = false := by simp; omega
            have hlt : b - 1 < b := by omega
            simp only [hne, Bool.false_eq_true, ↓reduceIte, hlt]; rfl
          have hcb_b : oneQ_colB n t b = 2 * ((t - 2) % 2) + 1 := by
            unfold oneQ_colB; dsimp only; rw [hpv]
            have hne : (1 == 0 || 1 == t) = false := by simp; omega
            have hlt : 1 < t := by omega
            simp only [hne, Bool.false_eq_true, ↓reduceIte, hlt]; rfl
          have hcb_p : oneQ_colB n t ((b + n - b) % n) = 5 := by
            unfold oneQ_colB; dsimp only; rw [hpredb]; simp
          rw [hc1_b, hc1_p, hcb_b, hcb_p]
          apply classOkAt_with_45 _ _ _ _ _ _ _ cl hcl
          · left; exact ⟨rfl, by omega⟩
          · right; exact ⟨by omega, rfl⟩
          · have hne5 : (2 * ((t - 2) % 2) + 1 == 5) = false := beq_false_of_ne (by omega)
            simp only [beq_self_eq_true, ↓reduceIte, hne5, Bool.false_eq_true]
            omega
        · by_cases hvb1 : v = b + 1
          · rw [hvb1]
            have hpv : ((b + 1) * t) % n = t + 1 := by
              rw [Nat.add_mul, Nat.one_mul, Nat.add_mod, hbt,
                  Nat.mod_eq_of_lt ht_hi, Nat.mod_eq_of_lt (by omega : 1 + t < n)]
              omega
            have hpred1 : (b + 1 + n - 1) % n = b := by
              have : b + 1 + n - 1 = b + n := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have hpredb : ((b + 1 + n - b) % n * t) % n = t := by
              have h := stepB_pred_coord (by omega : n > 0) (by omega : b < n) hbt (v := b + 1)
              rw [h, hpv]
              have : t + 1 + n - 1 = t + n := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ht_hi]
            rw [hpred1]
            have hc1_v : oneQ_col1 b (b + 1) = 0 := by
              unfold oneQ_col1
              have hne : (b + 1 == 0 || b + 1 == b) = false := by simp
              have hlt : ¬ (b + 1 < b) := by omega
              simp only [hne, Bool.false_eq_true, ↓reduceIte, hlt]; omega
            have hc1_p : oneQ_col1 b b = 4 := by unfold oneQ_col1; simp
            have hcb_v : oneQ_colB n t (b + 1) = 1 := by
              unfold oneQ_colB; dsimp only; rw [hpv]
              have hne : (t + 1 == 0 || t + 1 == t) = false := by simp
              have hlt : ¬ (t + 1 < t) := by omega
              simp only [hne, Bool.false_eq_true, ↓reduceIte, hlt]; omega
            have hcb_p : oneQ_colB n t ((b + 1 + n - b) % n) = 5 := by
              unfold oneQ_colB; dsimp only; rw [hpredb]; simp
            rw [hc1_v, hc1_p, hcb_v, hcb_p]
            apply classOkAt_list_dec _ _ _ _ cl (by right; decide) (by left; decide) (by right; decide) hcl
          · have hp_ne0 : p ≠ 0 := fun h => hv0 (hp0.mp h)
            have hp_ne1 : p ≠ 1 := fun h => hvb (hp1.mp h)
            have hp_net : p ≠ t := fun h => hv1 (hpt.mp h)
            have hp_net1 : p ≠ t + 1 := fun h => hvb1 (hpt1.mp h)
            have hpred1 : (v + n - 1) % n = v - 1 := by
              have : v + n - 1 = (v - 1) + n := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have hpredb : ((v + n - b) % n * t) % n = p - 1 := by
              rw [hpredB]
              have : p + n - 1 = (p - 1) + n := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hpred1]
            apply classOkAt_0213 _ _ _ _ _ _ cl hcl
            · unfold oneQ_col1
              have h1 : (v == 0 || v == b) = false := by simp; omega
              have h2 : (v - 1 == 0 || v - 1 == b) = false := by simp; omega
              simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
              by_cases hlt : v < b
              · have hlt2 : v - 1 < b := by omega
                simp only [hlt, hlt2, ↓reduceIte]; omega
              · have hlt2 : ¬ (v - 1 < b) := by omega
                simp only [hlt, hlt2, ↓reduceIte]; omega
            · unfold oneQ_colB; dsimp only; rw [hpredb]
              change (if (p == 0 || p == t) = true then 5
                else if p < t then 2 * ((t - 1 - p) % 2) + 1 else 2 * ((p - t - 1) % 2) + 1) = 1 ∧
                (if (p - 1 == 0 || p - 1 == t) = true then 5
                else if p - 1 < t then 2 * ((t - 1 - (p - 1)) % 2) + 1 else 2 * ((p - 1 - t - 1) % 2) + 1) = 3 ∨
                (if (p == 0 || p == t) = true then 5
                else if p < t then 2 * ((t - 1 - p) % 2) + 1 else 2 * ((p - t - 1) % 2) + 1) = 3 ∧
                (if (p - 1 == 0 || p - 1 == t) = true then 5
                else if p - 1 < t then 2 * ((t - 1 - (p - 1)) % 2) + 1 else 2 * ((p - 1 - t - 1) % 2) + 1) = 1
              have h1 : (p == 0 || p == t) = false := by simp; omega
              have h2 : (p - 1 == 0 || p - 1 == t) = false := by simp; omega
              simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
              by_cases hlt : p < t
              · have hlt2 : p - 1 < t := by omega
                simp only [hlt, hlt2, ↓reduceIte]; omega
              · have hlt2 : ¬ (p - 1 < t) := by omega
                simp only [hlt, hlt2, ↓reduceIte]; omega
  · unfold SupportCount4
    have hcov : ∀ v, v < n → inSupport4 n 1 b (oneQ_col1 b) (oneQ_colB n t) 2 v = true →
        v ∈ [0, 1, b, b + 1] := by
      intro v hv hsupp
      by_cases hmem : v = 0 ∨ v = 1 ∨ v = b ∨ v = b + 1
      · rcases hmem with rfl | rfl | rfl | rfl <;> simp
      · exfalso
        have hv0 : v ≠ 0 := by omega
        have hv1 : v ≠ 1 := by omega
        have hvb : v ≠ b := by omega
        have hvb1 : v ≠ b + 1 := by omega
        have hpred1 : (v + n - 1) % n = v - 1 := by
          have : v + n - 1 = (v - 1) + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hpredB := stepB_pred_coord (by omega : n > 0) (by omega : b < n) hbt (v := v)
        let p := (v * t) % n
        have hp_lt : p < n := Nat.mod_lt _ (by omega)
        have hpb : (p * b) % n = v := by
          calc ((v * t) % n * b) % n
              = (v * t * b) % n := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
            _ = (v * (b * t)) % n := by rw [Nat.mul_assoc, Nat.mul_comm t b]
            _ = ((v % n) * ((b * t) % n)) % n := Nat.mul_mod _ _ _
            _ = v := by rw [hbt, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hv]
        have hp_ne0 : p ≠ 0 := fun h => hv0 (by rw [h, Nat.zero_mul, Nat.zero_mod] at hpb; exact hpb.symm)
        have hp_ne1 : p ≠ 1 := fun h => hvb (by rw [h, Nat.one_mul, Nat.mod_eq_of_lt (by omega)] at hpb; exact hpb.symm)
        have hp_net : p ≠ t := fun h => hv1 (by rw [h, Nat.mul_comm, hbt] at hpb; exact hpb.symm)
        have hp_net1 : p ≠ t + 1 := fun h => hvb1 (by
          rw [h] at hpb
          have h2 : ((t + 1) * b) % n = b + 1 := by
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm t b, Nat.add_mod, hbt,
                Nat.mod_eq_of_lt (by omega : b < n), Nat.mod_eq_of_lt (by omega : 1 + b < n)]
            omega
          rw [h2] at hpb; exact hpb.symm)
        have hpredb : ((v + n - b) % n * t) % n = p - 1 := by
          rw [hpredB]
          have : p + n - 1 = (p - 1) + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hc1 : oneQ_col1 b v < 4 := by
          unfold oneQ_col1
          have : (v == 0 || v == b) = false := by simp; omega
          simp only [this, Bool.false_eq_true, ↓reduceIte]; split <;> omega
        have hc2 : oneQ_col1 b ((v + n - 1) % n) < 4 := by
          rw [hpred1]; unfold oneQ_col1
          have : (v - 1 == 0 || v - 1 == b) = false := by simp; omega
          simp only [this, Bool.false_eq_true, ↓reduceIte]; split <;> omega
        have hc3 : oneQ_colB n t v < 4 := by
          unfold oneQ_colB; dsimp only
          have : ((v * t) % n == 0 || (v * t) % n == t) = false := by simp; omega
          simp only [this, Bool.false_eq_true, ↓reduceIte]; split <;> omega
        have hc4 : oneQ_colB n t ((v + n - b) % n) < 4 := by
          unfold oneQ_colB; dsimp only; rw [hpredb]
          have : (p - 1 == 0 || p - 1 == t) = false := by simp; omega
          simp only [this, Bool.false_eq_true, ↓reduceIte]; split <;> omega
        unfold inSupport4 inc4 at hsupp
        simp only [countVal] at hsupp
        have hne4 : ∀ x, x < 4 → (x == 4) = false := fun x hx => beq_false_of_ne (by omega)
        have hne5 : ∀ x, x < 4 → (x == 5) = false := fun x hx => beq_false_of_ne (by omega)
        simp only [hne4 _ hc1, hne4 _ hc2, hne4 _ hc3, hne4 _ hc4,
                   hne5 _ hc1, hne5 _ hc2, hne5 _ hc3, hne5 _ hc4] at hsupp
        simp at hsupp
    exact sumRange_indicator_le_card n _ [0, 1, b, b + 1] hcov


/-! ### 2. `C_n(1, 2)` for `n ≡ 1 (mod 4), n ≥ 9` (support 4) -/


def c12_base1 (j : Nat) : Nat :=
  match j with
  | 0 => 2 | 1 => 3 | 2 => 5 | 3 => 3 | 4 => 0 | 5 => 3 | 6 => 0 | 7 => 4 | _ => 3


def c12_base2 (j : Nat) : Nat :=
  match j with
  | 0 => 4 | 1 => 4 | 2 => 2 | 3 => 2 | 4 => 1 | 5 => 1 | 6 => 2 | 7 => 5 | _ => 5


def c12_col1 (k u : Nat) : Nat :=
  if u < 4 * k then (if u % 2 == 0 then 2 else 3)
  else c12_base1 (u - 4 * k)


def c12_col2 (k u : Nat) : Nat :=
  if u < 4 * k then (if u % 4 < 2 then 4 else 5)
  else c12_base2 (u - 4 * k)


/-- Explicit 3-ecd of C_{4k+9}(1, 2) with class-0 support of size 4. -/
theorem cn_1_2_mod4_eq1 (k : Nat) :
    HasSmallSupport3Ecd4 (4 * k + 9) 1 2 4 := by
  let n := 4 * k + 9
  refine ⟨c12_col1 k, c12_col2 k, ⟨?_, ?_⟩, 0, by omega, ?_⟩
  · intro u _
    unfold c12_col1 c12_col2
    constructor
    · split
      · split <;> omega
      · unfold c12_base1; split <;> omega
    · split
      · split <;> omega
      · unfold c12_base2; split <;> omega
  · intro v hv cl hcl
    unfold inc4
    by_cases hlt : v < 4 * k
    · have h1 : c12_col1 k v = if v % 2 == 0 then 2 else 3 := by unfold c12_col1; simp [hlt]
      have h2 : c12_col2 k v = if v % 4 < 2 then 4 else 5 := by unfold c12_col2; simp [hlt]
      have hpred1 : c12_col1 k ((v + n - 1) % n) = if v % 2 == 0 then 3 else 2 := by
        by_cases hv0 : v = 0
        · rw [hv0]
          have hm : (0 + n - 1) % n = 4 * k + 8 := by
            have : 0 + n - 1 = 4 * k + 8 := by omega
            rw [this, Nat.mod_eq_of_lt (by omega)]
          rw [hm]; unfold c12_col1 c12_base1
          have hge : ¬ (4 * k + 8 < 4 * k) := by omega
          have hsub : 4 * k + 8 - 4 * k = 8 := by omega
          simp [hge, hsub]
        · have hm : (v + n - 1) % n = v - 1 := by
            have : v + n - 1 = (v - 1) + n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hm]; unfold c12_col1
          have hlt' : v - 1 < 4 * k := by omega
          simp only [hlt', ↓reduceIte]
          by_cases hev : v % 2 = 0
          · have hodd : (v - 1) % 2 = 1 := by omega
            simp [hev, hodd]
          · have hev' : (v - 1) % 2 = 0 := by omega
            have hne : (v % 2 == 0) = false := beq_false_of_ne hev
            simp [hev', hne]
      have hpred2 : c12_col2 k ((v + n - 2) % n) = if v % 4 < 2 then 5 else 4 := by
        by_cases hv2 : v < 2
        · have hm : (v + n - 2) % n = 4 * k + 7 + v := by
            have : v + n - 2 = 4 * k + 7 + v := by omega
            rw [this, Nat.mod_eq_of_lt (by omega)]
          rw [hm]; unfold c12_col2 c12_base2
          have hge : ¬ (4 * k + 7 + v < 4 * k) := by omega
          have hsub : 4 * k + 7 + v - 4 * k = 7 + v := by omega
          have hv4 : v % 4 < 2 := by omega
          simp only [hge, ↓reduceIte, hsub, hv4]
          match v with
          | 0 => rfl | 1 => rfl | _ + 2 => omega
        · have hm : (v + n - 2) % n = v - 2 := by
            have : v + n - 2 = (v - 2) + n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hm]; unfold c12_col2
          have hlt' : v - 2 < 4 * k := by omega
          simp only [hlt', ↓reduceIte]
          by_cases h4 : v % 4 < 2
          · have h4' : ¬ ((v - 2) % 4 < 2) := by omega
            simp [h4, h4']
          · have h4' : (v - 2) % 4 < 2 := by omega
            simp [h4, h4']
      rw [h1, hpred1, h2, hpred2]
      by_cases hev : (v % 2 == 0) = true <;> by_cases h4 : v % 4 < 2 <;>
      simp only [hev, h4, ↓reduceIte, Bool.false_eq_true] <;>
      apply classOkAt_list_dec _ _ _ _ cl (by left; decide) (by right; decide) (by right; decide) hcl
    · have hj : v - 4 * k < 9 := by omega
      have htail1 : c12_col1 k v = c12_base1 (v - 4 * k) := by unfold c12_col1; simp [hlt]
      have htail2 : c12_col2 k v = c12_base2 (v - 4 * k) := by unfold c12_col2; simp [hlt]
      have hpred1 : c12_col1 k ((v + n - 1) % n) =
          if v - 4 * k = 0 then 3 else c12_base1 (v - 4 * k - 1) := by
        by_cases hj0 : v - 4 * k = 0
        · simp only [hj0, ↓reduceIte]
          by_cases hk0 : k = 0
          · have hv0 : v = 0 := by omega
            have hm : (v + n - 1) % n = 8 := by
              have : v + n - 1 = 8 := by omega
              rw [this, Nat.mod_eq_of_lt (by omega)]
            rw [hm]; unfold c12_col1 c12_base1; rw [hk0]; decide
          · have hm : (v + n - 1) % n = 4 * k - 1 := by
              have : v + n - 1 = (4 * k - 1) + n := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hm]; unfold c12_col1
            have hlt' : 4 * k - 1 < 4 * k := by omega
            have hodd : ((4 * k - 1) % 2 == 0) = false := beq_false_of_ne (by omega)
            simp [hlt', hodd]
        · simp only [hj0, ↓reduceIte]
          have hm : (v + n - 1) % n = v - 1 := by
            have : v + n - 1 = (v - 1) + n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hm]; unfold c12_col1
          have hge' : ¬ (v - 1 < 4 * k) := by omega
          have hsub : v - 1 - 4 * k = v - 4 * k - 1 := by omega
          simp [hge', hsub]
      have hpred2 : c12_col2 k ((v + n - 2) % n) =
          if v - 4 * k < 2 then 5 else c12_base2 (v - 4 * k - 2) := by
        by_cases hj2 : v - 4 * k < 2
        · simp only [hj2, ↓reduceIte]
          by_cases hk0 : k = 0
          · have hv01 : v = 0 ∨ v = 1 := by omega
            have hm : (v + n - 2) % n = 7 + v := by
              have : v + n - 2 = 7 + v := by omega
              rw [this, Nat.mod_eq_of_lt (by omega)]
            rw [hm]; unfold c12_col2 c12_base2
            rw [hk0]
            rcases hv01 with rfl | rfl <;> decide
          · have hm : (v + n - 2) % n = v - 2 := by
              have : v + n - 2 = (v - 2) + n := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hm]; unfold c12_col2
            have hlt' : v - 2 < 4 * k := by omega
            have h4 : ¬ ((v - 2) % 4 < 2) := by omega
            simp [hlt', h4]
        · simp only [hj2, ↓reduceIte]
          have hm : (v + n - 2) % n = v - 2 := by
            have : v + n - 2 = (v - 2) + n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hm]; unfold c12_col2
          have hge' : ¬ (v - 2 < 4 * k) := by omega
          have hsub : v - 2 - 4 * k = v - 4 * k - 2 := by omega
          simp [hge', hsub]
      rw [htail1, hpred1, htail2, hpred2]
      generalize v - 4 * k = j at hj ⊢
      match j with
      | 0 => apply classOkAt_list_dec _ _ _ _ cl (by left; decide) (by right; decide) (by right; decide) hcl
      | 1 => apply classOkAt_list_dec _ _ _ _ cl (by left; decide) (by right; decide) (by right; decide) hcl
      | 2 => apply classOkAt_list_dec _ _ _ _ cl (by left; decide) (by right; decide) (by right; decide) hcl
      | 3 => apply classOkAt_list_dec _ _ _ _ cl (by left; decide) (by right; decide) (by right; decide) hcl
      | 4 => apply classOkAt_list_dec _ _ _ _ cl (by right; decide) (by right; decide) (by left; decide) hcl
      | 5 => apply classOkAt_list_dec _ _ _ _ cl (by right; decide) (by right; decide) (by left; decide) hcl
      | 6 => apply classOkAt_list_dec _ _ _ _ cl (by right; decide) (by right; decide) (by left; decide) hcl
      | 7 => apply classOkAt_list_dec _ _ _ _ cl (by right; decide) (by left; decide) (by right; decide) hcl
      | 8 => apply classOkAt_list_dec _ _ _ _ cl (by left; decide) (by right; decide) (by right; decide) hcl
      | _ + 9 => omega
  · unfold SupportCount4
    have hcov : ∀ v, v < n → inSupport4 n 1 2 (c12_col1 k) (c12_col2 k) 0 v = true →
        v ∈ [4 * k + 4, 4 * k + 5, 4 * k + 6, 4 * k + 7] := by
      intro v hv hsupp
      by_cases hmem : v = 4 * k + 4 ∨ v = 4 * k + 5 ∨ v = 4 * k + 6 ∨ v = 4 * k + 7
      · rcases hmem with rfl | rfl | rfl | rfl <;> simp
      · exfalso
        have hc1_ge2 : ∀ u, u < n → u ≠ 4 * k + 4 → u ≠ 4 * k + 6 → c12_col1 k u ≥ 2 := by
          intro u _ hu4 hu6; unfold c12_col1
          split
          · split <;> omega
          · unfold c12_base1; split <;> omega
        have hc2_ge2 : ∀ u, u < n → u ≠ 4 * k + 4 → u ≠ 4 * k + 5 → c12_col2 k u ≥ 2 := by
          intro u _ hu4 hu5; unfold c12_col2
          split
          · split <;> omega
          · unfold c12_base2; split <;> omega
        have hpred1_eq : (v + n - 1) % n = if v = 0 then 4 * k + 8 else v - 1 := by
          split
          · next hv0 =>
            have : v + n - 1 = 4 * k + 8 := by omega
            rw [this, Nat.mod_eq_of_lt (by omega)]
          · next hv0 =>
            have : v + n - 1 = (v - 1) + n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hpred2_eq : (v + n - 2) % n = if v < 2 then 4 * k + 7 + v else v - 2 := by
          split
          · next hv2 =>
            have : v + n - 2 = 4 * k + 7 + v := by omega
            rw [this, Nat.mod_eq_of_lt (by omega)]
          · next hv2 =>
            have : v + n - 2 = (v - 2) + n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have h1 := hc1_ge2 v hv (by omega) (by omega)
        have h2 := hc1_ge2 ((v + n - 1) % n) (Nat.mod_lt _ (by omega))
          (by rw [hpred1_eq]; split <;> omega)
          (by rw [hpred1_eq]; split <;> omega)
        have h3 := hc2_ge2 v hv (by omega) (by omega)
        have h4 := hc2_ge2 ((v + n - 2) % n) (Nat.mod_lt _ (by omega))
          (by rw [hpred2_eq]; split <;> omega)
          (by rw [hpred2_eq]; split <;> omega)
        unfold inSupport4 inc4 at hsupp
        simp only [countVal, Nat.mul_zero, Nat.zero_add] at hsupp
        have hne0 : ∀ x, x ≥ 2 → (x == 0) = false := fun x hx => beq_false_of_ne (by omega)
        have hne1 : ∀ x, x ≥ 2 → (x == 1) = false := fun x hx => beq_false_of_ne (by omega)
        simp only [hne0 _ h1, hne0 _ h2, hne0 _ h3, hne0 _ h4,
                   hne1 _ h1, hne1 _ h2, hne1 _ h3, hne1 _ h4] at hsupp
        simp at hsupp
    exact sumRange_indicator_le_card n _ [4 * k + 4, 4 * k + 5, 4 * k + 6, 4 * k + 7] hcov


/-! ### 3. `C_n(1, 3)` for `n ≡ 5 (mod 6), n ≥ 11` (support 6) -/


def c13_base1 (j : Nat) : Nat :=
  match j with
  | 0 => 4 | 1 => 0 | 2 => 4 | 3 => 0 | 4 => 4 | 5 => 0 | 6 => 2 | 7 => 4 | 8 => 2 | 9 => 4 | _ => 2


def c13_base3 (j : Nat) : Nat :=
  match j with
  | 0 => 5 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 5 | 5 => 5 | 6 => 3 | 7 => 3 | 8 => 3 | 9 => 5 | _ => 5


def c13_col1 (k u : Nat) : Nat :=
  if u < 6 * k then (if u % 2 == 0 then 4 else 2)
  else c13_base1 (u - 6 * k)


def c13_col3 (k u : Nat) : Nat :=
  if u < 6 * k then (if u % 6 == 0 || u % 6 >= 4 then 5 else 3)
  else c13_base3 (u - 6 * k)


/-- Explicit 3-ecd of C_{6k+11}(1, 3) with class-0 support of size 6. -/
theorem cn_1_3_mod6_eq5 (k : Nat) :
    HasSmallSupport3Ecd4 (6 * k + 11) 1 3 6 := by
  let n := 6 * k + 11
  refine ⟨c13_col1 k, c13_col3 k, ⟨?_, ?_⟩, 0, by omega, ?_⟩
  · intro u _
    unfold c13_col1 c13_col3
    constructor
    · split
      · split <;> omega
      · unfold c13_base1; split <;> omega
    · split
      · split <;> omega
      · unfold c13_base3; split <;> omega
  · intro v hv cl hcl
    unfold inc4
    by_cases hlt : v < 6 * k
    · have h1 : c13_col1 k v = if v % 2 == 0 then 4 else 2 := by unfold c13_col1; simp [hlt]
      have h2 : c13_col3 k v = if v % 6 == 0 || v % 6 >= 4 then 5 else 3 := by unfold c13_col3; simp [hlt]
      have hpred1 : c13_col1 k ((v + n - 1) % n) = if v % 2 == 0 then 2 else 4 := by
        by_cases hv0 : v = 0
        · rw [hv0]
          have hm : (0 + n - 1) % n = 6 * k + 10 := by
            have : 0 + n - 1 = 6 * k + 10 := by omega
            rw [this, Nat.mod_eq_of_lt (by omega)]
          rw [hm]; unfold c13_col1 c13_base1
          have hge : ¬ (6 * k + 10 < 6 * k) := by omega
          have hsub : 6 * k + 10 - 6 * k = 10 := by omega
          simp [hge, hsub]
        · have hm : (v + n - 1) % n = v - 1 := by
            have : v + n - 1 = (v - 1) + n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hm]; unfold c13_col1
          have hlt' : v - 1 < 6 * k := by omega
          simp only [hlt', ↓reduceIte]
          by_cases hev : v % 2 = 0
          · have hodd : (v - 1) % 2 = 1 := by omega
            simp [hev, hodd]
          · have hev' : (v - 1) % 2 = 0 := by omega
            have hne : (v % 2 == 0) = false := beq_false_of_ne hev
            simp [hev', hne]
      have hpred3 : c13_col3 k ((v + n - 3) % n) = if v % 6 == 0 || v % 6 >= 4 then 3 else 5 := by
        by_cases hv3 : v < 3
        · have hm : (v + n - 3) % n = 6 * k + 8 + v := by
            have : v + n - 3 = 6 * k + 8 + v := by omega
            rw [this, Nat.mod_eq_of_lt (by omega)]
          rw [hm]; unfold c13_col3 c13_base3
          have hge : ¬ (6 * k + 8 + v < 6 * k) := by omega
          have hsub : 6 * k + 8 + v - 6 * k = 8 + v := by omega
          simp only [hge, ↓reduceIte, hsub]
          match v with
          | 0 => rfl | 1 => rfl | 2 => rfl | _ + 3 => omega
        · have hm : (v + n - 3) % n = v - 3 := by
            have : v + n - 3 = (v - 3) + n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hm]; unfold c13_col3
          have hlt' : v - 3 < 6 * k := by omega
          simp only [hlt', ↓reduceIte]
          have hmod : (v - 3) % 6 = (v % 6 + 3) % 6 := by omega
          rw [hmod]
          have hv6 : v % 6 < 6 := Nat.mod_lt _ (by omega)
          generalize v % 6 = r at hv6 ⊢
          match r with
          | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl | _ + 6 => omega
      rw [h1, hpred1, h2, hpred3]
      by_cases hev : (v % 2 == 0) = true <;> by_cases h6 : (v % 6 == 0 || v % 6 >= 4) = true <;>
      simp only [hev, h6, ↓reduceIte, Bool.false_eq_true] <;>
      apply classOkAt_list_dec _ _ _ _ cl (by left; decide) (by right; decide) (by right; decide) hcl
    · have hj : v - 6 * k < 11 := by omega
      have htail1 : c13_col1 k v = c13_base1 (v - 6 * k) := by unfold c13_col1; simp [hlt]
      have htail3 : c13_col3 k v = c13_base3 (v - 6 * k) := by unfold c13_col3; simp [hlt]
      have hpred1 : c13_col1 k ((v + n - 1) % n) =
          if v - 6 * k = 0 then 2 else c13_base1 (v - 6 * k - 1) := by
        by_cases hj0 : v - 6 * k = 0
        · simp only [hj0, ↓reduceIte]
          by_cases hk0 : k = 0
          · have hm : (v + n - 1) % n = 10 := by
              have : v + n - 1 = 10 := by omega
              rw [this, Nat.mod_eq_of_lt (by omega)]
            rw [hm]; unfold c13_col1 c13_base1; rw [hk0]; decide
          · have hm : (v + n - 1) % n = 6 * k - 1 := by
              have : v + n - 1 = (6 * k - 1) + n := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hm]; unfold c13_col1
            have hlt' : 6 * k - 1 < 6 * k := by omega
            have hodd : ((6 * k - 1) % 2 == 0) = false := beq_false_of_ne (by omega)
            simp [hlt', hodd]
        · simp only [hj0, ↓reduceIte]
          have hm : (v + n - 1) % n = v - 1 := by
            have : v + n - 1 = (v - 1) + n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hm]; unfold c13_col1
          have hge' : ¬ (v - 1 < 6 * k) := by omega
          have hsub : v - 1 - 6 * k = v - 6 * k - 1 := by omega
          simp [hge', hsub]
      have hpred3 : c13_col3 k ((v + n - 3) % n) =
          if v - 6 * k = 0 then 3
          else if v - 6 * k < 3 then 5
          else c13_base3 (v - 6 * k - 3) := by
        by_cases hj0 : v - 6 * k = 0
        · simp only [hj0, ↓reduceIte]
          by_cases hk0 : k = 0
          · have hm : (v + n - 3) % n = 8 := by
              have : v + n - 3 = 8 := by omega
              rw [this, Nat.mod_eq_of_lt (by omega)]
            rw [hm]; unfold c13_col3 c13_base3; rw [hk0]; decide
          · have hm : (v + n - 3) % n = 6 * k - 3 := by
              have : v + n - 3 = (6 * k - 3) + n := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hm]; unfold c13_col3
            have hlt' : 6 * k - 3 < 6 * k := by omega
            have hm6 : (6 * k - 3) % 6 = 3 := by omega
            simp [hlt', hm6]
        · by_cases hj3 : v - 6 * k < 3
          · simp only [hj0, hj3, ↓reduceIte]
            by_cases hk0 : k = 0
            · have hv12 : v = 1 ∨ v = 2 := by omega
              have hm : (v + n - 3) % n = 8 + v := by
                have : v + n - 3 = 8 + v := by omega
                rw [this, Nat.mod_eq_of_lt (by omega)]
              rw [hm]; unfold c13_col3 c13_base3; rw [hk0]
              rcases hv12 with rfl | rfl <;> decide
            · have hm : (v + n - 3) % n = v - 3 := by
                have : v + n - 3 = (v - 3) + n := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [hm]; unfold c13_col3
              have hlt' : v - 3 < 6 * k := by omega
              have hge4 : (v - 3) % 6 ≥ 4 := by omega
              simp [hlt', hge4]
          · simp only [hj0, hj3, ↓reduceIte]
            have hm : (v + n - 3) % n = v - 3 := by
              have : v + n - 3 = (v - 3) + n := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hm]; unfold c13_col3
            have hge' : ¬ (v - 3 < 6 * k) := by omega
            have hsub : v - 3 - 6 * k = v - 6 * k - 3 := by omega
            simp [hge', hsub]
      rw [htail1, hpred1, htail3, hpred3]
      generalize v - 6 * k = j at hj ⊢
      match j with
      | 0 => apply classOkAt_list_dec _ _ _ _ cl (by left; decide) (by right; decide) (by right; decide) hcl
      | 1 => apply classOkAt_list_dec _ _ _ _ cl (by right; decide) (by left; decide) (by right; decide) hcl
      | 2 => apply classOkAt_list_dec _ _ _ _ cl (by right; decide) (by left; decide) (by right; decide) hcl
      | 3 => apply classOkAt_list_dec _ _ _ _ cl (by right; decide) (by left; decide) (by right; decide) hcl
      | 4 => apply classOkAt_list_dec _ _ _ _ cl (by right; decide) (by left; decide) (by right; decide) hcl
      | 5 => apply classOkAt_list_dec _ _ _ _ cl (by right; decide) (by left; decide) (by right; decide) hcl
      | 6 => apply classOkAt_list_dec _ _ _ _ cl (by right; decide) (by right; decide) (by left; decide) hcl
      | 7 => apply classOkAt_list_dec _ _ _ _ cl (by left; decide) (by right; decide) (by right; decide) hcl
      | 8 => apply classOkAt_list_dec _ _ _ _ cl (by left; decide) (by right; decide) (by right; decide) hcl
      | 9 => apply classOkAt_list_dec _ _ _ _ cl (by left; decide) (by right; decide) (by right; decide) hcl
      | 10 => apply classOkAt_list_dec _ _ _ _ cl (by left; decide) (by right; decide) (by right; decide) hcl
      | _ + 11 => omega
  · unfold SupportCount4
    have hcov : ∀ v, v < n → inSupport4 n 1 3 (c13_col1 k) (c13_col3 k) 0 v = true →
        v ∈ [6 * k + 1, 6 * k + 2, 6 * k + 3, 6 * k + 4, 6 * k + 5, 6 * k + 6] := by
      intro v hv hsupp
      by_cases hmem : v = 6 * k + 1 ∨ v = 6 * k + 2 ∨ v = 6 * k + 3 ∨
                      v = 6 * k + 4 ∨ v = 6 * k + 5 ∨ v = 6 * k + 6
      · rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      · exfalso
        have hc1_ge2 : ∀ u, u < n → u ≠ 6 * k + 1 → u ≠ 6 * k + 3 → u ≠ 6 * k + 5 → c13_col1 k u ≥ 2 := by
          intro u _ hu1 hu3 hu5; unfold c13_col1
          split
          · split <;> omega
          · unfold c13_base1; split <;> omega
        have hc3_ge2 : ∀ u, u < n → u ≠ 6 * k + 1 → u ≠ 6 * k + 2 → u ≠ 6 * k + 3 → c13_col3 k u ≥ 2 := by
          intro u _ hu1 hu2 hu3; unfold c13_col3
          split
          · split <;> omega
          · unfold c13_base3; split <;> omega
        have hpred1_eq : (v + n - 1) % n = if v = 0 then 6 * k + 10 else v - 1 := by
          split
          · next hv0 =>
            have : v + n - 1 = 6 * k + 10 := by omega
            rw [this, Nat.mod_eq_of_lt (by omega)]
          · next hv0 =>
            have : v + n - 1 = (v - 1) + n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hpred3_eq : (v + n - 3) % n = if v < 3 then 6 * k + 8 + v else v - 3 := by
          split
          · next hv3 =>
            have : v + n - 3 = 6 * k + 8 + v := by omega
            rw [this, Nat.mod_eq_of_lt (by omega)]
          · next hv3 =>
            have : v + n - 3 = (v - 3) + n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have h1 := hc1_ge2 v hv (by omega) (by omega) (by omega)
        have h2 := hc1_ge2 ((v + n - 1) % n) (Nat.mod_lt _ (by omega))
          (by rw [hpred1_eq]; split <;> omega)
          (by rw [hpred1_eq]; split <;> omega)
          (by rw [hpred1_eq]; split <;> omega)
        have h3 := hc3_ge2 v hv (by omega) (by omega) (by omega)
        have h4 := hc3_ge2 ((v + n - 3) % n) (Nat.mod_lt _ (by omega))
          (by rw [hpred3_eq]; split <;> omega)
          (by rw [hpred3_eq]; split <;> omega)
          (by rw [hpred3_eq]; split <;> omega)
        unfold inSupport4 inc4 at hsupp
        simp only [countVal, Nat.mul_zero, Nat.zero_add] at hsupp
        have hne0 : ∀ x, x ≥ 2 → (x == 0) = false := fun x hx => beq_false_of_ne (by omega)
        have hne1 : ∀ x, x ≥ 2 → (x == 1) = false := fun x hx => beq_false_of_ne (by omega)
        simp only [hne0 _ h1, hne0 _ h2, hne0 _ h3, hne0 _ h4,
                   hne1 _ h1, hne1 _ h2, hne1 _ h3, hne1 _ h4] at hsupp
        simp at hsupp
    exact sumRange_indicator_le_card n _
      [6 * k + 1, 6 * k + 2, 6 * k + 3, 6 * k + 4, 6 * k + 5, 6 * k + 6] hcov


/-! ### 4. Unique finite exception `C_17(1, 4)` (support 8) -/


def c17_col1 (u : Nat) : Nat :=
  ([0, 1, 0, 1, 0, 1, 0, 1, 2, 1, 0, 1, 4, 5, 2, 4, 3].getD u 0)


def c17_col4 (u : Nat) : Nat :=
  ([2, 2, 4, 3, 3, 3, 5, 2, 0, 0, 4, 3, 5, 1, 3, 5, 2].getD u 0)


private def checkC17 : Bool :=
  (List.range 17).all fun u =>
    c17_col1 u < 6 && c17_col4 u < 6 &&
    (List.range 3).all fun cl =>
      let inc := inc4 17 1 4 c17_col1 c17_col4 u
      let a := countVal (2 * cl) inc
      let b := countVal (2 * cl + 1) inc
      (a == 0 && b == 0) || (a == 1 && b == 1)


private theorem checkC17_ok : checkC17 = true := by decide


private theorem c17_supp2_ok : SupportCount4 17 1 4 c17_col1 c17_col4 2 ≤ 8 := by decide


/-- Explicit 3-ecd of C_17(1, 4) with class-2 support of size 8 (verified by kernel `decide`). -/
theorem c17_1_4_small_3ecd : HasSmallSupport3Ecd4 17 1 4 8 := by
  refine ⟨c17_col1, c17_col4, ⟨?_, ?_⟩, 2, by omega, c17_supp2_ok⟩
  · intro u hu
    have hall := List.all_eq_true.mp checkC17_ok u (List.mem_range.mpr hu)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
    exact ⟨hall.1.1, hall.1.2⟩
  · intro v hv cl hcl
    have hall := List.all_eq_true.mp checkC17_ok v (List.mem_range.mpr hv)
    simp only [Bool.and_eq_true] at hall
    have hcl_ok := List.all_eq_true.mp hall.2 cl (List.mem_range.mpr hcl)
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcl_ok
    exact hcl_ok


end CirculantECD
