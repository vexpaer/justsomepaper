/-
  RiveraConjecture/Main.lean
  Complete formal proof of the Master p-adic Valuation & Congruence Theorem
  and Conjecture 1.4 of Luis Manuel Rivera (arXiv:2611.38356v1):
    For even k ≥ 2 and c ≥ 2, if T_k(c) = 0 then c(c - 1) ∣ k.
  Pure Lean 4.36.0 (zero Mathlib).
-/

import RiveraConjecture.PowerSeries

namespace RiveraConjecture

theorem my_if_pos {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by
  split
  · rfl
  · contradiction

theorem my_if_neg {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by
  split
  · contradiction
  · rfl

theorem Q.mul_left_comm (a b c : Q) : a * (b * c) = b * (a * c) := by
  rw [← Q.mul_assoc, Q.mul_comm a b, Q.mul_assoc]

theorem my_my_if_pos {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by
  split
  · rfl
  · contradiction

theorem my_my_if_neg {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by
  split
  · contradiction
  · rfl

/-! ### 1. Signed Root Counter T_rec and Exponential Generating Function F_k -/

def signInt (n : Nat) : Int :=
  if n % 2 = 0 then 1 else -1

theorem signInt_mul_self (n : Nat) : signInt n * signInt n = 1 := by
  unfold signInt
  split <;> decide

theorem signInt_pow_odd_prime {p : Nat} (hp_odd : p % 2 = 1) (e s : Nat) (hs : s ≥ 1) :
    signInt (p ^ e * s - 1) = signInt (s - 1) := by
  have hpe_odd : p ^ e % 2 = 1 := by
    induction e with
    | zero => simp
    | succ k ih =>
      rw [Nat.pow_succ, Nat.mul_mod, ih, hp_odd]
  have hpe_pos : p ^ e ≥ 1 := by
    cases h : p ^ e with
    | zero => rw [h] at hpe_odd; simp at hpe_odd
    | succ _ => omega
  have hmul_pos : p ^ e * s ≥ 1 := by
    have : 1 * 1 ≤ p ^ e * s := Nat.mul_le_mul hpe_pos hs
    omega
  have hmod : (p ^ e * s) % 2 = s % 2 := by
    rw [Nat.mul_mod, hpe_odd, Nat.one_mul, Nat.mod_mod]
  unfold signInt
  have hparity : (p ^ e * s - 1) % 2 = (s - 1) % 2 := by omega
  rw [hparity]

/-- Falling factorial: fallingFact n m = n * (n - 1) * ... * (n - m + 1). -/
def fallingFact (n : Nat) : Nat → Nat
  | 0 => 1
  | m + 1 => (n - m) * fallingFact n m

theorem fallingFact_mul_fact (c : Nat) :
    ∀ d : Nat, 1 ≤ d → d ≤ c + 1 →
      fallingFact c (d - 1) * fact (c + 1 - d) = fact c := by
  intro d hd1 hdc
  cases d with
  | zero => omega
  | succ m =>
    simp only [Nat.add_sub_cancel]
    induction m with
    | zero =>
      simp only [fallingFact, Nat.one_mul, Nat.add_sub_cancel]
    | succ k ih =>
      have hk : k ≤ c := by omega
      have hprev := ih (by omega) (by omega)
      simp only [fallingFact]
      have hsub1 : c + 1 - (k + 1) = (c - k) := by omega
      have hsub2 : c + 1 - (k + 1 + 1) = c - k - 1 := by omega
      have hck_pos : c - k ≥ 1 := by omega
      have hfact_step : fact (c - k) = (c - k) * fact (c - k - 1) := by
        have heq : c - k = (c - k - 1) + 1 := by omega
        conv => lhs; rw [heq]; simp only [fact]
        rw [← heq]
      rw [hsub2, Nat.mul_assoc, Nat.mul_comm (fallingFact c k), ← Nat.mul_assoc,
          ← hfact_step, ← hsub1, Nat.mul_comm (fact (c + 1 - (k + 1)))]
      exact hprev

/-- Cycle-removal recurrence for T_k(c) = ∑_{π ∈ S_c, π^k = 1} sgn(π). -/
def T_rec (k : Nat) : Nat → Int
  | 0 => 1
  | c + 1 =>
    sumUpTo (c + 1) (fun d =>
      if _h : d ≥ 1 ∧ d ∣ k then signInt (d - 1) * (fallingFact c (d - 1) : Int) * T_rec k (c + 1 - d)
      else 0)
termination_by c => c
decreasing_by omega

theorem T_rec_zero (k : Nat) : T_rec k 0 = 1 := by unfold T_rec; rfl

theorem T_rec_succ (k c : Nat) :
    T_rec k (c + 1) =
    sumUpTo (c + 1) (fun d =>
      if d ∣ k then signInt (d - 1) * (fallingFact c (d - 1) : Int) * T_rec k (c + 1 - d)
      else 0) := by
  have h1 : T_rec k (c + 1) =
      sumUpTo (c + 1) (fun d =>
        if _h : d ≥ 1 ∧ d ∣ k then signInt (d - 1) * (fallingFact c (d - 1) : Int) * T_rec k (c + 1 - d)
        else 0) := by
    conv => lhs; unfold T_rec
  rw [h1]
  apply sumUpTo_congr
  intro d hd1 _
  by_cases hdk : d ∣ k <;> simp [hd1, hdk]

def F_k (k : Nat) : FPS :=
  fun c => Q.mk (T_rec k c) (fact c) (fact_pos c)

def g_Fk (k : Nat) : FPS :=
  fun n => if n > 0 ∧ n ∣ k then Q.ofInt (signInt (n - 1)) else 0

theorem sumUpTo_to_sumQ (n : Nat) (f : Nat → Int) :
    Q.ofInt (sumUpTo n f) = sumQ n (fun i => if i = 0 then 0 else Q.ofInt (f i)) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [sumUpTo, Q.ofInt_add, ih, sumQ_succ]
    simp

theorem F_k_hasLogDeriv (k N : Nat) : FPS.HasLogDerivUpTo N (F_k k) (g_Fk k) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold F_k
    rw [T_rec_zero]
    apply Q.mk_eq; simp [fact]
  · unfold g_Fk; simp
  · intro c _
    cases c with
    | zero =>
      unfold FPS.theta FPS.mul g_Fk
      rw [sumQ_zero]
      change (0 : Q) * F_k k 0 = _
      simp [Q.zero_mul]
    | succ c' =>
      unfold FPS.theta F_k
      -- Multiply both sides by fact c' (using fact (c'+1) = (c'+1) * fact c')
      apply Q.mul_left_cancel_ofNat (fact_pos c')
      have hLHS : Q.ofNat (fact c') * (Q.ofNat (c' + 1) * Q.mk (T_rec k (c' + 1)) (fact (c' + 1)) (fact_pos (c' + 1))) =
                  Q.ofInt (T_rec k (c' + 1)) := by
        rw [← Q.mul_assoc, ← Q.ofNat_mul, Nat.mul_comm (fact c') (c' + 1)]
        change Q.ofNat (fact (c' + 1)) * Q.mk (T_rec k (c' + 1)) (fact (c' + 1)) (fact_pos (c' + 1)) = _
        exact Q.mk_mul_ofNat_cancel _ _ _
      rw [hLHS, T_rec_succ, sumUpTo_to_sumQ]
      unfold FPS.mul
      rw [sumQ_mul_left]
      apply sumQ_congr
      intro d hd
      by_cases hd0 : d = 0
      · subst hd0
        unfold g_Fk
        simp [Q.zero_mul, Q.mul_zero]
      · simp only [hd0, ↓reduceIte]
        unfold g_Fk
        have hd_pos : d > 0 := by omega
        by_cases hdk : d ∣ k
        · simp only [hd_pos, hdk, and_self, ↓reduceIte]
          rw [Q.ofInt_mul, Q.ofInt_mul]
          -- Goal: ofInt (signInt (d-1)) * ofNat (fallingFact c' (d-1)) * ofInt (T_rec k (c'+1-d)) =
          --       ofNat (fact c') * (ofInt (signInt (d-1)) * mk (T_rec k (c'+1-d)) (fact (c'+1-d)))
          have hff : fact c' = fallingFact c' (d - 1) * fact (c' + 1 - d) :=
            (fallingFact_mul_fact c' d hd_pos hd).symm
          have hR : Q.ofNat (fact c') * (Q.ofInt (signInt (d - 1)) * Q.mk (T_rec k (c' + 1 - d)) (fact (c' + 1 - d)) (fact_pos _)) =
                    Q.ofInt (signInt (d - 1)) * Q.ofNat (fallingFact c' (d - 1)) * Q.ofInt (T_rec k (c' + 1 - d)) := by
            rw [hff, Q.ofNat_mul]
            calc Q.ofNat (fallingFact c' (d - 1)) * Q.ofNat (fact (c' + 1 - d)) *
                 (Q.ofInt (signInt (d - 1)) * Q.mk (T_rec k (c' + 1 - d)) (fact (c' + 1 - d)) (fact_pos _))
                = Q.ofInt (signInt (d - 1)) * Q.ofNat (fallingFact c' (d - 1)) *
                  (Q.ofNat (fact (c' + 1 - d)) * Q.mk (T_rec k (c' + 1 - d)) (fact (c' + 1 - d)) (fact_pos _)) := by
                    rw [Q.mul_left_comm (Q.ofNat (fallingFact c' (d - 1)) * Q.ofNat (fact (c' + 1 - d))) (Q.ofInt (signInt (d - 1))),
                        Q.mul_assoc (Q.ofInt (signInt (d - 1))), Q.mul_assoc (Q.ofNat (fallingFact c' (d - 1))),
                        ← Q.mul_assoc (Q.ofInt (signInt (d - 1))) (Q.ofNat (fallingFact c' (d - 1)))]
              _ = Q.ofInt (signInt (d - 1)) * Q.ofNat (fallingFact c' (d - 1)) * Q.ofInt (T_rec k (c' + 1 - d)) := by
                    rw [Q.mk_mul_ofNat_cancel]
          exact hR.symm
        · simp [hdk, Q.zero_mul, Q.mul_zero]; rfl

/-! ### 2. Strict Tail Predicate and Valuation Lemmas -/

def IsStrictTail (p Qv : Nat) (f : FPS) : Prop :=
  f 0 = 1 ∧
  (∀ n, ¬ (Qv ∣ n) → f n = 0) ∧
  (∀ m, m ≥ 1 → Q.ModP p (Q.ofNat (Qv ^ m * fact m) * f (m * Qv)) 0)

theorem IsStrictTail.one {p Qv : Nat} (hp : IsPrime p) : IsStrictTail p Qv FPS.one := by
  refine ⟨rfl, ?_, ?_⟩
  · intro n hnd
    unfold FPS.one
    have hn0 : n ≠ 0 := fun h => hnd (by rw [h]; exact Nat.dvd_zero Qv)
    simp [hn0]
  · intro m hm
    unfold FPS.one
    by_cases hq0 : Qv = 0
    · subst hq0
      have h0 : 0 ^ m = 0 := by cases m with | zero => omega | succ k => simp [Nat.pow_succ]
      rw [h0, Nat.zero_mul]
      change Q.ModP p (0 * _) 0
      rw [Q.zero_mul]
      exact Q.ModP.refl hp 0
    · have hne : m * Qv ≠ 0 := Nat.mul_ne_zero (by omega) hq0
      simp only [hne, ↓reduceIte, Q.mul_zero]
      exact Q.ModP.refl hp 0

theorem IsStrictTail.isPInt_scaled {p Qv : Nat} (hp : IsPrime p) {f : FPS}
    (hf : IsStrictTail p Qv f) (m : Nat) :
    Q.IsPInt p (Q.ofNat (Qv ^ m * fact m) * f (m * Qv)) := by
  cases m with
  | zero =>
    simp only [Nat.pow_zero, fact, Nat.mul_one, Nat.zero_mul, hf.1]
    exact Q.IsPInt.one hp
  | succ k =>
    exact (hf.2.2 (k + 1) (by omega)).isPInt_of_modP hp (Q.IsPInt.zero hp)

theorem IsStrictTail.mul {p Qv : Nat} (hp : IsPrime p) (hQv : Qv > 0) {f g : FPS}
    (hf : IsStrictTail p Qv f) (hg : IsStrictTail p Qv g) :
    IsStrictTail p Qv (FPS.mul f g) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold FPS.mul
    rw [sumQ_zero, Nat.sub_zero, hf.1, hg.1, Q.mul_one]
  · intro n hnd
    unfold FPS.mul
    apply sumQ_eq_zero
    intro i hi
    by_cases hqi : Qv ∣ i
    · have hnd2 : ¬ (Qv ∣ (n - i)) := by
        intro h2
        have hadd : i + (n - i) = n := by omega
        rw [← hadd] at hnd
        exact hnd (Nat.dvd_add hqi h2)
      rw [hg.2.1 _ hnd2, Q.mul_zero]
    · rw [hf.2.1 _ hqi, Q.zero_mul]
  · intro m hm
    unfold FPS.mul
    rw [sumQ_mul_left]
    apply sumQ_modP_zero hp
    intro i hi
    by_cases hqi : Qv ∣ i
    · rcases hqi with ⟨u, rfl⟩
      have hu_le : u ≤ m := by
        by_cases hgt : u > m
        · have : Qv * m < Qv * u := Nat.mul_lt_mul_of_pos_left hgt hQv
          rw [Nat.mul_comm Qv m] at this; omega
        · omega
      let v := m - u
      have huv : u + v = m := by omega
      have hsub : m * Qv - Qv * u = v * Qv := by
        rw [Nat.mul_comm Qv u, ← Nat.mul_sub_right_distrib]
      have hsub' : m * Qv - u * Qv = v * Qv := (Nat.mul_sub_right_distrib m u Qv).symm
      rw [Nat.mul_comm Qv u, hsub']
      -- fact u * fact v ∣ fact m
      have hdvd_fact : fact u * fact v ∣ fact m := by
        rw [← huv]; exact fact_mul_fact_dvd_fact_add u v
      rcases hdvd_fact with ⟨C, hC⟩
      have hscale : Q.ofNat (Qv ^ m * fact m) * (f (u * Qv) * g (v * Qv)) =
                    Q.ofNat C * ((Q.ofNat (Qv ^ u * fact u) * f (u * Qv)) *
                                 (Q.ofNat (Qv ^ v * fact v) * g (v * Qv))) := by
        have hpow : Qv ^ m = Qv ^ u * Qv ^ v := by rw [← huv, Nat.pow_add]
        have hnat : Qv ^ m * fact m = C * ((Qv ^ u * fact u) * (Qv ^ v * fact v)) := by
          rw [hpow, hC]
          calc Qv ^ u * Qv ^ v * (fact u * fact v * C)
              = C * (Qv ^ u * Qv ^ v * (fact u * fact v)) := by rw [Nat.mul_comm (fact u * fact v) C, Nat.mul_left_comm (Qv ^ u * Qv ^ v) C]
            _ = C * ((Qv ^ u * fact u) * (Qv ^ v * fact v)) := by
                  congr 1
                  rw [Nat.mul_assoc (Qv ^ u), Nat.mul_left_comm (Qv ^ v) (fact u), ← Nat.mul_assoc]
        rw [hnat, Q.ofNat_mul, Q.ofNat_mul, Q.mul_assoc (Q.ofNat C)]
        congr 1
        rw [Q.mul_assoc (Q.ofNat (Qv ^ u * fact u)),
            Q.mul_left_comm (Q.ofNat (Qv ^ v * fact v)) (f (u * Qv)),
            ← Q.mul_assoc]
      rw [hscale]
      apply Q.ModP.mul_zero_of_isPInt hp (Q.IsPInt.ofNat hp C)
      by_cases hu0 : u = 0
      · have hv1 : v ≥ 1 := by omega
        exact Q.ModP.mul_zero_of_isPInt hp (hf.isPInt_scaled hp u) (hg.2.2 v hv1)
      · have hu1 : u ≥ 1 := by omega
        rw [Q.mul_comm]
        exact Q.ModP.mul_zero_of_isPInt hp (hg.isPInt_scaled hp v) (hf.2.2 u hu1)
    · rw [hf.2.1 _ hqi, Q.zero_mul, Q.mul_zero]
      exact Q.ModP.refl hp 0

/-- Helper: if p^e1 * u1 = n1 and p^e2 * u2 = n2 with e1 ≥ e2 + 1, then (n1 / n2) * a ≡ 0 (mod p). -/
theorem modP_zero_of_padicVal_gt {p : Nat} (hp : IsPrime p) {num : Int} {n1 n2 : Nat}
    (hn1 : n1 > 0) (hn2 : n2 > 0)
    (hgt : padicVal p hp.1 n1 > padicVal p hp.1 n2) :
    Q.ModP p (Q.ofNat n1 * Q.mk num n2 hn2) 0 := by
  have hs1 := padicVal_spec hp.1 hn1
  have hs2 := padicVal_spec hp.1 hn2
  revert hs1 hs2 hgt
  generalize padicVal p hp.1 n1 = e1
  generalize stripPart p hp.1 n1 = u1
  generalize padicVal p hp.1 n2 = e2
  generalize stripPart p hp.1 n2 = u2
  intro hgt hs1 hs2
  have hdiff : e1 = (e2 + 1) + (e1 - e2 - 1) := by omega
  refine ⟨((p ^ (e1 - e2 - 1) * u1 : Nat) : Int) * num, u2, hs2.2.1, hs2.2.2, ?_⟩
  rw [Q.sub_eq_add_neg, Q.neg_zero, Q.add_zero]
  unfold Q.ofNat Q.ofInt
  rw [Q.mk_mul]
  apply Q.mk_eq
  simp only [Int.natCast_mul, Int.natCast_one, Int.one_mul]
  rw [hs1.1, hs2.1]
  have he1 : p ^ e1 = p ^ e2 * p * p ^ (e1 - e2 - 1) := by
    conv => lhs; rw [hdiff, Nat.pow_add, Nat.pow_succ]
  rw [he1]
  simp only [Int.natCast_mul, Int.natCast_pow]
  calc (p : Int) ^ e2 * (p : Int) * (p : Int) ^ (e1 - e2 - 1) * (u1 : Int) * num * (u2 : Int)
      = (p : Int) ^ e2 * ((p : Int) * ((p : Int) ^ (e1 - e2 - 1) * (u1 : Int) * num)) * (u2 : Int) := by
          rw [Int.mul_assoc ((p : Int) ^ e2), Int.mul_assoc ((p : Int) ^ e2),
              Int.mul_assoc ((p : Int) ^ e2), Int.mul_assoc (p : Int), Int.mul_assoc (p : Int)]
    _ = ((p : Int) * ((p : Int) ^ (e1 - e2 - 1) * (u1 : Int) * num)) * ((p : Int) ^ e2 * (u2 : Int)) := by
          rw [Int.mul_right_comm ((p : Int) ^ e2), Int.mul_comm]

/-- Each tail factor expMono (c / (s * p^j)) (p^j * s) satisfies IsStrictTail p (p^(b+1)). -/
theorem expMono_isStrictTail {p b j s : Nat} (hp : IsPrime p) (hb2 : p = 2 → b ≥ 1)
    (hj : j ≥ b + 1) (hs : s ≥ 1) (hnds : ¬ (p ∣ s))
    (hne : ¬ (s = 1 ∧ j = b + 1)) (num : Int) :
    let Qv := p ^ (b + 1)
    let d := p ^ j * s
    IsStrictTail p Qv (FPS.expMono (Q.mk num (s * p ^ j) (Nat.mul_pos hs (Nat.pow_pos (by have := hp.1; omega)))) d) := by
  intro Qv d
  have hp0 : p > 0 := by have := hp.1; omega
  have hQv_pos : Qv > 0 := Nat.pow_pos hp0
  have hd_pos : d > 0 := Nat.mul_pos (Nat.pow_pos hp0) hs
  have ht_def : d = (p ^ (j - (b + 1)) * s) * Qv := by
    show p ^ j * s = (p ^ (j - (b + 1)) * s) * p ^ (b + 1)
    have hj_eq : j = (j - (b + 1)) + (b + 1) := by omega
    conv => lhs; rw [hj_eq, Nat.pow_add]
    rw [Nat.mul_right_comm]
  have hineq := tail_exp_ineq hp hb2 hj hs hne
  refine ⟨FPS.expMono_zero _ _, ?_, ?_⟩
  · intro n hnd
    unfold FPS.expMono
    have hnd_d : ¬ (d ∣ n) := fun hdvd => hnd (Nat.dvd_trans ⟨p ^ (j - (b + 1)) * s, by rw [ht_def, Nat.mul_comm]⟩ hdvd)
    simp [hnd_d]
  · intro m hm
    unfold FPS.expMono
    by_cases hdm : d ∣ (m * Qv)
    · simp only [hdm, ↓reduceIte]
      let u := (m * Qv) / d
      have hmQv_eq : m * Qv = u * d := by
        have h1 := Nat.mul_div_cancel' hdm
        rw [Nat.mul_comm] at h1
        exact h1.symm
      have hm_eq : m = u * (p ^ (j - (b + 1)) * s) := by
        apply Nat.eq_of_mul_eq_mul_right hQv_pos
        rw [hmQv_eq, ht_def, ← Nat.mul_assoc]
      have hu_pos : u ≥ 1 := by
        by_cases hu0 : u = 0
        · rw [hu0, Nat.zero_mul] at hm_eq; omega
        · exact Nat.pos_of_ne_zero hu0
      -- Express (mk num (s * p^j))^u / fact u as mk (num^u) ((s * p^j)^u * fact u)
      have hpow_mk : ∀ (a : Int) (den : Nat) (hden : den > 0) (k : Nat),
          (Q.mk a den hden) ^ k = Q.mk (a ^ k) (den ^ k) (Nat.pow_pos hden) := by
        intro a den hden k
        induction k with
        | zero => apply Q.mk_eq; simp
        | succ r ihr =>
          rw [Q.pow_succ, ihr, Q.mk_mul]
          apply Q.mk_eq
          simp only [Int.pow_succ, Nat.pow_succ]
      rw [hpow_mk]
      have hdiv_mk : Q.divNat (Q.mk (num ^ u) ((s * p ^ j) ^ u) (Nat.pow_pos (Nat.mul_pos hs (Nat.pow_pos hp0)))) (fact u) (fact_pos u) =
                     Q.mk (num ^ u) ((s * p ^ j) ^ u * fact u) (Nat.mul_pos (Nat.pow_pos (Nat.mul_pos hs (Nat.pow_pos hp0))) (fact_pos u)) := by
        unfold Q.divNat
        rw [Q.mk_mul]
        apply Q.mk_eq; simp
      rw [hdiv_mk]
      apply modP_zero_of_padicVal_gt hp (Nat.mul_pos (Nat.pow_pos hQv_pos) (fact_pos m))
            (Nat.mul_pos (Nat.pow_pos (Nat.mul_pos hs (Nat.pow_pos hp0))) (fact_pos u))
      -- Compute padicVal of numerator and denominator!
      rw [padicVal_mul hp (Nat.pow_pos hQv_pos) (fact_pos m),
          padicVal_pow hp hQv_pos m,
          padicVal_prime_pow hp (b + 1)]
      rw [padicVal_mul hp (Nat.pow_pos (Nat.mul_pos hs (Nat.pow_pos hp0))) (fact_pos u),
          padicVal_pow hp (Nat.mul_pos hs (Nat.pow_pos hp0)) u,
          padicVal_mul hp hs (Nat.pow_pos hp0),
          padicVal_of_not_dvd hp hs hnds,
          padicVal_prime_pow hp j, Nat.zero_add]
      have hfact_le : padicVal p hp.1 (fact u) ≤ padicVal p hp.1 (fact m) := by
        apply padicVal_fact_mono hp
        rw [hm_eq]
        have : u * 1 ≤ u * (p ^ (j - (b + 1)) * s) := Nat.mul_le_mul_left u (by omega)
        omega
      have hmul_ineq : u * (j + 1) ≤ m * (b + 1) := by
        rw [hm_eq, Nat.mul_assoc, Nat.mul_comm (p ^ (j - (b + 1)) * s) (b + 1)]
        exact Nat.mul_le_mul_left u hineq.1
      have hstrict : u * j < u * (j + 1) := by
        rw [Nat.mul_succ]; omega
      omega
    · simp only [hdm, ↓reduceIte, Q.mul_zero]
      exact Q.ModP.refl hp 0

/-- For p = 2 and odd s ≥ 1, expMono (2 / s) s is 2-integral. -/
theorem expMono_two_isPInt {s : Nat} (hs : s ≥ 1) (hodd : ¬ (2 ∣ s)) (n : Nat) :
    Q.IsPInt 2 (FPS.expMono (Q.mk 2 s hs) s n) := by
  unfold FPS.expMono
  by_cases hdvd : s ∣ n
  · simp only [hdvd, ↓reduceIte]
    have hpow_mk : ∀ (a : Int) (den : Nat) (hden : den > 0) (k : Nat),
        (Q.mk a den hden) ^ k = Q.mk (a ^ k) (den ^ k) (Nat.pow_pos hden) := by
      intro a den hden k
      induction k with
      | zero => apply Q.mk_eq; simp
      | succ r ihr =>
        rw [Q.pow_succ, ihr, Q.mk_mul]
        apply Q.mk_eq
        simp only [Int.pow_succ, Nat.pow_succ]
    rw [hpow_mk]
    have hdiv_mk : Q.divNat (Q.mk ((2 : Int) ^ (n / s)) (s ^ (n / s)) (Nat.pow_pos hs)) (fact (n / s)) (fact_pos (n / s)) =
                   Q.mk ((2 : Int) ^ (n / s)) (s ^ (n / s) * fact (n / s)) (Nat.mul_pos (Nat.pow_pos hs) (fact_pos (n / s))) := by
      unfold Q.divNat; rw [Q.mk_mul]; apply Q.mk_eq; simp
    rw [hdiv_mk]
    cases hm : n / s with
    | zero =>
      refine ⟨1, 1, by decide, isPrime_two.not_dvd_one, ?_⟩
      apply Q.mk_eq; simp [fact]
    | succ k =>
      have hspec := padicVal_spec (p := 2) (by decide) (fact_pos (k + 1))
      have hlt : padicVal 2 (by decide) (fact (k + 1)) < k + 1 := padicVal_two_fact_lt (k + 1) (by omega)
      revert hspec hlt
      generalize padicVal 2 (by decide) (fact (k + 1)) = e
      generalize stripPart 2 (by decide) (fact (k + 1)) = u
      intro hspec hlt
      refine ⟨((2 ^ (k + 1 - e) : Nat) : Int), s ^ (k + 1) * u,
              Nat.mul_pos (Nat.pow_pos hs) hspec.2.1,
              isPrime_two.not_dvd_mul (isPrime_two.not_dvd_pow hodd (k + 1)) hspec.2.2, ?_⟩
      apply Q.mk_eq
      rw [hspec.1]
      simp only [Int.natCast_mul, Int.natCast_pow]
      have hpow2 : (2 : Int) ^ (k + 1) = (2 : Int) ^ (k + 1 - e) * (2 : Int) ^ e := by
        rw [← Int.pow_add]; congr 1; omega
      rw [hpow2]
      rw [Int.mul_assoc ((2 : Int) ^ (k + 1 - e)),
          Int.mul_left_comm ((2 : Int) ^ e) ((s : Int) ^ (k + 1))]
      rfl
  · rw [my_if_neg hdvd]; exact Q.IsPInt.zero isPrime_two

/-! ### 3. Construction of Finite-Product Factorization H_N * E_lead * R_N -/

/-- Auxiliary: list of (f, g) pairs for H_N for a fixed divisor s of r. -/
def H_pairs_for_s (p s N : Nat) (hs : s > 0) : List (FPS × FPS) :=
  let binom_list : List (FPS × FPS) :=
    (List.range N).filterMap (fun m0 =>
      let m := m0 + 1
      if ¬ (p ∣ m) ∧ m * s ≤ N then
        let coeff_num : Int := if p = 2 then mobius m else -signInt (s - 1) * mobius m
        let c := Q.mk coeff_num (m * s) (Nat.mul_pos (Nat.succ_pos m0) hs)
        some (FPS.binomSeries c (m * s),
              fun n => if n > 0 ∧ (m * s) ∣ n then -c * Q.ofNat (m * s) else 0)
      else none)
  if p = 2 then
    (FPS.expMono (Q.mk 2 s hs) s, fun n => if n = s then Q.mk 2 s hs * Q.ofNat s else 0) :: binom_list
  else
    binom_list

/-- Auxiliary: list of (f, g) pairs for R_N for a fixed divisor s of r. -/
def R_pairs_for_s (p b s N : Nat) (hp : p ≥ 2) (hs : s > 0) : List (FPS × FPS) :=
  (List.range (N + 1)).filterMap (fun j =>
    if j ≥ b + 1 ∧ p ^ j * s ≤ N ∧ ¬ (s = 1 ∧ j = b + 1) then
      let coeff_num : Int := if p = 2 then 1 else -signInt (s - 1)
      let c := Q.mk coeff_num (s * p ^ j) (Nat.mul_pos hs (Nat.pow_pos (by omega)))
      some (FPS.expMono c (p ^ j * s),
            fun n => if n = p ^ j * s then c * Q.ofNat (p ^ j * s) else 0)
    else none)

theorem sumList_append (l₁ l₂ : List FPS) (n : Nat) :
    FPS.sumList (l₁ ++ l₂) n = FPS.sumList l₁ n + FPS.sumList l₂ n := by
  induction l₁ with
  | nil => simp [FPS.sumList, FPS.zero, Q.zero_add]
  | cons g gs ih =>
    simp only [List.cons_append, FPS.sumList, FPS.add, ih, Q.add_assoc]


theorem sumList_filterMap_range_succ (M : Nat) (f : Nat → Option (FPS × FPS)) (n : Nat) :
    FPS.sumList (((List.range (M + 1)).filterMap f).map Prod.snd) n =
    FPS.sumList (((List.range M).filterMap f).map Prod.snd) n +
    (match f M with | none => 0 | some p => p.2 n) := by
  rw [List.range_succ, List.filterMap_append, List.map_append, sumList_append]
  congr 1
  cases h : f M with
  | none => simp [List.filterMap, h, FPS.sumList, FPS.zero]
  | some p => simp [List.filterMap, h, FPS.sumList, FPS.add, FPS.zero, Q.add_zero]

theorem sumList_flatMap_range_succ (M : Nat) (f : Nat → List (FPS × FPS)) (n : Nat) :
    FPS.sumList (((List.range (M + 1)).flatMap f).map Prod.snd) n =
    FPS.sumList (((List.range M).flatMap f).map Prod.snd) n +
    FPS.sumList ((f M).map Prod.snd) n := by
  rw [List.range_succ, List.flatMap_append, List.map_append, sumList_append]
  congr 1
  simp [List.flatMap]

/-- Evaluate the logarithmic derivative of H_pairs_for_s at 1 ≤ n ≤ N. -/
theorem sumList_H_pairs_for_s {p s N n : Nat} (hp : IsPrime p) (hs : s > 0)
    (hnds : ¬ (p ∣ s)) (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    FPS.sumList ((H_pairs_for_s p s N hs).map Prod.snd) n =
    if p = 2 then
      (if n = s then (2 : Q) else 0) +
      (if stripPart p hp.1 n = s then (-1 : Q) else 0)
    else
      if stripPart p hp.1 n = s then Q.ofInt (signInt (s - 1)) else 0 := by
  let fbin : Nat → Option (FPS × FPS) := fun m0 =>
    let m := m0 + 1
    if ¬ (p ∣ m) ∧ m * s ≤ N then
      let coeff_num : Int := if p = 2 then mobius m else -signInt (s - 1) * mobius m
      let c := Q.mk coeff_num (m * s) (Nat.mul_pos (Nat.succ_pos m0) hs)
      some (FPS.binomSeries c (m * s),
            fun k => if k > 0 ∧ (m * s) ∣ k then -c * Q.ofNat (m * s) else 0)
    else none
  have hbinom_eval : ∀ (M : Nat),
      FPS.sumList (((List.range M).filterMap fbin).map Prod.snd) n =
      Q.ofInt (sumUpTo M (fun m =>
        if ¬ (p ∣ m) ∧ m * s ≤ N ∧ (m * s) ∣ n then
          -(if p = 2 then mobius m else -signInt (s - 1) * mobius m)
        else 0)) := by
    intro M
    induction M with
    | zero => rw [List.range_zero]; rfl
    | succ M' ih =>
      rw [sumList_filterMap_range_succ, ih, sumUpTo, Q.ofInt_add]
      congr 1
      dsimp only [fbin]
      by_cases hcond : ¬ (p ∣ (M' + 1)) ∧ (M' + 1) * s ≤ N
      · rw [my_if_pos hcond]
        dsimp only
        have hcancel : ∀ (num : Int) (den : Nat) (hden : den > 0),
            -(Q.mk num den hden) * Q.ofNat den = Q.ofInt (-num) := by
          intro num den hden
          rw [Q.mk_neg, Q.mul_comm, Q.mk_mul_ofNat_cancel]
        by_cases hdvd : (M' + 1) * s ∣ n
        · have ha : n > 0 ∧ (M' + 1) * s ∣ n := ⟨by omega, hdvd⟩
          have hb : ¬ (p ∣ (M' + 1)) ∧ (M' + 1) * s ≤ N ∧ (M' + 1) * s ∣ n := ⟨hcond.1, hcond.2, hdvd⟩
          rw [my_if_pos ha, my_if_pos hb]
          exact hcancel _ _ _
        · rw [my_if_neg (fun h => hdvd h.2), my_if_neg (fun h => hdvd h.2.2)]
          rfl
      · rw [my_if_neg hcond, my_if_neg (fun h => hcond ⟨h.1, h.2.1⟩)]
        rfl
  have hspec := padicVal_spec hp.1 (by omega : n > 0)
  have hu_pos : stripPart p hp.1 n > 0 := hspec.2.1
  have hu_nd : ¬ (p ∣ stripPart p hp.1 n) := hspec.2.2
  have hms_dvd_iff : ∀ m : Nat, ¬ (p ∣ m) → ((m * s) ∣ n ↔ (m * s) ∣ stripPart p hp.1 n) := by
    intro m hndm
    have hcop : Nat.gcd (m * s) (p ^ padicVal p hp.1 n) = 1 :=
      hp.coprime_pow_right (hp.not_dvd_mul hndm hnds) _
    constructor
    · intro hdvd
      rw [hspec.1] at hdvd
      obtain ⟨x, y, hxy⟩ := nat_gcd_bezout (m * s) (p ^ padicVal p hp.1 n)
      rw [hcop] at hxy
      rcases hdvd with ⟨q, hq⟩
      have hEq : (stripPart p hp.1 n : Int) = ((m * s : Nat) : Int) * ((stripPart p hp.1 n : Int) * x + (q : Int) * y) := by
        have h1 : (((m * s : Nat) : Int) * x + ((p ^ padicVal p hp.1 n : Nat) : Int) * y) * (stripPart p hp.1 n : Int) = 1 * (stripPart p hp.1 n : Int) :=
          congrArg (· * (stripPart p hp.1 n : Int)) hxy
        rw [Int.add_mul, Int.one_mul] at h1
        have hpu : ((p ^ padicVal p hp.1 n : Nat) : Int) * (stripPart p hp.1 n : Int) = ((m * s : Nat) : Int) * (q : Int) := by
          exact_mod_cast hq
        have h3 : ((p ^ padicVal p hp.1 n : Nat) : Int) * y * (stripPart p hp.1 n : Int) = ((m * s : Nat) : Int) * ((q : Int) * y) := by
          calc ((p ^ padicVal p hp.1 n : Nat) : Int) * y * (stripPart p hp.1 n : Int)
              = (((p ^ padicVal p hp.1 n : Nat) : Int) * (stripPart p hp.1 n : Int)) * y := by rw [Int.mul_right_comm]
            _ = (((m * s : Nat) : Int) * (q : Int)) * y := by rw [hpu]
            _ = ((m * s : Nat) : Int) * ((q : Int) * y) := Int.mul_assoc _ _ _
        have h4 : ((m * s : Nat) : Int) * x * (stripPart p hp.1 n : Int) = ((m * s : Nat) : Int) * ((stripPart p hp.1 n : Int) * x) := by
          rw [Int.mul_assoc, Int.mul_comm x (stripPart p hp.1 n : Int)]
        rw [h3, h4, ← Int.mul_add] at h1
        exact h1.symm
      exact Int.ofNat_dvd.mp ⟨(stripPart p hp.1 n : Int) * x + (q : Int) * y, hEq⟩
    · intro hdvd
      rw [hspec.1]
      exact Nat.dvd_trans hdvd (Nat.dvd_mul_left (stripPart p hp.1 n) _)
  have hsum_val : sumUpTo N (fun m =>
      if ¬ (p ∣ m) ∧ m * s ≤ N ∧ (m * s) ∣ n then
        -(if p = 2 then mobius m else -signInt (s - 1) * mobius m)
      else 0) =
      if stripPart p hp.1 n = s then (if p = 2 then -1 else signInt (s - 1)) else 0 := by
    by_cases hsu : s ∣ stripPart p hp.1 n
    · rcases hsu with ⟨q, hq⟩
      have hq_pos : q > 0 := by
        cases q with | zero => simp at hq; omega | succ _ => exact Nat.succ_pos _
      have hq_le_N : q ≤ N := by
        have h1 : 1 * q ≤ s * q := Nat.mul_le_mul_right q hs
        rw [Nat.one_mul, ← hq] at h1
        have hpow1 : 1 ≤ p ^ padicVal p hp.1 n := Nat.pow_pos (by have := hp.1; omega)
        have h2 : 1 * stripPart p hp.1 n ≤ p ^ padicVal p hp.1 n * stripPart p hp.1 n :=
          Nat.mul_le_mul_right _ hpow1
        rw [Nat.one_mul, ← hspec.1] at h2
        omega
      have hterm_eq : ∀ m, 1 ≤ m → m ≤ N →
          (if ¬ (p ∣ m) ∧ m * s ≤ N ∧ (m * s) ∣ n then
            -(if p = 2 then mobius m else -signInt (s - 1) * mobius m)
          else 0) =
          (if m ∣ q then (if p = 2 then -1 else signInt (s - 1)) * mobius m else 0) := by
        intro m _ _
        by_cases hmq : m ∣ q
        · have hndm : ¬ (p ∣ m) := by
            intro hpm
            exact hu_nd (by rw [hq]; exact Nat.dvd_trans (Nat.dvd_trans hpm hmq) (Nat.dvd_mul_left q s))
          have hms_u : m * s ∣ stripPart p hp.1 n := by
            rcases hmq with ⟨t, ht⟩
            exact ⟨t, by rw [hq, ht, Nat.mul_comm s (m * t), Nat.mul_right_comm]⟩
          have hms_n : m * s ∣ n := (hms_dvd_iff m hndm).mpr hms_u
          have hms_le : m * s ≤ N := Nat.le_trans (Nat.le_of_dvd (by omega) hms_n) hnN
          rw [my_if_pos ⟨hndm, hms_le, hms_n⟩, my_if_pos hmq]
          by_cases hp2 : p = 2
          · rw [my_if_pos hp2, my_if_pos hp2]; omega
          · rw [my_if_neg hp2, my_if_neg hp2, Int.neg_mul, Int.neg_neg]
        · rw [my_if_neg hmq, my_if_neg]
          intro ⟨hndm, _, hmsn⟩
          have hmsu : m * s ∣ stripPart p hp.1 n := (hms_dvd_iff m hndm).mp hmsn
          rcases hmsu with ⟨t, ht⟩
          have hq_eq : q = m * t := by
            apply Nat.eq_of_mul_eq_mul_left hs
            rw [← hq, ht, Nat.mul_comm m s, Nat.mul_assoc]
          exact hmq ⟨t, hq_eq⟩
      rw [sumUpTo_congr hterm_eq]
      have htrunc : sumUpTo N (fun m => if m ∣ q then (if p = 2 then -1 else signInt (s - 1)) * mobius m else 0) =
                    sumUpTo q (fun m => if m ∣ q then (if p = 2 then -1 else signInt (s - 1)) * mobius m else 0) := by
        have hsub : q + (N - q) = N := by omega
        have hsp := sumUpTo_add_split q (N - q) (fun m => if m ∣ q then (if p = 2 then -1 else signInt (s - 1)) * mobius m else 0)
        rw [hsub] at hsp; rw [hsp]
        have h0 : sumUpTo (N - q) (fun i => if (q + i) ∣ q then (if p = 2 then -1 else signInt (s - 1)) * mobius (q + i) else 0) = 0 := by
          apply sumUpTo_eq_zero; intro i hi1 _
          rw [my_if_neg (fun hd => by have := Nat.le_of_dvd hq_pos hd; omega)]
        rw [h0, Int.add_zero]
      rw [htrunc]
      have hpull : ∀ (c : Int) (M : Nat) (f : Nat → Int),
          sumUpTo M (fun m => c * f m) = c * sumUpTo M f := by
        intro c M f
        induction M with
        | zero => simp [sumUpTo]
        | succ k ihk => simp only [sumUpTo, ihk, Int.mul_add]
      have hfac : sumUpTo q (fun m => if m ∣ q then (if p = 2 then -1 else signInt (s - 1)) * mobius m else 0) =
                  (if p = 2 then -1 else signInt (s - 1)) * sumUpTo q (fun m => if m ∣ q then mobius m else 0) := by
        rw [← hpull]
        apply sumUpTo_congr; intro m _ _
        by_cases hmq : m ∣ q
        · rw [my_if_pos hmq, my_if_pos hmq]
        · rw [my_if_neg hmq, my_if_neg hmq, Int.mul_zero]
      rw [hfac, sum_mobius_divisors q hq_pos]
      have hq1_iff : q = 1 ↔ stripPart p hp.1 n = s := by
        constructor
        · intro h1; rw [hq, h1, Nat.mul_one]
        · intro hus
          exact Nat.eq_of_mul_eq_mul_left hs (by rw [← hq, hus, Nat.mul_one])
      by_cases hq1 : q = 1
      · rw [my_if_pos hq1, my_if_pos (hq1_iff.mp hq1), Int.mul_one]
      · rw [my_if_neg hq1, my_if_neg (fun h => hq1 (hq1_iff.mpr h)), Int.mul_zero]
    · have hne : stripPart p hp.1 n ≠ s := fun h => hsu (by rw [h]; exact Nat.dvd_refl s)
      rw [my_if_neg hne]
      apply sumUpTo_eq_zero; intro m _ _
      rw [my_if_neg]
      intro ⟨hndm, _, hmsn⟩
      exact hsu (Nat.dvd_trans (Nat.dvd_mul_left s m) ((hms_dvd_iff m hndm).mp hmsn))
  unfold H_pairs_for_s
  change FPS.sumList ((if p = 2 then (FPS.expMono (Q.mk 2 s hs) s, fun k => if k = s then Q.mk 2 s hs * Q.ofNat s else 0) :: (List.range N).filterMap fbin else (List.range N).filterMap fbin).map Prod.snd) n = _
  by_cases hp2 : p = 2
  · rw [my_if_pos hp2, my_if_pos hp2]
    simp only [List.map_cons, FPS.sumList, FPS.add]
    rw [hbinom_eval N, hsum_val]
    congr 1
    · by_cases hns : n = s
      · rw [my_if_pos hns, my_if_pos hns, Q.mul_comm, Q.mk_mul_ofNat_cancel]; rfl
      · rw [my_if_neg hns, my_if_neg hns]
    · by_cases hus : stripPart p hp.1 n = s
      · rw [my_if_pos hus, my_if_pos hus, my_if_pos hp2]; rfl
      · rw [my_if_neg hus, my_if_neg hus]; rfl
  · rw [my_if_neg hp2, my_if_neg hp2]
    rw [hbinom_eval N, hsum_val]
    by_cases hus : stripPart p hp.1 n = s
    · rw [my_if_pos hus, my_if_pos hus, my_if_neg hp2]
    · rw [my_if_neg hus, my_if_neg hus]; rfl

/-- Evaluate the logarithmic derivative of R_pairs_for_s at 1 ≤ n ≤ N. -/
theorem sumList_R_pairs_for_s {p b s N n : Nat} (hp : IsPrime p) (hs : s > 0)
    (hnds : ¬ (p ∣ s)) (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    FPS.sumList ((R_pairs_for_s p b s N hp.1 hs).map Prod.snd) n =
    if stripPart p hp.1 n = s ∧ padicVal p hp.1 n ≥ b + 1 ∧ ¬ (s = 1 ∧ padicVal p hp.1 n = b + 1) then
      if p = 2 then (1 : Q) else -Q.ofInt (signInt (s - 1))
    else 0 := by
  have hp0 : p > 0 := by have := hp.1; omega
  have hspec := padicVal_spec hp.1 (by omega : n > 0)
  let fR : Nat → Option (FPS × FPS) := fun j =>
    if j ≥ b + 1 ∧ p ^ j * s ≤ N ∧ ¬ (s = 1 ∧ j = b + 1) then
      let coeff_num : Int := if p = 2 then 1 else -signInt (s - 1)
      let c := Q.mk coeff_num (s * p ^ j) (Nat.mul_pos hs (Nat.pow_pos hp0))
      some (FPS.expMono c (p ^ j * s),
            fun k => if k = p ^ j * s then c * Q.ofNat (p ^ j * s) else 0)
    else none
  have hgen : ∀ (M : Nat),
      FPS.sumList (((List.range M).filterMap fR).map Prod.snd) n =
      if stripPart p hp.1 n = s ∧ padicVal p hp.1 n < M ∧ padicVal p hp.1 n ≥ b + 1 ∧
         ¬ (s = 1 ∧ padicVal p hp.1 n = b + 1) then
        if p = 2 then (1 : Q) else -Q.ofInt (signInt (s - 1))
      else 0 := by
    intro M
    induction M with
    | zero =>
      rw [List.range_zero, my_if_neg (fun h => by have := h.2.1; omega)]; rfl
    | succ M' ih =>
      rw [sumList_filterMap_range_succ, ih]
      have huniq : n = p ^ M' * s ↔ stripPart p hp.1 n = s ∧ padicVal p hp.1 n = M' := by
        constructor
        · intro heq
          have hv : padicVal p hp.1 n = M' := padicVal_eq_of_eq hp heq hs hnds
          have hst : stripPart p hp.1 n = s := by
            apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp0 : p ^ M' > 0)
            have h1 : p ^ padicVal p hp.1 n * stripPart p hp.1 n = p ^ M' * s := hspec.1.symm.trans heq
            rw [hv] at h1; exact h1
          exact ⟨hst, hv⟩
        · rintro ⟨hst, hv⟩
          rw [hspec.1, hst, hv]
      dsimp only [fR]
      by_cases hmatch : stripPart p hp.1 n = s ∧ padicVal p hp.1 n = M'
      · have hneq : n = p ^ M' * s := huniq.mpr hmatch
        rw [my_if_neg (fun h => by have := h.2.1; omega), Q.zero_add]
        have hleN : p ^ M' * s ≤ N := by rw [← hneq]; exact hnN
        by_cases hcond : M' ≥ b + 1 ∧ ¬ (s = 1 ∧ M' = b + 1)
        · rw [my_if_pos ⟨hcond.1, hleN, hcond.2⟩]
          dsimp only
          have hrhs : stripPart p hp.1 n = s ∧ padicVal p hp.1 n < M' + 1 ∧ padicVal p hp.1 n ≥ b + 1 ∧ ¬ (s = 1 ∧ padicVal p hp.1 n = b + 1) :=
            ⟨hmatch.1, by omega, by omega, by rw [hmatch.2]; exact hcond.2⟩
          rw [my_if_pos hneq, my_if_pos hrhs]
          rw [Nat.mul_comm (p ^ M') s, Q.mul_comm, Q.mk_mul_ofNat_cancel]
          by_cases hp2 : p = 2
          · rw [my_if_pos hp2, my_if_pos hp2]; rfl
          · rw [my_if_neg hp2, my_if_neg hp2, Q.ofInt_neg]
        · have h1 : ¬ (M' ≥ b + 1 ∧ p ^ M' * s ≤ N ∧ ¬ (s = 1 ∧ M' = b + 1)) := fun h => hcond ⟨h.1, h.2.2⟩
          have h2 : ¬ (stripPart p hp.1 n = s ∧ padicVal p hp.1 n < M' + 1 ∧ padicVal p hp.1 n ≥ b + 1 ∧ ¬ (s = 1 ∧ padicVal p hp.1 n = b + 1)) :=
            fun h => hcond ⟨by omega, by rw [← hmatch.2]; exact h.2.2.2⟩
          rw [my_if_neg h1, my_if_neg h2]
      · have hne : n ≠ p ^ M' * s := fun h => hmatch (huniq.mp h)
        have hadd0 : (if stripPart p hp.1 n = s ∧ padicVal p hp.1 n < M' ∧ padicVal p hp.1 n ≥ b + 1 ∧ ¬ (s = 1 ∧ padicVal p hp.1 n = b + 1) then
            if p = 2 then (1 : Q) else -Q.ofInt (signInt (s - 1)) else 0) +
            (match fR M' with | none => (0 : Q) | some x => x.2 n) =
            (if stripPart p hp.1 n = s ∧ padicVal p hp.1 n < M' ∧ padicVal p hp.1 n ≥ b + 1 ∧ ¬ (s = 1 ∧ padicVal p hp.1 n = b + 1) then
            if p = 2 then (1 : Q) else -Q.ofInt (signInt (s - 1)) else 0) := by
          dsimp only [fR]
          by_cases hc : M' ≥ b + 1 ∧ p ^ M' * s ≤ N ∧ ¬ (s = 1 ∧ M' = b + 1)
          · rw [my_if_pos hc]; dsimp only; rw [my_if_neg hne, Q.add_zero]
          · rw [my_if_neg hc]; dsimp only; rw [Q.add_zero]
        dsimp only [fR] at hadd0
        rw [hadd0]
        have hiff : (stripPart p hp.1 n = s ∧ padicVal p hp.1 n < M' ∧ padicVal p hp.1 n ≥ b + 1 ∧ ¬ (s = 1 ∧ padicVal p hp.1 n = b + 1)) ↔
                    (stripPart p hp.1 n = s ∧ padicVal p hp.1 n < M' + 1 ∧ padicVal p hp.1 n ≥ b + 1 ∧ ¬ (s = 1 ∧ padicVal p hp.1 n = b + 1)) := by
          constructor
          · rintro ⟨a, b1, c1, d1⟩; exact ⟨a, by omega, c1, d1⟩
          · rintro ⟨a, b1, c1, d1⟩
            have hneM : padicVal p hp.1 n ≠ M' := fun h => hmatch ⟨a, h⟩
            exact ⟨a, by omega, c1, d1⟩
        by_cases hcond : stripPart p hp.1 n = s ∧ padicVal p hp.1 n < M' ∧ padicVal p hp.1 n ≥ b + 1 ∧ ¬ (s = 1 ∧ padicVal p hp.1 n = b + 1)
        · rw [my_if_pos hcond, my_if_pos (hiff.mp hcond)]
        · rw [my_if_neg hcond, my_if_neg (fun h => hcond (hiff.mpr h))]
  unfold R_pairs_for_s
  change FPS.sumList (((List.range (N + 1)).filterMap fR).map Prod.snd) n = _
  rw [hgen (N + 1)]
  have hv_lt : padicVal p hp.1 n < N + 1 := by
    have hpow_le : p ^ padicVal p hp.1 n ≤ n :=
      Nat.le_of_dvd (by omega) (pow_padicVal_dvd hp.1 (by omega : n > 0))
    have hpow_gt : ∀ e : Nat, e < p ^ e := by
      intro e
      induction e with
      | zero => simp
      | succ k ihk =>
        rw [Nat.pow_succ]
        have : (k + 1) * 2 ≤ p ^ k * p := Nat.mul_le_mul ihk hp.1
        omega
    have := hpow_gt (padicVal p hp.1 n)
    omega
  by_cases hcond : stripPart p hp.1 n = s ∧ padicVal p hp.1 n ≥ b + 1 ∧ ¬ (s = 1 ∧ padicVal p hp.1 n = b + 1)
  · rw [my_if_pos ⟨hcond.1, hv_lt, hcond.2.1, hcond.2.2⟩, my_if_pos hcond]
  · rw [my_if_neg (fun h => hcond ⟨h.1, h.2.2.1, h.2.2.2⟩), my_if_neg hcond]

/-- Collect H_pairs across all divisors s of r (using 1 ≤ s ≤ r). -/
def H_pairs_all (p r N : Nat) : List (FPS × FPS) :=
  (List.range r).flatMap (fun s0 =>
    let s := s0 + 1
    if s ∣ r then H_pairs_for_s p s N (Nat.succ_pos s0) else [])

/-- Collect R_pairs across all divisors s of r (using 1 ≤ s ≤ r). -/
def R_pairs_all (p b r N : Nat) (hp : p ≥ 2) : List (FPS × FPS) :=
  (List.range r).flatMap (fun s0 =>
    let s := s0 + 1
    if s ∣ r then R_pairs_for_s p b s N hp (Nat.succ_pos s0) else [])

theorem sumList_H_pairs_all {p r N n : Nat} (hp : IsPrime p) (hr : r > 0)
    (hndr : ¬ (p ∣ r)) (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    FPS.sumList ((H_pairs_all p r N).map Prod.snd) n =
    if stripPart p hp.1 n ∣ r then
      if p = 2 then
        (if padicVal p hp.1 n = 0 then (1 : Q) else (-1 : Q))
      else Q.ofInt (signInt (stripPart p hp.1 n - 1))
    else 0 := by
  have hspec := padicVal_spec hp.1 (by omega : n > 0)
  have hu_pos : stripPart p hp.1 n > 0 := hspec.2.1
  let fH : Nat → List (FPS × FPS) := fun s0 =>
    if (s0 + 1) ∣ r then H_pairs_for_s p (s0 + 1) N (Nat.succ_pos s0) else []
  have hgen : ∀ M : Nat, M ≤ r →
      FPS.sumList (((List.range M).flatMap fH).map Prod.snd) n =
      (if p = 2 ∧ n ≤ M ∧ n ∣ r then (2 : Q) else 0) +
      (if stripPart p hp.1 n ≤ M ∧ stripPart p hp.1 n ∣ r then
        (if p = 2 then (-1 : Q) else Q.ofInt (signInt (stripPart p hp.1 n - 1)))
      else 0) := by
    intro M hMr
    induction M with
    | zero =>
      rw [List.range_zero, my_if_neg (fun h => by have := h.2.1; omega),
          my_if_neg (fun h => by have := h.1; omega), Q.add_zero]
      rfl
    | succ M' ih =>
      rw [sumList_flatMap_range_succ, ih (by omega)]
      dsimp only [fH]
      by_cases hdvd : (M' + 1) ∣ r
      · rw [my_if_pos hdvd]
        have hnds : ¬ (p ∣ (M' + 1)) := fun h => hndr (Nat.dvd_trans h hdvd)
        rw [sumList_H_pairs_for_s hp (Nat.succ_pos M') hnds hn1 hnN]
        simp only [Nat.succ_eq_add_one]
        by_cases hp2 : p = 2
        · rw [my_if_pos hp2, my_if_pos hp2]
          have hA : (if p = 2 ∧ n ≤ M' ∧ n ∣ r then (2 : Q) else 0) + (if n = M' + 1 then (2 : Q) else 0) =
                    (if p = 2 ∧ n ≤ M' + 1 ∧ n ∣ r then (2 : Q) else 0) := by
            by_cases hnM : n = M' + 1
            · have h1 : ¬ (p = 2 ∧ n ≤ M' ∧ n ∣ r) := fun h => by omega
              have h2 : p = 2 ∧ n ≤ M' + 1 ∧ n ∣ r := ⟨hp2, by omega, hnM ▸ hdvd⟩
              rw [my_if_neg h1, my_if_pos hnM, my_if_pos h2, Q.zero_add]
            · rw [my_if_neg hnM, Q.add_zero]
              by_cases h1 : p = 2 ∧ n ≤ M' ∧ n ∣ r
              · have h2 : p = 2 ∧ n ≤ M' + 1 ∧ n ∣ r := ⟨h1.1, by omega, h1.2.2⟩
                rw [my_if_pos h1, my_if_pos h2]
              · have h2 : ¬ (p = 2 ∧ n ≤ M' + 1 ∧ n ∣ r) := fun h => h1 ⟨h.1, by omega, h.2.2⟩
                rw [my_if_neg h1, my_if_neg h2]
          have hB : (if stripPart p hp.1 n ≤ M' ∧ stripPart p hp.1 n ∣ r then (-1 : Q) else 0) +
                    (if stripPart p hp.1 n = M' + 1 then (-1 : Q) else 0) =
                    (if stripPart p hp.1 n ≤ M' + 1 ∧ stripPart p hp.1 n ∣ r then (-1 : Q) else 0) := by
            by_cases huM : stripPart p hp.1 n = M' + 1
            · have h1 : ¬ (stripPart p hp.1 n ≤ M' ∧ stripPart p hp.1 n ∣ r) := fun h => by omega
              have h2 : stripPart p hp.1 n ≤ M' + 1 ∧ stripPart p hp.1 n ∣ r := ⟨by omega, huM ▸ hdvd⟩
              rw [my_if_neg h1, my_if_pos huM, my_if_pos h2, Q.zero_add]
            · rw [my_if_neg huM, Q.add_zero]
              by_cases h1 : stripPart p hp.1 n ≤ M' ∧ stripPart p hp.1 n ∣ r
              · have h2 : stripPart p hp.1 n ≤ M' + 1 ∧ stripPart p hp.1 n ∣ r := ⟨by omega, h1.2⟩
                rw [my_if_pos h1, my_if_pos h2]
              · have h2 : ¬ (stripPart p hp.1 n ≤ M' + 1 ∧ stripPart p hp.1 n ∣ r) := fun h => h1 ⟨by omega, h.2⟩
                rw [my_if_neg h1, my_if_neg h2]
          rw [← hA, ← hB]
          calc ((if p = 2 ∧ n ≤ M' ∧ n ∣ r then (2 : Q) else 0) +
                (if stripPart p hp.1 n ≤ M' ∧ stripPart p hp.1 n ∣ r then (-1 : Q) else 0)) +
               ((if n = M' + 1 then (2 : Q) else 0) + (if stripPart p hp.1 n = M' + 1 then (-1 : Q) else 0))
              = (if p = 2 ∧ n ≤ M' ∧ n ∣ r then (2 : Q) else 0) +
                ((if stripPart p hp.1 n ≤ M' ∧ stripPart p hp.1 n ∣ r then (-1 : Q) else 0) +
                ((if n = M' + 1 then (2 : Q) else 0) + (if stripPart p hp.1 n = M' + 1 then (-1 : Q) else 0))) := Q.add_assoc _ _ _
            _ = (if p = 2 ∧ n ≤ M' ∧ n ∣ r then (2 : Q) else 0) +
                ((if n = M' + 1 then (2 : Q) else 0) +
                ((if stripPart p hp.1 n ≤ M' ∧ stripPart p hp.1 n ∣ r then (-1 : Q) else 0) +
                 (if stripPart p hp.1 n = M' + 1 then (-1 : Q) else 0))) := by
                   congr 1; rw [← Q.add_assoc, Q.add_comm _ (if n = M' + 1 then (2 : Q) else 0), Q.add_assoc]
            _ = ((if p = 2 ∧ n ≤ M' ∧ n ∣ r then (2 : Q) else 0) + (if n = M' + 1 then (2 : Q) else 0)) +
                ((if stripPart p hp.1 n ≤ M' ∧ stripPart p hp.1 n ∣ r then (-1 : Q) else 0) +
                 (if stripPart p hp.1 n = M' + 1 then (-1 : Q) else 0)) := (Q.add_assoc _ _ _).symm
        · have hnp1 : ¬ (p = 2 ∧ n ≤ M' ∧ n ∣ r) := fun h => hp2 h.1
          have hnp2 : ¬ (p = 2 ∧ n ≤ M' + 1 ∧ n ∣ r) := fun h => hp2 h.1
          rw [my_if_neg hp2, my_if_neg hp2, my_if_neg hnp1, my_if_neg hnp2, Q.zero_add, Q.zero_add]
          by_cases huM : stripPart p hp.1 n = M' + 1
          · have h1 : ¬ (stripPart p hp.1 n ≤ M' ∧ stripPart p hp.1 n ∣ r) := fun h => by omega
            have h2 : stripPart p hp.1 n ≤ M' + 1 ∧ stripPart p hp.1 n ∣ r := ⟨by omega, huM ▸ hdvd⟩
            rw [my_if_neg h1, my_if_pos huM, my_if_pos h2, huM, Q.zero_add]
          · rw [my_if_neg huM, Q.add_zero]
            by_cases h1 : stripPart p hp.1 n ≤ M' ∧ stripPart p hp.1 n ∣ r
            · have h2 : stripPart p hp.1 n ≤ M' + 1 ∧ stripPart p hp.1 n ∣ r := ⟨by omega, h1.2⟩
              rw [my_if_pos h1, my_if_pos h2]
            · have h2 : ¬ (stripPart p hp.1 n ≤ M' + 1 ∧ stripPart p hp.1 n ∣ r) := fun h => h1 ⟨by omega, h.2⟩
              rw [my_if_neg h1, my_if_neg h2]
      · rw [my_if_neg hdvd]
        change _ + 0 = _
        rw [Q.add_zero]
        congr 1
        · by_cases h1 : p = 2 ∧ n ≤ M' ∧ n ∣ r
          · have h2 : p = 2 ∧ n ≤ M' + 1 ∧ n ∣ r := ⟨h1.1, by omega, h1.2.2⟩
            rw [my_if_pos h1, my_if_pos h2]
          · have h2 : ¬ (p = 2 ∧ n ≤ M' + 1 ∧ n ∣ r) := by
              intro ⟨a, b1, c1⟩; have hne : n ≠ M' + 1 := fun heq => hdvd (heq ▸ c1); exact h1 ⟨a, by omega, c1⟩
            rw [my_if_neg h1, my_if_neg h2]
        · by_cases h1 : stripPart p hp.1 n ≤ M' ∧ stripPart p hp.1 n ∣ r
          · have h2 : stripPart p hp.1 n ≤ M' + 1 ∧ stripPart p hp.1 n ∣ r := ⟨by omega, h1.2⟩
            rw [my_if_pos h1, my_if_pos h2]
          · have h2 : ¬ (stripPart p hp.1 n ≤ M' + 1 ∧ stripPart p hp.1 n ∣ r) := by
              intro ⟨b1, c1⟩; have hne : stripPart p hp.1 n ≠ M' + 1 := fun heq => hdvd (heq ▸ c1); exact h1 ⟨by omega, c1⟩
            rw [my_if_neg h1, my_if_neg h2]
  unfold H_pairs_all
  change FPS.sumList (((List.range r).flatMap fH).map Prod.snd) n = _
  rw [hgen r (Nat.le_refl r)]
  by_cases hur : stripPart p hp.1 n ∣ r
  · have hule : stripPart p hp.1 n ≤ r := Nat.le_of_dvd hr hur
    have hur2 : stripPart p hp.1 n ≤ r ∧ stripPart p hp.1 n ∣ r := ⟨hule, hur⟩
    rw [my_if_pos hur, my_if_pos hur2]
    by_cases hp2 : p = 2
    · rw [my_if_pos hp2, my_if_pos hp2]
      by_cases hv0 : padicVal p hp.1 n = 0
      · have hnu : n = stripPart p hp.1 n := by
          conv => lhs; rw [hspec.1, hv0, Nat.pow_zero, Nat.one_mul]
        have hnr : n ∣ r := by rw [hnu]; exact hur
        have hnle : n ≤ r := Nat.le_of_dvd hr hnr
        have h2nr : p = 2 ∧ n ≤ r ∧ n ∣ r := ⟨hp2, hnle, hnr⟩
        rw [my_if_pos h2nr, my_if_pos hv0]
        apply Q.mk_eq; decide
      · have hnr : ¬ (n ∣ r) := by
          intro hnr
          have hpn : p ∣ n := by
            have h1 : p ^ 1 ∣ n := (pow_dvd_iff_le_padicVal hp (by omega)).mpr (by omega)
            simpa using h1
          exact hndr (Nat.dvd_trans hpn hnr)
        have h2nr : ¬ (p = 2 ∧ n ≤ r ∧ n ∣ r) := fun h => hnr h.2.2
        rw [my_if_neg h2nr, my_if_neg hv0, Q.zero_add]
    · have h2nr : ¬ (p = 2 ∧ n ≤ r ∧ n ∣ r) := fun h => hp2 h.1
      rw [my_if_neg hp2, my_if_neg hp2, my_if_neg h2nr, Q.zero_add]
  · have hnr : ¬ (n ∣ r) := by
      intro hnr
      have hun : stripPart p hp.1 n ∣ n := ⟨p ^ padicVal p hp.1 n, by rw [Nat.mul_comm, ← hspec.1]⟩
      exact hur (Nat.dvd_trans hun hnr)
    have h2nr : ¬ (p = 2 ∧ n ≤ r ∧ n ∣ r) := fun h => hnr h.2.2
    have hur2 : ¬ (stripPart p hp.1 n ≤ r ∧ stripPart p hp.1 n ∣ r) := fun h => hur h.2
    rw [my_if_neg hur, my_if_neg h2nr, my_if_neg hur2, Q.add_zero]

theorem sumList_R_pairs_all {p b r N n : Nat} (hp : IsPrime p) (hr : r > 0)
    (hndr : ¬ (p ∣ r)) (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    FPS.sumList ((R_pairs_all p b r N hp.1).map Prod.snd) n =
    if stripPart p hp.1 n ∣ r ∧ padicVal p hp.1 n ≥ b + 1 ∧
       ¬ (stripPart p hp.1 n = 1 ∧ padicVal p hp.1 n = b + 1) then
      if p = 2 then (1 : Q) else -Q.ofInt (signInt (stripPart p hp.1 n - 1))
    else 0 := by
  have hspec := padicVal_spec hp.1 (by omega : n > 0)
  have hu_pos : stripPart p hp.1 n > 0 := hspec.2.1
  let fR : Nat → List (FPS × FPS) := fun s0 =>
    if (s0 + 1) ∣ r then R_pairs_for_s p b (s0 + 1) N hp.1 (Nat.succ_pos s0) else []
  have hgen : ∀ M : Nat, M ≤ r →
      FPS.sumList (((List.range M).flatMap fR).map Prod.snd) n =
      if stripPart p hp.1 n ≤ M ∧ stripPart p hp.1 n ∣ r ∧ padicVal p hp.1 n ≥ b + 1 ∧
         ¬ (stripPart p hp.1 n = 1 ∧ padicVal p hp.1 n = b + 1) then
        if p = 2 then (1 : Q) else -Q.ofInt (signInt (stripPart p hp.1 n - 1))
      else 0 := by
    intro M hMr
    induction M with
    | zero =>
      rw [List.range_zero, my_if_neg (fun h => by have := h.1; omega)]; rfl
    | succ M' ih =>
      rw [sumList_flatMap_range_succ, ih (by omega)]
      dsimp only [fR]
      by_cases hdvd : (M' + 1) ∣ r
      · rw [my_if_pos hdvd]
        have hnds : ¬ (p ∣ (M' + 1)) := fun h => hndr (Nat.dvd_trans h hdvd)
        rw [sumList_R_pairs_for_s hp (Nat.succ_pos M') hnds hn1 hnN]
        by_cases huM : stripPart p hp.1 n = M' + 1
        · rw [my_if_neg (fun h => by omega), Q.zero_add]
          by_cases htail : padicVal p hp.1 n ≥ b + 1 ∧ ¬ (stripPart p hp.1 n = 1 ∧ padicVal p hp.1 n = b + 1)
          · have hA : stripPart p hp.1 n = M' + 1 ∧ padicVal p hp.1 n ≥ b + 1 ∧ ¬ (M' + 1 = 1 ∧ padicVal p hp.1 n = b + 1) :=
              ⟨huM, htail.1, by rw [← huM]; exact htail.2⟩
            have hB : stripPart p hp.1 n ≤ M' + 1 ∧ stripPart p hp.1 n ∣ r ∧ padicVal p hp.1 n ≥ b + 1 ∧ ¬ (stripPart p hp.1 n = 1 ∧ padicVal p hp.1 n = b + 1) :=
              ⟨by omega, huM ▸ hdvd, htail.1, htail.2⟩
            rw [my_if_pos hA, my_if_pos hB, huM]
          · have hA : ¬ (stripPart p hp.1 n = M' + 1 ∧ padicVal p hp.1 n ≥ b + 1 ∧ ¬ (M' + 1 = 1 ∧ padicVal p hp.1 n = b + 1)) :=
              fun h => htail ⟨h.2.1, by rw [huM]; exact h.2.2⟩
            have hB : ¬ (stripPart p hp.1 n ≤ M' + 1 ∧ stripPart p hp.1 n ∣ r ∧ padicVal p hp.1 n ≥ b + 1 ∧ ¬ (stripPart p hp.1 n = 1 ∧ padicVal p hp.1 n = b + 1)) :=
              fun h => htail ⟨h.2.2.1, h.2.2.2⟩
            rw [my_if_neg hA, my_if_neg hB]
        · simp only [Nat.succ_eq_add_one]
          have hneg_sec : ¬ (stripPart p hp.1 n = M' + 1 ∧ padicVal p hp.1 n ≥ b + 1 ∧ ¬ (M' + 1 = 1 ∧ padicVal p hp.1 n = b + 1)) :=
            fun h => huM h.1
          rw [my_if_neg hneg_sec, Q.add_zero]
          by_cases h1 : stripPart p hp.1 n ≤ M' ∧ stripPart p hp.1 n ∣ r ∧ padicVal p hp.1 n ≥ b + 1 ∧
                        ¬ (stripPart p hp.1 n = 1 ∧ padicVal p hp.1 n = b + 1)
          · have h2 : stripPart p hp.1 n ≤ M' + 1 ∧ stripPart p hp.1 n ∣ r ∧ padicVal p hp.1 n ≥ b + 1 ∧ ¬ (stripPart p hp.1 n = 1 ∧ padicVal p hp.1 n = b + 1) :=
              ⟨by omega, h1.2.1, h1.2.2.1, h1.2.2.2⟩
            rw [my_if_pos h1, my_if_pos h2]
          · have h2 : ¬ (stripPart p hp.1 n ≤ M' + 1 ∧ stripPart p hp.1 n ∣ r ∧ padicVal p hp.1 n ≥ b + 1 ∧ ¬ (stripPart p hp.1 n = 1 ∧ padicVal p hp.1 n = b + 1)) :=
              fun h => h1 ⟨by omega, h.2.1, h.2.2.1, h.2.2.2⟩
            rw [my_if_neg h1, my_if_neg h2]
      · rw [my_if_neg hdvd]
        change _ + 0 = _
        rw [Q.add_zero]
        by_cases h1 : stripPart p hp.1 n ≤ M' ∧ stripPart p hp.1 n ∣ r ∧ padicVal p hp.1 n ≥ b + 1 ∧
                      ¬ (stripPart p hp.1 n = 1 ∧ padicVal p hp.1 n = b + 1)
        · have h2 : stripPart p hp.1 n ≤ M' + 1 ∧ stripPart p hp.1 n ∣ r ∧ padicVal p hp.1 n ≥ b + 1 ∧ ¬ (stripPart p hp.1 n = 1 ∧ padicVal p hp.1 n = b + 1) :=
            ⟨by omega, h1.2.1, h1.2.2.1, h1.2.2.2⟩
          rw [my_if_pos h1, my_if_pos h2]
        · have h2 : ¬ (stripPart p hp.1 n ≤ M' + 1 ∧ stripPart p hp.1 n ∣ r ∧ padicVal p hp.1 n ≥ b + 1 ∧ ¬ (stripPart p hp.1 n = 1 ∧ padicVal p hp.1 n = b + 1)) := by
            intro ⟨a, b1, c1, d1⟩; have hne : stripPart p hp.1 n ≠ M' + 1 := fun heq => hdvd (heq ▸ b1); exact h1 ⟨by omega, b1, c1, d1⟩
          rw [my_if_neg h1, my_if_neg h2]
  unfold R_pairs_all
  change FPS.sumList (((List.range r).flatMap fR).map Prod.snd) n = _
  rw [hgen r (Nat.le_refl r)]
  by_cases hur : stripPart p hp.1 n ∣ r
  · have hule : stripPart p hp.1 n ≤ r := Nat.le_of_dvd hr hur
    by_cases htail : padicVal p hp.1 n ≥ b + 1 ∧ ¬ (stripPart p hp.1 n = 1 ∧ padicVal p hp.1 n = b + 1)
    · have hA : stripPart p hp.1 n ≤ r ∧ stripPart p hp.1 n ∣ r ∧ padicVal p hp.1 n ≥ b + 1 ∧ ¬ (stripPart p hp.1 n = 1 ∧ padicVal p hp.1 n = b + 1) :=
        ⟨hule, hur, htail.1, htail.2⟩
      have hB : stripPart p hp.1 n ∣ r ∧ padicVal p hp.1 n ≥ b + 1 ∧ ¬ (stripPart p hp.1 n = 1 ∧ padicVal p hp.1 n = b + 1) :=
        ⟨hur, htail.1, htail.2⟩
      rw [my_if_pos hA, my_if_pos hB]
    · have hA : ¬ (stripPart p hp.1 n ≤ r ∧ stripPart p hp.1 n ∣ r ∧ padicVal p hp.1 n ≥ b + 1 ∧ ¬ (stripPart p hp.1 n = 1 ∧ padicVal p hp.1 n = b + 1)) :=
        fun h => htail ⟨h.2.2.1, h.2.2.2⟩
      have hB : ¬ (stripPart p hp.1 n ∣ r ∧ padicVal p hp.1 n ≥ b + 1 ∧ ¬ (stripPart p hp.1 n = 1 ∧ padicVal p hp.1 n = b + 1)) :=
        fun h => htail ⟨h.2.1, h.2.2⟩
      rw [my_if_neg hA, my_if_neg hB]
  · have hA : ¬ (stripPart p hp.1 n ≤ r ∧ stripPart p hp.1 n ∣ r ∧ padicVal p hp.1 n ≥ b + 1 ∧ ¬ (stripPart p hp.1 n = 1 ∧ padicVal p hp.1 n = b + 1)) :=
      fun h => hur h.2.1
    have hB : ¬ (stripPart p hp.1 n ∣ r ∧ padicVal p hp.1 n ≥ b + 1 ∧ ¬ (stripPart p hp.1 n = 1 ∧ padicVal p hp.1 n = b + 1)) :=
      fun h => hur h.1
    rw [my_if_neg hA, my_if_neg hB]

/-! ### 4. Master p-adic Theorem and Resolution of Rivera's Conjecture 1.4 -/

def epsP (p : Nat) : Int := if p = 2 then 1 else -1

/-- Exact p-adic Valuation & Congruence Theorem for T_k(c):
    For any prime p, even k ≥ 2, b = v_p(k), Qv = p^(b+1), and any c = m * Qv + rem (rem < Qv):
      (1) Qv^m * m! * (T_k(c) / c!) is p-integral;
      (2) If rem = 0 or rem = 1, then Qv^m * m! * (T_k(c) / c!) ≡ (epsP p)^m (mod p). -/
theorem master_padic_theorem {p k : Nat} (hp : IsPrime p) (hk_pos : k > 0) (hk_even : 2 ∣ k)
    (c : Nat) :
    let b := padicVal p hp.1 k
    let Qv := p ^ (b + 1)
    let m := c / Qv
    let rem := c % Qv
    Q.IsPInt p (Q.ofNat (Qv ^ m * fact m) * F_k k c) ∧
    (rem = 0 ∨ rem = 1 →
      Q.ModP p (Q.ofNat (Qv ^ m * fact m) * F_k k c) (Q.ofInt ((epsP p) ^ m))) := by
  intro b Qv m rem
  have hp0 : p > 0 := by have := hp.1; omega
  have hQv_pos : Qv > 0 := Nat.pow_pos hp0
  have hkspec := padicVal_spec hp.1 hk_pos
  let r := stripPart p hp.1 k
  have hr_pos : r > 0 := hkspec.2.1
  have hndr : ¬ (p ∣ r) := hkspec.2.2
  have hb2 : p = 2 → b ≥ 1 := by
    intro hp2
    have h2 : 2 ^ 1 ∣ k := by simpa using hk_even
    have hv := (pow_dvd_iff_le_padicVal isPrime_two hk_pos).mp h2
    subst hp2; exact hv
  let N := c + 1
  let H_list := H_pairs_all p r N
  let R_list := R_pairs_all p b r N hp.1
  let H_N := FPS.prodList (H_list.map Prod.fst)
  let R_N := FPS.prodList (R_list.map Prod.fst)
  let g_H := FPS.sumList (H_list.map Prod.snd)
  let g_R := FPS.sumList (R_list.map Prod.snd)
  let c_lead := Q.mk (epsP p) Qv hQv_pos
  let E_lead := FPS.expMono c_lead Qv
  let g_E : FPS := fun n => if n = Qv then c_lead * Q.ofNat Qv else 0
  -- 1. HasLogDerivUpTo N for H_N, E_lead, R_N
  have hH_ld : FPS.HasLogDerivUpTo N H_N g_H := by
    apply FPS.prodList_hasLogDeriv N H_list
    intro pair hmem
    unfold H_list H_pairs_all at hmem
    rw [List.mem_flatMap] at hmem
    rcases hmem with ⟨s0, _, hs_mem⟩
    dsimp only at hs_mem
    split at hs_mem
    · unfold H_pairs_for_s at hs_mem
      split at hs_mem
      · rcases List.mem_cons.mp hs_mem with rfl | hbin
        · exact FPS.expMono_hasLogDeriv _ _ (Nat.succ_pos s0) N
        · rw [List.mem_filterMap] at hbin
          rcases hbin with ⟨m0, _, hm_eq⟩
          dsimp only at hm_eq
          split at hm_eq
          · cases hm_eq
            exact FPS.binomSeries_hasLogDeriv _ _ (Nat.mul_pos (Nat.succ_pos m0) (Nat.succ_pos s0)) N
          · cases hm_eq
      · rw [List.mem_filterMap] at hs_mem
        rcases hs_mem with ⟨m0, _, hm_eq⟩
        dsimp only at hm_eq
        split at hm_eq
        · cases hm_eq
          exact FPS.binomSeries_hasLogDeriv _ _ (Nat.mul_pos (Nat.succ_pos m0) (Nat.succ_pos s0)) N
        · cases hm_eq
    · cases hs_mem
  have hE_ld : FPS.HasLogDerivUpTo N E_lead g_E :=
    FPS.expMono_hasLogDeriv c_lead Qv hQv_pos N
  have hR_ld : FPS.HasLogDerivUpTo N R_N g_R := by
    apply FPS.prodList_hasLogDeriv N R_list
    intro pair hmem
    unfold R_list R_pairs_all at hmem
    rw [List.mem_flatMap] at hmem
    rcases hmem with ⟨s0, _, hs_mem⟩
    dsimp only at hs_mem
    split at hs_mem
    · unfold R_pairs_for_s at hs_mem
      rw [List.mem_filterMap] at hs_mem
      rcases hs_mem with ⟨j, _, hj_eq⟩
      dsimp only at hj_eq
      split at hj_eq
      · cases hj_eq
        exact FPS.expMono_hasLogDeriv _ _ (Nat.mul_pos (Nat.pow_pos hp0) (Nat.succ_pos s0)) N
      · cases hj_eq
    · cases hs_mem
  -- 2. Show g_H + (g_E + g_R) = g_Fk up to N!
  have hg_match : ∀ n, n ≤ N → FPS.add g_H (FPS.add g_E g_R) n = g_Fk k n := by
    intro n hnN
    cases n with
    | zero =>
      unfold FPS.add g_Fk
      rw [hH_ld.2.1, hE_ld.2.1, hR_ld.2.1, Q.add_zero, Q.add_zero]
      simp
    | succ n' =>
      have hn1 : 1 ≤ n' + 1 := by omega
      unfold FPS.add g_H g_R g_E g_Fk
      rw [sumList_H_pairs_all hp hr_pos hndr hn1 hnN,
          sumList_R_pairs_all hp hr_pos hndr hn1 hnN]
      have hn_pos : n' + 1 > 0 := by omega
      have hnspec := padicVal_spec hp.1 hn_pos
      have hlead_eval : (if n' + 1 = Qv then c_lead * Q.ofNat Qv else 0) =
                        (if stripPart p hp.1 (n' + 1) = 1 ∧ padicVal p hp.1 (n' + 1) = b + 1 then Q.ofInt (epsP p) else 0) := by
        have hiff : n' + 1 = Qv ↔ stripPart p hp.1 (n' + 1) = 1 ∧ padicVal p hp.1 (n' + 1) = b + 1 := by
          constructor
          · intro heq
            have hv : padicVal p hp.1 (n' + 1) = b + 1 := by rw [heq]; exact padicVal_prime_pow hp (b + 1)
            have hu : stripPart p hp.1 (n' + 1) = 1 := by
              apply Nat.eq_of_mul_eq_mul_left hQv_pos
              have h1 : p ^ padicVal p hp.1 (n' + 1) * stripPart p hp.1 (n' + 1) = Qv * 1 := by
                rw [← hnspec.1, heq, Nat.mul_one]
              rw [hv] at h1; exact h1
            exact ⟨hu, hv⟩
          · rintro ⟨hu, hv⟩
            rw [hnspec.1, hu, hv, Nat.mul_one]
        by_cases hq : n' + 1 = Qv
        · rw [my_if_pos hq, my_if_pos (hiff.mp hq), Q.mul_comm, Q.mk_mul_ofNat_cancel]
        · rw [my_if_neg hq, my_if_neg (fun h => hq (hiff.mpr h))]
      rw [hlead_eval]
      have hdvd_iff : (n' + 1) ∣ k ↔ stripPart p hp.1 (n' + 1) ∣ r ∧ padicVal p hp.1 (n' + 1) ≤ b := by
        constructor
        · intro hd
          have hle : padicVal p hp.1 (n' + 1) ≤ b := padicVal_le_of_dvd hp hn_pos hk_pos hd
          have hur : stripPart p hp.1 (n' + 1) ∣ r := by
            rcases hd with ⟨t, ht⟩
            have h1 : p ^ b * r = p ^ padicVal p hp.1 (n' + 1) * (stripPart p hp.1 (n' + 1) * t) := by
              rw [← hkspec.1, ht, ← Nat.mul_assoc, ← hnspec.1]
            have hsub : b = padicVal p hp.1 (n' + 1) + (b - padicVal p hp.1 (n' + 1)) := by omega
            have h1' : p ^ padicVal p hp.1 (n' + 1) * (p ^ (b - padicVal p hp.1 (n' + 1)) * r) =
                       p ^ padicVal p hp.1 (n' + 1) * (stripPart p hp.1 (n' + 1) * t) := by
              rw [← Nat.mul_assoc, ← Nat.pow_add, ← hsub]; exact h1
            have h2 : p ^ (b - padicVal p hp.1 (n' + 1)) * r = stripPart p hp.1 (n' + 1) * t :=
              Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp0) h1'
            have hcop : Nat.gcd (stripPart p hp.1 (n' + 1)) (p ^ (b - padicVal p hp.1 (n' + 1))) = 1 :=
              hp.coprime_pow_right hnspec.2.2 _
            obtain ⟨x, y, hxy⟩ := nat_gcd_bezout (stripPart p hp.1 (n' + 1)) (p ^ (b - padicVal p hp.1 (n' + 1)))
            rw [hcop] at hxy
            have hEq : (r : Int) = (stripPart p hp.1 (n' + 1) : Int) * ((r : Int) * x + (t : Int) * y) := by
              have hA : ((stripPart p hp.1 (n' + 1) : Int) * x + ((p ^ (b - padicVal p hp.1 (n' + 1)) : Nat) : Int) * y) * (r : Int) = 1 * (r : Int) :=
                congrArg (· * (r : Int)) hxy
              rw [Int.add_mul, Int.one_mul] at hA
              have hpr : ((p ^ (b - padicVal p hp.1 (n' + 1)) : Nat) : Int) * (r : Int) = (stripPart p hp.1 (n' + 1) : Int) * (t : Int) := by
                exact_mod_cast h2
              have h3 : ((p ^ (b - padicVal p hp.1 (n' + 1)) : Nat) : Int) * y * (r : Int) = (stripPart p hp.1 (n' + 1) : Int) * ((t : Int) * y) := by
                calc ((p ^ (b - padicVal p hp.1 (n' + 1)) : Nat) : Int) * y * (r : Int)
                    = (((p ^ (b - padicVal p hp.1 (n' + 1)) : Nat) : Int) * (r : Int)) * y := by rw [Int.mul_right_comm]
                  _ = ((stripPart p hp.1 (n' + 1) : Int) * (t : Int)) * y := by rw [hpr]
                  _ = (stripPart p hp.1 (n' + 1) : Int) * ((t : Int) * y) := Int.mul_assoc _ _ _
              have h4 : (stripPart p hp.1 (n' + 1) : Int) * x * (r : Int) = (stripPart p hp.1 (n' + 1) : Int) * ((r : Int) * x) := by
                rw [Int.mul_assoc, Int.mul_comm x (r : Int)]
              rw [h3, h4, ← Int.mul_add] at hA
              exact hA.symm
            exact Int.ofNat_dvd.mp ⟨(r : Int) * x + (t : Int) * y, hEq⟩
          exact ⟨hur, hle⟩
        · rintro ⟨⟨t, ht⟩, hle⟩
          refine ⟨p ^ (b - padicVal p hp.1 (n' + 1)) * t, ?_⟩
          have hsub : b = padicVal p hp.1 (n' + 1) + (b - padicVal p hp.1 (n' + 1)) := by omega
          calc k = p ^ b * r := hkspec.1
            _ = (p ^ padicVal p hp.1 (n' + 1) * p ^ (b - padicVal p hp.1 (n' + 1))) * (stripPart p hp.1 (n' + 1) * t) := by
                  rw [ht]; conv => lhs; rw [hsub, Nat.pow_add]
            _ = (p ^ padicVal p hp.1 (n' + 1) * stripPart p hp.1 (n' + 1)) * (p ^ (b - padicVal p hp.1 (n' + 1)) * t) := by
                  rw [Nat.mul_assoc (p ^ padicVal p hp.1 (n' + 1)),
                      Nat.mul_left_comm (p ^ (b - padicVal p hp.1 (n' + 1))) (stripPart p hp.1 (n' + 1)),
                      ← Nat.mul_assoc]
            _ = (n' + 1) * (p ^ (b - padicVal p hp.1 (n' + 1)) * t) := by rw [← hnspec.1]
      by_cases hur : stripPart p hp.1 (n' + 1) ∣ r
      · by_cases heb : padicVal p hp.1 (n' + 1) ≤ b
        · have hdk : (n' + 1) ∣ k := hdvd_iff.mpr ⟨hur, heb⟩
          have hneg_lead : ¬ (stripPart p hp.1 (n' + 1) = 1 ∧ padicVal p hp.1 (n' + 1) = b + 1) := fun h => by have := h.2; omega
          have hneg_R : ¬ (stripPart p hp.1 (n' + 1) ∣ r ∧ padicVal p hp.1 (n' + 1) ≥ b + 1 ∧ ¬ (stripPart p hp.1 (n' + 1) = 1 ∧ padicVal p hp.1 (n' + 1) = b + 1)) := fun h => by have := h.2.1; omega
          have hfk : n' + 1 > 0 ∧ (n' + 1) ∣ k := ⟨hn_pos, hdk⟩
          rw [my_if_pos hur, my_if_neg hneg_lead, my_if_neg hneg_R, my_if_pos hfk, Q.add_zero, Q.add_zero]
          by_cases hp2 : p = 2
          · rw [my_if_pos hp2]
            by_cases he0 : padicVal p hp.1 (n' + 1) = 0
            · rw [my_if_pos he0]
              have hodd : (n' + 1) % 2 = 1 := by
                have h2u : ¬ (2 ∣ stripPart p hp.1 (n' + 1)) := fun ⟨q, hq⟩ => hnspec.2.2 ⟨q, by rw [hq, hp2]⟩
                have hneq : n' + 1 = stripPart p hp.1 (n' + 1) := by
                  conv => lhs; rw [hnspec.1, he0, Nat.pow_zero, Nat.one_mul]
                rw [hneq]; omega
              have hs1 : signInt (n' + 1 - 1) = 1 := by unfold signInt; rw [my_if_pos (by omega)]
              rw [hs1]; rfl
            · rw [my_if_neg he0]
              have heven : 2 ∣ (n' + 1) := by
                have h1 : p ^ 1 ∣ (n' + 1) := (pow_dvd_iff_le_padicVal hp hn_pos).mpr (by omega)
                rw [hp2, Nat.pow_one] at h1; exact h1
              have hs1 : signInt (n' + 1 - 1) = -1 := by
                unfold signInt
                have hmod : (n' + 1 - 1) % 2 = 1 := by rcases heven with ⟨q, hq⟩; omega
                rw [my_if_neg (by omega)]
              rw [hs1]; rfl
          · rw [my_if_neg hp2]
            have hp_odd : p % 2 = 1 := by
              by_cases h2p : 2 ∣ p
              · rcases hp.2 2 h2p with h1 | h2
                · omega
                · exact absurd h2.symm hp2
              · omega
            conv => rhs; rw [hnspec.1]
            rw [signInt_pow_odd_prime hp_odd (padicVal p hp.1 (n' + 1)) (stripPart p hp.1 (n' + 1)) hnspec.2.1]
        · have hdk : ¬ ((n' + 1) ∣ k) := fun h => heb (hdvd_iff.mp h).2
          have hge : padicVal p hp.1 (n' + 1) ≥ b + 1 := by omega
          have hfk : ¬ (n' + 1 > 0 ∧ (n' + 1) ∣ k) := fun h => hdk h.2
          rw [my_if_pos hur, my_if_neg hfk]
          by_cases hlead : stripPart p hp.1 (n' + 1) = 1 ∧ padicVal p hp.1 (n' + 1) = b + 1
          · have hneg_R : ¬ (stripPart p hp.1 (n' + 1) ∣ r ∧ padicVal p hp.1 (n' + 1) ≥ b + 1 ∧ ¬ (stripPart p hp.1 (n' + 1) = 1 ∧ padicVal p hp.1 (n' + 1) = b + 1)) := fun h => h.2.2 hlead
            rw [my_if_pos hlead, my_if_neg hneg_R, Q.add_zero]
            by_cases hp2 : p = 2
            · rw [my_if_pos hp2, my_if_neg (by omega : padicVal p hp.1 (n' + 1) ≠ 0)]
              unfold epsP; rw [my_if_pos hp2, Q.add_comm]; exact Q.add_neg_cancel 1
            · rw [my_if_neg hp2, hlead.1]; unfold epsP; rw [my_if_neg hp2]
              have hs0 : signInt (1 - 1) = 1 := rfl
              rw [hs0]; exact Q.add_neg_cancel 1
          · have hpos_R : stripPart p hp.1 (n' + 1) ∣ r ∧ padicVal p hp.1 (n' + 1) ≥ b + 1 ∧ ¬ (stripPart p hp.1 (n' + 1) = 1 ∧ padicVal p hp.1 (n' + 1) = b + 1) := ⟨hur, hge, hlead⟩
            rw [my_if_neg hlead, my_if_pos hpos_R, Q.zero_add]
            by_cases hp2 : p = 2
            · rw [my_if_pos hp2, my_if_pos hp2, my_if_neg (by omega : padicVal p hp.1 (n' + 1) ≠ 0), Q.add_comm]
              exact Q.add_neg_cancel 1
            · rw [my_if_neg hp2, my_if_neg hp2]
              exact Q.add_neg_cancel _
      · have hdk : ¬ ((n' + 1) ∣ k) := fun h => hur (hdvd_iff.mp h).1
        have hnot1 : stripPart p hp.1 (n' + 1) ≠ 1 := fun h => hur (by rw [h]; exact Nat.one_dvd r)
        have hneg_lead : ¬ (stripPart p hp.1 (n' + 1) = 1 ∧ padicVal p hp.1 (n' + 1) = b + 1) := fun h => hnot1 h.1
        have hneg_R : ¬ (stripPart p hp.1 (n' + 1) ∣ r ∧ padicVal p hp.1 (n' + 1) ≥ b + 1 ∧ ¬ (stripPart p hp.1 (n' + 1) = 1 ∧ padicVal p hp.1 (n' + 1) = b + 1)) := fun h => hur h.1
        have hfk : ¬ (n' + 1 > 0 ∧ (n' + 1) ∣ k) := fun h => hdk h.2
        rw [my_if_neg hur, my_if_neg hneg_lead, my_if_neg hneg_R, my_if_neg hfk, Q.add_zero, Q.add_zero]
  -- 3. By uniqueness of logarithmic derivative, F_k k n = (H_N * (E_lead * R_N)) n for all n ≤ N!
  have hprod_ld : FPS.HasLogDerivUpTo N (FPS.mul H_N (FPS.mul E_lead R_N)) (g_Fk k) :=
    (hH_ld.mul (hE_ld.mul hR_ld)).congr_g hg_match
  have hF_eq : ∀ n, n ≤ N → F_k k n = FPS.mul H_N (FPS.mul E_lead R_N) n :=
    (F_k_hasLogDeriv k N).unique hprod_ld
  -- 4. Properties of H_N: p-integral, H_N 0 = 1, H_N 1 = 1!
  have hH_int : ∀ n, Q.IsPInt p (H_N n) := by
    apply FPS.prodList_isPInt hp
    intro f hf
    rw [List.mem_map] at hf
    rcases hf with ⟨pair, hmem, rfl⟩
    unfold H_list H_pairs_all at hmem
    rw [List.mem_flatMap] at hmem
    rcases hmem with ⟨s0, _, hs_mem⟩
    dsimp only at hs_mem
    split at hs_mem
    · next hsr =>
      have hnds : ¬ (p ∣ (s0 + 1)) := fun h => hndr (Nat.dvd_trans h hsr)
      unfold H_pairs_for_s at hs_mem
      split at hs_mem
      · next hp2 =>
        rcases List.mem_cons.mp hs_mem with rfl | hbin
        · subst hp2
          exact expMono_two_isPInt (Nat.succ_pos s0) hnds
        · rw [List.mem_filterMap] at hbin
          rcases hbin with ⟨m0, _, hm_eq⟩
          dsimp only at hm_eq
          split at hm_eq
          · next hmcond =>
            cases hm_eq
            apply FPS.binomSeries_isPInt hp
            exact ⟨_, (m0 + 1) * (s0 + 1), Nat.mul_pos (Nat.succ_pos m0) (Nat.succ_pos s0),
                   hp.not_dvd_mul hmcond.1 hnds, rfl⟩
          · cases hm_eq
      · rw [List.mem_filterMap] at hs_mem
        rcases hs_mem with ⟨m0, _, hm_eq⟩
        dsimp only at hm_eq
        split at hm_eq
        · next hmcond =>
          cases hm_eq
          apply FPS.binomSeries_isPInt hp
          exact ⟨_, (m0 + 1) * (s0 + 1), Nat.mul_pos (Nat.succ_pos m0) (Nat.succ_pos s0),
                 hp.not_dvd_mul hmcond.1 hnds, rfl⟩
        · cases hm_eq
    · cases hs_mem
  have hH0 : H_N 0 = 1 := hH_ld.1
  have hH1 : H_N 1 = 1 := by
    have h1 : FPS.theta H_N 1 = FPS.mul g_H H_N 1 := hH_ld.2.2 1 (by omega)
    unfold FPS.theta FPS.mul at h1
    change (1 : Q) * H_N 1 = _ at h1
    rw [Q.one_mul, sumQ_succ, sumQ_zero, Nat.sub_zero, Nat.sub_self,
        hH_ld.2.1, Q.zero_mul, Q.zero_add, hH0, Q.mul_one] at h1
    rw [h1]
    unfold g_H
    rw [sumList_H_pairs_all hp hr_pos hndr (Nat.le_refl 1) (by omega)]
    have hu1 : stripPart p hp.1 1 = 1 := by
      have hs1 := padicVal_spec hp.1 (by decide : 1 > 0)
      have hv1 : padicVal p hp.1 1 = 0 := padicVal_of_not_dvd hp (by decide) hp.not_dvd_one
      rw [hv1, Nat.pow_zero, Nat.one_mul] at hs1
      exact hs1.1.symm
    have hv1 : padicVal p hp.1 1 = 0 := padicVal_of_not_dvd hp (by decide) hp.not_dvd_one
    rw [hu1, hv1]
    simp only [Nat.one_dvd, ↓reduceIte]
    split
    · rfl
    · rfl
  -- 5. Properties of R_N: IsStrictTail p Qv R_N!
  have hR_tail : IsStrictTail p Qv R_N := by
    have hgen_prod : ∀ (fs : List FPS), (∀ f ∈ fs, IsStrictTail p Qv f) →
        IsStrictTail p Qv (FPS.prodList fs) := by
      intro fs
      induction fs with
      | nil => intro _; exact IsStrictTail.one hp
      | cons f rest ih =>
        intro hall
        unfold FPS.prodList
        exact (hall f (List.mem_cons_self ..)).mul hp hQv_pos
                (ih (fun g hg => hall g (List.mem_cons_of_mem _ hg)))
    apply hgen_prod
    intro f hf
    rw [List.mem_map] at hf
    rcases hf with ⟨pair, hmem, rfl⟩
    unfold R_list R_pairs_all at hmem
    rw [List.mem_flatMap] at hmem
    rcases hmem with ⟨s0, _, hs_mem⟩
    dsimp only at hs_mem
    split at hs_mem
    · next hsr =>
      have hnds : ¬ (p ∣ (s0 + 1)) := fun h => hndr (Nat.dvd_trans h hsr)
      unfold R_pairs_for_s at hs_mem
      rw [List.mem_filterMap] at hs_mem
      rcases hs_mem with ⟨j, _, hj_eq⟩
      dsimp only at hj_eq
      split at hj_eq
      · next hjcond =>
        cases hj_eq
        exact expMono_isStrictTail hp hb2 hjcond.1 (Nat.succ_pos s0) hnds hjcond.2.2 _
      · cases hj_eq
    · cases hs_mem
  -- 6. Properties of P_N := E_lead * R_N!
  let P_N := FPS.mul E_lead R_N
  have hE_val : ∀ u : Nat, Q.ofNat (Qv ^ u * fact u) * E_lead (u * Qv) = Q.ofInt ((epsP p) ^ u) := by
    intro u
    unfold E_lead FPS.expMono
    have hdvd : Qv ∣ u * Qv := Nat.dvd_mul_left Qv u
    simp only [hdvd, ↓reduceIte, Nat.mul_div_cancel u hQv_pos]
    have hpow_mk : ∀ (a : Int) (den : Nat) (hden : den > 0) (k : Nat),
        (Q.mk a den hden) ^ k = Q.mk (a ^ k) (den ^ k) (Nat.pow_pos hden) := by
      intro a den hden k
      induction k with
      | zero => apply Q.mk_eq; simp
      | succ r ihr =>
        rw [Q.pow_succ, ihr, Q.mk_mul]
        apply Q.mk_eq
        simp only [Int.pow_succ, Nat.pow_succ]
    rw [hpow_mk]
    have hdiv_mk : Q.divNat (Q.mk ((epsP p) ^ u) (Qv ^ u) (Nat.pow_pos hQv_pos)) (fact u) (fact_pos u) =
                   Q.mk ((epsP p) ^ u) (Qv ^ u * fact u) (Nat.mul_pos (Nat.pow_pos hQv_pos) (fact_pos u)) := by
      unfold Q.divNat; rw [Q.mk_mul]; apply Q.mk_eq; simp
    rw [hdiv_mk, Q.mk_mul_ofNat_cancel]
  have hE_zero : ∀ n, ¬ (Qv ∣ n) → E_lead n = 0 := by
    intro n hnd; unfold E_lead FPS.expMono; simp [hnd]
  have hP_zero : ∀ n, ¬ (Qv ∣ n) → P_N n = 0 := by
    intro n hnd
    unfold P_N FPS.mul
    apply sumQ_eq_zero
    intro i hi
    by_cases hqi : Qv ∣ i
    · have hnd2 : ¬ (Qv ∣ (n - i)) := by
        intro h2
        have hadd : i + (n - i) = n := by omega
        rw [← hadd] at hnd
        exact hnd (Nat.dvd_add hqi h2)
      rw [hR_tail.2.1 _ hnd2, Q.mul_zero]
    · rw [hE_zero _ hqi, Q.zero_mul]
  have hP_cong : ∀ u : Nat, Q.ModP p (Q.ofNat (Qv ^ u * fact u) * P_N (u * Qv)) (Q.ofInt ((epsP p) ^ u)) := by
    intro u
    unfold P_N FPS.mul
    rw [sumQ_mul_left]
    -- Split off the last term i = u * Qv!
    have hsplit : sumQ (u * Qv) (fun i => Q.ofNat (Qv ^ u * fact u) * (E_lead i * R_N (u * Qv - i))) =
                  Q.ofInt ((epsP p) ^ u) +
                  sumQ (u * Qv) (fun i => if i = u * Qv then 0 else Q.ofNat (Qv ^ u * fact u) * (E_lead i * R_N (u * Qv - i))) := by
      have hsingle : sumQ (u * Qv) (fun i => if i = u * Qv then Q.ofNat (Qv ^ u * fact u) * (E_lead i * R_N (u * Qv - i)) else 0) =
                     Q.ofInt ((epsP p) ^ u) := by
        rw [sumQ_single (m := u * Qv) (Nat.le_refl _) _ (fun i _ hne => by simp [hne])]
        simp only [↓reduceIte, Nat.sub_self, hR_tail.1, Q.mul_one]
        exact hE_val u
      rw [← hsingle, ← sumQ_add]
      apply sumQ_congr
      intro i _
      by_cases h : i = u * Qv <;> simp [h, Q.add_zero, Q.zero_add]
    rw [hsplit]
    have hrest : Q.ModP p (sumQ (u * Qv) (fun i => if i = u * Qv then 0 else Q.ofNat (Qv ^ u * fact u) * (E_lead i * R_N (u * Qv - i)))) 0 := by
      apply sumQ_modP_zero hp
      intro i hi
      by_cases heq : i = u * Qv
      · simp only [heq, ↓reduceIte]; exact Q.ModP.refl hp 0
      · simp only [heq, ↓reduceIte]
        by_cases hqi : Qv ∣ i
        · rcases hqi with ⟨a, rfl⟩
          have ha_lt : a < u := by
            by_cases hge : a ≥ u
            · have : Qv * u ≤ Qv * a := Nat.mul_le_mul_left Qv hge
              rw [Nat.mul_comm Qv u] at this; omega
            · omega
          let v := u - a
          have hav : a + v = u := by omega
          have hv1 : v ≥ 1 := by omega
          have hsub : u * Qv - a * Qv = v * Qv := (Nat.mul_sub_right_distrib u a Qv).symm
          rw [Nat.mul_comm Qv a, hsub]
          have hdvd_fact : fact a * fact v ∣ fact u := by
            rw [← hav]; exact fact_mul_fact_dvd_fact_add a v
          rcases hdvd_fact with ⟨C, hC⟩
          have hscale : Q.ofNat (Qv ^ u * fact u) * (E_lead (a * Qv) * R_N (v * Qv)) =
                        Q.ofNat C * ((Q.ofNat (Qv ^ a * fact a) * E_lead (a * Qv)) *
                                     (Q.ofNat (Qv ^ v * fact v) * R_N (v * Qv))) := by
            have hpow : Qv ^ u = Qv ^ a * Qv ^ v := by rw [← hav, Nat.pow_add]
            have hnat : Qv ^ u * fact u = C * ((Qv ^ a * fact a) * (Qv ^ v * fact v)) := by
              rw [hpow, hC]
              calc Qv ^ a * Qv ^ v * (fact a * fact v * C)
                  = C * (Qv ^ a * Qv ^ v * (fact a * fact v)) := by rw [Nat.mul_comm (fact a * fact v) C, ← Nat.mul_assoc, Nat.mul_comm (Qv ^ a * Qv ^ v) C, Nat.mul_assoc]
                _ = C * ((Qv ^ a * fact a) * (Qv ^ v * fact v)) := by
                      congr 1
                      rw [Nat.mul_assoc (Qv ^ a), Nat.mul_left_comm (Qv ^ v) (fact a), ← Nat.mul_assoc]
            rw [hnat, Q.ofNat_mul, Q.ofNat_mul, Q.mul_assoc (Q.ofNat C)]
            congr 1
            rw [Q.mul_assoc (Q.ofNat (Qv ^ a * fact a)),
                Q.mul_left_comm (Q.ofNat (Qv ^ v * fact v)) (E_lead (a * Qv)),
                ← Q.mul_assoc]
          rw [hscale, hE_val a]
          apply Q.ModP.mul_zero_of_isPInt hp (Q.IsPInt.ofNat hp C)
          exact Q.ModP.mul_zero_of_isPInt hp (Q.IsPInt.ofInt hp _) (hR_tail.2.2 v hv1)
        · rw [hE_zero _ hqi, Q.zero_mul, Q.mul_zero]
          exact Q.ModP.refl hp 0
    have hadd := (Q.ModP.refl hp (Q.ofInt ((epsP p) ^ u))).add hp hrest
    rw [Q.add_zero] at hadd
    exact hadd
  -- 7. Multiply H_N * P_N at c = m * Qv + rem!
  have hc_eq : c = m * Qv + rem := by
    have := Nat.div_add_mod c Qv
    rw [Nat.mul_comm] at this; exact this.symm
  have hrem_lt : rem < Qv := Nat.mod_lt c hQv_pos
  have hF_mod : Q.ModP p (Q.ofNat (Qv ^ m * fact m) * F_k k c) (Q.ofInt ((epsP p) ^ m) * H_N rem) := by
    rw [hF_eq c (by omega)]
    change Q.ModP p (Q.ofNat (Qv ^ m * fact m) * FPS.mul H_N P_N c) _
    rw [FPS.mul_comm H_N P_N c]
    unfold FPS.mul
    rw [sumQ_mul_left]
    -- Split off i = m * Qv (where c - i = rem)
    have hmQv_le : m * Qv ≤ c := by omega
    have hsplit : sumQ c (fun i => Q.ofNat (Qv ^ m * fact m) * (P_N i * H_N (c - i))) =
                  (Q.ofNat (Qv ^ m * fact m) * P_N (m * Qv)) * H_N rem +
                  sumQ c (fun i => if i = m * Qv then 0 else Q.ofNat (Qv ^ m * fact m) * (P_N i * H_N (c - i))) := by
      have hsingle : sumQ c (fun i => if i = m * Qv then Q.ofNat (Qv ^ m * fact m) * (P_N i * H_N (c - i)) else 0) =
                     (Q.ofNat (Qv ^ m * fact m) * P_N (m * Qv)) * H_N rem := by
        rw [sumQ_single hmQv_le _ (fun i _ hne => by simp [hne])]
        simp only [↓reduceIte, show c - m * Qv = rem by omega, Q.mul_assoc]
      rw [← hsingle, ← sumQ_add]
      apply sumQ_congr
      intro i _
      by_cases h : i = m * Qv <;> simp [h, Q.add_zero, Q.zero_add]
    rw [hsplit]
    have hmain : Q.ModP p ((Q.ofNat (Qv ^ m * fact m) * P_N (m * Qv)) * H_N rem)
                          (Q.ofInt ((epsP p) ^ m) * H_N rem) :=
      (hP_cong m).mul_right_of_isPInt hp (hH_int rem)
    have hrest : Q.ModP p (sumQ c (fun i => if i = m * Qv then 0 else Q.ofNat (Qv ^ m * fact m) * (P_N i * H_N (c - i)))) 0 := by
      apply sumQ_modP_zero hp
      intro i hi
      by_cases heq : i = m * Qv
      · simp only [heq, ↓reduceIte]; exact Q.ModP.refl hp 0
      · simp only [heq, ↓reduceIte]
        by_cases hqi : Qv ∣ i
        · rcases hqi with ⟨u, rfl⟩
          have hu_lt : u < m := by
            by_cases hge : u ≥ m
            · by_cases hu_eq : u = m
              · subst hu_eq; rw [Nat.mul_comm] at heq; exact absurd rfl heq
              · have hu1 : m + 1 ≤ u := by omega
                have h1 : Qv * (m + 1) ≤ Qv * u := Nat.mul_le_mul_left Qv hu1
                rw [Nat.mul_succ, Nat.mul_comm Qv m] at h1
                omega
            · omega
          -- Qv^m * fact m is divisible by Qv * (Qv^u * fact u), and p ∣ Qv!
          have hpow_dvd : Qv ^ u * Qv ∣ Qv ^ m := by
            refine ⟨Qv ^ (m - u - 1), ?_⟩
            rw [← Nat.pow_succ, ← Nat.pow_add]
            congr 1; omega
          have hfact_dvd : fact u ∣ fact m := by
            have hm_add : m = u + (m - u) := by omega
            rw [hm_add]
            exact Nat.dvd_trans (Nat.dvd_mul_right (fact u) (fact (m - u))) (fact_mul_fact_dvd_fact_add u (m - u))
          rcases hpow_dvd with ⟨A, hA⟩
          rcases hfact_dvd with ⟨B, hB⟩
          have hscale : Q.ofNat (Qv ^ m * fact m) * (P_N (Qv * u) * H_N (c - Qv * u)) =
                        Q.ofNat Qv * (Q.ofNat (A * B) * ((Q.ofNat (Qv ^ u * fact u) * P_N (u * Qv)) * H_N (c - Qv * u))) := by
            have hnat : Qv ^ m * fact m = Qv * ((A * B) * (Qv ^ u * fact u)) := by
              rw [hA, hB]
              calc Qv ^ u * Qv * A * (fact u * B)
                  = Qv * (Qv ^ u * A * (fact u * B)) := by
                      rw [Nat.mul_comm (Qv ^ u) Qv, Nat.mul_assoc Qv, Nat.mul_assoc Qv]
                _ = Qv * (A * B * (Qv ^ u * fact u)) := by
                      congr 1
                      calc Qv ^ u * A * (fact u * B)
                          = A * (Qv ^ u * (fact u * B)) := by rw [Nat.mul_comm (Qv ^ u) A, Nat.mul_assoc A]
                        _ = A * (B * (Qv ^ u * fact u)) := by
                              congr 1; rw [Nat.mul_comm (fact u) B, Nat.mul_left_comm (Qv ^ u) B]
                        _ = A * B * (Qv ^ u * fact u) := (Nat.mul_assoc A B _).symm
            rw [hnat, Nat.mul_comm Qv u, Q.ofNat_mul, Q.ofNat_mul, Q.mul_assoc (Q.ofNat Qv),
                Q.mul_assoc (Q.ofNat (A * B)), Q.mul_assoc (Q.ofNat (Qv ^ u * fact u))]
          rw [hscale]
          have hQv_mod0 : Q.ModP p (Q.ofNat Qv) 0 := by
            refine ⟨(p ^ b : Nat), 1, by decide, hp.not_dvd_one, ?_⟩
            rw [Q.sub_eq_add_neg, Q.neg_zero, Q.add_zero]
            apply Q.mk_eq
            change ((p ^ (b + 1) : Nat) : Int) * 1 = (p : Int) * ((p ^ b : Nat) : Int) * 1
            rw [Nat.pow_succ, Int.natCast_mul, Int.mul_comm (p : Int)]
          have hPu_int : Q.IsPInt p (Q.ofNat (Qv ^ u * fact u) * P_N (u * Qv)) :=
            (hP_cong u).isPInt_of_modP hp (Q.IsPInt.ofInt hp _)
          have hrest_int : Q.IsPInt p (Q.ofNat (A * B) * ((Q.ofNat (Qv ^ u * fact u) * P_N (u * Qv)) * H_N (c - Qv * u))) :=
            (Q.IsPInt.ofNat hp (A * B)).mul hp (hPu_int.mul hp (hH_int _))
          rw [Q.mul_comm]
          exact Q.ModP.mul_zero_of_isPInt hp hrest_int hQv_mod0
        · rw [hP_zero _ hqi, Q.zero_mul, Q.mul_zero]
          exact Q.ModP.refl hp 0
    have htot := hmain.add hp hrest
    rw [Q.add_zero] at htot
    exact htot
  -- 8. Conclude both parts!
  refine ⟨hF_mod.isPInt_of_modP hp ((Q.IsPInt.ofInt hp _).mul hp (hH_int rem)), ?_⟩
  rintro (h0 | h1)
  · rw [h0, hH0, Q.mul_one] at hF_mod
    exact hF_mod
  · rw [h1, hH1, Q.mul_one] at hF_mod
    exact hF_mod

/-- Corollary: Complete resolution of Rivera's Conjecture 1.4 (arXiv:2611.38356v1)
    for T_rec k c. -/
theorem rivera_conjecture_1_4_rec {k c : Nat} (hk_pos : k > 0) (hk_even : 2 ∣ k)
    (hc : c ≥ 2) (hzero : T_rec k c = 0) : c * (c - 1) ∣ k := by
  have hcc1_pos : c * (c - 1) > 0 := Nat.mul_pos (by omega) (by omega)
  apply dvd_of_forall_padicVal_le hcc1_pos hk_pos
  intro p hp
  have hp0 : p > 0 := by have := hp.1; omega
  rw [padicVal_mul hp (by omega : c > 0) (by omega : c - 1 > 0)]
  -- Since gcd(c, c - 1) = 1, p cannot divide both c and c - 1!
  have hnotboth : ¬ (p ∣ c ∧ p ∣ (c - 1)) := by
    rintro ⟨h1, h2⟩
    have hdiff : p ∣ 1 := by
      have hadd : (c - 1) + 1 = c := by omega
      rw [← hadd] at h1
      exact (Nat.dvd_add_right h2).mp h1
    exact hp.not_dvd_one hdiff
  -- Show padicVal p c ≤ padicVal p k AND padicVal p (c - 1) ≤ padicVal p k
  have hbound : ∀ (rem_case : Nat), (c % (p ^ (padicVal p hp.1 k + 1)) = 0 ∨ c % (p ^ (padicVal p hp.1 k + 1)) = 1) →
      c / (p ^ (padicVal p hp.1 k + 1)) ≥ 1 → False := by
    intro _ hrem _
    have hmaster := (master_padic_theorem hp hk_pos hk_even c).2 hrem
    have hF0 : F_k k c = 0 := by
      unfold F_k; rw [hzero]; apply Q.mk_eq; simp
    rw [hF0, Q.mul_zero] at hmaster
    have hpm1 : Q.ModP p 0 1 ∨ Q.ModP p 0 (-1) := by
      have heps : (epsP p) ^ (c / p ^ (padicVal p hp.1 k + 1)) = 1 ∨
                  (epsP p) ^ (c / p ^ (padicVal p hp.1 k + 1)) = -1 := by
        unfold epsP
        split
        · left; clear hmaster; induction (c / p ^ (padicVal p hp.1 k + 1)) with
          | zero => rfl
          | succ m ih => rw [Int.pow_succ, ih]; decide
        · clear hmaster; induction (c / p ^ (padicVal p hp.1 k + 1)) with
          | zero => left; rfl
          | succ m ih =>
            rcases ih with h | h
            · right; rw [Int.pow_succ, h]; decide
            · left; rw [Int.pow_succ, h]; decide
      rcases heps with h1 | h2
      · left; rw [h1] at hmaster; exact hmaster
      · right; rw [h2] at hmaster; exact hmaster
    exact Q.ModP.ne_zero_of_modP_pm_one hp hpm1 rfl
  have hvc : padicVal p hp.1 c ≤ padicVal p hp.1 k := by
    by_cases hgt : padicVal p hp.1 c > padicVal p hp.1 k
    · exfalso
      have hdvd : p ^ (padicVal p hp.1 k + 1) ∣ c :=
        (pow_dvd_iff_le_padicVal hp (by omega)).mpr (by omega)
      have hmod0 : c % p ^ (padicVal p hp.1 k + 1) = 0 := Nat.mod_eq_zero_of_dvd hdvd
      have hdiv1 : c / p ^ (padicVal p hp.1 k + 1) ≥ 1 := by
        rcases hdvd with ⟨q, hq⟩
        have hqpos : q > 0 := by cases q with | zero => simp at hq; omega | succ _ => exact Nat.succ_pos _
        rw [hq, Nat.mul_div_cancel_left q (Nat.pow_pos hp0)]; exact hqpos
      exact hbound 0 (Or.inl hmod0) hdiv1
    · omega
  have hvc1 : padicVal p hp.1 (c - 1) ≤ padicVal p hp.1 k := by
    by_cases hgt : padicVal p hp.1 (c - 1) > padicVal p hp.1 k
    · exfalso
      have hdvd : p ^ (padicVal p hp.1 k + 1) ∣ (c - 1) :=
        (pow_dvd_iff_le_padicVal hp (by omega)).mpr (by omega)
      rcases hdvd with ⟨q, hq⟩
      have hqpos : q > 0 := by cases q with | zero => simp at hq; omega | succ _ => exact Nat.succ_pos _
      have hQgt1 : p ^ (padicVal p hp.1 k + 1) ≥ 2 := by
        rw [Nat.pow_succ]
        have h1 : 1 * 2 ≤ p ^ padicVal p hp.1 k * p := Nat.mul_le_mul (Nat.pow_pos hp0) hp.1
        omega
      have hc_eq : c = p ^ (padicVal p hp.1 k + 1) * q + 1 := by omega
      have hmod1 : c % p ^ (padicVal p hp.1 k + 1) = 1 := by
        rw [hc_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hdiv1 : c / p ^ (padicVal p hp.1 k + 1) ≥ 1 := by
        rw [hc_eq, Nat.mul_add_div (Nat.pow_pos hp0)]
        exact Nat.le_trans hqpos (Nat.le_add_right q _)
      exact hbound 1 (Or.inr hmod1) hdiv1
    · omega
  -- Since p cannot divide both c and c - 1, at least one of padicVal p c, padicVal p (c-1) is 0!
  by_cases hpc : p ∣ c
  · have hndc1 : ¬ (p ∣ (c - 1)) := fun h => hnotboth ⟨hpc, h⟩
    rw [padicVal_of_not_dvd hp (by omega) hndc1, Nat.add_zero]
    exact hvc
  · rw [padicVal_of_not_dvd hp (by omega) hpc, Nat.zero_add]
    exact hvc1

end RiveraConjecture
