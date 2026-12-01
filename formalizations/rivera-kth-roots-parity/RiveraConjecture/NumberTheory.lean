/-
  RiveraConjecture/NumberTheory.lean
  p-adic valuation on Nat, factorial valuation bounds, prime-power divisibility
  criterion, Möbius function, and ∑_{d | u} μ(d) = [u = 1].
  Pure Lean 4.36.0 (zero Mathlib).
-/

import RiveraConjecture.RatQ

namespace RiveraConjecture

/-! ### 1. p-adic Valuation on Nat -/

def padicVal (p : Nat) (hp : p ≥ 2) (n : Nat) : Nat :=
  (Q.stripP p hp n).1

def stripPart (p : Nat) (hp : p ≥ 2) (n : Nat) : Nat :=
  (Q.stripP p hp n).2

theorem padicVal_spec {p : Nat} (hp : p ≥ 2) {n : Nat} (hn : n > 0) :
    n = p ^ padicVal p hp n * stripPart p hp n ∧
    stripPart p hp n > 0 ∧ ¬ (p ∣ stripPart p hp n) :=
  Q.stripP_spec p hp n hn

theorem pow_padicVal_dvd {p : Nat} (hp : p ≥ 2) {n : Nat} (hn : n > 0) :
    p ^ padicVal p hp n ∣ n :=
  ⟨stripPart p hp n, (padicVal_spec hp hn).1⟩

theorem padicVal_eq_of_eq {p : Nat} (hp : IsPrime p) {n e u : Nat}
    (heq : n = p ^ e * u) (hu_pos : u > 0) (hnd : ¬ (p ∣ u)) :
    padicVal p hp.1 n = e := by
  have hn : n > 0 := by
    rw [heq]
    exact Nat.mul_pos (Nat.pow_pos (by have := hp.1; omega)) hu_pos
  have hspec := padicVal_spec hp.1 hn
  let e' := padicVal p hp.1 n
  let u' := stripPart p hp.1 n
  have h1 : p ^ e' * u' = p ^ e * u := hspec.1.symm.trans heq
  have hp0 : p > 0 := by have := hp.1; omega
  by_cases hlt : e' < e
  · exfalso
    have hsub : e = e' + (e - e') := by omega
    rw [hsub, Nat.pow_add, Nat.mul_assoc] at h1
    have hu' : u' = p ^ (e - e') * u := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp0) h1
    have hpdvd : p ∣ u' := by
      rw [hu']
      have hk : e - e' = (e - e' - 1) + 1 := by omega
      rw [hk, Nat.pow_succ]
      exact ⟨p ^ (e - e' - 1) * u, by rw [Nat.mul_right_comm, Nat.mul_comm p]⟩
    exact hspec.2.2 hpdvd
  · by_cases hgt : e < e'
    · exfalso
      have hsub : e' = e + (e' - e) := by omega
      rw [hsub, Nat.pow_add, Nat.mul_assoc] at h1
      have hu : u = p ^ (e' - e) * u' := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp0) h1.symm
      have hpdvd : p ∣ u := by
        rw [hu]
        have hk : e' - e = (e' - e - 1) + 1 := by omega
        rw [hk, Nat.pow_succ]
        exact ⟨p ^ (e' - e - 1) * u', by rw [Nat.mul_right_comm, Nat.mul_comm p]⟩
      exact hnd hpdvd
    · omega

theorem padicVal_of_not_dvd {p : Nat} (hp : IsPrime p) {n : Nat} (hn : n > 0) (hnd : ¬ (p ∣ n)) :
    padicVal p hp.1 n = 0 :=
  padicVal_eq_of_eq hp (by simp) hn hnd

theorem padicVal_prime_pow {p : Nat} (hp : IsPrime p) (e : Nat) :
    padicVal p hp.1 (p ^ e) = e :=
  padicVal_eq_of_eq hp (by simp) (by decide) hp.not_dvd_one

theorem padicVal_mul {p : Nat} (hp : IsPrime p) {a b : Nat} (ha : a > 0) (hb : b > 0) :
    padicVal p hp.1 (a * b) = padicVal p hp.1 a + padicVal p hp.1 b := by
  have hsa := padicVal_spec hp.1 ha
  have hsb := padicVal_spec hp.1 hb
  apply padicVal_eq_of_eq hp _ (Nat.mul_pos hsa.2.1 hsb.2.1) (hp.not_dvd_mul hsa.2.2 hsb.2.2)
  rw [Nat.pow_add]
  calc a * b
      = (p ^ padicVal p hp.1 a * stripPart p hp.1 a) *
        (p ^ padicVal p hp.1 b * stripPart p hp.1 b) := by rw [← hsa.1, ← hsb.1]
    _ = (p ^ padicVal p hp.1 a * p ^ padicVal p hp.1 b) *
        (stripPart p hp.1 a * stripPart p hp.1 b) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm (stripPart p hp.1 a), ← Nat.mul_assoc]

theorem padicVal_pow {p : Nat} (hp : IsPrime p) {a : Nat} (ha : a > 0) :
    ∀ k : Nat, padicVal p hp.1 (a ^ k) = k * padicVal p hp.1 a
  | 0 => by
    simp only [Nat.pow_zero, Nat.zero_mul]
    exact padicVal_of_not_dvd hp (by decide) hp.not_dvd_one
  | k + 1 => by
    rw [Nat.pow_succ, padicVal_mul hp (Nat.pow_pos ha) ha, padicVal_pow hp ha k,
        Nat.succ_mul]

theorem padicVal_le_of_dvd {p : Nat} (hp : IsPrime p) {a b : Nat}
    (ha : a > 0) (hb : b > 0) (hdvd : a ∣ b) :
    padicVal p hp.1 a ≤ padicVal p hp.1 b := by
  rcases hdvd with ⟨k, hk⟩
  have hkpos : k > 0 := by
    cases k with
    | zero => simp at hk; omega
    | succ _ => exact Nat.succ_pos _
  rw [hk, padicVal_mul hp ha hkpos]
  omega

theorem pow_dvd_iff_le_padicVal {p : Nat} (hp : IsPrime p) {n e : Nat} (hn : n > 0) :
    p ^ e ∣ n ↔ e ≤ padicVal p hp.1 n := by
  constructor
  · intro hdvd
    have h := padicVal_le_of_dvd hp (Nat.pow_pos (by have := hp.1; omega)) hn hdvd
    rw [padicVal_prime_pow hp e] at h
    exact h
  · intro hle
    have hpow : p ^ e ∣ p ^ padicVal p hp.1 n := by
      refine ⟨p ^ (padicVal p hp.1 n - e), ?_⟩
      rw [← Nat.pow_add]
      congr 1; omega
    exact Nat.dvd_trans hpow (pow_padicVal_dvd hp.1 hn)

/-! ### 2. Smallest Prime Factor and Local-to-Global Divisibility -/

def findDiv (n : Nat) : Nat → Nat
  | 0 => n
  | d + 1 =>
    if d + 1 ≥ 2 ∧ (d + 1) ∣ n then
      d + 1
    else
      findDiv n d

def minFacAux (n : Nat) (d : Nat) : Nat :=
  if h : d ≥ n then n
  else if d ∣ n then d
  else minFacAux n (d + 1)
termination_by n - d

def minFac (n : Nat) : Nat :=
  if n ≤ 1 then n else minFacAux n 2

theorem minFacAux_spec (n d : Nat) (hd : d ≥ 2) (hno : ∀ k, 2 ≤ k → k < d → ¬ (k ∣ n))
    (hn : n ≥ 2) :
    minFacAux n d ∣ n ∧ minFacAux n d ≥ 2 ∧
    ∀ k, 2 ≤ k → k < minFacAux n d → ¬ (k ∣ n) := by
  unfold minFacAux
  split
  · next hge =>
    refine ⟨Nat.dvd_refl n, hn, ?_⟩
    intro k hk hlt
    exact hno k hk (by omega)
  · next hlt_dn =>
    split
    · next hdvd =>
      exact ⟨hdvd, hd, hno⟩
    · next hnd =>
      have hno' : ∀ k, 2 ≤ k → k < d + 1 → ¬ (k ∣ n) := by
        intro k hk1 hk2
        by_cases heq : k = d
        · subst heq; exact hnd
        · exact hno k hk1 (by omega)
      exact minFacAux_spec n (d + 1) (by omega) hno' hn
termination_by n - d

theorem minFac_isPrime {n : Nat} (hn : n ≥ 2) : IsPrime (minFac n) := by
  have hspec : minFac n ∣ n ∧ minFac n ≥ 2 ∧ ∀ k, 2 ≤ k → k < minFac n → ¬ (k ∣ n) := by
    unfold minFac
    simp only [show ¬ (n ≤ 1) by omega, ↓reduceIte]
    exact minFacAux_spec n 2 (by omega) (fun _ h1 h2 => by omega) hn
  refine ⟨hspec.2.1, ?_⟩
  intro d hdvd
  by_cases hd0 : d = 0
  · subst hd0
    rcases hdvd with ⟨k, hk⟩
    simp at hk
    have := hspec.2.1; omega
  · by_cases hd1 : d = 1
    · exact Or.inl hd1
    · right
      have hle : d ≤ minFac n := Nat.le_of_dvd (by have := hspec.2.1; omega) hdvd
      by_cases hlt : d < minFac n
      · exfalso
        exact hspec.2.2 d (by omega) hlt (Nat.dvd_trans hdvd hspec.1)
      · omega

theorem minFac_dvd {n : Nat} (hn : n ≥ 2) : minFac n ∣ n := by
  unfold minFac
  simp only [show ¬ (n ≤ 1) by omega, ↓reduceIte]
  exact (minFacAux_spec n 2 (by omega) (fun _ h1 h2 => by omega) hn).1

theorem minFac_le_of_dvd {n d : Nat} (hn : n ≥ 2) (hd : d ≥ 2) (hdvd : d ∣ n) :
    minFac n ≤ d := by
  have hspec : minFac n ∣ n ∧ minFac n ≥ 2 ∧ ∀ k, 2 ≤ k → k < minFac n → ¬ (k ∣ n) := by
    unfold minFac
    simp only [show ¬ (n ≤ 1) by omega, ↓reduceIte]
    exact minFacAux_spec n 2 (by omega) (fun _ h1 h2 => by omega) hn
  by_cases hlt : d < minFac n
  · exfalso; exact hspec.2.2 d hd hlt hdvd
  · omega

theorem dvd_of_forall_padicVal_le {a b : Nat} (ha : a > 0) (hb : b > 0)
    (h : ∀ p, (hp : IsPrime p) → padicVal p hp.1 a ≤ padicVal p hp.1 b) : a ∣ b := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    by_cases ha1 : a = 1
    · subst ha1; exact Nat.one_dvd b
    · have ha2 : a ≥ 2 := by omega
      let p := minFac a
      have hp : IsPrime p := minFac_isPrime ha2
      have hpa : p ∣ a := minFac_dvd ha2
      have hva : padicVal p hp.1 a ≥ 1 := by
        have h1 : p ^ 1 ∣ a := by simpa using hpa
        exact (pow_dvd_iff_le_padicVal hp ha).mp h1
      have hvb : padicVal p hp.1 b ≥ 1 := Nat.le_trans hva (h p hp)
      have hpb : p ∣ b := by
        have h1 := (pow_dvd_iff_le_padicVal hp hb).mpr hvb
        simpa using h1
      have hp_pos : p > 0 := by have := hp.1; omega
      have ha'_pos : a / p > 0 := by
        rcases hpa with ⟨k, hk⟩
        have hk0 : k > 0 := by
          cases k with | zero => simp at hk; omega | succ _ => exact Nat.succ_pos _
        rw [hk, Nat.mul_div_cancel_left k hp_pos]; exact hk0
      have hb'_pos : b / p > 0 := by
        rcases hpb with ⟨k, hk⟩
        have hk0 : k > 0 := by
          cases k with | zero => simp at hk; omega | succ _ => exact Nat.succ_pos _
        rw [hk, Nat.mul_div_cancel_left k hp_pos]; exact hk0
      have hlt : a / p < a := Nat.div_lt_self ha (by have := hp.1; omega)
      have hsub : a / p ∣ b / p := by
        apply ih (a / p) hlt ha'_pos hb'_pos
        intro q hq
        have hq_all := h q hq
        have ha_eq : p * (a / p) = a := Nat.mul_div_cancel' hpa
        have hb_eq : p * (b / p) = b := Nat.mul_div_cancel' hpb
        have h1 : padicVal q hq.1 a = padicVal q hq.1 p + padicVal q hq.1 (a / p) := by
          conv => lhs; rw [← ha_eq]
          exact padicVal_mul hq hp_pos ha'_pos
        have h2 : padicVal q hq.1 b = padicVal q hq.1 p + padicVal q hq.1 (b / p) := by
          conv => lhs; rw [← hb_eq]
          exact padicVal_mul hq hp_pos hb'_pos
        omega
      rcases hsub with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      calc b = p * (b / p) := (Nat.mul_div_cancel' hpb).symm
        _ = p * ((a / p) * m) := by rw [hm]
        _ = (p * (a / p)) * m := (Nat.mul_assoc _ _ _).symm
        _ = a * m := by rw [Nat.mul_div_cancel' hpa]

/-! ### 3. Factorial Valuation Bounds -/

theorem ffInt_add_nat (v : Nat) : ∀ u : Nat,
    Q.ffInt ((u + v : Nat) : Int) u * (fact v : Int) = (fact (u + v) : Int)
  | 0 => by simp [Q.ffInt]
  | u + 1 => by
    have ih := ffInt_add_nat v u
    have hstep : Q.ffInt (((u + 1) + v : Nat) : Int) (u + 1) =
                 (((u + 1) + v : Nat) : Int) * Q.ffInt ((u + v : Nat) : Int) u := by
      -- Prove by induction on n: ffInt (w + 1) (n + 1) = (w + 1) * ffInt w n
      have hshift : ∀ (w : Int) (n : Nat), Q.ffInt (w + 1) (n + 1) = (w + 1) * Q.ffInt w n := by
        intro w n
        induction n with
        | zero => simp [Q.ffInt]
        | succ m ihm =>
          simp only [Q.ffInt] at ihm ⊢
          rw [ihm, Int.mul_assoc]
          congr 1; congr 1; omega
      have hcast : (((u + 1) + v : Nat) : Int) = ((u + v : Nat) : Int) + 1 := by omega
      rw [hcast, hshift]
    rw [hstep, Int.mul_assoc, ih]
    have hadd : (u + 1) + v = (u + v) + 1 := by omega
    rw [hadd, fact, Int.natCast_mul]

theorem fact_mul_fact_dvd_fact_add (u v : Nat) : fact u * fact v ∣ fact (u + v) := by
  have hdvd : (fact u : Int) ∣ Q.ffInt ((u + v : Nat) : Int) u := Q.fact_dvd_ffInt u _
  rcases hdvd with ⟨k, hk⟩
  have h1 : (fact (u + v) : Int) = (fact u : Int) * (fact v : Int) * k := by
    rw [← ffInt_add_nat v u, hk, Int.mul_right_comm]
  have h2 : ((fact u * fact v : Nat) : Int) ∣ (fact (u + v) : Int) := by
    refine ⟨k, ?_⟩
    rw [Int.natCast_mul, h1]
  exact Int.ofNat_dvd.mp h2

theorem padicVal_fact_add_le {p : Nat} (hp : IsPrime p) (u v : Nat) :
    padicVal p hp.1 (fact u) + padicVal p hp.1 (fact v) ≤ padicVal p hp.1 (fact (u + v)) := by
  have h := padicVal_le_of_dvd hp (Nat.mul_pos (fact_pos u) (fact_pos v)) (fact_pos (u + v))
              (fact_mul_fact_dvd_fact_add u v)
  rw [padicVal_mul hp (fact_pos u) (fact_pos v)] at h
  exact h

theorem padicVal_fact_mono {p : Nat} (hp : IsPrime p) {u v : Nat} (hle : u ≤ v) :
    padicVal p hp.1 (fact u) ≤ padicVal p hp.1 (fact v) := by
  have hv : v = u + (v - u) := by omega
  rw [hv]
  have h := padicVal_fact_add_le hp u (v - u)
  omega

/-- Product of first k odd numbers is odd, so 2-adic valuation of (2k)! is k + v_2(k!). -/
theorem isPrime_two : IsPrime 2 := by
  refine ⟨by omega, ?_⟩
  intro d hd
  have hle := Nat.le_of_dvd (by decide) hd
  have hpos : d > 0 := by
    cases d with | zero => simp at hd | succ _ => exact Nat.succ_pos _
  omega

theorem padicVal_two_fact_double : ∀ k : Nat,
    padicVal 2 (by decide) (fact (2 * k)) = k + padicVal 2 (by decide) (fact k)
  | 0 => by
    change padicVal 2 (by decide) (fact 0) = 0 + padicVal 2 (by decide) (fact 0)
    omega
  | k + 1 => by
    have h1 : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [h1]
    have hf : fact (2 * k + 2) = (2 * (k + 1)) * ((2 * k + 1) * fact (2 * k)) := by
      have h2 : 2 * k + 2 = 2 * (k + 1) := by omega
      simp only [fact]
      rw [h2]
    rw [hf]
    have hpos1 : 2 * (k + 1) > 0 := by omega
    have hpos2 : (2 * k + 1) * fact (2 * k) > 0 := Nat.mul_pos (by omega) (fact_pos _)
    rw [padicVal_mul isPrime_two hpos1 hpos2,
        padicVal_mul isPrime_two (by omega : 2 > 0) (Nat.succ_pos k),
        padicVal_mul isPrime_two (by omega : 2 * k + 1 > 0) (fact_pos _)]
    have hv2 : padicVal 2 (by decide) 2 = 1 := by
      simpa using padicVal_prime_pow isPrime_two 1
    have hv_odd : padicVal 2 (by decide) (2 * k + 1) = 0 := by
      apply padicVal_of_not_dvd isPrime_two (by omega)
      intro h; rcases h with ⟨m, hm⟩; omega
    rw [hv2, hv_odd, padicVal_two_fact_double k]
    have hfk : fact (k + 1) = (k + 1) * fact k := rfl
    rw [hfk, padicVal_mul isPrime_two (Nat.succ_pos k) (fact_pos k)]
    omega

theorem padicVal_two_fact_lt : ∀ m : Nat, m ≥ 1 → padicVal 2 (by decide) (fact m) < m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    by_cases heven : m % 2 = 0
    · have hk : m / 2 ≥ 1 := by omega
      have hlt : m / 2 < m := by omega
      have hm_eq : m = 2 * (m / 2) := by omega
      rw [hm_eq, padicVal_two_fact_double (m / 2)]
      have hrec := ih (m / 2) hlt hk
      omega
    · have hm_eq : m = (m - 1) + 1 := by omega
      have hodd : ¬ (2 ∣ m) := by intro h; rcases h with ⟨q, hq⟩; omega
      by_cases hm1 : m = 1
      · subst hm1
        have h0 : padicVal 2 (by decide) (fact 1) = 0 :=
          padicVal_of_not_dvd isPrime_two (by decide) isPrime_two.not_dvd_one
        omega
      · have hpos : m - 1 ≥ 1 := by omega
        have hlt : m - 1 < m := by omega
        have hf : fact m = m * fact (m - 1) := by
          conv => lhs; rw [hm_eq]; simp only [fact]
          rw [← hm_eq]
        rw [hf, padicVal_mul isPrime_two (by omega) (fact_pos _)]
        have hv0 : padicVal 2 (by decide) m = 0 := padicVal_of_not_dvd isPrime_two (by omega) hodd
        have hrec := ih (m - 1) hlt hpos
        omega

/-- Key exponent inequality for the tail factor R_N(x):
    (b + 1) * t ≥ j + 1 whenever t = p^(j - (b+1)) * s, j ≥ b+1, s ≥ 1, (s, j) ≠ (1, b+1),
    and b ≥ 1 if p = 2. -/
theorem tail_exp_ineq {p b j s : Nat} (hp : IsPrime p) (hb2 : p = 2 → b ≥ 1)
    (hj : j ≥ b + 1) (hs : s ≥ 1) (hne : ¬ (s = 1 ∧ j = b + 1)) :
    (b + 1) * (p ^ (j - (b + 1)) * s) ≥ j + 1 ∧ p ^ (j - (b + 1)) * s ≥ 2 := by
  by_cases hd0 : j = b + 1
  · subst hd0
    have hs2 : s ≥ 2 := by
      by_cases hs1 : s = 1
      · exfalso; exact hne ⟨hs1, rfl⟩
      · omega
    have hsub : b + 1 - (b + 1) = 0 := Nat.sub_self (b + 1)
    rw [hsub, Nat.pow_zero, Nat.one_mul]
    have h1 : (b + 1) * 2 ≤ (b + 1) * s := Nat.mul_le_mul_left (b + 1) hs2
    exact ⟨by omega, hs2⟩
  · have hd1 : j - (b + 1) ≥ 1 := by omega
    have hpow_ge : ∀ x : Nat, x ≥ 1 → p ^ x ≥ x + 1 := by
      intro x
      induction x with
      | zero => omega
      | succ m ihm =>
        intro _
        cases m with
        | zero => rw [Nat.pow_one]; have := hp.1; omega
        | succ m' =>
          have hprev := ihm (by omega)
          rw [Nat.pow_succ]
          have hp2 : p ≥ 2 := hp.1
          have h1 : (m' + 2) * 2 ≤ p ^ (m' + 1) * p := Nat.mul_le_mul hprev hp2
          omega
    have hpd : j - (b + 1) + 1 ≤ p ^ (j - (b + 1)) := hpow_ge (j - (b + 1)) hd1
    have ht_ge : j - (b + 1) + 1 ≤ p ^ (j - (b + 1)) * s := by
      have h1 : p ^ (j - (b + 1)) * 1 ≤ p ^ (j - (b + 1)) * s := Nat.mul_le_mul_left _ hs
      rw [Nat.mul_one] at h1
      exact Nat.le_trans hpd h1
    refine ⟨?_, by omega⟩
    by_cases hp2 : p = 2
    · have hb1 : b ≥ 1 := hb2 hp2
      have h1 : (b + 1) * (j - (b + 1) + 1) ≤ (b + 1) * (p ^ (j - (b + 1)) * s) :=
        Nat.mul_le_mul_left _ ht_ge
      have h2 : (b + 1) * (j - (b + 1) + 1) = (b + 1) + (b + 1) * (j - (b + 1)) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      have h3 : 2 * (j - (b + 1)) ≤ (b + 1) * (j - (b + 1)) :=
        Nat.mul_le_mul_right (j - (b + 1)) (by omega)
      omega
    · have hp3 : p ≥ 3 := by have := hp.1; omega
      have hpow3 : ∀ x : Nat, x ≥ 1 → p ^ x ≥ x + 2 := by
        intro x
        induction x with
        | zero => omega
        | succ m ihm =>
          intro _
          cases m with
          | zero => rw [Nat.pow_one]; omega
          | succ m' =>
            have hprev := ihm (by omega)
            rw [Nat.pow_succ]
            have h1 : (m' + 3) * 3 ≤ p ^ (m' + 1) * p := Nat.mul_le_mul hprev hp3
            omega
      have hpd3 : j - (b + 1) + 2 ≤ p ^ (j - (b + 1)) := hpow3 (j - (b + 1)) hd1
      have ht3 : j - (b + 1) + 2 ≤ p ^ (j - (b + 1)) * s := by
        have h1 : p ^ (j - (b + 1)) * 1 ≤ p ^ (j - (b + 1)) * s := Nat.mul_le_mul_left _ hs
        rw [Nat.mul_one] at h1
        exact Nat.le_trans hpd3 h1
      have h1 : (b + 1) * (j - (b + 1) + 2) ≤ (b + 1) * (p ^ (j - (b + 1)) * s) :=
        Nat.mul_le_mul_left _ ht3
      have h2 : (b + 1) * (j - (b + 1) + 2) = (b + 1) * (j - (b + 1)) + 2 * (b + 1) := by
        rw [Nat.mul_add, Nat.mul_comm (b + 1) 2]
      have h3 : 1 * (j - (b + 1)) ≤ (b + 1) * (j - (b + 1)) :=
        Nat.mul_le_mul_right (j - (b + 1)) (by omega)
      omega

/-! ### 4. Divisors List and Möbius Inversion -/

def divisorsUpTo (n : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 =>
    if (k + 1) ∣ n then (k + 1) :: divisorsUpTo n k else divisorsUpTo n k

def divisors (n : Nat) : List Nat := divisorsUpTo n n

theorem mem_divisorsUpTo {n m d : Nat} :
    d ∈ divisorsUpTo n m ↔ 1 ≤ d ∧ d ≤ m ∧ d ∣ n := by
  induction m with
  | zero => simp [divisorsUpTo]; omega
  | succ k ih =>
    unfold divisorsUpTo
    split
    · next hdvd =>
      simp only [List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨h1, h2, h3⟩)
        · exact ⟨by omega, by omega, hdvd⟩
        · exact ⟨h1, by omega, h3⟩
      · rintro ⟨h1, h2, h3⟩
        by_cases heq : d = k + 1
        · exact Or.inl heq
        · exact Or.inr ⟨h1, by omega, h3⟩
    · next hnd =>
      rw [ih]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by omega, h3⟩
      · rintro ⟨h1, h2, h3⟩
        by_cases heq : d = k + 1
        · subst heq; exact absurd h3 hnd
        · exact ⟨h1, by omega, h3⟩

theorem mem_divisors {n d : Nat} (hn : n > 0) :
    d ∈ divisors n ↔ d ∣ n := by
  unfold divisors
  rw [mem_divisorsUpTo]
  constructor
  · rintro ⟨_, _, h⟩; exact h
  · intro hdvd
    have hpos : d > 0 := by
      cases d with | zero => rcases hdvd with ⟨k, hk⟩; simp at hk; omega | succ _ => exact Nat.succ_pos _
    exact ⟨hpos, Nat.le_of_dvd hn hdvd, hdvd⟩

def mobius : Nat → Int
  | 0 => 0
  | 1 => 1
  | m + 2 =>
    if minFac (m + 2) * minFac (m + 2) ∣ (m + 2) then 0
    else -mobius ((m + 2) / minFac (m + 2))
termination_by n => n
decreasing_by
  exact Nat.div_lt_self (by omega) (minFac_isPrime (by omega)).1

theorem mobius_zero : mobius 0 = 0 := by conv => lhs; unfold mobius
theorem mobius_one : mobius 1 = 1 := by conv => lhs; unfold mobius

theorem minFac_mul_eq {p w : Nat} (hp : IsPrime p) (hw : w > 0)
    (hmin : ∀ q, q ≥ 2 → q ∣ w → p < q) : minFac (p * w) = p := by
  have hpw2 : p * w ≥ 2 := by
    have h1 : p * 1 ≤ p * w := Nat.mul_le_mul_left p hw
    rw [Nat.mul_one] at h1
    exact Nat.le_trans hp.1 h1
  have hle : minFac (p * w) ≤ p := minFac_le_of_dvd hpw2 hp.1 (Nat.dvd_mul_right p w)
  have hmf_prime : IsPrime (minFac (p * w)) := minFac_isPrime hpw2
  have hmf_dvd : minFac (p * w) ∣ p * w := minFac_dvd hpw2
  rcases hmf_prime.dvd_mul hmf_dvd with hdp | hdw
  · rcases hp.2 _ hdp with h1 | hp'
    · have := hmf_prime.1; omega
    · exact hp'
  · have hlt : p < minFac (p * w) := hmin _ hmf_prime.1 hdw
    omega

theorem mobius_eq_of_ge_two {n : Nat} (hn : n ≥ 2) :
    mobius n = if minFac n * minFac n ∣ n then 0 else -mobius (n / minFac n) := by
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero => omega
    | succ k =>
      conv => lhs; unfold mobius

theorem mobius_mul_minFac {p w : Nat} (hp : IsPrime p) (hw : w > 0)
    (hmin : ∀ q, q ≥ 2 → q ∣ w → p < q) :
    mobius (p * w) = -mobius w := by
  have hp0 : p > 0 := by have := hp.1; omega
  have hpw2 : p * w ≥ 2 := by
    have h1 : p * 1 ≤ p * w := Nat.mul_le_mul_left p hw
    rw [Nat.mul_one] at h1
    exact Nat.le_trans hp.1 h1
  have hndw : ¬ (p ∣ w) := fun h => by
    have := hmin p hp.1 h; omega
  have hndpp : ¬ (p * p ∣ p * w) := by
    intro h
    rcases h with ⟨k, hk⟩
    have hw_eq : w = p * k := Nat.eq_of_mul_eq_mul_left hp0 (by rw [hk, Nat.mul_assoc])
    exact hndw ⟨k, hw_eq⟩
  have hmf : minFac (p * w) = p := minFac_mul_eq hp hw hmin
  rw [mobius_eq_of_ge_two hpw2, hmf]
  simp only [hndpp, ↓reduceIte, Nat.mul_div_cancel_left w hp0]

theorem mobius_sq_minFac_zero {p d : Nat} (hp : IsPrime p) (hd : d > 0)
    (hmin : ∀ q, q ≥ 2 → q ∣ d → p ≤ q) (hsq : p * p ∣ d) :
    mobius d = 0 := by
  have hp2 : p ≥ 2 := hp.1
  have hpp : p * p ≥ 4 := Nat.mul_le_mul hp2 hp2
  have hd2 : d ≥ 4 := Nat.le_trans hpp (Nat.le_of_dvd hd hsq)
  have hpd : p ∣ d := Nat.dvd_trans (Nat.dvd_mul_right p p) hsq
  have hle : minFac d ≤ p := minFac_le_of_dvd (by omega) hp2 hpd
  have hge : p ≤ minFac d := hmin _ (minFac_isPrime (by omega)).1 (minFac_dvd (by omega))
  have hmf : minFac d = p := by omega
  rw [mobius_eq_of_ge_two (by omega), hmf]
  simp only [hsq, ↓reduceIte]

/-! ### 5. Finite Integer Sums and Möbius Inversion -/

def sumInt (l : List α) (f : α → Int) : Int :=
  match l with
  | [] => 0
  | x :: xs => f x + sumInt xs f

theorem sumInt_nil (f : α → Int) : sumInt [] f = 0 := rfl
theorem sumInt_cons (x : α) (xs : List α) (f : α → Int) :
    sumInt (x :: xs) f = f x + sumInt xs f := rfl

theorem sumInt_append (l₁ l₂ : List α) (f : α → Int) :
    sumInt (l₁ ++ l₂) f = sumInt l₁ f + sumInt l₂ f := by
  induction l₁ with
  | nil => simp [sumInt]
  | cons x xs ih =>
    simp only [List.cons_append, sumInt, ih, Int.add_assoc]

theorem sumInt_add (l : List α) (f g : α → Int) :
    sumInt l (fun x => f x + g x) = sumInt l f + sumInt l g := by
  induction l with
  | nil => simp [sumInt]
  | cons x xs ih =>
    simp only [sumInt, ih]
    omega

theorem sumInt_congr {l : List α} {f g : α → Int} (h : ∀ x ∈ l, f x = g x) :
    sumInt l f = sumInt l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumInt]
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem sumInt_eq_zero {l : List α} {f : α → Int} (h : ∀ x ∈ l, f x = 0) :
    sumInt l f = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumInt]
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    simp

/-- Sum of f over d ∈ [1..n] such that P d. -/
def sumUpTo (n : Nat) (f : Nat → Int) : Int :=
  match n with
  | 0 => 0
  | k + 1 => sumUpTo k f + f (k + 1)

theorem sumUpTo_add (n : Nat) (f g : Nat → Int) :
    sumUpTo n (fun d => f d + g d) = sumUpTo n f + sumUpTo n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumUpTo, ih]; omega

theorem sumUpTo_congr {n : Nat} {f g : Nat → Int} (h : ∀ d, 1 ≤ d → d ≤ n → f d = g d) :
    sumUpTo n f = sumUpTo n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumUpTo]
    rw [ih (fun d h1 h2 => h d h1 (by omega)), h (k + 1) (by omega) (by omega)]

theorem sumUpTo_eq_zero {n : Nat} {f : Nat → Int} (h : ∀ d, 1 ≤ d → d ≤ n → f d = 0) :
    sumUpTo n f = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumUpTo]
    rw [ih (fun d h1 h2 => h d h1 (by omega)), h (k + 1) (by omega) (by omega), Int.add_zero]

theorem sumUpTo_single {n m : Nat} (hm1 : 1 ≤ m) (hmn : m ≤ n) (f : Nat → Int)
    (hzero : ∀ d, 1 ≤ d → d ≤ n → d ≠ m → f d = 0) :
    sumUpTo n f = f m := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [sumUpTo]
    by_cases hkm : k + 1 = m
    · subst hkm
      rw [sumUpTo_eq_zero (fun d h1 h2 => hzero d h1 (by omega) (by omega)), Int.zero_add]
    · rw [ih (by omega) (fun d h1 h2 hne => hzero d h1 (by omega) hne),
          hzero (k + 1) (by omega) (by omega) hkm, Int.add_zero]

/-- Reindex sumUpTo over multiples of p: ∑_{1 ≤ d ≤ p*m, p ∣ d} f d = ∑_{1 ≤ w ≤ m} f (p * w). -/
theorem sumUpTo_add_split (a b : Nat) (g : Nat → Int) :
    sumUpTo (a + b) g = sumUpTo a g + sumUpTo b (fun i => g (a + i)) := by
  induction b with
  | zero => simp [sumUpTo]
  | succ j ihj =>
    have h : a + (j + 1) = (a + j) + 1 := Nat.add_assoc a j 1
    rw [h, sumUpTo, sumUpTo, ihj, Int.add_assoc, ← h]

/-- Reindex sumUpTo over multiples of p: ∑_{1 ≤ d ≤ p*m, p ∣ d} f d = ∑_{1 ≤ w ≤ m} f (p * w). -/
theorem sumUpTo_mul_filter (p m : Nat) (hp : p > 0) (f : Nat → Int) :
    sumUpTo (p * m) (fun d => if p ∣ d then f d else 0) = sumUpTo m (fun w => f (p * w)) := by
  induction m with
  | zero => simp [sumUpTo]
  | succ k ih =>
    have hmul : p * (k + 1) = p * k + p := Nat.mul_succ p k
    rw [hmul, sumUpTo_add_split (p * k) p, ih, sumUpTo]
    congr 1
    have htail : sumUpTo p (fun i => if p ∣ (p * k + i) then f (p * k + i) else 0) =
                 (if p ∣ (p * k + p) then f (p * k + p) else 0) := by
      apply sumUpTo_single (m := p) hp (Nat.le_refl p)
      intro d hd1 hdp hne
      have hnd : ¬ (p ∣ (p * k + d)) := by
        intro hdvd
        have hdvd' : p ∣ d := (Nat.dvd_add_right (Nat.dvd_mul_right p k)).mp hdvd
        have hle := Nat.le_of_dvd (by omega) hdvd'
        omega
      simp [hnd]
    rw [htail]
    rw [← hmul]; simp [Nat.dvd_mul_right]

/-- Classic Möbius inversion identity: ∑_{d ∣ u} μ(d) = if u = 1 then 1 else 0. -/
theorem sum_mobius_divisors (u : Nat) (hu : u > 0) :
    sumUpTo u (fun d => if d ∣ u then mobius d else 0) = if u = 1 then 1 else 0 := by
  by_cases hu1 : u = 1
  · subst hu1
    simp [sumUpTo, mobius_one]
  · simp only [hu1, ↓reduceIte]
    have hu2 : u ≥ 2 := by omega
    let p := minFac u
    have hp : IsPrime p := minFac_isPrime hu2
    have hp0 : p > 0 := by have := hp.1; omega
    have hpu : p ∣ u := minFac_dvd hu2
    have hmin_u : ∀ q, q ≥ 2 → q ∣ u → p ≤ q := fun q hq hd => minFac_le_of_dvd hu2 hq hd
    have hsplit : sumUpTo u (fun d => if d ∣ u then mobius d else 0) =
                  sumUpTo u (fun d => if d ∣ u ∧ ¬ (p ∣ d) then mobius d else 0) +
                  sumUpTo u (fun d => if d ∣ u ∧ p ∣ d then mobius d else 0) := by
      rw [← sumUpTo_add]
      apply sumUpTo_congr
      intro d _ _
      by_cases hdu : d ∣ u
      · by_cases hpd : p ∣ d <;> simp [hdu, hpd]
      · simp [hdu]
    rw [hsplit]
    have hu_eq : u = p * (u / p) := (Nat.mul_div_cancel' hpu).symm
    have h2 : sumUpTo u (fun d => if d ∣ u ∧ p ∣ d then mobius d else 0) =
              sumUpTo (u / p) (fun w => if p * w ∣ u then mobius (p * w) else 0) := by
      have htmp : sumUpTo (p * (u / p)) (fun d => if d ∣ u ∧ p ∣ d then mobius d else 0) =
                  sumUpTo (p * (u / p)) (fun d => if p ∣ d then (if d ∣ u then mobius d else 0) else 0) := by
        apply sumUpTo_congr
        intro d _ _
        by_cases hpd : p ∣ d <;> simp [hpd]
      rw [← hu_eq] at htmp
      rw [htmp]
      have hmul_f := sumUpTo_mul_filter p (u / p) hp0 (fun d => if d ∣ u then mobius d else 0)
      rw [← hu_eq] at hmul_f
      exact hmul_f
    rw [h2]
    have hdiv_iff : ∀ w, 1 ≤ w → (w ∣ u ∧ ¬ (p ∣ w)) → p * w ∣ u := by
      intro w _ ⟨hwu, hnpw⟩
      have hcop : Nat.gcd p w = 1 := hp.coprime_of_not_dvd hnpw
      rcases hpu with ⟨a, ha⟩
      have hw_pa : w ∣ p * a := by rw [← ha]; exact hwu
      have hw_a : w ∣ a := by
        obtain ⟨x, y, hxy⟩ := nat_gcd_bezout p w
        rw [hcop] at hxy
        rcases hw_pa with ⟨c, hc⟩
        have hEq : (a : Int) = (w : Int) * ((c : Int) * x + (a : Int) * y) := by
          have h1 : ((p : Int) * x + (w : Int) * y) * (a : Int) = 1 * (a : Int) :=
            congrArg (· * (a : Int)) hxy
          rw [Int.add_mul, Int.one_mul] at h1
          have hpa : (p : Int) * (a : Int) = (w : Int) * (c : Int) := by exact_mod_cast hc
          have h3 : (p : Int) * x * (a : Int) = (w : Int) * ((c : Int) * x) := by
            calc (p : Int) * x * (a : Int)
                = ((p : Int) * (a : Int)) * x := by rw [Int.mul_right_comm]
              _ = ((w : Int) * (c : Int)) * x := by rw [hpa]
              _ = (w : Int) * ((c : Int) * x) := Int.mul_assoc _ _ _
          have h4 : (w : Int) * y * (a : Int) = (w : Int) * ((a : Int) * y) := by
            rw [Int.mul_assoc, Int.mul_comm y (a : Int)]
          rw [h3, h4, ← Int.mul_add] at h1
          exact h1.symm
        exact Int.ofNat_dvd.mp ⟨(c : Int) * x + (a : Int) * y, hEq⟩
      rcases hw_a with ⟨b, hb⟩
      exact ⟨b, by rw [ha, hb, Nat.mul_assoc]⟩
    have h2' : sumUpTo (u / p) (fun w => if p * w ∣ u then mobius (p * w) else 0) =
               sumUpTo u (fun w => if w ∣ u ∧ ¬ (p ∣ w) then -mobius w else 0) := by
      have hle_div : u / p ≤ u := Nat.div_le_self u p
      have hsplit_u : sumUpTo u (fun w => if w ∣ u ∧ ¬ (p ∣ w) then -mobius w else 0) =
                      sumUpTo (u / p) (fun w => if w ∣ u ∧ ¬ (p ∣ w) then -mobius w else 0) +
                      sumUpTo (u - u / p) (fun i => if (u / p + i) ∣ u ∧ ¬ (p ∣ (u / p + i)) then -mobius (u / p + i) else 0) := by
        have hsub : u / p + (u - u / p) = u := by omega
        have hs := sumUpTo_add_split (u / p) (u - u / p) (fun w => if w ∣ u ∧ ¬ (p ∣ w) then -mobius w else 0)
        rw [hsub] at hs
        exact hs
      rw [hsplit_u]
      have htail0 : sumUpTo (u - u / p) (fun i => if (u / p + i) ∣ u ∧ ¬ (p ∣ (u / p + i)) then -mobius (u / p + i) else 0) = 0 := by
        apply sumUpTo_eq_zero
        intro i hi1 _
        have hneg : ¬ ((u / p + i) ∣ u ∧ ¬ (p ∣ (u / p + i))) := by
          intro hcond
          have hpw : p * (u / p + i) ∣ u := hdiv_iff (u / p + i) (Nat.le_trans hi1 (Nat.le_add_left i (u / p))) hcond
          have hle := Nat.le_of_dvd hu hpw
          have hmul_gt : p * (u / p + i) = u + p * i := by
            rw [Nat.mul_add, ← hu_eq]
          have hpi : p * i ≥ p * 1 := Nat.mul_le_mul_left p hi1
          omega
        simp [hneg]
      rw [htail0, Int.add_zero]
      apply sumUpTo_congr
      intro w hw1 _
      by_cases hpwu : p * w ∣ u
      · have hwu : w ∣ u := Nat.dvd_trans (Nat.dvd_mul_left w p) hpwu
        by_cases hpw : p ∣ w
        · simp only [hpwu, hpw, not_true_eq_false, and_false, ↓reduceIte]
          apply mobius_sq_minFac_zero hp (Nat.mul_pos hp0 (by omega))
          · intro q hq hqpw
            exact hmin_u q hq (Nat.dvd_trans hqpw hpwu)
          · rcases hpw with ⟨t, ht⟩
            exact ⟨t, by rw [ht, ← Nat.mul_assoc]⟩
        · simp only [hpwu, hwu, hpw, not_false_eq_true, and_self, ↓reduceIte]
          apply mobius_mul_minFac hp (by omega)
          intro q hq hqw
          have hle := hmin_u q hq (Nat.dvd_trans hqw hwu)
          by_cases hqp : q = p
          · subst hqp; exact absurd hqw hpw
          · omega
      · have hneg : ¬ (w ∣ u ∧ ¬ (p ∣ w)) := fun hcond => hpwu (hdiv_iff w hw1 hcond)
        simp [hpwu, hneg]
    rw [h2', ← sumUpTo_add]
    apply sumUpTo_eq_zero
    intro d _ _
    by_cases h : d ∣ u ∧ ¬ (p ∣ d) <;> simp [h, Int.add_right_neg]

end RiveraConjecture
