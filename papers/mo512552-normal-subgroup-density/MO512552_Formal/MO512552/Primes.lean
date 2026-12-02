/-
  MO512552/Primes.lean
  Elementary prime number theory: primality, Euclid's lemma, infinitude of primes,
  enumeration of odd primes `nthOddPrime`, Erdős's 1938 elementary proof that
  ∑ 1/p = ∞, and the elementary product bound ∏ (1 + 1/(2k+1)²) < 2.
  Pure Lean 4.36.0 — zero Mathlib dependencies.
-/

import MO512552.RatReal
import MO512552.GroupDef

namespace MO512552

/-! ### 1. Primality and Euclid's Lemma -/

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

private def noDivBetween (p : Nat) : Nat → Bool
  | 0 => true
  | d + 1 =>
    if d + 1 < 2 then true
    else if p % (d + 1) == 0 then false
    else noDivBetween p d

private theorem noDivBetween_eq_true (p : Nat) :
    ∀ k, noDivBetween p k = true ↔ ∀ d, 2 ≤ d → d ≤ k → ¬(d ∣ p)
  | 0 => by simp [noDivBetween]; omega
  | k + 1 => by
    unfold noDivBetween
    by_cases hlt : k + 1 < 2
    · simp only [hlt, ↓reduceIte, true_iff]; intro d hd1 hd2; omega
    · simp only [hlt, ↓reduceIte]
      by_cases hdiv : p % (k + 1) = 0
      · simp only [hdiv, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, false_iff]
        intro hall
        exact hall (k + 1) (by omega) (Nat.le_refl _) (Nat.dvd_of_mod_eq_zero hdiv)
      · have hbeq : (p % (k + 1) == 0) = false := beq_false_of_ne hdiv
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, noDivBetween_eq_true p k]
        constructor
        · intro hall d hd1 hd2 hdvd
          by_cases heq : d = k + 1
          · subst heq; exact hdiv (Nat.mod_eq_zero_of_dvd hdvd)
          · exact hall d hd1 (by omega) hdvd
        · intro hall d hd1 hd2
          exact hall d hd1 (by omega)

def isPrimeBool (p : Nat) : Bool :=
  decide (2 ≤ p) && noDivBetween p (p - 1)

theorem isPrimeBool_eq_true (p : Nat) : isPrimeBool p = true ↔ IsPrime p := by
  unfold isPrimeBool IsPrime
  rw [Bool.and_eq_true, decide_eq_true_eq, noDivBetween_eq_true]
  constructor
  · rintro ⟨hp, hnd⟩
    refine ⟨hp, fun d hdvd => ?_⟩
    by_cases hd0 : d = 0
    · subst hd0; rcases hdvd with ⟨k, hk⟩; simp at hk; omega
    by_cases hd1 : d = 1
    · exact Or.inl hd1
    by_cases hdp : d = p
    · exact Or.inr hdp
    have hle : d ≤ p := Nat.le_of_dvd (by omega) hdvd
    exact absurd hdvd (hnd d (by omega) (by omega))
  · rintro ⟨hp, hall⟩
    refine ⟨hp, fun d hd1 hd2 hdvd => ?_⟩
    rcases hall d hdvd with h1 | hp' <;> omega

instance decIsPrime (p : Nat) : Decidable (IsPrime p) :=
  if h : isPrimeBool p = true then isTrue ((isPrimeBool_eq_true p).mp h)
  else isFalse (fun hp => h ((isPrimeBool_eq_true p).mpr hp))

theorem isPrime_two : IsPrime 2 := by decide

theorem isPrime_three : IsPrime 3 := by decide

theorem isPrime_coprime_of_not_dvd {p a : Nat} (hp : IsPrime p) (hnd : ¬(p ∣ a)) :
    Nat.Coprime p a := by
  have hdvd_p : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 _ hdvd_p with h1 | h2
  · exact h1
  · exfalso; apply hnd; rw [← h2]; exact Nat.gcd_dvd_right p a

/-- Euclid's Lemma: if `p` is prime and `p ∣ a * b`, then `p ∣ a ∨ p ∣ b`. -/
theorem isPrime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hcop : Nat.Coprime p a := isPrime_coprime_of_not_dvd hp ha
    have hbez := bezout_spec p a
    have hgcd : Nat.gcd p a = 1 := hcop
    rw [hgcd] at hbez
    obtain ⟨k, hk⟩ := h
    let u := (bezout p a).1
    let v := (bezout p a).2
    have hmul : (b : Int) = (p : Int) * (u * (b : Int) + (k : Int) * v) := by
      have h1 : (1 : Int) * (b : Int) = ((p : Int) * u + (a : Int) * v) * (b : Int) := by
        rw [hbez]; simp
      rw [Int.one_mul, Int.add_mul] at h1
      have hk' : (a : Int) * (b : Int) = (p : Int) * (k : Int) := by
        have := congrArg Int.ofNat hk
        simpa [Int.natCast_mul] using this
      have h2 : (a : Int) * v * (b : Int) = (p : Int) * ((k : Int) * v) := by
        calc (a : Int) * v * (b : Int) = ((a : Int) * (b : Int)) * v := by ac_rfl
          _ = ((p : Int) * (k : Int)) * v := by rw [hk']
          _ = (p : Int) * ((k : Int) * v) := by ac_rfl
      rw [Int.mul_assoc, h2, ← Int.mul_add] at h1
      exact h1
    have hdvd_int : (p : Int) ∣ (b : Int) := ⟨u * (b : Int) + (k : Int) * v, hmul⟩
    exact Int.natCast_dvd_natCast.mp hdvd_int

/-- Every `n ≥ 2` has a prime divisor. -/
theorem exists_prime_dvd : ∀ n : Nat, 2 ≤ n → ∃ p : Nat, IsPrime p ∧ p ∣ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hp : IsPrime n
    · exact ⟨n, hp, Nat.dvd_refl n⟩
    · have hex : ∃ d, 2 ≤ d ∧ d < n ∧ d ∣ n := by
        have hfalse : isPrimeBool n = false := by
          cases h : isPrimeBool n with
          | false => rfl
          | true => exact absurd ((isPrimeBool_eq_true n).mp h) hp
        unfold isPrimeBool at hfalse
        have h2 : decide (2 ≤ n) = true := decide_eq_true hn
        rw [h2, Bool.true_and] at hfalse
        have hnot : ¬(∀ d, 2 ≤ d → d ≤ n - 1 → ¬(d ∣ n)) := by
          intro hall; rw [(noDivBetween_eq_true n (n - 1)).mpr hall] at hfalse; cases hfalse
        exact Classical.byContradiction fun hno => hnot fun d hd1 hd2 hdvd =>
          hno ⟨d, hd1, by omega, hdvd⟩
      obtain ⟨d, hd2, hdlt, hdn⟩ := hex
      obtain ⟨p, hp, hpd⟩ := ih d hdlt hd2
      exact ⟨p, hp, Nat.dvd_trans hpd hdn⟩

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 1 ≤ fact n := by
  induction n with
  | zero => exact Nat.le_refl 1
  | succ n ih => exact Nat.mul_pos (Nat.zero_lt_succ n) ih

theorem dvd_fact {k n : Nat} (hk1 : 1 ≤ k) (hkn : k ≤ n) : k ∣ fact n := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold fact
    by_cases heq : k = n + 1
    · subst heq; exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left _ _)

/-- Euclid's theorem: for every `N`, there is a prime `p` with `N < p ≤ fact N + 1`. -/
theorem exists_prime_between (N : Nat) : ∃ p : Nat, N < p ∧ p ≤ fact N + 1 ∧ IsPrime p := by
  let M := fact N + 1
  have hM : 2 ≤ M := by have := fact_pos N; omega
  obtain ⟨p, hp, hpM⟩ := exists_prime_dvd M hM
  refine ⟨p, ?_, Nat.le_of_dvd (by omega) hpM, hp⟩
  exact Classical.byContradiction fun hle => by
    have hle' : p ≤ N := by omega
    have hpf : p ∣ fact N := dvd_fact (by have := hp.1; omega) hle'
    have hp1 : p ∣ 1 := (Nat.dvd_add_right hpf).mp hpM
    have := Nat.le_of_dvd Nat.zero_lt_one hp1
    have := hp.1; omega

/-! ### 2. Enumeration of odd primes `nthOddPrime` -/

private def findPrimeFrom : Nat → Nat → Nat
  | cur, 0 => cur
  | cur, fuel + 1 => if IsPrime cur then cur else findPrimeFrom (cur + 1) fuel

private theorem findPrimeFrom_spec :
    ∀ (fuel cur : Nat), (∃ p, cur ≤ p ∧ p ≤ cur + fuel ∧ IsPrime p) →
      cur ≤ findPrimeFrom cur fuel ∧ IsPrime (findPrimeFrom cur fuel) ∧
      ∀ q, cur ≤ q → q < findPrimeFrom cur fuel → ¬IsPrime q
  | 0, cur, ⟨p, h1, h2, hp⟩ => by
    unfold findPrimeFrom
    have heq : p = cur := by omega
    subst heq
    exact ⟨Nat.le_refl _, hp, fun q hq1 hq2 _ => by omega⟩
  | fuel + 1, cur, ⟨p, h1, h2, hp⟩ => by
    unfold findPrimeFrom
    by_cases hc : IsPrime cur
    · rw [ite_eq_left_iff.mpr (fun h => absurd hc h)]
      exact ⟨Nat.le_refl _, hc, fun q hq1 hq2 _ => by omega⟩
    · simp only [hc, ↓reduceIte]
      have hne : p ≠ cur := fun heq => hc (heq ▸ hp)
      have ⟨hge, hpr, hmin⟩ := findPrimeFrom_spec fuel (cur + 1) ⟨p, by omega, by omega, hp⟩
      refine ⟨by omega, hpr, fun q hq1 hq2 hqp => ?_⟩
      by_cases hqc : q = cur
      · subst hqc; exact hc hqp
      · exact hmin q (by omega) hq2 hqp

def nextPrime (k : Nat) : Nat :=
  findPrimeFrom (k + 1) (fact k)

theorem nextPrime_spec (k : Nat) :
    k < nextPrime k ∧ IsPrime (nextPrime k) ∧ ∀ q, k < q → q < nextPrime k → ¬IsPrime q := by
  unfold nextPrime
  obtain ⟨p, hkp, hle, hp⟩ := exists_prime_between k
  have ⟨hge, hpr, hmin⟩ := findPrimeFrom_spec (fact k) (k + 1) ⟨p, by omega, by omega, hp⟩
  exact ⟨by omega, hpr, fun q hq1 hq2 => hmin q (by omega) hq2⟩

/-- `nthOddPrime n` is the `n`-th odd prime (`nthOddPrime 0 = 3, nthOddPrime 1 = 5, ...`). -/
def nthOddPrime : Nat → Nat
  | 0 => 3
  | n + 1 => nextPrime (nthOddPrime n)

theorem nthOddPrime_isPrime : ∀ n : Nat, IsPrime (nthOddPrime n)
  | 0 => isPrime_three
  | n + 1 => (nextPrime_spec (nthOddPrime n)).2.1

theorem nthOddPrime_ge_three : ∀ n : Nat, 3 ≤ nthOddPrime n
  | 0 => Nat.le_refl 3
  | n + 1 => by
    unfold nthOddPrime
    have h1 := nthOddPrime_ge_three n
    have h2 := (nextPrime_spec (nthOddPrime n)).1
    omega

theorem nthOddPrime_odd (n : Nat) : nthOddPrime n % 2 = 1 := by
  have hp := nthOddPrime_isPrime n
  have h3 := nthOddPrime_ge_three n
  exact Classical.byContradiction fun hne => by
    have heven : 2 ∣ nthOddPrime n := Nat.dvd_of_mod_eq_zero (by omega)
    rcases hp.2 2 heven with h | h <;> omega

theorem nthOddPrime_strictMono {m n : Nat} (h : m < n) : nthOddPrime m < nthOddPrime n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hstep := (nextPrime_spec (nthOddPrime n)).1
    by_cases hmn : m = n
    · subst hmn; exact hstep
    · exact Nat.lt_trans (ih (by omega)) hstep

theorem nthOddPrime_ge (n : Nat) : 2 * n + 3 ≤ nthOddPrime n := by
  induction n with
  | zero => exact Nat.le_refl 3
  | succ n ih =>
    have hstep : nthOddPrime n < nthOddPrime (n + 1) := (nextPrime_spec (nthOddPrime n)).1
    have hodd1 := nthOddPrime_odd n
    have hodd2 := nthOddPrime_odd (n + 1)
    omega

theorem nthOddPrime_surj {p : Nat} (hp : IsPrime p) (h3 : 3 ≤ p) :
    ∃ n : Nat, nthOddPrime n = p := by
  -- Every odd prime `p` is attained for some `n ≤ p`
  have hbound : p < nthOddPrime p := by have := nthOddPrime_ge p; omega
  have aux : ∀ k, p ≤ nthOddPrime k → ∃ n ≤ k, nthOddPrime n = p := by
    intro k
    induction k with
    | zero =>
      intro hle; change p ≤ 3 at hle
      exact ⟨0, Nat.le_refl 0, by change 3 = p; omega⟩
    | succ k ih =>
      intro hle
      by_cases hle' : p ≤ nthOddPrime k
      · obtain ⟨n, hnk, hn⟩ := ih hle'
        exact ⟨n, Nat.le_succ_of_le hnk, hn⟩
      · have heq : p = nthOddPrime (k + 1) := Classical.byContradiction fun hne =>
          (nextPrime_spec (nthOddPrime k)).2.2 p (by omega) (by change p < nthOddPrime (k + 1); omega) hp
        exact ⟨k + 1, Nat.le_refl _, heq.symm⟩
  obtain ⟨n, _, hn⟩ := aux p (Nat.le_of_lt hbound)
  exact ⟨n, hn⟩

/-! ### 3. Elementary product bound `∏_{k=1}^N (1 + 1/(2k+1)²) < 2` -/

def prodOddSq : Nat → QRat
  | 0 => 1
  | n + 1 => prodOddSq n * (1 + 1 / QRat.ofNat ((2 * n + 3) * (2 * n + 3)))

theorem prodOddSq_le (n : Nat) : prodOddSq n ≤ (2 : QRat) - 1 / QRat.ofNat (n + 1) := by
  induction n with
  | zero =>
    unfold prodOddSq
    have h : (2 : QRat) - 1 / QRat.ofNat 1 = 1 := by
      apply Quotient.sound
      show RawRat.equiv
        (RawRat.add (RawRat.ofNat 2) (RawRat.neg (RawRat.mul (RawRat.ofNat 1) (RawRat.inv (RawRat.ofNat 1)))))
        (RawRat.ofNat 1)
      unfold RawRat.equiv RawRat.add RawRat.neg RawRat.mul RawRat.inv RawRat.ofNat; decide
    rw [h]; exact QRat.le_refl 1
  | succ n ih =>
    unfold prodOddSq
    have hpos_fac : (0 : QRat) ≤ 1 + 1 / QRat.ofNat ((2 * n + 3) * (2 * n + 3)) := by
      have h1 : (0 : QRat) < 1 / QRat.ofNat ((2 * n + 3) * (2 * n + 3)) :=
        QRat.div_pos (QRat.ofNat_pos (Nat.zero_lt_one)) (QRat.ofNat_pos (Nat.mul_pos (by omega) (by omega)))
      exact QRat.le_of_lt (QRat.lt_of_lt_of_le (QRat.ofNat_pos Nat.zero_lt_one)
        (by have := QRat.add_le_add_right (QRat.le_of_lt h1) 1; rw [QRat.zero_add, QRat.add_comm] at this; exact this))
    have step1 := QRat.mul_le_mul_of_nonneg_right ih hpos_fac
    -- Need: (2 - 1/(n+1)) * (1 + 1/(2n+3)²) ≤ 2 - 1/(n+2)
    -- Equivalently, after multiplying by (n+1)*(n+2)*(2n+3)² > 0:
    -- (2n+1)*(n+2)*((2n+3)² + 1) ≤ (2n+3)*(n+1)*(2n+3)²
    have hstep2 : ((2 : QRat) - 1 / QRat.ofNat (n + 1)) * (1 + 1 / QRat.ofNat ((2 * n + 3) * (2 * n + 3)))
        ≤ (2 : QRat) - 1 / QRat.ofNat (n + 2) := by
      -- Prove directly via RawRat.le on mk representations!
      have hl1 : (2 : QRat) - 1 / QRat.ofNat (n + 1) = QRat.mk ((2 * n + 1 : Nat) : Int) (n + 1) (by omega) := by
        have h1 : (1 : QRat) / QRat.ofNat (n + 1) = QRat.mk 1 (n + 1) (by omega) := QRat.ofNat_div_eq_mk 1 (n + 1) (by omega)
        rw [h1]
        apply Quotient.sound
        show RawRat.equiv (RawRat.add (RawRat.ofNat 2) (RawRat.neg ⟨1, n + 1, by omega⟩)) ⟨↑(2 * n + 1), n + 1, by omega⟩
        unfold RawRat.equiv RawRat.add RawRat.neg RawRat.ofNat; simp; congr 1; omega
      have hl2 : (1 : QRat) + 1 / QRat.ofNat ((2 * n + 3) * (2 * n + 3)) =
          QRat.mk (((2 * n + 3) * (2 * n + 3) + 1 : Nat) : Int) ((2 * n + 3) * (2 * n + 3)) (Nat.mul_pos (by omega) (by omega)) := by
        have h1 : (1 : QRat) / QRat.ofNat ((2 * n + 3) * (2 * n + 3)) = QRat.mk 1 ((2 * n + 3) * (2 * n + 3)) (Nat.mul_pos (by omega) (by omega)) :=
          QRat.ofNat_div_eq_mk 1 ((2 * n + 3) * (2 * n + 3)) (Nat.mul_pos (by omega) (by omega))
        rw [h1]
        apply Quotient.sound
        show RawRat.equiv (RawRat.add (RawRat.ofNat 1) ⟨1, (2 * n + 3) * (2 * n + 3), _⟩)
          ⟨↑((2 * n + 3) * (2 * n + 3) + 1), (2 * n + 3) * (2 * n + 3), _⟩
        unfold RawRat.equiv RawRat.add RawRat.ofNat; simp
      have hr : (2 : QRat) - 1 / QRat.ofNat (n + 2) = QRat.mk ((2 * n + 3 : Nat) : Int) (n + 2) (by omega) := by
        have h1 : (1 : QRat) / QRat.ofNat (n + 2) = QRat.mk 1 (n + 2) (by omega) := QRat.ofNat_div_eq_mk 1 (n + 2) (by omega)
        rw [h1]
        apply Quotient.sound
        show RawRat.equiv (RawRat.add (RawRat.ofNat 2) (RawRat.neg ⟨1, n + 2, by omega⟩)) ⟨↑(2 * n + 3), n + 2, by omega⟩
        unfold RawRat.equiv RawRat.add RawRat.neg RawRat.ofNat; simp; congr 1; omega
      rw [hl1, hl2, hr]
      show RawRat.le
        (RawRat.mul ⟨↑(2 * n + 1), n + 1, by omega⟩ ⟨↑((2 * n + 3) * (2 * n + 3) + 1), (2 * n + 3) * (2 * n + 3), _⟩)
        ⟨↑(2 * n + 3), n + 2, by omega⟩
      unfold RawRat.le RawRat.mul
      -- Pure Nat inequality: (2n+1) * ((2n+3)² + 1) * (n+2) ≤ (2n+3) * ((n+1) * (2n+3)²)
      have hnat : (2 * n + 1) * ((2 * n + 3) * (2 * n + 3) + 1) * (n + 2) ≤
                  (2 * n + 3) * ((n + 1) * ((2 * n + 3) * (2 * n + 3))) := by
        -- Expand difference: RHS - LHS = (2n+3)² * ((2n+3)(n+1) - (2n+1)(n+2)) - (2n+1)(n+2)
        -- = (2n+3)² * (2n² + 5n + 3 - (2n² + 5n + 2)) - (2n² + 5n + 2)
        -- = (4n² + 12n + 9) - (2n² + 5n + 2) = 2n² + 7n + 7 ≥ 0!
        have e1 : (2 * n + 1) * ((2 * n + 3) * (2 * n + 3) + 1) * (n + 2) =
                  ((2 * n + 1) * (n + 2)) * ((2 * n + 3) * (2 * n + 3)) + (2 * n + 1) * (n + 2) := by
          calc (2 * n + 1) * ((2 * n + 3) * (2 * n + 3) + 1) * (n + 2)
              = ((2 * n + 1) * ((2 * n + 3) * (2 * n + 3)) + (2 * n + 1) * 1) * (n + 2) := by congr 1; exact Nat.mul_add _ _ _
            _ = (2 * n + 1) * ((2 * n + 3) * (2 * n + 3)) * (n + 2) + (2 * n + 1) * (n + 2) := by rw [Nat.mul_one, Nat.add_mul]
            _ = ((2 * n + 1) * (n + 2)) * ((2 * n + 3) * (2 * n + 3)) + (2 * n + 1) * (n + 2) := by congr 1; ac_rfl
        have e2 : (2 * n + 3) * ((n + 1) * ((2 * n + 3) * (2 * n + 3))) =
                  ((2 * n + 3) * (n + 1)) * ((2 * n + 3) * (2 * n + 3)) := by ac_rfl
        have e3 : (2 * n + 3) * (n + 1) = (2 * n + 1) * (n + 2) + 1 := by
          have l1 : (2 * n + 3) * (n + 1) = 2 * n * n + 5 * n + 3 := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_one]; omega
          have l2 : (2 * n + 1) * (n + 2) = 2 * n * n + 5 * n + 2 := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul]; omega
          omega
        have e4 : (2 * n + 1) * (n + 2) ≤ (2 * n + 3) * (2 * n + 3) :=
          Nat.mul_le_mul (by omega) (by omega)
        rw [e1, e2, e3]
        have hadd : ((2 * n + 1) * (n + 2) + 1) * ((2 * n + 3) * (2 * n + 3)) =
                    (2 * n + 1) * (n + 2) * ((2 * n + 3) * (2 * n + 3)) + (2 * n + 3) * (2 * n + 3) := by
          rw [Nat.add_mul, Nat.one_mul]
        rw [hadd]
        exact Nat.add_le_add_left e4 _
      have hint : (((2 * n + 1) * ((2 * n + 3) * (2 * n + 3) + 1) * (n + 2) : Nat) : Int) ≤
                  (((2 * n + 3) * ((n + 1) * ((2 * n + 3) * (2 * n + 3))) : Nat) : Int) :=
        Int.ofNat_le.mpr hnat
      simpa [Int.natCast_mul] using hint
    exact QRat.le_trans step1 hstep2

theorem prodOddSq_lt_two (n : Nat) : prodOddSq n < 2 := by
  have h1 := prodOddSq_le n
  have hpos : (0 : QRat) < 1 / QRat.ofNat (n + 1) :=
    QRat.div_pos (QRat.ofNat_pos Nat.zero_lt_one) (QRat.ofNat_pos (Nat.zero_lt_succ n))
  have h2 : (2 : QRat) - 1 / QRat.ofNat (n + 1) < 2 := by
    have := QRat.add_lt_add_right hpos ((2 : QRat) - 1 / QRat.ofNat (n + 1))
    rw [QRat.zero_add, QRat.add_comm, QRat.sub_add_cancel] at this
    exact this
  exact QRat.lt_of_le_of_lt h1 h2

/-! ### 4. Erdős's 1938 elementary proof that `∑_{n ≥ M} 1/nthOddPrime n = ∞` -/

/-- Partial sum `∑_{i = M}^{M + len - 1} 1 / nthOddPrime i`. -/
def sumOddPrimeRecip (M : Nat) : Nat → QRat
  | 0 => 0
  | len + 1 => sumOddPrimeRecip M len + 1 / QRat.ofNat (nthOddPrime (M + len))

theorem sumOddPrimeRecip_nonneg (M len : Nat) : 0 ≤ sumOddPrimeRecip M len := by
  induction len with
  | zero => exact QRat.le_refl 0
  | succ len ih =>
    unfold sumOddPrimeRecip
    have hpos : (0 : QRat) ≤ 1 / QRat.ofNat (nthOddPrime (M + len)) :=
      QRat.le_of_lt (QRat.div_pos (QRat.ofNat_pos Nat.zero_lt_one)
        (QRat.ofNat_pos (by have := nthOddPrime_ge_three (M + len); omega)))
    have := QRat.add_le_add ih hpos
    rwa [QRat.add_zero] at this

theorem sumOddPrimeRecip_mono (M : Nat) {a b : Nat} (h : a ≤ b) :
    sumOddPrimeRecip M a ≤ sumOddPrimeRecip M b := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    rw [ha0]; exact QRat.le_refl _
  | succ b ih =>
    by_cases hab : a = b + 1
    · rw [hab]; exact QRat.le_refl _
    · have h1 := ih (by omega)
      change sumOddPrimeRecip M a ≤ sumOddPrimeRecip M b + 1 / QRat.ofNat (nthOddPrime (M + b))
      have hpos : (0 : QRat) ≤ 1 / QRat.ofNat (nthOddPrime (M + b)) :=
        QRat.le_of_lt (QRat.div_pos (QRat.ofNat_pos Nat.zero_lt_one)
          (QRat.ofNat_pos (by have := nthOddPrime_ge_three (M + b); omega)))
      have h2 := QRat.add_le_add_right hpos (sumOddPrimeRecip M b)
      rw [QRat.zero_add, QRat.add_comm] at h2
      exact QRat.le_trans h1 h2

theorem sumOddPrimeRecip_split (M a b : Nat) :
    sumOddPrimeRecip M (a + b) = sumOddPrimeRecip M a + sumOddPrimeRecip (M + a) b := by
  induction b with
  | zero => simp [sumOddPrimeRecip, QRat.add_zero]
  | succ b ih =>
    rw [Nat.add_succ, sumOddPrimeRecip, sumOddPrimeRecip, ih, QRat.add_assoc, Nat.add_assoc]

/-- Helper: every `n ≥ 1` decomposes as `n = a^2 * b` with `b` squarefree. -/
private theorem exists_sq_mul_sqfree : ∀ n : Nat, 1 ≤ n →
    ∃ a b : Nat, 1 ≤ a ∧ 1 ≤ b ∧ n = a * a * b ∧ ∀ p : Nat, IsPrime p → ¬(p * p ∣ b) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hsq : ∀ p : Nat, IsPrime p → ¬(p * p ∣ n)
    · exact ⟨1, n, Nat.le_refl 1, hn, by simp, hsq⟩
    · have hex : ∃ p : Nat, IsPrime p ∧ p * p ∣ n :=
        Classical.byContradiction fun hno => hsq fun p hp hdvd => hno ⟨p, hp, hdvd⟩
      obtain ⟨p, hp, ⟨m, hm⟩⟩ := hex
      have hp2 : 2 ≤ p := hp.1
      have hpp : 4 ≤ p * p := Nat.mul_le_mul hp2 hp2
      have hm1 : 1 ≤ m := by
        cases m with
        | zero => simp at hm; omega
        | succ m' => exact Nat.zero_lt_succ m'
      have hmlt : m < n := by
        have : m < 4 * m := by omega
        have : 4 * m ≤ p * p * m := Nat.mul_le_mul_right m hpp
        omega
      obtain ⟨a, b, ha1, hb1, hmab, hbsq⟩ := ih m hmlt hm1
      refine ⟨p * a, b, Nat.mul_pos (by omega) ha1, hb1, ?_, hbsq⟩
      rw [hm, hmab]; ac_rfl

/-- Decidable check: all prime divisors of `n` are `< nthOddPrime K`. -/
def isKSmoothAux (K n : Nat) : Nat → Bool
  | 0 => true
  | d + 1 =>
    if IsPrime (d + 1) ∧ (d + 1) ∣ n then
      decide (d + 1 < nthOddPrime K) && isKSmoothAux K n d
    else isKSmoothAux K n d

def isKSmooth (K n : Nat) : Bool := isKSmoothAux K n n

theorem isKSmoothAux_eq_true (K n : Nat) :
    ∀ b, isKSmoothAux K n b = true ↔ ∀ p, p ≤ b → IsPrime p → p ∣ n → p < nthOddPrime K
  | 0 => by simp [isKSmoothAux]; intro hp; have := hp.1; omega
  | b + 1 => by
    unfold isKSmoothAux
    by_cases h : IsPrime (b + 1) ∧ (b + 1) ∣ n
    · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn), Bool.and_eq_true, decide_eq_true_eq, isKSmoothAux_eq_true K n b]
      constructor
      · rintro ⟨hlt, hall⟩ p hple hp hpd
        by_cases heq : p = b + 1
        · subst heq; exact hlt
        · exact hall p (by omega) hp hpd
      · intro hall
        exact ⟨hall (b + 1) (Nat.le_refl _) h.1 h.2, fun p hple hp hpd => hall p (by omega) hp hpd⟩
    · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h), isKSmoothAux_eq_true K n b]
      constructor
      · intro hall p hple hp hpd
        by_cases heq : p = b + 1
        · subst heq; exact absurd ⟨hp, hpd⟩ h
        · exact hall p (by omega) hp hpd
      · intro hall p hple hp hpd
        exact hall p (by omega) hp hpd

theorem isKSmooth_eq_true (K n : Nat) (hn : 1 ≤ n) :
    isKSmooth K n = true ↔ ∀ p, IsPrime p → p ∣ n → p < nthOddPrime K := by
  unfold isKSmooth
  rw [isKSmoothAux_eq_true]
  constructor
  · intro hall p hp hpd
    exact hall p (Nat.le_of_dvd hn hpd) hp hpd
  · intro hall p _ hp hpd
    exact hall p hp hpd

private theorem le_of_mul_self_le {a S : Nat} (h : a * a ≤ S * S) : a ≤ S :=
  Classical.byContradiction fun hlt => by
    have hgt : S < a := by omega
    have hmul : S * S < a * a := Nat.mul_lt_mul_of_lt_of_lt hgt hgt
    omega

/-- Count integers `1 ≤ n ≤ S * S` whose prime factors are all `< nthOddPrime K`. -/
private theorem count_smooth_le (K S : Nat) (_hS : 1 ≤ S) :
    let smooth := (List.range (S * S)).filter (fun i => isKSmooth K (i + 1))
    smooth.length ≤ (2 ^ (K + 1)) * S := by
  -- Map each smooth `n = i + 1` injectively into `Fin (2^(K+1)) × Fin (Nat.sqrt R)`
  -- via `(bitmask of prime divisors of squarefree part b, a - 1)` where `n = a^2 * b`.
  intro smooth
  -- Helper: prime index for primes `< nthOddPrime K`: `2 ↦ 0`, `nthOddPrime j ↦ j + 1`.
  let primeMask (b : Nat) : Nat :=
    (if 2 ∣ b then 1 else 0) +
    (List.range K).foldl (fun acc j => acc + if nthOddPrime j ∣ b then 2 ^ (j + 1) else 0) 0
  have hmask_lt : ∀ b, primeMask b < 2 ^ (K + 1) := by
    intro b
    unfold primeMask
    have hfold : ∀ m, (List.range m).foldl (fun acc j => acc + if nthOddPrime j ∣ b then 2 ^ (j + 1) else 0) 0
        ≤ 2 ^ (m + 1) - 2 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hpow : 2 ^ (m + 1) ≥ 2 := Nat.le_trans (by omega : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega))
        have hpow2 : 2 ^ (m + 2) = 2 ^ (m + 1) + 2 ^ (m + 1) := by
          rw [Nat.pow_succ]; omega
        split <;> omega
    have h1 := hfold K
    have hpow : 2 ^ (K + 1) ≥ 2 := Nat.le_trans (by omega : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega))
    split <;> omega
  -- Helper: reconstruct `b` uniquely from `primeMask b` if `b` is squarefree and `K`-smooth
  have hbit_of_fold : ∀ (m : Nat) (b : Nat) (j : Nat), j < m →
      (((List.range m).foldl (fun acc r => acc + if nthOddPrime r ∣ b then 2 ^ (r + 1) else 0) 0) / 2 ^ (j + 1)) % 2 =
      if nthOddPrime j ∣ b then 1 else 0 := by
    intro m b
    induction m with
    | zero => intro j hj; omega
    | succ m ih =>
      intro j hj
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      let S := (List.range m).foldl (fun acc r => acc + if nthOddPrime r ∣ b then 2 ^ (r + 1) else 0) 0
      by_cases hjm : j < m
      · have hle : j + 1 + 1 ≤ m + 1 := by omega
        have hdvd : 2 ^ (j + 1) * 2 ∣ 2 ^ (m + 1) := by
          rw [← Nat.pow_succ]
          exact Nat.pow_dvd_pow 2 hle
        obtain ⟨c, hc⟩ := hdvd
        have hadd : ∀ t : Nat, ((S + t * (2 ^ (j + 1) * 2)) / 2 ^ (j + 1)) % 2 = (S / 2 ^ (j + 1)) % 2 := by
          intro t
          have hpos : 0 < 2 ^ (j + 1) := Nat.pow_pos (by omega)
          have heq : S + t * (2 ^ (j + 1) * 2) = S + 2 ^ (j + 1) * (2 * t) := by ac_rfl
          rw [heq, Nat.add_mul_div_left _ _ hpos, Nat.add_mul_mod_self_left]
        by_cases hd : nthOddPrime m ∣ b
        · simp only [hd, ↓reduceIte]
          have heq : S + 2 ^ (m + 1) = S + c * (2 ^ (j + 1) * 2) := by rw [hc, Nat.mul_comm]
          rw [heq, hadd c]
          exact ih j hjm
        · simp only [hd, ↓reduceIte, Nat.add_zero]
          exact ih j hjm
      · have heq : j = m := by omega
        subst heq
        have hSlt : S < 2 ^ (j + 1) := by
          have hfold : ∀ r, (List.range r).foldl (fun acc idx => acc + if nthOddPrime idx ∣ b then 2 ^ (idx + 1) else 0) 0
              < 2 ^ (r + 1) := by
            intro r
            induction r with
            | zero => simp
            | succ r ihr =>
              rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
              have : 2 ^ (r + 2) = 2 ^ (r + 1) + 2 ^ (r + 1) := by rw [Nat.pow_succ]; omega
              split <;> omega
          exact hfold j
        have hpos : 0 < 2 ^ (j + 1) := Nat.pow_pos (by omega)
        by_cases hd : nthOddPrime j ∣ b
        · simp only [hd, ↓reduceIte]
          have hdiv1 : (S + 2 ^ (j + 1)) / 2 ^ (j + 1) = S / 2 ^ (j + 1) + 1 := by
            have := Nat.add_mul_div_left S 1 hpos; simpa using this
          rw [hdiv1, Nat.div_eq_of_lt hSlt]
        · simp only [hd, ↓reduceIte, Nat.add_zero]
          rw [Nat.div_eq_of_lt hSlt]
  have hmask_dvd2 : ∀ b, primeMask b % 2 = if 2 ∣ b then 1 else 0 := by
    intro b
    unfold primeMask
    have heven : ∀ m, 2 ∣ (List.range m).foldl (fun acc r => acc + if nthOddPrime r ∣ b then 2 ^ (r + 1) else 0) 0 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        split
        · exact Nat.dvd_add ih (by rw [Nat.pow_succ]; exact Nat.dvd_mul_left _ _)
        · simpa using ih
    obtain ⟨c, hc⟩ := heven K
    rw [hc, Nat.add_mul_mod_self_left]
    split <;> decide
  have hmask_dvd_odd : ∀ b j, j < K → (primeMask b / 2 ^ (j + 1)) % 2 = if nthOddPrime j ∣ b then 1 else 0 := by
    intro b j hj
    unfold primeMask
    let S := (List.range K).foldl (fun acc r => acc + if nthOddPrime r ∣ b then 2 ^ (r + 1) else 0) 0
    have heven : 2 ∣ S := by
      have aux : ∀ m, 2 ∣ (List.range m).foldl (fun acc r => acc + if nthOddPrime r ∣ b then 2 ^ (r + 1) else 0) 0 := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          split
          · exact Nat.dvd_add ih (by rw [Nat.pow_succ]; exact Nat.dvd_mul_left _ _)
          · simpa using ih
      exact aux K
    have hpow2 : 2 ∣ 2 ^ (j + 1) := by rw [Nat.pow_succ]; exact Nat.dvd_mul_left _ _
    have hdiv_eq : ((if 2 ∣ b then 1 else 0) + S) / 2 ^ (j + 1) = S / 2 ^ (j + 1) := by
      obtain ⟨c, hc⟩ := heven
      obtain ⟨d, hd⟩ := hpow2
      have hpos : 0 < 2 ^ (j + 1) := Nat.pow_pos (by omega)
      split
      · -- (1 + 2c) / (2d) = 2c / (2d) because 2c = 2d*q + 2r with 2r ≤ 2d - 2, so 2r + 1 < 2d
        have hrem_even : 2 ∣ S % 2 ^ (j + 1) := by
          have h1 := Nat.div_add_mod S (2 ^ (j + 1))
          have h2 : 2 ∣ 2 ^ (j + 1) * (S / 2 ^ (j + 1)) := Nat.dvd_trans ⟨d, hd⟩ (Nat.dvd_mul_right _ _)
          exact (Nat.dvd_add_right h2).mp (h1.symm ▸ ⟨c, hc⟩)
        have hrem_lt : S % 2 ^ (j + 1) + 1 < 2 ^ (j + 1) := by
          have hlt := Nat.mod_lt S hpos
          obtain ⟨r, hr⟩ := hrem_even
          omega
        have heq : 1 + S = 2 ^ (j + 1) * (S / 2 ^ (j + 1)) + (S % 2 ^ (j + 1) + 1) := by
          have := Nat.div_add_mod S (2 ^ (j + 1)); omega
        rw [heq, Nat.mul_add_div hpos, Nat.div_eq_of_lt hrem_lt, Nat.add_zero]
      · simp
    rw [hdiv_eq]
    exact hbit_of_fold K b j hj
  -- Squarefree integers with the same prime divisors are equal!
  have hsqfree_eq : ∀ b₁ b₂ : Nat, 1 ≤ b₁ → 1 ≤ b₂ →
      (∀ p, IsPrime p → ¬(p * p ∣ b₁)) → (∀ p, IsPrime p → ¬(p * p ∣ b₂)) →
      (∀ p, IsPrime p → (p ∣ b₁ ↔ p ∣ b₂)) → b₁ = b₂ := by
    intro b₁
    induction b₁ using Nat.strongRecOn with
    | ind b₁ ih =>
      intro b₂ hb1 hb2 hsq1 hsq2 hiff
      by_cases h1 : b₁ = 1
      · subst h1
        exact Classical.byContradiction fun hne => by
          obtain ⟨p, hp, hpb2⟩ := exists_prime_dvd b₂ (by omega)
          have hpb1 := (hiff p hp).mpr hpb2
          have := Nat.le_of_dvd Nat.zero_lt_one hpb1
          have := hp.1; omega
      · obtain ⟨p, hp, hpb1⟩ := exists_prime_dvd b₁ (by omega)
        have hpb2 := (hiff p hp).mp hpb1
        obtain ⟨c₁, hc1⟩ := hpb1
        obtain ⟨c₂, hc2⟩ := hpb2
        have hc1_pos : 1 ≤ c₁ := by cases c₁ with | zero => simp at hc1; omega | succ _ => exact Nat.zero_lt_succ _
        have hc2_pos : 1 ≤ c₂ := by cases c₂ with | zero => simp at hc2; omega | succ _ => exact Nat.zero_lt_succ _
        have hp_nd1 : ¬(p ∣ c₁) := fun h => hsq1 p hp (by obtain ⟨t, ht⟩ := h; exact ⟨t, by rw [hc1, ht]; ac_rfl⟩)
        have hp_nd2 : ¬(p ∣ c₂) := fun h => hsq2 p hp (by obtain ⟨t, ht⟩ := h; exact ⟨t, by rw [hc2, ht]; ac_rfl⟩)
        have hlt : c₁ < b₁ := by
          have : 2 * c₁ ≤ p * c₁ := Nat.mul_le_mul_right c₁ hp.1
          omega
        have hiff' : ∀ q, IsPrime q → (q ∣ c₁ ↔ q ∣ c₂) := by
          intro q hq
          by_cases hqp : q = p
          · subst hqp; exact ⟨fun h => absurd h hp_nd1, fun h => absurd h hp_nd2⟩
          · constructor
            · intro hqc1
              have hqb1 : q ∣ b₁ := by rw [hc1]; exact Nat.dvd_trans hqc1 (Nat.dvd_mul_left _ _)
              have hqb2 : q ∣ b₂ := (hiff q hq).mp hqb1
              rw [hc2] at hqb2
              rcases isPrime_dvd_mul hq hqb2 with hqp' | hqc2
              · rcases hp.2 q hqp' with h1 | h2
                · have := hq.1; omega
                · exact absurd h2 hqp
              · exact hqc2
            · intro hqc2
              have hqb2 : q ∣ b₂ := by rw [hc2]; exact Nat.dvd_trans hqc2 (Nat.dvd_mul_left _ _)
              have hqb1 : q ∣ b₁ := (hiff q hq).mpr hqb2
              rw [hc1] at hqb1
              rcases isPrime_dvd_mul hq hqb1 with hqp' | hqc1
              · rcases hp.2 q hqp' with h1 | h2
                · have := hq.1; omega
                · exact absurd h2 hqp
              · exact hqc1
        have heq := ih c₁ hlt c₂ hc1_pos hc2_pos
          (fun q hq hd => hsq1 q hq (by rw [hc1]; exact Nat.dvd_trans hd (Nat.dvd_mul_left _ _)))
          (fun q hq hd => hsq2 q hq (by rw [hc2]; exact Nat.dvd_trans hd (Nat.dvd_mul_left _ _)))
          hiff'
        rw [hc1, hc2, heq]
  -- Now inject `Fin smooth.length → Fin (2^(K+1) * S)`
  let encode : Fin smooth.length → Fin (2 ^ (K + 1) * S) := fun idx =>
    let i := smooth[idx.val]'idx.isLt
    let hdec := exists_sq_mul_sqfree (i + 1) (Nat.zero_lt_succ i)
    let a := Classical.choose hdec
    let hdec2 := Classical.choose_spec hdec
    let b := Classical.choose hdec2
    have hab := Classical.choose_spec hdec2
    have ha_le : a ≤ S := by
      have hi_mem : i ∈ smooth := List.getElem_mem idx.isLt
      have hi_lt : i < S * S := List.mem_range.mp (List.mem_filter.mp hi_mem).1
      have haa : a * a ≤ S * S := by
        have h1 : a * a * 1 ≤ a * a * b := Nat.mul_le_mul_left (a * a) hab.2.1
        have h2 : a * a * b = i + 1 := hab.2.2.1.symm
        omega
      exact le_of_mul_self_le haa
    (Equiv.finProd (2 ^ (K + 1)) S).toFun
      (⟨primeMask b, hmask_lt b⟩, ⟨a - 1, by have := hab.1; omega⟩)
  have henc_inj : ∀ x y : Fin smooth.length, encode x = encode y → x = y := by
    intro x y hxy
    have hpair := congrArg (Equiv.finProd (2 ^ (K + 1)) S).invFun hxy
    dsimp only [encode] at hpair
    rw [(Equiv.finProd _ _).left_inv, (Equiv.finProd _ _).left_inv] at hpair
    let ix := smooth[x.val]'x.isLt
    let iy := smooth[y.val]'y.isLt
    let hdx := exists_sq_mul_sqfree (ix + 1) (Nat.zero_lt_succ ix)
    let hdy := exists_sq_mul_sqfree (iy + 1) (Nat.zero_lt_succ iy)
    let ax := Classical.choose hdx
    let bx := Classical.choose (Classical.choose_spec hdx)
    have habx := Classical.choose_spec (Classical.choose_spec hdx)
    let ay := Classical.choose hdy
    let by_ := Classical.choose (Classical.choose_spec hdy)
    have haby := Classical.choose_spec (Classical.choose_spec hdy)
    have hpm : primeMask bx = primeMask by_ := congrArg (fun p => p.1.val) hpair
    have ha_sub : ax - 1 = ay - 1 := congrArg (fun p => p.2.val) hpair
    have hax_eq : ax = ay := by have := habx.1; have := haby.1; omega
    have hsm_x : ∀ p, IsPrime p → p ∣ (ix + 1) → p < nthOddPrime K :=
      (isKSmooth_eq_true K (ix + 1) (Nat.zero_lt_succ ix)).mp (List.mem_filter.mp (List.getElem_mem x.isLt)).2
    have hsm_y : ∀ p, IsPrime p → p ∣ (iy + 1) → p < nthOddPrime K :=
      (isKSmooth_eq_true K (iy + 1) (Nat.zero_lt_succ iy)).mp (List.mem_filter.mp (List.getElem_mem y.isLt)).2
    have hiff_b : ∀ p, IsPrime p → (p ∣ bx ↔ p ∣ by_) := by
      intro p hp
      by_cases hp2 : p = 2
      · subst hp2
        have h1 := hmask_dvd2 bx
        have h2 := hmask_dvd2 by_
        rw [hpm] at h1
        rw [h1] at h2
        by_cases d1 : 2 ∣ bx <;> by_cases d2 : 2 ∣ by_
        · exact ⟨fun _ => d2, fun _ => d1⟩
        · simp [d1, d2] at h2
        · simp [d1, d2] at h2
        · exact ⟨fun h => absurd h d1, fun h => absurd h d2⟩
      · have hp3 : 3 ≤ p := by have := hp.1; omega
        obtain ⟨j, hj⟩ := nthOddPrime_surj hp hp3
        by_cases hjK : j < K
        · have h1 := hmask_dvd_odd bx j hjK
          have h2 := hmask_dvd_odd by_ j hjK
          rw [hpm] at h1
          rw [h1] at h2
          rw [← hj]
          by_cases d1 : nthOddPrime j ∣ bx <;> by_cases d2 : nthOddPrime j ∣ by_
          · exact ⟨fun _ => d2, fun _ => d1⟩
          · simp [d1, d2] at h2
          · simp [d1, d2] at h2
          · exact ⟨fun h => absurd h d1, fun h => absurd h d2⟩
        · constructor
          · intro hd
            have hlt := hsm_x p hp (by rw [habx.2.2.1]; exact Nat.dvd_trans hd (Nat.dvd_mul_left _ _))
            rw [← hj] at hlt
            have hge : nthOddPrime K ≤ nthOddPrime j := by
              by_cases heq : K = j
              · rw [heq]; exact Nat.le_refl _
              · exact Nat.le_of_lt (nthOddPrime_strictMono (by omega))
            omega
          · intro hd
            have hlt := hsm_y p hp (by rw [haby.2.2.1]; exact Nat.dvd_trans hd (Nat.dvd_mul_left _ _))
            rw [← hj] at hlt
            have hge : nthOddPrime K ≤ nthOddPrime j := by
              by_cases heq : K = j
              · rw [heq]; exact Nat.le_refl _
              · exact Nat.le_of_lt (nthOddPrime_strictMono (by omega))
            omega
    have hbx_eq : bx = by_ := hsqfree_eq bx by_ habx.2.1 haby.2.1 habx.2.2.2 haby.2.2.2 hiff_b
    have hix_eq : ix = iy := by
      have : ix + 1 = iy + 1 := by
        rw [habx.2.2.1, haby.2.2.1]
        change ax * ax * bx = ay * ay * by_
        rw [hax_eq, hbx_eq]
      omega
    -- `smooth` is Nodup (filter of List.range R)
    have hnd : smooth.Nodup := List.Pairwise.filter _ List.nodup_range
    have hidx_eq : x.val = y.val := by
      -- Prove via nodup getElem
      have aux : ∀ {l : List Nat}, l.Nodup → ∀ {a b : Nat} (ha : a < l.length) (hb : b < l.length),
          l[a]'ha = l[b]'hb → a = b := by
        intro l
        induction l with
        | nil => intro _ _ _ ha; exact absurd ha (Nat.not_lt_zero _)
        | cons z zs ihz =>
          intro hnd' a b ha hb heq'
          cases a with
          | zero =>
            cases b with
            | zero => rfl
            | succ b' =>
              have hc := List.nodup_cons.mp hnd'
              have hm : z ∈ zs := by have : z = zs[b']'(Nat.lt_of_succ_lt_succ hb) := heq'; rw [this]; exact List.getElem_mem _
              exact absurd hm hc.1
          | succ a' =>
            cases b with
            | zero =>
              have hc := List.nodup_cons.mp hnd'
              have hm : z ∈ zs := by have : zs[a']'(Nat.lt_of_succ_lt_succ ha) = z := heq'; rw [← this]; exact List.getElem_mem _
              exact absurd hm hc.1
            | succ b' =>
              have hc := List.nodup_cons.mp hnd'
              exact congrArg Nat.succ (ihz hc.2 (Nat.lt_of_succ_lt_succ ha) (Nat.lt_of_succ_lt_succ hb) heq')
      exact aux hnd x.isLt y.isLt hix_eq
    exact Fin.ext hidx_eq
  exact Equiv.le_of_inj_fin encode henc_inj

/-- Count of `i ∈ [0, R)` with `p ∣ (i + 1)` is `≤ R / p`. -/
private theorem count_multiples_le (R p : Nat) (hp : 1 ≤ p) :
    ((List.range R).filter (fun i => decide (p ∣ (i + 1)))).length ≤ R / p := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [List.range_succ, List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
    by_cases hd : p ∣ (R + 1)
    · simp only [decide_eq_true hd, ↓reduceIte, List.length_cons, List.length_nil]
      obtain ⟨k, hk⟩ := hd
      have hk_pos : 1 ≤ k := by cases k with | zero => simp at hk | succ _ => exact Nat.zero_lt_succ _
      have hdiv1 : (R + 1) / p = k := by rw [hk, Nat.mul_div_cancel_left k (by omega)]
      have hdiv2 : R / p = k - 1 := by
        have hR : R = p * (k - 1) + (p - 1) := by
          have hpk : p * (k - 1) + p = p * k := by
            rw [← Nat.mul_succ]; congr 1; omega
          omega
        rw [hR, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
      omega
    · simp only [decide_eq_false hd, Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.add_zero]
      exact Nat.le_trans ih (Nat.div_le_div_right (Nat.le_succ R))

/-- **Erdős's Theorem (1938)**: for every `M : Nat`, the tail `∑_{i ≥ M} 1/nthOddPrime i` is unbounded. -/
theorem not_bounded_oddPrimeRecip_tail (M : Nat) :
    ¬(∃ B : QRat, ∀ len : Nat, sumOddPrimeRecip M len ≤ B) := by
  rintro ⟨B, hB⟩
  -- Step 1: Find `K ≥ M` such that `∀ len, sumOddPrimeRecip K len < 1/2`.
  have hexK : ∃ K : Nat, M ≤ K ∧ ∀ len : Nat, sumOddPrimeRecip K len < 1 / 2 := by
    exact Classical.byContradiction fun hno => by
      have hstep : ∀ K : Nat, M ≤ K → ∃ len : Nat, (1 : QRat) / 2 ≤ sumOddPrimeRecip K len := by
        intro K hMK
        exact Classical.byContradiction fun hlt => hno ⟨K, hMK, fun len =>
          Classical.byContradiction fun hnotlt => hlt ⟨len, (QRat.le_total _ _).resolve_left
            (fun hle => hnotlt (QRat.lt_iff_le_not_le.mpr ⟨hle, fun hge => hlt ⟨len, hge⟩⟩))⟩⟩
      -- Iteratively build blocks of sum ≥ 1/2
      have hblocks : ∀ m : Nat, ∃ len : Nat, QRat.ofNat m * ((1 : QRat) / 2) ≤ sumOddPrimeRecip M len := by
        intro m
        induction m with
        | zero =>
          refine ⟨0, ?_⟩
          have : QRat.ofNat 0 * ((1 : QRat) / 2) = 0 := QRat.zero_mul _
          rw [this]; exact QRat.le_refl 0
        | succ m ih =>
          obtain ⟨len₁, h1⟩ := ih
          obtain ⟨len₂, h2⟩ := hstep (M + len₁) (Nat.le_add_right M len₁)
          refine ⟨len₁ + len₂, ?_⟩
          rw [sumOddPrimeRecip_split, QRat.ofNat_add, QRat.right_distrib]
          have h1m : QRat.ofNat 1 * ((1 : QRat) / 2) = 1 / 2 := QRat.one_mul _
          rw [h1m]
          exact QRat.add_le_add h1 h2
      -- Pick `m` with `m / 2 > B`
      have hex_m : ∃ m : Nat, B < QRat.ofNat m * ((1 : QRat) / 2) := by
        -- Use archimedean or direct RawRat bound
        induction B using Quotient.ind with | _ x =>
        let m := 2 * x.num.natAbs + 2
        refine ⟨m, ?_⟩
        show RawRat.lt x (RawRat.mul (RawRat.ofNat m) (RawRat.mul (RawRat.ofNat 1) (RawRat.inv (RawRat.ofNat 2))))
        unfold RawRat.lt RawRat.mul RawRat.inv RawRat.ofNat
        have hpos2 : ((2 : Nat) : Int) > 0 := by omega
        simp only [hpos2, ↓reduceDIte]
        have hxden : 1 ≤ x.den := x.den_pos
        have hle1 : x.num ≤ (x.num.natAbs : Int) := Int.le_natAbs
        have hmul1 : x.num * 2 ≤ (x.num.natAbs : Int) * 2 := Int.mul_le_mul_of_nonneg_right hle1 (by omega)
        have hmul2 : (m : Int) * 1 ≤ (m : Int) * (x.den : Int) :=
          Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        have htoNat : ((2 : Nat) : Int).toNat = 2 := rfl
        rw [htoNat]
        simp only [Int.natCast_mul, Int.mul_one] at hmul2 ⊢
        have h1 : (1 : Int) = ((1 : Nat) : Int) := rfl
        simp only [Int.cast_ofNat_Int, Int.one_mul, Int.mul_one] at hmul1 hmul2 ⊢
        omega
      obtain ⟨m, hm⟩ := hex_m
      obtain ⟨len, hlen⟩ := hblocks m
      have hcontr := QRat.lt_of_lt_of_le hm (QRat.le_trans hlen (hB len))
      exact (QRat.lt_iff_le_not_le.mp hcontr).2 (QRat.le_refl B)
  obtain ⟨K, _, hK⟩ := hexK
  -- Step 2: Set S = 2^(K + 2), R = S * S, so 2^(K+1) * S = R / 2.
  let S := 2 ^ (K + 2)
  let R := S * S
  have hS_pos : 1 ≤ S := Nat.pow_pos (by omega)
  have hR_pos : 1 ≤ R := Nat.mul_pos hS_pos hS_pos
  have hR_eq : R = 2 * (2 ^ (K + 1) * S) := by
    have hS2 : S = 2 * 2 ^ (K + 1) := by
      change 2 ^ (K + 2) = 2 * 2 ^ (K + 1)
      rw [Nat.pow_succ, Nat.mul_comm]
    change S * S = 2 * (2 ^ (K + 1) * S)
    rw [hS2]; ac_rfl
  have hsmooth_card : ((List.range R).filter (fun i => isKSmooth K (i + 1))).length ≤ R / 2 := by
    have h1 : ((List.range R).filter (fun i => isKSmooth K (i + 1))).length ≤ 2 ^ (K + 1) * S :=
      count_smooth_le K S hS_pos
    have h2 : 2 ^ (K + 1) * S = R / 2 := by
      rw [hR_eq, Nat.mul_div_cancel_left _ (by omega)]
    omega
  -- Step 3: Count the complement (those divisible by some prime ≥ nthOddPrime K, necessarily ≤ R).
  have hrough_card : ((List.range R).filter (fun i => !isKSmooth K (i + 1))).length ≤
      (List.range R).foldl (fun acc j => acc + R / nthOddPrime (K + j)) 0 := by
    have hsub : ∀ i ∈ (List.range R).filter (fun i => !isKSmooth K (i + 1)),
        ∃ j < R, nthOddPrime (K + j) ∣ (i + 1) := by
      intro i hi
      have hmem := List.mem_filter.mp hi
      have hiR := List.mem_range.mp hmem.1
      have hnot : ¬(∀ p, IsPrime p → p ∣ (i + 1) → p < nthOddPrime K) := by
        intro hall
        have htr := (isKSmooth_eq_true K (i + 1) (Nat.zero_lt_succ i)).mpr hall
        rw [htr] at hmem; simp at hmem
      have hexp : ∃ p, IsPrime p ∧ p ∣ (i + 1) ∧ nthOddPrime K ≤ p :=
        Classical.byContradiction fun hno => hnot fun p hp hdvd =>
          Classical.byContradiction fun hge => hno ⟨p, hp, hdvd, by omega⟩
      obtain ⟨p, hp, hpdvd, hpge⟩ := hexp
      have hp3 : 3 ≤ p := Nat.le_trans (nthOddPrime_ge_three K) hpge
      obtain ⟨n, hn⟩ := nthOddPrime_surj hp hp3
      have hKn : K ≤ n := Classical.byContradiction fun hlt => by
        have := nthOddPrime_strictMono (by omega : n < K)
        omega
      have hp_le : p ≤ R := Nat.le_trans (Nat.le_of_dvd (Nat.zero_lt_succ i) hpdvd) (by omega)
      have hn_lt : n - K < R := by
        have := nthOddPrime_ge n
        omega
      refine ⟨n - K, hn_lt, ?_⟩
      have hadd : K + (n - K) = n := by omega
      rw [hadd, hn]; exact hpdvd
    -- General list union bound
    have hunion : ∀ (L : List Nat) (m : Nat),
        (∀ i ∈ L, ∃ j < m, nthOddPrime (K + j) ∣ (i + 1)) →
        L.Nodup → (∀ i ∈ L, i < R) →
        L.length ≤ (List.range m).foldl (fun acc j => acc + R / nthOddPrime (K + j)) 0 := by
      intro L m
      induction m generalizing L with
      | zero =>
        intro hcov _ _
        cases L with
        | nil => simp
        | cons x xs =>
          obtain ⟨j, hj, _⟩ := hcov x List.mem_cons_self
          omega
      | succ m ih =>
        intro hcov hnd hltR
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        let L_hit := L.filter (fun i => decide (nthOddPrime (K + m) ∣ (i + 1)))
        let L_miss := L.filter (fun i => !decide (nthOddPrime (K + m) ∣ (i + 1)))
        have hlen_split : L.length = L_hit.length + L_miss.length := by
          clear hcov hnd hltR ih
          induction L with
          | nil => simp [L_hit, L_miss]
          | cons x xs ihL =>
            simp only [L_hit, L_miss, List.filter_cons, List.length_cons] at ihL ⊢
            by_cases h : decide (nthOddPrime (K + m) ∣ (x + 1)) = true <;> simp [h] <;> omega
        have hmiss_cov : ∀ i ∈ L_miss, ∃ j < m, nthOddPrime (K + j) ∣ (i + 1) := by
          intro i hi
          have hm := List.mem_filter.mp hi
          obtain ⟨j, hj, hjd⟩ := hcov i hm.1
          by_cases hjm : j = m
          · subst hjm; rw [decide_eq_true hjd] at hm; simp at hm
          · exact ⟨j, by omega, hjd⟩
        have hmiss_le := ih L_miss hmiss_cov (List.Pairwise.filter _ hnd)
          (fun i hi => hltR i (List.mem_filter.mp hi).1)
        -- L_hit is a nodup sublist of `(List.range R).filter (p ∣ i + 1)`
        have hhit_le : L_hit.length ≤ ((List.range R).filter (fun i => decide (nthOddPrime (K + m) ∣ (i + 1)))).length := by
          have hsublist : ∀ i ∈ L_hit, i ∈ (List.range R).filter (fun i => decide (nthOddPrime (K + m) ∣ (i + 1))) := by
            intro i hi
            have hm := List.mem_filter.mp hi
            exact List.mem_filter.mpr ⟨List.mem_range.mpr (hltR i hm.1), hm.2⟩
          -- Injection from Fin L_hit.length to Fin target.length via listFindIdx
          let target := (List.range R).filter (fun i => decide (nthOddPrime (K + m) ∣ (i + 1)))
          let f : Fin L_hit.length → Fin target.length := fun idx =>
            Equiv.listFindIdx (L_hit[idx.val]'idx.isLt) target (hsublist _ (List.getElem_mem idx.isLt))
          have hnd_hit : L_hit.Nodup := List.Pairwise.filter _ hnd
          have hfinj : ∀ a b : Fin L_hit.length, f a = f b → a = b := by
            intro a b hab
            have h1 := Equiv.listFindIdx_getElem (L_hit[a.val]'a.isLt) target (hsublist _ (List.getElem_mem a.isLt))
            have h2 := Equiv.listFindIdx_getElem (L_hit[b.val]'b.isLt) target (hsublist _ (List.getElem_mem b.isLt))
            have h3 : L_hit[a.val]'a.isLt = L_hit[b.val]'b.isLt := by
              rw [← h1, ← h2]
              have hval : (f a).val = (f b).val := congrArg Fin.val hab
              simp only [f] at hval
              congr 1
            -- nodup getElem
            have aux : ∀ {l : List Nat}, l.Nodup → ∀ {x y : Nat} (hx : x < l.length) (hy : y < l.length),
                l[x]'hx = l[y]'hy → x = y := by
              intro l
              induction l with
              | nil => intro _ _ _ hx; exact absurd hx (Nat.not_lt_zero _)
              | cons z zs ihz =>
                intro hnd' x y hx hy heq'
                cases x with
                | zero =>
                  cases y with
                  | zero => rfl
                  | succ y' =>
                    have hc := List.nodup_cons.mp hnd'
                    have hm : z ∈ zs := by have : z = zs[y']'(Nat.lt_of_succ_lt_succ hy) := heq'; rw [this]; exact List.getElem_mem _
                    exact absurd hm hc.1
                | succ x' =>
                  cases y with
                  | zero =>
                    have hc := List.nodup_cons.mp hnd'
                    have hm : z ∈ zs := by have : zs[x']'(Nat.lt_of_succ_lt_succ hx) = z := heq'; rw [← this]; exact List.getElem_mem _
                    exact absurd hm hc.1
                  | succ y' =>
                    have hc := List.nodup_cons.mp hnd'
                    exact congrArg Nat.succ (ihz hc.2 (Nat.lt_of_succ_lt_succ hx) (Nat.lt_of_succ_lt_succ hy) heq')
            exact Fin.ext (aux hnd_hit a.isLt b.isLt h3)
          exact Equiv.le_of_inj_fin f hfinj
        have hhit_le2 := Nat.le_trans hhit_le (count_multiples_le R (nthOddPrime (K + m))
          (by have := nthOddPrime_ge_three (K + m); omega))
        omega
    exact hunion _ R hsub (List.Pairwise.filter _ List.nodup_range)
      (fun i hi => List.mem_range.mp (List.mem_filter.mp hi).1)
  -- Step 4: Bound `foldl (acc + R / p) ≤ R * sumOddPrimeRecip K R < R / 2`!
  have hfold_qrat : ∀ m, QRat.ofNat ((List.range m).foldl (fun acc j => acc + R / nthOddPrime (K + j)) 0)
      ≤ QRat.ofNat R * sumOddPrimeRecip K m := by
    intro m
    induction m with
    | zero => simp [sumOddPrimeRecip, QRat.mul_zero]; exact QRat.le_refl 0
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          sumOddPrimeRecip, QRat.ofNat_add, QRat.left_distrib]
      have hterm : QRat.ofNat (R / nthOddPrime (K + m)) ≤ QRat.ofNat R * (1 / QRat.ofNat (nthOddPrime (K + m))) := by
        have hp_pos : (0 : QRat) < QRat.ofNat (nthOddPrime (K + m)) :=
          QRat.ofNat_pos (by have := nthOddPrime_ge_three (K + m); omega)
        have hmul : QRat.ofNat R * (1 / QRat.ofNat (nthOddPrime (K + m))) =
            QRat.ofNat R / QRat.ofNat (nthOddPrime (K + m)) := by
          change QRat.ofNat R * ((1 : QRat) * QRat.inv _) = QRat.ofNat R * QRat.inv _
          rw [QRat.one_mul]
        rw [hmul, QRat.le_div_iff hp_pos, ← QRat.ofNat_mul, QRat.ofNat_le_ofNat]
        rw [Nat.mul_comm]
        exact Nat.mul_div_le R (nthOddPrime (K + m))
      exact QRat.add_le_add ih hterm
  have hrough_lt : QRat.ofNat ((List.range R).foldl (fun acc j => acc + R / nthOddPrime (K + j)) 0)
      < QRat.ofNat R * ((1 : QRat) / 2) := by
    have h1 := hfold_qrat R
    have h2 : QRat.ofNat R * sumOddPrimeRecip K R < QRat.ofNat R * ((1 : QRat) / 2) := by
      have hlt := hK R
      have hdiff : 0 < (1 : QRat) / 2 - sumOddPrimeRecip K R := by
        have := QRat.add_lt_add_right hlt (-sumOddPrimeRecip K R)
        rw [QRat.add_neg_cancel] at this; exact this
      have hmul := QRat.mul_pos (QRat.ofNat_pos hR_pos) hdiff
      rw [QRat.mul_sub] at hmul
      have := QRat.add_lt_add_right hmul (QRat.ofNat R * sumOddPrimeRecip K R)
      rw [QRat.zero_add, QRat.sub_add_cancel] at this
      exact this
    exact QRat.lt_of_le_of_lt h1 h2
  -- Total elements in `List.range R` is `R = smooth.length + rough.length`
  have htotal : R = ((List.range R).filter (fun i => isKSmooth K (i + 1))).length +
      ((List.range R).filter (fun i => !isKSmooth K (i + 1))).length := by
    have hlen : ∀ (L : List Nat) (f : Nat → Bool), L.length = (L.filter f).length + (L.filter (fun x => !f x)).length := by
      intro L f
      induction L with
      | nil => simp
      | cons x xs ih =>
        simp only [List.filter_cons, List.length_cons]
        cases f x <;> simp <;> omega
    have h1 := hlen (List.range R) (fun i => isKSmooth K (i + 1))
    rwa [List.length_range] at h1
  have hR_even : 2 * (R / 2) = R := by rw [hR_eq, Nat.mul_div_cancel_left _ (by omega)]
  have hge_half : R / 2 ≤ (List.range R).foldl (fun acc j => acc + R / nthOddPrime (K + j)) 0 := by omega
  have hge_qrat : QRat.ofNat R * ((1 : QRat) / 2) ≤
      QRat.ofNat ((List.range R).foldl (fun acc j => acc + R / nthOddPrime (K + j)) 0) := by
    have heq : QRat.ofNat R * ((1 : QRat) / 2) = QRat.ofNat (R / 2) := by
      have h2pos : (0 : QRat) < 2 := QRat.ofNat_pos (Nat.zero_lt_succ 1)
      have h1 : QRat.ofNat R * ((1 : QRat) / 2) = QRat.ofNat R / 2 := by
        change QRat.ofNat R * ((1 : QRat) * QRat.inv 2) = QRat.ofNat R * QRat.inv 2
        rw [QRat.one_mul]
      rw [h1]
      apply QRat.le_antisymm
      · rw [QRat.div_le_iff h2pos]
        change QRat.ofNat R ≤ QRat.ofNat (R / 2) * QRat.ofNat 2
        rw [← QRat.ofNat_mul, QRat.ofNat_le_ofNat]; omega
      · rw [QRat.le_div_iff h2pos]
        change QRat.ofNat (R / 2) * QRat.ofNat 2 ≤ QRat.ofNat R
        rw [← QRat.ofNat_mul, QRat.ofNat_le_ofNat]; omega
    rw [heq]
    exact QRat.ofNat_le_ofNat.mpr hge_half
  exact (QRat.lt_iff_le_not_le.mp hrough_lt).2 hge_qrat

end MO512552
