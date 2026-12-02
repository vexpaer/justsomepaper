/-
  MO512552/DihedralSum.lean
  The metabelian residually finite group D_P = (⨁_{p ∈ P} C_p) ⋊ C_2 for any
  decidable set P of odd primes:
    - Group structure, residual finiteness, element orders in {2} ∪ P,
    - Complete classification of all finite-index subgroups via P-squarefree integers,
    - Exact index-by-index counts n_m(D_P) and s_m(D_P),
    - Complete proof of the α = 0 endpoint (`DihedralSum.case_zero`).
  Pure Lean 4.36.0 — zero Mathlib dependencies.
-/

import MO512552.RatReal
import MO512552.GroupDef
import MO512552.Primes

namespace MO512552

/-! ### 1. P-squarefree numbers and Chinese Remainder Theorem -/

/-- A positive integer `m` is `P`-squarefree if all its prime factors satisfy `P p = true`
    and no prime square divides `m`. -/
def IsPSqFree (P : Nat → Bool) (m : Nat) : Prop :=
  1 ≤ m ∧ (∀ p : Nat, IsPrime p → p ∣ m → P p = true) ∧ (∀ p : Nat, IsPrime p → ¬(p * p ∣ m))

/-- Decidable check for `IsPSqFree P m` (assuming `P` only holds on odd primes, or in general). -/
private def isPSqFreeAux (P : Nat → Bool) (m : Nat) : Nat → Bool
  | 0 => true
  | d + 1 =>
    if IsPrime (d + 1) ∧ (d + 1) ∣ m then
      P (d + 1) && decide (¬((d + 1) * (d + 1) ∣ m)) && isPSqFreeAux P m d
    else isPSqFreeAux P m d

def isPSqFreeBool (P : Nat → Bool) (m : Nat) : Bool :=
  decide (1 ≤ m) && isPSqFreeAux P m m

private theorem isPSqFreeAux_eq_true (P : Nat → Bool) (m : Nat) :
    ∀ b, isPSqFreeAux P m b = true ↔
      (∀ p, p ≤ b → IsPrime p → p ∣ m → P p = true ∧ ¬(p * p ∣ m))
  | 0 => by
    simp [isPSqFreeAux]
    intro hp; have := hp.1; omega
  | b + 1 => by
    unfold isPSqFreeAux
    by_cases h : IsPrime (b + 1) ∧ (b + 1) ∣ m
    · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn), Bool.and_eq_true, Bool.and_eq_true,
          decide_eq_true_eq, isPSqFreeAux_eq_true P m b]
      constructor
      · rintro ⟨⟨hP, hnsq⟩, hall⟩ p hple hp hpd
        by_cases heq : p = b + 1
        · subst heq; exact ⟨hP, hnsq⟩
        · exact hall p (by omega) hp hpd
      · intro hall
        exact ⟨hall (b + 1) (Nat.le_refl _) h.1 h.2, fun p hple hp hpd => hall p (by omega) hp hpd⟩
    · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h), isPSqFreeAux_eq_true P m b]
      constructor
      · intro hall p hple hp hpd
        by_cases heq : p = b + 1
        · subst heq; exact absurd ⟨hp, hpd⟩ h
        · exact hall p (by omega) hp hpd
      · intro hall p hple hp hpd
        exact hall p (by omega) hp hpd

theorem isPSqFreeBool_eq_true (P : Nat → Bool) (m : Nat) :
    isPSqFreeBool P m = true ↔ IsPSqFree P m := by
  unfold isPSqFreeBool IsPSqFree
  rw [Bool.and_eq_true, decide_eq_true_eq, isPSqFreeAux_eq_true]
  constructor
  · rintro ⟨hm1, hall⟩
    exact ⟨hm1, fun p hp hpd => (hall p (Nat.le_of_dvd hm1 hpd) hp hpd).1,
      fun p hp hpp => (hall p (Nat.le_of_dvd hm1 (Nat.dvd_trans (Nat.dvd_mul_right p p) hpp)) hp
        (Nat.dvd_trans (Nat.dvd_mul_right p p) hpp)).2 hpp⟩
  · rintro ⟨hm1, hP, hnsq⟩
    exact ⟨hm1, fun p _ hp hpd => ⟨hP p hp hpd, hnsq p hp⟩⟩

instance decIsPSqFree (P : Nat → Bool) (m : Nat) : Decidable (IsPSqFree P m) :=
  if h : isPSqFreeBool P m = true then isTrue ((isPSqFreeBool_eq_true P m).mp h)
  else isFalse (fun hm => h ((isPSqFreeBool_eq_true P m).mpr hm))

/-- If `m` is squarefree and `∀ p, IsPrime p → p ∣ m → p ∣ x`, then `m ∣ x`. -/
theorem dvd_of_all_prime_dvd : ∀ (m : Nat) (x : Nat), 1 ≤ m →
    (∀ p, IsPrime p → ¬(p * p ∣ m)) →
    (∀ p, IsPrime p → p ∣ m → p ∣ x) → m ∣ x := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro x hm1 hnsq hall
    by_cases hm : m = 1
    · subst hm; exact Nat.one_dvd x
    · obtain ⟨p, hp, hpm⟩ := exists_prime_dvd m (by omega)
      obtain ⟨c, hc⟩ := hpm
      have hc1 : 1 ≤ c := by cases c with | zero => simp at hc; omega | succ _ => exact Nat.zero_lt_succ _
      have hclt : c < m := by
        have : 2 * c ≤ p * c := Nat.mul_le_mul_right c hp.1
        omega
      have hpx : p ∣ x := hall p hp ⟨c, hc⟩
      obtain ⟨y, hy⟩ := hpx
      have hp_nd_c : ¬(p ∣ c) := fun hpc => hnsq p hp (by obtain ⟨t, ht⟩ := hpc; exact ⟨t, by rw [hc, ht]; ac_rfl⟩)
      have hcy : c ∣ y := ih c hclt y hc1
        (fun q hq hqq => hnsq q hq (by rw [hc]; exact Nat.dvd_trans hqq (Nat.dvd_mul_left _ _)))
        (fun q hq hqc => by
          have hqm : q ∣ m := by rw [hc]; exact Nat.dvd_trans hqc (Nat.dvd_mul_left _ _)
          have hqx : q ∣ x := hall q hq hqm
          rw [hy] at hqx
          rcases isPrime_dvd_mul hq hqx with hqp | hqy
          · rcases hp.2 q hqp with h1 | h2
            · have := hq.1; omega
            · subst h2; exact absurd hqc hp_nd_c
          · exact hqy)
      obtain ⟨z, hz⟩ := hcy
      exact ⟨z, by rw [hy, hz, hc]; ac_rfl⟩

/-- Chinese Remainder Theorem for a squarefree modulus `m`: given residues `f p < p` for
    primes `p ∣ m`, there exists a unique `r < m` with `r % p = f p` for all prime `p ∣ m`. -/
theorem crt_sqfree : ∀ (m : Nat) (f : Nat → Nat), 1 ≤ m →
    (∀ p, IsPrime p → ¬(p * p ∣ m)) →
    (∀ p, IsPrime p → p ∣ m → f p < p) →
    ∃ r : Nat, r < m ∧ ∀ p : Nat, IsPrime p → p ∣ m → r % p = f p := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro f hm1 hnsq hlt
    by_cases hm : m = 1
    · subst hm
      refine ⟨0, Nat.zero_lt_one, fun p hp hp1 => ?_⟩
      have := Nat.le_of_dvd Nat.zero_lt_one hp1
      have := hp.1; omega
    · obtain ⟨p, hp, ⟨c, hc⟩⟩ := exists_prime_dvd m (by omega)
      have hc1 : 1 ≤ c := by cases c with | zero => simp at hc; omega | succ _ => exact Nat.zero_lt_succ _
      have hclt : c < m := by
        have : 2 * c ≤ p * c := Nat.mul_le_mul_right c hp.1
        omega
      have hp_nd_c : ¬(p ∣ c) := fun hpc => hnsq p hp (by obtain ⟨t, ht⟩ := hpc; exact ⟨t, by rw [hc, ht]; ac_rfl⟩)
      have hcop : Nat.Coprime p c := isPrime_coprime_of_not_dvd hp hp_nd_c
      obtain ⟨r₁, hr₁lt, hr₁⟩ := ih c hclt f hc1
        (fun q hq hqq => hnsq q hq (by rw [hc]; exact Nat.dvd_trans hqq (Nat.dvd_mul_left _ _)))
        (fun q hq hqc => hlt q hq (by rw [hc]; exact Nat.dvd_trans hqc (Nat.dvd_mul_left _ _)))
      -- Combine `r ≡ f p (mod p)` and `r ≡ r₁ (mod c)` using Bezout: `u * p + v * c = 1`.
      have hbez := bezout_spec p c
      have hgcd : Nat.gcd p c = 1 := hcop
      rw [hgcd] at hbez
      let u := (bezout p c).1
      let v := (bezout p c).2
      let raw : Int := (r₁ : Int) * ((p : Int) * u) + (f p : Int) * ((c : Int) * v)
      let r : Nat := (raw % (m : Int)).toNat
      have hm0 : (0 : Int) < m := by omega
      have hrem_nn : 0 ≤ raw % (m : Int) := Int.emod_nonneg raw (by omega)
      have hrem_lt : raw % (m : Int) < m := Int.emod_lt_of_pos raw hm0
      have hr_int : (r : Int) = raw % (m : Int) := by omega
      refine ⟨r, by omega, fun q hq hqm => ?_⟩
      -- Show `(r : Int) % q = (f q : Int)`
      have hq_pos : (0 : Int) < q := by have := hq.1; omega
      have hqm_int : (q : Int) ∣ (m : Int) := Int.natCast_dvd_natCast.mpr hqm
      have hr_mod_q : (r : Int) % (q : Int) = raw % (q : Int) := by
        rw [hr_int]
        obtain ⟨t, ht⟩ := hqm_int
        have hdiv := Int.mul_ediv_add_emod raw (m : Int)
        have hraw : raw = (q : Int) * (t * (raw / (m : Int))) + raw % (m : Int) := by
          have h1 : (m : Int) * (raw / (m : Int)) = (q : Int) * (t * (raw / (m : Int))) := by rw [ht, Int.mul_assoc]
          omega
        have hm2 : raw % (q : Int) = (raw % (m : Int)) % (q : Int) := by
          have h1 := congrArg (fun z => z % (q : Int)) hraw
          rwa [Int.mul_add_emod_self_left] at h1
        exact hm2.symm
      have hraw_mod : raw % (q : Int) = (f q : Int) := by
        by_cases hqp : q = p
        · subst hqp
          -- raw ≡ f q * (c * v) ≡ f q * (1 - q * u) ≡ f q (mod q)
          have hbez1 : (q : Int) * u + (c : Int) * v = 1 := hbez
          have hcv : (c : Int) * v = 1 - (q : Int) * u := by omega
          have heq : raw = (f q : Int) + (q : Int) * (u * ((r₁ : Int) - (f q : Int))) := by
            dsimp only [raw]; rw [hcv, Int.mul_sub, Int.mul_one, Int.mul_sub, Int.mul_sub]
            have e1 : (r₁ : Int) * ((q : Int) * u) = (q : Int) * (u * (r₁ : Int)) := by ac_rfl
            have e2 : (f q : Int) * ((q : Int) * u) = (q : Int) * (u * (f q : Int)) := by ac_rfl
            rw [e1, e2]; omega
          rw [heq, Int.add_mul_emod_self_left]
          have hflt := hlt q hq hqm
          exact Int.emod_eq_of_lt (by omega) (by omega)
        · have hqc : q ∣ c := by
            rw [hc] at hqm
            rcases isPrime_dvd_mul hq hqm with hqp' | hqc
            · rcases hp.2 q hqp' with h1 | h2
              · have := hq.1; omega
              · exact absurd h2 hqp
            · exact hqc
          obtain ⟨t, ht⟩ := hqc
          have hbez1 : (p : Int) * u + (c : Int) * v = 1 := hbez
          have hpu : (p : Int) * u = 1 - (c : Int) * v := by omega
          have heq : raw = (r₁ : Int) + (q : Int) * ((t : Int) * (v * ((f p : Int) - (r₁ : Int)))) := by
            dsimp only [raw]; rw [hpu, Int.mul_sub, Int.mul_one]
            have hc_int : (c : Int) = (q : Int) * (t : Int) := by
              have := congrArg Int.ofNat ht; simpa [Int.natCast_mul] using this
            rw [hc_int, Int.mul_sub, Int.mul_sub, Int.mul_sub]
            have e1 : (r₁ : Int) * ((q : Int) * (t : Int) * v) = (q : Int) * ((t : Int) * (v * (r₁ : Int))) := by ac_rfl
            have e2 : (f p : Int) * ((q : Int) * (t : Int) * v) = (q : Int) * ((t : Int) * (v * (f p : Int))) := by ac_rfl
            rw [e1, e2]; omega
          rw [heq, Int.add_mul_emod_self_left]
          have hmod_nat := hr₁ q hq ⟨t, ht⟩
          have hmod_int : (r₁ : Int) % (q : Int) = ((r₁ % q : Nat) : Int) := rfl
          rw [hmod_int, hmod_nat]
      have hnat_eq : ((r % q : Nat) : Int) = (f q : Int) := by
        change (r : Int) % (q : Int) = (f q : Int)
        rw [hr_mod_q, hraw_mod]
      exact Int.ofNat.inj hnat_eq

theorem crt_sqfree_unique {m r₁ r₂ : Nat} (hm1 : 1 ≤ m)
    (hnsq : ∀ p, IsPrime p → ¬(p * p ∣ m))
    (hr₁ : r₁ < m) (hr₂ : r₂ < m)
    (heq : ∀ p : Nat, IsPrime p → p ∣ m → r₁ % p = r₂ % p) : r₁ = r₂ := by
  by_cases hle : r₁ ≤ r₂
  · have hdvd : m ∣ (r₂ - r₁) := dvd_of_all_prime_dvd m (r₂ - r₁) hm1 hnsq fun p hp hpm => by
      have hmod := heq p hp hpm
      have hsub : (r₂ - r₁) % p = 0 := by
        have h1 := Nat.div_add_mod r₁ p
        have h2 := Nat.div_add_mod r₂ p
        have hdiff : r₂ - r₁ = p * (r₂ / p - r₁ / p) := by
          have hq : r₁ / p ≤ r₂ / p := Nat.div_le_div_right hle
          rw [Nat.mul_sub]; omega
        rw [hdiff, Nat.mul_mod_right]
      exact Nat.dvd_of_mod_eq_zero hsub
    by_cases h0 : r₂ - r₁ = 0
    · omega
    · have := Nat.le_of_dvd (by omega) hdvd; omega
  · have hdvd : m ∣ (r₁ - r₂) := dvd_of_all_prime_dvd m (r₁ - r₂) hm1 hnsq fun p hp hpm => by
      have hmod := heq p hp hpm
      have hsub : (r₁ - r₂) % p = 0 := by
        have h1 := Nat.div_add_mod r₁ p
        have h2 := Nat.div_add_mod r₂ p
        have hdiff : r₁ - r₂ = p * (r₁ / p - r₂ / p) := by
          have hq : r₂ / p ≤ r₁ / p := Nat.div_le_div_right (by omega)
          rw [Nat.mul_sub]; omega
        rw [hdiff, Nat.mul_mod_right]
      exact Nat.dvd_of_mod_eq_zero hsub
    have := Nat.le_of_dvd (by omega) hdvd; omega

private theorem eq_of_add_sub_mod_zero {p a b : Nat} (ha : a < p) (hb : b < p)
    (h : (a + (p - b)) % p = 0) : a = b := by
  obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero h
  cases t with
  | zero => omega
  | succ t' =>
    cases t' with
    | zero => omega
    | succ t'' =>
      have : p * 2 ≤ p * (t'' + 1 + 1) := Nat.mul_le_mul_left p (by omega)
      omega

private theorem eq_of_sub_add_mod_zero {p a b : Nat} (ha : a < p) (hb : b < p)
    (h : (p - a + b) % p = 0) : a = b := by
  have h' : (b + (p - a)) % p = 0 := by rwa [Nat.add_comm]
  exact (eq_of_add_sub_mod_zero hb ha h').symm

private theorem int_emod_mul_left (a b m : Int) : ((a % m) * b) % m = (a * b) % m := by
  have h := Int.mul_emod a b m
  have h2 := Int.mul_emod (a % m) b m
  rw [h, h2, Int.emod_emod]

private theorem isPSqFree_one (P : Nat → Bool) : IsPSqFree P 1 :=
  ⟨Nat.le_refl 1,
   fun p hp h1 => by have := Nat.le_of_dvd Nat.zero_lt_one h1; have := hp.1; omega,
   fun p hp h1 => by
     have hqp : p ∣ 1 := Nat.dvd_trans (Nat.dvd_mul_right p p) h1
     have := Nat.le_of_dvd Nat.zero_lt_one hqp; have := hp.1; omega⟩

/-! ### 2. The group `D_P = (⨁_{p ∈ P} C_p) ⋊ C_2` -/

/-- Finitely supported functions `f : Nat → Nat` with `f p < p` for `P p = true` and `0` elsewhere. -/
structure KMod (P : Nat → Bool) where
  val : Nat → Nat
  lt_p : ∀ p, P p = true → val p < p
  zero_out : ∀ p, P p = false → val p = 0
  fin_supp : ∃ M : Nat, ∀ p, M ≤ p → val p = 0

namespace KMod

variable {P : Nat → Bool}

theorem ext {f g : KMod P} (h : ∀ p, f.val p = g.val p) : f = g := by
  cases f; cases g; congr; funext p; exact h p

def zero (hP : ∀ p, P p = true → 3 ≤ p) : KMod P where
  val _ := 0
  lt_p p hp := by have := hP p hp; omega
  zero_out _ _ := rfl
  fin_supp := ⟨0, fun _ _ => rfl⟩

def add (hP : ∀ p, P p = true → 3 ≤ p) (f g : KMod P) : KMod P where
  val p := if P p then (f.val p + g.val p) % p else 0
  lt_p p hp := by
    simp only [hp, ↓reduceIte]
    exact Nat.mod_lt _ (by have := hP p hp; omega)
  zero_out p hp := by simp [hp]
  fin_supp := by
    obtain ⟨M₁, h1⟩ := f.fin_supp
    obtain ⟨M₂, h2⟩ := g.fin_supp
    refine ⟨max M₁ M₂, fun p hp => ?_⟩
    have e1 := h1 p (Nat.le_trans (Nat.le_max_left _ _) hp)
    have e2 := h2 p (Nat.le_trans (Nat.le_max_right _ _) hp)
    split <;> simp [e1, e2]

def neg (hP : ∀ p, P p = true → 3 ≤ p) (f : KMod P) : KMod P where
  val p := if P p then (p - f.val p) % p else 0
  lt_p p hp := by
    simp only [hp, ↓reduceIte]
    exact Nat.mod_lt _ (by have := hP p hp; omega)
  zero_out p hp := by simp [hp]
  fin_supp := by
    obtain ⟨M, hM⟩ := f.fin_supp
    refine ⟨M, fun p hp => ?_⟩
    have e := hM p hp
    split <;> simp [e]

/-- Basis element `δ_q` (value `1` at `q`, `0` elsewhere) for `P q = true`. -/
def basis (hP : ∀ p, P p = true → 3 ≤ p) (q : Nat) (hq : P q = true) : KMod P where
  val p := if p = q then 1 else 0
  lt_p p hp := by
    split
    · rename_i heq; subst heq; have := hP p hp; omega
    · have := hP p hp; omega
  zero_out p hp := by
    split
    · rename_i heq; subst heq; rw [hq] at hp; cases hp
    · rfl
  fin_supp := ⟨q + 1, fun p hp => ite_eq_right_iff.mpr (fun heq => by omega)⟩

theorem add_assoc (hP : ∀ p, P p = true → 3 ≤ p) (a b c : KMod P) :
    add hP (add hP a b) c = add hP a (add hP b c) := by
  apply ext; intro p; unfold add; dsimp only
  cases hp : P p
  · rfl
  · simp only [↓reduceIte, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

theorem add_comm (hP : ∀ p, P p = true → 3 ≤ p) (a b : KMod P) :
    add hP a b = add hP b a := by
  apply ext; intro p; unfold add; dsimp only
  cases hp : P p
  · rfl
  · simp only [↓reduceIte, Nat.add_comm]

theorem zero_add (hP : ∀ p, P p = true → 3 ≤ p) (a : KMod P) :
    add hP (zero hP) a = a := by
  apply ext; intro p; unfold add zero; dsimp only
  cases hp : P p
  · exact (a.zero_out p hp).symm
  · simp only [↓reduceIte, Nat.zero_add]
    exact Nat.mod_eq_of_lt (a.lt_p p hp)

theorem add_zero (hP : ∀ p, P p = true → 3 ≤ p) (a : KMod P) :
    add hP a (zero hP) = a := by
  rw [add_comm, zero_add]

theorem add_neg (hP : ∀ p, P p = true → 3 ≤ p) (a : KMod P) :
    add hP a (neg hP a) = zero hP := by
  apply ext; intro p; unfold add neg zero; dsimp only
  cases hp : P p
  · rfl
  · simp only [↓reduceIte, Nat.add_mod_mod]
    have hlt := a.lt_p p hp
    have hsum : a.val p + (p - a.val p) = p := by omega
    rw [hsum, Nat.mod_self]

theorem neg_add_self (hP : ∀ p, P p = true → 3 ≤ p) (a : KMod P) :
    add hP (neg hP a) a = zero hP := by
  rw [add_comm, add_neg]

theorem neg_neg (hP : ∀ p, P p = true → 3 ≤ p) (a : KMod P) :
    neg hP (neg hP a) = a := by
  apply ext; intro p; unfold neg; dsimp only
  cases hp : P p
  · exact (a.zero_out p hp).symm
  · simp only [↓reduceIte]
    have hlt := a.lt_p p hp
    by_cases h0 : a.val p = 0
    · simp [h0]
    · have h1 : (p - a.val p) % p = p - a.val p := Nat.mod_eq_of_lt (by omega)
      rw [h1]
      have h2 : p - (p - a.val p) = a.val p := by omega
      rw [h2]
      exact Nat.mod_eq_of_lt hlt

theorem neg_add (hP : ∀ p, P p = true → 3 ≤ p) (a b : KMod P) :
    neg hP (add hP a b) = add hP (neg hP a) (neg hP b) := by
  -- Prove by uniqueness of additive inverse
  have hsum : add hP (add hP a b) (add hP (neg hP a) (neg hP b)) = zero hP := by
    calc add hP (add hP a b) (add hP (neg hP a) (neg hP b))
        = add hP (add hP a (neg hP a)) (add hP b (neg hP b)) := by
            rw [add_assoc hP, ← add_assoc hP b (neg hP a), add_comm hP b (neg hP a),
                add_assoc hP (neg hP a) b, ← add_assoc hP a (neg hP a)]
      _ = add hP (zero hP) (zero hP) := by rw [add_neg, add_neg]
      _ = zero hP := zero_add hP _
  have h1 := congrArg (add hP (neg hP (add hP a b))) hsum
  rw [← add_assoc, neg_add_self, zero_add, add_zero] at h1
  exact h1.symm

end KMod

/-- Carrier of `D_P = (⨁_{p ∈ P} C_p) ⋊ C_2`, bundled with the proof that `P` consists of odd primes. -/
structure DP (P : Nat → Bool) where
  k : KMod P
  b : Bool

namespace DP

variable {P : Nat → Bool}

@[instance_reducible] def groupInst (hP : ∀ p, P p = true → 3 ≤ p) : Group (DP P) where
  mul x y :=
    if x.b then ⟨KMod.add hP x.k (KMod.neg hP y.k), !y.b⟩
    else ⟨KMod.add hP x.k y.k, y.b⟩
  one := ⟨KMod.zero hP, false⟩
  inv x :=
    if x.b then ⟨x.k, true⟩
    else ⟨KMod.neg hP x.k, false⟩
  mul_assoc x y z := by
    cases x with | mk xk xb => cases y with | mk yk yb => cases z with | mk zk zb =>
    cases xb <;> cases yb <;> cases zb <;> simp [KMod.add_assoc, KMod.neg_add, KMod.neg_neg]
  one_mul x := by
    cases x with | mk xk xb => cases xb <;> simp [KMod.zero_add]
  mul_one x := by
    cases x with | mk xk xb =>
    cases xb
    · simp [KMod.add_zero]
    · have hneg0 : KMod.neg hP (KMod.zero hP) = KMod.zero hP := by
        apply KMod.ext; intro p; unfold KMod.neg KMod.zero; dsimp only
        cases P p <;> simp
      simp [hneg0, KMod.add_zero]
  inv_mul_cancel x := by
    cases x with | mk xk xb => cases xb <;> simp [KMod.neg_add_self, KMod.add_neg]
  mul_inv_cancel x := by
    cases x with | mk xk xb => cases xb <;> simp [KMod.add_neg]

theorem pow_false (hP : ∀ p, P p = true → 3 ≤ p) (f : KMod P) (n : Nat) :
    letI := groupInst hP
    (Group.pow (⟨f, false⟩ : DP P) n).b = false ∧
    ∀ p, P p = true → (Group.pow (⟨f, false⟩ : DP P) n).k.val p = (n * f.val p) % p := by
  letI := groupInst hP
  induction n with
  | zero =>
    refine ⟨rfl, fun p _ => ?_⟩
    change (0 : Nat) = (0 * f.val p) % p; simp
  | succ n ih =>
    have hstep : Group.pow (⟨f, false⟩ : DP P) (n + 1) =
        ⟨KMod.add hP (Group.pow (⟨f, false⟩ : DP P) n).k f, false⟩ := by
      change (if (Group.pow (⟨f, false⟩ : DP P) n).b then _ else _) = _
      rw [ih.1]; rfl
    refine ⟨by rw [hstep], fun p hp => ?_⟩
    rw [hstep]; dsimp only
    unfold KMod.add; dsimp only
    rw [hp]; simp only [↓reduceIte, ih.2 p hp, Nat.mod_add_mod]
    rw [Nat.succ_mul]


/-- Every element of `D_P` has finite order `M ≥ 1` whose prime factors all lie in `{2} ∪ P`. -/
theorem exists_order_in_S (hP : ∀ p, P p = true → IsPrime p ∧ 3 ≤ p) :
    let hP3 : ∀ p, P p = true → 3 ≤ p := fun p hp => (hP p hp).2
    letI := groupInst hP3
    ∀ g : DP P, ∃ M : Nat, 1 ≤ M ∧ Group.pow g M = Group.one ∧
      ∀ q : Nat, IsPrime q → q ∣ M → q = 2 ∨ P q = true := by
  intro hP3
  letI := groupInst hP3
  intro ⟨f, b⟩
  cases b with
  | true =>
    refine ⟨2, by omega, ?_, fun q hq hq2 => ?_⟩
    · change Group.mul (Group.mul (⟨KMod.zero hP3, false⟩ : DP P) ⟨f, true⟩) ⟨f, true⟩ = ⟨KMod.zero hP3, false⟩
      have h1 : Group.mul (⟨KMod.zero hP3, false⟩ : DP P) ⟨f, true⟩ = ⟨f, true⟩ := Group.one_mul _
      rw [h1]
      change (⟨KMod.add hP3 f (KMod.neg hP3 f), !true⟩ : DP P) = ⟨KMod.zero hP3, false⟩
      simp [KMod.add_neg]
    · rcases isPrime_two.2 q hq2 with h1 | h2
      · have := hq.1; omega
      · exact Or.inl h2
  | false =>
    obtain ⟨B, hB⟩ := f.fin_supp
    let prodP : Nat → Nat := Nat.rec 1 (fun i acc => if P i then acc * i else acc)
    have hprod_pos : ∀ r, 1 ≤ prodP r := by
      intro r; induction r with
      | zero => exact Nat.le_refl 1
      | succ r ih =>
        change 1 ≤ if P r then prodP r * r else prodP r
        cases hPr : P r
        · simp [ih]
        · simp only [↓reduceIte]; exact Nat.mul_pos ih (by have := hP3 r hPr; omega)
    have hprod_dvd : ∀ r p, p < r → P p = true → p ∣ prodP r := by
      intro r
      induction r with
      | zero => intro p hp; omega
      | succ r ih =>
        intro p hp hPp
        change p ∣ if P r then prodP r * r else prodP r
        by_cases hpr : p = r
        · subst hpr; simp [hPp]; exact Nat.dvd_mul_left _ _
        · cases hPr : P r
          · simp; exact ih p (by omega) hPp
          · simp; exact Nat.dvd_trans (ih p (by omega) hPp) (Nat.dvd_mul_right _ _)
    have hprod_primes : ∀ r q, IsPrime q → q ∣ prodP r → P q = true := by
      intro r
      induction r with
      | zero =>
        intro q hq hq1; have := Nat.le_of_dvd Nat.zero_lt_one hq1; have := hq.1; omega
      | succ r ih =>
        intro q hq hqd
        change q ∣ (if P r then prodP r * r else prodP r) at hqd
        cases hPr : P r
        · simp [hPr] at hqd; exact ih q hq hqd
        · simp [hPr] at hqd
          rcases isPrime_dvd_mul hq hqd with h1 | h2
          · exact ih q hq h1
          · rcases (hP r hPr).1.2 q h2 with hq1 | hqr
            · have := hq.1; omega
            · rwa [hqr]
    refine ⟨prodP B, hprod_pos B, ?_, fun q hq hqd => Or.inr (hprod_primes B q hq hqd)⟩
    have hpow := pow_false hP3 f (prodP B)
    cases hres : Group.pow (⟨f, false⟩ : DP P) (prodP B) with
    | mk k' b' =>
      have hb' : b' = false := by rw [hres] at hpow; exact hpow.1
      subst hb'
      congr 1
      apply KMod.ext; intro p
      cases hPp : P p
      · exact k'.zero_out p hPp
      · have hv := hpow.2 p hPp
        rw [hres] at hv; dsimp only at hv
        rw [hv]
        by_cases hpB : p < B
        · obtain ⟨t, ht⟩ := hprod_dvd B p hpB hPp
          rw [ht, Nat.mul_assoc, Nat.mul_mod_right]; rfl
        · rw [hB p (by omega), Nat.mul_zero, Nat.zero_mod]; rfl

/-! ### 3. Explicit families of finite-index subgroups of `D_P` -/

/-- Normal subgroup `K_m × {false}` of index `2 * m` for `P`-squarefree `m ≥ 1`. -/
def normalSub (hP3 : ∀ p, P p = true → 3 ≤ p) (m : Nat) :
    letI := groupInst hP3
    Subgroup (DP P) := by
  letI := groupInst hP3
  exact {
    mem := fun x => x.b = false ∧ ∀ p, IsPrime p → p ∣ m → x.k.val p = 0
    one_mem := ⟨rfl, fun _ _ _ => rfl⟩
    mul_mem := by
      rintro ⟨f₁, b₁⟩ ⟨f₂, b₂⟩ ⟨hb1, h1⟩ ⟨hb2, h2⟩
      subst hb1; subst hb2
      refine ⟨rfl, fun p hp hpm => ?_⟩
      change (KMod.add hP3 f₁ f₂).val p = 0
      unfold KMod.add; dsimp only
      rw [h1 p hp hpm, h2 p hp hpm]; split <;> simp
    inv_mem := by
      rintro ⟨f, b⟩ ⟨hb, h1⟩
      subst hb
      refine ⟨rfl, fun p hp hpm => ?_⟩
      change (KMod.neg hP3 f).val p = 0
      unfold KMod.neg; dsimp only
      rw [h1 p hp hpm]; split <;> simp
  }

theorem normalSub_isNormal (hP3 : ∀ p, P p = true → 3 ≤ p) (m : Nat) :
    letI := groupInst hP3
    (normalSub hP3 m).IsNormal := by
  letI := groupInst hP3
  rintro ⟨g, bg⟩ ⟨h, bh⟩ ⟨hbh, hh⟩
  subst hbh
  cases bg with
  | false =>
    refine ⟨rfl, fun p hp hpm => ?_⟩
    change (KMod.add hP3 (KMod.add hP3 g h) (KMod.neg hP3 g)).val p = 0
    rw [KMod.add_comm hP3 g h, KMod.add_assoc, KMod.add_neg, KMod.add_zero]
    exact hh p hp hpm
  | true =>
    refine ⟨rfl, fun p hp hpm => ?_⟩
    change (KMod.add hP3 (KMod.add hP3 g (KMod.neg hP3 h)) (KMod.neg hP3 g)).val p = 0
    rw [KMod.add_comm hP3 g _, KMod.add_assoc, KMod.add_neg, KMod.add_zero]
    unfold KMod.neg; dsimp only
    rw [hh p hp hpm]; split <;> simp

/-- Reflection subgroup `H_{m, r}` of index `m` for `P`-squarefree `m ≥ 1` and `r < m`. -/
def reflSub (hP3 : ∀ p, P p = true → 3 ≤ p) (m r : Nat) :
    letI := groupInst hP3
    Subgroup (DP P) := by
  letI := groupInst hP3
  exact {
    mem := fun x =>
      if x.b then ∀ p, IsPrime p → p ∣ m → x.k.val p = r % p
      else ∀ p, IsPrime p → p ∣ m → x.k.val p = 0
    one_mem := fun _ _ _ => rfl
    mul_mem := by
      rintro ⟨f₁, b₁⟩ ⟨f₂, b₂⟩ h1 h2
      cases b₁ <;> cases b₂
      · intro p hp hpm
        have e1 : f₁.val p = 0 := h1 p hp hpm
        have e2 : f₂.val p = 0 := h2 p hp hpm
        change (KMod.add hP3 f₁ f₂).val p = 0
        unfold KMod.add; dsimp only; rw [e1, e2]; split <;> simp
      · intro p hp hpm
        have e1 : f₁.val p = 0 := h1 p hp hpm
        have e2 : f₂.val p = r % p := h2 p hp hpm
        change (KMod.add hP3 f₁ f₂).val p = r % p
        unfold KMod.add; dsimp only
        cases hPp : P p
        · have h0 := f₂.zero_out p hPp; rw [e2] at h0; exact h0.symm
        · simp only [↓reduceIte, e1, e2, Nat.zero_add, Nat.mod_mod]
      · intro p hp hpm
        have e1 : f₁.val p = r % p := h1 p hp hpm
        have e2 : f₂.val p = 0 := h2 p hp hpm
        change (KMod.add hP3 f₁ (KMod.neg hP3 f₂)).val p = r % p
        unfold KMod.add KMod.neg; dsimp only
        cases hPp : P p
        · have h0 := f₁.zero_out p hPp; rw [e1] at h0; exact h0.symm
        · simp only [↓reduceIte, e1, e2, Nat.sub_zero, Nat.mod_self, Nat.add_zero, Nat.mod_mod]
      · intro p hp hpm
        have e1 : f₁.val p = r % p := h1 p hp hpm
        have e2 : f₂.val p = r % p := h2 p hp hpm
        change (KMod.add hP3 f₁ (KMod.neg hP3 f₂)).val p = 0
        unfold KMod.add KMod.neg; dsimp only
        cases hPp : P p
        · rfl
        · simp only [↓reduceIte, e1, e2, Nat.add_mod_mod]
          have hlt : r % p < p := Nat.mod_lt r (by have := hp.1; omega)
          have hsum : r % p + (p - r % p) = p := by omega
          rw [hsum, Nat.mod_self]
    inv_mem := by
      rintro ⟨f, b⟩ h1
      cases b
      · intro p hp hpm
        have e1 : f.val p = 0 := h1 p hp hpm
        change (KMod.neg hP3 f).val p = 0
        unfold KMod.neg; dsimp only; rw [e1]; split <;> simp
      · exact h1
  }

theorem reflSub_isNormal_iff (hP : ∀ p, P p = true → IsPrime p ∧ 3 ≤ p)
    {m r : Nat} (hm : IsPSqFree P m) :
    let hP3 := fun p hp => (hP p hp).2
    letI := groupInst hP3
    (reflSub hP3 m r).IsNormal ↔ m = 1 := by
  intro hP3
  letI := groupInst hP3
  constructor
  · intro hnorm
    exact Classical.byContradiction fun hm1 => by
      obtain ⟨p, hp, hpm⟩ := exists_prime_dvd m (by have := hm.1; omega)
      have hPp : P p = true := hm.2.1 p hp hpm
      have hp3 : 3 ≤ p := (hP p hPp).2
      -- Build an element `(a, true) ∈ reflSub hP3 m r` using `crt_sqfree` or simply `(a, true)` with `a.val q = r % q` for `q ∣ m`
      let a : KMod P := {
        val := fun q => if IsPrime q ∧ q ∣ m then r % q else 0
        lt_p := fun q hq => by
          split
          · exact Nat.mod_lt r (by have := hP3 q hq; omega)
          · have := hP3 q hq; omega
        zero_out := fun q hq => by
          split
          · rename_i h; exfalso; have := hm.2.1 q h.1 h.2; rw [this] at hq; cases hq
          · rfl
        fin_supp := ⟨m + 1, fun q hq => by
          split
          · rename_i h; exfalso; have := Nat.le_of_dvd hm.1 h.2; omega
          · rfl⟩
      }
      have ha_mem : (reflSub hP3 m r).mem ⟨a, true⟩ := by
        intro q hq hqm; dsimp only [a]; simp [hq, hqm]
      -- Conjugate `(a, true)` by `(basis p, false)`: gives `(2 * basis p + a, true) ∈ reflSub`!
      let g : DP P := ⟨KMod.basis hP3 p hPp, false⟩
      have hconj := hnorm g ⟨a, true⟩ ha_mem
      -- Evaluate at `p`: `(1 + r % p + 1) % p = r % p`, impossible since `p ≥ 3`!
      have hval := hconj p hp hpm
      change (KMod.add hP3 (KMod.add hP3 (KMod.basis hP3 p hPp) a) (KMod.neg hP3 (KMod.neg hP3 (KMod.basis hP3 p hPp)))).val p = r % p at hval
      rw [KMod.neg_neg] at hval
      unfold KMod.add KMod.basis at hval
      dsimp only [a] at hval
      simp only [hPp, hp, hpm, and_self, ↓reduceIte, Nat.mod_add_mod] at hval
      -- `(1 + r % p + 1) % p = r % p` ⟹ `2 % p = 0`, contradicting `p ≥ 3`!
      have hlt : r % p < p := Nat.mod_lt r (by omega)
      have h2 : (r % p + 2) % p = r % p := by
        have : 1 + r % p + 1 = r % p + 2 := by omega
        rwa [this] at hval
      by_cases hcase : r % p + 2 < p
      · rw [Nat.mod_eq_of_lt hcase] at h2; omega
      · have hsub : r % p + 2 = p + (r % p + 2 - p) := by omega
        have hlt2 : r % p + 2 - p < p := by omega
        rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt hlt2] at h2
        omega
  · intro hm1; subst hm1
    intro g h _
    dsimp only [reflSub]
    cases (Group.mul (Group.mul g h) (Group.inv g)).b <;>
    · intro p hp hp1; have := Nat.le_of_dvd Nat.zero_lt_one hp1; have := hp.1; omega

/-- Helper: cosets of `K_m` in `KMod P` are in bijection with `Fin m`. -/
private def mkMod (hP3 : ∀ p, P p = true → 3 ≤ p) {m : Nat} (hm : IsPSqFree P m) (r : Nat) : KMod P where
  val p := if IsPrime p ∧ p ∣ m then r % p else 0
  lt_p p hp := by
    split
    · exact Nat.mod_lt r (by have := hP3 p hp; omega)
    · have := hP3 p hp; omega
  zero_out p hp := by
    split
    · rename_i h; exfalso; have := hm.2.1 p h.1 h.2; rw [this] at hp; cases hp
    · rfl
  fin_supp := ⟨m + 1, fun p hp => by
    split
    · rename_i h; exfalso; have := Nat.le_of_dvd hm.1 h.2; omega
    · rfl⟩

private theorem normalSub_hasIndex (hP : ∀ p, P p = true → IsPrime p ∧ 3 ≤ p)
    {m : Nat} (hm : IsPSqFree P m) :
    let hP3 := fun p hp => (hP p hp).2
    letI := groupInst hP3
    Subgroup.HasIndex (normalSub hP3 m) (2 * m) := by
  intro hP3
  letI := groupInst hP3
  -- Map `(f, b)` to `(r, b)` where `r < m` is the unique CRT lift of `(f.val p)_{p ∣ m}`
  have hcrt : ∀ f : KMod P, ∃ r : Nat, r < m ∧ ∀ p, IsPrime p → p ∣ m → r % p = f.val p := fun f =>
    crt_sqfree m f.val hm.1 hm.2.2 (fun p hp hpm => f.lt_p p (hm.2.1 p hp hpm))
  let toFin : Subgroup.LeftCoset (normalSub hP3 m) → Fin 2 × Fin m :=
    Quotient.lift (fun x =>
      let r := Classical.choose (hcrt x.k)
      have hr := Classical.choose_spec (hcrt x.k)
      (⟨if x.b then 1 else 0, by split <;> omega⟩, ⟨r, hr.1⟩))
      (fun x y hxy => by
        -- `x⁻¹ * y ∈ normalSub m` means `x.b = y.b` and `x.k.val p = y.k.val p` for all prime `p ∣ m`
        have hrel : (Group.mul (Group.inv x) y).b = false ∧
            ∀ p, IsPrime p → p ∣ m → (Group.mul (Group.inv x) y).k.val p = 0 := hxy
        have hbeq : x.b = y.b := by
          cases x with | mk xk xb => cases y with | mk yk yb =>
          cases xb <;> cases yb
          · rfl
          · cases hrel.1
          · cases hrel.1
          · rfl
        have hkeq : ∀ p, IsPrime p → p ∣ m → x.k.val p = y.k.val p := by
          intro p hp hpm
          have hv := hrel.2 p hp hpm
          have hPp := hm.2.1 p hp hpm
          have hlt1 := x.k.lt_p p hPp
          have hlt2 := y.k.lt_p p hPp
          cases x with | mk xk xb => cases y with | mk yk yb =>
          cases xb
          · have hv' : (KMod.add hP3 (KMod.neg hP3 xk) yk).val p = 0 := hv
            unfold KMod.add KMod.neg at hv'; simp only [hPp, ↓reduceIte, Nat.mod_add_mod] at hv'
            exact eq_of_sub_add_mod_zero hlt1 hlt2 hv'
          · have hv' : (KMod.add hP3 xk (KMod.neg hP3 yk)).val p = 0 := hv
            unfold KMod.add KMod.neg at hv'; simp only [hPp, ↓reduceIte, Nat.add_mod_mod] at hv'
            exact eq_of_add_sub_mod_zero hlt1 hlt2 hv'
        have hr1 := Classical.choose_spec (hcrt x.k)
        have hr2 := Classical.choose_spec (hcrt y.k)
        have hreq := crt_sqfree_unique hm.1 hm.2.2 hr1.1 hr2.1 fun p hp hpm => by
          rw [hr1.2 p hp hpm, hr2.2 p hp hpm, hkeq p hp hpm]
        exact Prod.ext (Fin.ext (by rw [hbeq])) (Fin.ext hreq))
  let fromFin : Fin 2 × Fin m → Subgroup.LeftCoset (normalSub hP3 m) := fun ⟨bi, ri⟩ =>
    Quotient.mk (Subgroup.leftCosetSetoid (normalSub hP3 m)) ⟨mkMod hP3 hm ri.val, bi.val == 1⟩
  have ePair : Equiv (Subgroup.LeftCoset (normalSub hP3 m)) (Fin 2 × Fin m) := {
    toFun := toFin
    invFun := fromFin
    left_inv := fun q => by
      induction q using Quotient.ind with | _ x =>
      apply Quotient.sound
      have hr := Classical.choose_spec (hcrt x.k)
      cases x with | mk xk xb =>
      cases xb
      · refine ⟨rfl, fun p hp hpm => ?_⟩
        have hPp := hm.2.1 p hp hpm
        have hreq : Classical.choose (hcrt xk) % p = xk.val p := hr.2 p hp hpm
        change (KMod.add hP3 (KMod.neg hP3 (mkMod hP3 hm (Classical.choose (hcrt xk)))) xk).val p = 0
        unfold KMod.add KMod.neg mkMod; simp only [hPp, hp, hpm, and_self, ↓reduceIte, hreq, Nat.mod_add_mod]
        have hlt := xk.lt_p p hPp
        have hsum : p - xk.val p + xk.val p = p := by omega
        rw [hsum, Nat.mod_self]
      · refine ⟨rfl, fun p hp hpm => ?_⟩
        have hPp := hm.2.1 p hp hpm
        have hreq : Classical.choose (hcrt xk) % p = xk.val p := hr.2 p hp hpm
        change (KMod.add hP3 (mkMod hP3 hm (Classical.choose (hcrt xk))) (KMod.neg hP3 xk)).val p = 0
        unfold KMod.add KMod.neg mkMod; simp only [hPp, hp, hpm, and_self, ↓reduceIte, hreq, Nat.add_mod_mod]
        have hlt := xk.lt_p p hPp
        have hsum : xk.val p + (p - xk.val p) = p := by omega
        rw [hsum, Nat.mod_self]
    right_inv := fun ⟨bi, ri⟩ => by
      dsimp only [toFin, fromFin]
      have hbi : (if (bi.val == 1) = true then (1 : Nat) else 0) = bi.val := by
        have := bi.isLt; cases h : bi.val with | zero => rfl | succ k => cases k with | zero => rfl | succ _ => omega
      apply Prod.ext
      · exact Fin.ext hbi
      · apply Fin.ext
        change Classical.choose (hcrt (mkMod hP3 hm ri.val)) = ri.val
        have hr := Classical.choose_spec (hcrt (mkMod hP3 hm ri.val))
        exact crt_sqfree_unique hm.1 hm.2.2 hr.1 ri.isLt fun p hp hpm => by
          have := hr.2 p hp hpm; unfold mkMod at this; simp only [hp, hpm, and_self, ↓reduceIte] at this; exact this
  }
  exact ⟨ePair.trans (Equiv.finProd 2 m)⟩

private theorem reflSub_hasIndex (hP : ∀ p, P p = true → IsPrime p ∧ 3 ≤ p)
    {m r : Nat} (hm : IsPSqFree P m) :
    let hP3 := fun p hp => (hP p hp).2
    letI := groupInst hP3
    Subgroup.HasIndex (reflSub hP3 m r) m := by
  intro hP3
  letI := groupInst hP3
  -- Every coset `(f, b) H_{m,r}` has a unique representative `(f', false)` with `f'.val p` determined:
  -- For `(f, false)`, residue at `p` is `f.val p`.
  -- For `(f, true)`, `(f, true) * (r, true) = (f - r, false)`, wait: `(f, false)⁻¹ * (g, true) = (g - f, true) ∈ H` iff `g - f ≡ r (mod p)`,
  -- i.e. `f ≡ g - r (mod p)`!
  -- So the invariant of `(x.k, x.b)` is: `inv_p(x) = if x.b then (x.k.val p + (p - r % p)) % p else x.k.val p`!
  let invVal (x : DP P) (p : Nat) : Nat :=
    if x.b then (x.k.val p + (p - r % p)) % p else x.k.val p
  have hcrt : ∀ x : DP P, ∃ t : Nat, t < m ∧ ∀ p, IsPrime p → p ∣ m → t % p = invVal x p := fun x =>
    crt_sqfree m (invVal x) hm.1 hm.2.2 fun p hp hpm => by
      have hPp := hm.2.1 p hp hpm
      dsimp only [invVal]
      cases x.b
      · exact x.k.lt_p p hPp
      · exact Nat.mod_lt _ (by have := hp.1; omega)
  let toFin : Subgroup.LeftCoset (reflSub hP3 m r) → Fin m :=
    Quotient.lift (fun x => ⟨Classical.choose (hcrt x), (Classical.choose_spec (hcrt x)).1⟩)
      (fun x y hxy => by
        have hr1 := Classical.choose_spec (hcrt x)
        have hr2 := Classical.choose_spec (hcrt y)
        apply Fin.ext
        exact crt_sqfree_unique hm.1 hm.2.2 hr1.1 hr2.1 fun p hp hpm => by
          rw [hr1.2 p hp hpm, hr2.2 p hp hpm]
          have hPp := hm.2.1 p hp hpm
          have hp3 : 3 ≤ p := (hP p hPp).2
          have hxlt := x.k.lt_p p hPp
          have hylt := y.k.lt_p p hPp
          have hrlt : r % p < p := Nat.mod_lt r (by omega)
          dsimp only [invVal]
          cases x with | mk xk xb => cases y with | mk yk yb =>
          cases xb <;> cases yb
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hv : (KMod.add hP3 (KMod.neg hP3 xk) yk).val p = 0 := hxy p hp hpm
            unfold KMod.add KMod.neg at hv; simp only [hPp, ↓reduceIte, Nat.mod_add_mod] at hv
            exact eq_of_sub_add_mod_zero hxlt hylt hv
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hv : (KMod.add hP3 (KMod.neg hP3 xk) yk).val p = r % p := hxy p hp hpm
            unfold KMod.add KMod.neg at hv; simp only [hPp, ↓reduceIte, Nat.mod_add_mod] at hv
            have h1 : (p - xk.val p + yk.val p + (p - r % p)) % p = (r % p + (p - r % p)) % p := by
              rw [← Nat.mod_add_mod, hv]
            have h2 : (r % p + (p - r % p)) % p = 0 := by
              have hs : r % p + (p - r % p) = p := by omega
              rw [hs, Nat.mod_self]
            rw [h2] at h1
            have h3 : (p - xk.val p + (yk.val p + (p - r % p)) % p) % p = 0 := by
              rw [Nat.add_mod_mod, ← Nat.add_assoc]; exact h1
            exact eq_of_sub_add_mod_zero hxlt (Nat.mod_lt _ (by omega)) h3
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hv : (KMod.add hP3 xk (KMod.neg hP3 yk)).val p = r % p := hxy p hp hpm
            unfold KMod.add KMod.neg at hv; simp only [hPp, ↓reduceIte, Nat.add_mod_mod] at hv
            have h1 : (xk.val p + (p - yk.val p) + (p - r % p)) % p = (r % p + (p - r % p)) % p := by
              rw [← Nat.mod_add_mod, hv]
            have h2 : (r % p + (p - r % p)) % p = 0 := by
              have hs : r % p + (p - r % p) = p := by omega
              rw [hs, Nat.mod_self]
            rw [h2] at h1
            have h3 : ((xk.val p + (p - r % p)) % p + (p - yk.val p)) % p = 0 := by
              rw [Nat.mod_add_mod]
              have : xk.val p + (p - r % p) + (p - yk.val p) = xk.val p + (p - yk.val p) + (p - r % p) := by omega
              rw [this]; exact h1
            exact eq_of_add_sub_mod_zero (Nat.mod_lt _ (by omega)) hylt h3
          · simp only [↓reduceIte]
            have hv : (KMod.add hP3 xk (KMod.neg hP3 yk)).val p = 0 := hxy p hp hpm
            unfold KMod.add KMod.neg at hv; simp only [hPp, ↓reduceIte, Nat.add_mod_mod] at hv
            rw [eq_of_add_sub_mod_zero hxlt hylt hv])
  let fromFin : Fin m → Subgroup.LeftCoset (reflSub hP3 m r) := fun ri =>
    Quotient.mk (Subgroup.leftCosetSetoid (reflSub hP3 m r)) ⟨mkMod hP3 hm ri.val, false⟩
  refine ⟨{
    toFun := toFin
    invFun := fromFin
    left_inv := fun q => by
      induction q using Quotient.ind with | _ x =>
      apply Quotient.sound
      have hr := Classical.choose_spec (hcrt x)
      cases x with | mk xk xb =>
      cases xb
      · intro p hp hpm
        have hPp := hm.2.1 p hp hpm
        have hreq : Classical.choose (hcrt ⟨xk, false⟩) % p = xk.val p := hr.2 p hp hpm
        change (KMod.add hP3 (KMod.neg hP3 (mkMod hP3 hm (Classical.choose (hcrt ⟨xk, false⟩)))) xk).val p = 0
        unfold KMod.add KMod.neg mkMod; simp only [hPp, hp, hpm, and_self, ↓reduceIte, hreq, Nat.mod_add_mod]
        have hlt := xk.lt_p p hPp
        have hsum : p - xk.val p + xk.val p = p := by omega
        rw [hsum, Nat.mod_self]
      · intro p hp hpm
        have hPp := hm.2.1 p hp hpm
        have hreq : Classical.choose (hcrt ⟨xk, true⟩) % p = (xk.val p + (p - r % p)) % p := hr.2 p hp hpm
        change (KMod.add hP3 (KMod.neg hP3 (mkMod hP3 hm (Classical.choose (hcrt ⟨xk, true⟩)))) xk).val p = r % p
        unfold KMod.add KMod.neg mkMod; simp only [hPp, hp, hpm, and_self, ↓reduceIte, hreq, Nat.mod_add_mod]
        have hp3 := hP3 p hPp
        have hxlt := xk.lt_p p hPp
        have hrlt : r % p < p := Nat.mod_lt r (by omega)
        let s := (xk.val p + (p - r % p)) % p
        have hs_lt : s < p := Nat.mod_lt _ (by omega)
        have h1 : (p - s + xk.val p + (p - r % p)) % p = 0 := by
          have heq : p - s + xk.val p + (p - r % p) = (p - s) + (xk.val p + (p - r % p)) := by omega
          rw [heq, ← Nat.add_mod_mod]
          have heq2 : p - s + s = p := by omega
          rw [heq2, Nat.mod_self]
        have h2 : ((p - s + xk.val p) % p + (p - r % p)) % p = 0 := by
          rw [Nat.mod_add_mod]; exact h1
        exact eq_of_add_sub_mod_zero (Nat.mod_lt _ (by omega)) hrlt h2
    right_inv := fun ri => by
      dsimp only [toFin, fromFin]
      apply Fin.ext
      change Classical.choose (hcrt ⟨mkMod hP3 hm ri.val, false⟩) = ri.val
      have hr := Classical.choose_spec (hcrt ⟨mkMod hP3 hm ri.val, false⟩)
      exact crt_sqfree_unique hm.1 hm.2.2 hr.1 ri.isLt fun p hp hpm => by
        have := hr.2 p hp hpm
        dsimp only [invVal] at this; unfold mkMod at this
        simp only [Bool.false_eq_true, ↓reduceIte, hp, hpm, and_self] at this
        exact this
  }⟩

/-! ### 4. Complete classification of finite-index subgroups of `D_P` -/

/-- Every finite-index subgroup `H ≤ D_P` is either `normalSub m` (for a unique `P`-squarefree `m`)
    or `reflSub m r` (for a unique `P`-squarefree `m` and unique `r < m`). -/
theorem classify_subgroup (hP : ∀ p, P p = true → IsPrime p ∧ 3 ≤ p)
    (H : letI := groupInst (fun p hp => (hP p hp).2); Subgroup (DP P))
    {idx : Nat} (hidx : letI := groupInst (fun p hp => (hP p hp).2); Subgroup.HasIndex H idx) :
    let hP3 := fun p hp => (hP p hp).2
    letI := groupInst hP3
    (∃ m : Nat, IsPSqFree P m ∧ H = normalSub hP3 m) ∨
    (∃ m r : Nat, IsPSqFree P m ∧ r < m ∧ H = reflSub hP3 m r) := by
  intro hP3
  letI := groupInst hP3
  obtain ⟨e⟩ := hidx
  -- Step 1: For any prime `p` with `P p = true` and `p > idx`, `(basis p, false) ∈ H`!
  have hlarge_in : ∀ p : Nat, (hp : P p = true) → idx < p → H.mem ⟨KMod.basis hP3 p hp, false⟩ := by
    intro p hp hgt
    -- Pigeonhole on powers `0, 1, ..., idx` of `g = (basis p, false)` in `LeftCoset H ≃ Fin idx`
    let g : DP P := ⟨KMod.basis hP3 p hp, false⟩
    have hnot_inj : ¬(∀ i j : Fin (idx + 1),
        e.toFun (Quotient.mk (Subgroup.leftCosetSetoid H) (Group.pow g i.val)) =
        e.toFun (Quotient.mk (Subgroup.leftCosetSetoid H) (Group.pow g j.val)) → i = j) := by
      intro hinj; have := Equiv.le_of_inj_fin _ hinj; omega
    have hex : ∃ i j : Fin (idx + 1), i.val < j.val ∧
        Quotient.mk (Subgroup.leftCosetSetoid H) (Group.pow g i.val) =
        Quotient.mk (Subgroup.leftCosetSetoid H) (Group.pow g j.val) :=
      Classical.byContradiction fun hno => hnot_inj fun i j heq =>
        Classical.byContradiction fun hne => by
          have hq : Quotient.mk (Subgroup.leftCosetSetoid H) (Group.pow g i.val) =
                    Quotient.mk (Subgroup.leftCosetSetoid H) (Group.pow g j.val) := by
            have := congrArg e.invFun heq; rwa [e.left_inv, e.left_inv] at this
          have hne' : i.val ≠ j.val := fun hv => hne (Fin.ext hv)
          by_cases hlt : i.val < j.val
          · exact hno ⟨i, j, hlt, hq⟩
          · exact hno ⟨j, i, by omega, hq.symm⟩
    obtain ⟨i, j, hij, hq⟩ := hex
    have hrel : H.mem (Group.mul (Group.inv (Group.pow g i.val)) (Group.pow g j.val)) := Quotient.exact hq
    have hpow_diff : Group.mul (Group.inv (Group.pow g i.val)) (Group.pow g j.val) = Group.pow g (j.val - i.val) := by
      have hj : j.val = i.val + (j.val - i.val) := by omega
      have h1 : Group.pow g j.val = Group.mul (Group.pow g i.val) (Group.pow g (j.val - i.val)) := by
        rw [← Group.pow_add, ← hj]
      rw [h1, ← Group.mul_assoc, Group.inv_mul_cancel, Group.one_mul]
    rw [hpow_diff] at hrel
    -- Now `1 ≤ d := j - i ≤ idx < p`, so `gcd(d, p) = 1`, hence `∃ u, (u * d) % p = 1`, so `g ∈ H`!
    let d := j.val - i.val
    have hd1 : 1 ≤ d := by omega
    have hdlt : d < p := by have := j.isLt; omega
    have hndvd : ¬(p ∣ d) := fun hdvd => by have := Nat.le_of_dvd hd1 hdvd; omega
    have hcop : Nat.Coprime p d := isPrime_coprime_of_not_dvd (hP p hp).1 hndvd
    have hbez := bezout_spec p d
    have hgcd : Nat.gcd p d = 1 := hcop
    rw [hgcd] at hbez
    let v := (bezout p d).2
    let u : Nat := (v % (p : Int)).toNat
    have hp0 : (0 : Int) < p := by have := (hP p hp).2; omega
    have hv_nn : 0 ≤ v % (p : Int) := Int.emod_nonneg v (by omega)
    have hu_int : (u : Int) = v % (p : Int) := by omega
    have hud_mod : (u * d) % p = 1 := by
      have h1 : ((u : Int) * (d : Int)) % (p : Int) = (v * (d : Int)) % (p : Int) := by
        rw [hu_int, int_emod_mul_left]
      have hvd : v * (d : Int) = 1 - (p : Int) * (bezout p d).1 := by
        have hcomm : (d : Int) * v = v * (d : Int) := Int.mul_comm _ _
        have h1' : (p : Int) * (bezout p d).1 + v * (d : Int) = 1 := by rw [← hcomm]; exact hbez
        omega
      rw [hvd] at h1
      have h2 : (1 - (p : Int) * (bezout p d).1) % (p : Int) = 1 := by
        have : 1 - (p : Int) * (bezout p d).1 = 1 + (p : Int) * (-(bezout p d).1) := by rw [Int.mul_neg]; omega
        rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
      rw [h2] at h1
      have h3 : (((u * d) % p : Nat) : Int) = ((u : Int) * (d : Int)) % (p : Int) := by
        simp [Int.natCast_mul]
      exact Int.ofNat.inj (by change (((u * d) % p : Nat) : Int) = 1; rw [h3, h1])
    have hpow_u : H.mem (Group.pow (Group.pow g d) u) := H.pow_mem hrel u
    rw [← Group.pow_mul] at hpow_u
    have heq_g : Group.pow g (d * u) = g := by
      have hpf := pow_false hP3 (KMod.basis hP3 p hp) (d * u)
      cases hres : Group.pow g (d * u) with
      | mk k' b' =>
        have hb' : b' = false := by rw [hres] at hpf; exact hpf.1
        subst hb'
        congr 1
        apply KMod.ext; intro q
        cases hPq : P q
        · rw [k'.zero_out q hPq, (KMod.basis hP3 p hp).zero_out q hPq]
        · have hv := hpf.2 q hPq
          rw [hres] at hv; dsimp only at hv
          rw [hv]
          unfold KMod.basis; dsimp only
          by_cases hqp : q = p
          · subst hqp; simp only [↓reduceIte, Nat.mul_one, Nat.mul_comm d u, hud_mod]
          · simp [hqp]
    rwa [heq_g] at hpow_u
  -- Step 2: Define `m` as the product of all `p ≤ idx` with `∃ hp : P p = true, (basis p, false) ∉ H`.
  let isBad (p : Nat) : Prop := ∃ hp : P p = true, ¬H.mem ⟨KMod.basis hP3 p hp, false⟩
  let badProd : Nat → Nat := Nat.rec 1 (fun i acc => @ite _ (isBad i) (Classical.propDecidable _) (acc * i) acc)
  let m := badProd (idx + 1)
  have hbp_pos : ∀ r, 1 ≤ badProd r := by
    intro r; induction r with
    | zero => exact Nat.le_refl 1
    | succ r ih =>
      change 1 ≤ @ite _ (isBad r) (Classical.propDecidable _) (badProd r * r) (badProd r)
      by_cases hb : isBad r
      · simp only [hb, ↓reduceIte]
        obtain ⟨hPr, _⟩ := hb
        exact Nat.mul_pos ih (by have := hP3 r hPr; omega)
      · simp only [hb, ↓reduceIte]; exact ih
  have hbp_dvd_iff : ∀ r q, IsPrime q → (q ∣ badProd r ↔ q < r ∧ isBad q) := by
    intro r
    induction r with
    | zero =>
      intro q hq; constructor
      · intro h1; have := Nat.le_of_dvd Nat.zero_lt_one h1; have := hq.1; omega
      · intro h; omega
    | succ r ih =>
      intro q hq
      change q ∣ (@ite _ (isBad r) (Classical.propDecidable _) (badProd r * r) (badProd r)) ↔ q < r + 1 ∧ isBad q
      by_cases hb : isBad r
      · simp only [hb, ↓reduceIte]
        have hpr := (hP r hb.1).1
        constructor
        · intro hqd
          rcases isPrime_dvd_mul hq hqd with h1 | h2
          · obtain ⟨hlt, hbq⟩ := (ih q hq).mp h1
            exact ⟨Nat.lt_succ_of_lt hlt, hbq⟩
          · rcases hpr.2 q h2 with hq1 | hqr
            · have := hq.1; omega
            · subst hqr; exact ⟨Nat.lt_succ_self q, hb⟩
        · rintro ⟨hlt, hbq⟩
          by_cases hqr : q = r
          · subst hqr; exact Nat.dvd_mul_left _ _
          · exact Nat.dvd_trans ((ih q hq).mpr ⟨by omega, hbq⟩) (Nat.dvd_mul_right _ _)
      · simp only [hb, ↓reduceIte]
        rw [ih q hq]
        constructor
        · rintro ⟨hlt, hbq⟩; exact ⟨Nat.lt_succ_of_lt hlt, hbq⟩
        · rintro ⟨hlt, hbq⟩
          by_cases hqr : q = r
          · subst hqr; exact absurd hbq hb
          · exact ⟨by omega, hbq⟩
  have hbp_nsq : ∀ r q, IsPrime q → ¬(q * q ∣ badProd r) := by
    intro r
    induction r with
    | zero =>
      intro q hq h1; have hq1 : q ∣ 1 := Nat.dvd_trans (Nat.dvd_mul_right q q) h1; have := Nat.le_of_dvd Nat.zero_lt_one hq1; have := hq.1; omega
    | succ r ih =>
      intro q hq hqq
      change q * q ∣ (@ite _ (isBad r) (Classical.propDecidable _) (badProd r * r) (badProd r)) at hqq
      by_cases hb : isBad r
      · simp only [hb, ↓reduceIte] at hqq
        by_cases hqr : q = r
        · subst hqr
          obtain ⟨t, ht⟩ := hqq
          have hq_pos : 0 < q := by have := hq.1; omega
          have hqd : q ∣ badProd q := ⟨t, by
            have h1 : q * badProd q = q * (q * t) := by rw [Nat.mul_comm q (badProd q), ht]; ac_rfl
            exact Nat.eq_of_mul_eq_mul_left hq_pos h1⟩
          have hlt := ((hbp_dvd_iff q q hq).mp hqd).1
          exact Nat.lt_irrefl q hlt
        · obtain ⟨hPr, _⟩ := hb
          have hpr := (hP r hPr).1
          have hcop : Nat.Coprime (q * q) r := by
            have hnd : ¬(r ∣ q * q) := fun hd => by
              rcases isPrime_dvd_mul hpr hd with h | h <;>
              · rcases hq.2 r h with h1 | h2
                · have := hpr.1; omega
                · exact hqr h2.symm
            exact (isPrime_coprime_of_not_dvd hpr hnd).symm
          -- Since gcd(q*q, r) = 1 and q*q ∣ badProd r * r, we get q*q ∣ badProd r
          have hqq_dvd : q * q ∣ badProd r := by
            have hbez := bezout_spec (q * q) r
            have hgcd : Nat.gcd (q * q) r = 1 := hcop
            rw [hgcd] at hbez
            obtain ⟨k, hk⟩ := hqq
            let u := (bezout (q * q) r).1
            let v := (bezout (q * q) r).2
            have hmul : (Int.ofNat (badProd r)) = ((q * q : Nat) : Int) * (u * (Int.ofNat (badProd r)) + (k : Int) * v) := by
              have h1 : (1 : Int) * (Int.ofNat (badProd r)) = (((q * q : Nat) : Int) * u + (r : Int) * v) * (Int.ofNat (badProd r)) := by
                rw [hbez]; simp
              rw [Int.one_mul, Int.add_mul] at h1
              have hk' : (Int.ofNat (badProd r)) * (r : Int) = ((q * q : Nat) : Int) * (k : Int) := by
                have := congrArg Int.ofNat hk; simpa [Int.natCast_mul] using this
              have h2 : (r : Int) * v * (Int.ofNat (badProd r)) = ((q * q : Nat) : Int) * ((k : Int) * v) := by
                calc (r : Int) * v * (Int.ofNat (badProd r)) = ((Int.ofNat (badProd r)) * (r : Int)) * v := by ac_rfl
                  _ = (((q * q : Nat) : Int) * (k : Int)) * v := by rw [hk']
                  _ = ((q * q : Nat) : Int) * ((k : Int) * v) := by ac_rfl
              rw [Int.mul_assoc, h2, ← Int.mul_add] at h1; exact h1
            have hdvd_i : ((q * q : Nat) : Int) ∣ Int.ofNat (badProd r) := ⟨u * Int.ofNat (badProd r) + (k : Int) * v, hmul⟩
            exact Int.natCast_dvd_natCast.mp hdvd_i
          exact ih q hq hqq_dvd
      · simp only [hb, ↓reduceIte] at hqq
        exact ih q hq hqq
  have hm_sqfree : IsPSqFree P m :=
    ⟨hbp_pos (idx + 1),
     fun p hp hpm => ((hbp_dvd_iff (idx + 1) p hp).mp hpm).2.1,
     fun p hp => hbp_nsq (idx + 1) p hp⟩
  -- Step 3: Prove `(f, false) ∈ H ↔ ∀ p, IsPrime p → p ∣ m → f.val p = 0`!
  have hK_iff : ∀ f : KMod P, H.mem ⟨f, false⟩ ↔ ∀ p, IsPrime p → p ∣ m → f.val p = 0 := by
    intro f
    constructor
    · -- (→) If `(f, false) ∈ H` and `p ∣ m` with `f.val p ≠ 0`, use coprime power to isolate `(basis p, false) ∈ H`, contradiction!
      intro hf p hp hpm
      have hbad := ((hbp_dvd_iff (idx + 1) p hp).mp hpm).2
      obtain ⟨hPp, hnot_basis⟩ := hbad
      exact Classical.byContradiction fun hne0 => by
        obtain ⟨B, hB⟩ := f.fin_supp
        -- Let `M` be product of all primes `q < B` with `P q = true` and `q ≠ p`
        let Mfun : Nat → Nat := Nat.rec 1 (fun i acc => if P i && decide (i ≠ p) then acc * i else acc)
        have hM_dvd : ∀ r q, q < r → P q = true → q ≠ p → q ∣ Mfun r := by
          intro r; induction r with
          | zero => intro q hq; omega
          | succ r ih =>
            intro q hq hPq hqp
            change q ∣ (if P r && decide (r ≠ p) then Mfun r * r else Mfun r)
            by_cases hqr : q = r
            · subst hqr; simp [hPq, hqp]; exact Nat.dvd_mul_left _ _
            · split
              · exact Nat.dvd_trans (ih q (by omega) hPq hqp) (Nat.dvd_mul_right _ _)
              · exact ih q (by omega) hPq hqp
        have hM_ndvd_p : ∀ r, ¬(p ∣ Mfun r) := by
          intro r; induction r with
          | zero => intro h1; have := Nat.le_of_dvd Nat.zero_lt_one h1; have := hp.1; omega
          | succ r ih =>
            intro hd
            change p ∣ (if P r && decide (r ≠ p) then Mfun r * r else Mfun r) at hd
            by_cases hc : P r = true ∧ r ≠ p
            · have hcond : (P r && decide (r ≠ p)) = true := by simp [hc.1, hc.2]
              rw [hcond] at hd; simp only [↓reduceIte] at hd
              rcases isPrime_dvd_mul hp hd with h1 | h2
              · exact ih h1
              · rcases (hP r hc.1).1.2 p h2 with h1 | h2
                · have := hp.1; omega
                · exact hc.2 h2.symm
            · have hcond : (P r && decide (r ≠ p)) = false := by
                cases hPr : P r
                · rfl
                · simp only [Bool.true_and, decide_eq_false_iff_not]
                  intro hne; exact hc ⟨hPr, hne⟩
              rw [hcond] at hd; simp only [Bool.false_eq_true, ↓reduceIte] at hd
              exact ih hd
        -- Now `(Mfun B * f.val p)` is coprime to `p`!
        have hflt : f.val p < p := f.lt_p p hPp
        have hnd_fp : ¬(p ∣ f.val p) := fun hd => by have := Nat.le_of_dvd (by omega) hd; omega
        have hnd_prod : ¬(p ∣ Mfun B * f.val p) := fun hd => by
          rcases isPrime_dvd_mul hp hd with h1 | h2
          · exact hM_ndvd_p B h1
          · exact hnd_fp h2
        have hcop := isPrime_coprime_of_not_dvd hp hnd_prod
        have hbez := bezout_spec p (Mfun B * f.val p)
        have hgcd : Nat.gcd p (Mfun B * f.val p) = 1 := hcop
        rw [hgcd] at hbez
        let v := (bezout p (Mfun B * f.val p)).2
        let u : Nat := (v % (p : Int)).toNat
        have hp0 : (0 : Int) < p := by have := hp.1; omega
        have hv_nn : 0 ≤ v % (p : Int) := Int.emod_nonneg v (by omega)
        have hu_int : (u : Int) = v % (p : Int) := by omega
        have hmod1 : (u * Mfun B * f.val p) % p = 1 := by
          have h1 : ((u : Int) * ((Mfun B * f.val p : Nat) : Int)) % (p : Int) =
                    (v * ((Mfun B * f.val p : Nat) : Int)) % (p : Int) := by
            rw [hu_int, int_emod_mul_left]
          have hvd : v * ((Mfun B * f.val p : Nat) : Int) = 1 - (p : Int) * (bezout p (Mfun B * f.val p)).1 := by
            have hcomm : ((Mfun B * f.val p : Nat) : Int) * v = v * ((Mfun B * f.val p : Nat) : Int) := Int.mul_comm _ _
            have h1' : (p : Int) * (bezout p (Mfun B * f.val p)).1 + v * ((Mfun B * f.val p : Nat) : Int) = 1 := by
              rw [← hcomm]; exact hbez
            omega
          rw [hvd] at h1
          have h2 : (1 - (p : Int) * (bezout p (Mfun B * f.val p)).1) % (p : Int) = 1 := by
            have : 1 - (p : Int) * (bezout p (Mfun B * f.val p)).1 =
                   1 + (p : Int) * (-(bezout p (Mfun B * f.val p)).1) := by rw [Int.mul_neg]; omega
            rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
          rw [h2] at h1
          have h3 : (((u * Mfun B * f.val p) % p : Nat) : Int) =
                    ((u : Int) * ((Mfun B * f.val p : Nat) : Int)) % (p : Int) := by
            rw [Nat.mul_assoc]; simp [Int.natCast_mul]
          exact Int.ofNat.inj (by change (((u * Mfun B * f.val p) % p : Nat) : Int) = 1; rw [h3, h1])
        have hpow_mem : H.mem (Group.pow (⟨f, false⟩ : DP P) (u * Mfun B)) := H.pow_mem hf (u * Mfun B)
        have hpow_eq : Group.pow (⟨f, false⟩ : DP P) (u * Mfun B) = ⟨KMod.basis hP3 p hPp, false⟩ := by
          have hpf := pow_false hP3 f (u * Mfun B)
          cases hres : Group.pow (⟨f, false⟩ : DP P) (u * Mfun B) with
          | mk k' b' =>
            have hb' : b' = false := by rw [hres] at hpf; exact hpf.1
            subst hb'
            congr 1; apply KMod.ext; intro q
            cases hPq : P q
            · rw [k'.zero_out q hPq, (KMod.basis hP3 p hPp).zero_out q hPq]
            · have hv := hpf.2 q hPq; rw [hres] at hv; dsimp only at hv; rw [hv]
              unfold KMod.basis; dsimp only
              by_cases hqp : q = p
              · subst hqp; simp only [↓reduceIte]; exact hmod1
              · simp only [hqp, ↓reduceIte]
                by_cases hqB : q < B
                · obtain ⟨t, ht⟩ := hM_dvd B q hqB hPq hqp
                  have heq : u * Mfun B * f.val q = q * (u * t * f.val q) := by rw [ht]; ac_rfl
                  rw [heq, Nat.mul_mod_right]
                · rw [hB q (by omega), Nat.mul_zero, Nat.zero_mod]
        rw [hpow_eq] at hpow_mem
        exact hnot_basis hpow_mem
    · -- (←) If `f.val p = 0` for all `p ∣ m`, write `(f, false)` as a finite product of `pow (basis q, false) (f.val q)`!
      intro hzero
      obtain ⟨B, hB⟩ := f.fin_supp
      -- Prove by induction on `r` that the truncation of `f` to `< r` lies in `H`!
      have htrunc : ∀ r : Nat, ∃ g : KMod P, H.mem ⟨g, false⟩ ∧
          (∀ q, q < r → g.val q = f.val q) ∧ (∀ q, r ≤ q → g.val q = 0) := by
        intro r
        induction r with
        | zero => exact ⟨KMod.zero hP3, H.one_mem, fun q hq => by omega, fun _ _ => rfl⟩
        | succ r ih =>
          obtain ⟨g, hgH, hglt, hgge⟩ := ih
          by_cases hPr : P r = true
          · by_cases hfr0 : f.val r = 0
            · refine ⟨g, hgH, fun q hq => ?_, fun q hq => hgge q (by omega)⟩
              by_cases hqr : q = r
              · subst hqr; rw [hfr0, hgge q (Nat.le_refl q)]
              · exact hglt q (by omega)
            · -- Since `f.val r ≠ 0`, `¬(r ∣ m)`, so `(basis r, false) ∈ H`!
              have hr_in : H.mem ⟨KMod.basis hP3 r hPr, false⟩ := by
                by_cases hgt : idx < r
                · exact hlarge_in r hPr hgt
                · exact Classical.byContradiction fun hnot => by
                    have hrm : r ∣ m := (hbp_dvd_iff (idx + 1) r (hP r hPr).1).mpr ⟨by omega, ⟨hPr, hnot⟩⟩
                    exact hfr0 (hzero r (hP r hPr).1 hrm)
              have hpow_r : H.mem (Group.pow (⟨KMod.basis hP3 r hPr, false⟩ : DP P) (f.val r)) :=
                H.pow_mem hr_in (f.val r)
              have hpf := pow_false hP3 (KMod.basis hP3 r hPr) (f.val r)
              let gr := (Group.pow (⟨KMod.basis hP3 r hPr, false⟩ : DP P) (f.val r)).k
              have hgr_eq : Group.pow (⟨KMod.basis hP3 r hPr, false⟩ : DP P) (f.val r) = ⟨gr, false⟩ := by
                cases hres : Group.pow (⟨KMod.basis hP3 r hPr, false⟩ : DP P) (f.val r) with
                | mk k' b' =>
                  have hb' : b' = false := by rw [hres] at hpf; exact hpf.1
                  subst hb'; dsimp only [gr]; rw [hres]
              rw [hgr_eq] at hpow_r
              have hmul : H.mem ⟨KMod.add hP3 g gr, false⟩ := H.mul_mem hgH hpow_r
              refine ⟨KMod.add hP3 g gr, hmul, fun q hq => ?_, fun q hq => ?_⟩
              · unfold KMod.add; dsimp only
                cases hPq : P q
                · exact (f.zero_out q hPq).symm
                · simp only [↓reduceIte]
                  have hgrq : gr.val q = (f.val r * (KMod.basis hP3 r hPr).val q) % q := by
                    have hv := hpf.2 q hPq; dsimp only [gr]; exact hv
                  rw [hgrq]; unfold KMod.basis; dsimp only
                  by_cases hqr : q = r
                  · subst hqr
                    simp only [↓reduceIte, Nat.mul_one, hgge q (Nat.le_refl q), Nat.zero_add, Nat.mod_mod]
                    exact Nat.mod_eq_of_lt (f.lt_p q hPq)
                  · simp only [hqr, ↓reduceIte, Nat.mul_zero, Nat.zero_mod, Nat.add_zero, hglt q (by omega)]
                    exact Nat.mod_eq_of_lt (f.lt_p q hPq)
              · unfold KMod.add; dsimp only
                cases hPq : P q
                · rfl
                · simp only [↓reduceIte, hgge q (by omega), Nat.zero_add]
                  have hgrq : gr.val q = (f.val r * (KMod.basis hP3 r hPr).val q) % q := hpf.2 q hPq
                  rw [hgrq]; unfold KMod.basis; dsimp only
                  have hne : q ≠ r := by omega
                  simp [hne]
          · have hPrf : P r = false := by cases h : P r <;> simp_all
            refine ⟨g, hgH, fun q hq => ?_, fun q hq => hgge q (by omega)⟩
            by_cases hqr : q = r
            · subst hqr; rw [hgge q (Nat.le_refl q), f.zero_out q hPrf]
            · exact hglt q (by omega)
      obtain ⟨g, hgH, hglt, hgge⟩ := htrunc B
      have hgf : g = f := by
        apply KMod.ext; intro q
        by_cases hqB : q < B
        · exact hglt q hqB
        · rw [hgge q (by omega), hB q (by omega)]
      rwa [hgf] at hgH
  -- Step 4: Split on whether `H` contains any reflection `(a, true)`!
  by_cases hrefl : ∃ a : KMod P, H.mem ⟨a, true⟩
  · right
    obtain ⟨a, haH⟩ := hrefl
    obtain ⟨r, hrlt, hr_mod⟩ := crt_sqfree m a.val hm_sqfree.1 hm_sqfree.2.2
      (fun p hp hpm => a.lt_p p (hm_sqfree.2.1 p hp hpm))
    refine ⟨m, r, hm_sqfree, hrlt, ?_⟩
    apply Subgroup.ext
    intro ⟨f, b⟩
    cases b with
    | false => exact hK_iff f
    | true =>
      change H.mem ⟨f, true⟩ ↔ ∀ p, IsPrime p → p ∣ m → f.val p = r % p
      constructor
      · intro hfH p hp hpm
        -- `(a, true) * (f, true) = (a - f, false) ∈ H`, so `a.val p = f.val p`!
        have hmul : H.mem ⟨KMod.add hP3 a (KMod.neg hP3 f), false⟩ := H.mul_mem haH hfH
        have hv := (hK_iff _).mp hmul p hp hpm
        have hPp := hm_sqfree.2.1 p hp hpm
        unfold KMod.add KMod.neg at hv; simp only [hPp, ↓reduceIte, Nat.add_mod_mod] at hv
        have halt := a.lt_p p hPp
        have hflt := f.lt_p p hPp
        have hafeq : a.val p = f.val p := eq_of_add_sub_mod_zero halt hflt hv
        rw [hr_mod p hp hpm, hafeq]
      · intro hf_mod
        -- `(f - a, false) ∈ H`, so `(f, true) = (f - a, false) * (a, true) ∈ H`!
        have hdiff : H.mem ⟨KMod.add hP3 f (KMod.neg hP3 a), false⟩ := (hK_iff _).mpr fun p hp hpm => by
          have hPp := hm_sqfree.2.1 p hp hpm
          unfold KMod.add KMod.neg; simp only [hPp, ↓reduceIte, Nat.add_mod_mod]
          rw [hf_mod p hp hpm, ← hr_mod p hp hpm]
          have hrlt : r % p < p := Nat.mod_lt r (by have := hp.1; omega)
          have hsum : r % p + (p - r % p) = p := by omega
          rw [hsum, Nat.mod_self]
        have hmul := H.mul_mem hdiff haH
        change H.mem ⟨KMod.add hP3 (KMod.add hP3 f (KMod.neg hP3 a)) a, true⟩ at hmul
        rwa [KMod.add_assoc, KMod.neg_add_self, KMod.add_zero] at hmul
  · left
    refine ⟨m, hm_sqfree, ?_⟩
    apply Subgroup.ext
    intro ⟨f, b⟩
    cases b with
    | false =>
      change H.mem ⟨f, false⟩ ↔ false = false ∧ ∀ p, IsPrime p → p ∣ m → f.val p = 0
      rw [hK_iff f]; simp
    | true =>
      change H.mem ⟨f, true⟩ ↔ true = false ∧ _
      simp only [Bool.true_eq_false, false_and, iff_false]
      exact fun h => hrefl ⟨f, h⟩

/-! ### 5. Uniqueness, residual finiteness, and exact subgroup counts for `D_P` -/

theorem normalSub_ne_reflSub (hP3 : ∀ p, P p = true → 3 ≤ p) {m₁ m₂ r : Nat}
    (hm₂ : IsPSqFree P m₂) :
    letI := groupInst hP3
    normalSub hP3 m₁ ≠ reflSub hP3 m₂ r := by
  letI := groupInst hP3
  intro heq
  let a : KMod P := {
    val := fun p => if IsPrime p ∧ p ∣ m₂ then r % p else 0
    lt_p := fun p hp => by
      split
      · exact Nat.mod_lt r (by have := hP3 p hp; omega)
      · have := hP3 p hp; omega
    zero_out := fun p hp => by
      split
      · rename_i h; exfalso; have := hm₂.2.1 p h.1 h.2; rw [this] at hp; cases hp
      · rfl
    fin_supp := ⟨m₂ + 1, fun p hp => by
      split
      · rename_i h; exfalso; have := Nat.le_of_dvd hm₂.1 h.2; omega
      · rfl⟩
  }
  have hmem : (reflSub hP3 m₂ r).mem ⟨a, true⟩ := fun p hp hpm => by
    dsimp only [a]; simp [hp, hpm]
  rw [← heq] at hmem
  cases hmem.1

theorem normalSub_inj (hP : ∀ p, P p = true → IsPrime p ∧ 3 ≤ p) {m₁ m₂ : Nat}
    (hm₁ : IsPSqFree P m₁) (hm₂ : IsPSqFree P m₂) :
    let hP3 := fun p hp => (hP p hp).2
    letI := groupInst hP3
    normalSub hP3 m₁ = normalSub hP3 m₂ → m₁ = m₂ := by
  intro hP3
  letI := groupInst hP3
  intro heq
  have h1 : Subgroup.HasIndex (normalSub hP3 m₁) (2 * m₁) := normalSub_hasIndex hP hm₁
  have h2 : Subgroup.HasIndex (normalSub hP3 m₂) (2 * m₂) := normalSub_hasIndex hP hm₂
  rw [heq] at h1
  have := Subgroup.hasIndex_unique h1 h2
  omega

theorem reflSub_inj (hP : ∀ p, P p = true → IsPrime p ∧ 3 ≤ p) {m₁ m₂ r₁ r₂ : Nat}
    (hm₁ : IsPSqFree P m₁) (hm₂ : IsPSqFree P m₂) (hr₁ : r₁ < m₁) (hr₂ : r₂ < m₂) :
    let hP3 := fun p hp => (hP p hp).2
    letI := groupInst hP3
    reflSub hP3 m₁ r₁ = reflSub hP3 m₂ r₂ → m₁ = m₂ ∧ r₁ = r₂ := by
  intro hP3
  letI := groupInst hP3
  intro heq
  have h1 : Subgroup.HasIndex (reflSub hP3 m₁ r₁) m₁ := reflSub_hasIndex hP hm₁
  have h2 : Subgroup.HasIndex (reflSub hP3 m₂ r₂) m₂ := reflSub_hasIndex hP hm₂
  rw [heq] at h1
  have hm_eq : m₁ = m₂ := Subgroup.hasIndex_unique h1 h2
  subst hm_eq
  refine ⟨rfl, crt_sqfree_unique hm₁.1 hm₁.2.2 hr₁ hr₂ fun p hp hpm => ?_⟩
  let a : KMod P := {
    val := fun q => if IsPrime q ∧ q ∣ m₁ then r₁ % q else 0
    lt_p := fun q hq => by
      split
      · exact Nat.mod_lt r₁ (by have := hP3 q hq; omega)
      · have := hP3 q hq; omega
    zero_out := fun q hq => by
      split
      · rename_i h; exfalso; have := hm₁.2.1 q h.1 h.2; rw [this] at hq; cases hq
      · rfl
    fin_supp := ⟨m₁ + 1, fun q hq => by
      split
      · rename_i h; exfalso; have := Nat.le_of_dvd hm₁.1 h.2; omega
      · rfl⟩
  }
  have hmem : (reflSub hP3 m₁ r₁).mem ⟨a, true⟩ := fun q hq hqm => by dsimp only [a]; simp [hq, hqm]
  rw [heq] at hmem
  have hv := hmem p hp hpm
  dsimp only [a] at hv
  simp only [hp, hpm, and_self, ↓reduceIte] at hv
  exact hv

theorem isResiduallyFinite_DP (hP : ∀ p, P p = true → IsPrime p ∧ 3 ≤ p) :
    let hP3 := fun p hp => (hP p hp).2
    letI := groupInst hP3
    IsResiduallyFinite (DP P) := by
  intro hP3
  letI := groupInst hP3
  intro ⟨f, b⟩ hne
  cases b with
  | true =>
    have h1 : IsPSqFree P 1 := isPSqFree_one P
    refine ⟨normalSub hP3 1, normalSub_isNormal hP3 1, ⟨2, by omega, normalSub_hasIndex hP h1⟩, ?_⟩
    intro hmem; cases hmem.1
  | false =>
    have hex_p : ∃ p, P p = true ∧ f.val p ≠ 0 := Classical.byContradiction fun hno => by
      apply hne
      congr 1; apply KMod.ext; intro p
      cases hPp : P p
      · exact f.zero_out p hPp
      · exact Classical.byContradiction fun h0 => hno ⟨p, hPp, h0⟩
    obtain ⟨p, hPp, hfp⟩ := hex_p
    have hp := (hP p hPp).1
    have hp3 := (hP p hPp).2
    have hpsq : IsPSqFree P p := ⟨by omega,
      fun q hq hqp => by
        rcases hp.2 q hqp with h1 | h2
        · have := hq.1; omega
        · subst h2; exact hPp,
      fun q hq hqq => by
        have hqp : q ∣ p := Nat.dvd_trans (Nat.dvd_mul_right q q) hqq
        rcases hp.2 q hqp with h1 | h2
        · have := hq.1; omega
        · subst h2; have := Nat.le_of_dvd (by omega) hqq
          have : q * 2 ≤ q * q := Nat.mul_le_mul_left q hq.1; omega⟩
    refine ⟨normalSub hP3 p, normalSub_isNormal hP3 p, ⟨2 * p, by omega, normalSub_hasIndex hP hpsq⟩, ?_⟩
    intro hmem
    exact hfp (hmem.2 p hp (Nat.dvd_refl p))

/-- Exact count of normal subgroups of `D_P` of exact index `m`. -/
def dpNormalCountAt (P : Nat → Bool) (m : Nat) : Nat :=
  if m = 1 then 1
  else if m % 2 = 0 ∧ IsPSqFree P (m / 2) then 1
  else 0

/-- Exact count of all subgroups of `D_P` of exact index `m`. -/
def dpSubgroupCountAt (P : Nat → Bool) (m : Nat) : Nat :=
  if m = 1 then 1
  else if m % 2 = 0 ∧ IsPSqFree P (m / 2) then 1
  else if IsPSqFree P m then m
  else 0

theorem dp_normal_equiv_at (hP : ∀ p, P p = true → IsPrime p ∧ 3 ≤ p) (m : Nat) (hm1 : 1 ≤ m) :
    let hP3 := fun p hp => (hP p hp).2
    letI := groupInst hP3
    Nonempty (Equiv {H : Subgroup (DP P) // H.IsNormal ∧ Subgroup.HasIndex H m} (Fin (dpNormalCountAt P m))) := by
  intro hP3
  letI := groupInst hP3
  have h1sq : IsPSqFree P 1 := isPSqFree_one P
  unfold dpNormalCountAt
  by_cases hm_eq1 : m = 1
  · subst hm_eq1; simp only [↓reduceIte]
    refine ⟨{
      toFun := fun _ => ⟨0, Nat.zero_lt_one⟩
      invFun := fun _ => ⟨reflSub hP3 1 0, (reflSub_isNormal_iff hP h1sq).mpr rfl, reflSub_hasIndex hP h1sq⟩
      left_inv := fun ⟨H, hN, hidx⟩ => by
        apply Subtype.ext; dsimp only
        rcases classify_subgroup hP H hidx with ⟨d, hd, rfl⟩ | ⟨d, r, hd, hr, rfl⟩
        · have heq := Subgroup.hasIndex_unique hidx (normalSub_hasIndex hP hd); have := hd.1; omega
        · have heq := Subgroup.hasIndex_unique hidx (reflSub_hasIndex hP hd); subst heq
          have hr0 : r = 0 := by omega
          subst hr0; rfl
      right_inv := fun i => Fin.ext (by have := i.isLt; omega)
    }⟩
  · simp only [hm_eq1, ↓reduceIte]
    by_cases heven : m % 2 = 0 ∧ IsPSqFree P (m / 2)
    · simp only [heven, and_self, ↓reduceIte]
      have h2m : 2 * (m / 2) = m := by omega
      refine ⟨{
        toFun := fun _ => ⟨0, Nat.zero_lt_one⟩
        invFun := fun _ => ⟨normalSub hP3 (m / 2), normalSub_isNormal hP3 (m / 2), by have h := normalSub_hasIndex hP heven.2; rwa [h2m] at h⟩
        left_inv := fun ⟨H, hN, hidx⟩ => by
          apply Subtype.ext; dsimp only
          rcases classify_subgroup hP H hidx with ⟨d, hd, rfl⟩ | ⟨d, r, hd, _, rfl⟩
          · have heq := Subgroup.hasIndex_unique hidx (normalSub_hasIndex hP hd)
            have hdm : d = m / 2 := by omega
            subst hdm; rfl
          · have hd1 : d = 1 := (reflSub_isNormal_iff hP hd).mp hN
            have heq := Subgroup.hasIndex_unique hidx (reflSub_hasIndex hP hd)
            omega
        right_inv := fun i => Fin.ext (by have := i.isLt; omega)
      }⟩
    · simp only [heven, ↓reduceIte]
      refine ⟨{
        toFun := fun ⟨H, hN, hidx⟩ => by
          exfalso
          rcases classify_subgroup hP H hidx with ⟨d, hd, rfl⟩ | ⟨d, r, hd, _, rfl⟩
          · have heq := Subgroup.hasIndex_unique hidx (normalSub_hasIndex hP hd)
            exact heven ⟨by omega, by
            have hmd : m / 2 = d := by omega
            rw [hmd]; exact hd⟩
          · have hd1 : d = 1 := (reflSub_isNormal_iff hP hd).mp hN
            have heq := Subgroup.hasIndex_unique hidx (reflSub_hasIndex hP hd)
            omega
        invFun := fun i => Fin.elim0 i
        left_inv := fun ⟨H, hN, hidx⟩ => by
          exfalso
          rcases classify_subgroup hP H hidx with ⟨d, hd, rfl⟩ | ⟨d, r, hd, _, rfl⟩
          · have heq := Subgroup.hasIndex_unique hidx (normalSub_hasIndex hP hd)
            exact heven ⟨by omega, by
            have hmd : m / 2 = d := by omega
            rw [hmd]; exact hd⟩
          · have hd1 : d = 1 := (reflSub_isNormal_iff hP hd).mp hN
            have heq := Subgroup.hasIndex_unique hidx (reflSub_hasIndex hP hd)
            omega
        right_inv := fun i => Fin.elim0 i
      }⟩

theorem dp_subgroup_equiv_at (hP : ∀ p, P p = true → IsPrime p ∧ 3 ≤ p) (m : Nat) (hm1 : 1 ≤ m) :
    let hP3 := fun p hp => (hP p hp).2
    letI := groupInst hP3
    Nonempty (Equiv {H : Subgroup (DP P) // Subgroup.HasIndex H m} (Fin (dpSubgroupCountAt P m))) := by
  intro hP3
  letI := groupInst hP3
  have hodd_sqfree : ∀ d, IsPSqFree P d → d % 2 = 1 := fun d hd => Classical.byContradiction fun hne => by
    have h2d : 2 ∣ d := Nat.dvd_of_mod_eq_zero (by omega)
    have hP2 := hd.2.1 2 isPrime_two h2d
    have := (hP 2 hP2).2; omega
  have h1sq : IsPSqFree P 1 := isPSqFree_one P
  unfold dpSubgroupCountAt
  by_cases hm_eq1 : m = 1
  · subst hm_eq1; simp only [↓reduceIte]
    refine ⟨{
      toFun := fun _ => ⟨0, Nat.zero_lt_one⟩
      invFun := fun _ => ⟨reflSub hP3 1 0, reflSub_hasIndex hP h1sq⟩
      left_inv := fun ⟨H, hidx⟩ => by
        apply Subtype.ext; dsimp only
        rcases classify_subgroup hP H hidx with ⟨d, hd, rfl⟩ | ⟨d, r, hd, hr, rfl⟩
        · have heq := Subgroup.hasIndex_unique hidx (normalSub_hasIndex hP hd); have := hd.1; omega
        · have heq := Subgroup.hasIndex_unique hidx (reflSub_hasIndex hP hd); subst heq
          have hr0 : r = 0 := by omega
          subst hr0; rfl
      right_inv := fun i => Fin.ext (by have := i.isLt; omega)
    }⟩
  · simp only [hm_eq1, ↓reduceIte]
    by_cases heven : m % 2 = 0 ∧ IsPSqFree P (m / 2)
    · simp only [heven, and_self, ↓reduceIte]
      have h2m : 2 * (m / 2) = m := by omega
      refine ⟨{
        toFun := fun _ => ⟨0, Nat.zero_lt_one⟩
        invFun := fun _ => ⟨normalSub hP3 (m / 2), by have h := normalSub_hasIndex hP heven.2; rwa [h2m] at h⟩
        left_inv := fun ⟨H, hidx⟩ => by
          apply Subtype.ext; dsimp only
          rcases classify_subgroup hP H hidx with ⟨d, hd, rfl⟩ | ⟨d, r, hd, _, rfl⟩
          · have heq := Subgroup.hasIndex_unique hidx (normalSub_hasIndex hP hd)
            have hdm : d = m / 2 := by omega
            subst hdm; rfl
          · have heq := Subgroup.hasIndex_unique hidx (reflSub_hasIndex hP hd)
            have hodd := hodd_sqfree d hd
            omega
        right_inv := fun i => Fin.ext (by have := i.isLt; omega)
      }⟩
    · simp only [heven, ↓reduceIte]
      by_cases hmsq : IsPSqFree P m
      · simp only [hmsq, ↓reduceIte]
        have hex_r : ∀ H : Subgroup (DP P), Subgroup.HasIndex H m → ∃ r : Nat, r < m ∧ H = reflSub hP3 m r := by
          intro H hidx
          rcases classify_subgroup hP H hidx with ⟨d, hd, rfl⟩ | ⟨d, r, hd, hr, rfl⟩
          · have heq := Subgroup.hasIndex_unique hidx (normalSub_hasIndex hP hd)
            have hodd := hodd_sqfree m hmsq; omega
          · have heq := Subgroup.hasIndex_unique hidx (reflSub_hasIndex hP hd)
            subst heq; exact ⟨r, hr, rfl⟩
        refine ⟨{
          toFun := fun ⟨H, hidx⟩ => ⟨Classical.choose (hex_r H hidx), (Classical.choose_spec (hex_r H hidx)).1⟩
          invFun := fun r => ⟨reflSub hP3 m r.val, reflSub_hasIndex hP hmsq⟩
          left_inv := fun ⟨H, hidx⟩ => by
            apply Subtype.ext; exact (Classical.choose_spec (hex_r H hidx)).2.symm
          right_inv := fun r => by
            apply Fin.ext
            have hspec := Classical.choose_spec (hex_r (reflSub hP3 m r.val) (reflSub_hasIndex hP hmsq))
            exact (reflSub_inj hP hmsq hmsq r.isLt hspec.1 hspec.2).2.symm
        }⟩
      · simp only [hmsq, ↓reduceIte]
        refine ⟨{
          toFun := fun ⟨H, hidx⟩ => by
            exfalso
            rcases classify_subgroup hP H hidx with ⟨d, hd, rfl⟩ | ⟨d, r, hd, _, rfl⟩
            · have heq := Subgroup.hasIndex_unique hidx (normalSub_hasIndex hP hd)
              exact heven ⟨by omega, by
            have hmd : m / 2 = d := by omega
            rw [hmd]; exact hd⟩
            · have heq := Subgroup.hasIndex_unique hidx (reflSub_hasIndex hP hd)
              subst heq; exact hmsq hd
          invFun := fun i => Fin.elim0 i
          left_inv := fun ⟨H, hidx⟩ => by
            exfalso
            rcases classify_subgroup hP H hidx with ⟨d, hd, rfl⟩ | ⟨d, r, hd, _, rfl⟩
            · have heq := Subgroup.hasIndex_unique hidx (normalSub_hasIndex hP hd)
              exact heven ⟨by omega, by
            have hmd : m / 2 = d := by omega
            rw [hmd]; exact hd⟩
            · have heq := Subgroup.hasIndex_unique hidx (reflSub_hasIndex hP hd)
              subst heq; exact hmsq hd
          right_inv := fun i => Fin.elim0 i
        }⟩

/-- Cumulative normal subgroup count `N_k(D_P) = ∑_{m=1}^k dpNormalCountAt P m`. -/
def dpNormalCount (P : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => dpNormalCount P k + dpNormalCountAt P (k + 1)

/-- Cumulative subgroup count `S_k(D_P) = ∑_{m=1}^k dpSubgroupCountAt P m`. -/
def dpSubgroupCount (P : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => dpSubgroupCount P k + dpSubgroupCountAt P (k + 1)

theorem dpNormalCount_eq_finSumRec (P : Nat → Bool) (k : Nat) :
    dpNormalCount P k = Equiv.finSumRec k (fun i => dpNormalCountAt P (i.val + 1)) := by
  induction k with
  | zero => rfl
  | succ k ih => unfold dpNormalCount Equiv.finSumRec; rw [ih]

theorem dpSubgroupCount_eq_finSumRec (P : Nat → Bool) (k : Nat) :
    dpSubgroupCount P k = Equiv.finSumRec k (fun i => dpSubgroupCountAt P (i.val + 1)) := by
  induction k with
  | zero => rfl
  | succ k ih => unfold dpSubgroupCount Equiv.finSumRec; rw [ih]

theorem isNormalSubgroupCount_DP (hP : ∀ p, P p = true → IsPrime p ∧ 3 ≤ p) (k : Nat) :
    let hP3 := fun p hp => (hP p hp).2
    letI := groupInst hP3
    IsNormalSubgroupCount (DP P) k (dpNormalCount P k) := by
  intro hP3
  letI := groupInst hP3
  let f : Fin k → Nat := fun i => dpNormalCountAt P (i.val + 1)
  have heq_sum : dpNormalCount P k = Equiv.finSumRec k f := dpNormalCount_eq_finSumRec P k
  rw [heq_sum]
  let efib : (i : Fin k) → Equiv {H : Subgroup (DP P) // H.IsNormal ∧ Subgroup.HasIndex H (i.val + 1)} (Fin (f i)) :=
    fun i => Classical.choice (dp_normal_equiv_at hP (i.val + 1) (Nat.zero_lt_succ i.val))
  let e1 : Equiv {H : Subgroup (DP P) // H.IsNormal ∧ Subgroup.HasIndexLe H k}
      (Sigma (fun i : Fin k => Fin (f i))) := {
    toFun := fun ⟨H, hN, hle⟩ =>
      let m := Classical.choose hle
      have hm := Classical.choose_spec hle
      let i : Fin k := ⟨m - 1, by omega⟩
      have hmi : i.val + 1 = m := by dsimp only [i]; omega
      ⟨i, (efib i).toFun ⟨H, hN, hmi.symm ▸ hm.2.2⟩⟩
    invFun := fun ⟨i, x⟩ =>
      let p := (efib i).invFun x
      ⟨p.1, p.2.1, ⟨i.val + 1, Nat.zero_lt_succ i.val, i.isLt, p.2.2⟩⟩
    left_inv := fun ⟨H, hN, hle⟩ => by
      apply Subtype.ext; dsimp only
      let m := Classical.choose hle
      have hm := Classical.choose_spec hle
      let i : Fin k := ⟨m - 1, by omega⟩
      have hmi : i.val + 1 = m := by dsimp only [i]; omega
      change ((efib i).invFun ((efib i).toFun ⟨H, hN, hmi.symm ▸ hm.2.2⟩)).val = H
      rw [(efib i).left_inv]
    right_inv := fun ⟨i, x⟩ => by
      dsimp only
      let p := (efib i).invFun x
      have hle : Subgroup.HasIndexLe p.1 k := ⟨i.val + 1, Nat.zero_lt_succ i.val, i.isLt, p.2.2⟩
      have hm := Classical.choose_spec hle
      have hmeq : Classical.choose hle = i.val + 1 := Subgroup.hasIndex_unique hm.2.2 p.2.2
      have hi_eq : (⟨Classical.choose hle - 1, by omega⟩ : Fin k) = i := Fin.ext (by simp only; omega)
      refine Sigma.ext hi_eq ?_
      have hsub : ∀ (j : Fin k) (hj : j = i) (hidx : Subgroup.HasIndex p.1 (j.val + 1)),
          HEq ((efib j).toFun ⟨p.1, p.2.1, hidx⟩) x := by
        intro j hj hidx; subst hj
        change HEq ((efib j).toFun p) x
        rw [(efib j).right_inv]
      exact hsub _ hi_eq (by rw [hi_eq]; exact p.2.2)
  }
  exact ⟨e1.trans (Equiv.sigmaFinEquiv k f)⟩

theorem isSubgroupCount_DP (hP : ∀ p, P p = true → IsPrime p ∧ 3 ≤ p) (k : Nat) :
    let hP3 := fun p hp => (hP p hp).2
    letI := groupInst hP3
    IsSubgroupCount (DP P) k (dpSubgroupCount P k) := by
  intro hP3
  letI := groupInst hP3
  let f : Fin k → Nat := fun i => dpSubgroupCountAt P (i.val + 1)
  have heq_sum : dpSubgroupCount P k = Equiv.finSumRec k f := dpSubgroupCount_eq_finSumRec P k
  rw [heq_sum]
  let efib : (i : Fin k) → Equiv {H : Subgroup (DP P) // Subgroup.HasIndex H (i.val + 1)} (Fin (f i)) :=
    fun i => Classical.choice (dp_subgroup_equiv_at hP (i.val + 1) (Nat.zero_lt_succ i.val))
  let e1 : Equiv {H : Subgroup (DP P) // Subgroup.HasIndexLe H k}
      (Sigma (fun i : Fin k => Fin (f i))) := {
    toFun := fun ⟨H, hle⟩ =>
      let m := Classical.choose hle
      have hm := Classical.choose_spec hle
      let i : Fin k := ⟨m - 1, by omega⟩
      have hmi : i.val + 1 = m := by dsimp only [i]; omega
      ⟨i, (efib i).toFun ⟨H, hmi.symm ▸ hm.2.2⟩⟩
    invFun := fun ⟨i, x⟩ =>
      let p := (efib i).invFun x
      ⟨p.1, ⟨i.val + 1, Nat.zero_lt_succ i.val, i.isLt, p.2⟩⟩
    left_inv := fun ⟨H, hle⟩ => by
      apply Subtype.ext; dsimp only
      let m := Classical.choose hle
      have hm := Classical.choose_spec hle
      let i : Fin k := ⟨m - 1, by omega⟩
      have hmi : i.val + 1 = m := by dsimp only [i]; omega
      change ((efib i).invFun ((efib i).toFun ⟨H, hmi.symm ▸ hm.2.2⟩)).val = H
      rw [(efib i).left_inv]
    right_inv := fun ⟨i, x⟩ => by
      dsimp only
      let p := (efib i).invFun x
      have hle : Subgroup.HasIndexLe p.1 k := ⟨i.val + 1, Nat.zero_lt_succ i.val, i.isLt, p.2⟩
      have hm := Classical.choose_spec hle
      have hmeq : Classical.choose hle = i.val + 1 := Subgroup.hasIndex_unique hm.2.2 p.2
      have hi_eq : (⟨Classical.choose hle - 1, by omega⟩ : Fin k) = i := Fin.ext (by simp only; omega)
      refine Sigma.ext hi_eq ?_
      have hsub : ∀ (j : Fin k) (hj : j = i) (hidx : Subgroup.HasIndex p.1 (j.val + 1)),
          HEq ((efib j).toFun ⟨p.1, hidx⟩) x := by
        intro j hj hidx; subst hj
        change HEq ((efib j).toFun p) x
        rw [(efib j).right_inv]
      exact hsub _ hi_eq (by rw [hi_eq]; exact p.2)
  }
  exact ⟨e1.trans (Equiv.sigmaFinEquiv k f)⟩

/-! ### 6. Endpoint `α = 0`: `D_{allOddPrimes}` -/

def allOddPrimes (p : Nat) : Bool :=
  isPrimeBool p && decide (3 ≤ p)

theorem allOddPrimes_spec (p : Nat) (h : allOddPrimes p = true) : IsPrime p ∧ 3 ≤ p := by
  unfold allOddPrimes at h
  rw [Bool.and_eq_true, isPrimeBool_eq_true, decide_eq_true_eq] at h
  exact h

theorem isInfinite_DP_allOddPrimes : IsInfinite (DP allOddPrimes) := by
  have hP3 : ∀ p, allOddPrimes p = true → 3 ≤ p := fun p h => (allOddPrimes_spec p h).2
  intro n f
  -- Extract max support bound across `f i` for `i : Fin n`, then pick `nthOddPrime` above it!
  let maxSupp : (r : Nat) → (Fin r → DP allOddPrimes) → Nat := fun r =>
    Nat.rec (fun _ => 0) (fun r' ih g =>
      max (ih (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
          (Classical.choose (g ⟨r', Nat.lt_succ_self r'⟩).k.fin_supp)) r
  have hsupp_le : ∀ (r : Nat) (g : Fin r → DP allOddPrimes) (i : Fin r) (p : Nat),
      maxSupp r g ≤ p → (g i).k.val p = 0 := by
    intro r
    induction r with
    | zero => intro _ i; exact Fin.elim0 i
    | succ r ih =>
      intro g i p hp
      change max (maxSupp r (fun j => g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩))
                 (Classical.choose (g ⟨r, Nat.lt_succ_self r⟩).k.fin_supp) ≤ p at hp
      by_cases hi : i.val < r
      · exact ih (fun j => g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) ⟨i.val, hi⟩ p
          (Nat.le_trans (Nat.le_max_left _ _) hp)
      · have heq : i = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext (by have := i.isLt; simp only; omega)
        rw [heq]
        exact Classical.choose_spec (g ⟨r, Nat.lt_succ_self r⟩).k.fin_supp p
          (Nat.le_trans (Nat.le_max_right _ _) hp)
  let M := maxSupp n f
  let q := nthOddPrime M
  have hq_ge : M ≤ q := by have := nthOddPrime_ge M; omega
  have hPq : allOddPrimes q = true := by
    unfold allOddPrimes
    rw [Bool.and_eq_true, isPrimeBool_eq_true, decide_eq_true_eq]
    exact ⟨nthOddPrime_isPrime M, nthOddPrime_ge_three M⟩
  refine ⟨⟨KMod.basis hP3 q hPq, false⟩, fun i heq => ?_⟩
  have h0 : (f i).k.val q = 0 := hsupp_le n f i q hq_ge
  rw [heq] at h0
  unfold KMod.basis at h0
  simp at h0

/-- Upper bound: `dpNormalCount P k ≤ k` for all `k`. -/
theorem dpNormalCount_le (P : Nat → Bool) : ∀ k, dpNormalCount P k ≤ k
  | 0 => Nat.le_refl 0
  | k + 1 => by
    unfold dpNormalCount dpNormalCountAt
    have ih := dpNormalCount_le P k
    split <;> try split
    all_goals omega

/-- Lower bound for `allOddPrimes`: `dpSubgroupCount allOddPrimes k` grows quadratically (`≥ (k/2) * (k/72 - 2)`),
    so `dpNormalCount / dpSubgroupCount → 0`. -/
private theorem sum_inv_odd_sq_le (k : Nat) :
    ((List.range k).foldl (fun acc j => acc + k / ((2 * j + 3) * (2 * j + 3))) 0 : Nat) * 72 ≤ 17 * k := by
  -- Prove via QRat: `∑_{j=0}^{k-1} 1/(2j+3)² ≤ 17/72`!
  -- Actually even simpler: for `j = 0`: `k / 9`, and for `j ≥ 1`:
  -- `(2j+3)² > (2j+2)(2j+4) = 4(j+1)(j+2)`, so `k / (2j+3)² ≤ k / (4(j+1)(j+2))`,
  -- and telescoping `∑_{j=1}^{k-1} 1/((j+1)(j+2)) = 1/2 - 1/(k+1) ≤ 1/2` gives `≤ k/8`,
  -- total `≤ k/9 + k/8 = 17k/72`!
  have hq : QRat.ofNat ((List.range k).foldl (fun acc j => acc + k / ((2 * j + 3) * (2 * j + 3))) 0)
      ≤ QRat.ofNat k * (QRat.ofNat 17 / QRat.ofNat 72) := by
    -- Helper: `foldl (acc + k / (2j+3)²) ≤ k * (1/9 + (1/4)*(1/2 - 1/(m+1)))` for `m ≥ 1`
    have haux : ∀ m : Nat, 1 ≤ m →
        QRat.ofNat ((List.range m).foldl (fun acc j => acc + k / ((2 * j + 3) * (2 * j + 3))) 0)
        ≤ QRat.ofNat k * (1 / QRat.ofNat 9 + (1 / QRat.ofNat 4) * (1 / QRat.ofNat 2 - 1 / QRat.ofNat (m + 1))) := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        cases m with
        | zero =>
          simp only [List.range_succ, List.range_zero, List.nil_append, List.foldl_cons, List.foldl_nil,
                     Nat.zero_add, Nat.mul_zero, QRat.sub_self, QRat.mul_zero, QRat.add_zero]
          have h9 : (0 : QRat) < QRat.ofNat 9 := QRat.ofNat_pos (by omega)
          have h1 : QRat.ofNat k * (1 / QRat.ofNat 9) = QRat.ofNat k / QRat.ofNat 9 := by
            change QRat.ofNat k * ((1 : QRat) * QRat.inv _) = QRat.ofNat k * QRat.inv _; rw [QRat.one_mul]
          rw [h1, QRat.le_div_iff h9, ← QRat.ofNat_mul, QRat.ofNat_le_ofNat, Nat.mul_comm]
          exact Nat.mul_div_le k 9
        | succ m' =>
          have ih' := ih (Nat.zero_lt_succ m')
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, QRat.ofNat_add]
          -- Need: `k / (2*(m'+1)+3)² ≤ k * (1/4) * (1/(m'+2) - 1/(m'+3))`
          have hstep : QRat.ofNat (k / ((2 * (m' + 1) + 3) * (2 * (m' + 1) + 3))) ≤
              QRat.ofNat k * ((1 / QRat.ofNat 4) * (1 / QRat.ofNat (m' + 2) - 1 / QRat.ofNat (m' + 3))) := by
            have hden_pos : (0 : QRat) < QRat.ofNat (4 * (m' + 2) * (m' + 3)) :=
              QRat.ofNat_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
            have hdiff_eq : (1 / QRat.ofNat 4) * (1 / QRat.ofNat (m' + 2) - 1 / QRat.ofNat (m' + 3)) =
                1 / QRat.ofNat (4 * (m' + 2) * (m' + 3)) := by
              have h1 : (1 : QRat) / QRat.ofNat (m' + 2) = QRat.mk 1 (m' + 2) (by omega) := QRat.ofNat_div_eq_mk 1 _ (by omega)
              have h2 : (1 : QRat) / QRat.ofNat (m' + 3) = QRat.mk 1 (m' + 3) (by omega) := QRat.ofNat_div_eq_mk 1 _ (by omega)
              have h3 : (1 : QRat) / QRat.ofNat 4 = QRat.mk 1 4 (by omega) := QRat.ofNat_div_eq_mk 1 4 (by omega)
              have h4 : (1 : QRat) / QRat.ofNat (4 * (m' + 2) * (m' + 3)) =
                        QRat.mk 1 (4 * (m' + 2) * (m' + 3)) (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) :=
                QRat.ofNat_div_eq_mk 1 _ _
              rw [h1, h2, h3, h4]
              apply Quotient.sound
              show RawRat.equiv
                (RawRat.mul ⟨1, 4, by omega⟩ (RawRat.add ⟨1, m' + 2, by omega⟩ (RawRat.neg ⟨1, m' + 3, by omega⟩)))
                ⟨1, 4 * (m' + 2) * (m' + 3), _⟩
              unfold RawRat.equiv RawRat.mul RawRat.add RawRat.neg
              simp only [Int.natCast_mul, Int.one_mul, Int.neg_mul]
              have hsub : (↑(m' + 3) : Int) + -(↑(m' + 2) : Int) = 1 := by omega
              rw [hsub, Int.one_mul, Int.mul_assoc]
            rw [hdiff_eq]
            have hmul : QRat.ofNat k * (1 / QRat.ofNat (4 * (m' + 2) * (m' + 3))) =
                        QRat.ofNat k / QRat.ofNat (4 * (m' + 2) * (m' + 3)) := by
              change QRat.ofNat k * ((1 : QRat) * QRat.inv _) = QRat.ofNat k * QRat.inv _; rw [QRat.one_mul]
            rw [hmul, QRat.le_div_iff hden_pos, ← QRat.ofNat_mul, QRat.ofNat_le_ofNat]
            have hle_den : 4 * (m' + 2) * (m' + 3) ≤ (2 * (m' + 1) + 3) * (2 * (m' + 1) + 3) := by
              have h4 : 4 * (m' + 2) * (m' + 3) = (2 * m' + 4) * (2 * m' + 6) := by
                have h1 : 4 * (m' + 2) * (m' + 3) = (2 * (m' + 2)) * (2 * (m' + 3)) := by
                  have : 4 = 2 * 2 := rfl; rw [this]; ac_rfl
                rw [h1]; congr 1 <;> omega
              have h5 : (2 * (m' + 1) + 3) * (2 * (m' + 1) + 3) = (2 * m' + 5) * (2 * m' + 5) := by
                congr 1 <;> omega
              rw [h4, h5]
              have e2 : (2 * m' + 4) * (2 * m' + 6) = (2 * m') * (2 * m') + 20 * m' + 24 := by
                rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
              have e3 : (2 * m' + 5) * (2 * m' + 5) = (2 * m') * (2 * m') + 20 * m' + 25 := by
                rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
              omega
            have h1 := Nat.mul_le_mul_right (k / ((2 * (m' + 1) + 3) * (2 * (m' + 1) + 3))) hle_den
            rw [Nat.mul_comm (k / _)]
            exact Nat.le_trans h1 (Nat.mul_div_le k _)
          have hsum := QRat.add_le_add ih' hstep
          have hrhs : QRat.ofNat k * (1 / QRat.ofNat 9 + 1 / QRat.ofNat 4 * (1 / QRat.ofNat 2 - 1 / QRat.ofNat (m' + 1 + 1))) +
                      QRat.ofNat k * (1 / QRat.ofNat 4 * (1 / QRat.ofNat (m' + 2) - 1 / QRat.ofNat (m' + 3))) =
                      QRat.ofNat k * (1 / QRat.ofNat 9 + 1 / QRat.ofNat 4 * (1 / QRat.ofNat 2 - 1 / QRat.ofNat (m' + 1 + 1 + 1))) := by
            rw [← QRat.left_distrib]
            congr 1
            rw [QRat.add_assoc]
            congr 1
            rw [← QRat.left_distrib]
            congr 1
            have ht : (1 / QRat.ofNat 2 - 1 / QRat.ofNat (m' + 2)) + (1 / QRat.ofNat (m' + 2) - 1 / QRat.ofNat (m' + 3)) =
                      1 / QRat.ofNat 2 - 1 / QRat.ofNat (m' + 3) := by
              rw [QRat.sub_eq_add_neg, QRat.sub_eq_add_neg, QRat.sub_eq_add_neg,
                  QRat.add_assoc, ← QRat.add_assoc (-(1 / QRat.ofNat (m' + 2))),
                  QRat.add_comm (-(1 / QRat.ofNat (m' + 2))), QRat.add_neg_cancel, QRat.zero_add]
            exact ht
          rwa [hrhs] at hsum
    cases k with
    | zero => simp; exact QRat.le_refl 0
    | succ k' =>
      have h1 := haux (k' + 1) (Nat.zero_lt_succ k')
      have hsub : 1 / QRat.ofNat 2 - 1 / QRat.ofNat (k' + 1 + 1) ≤ 1 / QRat.ofNat 2 := by
        have hpos : (0 : QRat) < 1 / QRat.ofNat (k' + 1 + 1) :=
          QRat.div_pos (QRat.ofNat_pos Nat.zero_lt_one) (QRat.ofNat_pos (by omega))
        have := QRat.add_le_add_right (QRat.le_of_lt hpos) (1 / QRat.ofNat 2 - 1 / QRat.ofNat (k' + 1 + 1))
        rw [QRat.zero_add, QRat.add_comm, QRat.sub_add_cancel] at this; exact this
      have h14_nn : (0 : QRat) ≤ 1 / QRat.ofNat 4 :=
        QRat.le_of_lt (QRat.div_pos (QRat.ofNat_pos Nat.zero_lt_one) (QRat.ofNat_pos (by omega)))
      have hfac_le : 1 / QRat.ofNat 9 + 1 / QRat.ofNat 4 * (1 / QRat.ofNat 2 - 1 / QRat.ofNat (k' + 1 + 1)) ≤
                     QRat.ofNat 17 / QRat.ofNat 72 := by
        have s1 := QRat.add_le_add (QRat.le_refl (1 / QRat.ofNat 9)) (QRat.mul_le_mul_of_nonneg_left hsub h14_nn)
        have h17 : 1 / QRat.ofNat 9 + 1 / QRat.ofNat 4 * (1 / QRat.ofNat 2) = QRat.ofNat 17 / QRat.ofNat 72 := by
          apply Quotient.sound
          show RawRat.equiv
            (RawRat.add (RawRat.mul (RawRat.ofNat 1) (RawRat.inv (RawRat.ofNat 9)))
              (RawRat.mul (RawRat.mul (RawRat.ofNat 1) (RawRat.inv (RawRat.ofNat 4)))
                          (RawRat.mul (RawRat.ofNat 1) (RawRat.inv (RawRat.ofNat 2)))))
            (RawRat.mul (RawRat.ofNat 17) (RawRat.inv (RawRat.ofNat 72)))
          unfold RawRat.equiv RawRat.add RawRat.mul RawRat.inv RawRat.ofNat; decide
        rwa [h17] at s1
      exact QRat.le_trans h1 (QRat.mul_le_mul_of_nonneg_left hfac_le (QRat.ofNat_le_ofNat.mpr (Nat.zero_le _)))
  have h72_pos : (0 : QRat) < QRat.ofNat 72 := QRat.ofNat_pos (by omega)
  have hrearr : QRat.ofNat k * (QRat.ofNat 17 / QRat.ofNat 72) = (QRat.ofNat (17 * k)) / QRat.ofNat 72 := by
    rw [QRat.ofNat_mul]
    change QRat.ofNat k * (QRat.ofNat 17 * QRat.inv (QRat.ofNat 72)) = (QRat.ofNat 17 * QRat.ofNat k) * QRat.inv (QRat.ofNat 72)
    rw [← QRat.mul_assoc, QRat.mul_comm (QRat.ofNat k)]
  rw [hrearr, QRat.le_div_iff h72_pos, ← QRat.ofNat_mul, QRat.ofNat_le_ofNat] at hq
  exact hq

theorem dpSubgroupCount_allOdd_lower (k : Nat) (hk : 1000 ≤ k) :
    k * k ≤ 200 * dpSubgroupCount allOddPrimes k := by
  -- Count odd squarefree integers `m` with `k / 2 < m ≤ k`: each contributes `m ≥ k / 2` to `dpSubgroupCount`!
  -- Number of odd integers `m` with `k / 2 < m ≤ k` is `≥ k / 4 - 1`.
  -- Every odd non-squarefree `m ≤ k` is divisible by `(2j+3)²` for some `j < k` (in fact `2j+3 ≤ k`).
  let oddHi := (List.range k).filter (fun i => decide (k / 2 < i + 1 ∧ (i + 1) % 2 = 1))
  let oddHiSqFree := oddHi.filter (fun i => isPSqFreeBool allOddPrimes (i + 1))
  let oddHiNonSq := oddHi.filter (fun i => !isPSqFreeBool allOddPrimes (i + 1))
  have hoddHi_len : k / 4 ≤ oddHi.length + 2 := by
    let target := k / 4 - 2
    let g : Fin target → Fin oddHi.length := fun t =>
      let idx := 2 * (k / 4 + 1 + t.val)
      have hmem : idx ∈ oddHi := by
        rw [List.mem_filter, List.mem_range, decide_eq_true_eq]
        have := t.isLt
        exact ⟨by omega, by omega, by omega⟩
      Equiv.listFindIdx idx oddHi hmem
    have hginj : ∀ a b : Fin target, g a = g b → a = b := by
      intro a b hab
      have hma : 2 * (k / 4 + 1 + a.val) ∈ oddHi := by
        rw [List.mem_filter, List.mem_range, decide_eq_true_eq]; have := a.isLt; exact ⟨by omega, by omega, by omega⟩
      have hmb : 2 * (k / 4 + 1 + b.val) ∈ oddHi := by
        rw [List.mem_filter, List.mem_range, decide_eq_true_eq]; have := b.isLt; exact ⟨by omega, by omega, by omega⟩
      have h1 := Equiv.listFindIdx_getElem (2 * (k / 4 + 1 + a.val)) oddHi hma
      have h2 := Equiv.listFindIdx_getElem (2 * (k / 4 + 1 + b.val)) oddHi hmb
      have hval : (g a).val = (g b).val := congrArg Fin.val hab
      dsimp only [g] at hval
      have heq : 2 * (k / 4 + 1 + a.val) = 2 * (k / 4 + 1 + b.val) := by rw [← h1, ← h2]; congr 1
      exact Fin.ext (by omega)
    have := Equiv.le_of_inj_fin g hginj
    omega
  -- Bound `oddHiNonSq.length ≤ ∑_{j=0}^{k-1} k / (2j+3)²`
  have hnonsq_le : oddHiNonSq.length ≤ (List.range k).foldl (fun acc j => acc + k / ((2 * j + 3) * (2 * j + 3))) 0 := by
    -- Every `i ∈ oddHiNonSq` has `i + 1` odd and NOT `allOddPrimes`-squarefree, hence divisible by `(2j+3)²` for some `j < k`
    have hcov : ∀ i ∈ oddHiNonSq, ∃ j < k, ((2 * j + 3) * (2 * j + 3)) ∣ (i + 1) := by
      intro i hi
      have hm1 := List.mem_filter.mp hi
      have hm2 := List.mem_filter.mp hm1.1
      have hiR := List.mem_range.mp hm2.1
      have hodd := (of_decide_eq_true hm2.2).2
      have hnot : ¬IsPSqFree allOddPrimes (i + 1) := by
        intro hsq
        have htr := (isPSqFreeBool_eq_true allOddPrimes (i + 1)).mpr hsq
        rw [htr] at hm1; simp at hm1
      -- Since `i + 1 ≥ 1` and odd, all prime factors of `i + 1` are odd primes (so satisfy `allOddPrimes`).
      -- Therefore `¬IsPSqFree` means `∃ p, IsPrime p ∧ p * p ∣ (i + 1)`!
      have hex_p : ∃ p, IsPrime p ∧ p * p ∣ (i + 1) := Classical.byContradiction fun hno => hnot ⟨Nat.zero_lt_succ i,
        fun p hp hpd => by
          unfold allOddPrimes; rw [Bool.and_eq_true, isPrimeBool_eq_true, decide_eq_true_eq]
          refine ⟨hp, ?_⟩
          by_cases hp2 : p = 2
          · subst hp2; obtain ⟨t, ht⟩ := hpd; omega
          · have := hp.1; omega,
        fun p hp hpp => hno ⟨p, hp, hpp⟩⟩
      obtain ⟨p, hp, hpp⟩ := hex_p
      have hp_odd : p % 2 = 1 := Classical.byContradiction fun hne => by
        have h2p : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
        have h2i : 2 ∣ (i + 1) := Nat.dvd_trans h2p (Nat.dvd_trans (Nat.dvd_mul_right p p) hpp)
        obtain ⟨t, ht⟩ := h2i; omega
      have hp3 : 3 ≤ p := by have := hp.1; omega
      have hp_le : p ≤ k := Nat.le_trans (Nat.le_of_dvd (Nat.zero_lt_succ i) (Nat.dvd_trans (Nat.dvd_mul_right p p) hpp)) (by omega)
      refine ⟨(p - 3) / 2, by omega, ?_⟩
      have heq : 2 * ((p - 3) / 2) + 3 = p := by omega
      rwa [heq]
    have hunion : ∀ (L : List Nat) (m : Nat),
        (∀ i ∈ L, ∃ j < m, ((2 * j + 3) * (2 * j + 3)) ∣ (i + 1)) →
        L.Nodup → (∀ i ∈ L, i < k) →
        L.length ≤ (List.range m).foldl (fun acc j => acc + k / ((2 * j + 3) * (2 * j + 3))) 0 := by
      intro L m
      induction m generalizing L with
      | zero =>
        intro hc _ _; cases L with
        | nil => simp
        | cons x xs => obtain ⟨j, hj, _⟩ := hc x List.mem_cons_self; omega
      | succ m ih =>
        intro hc hnd hlt
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        let d := (2 * m + 3) * (2 * m + 3)
        let L_hit := L.filter (fun i => decide (d ∣ (i + 1)))
        let L_miss := L.filter (fun i => !decide (d ∣ (i + 1)))
        have hsplit : L.length = L_hit.length + L_miss.length := by
          clear hc hnd hlt ih
          induction L with
          | nil => simp [L_hit, L_miss]
          | cons x xs ihL =>
            simp only [L_hit, L_miss, List.filter_cons, List.length_cons] at ihL ⊢
            cases decide (d ∣ (x + 1)) <;> simp <;> omega
        have hmiss_cov : ∀ i ∈ L_miss, ∃ j < m, ((2 * j + 3) * (2 * j + 3)) ∣ (i + 1) := by
          intro i hi; have hm := List.mem_filter.mp hi
          obtain ⟨j, hj, hjd⟩ := hc i hm.1
          by_cases hjm : j = m
          · subst hjm; rw [decide_eq_true hjd] at hm; simp at hm
          · exact ⟨j, by omega, hjd⟩
        have hmiss_le := ih L_miss hmiss_cov (List.Pairwise.filter _ hnd) (fun i hi => hlt i (List.mem_filter.mp hi).1)
        -- `L_hit.length ≤ k / d` via counting multiples of `d` in `[1..k]`
        have hhit_le : L_hit.length ≤ k / d := by
          let target := (List.range k).filter (fun i => decide (d ∣ (i + 1)))
          have hsub : ∀ i ∈ L_hit, i ∈ target := fun i hi => by
            have hm := List.mem_filter.mp hi
            exact List.mem_filter.mpr ⟨List.mem_range.mpr (hlt i hm.1), hm.2⟩
          let f : Fin L_hit.length → Fin target.length := fun idx =>
            Equiv.listFindIdx (L_hit[idx.val]'idx.isLt) target (hsub _ (List.getElem_mem idx.isLt))
          have hnd_hit : L_hit.Nodup := List.Pairwise.filter _ hnd
          have hfinj : ∀ a b : Fin L_hit.length, f a = f b → a = b := by
            intro a b hab
            have h1 := Equiv.listFindIdx_getElem (L_hit[a.val]'a.isLt) target (hsub _ (List.getElem_mem a.isLt))
            have h2 := Equiv.listFindIdx_getElem (L_hit[b.val]'b.isLt) target (hsub _ (List.getElem_mem b.isLt))
            have hval : (f a).val = (f b).val := congrArg Fin.val hab
            dsimp only [f] at hval
            have h3 : L_hit[a.val]'a.isLt = L_hit[b.val]'b.isLt := by rw [← h1, ← h2]; congr 1
            have aux : ∀ {l : List Nat}, l.Nodup → ∀ {x y : Nat} (hx : x < l.length) (hy : y < l.length),
                l[x]'hx = l[y]'hy → x = y := by
              intro l; induction l with
              | nil => intro _ _ _ hx; exact absurd hx (Nat.not_lt_zero _)
              | cons z zs ihz =>
                intro hnd' x y hx hy heq'
                cases x with
                | zero => cases y with
                  | zero => rfl
                  | succ y' =>
                    have hc := List.nodup_cons.mp hnd'
                    have hm : z ∈ zs := by have : z = zs[y']'(Nat.lt_of_succ_lt_succ hy) := heq'; rw [this]; exact List.getElem_mem _
                    exact absurd hm hc.1
                | succ x' => cases y with
                  | zero =>
                    have hc := List.nodup_cons.mp hnd'
                    have hm : z ∈ zs := by have : zs[x']'(Nat.lt_of_succ_lt_succ hx) = z := heq'; rw [← this]; exact List.getElem_mem _
                    exact absurd hm hc.1
                  | succ y' =>
                    have hc := List.nodup_cons.mp hnd'
                    exact congrArg Nat.succ (ihz hc.2 (Nat.lt_of_succ_lt_succ hx) (Nat.lt_of_succ_lt_succ hy) heq')
            exact Fin.ext (aux hnd_hit a.isLt b.isLt h3)
          have hle1 : L_hit.length ≤ target.length := Equiv.le_of_inj_fin f hfinj
          -- `target.length ≤ k / d`
          have hle2 : target.length ≤ k / d := by
            have hd1 : 1 ≤ d := Nat.mul_pos (by omega) (by omega)
            have aux_m : ∀ r, ((List.range r).filter (fun i => decide (d ∣ (i + 1)))).length ≤ r / d := by
              intro r; induction r with
              | zero => simp
              | succ r ihr =>
                rw [List.range_succ, List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
                by_cases hdiv : d ∣ (r + 1)
                · simp only [decide_eq_true hdiv, ↓reduceIte, List.length_cons, List.length_nil]
                  obtain ⟨q, hq⟩ := hdiv
                  have hq1 : 1 ≤ q := by cases q with | zero => simp at hq | succ _ => exact Nat.zero_lt_succ _
                  have hdiv1 : (r + 1) / d = q := by rw [hq, Nat.mul_div_cancel_left q (by omega)]
                  have hdiv2 : r / d = q - 1 := by
                    have hr : r = d * (q - 1) + (d - 1) := by
                      have : d * (q - 1) + d = d * q := by rw [← Nat.mul_succ]; congr 1; omega
                      omega
                    rw [hr, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
                  omega
                · simp only [decide_eq_false hdiv, Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.add_zero]
                  exact Nat.le_trans ihr (Nat.div_le_div_right (Nat.le_succ r))
            exact aux_m k
          exact Nat.le_trans hle1 hle2
        have hhit_le' : L_hit.length ≤ k / ((2 * m + 3) * (2 * m + 3)) := hhit_le
        omega
    exact hunion oddHiNonSq k hcov (List.Pairwise.filter _ (List.Pairwise.filter _ List.nodup_range))
      (fun i hi => List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp hi).1).1)
  have hsplit_odd : oddHi.length = oddHiSqFree.length + oddHiNonSq.length := by
    have hlen : ∀ (L : List Nat) (f : Nat → Bool), L.length = (L.filter f).length + (L.filter (fun x => !f x)).length := by
      intro L f; induction L with
      | nil => simp
      | cons x xs ih => simp only [List.filter_cons, List.length_cons]; cases f x <;> simp <;> omega
    exact hlen oddHi (fun i => isPSqFreeBool allOddPrimes (i + 1))
  have hsq_card : k ≤ 72 * oddHiSqFree.length + 216 := by
    have hsum72 := sum_inv_odd_sq_le k
    omega
  -- Now `dpSubgroupCount allOddPrimes k ≥ (k / 2) * oddHiSqFree.length`!
  have hdp_ge : (k / 2) * oddHiSqFree.length ≤ dpSubgroupCount allOddPrimes k := by
    -- Induction on `r ≤ k`: `dpSubgroupCount allOddPrimes r ≥ (k / 2) * (oddHiSqFree.filter (· < r)).length`
    have haux : ∀ r : Nat, (k / 2) * (oddHiSqFree.filter (fun i => decide (i < r))).length ≤ dpSubgroupCount allOddPrimes r := by
      intro r
      induction r with
      | zero =>
        have hempty : oddHiSqFree.filter (fun i => decide (i < 0)) = [] := by
          have : ∀ L : List Nat, L.filter (fun i => decide (i < 0)) = [] := fun L => by
            induction L with | nil => rfl | cons x xs ih => simp
          exact this _
        rw [hempty]; simp
      | succ r ih =>
        unfold dpSubgroupCount
        -- Count how many elements of `oddHiSqFree` equal `r`: at most 1 (since Nodup), and if `r ∈ oddHiSqFree`,
        -- then `r + 1 > k / 2` and `dpSubgroupCountAt allOddPrimes (r + 1) = r + 1 ≥ k / 2`!
        have hfilt : (oddHiSqFree.filter (fun i => decide (i < r + 1))).length ≤
            (oddHiSqFree.filter (fun i => decide (i < r))).length + (if r ∈ oddHiSqFree then 1 else 0) := by
          have hnd : oddHiSqFree.Nodup := List.Pairwise.filter _ (List.Pairwise.filter _ List.nodup_range)
          have hgen : ∀ (L : List Nat), L.Nodup →
              (L.filter (fun i => decide (i < r + 1))).length ≤
              (L.filter (fun i => decide (i < r))).length + (if r ∈ L then 1 else 0) := by
            intro L
            induction L with
            | nil => intro _; simp
            | cons x xs ihL =>
              intro hndL
              have hc := List.nodup_cons.mp hndL
              have ih' := ihL hc.2
              simp only [List.filter_cons, List.mem_cons]
              by_cases hxr : x = r
              · subst hxr
                have hlt1 : decide (x < x + 1) = true := decide_eq_true (Nat.lt_succ_self x)
                have hlt2 : decide (x < x) = false := decide_eq_false (Nat.lt_irrefl x)
                have hnot : ¬(x ∈ xs) := hc.1
                simp only [hlt1, hlt2, Bool.false_eq_true, ↓reduceIte, true_or, List.length_cons]
                simp only [hnot, ↓reduceIte] at ih'
                omega
              · have hiff : (x < r + 1) ↔ (x < r) := by omega
                by_cases hxlt : x < r
                · have h1 : decide (x < r + 1) = true := decide_eq_true (hiff.mpr hxlt)
                  have h2 : decide (x < r) = true := decide_eq_true hxlt
                  simp only [h1, h2, ↓reduceIte, List.length_cons]
                  by_cases hrm : r ∈ xs
                  · simp only [hrm, or_true, ↓reduceIte] at ih' ⊢; omega
                  · have hrm' : ¬(r = x ∨ r ∈ xs) := by intro h; rcases h with h | h; exact hxr h.symm; exact hrm h
                    simp only [hrm, ↓reduceIte] at ih' ⊢; omega
                · have h1 : decide (x < r + 1) = false := decide_eq_false (fun h => hxlt (hiff.mp h))
                  have h2 : decide (x < r) = false := decide_eq_false hxlt
                  simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
                  by_cases hrm : r ∈ xs
                  · simp only [hrm, or_true, ↓reduceIte] at ih' ⊢; omega
                  · have hrm' : ¬(r = x ∨ r ∈ xs) := by intro h; rcases h with h | h; exact hxr h.symm; exact hrm h
                    simp only [hrm, ↓reduceIte] at ih' ⊢; omega
          exact hgen oddHiSqFree hnd
        by_cases hrmem : r ∈ oddHiSqFree
        · simp only [hrmem, ↓reduceIte] at hfilt
          have hm1 := List.mem_filter.mp hrmem
          have hm2 := List.mem_filter.mp hm1.1
          have hhi := (of_decide_eq_true hm2.2).1
          have hodd := (of_decide_eq_true hm2.2).2
          have hsq := (isPSqFreeBool_eq_true allOddPrimes (r + 1)).mp hm1.2
          have hgt1 : r + 1 ≠ 1 := by omega
          have hneven : ¬((r + 1) % 2 = 0 ∧ IsPSqFree allOddPrimes ((r + 1) / 2)) := by omega
          have hat : dpSubgroupCountAt allOddPrimes (r + 1) = r + 1 := by
            unfold dpSubgroupCountAt; simp [hneven, hsq]
          rw [hat]
          have hmul := Nat.mul_le_mul_left (k / 2) hfilt
          rw [Nat.mul_add, Nat.mul_one] at hmul
          omega
        · simp only [hrmem, ↓reduceIte, Nat.add_zero] at hfilt
          have hmul := Nat.mul_le_mul_left (k / 2) hfilt
          omega
    have hall : oddHiSqFree.filter (fun i => decide (i < k)) = oddHiSqFree := by
      have hgen : ∀ L : List Nat, (∀ i ∈ L, i < k) → L.filter (fun i => decide (i < k)) = L := by
        intro L; induction L with
        | nil => intro _; rfl
        | cons x xs ih =>
          intro h; simp only [List.filter_cons, decide_eq_true (h x List.mem_cons_self), ↓reduceIte]
          congr 1; exact ih (fun i hi => h i (List.mem_cons_of_mem x hi))
      exact hgen oddHiSqFree (fun i hi => List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp hi).1).1)
    have h1 := haux k
    rwa [hall] at h1
  -- Combine `k ≤ 72 * oddHiSqFree.length + 144`, `k ≥ 1000`, and `(k/2) * oddHiSqFree.length ≤ dpSubgroupCount`:
  -- `200 * dpSubgroupCount ≥ 200 * (k / 2) * oddHiSqFree.length`
  -- Since `72 * oddHiSqFree.length ≥ k - 144` and `200 * (k / 2) ≥ 99 * k` (as `k ≥ 1000`):
  -- `72 * (200 * dpSubgroupCount) ≥ 99 * k * (k - 144) = 72 * k * k + k * (27 * k - 14256) ≥ 72 * k * k`!
  have h1 : 72 * (200 * dpSubgroupCount allOddPrimes k) ≥ 200 * (k / 2) * (72 * oddHiSqFree.length) := by
    have ha := Nat.mul_le_mul_left (72 * 200) hdp_ge
    have hl : 72 * 200 * ((k / 2) * oddHiSqFree.length) = 200 * (k / 2) * (72 * oddHiSqFree.length) := by ac_rfl
    have hr : 72 * 200 * dpSubgroupCount allOddPrimes k = 72 * (200 * dpSubgroupCount allOddPrimes k) := by ac_rfl
    rw [hl, hr] at ha; exact ha
  have h2 : 99 * k ≤ 200 * (k / 2) := by omega
  have h3 : k - 216 ≤ 72 * oddHiSqFree.length := by omega
  have h4 : (99 * k) * (k - 216) ≤ 200 * (k / 2) * (72 * oddHiSqFree.length) := Nat.mul_le_mul h2 h3
  have h5 : 72 * (k * k) ≤ (99 * k) * (k - 216) := by
    have heq : (99 * k) * (k - 216) + 99 * 216 * k = 99 * (k * k) := by
      have : (99 * k) * (k - 216) + (99 * k) * 216 = (99 * k) * ((k - 216) + 216) := (Nat.mul_add _ _ _).symm
      have hsub : (k - 216) + 216 = k := by omega
      rw [hsub] at this
      have h1' : (99 * k) * 216 = 99 * 216 * k := by ac_rfl
      have h2' : (99 * k) * k = 99 * (k * k) := by ac_rfl
      rw [h1', h2'] at this; exact this
    have hbig : 99 * 216 * k ≤ 27 * (k * k) := by
      have : 99 * 216 ≤ 27 * k := by omega
      have hm := Nat.mul_le_mul_right k this
      have hr : 27 * k * k = 27 * (k * k) := by ac_rfl
      rwa [hr] at hm
    omega
  have h6 : 72 * (k * k) ≤ 72 * (200 * dpSubgroupCount allOddPrimes k) :=
    Nat.le_trans h5 (Nat.le_trans h4 h1)
  exact Nat.le_of_mul_le_mul_left h6 (by omega)

theorem dpSubgroupCount_pos (P : Nat → Bool) {k : Nat} (hk : 1 ≤ k) : 1 ≤ dpSubgroupCount P k := by
  induction k with
  | zero => omega
  | succ k ih =>
    unfold dpSubgroupCount
    cases k with
    | zero => unfold dpSubgroupCountAt; simp
    | succ k' => have := ih (Nat.zero_lt_succ k'); omega

/-- Endpoint `α = 0` of MO 512552, realized by `G = D_{allOddPrimes}`. -/
theorem case_zero :
    ∃ (G : Type) (_ : Group G),
      IsInfinite G ∧ IsResiduallyFinite G ∧
      ∃ (N S : Nat → Nat),
        (∀ k : Nat, 1 ≤ k →
          IsSubgroupCount G k (S k) ∧ IsNormalSubgroupCount G k (N k) ∧ 1 ≤ S k) ∧
        Real.TendstoRat (fun k => QRat.ofNat (N k) / QRat.ofNat (S k)) Real.zero := by
  have hP3 : ∀ p, allOddPrimes p = true → 3 ≤ p := fun p h => (allOddPrimes_spec p h).2
  refine ⟨DP allOddPrimes, groupInst hP3, isInfinite_DP_allOddPrimes,
    isResiduallyFinite_DP allOddPrimes_spec, dpNormalCount allOddPrimes, dpSubgroupCount allOddPrimes,
    fun k hk => ⟨isSubgroupCount_DP allOddPrimes_spec k, isNormalSubgroupCount_DP allOddPrimes_spec k,
                 dpSubgroupCount_pos allOddPrimes hk⟩, ?_⟩
  intro ε hε
  obtain ⟨M, hM1, hM⟩ := QRat.archimedean (ε / QRat.ofNat 200) (QRat.div_pos hε (QRat.ofNat_pos (by omega)))
  refine ⟨max 1000 M, fun k hk => ?_⟩
  have hk1000 : 1000 ≤ k := Nat.le_trans (Nat.le_max_left _ _) hk
  have hkM : M ≤ k := Nat.le_trans (Nat.le_max_right _ _) hk
  have hS_pos : (0 : QRat) < QRat.ofNat (dpSubgroupCount allOddPrimes k) :=
    QRat.ofNat_pos (dpSubgroupCount_pos allOddPrimes (by omega))
  have hratio_nn : (0 : QRat) ≤ QRat.ofNat (dpNormalCount allOddPrimes k) / QRat.ofNat (dpSubgroupCount allOddPrimes k) := by
    rw [QRat.le_div_iff hS_pos, QRat.zero_mul]
    exact QRat.ofNat_le_ofNat.mpr (Nat.zero_le _)
  have hratio_le : QRat.ofNat (dpNormalCount allOddPrimes k) / QRat.ofNat (dpSubgroupCount allOddPrimes k) ≤ ε := by
    -- `N_k / S_k ≤ k / (k² / 200) = 200 / k ≤ 200 / M < ε`!
    have hstep1 : QRat.ofNat (dpNormalCount allOddPrimes k) / QRat.ofNat (dpSubgroupCount allOddPrimes k) ≤
                  QRat.ofNat 200 / QRat.ofNat k := by
      have hk_pos : (0 : QRat) < QRat.ofNat k := QRat.ofNat_pos (by omega)
      rw [QRat.div_le_iff hS_pos]
      have hrearr : QRat.ofNat 200 / QRat.ofNat k * QRat.ofNat (dpSubgroupCount allOddPrimes k) =
                    (QRat.ofNat (200 * dpSubgroupCount allOddPrimes k)) / QRat.ofNat k := by
        rw [QRat.ofNat_mul]
        change (QRat.ofNat 200 * QRat.inv (QRat.ofNat k)) * _ = (QRat.ofNat 200 * _) * QRat.inv (QRat.ofNat k)
        rw [QRat.mul_assoc, QRat.mul_comm (QRat.inv _), ← QRat.mul_assoc]
      rw [hrearr, QRat.le_div_iff hk_pos, ← QRat.ofNat_mul, QRat.ofNat_le_ofNat]
      exact Nat.le_trans (Nat.mul_le_mul_right k (dpNormalCount_le allOddPrimes k)) (dpSubgroupCount_allOdd_lower k hk1000)
    have hstep2 : QRat.ofNat 200 / QRat.ofNat k ≤ ε := by
      have hk_pos : (0 : QRat) < QRat.ofNat k := QRat.ofNat_pos (by omega)
      have hM_pos : (0 : QRat) < QRat.ofNat M := QRat.ofNat_pos hM1
      have h200_pos : (0 : QRat) < QRat.ofNat 200 := QRat.ofNat_pos (by omega)
      have h1k_le : 1 / QRat.ofNat k ≤ 1 / QRat.ofNat M := by
        rw [QRat.div_le_iff hk_pos]
        have : (1 : QRat) / QRat.ofNat M * QRat.ofNat k = QRat.ofNat k / QRat.ofNat M := by
          change ((1 : QRat) * QRat.inv _) * QRat.ofNat k = QRat.ofNat k * QRat.inv _; rw [QRat.one_mul, QRat.mul_comm]
        rw [this, QRat.le_div_iff hM_pos, QRat.one_mul]
        exact QRat.ofNat_le_ofNat.mpr hkM
      have h1k_lt : 1 / QRat.ofNat k ≤ ε / QRat.ofNat 200 := QRat.le_trans h1k_le (QRat.le_of_lt hM)
      have hm := QRat.mul_le_mul_of_nonneg_left h1k_lt (QRat.le_of_lt h200_pos)
      have hl : QRat.ofNat 200 * (1 / QRat.ofNat k) = QRat.ofNat 200 / QRat.ofNat k := by
        change QRat.ofNat 200 * ((1 : QRat) * QRat.inv _) = QRat.ofNat 200 * QRat.inv _; rw [QRat.one_mul]
      have hr : QRat.ofNat 200 * (ε / QRat.ofNat 200) = ε := by
        change QRat.ofNat 200 * (ε * QRat.inv (QRat.ofNat 200)) = ε
        rw [← QRat.mul_assoc, QRat.mul_comm (QRat.ofNat 200) ε, QRat.mul_assoc,
            QRat.mul_inv_cancel (QRat.ne_zero_of_pos h200_pos), QRat.mul_one]
      rwa [hl, hr] at hm
    exact QRat.le_trans hstep1 hstep2
  constructor
  · change Real.ofRat 0 ≤ Real.ofRat _
    rw [Real.ofRat_le_ofRat]
    have := QRat.add_le_add hratio_nn (QRat.le_of_lt hε)
    rwa [QRat.add_zero] at this
  · change Real.ofRat _ ≤ Real.ofRat 0
    rw [Real.ofRat_le_ofRat]
    have := QRat.add_le_add_right hratio_le (-ε)
    rwa [QRat.add_neg_cancel] at this

end DP

end MO512552



