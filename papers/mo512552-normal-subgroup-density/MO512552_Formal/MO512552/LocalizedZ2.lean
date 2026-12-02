/-
  MO512552/LocalizedZ2.lean
  The localized abelian group A_S² = ℤ[1/S]² for a set of primes S with ∑_{p ∈ S} 1/p < ∞:
    - Group structure, infinitude, residual finiteness (when S misses infinitely many primes),
    - Complete Hermite Normal Form classification of all finite-index subgroups,
    - Exact index-d subgroup count = σ₁(d) for gcd(d, S) = 1 and 0 otherwise,
    - Elementary inclusion-exclusion asymptotic S_k(A_S²) / k² → c_S > 0.
  Pure Lean 4.36.0 — zero Mathlib dependencies.
-/

import MO512552.RatReal
import MO512552.GroupDef
import MO512552.Primes
import MO512552.GreedyPrimes

namespace MO512552

/-! ### 1. `CoprimeToS` and `sigma1` -/

def CoprimeToS (S : Nat → Bool) (d : Nat) : Prop :=
  1 ≤ d ∧ ∀ p : Nat, IsPrime p → p ∣ d → S p = false

private def coprimeToSAux (S : Nat → Bool) (d : Nat) : Nat → Bool
  | 0 => true
  | r + 1 =>
    if IsPrime (r + 1) ∧ (r + 1) ∣ d then
      (!S (r + 1)) && coprimeToSAux S d r
    else coprimeToSAux S d r

def coprimeToSBool (S : Nat → Bool) (d : Nat) : Bool :=
  decide (1 ≤ d) && coprimeToSAux S d d

private theorem coprimeToSAux_eq_true (S : Nat → Bool) (d : Nat) :
    ∀ b, coprimeToSAux S d b = true ↔ ∀ p, p ≤ b → IsPrime p → p ∣ d → S p = false
  | 0 => by simp [coprimeToSAux]; intro hp; have := hp.1; omega
  | b + 1 => by
    unfold coprimeToSAux
    by_cases h : IsPrime (b + 1) ∧ (b + 1) ∣ d
    · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn), Bool.and_eq_true, Bool.not_eq_true',
          coprimeToSAux_eq_true S d b]
      constructor
      · rintro ⟨hS, hall⟩ p hple hp hpd
        by_cases heq : p = b + 1
        · subst heq; exact hS
        · exact hall p (by omega) hp hpd
      · intro hall
        exact ⟨hall (b + 1) (Nat.le_refl _) h.1 h.2, fun p hple hp hpd => hall p (by omega) hp hpd⟩
    · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h), coprimeToSAux_eq_true S d b]
      constructor
      · intro hall p hple hp hpd
        by_cases heq : p = b + 1
        · subst heq; exact absurd ⟨hp, hpd⟩ h
        · exact hall p (by omega) hp hpd
      · intro hall p hple hp hpd
        exact hall p (by omega) hp hpd

theorem coprimeToSBool_eq_true (S : Nat → Bool) (d : Nat) :
    coprimeToSBool S d = true ↔ CoprimeToS S d := by
  unfold coprimeToSBool CoprimeToS
  rw [Bool.and_eq_true, decide_eq_true_eq, coprimeToSAux_eq_true]
  exact ⟨fun ⟨hd, h⟩ => ⟨hd, fun p hp hpd => h p (Nat.le_of_dvd hd hpd) hp hpd⟩,
         fun ⟨hd, h⟩ => ⟨hd, fun p _ hp hpd => h p hp hpd⟩⟩

instance decCoprimeToS (S : Nat → Bool) (d : Nat) : Decidable (CoprimeToS S d) :=
  if h : coprimeToSBool S d = true then isTrue ((coprimeToSBool_eq_true S d).mp h)
  else isFalse (fun hd => h ((coprimeToSBool_eq_true S d).mpr hd))

/-- Sum of divisors `σ₁(d) = ∑_{a ∣ d, 1 ≤ a ≤ d} a`. -/
def sigma1 (d : Nat) : Nat :=
  (List.range d).foldl (fun acc i => if (i + 1) ∣ d then acc + (i + 1) else acc) 0

def as2CountAt (S : Nat → Bool) (d : Nat) : Nat :=
  if CoprimeToS S d then sigma1 d else 0

def as2Count (S : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => as2Count S k + as2CountAt S (k + 1)

theorem coprimeToS_one (S : Nat → Bool) : CoprimeToS S 1 :=
  ⟨Nat.le_refl 1, fun p hp h1 => by have := Nat.le_of_dvd Nat.zero_lt_one h1; have := hp.1; omega⟩

theorem coprimeToS_mul {S : Nat → Bool} {a b : Nat} (ha : CoprimeToS S a) (hb : CoprimeToS S b) :
    CoprimeToS S (a * b) :=
  ⟨Nat.mul_pos ha.1 hb.1, fun p hp hab => by
    rcases isPrime_dvd_mul hp hab with h1 | h2
    · exact ha.2 p hp h1
    · exact hb.2 p hp h2⟩

theorem coprimeToS_of_dvd {S : Nat → Bool} {a d : Nat} (hd : CoprimeToS S d) (ha1 : 1 ≤ a) (had : a ∣ d) :
    CoprimeToS S a :=
  ⟨ha1, fun p hp hpa => hd.2 p hp (Nat.dvd_trans hpa had)⟩

/-- If `CoprimeToS S d` and every prime factor of `v` is in `S`, then `Nat.Coprime d v`. -/
theorem coprime_of_coprimeToS {S : Nat → Bool} {d v : Nat} (hd : CoprimeToS S d)
    (_hv1 : 1 ≤ v) (hv : ∀ p, IsPrime p → p ∣ v → S p = true) : Nat.Coprime d v := by
  exact Classical.byContradiction fun hne => by
    have hg : 2 ≤ Nat.gcd d v := by
      have hpos : 0 < Nat.gcd d v := Nat.gcd_pos_of_pos_left v hd.1
      have h1 : Nat.gcd d v ≠ 1 := hne
      omega
    obtain ⟨p, hp, hpg⟩ := exists_prime_dvd (Nat.gcd d v) hg
    have hpd : p ∣ d := Nat.dvd_trans hpg (Nat.gcd_dvd_left d v)
    have hpv : p ∣ v := Nat.dvd_trans hpg (Nat.gcd_dvd_right d v)
    have h1 := hd.2 p hp hpd
    have h2 := hv p hp hpv
    rw [h1] at h2; cases h2

/-! ### 2. The localized additive group `AS S = ℤ[1/S]` and `AS2 S = (ℤ[1/S])²` -/

structure RawAS (S : Nat → Bool) where
  num : Int
  den : Nat
  den_pos : 0 < den
  den_in_S : ∀ p : Nat, IsPrime p → p ∣ den → S p = true

namespace RawAS

variable {S : Nat → Bool}

def toRawRat (x : RawAS S) : RawRat := ⟨x.num, x.den, x.den_pos⟩

def equiv (a b : RawAS S) : Prop := RawRat.equiv a.toRawRat b.toRawRat

def setoid (S : Nat → Bool) : Setoid (RawAS S) where
  r := equiv
  iseqv := ⟨fun a => RawRat.equiv_refl a.toRawRat,
            fun h => RawRat.equiv_symm h,
            fun h1 h2 => RawRat.equiv_trans h1 h2⟩

def zero : RawAS S where
  num := 0
  den := 1
  den_pos := Nat.zero_lt_one
  den_in_S p hp h1 := by have := Nat.le_of_dvd Nat.zero_lt_one h1; have := hp.1; omega

def ofInt (n : Int) : RawAS S where
  num := n
  den := 1
  den_pos := Nat.zero_lt_one
  den_in_S p hp h1 := by have := Nat.le_of_dvd Nat.zero_lt_one h1; have := hp.1; omega

def add (a b : RawAS S) : RawAS S where
  num := a.num * b.den + b.num * a.den
  den := a.den * b.den
  den_pos := Nat.mul_pos a.den_pos b.den_pos
  den_in_S p hp h := by
    rcases isPrime_dvd_mul hp h with h1 | h2
    · exact a.den_in_S p hp h1
    · exact b.den_in_S p hp h2

def neg (a : RawAS S) : RawAS S where
  num := -a.num
  den := a.den
  den_pos := a.den_pos
  den_in_S := a.den_in_S

end RawAS

abbrev AS (S : Nat → Bool) := Quotient (RawAS.setoid S)

namespace AS

variable {S : Nat → Bool}

def zero : AS S := Quotient.mk (RawAS.setoid S) RawAS.zero
def ofInt (n : Int) : AS S := Quotient.mk (RawAS.setoid S) (RawAS.ofInt n)

def add : AS S → AS S → AS S :=
  Quotient.lift₂ (fun a b => Quotient.mk (RawAS.setoid S) (RawAS.add a b))
    (fun _ _ _ _ ha hb => Quotient.sound (RawRat.add_congr ha hb))

def neg : AS S → AS S :=
  Quotient.lift (fun a => Quotient.mk (RawAS.setoid S) (RawAS.neg a))
    (fun _ _ ha => Quotient.sound (RawRat.neg_congr ha))

@[instance_reducible] instance instGroupAS : Group (AS S) where
  mul := add
  one := zero
  inv := neg
  mul_assoc a b c := by
    induction a using Quotient.ind with | _ x =>
    induction b using Quotient.ind with | _ y =>
    induction c using Quotient.ind with | _ z =>
    apply Quotient.sound
    show RawRat.equiv (RawRat.add (RawRat.add x.toRawRat y.toRawRat) z.toRawRat)
                      (RawRat.add x.toRawRat (RawRat.add y.toRawRat z.toRawRat))
    exact Quotient.exact (QRat.add_assoc (Quotient.mk RawRat.setoid x.toRawRat)
      (Quotient.mk RawRat.setoid y.toRawRat) (Quotient.mk RawRat.setoid z.toRawRat))
  one_mul a := by
    induction a using Quotient.ind with | _ x =>
    apply Quotient.sound
    show RawRat.equiv (RawRat.add RawRat.zero x.toRawRat) x.toRawRat
    exact Quotient.exact (QRat.zero_add (Quotient.mk RawRat.setoid x.toRawRat))
  mul_one a := by
    induction a using Quotient.ind with | _ x =>
    apply Quotient.sound
    show RawRat.equiv (RawRat.add x.toRawRat RawRat.zero) x.toRawRat
    exact Quotient.exact (QRat.add_zero (Quotient.mk RawRat.setoid x.toRawRat))
  inv_mul_cancel a := by
    induction a using Quotient.ind with | _ x =>
    apply Quotient.sound
    show RawRat.equiv (RawRat.add (RawRat.neg x.toRawRat) x.toRawRat) RawRat.zero
    have h := QRat.add_neg_cancel (Quotient.mk RawRat.setoid x.toRawRat)
    rw [QRat.add_comm] at h
    exact Quotient.exact h
  mul_inv_cancel a := by
    induction a using Quotient.ind with | _ x =>
    apply Quotient.sound
    show RawRat.equiv (RawRat.add x.toRawRat (RawRat.neg x.toRawRat)) RawRat.zero
    exact Quotient.exact (QRat.add_neg_cancel (Quotient.mk RawRat.setoid x.toRawRat))

theorem mul_comm (a b : AS S) : Group.mul a b = Group.mul b a := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  apply Quotient.sound
  show RawRat.equiv (RawRat.add x.toRawRat y.toRawRat) (RawRat.add y.toRawRat x.toRawRat)
  exact Quotient.exact (QRat.add_comm (Quotient.mk RawRat.setoid x.toRawRat) (Quotient.mk RawRat.setoid y.toRawRat))

theorem pow_eq_mul_num (x : RawAS S) (n : Nat) :
    Group.pow (Quotient.mk (RawAS.setoid S) x) n =
    Quotient.mk (RawAS.setoid S) ⟨(n : Int) * x.num, x.den, x.den_pos, x.den_in_S⟩ := by
  induction n with
  | zero =>
    apply Quotient.sound
    show RawRat.equiv RawRat.zero ⟨0 * x.num, x.den, x.den_pos⟩
    unfold RawRat.equiv RawRat.zero; simp
  | succ n ih =>
    rw [Group.pow, ih]
    apply Quotient.sound
    show RawRat.equiv (RawRat.add ⟨(n : Int) * x.num, x.den, x.den_pos⟩ x.toRawRat)
                      ⟨((n + 1 : Nat) : Int) * x.num, x.den, x.den_pos⟩
    unfold RawRat.equiv RawRat.add RawAS.toRawRat
    simp only [Int.natCast_mul, Int.natCast_add, Int.add_mul]
    ac_rfl

theorem pow_ofInt (a : Int) (n : Nat) :
    Group.pow (ofInt a : AS S) n = ofInt ((n : Int) * a) := by
  unfold ofInt; rw [pow_eq_mul_num]; rfl

theorem ofInt_add (a b : Int) :
    Group.mul (ofInt a : AS S) (ofInt b) = ofInt (a + b) := by
  apply Quotient.sound
  show RawRat.equiv (RawRat.add (RawRat.ofInt a) (RawRat.ofInt b)) (RawRat.ofInt (a + b))
  unfold RawRat.equiv RawRat.add RawRat.ofInt; simp

theorem ofInt_neg (a : Int) :
    Group.inv (ofInt a : AS S) = ofInt (-a) := rfl

theorem ofInt_inj {a b : Int} (h : (ofInt a : AS S) = ofInt b) : a = b := by
  have heq : a * 1 = b * 1 := Quotient.exact h
  omega

/-- Every `s ≥ 1` whose prime factors all lie in `S` divides every element of `AS S`! -/
theorem divisible_by_S_prod (x : AS S) {s : Nat} (hs1 : 1 ≤ s)
    (hs : ∀ p, IsPrime p → p ∣ s → S p = true) :
    ∃ y : AS S, Group.pow y s = x := by
  induction x using Quotient.ind with | _ r =>
  let y : RawAS S := ⟨r.num, s * r.den, Nat.mul_pos hs1 r.den_pos, fun p hp h => by
    rcases isPrime_dvd_mul hp h with h1 | h2
    · exact hs p hp h1
    · exact r.den_in_S p hp h2⟩
  refine ⟨Quotient.mk (RawAS.setoid S) y, ?_⟩
  rw [pow_eq_mul_num]
  apply Quotient.sound
  show RawRat.equiv ⟨(s : Int) * r.num, s * r.den, _⟩ r.toRawRat
  unfold RawRat.equiv RawAS.toRawRat
  simp only [Int.natCast_mul]; ac_rfl

/-- For `CoprimeToS S d`, every `x ∈ AS S` is congruent mod `d · AS S` to `ofInt r` for some `r < d`! -/
theorem exists_mod_ofInt (x : AS S) {d : Nat} (hd : CoprimeToS S d) :
    ∃ (r : Nat) (q : AS S), r < d ∧ x = Group.mul (ofInt (r : Int)) (Group.pow q d) := by
  induction x using Quotient.ind with | _ a =>
  have hcop : Nat.Coprime d a.den := coprime_of_coprimeToS hd a.den_pos a.den_in_S
  have hbez := bezout_spec d a.den
  have hgcd : Nat.gcd d a.den = 1 := hcop
  rw [hgcd] at hbez
  -- `u * d + v * a.den = 1`, so `a.num / a.den = v * a.num + d * (u * a.num / a.den)`!
  let u := (bezout d a.den).1
  let v := (bezout d a.den).2
  let m : Int := v * a.num
  have hd0 : (0 : Int) < d := by have := hd.1; omega
  let r : Nat := (m % (d : Int)).toNat
  have hr_nn : 0 ≤ m % (d : Int) := Int.emod_nonneg m (by omega)
  have hr_lt : m % (d : Int) < d := Int.emod_lt_of_pos m hd0
  have hr_int : (r : Int) = m % (d : Int) := by omega
  let q_raw : RawAS S := ⟨(m / (d : Int)) * (a.den : Int) + u * a.num, a.den, a.den_pos, a.den_in_S⟩
  refine ⟨r, Quotient.mk (RawAS.setoid S) q_raw, by omega, ?_⟩
  rw [pow_eq_mul_num]
  apply Quotient.sound
  show RawRat.equiv a.toRawRat (RawRat.add (RawRat.ofInt (r : Int)) ⟨(d : Int) * q_raw.num, a.den, a.den_pos⟩)
  unfold RawRat.equiv RawRat.add RawRat.ofInt RawAS.toRawRat
  simp only [Int.natCast_mul]
  -- Need: `a.num * a.den = (r * a.den + d * ((m / d) * a.den + u * a.num)) * a.den`
  have hm_eq : (r : Int) + (d : Int) * (m / (d : Int)) = m := by
    rw [hr_int]; have := Int.mul_ediv_add_emod m (d : Int); omega
  have hbez1 : (d : Int) * u + (a.den : Int) * v = 1 := hbez
  have hnum : (r : Int) * (a.den : Int) + (d : Int) * ((m / (d : Int)) * (a.den : Int) + u * a.num) = a.num := by
    have e1 : (r : Int) * (a.den : Int) + (d : Int) * ((m / (d : Int)) * (a.den : Int)) = m * (a.den : Int) := by
      rw [← Int.mul_assoc, ← Int.add_mul, hm_eq]
    have e2 : m * (a.den : Int) + (d : Int) * (u * a.num) = ((a.den : Int) * v + (d : Int) * u) * a.num := by
      dsimp only [m]; rw [Int.add_mul]; congr 1 <;> ac_rfl
    rw [Int.mul_add, ← Int.add_assoc, e1, e2, Int.add_comm ((a.den : Int) * v), hbez1, Int.one_mul]
  dsimp only [q_raw]
  have h1 : (1 : Int) = ((1 : Nat) : Int) := rfl
  simp only [← h1, Int.one_mul, Int.mul_one]
  rw [hnum]

end AS

abbrev AS2 (S : Nat → Bool) := AS S × AS S

namespace AS2

variable {S : Nat → Bool}

theorem isInfinite_AS2 : IsInfinite (AS2 S) := by
  intro n f
  let g : Fin n → Int := fun i =>
    @dite _ (∃ m : Int, (f i).1 = AS.ofInt m) (Classical.propDecidable _)
      (fun h => Classical.choose h) (fun _ => 0)
  obtain ⟨m, hm⟩ := IntGroup.isInfinite_int n g
  refine ⟨(AS.ofInt m, AS.zero), fun i heq => ?_⟩
  have h1 : (f i).1 = AS.ofInt m := congrArg Prod.fst heq
  have hex : ∃ m' : Int, (f i).1 = AS.ofInt m' := ⟨m, h1⟩
  have hgi : g i = Classical.choose hex := by
    dsimp only [g]
    cases Classical.propDecidable (∃ m : Int, (f i).1 = AS.ofInt m) with
    | isTrue _ => rfl
    | isFalse h => exact absurd hex h
  have hch : (f i).1 = AS.ofInt (Classical.choose hex) := Classical.choose_spec hex
  have hmeq : Classical.choose hex = m := AS.ofInt_inj (hch.symm.trans h1)
  exact hm i (hgi.trans hmeq)

theorem all_normal (H : Subgroup (AS2 S)) : H.IsNormal := by
  intro ⟨g1, g2⟩ ⟨h1, h2⟩ hh
  have heq : Group.mul (Group.mul (g1, g2) (h1, h2)) (Group.inv (g1, g2)) = (h1, h2) := by
    apply Prod.ext
    · change Group.mul (Group.mul g1 h1) (Group.inv g1) = h1
      rw [AS.mul_comm g1 h1, Group.mul_assoc, Group.mul_inv_cancel, Group.mul_one]
    · change Group.mul (Group.mul g2 h2) (Group.inv g2) = h2
      rw [AS.mul_comm g2 h2, Group.mul_assoc, Group.mul_inv_cancel, Group.mul_one]
  rwa [heq]

/-! ### 3. Hermite Normal Form subgroups `hnfSub S a b c` of `AS2 S` -/

/-- Membership predicate for `hnfSub S a b c` on `RawAS S × RawAS S`:
    `b ∣ y.num` and `a * b ∣ (b * x.num * y.den - c * y.num * x.den)`. -/
def hnfPred (a b c : Nat) (x y : RawAS S) : Prop :=
  ((b : Int) ∣ y.num) ∧ ((a * b : Nat) : Int) ∣ ((b : Int) * x.num * (y.den : Int) - (c : Int) * y.num * (x.den : Int))

private theorem dvd_cancel_coprime_int {m k z : Int} {mn kn : Nat} (hm : m = (mn : Int)) (hk : k = (kn : Int))
    (hcop : Nat.Coprime mn kn) (hdvd : m ∣ k * z) : m ∣ z := by
  subst hm; subst hk
  have hbez := bezout_spec mn kn
  have hgcd : Nat.gcd mn kn = 1 := hcop
  rw [hgcd] at hbez
  obtain ⟨t, ht⟩ := hdvd
  let u := (bezout mn kn).1
  let v := (bezout mn kn).2
  refine ⟨u * z + t * v, ?_⟩
  have h1 : (1 : Int) * z = ((mn : Int) * u + (kn : Int) * v) * z := by rw [hbez]; simp
  rw [Int.one_mul, Int.add_mul] at h1
  have h2 : (kn : Int) * v * z = (mn : Int) * (t * v) := by
    calc (kn : Int) * v * z = ((kn : Int) * z) * v := by ac_rfl
      _ = ((mn : Int) * t) * v := by rw [ht]
      _ = (mn : Int) * (t * v) := by ac_rfl
  rw [Int.mul_assoc, h2, ← Int.mul_add] at h1
  exact h1

theorem hnfPred_congr {a b c : Nat} (hab : CoprimeToS S (a * b))
    {x₁ x₂ y₁ y₂ : RawAS S} (hx : RawAS.equiv x₁ x₂) (hy : RawAS.equiv y₁ y₂) :
    hnfPred a b c x₁ y₁ ↔ hnfPred a b c x₂ y₂ := by
  have ha1 : 1 ≤ a := by cases a with | zero => have := hab.1; simp at this | succ _ => exact Nat.zero_lt_succ _
  have hb1 : 1 ≤ b := by cases b with | zero => have := hab.1; simp at this | succ _ => exact Nat.zero_lt_succ _
  have hbS : CoprimeToS S b := coprimeToS_of_dvd hab hb1 (Nat.dvd_mul_left b a)
  have dir : ∀ {u₁ u₂ v₁ v₂ : RawAS S}, RawAS.equiv u₁ u₂ → RawAS.equiv v₁ v₂ →
      hnfPred a b c u₁ v₁ → hnfPred a b c u₂ v₂ := by
    intro u₁ u₂ v₁ v₂ hu hv ⟨hby, habxy⟩
    change u₁.num * ↑u₂.den = u₂.num * ↑u₁.den at hu
    change v₁.num * ↑v₂.den = v₂.num * ↑v₁.den at hv
    constructor
    · -- `b ∣ v₁.num` and `v₁.num * v₂.den = v₂.num * v₁.den` with `gcd(b, v₁.den) = 1` ⟹ `b ∣ v₂.num`
      have hcop := coprime_of_coprimeToS hbS v₁.den_pos v₁.den_in_S
      have hd1 : (b : Int) ∣ (v₁.den : Int) * v₂.num := by
        rw [Int.mul_comm, ← hv]
        exact Int.dvd_mul_of_dvd_left hby
      exact dvd_cancel_coprime_int rfl rfl hcop hd1
    · -- Multiply `b * u₂.num * v₂.den - c * v₂.num * u₂.den` by `u₁.den * v₁.den`!
      have hcop1 := coprime_of_coprimeToS hab u₁.den_pos u₁.den_in_S
      have hcop2 := coprime_of_coprimeToS hab v₁.den_pos v₁.den_in_S
      have hcop12 : Nat.Coprime (a * b) (u₁.den * v₁.den) := Nat.Coprime.mul_right hcop1 hcop2
      have hmul_eq : ((u₁.den * v₁.den : Nat) : Int) * ((b : Int) * u₂.num * (v₂.den : Int) - (c : Int) * v₂.num * (u₂.den : Int)) =
                     ((u₂.den * v₂.den : Nat) : Int) * ((b : Int) * u₁.num * (v₁.den : Int) - (c : Int) * v₁.num * (u₁.den : Int)) := by
        simp only [Int.natCast_mul, Int.mul_sub]
        have e1 : (u₁.den : Int) * (v₁.den : Int) * ((b : Int) * u₂.num * (v₂.den : Int)) =
                  (u₂.den : Int) * (v₂.den : Int) * ((b : Int) * u₁.num * (v₁.den : Int)) := by
          calc (u₁.den : Int) * (v₁.den : Int) * ((b : Int) * u₂.num * (v₂.den : Int))
              = (b : Int) * (v₁.den : Int) * (v₂.den : Int) * (u₂.num * (u₁.den : Int)) := by ac_rfl
            _ = (b : Int) * (v₁.den : Int) * (v₂.den : Int) * (u₁.num * (u₂.den : Int)) := by rw [← hu]
            _ = (u₂.den : Int) * (v₂.den : Int) * ((b : Int) * u₁.num * (v₁.den : Int)) := by ac_rfl
        have e2 : (u₁.den : Int) * (v₁.den : Int) * ((c : Int) * v₂.num * (u₂.den : Int)) =
                  (u₂.den : Int) * (v₂.den : Int) * ((c : Int) * v₁.num * (u₁.den : Int)) := by
          calc (u₁.den : Int) * (v₁.den : Int) * ((c : Int) * v₂.num * (u₂.den : Int))
              = (c : Int) * (u₁.den : Int) * (u₂.den : Int) * (v₂.num * (v₁.den : Int)) := by ac_rfl
            _ = (c : Int) * (u₁.den : Int) * (u₂.den : Int) * (v₁.num * (v₂.den : Int)) := by rw [← hv]
            _ = (u₂.den : Int) * (v₂.den : Int) * ((c : Int) * v₁.num * (u₁.den : Int)) := by ac_rfl
        rw [e1, e2]
      have hd1 : ((a * b : Nat) : Int) ∣ ((u₁.den * v₁.den : Nat) : Int) *
          ((b : Int) * u₂.num * (v₂.den : Int) - (c : Int) * v₂.num * (u₂.den : Int)) := by
        rw [hmul_eq]; exact Int.dvd_mul_of_dvd_right habxy
      exact dvd_cancel_coprime_int rfl rfl hcop12 hd1
  exact ⟨dir hx hy, dir (RawRat.equiv_symm hx) (RawRat.equiv_symm hy)⟩

def hnfSub (a b c : Nat) (hab : CoprimeToS S (a * b)) : Subgroup (AS2 S) where
  mem p := Quotient.lift₂ (hnfPred (S := S) a b c)
    (fun _ _ _ _ hx hy => propext (hnfPred_congr hab hx hy)) p.1 p.2
  one_mem := ⟨Int.dvd_zero _, by change ((a * b : Nat) : Int) ∣ ((b : Int) * 0 * 1 - (c : Int) * 0 * 1); simp⟩
  mul_mem := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h1 h2
    induction x₁ using Quotient.ind with | _ u₁ =>
    induction y₁ using Quotient.ind with | _ v₁ =>
    induction x₂ using Quotient.ind with | _ u₂ =>
    induction y₂ using Quotient.ind with | _ v₂ =>
    rcases h1 with ⟨hb1, hab1⟩
    rcases h2 with ⟨hb2, hab2⟩
    refine ⟨?_, ?_⟩
    · change (b : Int) ∣ (v₁.num * ↑v₂.den + v₂.num * ↑v₁.den)
      exact Int.dvd_add (Int.dvd_mul_of_dvd_left hb1) (Int.dvd_mul_of_dvd_left hb2)
    · change ((a * b : Nat) : Int) ∣
        ((b : Int) * (u₁.num * ↑u₂.den + u₂.num * ↑u₁.den) * ↑(v₁.den * v₂.den) -
         (c : Int) * (v₁.num * ↑v₂.den + v₂.num * ↑v₁.den) * ↑(u₁.den * u₂.den))
      have hsplit : (b : Int) * (u₁.num * ↑u₂.den + u₂.num * ↑u₁.den) * ↑(v₁.den * v₂.den) -
                    (c : Int) * (v₁.num * ↑v₂.den + v₂.num * ↑v₁.den) * ↑(u₁.den * u₂.den) =
                    (↑u₂.den * ↑v₂.den) * ((b : Int) * u₁.num * ↑v₁.den - (c : Int) * v₁.num * ↑u₁.den) +
                    (↑u₁.den * ↑v₁.den) * ((b : Int) * u₂.num * ↑v₂.den - (c : Int) * v₂.num * ↑u₂.den) := by
        simp only [Int.natCast_mul, Int.mul_add, Int.add_mul, Int.mul_sub]
        have e1 : (b : Int) * (u₁.num * ↑u₂.den) * (↑v₁.den * ↑v₂.den) =
                  ↑u₂.den * ↑v₂.den * ((b : Int) * u₁.num * ↑v₁.den) := by ac_rfl
        have e2 : (b : Int) * (u₂.num * ↑u₁.den) * (↑v₁.den * ↑v₂.den) =
                  ↑u₁.den * ↑v₁.den * ((b : Int) * u₂.num * ↑v₂.den) := by ac_rfl
        have e3 : (c : Int) * (v₁.num * ↑v₂.den) * (↑u₁.den * ↑u₂.den) =
                  ↑u₂.den * ↑v₂.den * ((c : Int) * v₁.num * ↑u₁.den) := by ac_rfl
        have e4 : (c : Int) * (v₂.num * ↑v₁.den) * (↑u₁.den * ↑u₂.den) =
                  ↑u₁.den * ↑v₁.den * ((c : Int) * v₂.num * ↑u₂.den) := by ac_rfl
        rw [e1, e2, e3, e4]; omega
      rw [hsplit]
      exact Int.dvd_add (Int.dvd_mul_of_dvd_right hab1) (Int.dvd_mul_of_dvd_right hab2)
  inv_mem := by
    rintro ⟨x, y⟩ h1
    induction x using Quotient.ind with | _ u =>
    induction y using Quotient.ind with | _ v =>
    rcases h1 with ⟨hb, hab1⟩
    refine ⟨Int.dvd_neg.mpr hb, ?_⟩
    change ((a * b : Nat) : Int) ∣ ((b : Int) * (-u.num) * ↑v.den - (c : Int) * (-v.num) * ↑u.den)
    have hneg : (b : Int) * (-u.num) * ↑v.den - (c : Int) * (-v.num) * ↑u.den =
                -((b : Int) * u.num * ↑v.den - (c : Int) * v.num * ↑u.den) := by
      rw [Int.mul_neg, Int.mul_neg, Int.neg_mul, Int.neg_mul]; omega
    rw [hneg]
    exact Int.dvd_neg.mpr hab1

theorem hnfSub_mem_ofInt {a b c : Nat} (hab : CoprimeToS S (a * b)) (u v : Int) :
    (hnfSub a b c hab).mem (AS.ofInt u, AS.ofInt v) ↔
    ((b : Int) ∣ v) ∧ ((a * b : Nat) : Int) ∣ ((b : Int) * u - (c : Int) * v) := by
  change ((b : Int) ∣ v) ∧ ((a * b : Nat) : Int) ∣ ((b : Int) * u * 1 - (c : Int) * v * 1) ↔ _
  simp only [Int.mul_one]

theorem hnfSub_hasIndex {a b c : Nat} (hab : CoprimeToS S (a * b)) :
    Subgroup.HasIndex (hnfSub a b c hab) (a * b) := by
  have ha1 : 1 ≤ a := by cases a with | zero => have := hab.1; simp at this | succ _ => exact Nat.zero_lt_succ _
  have hb1 : 1 ≤ b := by cases b with | zero => have := hab.1; simp at this | succ _ => exact Nat.zero_lt_succ _
  -- Every `(x, y) ∈ AS2 S` has a unique representative `(ofInt r₁, ofInt r₂)` with `r₁ < a, r₂ < b`!
  have hex_rep : ∀ p : AS2 S, ∃ r₁ r₂ : Nat, r₁ < a ∧ r₂ < b ∧
      Subgroup.leftCosetRel (hnfSub a b c hab) (AS.ofInt (r₁ : Int), AS.ofInt (r₂ : Int)) p := by
    intro ⟨x, y⟩
    obtain ⟨u, qx, _, hxu⟩ := AS.exists_mod_ofInt x hab
    obtain ⟨v, qy, _, hyv⟩ := AS.exists_mod_ofInt y hab
    -- `x = ofInt u + (ab) * qx`, `y = ofInt v + (ab) * qy`
    -- Since `(ab) * AS2 S ≤ hnfSub a b c hab`, `(x, y)` is in the same coset as `(ofInt u, ofInt v)`!
    let r₂ : Nat := v % b
    let q₂ : Nat := v / b
    have hr₂_lt : r₂ < b := Nat.mod_lt v hb1
    let w : Int := (u : Int) - (c : Int) * (q₂ : Int)
    have ha0 : (0 : Int) < a := by omega
    let r₁ : Nat := (w % (a : Int)).toNat
    have hr₁_nn : 0 ≤ w % (a : Int) := Int.emod_nonneg w (by omega)
    have hr₁_lt' : w % (a : Int) < a := Int.emod_lt_of_pos w ha0
    have hr₁_int : (r₁ : Int) = w % (a : Int) := by omega
    refine ⟨r₁, r₂, by omega, hr₂_lt, ?_⟩
    -- Need `(x - ofInt r₁, y - ofInt r₂) ∈ hnfSub a b c hab`
    -- Write `(x - ofInt r₁, y - ofInt r₂) = (ofInt (u - r₁), ofInt (v - r₂)) + (ab) * (qx, qy)`!
    have hpow_in : ∀ (p₁ p₂ : AS S), (hnfSub a b c hab).mem (Group.pow p₁ (a * b), Group.pow p₂ (a * b)) := by
      intro p₁ p₂
      induction p₁ using Quotient.ind with | _ z₁ =>
      induction p₂ using Quotient.ind with | _ z₂ =>
      rw [AS.pow_eq_mul_num, AS.pow_eq_mul_num]
      refine ⟨?_, ?_⟩
      · change (b : Int) ∣ ((a * b : Nat) : Int) * z₂.num
        rw [Int.natCast_mul]; exact ⟨(a : Int) * z₂.num, by ac_rfl⟩
      · change ((a * b : Nat) : Int) ∣
          ((b : Int) * (((a * b : Nat) : Int) * z₁.num) * ↑z₂.den -
           (c : Int) * (((a * b : Nat) : Int) * z₂.num) * ↑z₁.den)
        refine ⟨(b : Int) * z₁.num * ↑z₂.den - (c : Int) * z₂.num * ↑z₁.den, ?_⟩
        rw [Int.mul_sub]; congr 1 <;> ac_rfl
    have hdiff_in : (hnfSub a b c hab).mem (AS.ofInt ((u : Int) - (r₁ : Int)), AS.ofInt ((v : Int) - (r₂ : Int))) := by
      rw [hnfSub_mem_ofInt]
      have hv_eq : (v : Int) - (r₂ : Int) = (b : Int) * (q₂ : Int) := by
        have h1 : (b : Int) * (q₂ : Int) + (r₂ : Int) = (v : Int) := by
          have hnat : b * q₂ + r₂ = v := Nat.div_add_mod v b
          have hcast : ((b * q₂ + r₂ : Nat) : Int) = (v : Int) := congrArg Int.ofNat hnat
          rw [Int.natCast_add, Int.natCast_mul] at hcast
          exact hcast
        omega
      refine ⟨⟨(q₂ : Int), hv_eq⟩, ?_⟩
      rw [hv_eq]
      have hsub_eq : (b : Int) * ((u : Int) - (r₁ : Int)) - (c : Int) * ((b : Int) * (q₂ : Int)) =
                     (b : Int) * (w - (r₁ : Int)) := by
        dsimp only [w]; rw [Int.mul_sub, Int.mul_sub, Int.mul_sub]
        have e : (c : Int) * ((b : Int) * (q₂ : Int)) = (b : Int) * ((c : Int) * (q₂ : Int)) := by ac_rfl
        rw [e]; omega
      rw [hsub_eq, Int.natCast_mul]
      have ha_dvd : (a : Int) ∣ (w - (r₁ : Int)) := by
        refine ⟨w / (a : Int), ?_⟩
        rw [hr₁_int]; have := Int.mul_ediv_add_emod w (a : Int); omega
      obtain ⟨k, hk⟩ := ha_dvd
      exact ⟨k, by rw [hk]; ac_rfl⟩
    have hcomb := (hnfSub a b c hab).mul_mem hdiff_in (hpow_in qx qy)
    have hEq : Group.mul (AS.ofInt ((u : Int) - (r₁ : Int)), AS.ofInt ((v : Int) - (r₂ : Int)))
                         (Group.pow qx (a * b), Group.pow qy (a * b)) =
               Group.mul (Group.inv (AS.ofInt (r₁ : Int), AS.ofInt (r₂ : Int))) (x, y) := by
      apply Prod.ext
      · change Group.mul (AS.ofInt ((u : Int) - (r₁ : Int))) (Group.pow qx (a * b)) =
               Group.mul (Group.inv (AS.ofInt (r₁ : Int))) x
        rw [hxu, AS.ofInt_neg, ← Group.mul_assoc, AS.ofInt_add]
        have : -(r₁ : Int) + (u : Int) = (u : Int) - (r₁ : Int) := by omega
        rw [this]
      · change Group.mul (AS.ofInt ((v : Int) - (r₂ : Int))) (Group.pow qy (a * b)) =
               Group.mul (Group.inv (AS.ofInt (r₂ : Int))) y
        rw [hyv, AS.ofInt_neg, ← Group.mul_assoc, AS.ofInt_add]
        have : -(r₂ : Int) + (v : Int) = (v : Int) - (r₂ : Int) := by omega
        rw [this]
    rwa [hEq] at hcomb
  have hrep_uniq : ∀ {r₁ r₂ s₁ s₂ : Nat}, r₁ < a → r₂ < b → s₁ < a → s₂ < b →
      Subgroup.leftCosetRel (hnfSub a b c hab)
        (AS.ofInt (r₁ : Int), AS.ofInt (r₂ : Int)) (AS.ofInt (s₁ : Int), AS.ofInt (s₂ : Int)) →
      r₁ = s₁ ∧ r₂ = s₂ := by
    intro r₁ r₂ s₁ s₂ hr₁ hr₂ hs₁ hs₂ hrel
    have hmem : (hnfSub a b c hab).mem (AS.ofInt ((s₁ : Int) - (r₁ : Int)), AS.ofInt ((s₂ : Int) - (r₂ : Int))) := by
      have heq1 : Group.mul (Group.inv (AS.ofInt (r₁ : Int) : AS S)) (AS.ofInt (s₁ : Int)) = AS.ofInt ((s₁ : Int) - (r₁ : Int)) := by
        rw [AS.ofInt_neg, AS.ofInt_add]; congr 1; omega
      have heq2 : Group.mul (Group.inv (AS.ofInt (r₂ : Int) : AS S)) (AS.ofInt (s₂ : Int)) = AS.ofInt ((s₂ : Int) - (r₂ : Int)) := by
        rw [AS.ofInt_neg, AS.ofInt_add]; congr 1; omega
      have hpair : Group.mul (Group.inv (AS.ofInt (r₁ : Int), AS.ofInt (r₂ : Int))) (AS.ofInt (s₁ : Int), AS.ofInt (s₂ : Int)) =
                   (AS.ofInt ((s₁ : Int) - (r₁ : Int)), AS.ofInt ((s₂ : Int) - (r₂ : Int))) := Prod.ext heq1 heq2
      rwa [← hpair]
    rw [hnfSub_mem_ofInt] at hmem
    have hr2eq : r₂ = s₂ := by
      obtain ⟨k, hk⟩ := hmem.1
      have hk0 : k = 0 := Classical.byContradiction fun hk0 => by
        by_cases hkp : 0 < k
        · have : (b : Int) * 1 ≤ (b : Int) * k := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
          omega
        · have : (b : Int) * k ≤ (b : Int) * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
          omega
      rw [hk0, Int.mul_zero] at hk; omega
    have hr1eq : r₁ = s₁ := by
      rw [hr2eq, Int.sub_self, Int.mul_zero, Int.sub_zero, Int.natCast_mul] at hmem
      obtain ⟨k, hk⟩ := hmem.2
      have hb0 : (b : Int) ≠ 0 := by omega
      have h1 : (s₁ : Int) - (r₁ : Int) = (a : Int) * k := by
        apply Int.eq_of_mul_eq_mul_left hb0
        have : (b : Int) * ((a : Int) * k) = (a : Int) * (b : Int) * k := by ac_rfl
        rw [this]; exact hk
      have hk0 : k = 0 := Classical.byContradiction fun hk0 => by
        by_cases hkp : 0 < k
        · have : (a : Int) * 1 ≤ (a : Int) * k := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
          omega
        · have : (a : Int) * k ≤ (a : Int) * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
          omega
      rw [hk0, Int.mul_zero] at h1; omega
    exact ⟨hr1eq, hr2eq⟩
  let toPair : Subgroup.LeftCoset (hnfSub a b c hab) → Fin a × Fin b :=
    Quotient.lift (fun p =>
      let r₁ := Classical.choose (hex_rep p)
      let h1 := Classical.choose_spec (hex_rep p)
      let r₂ := Classical.choose h1
      have h2 := Classical.choose_spec h1
      (⟨r₁, h2.1⟩, ⟨r₂, h2.2.1⟩))
      (fun p q hpq => by
        have h1 := Classical.choose_spec (Classical.choose_spec (hex_rep p))
        have h2 := Classical.choose_spec (Classical.choose_spec (hex_rep q))
        have hrel := Subgroup.leftCosetRel_trans (hnfSub a b c hab)
          (Subgroup.leftCosetRel_trans (hnfSub a b c hab) h1.2.2 hpq)
          (Subgroup.leftCosetRel_symm (hnfSub a b c hab) h2.2.2)
        have ⟨e1, e2⟩ := hrep_uniq h1.1 h1.2.1 h2.1 h2.2.1 hrel
        exact Prod.ext (Fin.ext e1) (Fin.ext e2))
  let fromPair : Fin a × Fin b → Subgroup.LeftCoset (hnfSub a b c hab) := fun ⟨i, j⟩ =>
    Quotient.mk (Subgroup.leftCosetSetoid (hnfSub a b c hab)) (AS.ofInt (i.val : Int), AS.ofInt (j.val : Int))
  have ePair : Equiv (Subgroup.LeftCoset (hnfSub a b c hab)) (Fin a × Fin b) := {
    toFun := toPair
    invFun := fromPair
    left_inv := fun q => by
      induction q using Quotient.ind with | _ p =>
      apply Quotient.sound
      exact (Classical.choose_spec (Classical.choose_spec (hex_rep p))).2.2
    right_inv := fun ⟨i, j⟩ => by
      dsimp only [toPair, fromPair]
      have h := Classical.choose_spec (Classical.choose_spec (hex_rep (AS.ofInt (i.val : Int), AS.ofInt (j.val : Int))))
      have ⟨e1, e2⟩ := hrep_uniq h.1 h.2.1 i.isLt j.isLt h.2.2
      exact Prod.ext (Fin.ext e1) (Fin.ext e2)
  }
  exact ⟨ePair.trans (Equiv.finProd a b)⟩

/-- Residual finiteness of `AS2 S` whenever `S` misses infinitely many primes. -/
theorem isResiduallyFinite_AS2 (hmiss : ∀ N : Nat, ∃ q : Nat, N < q ∧ IsPrime q ∧ S q = false) :
    IsResiduallyFinite (AS2 S) := by
  intro ⟨x, y⟩ hne
  -- Directly construct `hnfSub q 1 0` (when `x ≠ 0`) or `hnfSub 1 q 0` (when `y ≠ 0`)!
  by_cases hx0 : x ≠ AS.zero
  · induction x using Quotient.ind with | _ r =>
    have hrne : r.num ≠ 0 := by
      intro h0; apply hx0; apply Quotient.sound
      show RawRat.equiv r.toRawRat RawRat.zero
      unfold RawRat.equiv RawRat.zero RawAS.toRawRat; simp [h0]
    obtain ⟨q, hqgt, hqprime, hqS⟩ := hmiss r.num.natAbs
    have hq1 : 1 ≤ q := by have := hqprime.1; omega
    have hqcop : CoprimeToS S (q * 1) := by
      rw [Nat.mul_one]
      refine ⟨hq1, fun p hp hpq => ?_⟩
      rcases hqprime.2 p hpq with h1 | h2
      · have := hp.1; omega
      · subst h2; exact hqS
    refine ⟨hnfSub q 1 0 hqcop, all_normal _, ⟨q * 1, by omega, hnfSub_hasIndex hqcop⟩, ?_⟩
    intro hmem
    induction y using Quotient.ind with | _ ry =>
    have hdvd : ((q * 1 : Nat) : Int) ∣ ((1 : Int) * r.num * (ry.den : Int) - 0 * ry.num * (r.den : Int)) := hmem.2
    simp only [Nat.mul_one, Int.one_mul, Int.zero_mul, Int.sub_zero] at hdvd
    have hcop_den : Nat.Coprime q ry.den := coprime_of_coprimeToS (by rwa [Nat.mul_one] at hqcop) ry.den_pos ry.den_in_S
    have hqr : (q : Int) ∣ r.num := dvd_cancel_coprime_int rfl rfl hcop_den (by rwa [Int.mul_comm])
    obtain ⟨k, hk⟩ := hqr
    have habs : r.num.natAbs = q * k.natAbs := by
      have := congrArg Int.natAbs hk; simpa [Int.natAbs_mul] using this
    cases hk0 : k.natAbs with
    | zero => rw [hk0, Nat.mul_zero] at habs; exact hrne (Int.natAbs_eq_zero.mp habs)
    | succ k' =>
      rw [hk0] at habs
      have : q ≤ q * (k' + 1) := Nat.le_mul_of_pos_right q (Nat.zero_lt_succ k')
      omega
  · have hy0 : y ≠ AS.zero := fun hy => hne (Prod.ext (Classical.byContradiction fun h => hx0 h) hy)
    induction y using Quotient.ind with | _ r =>
    have hrne : r.num ≠ 0 := by
      intro h0; apply hy0; apply Quotient.sound
      show RawRat.equiv r.toRawRat RawRat.zero
      unfold RawRat.equiv RawRat.zero RawAS.toRawRat; simp [h0]
    obtain ⟨q, hqgt, hqprime, hqS⟩ := hmiss r.num.natAbs
    have hq1 : 1 ≤ q := by have := hqprime.1; omega
    have hqcop : CoprimeToS S (1 * q) := by
      rw [Nat.one_mul]
      refine ⟨hq1, fun p hp hpq => ?_⟩
      rcases hqprime.2 p hpq with h1 | h2
      · have := hp.1; omega
      · subst h2; exact hqS
    refine ⟨hnfSub 1 q 0 hqcop, all_normal _, ⟨1 * q, by omega, hnfSub_hasIndex hqcop⟩, ?_⟩
    intro hmem
    induction x using Quotient.ind with | _ rx =>
    have hqr : (q : Int) ∣ r.num := hmem.1
    obtain ⟨k, hk⟩ := hqr
    have habs : r.num.natAbs = q * k.natAbs := by
      have := congrArg Int.natAbs hk; simpa [Int.natAbs_mul] using this
    cases hk0 : k.natAbs with
    | zero => rw [hk0, Nat.mul_zero] at habs; exact hrne (Int.natAbs_eq_zero.mp habs)
    | succ k' =>
      rw [hk0] at habs
      have : q ≤ q * (k' + 1) := Nat.le_mul_of_pos_right q (Nat.zero_lt_succ k')
      omega


/-! ### 4. Complete classification of finite-index subgroups of `AS2 S` via HNF -/

/-- Helper: every `d ≥ 1` factors as `d = s * d'` where all prime divisors of `s` lie in `S`
    and `CoprimeToS S d'`. -/
private theorem factor_S_part (S : Nat → Bool) : ∀ d : Nat, 1 ≤ d →
    ∃ s d' : Nat, 1 ≤ s ∧ 1 ≤ d' ∧ d = s * d' ∧
      (∀ p, IsPrime p → p ∣ s → S p = true) ∧ CoprimeToS S d' := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro hd1
    by_cases hcop : CoprimeToS S d
    · exact ⟨1, d, Nat.le_refl 1, hd1, (Nat.one_mul d).symm,
        fun p hp h1 => by have := Nat.le_of_dvd Nat.zero_lt_one h1; have := hp.1; omega, hcop⟩
    · have hex : ∃ p, IsPrime p ∧ p ∣ d ∧ S p = true := Classical.byContradiction fun hno =>
        hcop ⟨hd1, fun p hp hpd => Classical.byContradiction fun hnf => by
          have htr : S p = true := by cases h : S p <;> simp_all
          exact hno ⟨p, hp, hpd, htr⟩⟩
      obtain ⟨p, hp, ⟨c, hc⟩, hSp⟩ := hex
      have hc1 : 1 ≤ c := by cases c with | zero => simp at hc; omega | succ _ => exact Nat.zero_lt_succ _
      have hclt : c < d := by have : 2 * c ≤ p * c := Nat.mul_le_mul_right c hp.1; omega
      obtain ⟨s, d', hs1, hd'1, hceq, hsS, hd'cop⟩ := ih c hclt hc1
      refine ⟨p * s, d', Nat.mul_pos (by have := hp.1; omega) hs1, hd'1, by rw [hc, hceq, Nat.mul_assoc], ?_, hd'cop⟩
      intro q hq hqps
      rcases isPrime_dvd_mul hq hqps with h1 | h2
      · rcases hp.2 q h1 with hq1 | hqp
        · have := hq.1; omega
        · subst hqp; exact hSp
      · exact hsS q hq h2

/-- Helper: in any abelian group, if `H` has index `d`, then `∀ x, H.mem (pow x d)`.
    (In fact, for any `x` in `AS2 S`, we only need that `∃ m ≥ 1, m ≤ d ∧ H.mem (pow x m)`,
    hence `H.mem (pow x (fact d))`, which suffices to strip the `S`-part!) -/
private theorem pow_fact_mem (H : Subgroup (AS2 S)) {d : Nat} (_hd : 1 ≤ d) (hidx : Subgroup.HasIndex H d)
    (x : AS2 S) : H.mem (Group.pow x (fact d)) := by
  obtain ⟨e⟩ := hidx
  have hnot_inj : ¬(∀ i j : Fin (d + 1),
      e.toFun (Quotient.mk (Subgroup.leftCosetSetoid H) (Group.pow x i.val)) =
      e.toFun (Quotient.mk (Subgroup.leftCosetSetoid H) (Group.pow x j.val)) → i = j) := by
    intro hinj; have := Equiv.le_of_inj_fin _ hinj; omega
  have hex : ∃ i j : Fin (d + 1), i.val < j.val ∧
      Quotient.mk (Subgroup.leftCosetSetoid H) (Group.pow x i.val) =
      Quotient.mk (Subgroup.leftCosetSetoid H) (Group.pow x j.val) :=
    Classical.byContradiction fun hno => hnot_inj fun i j heq =>
      Classical.byContradiction fun hne => by
        have hq : Quotient.mk (Subgroup.leftCosetSetoid H) (Group.pow x i.val) =
                  Quotient.mk (Subgroup.leftCosetSetoid H) (Group.pow x j.val) := by
          have := congrArg e.invFun heq; rwa [e.left_inv, e.left_inv] at this
        have hne' : i.val ≠ j.val := fun hv => hne (Fin.ext hv)
        by_cases hlt : i.val < j.val
        · exact hno ⟨i, j, hlt, hq⟩
        · exact hno ⟨j, i, by omega, hq.symm⟩
  obtain ⟨i, j, hij, hq⟩ := hex
  have hrel : H.mem (Group.mul (Group.inv (Group.pow x i.val)) (Group.pow x j.val)) := Quotient.exact hq
  have hdiff : Group.mul (Group.inv (Group.pow x i.val)) (Group.pow x j.val) = Group.pow x (j.val - i.val) := by
    have hj : j.val = i.val + (j.val - i.val) := by omega
    have h1 : Group.pow x j.val = Group.mul (Group.pow x i.val) (Group.pow x (j.val - i.val)) := by
      rw [← Group.pow_add, ← hj]
    rw [h1, ← Group.mul_assoc, Group.inv_mul_cancel, Group.one_mul]
  rw [hdiff] at hrel
  have hdvd : (j.val - i.val) ∣ fact d := dvd_fact (by omega) (by have := j.isLt; omega)
  obtain ⟨k, hk⟩ := hdvd
  rw [hk, Group.pow_mul]
  exact H.pow_mem hrel k

/-- Every finite-index subgroup `H ≤ AS2 S` of index `d ≥ 1` equals `hnfSub a b c hab` for unique
    `a ≥ 1, b ≥ 1, c < a` with `a * b = d` and `CoprimeToS S d`. -/
theorem classify_subgroup_AS2 (H : Subgroup (AS2 S)) {d : Nat} (hd : 1 ≤ d) (hidx : Subgroup.HasIndex H d) :
    ∃ (a b c : Nat) (hab : CoprimeToS S (a * b)),
      1 ≤ a ∧ 1 ≤ b ∧ c < a ∧ a * b = d ∧ H = hnfSub a b c hab := by
  -- Step 1: Factor `fact d = s * M` where all prime factors of `s` are in `S` and `CoprimeToS S M`.
  obtain ⟨s, M, hs1, hM1, hfact_eq, hsS, hMcop⟩ := factor_S_part S (fact d) (fact_pos d)
  -- Since `AS2 S` is `s`-divisible and `(fact d) * AS2 S ≤ H`, we get `M * AS2 S ≤ H`!
  have hM_ann : ∀ p : AS2 S, H.mem (Group.pow p M) := by
    intro ⟨x, y⟩
    obtain ⟨x', hx'⟩ := AS.divisible_by_S_prod x hs1 hsS
    obtain ⟨y', hy'⟩ := AS.divisible_by_S_prod y hs1 hsS
    have hpow := pow_fact_mem H hd hidx (x', y')
    rw [hfact_eq, Group.pow_mul] at hpow
    have hxy' : Group.pow (x', y') s = (x, y) := by rw [prodGroup_pow, hx', hy']
    rwa [hxy'] at hpow
  -- Step 2: By HNF on `L := {(u, v) ∈ ℤ² | (ofInt u, ofInt v) ∈ H}`:
  -- Notice `(ofInt M, 0) ∈ H` and `(0, ofInt M) ∈ H`!
  have hM_x : H.mem (AS.ofInt (M : Int), AS.zero) := by
    have h := hM_ann (AS.ofInt 1, AS.zero)
    rw [prodGroup_pow, AS.pow_ofInt, Int.mul_one] at h
    have h0 : Group.pow (AS.zero : AS S) M = AS.zero := Group.one_pow M
    rwa [h0] at h
  have hM_y : H.mem (AS.zero, AS.ofInt (M : Int)) := by
    have h := hM_ann (AS.zero, AS.ofInt 1)
    rw [prodGroup_pow, AS.pow_ofInt, Int.mul_one] at h
    have h0 : Group.pow (AS.zero : AS S) M = AS.zero := Group.one_pow M
    rwa [h0] at h
  -- Helper: least positive natural satisfying P
  have leastNat : ∀ (Q : Nat → Prop), (∃ n : Nat, 1 ≤ n ∧ Q n) →
      ∃ m : Nat, 1 ≤ m ∧ Q m ∧ ∀ r : Nat, 1 ≤ r → r < m → ¬Q r := by
    intro Q ⟨n₀, hn₀1, hn₀⟩
    have aux : ∀ B : Nat, (∃ n : Nat, n ≤ B ∧ 1 ≤ n ∧ Q n) →
        ∃ m : Nat, 1 ≤ m ∧ Q m ∧ ∀ r : Nat, 1 ≤ r → r < m → ¬Q r := by
      intro B; induction B with
      | zero => rintro ⟨n, hle, h1, _⟩; omega
      | succ B ih =>
        rintro ⟨n, hle, h1, hn⟩
        by_cases hexB : ∃ n' : Nat, n' ≤ B ∧ 1 ≤ n' ∧ Q n'
        · exact ih hexB
        · refine ⟨B + 1, by omega, ?_, fun r hr1 hrlt hrm => hexB ⟨r, by omega, hr1, hrm⟩⟩
          have heq : n = B + 1 := Classical.byContradiction fun hne => hexB ⟨n, by omega, h1, hn⟩
          rwa [← heq]
    exact aux n₀ ⟨n₀, Nat.le_refl n₀, hn₀1, hn₀⟩
  -- `a` = least positive `n` with `(ofInt n, 0) ∈ H`
  obtain ⟨a, ha1, ha_mem, ha_min⟩ := leastNat (fun n => H.mem (AS.ofInt (n : Int), AS.zero)) ⟨M, hM1, hM_x⟩
  -- `b` = least positive `n` with `∃ u : Int, (ofInt u, ofInt n) ∈ H`
  obtain ⟨b, hb1, ⟨c₀, hb_mem⟩, hb_min⟩ := leastNat (fun n => ∃ u : Int, H.mem (AS.ofInt u, AS.ofInt (n : Int)))
    ⟨M, hM1, 0, hM_y⟩
  -- Helper: `zpow (ofInt u, ofInt v) k = (ofInt (k * u), ofInt (k * v))`
  have zpow_ofInt_pair : ∀ (u v k : Int),
      Group.zpow ((AS.ofInt u, AS.ofInt v) : AS2 S) k = (AS.ofInt (k * u), AS.ofInt (k * v)) := by
    intro u v k
    have pow_p : ∀ (r : Nat), Group.pow ((AS.ofInt u, AS.ofInt v) : AS2 S) r =
        (AS.ofInt ((r : Int) * u), AS.ofInt ((r : Int) * v)) := fun r => by
      rw [prodGroup_pow, AS.pow_ofInt, AS.pow_ofInt]
    cases k with
    | ofNat r => exact pow_p r
    | negSucc r =>
      change Group.inv (Group.pow ((AS.ofInt u, AS.ofInt v) : AS2 S) (r + 1)) = _
      rw [pow_p (r + 1)]
      apply Prod.ext
      · change Group.inv (AS.ofInt (((r + 1 : Nat) : Int) * u)) = AS.ofInt (Int.negSucc r * u)
        rw [AS.ofInt_neg, Int.negSucc_eq, Int.neg_mul, Int.natCast_add]; simp
      · change Group.inv (AS.ofInt (((r + 1 : Nat) : Int) * v)) = AS.ofInt (Int.negSucc r * v)
        rw [AS.ofInt_neg, Int.negSucc_eq, Int.neg_mul, Int.natCast_add]; simp
  -- Reduce `c₀` mod `a` to get `c < a` with `(ofInt c, ofInt b) ∈ H`
  have ha0 : (0 : Int) < a := by omega
  let c : Nat := (c₀ % (a : Int)).toNat
  have hc_nn : 0 ≤ c₀ % (a : Int) := Int.emod_nonneg c₀ (by omega)
  have hc_lt' : c₀ % (a : Int) < a := Int.emod_lt_of_pos c₀ ha0
  have hc_int : (c : Int) = c₀ % (a : Int) := by omega
  have hc_lt : c < a := by omega
  have hcb_mem : H.mem (AS.ofInt (c : Int), AS.ofInt (b : Int)) := by
    have hq : H.mem (Group.zpow (AS.ofInt (a : Int), AS.ofInt 0) (-(c₀ / (a : Int)))) := H.zpow_mem ha_mem (-(c₀ / (a : Int)))
    rw [zpow_ofInt_pair] at hq
    have hsum := H.mul_mem hb_mem hq
    have h1 : Group.mul (AS.ofInt c₀ : AS S) (AS.ofInt (-(c₀ / (a : Int)) * (a : Int))) = AS.ofInt (c : Int) := by
      rw [AS.ofInt_add]; congr 1
      have hdiv := Int.mul_ediv_add_emod c₀ (a : Int)
      have hcomm : -(c₀ / (a : Int)) * (a : Int) = -((a : Int) * (c₀ / (a : Int))) := by rw [Int.neg_mul, Int.mul_comm]
      omega
    have h2 : Group.mul (AS.ofInt (b : Int) : AS S) (AS.ofInt (-(c₀ / (a : Int)) * 0)) = AS.ofInt (b : Int) := by
      rw [Int.mul_zero, AS.ofInt_add, Int.add_zero]
    have hpair : Group.mul (AS.ofInt c₀, AS.ofInt (b : Int)) (AS.ofInt (-(c₀ / (a : Int)) * (a : Int)), AS.ofInt (-(c₀ / (a : Int)) * 0)) =
                 (AS.ofInt (c : Int), AS.ofInt (b : Int)) := Prod.ext h1 h2
    rwa [hpair] at hsum
  -- Prove `a ∣ M` and `b ∣ M`, hence `CoprimeToS S (a * b)`!
  have ha_dvd_M : a ∣ M := by
    have hrem : H.mem (AS.ofInt ((M % a : Nat) : Int), AS.zero) := by
      have hq : H.mem (Group.zpow (AS.ofInt (a : Int), AS.ofInt 0) (-(M / a : Nat))) := H.zpow_mem ha_mem (-(M / a : Nat))
      rw [zpow_ofInt_pair] at hq
      have hsum := H.mul_mem hM_x hq
      have h1 : Group.mul (AS.ofInt (M : Int) : AS S) (AS.ofInt (-((M / a : Nat) : Int) * (a : Int))) =
                AS.ofInt ((M % a : Nat) : Int) := by
        rw [AS.ofInt_add]; congr 1
        have hdiv := Nat.div_add_mod M a
        have hdiv_i : (M : Int) = (a : Int) * ((M / a : Nat) : Int) + ((M % a : Nat) : Int) := by
          have := congrArg Int.ofNat hdiv.symm; simpa [Int.natCast_add, Int.natCast_mul] using this
        have hcomm : -((M / a : Nat) : Int) * (a : Int) = -((a : Int) * ((M / a : Nat) : Int)) := by rw [Int.neg_mul, Int.mul_comm]
        omega
      have h2 : Group.mul (AS.zero : AS S) (AS.ofInt (-((M / a : Nat) : Int) * 0)) = AS.zero := by
        rw [Int.mul_zero]; exact Group.mul_one AS.zero
      have hpair : Group.mul (AS.ofInt (M : Int), AS.zero) (AS.ofInt (-((M / a : Nat) : Int) * (a : Int)), AS.ofInt (-((M / a : Nat) : Int) * 0)) =
                   (AS.ofInt ((M % a : Nat) : Int), AS.zero) := Prod.ext h1 h2
      rwa [hpair] at hsum
    have hrem0 : M % a = 0 := Classical.byContradiction fun hne =>
      ha_min (M % a) (by omega) (Nat.mod_lt M ha1) hrem
    exact Nat.dvd_of_mod_eq_zero hrem0
  have hb_dvd_M : b ∣ M := by
    have hrem : ∃ u : Int, H.mem (AS.ofInt u, AS.ofInt ((M % b : Nat) : Int)) := by
      have hq := H.zpow_mem hcb_mem (-(M / b : Nat))
      rw [zpow_ofInt_pair] at hq
      have hsum := H.mul_mem hM_y hq
      refine ⟨-((M / b : Nat) : Int) * (c : Int), ?_⟩
      have h1 : Group.mul (AS.zero : AS S) (AS.ofInt (-((M / b : Nat) : Int) * (c : Int))) =
                AS.ofInt (-((M / b : Nat) : Int) * (c : Int)) := Group.one_mul _
      have h2 : Group.mul (AS.ofInt (M : Int) : AS S) (AS.ofInt (-((M / b : Nat) : Int) * (b : Int))) =
                AS.ofInt ((M % b : Nat) : Int) := by
        rw [AS.ofInt_add]; congr 1
        have hdiv := Nat.div_add_mod M b
        have hdiv_i : (M : Int) = (b : Int) * ((M / b : Nat) : Int) + ((M % b : Nat) : Int) := by
          have := congrArg Int.ofNat hdiv.symm; simpa [Int.natCast_add, Int.natCast_mul] using this
        have hcomm : -((M / b : Nat) : Int) * (b : Int) = -((b : Int) * ((M / b : Nat) : Int)) := by rw [Int.neg_mul, Int.mul_comm]
        omega
      have hpair : Group.mul (AS.zero, AS.ofInt (M : Int))
          (AS.ofInt (-((M / b : Nat) : Int) * (c : Int)), AS.ofInt (-((M / b : Nat) : Int) * (b : Int))) =
          (AS.ofInt (-((M / b : Nat) : Int) * (c : Int)), AS.ofInt ((M % b : Nat) : Int)) := Prod.ext h1 h2
      rwa [hpair] at hsum
    have hrem0 : M % b = 0 := Classical.byContradiction fun hne =>
      hb_min (M % b) (by omega) (Nat.mod_lt M hb1) hrem
    exact Nat.dvd_of_mod_eq_zero hrem0
  have hab_cop : CoprimeToS S (a * b) :=
    coprimeToS_mul (coprimeToS_of_dvd hMcop ha1 ha_dvd_M) (coprimeToS_of_dvd hMcop hb1 hb_dvd_M)
  -- Step 3: Prove `H = hnfSub a b c hab_cop`!
  -- First show `H.mem (ofInt u, ofInt v) ↔ (hnfSub a b c hab_cop).mem (ofInt u, ofInt v)` for all `u, v : Int`!
  have hInt_iff : ∀ u v : Int, H.mem (AS.ofInt u, AS.ofInt v) ↔ (hnfSub a b c hab_cop).mem (AS.ofInt u, AS.ofInt v) := by
    intro u v
    rw [hnfSub_mem_ofInt]
    constructor
    · intro huv
      -- Subtract `(v / b) * (c, b)` to get `(u', v % b) ∈ H` ⟹ `v % b = 0` ⟹ `b ∣ v`!
      have hb0 : (0 : Int) < b := by omega
      have hq1 := H.zpow_mem hcb_mem (-(v / (b : Int)))
      rw [zpow_ofInt_pair] at hq1
      have hsum1 := H.mul_mem huv hq1
      have hvrem : Group.mul (AS.ofInt v : AS S) (AS.ofInt (-(v / (b : Int)) * (b : Int))) = AS.ofInt (v % (b : Int)) := by
        rw [AS.ofInt_add]; congr 1
        have hdiv := Int.mul_ediv_add_emod v (b : Int)
        have hcomm : -(v / (b : Int)) * (b : Int) = -((b : Int) * (v / (b : Int))) := by rw [Int.neg_mul, Int.mul_comm]
        omega
      have hurem : Group.mul (AS.ofInt u : AS S) (AS.ofInt (-(v / (b : Int)) * (c : Int))) =
                   AS.ofInt (u - (c : Int) * (v / (b : Int))) := by
        rw [AS.ofInt_add]; congr 1; rw [Int.neg_mul, Int.mul_comm (v / (b : Int))]; omega
      have hp1 : H.mem (AS.ofInt (u - (c : Int) * (v / (b : Int))), AS.ofInt (v % (b : Int))) := by
        have hpair : Group.mul (AS.ofInt u, AS.ofInt v)
            (AS.ofInt (-(v / (b : Int)) * (c : Int)), AS.ofInt (-(v / (b : Int)) * (b : Int))) =
            (AS.ofInt (u - (c : Int) * (v / (b : Int))), AS.ofInt (v % (b : Int))) := Prod.ext hurem hvrem
        rwa [hpair] at hsum1
      have hvr_nn : 0 ≤ v % (b : Int) := Int.emod_nonneg v (by omega)
      have hvr_lt : v % (b : Int) < b := Int.emod_lt_of_pos v hb0
      have hv0 : v % (b : Int) = 0 := Classical.byContradiction fun hne => by
        have hpos : 1 ≤ (v % (b : Int)).toNat := by omega
        have hlt : (v % (b : Int)).toNat < b := by omega
        have he : ((v % (b : Int)).toNat : Int) = v % (b : Int) := by omega
        exact hb_min _ hpos hlt ⟨_, by rw [he]; exact hp1⟩
      have hbv : (b : Int) ∣ v := Int.dvd_of_emod_eq_zero hv0
      -- Now `(w, 0) ∈ H` where `w = u - c * (v / b)`; reduce `w` mod `a` to get `a ∣ w`!
      let w : Int := u - (c : Int) * (v / (b : Int))
      have hw_mem : H.mem (AS.ofInt w, AS.zero) := by rw [hv0] at hp1; exact hp1
      have hq2 : H.mem (Group.zpow (AS.ofInt (a : Int), AS.ofInt 0) (-(w / (a : Int)))) := H.zpow_mem ha_mem (-(w / (a : Int)))
      rw [zpow_ofInt_pair] at hq2
      have hsum2 := H.mul_mem hw_mem hq2
      have hwrem : Group.mul (AS.ofInt w : AS S) (AS.ofInt (-(w / (a : Int)) * (a : Int))) = AS.ofInt (w % (a : Int)) := by
        rw [AS.ofInt_add]; congr 1
        have hdiv := Int.mul_ediv_add_emod w (a : Int)
        have hcomm : -(w / (a : Int)) * (a : Int) = -((a : Int) * (w / (a : Int))) := by rw [Int.neg_mul, Int.mul_comm]
        omega
      have hzrem : Group.mul (AS.zero : AS S) (AS.ofInt (-(w / (a : Int)) * 0)) = AS.zero := by
        rw [Int.mul_zero]; exact Group.mul_one AS.zero
      have hp2 : H.mem (AS.ofInt (w % (a : Int)), AS.zero) := by
        have hpair : Group.mul (AS.ofInt w, AS.zero) (AS.ofInt (-(w / (a : Int)) * (a : Int)), AS.ofInt (-(w / (a : Int)) * 0)) =
                     (AS.ofInt (w % (a : Int)), AS.zero) := Prod.ext hwrem hzrem
        rwa [hpair] at hsum2
      have hwr_nn : 0 ≤ w % (a : Int) := Int.emod_nonneg w (by omega)
      have hwr_lt : w % (a : Int) < a := Int.emod_lt_of_pos w ha0
      have hw0 : w % (a : Int) = 0 := Classical.byContradiction fun hne => by
        have hpos : 1 ≤ (w % (a : Int)).toNat := by omega
        have hlt : (w % (a : Int)).toNat < a := by omega
        have he : ((w % (a : Int)).toNat : Int) = w % (a : Int) := by omega
        exact ha_min _ hpos hlt (by rw [he]; exact hp2)
      obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hw0
      refine ⟨hbv, ⟨k, ?_⟩⟩
      have hvb : (b : Int) * (v / (b : Int)) = v := by
        have := Int.mul_ediv_add_emod v (b : Int); omega
      have heq : (b : Int) * u - (c : Int) * v = (b : Int) * w := by
        dsimp only [w]
        calc (b : Int) * u - (c : Int) * v
            = (b : Int) * u - (c : Int) * ((b : Int) * (v / (b : Int))) := by rw [hvb]
          _ = (b : Int) * u - (b : Int) * ((c : Int) * (v / (b : Int))) := by
              congr 1; ac_rfl
          _ = (b : Int) * (u - (c : Int) * (v / (b : Int))) := (Int.mul_sub _ _ _).symm
      rw [heq, hk, Int.natCast_mul]; ac_rfl
    · rintro ⟨⟨k₂, hv⟩, ⟨k₁, huv⟩⟩
      -- `(u, v) = k₁ * (a, 0) + k₂ * (c, b)`!
      have hu : u = k₁ * (a : Int) + k₂ * (c : Int) := by
        rw [hv, Int.natCast_mul] at huv
        have hb0 : (b : Int) ≠ 0 := by omega
        apply Int.eq_of_mul_eq_mul_left hb0
        have hl : (b : Int) * (k₁ * (a : Int) + k₂ * (c : Int)) = (a : Int) * (b : Int) * k₁ + (c : Int) * ((b : Int) * k₂) := by
          rw [Int.mul_add]; congr 1 <;> ac_rfl
        rw [hl]; omega
      have h1 : H.mem (Group.zpow (AS.ofInt (a : Int), AS.ofInt 0) k₁) := H.zpow_mem ha_mem k₁
      have h2 := H.zpow_mem hcb_mem k₂
      rw [zpow_ofInt_pair] at h1 h2
      have hsum := H.mul_mem h1 h2
      have hx : Group.mul (AS.ofInt (k₁ * (a : Int)) : AS S) (AS.ofInt (k₂ * (c : Int))) = AS.ofInt u := by
        rw [AS.ofInt_add, ← hu]
      have hy : Group.mul (AS.ofInt (k₁ * 0) : AS S) (AS.ofInt (k₂ * (b : Int))) = AS.ofInt v := by
        rw [Int.mul_zero, AS.ofInt_add, Int.zero_add, Int.mul_comm, ← hv]
      have hpair : Group.mul (AS.ofInt (k₁ * (a : Int)), AS.ofInt (k₁ * 0))
          (AS.ofInt (k₂ * (c : Int)), AS.ofInt (k₂ * (b : Int))) = (AS.ofInt u, AS.ofInt v) := Prod.ext hx hy
      rwa [hpair] at hsum
  -- Lift `hInt_iff` from `ℤ²` to ALL of `AS2 S` using `(M * M) * AS2 S ≤ H` and `(M * M) * AS2 S ≤ hnfSub a b c hab_cop`!
  have hMM_cop : CoprimeToS S (M * M) := coprimeToS_mul hMcop hMcop
  have hMM_ann : ∀ p : AS2 S, H.mem (Group.pow p (M * M)) := fun p => by
    rw [Group.pow_mul]; exact H.pow_mem (hM_ann p) M
  have hMM_in_hnf : ∀ p : AS2 S, (hnfSub a b c hab_cop).mem (Group.pow p (M * M)) := by
    intro ⟨x, y⟩
    induction x using Quotient.ind with | _ rx =>
    induction y using Quotient.ind with | _ ry =>
    rw [prodGroup_pow, AS.pow_eq_mul_num, AS.pow_eq_mul_num]
    obtain ⟨ka, hka⟩ := ha_dvd_M
    obtain ⟨kb, hkb⟩ := hb_dvd_M
    have hab_dvd_MM : a * b ∣ M * M := ⟨ka * kb, by calc M * M = (a * ka) * (b * kb) := by rw [← hka, ← hkb]
      _ = a * b * (ka * kb) := by ac_rfl⟩
    obtain ⟨km, hkm⟩ := hab_dvd_MM
    refine ⟨?_, ?_⟩
    · change (b : Int) ∣ ((M * M : Nat) : Int) * ry.num
      rw [hkm, Int.natCast_mul, Int.natCast_mul]; exact ⟨(a : Int) * (km : Int) * ry.num, by ac_rfl⟩
    · change ((a * b : Nat) : Int) ∣
        ((b : Int) * (((M * M : Nat) : Int) * rx.num) * ↑ry.den - (c : Int) * (((M * M : Nat) : Int) * ry.num) * ↑rx.den)
      rw [hkm, Int.natCast_mul, Int.natCast_mul]
      refine ⟨(b : Int) * (km : Int) * rx.num * ↑ry.den - (c : Int) * (km : Int) * ry.num * ↑rx.den, ?_⟩
      rw [Int.mul_sub, Int.natCast_mul]; congr 1 <;> ac_rfl
  have hEqH : H = hnfSub a b c hab_cop := by
    apply Subgroup.ext
    intro ⟨x, y⟩
    obtain ⟨u, qx, _, hxu⟩ := AS.exists_mod_ofInt x hMM_cop
    obtain ⟨v, qy, _, hyv⟩ := AS.exists_mod_ofInt y hMM_cop
    have hxy : (x, y) = Group.mul (AS.ofInt (u : Int), AS.ofInt (v : Int)) (Group.pow (qx, qy) (M * M)) := by
      rw [prodGroup_pow]; exact Prod.ext hxu hyv
    rw [hxy]
    have h1 := hMM_ann (qx, qy)
    have h2 := hMM_in_hnf (qx, qy)
    constructor
    · intro hm
      have hmul := H.mul_mem hm (H.inv_mem h1)
      rw [Group.mul_assoc, Group.mul_inv_cancel, Group.mul_one] at hmul
      exact (hnfSub a b c hab_cop).mul_mem ((hInt_iff u v).mp hmul) h2
    · intro hm
      have hmul := (hnfSub a b c hab_cop).mul_mem hm ((hnfSub a b c hab_cop).inv_mem h2)
      rw [Group.mul_assoc, Group.mul_inv_cancel, Group.mul_one] at hmul
      exact H.mul_mem ((hInt_iff u v).mpr hmul) h1
  have hab_eq_d : a * b = d := Subgroup.hasIndex_unique (hEqH ▸ hidx) (hnfSub_hasIndex hab_cop) |>.symm
  exact ⟨a, b, c, hab_cop, ha1, hb1, hc_lt, hab_eq_d, hEqH⟩


theorem hnfSub_inj {a₁ b₁ c₁ a₂ b₂ c₂ : Nat}
    (hab₁ : CoprimeToS S (a₁ * b₁)) (hab₂ : CoprimeToS S (a₂ * b₂))
    (ha₁ : 1 ≤ a₁) (hb₁ : 1 ≤ b₁) (hc₁ : c₁ < a₁)
    (ha₂ : 1 ≤ a₂) (hb₂ : 1 ≤ b₂) (hc₂ : c₂ < a₂)
    (heq : hnfSub a₁ b₁ c₁ hab₁ = hnfSub a₂ b₂ c₂ hab₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  have hmem_iff : ∀ u v : Int,
      ((b₁ : Int) ∣ v ∧ ((a₁ * b₁ : Nat) : Int) ∣ ((b₁ : Int) * u - (c₁ : Int) * v)) ↔
      ((b₂ : Int) ∣ v ∧ ((a₂ * b₂ : Nat) : Int) ∣ ((b₂ : Int) * u - (c₂ : Int) * v)) := by
    intro u v
    rw [← hnfSub_mem_ofInt hab₁, ← hnfSub_mem_ofInt hab₂, heq]
  -- `(a₁, 0) ∈ H₁` ⟹ `a₂ ∣ a₁`, and symmetrically `a₁ ∣ a₂`, so `a₁ = a₂`!
  have ha12 : a₂ ∣ a₁ := by
    have h := (hmem_iff (a₁ : Int) 0).mp ⟨Int.dvd_zero _, by rw [Int.mul_zero, Int.sub_zero, Int.natCast_mul]; exact ⟨1, by ac_rfl⟩⟩
    obtain ⟨k, hk⟩ := h.2
    rw [Int.mul_zero, Int.sub_zero, Int.natCast_mul] at hk
    have hb2ne : (b₂ : Int) ≠ 0 := by omega
    have h1 : (a₁ : Int) = (a₂ : Int) * k := Int.eq_of_mul_eq_mul_left hb2ne (by rw [hk]; ac_rfl)
    exact Int.natCast_dvd_natCast.mp ⟨k, h1⟩
  have ha21 : a₁ ∣ a₂ := by
    have h := (hmem_iff (a₂ : Int) 0).mpr ⟨Int.dvd_zero _, by rw [Int.mul_zero, Int.sub_zero, Int.natCast_mul]; exact ⟨1, by ac_rfl⟩⟩
    obtain ⟨k, hk⟩ := h.2
    rw [Int.mul_zero, Int.sub_zero, Int.natCast_mul] at hk
    have hb1ne : (b₁ : Int) ≠ 0 := by omega
    have h1 : (a₂ : Int) = (a₁ : Int) * k := Int.eq_of_mul_eq_mul_left hb1ne (by rw [hk]; ac_rfl)
    exact Int.natCast_dvd_natCast.mp ⟨k, h1⟩
  have ha_eq : a₁ = a₂ := Nat.dvd_antisymm ha21 ha12
  subst ha_eq
  -- `(c₁, b₁) ∈ H₁` ⟹ `b₂ ∣ b₁`, symmetrically `b₁ ∣ b₂`, so `b₁ = b₂`!
  have hb12 : b₂ ∣ b₁ := by
    have h := (hmem_iff (c₁ : Int) (b₁ : Int)).mp ⟨Int.dvd_refl _, by
      have : (b₁ : Int) * (c₁ : Int) - (c₁ : Int) * (b₁ : Int) = 0 := by rw [Int.mul_comm]; omega
      rw [this]; exact Int.dvd_zero _⟩
    exact Int.natCast_dvd_natCast.mp h.1
  have hb21 : b₁ ∣ b₂ := by
    have h := (hmem_iff (c₂ : Int) (b₂ : Int)).mpr ⟨Int.dvd_refl _, by
      have : (b₂ : Int) * (c₂ : Int) - (c₂ : Int) * (b₂ : Int) = 0 := by rw [Int.mul_comm]; omega
      rw [this]; exact Int.dvd_zero _⟩
    exact Int.natCast_dvd_natCast.mp h.1
  have hb_eq : b₁ = b₂ := Nat.dvd_antisymm hb21 hb12
  subst hb_eq
  -- `(c₁, b₁) ∈ H₂` ⟹ `a₁ * b₁ ∣ b₁ * (c₁ - c₂)` ⟹ `a₁ ∣ (c₁ - c₂)` ⟹ `c₁ = c₂`!
  have h := (hmem_iff (c₁ : Int) (b₁ : Int)).mp ⟨Int.dvd_refl _, by
    have : (b₁ : Int) * (c₁ : Int) - (c₁ : Int) * (b₁ : Int) = 0 := by rw [Int.mul_comm]; omega
    rw [this]; exact Int.dvd_zero _⟩
  obtain ⟨k, hk⟩ := h.2
  rw [Int.natCast_mul] at hk
  have hb1ne : (b₁ : Int) ≠ 0 := by omega
  have hdiff : (c₁ : Int) - (c₂ : Int) = (a₁ : Int) * k := by
    apply Int.eq_of_mul_eq_mul_left hb1ne
    rw [Int.mul_sub]
    have e1 : (b₁ : Int) * (c₂ : Int) = (c₂ : Int) * (b₁ : Int) := Int.mul_comm _ _
    have e2 : (b₁ : Int) * ((a₁ : Int) * k) = (a₁ : Int) * (b₁ : Int) * k := by ac_rfl
    rw [e1, e2]; exact hk
  have hk0 : k = 0 := Classical.byContradiction fun hk0 => by
    by_cases hkp : 0 < k
    · have : (a₁ : Int) * 1 ≤ (a₁ : Int) * k := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    · have : (a₁ : Int) * k ≤ (a₁ : Int) * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
  rw [hk0, Int.mul_zero] at hdiff; exact ⟨rfl, rfl, by omega⟩

/-- Exact bijection between subgroups of `AS2 S` of index `d` and `Fin (as2CountAt S d)`. -/
theorem as2_subgroup_equiv_at (d : Nat) (hd : 1 ≤ d) :
    Nonempty (Equiv {H : Subgroup (AS2 S) // Subgroup.HasIndex H d} (Fin (as2CountAt S d))) := by
  unfold as2CountAt
  by_cases hcop : CoprimeToS S d
  · simp only [hcop, ↓reduceIte]
    -- Show `sigma1 d = Equiv.finSumRec d (fun i => if (i.val + 1) ∣ d then i.val + 1 else 0)`
    let f : Fin d → Nat := fun i => if (i.val + 1) ∣ d then i.val + 1 else 0
    have hsig_eq : sigma1 d = Equiv.finSumRec d f := by
      unfold sigma1
      have aux : ∀ r (hr : r ≤ d),
          (List.range r).foldl (fun acc i => if (i + 1) ∣ d then acc + (i + 1) else acc) 0 =
          Equiv.finSumRec r (fun i => if (i.val + 1) ∣ d then i.val + 1 else 0) := by
        intro r
        induction r with
        | zero => intro _; rfl
        | succ r ih =>
          intro hr
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          unfold Equiv.finSumRec
          rw [ih (by omega)]
          dsimp only
          split <;> omega
      exact aux d (Nat.le_refl d)
    rw [hsig_eq]
    -- Build bijection `{H // HasIndex H d} ≃ Sigma (fun i : Fin d => Fin (f i))`
    let toSig : {H : Subgroup (AS2 S) // Subgroup.HasIndex H d} → Sigma (fun i : Fin d => Fin (f i)) := fun ⟨H, hidx⟩ =>
      let hex := classify_subgroup_AS2 H hd hidx
      let a := Classical.choose hex
      let hex1 := Classical.choose_spec hex
      let b := Classical.choose hex1
      let hex2 := Classical.choose_spec hex1
      let c := Classical.choose hex2
      have hspec := Classical.choose_spec (Classical.choose_spec hex2)
      have ha_dvd : a ∣ d := ⟨b, hspec.2.2.2.1.symm⟩
      have ha_le : a ≤ d := Nat.le_of_dvd hd ha_dvd
      let i : Fin d := ⟨a - 1, by have := hspec.1; omega⟩
      have hi_eq : i.val + 1 = a := by dsimp only [i]; have := hspec.1; omega
      have hfi : f i = a := by dsimp only [f]; rw [hi_eq]; simp [ha_dvd]
      ⟨i, ⟨c, by rw [hfi]; exact hspec.2.2.1⟩⟩
    let fromSig : Sigma (fun i : Fin d => Fin (f i)) → {H : Subgroup (AS2 S) // Subgroup.HasIndex H d} := fun ⟨i, c⟩ =>
      have hi_dvd : (i.val + 1) ∣ d := Classical.byContradiction fun hnd => by
        have hf0 : f i = 0 := by dsimp only [f]; simp [hnd]
        have := c.isLt; omega
      have hfi : f i = i.val + 1 := by dsimp only [f]; simp [hi_dvd]
      let a := i.val + 1
      let b := d / a
      have hab_eq : a * b = d := Nat.mul_div_cancel' hi_dvd
      have hab_cop : CoprimeToS S (a * b) := by rw [hab_eq]; exact hcop
      have hidx_ab : Subgroup.HasIndex (hnfSub a b c.val hab_cop) d := by rw [← hab_eq]; exact hnfSub_hasIndex hab_cop
      ⟨hnfSub a b c.val hab_cop, hidx_ab⟩
    have e1 : Equiv {H : Subgroup (AS2 S) // Subgroup.HasIndex H d} (Sigma (fun i : Fin d => Fin (f i))) := {
      toFun := toSig
      invFun := fromSig
      left_inv := fun ⟨H, hidx⟩ => by
        apply Subtype.ext
        dsimp only [toSig, fromSig]
        let hex := classify_subgroup_AS2 H hd hidx
        let a := Classical.choose hex
        let hex1 := Classical.choose_spec hex
        let b := Classical.choose hex1
        let hex2 := Classical.choose_spec hex1
        let c := Classical.choose hex2
        let hab := Classical.choose (Classical.choose_spec hex2)
        have hspec := Classical.choose_spec (Classical.choose_spec hex2)
        have ha1 : 1 ≤ a := hspec.1
        have hab_eq : a * b = d := hspec.2.2.2.1
        have hsub : a - 1 + 1 = a := by omega
        have hdiv' : d / a = b := by rw [← hab_eq, Nat.mul_div_cancel_left b ha1]
        have hcop_ab : CoprimeToS S ((a - 1 + 1) * (d / (a - 1 + 1))) := by
          rw [hsub, hdiv', hab_eq]; exact hcop
        have hEq : hnfSub (a - 1 + 1) (d / (a - 1 + 1)) c hcop_ab = hnfSub a b c hab := by
          apply Subgroup.ext; intro ⟨x, y⟩
          induction x using Quotient.ind with | _ rx =>
          induction y using Quotient.ind with | _ ry =>
          change hnfPred (a - 1 + 1) (d / (a - 1 + 1)) c rx ry ↔ hnfPred a b c rx ry
          rw [hsub, hdiv']
        exact hEq.trans hspec.2.2.2.2.symm
      right_inv := fun ⟨i, c⟩ => by
        have h_toSig_val : ∀ (a₀ b₀ c₀ : Nat) (hab₀ : CoprimeToS S (a₀ * b₀))
            (ha₀1 : 1 ≤ a₀) (hb₀1 : 1 ≤ b₀) (hc₀ : c₀ < a₀)
            (hidx₀ : Subgroup.HasIndex (hnfSub a₀ b₀ c₀ hab₀) d),
            (toSig ⟨hnfSub a₀ b₀ c₀ hab₀, hidx₀⟩).1.val = a₀ - 1 ∧
            (toSig ⟨hnfSub a₀ b₀ c₀ hab₀, hidx₀⟩).2.val = c₀ := by
          intro a₀ b₀ c₀ hab₀ ha₀1 hb₀1 hc₀ hidx₀
          dsimp only [toSig]
          let hex := classify_subgroup_AS2 (hnfSub a₀ b₀ c₀ hab₀) hd hidx₀
          let a := Classical.choose hex
          let b := Classical.choose (Classical.choose_spec hex)
          let c' := Classical.choose (Classical.choose_spec (Classical.choose_spec hex))
          let hab := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex)))
          have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex)))
          have ⟨ha_eq, _, hc_eq⟩ := hnfSub_inj hab₀ hab ha₀1 hb₀1 hc₀
            hspec.1 hspec.2.1 hspec.2.2.1 hspec.2.2.2.2
          exact ⟨by omega, hc_eq.symm⟩
        have hi_dvd : (i.val + 1) ∣ d := Classical.byContradiction fun hnd => by
          have hf0 : f i = 0 := by dsimp only [f]; simp [hnd]
          have := c.isLt; omega
        have hfi : f i = i.val + 1 := by dsimp only [f]; simp [hi_dvd]
        let a₀ := i.val + 1
        let b₀ := d / a₀
        have hab₀ : a₀ * b₀ = d := Nat.mul_div_cancel' hi_dvd
        have hb₀1 : 1 ≤ b₀ := by
          cases hb0 : b₀ with
          | zero => rw [hb0, Nat.mul_zero] at hab₀; omega
          | succ _ => exact Nat.zero_lt_succ _
        have hc₀ : c.val < a₀ := by change c.val < i.val + 1; rw [← hfi]; exact c.isLt
        have hab₀_cop : CoprimeToS S (a₀ * b₀) := by rw [hab₀]; exact hcop
        have hidx₀ : Subgroup.HasIndex (hnfSub a₀ b₀ c.val hab₀_cop) d := by
          rw [← hab₀]; exact hnfSub_hasIndex hab₀_cop
        have hres := h_toSig_val a₀ b₀ c.val hab₀_cop (Nat.zero_lt_succ i.val) hb₀1 hc₀ hidx₀
        have hfrom : fromSig ⟨i, c⟩ = ⟨hnfSub a₀ b₀ c.val hab₀_cop, hidx₀⟩ := rfl
        rw [hfrom]
        have hi_eq : (toSig ⟨hnfSub a₀ b₀ c.val hab₀_cop, hidx₀⟩).1 = i := by
          apply Fin.ext; rw [hres.1]; dsimp only [a₀]; omega
        refine Sigma.ext hi_eq ?_
        have hsub : ∀ (j : Fin d) (hj : j = i) (y : Fin (f j)) (hy : y.val = c.val), HEq y c := by
          intro j hj y hy; subst hj; exact eq_of_heq (heq_of_eq (Fin.ext hy)) ▸ HEq.rfl
        exact hsub _ hi_eq _ hres.2
    }
    exact ⟨e1.trans (Equiv.sigmaFinEquiv d f)⟩
  · simp only [hcop, ↓reduceIte]
    refine ⟨{
      toFun := fun ⟨H, hidx⟩ => by
        exfalso
        obtain ⟨a, b, _, hab, _, _, _, heq, _⟩ := classify_subgroup_AS2 H hd hidx
        exact hcop (heq ▸ hab)
      invFun := fun i => Fin.elim0 i
      left_inv := fun ⟨H, hidx⟩ => by
        exfalso
        obtain ⟨a, b, _, hab, _, _, _, heq, _⟩ := classify_subgroup_AS2 H hd hidx
        exact hcop (heq ▸ hab)
      right_inv := fun i => Fin.elim0 i
    }⟩

/-- Exponent property of `AS2 S` for the Bezout product splitting theorem:
    every finite-index subgroup `H₁ ≤ AS2 S` of index `m ≥ 1` has `CoprimeToS S m`
    and satisfies `∀ x : AS2 S, H₁.mem (Group.pow x m)`. -/
theorem exponent_coprime_AS2 (H₁ : Subgroup (AS2 S)) {m : Nat} (hm : 1 ≤ m) (hidx : Subgroup.HasIndex H₁ m) :
    CoprimeToS S m ∧ ∀ x : AS2 S, H₁.mem (Group.pow x m) := by
  obtain ⟨a, b, c, hab, _, _, _, hab_eq, rfl⟩ := classify_subgroup_AS2 H₁ hm hidx
  refine ⟨hab_eq ▸ hab, fun ⟨x, y⟩ => ?_⟩
  rw [← hab_eq]
  induction x using Quotient.ind with | _ rx =>
  induction y using Quotient.ind with | _ ry =>
  rw [prodGroup_pow, AS.pow_eq_mul_num, AS.pow_eq_mul_num]
  refine ⟨?_, ?_⟩
  · change (b : Int) ∣ ((a * b : Nat) : Int) * ry.num
    rw [Int.natCast_mul]; exact ⟨(a : Int) * ry.num, by ac_rfl⟩
  · change ((a * b : Nat) : Int) ∣
      ((b : Int) * (((a * b : Nat) : Int) * rx.num) * ↑ry.den - (c : Int) * (((a * b : Nat) : Int) * ry.num) * ↑rx.den)
    refine ⟨(b : Int) * rx.num * ↑ry.den - (c : Int) * ry.num * ↑rx.den, ?_⟩
    rw [Int.mul_sub]; congr 1 <;> ac_rfl

end AS2

end MO512552



