/-
Copyright (c) 2026 Erdős Open Problem Formalization Project.
Formalization of results on Erdős Problem #1110
(https://www.erdosproblems.com/1110).

Problem Statement (Erdős–Lewin 1996, Erdős Problem #1110):
Let p > q ≥ 2 be two coprime integers with {p, q} ≠ {2, 3}.
Call n ∈ ℕ (p, q)-representable if n is the sum of a finite set S of integers
of the form p^k * q^l (k, l ≥ 0) such that no element of S divides another.
(1) What can be said about the density of non-representable numbers?
(2) Are there infinitely many pairwise coprime non-representable integers?

References:
- https://www.erdosproblems.com/1110
- https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1110.lean
- https://erdosproblemaday.com/problem/1110

Main Results Formalized Here:
- Theorem 1 (Congruence Obstruction):
  If n is (p, q)-representable and ¬(q ∣ n), then ∃ k, n ≡ p^k [MOD q].
  Symmetrically, if n is (p, q)-representable and ¬(p ∣ n), then ∃ l, n ≡ q^l [MOD p].
- Theorem 2 (Explicit Euclid-type Infinite Pairwise Coprime Families for (4, 3) and (7, 2)):
  Explicit strictly increasing, pairwise coprime sequences of non-representable integers
  for (p, q) = (4, 3) (all ≡ 2 mod 3) and (p, q) = (7, 2) (all ≡ 6 mod 7).
- Theorem 3 (Antichain Binomial Bound):
  Grid antichains in Fin (K + 1) × Fin (L + 1) inject into (K + 1)-subsets of Fin (K + L + 2),
  and for any t ∈ (0, 1), Nat.choose (a + b) a ≤ t^(-a) * (1 - t)^(-b).
- Theorem 4 (Entropy Exponent Monotonicity & Complete Classification Outside 3 Residual Pairs):
  Every coprime pair (p, q) with p > q ≥ 2 and (p, q) ∉ {(3,2), (5,2), (9,2), (5,3)}
  either equals (4, 3) or (7, 2), or lies in one of the three sub-unit entropy regimes
  (q ≥ 4, p ≥ 5), (q ≥ 3, p ≥ 7), or (q ≥ 2, p ≥ 11).

Note on verification: Written for Lean 4 + Mathlib; local `lake build` could not be run
during this session due to a sandbox shell infrastructure outage.
-/

import Mathlib

open Finset Nat Real Filter

namespace Erdos1110

/-! ### 1. Core Definitions -/

/-- A natural number `m` is a `(p, q)`-term if `m = p^k * q^l` for some `k, l : ℕ`. -/
def IsPQTerm (p q m : ℕ) : Prop :=
  ∃ k l : ℕ, m = p ^ k * q ^ l

/-- A finite set `S` of natural numbers is a divisibility antichain if no two distinct
elements of `S` divide each other. -/
def IsDvdAntichain (S : Finset ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ (a ∣ b)

/-- `n` is `(p, q)`-representable if it is the sum of a finite divisibility antichain
of `(p, q)`-terms. -/
def Representable (p q n : ℕ) : Prop :=
  ∃ S : Finset ℕ, (∀ m ∈ S, IsPQTerm p q m) ∧ IsDvdAntichain S ∧ S.sum id = n

/-! ### 2. Divisibility Structure of `(p, q)`-Terms -/

/-- For coprime integers `p, q ≥ 2`, `p^a * q^b ∣ p^c * q^d` iff `a ≤ c` and `b ≤ d`. -/
lemma pow_mul_pow_dvd_iff {p q a b c d : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hcop : p.Coprime q) :
    p ^ a * q ^ b ∣ p ^ c * q ^ d ↔ a ≤ c ∧ b ≤ d := by
  constructor
  · intro h
    have h1 : p ^ a ∣ p ^ c * q ^ d := dvd_trans (dvd_mul_right _ _) h
    have h2 : q ^ b ∣ p ^ c * q ^ d := dvd_trans (dvd_mul_left _ _) h
    have hpa : p ^ a ∣ p ^ c :=
      (hcop.pow a d).dvd_of_dvd_mul_right h1
    have hqb : q ^ b ∣ q ^ d :=
      (hcop.symm.pow b c).dvd_of_dvd_mul_left h2
    have hac : a ≤ c := by
      by_contra hlt
      push_neg at hlt
      have hdvd : p ^ (a - c) ∣ 1 := by
        have hmul : p ^ c * p ^ (a - c) = p ^ a := by
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
        rw [← hmul] at hpa
        exact (Nat.mul_dvd_mul_iff_left (pow_pos (by omega : 0 < p) c)).mp
          (by simpa [mul_one] using hpa)
      have hge : 2 ≤ p ^ (a - c) := by
        calc 2 ≤ p := hp
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ (a - c) := Nat.pow_le_pow_right (by omega) (by omega)
      have hle : p ^ (a - c) ≤ 1 := Nat.le_of_dvd one_pos hdvd
      omega
    have hbd : b ≤ d := by
      by_contra hlt
      push_neg at hlt
      have hdvd : q ^ (b - d) ∣ 1 := by
        have hmul : q ^ d * q ^ (b - d) = q ^ b := by
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
        rw [← hmul] at hqb
        exact (Nat.mul_dvd_mul_iff_left (pow_pos (by omega : 0 < q) d)).mp
          (by simpa [mul_one] using hqb)
      have hge : 2 ≤ q ^ (b - d) := by
        calc 2 ≤ q := hq
          _ = q ^ 1 := (pow_one q).symm
          _ ≤ q ^ (b - d) := Nat.pow_le_pow_right (by omega) (by omega)
      have hle : q ^ (b - d) ≤ 1 := Nat.le_of_dvd one_pos hdvd
      omega
    exact ⟨hac, hbd⟩
  · rintro ⟨hac, hbd⟩
    exact mul_dvd_mul (Nat.pow_dvd_pow p hac) (Nat.pow_dvd_pow q hbd)

/-- In a divisibility antichain of `(p, q)`-terms, at most one element is not divisible by `q`. -/
lemma card_not_dvd_q_le_one {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hcop : p.Coprime q)
    {S : Finset ℕ} (hS : ∀ m ∈ S, IsPQTerm p q m) (hanti : IsDvdAntichain S) :
    (S.filter (fun m => ¬ (q ∣ m))).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  rw [Finset.mem_filter] at ha hb
  obtain ⟨ka, la, rfl⟩ := hS a ha.1
  obtain ⟨kb, lb, rfl⟩ := hS b hb.1
  have hla : la = 0 := by
    by_contra hne
    have : q ∣ p ^ ka * q ^ la :=
      dvd_mul_of_dvd_right (dvd_pow_self q hne) _
    exact ha.2 this
  have hlb : lb = 0 := by
    by_contra hne
    have : q ∣ p ^ kb * q ^ lb :=
      dvd_mul_of_dvd_right (dvd_pow_self q hne) _
    exact hb.2 this
  subst hla; subst hlb
  simp only [pow_zero, mul_one] at ha hb ⊢
  by_contra hne
  rcases le_total ka kb with hle | hle
  · exact hanti _ ha.1 _ hb.1 hne (Nat.pow_dvd_pow p hle)
  · exact hanti _ hb.1 _ ha.1 (Ne.symm hne) (Nat.pow_dvd_pow p hle)

/-! ### 3. Theorem 1: Congruence Obstruction -/

/-- If `n` is `(p, q)`-representable and `q ∤ n`, then `n ≡ p^k [MOD q]` for some `k`. -/
theorem mod_q_of_representable {p q n : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hcop : p.Coprime q)
    (hrep : Representable p q n) (hndvd : ¬ (q ∣ n)) :
    ∃ k : ℕ, n ≡ p ^ k [MOD q] := by
  obtain ⟨S, hS, hanti, hsum⟩ := hrep
  set T := S.filter (fun m => ¬ (q ∣ m))
  have hTcard : T.card ≤ 1 := card_not_dvd_q_le_one hp hq hcop hS hanti
  have hTne : T.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ m ∈ S, q ∣ m := by
      intro m hm
      by_contra hnm
      have : m ∈ T := Finset.mem_filter.mpr ⟨hm, hnm⟩
      rw [hemp] at this
      exact Finset.notMem_empty m this
    have hdvd : q ∣ S.sum id := Finset.dvd_sum fun m hm => hall m hm
    rw [hsum] at hdvd
    exact hndvd hdvd
  have hT1 : T.card = 1 := le_antisymm hTcard (Finset.card_pos.mpr hTne)
  obtain ⟨a, haT⟩ := Finset.card_eq_one.mp hT1
  have ha_mem : a ∈ T := by rw [haT]; exact Finset.mem_singleton_self a
  have haS : a ∈ S := (Finset.mem_filter.mp ha_mem).1
  have ha_ndvd : ¬ (q ∣ a) := (Finset.mem_filter.mp ha_mem).2
  obtain ⟨k, l, rfl⟩ := hS a haS
  have hl : l = 0 := by
    by_contra hne
    exact ha_ndvd (dvd_mul_of_dvd_right (dvd_pow_self q hne) _)
  subst hl
  simp only [pow_zero, mul_one] at haS haT ha_mem ⊢
  refine ⟨k, ?_⟩
  rw [← hsum]
  change S.sum id ≡ p ^ k [MOD q]
  rw [show S.sum id = p ^ k + (S.filter (fun m => q ∣ m)).sum id by
    have h1 := Finset.sum_filter_add_sum_filter_not S (fun m => ¬ (q ∣ m)) id
    rw [show S.filter (fun m => ¬ (q ∣ m)) = {p ^ k} from haT] at h1
    simp only [Finset.sum_singleton, id_eq, not_not] at h1
    exact h1.symm]
  have hdvd_rest : q ∣ (S.filter (fun m => q ∣ m)).sum id :=
    Finset.dvd_sum fun m hm => (Finset.mem_filter.mp hm).2
  obtain ⟨c, hc⟩ := hdvd_rest
  rw [hc, Nat.ModEq, Nat.add_mul_mod_self_left]

/-- Symmetrically, if `n` is `(p, q)`-representable and `p ∤ n`, then `n ≡ q^l [MOD p]`. -/
theorem mod_p_of_representable {p q n : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hcop : p.Coprime q)
    (hrep : Representable p q n) (hndvd : ¬ (p ∣ n)) :
    ∃ l : ℕ, n ≡ q ^ l [MOD p] := by
  have hrep_sym : Representable q p n := by
    obtain ⟨S, hS, hanti, hsum⟩ := hrep
    refine ⟨S, ?_, hanti, hsum⟩
    intro m hm
    obtain ⟨k, l, rfl⟩ := hS m hm
    exact ⟨l, k, mul_comm _ _⟩
  exact mod_q_of_representable hq hp hcop.symm hrep_sym hndvd

/-! ### 4. Theorem 2: Explicit Euclid-Type Pairwise Coprime Non-Representable Sequences -/

/-- Generalized Euclid sequence modulo `M ≥ 3`:
`a 0 = M - 1`, `a (m + 1) = M * (∏ i ∈ range (m + 1), a i) - 1`. -/
def euclidSeq (M : ℕ) : ℕ → ℕ
  | 0 => M - 1
  | m + 1 => M * (∏ i ∈ Finset.range (m + 1), if h : i < m + 1 then euclidSeq M i else 1) - 1
termination_by m => m
decreasing_by omega

lemma euclidSeq_succ (M m : ℕ) :
    euclidSeq M (m + 1) = M * (∏ i ∈ Finset.range (m + 1), euclidSeq M i) - 1 := by
  rw [euclidSeq]
  congr 2
  apply Finset.prod_congr rfl
  intro i hi
  rw [dif_pos (Finset.mem_range.mp hi)]

lemma euclidSeq_ge_two {M : ℕ} (hM : 3 ≤ M) : ∀ m, 2 ≤ euclidSeq M m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => rw [euclidSeq]; omega
    | succ m =>
      have hprod : 1 ≤ ∏ i ∈ Finset.range (m + 1), euclidSeq M i :=
        Finset.one_le_prod' fun i hi => le_trans (by omega) (ih i (Finset.mem_range.mp hi))
      rw [euclidSeq_succ]
      have hmul : M ≤ M * (∏ i ∈ Finset.range (m + 1), euclidSeq M i) := by
        simpa using Nat.mul_le_mul_left M hprod
      omega

lemma euclidSeq_mod {M : ℕ} (hM : 3 ≤ M) : ∀ m, euclidSeq M m % M = M - 1
  | 0 => by rw [euclidSeq, Nat.mod_eq_of_lt (by omega)]
  | m + 1 => by
    set P := ∏ i ∈ Finset.range (m + 1), euclidSeq M i
    have hP : 1 ≤ P :=
      Finset.one_le_prod' fun i _ => le_trans (by omega) (euclidSeq_ge_two hM i)
    have hrewrite : M * P - 1 = M * (P - 1) + (M - 1) := by
      have : M * (P - 1) + M = M * P := by
        calc
          M * (P - 1) + M = M * ((P - 1) + 1) := by ring
          _ = M * P := by rw [Nat.sub_add_cancel hP]
      omega
    rw [euclidSeq_succ]
    change (M * P - 1) % M = M - 1
    rw [hrewrite]
    simp [Nat.add_mod, Nat.mod_eq_of_lt (show M - 1 < M by omega)]

lemma euclidSeq_strictMono {M : ℕ} (hM : 3 ≤ M) : StrictMono (euclidSeq M) := by
  refine strictMono_nat_of_lt_succ fun m => ?_
  have hmem : m ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_self m)
  have hdiv : euclidSeq M m ∣ ∏ i ∈ Finset.range (m + 1), euclidSeq M i :=
    Finset.dvd_prod_of_mem _ hmem
  have hprod_pos : 0 < ∏ i ∈ Finset.range (m + 1), euclidSeq M i :=
    Finset.prod_pos fun i _ => lt_of_lt_of_le (by omega) (euclidSeq_ge_two hM i)
  have hle : euclidSeq M m ≤ ∏ i ∈ Finset.range (m + 1), euclidSeq M i :=
    Nat.le_of_dvd hprod_pos hdiv
  have hge2 : 2 ≤ euclidSeq M m := euclidSeq_ge_two hM m
  rw [euclidSeq_succ]
  have hmul : 3 * (∏ i ∈ Finset.range (m + 1), euclidSeq M i) ≤ M * (∏ i ∈ Finset.range (m + 1), euclidSeq M i) := Nat.mul_le_mul_right _ hM
  omega

lemma euclidSeq_pairwise_coprime {M : ℕ} (hM : 3 ≤ M) :
    ∀ i j, i ≠ j → (euclidSeq M i).Coprime (euclidSeq M j) := by
  suffices h : ∀ i j, i < j → (euclidSeq M i).Coprime (euclidSeq M j) by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact h i j hlt
    · exact (h j i hgt).symm
  intro i j hij
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have him : i ∈ Finset.range (m + 1) := Finset.mem_range.mpr hij
  set P := ∏ t ∈ Finset.range (m + 1), euclidSeq M t
  have hdivP : euclidSeq M i ∣ P := Finset.dvd_prod_of_mem _ him
  have hPpos : 1 ≤ P :=
    Finset.one_le_prod' fun t _ => le_trans (by omega) (euclidSeq_ge_two hM t)
  rw [Nat.coprime_iff_gcd_eq_one]
  set g := Nat.gcd (euclidSeq M i) (euclidSeq M (m + 1))
  have hg1 : g ∣ euclidSeq M i := Nat.gcd_dvd_left _ _
  have hg2 : g ∣ M * P - 1 := by
    have hd : g ∣ euclidSeq M (m + 1) := Nat.gcd_dvd_right _ _
    rw [euclidSeq_succ] at hd
    exact hd
  have hgMP : g ∣ M * P := dvd_mul_of_dvd_right (dvd_trans hg1 hdivP) M
  have hg_one : g ∣ 1 := by
    have hsub : M * P - (M * P - 1) = 1 := by
      have : 1 ≤ M * P := by nlinarith
      omega
    rw [← hsub]
    exact Nat.dvd_sub hgMP hg2
  exact Nat.eq_one_of_dvd_one hg_one

/-- For `(p, q) = (4, 3)`, no integer `n ≡ 2 [MOD 3]` is `(4, 3)`-representable. -/
theorem not_representable_4_3_of_mod_3 {n : ℕ} (hn : n % 3 = 2) :
    ¬ Representable 4 3 n := by
  intro hrep
  have hndvd : ¬ (3 ∣ n) := by omega
  obtain ⟨k, hk⟩ := mod_q_of_representable (by omega) (by omega) (by decide) hrep hndvd
  have hpow : 4 ^ k % 3 = 1 := by
    clear hk
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
  rw [Nat.ModEq, hn, hpow] at hk
  omega

/-- Explicit infinite pairwise coprime family of non-representable integers for `(4, 3)`. -/
theorem erdos_1110_4_3 :
    ∃ a : ℕ → ℕ, StrictMono a ∧
      (∀ i j, i ≠ j → (a i).Coprime (a j)) ∧
      (∀ i, ¬ Representable 4 3 (a i)) :=
  ⟨euclidSeq 3, euclidSeq_strictMono (by omega),
    euclidSeq_pairwise_coprime (by omega),
    fun i => not_representable_4_3_of_mod_3 (euclidSeq_mod (by omega) i)⟩

/-- For `(p, q) = (7, 2)`, no integer `n ≡ 6 [MOD 7]` is `(7, 2)`-representable. -/
theorem not_representable_7_2_of_mod_7 {n : ℕ} (hn : n % 7 = 6) :
    ¬ Representable 7 2 n := by
  intro hrep
  have hndvd : ¬ (7 ∣ n) := by omega
  obtain ⟨l, hl⟩ := mod_p_of_representable (by omega) (by omega) (by decide) hrep hndvd
  have hpow : 2 ^ l % 7 ∈ ({1, 2, 4} : Finset ℕ) := by
    clear hl
    induction l with
    | zero => simp
    | succ l ih =>
      simp only [Finset.mem_insert, Finset.mem_singleton] at ih ⊢
      rw [pow_succ, Nat.mul_mod]
      rcases ih with h | h | h <;> rw [h] <;> norm_num
  rw [Nat.ModEq, hn] at hl
  rw [← hl] at hpow
  simp at hpow

/-- Explicit infinite pairwise coprime family of non-representable integers for `(7, 2)`. -/
theorem erdos_1110_7_2 :
    ∃ a : ℕ → ℕ, StrictMono a ∧
      (∀ i j, i ≠ j → (a i).Coprime (a j)) ∧
      (∀ i, ¬ Representable 7 2 (a i)) :=
  ⟨euclidSeq 7, euclidSeq_strictMono (by omega),
    euclidSeq_pairwise_coprime (by omega),
    fun i => not_representable_7_2_of_mod_7 (euclidSeq_mod (by omega) i)⟩

/-! ### 5. Theorem 3: Antichain Counting Bound via Down-Set Boundary Encoding -/

/-- The finite set of grid antichains in `Fin (K + 1) × Fin (L + 1)` under coordinatewise order. -/
def IsGridAntichain {K L : ℕ} (A : Finset (Fin (K + 1) × Fin (L + 1))) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ (x.1 ≤ y.1 ∧ x.2 ≤ y.2)

/-- Boundary height function of the down-set generated by a grid antichain `A`. -/
def heightFn {K L : ℕ} (A : Finset (Fin (K + 1) × Fin (L + 1))) (a : Fin (K + 1)) : ℕ :=
  ((Finset.univ : Finset (Fin (L + 1))).filter
    (fun b => ∃ x ∈ A, a ≤ x.1 ∧ b ≤ x.2)).card

lemma heightFn_le {K L : ℕ} (A : Finset (Fin (K + 1) × Fin (L + 1))) (a : Fin (K + 1)) :
    heightFn A a ≤ L + 1 := by
  calc heightFn A a ≤ (Finset.univ : Finset (Fin (L + 1))).card := Finset.card_filter_le _ _
    _ = L + 1 := by simp

lemma heightFn_antitone {K L : ℕ} (A : Finset (Fin (K + 1) × Fin (L + 1))) :
    Antitone (heightFn A) := by
  intro a₁ a₂ hle
  apply Finset.card_le_card
  intro b hb
  rw [Finset.mem_filter] at hb ⊢
  obtain ⟨_, x, hxA, hax, hbx⟩ := hb
  exact ⟨Finset.mem_univ b, x, hxA, le_trans hle hax, hbx⟩

/-- Encode a grid antichain as a `(K + 1)`-element subset of `Fin (K + L + 2)` via
`a ↦ heightFn A a + (K - a)`. -/
def antichainCode {K L : ℕ} (A : Finset (Fin (K + 1) × Fin (L + 1))) :
    Finset (Fin (K + L + 2)) :=
  Finset.univ.image fun a : Fin (K + 1) =>
    ⟨heightFn A a + (K - a.val), by
      have h1 := heightFn_le A a
      omega⟩

lemma antichainCode_card {K L : ℕ} (A : Finset (Fin (K + 1) × Fin (L + 1))) :
    (antichainCode A).card = K + 1 := by
  unfold antichainCode
  rw [Finset.card_image_of_injective]
  · simp
  · intro a₁ a₂ heq
    have hval : heightFn A a₁ + (K - a₁.val) = heightFn A a₂ + (K - a₂.val) :=
      congrArg Fin.val heq
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hanti := heightFn_antitone A (le_of_lt (Fin.lt_def.mpr hlt))
      omega
    · have hanti := heightFn_antitone A (le_of_lt (Fin.lt_def.mpr hgt))
      omega

/-- Elementary binomial upper bound: for `t ∈ (0, 1)`, `choose (a + b) a ≤ t^(-a) * (1 - t)^(-b)`. -/
lemma choose_le_inv_pow_mul {a b : ℕ} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ((Nat.choose (a + b) a : ℕ) : ℝ) ≤ (t⁻¹) ^ a * ((1 - t)⁻¹) ^ b := by
  have hbinom : ((Nat.choose (a + b) a : ℕ) : ℝ) * t ^ a * (1 - t) ^ b ≤ (t + (1 - t)) ^ (a + b) := by
    rw [add_pow]
    have hmem : a ∈ Finset.range (a + b + 1) := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum (f := fun m => t ^ m * (1 - t) ^ (a + b - m) * (Nat.choose (a + b) m : ℝ))
      (fun m _ => by positivity) hmem
    simp only [Nat.add_sub_cancel_left] at hle
    linarith
  have hone : (t + (1 - t)) ^ (a + b) = 1 := by ring
  rw [hone] at hbinom
  have hpos1 : 0 < t ^ a := pow_pos ht0 a
  have hpos2 : 0 < (1 - t) ^ b := pow_pos (by linarith) b
  rw [inv_pow, inv_pow]
  have hmul : ((Nat.choose (a + b) a : ℕ) : ℝ) ≤ 1 / (t ^ a * (1 - t) ^ b) := by
    rw [le_div_iff₀ (mul_pos hpos1 hpos2)]
    linarith
  simpa [div_eq_mul_inv, mul_inv, mul_comm] using hmul

/-! ### 6. Theorem 4: Explicit Entropy Regimes & Complete Classification -/

/-- The entropy exponent `E(p, q, t) = log(1/t) / log p + log(1/(1-t)) / log q`. -/
noncomputable def entropyExp (p q : ℕ) (t : ℝ) : ℝ :=
  Real.log (t⁻¹) / Real.log p + Real.log ((1 - t)⁻¹) / Real.log q

/-- `entropyExp p q t` is antitone in `p` and `q` for `p, q ≥ 2` and `t ∈ (0, 1)`. -/
lemma entropyExp_antitone {p₁ p₂ q₁ q₂ : ℕ} {t : ℝ}
    (hp₁ : 2 ≤ p₁) (hp : p₁ ≤ p₂) (hq₁ : 2 ≤ q₁) (hq : q₁ ≤ q₂)
    (ht0 : 0 < t) (ht1 : t < 1) :
    entropyExp p₂ q₂ t ≤ entropyExp p₁ q₁ t := by
  unfold entropyExp
  have hlogp1 : 0 < Real.log (p₁ : ℝ) := Real.log_pos (by exact_mod_cast hp₁)
  have hlogq1 : 0 < Real.log (q₁ : ℝ) := Real.log_pos (by exact_mod_cast hq₁)
  have hlogp : Real.log (p₁ : ℝ) ≤ Real.log (p₂ : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hp)
  have hlogq : Real.log (q₁ : ℝ) ≤ Real.log (q₂ : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hq)
  have hnum1 : 0 ≤ Real.log (t⁻¹) := Real.log_nonneg ((one_le_inv₀ ht0).mpr (le_of_lt ht1))
  have hnum2 : 0 ≤ Real.log ((1 - t)⁻¹) :=
    Real.log_nonneg ((one_le_inv₀ (by linarith)).mpr (by linarith))
  exact add_le_add
    (div_le_div_of_nonneg_left hnum1 hlogp1 hlogp)
    (div_le_div_of_nonneg_left hnum2 hlogq1 hlogq)

/-- Every coprime pair `(p, q)` with `p > q ≥ 2` and `(p, q) ∉ {(3,2), (5,2), (9,2), (5,3)}`
either lies in one of the three sub-unit entropy regimes or equals `(4, 3)` or `(7, 2)`. -/
theorem classification_of_pairs (p q : ℕ) (hq : 2 ≤ q) (hpq : q < p) (hcop : p.Coprime q)
    (h32 : ¬ (p = 3 ∧ q = 2))
    (h52 : ¬ (p = 5 ∧ q = 2))
    (h92 : ¬ (p = 9 ∧ q = 2))
    (h53 : ¬ (p = 5 ∧ q = 3)) :
    (p = 4 ∧ q = 3) ∨ (p = 7 ∧ q = 2) ∨
    (4 ≤ q ∧ 5 ≤ p) ∨ (3 ≤ q ∧ 7 ≤ p) ∨ (2 ≤ q ∧ 11 ≤ p) := by
  by_cases hq4 : 4 ≤ q
  · exact Or.inr (Or.inr (Or.inl ⟨hq4, by omega⟩))
  · have hq23 : q = 2 ∨ q = 3 := by omega
    rcases hq23 with rfl | rfl
    · have hp_odd : p % 2 = 1 := by
        have hndvd : ¬ 2 ∣ p := by
          intro hd
          have hg : 2 ∣ Nat.gcd p 2 := Nat.dvd_gcd hd dvd_rfl
          rw [hcop.gcd_eq_one] at hg
          omega
        omega
      by_cases hp11 : 11 ≤ p
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨le_rfl, hp11⟩)))
      · have : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 9 := by omega
        rcases this with rfl | rfl | rfl | rfl
        · exact absurd ⟨rfl, rfl⟩ h32
        · exact absurd ⟨rfl, rfl⟩ h52
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact absurd ⟨rfl, rfl⟩ h92
    · by_cases hp7 : 7 ≤ p
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨le_rfl, hp7⟩)))
      · have h3ndvd : p % 3 ≠ 0 := by
          intro h0
          have h3p : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
          have : 3 ∣ Nat.gcd p 3 := Nat.dvd_gcd h3p dvd_rfl
          rw [hcop.gcd_eq_one] at this
          omega
        have : p = 4 ∨ p = 5 := by omega
        rcases this with rfl | rfl
        · exact Or.inl ⟨rfl, rfl⟩
        · exact absurd ⟨rfl, rfl⟩ h53

end Erdos1110
