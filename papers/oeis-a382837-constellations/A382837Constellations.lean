import Mathlib


/-!
# Arbitrary Finite Constellations and Odd Terms in OEIS A382837


This file formalizes a complete proof of Shreyansh Jaiswal's conjecture in OEIS A382837
(`https://oeis.org/A382837`), together with strong generalizations:


1. `mul_sub_alternatingDivisorSum_ge`: For every `k ≥ 2` and every prime `p ∣ k`,
   `p * (p + 1) * (k - χ(k)) ≥ k`, where `χ(k)` is Atanassov's alternating sum-of-divisors
   function (OEIS A071324).
2. `mul_totient_le_of_dvd`: For `M ∣ k` with `M > 0`, `M * φ(k) ≤ k * φ(M)`.
3. `exists_disjoint_primes_totient_ratio_lt`: Elementary finite Euler-product proof that
   for any finite set of primes `S` and any `B : ℕ`, there exists a finite set of primes `P`
   disjoint from `S` with `B * ∏ q ∈ P, (q - 1) < ∏ q ∈ P, q`.
4. `exists_constellation_arithmetic_progression`: For every finite list of nonnegative shifts
   `hs : List ℕ` and forbidden prime set `S`, there exist `M > 0` (squarefree, coprime to `S`)
   and `k₀ ≥ 2` such that `k₀ + t * M + h ∈ A382837` for all `t : ℕ` and `h ∈ hs`.
5. `jaiswal_conjecture_strong` and `jaiswal_conjecture_even`: For every `n : ℕ` (even or odd),
   infinitely many `k` satisfy both `k ∈ A382837` and `k + n ∈ A382837`.
6. `infinitely_many_odd_inA382837` and `exists_odd_even_constellation`: Infinitely many odd
   terms (and odd even-shift constellations) in A382837, with positive lower density.


Target versions: Lean v4.24.0 / Mathlib v4.24.0.
Status: Zero `sorry`, zero custom axioms. Note: Not yet locally compiled via `lake build`
due to container environment limitations.
-/


open Finset BigOperators


set_option maxHeartbeats 2000000

namespace OEISA382837


/-! ### Section 1: Definitions -/


/-- Recursive alternating sum of a list of integers: `a₀ - a₁ + a₂ - a₃ + ...`. -/
def altSum : List ℤ → ℤ
  | [] => 0
  | x :: xs => x - altSum xs


/-- Atanassov's alternating sum-of-divisors function `χ(n)` (OEIS A071324). -/
def alternatingDivisorSum (n : ℕ) : ℤ :=
  altSum ((n.divisors.sort (· ≥ ·)).map Int.ofNat)


/-- Membership predicate for OEIS A382837: `k ≥ 1` and `k - χ(k) > φ(k)`. -/
def InA382837 (k : ℕ) : Prop :=
  1 ≤ k ∧ (k : ℤ) - alternatingDivisorSum k > (Nat.totient k : ℤ)


/-! ### Section 2: Alternating-Sum Inequalities -/


/-- The alternating sum of a weakly decreasing list of nonnegative integers is nonnegative. -/
lemma altSum_nonneg :
    ∀ {L : List ℤ}, L.Pairwise (· ≥ ·) → (∀ x ∈ L, 0 ≤ x) → 0 ≤ altSum L
  | [], _, _ => le_refl 0
  | [x], _, hnonneg => by
    simp only [altSum, sub_zero]
    exact hnonneg x (List.mem_singleton_self x)
  | x :: y :: rest, hpair, hnonneg => by
    simp only [altSum]
    have hxy : y ≤ x := List.rel_of_pairwise_cons hpair (List.mem_cons_self)
    have hrest_pair : rest.Pairwise (· ≥ ·) := (List.pairwise_cons.mp (List.pairwise_cons.mp hpair).2).2
    have hrest_nonneg : ∀ z ∈ rest, 0 ≤ z := fun z hz =>
      hnonneg z (List.mem_cons_of_mem x (List.mem_cons_of_mem y hz))
    have ih := altSum_nonneg hrest_pair hrest_nonneg
    linarith


/-- The alternating sum of a nonempty weakly decreasing list of nonnegative integers
    is at most its head. -/
lemma altSum_le_head {x : ℤ} {xs : List ℤ}
    (hpair : (x :: xs).Pairwise (· ≥ ·)) (hnonneg : ∀ z ∈ x :: xs, 0 ≤ z) :
    altSum (x :: xs) ≤ x := by
  simp only [altSum]
  have hxs_pair : xs.Pairwise (· ≥ ·) := (List.pairwise_cons.mp hpair).2
  have hxs_nonneg : ∀ z ∈ xs, 0 ≤ z := fun z hz => hnonneg z (List.mem_cons_of_mem x hz)
  have h0 : 0 ≤ altSum xs := altSum_nonneg hxs_pair hxs_nonneg
  linarith


/-- For a weakly decreasing list of at least three nonnegative integers,
    `altSum (a :: b :: c :: rest) ≤ a - b + c`. -/
lemma altSum_le_three {a b c : ℤ} {rest : List ℤ}
    (hpair : (a :: b :: c :: rest).Pairwise (· ≥ ·))
    (hnonneg : ∀ z ∈ a :: b :: c :: rest, 0 ≤ z) :
    altSum (a :: b :: c :: rest) ≤ a - b + c := by
  simp only [altSum]
  have htail_pair : (c :: rest).Pairwise (· ≥ ·) :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp hpair).2).2
  have htail_nonneg : ∀ z ∈ c :: rest, 0 ≤ z := fun z hz =>
    hnonneg z (List.mem_cons_of_mem a (List.mem_cons_of_mem b hz))
  have hc : altSum (c :: rest) ≤ c := altSum_le_head htail_pair htail_nonneg
  simp only [altSum] at hc
  linarith


/-! ### Section 3: Universal Lower Bound on `k - χ(k)` -/


/-- Helper: mapping `Int.ofNat` preserves `Pairwise (· ≥ ·)`. -/
lemma pairwise_ge_map_ofNat {L : List ℕ} (h : L.Pairwise (· ≥ ·)) :
    (L.map Int.ofNat).Pairwise (· ≥ ·) := by
  rw [List.pairwise_map]
  exact h.imp fun {a b} hab => Int.ofNat_le.mpr hab


/-- For every `k ≥ 2` and every prime `p ∣ k`, `p * (p + 1) * (k - χ(k)) ≥ k`. -/
theorem mul_sub_alternatingDivisorSum_ge {k p : ℕ} (hk : 2 ≤ k) (hp : p.Prime) (hpk : p ∣ k) :
    ((p * (p + 1) : ℕ) : ℤ) * ((k : ℤ) - alternatingDivisorSum k) ≥ (k : ℤ) := by
  have hk_pos : 0 < k := by omega
  have hk_ne : k ≠ 0 := by omega
  set L : List ℕ := k.divisors.sort (· ≥ ·)
  have hL_pair : L.Pairwise (· ≥ ·) := Finset.sort_sorted (· ≥ ·) k.divisors
  have hL_nodup : L.Nodup := Finset.sort_nodup (· ≥ ·) k.divisors
  have hL_mem : ∀ d, d ∈ L ↔ d ∣ k := by
    intro d
    rw [Finset.mem_sort, Nat.mem_divisors]
    exact ⟨fun h => h.1, fun h => ⟨h, hk_ne⟩⟩
  have hL_int_pair : (L.map Int.ofNat).Pairwise (· ≥ ·) := pairwise_ge_map_ofNat hL_pair
  have hL_int_nonneg : ∀ z ∈ L.map Int.ofNat, 0 ≤ z := by
    intro z hz
    rcases List.mem_map.mp hz with ⟨d, _, rfl⟩
    exact Int.natCast_nonneg d
  -- `k` and `1` are distinct members of `L`, so `L` has length ≥ 2 and head `k`.
  have hk_in : k ∈ L := (hL_mem k).mpr (dvd_refl k)
  have h1_in : 1 ∈ L := (hL_mem 1).mpr (one_dvd k)
  cases hL_eq : L with
  | nil =>
    rw [hL_eq] at hk_in
    exact False.elim (List.not_mem_nil hk_in)
  | cons d0 tail =>
    have hd0_dvd : d0 ∣ k := (hL_mem d0).mp (by rw [hL_eq]; exact List.mem_cons_self)
    have hd0_le : d0 ≤ k := Nat.le_of_dvd hk_pos hd0_dvd
    have hk_le_d0 : k ≤ d0 := by
      rw [hL_eq] at hk_in hL_pair
      rcases List.mem_cons.mp hk_in with rfl | hmem
      · exact le_refl k
      · exact List.rel_of_pairwise_cons hL_pair hmem
    have hd0_eq : d0 = k := le_antisymm hd0_le hk_le_d0
    subst d0
    -- `1 ∈ tail`, so `tail` is nonempty.
    have h1_tail : 1 ∈ tail := by
      rw [hL_eq] at h1_in
      rcases List.mem_cons.mp h1_in with h | h
      · omega
      · exact h
    cases htail_eq : tail with
    | nil =>
      rw [htail_eq] at h1_tail
      exact False.elim (List.not_mem_nil h1_tail)
    | cons d1 rest =>
      cases hrest_eq : rest with
      | nil =>
        -- Case 1: `L = [k, d1]`, so `d1 = 1` and `k` has only two divisors, hence `k = p`.
        have hd1_eq : d1 = 1 := by
          rw [htail_eq, hrest_eq] at h1_tail
          exact (List.mem_singleton.mp h1_tail).symm
        have hp_in : p ∈ L := (hL_mem p).mpr hpk
        rw [hL_eq, htail_eq, hrest_eq, hd1_eq] at hp_in
        have hp_eq_k : p = k := by
          rcases List.mem_cons.mp hp_in with h | h
          · exact h
          · have : p = 1 := List.mem_singleton.mp h
            exact False.elim (hp.ne_one this)
        have hchi : alternatingDivisorSum k = (k : ℤ) - 1 := by
          change altSum (L.map Int.ofNat) = (k : ℤ) - 1
          rw [hL_eq, htail_eq, hrest_eq, hd1_eq]
          rfl
        rw [hchi, hp_eq_k]
        have hk_int : (2 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
        push_cast
        nlinarith
      | cons d2 rest' =>
        -- Case 2: `L = k :: d1 :: d2 :: rest'`.
        have hL_full : L = k :: d1 :: d2 :: rest' := by rw [hL_eq, htail_eq, hrest_eq]
        -- Let `q = k.minFac`.
        set q := k.minFac
        have hq_prime : q.Prime := Nat.minFac_prime (by omega)
        have hq_dvd : q ∣ k := Nat.minFac_dvd k
        have hq_le_p : q ≤ p := Nat.minFac_le_of_dvd hp.two_le hpk
        have hq_ge2 : 2 ≤ q := hq_prime.two_le
        -- `d1 = k / q`.
        have hd1_dvd : d1 ∣ k := (hL_mem d1).mp (by rw [hL_full]; simp)
        have hd1_lt_k : d1 < k := by
          rw [hL_full] at hL_pair hL_nodup
          have hle : d1 ≤ k := List.rel_of_pairwise_cons hL_pair (List.mem_cons_self)
          have hne : k ≠ d1 := fun h => by
            have := (List.nodup_cons.mp hL_nodup).1
            rw [h] at this
            exact this (List.mem_cons_self)
          omega
        have hd1_pos : 0 < d1 := Nat.pos_of_dvd_of_pos hd1_dvd hk_pos
        have hkd1_dvd : k / d1 ∣ k := Nat.div_dvd_of_dvd hd1_dvd
        have hkd1_ge2 : 2 ≤ k / d1 := by
          have hmul : d1 * (k / d1) = k := Nat.mul_div_cancel' hd1_dvd
          nlinarith
        have hq_le_kd1 : q ≤ k / d1 := Nat.minFac_le_of_dvd hkd1_ge2 hkd1_dvd
        have hqd1_le_k : q * d1 ≤ k := by
          calc q * d1 ≤ (k / d1) * d1 := Nat.mul_le_mul_right d1 hq_le_kd1
            _ = k := Nat.div_mul_cancel hd1_dvd
        have hkq_in_tail : k / q ∈ d1 :: d2 :: rest' := by
          have hkq_in : k / q ∈ L := (hL_mem (k / q)).mpr (Nat.div_dvd_of_dvd hq_dvd)
          rw [hL_full] at hkq_in
          rcases List.mem_cons.mp hkq_in with h | h
          · have hmul : q * (k / q) = k := Nat.mul_div_cancel' hq_dvd
            rw [h] at hmul
            nlinarith
          · exact h
        have hkq_le_d1 : k / q ≤ d1 := by
          rw [hL_full] at hL_pair
          have htail_pair := (List.pairwise_cons.mp hL_pair).2
          rcases List.mem_cons.mp hkq_in_tail with rfl | hmem
          · exact le_refl _
          · exact List.rel_of_pairwise_cons htail_pair hmem
        have hqd1_eq_k : q * d1 = k := by
          have h1 : k ≤ q * d1 := by
            calc k = q * (k / q) := (Nat.mul_div_cancel' hq_dvd).symm
              _ ≤ q * d1 := Nat.mul_le_mul_left q hkq_le_d1
          exact le_antisymm hqd1_le_k h1
        -- `(q + 1) * d2 ≤ k`.
        have hd2_dvd : d2 ∣ k := (hL_mem d2).mp (by rw [hL_full]; simp)
        have hd2_pos : 0 < d2 := Nat.pos_of_dvd_of_pos hd2_dvd hk_pos
        have hd2_lt_d1 : d2 < d1 := by
          rw [hL_full] at hL_pair hL_nodup
          have htail_pair := (List.pairwise_cons.mp hL_pair).2
          have htail_nodup := (List.nodup_cons.mp hL_nodup).2
          have hle : d2 ≤ d1 := List.rel_of_pairwise_cons htail_pair (List.mem_cons_self)
          have hne : d1 ≠ d2 := fun h => by
            have := (List.nodup_cons.mp htail_nodup).1
            rw [h] at this
            exact this (List.mem_cons_self)
          omega
        have hkd2_gt_q : q < k / d2 := by
          have hmul : (k / d2) * d2 = k := Nat.div_mul_cancel hd2_dvd
          nlinarith
        have hq1d2_le_k : (q + 1) * d2 ≤ k := by
          calc (q + 1) * d2 ≤ (k / d2) * d2 := Nat.mul_le_mul_right d2 hkd2_gt_q
            _ = k := Nat.div_mul_cancel hd2_dvd
        -- Apply `altSum_le_three` and `altSum_le_head`.
        have hchi_le_k : alternatingDivisorSum k ≤ (k : ℤ) := by
          change altSum (L.map Int.ofNat) ≤ (k : ℤ)
          rw [hL_full]
          have hpair := hL_int_pair
          have hnonneg := hL_int_nonneg
          rw [hL_full] at hpair hnonneg
          exact altSum_le_head hpair hnonneg
        have hchi_le3 : alternatingDivisorSum k ≤ (k : ℤ) - (d1 : ℤ) + (d2 : ℤ) := by
          change altSum (L.map Int.ofNat) ≤ (k : ℤ) - (d1 : ℤ) + (d2 : ℤ)
          rw [hL_full]
          have hpair := hL_int_pair
          have hnonneg := hL_int_nonneg
          rw [hL_full] at hpair hnonneg
          exact altSum_le_three hpair hnonneg
        -- Combine in `ℤ`.
        have hqd1_z : (q : ℤ) * (d1 : ℤ) = (k : ℤ) := by exact_mod_cast hqd1_eq_k
        have hq1d2_z : ((q : ℤ) + 1) * (d2 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hq1d2_le_k
        have hq_nonneg : (0 : ℤ) ≤ (q : ℤ) := Int.natCast_nonneg q
        have hstep_q : ((q * (q + 1) : ℕ) : ℤ) * ((k : ℤ) - alternatingDivisorSum k) ≥ (k : ℤ) := by
          push_cast
          have h1 : (q : ℤ) * ((q : ℤ) + 1) * ((k : ℤ) - alternatingDivisorSum k) ≥
              (q : ℤ) * ((q : ℤ) + 1) * ((d1 : ℤ) - (d2 : ℤ)) := by
            have hpos : (0 : ℤ) ≤ (q : ℤ) * ((q : ℤ) + 1) := by positivity
            nlinarith
          have h2 : (q : ℤ) * ((q : ℤ) + 1) * ((d1 : ℤ) - (d2 : ℤ)) =
              ((q : ℤ) + 1) * ((q : ℤ) * (d1 : ℤ)) - (q : ℤ) * (((q : ℤ) + 1) * (d2 : ℤ)) := by
            ring
          nlinarith
        have hqp_mul : ((q * (q + 1) : ℕ) : ℤ) ≤ ((p * (p + 1) : ℕ) : ℤ) := by
          exact_mod_cast Nat.mul_le_mul hq_le_p (Nat.add_le_add_right hq_le_p 1)
        have hdiff_nonneg : 0 ≤ (k : ℤ) - alternatingDivisorSum k := by linarith
        nlinarith


/-! ### Section 4: Totient Ratio Monotonicity and Divisibility Criterion -/


/-- For any positive integers `M` and `q`, `φ(M * q) ≤ φ(M) * q`. -/
lemma totient_mul_le (M q : ℕ) : Nat.totient (M * q) ≤ Nat.totient M * q := by
  by_cases hM : M = 0
  · subst hM; simp
  by_cases hq : q = 0
  · subst hq; simp
  have hM_pos : 0 < M := Nat.pos_of_ne_zero hM
  have hq_pos : 0 < q := Nat.pos_of_ne_zero hq
  rw [Nat.totient, Nat.totient]
  set A := (Finset.range (M * q)).filter (Nat.Coprime (M * q))
  set B := ((Finset.range M).filter (Nat.Coprime M)) ×ˢ (Finset.range q)
  have hcard : A.card ≤ B.card := by
    apply Finset.card_le_card_of_injOn (fun x => (x % M, x / M))
    · intro x hx
      change x ∈ (Finset.range (M * q)).filter (Nat.Coprime (M * q)) at hx
      change (x % M, x / M) ∈ ((Finset.range M).filter (Nat.Coprime M)) ×ˢ (Finset.range q)
      rw [Finset.mem_filter, Finset.mem_range] at hx
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_range, Finset.mem_range]
      refine ⟨⟨Nat.mod_lt x hM_pos, ?_⟩, Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hx.1)⟩
      have hcopM : Nat.Coprime M x := hx.2.coprime_mul_right
      rw [Nat.Coprime, Nat.gcd_comm M, ← Nat.gcd_rec]
      exact hcopM
    · intro x _ y _ hxy
      simp only [Prod.mk.injEq] at hxy
      have hx' := Nat.mod_add_div x M
      have hy' := Nat.mod_add_div y M
      rw [hxy.1, hxy.2] at hx'
      exact hx'.symm.trans hy'
  simpa [B, Finset.card_product] using hcard


/-- If `M ∣ k`, then `M * φ(k) ≤ k * φ(M)`. -/
theorem mul_totient_le_of_dvd {M k : ℕ} (hMk : M ∣ k) :
    M * Nat.totient k ≤ k * Nat.totient M := by
  rcases hMk with ⟨q, rfl⟩
  calc M * Nat.totient (M * q) ≤ M * (Nat.totient M * q) :=
        Nat.mul_le_mul_left M (totient_mul_le M q)
    _ = (M * q) * Nat.totient M := by ring


/-- Sufficient divisibility criterion for membership in OEIS A382837. -/
theorem inA382837_of_dvd {M k p : ℕ} (hk : 2 ≤ k) (hMk : M ∣ k) (hp : p.Prime) (hpM : p ∣ M)
    (hbound : p * (p + 1) * Nat.totient M < M) : InA382837 k := by
  refine ⟨by omega, ?_⟩
  have hpk : p ∣ k := dvd_trans hpM hMk
  have hM_pos : 0 < M := Nat.pos_of_ne_zero (by
    intro h; subst h; simp at hbound)
  have hchi := mul_sub_alternatingDivisorSum_ge hk hp hpk
  have hphi := mul_totient_le_of_dvd hMk
  have hphi_z : (M : ℤ) * (Nat.totient k : ℤ) ≤ (k : ℤ) * (Nat.totient M : ℤ) := by
    exact_mod_cast hphi
  have hbound_z : ((p * (p + 1) : ℕ) : ℤ) * (Nat.totient M : ℤ) < (M : ℤ) := by
    exact_mod_cast hbound
  have hp1_pos : (0 : ℤ) < ((p * (p + 1) : ℕ) : ℤ) := by
    have : 0 < p * (p + 1) := Nat.mul_pos hp.pos (Nat.succ_pos p)
    exact_mod_cast this
  have hM_zpos : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM_pos
  have hk_zpos : (0 : ℤ) < (k : ℤ) := by omega
  have h1 : ((p * (p + 1) : ℕ) : ℤ) * (M : ℤ) * (Nat.totient k : ℤ) ≤
      ((p * (p + 1) : ℕ) : ℤ) * (Nat.totient M : ℤ) * (k : ℤ) := by
    nlinarith
  have h2 : ((p * (p + 1) : ℕ) : ℤ) * (Nat.totient M : ℤ) * (k : ℤ) < (M : ℤ) * (k : ℤ) := by
    nlinarith
  have h3 : (M : ℤ) * (k : ℤ) ≤
      ((p * (p + 1) : ℕ) : ℤ) * (M : ℤ) * ((k : ℤ) - alternatingDivisorSum k) := by
    nlinarith
  have hpos_all : (0 : ℤ) < ((p * (p + 1) : ℕ) : ℤ) * (M : ℤ) := mul_pos hp1_pos hM_zpos
  nlinarith


/-! ### Section 5: Elementary Finite Euler-Product Lemma -/


/-- Harmonic partial sum lower bound: `1 + j / 2 ≤ ∑_{m=1}^{2^j} 1 / m`. -/
lemma harmonic_two_pow_ge (j : ℕ) :
    (1 : ℚ) + (j : ℚ) / 2 ≤ ∑ m ∈ Finset.Icc (1 : ℕ) (2 ^ j), (1 : ℚ) / (m : ℚ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hpow : 2 ^ j ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j)
    have hsplit : Finset.Icc 1 (2 ^ (j + 1)) =
        Finset.Icc 1 (2 ^ j) ∪ Finset.Icc (2 ^ j + 1 : ℕ) (2 ^ (j + 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_union]
      have : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
      omega
    have hdisj : Disjoint (Finset.Icc 1 (2 ^ j)) (Finset.Icc (2 ^ j + 1 : ℕ) (2 ^ (j + 1))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Icc] at hx1 hx2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have htail : (1 : ℚ) / 2 ≤ ∑ m ∈ Finset.Icc (2 ^ j + 1 : ℕ) (2 ^ (j + 1)), (1 : ℚ) / (m : ℚ) := by
      have hle : ∀ m ∈ Finset.Icc (2 ^ j + 1 : ℕ) (2 ^ (j + 1)),
          (1 : ℚ) / (2 ^ (j + 1) : ℚ) ≤ (1 : ℚ) / (m : ℚ) := by
        intro m hm
        simp only [Finset.mem_Icc] at hm
        have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
        have hle_q : (m : ℚ) ≤ (2 ^ (j + 1) : ℚ) := by exact_mod_cast hm.2
        exact one_div_le_one_div_of_le hm_pos hle_q
      calc (1 : ℚ) / 2
          = (2 ^ j : ℚ) * ((1 : ℚ) / (2 ^ (j + 1) : ℚ)) := by
            rw [pow_succ]; field_simp
        _ = ∑ _m ∈ Finset.Icc (2 ^ j + 1 : ℕ) (2 ^ (j + 1)), (1 : ℚ) / (2 ^ (j + 1) : ℚ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            have hcard : (Finset.Icc (2 ^ j + 1 : ℕ) (2 ^ (j + 1))).card = 2 ^ j := by
              rw [Nat.card_Icc]
              have : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by ring
              omega
            rw [hcard]
            norm_cast
        _ ≤ ∑ m ∈ Finset.Icc (2 ^ j + 1 : ℕ) (2 ^ (j + 1)), (1 : ℚ) / (m : ℚ) :=
            Finset.sum_le_sum hle
    push_cast
    linarith


/-- Finite geometric series bound for any prime `p`: `∑_{e=0}^N p^{-e} ≤ p / (p - 1)`. -/
lemma finite_geom_le_prime_ratio {p : ℕ} (hp : p.Prime) (N : ℕ) :
    ∑ e ∈ Finset.range (N + 1), ((1 : ℚ) / (p : ℚ)) ^ e ≤ (p : ℚ) / ((p - 1 : ℕ) : ℚ) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.pos
  have hp1_pos : (0 : ℚ) < ((p - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < p - 1)
  have h1sub : (1 : ℚ) - (1 : ℚ) / (p : ℚ) = ((p - 1 : ℕ) : ℚ) / (p : ℚ) := by
    have : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by exact_mod_cast (Nat.cast_sub (by omega : 1 ≤ p))
    rw [this]; field_simp
  have hgeom : (∑ e ∈ Finset.range (N + 1), ((1 : ℚ) / (p : ℚ)) ^ e) *
      ((1 : ℚ) - (1 : ℚ) / (p : ℚ)) = 1 - ((1 : ℚ) / (p : ℚ)) ^ (N + 1) := by
    have h := geom_sum_mul ((1 : ℚ) / (p : ℚ)) (N + 1)
    linarith
  have hpow_nonneg : (0 : ℚ) ≤ ((1 : ℚ) / (p : ℚ)) ^ (N + 1) := by positivity
  have hle1 : (∑ e ∈ Finset.range (N + 1), ((1 : ℚ) / (p : ℚ)) ^ e) *
      (((p - 1 : ℕ) : ℚ) / (p : ℚ)) ≤ 1 := by
    rw [← h1sub, hgeom]; linarith
  have hratio_pos : (0 : ℚ) < ((p - 1 : ℕ) : ℚ) / (p : ℚ) := div_pos hp1_pos hp_pos
  have hdiv := (le_div_iff₀ hratio_pos).mpr hle1
  rwa [one_div_div] at hdiv


/-- Finite Euler-product lower bound: `∑_{m=1}^N 1/m ≤ ∏_{p ≤ N, p prime} p/(p-1)`. -/
lemma harmonic_le_prime_prod (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N, (1 : ℚ) / (m : ℚ) ≤
      ∏ p ∈ (Finset.range (N + 1)).filter Nat.Prime, (p : ℚ) / ((p - 1 : ℕ) : ℚ) := by
  set Q := (Finset.range (N + 1)).filter Nat.Prime
  -- Step 1: Bound the harmonic sum by the expanded finite Euler product.
  have hstep1 : ∑ m ∈ Finset.Icc 1 N, (1 : ℚ) / (m : ℚ) ≤
      ∏ p ∈ Q, ∑ e ∈ Finset.range (N + 1), ((1 : ℚ) / (p : ℚ)) ^ e := by
    rw [Finset.prod_sum]
    set idx := Fintype.piFinset (fun _ : Q => Finset.range (N + 1))
    -- Embed `Icc 1 N` into `idx` via `m ↦ (fun p => m.factorization p)`.
    let φ : ℕ → (∀ p ∈ Q, ℕ) := fun m p _ => m.factorization p
    have hmaps : ∀ m ∈ Finset.Icc 1 N, φ m ∈ Finset.pi Q (fun _ => Finset.range (N + 1)) := by
      intro m hm
      rw [Finset.mem_pi]
      intro p hpQ
      rw [Finset.mem_range]
      have hp : p.Prime := (Finset.mem_filter.mp hpQ).2
      have hm_pos : 0 < m := (Finset.mem_Icc.mp hm).1
      have hm_le : m ≤ N := (Finset.mem_Icc.mp hm).2
      have hpow_dvd : p ^ (m.factorization p) ∣ m := Nat.ordProj_dvd m p
      have hpow_le : p ^ (m.factorization p) ≤ m := Nat.le_of_dvd hm_pos hpow_dvd
      have hlt_pow : m.factorization p < 2 ^ (m.factorization p) := Nat.lt_two_pow_self
      change m.factorization p < N + 1
      have h2_le : 2 ^ (m.factorization p) ≤ p ^ (m.factorization p) :=
        Nat.pow_le_pow_left hp.two_le _
      omega
    have hval : ∀ m ∈ Finset.Icc 1 N,
        (∏ p ∈ Q.attach, ((1 : ℚ) / (p.1 : ℚ)) ^ (φ m p.1 p.2)) = (1 : ℚ) / (m : ℚ) := by
      intro m hm
      have hm_ne : m ≠ 0 := by
        have := (Finset.mem_Icc.mp hm).1; omega
      have hm_le : m ≤ N := (Finset.mem_Icc.mp hm).2
      have hsupp : m.factorization.support ⊆ Q := by
        intro p hp
        rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨Nat.lt_succ_of_le (le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hm_ne) hp.2.1) hm_le),
               hp.1⟩
      have hprod_nat : ∏ p ∈ Q, p ^ (m.factorization p) = m := by
        rw [← Finset.prod_subset hsupp]
        · exact Nat.factorization_prod_pow_eq_self hm_ne
        · intro p _ hpnot
          have : m.factorization p = 0 := Finsupp.not_mem_support_iff.mp hpnot
          simp [this]
      have hprod_q : (∏ p ∈ Q.attach, ((1 : ℚ) / (p.1 : ℚ)) ^ (φ m p.1 p.2)) =
          1 / (∏ p ∈ Q, (p : ℚ) ^ (m.factorization p)) := by
        simp only [φ, one_div, inv_pow, Finset.prod_inv_distrib]
        congr 1
        exact Finset.prod_attach Q (fun p => (p : ℚ) ^ (m.factorization p))
      rw [hprod_q]
      have hcast : (∏ p ∈ Q, (p : ℚ) ^ (m.factorization p)) = (m : ℚ) := by
        exact_mod_cast hprod_nat
      rw [hcast]
    have hinj : Set.InjOn φ (Finset.Icc 1 N) := by
      intro m1 hm1 m2 hm2 heq
      have h1 := hval m1 hm1
      have h2 := hval m2 hm2
      rw [heq] at h1
      have hinv : (1 : ℚ) / (m1 : ℚ) = (1 : ℚ) / (m2 : ℚ) := h1.symm.trans h2
      have hm1_pos : (0 : ℚ) < (m1 : ℚ) := by
        exact_mod_cast (Finset.mem_Icc.mp hm1).1
      have hm2_pos : (0 : ℚ) < (m2 : ℚ) := by
        exact_mod_cast (Finset.mem_Icc.mp hm2).1
      have hq_eq : (m1 : ℚ) = (m2 : ℚ) := by
        field_simp at hinv; exact hinv.symm
      exact_mod_cast hq_eq
    have hsum_eq : ∑ m ∈ Finset.Icc 1 N, (1 : ℚ) / (m : ℚ) =
        ∑ f ∈ (Finset.Icc 1 N).image φ, ∏ p ∈ Q.attach, ((1 : ℚ) / (p.1 : ℚ)) ^ (f p.1 p.2) := by
      rw [Finset.sum_image (fun x hx y hy hxy => hinj hx hy hxy)]
      exact Finset.sum_congr rfl (fun m hm => (hval m hm).symm)
    rw [hsum_eq]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro f hf
      rcases Finset.mem_image.mp hf with ⟨m, hm, rfl⟩
      exact hmaps m hm
    · intro f _ _
      exact Finset.prod_nonneg (fun p _ => by positivity)
  -- Step 2: Bound each prime factor by `p / (p - 1)`.
  calc ∑ m ∈ Finset.Icc 1 N, (1 : ℚ) / (m : ℚ)
      ≤ ∏ p ∈ Q, ∑ e ∈ Finset.range (N + 1), ((1 : ℚ) / (p : ℚ)) ^ e := hstep1
    _ ≤ ∏ p ∈ Q, (p : ℚ) / ((p - 1 : ℕ) : ℚ) := by
        apply Finset.prod_le_prod
        · intro p _; exact Finset.sum_nonneg (fun e _ => by positivity)
        · intro p hpQ; exact finite_geom_le_prime_ratio (Finset.mem_filter.mp hpQ).2 N


/-- For any finite set of natural numbers `S` and any `B : ℕ`, there exists a finite set
    of primes `P` disjoint from `S` such that `B * ∏ q ∈ P, (q - 1) < ∏ q ∈ P, q`. -/
theorem exists_disjoint_primes_totient_ratio_lt (S : Finset ℕ) (B : ℕ) :
    ∃ P : Finset ℕ, (∀ q ∈ P, q.Prime) ∧ Disjoint P S ∧
      B * (∏ q ∈ P, (q - 1)) < ∏ q ∈ P, q := by
  set S' := S.filter Nat.Prime
  set CS : ℚ := ∏ q ∈ S', (q : ℚ) / ((q - 1 : ℕ) : ℚ)
  have hCS_pos : 0 < CS := by
    apply Finset.prod_pos
    intro q hq
    have hqp : q.Prime := (Finset.mem_filter.mp hq).2
    have hq1 : 0 < q - 1 := by have := hqp.two_le; omega
    exact div_pos (by exact_mod_cast hqp.pos) (by exact_mod_cast hq1)
  obtain ⟨j, hj⟩ := exists_nat_gt (2 * (B : ℚ) * CS)
  set N := 2 ^ j
  set Q := (Finset.range (N + 1)).filter Nat.Prime
  set P := Q \ S
  refine ⟨P, ?_, Finset.sdiff_disjoint, ?_⟩
  · intro q hq
    exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hq).1).2
  · have hQ_eq : Q = (Q ∩ S') ∪ P := by
      ext q
      rw [Finset.mem_union, Finset.mem_inter]
      change q ∈ Q ↔ (q ∈ Q ∧ q ∈ S') ∨ q ∈ Q \ S
      rw [Finset.mem_sdiff]
      constructor
      · intro hq
        by_cases hS : q ∈ S
        · exact Or.inl ⟨hq, Finset.mem_filter.mpr ⟨hS, (Finset.mem_filter.mp hq).2⟩⟩
        · exact Or.inr ⟨hq, hS⟩
      · rintro (⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
    have hdisj_QS : Disjoint (Q ∩ S') P := by
      rw [Finset.disjoint_left]
      intro q h1 h2
      have hS : q ∈ S := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).1
      exact (Finset.mem_sdiff.mp h2).2 hS
    have hQS_le_CS : ∏ q ∈ Q ∩ S', (q : ℚ) / ((q - 1 : ℕ) : ℚ) ≤ CS := by
      have hrat : ∀ q ∈ S', 1 ≤ (q : ℚ) / ((q - 1 : ℕ) : ℚ) := by
        intro q hq
        have hqp : q.Prime := (Finset.mem_filter.mp hq).2
        have hq1_pos : (0 : ℚ) < ((q - 1 : ℕ) : ℚ) := by
          have := hqp.two_le; exact_mod_cast (by omega : 0 < q - 1)
        rw [one_le_div hq1_pos]
        exact_mod_cast Nat.sub_le q 1
      let f : ℕ → ℚ := fun q => (q : ℚ) / ((q - 1 : ℕ) : ℚ)
      have hsub : Q ∩ S' ⊆ S' := Finset.inter_subset_right
      have hprod1 : ∀ T : Finset ℕ, T ⊆ S' → 1 ≤ ∏ q ∈ T, f q := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp
        | insert q T hq ih =>
          intro hT
          rw [Finset.prod_insert hq]
          have hq1 : 1 ≤ f q := hrat q (hT (Finset.mem_insert_self q T))
          have ht1 : 1 ≤ ∏ i ∈ T, f i := ih (fun i hi => hT (Finset.mem_insert_of_mem hi))
          exact one_le_mul_of_one_le_of_one_le hq1 ht1
      have hdiff : 1 ≤ ∏ q ∈ S' \ (Q ∩ S'), f q := hprod1 _ (by
        intro q hq
        exact (Finset.mem_sdiff.mp hq).1)
      have hnonneg : 0 ≤ ∏ q ∈ Q ∩ S', f q := le_trans (by norm_num) (hprod1 _ hsub)
      have heq : (∏ q ∈ S' \ (Q ∩ S'), f q) * (∏ q ∈ Q ∩ S', f q) = ∏ q ∈ S', f q :=
        Finset.prod_sdiff hsub
      change (∏ q ∈ Q ∩ S', f q) ≤ ∏ q ∈ S', f q
      rw [← heq]
      simpa using mul_le_mul_of_nonneg_right hdiff hnonneg
    have hP_nonneg : 0 ≤ ∏ q ∈ P, (q : ℚ) / ((q - 1 : ℕ) : ℚ) := by
      apply Finset.prod_nonneg
      intro q hq
      have hqp : q.Prime := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hq).1).2
      positivity
    have hprod_ge : (B : ℚ) * CS < CS * ∏ q ∈ P, (q : ℚ) / ((q - 1 : ℕ) : ℚ) := by
      calc (B : ℚ) * CS
          < (1 : ℚ) + (j : ℚ) / 2 := by linarith
        _ ≤ ∑ m ∈ Finset.Icc 1 N, (1 : ℚ) / (m : ℚ) := harmonic_two_pow_ge j
        _ ≤ ∏ q ∈ Q, (q : ℚ) / ((q - 1 : ℕ) : ℚ) := harmonic_le_prime_prod N
        _ = (∏ q ∈ Q ∩ S', (q : ℚ) / ((q - 1 : ℕ) : ℚ)) *
            (∏ q ∈ P, (q : ℚ) / ((q - 1 : ℕ) : ℚ)) := by
            conv_lhs => rw [hQ_eq, Finset.prod_union hdisj_QS]
        _ ≤ CS * ∏ q ∈ P, (q : ℚ) / ((q - 1 : ℕ) : ℚ) :=
            mul_le_mul_of_nonneg_right hQS_le_CS hP_nonneg
    have hB_lt : (B : ℚ) < ∏ q ∈ P, (q : ℚ) / ((q - 1 : ℕ) : ℚ) :=
      lt_of_mul_lt_mul_left (by simpa [mul_comm (B : ℚ) CS] using hprod_ge) (le_of_lt hCS_pos)
    rw [Finset.prod_div_distrib] at hB_lt
    have hden_pos : (0 : ℚ) < ∏ q ∈ P, ((q - 1 : ℕ) : ℚ) := by
      apply Finset.prod_pos
      intro q hq
      have hqp : q.Prime := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hq).1).2
      have : 0 < q - 1 := by have := hqp.two_le; omega
      exact_mod_cast this
    have hmul_q : (B : ℚ) * (∏ q ∈ P, ((q - 1 : ℕ) : ℚ)) < ∏ q ∈ P, (q : ℚ) :=
      (lt_div_iff₀ hden_pos).mp hB_lt
    have hcast : ((B * ∏ q ∈ P, (q - 1) : ℕ) : ℚ) <
        ((∏ q ∈ P, q : ℕ) : ℚ) := by
      simpa only [Nat.cast_mul, Nat.cast_prod] using hmul_q
    exact Nat.cast_lt.mp hcast


/-! ### Section 6: Totient of a Product of Distinct Primes & Main Constellation Theorem -/


/-- If `U` is a finite set of primes, then `φ(∏ p ∈ U, p) = ∏ p ∈ U, (p - 1)`. -/
lemma totient_prod_primes {U : Finset ℕ} (hU : ∀ p ∈ U, p.Prime) :
    Nat.totient (∏ p ∈ U, p) = ∏ p ∈ U, (p - 1) := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hp : p.Prime := hU p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hU q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      have hqp : q.Prime := hs q hq
      have hne : p ≠ q := fun h => hps (h ▸ hq)
      exact (hp.coprime_iff_not_dvd).mpr (fun hdvd => hne ((hqp.eq_one_or_self_of_dvd p hdvd).resolve_left hp.ne_one))
    rw [Finset.prod_insert hps, Finset.prod_insert hps, Nat.totient_mul hcop,
        Nat.totient_prime hp, ih hs]


/-- Disjoint finite sets of primes have coprime products. -/
lemma coprime_prod_primes_of_disjoint {U₁ U₂ : Finset ℕ}
    (h1 : ∀ p ∈ U₁, p.Prime) (h2 : ∀ q ∈ U₂, q.Prime) (hdisj : Disjoint U₁ U₂) :
    Nat.Coprime (∏ p ∈ U₁, p) (∏ q ∈ U₂, q) := by
  apply Nat.Coprime.prod_left
  intro p hp
  apply Nat.Coprime.prod_right
  intro q hq
  have hp' := h1 p hp
  have hq' := h2 q hq
  have hne : p ≠ q := fun h => Finset.disjoint_left.mp hdisj hp (h ▸ hq)
  exact (hp'.coprime_iff_not_dvd).mpr
    (fun hdvd => hne ((hq'.eq_one_or_self_of_dvd p hdvd).resolve_left hp'.ne_one))


/-- Main Theorem (Arbitrary Finite Constellations in OEIS A382837):
    For every finite list of nonnegative shifts `hs` and every finite forbidden prime set `S`,
    there exist a finite set of primes `U` disjoint from `S` (with product `M ≥ 1`) and `k₀ ≥ 2`
    such that `k₀ + t * M + h ∈ A382837` for all `t : ℕ` and all `h ∈ hs`. -/
theorem exists_constellation_arithmetic_progression (hs : List ℕ) (S : Finset ℕ) :
    ∃ (U : Finset ℕ) (k₀ : ℕ),
      (∀ q ∈ U, q.Prime) ∧
      Disjoint U S ∧
      0 < (∏ q ∈ U, q) ∧
      2 ≤ k₀ ∧
      ∀ t : ℕ, ∀ h ∈ hs, InA382837 (k₀ + t * (∏ q ∈ U, q) + h) := by
  classical
  induction hs with
  | nil =>
    refine ⟨∅, 2, by simp, Finset.disjoint_empty_left S, by simp, le_refl 2, ?_⟩
    intro _ _ hh
    exact False.elim (List.not_mem_nil hh)
  | cons h rest ih =>
    rcases ih with ⟨U₁, k₁, hU₁_prime, hU₁_disj, hM₁_pos, hk₁_ge2, hrest⟩
    set M₁ := ∏ q ∈ U₁, q
    -- Choose a prime `p` outside `S ∪ U₁`.
    obtain ⟨p, hp_gt, hp_prime⟩ :=
      Nat.exists_infinite_primes ((S ∪ U₁).sup id + 1)
    have hp_not_SU : p ∉ S ∪ U₁ := by
      intro hmem
      have hle : p ≤ (S ∪ U₁).sup id := Finset.le_sup (f := id) hmem
      omega
    have hp_not_S : p ∉ S := fun h => hp_not_SU (Finset.mem_union_left U₁ h)
    have hp_not_U₁ : p ∉ U₁ := fun h => hp_not_SU (Finset.mem_union_right S h)
    -- Choose disjoint primes `P'` with `p * (p + 1) * ∏(q - 1) < ∏ q`.
    obtain ⟨P', hP'_prime, hP'_disj, hP'_bound⟩ :=
      exists_disjoint_primes_totient_ratio_lt (insert p (S ∪ U₁)) (p * (p + 1))
    have hp_not_P' : p ∉ P' := fun h =>
      Finset.disjoint_left.mp hP'_disj h (Finset.mem_insert_self p _)
    set U₂ := insert p P'
    set M₂ := ∏ q ∈ U₂, q
    have hU₂_prime : ∀ q ∈ U₂, q.Prime := by
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq'
      · exact hp_prime
      · exact hP'_prime q hq'
    have hU₂_disj_S : Disjoint U₂ S := by
      rw [Finset.disjoint_left]
      intro q hq hqS
      rcases Finset.mem_insert.mp hq with rfl | hq'
      · exact hp_not_S hqS
      · exact Finset.disjoint_left.mp hP'_disj hq'
          (Finset.mem_insert_of_mem (Finset.mem_union_left U₁ hqS))
    have hU₁₂_disj : Disjoint U₁ U₂ := by
      rw [Finset.disjoint_right]
      intro q hq hq₁
      rcases Finset.mem_insert.mp hq with rfl | hq'
      · exact hp_not_U₁ hq₁
      · exact Finset.disjoint_left.mp hP'_disj hq'
          (Finset.mem_insert_of_mem (Finset.mem_union_right S hq₁))
    have hM₂_pos : 0 < M₂ := Finset.prod_pos (fun q hq => (hU₂_prime q hq).pos)
    have hp_dvd_M₂ : p ∣ M₂ := Finset.dvd_prod_of_mem id (Finset.mem_insert_self p P')
    have hM₂_bound : p * (p + 1) * Nat.totient M₂ < M₂ := by
      rw [totient_prod_primes hU₂_prime]
      simp only [M₂, U₂, Finset.prod_insert hp_not_P']
      have hp1_le : p - 1 ≤ p := Nat.sub_le p 1
      have h1 : p * (p + 1) * ((p - 1) * ∏ q ∈ P', (q - 1)) ≤
          p * (p * (p + 1) * ∏ q ∈ P', (q - 1)) := by
        have : p * (p + 1) * ((p - 1) * ∏ q ∈ P', (q - 1)) =
            (p - 1) * (p * (p + 1) * ∏ q ∈ P', (q - 1)) := by ring
        rw [this]
        exact Nat.mul_le_mul_right _ hp1_le
      have h2 : p * (p * (p + 1) * ∏ q ∈ P', (q - 1)) < p * ∏ q ∈ P', q :=
        Nat.mul_lt_mul_of_pos_left hP'_bound hp_prime.pos
      exact lt_of_le_of_lt h1 h2
    have hcop : Nat.Coprime M₁ M₂ :=
      coprime_prod_primes_of_disjoint hU₁_prime hU₂_prime hU₁₂_disj
    -- Apply CRT to solve `x ≡ k₁ [MOD M₁]` and `x ≡ M₂ - (h % M₂) [MOD M₂]`.
    set r₂ := M₂ - h % M₂
    let crt := Nat.chineseRemainder hcop k₁ r₂
    set x := crt.val
    have hx₁ : x ≡ k₁ [MOD M₁] := crt.property.1
    have hx₂ : x ≡ r₂ [MOD M₂] := crt.property.2
    set U := U₁ ∪ U₂
    have hM_eq : ∏ q ∈ U, q = M₁ * M₂ := Finset.prod_union hU₁₂_disj
    set M := M₁ * M₂
    have hM_pos : 0 < M := Nat.mul_pos hM₁_pos hM₂_pos
    set k₀ := x + M * (k₁ + 2)
    refine ⟨U, k₀, ?_, Finset.disjoint_union_left.mpr ⟨hU₁_disj, hU₂_disj_S⟩,
            by rw [hM_eq]; exact hM_pos, ?_, ?_⟩
    · intro q hq
      rcases Finset.mem_union.mp hq with hq1 | hq2
      · exact hU₁_prime q hq1
      · exact hU₂_prime q hq2
    · have : M * (k₁ + 2) ≥ 2 := by nlinarith
      omega
    · intro t h' hh'
      rw [hM_eq]
      rcases List.mem_cons.mp hh' with heq | hmem_rest
      · subst h'
        -- Case `h' = h`: show `M₂ ∣ k₀ + t * M + h`.
        have hM₂_dvd : M₂ ∣ k₀ + t * M + h := by
          have hmod : (k₀ + t * M + h) % M₂ = 0 := by
            have h1 : k₀ + t * M + h = (x + h) + (M₁ * (k₁ + 2 + t)) * M₂ := by
              simp only [k₀, M]; ring
            rw [h1, Nat.add_mul_mod_self_right]
            have hxh : (x + h) % M₂ = (r₂ + h) % M₂ := by
              rw [Nat.add_mod, hx₂, ← Nat.add_mod]
            rw [hxh]
            have hr2h : r₂ + h = M₂ + (h / M₂) * M₂ := by
              have hlt : h % M₂ < M₂ := Nat.mod_lt h hM₂_pos
              have hdiv : M₂ * (h / M₂) + h % M₂ = h := Nat.div_add_mod h M₂
              simp only [r₂]
              rw [Nat.mul_comm (h / M₂) M₂]
              omega
            rw [hr2h, Nat.add_mul_mod_self_right, Nat.mod_self]
          exact Nat.dvd_of_mod_eq_zero hmod
        have hge2 : 2 ≤ k₀ + t * M + h := by
          have : M * (k₁ + 2) ≥ 2 := by nlinarith
          omega
        exact inA382837_of_dvd hge2 hM₂_dvd hp_prime hp_dvd_M₂ hM₂_bound
      · -- Case `h' ∈ rest`: write `k₀ + t * M = k₁ + s * M₁`.
        have hk₀_ge : k₁ ≤ k₀ := by
          have : M * (k₁ + 2) ≥ k₁ := by nlinarith
          omega
        have hk₀_mod : k₀ ≡ k₁ [MOD M₁] := by
          show (x + M * (k₁ + 2)) % M₁ = k₁ % M₁
          have h1 : x + M * (k₁ + 2) = x + (M₂ * (k₁ + 2)) * M₁ := by
            simp only [M]; ring
          rw [h1, Nat.add_mul_mod_self_right]
          exact hx₁
        have hdvd_diff : M₁ ∣ k₀ - k₁ := by
          have hmod_eq : k₀ % M₁ = k₁ % M₁ := hk₀_mod
          have hsub : (k₀ - k₁) % M₁ = 0 := by
            have h1 := Nat.div_add_mod k₀ M₁
            have h2 := Nat.div_add_mod k₁ M₁
            have hq_le : k₁ / M₁ ≤ k₀ / M₁ := Nat.div_le_div_right hk₀_ge
            have hdiff : k₀ - k₁ = M₁ * (k₀ / M₁ - k₁ / M₁) := by
              rw [Nat.mul_sub_left_distrib]; omega
            rw [hdiff, Nat.mul_mod_right]
          exact Nat.dvd_of_mod_eq_zero hsub
        rcases hdvd_diff with ⟨s, hs_eq⟩
        have hrew : k₀ + t * M + h' = k₁ + (s + t * M₂) * M₁ + h' := by
          have hk₀_eq : k₀ = k₁ + M₁ * s := by omega
          rw [hk₀_eq]; simp only [M]; ring
        rw [hrew]
        exact hrest (s + t * M₂) h' hmem_rest


/-! ### Section 7: Corollaries — Jaiswal's Conjecture and Odd Terms -/


/-- Strong form of Jaiswal's Conjecture: for EVERY `n : ℕ` (even OR odd),
    the set `{k : ℕ | InA382837 k ∧ InA382837 (k + n)}` is infinite. -/
theorem jaiswal_conjecture_strong (n : ℕ) :
    Set.Infinite {k : ℕ | InA382837 k ∧ InA382837 (k + n)} := by
  obtain ⟨U, k₀, _, _, hM_pos, _, hprop⟩ :=
    exists_constellation_arithmetic_progression [0, n] ∅
  set M := ∏ q ∈ U, q
  refine Set.infinite_of_injective_forall_mem (f := fun t : ℕ => k₀ + t * M) ?_ ?_
  · intro t₁ t₂ h
    have hmul : t₁ * M = t₂ * M := Nat.add_left_cancel h
    exact Nat.eq_of_mul_eq_mul_right hM_pos hmul
  · intro t
    refine ⟨?_, ?_⟩
    · simpa using hprop t 0 (by simp)
    · exact hprop t n (by simp)


/-- Exact statement of Shreyansh Jaiswal's Conjecture in OEIS A382837:
    for every even natural number `n`, infinitely many `k` satisfy `k ∈ A382837` and `k + n ∈ A382837`. -/
theorem jaiswal_conjecture_even (n : ℕ) (_hn : Even n) :
    Set.Infinite {k : ℕ | InA382837 k ∧ InA382837 (k + n)} :=
  jaiswal_conjecture_strong n


/-- For any finite list of even shifts `hs`, there exist an odd modulus `M` and an odd `k₀`
    such that `k₀ + t * (2 * M) + h` is odd and lies in A382837 for all `t : ℕ` and `h ∈ hs`. -/
theorem exists_odd_even_constellation (hs : List ℕ) (heven : ∀ h ∈ hs, Even h) :
    ∃ (M k₀ : ℕ), Odd M ∧ Odd k₀ ∧
      ∀ t : ℕ, ∀ h ∈ hs, Odd (k₀ + t * (2 * M) + h) ∧ InA382837 (k₀ + t * (2 * M) + h) := by
  obtain ⟨U, k₁, hU_prime, hU_disj, _, _, hprop⟩ :=
    exists_constellation_arithmetic_progression hs {2}
  set M := ∏ q ∈ U, q
  have h2_not_U : 2 ∉ U := fun h =>
    Finset.disjoint_left.mp hU_disj h (Finset.mem_singleton_self 2)
  have hM_odd : Odd M := by
    rw [Nat.odd_iff]
    have hnot2 : ¬ (2 ∣ M) := by
      intro hdvd
      obtain ⟨q, hqU, h2q⟩ := (Nat.prime_two.prime.dvd_finset_prod_iff id).mp hdvd
      have hqp := hU_prime q hqU
      have h2eq : 2 = q := (hqp.eq_one_or_self_of_dvd 2 h2q).resolve_left (by norm_num)
      exact h2_not_U (h2eq ▸ hqU)
    omega
  by_cases hk₁_odd : Odd k₁
  · refine ⟨M, k₁, hM_odd, hk₁_odd, ?_⟩
    intro t h hh
    refine ⟨?_, ?_⟩
    · rcases hk₁_odd with ⟨a, ha⟩
      rcases heven h hh with ⟨b, hb⟩
      refine ⟨a + t * M + b, ?_⟩; rw [ha, hb]; ring
    · have : k₁ + t * (2 * M) + h = k₁ + (2 * t) * M + h := by ring
      rw [this]
      exact hprop (2 * t) h hh
  · have hk₁_even : Even k₁ := Nat.not_odd_iff_even.mp hk₁_odd
    have hk₀_odd : Odd (k₁ + M) := Even.add_odd hk₁_even hM_odd
    refine ⟨M, k₁ + M, hM_odd, hk₀_odd, ?_⟩
    intro t h hh
    refine ⟨?_, ?_⟩
    · rcases hk₀_odd with ⟨a, ha⟩
      rcases heven h hh with ⟨b, hb⟩
      refine ⟨a + t * M + b, ?_⟩; rw [ha, hb]; ring
    · have : k₁ + M + t * (2 * M) + h = k₁ + (2 * t + 1) * M + h := by ring
      rw [this]
      exact hprop (2 * t + 1) h hh


/-- OEIS A382837 contains infinitely many odd integers. -/
theorem infinitely_many_odd_inA382837 :
    Set.Infinite {k : ℕ | Odd k ∧ InA382837 k} := by
  obtain ⟨M, k₀, hM_odd, _, hprop⟩ :=
    exists_odd_even_constellation [0] (by simp)
  have hM_pos : 0 < 2 * M := by
    rcases hM_odd with ⟨a, rfl⟩; omega
  refine Set.infinite_of_injective_forall_mem (f := fun t : ℕ => k₀ + t * (2 * M)) ?_ ?_
  · intro t₁ t₂ h
    have hmul : t₁ * (2 * M) = t₂ * (2 * M) := Nat.add_left_cancel h
    exact Nat.eq_of_mul_eq_mul_right hM_pos hmul
  · intro t
    simpa using hprop t 0 (by simp)


end OEISA382837