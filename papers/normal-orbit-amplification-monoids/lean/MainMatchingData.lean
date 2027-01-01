import MonoidStructure
import Mathlib.Data.Rat.Defs

namespace NormalOrbitMonoids.MainMatching

/-- The three `α`-labels `(1, P, P^2)` from Section 3.1 of the main paper. -/
def alphaLabel (P : ℤ) : Fin 3 → ℤ
  | 0 => 1
  | 1 => P
  | 2 => P ^ 2

/-- The three `β`-labels `(P^3, P^4, 1 + P + P^2 - P^3 - P^4)` from Section 3.1. -/
def betaLabel (P : ℤ) : Fin 3 → ℤ
  | 0 => P ^ 3
  | 1 => P ^ 4
  | 2 => 1 + P + P ^ 2 - P ^ 3 - P ^ 4

theorem sum_alpha_eq_sum_beta (P : ℤ) :
    ∑ u : Fin 3, alphaLabel P u = ∑ v : Fin 3, betaLabel P v := by
  simp only [Fin.sum_univ_three, alphaLabel, betaLabel]
  ring

private lemma base_digit_zero {P a b : ℤ} (hP : 0 < P) (ha : |a| < P)
    (h : a + P * b = 0) : a = 0 ∧ b = 0 := by
  have hdvd : P ∣ a := ⟨-b, by linarith⟩
  rcases hdvd with ⟨q, hq⟩
  have hq0 : q = 0 := by
    have habs := abs_lt.mp ha
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : q ≤ -1 := by omega
      nlinarith
    · have : 1 ≤ q := by omega
      nlinarith
  have ha0 : a = 0 := by rw [hq, hq0, mul_zero]
  have hb0 : b = 0 := by
    have : P * b = 0 := by linarith
    rcases mul_eq_zero.mp this with hP0 | hb0
    · omega
    · exact hb0
  exact ⟨ha0, hb0⟩

/-- Base-`P` uniqueness of small integer relations on the six labels (Section 3.1):
any integer relation `∑ c_u α_u + ∑ d_v β_v = 0` whose coefficients satisfy
`|c_u| + |d_2| < P` and `|d_0| + |d_2| < P` is a multiple of
`∑ α - ∑ β = 0`. -/
theorem six_label_relation_unique (P : ℤ) (c d : Fin 3 → ℤ) (hP : 0 < P)
    (hc : ∀ u, |c u| + |d 2| < P)
    (hd0 : |d 0| + |d 2| < P)
    (hrel : ∑ u : Fin 3, c u * alphaLabel P u + ∑ v : Fin 3, d v * betaLabel P v = 0) :
    c 0 = -d 2 ∧ c 1 = -d 2 ∧ c 2 = -d 2 ∧ d 0 = d 2 ∧ d 1 = d 2 := by
  simp only [Fin.sum_univ_three, alphaLabel, betaLabel] at hrel
  have hpoly :
      (c 0 + d 2) + P * ((c 1 + d 2) + P * ((c 2 + d 2) +
        P * ((d 0 - d 2) + P * (d 1 - d 2)))) = 0 := by
    linarith
  have h0 := base_digit_zero hP (lt_of_le_of_lt (abs_add_le (c 0) (d 2)) (hc 0)) hpoly
  have h1 := base_digit_zero hP (lt_of_le_of_lt (abs_add_le (c 1) (d 2)) (hc 1)) h0.2
  have h2 := base_digit_zero hP (lt_of_le_of_lt (abs_add_le (c 2) (d 2)) (hc 2)) h1.2
  have h3 := base_digit_zero hP (lt_of_le_of_lt (abs_sub (d 0) (d 2)) hd0) h2.2
  refine ⟨by linarith [h0.1], by linarith [h1.1], by linarith [h2.1],
    by linarith [h3.1], by linarith [h3.2]⟩

private lemma card_filter_div_eq (k : ℕ) (hk : 0 < k) (v : Fin 3) :
    (Finset.univ.filter (fun l : Fin (3 * k) => l.val / k = v.val)).card = k := by
  have hbij :
      (Finset.univ.filter (fun l : Fin (3 * k) => l.val / k = v.val)).card =
        (Finset.univ : Finset (Fin k)).card := by
    symm
    refine Finset.card_bij
      (fun (j : Fin k) _ => (⟨v.val * k + j.val, by have := v.isLt; have := j.isLt; nlinarith⟩ : Fin (3 * k)))
      ?_ ?_ ?_
    · intro j _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Nat.mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt j.isLt, add_zero]
    · intro j₁ _ j₂ _ heq
      have hval := congrArg Fin.val heq
      dsimp at hval
      exact Fin.ext (by omega)
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      refine ⟨⟨l.val % k, Nat.mod_lt l.val hk⟩, Finset.mem_univ _, ?_⟩
      apply Fin.ext
      dsimp
      have hdm := Nat.div_add_mod l.val k
      rw [hl, mul_comm] at hdm
      exact hdm
  rw [hbij, Finset.card_univ, Fintype.card_fin]

private lemma sum_fin_three_mul_div_eq (k : ℕ) (hk : 0 < k) (v : Fin 3) (c : ℕ) :
    ∑ l : Fin (3 * k), (if l.val / k = v.val then c else 0) = k * c := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
    card_filter_div_eq k hk v]

/-- Total increment around a length-`3k` cycle with three runs of length `k` on `α, β` is zero. -/
theorem cycle_total_increment_zero (P : ℤ) (k : ℕ) (hk : 0 < k) :
    ∑ l : Fin (3 * k),
      (betaLabel P ⟨l.val / k, Nat.div_lt_of_lt_mul (by linarith [l.isLt])⟩ -
       alphaLabel P ⟨l.val / k, Nat.div_lt_of_lt_mul (by linarith [l.isLt])⟩) = 0 := by
  have hsplit : ∀ (g : Fin 3 → ℤ),
      ∑ l : Fin (3 * k), g ⟨l.val / k, Nat.div_lt_of_lt_mul (by linarith [l.isLt])⟩ =
        (k : ℤ) * ∑ v : Fin 3, g v := by
    intro g
    have hpt : ∀ l : Fin (3 * k),
        g ⟨l.val / k, Nat.div_lt_of_lt_mul (by linarith [l.isLt])⟩ =
          ∑ v : Fin 3, if l.val / k = v.val then g v else 0 := by
      intro l
      let v₀ : Fin 3 := ⟨l.val / k, Nat.div_lt_of_lt_mul (by linarith [l.isLt])⟩
      rw [Finset.sum_eq_single v₀]
      · simp [v₀]
      · intro v _ hne
        have : l.val / k ≠ v.val := fun heq => hne (Fin.ext heq.symm)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ v₀) h
    simp_rw [hpt]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro v _
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      card_filter_div_eq k hk v, nsmul_eq_mul]
  rw [Finset.sum_sub_distrib, hsplit, hsplit, sum_alpha_eq_sum_beta P, sub_self]

/-- On any cycle of length `m ≥ 1`, vertex marginals `d l + o l = h` and `o l + d (l+1) = h`
force constant off-diagonal edge count `o l = o 0` and diagonal count `d l = h - o 0`. -/
theorem cycle_const_edge_counts {m h : ℕ} (hm : 0 < m) (d o : Fin m → ℕ)
    (hx : ∀ l : Fin m, d l + o l = h)
    (hy : ∀ l : Fin m, o l + d ⟨(l.val + 1) % m, Nat.mod_lt _ hm⟩ = h) :
    ∀ l : Fin m, o l = o ⟨0, hm⟩ ∧ d l = h - o ⟨0, hm⟩ := by
  have hind : ∀ n (hn : n < m), o ⟨n, hn⟩ = o ⟨0, hm⟩ ∧ d ⟨n, hn⟩ = h - o ⟨0, hm⟩ := by
    intro n
    induction n with
    | zero =>
      intro _
      have h0 := hx ⟨0, hm⟩
      exact ⟨rfl, by omega⟩
    | succ n ih =>
      intro hsn
      have hn : n < m := by omega
      obtain ⟨hon, _⟩ := ih hn
      have hy_n := hy ⟨n, hn⟩
      have hx_sn := hx ⟨n + 1, hsn⟩
      have hmod : (n + 1) % m = n + 1 := Nat.mod_eq_of_lt hsn
      have hfin : (⟨(n + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) = ⟨n + 1, hsn⟩ := Fin.ext hmod
      rw [hfin] at hy_n
      exact ⟨by omega, by omega⟩
  intro l
  exact hind l.val l.isLt

/-- Exact matching characterization for arbitrary positive generators `k : Fin r → ℕ`
(Section 3.1 of the main paper): a nonnegative integer cycle matching with vertex marginals `h`,
`β`-label marginals `h`, and `α`-label marginals `(∑ k_i - 1) h` exists iff
`h = ∑ k_i c_i` with `0 ≤ c_i ≤ h`. -/
theorem general_monoid_matching_iff {r : ℕ} (k : Fin r → ℕ) (hk : ∀ i, 0 < k i) (h : ℕ) :
    (∃ (d o : ∀ i : Fin r, Fin (3 * k i) → ℕ),
      (∀ i l, d i l + o i l = h) ∧
      (∀ i l, o i l + d i ⟨(l.val + 1) % (3 * k i), Nat.mod_lt _ (by have := hk i; omega)⟩ = h) ∧
      (∀ v : Fin 3, ∑ i : Fin r, ∑ l : Fin (3 * k i),
        (if l.val / k i = v.val then o i l else 0) = h) ∧
      (∀ u : Fin 3, ∑ i : Fin r, ∑ l : Fin (3 * k i),
        (if l.val / k i = u.val then d i l else 0) = (∑ i : Fin r, k i - 1) * h)) ↔
    (∃ c : Fin r → ℕ, (∀ i, c i ≤ h) ∧ ∑ i : Fin r, k i * c i = h) := by
  constructor
  · rintro ⟨d, o, hx, hy, hbeta, _⟩
    let c : Fin r → ℕ := fun i => o i ⟨0, by have := hk i; omega⟩
    refine ⟨c, ?_, ?_⟩
    · intro i
      have h0 := hx i ⟨0, by have := hk i; omega⟩
      dsimp [c]; omega
    · have hb0 := hbeta 0
      have hconst : ∀ i l, o i l = c i := fun i l =>
        (cycle_const_edge_counts (by have := hk i; omega) (d i) (o i) (hx i) (hy i) l).1
      simp_rw [hconst] at hb0
      simp_rw [sum_fin_three_mul_div_eq _ (hk _)] at hb0
      exact hb0
  · rintro ⟨c, hcle, hsum⟩
    let d : ∀ i : Fin r, Fin (3 * k i) → ℕ := fun i _ => h - c i
    let o : ∀ i : Fin r, Fin (3 * k i) → ℕ := fun i _ => c i
    refine ⟨d, o, ?_, ?_, ?_, ?_⟩
    · intro i l; dsimp [d, o]; have := hcle i; omega
    · intro i l; dsimp [d, o]; have := hcle i; omega
    · intro v
      simp only [o, sum_fin_three_mul_div_eq _ (hk _)]
      exact hsum
    · intro u
      simp only [d, sum_fin_three_mul_div_eq _ (hk _)]
      have h1 : ∑ i : Fin r, k i * (h - c i) + ∑ i : Fin r, k i * c i =
          (∑ i : Fin r, k i) * h := by
        rw [← Finset.sum_add_distrib, Finset.sum_mul]
        refine Finset.sum_congr rfl ?_
        intro i _
        have := hcle i
        rw [← Nat.mul_add, Nat.sub_add_cancel this]
      have h2 : h ≤ (∑ i : Fin r, k i) * h := by
        calc h = ∑ i : Fin r, k i * c i := hsum.symm
          _ ≤ ∑ i : Fin r, k i * h :=
            Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left (k i) (hcle i)
          _ = (∑ i : Fin r, k i) * h := (Finset.sum_mul ..).symm
      by_cases hsumk : ∑ i : Fin r, k i = 0
      · have : h = 0 := by
          rw [hsumk, zero_mul] at h2
          omega
        subst this
        simp [hsumk]
      · have h3 : (∑ i : Fin r, k i - 1) * h + h = (∑ i : Fin r, k i) * h := by
          rw [Nat.sub_mul, one_mul]
          exact Nat.sub_add_cancel (Nat.le_mul_of_pos_left h (Nat.pos_of_ne_zero hsumk))
        omega

/-- Equivalence between existence of a bounded cycle matching and membership in the
additive submonoid `AddSubmonoid.closure (Set.range k)`. -/
theorem general_monoid_matching_iff_mem_closure {r : ℕ} (k : Fin r → ℕ)
    (hk : ∀ i, 0 < k i) (h : ℕ) :
    (∃ c : Fin r → ℕ, (∀ i, c i ≤ h) ∧ ∑ i : Fin r, k i * c i = h) ↔
      h ∈ AddSubmonoid.closure (Set.range k) := by
  constructor
  · rintro ⟨c, _, rfl⟩
    refine AddSubmonoid.sum_mem _ ?_
    intro i _
    rw [mul_comm]
    exact nsmul_mem_of_mem (AddSubmonoid.subset_closure (⟨i, rfl⟩ : k i ∈ Set.range k)) (c i)
  · intro hh
    refine AddSubmonoid.closure_induction ?_ ?_ ?_ hh
    · rintro _ ⟨i, rfl⟩
      classical
      refine ⟨fun j => if j = i then 1 else 0, ?_, ?_⟩
      · intro j
        dsimp
        split_ifs
        · exact hk i
        · exact Nat.zero_le _
      · simp
    · exact ⟨fun _ => 0, fun _ => le_rfl, by simp⟩
    · rintro h₁ h₂ _ _ ⟨c₁, hle₁, hs₁⟩ ⟨c₂, hle₂, hs₂⟩
      refine ⟨fun i => c₁ i + c₂ i, fun i => Nat.add_le_add (hle₁ i) (hle₂ i), ?_⟩
      simp_rw [Nat.mul_add, Finset.sum_add_distrib]
      omega

/-- Any left-null vector of the vertex incidence equations on a cycle of length `m ≥ 1`
alternates between a constant `u` on diagonal edges and `-u` on off-diagonal edges
(Section 3.2 of the main paper). -/
theorem cycle_left_null_alternating {m : ℕ} (hm : 0 < m) (d o : Fin m → ℚ)
    (hx : ∀ l : Fin m, d l + o l = 0)
    (hy : ∀ l : Fin m, o l + d ⟨(l.val + 1) % m, Nat.mod_lt _ hm⟩ = 0) :
    ∀ l : Fin m, d l = d ⟨0, hm⟩ ∧ o l = -d ⟨0, hm⟩ := by
  have hind : ∀ n (hn : n < m), d ⟨n, hn⟩ = d ⟨0, hm⟩ ∧ o ⟨n, hn⟩ = -d ⟨0, hm⟩ := by
    intro n
    induction n with
    | zero =>
      intro _
      have h0 := hx ⟨0, hm⟩
      exact ⟨rfl, by linarith⟩
    | succ n ih =>
      intro hsn
      have hn : n < m := by omega
      obtain ⟨_, hon⟩ := ih hn
      have hy_n := hy ⟨n, hn⟩
      have hx_sn := hx ⟨n + 1, hsn⟩
      have hmod : (n + 1) % m = n + 1 := Nat.mod_eq_of_lt hsn
      have hfin : (⟨(n + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) = ⟨n + 1, hsn⟩ := Fin.ext hmod
      rw [hfin] at hy_n
      exact ⟨by linarith, by linarith⟩
  intro l
  exact hind l.val l.isLt

/-- Adding a single tangential column at vertex `0` with distinct incident derivatives
`t_d ≠ t_o` forces the alternating left-null vector to vanish identically (full row rank). -/
theorem cycle_extended_full_row_rank {m : ℕ} (hm : 0 < m) (d o : Fin m → ℚ)
    (t_d t_o : ℚ) (ht : t_d ≠ t_o)
    (hx : ∀ l : Fin m, d l + o l = 0)
    (hy : ∀ l : Fin m, o l + d ⟨(l.val + 1) % m, Nat.mod_lt _ hm⟩ = 0)
    (htan : d ⟨0, hm⟩ * t_d + o ⟨0, hm⟩ * t_o = 0) :
    ∀ l : Fin m, d l = 0 ∧ o l = 0 := by
  have halt := cycle_left_null_alternating hm d o hx hy
  have h0 := (halt ⟨0, hm⟩).2
  have hmul : d ⟨0, hm⟩ * (t_d - t_o) = 0 := by
    rw [h0] at htan
    linear_combination htan
  have hd0 : d ⟨0, hm⟩ = 0 := by
    rcases mul_eq_zero.mp hmul with h | h
    · exact h
    · exact absurd (sub_eq_zero.mp h) ht
  intro l
  obtain ⟨hdl, hol⟩ := halt l
  exact ⟨by linarith, by linarith⟩

/-- Exact algebraic formula for the tangential derivative difference at an `x`-vertex
incident to two zero-sum triples `(x, y_p, -x-y_p)` and `(x, y_m, -x-y_m)` (Section 3.2):
`2 ∑ K_{1j} b_j y_{+,j}^2 - 2 ∑ K_{1j} b_j y_{-,j}^2 = (4 κ / b_1) (y_p - y_m) (y_p + y_m + x)`. -/
theorem tangential_derivative_diff_formula
    (K11 K12 K13 b1 b2 b3 kappa x y_p y_m : ℚ)
    (hb1 : b1 ≠ 0) (h12 : K12 * b1 * b2 = kappa) (h13 : K13 * b1 * b3 = kappa) :
    2 * (K11 * b1 * x ^ 2 + K12 * b2 * y_p ^ 2 + K13 * b3 * (-x - y_p) ^ 2) -
      2 * (K11 * b1 * x ^ 2 + K12 * b2 * y_m ^ 2 + K13 * b3 * (-x - y_m) ^ 2) =
      (4 * kappa / b1) * (y_p - y_m) * (y_p + y_m + x) := by
  field_simp [hb1]
  linear_combination
    2 * (y_p ^ 2 - y_m ^ 2) * h12 +
    2 * ((-x - y_p) ^ 2 - (-x - y_m) ^ 2) * h13

end NormalOrbitMonoids.MainMatching
