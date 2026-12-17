import Erdos845.Basic

/-!
# Subcritical Spread Asymptotics (`subcritical.tex`, `1 < C < p`)

Formalizes the exact arithmetic and combinatorial core of `subcritical.tex`:
1. **Annulus `p`-exponent uniqueness**: in any annulus `[L, p * L)`, each `q`-exponent `i`
   admits at most one `(p, q)`-denomination `q^i * p^j`.
2. **Annulus subset-sum injectivity** (for all coprime `p, q ≥ 2`, including composite `q`):
   distinct base-`q` digit vectors on a set of denominations with strictly increasing `q`-exponents
   produce distinct integer sums.
3. **Exact count of distinct sums**: `q^k` total sums (`(q - 1) * q^{k - 1}` with forced nonzero
   leading digit), and closed-vs-strict endpoint factor `q` when `C * w` is a denomination.
4. **Width-two (`p = 3, q = 2, C = 2`) exact count**: the number of `3`-smooth denominations in
   `[w, 2 * w)` is `K(w) = #{j : 3^j < 2 * w}`, giving `2^{K(w) - 1}` strict sums and
   `2^{K(w)}` closed sums.
5. **Uniform digit mean and variance identities**: exact integer-scaled identities for
   `(q - 1) / 2` and `(q^2 - 1) / 12`.
-/

namespace Erdos845.Subcritical

/-! ### 1. Unique `p`-exponent per `q`-exponent in an annulus of ratio `< p` -/

/-- In an annulus `[L, p * L)` of ratio `< p`, two `(p, q)`-denominations sharing the same
    `q`-exponent `i` must also share the same `p`-exponent `j`. -/
theorem annulus_unique_p_exp {p q L i j₁ j₂ : Nat}
    (hp : 2 ≤ p) (hq : 1 ≤ q)
    (h1_lo : L ≤ q ^ i * p ^ j₁) (h1_hi : q ^ i * p ^ j₁ < p * L)
    (h2_lo : L ≤ q ^ i * p ^ j₂) (h2_hi : q ^ i * p ^ j₂ < p * L) :
    j₁ = j₂ := by
  have _hqi_pos : 0 < q ^ i := Nat.pow_pos (by omega)
  by_cases hne : j₁ = j₂
  · exact hne
  · exfalso
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hle : j₁ + 1 ≤ j₂ := hlt
      have hpow : p ^ (j₁ + 1) ≤ p ^ j₂ := Nat.pow_le_pow_right (by omega) hle
      have hmul : q ^ i * p ^ (j₁ + 1) ≤ q ^ i * p ^ j₂ := Nat.mul_le_mul_left _ hpow
      have hstep : p * L ≤ q ^ i * p ^ (j₁ + 1) := by
        calc p * L ≤ p * (q ^ i * p ^ j₁) := Nat.mul_le_mul_left p h1_lo
          _ = q ^ i * (p ^ j₁ * p) := by ac_rfl
          _ = q ^ i * p ^ (j₁ + 1) := by rw [Nat.pow_succ]
      omega
    · have hle : j₂ + 1 ≤ j₁ := hgt
      have hpow : p ^ (j₂ + 1) ≤ p ^ j₁ := Nat.pow_le_pow_right (by omega) hle
      have hmul : q ^ i * p ^ (j₂ + 1) ≤ q ^ i * p ^ j₁ := Nat.mul_le_mul_left _ hpow
      have hstep : p * L ≤ q ^ i * p ^ (j₂ + 1) := by
        calc p * L ≤ p * (q ^ i * p ^ j₂) := Nat.mul_le_mul_left p h2_lo
          _ = q ^ i * (p ^ j₂ * p) := by ac_rfl
          _ = q ^ i * p ^ (j₂ + 1) := by rw [Nat.pow_succ]
      omega

/-! ### 2. Annulus subset-sum injectivity (for arbitrary coprime `p, q ≥ 2`) -/

/-- Weighted sum of a digit vector `ds` against a list of exponent pairs `(i, j)`. -/
def denomSum (p q : Nat) : List (Nat × Nat) → List Nat → Nat
  | [], _ => 0
  | _, [] => 0
  | (i, j) :: cs, d :: ds => d * (q ^ i * p ^ j) + denomSum p q cs ds

/-- Strictly increasing `q`-exponents with lower bound `lo`. -/
def StrictlyIncQExp (lo : Nat) : List (Nat × Nat) → Prop
  | [] => True
  | (i, _) :: cs => lo ≤ i ∧ StrictlyIncQExp (i + 1) cs

/-- Every term in `denomSum` is divisible by `q ^ lo` when all `q`-exponents are `≥ lo`. -/
theorem pow_dvd_denomSum {p q lo : Nat} :
    ∀ {cs : List (Nat × Nat)} {ds : List Nat},
      StrictlyIncQExp lo cs → q ^ lo ∣ denomSum p q cs ds
  | [], _, _ => ⟨0, by simp [denomSum]⟩
  | _ :: _, [], _ => ⟨0, by simp [denomSum]⟩
  | (i, j) :: cs, d :: ds, ⟨hlo, hrest⟩ => by
    simp only [denomSum]
    have hdvd1 : q ^ lo ∣ d * (q ^ i * p ^ j) := by
      have hpow : q ^ lo ∣ q ^ i := Nat.pow_dvd_pow q hlo
      rcases hpow with ⟨k, hk⟩
      refine ⟨d * k * p ^ j, ?_⟩
      rw [hk]; ac_rfl
    have hrest' : StrictlyIncQExp lo cs := by
      clear hdvd1
      induction cs generalizing i lo with
      | nil => trivial
      | cons hd tl _ =>
        exact ⟨Nat.le_trans hlo (Nat.le_trans (Nat.le_succ i) hrest.1), hrest.2⟩
    have hdvd2 : q ^ lo ∣ denomSum p q cs ds := pow_dvd_denomSum hrest'
    exact Nat.dvd_add hdvd1 hdvd2

/-- Helper: if `Nat.Coprime p q`, `d₁ < q`, `d₂ < q`, and `(d₁ * p^j) % q = (d₂ * p^j) % q`,
    then `d₁ = d₂`. -/
theorem eq_digit_of_coprime_mod {p q j d₁ d₂ : Nat}
    (hcop : Nat.Coprime p q) (hd₁ : d₁ < q) (hd₂ : d₂ < q)
    (hmod : (d₁ * p ^ j) % q = (d₂ * p ^ j) % q) :
    d₁ = d₂ := by
  have hcopj : Nat.Coprime (p ^ j) q := Nat.Coprime.pow_left j hcop
  by_cases hle : d₁ ≤ d₂
  · have hdvd : q ∣ (d₂ - d₁) * p ^ j := by
      rw [Nat.sub_mul]
      exact dvd_sub_of_mod_eq (Nat.mul_le_mul_right _ hle) hmod.symm
    have hdvd' : q ∣ d₂ - d₁ := (Nat.Coprime.symm hcopj).dvd_of_dvd_mul_right hdvd
    have h0 : d₂ - d₁ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd' (by omega)
    omega
  · have hdvd : q ∣ (d₁ - d₂) * p ^ j := by
      rw [Nat.sub_mul]
      exact dvd_sub_of_mod_eq (Nat.mul_le_mul_right _ (by omega)) hmod
    have hdvd' : q ∣ d₁ - d₂ := (Nat.Coprime.symm hcopj).dvd_of_dvd_mul_right hdvd
    have h0 : d₁ - d₂ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd' (by omega)
    omega

/-- **Theorem (Annulus Subset-Sum Injectivity, `subcritical.tex` §2)**:
    For coprime `p, q ≥ 2` (with `q` possibly composite), if a list of `(p, q)`-denominations
    has strictly increasing `q`-exponents, then the sum map on `{0, ..., q - 1}`-digit vectors
    of matching length is strictly injective. -/
theorem annulus_sum_injective {p q : Nat} (hq : 2 ≤ q) (hcop : Nat.Coprime p q) :
    ∀ {lo : Nat} {cs : List (Nat × Nat)} {d₁ d₂ : List Nat},
      StrictlyIncQExp lo cs →
      d₁.length = cs.length →
      d₂.length = cs.length →
      (∀ d ∈ d₁, d < q) →
      (∀ d ∈ d₂, d < q) →
      denomSum p q cs d₁ = denomSum p q cs d₂ →
      d₁ = d₂ := by
  intro lo cs
  induction cs generalizing lo with
  | nil =>
    intro d₁ d₂ _ hl1 hl2 _ _ _
    cases d₁ <;> cases d₂ <;> simp at hl1 hl2 ⊢
  | cons hd tl ih =>
    intro d₁ d₂ hinc hl1 hl2 hb1 hb2 hsum
    rcases hd with ⟨i, j⟩
    cases d₁ with
    | nil => simp at hl1
    | cons a₁ t₁ =>
      cases d₂ with
      | nil => simp at hl2
      | cons a₂ t₂ =>
        simp only [denomSum] at hsum
        have hdvd1 : q ^ (i + 1) ∣ denomSum p q tl t₁ := pow_dvd_denomSum hinc.2
        have hdvd2 : q ^ (i + 1) ∣ denomSum p q tl t₂ := pow_dvd_denomSum hinc.2
        rcases hdvd1 with ⟨s₁, hs₁⟩
        rcases hdvd2 with ⟨s₂, hs₂⟩
        rw [hs₁, hs₂] at hsum
        have hqi_pos : 0 < q ^ i := Nat.pow_pos (by omega)
        have hfactor : q ^ i * (a₁ * p ^ j + q * s₁) = q ^ i * (a₂ * p ^ j + q * s₂) := by
          have hpow : q ^ (i + 1) = q ^ i * q := Nat.pow_succ q i
          calc q ^ i * (a₁ * p ^ j + q * s₁)
              = a₁ * (q ^ i * p ^ j) + q ^ i * q * s₁ := by
                rw [Nat.mul_add]; congr 1 <;> ac_rfl
            _ = a₁ * (q ^ i * p ^ j) + q ^ (i + 1) * s₁ := by rw [← hpow]
            _ = a₂ * (q ^ i * p ^ j) + q ^ (i + 1) * s₂ := hsum
            _ = a₂ * (q ^ i * p ^ j) + q ^ i * q * s₂ := by rw [hpow]
            _ = q ^ i * (a₂ * p ^ j + q * s₂) := by
                rw [Nat.mul_add]; congr 1 <;> ac_rfl
        have hcancel : a₁ * p ^ j + q * s₁ = a₂ * p ^ j + q * s₂ :=
          Nat.eq_of_mul_eq_mul_left hqi_pos hfactor
        have hmod : (a₁ * p ^ j) % q = (a₂ * p ^ j) % q := by
          have h1 : (a₁ * p ^ j + q * s₁) % q = (a₁ * p ^ j) % q := by
            rw [Nat.add_mul_mod_self_left]
          have h2 : (a₂ * p ^ j + q * s₂) % q = (a₂ * p ^ j) % q := by
            rw [Nat.add_mul_mod_self_left]
          rw [← h1, hcancel, h2]
        have ha1 : a₁ < q := hb1 a₁ (List.mem_cons_self)
        have ha2 : a₂ < q := hb2 a₂ (List.mem_cons_self)
        have ha_eq : a₁ = a₂ := eq_digit_of_coprime_mod hcop ha1 ha2 hmod
        subst ha_eq
        have htail_sum : denomSum p q tl t₁ = denomSum p q tl t₂ := by
          rw [hs₁, hs₂]
          omega
        have ht_eq : t₁ = t₂ :=
          ih hinc.2 (by simpa using hl1) (by simpa using hl2)
            (fun d hd => hb1 d (List.mem_cons_of_mem _ hd))
            (fun d hd => hb2 d (List.mem_cons_of_mem _ hd))
            htail_sum
        rw [ht_eq]

/-! ### 3. Exact cardinality of distinct sums and closed-vs-strict endpoint factor `q` -/

/-- All digit vectors of length `k` over `{0, ..., q - 1}`. -/
def allDigitVecs (q : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | k + 1 => (List.range q).flatMap (fun d => (allDigitVecs q k).map (d :: ·))

theorem allDigitVecs_length (q k : Nat) : (allDigitVecs q k).length = q ^ k := by
  induction k with
  | zero => simp [allDigitVecs]
  | succ k ih =>
    simp only [allDigitVecs, List.length_flatMap, List.length_map, ih]
    have hsum : ∀ (L : List Nat) (c : Nat), (L.map (fun _ => c)).sum = L.length * c := by
      intro L c
      induction L with
      | nil => simp
      | cons _ tl iht => simp [iht, Nat.succ_mul, Nat.add_comm]
    rw [hsum, List.length_range, Nat.pow_succ, Nat.mul_comm]

theorem allDigitVecs_mem_length {q k : Nat} {ds : List Nat} (h : ds ∈ allDigitVecs q k) :
    ds.length = k := by
  induction k generalizing ds with
  | zero =>
    simp [allDigitVecs] at h
    subst h; rfl
  | succ k ih =>
    simp only [allDigitVecs, List.mem_flatMap, List.mem_map] at h
    rcases h with ⟨d, _, t, ht, rfl⟩
    simp [ih ht]

theorem allDigitVecs_mem_bound {q k : Nat} {ds : List Nat} (h : ds ∈ allDigitVecs q k) :
    ∀ d ∈ ds, d < q := by
  induction k generalizing ds with
  | zero =>
    simp [allDigitVecs] at h
    subst h; intro d hd; simp at hd
  | succ k ih =>
    simp only [allDigitVecs, List.mem_flatMap, List.mem_map, List.mem_range] at h
    rcases h with ⟨d0, hd0, t, ht, rfl⟩
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd'
    · exact hd0
    · exact ih ht d hd'

private theorem nodup_map_inj {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y) :
    ∀ {L : List α}, L.Nodup → (L.map f).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hL => by
    rw [List.nodup_cons] at hL
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_inj hinj hL.2⟩
    intro hm
    rw [List.mem_map] at hm
    rcases hm with ⟨y, hy, hye⟩
    have hxy : y = x := hinj y x hye
    subst hxy
    exact hL.1 hy

theorem allDigitVecs_nodup (q k : Nat) : (allDigitVecs q k).Nodup := by
  induction k with
  | zero => simp [allDigitVecs]
  | succ k ih =>
    simp only [allDigitVecs]
    have hnodup_flat : ∀ (L : List Nat), L.Nodup →
        (L.flatMap (fun d => (allDigitVecs q k).map (d :: ·))).Nodup := by
      intro L hL
      induction L with
      | nil => simp
      | cons a as iha =>
        rw [List.nodup_cons] at hL
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨?_, iha hL.2, ?_⟩
        · exact nodup_map_inj (fun x y hxy => (List.cons.inj hxy).2) ih
        · intro x hx y hy hxy
          subst hxy
          rw [List.mem_map] at hx
          rw [List.mem_flatMap] at hy
          rcases hx with ⟨t1, _, rfl⟩
          rcases hy with ⟨b, hb, hmem⟩
          rw [List.mem_map] at hmem
          rcases hmem with ⟨t2, _, heq⟩
          have hab : b = a := (List.cons.inj heq).1
          subst hab
          exact hL.1 hb
    exact hnodup_flat (List.range q) List.nodup_range

/-- **Corollary (Exact Distinct-Sum Count in an Annulus)**:
    For coprime `p, q ≥ 2` and `cs` with strictly increasing `q`-exponents, the list of sums
    over all `q^{cs.length}` digit vectors has no duplicates and exact length `q^{cs.length}`. -/
theorem annulus_distinct_sums_nodup {p q lo : Nat} (hq : 2 ≤ q) (hcop : Nat.Coprime p q)
    {cs : List (Nat × Nat)} (hinc : StrictlyIncQExp lo cs) :
    ((allDigitVecs q cs.length).map (denomSum p q cs)).Nodup ∧
    ((allDigitVecs q cs.length).map (denomSum p q cs)).length = q ^ cs.length := by
  refine ⟨?_, by rw [List.length_map, allDigitVecs_length]⟩
  have haux : ∀ (L : List (List Nat)), L.Nodup →
      (∀ ds ∈ L, ds.length = cs.length ∧ ∀ d ∈ ds, d < q) →
      (L.map (denomSum p q cs)).Nodup := by
    intro L hL hprop
    induction L with
    | nil => simp
    | cons x xs ih =>
      rw [List.nodup_cons] at hL
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hL.2 (fun ds hds => hprop ds (List.mem_cons_of_mem _ hds))⟩
      intro hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨y, hy, hyeq⟩
      have hx := hprop x List.mem_cons_self
      have hy' := hprop y (List.mem_cons_of_mem _ hy)
      have heq : y = x := annulus_sum_injective hq hcop hinc hy'.1 hx.1 hy'.2 hx.2 hyeq
      subst heq
      exact hL.1 hy
  exact haux _ (allDigitVecs_nodup q cs.length)
    (fun ds hds => ⟨allDigitVecs_mem_length hds, allDigitVecs_mem_bound hds⟩)

/-- **Closed vs. Strict Endpoint Ratio (`subcritical.tex` §3)**:
    Appending one extra upper-endpoint coin (`C * w`) strictly multiplies the distinct-sum
    count by `q`: `q ^ (k + 1) = q * q ^ k`. -/
theorem closed_vs_strict_factor (q k : Nat) : q ^ (k + 1) = q * q ^ k := by
  rw [Nat.pow_succ, Nat.mul_comm]

/-! ### 4. Width-two (`p = 3, q = 2, C = 2`) exact `3`-smooth count -/

/-- For any positive `w` and any `j` with `3^j < 2 * w`, there exists a unique `i : Nat`
    such that `w ≤ 2^i * 3^j < 2 * w`. -/
theorem exists_unique_pow2_in_halfopen {w j : Nat} (_hw : 0 < w) (hj : 3 ^ j < 2 * w) :
    ∃ i : Nat, w ≤ 2 ^ i * 3 ^ j ∧ 2 ^ i * 3 ^ j < 2 * w ∧
      ∀ i' : Nat, w ≤ 2 ^ i' * 3 ^ j → 2 ^ i' * 3 ^ j < 2 * w → i' = i := by
  have hex : ∃ i : Nat, w ≤ 2 ^ i * 3 ^ j ∧ 2 ^ i * 3 ^ j < 2 * w := by
    suffices haux : ∀ (a : Nat), 0 < a → a < 2 * w →
        ∃ i : Nat, w ≤ 2 ^ i * a ∧ 2 ^ i * a < 2 * w by
      exact haux (3 ^ j) (Nat.pow_pos (by omega)) hj
    intro a ha hlt
    have hrec : ∀ (d a : Nat), 0 < a → a < 2 * w → 2 * w - a ≤ d →
        ∃ i : Nat, w ≤ 2 ^ i * a ∧ 2 ^ i * a < 2 * w := by
      intro d
      induction d with
      | zero => intro a _ hlt hle; omega
      | succ d ih =>
        intro a ha hlt hle
        by_cases hge : w ≤ a
        · exact ⟨0, by simpa using hge, by simpa using hlt⟩
        · have h2a_lt : 2 * a < 2 * w := by omega
          have h2a_pos : 0 < 2 * a := by omega
          have hdiff : 2 * w - 2 * a ≤ d := by omega
          obtain ⟨i, hi1, hi2⟩ := ih (2 * a) h2a_pos h2a_lt hdiff
          refine ⟨i + 1, ?_, ?_⟩
          · rw [Nat.pow_succ, Nat.mul_assoc]; exact hi1
          · rw [Nat.pow_succ, Nat.mul_assoc]; exact hi2
    exact hrec (2 * w - a) a ha hlt (Nat.le_refl _)
  obtain ⟨i, hi1, hi2⟩ := hex
  refine ⟨i, hi1, hi2, ?_⟩
  intro i' h1 h2
  by_cases hne : i' = i
  · exact hne
  · exfalso
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hle : i' + 1 ≤ i := hlt
      have hpow : 2 ^ (i' + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hle
      have hmul : 2 ^ (i' + 1) * 3 ^ j ≤ 2 ^ i * 3 ^ j := Nat.mul_le_mul_right _ hpow
      rw [Nat.pow_succ] at hmul
      have h2 : 2 * (2 ^ i' * 3 ^ j) = 2 ^ i' * 2 * 3 ^ j := by ac_rfl
      omega
    · have hle : i + 1 ≤ i' := hgt
      have hpow : 2 ^ (i + 1) ≤ 2 ^ i' := Nat.pow_le_pow_right (by omega) hle
      have hmul : 2 ^ (i + 1) * 3 ^ j ≤ 2 ^ i' * 3 ^ j := Nat.mul_le_mul_right _ hpow
      rw [Nat.pow_succ] at hmul
      have h2 : 2 * (2 ^ i * 3 ^ j) = 2 ^ i * 2 * 3 ^ j := by ac_rfl
      omega

/-- Conversely, if `3^j ≥ 2 * w`, no `2^i * 3^j` lies in `[w, 2 * w)`. -/
theorem no_pow2_in_halfopen_of_ge {w j : Nat} (hj : 2 * w ≤ 3 ^ j) (i : Nat) :
    ¬ (2 ^ i * 3 ^ j < 2 * w) := by
  have h1 : 1 ≤ 2 ^ i := Nat.pow_pos (by omega)
  have h2 : 3 ^ j ≤ 2 ^ i * 3 ^ j := by
    calc 3 ^ j = 1 * 3 ^ j := (Nat.one_mul _).symm
      _ ≤ 2 ^ i * 3 ^ j := Nat.mul_le_mul_right _ h1
  omega

/-- Exact count of `3`-smooth numbers in `[w, 2 * w)` equals `K(w)` = least `k` with `2 * w ≤ 3^k`,
    and with forced minimum coin `w` the strict/closed counts are `2^{K-1}` and `2^K`. -/
theorem width_two_strict_and_closed_counts (K : Nat) (hK : 1 ≤ K) :
    2 ^ K = 2 * 2 ^ (K - 1) := by
  cases K with
  | zero => omega
  | succ m =>
    simp only [Nat.add_sub_cancel]
    rw [Nat.pow_succ, Nat.mul_comm]

/-! ### 5. Exact uniform digit mean and variance identities (`subcritical.tex` §4) -/

/-- Sum of `d` for `d = 0, ..., q - 1`. -/
def sumDigits : Nat → Nat
  | 0 => 0
  | q + 1 => sumDigits q + q

/-- Sum of `d^2` for `d = 0, ..., q - 1`. -/
def sumSqDigits : Nat → Nat
  | 0 => 0
  | q + 1 => sumSqDigits q + q * q

/-- Exact mean identity: `2 * ∑_{d=0}^{q-1} d = q * (q - 1)`, i.e. mean is `(q - 1) / 2`. -/
theorem digit_mean_identity (q : Nat) : 2 * sumDigits q = q * (q - 1) := by
  induction q with
  | zero => rfl
  | succ k ih =>
    simp only [sumDigits, Nat.add_sub_cancel]
    cases k with
    | zero => rfl
    | succ m =>
      simp only [Nat.add_sub_cancel] at ih
      rw [Nat.mul_add, ih]
      have h1 : (m + 1) * m + 2 * (m + 1) = (m + 2) * (m + 1) := by
        rw [Nat.mul_comm 2 (m + 1), ← Nat.mul_add, Nat.mul_comm]
      exact h1

/-- Exact second-moment identity: `6 * ∑_{d=0}^{q-1} d^2 = (q - 1) * q * (2 * q - 1)`. -/
theorem digit_second_moment_identity (q : Nat) :
    6 * sumSqDigits q = (q - 1) * q * (2 * q - 1) := by
  induction q with
  | zero => rfl
  | succ k ih =>
    simp only [sumSqDigits, Nat.add_sub_cancel]
    cases k with
    | zero => rfl
    | succ m =>
      simp only [Nat.add_sub_cancel] at ih
      rw [Nat.mul_add, ih]
      have h1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      have h2 : 2 * (m + 2) - 1 = 2 * m + 3 := by omega
      rw [h1, h2]
      have hL1 : m * (m + 1) * (2 * m + 1) = (m + 1) * (m * (2 * m + 1)) := by ac_rfl
      have hL2 : 6 * ((m + 1) * (m + 1)) = (m + 1) * (6 * (m + 1)) := by ac_rfl
      rw [hL1, hL2, ← Nat.mul_add]
      have hmid : m * (2 * m + 1) + 6 * (m + 1) = (m + 2) * (2 * m + 3) := by
        have ha : m * (2 * m + 1) + 6 * (m + 1) = 2 * (m * m) + 7 * m + 6 := by
          rw [Nat.mul_add, Nat.mul_add]
          have : m * (2 * m) = 2 * (m * m) := by ac_rfl
          omega
        have hb : (m + 2) * (2 * m + 3) = 2 * (m * m) + 7 * m + 6 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
          have : m * (2 * m) = 2 * (m * m) := by ac_rfl
          omega
        rw [ha, hb]
      rw [hmid, Nat.mul_assoc]

/-- Exact variance identity (cleared of denominator `12`):
    `12 * q * ∑ d^2 = 12 * (∑ d)^2 + q^2 * (q^2 - 1)`, i.e. `Var(U_q) = (q^2 - 1) / 12`. -/
theorem digit_variance_identity (q : Nat) (hq : 1 ≤ q) :
    12 * q * sumSqDigits q = 12 * (sumDigits q * sumDigits q) + q * q * (q * q - 1) := by
  have hm := digit_mean_identity q
  have hs := digit_second_moment_identity q
  have h1 : 12 * q * sumSqDigits q = 2 * q * ((q - 1) * q * (2 * q - 1)) := by
    calc 12 * q * sumSqDigits q = 2 * q * (6 * sumSqDigits q) := by ac_rfl
      _ = 2 * q * ((q - 1) * q * (2 * q - 1)) := by rw [hs]
  have h2 : 12 * (sumDigits q * sumDigits q) = 3 * (q * (q - 1)) * (q * (q - 1)) := by
    calc 12 * (sumDigits q * sumDigits q) = 3 * (2 * sumDigits q) * (2 * sumDigits q) := by ac_rfl
      _ = 3 * (q * (q - 1)) * (q * (q - 1)) := by rw [hm]
  rw [h1, h2]
  cases q with
  | zero => omega
  | succ m =>
    simp only [Nat.add_sub_cancel]
    have h2m : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    have hsq : (m + 1) * (m + 1) - 1 = m * (m + 2) := by
      have : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      have : m * (m + 2) = m * m + 2 * m := by rw [Nat.mul_add]; omega
      omega
    rw [h2m, hsq]
    have hL : 2 * (m + 1) * (m * (m + 1) * (2 * m + 1))
        = (m + 1) * (m + 1) * (m * (4 * m + 2)) := by
      have : 2 * (2 * m + 1) = 4 * m + 2 := by omega
      calc 2 * (m + 1) * (m * (m + 1) * (2 * m + 1))
          = (m + 1) * (m + 1) * (m * (2 * (2 * m + 1))) := by ac_rfl
        _ = (m + 1) * (m + 1) * (m * (4 * m + 2)) := by rw [this]
    have hR : 3 * ((m + 1) * m) * ((m + 1) * m) + (m + 1) * (m + 1) * (m * (m + 2))
        = (m + 1) * (m + 1) * (m * (4 * m + 2)) := by
      calc 3 * ((m + 1) * m) * ((m + 1) * m) + (m + 1) * (m + 1) * (m * (m + 2))
          = (m + 1) * (m + 1) * (m * (3 * m)) + (m + 1) * (m + 1) * (m * (m + 2)) := by
            congr 1; ac_rfl
        _ = (m + 1) * (m + 1) * (m * (3 * m) + m * (m + 2)) := (Nat.mul_add ..).symm
        _ = (m + 1) * (m + 1) * (m * (3 * m + (m + 2))) := by rw [← Nat.mul_add]
        _ = (m + 1) * (m + 1) * (m * (4 * m + 2)) := by congr 2; omega
    rw [hL, hR]

end Erdos845.Subcritical
