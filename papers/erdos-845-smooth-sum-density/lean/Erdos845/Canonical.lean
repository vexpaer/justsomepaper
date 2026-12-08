import Erdos845.Basic

/-!
# Erdős Problem #845: Canonical Least Representatives (Section 2)

For coprime `p, q ≥ 2` and an integer cutoff `x ≥ 1`, this module constructs the canonical
row ladders `L_j = p^j * s_j`, the carry ratios `r_j = s_{j-1} / s_j`, the unique canonical
digits `c_j < r_j` (`1 ≤ j ≤ J`), and the canonical least representative `m_x(r)`.

Main results (Section 2 of the paper):
- `canonicalRep_valid`: `m_x(r)` is realized by a valid `(p, q)`-representation with all
  terms `≥ x` and `≤ p * (x - 1)` (hence `< p * x`).
- `canonicalVal_le_of_comb`: minimality of `m_x(r)` among ALL non-negative combinations of
  `(p, q)`-denominations `≥ x` congruent to `r (mod s_0)`.
- `exists_pqRep_ge_iff`: `n` admits a valid `(p, q)`-representation with all terms `≥ x`
  if and only if `m_x(n) ≤ n`.
- `maxLeastTerm`: existence and characterization of the greatest possible least term
  `M_{p,q}(n)` for every `n ≥ 1`.
-/

namespace Erdos845

/-! ### Uniqueness of `(i, j)` in `q^i * p^j` for coprime `p, q ≥ 2` -/

theorem pq_denom_unique {p q i₁ j₁ i₂ j₂ : Nat}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hcop : Nat.Coprime p q)
    (heq : q ^ i₁ * p ^ j₁ = q ^ i₂ * p ^ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hi : i₁ = i₂ := by
    apply Classical.byContradiction
    intro hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : q ^ i₂ = q ^ i₁ * q ^ (i₂ - i₁) := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [hpow, Nat.mul_assoc] at heq
      have hcancel : p ^ j₁ = q ^ (i₂ - i₁) * p ^ j₂ :=
        Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega)) heq
      have hdvd : q ∣ p ^ j₁ := by
        have hpos : 1 ≤ i₂ - i₁ := by omega
        have hq1 : q ∣ q ^ (i₂ - i₁) := by
          have : i₂ - i₁ = (i₂ - i₁ - 1) + 1 := by omega
          rw [this, Nat.pow_succ]; exact ⟨q ^ (i₂ - i₁ - 1), by rw [Nat.mul_comm]⟩
        rw [hcancel]; exact Nat.dvd_mul_right_of_dvd hq1 _
      have hcop' : Nat.Coprime q (p ^ j₁) := (Nat.Coprime.symm hcop).pow_right j₁
      have h1 : q ∣ 1 := by
        have := Nat.dvd_gcd (Nat.dvd_refl q) hdvd
        rwa [hcop'.gcd_eq_one] at this
      have := Nat.le_of_dvd (by omega) h1
      omega
    · have hpow : q ^ i₁ = q ^ i₂ * q ^ (i₁ - i₂) := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [hpow, Nat.mul_assoc] at heq
      have hcancel : q ^ (i₁ - i₂) * p ^ j₁ = p ^ j₂ :=
        Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega)) heq
      have hdvd : q ∣ p ^ j₂ := by
        have hq1 : q ∣ q ^ (i₁ - i₂) := by
          have : i₁ - i₂ = (i₁ - i₂ - 1) + 1 := by omega
          rw [this, Nat.pow_succ]; exact ⟨q ^ (i₁ - i₂ - 1), by rw [Nat.mul_comm]⟩
        rw [← hcancel]; exact Nat.dvd_mul_right_of_dvd hq1 _
      have hcop' : Nat.Coprime q (p ^ j₂) := (Nat.Coprime.symm hcop).pow_right j₂
      have h1 : q ∣ 1 := by
        have := Nat.dvd_gcd (Nat.dvd_refl q) hdvd
        rwa [hcop'.gcd_eq_one] at this
      have := Nat.le_of_dvd (by omega) h1
      omega
  subst hi
  have hp_eq : p ^ j₁ = p ^ j₂ := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega)) heq
  have hj : j₁ = j₂ := by
    apply Classical.byContradiction
    intro hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact Nat.ne_of_lt (pow_strictMono hp hlt) hp_eq
    · exact Nat.ne_of_gt (pow_strictMono hp hgt) hp_eq
  exact ⟨rfl, hj⟩

/-! ### Row parameters `J`, `e_j`, `s_j`, `L_j`, `r_j` -/

/-- Highest `p`-exponent `J` needed for cutoff `x`: least `J` with `p^J ≥ x`. -/
def topRow (p x : Nat) : Nat := ceilLog p x

/-- Exponent `e_j` of `q` in row `j`: least `e` with `p^j * q^e ≥ x`. -/
def rowExp (p q x j : Nat) : Nat := ceilLog q ((x + p ^ j - 1) / p ^ j)

/-- Scale `s_j = q^{e_j}`. -/
def rowS (p q x j : Nat) : Nat := q ^ rowExp p q x j

/-- Least denomination `L_j = p^j * s_j` in row `j`. -/
def rowL (p q x j : Nat) : Nat := p ^ j * rowS p q x j

/-- Carry ratio `r_j = s_{j-1} / s_j = q^{e_{j-1} - e_j}` for `j ≥ 1`. -/
def rowR (p q x j : Nat) : Nat := q ^ (rowExp p q x (j - 1) - rowExp p q x j)

theorem rowS_pos {p q x j : Nat} (hq : 2 ≤ q) : 0 < rowS p q x j :=
  Nat.pow_pos (by omega)

theorem rowL_ge_cutoff {p q x j : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    x ≤ rowL p q x j := by
  unfold rowL rowS rowExp
  have hpj : 0 < p ^ j := Nat.pow_pos (by omega)
  have hceil := le_pow_ceilLog hq ((x + p ^ j - 1) / p ^ j)
  have h1 : x ≤ p ^ j * ((x + p ^ j - 1) / p ^ j) := by
    have hdiv := Nat.div_add_mod (x + p ^ j - 1) (p ^ j)
    have hmod := Nat.mod_lt (x + p ^ j - 1) hpj
    omega
  exact Nat.le_trans h1 (Nat.mul_le_mul_left (p ^ j) hceil)

theorem rowExp_le_of_le {p q x j k : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q) (h : x ≤ p ^ j * q ^ k) :
    rowExp p q x j ≤ k := by
  unfold rowExp
  apply ceilLog_le_of_le_pow hq
  have hpj : 0 < p ^ j := Nat.pow_pos (by omega)
  have h1 : x + p ^ j - 1 < p ^ j * (q ^ k + 1) := by
    rw [Nat.mul_add, Nat.mul_one]; omega
  have hlt : (x + p ^ j - 1) / p ^ j < q ^ k + 1 := by
    rw [Nat.div_lt_iff_lt_mul hpj, Nat.mul_comm]; exact h1
  omega

theorem rowExp_eq_zero_of_ge_top {p q x j : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hj : topRow p x ≤ j) : rowExp p q x j = 0 := by
  have h1 : x ≤ p ^ j * q ^ 0 := by
    rw [Nat.pow_zero, Nat.mul_one]
    exact Nat.le_trans (le_pow_ceilLog hp x) (Nat.pow_le_pow_right (by omega) hj)
  have hle := rowExp_le_of_le hp hq h1
  omega

theorem rowS_top {p q x : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    rowS p q x (topRow p x) = 1 := by
  unfold rowS
  rw [rowExp_eq_zero_of_ge_top hp hq (Nat.le_refl _), Nat.pow_zero]

theorem rowL_top {p q x : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    rowL p q x (topRow p x) = p ^ topRow p x := by
  unfold rowL
  rw [rowS_top hp hq, Nat.mul_one]

theorem rowExp_antitone {p q x j₁ j₂ : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q) (h : j₁ ≤ j₂) :
    rowExp p q x j₂ ≤ rowExp p q x j₁ := by
  apply rowExp_le_of_le hp hq
  have h1 := rowL_ge_cutoff (p := p) (q := q) (x := x) (j := j₁) hp hq
  unfold rowL rowS at h1
  exact Nat.le_trans h1 (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) h))

theorem rowR_mul_rowS {p q x j : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q) (hj : 1 ≤ j) :
    rowR p q x j * rowS p q x j = rowS p q x (j - 1) := by
  unfold rowR rowS
  rw [← Nat.pow_add]
  have hle : rowExp p q x j ≤ rowExp p q x (j - 1) := rowExp_antitone hp hq (by omega)
  congr 1; omega

theorem rowR_mul_rowL {p q x j : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q) (hj : 1 ≤ j) :
    rowR p q x j * rowL p q x j = p * rowL p q x (j - 1) := by
  unfold rowL
  have hpow : p ^ j = p * p ^ (j - 1) := by
    have : j = (j - 1) + 1 := by omega
    conv => lhs; rw [this, Nat.pow_succ, Nat.mul_comm]
  calc rowR p q x j * (p ^ j * rowS p q x j)
      = p ^ j * (rowR p q x j * rowS p q x j) := by
        rw [Nat.mul_left_comm]
    _ = p ^ j * rowS p q x (j - 1) := by rw [rowR_mul_rowS hp hq hj]
    _ = p * (p ^ (j - 1) * rowS p q x (j - 1)) := by rw [hpow, Nat.mul_assoc]

theorem rowS_dvd_rowS {p q x j₁ j₂ : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q) (h : j₁ ≤ j₂) :
    rowS p q x j₂ ∣ rowS p q x j₁ := by
  unfold rowS
  have hle : rowExp p q x j₂ ≤ rowExp p q x j₁ := rowExp_antitone hp hq h
  refine ⟨q ^ (rowExp p q x j₁ - rowExp p q x j₂), ?_⟩
  rw [← Nat.pow_add]; congr 1; omega

/-- Strict upper bound for `j < J`: `p^j * q^{e_j - 1} < x`, hence `L_j < q * x`. -/
theorem rowExp_pos_of_lt_top {p q x j : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hj : j < topRow p x) : 1 ≤ rowExp p q x j := by
  have hx1 : 1 < x := by
    apply Classical.byContradiction
    intro hle
    have h0 : topRow p x = 0 := by unfold topRow ceilLog; simp [hp, show x ≤ 1 by omega]
    omega
  have hpj_lt : p ^ j < x := by
    have h1 : j ≤ topRow p x - 1 := by omega
    exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) h1)
      (pow_ceilLog_pred_lt hp x hx1)
  have hq_gt : 1 < (x + p ^ j - 1) / p ^ j := by
    have hpj : 0 < p ^ j := Nat.pow_pos (by omega)
    have hle : 2 * p ^ j ≤ x + p ^ j - 1 := by omega
    have hdiv := Nat.div_le_div_right (c := p ^ j) hle
    rw [Nat.mul_div_cancel _ hpj] at hdiv
    omega
  unfold rowExp ceilLog
  simp only [hq, ↓reduceDIte, show ¬ ((x + p ^ j - 1) / p ^ j ≤ 1) by omega, ↓reduceDIte]
  omega

theorem row_pred_lt_cutoff {p q x j : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hj : j < topRow p x) : p ^ j * q ^ (rowExp p q x j - 1) < x := by
  have hx1 : 1 < x := by
    apply Classical.byContradiction
    intro hle
    have h0 : topRow p x = 0 := by unfold topRow ceilLog; simp [hp, show x ≤ 1 by omega]
    omega
  have hpj_lt : p ^ j < x := by
    have h1 : j ≤ topRow p x - 1 := by omega
    exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) h1)
      (pow_ceilLog_pred_lt hp x hx1)
  have hpj : 0 < p ^ j := Nat.pow_pos (by omega)
  have ha_gt : 1 < (x + p ^ j - 1) / p ^ j := by
    have hle : 2 * p ^ j ≤ x + p ^ j - 1 := by omega
    have hdiv := Nat.div_le_div_right (c := p ^ j) hle
    rw [Nat.mul_div_cancel _ hpj] at hdiv
    omega
  have hpred : q ^ (rowExp p q x j - 1) < (x + p ^ j - 1) / p ^ j :=
    pow_ceilLog_pred_lt hq ((x + p ^ j - 1) / p ^ j) ha_gt
  have hle1 : q ^ (rowExp p q x j - 1) + 1 ≤ (x + p ^ j - 1) / p ^ j := hpred
  have hmul : p ^ j * (q ^ (rowExp p q x j - 1) + 1) ≤ p ^ j * ((x + p ^ j - 1) / p ^ j) :=
    Nat.mul_le_mul_left (p ^ j) hle1
  have hdiv_le : p ^ j * ((x + p ^ j - 1) / p ^ j) ≤ x + p ^ j - 1 :=
    Nat.mul_div_le (x + p ^ j - 1) (p ^ j)
  rw [Nat.mul_add, Nat.mul_one] at hmul
  omega

theorem rowL_lt_mul_cutoff {p q x j : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hj : j < topRow p x) : rowL p q x j < q * x := by
  have hepos := rowExp_pos_of_lt_top hp hq hj
  have hpred := row_pred_lt_cutoff hp hq hj
  unfold rowL rowS
  have hpow : q ^ rowExp p q x j = q * q ^ (rowExp p q x j - 1) := by
    have : rowExp p q x j = (rowExp p q x j - 1) + 1 := by omega
    conv => lhs; rw [this, Nat.pow_succ, Nat.mul_comm]
  rw [hpow, Nat.mul_left_comm]
  exact Nat.mul_lt_mul_of_pos_left hpred (by omega)

/-! ### Row representations (`p^j * q^i` with `i ≥ e_j`) -/

/-- Represent `c * L_j` as a list of `(p, q)`-denominations in row `j` via base-`q` expansion. -/
def rowRep (p q x j c : Nat) (hq : 2 ≤ q) : List Nat :=
  (baseQRep q hq (rowExp p q x j) c).map (fun t => p ^ j * t)

theorem rowRep_sum {p q x j c : Nat} (hq : 2 ≤ q) :
    (rowRep p q x j c hq).sum = c * rowL p q x j := by
  unfold rowRep rowL rowS
  have hmap : ∀ (L : List Nat), (L.map (fun t => p ^ j * t)).sum = p ^ j * L.sum := by
    intro L; induction L with
    | nil => simp
    | cons a as ih => simp [ih, Nat.mul_add]
  rw [hmap, baseQRep_sum, Nat.mul_comm c, Nat.mul_assoc]

theorem rowRep_mem {p q x j c w : Nat} (hq : 2 ≤ q) (hw : w ∈ rowRep p q x j c hq) :
    ∃ i : Nat, rowExp p q x j ≤ i ∧ w = q ^ i * p ^ j := by
  unfold rowRep at hw
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hw
  obtain ⟨i, hi, rfl⟩ := baseQRep_mem q hq c (rowExp p q x j) t ht
  exact ⟨i, hi, Nat.mul_comm _ _⟩

theorem rowRep_ge_cutoff {p q x j c w : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hw : w ∈ rowRep p q x j c hq) : x ≤ w := by
  obtain ⟨i, hi, rfl⟩ := rowRep_mem hq hw
  have h1 := rowL_ge_cutoff (p := p) (q := q) (x := x) (j := j) hp hq
  unfold rowL rowS at h1
  rw [Nat.mul_comm]
  exact Nat.le_trans h1 (Nat.mul_le_mul_left (p ^ j) (Nat.pow_le_pow_right (by omega) hi))

theorem rowRep_count {p q x j c w : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    (rowRep p q x j c hq).count w ≤ q - 1 := by
  unfold rowRep
  have hinj : ∀ a b : Nat, p ^ j * a = p ^ j * b → a = b :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega)) h
  have hcnt : ∀ (L : List Nat), (L.map (fun t => p ^ j * t)).count w ≤ q - 1 →
      (L.map (fun t => p ^ j * t)).count w ≤ q - 1 := fun _ h => h
  by_cases hmem : w ∈ (baseQRep q hq (rowExp p q x j) c).map (fun t => p ^ j * t)
  · obtain ⟨t, _, rfl⟩ := List.mem_map.mp hmem
    have hmap_cnt : ∀ (L : List Nat), (L.map (fun u => p ^ j * u)).count (p ^ j * t) = L.count t := by
      intro L; induction L with
      | nil => simp
      | cons a as ih =>
        rw [List.map_cons, List.count_cons, List.count_cons, ih]
        by_cases hat : a = t
        · subst hat; simp
        · have hne : p ^ j * a ≠ p ^ j * t := fun h => hat (hinj a t h)
          simp [beq_false_of_ne hat, beq_false_of_ne hne]
    rw [hmap_cnt]
    exact baseQRep_count q hq c (rowExp p q x j) t
  · rw [List.count_eq_zero.mpr hmem]; omega

/-- If `c < r_j` (`1 ≤ j ≤ J`), every term in `rowRep p q x j c` is `≤ p * (x - 1)` (hence `< p * x`). -/
theorem rowRep_le_of_lt_rowR {p q x j c w : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hj1 : 1 ≤ j) (hj2 : j ≤ topRow p x) (hc : c < rowR p q x j)
    (hw : w ∈ rowRep p q x j c hq) : w ≤ p * (x - 1) := by
  obtain ⟨i, hi, rfl⟩ := rowRep_mem hq hw
  -- `c < q^(e_{j-1} - e_j)`, so every `q^i` in `baseQRep` satisfies `i < e_{j-1}`, hence `i ≤ e_{j-1} - 1`.
  unfold rowRep at hw
  obtain ⟨t, ht, hteq⟩ := List.mem_map.mp hw
  have hlt_t : t < q ^ (rowExp p q x j + (rowExp p q x (j - 1) - rowExp p q x j)) :=
    baseQRep_lt_bound q hq hc t ht
  have hle_exp : rowExp p q x j ≤ rowExp p q x (j - 1) := rowExp_antitone hp hq (by omega)
  have hadd : rowExp p q x j + (rowExp p q x (j - 1) - rowExp p q x j) = rowExp p q x (j - 1) := by omega
  rw [hadd] at hlt_t
  obtain ⟨i', _, rfl⟩ := baseQRep_mem q hq c (rowExp p q x j) t ht
  have hi_eq : i' = i := by
    rw [Nat.mul_comm (q ^ i) (p ^ j)] at hteq
    have hpow : q ^ i' = q ^ i := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega)) hteq
    apply Classical.byContradiction
    intro hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact Nat.ne_of_lt (pow_strictMono hq h) hpow
    · exact Nat.ne_of_gt (pow_strictMono hq h) hpow
  subst hi_eq
  have hi_lt : i' < rowExp p q x (j - 1) := by
    apply Classical.byContradiction
    intro hge
    have := Nat.pow_le_pow_right (n := q) (by omega) (show rowExp p q x (j - 1) ≤ i' by omega)
    omega
  have hi_le : i' ≤ rowExp p q x (j - 1) - 1 := by omega
  have hpred : p ^ (j - 1) * q ^ (rowExp p q x (j - 1) - 1) < x :=
    row_pred_lt_cutoff hp hq (by omega)
  have hpred_le : p ^ (j - 1) * q ^ (rowExp p q x (j - 1) - 1) ≤ x - 1 := by omega
  have hpj : p ^ j = p * p ^ (j - 1) := by
    have : j = (j - 1) + 1 := by omega
    conv => lhs; rw [this, Nat.pow_succ, Nat.mul_comm]
  calc q ^ i' * p ^ j
      = p * (p ^ (j - 1) * q ^ i') := by rw [hpj]; rw [Nat.mul_comm (q ^ i'), Nat.mul_assoc]
    _ ≤ p * (p ^ (j - 1) * q ^ (rowExp p q x (j - 1) - 1)) :=
        Nat.mul_le_mul_left p (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hi_le))
    _ ≤ p * (x - 1) := Nat.mul_le_mul_left p hpred_le

/-! ### Canonical digits `c_j` and canonical least representative `m_x(r)` -/

/-- Canonical digits from row `j` up to `J`: returns the list of `(k, c_k)` for `k = j, j+1, ..., J`
    (wait: we compute top-down from `J` down to `1`!).
    Specifically, `canonicalTail p q x hp hq hcop r j` computes `(sum, list)` for rows `j, j+1, ..., J`
    matching `r (mod s_{j-1})` (for `j ≥ 1`). For convenience, we recurse on `k = J - j`. -/
noncomputable def canonicalDigitsFrom (p q x : Nat) (hp : 2 ≤ p) (hq : 2 ≤ q) (hcop : Nat.Coprime p q)
    (r : Nat) : (k : Nat) → List (Nat × Nat)
  | 0 => []
  | k + 1 =>
    let tail := canonicalDigitsFrom p q x hp hq hcop r k
    let j := topRow p x - k
    -- `tail` covers rows `j+1 .. J` and sums to `≡ r (mod s_j)`
    let partialSum := (tail.map (fun pair => pair.2 * rowL p q x pair.1)).sum
    let s0 := rowS p q x 0
    let sj := rowS p q x j
    let rj := rowR p q x j
    -- Residual modulo s0, divided by sj
    let diffMod := (r % s0 + s0 - partialSum % s0) % s0
    let target := diffMod / sj
    -- Solve `p^j * c ≡ target (mod rj)` with `0 ≤ c < rj`
    let hcop_j : Nat.Coprime (p ^ j) rj := (coprime_pow_left hcop j).pow_right _
    let hrj_pos : 0 < rj := Nat.pow_pos (by omega)
    let c := Classical.choose (exists_unique_mod_mul hrj_pos hcop_j target)
    (j, c) :: tail

/-- Canonical digits `[(1, c_1), (2, c_2), ..., (J, c_J)]` for residue `r`. -/
noncomputable def canonicalDigits (p q x : Nat) (hp : 2 ≤ p) (hq : 2 ≤ q) (hcop : Nat.Coprime p q)
    (r : Nat) : List (Nat × Nat) :=
  canonicalDigitsFrom p q x hp hq hcop r (topRow p x)

/-- Canonical least value `m_x(r) = ∑_{j=1}^J c_j L_j`. -/
noncomputable def canonicalVal (p q x : Nat) (hp : 2 ≤ p) (hq : 2 ≤ q) (hcop : Nat.Coprime p q)
    (r : Nat) : Nat :=
  ((canonicalDigits p q x hp hq hcop r).map (fun pair => pair.2 * rowL p q x pair.1)).sum

/-- Canonical `(p, q)`-representation realizing `m_x(r)`. -/
noncomputable def canonicalRep (p q x : Nat) (hp : 2 ≤ p) (hq : 2 ≤ q) (hcop : Nat.Coprime p q)
    (r : Nat) : List Nat :=
  ((canonicalDigits p q x hp hq hcop r).map (fun pair => rowRep p q x pair.1 pair.2 hq)).flatten

/-- Helper: key invariant of `canonicalDigitsFrom` for `k ≤ topRow p x`. -/
theorem canonicalDigitsFrom_spec (p q x : Nat) (hp : 2 ≤ p) (hq : 2 ≤ q) (hcop : Nat.Coprime p q)
    (r : Nat) : ∀ k ≤ topRow p x,
    let D := canonicalDigitsFrom p q x hp hq hcop r k
    let sumD := (D.map (fun pair => pair.2 * rowL p q x pair.1)).sum
    (∀ pair ∈ D, topRow p x - k < pair.1 ∧ pair.1 ≤ topRow p x ∧ pair.2 < rowR p q x pair.1) ∧
    (D.map Prod.fst).Nodup ∧
    sumD % rowS p q x (topRow p x - k) = r % rowS p q x (topRow p x - k) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [canonicalDigitsFrom, List.map_nil, List.sum_nil, List.not_mem_nil, false_implies,
      implies_true, List.nodup_nil, Nat.sub_zero, rowS_top hp hq, Nat.mod_one, and_self]
  | succ k ih =>
    intro hk
    have hk' : k ≤ topRow p x := by omega
    obtain ⟨hmem_ih, hnd_ih, hmod_ih⟩ := ih hk'
    let tail := canonicalDigitsFrom p q x hp hq hcop r k
    let j := topRow p x - k
    have hj1 : 1 ≤ j := by omega
    have hj_top : j ≤ topRow p x := by omega
    have hj_pred : topRow p x - (k + 1) = j - 1 := by omega
    let partialSum := (tail.map (fun pair => pair.2 * rowL p q x pair.1)).sum
    let s0 := rowS p q x 0
    let sj := rowS p q x j
    let sjp := rowS p q x (j - 1)
    let rj := rowR p q x j
    let diffMod := (r % s0 + s0 - partialSum % s0) % s0
    let target := diffMod / sj
    have hcop_j : Nat.Coprime (p ^ j) rj := (coprime_pow_left hcop j).pow_right _
    have hrj_pos : 0 < rj := Nat.pow_pos (by omega)
    let c := Classical.choose (exists_unique_mod_mul hrj_pos hcop_j target)
    have hc_spec := Classical.choose_spec (exists_unique_mod_mul hrj_pos hcop_j target)
    have hc_lt : c < rj := hc_spec.1
    have hc_mod : (p ^ j * c) % rj = target % rj := hc_spec.2
    refine ⟨?_, ?_, ?_⟩
    · intro pair hpair
      simp only [canonicalDigitsFrom, List.mem_cons] at hpair
      rcases hpair with rfl | hpair
      · exact ⟨by omega, hj_top, hc_lt⟩
      · have := hmem_ih pair hpair
        exact ⟨by omega, this.2.1, this.2.2⟩
    · simp only [canonicalDigitsFrom, List.map_cons, List.nodup_cons]
      refine ⟨?_, hnd_ih⟩
      intro hmem
      obtain ⟨pair, hpair, hfst⟩ := List.mem_map.mp hmem
      have := hmem_ih pair hpair
      omega
    · -- Prove `(c * L_j + partialSum) % s_{j-1} = r % s_{j-1}`
      rw [hj_pred]
      simp only [canonicalDigitsFrom, List.map_cons, List.sum_cons]
      have hsj_dvd_s0 : sj ∣ s0 := rowS_dvd_rowS hp hq (Nat.zero_le j)
      have hsjp_dvd_s0 : sjp ∣ s0 := rowS_dvd_rowS hp hq (Nat.zero_le (j - 1))
      have hsjp_eq : rj * sj = sjp := rowR_mul_rowS hp hq hj1
      have hs0_pos : 0 < s0 := rowS_pos hq
      have hsj_pos : 0 < sj := rowS_pos hq
      -- First: `diffMod % sjp = (r % s0 + s0 - partialSum % s0) % sjp`
      have hdiff_sjp : (partialSum + diffMod) % sjp = r % sjp := by
        have h1 : (partialSum % s0 + diffMod) % s0 = r % s0 := by
          have hr_lt : r % s0 < s0 := Nat.mod_lt r hs0_pos
          have hp_lt : partialSum % s0 < s0 := Nat.mod_lt partialSum hs0_pos
          dsimp only [diffMod]
          rw [Nat.add_mod, Nat.mod_mod (r % s0 + s0 - partialSum % s0), ← Nat.add_mod]
          have heq : partialSum % s0 + (r % s0 + s0 - partialSum % s0) = r % s0 + s0 := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hr_lt]
        have h2 : (partialSum + diffMod) % s0 = r % s0 := by
          rw [Nat.add_mod, ← Nat.mod_mod partialSum s0, ← Nat.add_mod, h1]
        have h3 := congrArg (· % sjp) h2
        rwa [Nat.mod_mod_of_dvd _ hsjp_dvd_s0, Nat.mod_mod_of_dvd _ hsjp_dvd_s0] at h3
      -- Second: `sj ∣ diffMod` because `partialSum % sj = r % sj`
      have hsj_dvd_diff : sj ∣ diffMod := by
        have h1 : (partialSum + diffMod) % sj = r % sj := by
          have hsj_dvd_sjp : sj ∣ sjp := ⟨rj, by rw [Nat.mul_comm, hsjp_eq]⟩
          have := congrArg (· % sj) hdiff_sjp
          rwa [Nat.mod_mod_of_dvd _ hsj_dvd_sjp, Nat.mod_mod_of_dvd _ hsj_dvd_sjp] at this
        have h2 : (partialSum % sj + diffMod % sj) % sj = r % sj := by
          rwa [Nat.add_mod] at h1
        rw [hmod_ih] at h2
        have hr_lt : r % sj < sj := Nat.mod_lt r hsj_pos
        have hd_lt : diffMod % sj < sj := Nat.mod_lt diffMod hsj_pos
        have h0 : diffMod % sj = 0 := by
          by_cases hsum : r % sj + diffMod % sj < sj
          · rw [Nat.mod_eq_of_lt hsum] at h2; omega
          · have hlt2 : r % sj + diffMod % sj - sj < sj := by omega
            have hsub : (r % sj + diffMod % sj) % sj = r % sj + diffMod % sj - sj := by
              have : r % sj + diffMod % sj = (r % sj + diffMod % sj - sj) + sj := by omega
              conv => lhs; rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
            rw [hsub] at h2; omega
        exact Nat.dvd_of_mod_eq_zero h0
      have hdiff_eq : target * sj = diffMod := by
        dsimp only [target]
        rw [Nat.mul_comm]
        exact Nat.mul_div_cancel' hsj_dvd_diff
      -- Third: `(c * L_j) % sjp = diffMod % sjp`
      have hcL_mod : (c * rowL p q x j) % sjp = diffMod % sjp := by
        unfold rowL
        rw [← hsjp_eq, ← hdiff_eq]
        have hL : c * (p ^ j * sj) = (p ^ j * c) * sj := by
          rw [← Nat.mul_assoc, Nat.mul_comm c]
        rw [hL, Nat.mul_mod_mul_right, hc_mod, ← Nat.mul_mod_mul_right]
      -- Combine!
      calc (c * rowL p q x j + partialSum) % sjp
          = ((c * rowL p q x j) % sjp + partialSum % sjp) % sjp := Nat.add_mod ..
        _ = (diffMod % sjp + partialSum % sjp) % sjp := by rw [hcL_mod]
        _ = (partialSum + diffMod) % sjp := by rw [Nat.add_comm (diffMod % sjp), ← Nat.add_mod]
        _ = r % sjp := hdiff_sjp

theorem canonicalVal_mod (p q x : Nat) (hp : 2 ≤ p) (hq : 2 ≤ q) (hcop : Nat.Coprime p q)
    (r : Nat) :
    canonicalVal p q x hp hq hcop r % rowS p q x 0 = r % rowS p q x 0 := by
  have h := (canonicalDigitsFrom_spec p q x hp hq hcop r (topRow p x) (Nat.le_refl _)).2.2
  simpa [canonicalVal, canonicalDigits] using h

theorem canonicalRep_sum (p q x : Nat) (hp : 2 ≤ p) (hq : 2 ≤ q) (hcop : Nat.Coprime p q)
    (r : Nat) :
    (canonicalRep p q x hp hq hcop r).sum = canonicalVal p q x hp hq hcop r := by
  unfold canonicalRep canonicalVal
  have haux : ∀ (D : List (Nat × Nat)),
      ((D.map (fun pair => rowRep p q x pair.1 pair.2 hq)).flatten).sum =
      (D.map (fun pair => pair.2 * rowL p q x pair.1)).sum := by
    intro D; induction D with
    | nil => simp
    | cons a as ih => simp [rowRep_sum hq, ih]
  exact haux _

theorem canonicalRep_mem_bounds (p q x : Nat) (hp : 2 ≤ p) (hq : 2 ≤ q) (hcop : Nat.Coprime p q)
    (r w : Nat) (hw : w ∈ canonicalRep p q x hp hq hcop r) :
    (∃ i j : Nat, 1 ≤ j ∧ j ≤ topRow p x ∧ rowExp p q x j ≤ i ∧ w = q ^ i * p ^ j) ∧
    x ≤ w ∧ w ≤ p * (x - 1) := by
  unfold canonicalRep at hw
  obtain ⟨L, hL, hwL⟩ := List.mem_flatten.mp hw
  obtain ⟨pair, hpair, rfl⟩ := List.mem_map.mp hL
  have hspec := (canonicalDigitsFrom_spec p q x hp hq hcop r (topRow p x) (Nat.le_refl _)).1 pair hpair
  have hj1 : 1 ≤ pair.1 := by omega
  have hj2 : pair.1 ≤ topRow p x := hspec.2.1
  have hc : pair.2 < rowR p q x pair.1 := hspec.2.2
  obtain ⟨i, hi, heq⟩ := rowRep_mem hq hwL
  refine ⟨⟨i, pair.1, hj1, hj2, hi, heq⟩, rowRep_ge_cutoff hp hq hwL,
          rowRep_le_of_lt_rowR hp hq hj1 hj2 hc hwL⟩

theorem canonicalRep_valid (p q x : Nat) (hp : 2 ≤ p) (hq : 2 ≤ q) (hcop : Nat.Coprime p q)
    (r : Nat) :
    IsPQRep p q (canonicalVal p q x hp hq hcop r) (canonicalRep p q x hp hq hcop r) := by
  refine ⟨?_, ?_, canonicalRep_sum p q x hp hq hcop r⟩
  · intro w hw
    obtain ⟨⟨i, j, _, _, _, heq⟩, _, _⟩ := canonicalRep_mem_bounds p q x hp hq hcop r w hw
    exact ⟨i, j, heq⟩
  · intro w
    -- Since rows have distinct `j`, at most one row in `canonicalDigits` can contain `w`.
    have hnd := (canonicalDigitsFrom_spec p q x hp hq hcop r (topRow p x) (Nat.le_refl _)).2.1
    have hcnt_flat : ∀ (D : List (Nat × Nat)), (D.map Prod.fst).Nodup →
        ((D.map (fun pair => rowRep p q x pair.1 pair.2 hq)).flatten).count w ≤ q - 1 := by
      intro D; induction D with
      | nil => intro _; simp
      | cons a as ih =>
        intro hD
        rw [List.map_cons, List.nodup_cons] at hD
        simp only [List.map_cons, List.flatten_cons, List.count_append]
        by_cases hw_a : w ∈ rowRep p q x a.1 a.2 hq
        · have hzero : ((as.map (fun pair => rowRep p q x pair.1 pair.2 hq)).flatten).count w = 0 := by
            apply List.count_eq_zero.mpr
            intro hw_as
            obtain ⟨L, hL, hwL⟩ := List.mem_flatten.mp hw_as
            obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hL
            obtain ⟨i₁, _, heq₁⟩ := rowRep_mem hq hw_a
            obtain ⟨i₂, _, heq₂⟩ := rowRep_mem hq hwL
            have hjeq := (pq_denom_unique hp hq hcop (heq₁.symm.trans heq₂)).2
            exact hD.1 (List.mem_map.mpr ⟨b, hb, hjeq.symm⟩)
          rw [hzero, Nat.add_zero]
          exact rowRep_count hp hq
        · rw [List.count_eq_zero.mpr hw_a, Nat.zero_add]
          exact ih hD.2
    exact hcnt_flat _ hnd

/-! ### Minimality of `m_x(r)` via carry propagation -/

/-- Uniqueness of canonical digits: any digits `d_j < r_j` (`1 ≤ j ≤ J`) with
    `∑ d_j L_j ≡ ∑ c_j L_j (mod s_0)` must agree termwise. -/
theorem canonical_digits_unique {p q x : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q) (hcop : Nat.Coprime p q)
    (d c : Nat → Nat) (hd : ∀ j, 1 ≤ j → j ≤ topRow p x → d j < rowR p q x j)
    (hc : ∀ j, 1 ≤ j → j ≤ topRow p x → c j < rowR p q x j)
    (hmod : ((List.range' 1 (topRow p x)).map (fun j => d j * rowL p q x j)).sum % rowS p q x 0 =
            ((List.range' 1 (topRow p x)).map (fun j => c j * rowL p q x j)).sum % rowS p q x 0) :
    ∀ j, 1 ≤ j → j ≤ topRow p x → d j = c j := by
  -- Prove by downward induction on `k` (from `0` to `topRow p x`) that `d j = c j` for `j > topRow p x - k`.
  have haux : ∀ k ≤ topRow p x, ∀ j, topRow p x - k < j → j ≤ topRow p x → d j = c j := by
    intro k
    induction k with
    | zero => intro _ j h1 h2; omega
    | succ k ih =>
      intro hk j h1 h2
      by_cases hgt : topRow p x - k < j
      · exact ih (by omega) j hgt h2
      · have hj_eq : j = topRow p x - k := by omega
        subst hj_eq
        let j₀ := topRow p x - k
        have hj1 : 1 ≤ j₀ := by omega
        have hj2 : j₀ ≤ topRow p x := by omega
        -- Reduce `hmod` modulo `s_{j₀ - 1}`
        have hsjp_dvd : rowS p q x (j₀ - 1) ∣ rowS p q x 0 :=
          rowS_dvd_rowS hp hq (Nat.zero_le (j₀ - 1))
        have hmod_jp :
            ((List.range' 1 (topRow p x)).map (fun t => d t * rowL p q x t)).sum % rowS p q x (j₀ - 1) =
            ((List.range' 1 (topRow p x)).map (fun t => c t * rowL p q x t)).sum % rowS p q x (j₀ - 1) := by
          have := congrArg (· % rowS p q x (j₀ - 1)) hmod
          rwa [Nat.mod_mod_of_dvd _ hsjp_dvd, Nat.mod_mod_of_dvd _ hsjp_dvd] at this
        -- Split `range' 1 J` into `< j₀`, `j₀`, and `> j₀`:
        -- Terms `< j₀` are `≡ 0 (mod s_{j₀-1})`; terms `> j₀` are identical for `d` and `c`!
        have hsplit : ∀ f : Nat → Nat,
            ((List.range' 1 (topRow p x)).map (fun t => f t * rowL p q x t)).sum =
            ((List.range' 1 (j₀ - 1)).map (fun t => f t * rowL p q x t)).sum +
            f j₀ * rowL p q x j₀ +
            ((List.range' (j₀ + 1) (topRow p x - j₀)).map (fun t => f t * rowL p q x t)).sum := by
          intro f
          have hlen1 : topRow p x = (j₀ - 1) + (1 + (topRow p x - j₀)) := by omega
          conv => lhs; rw [hlen1, ← List.range'_append, ← List.range'_append]
          simp only [List.map_append, List.sum_append, Nat.one_mul,
            show 1 + (j₀ - 1) = j₀ by omega, List.range'_succ, List.range'_zero,
            List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
          omega
        have hlow_dvd : ∀ f : Nat → Nat,
            rowS p q x (j₀ - 1) ∣ ((List.range' 1 (j₀ - 1)).map (fun t => f t * rowL p q x t)).sum := by
          intro f
          have hmem_dvd : ∀ L : List Nat, (∀ t ∈ L, t ≤ j₀ - 1) →
              rowS p q x (j₀ - 1) ∣ (L.map (fun t => f t * rowL p q x t)).sum := by
            intro L; induction L with
            | nil => intro _; simp
            | cons a as ihl =>
              intro hall
              rw [List.map_cons, List.sum_cons]
              apply Nat.dvd_add
              · have ha : a ≤ j₀ - 1 := hall a (List.mem_cons_self ..)
                have hd := rowS_dvd_rowS (p := p) (q := q) (x := x) hp hq ha
                unfold rowL
                exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left_of_dvd hd _) _
              · exact ihl (fun t ht => hall t (List.mem_cons_of_mem a ht))
          apply hmem_dvd
          intro t ht
          rw [List.mem_range'] at ht
          omega
        have hhigh_eq :
            ((List.range' (j₀ + 1) (topRow p x - j₀)).map (fun t => d t * rowL p q x t)).sum =
            ((List.range' (j₀ + 1) (topRow p x - j₀)).map (fun t => c t * rowL p q x t)).sum := by
          congr 1
          apply List.map_congr_left
          intro t ht
          rw [List.mem_range'] at ht
          have heq := ih (by omega) t (by omega) (by omega)
          rw [heq]
        rw [hsplit d, hsplit c, hhigh_eq] at hmod_jp
        let M := rowS p q x (j₀ - 1)
        let H := ((List.range' (j₀ + 1) (topRow p x - j₀)).map (fun t => c t * rowL p q x t)).sum
        have hd0 : ((List.range' 1 (j₀ - 1)).map (fun t => d t * rowL p q x t)).sum % M = 0 :=
          Nat.mod_eq_zero_of_dvd (hlow_dvd d)
        have hc0 : ((List.range' 1 (j₀ - 1)).map (fun t => c t * rowL p q x t)).sum % M = 0 :=
          Nat.mod_eq_zero_of_dvd (hlow_dvd c)
        have hmod_j0 : (d j₀ * rowL p q x j₀) % M = (c j₀ * rowL p q x j₀) % M := by
          have h1 : (d j₀ * rowL p q x j₀ + H) % M = (c j₀ * rowL p q x j₀ + H) % M := by
            have hL1 : (((List.range' 1 (j₀ - 1)).map (fun t => d t * rowL p q x t)).sum +
                d j₀ * rowL p q x j₀ + H) % M = (d j₀ * rowL p q x j₀ + H) % M := by
              rw [Nat.add_mod _ H, Nat.add_mod _ (d j₀ * _), hd0, Nat.zero_add, Nat.mod_mod, ← Nat.add_mod]
            have hR1 : (((List.range' 1 (j₀ - 1)).map (fun t => c t * rowL p q x t)).sum +
                c j₀ * rowL p q x j₀ + H) % M = (c j₀ * rowL p q x j₀ + H) % M := by
              rw [Nat.add_mod _ H, Nat.add_mod _ (c j₀ * _), hc0, Nat.zero_add, Nat.mod_mod, ← Nat.add_mod]
            rw [← hL1, ← hR1]
            exact hmod_jp
          -- Cancel `+ H` modulo `M`
          have hMpos : 0 < M := rowS_pos hq
          have ha_lt := Nat.mod_lt (d j₀ * rowL p q x j₀) hMpos
          have hb_lt := Nat.mod_lt (c j₀ * rowL p q x j₀) hMpos
          have hH_lt := Nat.mod_lt H hMpos
          rw [Nat.add_mod (d j₀ * _), Nat.add_mod (c j₀ * _)] at h1
          by_cases h1lt : (d j₀ * rowL p q x j₀) % M + H % M < M <;>
          by_cases h2lt : (c j₀ * rowL p q x j₀) % M + H % M < M
          · rw [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt] at h1; omega
          · rw [Nat.mod_eq_of_lt h1lt] at h1
            have hsub : ((c j₀ * rowL p q x j₀) % M + H % M) % M =
                (c j₀ * rowL p q x j₀) % M + H % M - M := by
              have : (c j₀ * rowL p q x j₀) % M + H % M =
                  ((c j₀ * rowL p q x j₀) % M + H % M - M) + M := by omega
              conv => lhs; rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hsub] at h1; omega
          · rw [Nat.mod_eq_of_lt h2lt] at h1
            have hsub : ((d j₀ * rowL p q x j₀) % M + H % M) % M =
                (d j₀ * rowL p q x j₀) % M + H % M - M := by
              have : (d j₀ * rowL p q x j₀) % M + H % M =
                  ((d j₀ * rowL p q x j₀) % M + H % M - M) + M := by omega
              conv => lhs; rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hsub] at h1; omega
          · have hsub1 : ((d j₀ * rowL p q x j₀) % M + H % M) % M =
                (d j₀ * rowL p q x j₀) % M + H % M - M := by
              have : (d j₀ * rowL p q x j₀) % M + H % M =
                  ((d j₀ * rowL p q x j₀) % M + H % M - M) + M := by omega
              conv => lhs; rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have hsub2 : ((c j₀ * rowL p q x j₀) % M + H % M) % M =
                (c j₀ * rowL p q x j₀) % M + H % M - M := by
              have : (c j₀ * rowL p q x j₀) % M + H % M =
                  ((c j₀ * rowL p q x j₀) % M + H % M - M) + M := by omega
              conv => lhs; rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hsub1, hsub2] at h1; omega
        -- Divide out `s_{j₀}`: `(d j₀ * p^{j₀}) % r_{j₀} = (c j₀ * p^{j₀}) % r_{j₀}`
        have hM_eq : M = rowR p q x j₀ * rowS p q x j₀ := (rowR_mul_rowS hp hq hj1).symm
        unfold rowL at hmod_j0
        rw [hM_eq] at hmod_j0
        have hre1 : d j₀ * (p ^ j₀ * rowS p q x j₀) = (p ^ j₀ * d j₀) * rowS p q x j₀ := by
          rw [← Nat.mul_assoc, Nat.mul_comm (d j₀)]
        have hre2 : c j₀ * (p ^ j₀ * rowS p q x j₀) = (p ^ j₀ * c j₀) * rowS p q x j₀ := by
          rw [← Nat.mul_assoc, Nat.mul_comm (c j₀)]
        rw [hre1, hre2, Nat.mul_mod_mul_right, Nat.mul_mod_mul_right] at hmod_j0
        have hmod_r : (p ^ j₀ * d j₀) % rowR p q x j₀ = (p ^ j₀ * c j₀) % rowR p q x j₀ :=
          Nat.eq_of_mul_eq_mul_right (rowS_pos hq) hmod_j0
        have hcop_j0 : Nat.Coprime (p ^ j₀) (rowR p q x j₀) := (coprime_pow_left hcop j₀).pow_right _
        have hd_lt := hd j₀ hj1 hj2
        have hc_lt := hc j₀ hj1 hj2
        by_cases hle : d j₀ ≤ c j₀
        · have hdvd : rowR p q x j₀ ∣ p ^ j₀ * (c j₀ - d j₀) := by
            rw [Nat.mul_sub]
            exact dvd_sub_of_mod_eq (Nat.mul_le_mul_left _ hle) hmod_r.symm
          have hdvd2 := hcop_j0.symm.dvd_of_dvd_mul_left hdvd
          have h0 := Nat.eq_zero_of_dvd_of_lt hdvd2 (by omega)
          exact show d j₀ = c j₀ by omega
        · have hdvd : rowR p q x j₀ ∣ p ^ j₀ * (d j₀ - c j₀) := by
            rw [Nat.mul_sub]
            exact dvd_sub_of_mod_eq (Nat.mul_le_mul_left _ (by omega)) hmod_r
          have hdvd2 := hcop_j0.symm.dvd_of_dvd_mul_left hdvd
          have h0 := Nat.eq_zero_of_dvd_of_lt hdvd2 (by omega)
          exact show d j₀ = c j₀ by omega
  intro j h1 h2
  exact haux (topRow p x) (Nat.le_refl _) j (by omega) h2

/-- Carry-reduction of any non-negative coefficient vector `d : Nat → Nat` on `0 .. J`:
    reduces `d_j` to `d'_j < r_j` for `1 ≤ j ≤ J` while preserving `∑_{j=0}^J d_j L_j`. -/
theorem carry_reduce {p q x : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q) (d : Nat → Nat) :
    ∃ d' : Nat → Nat,
      (∀ j, 1 ≤ j → j ≤ topRow p x → d' j < rowR p q x j) ∧
      ((List.range' 0 (topRow p x + 1)).map (fun j => d' j * rowL p q x j)).sum =
      ((List.range' 0 (topRow p x + 1)).map (fun j => d j * rowL p q x j)).sum := by
  -- Prove by induction on `k` (from `0` to `topRow p x`) that we can reduce rows `> topRow p x - k`.
  have haux : ∀ k ≤ topRow p x, ∃ d' : Nat → Nat,
      (∀ j, topRow p x - k < j → j ≤ topRow p x → d' j < rowR p q x j) ∧
      ((List.range' 0 (topRow p x + 1)).map (fun j => d' j * rowL p q x j)).sum =
      ((List.range' 0 (topRow p x + 1)).map (fun j => d j * rowL p q x j)).sum := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨d, fun j h1 h2 => by omega, rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨d₁, hd₁_lt, hd₁_sum⟩ := ih (by omega)
      let j₀ := topRow p x - k
      have hj1 : 1 ≤ j₀ := by omega
      have hj2 : j₀ ≤ topRow p x := by omega
      let rj := rowR p q x j₀
      have hrj_pos : 0 < rj := Nat.pow_pos (by omega)
      let d₂ : Nat → Nat := fun j =>
        if j = j₀ then d₁ j₀ % rj
        else if j = j₀ - 1 then d₁ (j₀ - 1) + p * (d₁ j₀ / rj)
        else d₁ j
      refine ⟨d₂, ?_, ?_⟩
      · intro j h1 h2
        by_cases hjeq : j = j₀
        · subst hjeq; simp only [d₂, ↓reduceIte]; exact Nat.mod_lt _ hrj_pos
        · have hgt : topRow p x - k < j := by omega
          have hne2 : j ≠ j₀ - 1 := by omega
          simp only [d₂, hjeq, hne2, ↓reduceIte]
          exact hd₁_lt j hgt h2
      · rw [← hd₁_sum]
        -- Split `range' 0 (J + 1)` around `j₀ - 1` and `j₀`
        have hsplit : ∀ f : Nat → Nat,
            ((List.range' 0 (topRow p x + 1)).map (fun t => f t * rowL p q x t)).sum =
            ((List.range' 0 (j₀ - 1)).map (fun t => f t * rowL p q x t)).sum +
            f (j₀ - 1) * rowL p q x (j₀ - 1) +
            f j₀ * rowL p q x j₀ +
            ((List.range' (j₀ + 1) (topRow p x - j₀)).map (fun t => f t * rowL p q x t)).sum := by
          intro f
          have hlen : topRow p x + 1 = (j₀ - 1) + (1 + (1 + (topRow p x - j₀))) := by omega
          conv => lhs; rw [hlen, ← List.range'_append, ← List.range'_append, ← List.range'_append]
          simp only [List.map_append, List.sum_append, Nat.zero_add, Nat.one_mul,
            show j₀ - 1 + 1 = j₀ by omega, List.range'_succ, List.range'_zero,
            List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
          omega
        rw [hsplit d₂, hsplit d₁]
        have hlow : ((List.range' 0 (j₀ - 1)).map (fun t => d₂ t * rowL p q x t)).sum =
            ((List.range' 0 (j₀ - 1)).map (fun t => d₁ t * rowL p q x t)).sum := by
          congr 1; apply List.map_congr_left; intro t ht
          rw [List.mem_range'] at ht
          have hne1 : t ≠ j₀ := by omega
          have hne2 : t ≠ j₀ - 1 := by omega
          simp [d₂, hne1, hne2]
        have hhigh : ((List.range' (j₀ + 1) (topRow p x - j₀)).map (fun t => d₂ t * rowL p q x t)).sum =
            ((List.range' (j₀ + 1) (topRow p x - j₀)).map (fun t => d₁ t * rowL p q x t)).sum := by
          congr 1; apply List.map_congr_left; intro t ht
          rw [List.mem_range'] at ht
          have hne1 : t ≠ j₀ := by omega
          have hne2 : t ≠ j₀ - 1 := by omega
          simp [d₂, hne1, hne2]
        rw [hlow, hhigh]
        have hd2_j0 : d₂ j₀ = d₁ j₀ % rj := by simp [d₂]
        have hd2_jp : d₂ (j₀ - 1) = d₁ (j₀ - 1) + p * (d₁ j₀ / rj) := by
          have hne : j₀ - 1 ≠ j₀ := by omega
          simp [d₂, hne]
        rw [hd2_j0, hd2_jp]
        have hcarry : (d₁ j₀ / rj) * (rj * rowL p q x j₀) =
            (p * (d₁ j₀ / rj)) * rowL p q x (j₀ - 1) := by
          rw [rowR_mul_rowL hp hq hj1, Nat.mul_left_comm, ← Nat.mul_assoc]
        have hdiv : d₁ j₀ = (d₁ j₀ % rj) + (d₁ j₀ / rj) * rj := by
          have := Nat.div_add_mod (d₁ j₀) rj
          rw [Nat.mul_comm] at this; omega
        have hmid : (d₁ (j₀ - 1) + p * (d₁ j₀ / rj)) * rowL p q x (j₀ - 1) + (d₁ j₀ % rj) * rowL p q x j₀ =
            d₁ (j₀ - 1) * rowL p q x (j₀ - 1) + d₁ j₀ * rowL p q x j₀ := by
          conv => rhs; rw [hdiv]
          rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc (d₁ j₀ / rj), hcarry]
          omega
        omega
  obtain ⟨d', hd', hsum⟩ := haux (topRow p x) (Nat.le_refl _)
  exact ⟨d', fun j h1 h2 => hd' j (by omega) h2, hsum⟩

/-- Lookup function for `canonicalDigits` matching `List.range' 1 J`. -/
theorem canonicalDigits_as_range (p q x : Nat) (hp : 2 ≤ p) (hq : 2 ≤ q) (hcop : Nat.Coprime p q)
    (r : Nat) :
    ∃ c : Nat → Nat,
      (∀ j, 1 ≤ j → j ≤ topRow p x → c j < rowR p q x j) ∧
      ((List.range' 1 (topRow p x)).map (fun j => c j * rowL p q x j)).sum =
      canonicalVal p q x hp hq hcop r := by
  let D := canonicalDigits p q x hp hq hcop r
  let c : Nat → Nat := fun j =>
    match D.find? (fun pair => pair.1 == j) with
    | some pair => pair.2
    | none => 0
  have hspec := canonicalDigitsFrom_spec p q x hp hq hcop r (topRow p x) (Nat.le_refl _)
  -- Actually `canonicalDigitsFrom` produces `[(J - k + 1, c_{J-k+1}), ..., (J, c_J)]`, i.e., in exact increasing order!
  have hfst : ∀ k ≤ topRow p x,
      (canonicalDigitsFrom p q x hp hq hcop r k).map Prod.fst = List.range' (topRow p x - k + 1) k := by
    intro k; induction k with
    | zero => intro _; simp [canonicalDigitsFrom]
    | succ k ih =>
      intro hk
      simp only [canonicalDigitsFrom, List.map_cons, ih (by omega)]
      rw [List.range'_succ]
      rw [show topRow p x - (k + 1) + 1 = topRow p x - k by omega]
  have hfst_all : D.map Prod.fst = List.range' 1 (topRow p x) := by
    have := hfst (topRow p x) (Nat.le_refl _)
    simpa [D, canonicalDigits] using this
  -- Prove for any list `L` with `L.map Prod.fst = range' a n`:
  have hmatch : ∀ (L : List (Nat × Nat)) (a n : Nat),
      L.map Prod.fst = List.range' a n →
      ∀ (f : Nat → Nat),
      (∀ pair ∈ L, f pair.1 = pair.2) →
      ((List.range' a n).map (fun j => f j * rowL p q x j)).sum =
      (L.map (fun pair => pair.2 * rowL p q x pair.1)).sum := by
    intro L; induction L with
    | nil =>
      intro a n h _ _
      simp only [List.map_nil] at h
      rw [← h]; simp
    | cons hd tl ih =>
      intro a n h f hf
      cases n with
      | zero => simp at h
      | succ n =>
        simp only [List.map_cons, List.range'_succ, List.cons.injEq] at h
        rw [List.range'_succ, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
        have hhd : f a = hd.2 := by
          rw [← h.1]; exact hf hd (List.mem_cons_self ..)
        rw [hhd, h.1]
        congr 1
        exact ih (a + 1) n h.2 f (fun pair hp' => hf pair (List.mem_cons_of_mem hd hp'))
  have hfind : ∀ (L : List (Nat × Nat)) (pair : Nat × Nat),
      pair ∈ L → (L.map Prod.fst).Nodup →
      (match L.find? (fun p => p.1 == pair.1) with | some p => p.2 | none => 0) = pair.2 := by
    intro L; induction L with
    | nil => intro pair h; simp at h
    | cons a as ih =>
      intro pair hpair hnd
      rw [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hpair with rfl | hmem
      · simp
      · have hne : a.1 ≠ pair.1 := fun heq => hnd.1 (List.mem_map.mpr ⟨pair, hmem, heq.symm⟩)
        simp [beq_false_of_ne hne, ih pair hmem hnd.2]
  have hc_mem : ∀ pair ∈ D, c pair.1 = pair.2 := fun pair hpair => hfind D pair hpair hspec.2.1
  refine ⟨c, ?_, ?_⟩
  · intro j hj1 hj2
    have hj_in : j ∈ D.map Prod.fst := by
      rw [hfst_all, List.mem_range']; exact ⟨j - 1, by omega, by omega⟩
    obtain ⟨pair, hpair, rfl⟩ := List.mem_map.mp hj_in
    rw [hc_mem pair hpair]
    exact (hspec.1 pair hpair).2.2
  · exact hmatch D 1 (topRow p x) hfst_all c hc_mem

/-- Minimality of `m_x(r)` for any non-negative linear combination `∑_{j=0}^J d_j L_j ≡ r (mod s_0)`. -/
theorem canonicalVal_le_of_comb {p q x r : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q) (hcop : Nat.Coprime p q)
    (d : Nat → Nat)
    (hmod : ((List.range' 0 (topRow p x + 1)).map (fun j => d j * rowL p q x j)).sum % rowS p q x 0 =
            r % rowS p q x 0) :
    canonicalVal p q x hp hq hcop r ≤
    ((List.range' 0 (topRow p x + 1)).map (fun j => d j * rowL p q x j)).sum := by
  obtain ⟨d', hd'_lt, hd'_sum⟩ := carry_reduce hp hq d
  obtain ⟨c, hc_lt, hc_sum⟩ := canonicalDigits_as_range p q x hp hq hcop r
  rw [← hd'_sum]
  rw [← hd'_sum] at hmod
  -- Split off `j = 0` from `range' 0 (J + 1)`:
  have hsplit : ((List.range' 0 (topRow p x + 1)).map (fun j => d' j * rowL p q x j)).sum =
      d' 0 * rowS p q x 0 +
      ((List.range' 1 (topRow p x)).map (fun j => d' j * rowL p q x j)).sum := by
    rw [List.range'_succ, List.map_cons, List.sum_cons]
    unfold rowL; simp
  rw [hsplit] at hmod ⊢
  have hmod1 : ((List.range' 1 (topRow p x)).map (fun j => d' j * rowL p q x j)).sum % rowS p q x 0 =
      ((List.range' 1 (topRow p x)).map (fun j => c j * rowL p q x j)).sum % rowS p q x 0 := by
    rw [hc_sum, canonicalVal_mod]
    rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod] at hmod
    exact hmod
  have heq_digits := canonical_digits_unique hp hq hcop d' c hd'_lt hc_lt hmod1
  have hsum_eq : ((List.range' 1 (topRow p x)).map (fun j => d' j * rowL p q x j)).sum =
      ((List.range' 1 (topRow p x)).map (fun j => c j * rowL p q x j)).sum := by
    congr 1; apply List.map_congr_left; intro j hj
    rw [List.mem_range'] at hj
    rw [heq_digits j (by omega) (by omega)]
  rw [hsum_eq, hc_sum]
  omega

/-- Every list of `(p, q)`-denominations `≥ x` has its sum expressible as `∑_{j=0}^J d_j L_j`. -/
theorem pq_list_as_comb {p q x : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q) (S : List Nat)
    (hdenom : ∀ w ∈ S, IsPQDenom p q w) (hge : AllGe x S) :
    ∃ d : Nat → Nat,
      ((List.range' 0 (topRow p x + 1)).map (fun j => d j * rowL p q x j)).sum = S.sum := by
  induction S with
  | nil =>
    refine ⟨fun _ => 0, ?_⟩
    have h0 : ∀ L : List Nat, (L.map (fun j => 0 * rowL p q x j)).sum = 0 := by
      intro L; induction L with
      | nil => simp
      | cons a as ih => rw [List.map_cons, List.sum_cons, Nat.zero_mul, Nat.zero_add]; exact ih
    exact h0 _
  | cons w ws ih =>
    obtain ⟨d, hd⟩ := ih (fun u hu => hdenom u (List.mem_cons_of_mem w hu))
      (fun u hu => hge u (List.mem_cons_of_mem w hu))
    obtain ⟨i, j, rfl⟩ := hdenom w (List.mem_cons_self ..)
    have hwge : x ≤ q ^ i * p ^ j := hge _ (List.mem_cons_self ..)
    -- Express `q^i * p^j` as `k * L_{min j J}`!
    have hterm : ∃ j₀ ≤ topRow p x, ∃ k : Nat, q ^ i * p ^ j = k * rowL p q x j₀ := by
      by_cases hj : j ≤ topRow p x
      · have hi : rowExp p q x j ≤ i :=
          rowExp_le_of_le hp hq (by rw [Nat.mul_comm]; exact hwge)
        refine ⟨j, hj, q ^ (i - rowExp p q x j), ?_⟩
        unfold rowL rowS
        rw [Nat.mul_comm (q ^ i), Nat.mul_left_comm, ← Nat.pow_add]
        congr 2; omega
      · refine ⟨topRow p x, Nat.le_refl _, q ^ i * p ^ (j - topRow p x), ?_⟩
        rw [rowL_top hp hq, Nat.mul_assoc, ← Nat.pow_add]
        congr 2; omega
    obtain ⟨j₀, hj₀, k, hk⟩ := hterm
    let d' : Nat → Nat := fun t => if t = j₀ then d t + k else d t
    refine ⟨d', ?_⟩
    rw [List.sum_cons, ← hd, hk]
    have hadd : ∀ (L : List Nat), j₀ ∈ L → L.Nodup →
        (L.map (fun t => d' t * rowL p q x t)).sum =
        k * rowL p q x j₀ + (L.map (fun t => d t * rowL p q x t)).sum := by
      intro L; induction L with
      | nil => intro h; simp at h
      | cons a as ihl =>
        intro hmem hnd
        rw [List.nodup_cons] at hnd
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
        by_cases ha : a = j₀
        · subst ha
          have htail : (as.map (fun t => d' t * rowL p q x t)).sum =
              (as.map (fun t => d t * rowL p q x t)).sum := by
            congr 1; apply List.map_congr_left; intro t ht
            have hne : t ≠ a := fun h => hnd.1 (h ▸ ht)
            simp [d', hne]
          simp only [d', ↓reduceIte, Nat.add_mul, htail]
          omega
        · have hmem' : j₀ ∈ as := by
            rcases List.mem_cons.mp hmem with rfl | h
            · exact False.elim (ha rfl)
            · exact h
          simp only [d', ha, ↓reduceIte, ihl hmem' hnd.2]
          omega
    exact hadd (List.range' 0 (topRow p x + 1)) (by rw [List.mem_range']; exact ⟨j₀, by omega, by omega⟩) (List.nodup_range')

/-- **Theorem (Section 2, Canonical Least Representative)**:
    `n` admits a valid `(p, q)`-representation with all terms `≥ x` iff `m_x(n) ≤ n`. -/
theorem exists_pqRep_ge_iff {p q x n : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q) (hcop : Nat.Coprime p q) :
    (∃ S : List Nat, IsPQRep p q n S ∧ AllGe x S) ↔
    canonicalVal p q x hp hq hcop n ≤ n := by
  constructor
  · rintro ⟨S, ⟨hdenom, _, hsum⟩, hge⟩
    obtain ⟨d, hd⟩ := pq_list_as_comb hp hq S hdenom hge
    rw [hsum] at hd
    rw [← hd]
    exact canonicalVal_le_of_comb hp hq hcop d (by rw [hd])
  · intro hle
    have hmod := canonicalVal_mod p q x hp hq hcop n
    have hdvd : rowS p q x 0 ∣ n - canonicalVal p q x hp hq hcop n :=
      dvd_sub_of_mod_eq hle hmod.symm
    let d0 := (n - canonicalVal p q x hp hq hcop n) / rowS p q x 0
    let S0 := baseQRep q hq (rowExp p q x 0) d0
    let S1 := canonicalRep p q x hp hq hcop n
    refine ⟨S0 ++ S1, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro w hw
      rcases List.mem_append.mp hw with hw0 | hw1
      · obtain ⟨i, _, rfl⟩ := baseQRep_mem q hq d0 (rowExp p q x 0) w hw0
        exact ⟨i, 0, by simp⟩
      · exact (canonicalRep_valid p q x hp hq hcop n).1 w hw1
    · intro w
      rw [List.count_append]
      by_cases hw0 : w ∈ S0
      · have h1 : S1.count w = 0 := by
          apply List.count_eq_zero.mpr
          intro hw1
          obtain ⟨i₀, _, heq0⟩ := baseQRep_mem q hq d0 (rowExp p q x 0) w hw0
          obtain ⟨⟨i₁, j₁, hj1, _, _, heq1⟩, _, _⟩ :=
            canonicalRep_mem_bounds p q x hp hq hcop n w hw1
          have heq : q ^ i₀ * p ^ 0 = q ^ i₁ * p ^ j₁ := by
            rw [Nat.pow_zero, Nat.mul_one, ← heq0, heq1]
          have hjeq := (pq_denom_unique hp hq hcop heq).2
          omega
        rw [h1, Nat.add_zero]
        exact baseQRep_count q hq d0 (rowExp p q x 0) w
      · rw [List.count_eq_zero.mpr hw0, Nat.zero_add]
        exact (canonicalRep_valid p q x hp hq hcop n).2.1 w
    · rw [List.sum_append, baseQRep_sum, canonicalRep_sum]
      have hmul : rowS p q x 0 * d0 = n - canonicalVal p q x hp hq hcop n :=
        Nat.mul_div_cancel' hdvd
      unfold rowS at hmul
      omega
    · intro w hw
      rcases List.mem_append.mp hw with hw0 | hw1
      · obtain ⟨i, hi, rfl⟩ := baseQRep_mem q hq d0 (rowExp p q x 0) w hw0
        have h1 := rowL_ge_cutoff (p := p) (q := q) (x := x) (j := 0) hp hq
        unfold rowL rowS at h1
        rw [Nat.pow_zero, Nat.one_mul] at h1
        exact Nat.le_trans h1 (Nat.pow_le_pow_right (by omega) hi)
      · exact (canonicalRep_mem_bounds p q x hp hq hcop n w hw1).2.1

/-! ### Existence and characterization of `M_{p,q}(n)` -/

theorem exists_pqRep_ge_one {p q n : Nat} (hq : 2 ≤ q) :
    ∃ S : List Nat, IsPQRep p q n S ∧ AllGe 1 S := by
  refine ⟨baseQRep q hq 0 n, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro w hw
    obtain ⟨i, _, rfl⟩ := baseQRep_mem q hq n 0 w hw
    exact ⟨i, 0, by simp⟩
  · intro w; exact baseQRep_count q hq n 0 w
  · rw [baseQRep_sum, Nat.pow_zero, Nat.one_mul]
  · intro w hw
    obtain ⟨i, _, rfl⟩ := baseQRep_mem q hq n 0 w hw
    exact Nat.pow_pos (by omega)

theorem not_exists_pqRep_gt_n {p q n : Nat} (hn : 1 ≤ n) :
    ¬ ∃ S : List Nat, IsPQRep p q n S ∧ AllGe (n + 1) S := by
  rintro ⟨S, ⟨_, _, hsum⟩, hge⟩
  cases S with
  | nil => simp at hsum; omega
  | cons a as =>
    have ha : n + 1 ≤ a := hge a (List.mem_cons_self ..)
    rw [List.sum_cons] at hsum
    omega

/-- Existence of the greatest possible least term `M_{p,q}(n)` for every `n ≥ 1`. -/
theorem exists_maxLeastTerm {p q n : Nat} (hq : 2 ≤ q) (hn : 1 ≤ n) :
    ∃ a : Nat, 1 ≤ a ∧ a ≤ n ∧
      (∃ S : List Nat, IsPQRep p q n S ∧ AllGe a S) ∧
      (¬ ∃ S : List Nat, IsPQRep p q n S ∧ AllGe (a + 1) S) := by
  -- Downward induction on `k` from `n` down to `1`
  have haux : ∀ k : Nat, 1 ≤ k → (¬ ∃ S : List Nat, IsPQRep p q n S ∧ AllGe (k + 1) S) →
      ∃ a : Nat, 1 ≤ a ∧ a ≤ k ∧
        (∃ S : List Nat, IsPQRep p q n S ∧ AllGe a S) ∧
        (¬ ∃ S : List Nat, IsPQRep p q n S ∧ AllGe (a + 1) S) := by
    intro k; induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro _ hnot
      by_cases hex : ∃ S : List Nat, IsPQRep p q n S ∧ AllGe (k + 1) S
      · exact ⟨k + 1, by omega, Nat.le_refl _, hex, hnot⟩
      · by_cases hk0 : k = 0
        · subst hk0; exact False.elim (hex (exists_pqRep_ge_one hq))
        · obtain ⟨a, ha1, hak, h1, h2⟩ := ih (by omega) hex
          exact ⟨a, ha1, by omega, h1, h2⟩
  exact haux n hn (not_exists_pqRep_gt_n hn)

/-- The greatest possible least term `M_{p,q}(n)` in a `(p, q)`-representation of `n ≥ 1`. -/
noncomputable def maxLeastTerm (p q n : Nat) (hq : 2 ≤ q) (hn : 1 ≤ n) : Nat :=
  Classical.choose (exists_maxLeastTerm (p := p) hq hn)

theorem maxLeastTerm_spec {p q n : Nat} (hq : 2 ≤ q) (hn : 1 ≤ n) :
    let a := maxLeastTerm p q n hq hn
    1 ≤ a ∧ a ≤ n ∧
    (∃ S : List Nat, IsPQRep p q n S ∧ AllGe a S) ∧
    (¬ ∃ S : List Nat, IsPQRep p q n S ∧ AllGe (a + 1) S) :=
  Classical.choose_spec (exists_maxLeastTerm (p := p) hq hn)

/-- Any valid `(p, q)`-representation of `n` with all terms `≥ M_{p,q}(n)` must contain `M_{p,q}(n)`. -/
theorem mem_of_allGe_maxLeastTerm {p q n : Nat} (hq : 2 ≤ q) (hn : 1 ≤ n)
    {S : List Nat} (hrep : IsPQRep p q n S)
    (hge : AllGe (maxLeastTerm p q n hq hn) S) :
    maxLeastTerm p q n hq hn ∈ S := by
  apply Classical.byContradiction
  intro hnot
  have hgt : AllGe (maxLeastTerm p q n hq hn + 1) S := by
    intro w hw
    have h1 := hge w hw
    have hne : w ≠ maxLeastTerm p q n hq hn := fun h => hnot (h ▸ hw)
    omega
  exact (maxLeastTerm_spec hq hn).2.2.2 ⟨S, hrep, hgt⟩

end Erdos845
