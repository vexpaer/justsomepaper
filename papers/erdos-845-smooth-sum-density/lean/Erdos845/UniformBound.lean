import Erdos845.Canonical

/-!
# Erdős Problem #845: Uniform Ratio Bound (Theorem 2 / `thm:uniform`, Section 5)

Proves Theorem 2 of the paper for arbitrary coprime `p, q ≥ 2`:
Let `P = q ^ ceilLog q (p + 1)` be the least power of `q` strictly exceeding `p`.
For every `n ≥ 1`, let `a = M_{p,q}(n)` be the greatest possible least term in a
`(p, q)`-representation of `n`. Then `n` admits a valid `(p, q)`-representation whose
least term is `a` and whose every term is strictly less than `P * a`.

Corollaries:
- `thm_uniform_3smooth`: For distinct `3`-smooth summands (`p = 3, q = 2`), every `n ≥ 1`
  has a representation with least term `M_{3,2}(n)` and all terms `< 4 * M_{3,2}(n)` (strict ratio `< 4`).
- `thm_uniform_odd_p`: For every odd `p ≥ 3` (`q = 2`), every `n ≥ 1` has a distinct
  `2^i * p^j`-representation with least term `M_{p,2}(n)` and all terms `< 2 * p * M_{p,2}(n)`.
-/

namespace Erdos845

/-! ### Least power of `q` strictly exceeding `p` -/

/-- Least power of `q` strictly exceeding `p`: `P = q ^ ceilLog q (p + 1)`. -/
def leastPowGt (p q : Nat) : Nat := q ^ ceilLog q (p + 1)

theorem p_lt_leastPowGt {p q : Nat} (hq : 2 ≤ q) : p < leastPowGt p q := by
  unfold leastPowGt
  have := le_pow_ceilLog hq (p + 1)
  omega

theorem ceilLog_succ_pos {p q : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q) : 1 ≤ ceilLog q (p + 1) := by
  unfold ceilLog
  simp only [hq, ↓reduceDIte, show ¬ (p + 1 ≤ 1) by omega, ↓reduceDIte]
  omega

theorem leastPowGt_lt_mul {p q : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    leastPowGt p q < q * (p + 1) := by
  unfold leastPowGt
  have hpos := ceilLog_succ_pos hp hq
  have hpred := pow_ceilLog_pred_lt hq (p + 1) (by omega)
  have hpow : q ^ ceilLog q (p + 1) = q * q ^ (ceilLog q (p + 1) - 1) := by
    have : ceilLog q (p + 1) = (ceilLog q (p + 1) - 1) + 1 := by omega
    conv => lhs; rw [this, Nat.pow_succ, Nat.mul_comm]
  rw [hpow]
  exact Nat.mul_lt_mul_of_pos_left hpred (by omega)

theorem leastPowGt_three_two : leastPowGt 3 2 = 4 := by
  unfold leastPowGt; unfold ceilLog; simp; unfold ceilLog; simp; unfold ceilLog; simp

theorem leastPowGt_two_lt {p : Nat} (hp : 2 ≤ p) (hodd : p % 2 = 1) :
    leastPowGt p 2 < 2 * p := by
  have hle := leastPowGt_lt_mul hp (by omega : 2 ≤ 2)
  -- Since `leastPowGt p 2` is a power of 2 and `p ≥ 3` is odd, `leastPowGt p 2 ≠ 2 * p` and `≠ 2 * p + 1`
  have hne1 : leastPowGt p 2 ≠ 2 * p + 1 := by
    unfold leastPowGt
    have hpos := ceilLog_succ_pos hp (by omega : 2 ≤ 2)
    have heven : 2 ∣ 2 ^ ceilLog 2 (p + 1) := by
      have : ceilLog 2 (p + 1) = (ceilLog 2 (p + 1) - 1) + 1 := by omega
      rw [this, Nat.pow_succ]
      exact ⟨2 ^ (ceilLog 2 (p + 1) - 1), by rw [Nat.mul_comm]⟩
    omega
  have hne2 : leastPowGt p 2 ≠ 2 * p := by
    unfold leastPowGt
    intro heq
    have hdvd : p ∣ 2 ^ ceilLog 2 (p + 1) := ⟨2, by rw [heq, Nat.mul_comm]⟩
    have hcop : Nat.Coprime p 2 := by
      have : Nat.gcd p 2 = Nat.gcd (p % 2) 2 := by rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
      rw [Nat.Coprime, this, hodd]; decide
    have hcop_pow : Nat.Coprime p (2 ^ ceilLog 2 (p + 1)) := hcop.pow_right _
    have hp1 : p ∣ 1 := by
      have := Nat.dvd_gcd (Nat.dvd_refl p) hdvd
      rwa [hcop_pow.gcd_eq_one] at this
    have := Nat.le_of_dvd (by omega) hp1
    omega
  omega

/-! ### Prefix canonical digits on rows `1 .. k` -/

/-- For any `k` and `R` divisible by `s_k`, there exist digits `c_j < r_j` (`1 ≤ j ≤ k`)
    with `∑_{j=1}^k c_j L_j ≡ R (mod s_0)`. -/
theorem exists_prefix_canonical {p q x : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q) (hcop : Nat.Coprime p q) :
    ∀ (k R : Nat), rowS p q x k ∣ R →
    ∃ c : Nat → Nat,
      (∀ j, 1 ≤ j → j ≤ k → c j < rowR p q x j) ∧
      ((List.range' 1 k).map (fun j => c j * rowL p q x j)).sum % rowS p q x 0 = R % rowS p q x 0 := by
  intro k
  induction k with
  | zero =>
    intro R hR
    refine ⟨fun _ => 0, fun j h1 h2 => by omega, ?_⟩
    simp [Nat.mod_eq_zero_of_dvd hR]
  | succ k ih =>
    intro R hR
    let s0 := rowS p q x 0
    let sk := rowS p q x k
    let sk1 := rowS p q x (k + 1)
    let rk1 := rowR p q x (k + 1)
    have hrk1_pos : 0 < rk1 := Nat.pow_pos (by omega)
    have hcop_k1 : Nat.Coprime (p ^ (k + 1)) rk1 := (coprime_pow_left hcop (k + 1)).pow_right _
    have hsk_eq : rk1 * sk1 = sk := rowR_mul_rowS hp hq (by omega)
    have hR_eq : R = (R / sk1) * sk1 := by rw [Nat.mul_comm]; exact (Nat.mul_div_cancel' hR).symm
    obtain ⟨ck1, hck1_lt, hck1_mod⟩ := exists_unique_mod_mul hrk1_pos hcop_k1 (R / sk1)
    -- `R' = (R % s0 + s0 - (ck1 * L_{k+1}) % s0) % s0` is divisible by `s_k`!
    let term := ck1 * rowL p q x (k + 1)
    let R' := (R % s0 + s0 - term % s0) % s0
    have hsk_dvd_s0 : sk ∣ s0 := rowS_dvd_rowS hp hq (Nat.zero_le k)
    have hs0_pos : 0 < s0 := rowS_pos hq
    have hadd_mod : (term + R') % s0 = R % s0 := by
      have h1 : (term % s0 + R') % s0 = R % s0 := by
        have hRlt := Nat.mod_lt R hs0_pos
        have htlt := Nat.mod_lt term hs0_pos
        dsimp only [R']
        rw [Nat.add_mod, Nat.mod_mod (R % s0 + s0 - term % s0), ← Nat.add_mod]
        have heq : term % s0 + (R % s0 + s0 - term % s0) = R % s0 + s0 := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hRlt]
      rw [Nat.add_mod, ← Nat.mod_mod term s0, ← Nat.add_mod, h1]
    have hterm_mod_sk : term % sk = R % sk := by
      dsimp only [term]
      unfold rowL
      rw [← hsk_eq]
      conv => rhs; rw [hR_eq]
      have hre : ck1 * (p ^ (k + 1) * sk1) = (p ^ (k + 1) * ck1) * sk1 := by
        rw [← Nat.mul_assoc, Nat.mul_comm ck1]
      rw [hre, Nat.mul_mod_mul_right, hck1_mod, ← Nat.mul_mod_mul_right]
    have hsk_dvd_R' : sk ∣ R' := by
      have h1 : (term + R') % sk = R % sk := by
        have := congrArg (· % sk) hadd_mod
        rwa [Nat.mod_mod_of_dvd _ hsk_dvd_s0, Nat.mod_mod_of_dvd _ hsk_dvd_s0] at this
      rw [Nat.add_mod, hterm_mod_sk] at h1
      have hsk_pos : 0 < sk := rowS_pos hq
      have hRlt := Nat.mod_lt R hsk_pos
      have hR'lt := Nat.mod_lt R' hsk_pos
      have h0 : R' % sk = 0 := by
        by_cases hsum : R % sk + R' % sk < sk
        · rw [Nat.mod_eq_of_lt hsum] at h1; omega
        · have hsub : (R % sk + R' % sk) % sk = R % sk + R' % sk - sk := by
            have : R % sk + R' % sk = (R % sk + R' % sk - sk) + sk := by omega
            conv => lhs; rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hsub] at h1; omega
      exact Nat.dvd_of_mod_eq_zero h0
    obtain ⟨c0, hc0_lt, hc0_mod⟩ := ih R' hsk_dvd_R'
    let c : Nat → Nat := fun j => if j = k + 1 then ck1 else c0 j
    refine ⟨c, ?_, ?_⟩
    · intro j hj1 hj2
      by_cases hj : j = k + 1
      · subst hj; simp [c]; exact hck1_lt
      · simp [c, hj]; exact hc0_lt j hj1 (by omega)
    · have hrange : List.range' 1 (k + 1) = List.range' 1 k ++ [k + 1] := by
        have := List.range'_append (s := 1) (m := k) (n := 1) (step := 1)
        simpa [Nat.one_mul, Nat.add_comm 1 k] using this.symm
      rw [hrange, List.map_append, List.sum_append]
      have hlow : ((List.range' 1 k).map (fun j => c j * rowL p q x j)).sum =
          ((List.range' 1 k).map (fun j => c0 j * rowL p q x j)).sum := by
        congr 1; apply List.map_congr_left; intro j hj
        rw [List.mem_range'] at hj
        have hne : j ≠ k + 1 := by omega
        simp [c, hne]
      rw [hlow]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, c, ↓reduceIte]
      rw [Nat.add_mod, hc0_mod, Nat.add_comm (R' % s0), ← Nat.add_mod]
      exact hadd_mod

/-! ### Prefix carry-reduction on rows `0 .. k` -/

theorem carry_reduce_prefix {p q x : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q) (k : Nat) (u : Nat → Nat) :
    ∃ u' : Nat → Nat,
      (∀ j, 1 ≤ j → j ≤ k → u' j < rowR p q x j) ∧
      ((List.range' 0 (k + 1)).map (fun j => u' j * rowL p q x j)).sum =
      ((List.range' 0 (k + 1)).map (fun j => u j * rowL p q x j)).sum := by
  have haux : ∀ m ≤ k, ∃ u' : Nat → Nat,
      (∀ j, k - m < j → j ≤ k → u' j < rowR p q x j) ∧
      ((List.range' 0 (k + 1)).map (fun j => u' j * rowL p q x j)).sum =
      ((List.range' 0 (k + 1)).map (fun j => u j * rowL p q x j)).sum := by
    intro m; induction m with
    | zero => intro _; exact ⟨u, fun j h1 h2 => by omega, rfl⟩
    | succ m ih =>
      intro hm
      obtain ⟨u₁, hu₁_lt, hu₁_sum⟩ := ih (by omega)
      let j₀ := k - m
      have hj1 : 1 ≤ j₀ := by omega
      let rj := rowR p q x j₀
      have hrj_pos : 0 < rj := Nat.pow_pos (by omega)
      let u₂ : Nat → Nat := fun j =>
        if j = j₀ then u₁ j₀ % rj
        else if j = j₀ - 1 then u₁ (j₀ - 1) + p * (u₁ j₀ / rj)
        else u₁ j
      refine ⟨u₂, ?_, ?_⟩
      · intro j h1 h2
        by_cases hjeq : j = j₀
        · subst hjeq; simp only [u₂, ↓reduceIte]; exact Nat.mod_lt _ hrj_pos
        · have hne2 : j ≠ j₀ - 1 := by omega
          simp only [u₂, hjeq, hne2, ↓reduceIte]
          exact hu₁_lt j (by omega) h2
      · rw [← hu₁_sum]
        have hsplit : ∀ f : Nat → Nat,
            ((List.range' 0 (k + 1)).map (fun t => f t * rowL p q x t)).sum =
            ((List.range' 0 (j₀ - 1)).map (fun t => f t * rowL p q x t)).sum +
            f (j₀ - 1) * rowL p q x (j₀ - 1) +
            f j₀ * rowL p q x j₀ +
            ((List.range' (j₀ + 1) (k - j₀)).map (fun t => f t * rowL p q x t)).sum := by
          intro f
          have hlen : k + 1 = (j₀ - 1) + (1 + (1 + (k - j₀))) := by omega
          conv => lhs; rw [hlen, ← List.range'_append, ← List.range'_append, ← List.range'_append]
          simp only [List.map_append, List.sum_append, Nat.zero_add, Nat.one_mul,
            show j₀ - 1 + 1 = j₀ by omega, List.range'_succ, List.range'_zero,
            List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
          omega
        rw [hsplit u₂, hsplit u₁]
        have hlow : ((List.range' 0 (j₀ - 1)).map (fun t => u₂ t * rowL p q x t)).sum =
            ((List.range' 0 (j₀ - 1)).map (fun t => u₁ t * rowL p q x t)).sum := by
          congr 1; apply List.map_congr_left; intro t ht
          rw [List.mem_range'] at ht
          have hne1 : t ≠ j₀ := by omega
          have hne2 : t ≠ j₀ - 1 := by omega
          simp [u₂, hne1, hne2]
        have hhigh : ((List.range' (j₀ + 1) (k - j₀)).map (fun t => u₂ t * rowL p q x t)).sum =
            ((List.range' (j₀ + 1) (k - j₀)).map (fun t => u₁ t * rowL p q x t)).sum := by
          congr 1; apply List.map_congr_left; intro t ht
          rw [List.mem_range'] at ht
          have hne1 : t ≠ j₀ := by omega
          have hne2 : t ≠ j₀ - 1 := by omega
          simp [u₂, hne1, hne2]
        rw [hlow, hhigh]
        have hu2_j0 : u₂ j₀ = u₁ j₀ % rj := by simp [u₂]
        have hu2_jp : u₂ (j₀ - 1) = u₁ (j₀ - 1) + p * (u₁ j₀ / rj) := by
          have hne : j₀ - 1 ≠ j₀ := by omega
          simp [u₂, hne]
        rw [hu2_j0, hu2_jp]
        have hcarry : (u₁ j₀ / rj) * (rj * rowL p q x j₀) =
            (p * (u₁ j₀ / rj)) * rowL p q x (j₀ - 1) := by
          rw [rowR_mul_rowL hp hq hj1, Nat.mul_left_comm, ← Nat.mul_assoc]
        have hdiv : u₁ j₀ = (u₁ j₀ % rj) + (u₁ j₀ / rj) * rj := by
          have := Nat.div_add_mod (u₁ j₀) rj
          rw [Nat.mul_comm] at this; omega
        have hmid : (u₁ (j₀ - 1) + p * (u₁ j₀ / rj)) * rowL p q x (j₀ - 1) + (u₁ j₀ % rj) * rowL p q x j₀ =
            u₁ (j₀ - 1) * rowL p q x (j₀ - 1) + u₁ j₀ * rowL p q x j₀ := by
          conv => rhs; rw [hdiv]
          rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc (u₁ j₀ / rj), hcarry]
          omega
        omega
  obtain ⟨u', hu', hsum⟩ := haux k (Nat.le_refl k)
  exact ⟨u', fun j h1 h2 => hu' j (by omega) h2, hsum⟩

/-! ### The 10-line Carry-Shift Lemma: `m_k(R') + p * L_k` is boundedly representable -/

theorem prefix_canonical_plus_pL_bounded {p q x : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (B : Nat → Nat) :
    ∀ (k : Nat) (c : Nat → Nat),
    p ≤ B 0 →
    (∀ j, 1 ≤ j → j ≤ k → p - 1 ≤ B j) →
    (∀ j, 1 ≤ j → j ≤ k → rowR p q x j - 1 ≤ B j) →
    (∀ j, 1 ≤ j → j ≤ k → c j < rowR p q x j) →
    ∃ d : Nat → Nat,
      (∀ j ≤ k, d j ≤ B j) ∧
      ((List.range' 0 (k + 1)).map (fun j => d j * rowL p q x j)).sum =
      ((List.range' 1 k).map (fun j => c j * rowL p q x j)).sum + p * rowL p q x k := by
  intro k
  induction k with
  | zero =>
    intro c hB0 _ _ _
    refine ⟨fun _ => p, fun j hj => (show j = 0 by omega) ▸ hB0, ?_⟩
    simp
  | succ k ih =>
    intro c hB0 hBp hBr hc
    have hrange0 : List.range' 0 (k + 2) = List.range' 0 (k + 1) ++ [k + 1] := by
      have := List.range'_append (s := 0) (m := k + 1) (n := 1) (step := 1)
      simpa [Nat.zero_add, Nat.one_mul] using this.symm
    have hrange1 : List.range' 1 (k + 1) = List.range' 1 k ++ [k + 1] := by
      have := List.range'_append (s := 1) (m := k) (n := 1) (step := 1)
      simpa [Nat.one_mul, Nat.add_comm 1 k] using this.symm
    by_cases hfit : c (k + 1) + p ≤ B (k + 1)
    · -- No carry needed!
      let d : Nat → Nat := fun j =>
        if j = 0 then 0
        else if j = k + 1 then c (k + 1) + p
        else c j
      refine ⟨d, ?_, ?_⟩
      · intro j hj
        by_cases hj0 : j = 0
        · subst hj0; simp [d]
        · by_cases hjk : j = k + 1
          · subst hjk; simp [d, hfit]
          · simp only [d, hj0, hjk, ↓reduceIte]
            have h1 := hc j (by omega) (by omega)
            have h2 := hBr j (by omega) (by omega)
            omega
      · rw [hrange0, hrange1, List.map_append, List.sum_append, List.map_append, List.sum_append]
        have hlow : ((List.range' 0 (k + 1)).map (fun j => d j * rowL p q x j)).sum =
            ((List.range' 1 k).map (fun j => c j * rowL p q x j)).sum := by
          rw [List.range'_succ, List.map_cons, List.sum_cons]
          have hd0 : d 0 = 0 := by simp [d]
          rw [hd0, Nat.zero_mul, Nat.zero_add]
          congr 1; apply List.map_congr_left; intro j hj
          rw [List.mem_range'] at hj
          have hne0 : j ≠ 0 := by omega
          have hnek : j ≠ k + 1 := by omega
          simp [d, hne0, hnek]
        rw [hlow]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        have hdk : d (k + 1) = c (k + 1) + p := by simp [d]
        rw [hdk, Nat.add_mul]
        omega
    · -- Carry `r_{k+1}` down to row `k`!
      have hr_le_B := hBr (k + 1) (by omega) (Nat.le_refl _)
      have hc_lt := hc (k + 1) (by omega) (Nat.le_refl _)
      have hBp_k1 := hBp (k + 1) (by omega) (Nat.le_refl _)
      have hr_le : rowR p q x (k + 1) ≤ c (k + 1) + p := by omega
      let dk1 := c (k + 1) + p - rowR p q x (k + 1)
      have hdk1_le : dk1 ≤ B (k + 1) := by omega
      obtain ⟨d0, hd0_le, hd0_sum⟩ := ih c hB0
        (fun j h1 h2 => hBp j h1 (by omega))
        (fun j h1 h2 => hBr j h1 (by omega))
        (fun j h1 h2 => hc j h1 (by omega))
      let d : Nat → Nat := fun j => if j = k + 1 then dk1 else d0 j
      refine ⟨d, ?_, ?_⟩
      · intro j hj
        by_cases hjk : j = k + 1
        · subst hjk; simp [d, hdk1_le]
        · simp [d, hjk]; exact hd0_le j (by omega)
      · rw [hrange0, hrange1, List.map_append, List.sum_append, List.map_append, List.sum_append]
        have hlow : ((List.range' 0 (k + 1)).map (fun j => d j * rowL p q x j)).sum =
            ((List.range' 0 (k + 1)).map (fun j => d0 j * rowL p q x j)).sum := by
          congr 1; apply List.map_congr_left; intro j hj
          rw [List.mem_range'] at hj
          have hnek : j ≠ k + 1 := by omega
          simp [d, hnek]
        rw [hlow, hd0_sum]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, d, ↓reduceIte]
        have hcarry := rowR_mul_rowL (p := p) (q := q) (x := x) (j := k + 1) hp hq (by omega)
        have hsub : k + 1 - 1 = k := by omega
        rw [hsub] at hcarry
        have hdk_eq : dk1 + rowR p q x (k + 1) = c (k + 1) + p := by omega
        have hmul : dk1 * rowL p q x (k + 1) + rowR p q x (k + 1) * rowL p q x (k + 1) =
            (c (k + 1) + p) * rowL p q x (k + 1) := by
          rw [← Nat.add_mul, hdk_eq]
        rw [hcarry, Nat.add_mul] at hmul
        omega

/-! ### Main Interval Lemma: Any target between lower and upper witnesses is boundedly representable -/

theorem interval_between_lower_and_upper {p q x : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hcop : Nat.Coprime p q) (B : Nat → Nat) :
    ∀ (k T : Nat),
    p ≤ B 0 →
    (∀ j, 1 ≤ j → j < k → p - 1 ≤ B j) →
    (∀ j, 1 ≤ j → j ≤ k → rowR p q x j - 1 ≤ B j) →
    (∃ u : Nat → Nat,
      ((List.range' 0 (k + 1)).map (fun j => u j * rowL p q x j)).sum ≤ T ∧
      ((List.range' 0 (k + 1)).map (fun j => u j * rowL p q x j)).sum % rowS p q x 0 = T % rowS p q x 0) →
    (∃ h : Nat → Nat,
      (∀ j ≤ k, h j ≤ B j) ∧
      T ≤ ((List.range' 0 (k + 1)).map (fun j => h j * rowL p q x j)).sum ∧
      ((List.range' 0 (k + 1)).map (fun j => h j * rowL p q x j)).sum % rowS p q x 0 = T % rowS p q x 0) →
    ∃ d : Nat → Nat,
      (∀ j ≤ k, d j ≤ B j) ∧
      ((List.range' 0 (k + 1)).map (fun j => d j * rowL p q x j)).sum = T := by
  intro k
  induction k with
  | zero =>
    intro T hB0 _ _ _ ⟨h, hh_le, hh_ge, hh_mod⟩
    simp only [List.range'_succ, List.range'_zero, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero] at hh_ge hh_mod
    unfold rowL at hh_ge hh_mod
    rw [Nat.pow_zero, Nat.one_mul] at hh_ge hh_mod
    have hs0_pos : 0 < rowS p q x 0 := rowS_pos hq
    have hTmod : T % rowS p q x 0 = 0 := by
      rw [← hh_mod, Nat.mul_mod_left]
    have hdvd : rowS p q x 0 ∣ T := Nat.dvd_of_mod_eq_zero hTmod
    let d0 := T / rowS p q x 0
    have hd0_mul : d0 * rowS p q x 0 = T := by rw [Nat.mul_comm]; exact Nat.mul_div_cancel' hdvd
    have hd0_le : d0 ≤ h 0 := by
      have : d0 * rowS p q x 0 ≤ h 0 * rowS p q x 0 := by rw [hd0_mul]; exact hh_ge
      exact Nat.le_of_mul_le_mul_right this hs0_pos
    have hd0_B : d0 ≤ B 0 := Nat.le_trans hd0_le (hh_le 0 (Nat.le_refl 0))
    refine ⟨fun _ => d0, fun j hj => (show j = 0 by omega) ▸ hd0_B, ?_⟩
    simp only [List.range'_succ, List.range'_zero, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero]
    unfold rowL; rw [Nat.pow_zero, Nat.one_mul]; exact hd0_mul
  | succ k ih =>
    intro T hB0 hBp hBr ⟨u_raw, hu_le, hu_mod⟩ ⟨h, hh_le, hh_ge, hh_mod⟩
    -- Carry-reduce `u_raw` so `u (k + 1) < r_{k+1}`
    obtain ⟨u, hu_lt, hu_sum⟩ := carry_reduce_prefix hp hq (k + 1) u_raw
    rw [← hu_sum] at hu_le hu_mod
    have hrange : List.range' 0 (k + 2) = List.range' 0 (k + 1) ++ [k + 1] := by
      have := List.range'_append (s := 0) (m := k + 1) (n := 1) (step := 1)
      simpa [Nat.zero_add, Nat.one_mul] using this.symm
    let s0 := rowS p q x 0
    let sk := rowS p q x k
    let sk1 := rowS p q x (k + 1)
    let rk1 := rowR p q x (k + 1)
    let Lk1 := rowL p q x (k + 1)
    have hsk_dvd_s0 : sk ∣ s0 := rowS_dvd_rowS hp hq (Nat.zero_le k)
    have hsk_eq : rk1 * sk1 = sk := rowR_mul_rowS hp hq (by omega)
    -- Every sum of rows `0..k` is divisible by `s_k`
    have hlow_dvd_sk : ∀ f : Nat → Nat,
        sk ∣ ((List.range' 0 (k + 1)).map (fun j => f j * rowL p q x j)).sum := by
      intro f
      have haux : ∀ L : List Nat, (∀ j ∈ L, j ≤ k) →
          sk ∣ (L.map (fun j => f j * rowL p q x j)).sum := by
        intro L; induction L with
        | nil => intro _; simp
        | cons a as ihl =>
          intro hall
          rw [List.map_cons, List.sum_cons]
          apply Nat.dvd_add
          · have ha : a ≤ k := hall a (List.mem_cons_self ..)
            unfold rowL
            exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left_of_dvd (rowS_dvd_rowS hp hq ha) _) _
          · exact ihl (fun j hj => hall j (List.mem_cons_of_mem a hj))
      exact haux _ (fun j hj => by rw [List.mem_range'] at hj; omega)
    -- Therefore `u (k + 1) * Lk1 ≡ T ≡ h (k + 1) * Lk1 (mod s_k)`
    have hmod_sk : ∀ f : Nat → Nat,
        ((List.range' 0 (k + 2)).map (fun j => f j * rowL p q x j)).sum % sk =
        (f (k + 1) * Lk1) % sk := by
      intro f
      rw [hrange, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (hlow_dvd_sk f), Nat.zero_add, Nat.mod_mod]
    have hu_mod_sk : (u (k + 1) * Lk1) % sk = T % sk := by
      have := congrArg (· % sk) hu_mod
      rwa [Nat.mod_mod_of_dvd _ hsk_dvd_s0, Nat.mod_mod_of_dvd _ hsk_dvd_s0, hmod_sk] at this
    have hh_mod_sk : (h (k + 1) * Lk1) % sk = T % sk := by
      have := congrArg (· % sk) hh_mod
      rwa [Nat.mod_mod_of_dvd _ hsk_dvd_s0, Nat.mod_mod_of_dvd _ hsk_dvd_s0, hmod_sk] at this
    have huh_mod_sk : (u (k + 1) * Lk1) % sk = (h (k + 1) * Lk1) % sk :=
      hu_mod_sk.trans hh_mod_sk.symm
    -- Deduce `h (k + 1) % rk1 = u (k + 1)`
    have hmod_rk1 : h (k + 1) % rk1 = u (k + 1) := by
      dsimp only [Lk1] at huh_mod_sk
      unfold rowL at huh_mod_sk
      rw [← hsk_eq] at huh_mod_sk
      have hre1 : u (k + 1) * (p ^ (k + 1) * sk1) = (p ^ (k + 1) * u (k + 1)) * sk1 := by
        rw [← Nat.mul_assoc, Nat.mul_comm (u (k + 1))]
      have hre2 : h (k + 1) * (p ^ (k + 1) * sk1) = (p ^ (k + 1) * h (k + 1)) * sk1 := by
        rw [← Nat.mul_assoc, Nat.mul_comm (h (k + 1))]
      rw [hre1, hre2, Nat.mul_mod_mul_right, Nat.mul_mod_mul_right] at huh_mod_sk
      have hmul_eq : (p ^ (k + 1) * u (k + 1)) % rk1 = (p ^ (k + 1) * h (k + 1)) % rk1 :=
        Nat.eq_of_mul_eq_mul_right (rowS_pos hq) huh_mod_sk
      have hmul_eq' : (p ^ (k + 1) * u (k + 1)) % rk1 = (p ^ (k + 1) * (h (k + 1) % rk1)) % rk1 := by
        rw [Nat.mul_mod _ (h (k + 1) % rk1), Nat.mod_mod, ← Nat.mul_mod, hmul_eq]
      have hcop_k1 : Nat.Coprime (p ^ (k + 1)) rk1 := (coprime_pow_left hcop (k + 1)).pow_right _
      have hu_lt' := hu_lt (k + 1) (by omega) (Nat.le_refl _)
      have hrk1_pos : 0 < rk1 := Nat.pow_pos (by omega)
      have hh_lt' : h (k + 1) % rk1 < rk1 := Nat.mod_lt (h (k + 1)) hrk1_pos
      have hu_lt'' : u (k + 1) < rk1 := hu_lt'
      by_cases hle : u (k + 1) ≤ h (k + 1) % rk1
      · have hdvd : rk1 ∣ p ^ (k + 1) * (h (k + 1) % rk1 - u (k + 1)) := by
          rw [Nat.mul_sub]
          exact dvd_sub_of_mod_eq (Nat.mul_le_mul_left _ hle) hmul_eq'.symm
        have hdvd2 := hcop_k1.symm.dvd_of_dvd_mul_left hdvd
        have h0 := Nat.eq_zero_of_dvd_of_lt hdvd2 (by omega)
        omega
      · have hdvd : rk1 ∣ p ^ (k + 1) * (u (k + 1) - h (k + 1) % rk1) := by
          rw [Nat.mul_sub]
          exact dvd_sub_of_mod_eq (Nat.mul_le_mul_left _ (by omega)) hmul_eq'
        have hdvd2 := hcop_k1.symm.dvd_of_dvd_mul_left hdvd
        have h0 := Nat.eq_zero_of_dvd_of_lt hdvd2 (by omega)
        omega
    have hu_le_h : u (k + 1) ≤ h (k + 1) := by
      have := Nat.mod_le (h (k + 1)) rk1; omega
    let t_hi := (h (k + 1) - u (k + 1)) / rk1
    have ht_hi_eq : u (k + 1) + t_hi * rk1 = h (k + 1) := by
      have hdiv := Nat.div_add_mod (h (k + 1)) rk1
      have hrk1_pos : 0 < rk1 := Nat.pow_pos (by omega)
      have hsub : (h (k + 1) - u (k + 1)) / rk1 = h (k + 1) / rk1 := by
        have : h (k + 1) - u (k + 1) = rk1 * (h (k + 1) / rk1) := by omega
        rw [this, Nat.mul_div_right _ hrk1_pos]
      dsimp only [t_hi]; rw [hsub, Nat.mul_comm]; omega
    -- Define predicate `P t`: upper witness exists at digit `u (k + 1) + t * rk1`
    let P : Nat → Prop := fun t =>
      ∃ h' : Nat → Nat, (∀ j ≤ k, h' j ≤ B j) ∧
        T ≤ ((List.range' 0 (k + 1)).map (fun j => h' j * rowL p q x j)).sum + (u (k + 1) + t * rk1) * Lk1 ∧
        (((List.range' 0 (k + 1)).map (fun j => h' j * rowL p q x j)).sum + (u (k + 1) + t * rk1) * Lk1) % s0 = T % s0
    have hP_hi : P t_hi := by
      refine ⟨h, fun j hj => hh_le j (by omega), ?_, ?_⟩
      · rw [ht_hi_eq]
        rw [hrange, List.map_append, List.sum_append] at hh_ge
        simpa using hh_ge
      · rw [ht_hi_eq]
        rw [hrange, List.map_append, List.sum_append] at hh_mod
        simpa using hh_mod
    -- Find least `t₀ ≤ t_hi` such that `P t₀` holds!
    have hex_min : ∃ t₀ ≤ t_hi, P t₀ ∧ (∀ t < t₀, ¬ P t) := by
      have haux : ∀ m : Nat, P m → ∃ t₀ ≤ m, P t₀ ∧ (∀ t < t₀, ¬ P t) := by
        intro m; induction m using Nat.strongRecOn with
        | ind m ihm =>
          intro hPm
          by_cases hprev : ∃ t < m, P t
          · obtain ⟨t, htm, hPt⟩ := hprev
            obtain ⟨t₀, ht₀, hPt₀, hmin⟩ := ihm t htm hPt
            exact ⟨t₀, by omega, hPt₀, hmin⟩
          · exact ⟨m, Nat.le_refl m, hPm, fun t htm hPt => hprev ⟨t, htm, hPt⟩⟩
      exact haux t_hi hP_hi
    obtain ⟨t₀, ht₀_le, ⟨h', hh'_le, hh'_ge, hh'_mod⟩, hmin⟩ := hex_min
    let dk1 := u (k + 1) + t₀ * rk1
    have hdk1_le : dk1 ≤ B (k + 1) := by
      have hle1 : dk1 ≤ h (k + 1) := by
        rw [← ht_hi_eq]; exact Nat.add_le_add_left (Nat.mul_le_mul_right rk1 ht₀_le) _
      exact Nat.le_trans hle1 (hh_le (k + 1) (Nat.le_refl _))
    -- Construct a lower witness `u'` on `0..k` for `T - dk1 * Lk1` AND prove `dk1 * Lk1 ≤ T`!
    have hlower : dk1 * Lk1 ≤ T ∧ ∃ u' : Nat → Nat,
        ((List.range' 0 (k + 1)).map (fun j => u' j * rowL p q x j)).sum ≤ T - dk1 * Lk1 ∧
        ((List.range' 0 (k + 1)).map (fun j => u' j * rowL p q x j)).sum % s0 = (T - dk1 * Lk1) % s0 := by
      cases t₀ with
      | zero =>
        have hdk1_eq : dk1 = u (k + 1) := by simp [dk1]
        rw [hrange, List.map_append, List.sum_append] at hu_le hu_mod
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hu_le hu_mod
        rw [hdk1_eq]
        change u (k + 1) * rowL p q x (k + 1) ≤ T ∧ ∃ u' : Nat → Nat,
          ((List.range' 0 (k + 1)).map (fun j => u' j * rowL p q x j)).sum ≤ T - u (k + 1) * rowL p q x (k + 1) ∧
          ((List.range' 0 (k + 1)).map (fun j => u' j * rowL p q x j)).sum % s0 = (T - u (k + 1) * rowL p q x (k + 1)) % s0
        refine ⟨by omega, u, by omega, ?_⟩
        -- `(U_low + u_{k+1} * rowL p q x (k + 1)) % s0 = T % s0` and `u_{k+1} * rowL p q x (k + 1) ≤ T` => `U_low % s0 = (T - u_{k+1} * rowL p q x (k + 1)) % s0`
        have hs0_pos : 0 < s0 := rowS_pos hq
        have hT_eq : T = (T - u (k + 1) * rowL p q x (k + 1)) + u (k + 1) * rowL p q x (k + 1) := by omega
        conv at hu_mod => rhs; rw [hT_eq]
        rw [Nat.add_mod, Nat.add_mod (T - _)] at hu_mod
        have ha := Nat.mod_lt ((List.range' 0 (k + 1)).map (fun j => u j * rowL p q x j)).sum hs0_pos
        have hb := Nat.mod_lt (T - u (k + 1) * rowL p q x (k + 1)) hs0_pos
        have hc := Nat.mod_lt (u (k + 1) * rowL p q x (k + 1)) hs0_pos
        by_cases h1 : ((List.range' 0 (k + 1)).map (fun j => u j * rowL p q x j)).sum % s0 + (u (k + 1) * rowL p q x (k + 1)) % s0 < s0 <;>
        by_cases h2 : (T - u (k + 1) * rowL p q x (k + 1)) % s0 + (u (k + 1) * rowL p q x (k + 1)) % s0 < s0
        · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hu_mod; omega
        · rw [Nat.mod_eq_of_lt h1] at hu_mod
          have hsub : ((T - u (k + 1) * rowL p q x (k + 1)) % s0 + (u (k + 1) * rowL p q x (k + 1)) % s0) % s0 =
              (T - u (k + 1) * rowL p q x (k + 1)) % s0 + (u (k + 1) * rowL p q x (k + 1)) % s0 - s0 := by
            have : (T - u (k + 1) * rowL p q x (k + 1)) % s0 + (u (k + 1) * rowL p q x (k + 1)) % s0 =
                ((T - u (k + 1) * rowL p q x (k + 1)) % s0 + (u (k + 1) * rowL p q x (k + 1)) % s0 - s0) + s0 := by omega
            conv => lhs; rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hsub] at hu_mod; omega
        · rw [Nat.mod_eq_of_lt h2] at hu_mod
          have hsub : (((List.range' 0 (k + 1)).map (fun j => u j * rowL p q x j)).sum % s0 + (u (k + 1) * rowL p q x (k + 1)) % s0) % s0 =
              ((List.range' 0 (k + 1)).map (fun j => u j * rowL p q x j)).sum % s0 + (u (k + 1) * rowL p q x (k + 1)) % s0 - s0 := by
            have : ((List.range' 0 (k + 1)).map (fun j => u j * rowL p q x j)).sum % s0 + (u (k + 1) * rowL p q x (k + 1)) % s0 =
                (((List.range' 0 (k + 1)).map (fun j => u j * rowL p q x j)).sum % s0 + (u (k + 1) * rowL p q x (k + 1)) % s0 - s0) + s0 := by omega
            conv => lhs; rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hsub] at hu_mod; omega
        · have hsub1 : (((List.range' 0 (k + 1)).map (fun j => u j * rowL p q x j)).sum % s0 + (u (k + 1) * rowL p q x (k + 1)) % s0) % s0 =
              ((List.range' 0 (k + 1)).map (fun j => u j * rowL p q x j)).sum % s0 + (u (k + 1) * rowL p q x (k + 1)) % s0 - s0 := by
            have : ((List.range' 0 (k + 1)).map (fun j => u j * rowL p q x j)).sum % s0 + (u (k + 1) * rowL p q x (k + 1)) % s0 =
                (((List.range' 0 (k + 1)).map (fun j => u j * rowL p q x j)).sum % s0 + (u (k + 1) * rowL p q x (k + 1)) % s0 - s0) + s0 := by omega
            conv => lhs; rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hsub2 : ((T - u (k + 1) * rowL p q x (k + 1)) % s0 + (u (k + 1) * rowL p q x (k + 1)) % s0) % s0 =
              (T - u (k + 1) * rowL p q x (k + 1)) % s0 + (u (k + 1) * rowL p q x (k + 1)) % s0 - s0 := by
            have : (T - u (k + 1) * rowL p q x (k + 1)) % s0 + (u (k + 1) * rowL p q x (k + 1)) % s0 =
                ((T - u (k + 1) * rowL p q x (k + 1)) % s0 + (u (k + 1) * rowL p q x (k + 1)) % s0 - s0) + s0 := by omega
            conv => lhs; rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hsub1, hsub2] at hu_mod; omega
      | succ t' =>
        -- `P t'` is FALSE! Use `exists_prefix_canonical` + `prefix_canonical_plus_pL_bounded`!
        let R_mod := (T % s0 + s0 - (dk1 * Lk1) % s0) % s0
        have hs0_pos : 0 < s0 := rowS_pos hq
        have hadd_R : (R_mod + dk1 * Lk1) % s0 = T % s0 := by
          have hTlt := Nat.mod_lt T hs0_pos
          have hdlt := Nat.mod_lt (dk1 * Lk1) hs0_pos
          have h1 : (R_mod + (dk1 * Lk1) % s0) % s0 = T % s0 := by
            dsimp only [R_mod]
            rw [Nat.add_mod, Nat.mod_mod (T % s0 + s0 - (dk1 * Lk1) % s0), ← Nat.add_mod]
            have heq : T % s0 + s0 - (dk1 * Lk1) % s0 + (dk1 * Lk1) % s0 = T % s0 + s0 := by omega
            rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hTlt]
          rw [Nat.add_mod, ← Nat.mod_mod (dk1 * Lk1) s0, ← Nat.add_mod, h1]
        have hsk_dvd_R : sk ∣ R_mod := by
          have hdk_mod_sk : (dk1 * Lk1) % sk = T % sk := by
            dsimp only [dk1]
            rw [Nat.add_mul, Nat.mul_assoc, rowR_mul_rowL hp hq (by omega)]
            have hsub : k + 1 - 1 = k := by omega
            rw [hsub]
            have hdvd_pL : sk ∣ (t' + 1) * (p * rowL p q x k) := by
              unfold rowL
              exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left_of_dvd (Nat.dvd_refl sk) _) _) _
            rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd_pL, Nat.add_zero, Nat.mod_mod]
            exact hu_mod_sk
          have h1 : (R_mod + dk1 * Lk1) % sk = T % sk := by
            have := congrArg (· % sk) hadd_R
            rwa [Nat.mod_mod_of_dvd _ hsk_dvd_s0, Nat.mod_mod_of_dvd _ hsk_dvd_s0] at this
          rw [Nat.add_mod, hdk_mod_sk] at h1
          have hsk_pos : 0 < sk := rowS_pos hq
          have hTlt := Nat.mod_lt T hsk_pos
          have hRlt := Nat.mod_lt R_mod hsk_pos
          have h0 : R_mod % sk = 0 := by
            by_cases hsum : R_mod % sk + T % sk < sk
            · rw [Nat.mod_eq_of_lt hsum] at h1; omega
            · have hsub : (R_mod % sk + T % sk) % sk = R_mod % sk + T % sk - sk := by
                have : R_mod % sk + T % sk = (R_mod % sk + T % sk - sk) + sk := by omega
                conv => lhs; rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [hsub] at h1; omega
          exact Nat.dvd_of_mod_eq_zero h0
        obtain ⟨c, hc_lt, hc_mod⟩ := exists_prefix_canonical hp hq hcop k R_mod hsk_dvd_R
        obtain ⟨h'', hh''_le, hh''_sum⟩ := prefix_canonical_plus_pL_bounded hp hq B k c hB0
          (fun j h1 h2 => hBp j h1 (by omega))
          (fun j h1 h2 => hBr j h1 (by omega))
          hc_lt
        have hstep_eq : ((List.range' 0 (k + 1)).map (fun j => h'' j * rowL p q x j)).sum +
            (u (k + 1) + t' * rk1) * Lk1 =
            ((List.range' 1 k).map (fun j => c j * rowL p q x j)).sum + dk1 * Lk1 := by
          rw [hh''_sum]
          have hcarry := rowR_mul_rowL (p := p) (q := q) (x := x) (j := k + 1) hp hq (by omega)
          have hsub : k + 1 - 1 = k := by omega
          rw [hsub] at hcarry
          have hdk_step : dk1 * Lk1 = (u (k + 1) + t' * rk1) * Lk1 + p * rowL p q x k := by
            dsimp only [dk1]
            have : u (k + 1) + (t' + 1) * rk1 = (u (k + 1) + t' * rk1) + rk1 := by
              rw [Nat.add_mul, Nat.one_mul]; omega
            rw [this, Nat.add_mul, hcarry]
          omega
        have hstep_mod : (((List.range' 0 (k + 1)).map (fun j => h'' j * rowL p q x j)).sum +
            (u (k + 1) + t' * rk1) * Lk1) % s0 = T % s0 := by
          rw [hstep_eq, Nat.add_mod, hc_mod, ← Nat.add_mod, hadd_R]
        -- Since `¬ P t'`, we MUST have `T > ∑ c_j L_j + dk1 * Lk1`!
        have hlt_T : ((List.range' 1 k).map (fun j => c j * rowL p q x j)).sum + dk1 * Lk1 < T := by
          apply Classical.byContradiction
          intro hge
          apply hmin t' (by omega)
          refine ⟨h'', hh''_le, ?_, hstep_mod⟩
          rw [hstep_eq]; omega
        let u' : Nat → Nat := fun j => if j = 0 then 0 else c j
        have hu'_sum : ((List.range' 0 (k + 1)).map (fun j => u' j * rowL p q x j)).sum =
            ((List.range' 1 k).map (fun j => c j * rowL p q x j)).sum := by
          rw [List.range'_succ, List.map_cons, List.sum_cons]
          simp only [u', ↓reduceIte, Nat.zero_mul, Nat.zero_add]
          congr 1; apply List.map_congr_left; intro j hj
          rw [List.mem_range'] at hj
          have hne : j ≠ 0 := by omega
          simp [hne]
        refine ⟨by omega, u', by rw [hu'_sum]; omega, ?_⟩
        rw [hu'_sum]
        have hmod_sum : (((List.range' 1 k).map (fun j => c j * rowL p q x j)).sum + dk1 * Lk1) % s0 = T % s0 := by
          rw [← hstep_eq]; exact hstep_mod
        have hT_eq : T = (T - dk1 * Lk1) + dk1 * Lk1 := by omega
        conv at hmod_sum => rhs; rw [hT_eq]
        rw [Nat.add_mod, Nat.add_mod (T - _)] at hmod_sum
        have ha := Nat.mod_lt ((List.range' 1 k).map (fun j => c j * rowL p q x j)).sum hs0_pos
        have hb := Nat.mod_lt (T - dk1 * Lk1) hs0_pos
        have hc' := Nat.mod_lt (dk1 * Lk1) hs0_pos
        by_cases h1 : ((List.range' 1 k).map (fun j => c j * rowL p q x j)).sum % s0 + (dk1 * Lk1) % s0 < s0 <;>
        by_cases h2 : (T - dk1 * Lk1) % s0 + (dk1 * Lk1) % s0 < s0
        · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod_sum; omega
        · rw [Nat.mod_eq_of_lt h1] at hmod_sum
          have hsub : ((T - dk1 * Lk1) % s0 + (dk1 * Lk1) % s0) % s0 =
              (T - dk1 * Lk1) % s0 + (dk1 * Lk1) % s0 - s0 := by
            have : (T - dk1 * Lk1) % s0 + (dk1 * Lk1) % s0 =
                ((T - dk1 * Lk1) % s0 + (dk1 * Lk1) % s0 - s0) + s0 := by omega
            conv => lhs; rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hsub] at hmod_sum; omega
        · rw [Nat.mod_eq_of_lt h2] at hmod_sum
          have hsub : (((List.range' 1 k).map (fun j => c j * rowL p q x j)).sum % s0 + (dk1 * Lk1) % s0) % s0 =
              ((List.range' 1 k).map (fun j => c j * rowL p q x j)).sum % s0 + (dk1 * Lk1) % s0 - s0 := by
            have : ((List.range' 1 k).map (fun j => c j * rowL p q x j)).sum % s0 + (dk1 * Lk1) % s0 =
                (((List.range' 1 k).map (fun j => c j * rowL p q x j)).sum % s0 + (dk1 * Lk1) % s0 - s0) + s0 := by omega
            conv => lhs; rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hsub] at hmod_sum; omega
        · have hsub1 : (((List.range' 1 k).map (fun j => c j * rowL p q x j)).sum % s0 + (dk1 * Lk1) % s0) % s0 =
              ((List.range' 1 k).map (fun j => c j * rowL p q x j)).sum % s0 + (dk1 * Lk1) % s0 - s0 := by
            have : ((List.range' 1 k).map (fun j => c j * rowL p q x j)).sum % s0 + (dk1 * Lk1) % s0 =
                (((List.range' 1 k).map (fun j => c j * rowL p q x j)).sum % s0 + (dk1 * Lk1) % s0 - s0) + s0 := by omega
            conv => lhs; rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hsub2 : ((T - dk1 * Lk1) % s0 + (dk1 * Lk1) % s0) % s0 =
              (T - dk1 * Lk1) % s0 + (dk1 * Lk1) % s0 - s0 := by
            have : (T - dk1 * Lk1) % s0 + (dk1 * Lk1) % s0 =
                ((T - dk1 * Lk1) % s0 + (dk1 * Lk1) % s0 - s0) + s0 := by omega
            conv => lhs; rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hsub1, hsub2] at hmod_sum; omega
    obtain ⟨hdk1_le_T, u', hu'_le, hu'_mod⟩ := hlower
    -- Also show `h'` is an upper witness for `T - dk1 * Lk1`!
    have hh'_mod' : ((List.range' 0 (k + 1)).map (fun j => h' j * rowL p q x j)).sum % s0 = (T - dk1 * Lk1) % s0 := by
      have hs0_pos : 0 < s0 := rowS_pos hq
      have hT_eq : T = (T - dk1 * Lk1) + dk1 * Lk1 := by omega
      conv at hh'_mod => rhs; rw [hT_eq]
      rw [Nat.add_mod, Nat.add_mod (T - _)] at hh'_mod
      have ha := Nat.mod_lt ((List.range' 0 (k + 1)).map (fun j => h' j * rowL p q x j)).sum hs0_pos
      have hb := Nat.mod_lt (T - dk1 * Lk1) hs0_pos
      have hc' := Nat.mod_lt (dk1 * Lk1) hs0_pos
      by_cases h1 : ((List.range' 0 (k + 1)).map (fun j => h' j * rowL p q x j)).sum % s0 + (dk1 * Lk1) % s0 < s0 <;>
      by_cases h2 : (T - dk1 * Lk1) % s0 + (dk1 * Lk1) % s0 < s0
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hh'_mod; omega
      · rw [Nat.mod_eq_of_lt h1] at hh'_mod
        have hsub : ((T - dk1 * Lk1) % s0 + (dk1 * Lk1) % s0) % s0 =
            (T - dk1 * Lk1) % s0 + (dk1 * Lk1) % s0 - s0 := by
          have : (T - dk1 * Lk1) % s0 + (dk1 * Lk1) % s0 =
              ((T - dk1 * Lk1) % s0 + (dk1 * Lk1) % s0 - s0) + s0 := by omega
          conv => lhs; rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hsub] at hh'_mod; omega
      · rw [Nat.mod_eq_of_lt h2] at hh'_mod
        have hsub : (((List.range' 0 (k + 1)).map (fun j => h' j * rowL p q x j)).sum % s0 + (dk1 * Lk1) % s0) % s0 =
            ((List.range' 0 (k + 1)).map (fun j => h' j * rowL p q x j)).sum % s0 + (dk1 * Lk1) % s0 - s0 := by
          have : ((List.range' 0 (k + 1)).map (fun j => h' j * rowL p q x j)).sum % s0 + (dk1 * Lk1) % s0 =
              (((List.range' 0 (k + 1)).map (fun j => h' j * rowL p q x j)).sum % s0 + (dk1 * Lk1) % s0 - s0) + s0 := by omega
          conv => lhs; rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hsub] at hh'_mod; omega
      · have hsub1 : (((List.range' 0 (k + 1)).map (fun j => h' j * rowL p q x j)).sum % s0 + (dk1 * Lk1) % s0) % s0 =
            ((List.range' 0 (k + 1)).map (fun j => h' j * rowL p q x j)).sum % s0 + (dk1 * Lk1) % s0 - s0 := by
          have : ((List.range' 0 (k + 1)).map (fun j => h' j * rowL p q x j)).sum % s0 + (dk1 * Lk1) % s0 =
              (((List.range' 0 (k + 1)).map (fun j => h' j * rowL p q x j)).sum % s0 + (dk1 * Lk1) % s0 - s0) + s0 := by omega
          conv => lhs; rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hsub2 : ((T - dk1 * Lk1) % s0 + (dk1 * Lk1) % s0) % s0 =
            (T - dk1 * Lk1) % s0 + (dk1 * Lk1) % s0 - s0 := by
          have : (T - dk1 * Lk1) % s0 + (dk1 * Lk1) % s0 =
              ((T - dk1 * Lk1) % s0 + (dk1 * Lk1) % s0 - s0) + s0 := by omega
          conv => lhs; rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hsub1, hsub2] at hh'_mod; omega
    -- Apply induction hypothesis at `k`!
    obtain ⟨d_low, hd_low_le, hd_low_sum⟩ := ih (T - dk1 * Lk1) hB0
      (fun j h1 h2 => hBp j h1 (by omega))
      (fun j h1 h2 => hBr j h1 (by omega))
      ⟨u', hu'_le, hu'_mod⟩
      ⟨h', hh'_le, by dsimp only [dk1] at *; omega, hh'_mod'⟩
    let d : Nat → Nat := fun j => if j = k + 1 then dk1 else d_low j
    refine ⟨d, ?_, ?_⟩
    · intro j hj
      by_cases hjk : j = k + 1
      · subst hjk; simp [d, hdk1_le]
      · simp [d, hjk]; exact hd_low_le j (by omega)
    · rw [hrange, List.map_append, List.sum_append]
      have hlow : ((List.range' 0 (k + 1)).map (fun j => d j * rowL p q x j)).sum =
          ((List.range' 0 (k + 1)).map (fun j => d_low j * rowL p q x j)).sum := by
        congr 1; apply List.map_congr_left; intro j hj
        rw [List.mem_range'] at hj
        have hnek : j ≠ k + 1 := by omega
        simp [d, hnek]
      rw [hlow, hd_low_sum]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, d, ↓reduceIte]
      change T - dk1 * rowL p q x (k + 1) + dk1 * rowL p q x (k + 1) = T
      have hle : dk1 * rowL p q x (k + 1) ≤ T := hdk1_le_T
      omega

/-! ### Row capacities in `[a, P * a)` and Theorem 2 (`thm:uniform`) -/

/-- Number of available `q`-powers in row `j` strictly below `P * a`:
    `maxK p q a j = ceilLog q ((P * a + L_j - 1) / L_j)`. -/
def rowMaxK (p q a j : Nat) : Nat :=
  ceilLog q ((leastPowGt p q * a + rowL p q a j - 1) / rowL p q a j)

/-- Row capacity `B_j = q^{maxK_j} - 1`. -/
def rowCap (p q a j : Nat) : Nat :=
  q ^ rowMaxK p q a j - 1

theorem pow_mul_rowL_lt_of_lt_rowMaxK {p q a j k : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hk : k < rowMaxK p q a j) :
    q ^ k * rowL p q a j < leastPowGt p q * a := by
  have hpos : 0 < rowL p q a j := by
    unfold rowL rowS; exact Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  have hm_pos : 1 ≤ rowMaxK p q a j := by omega
  have ha_gt : 1 < (leastPowGt p q * a + rowL p q a j - 1) / rowL p q a j := by
    apply Classical.byContradiction
    intro hle
    have h0 : rowMaxK p q a j = 0 := by
      have hle' : (leastPowGt p q * a + rowL p q a j - 1) / rowL p q a j ≤ 1 := by omega
      unfold rowMaxK ceilLog; simp [hq, hle']
    omega
  have hpred := pow_ceilLog_pred_lt hq _ ha_gt
  have hkle : k ≤ rowMaxK p q a j - 1 := by omega
  have hqle : q ^ k ≤ q ^ (rowMaxK p q a j - 1) := Nat.pow_le_pow_right (by omega) hkle
  have h1 : q ^ k + 1 ≤ (leastPowGt p q * a + rowL p q a j - 1) / rowL p q a j := by
    unfold rowMaxK at hkle hqle; omega
  have hmul : (q ^ k + 1) * rowL p q a j ≤
      ((leastPowGt p q * a + rowL p q a j - 1) / rowL p q a j) * rowL p q a j :=
    Nat.mul_le_mul_right _ h1
  have hdiv_le : ((leastPowGt p q * a + rowL p q a j - 1) / rowL p q a j) * rowL p q a j ≤
      leastPowGt p q * a + rowL p q a j - 1 := by
    rw [Nat.mul_comm]; exact Nat.mul_div_le _ _
  rw [Nat.add_mul, Nat.one_mul] at hmul
  omega

theorem lt_rowMaxK_of_mul_rowL_lt {p q a j k : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (h : q ^ k * rowL p q a j < leastPowGt p q * a) :
    k < rowMaxK p q a j := by
  have hpos : 0 < rowL p q a j := by
    unfold rowL rowS; exact Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  have hlt : q ^ k < (leastPowGt p q * a + rowL p q a j - 1) / rowL p q a j := by
    have hle : (q ^ k + 1) * rowL p q a j ≤ leastPowGt p q * a + rowL p q a j - 1 := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hdiv := Nat.div_le_div_right (c := rowL p q a j) hle
    rw [Nat.mul_div_cancel _ hpos] at hdiv
    omega
  have hle_pow := le_pow_ceilLog hq ((leastPowGt p q * a + rowL p q a j - 1) / rowL p q a j)
  apply Classical.byContradiction
  intro hge
  have := Nat.pow_le_pow_right (n := q) (by omega) (show rowMaxK p q a j ≤ k by omega)
  unfold rowMaxK at this
  omega

/-- Grouping a valid `(p, q)`-rep with all terms in `[a, P * a)` and `j ≤ J'` yields bounded row coefficients `h_j ≤ B_j`. -/
theorem rep_in_window_as_bounded_comb {p q a J' : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hcop : Nat.Coprime p q) (S : List Nat)
    (hdenom : ∀ w ∈ S, ∃ i j : Nat, j ≤ J' ∧ w = q ^ i * p ^ j)
    (hcnt : ∀ w : Nat, S.count w ≤ q - 1)
    (hge : AllGe a S) (hlt : AllLt (leastPowGt p q * a) S) :
    ∃ h : Nat → Nat,
      (∀ j ≤ J', h j ≤ rowCap p q a j) ∧
      ((List.range' 0 (J' + 1)).map (fun j => h j * rowL p q a j)).sum = S.sum := by
  -- For each row `j`, sum the coefficients `q^{i - e_j}` of elements of `S` in row `j`.
  -- Actually, even cleaner: sum over `k < rowMaxK p q a j` of `S.count (q^(e_j + k) * p^j) * q^k`!
  let h : Nat → Nat := fun j =>
    ((List.range' 0 (rowMaxK p q a j)).map (fun k => S.count (q ^ (rowExp p q a j + k) * p ^ j) * q ^ k)).sum
  refine ⟨h, ?_, ?_⟩
  · -- Prove `h j ≤ q^(rowMaxK p q a j) - 1`
    intro j _
    unfold rowCap
    dsimp only [h]
    have hsum_le : ∀ m : Nat,
        ((List.range' 0 m).map (fun k => S.count (q ^ (rowExp p q a j + k) * p ^ j) * q ^ k)).sum + 1 ≤ q ^ m := by
      intro m; induction m with
      | zero => simp
      | succ m ihm =>
        have hrange : List.range' 0 (m + 1) = List.range' 0 m ++ [m] := by
          have := List.range'_append (s := 0) (m := m) (n := 1) (step := 1)
          simpa [Nat.zero_add, Nat.one_mul] using this.symm
        rw [hrange, List.map_append, List.sum_append]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        have hc := hcnt (q ^ (rowExp p q a j + m) * p ^ j)
        have hmul : S.count (q ^ (rowExp p q a j + m) * p ^ j) * q ^ m ≤ (q - 1) * q ^ m :=
          Nat.mul_le_mul_right _ hc
        rw [Nat.pow_succ, Nat.mul_comm (q ^ m) q]
        have hqm : q * q ^ m = (q - 1) * q ^ m + q ^ m := by
          have : q = (q - 1) + 1 := by omega
          calc q * q ^ m = ((q - 1) + 1) * q ^ m := by rw [← this]
            _ = (q - 1) * q ^ m + q ^ m := by rw [Nat.add_mul, Nat.one_mul]
        omega
    have := hsum_le (rowMaxK p q a j)
    omega
  · -- Prove `∑_{j=0}^{J'} h j * L_j = S.sum` by induction on `S`!
    -- Rewrite LHS as `∑_{j=0}^{J'} ∑_{k=0}^{maxK j - 1} S.count (q^(e_j+k) * p^j) * (q^(e_j+k) * p^j)`.
    have hrow_eq : ∀ (L : List Nat) (j : Nat),
        ((List.range' 0 (rowMaxK p q a j)).map (fun k => L.count (q ^ (rowExp p q a j + k) * p ^ j) * q ^ k)).sum * rowL p q a j =
        ((List.range' 0 (rowMaxK p q a j)).map (fun k => L.count (q ^ (rowExp p q a j + k) * p ^ j) * (q ^ (rowExp p q a j + k) * p ^ j))).sum := by
      intro L j
      have hdist : ∀ (K : List Nat),
          (K.map (fun k => L.count (q ^ (rowExp p q a j + k) * p ^ j) * q ^ k)).sum * rowL p q a j =
          (K.map (fun k => L.count (q ^ (rowExp p q a j + k) * p ^ j) * (q ^ (rowExp p q a j + k) * p ^ j))).sum := by
        intro K; induction K with
        | nil => simp
        | cons k ks ihk =>
          rw [List.map_cons, List.sum_cons, Nat.add_mul, ihk, List.map_cons, List.sum_cons]
          congr 1
          unfold rowL rowS
          rw [Nat.mul_assoc, Nat.pow_add]
          congr 1
          rw [Nat.mul_comm (q ^ k), Nat.mul_assoc, Nat.mul_comm (p ^ j)]
      exact hdist _
    -- Prove for ANY list `L` whose elements are all of the form `q^(e_j+k) * p^j` (`j ≤ J'`, `k < maxK j`):
    have hmain : ∀ (L : List Nat),
        (∀ w ∈ L, ∃ j ≤ J', ∃ k < rowMaxK p q a j, w = q ^ (rowExp p q a j + k) * p ^ j) →
        ((List.range' 0 (J' + 1)).map (fun j =>
          ((List.range' 0 (rowMaxK p q a j)).map (fun k =>
            L.count (q ^ (rowExp p q a j + k) * p ^ j) * (q ^ (rowExp p q a j + k) * p ^ j))).sum)).sum = L.sum := by
      intro L; induction L with
      | nil =>
        intro _
        have h0 : ∀ M : List Nat, (M.map (fun j =>
            ((List.range' 0 (rowMaxK p q a j)).map (fun k => 0 * (q ^ (rowExp p q a j + k) * p ^ j))).sum)).sum = 0 := by
          intro M; induction M with
          | nil => simp
          | cons m ms ihm =>
            rw [List.map_cons, List.sum_cons, ihm, Nat.add_zero]
            have h0' : ∀ K : List Nat, (K.map (fun k => 0 * (q ^ (rowExp p q a m + k) * p ^ m))).sum = 0 := by
              intro K; induction K with
              | nil => simp
              | cons k ks ihk => rw [List.map_cons, List.sum_cons, Nat.zero_mul, Nat.zero_add]; exact ihk
            exact h0' _
        simpa using h0 (List.range' 0 (J' + 1))
      | cons w ws ihL =>
        intro hall
        obtain ⟨j₀, hj₀, k₀, hk₀, hweq⟩ := hall w (List.mem_cons_self ..)
        have hih := ihL (fun u hu => hall u (List.mem_cons_of_mem w hu))
        rw [List.sum_cons, ← hih]
        -- Adding `w` to `ws` increments `count` by 1 at the UNIQUE pair `(j₀, k₀)`!
        have hinner : ∀ j : Nat,
            ((List.range' 0 (rowMaxK p q a j)).map (fun k =>
              (w :: ws).count (q ^ (rowExp p q a j + k) * p ^ j) * (q ^ (rowExp p q a j + k) * p ^ j))).sum =
            (if j = j₀ then w else 0) +
            ((List.range' 0 (rowMaxK p q a j)).map (fun k =>
              ws.count (q ^ (rowExp p q a j + k) * p ^ j) * (q ^ (rowExp p q a j + k) * p ^ j))).sum := by
          intro j
          by_cases hjeq : j = j₀
          · subst hjeq
            simp only [↓reduceIte]
            have hadd_k : ∀ (K : List Nat), K.Nodup → k₀ ∈ K →
                (K.map (fun k => (w :: ws).count (q ^ (rowExp p q a j + k) * p ^ j) * (q ^ (rowExp p q a j + k) * p ^ j))).sum =
                w + (K.map (fun k => ws.count (q ^ (rowExp p q a j + k) * p ^ j) * (q ^ (rowExp p q a j + k) * p ^ j))).sum := by
              intro K; induction K with
              | nil => intro _ hm; simp at hm
              | cons k ks ihk =>
                intro hnd hm
                rw [List.nodup_cons] at hnd
                rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.count_cons]
                by_cases hkk : k = k₀
                · subst hkk
                  have htail : (ks.map (fun k' => (w :: ws).count (q ^ (rowExp p q a j + k') * p ^ j) * (q ^ (rowExp p q a j + k') * p ^ j))).sum =
                      (ks.map (fun k' => ws.count (q ^ (rowExp p q a j + k') * p ^ j) * (q ^ (rowExp p q a j + k') * p ^ j))).sum := by
                    congr 1; apply List.map_congr_left; intro k' hk'
                    have hne : k' ≠ k := fun h => hnd.1 (h ▸ hk')
                    have hne_w : w ≠ q ^ (rowExp p q a j + k') * p ^ j := by
                      intro heq
                      have hi := (pq_denom_unique hp hq hcop (hweq.symm.trans heq)).1
                      omega
                    rw [List.count_cons, beq_false_of_ne hne_w]; simp
                  rw [htail, ← hweq]; simp [Nat.add_mul]; omega
                · have hm' : k₀ ∈ ks := by
                    rcases List.mem_cons.mp hm with rfl | h
                    · exact False.elim (hkk rfl)
                    · exact h
                  have hne_w : w ≠ q ^ (rowExp p q a j + k) * p ^ j := by
                    intro heq
                    have hi := (pq_denom_unique hp hq hcop (hweq.symm.trans heq)).1
                    omega
                  rw [beq_false_of_ne hne_w, ihk hnd.2 hm']; simp; omega
            exact hadd_k (List.range' 0 (rowMaxK p q a j)) List.nodup_range'
              (by rw [List.mem_range']; exact ⟨k₀, hk₀, by omega⟩)
          · simp only [hjeq, ↓reduceIte, Nat.zero_add]
            congr 1; apply List.map_congr_left; intro k _
            have hne_w : w ≠ q ^ (rowExp p q a j + k) * p ^ j := by
              intro heq
              have hj := (pq_denom_unique hp hq hcop (hweq.symm.trans heq)).2
              exact hjeq hj.symm
            rw [List.count_cons, beq_false_of_ne hne_w]; simp
        have houter : ∀ (M : List Nat), M.Nodup → j₀ ∈ M →
            (M.map (fun j => ((List.range' 0 (rowMaxK p q a j)).map (fun k =>
              (w :: ws).count (q ^ (rowExp p q a j + k) * p ^ j) * (q ^ (rowExp p q a j + k) * p ^ j))).sum)).sum =
            w + (M.map (fun j => ((List.range' 0 (rowMaxK p q a j)).map (fun k =>
              ws.count (q ^ (rowExp p q a j + k) * p ^ j) * (q ^ (rowExp p q a j + k) * p ^ j))).sum)).sum := by
          intro M; induction M with
          | nil => intro _ hm; simp at hm
          | cons m ms ihm =>
            intro hnd hm
            rw [List.nodup_cons] at hnd
            rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, hinner m]
            by_cases hmm : m = j₀
            · subst hmm
              simp only [↓reduceIte]
              have htail : (ms.map (fun j => ((List.range' 0 (rowMaxK p q a j)).map (fun k =>
                  (w :: ws).count (q ^ (rowExp p q a j + k) * p ^ j) * (q ^ (rowExp p q a j + k) * p ^ j))).sum)).sum =
                  (ms.map (fun j => ((List.range' 0 (rowMaxK p q a j)).map (fun k =>
                  ws.count (q ^ (rowExp p q a j + k) * p ^ j) * (q ^ (rowExp p q a j + k) * p ^ j))).sum)).sum := by
                congr 1; apply List.map_congr_left; intro j hj
                have hne : j ≠ m := fun h => hnd.1 (h ▸ hj)
                rw [hinner j]; simp [hne]
              rw [htail]; omega
            · have hm' : j₀ ∈ ms := by
                rcases List.mem_cons.mp hm with rfl | h
                · exact False.elim (hmm rfl)
                · exact h
              simp only [hmm, ↓reduceIte, Nat.zero_add]
              rw [ihm hnd.2 hm']; omega
        exact houter (List.range' 0 (J' + 1)) List.nodup_range'
          (by rw [List.mem_range']; exact ⟨j₀, by omega, by omega⟩)
    -- Apply `hrow_eq` and `hmain`!
    have hmap_eq : ((List.range' 0 (J' + 1)).map (fun j => h j * rowL p q a j)).sum =
        ((List.range' 0 (J' + 1)).map (fun j =>
          ((List.range' 0 (rowMaxK p q a j)).map (fun k =>
            S.count (q ^ (rowExp p q a j + k) * p ^ j) * (q ^ (rowExp p q a j + k) * p ^ j))).sum)).sum := by
      congr 1; apply List.map_congr_left; intro j _
      exact hrow_eq S j
    rw [hmap_eq]
    apply hmain S
    intro w hw
    obtain ⟨i, j, hj, rfl⟩ := hdenom w hw
    have hw_ge : a ≤ q ^ i * p ^ j := hge _ hw
    have hw_lt : q ^ i * p ^ j < leastPowGt p q * a := hlt _ hw
    have hi_ge : rowExp p q a j ≤ i := rowExp_le_of_le hp hq (by rw [Nat.mul_comm]; exact hw_ge)
    let k := i - rowExp p q a j
    have hk_eq : rowExp p q a j + k = i := by omega
    have hk_lt : k < rowMaxK p q a j := by
      apply lt_rowMaxK_of_mul_rowL_lt hp hq
      unfold rowL rowS
      have heq : q ^ k * (p ^ j * q ^ rowExp p q a j) = q ^ i * p ^ j := by
        rw [Nat.mul_left_comm, ← Nat.pow_add, Nat.add_comm k, hk_eq, Nat.mul_comm]
      rw [heq]; exact hw_lt
    exact ⟨j, hj, k, hk_lt, by rw [hk_eq]⟩

/-- **Theorem 2 (`thm:uniform`, Section 5)**:
    For coprime `p, q ≥ 2`, `P = leastPowGt p q`, and any `n ≥ 1`, letting `a = M_{p,q}(n)`,
    there exists a valid `(p, q)`-representation `S` of `n` with least term `a` (`a ∈ S` and `AllGe a S`)
    and all terms strictly less than `P * a`. -/
theorem thm_uniform {p q n : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q) (hcop : Nat.Coprime p q) (hn : 1 ≤ n) :
    let a := maxLeastTerm p q n hq hn
    ∃ S : List Nat,
      IsPQRep p q n S ∧
      a ∈ S ∧
      AllGe a S ∧
      AllLt (leastPowGt p q * a) S := by
  let a := maxLeastTerm p q n hq hn
  have ha_spec := maxLeastTerm_spec (p := p) hq hn
  have ha1 : 1 ≤ a := ha_spec.1
  have hrep_a : ∃ S, IsPQRep p q n S ∧ AllGe a S := ha_spec.2.2.1
  have hno_a1 : ¬ ∃ S, IsPQRep p q n S ∧ AllGe (a + 1) S := ha_spec.2.2.2
  have hm_a_le : canonicalVal p q a hp hq hcop n ≤ n :=
    (exists_pqRep_ge_iff hp hq hcop).mp hrep_a
  have hm_a1_gt : n < canonicalVal p q (a + 1) hp hq hcop n := by
    apply Classical.byContradiction
    intro hle
    exact hno_a1 ((exists_pqRep_ge_iff hp hq hcop).mpr (by omega))
  -- Work with rows `0 .. J'` where `J' = topRow p (a + 1)`.
  let J' := topRow p (a + 1)
  have hJ_le_J' : topRow p a ≤ J' := ceilLog_le_of_le_pow hp (by have := le_pow_ceilLog hp (a + 1); dsimp only [J', topRow]; omega)
  let B : Nat → Nat := fun j => rowCap p q a j
  -- Step 1: Lower bound `B j ≥ P - 1 ≥ p` for ALL `j < J'` (and `B 0 ≥ p` even if `J' = 0`!).
  have hL_lt_qa : ∀ j < J', rowL p q a j < q * a := by
    intro j hj
    by_cases hjJ : j < topRow p a
    · exact rowL_lt_mul_cutoff hp hq hjJ
    · -- Then `j = topRow p a` and `a = p ^ j`!
      have ha_eq : a = p ^ topRow p a := by
        have hle : a ≤ p ^ topRow p a := le_pow_ceilLog hp a
        apply Classical.byContradiction
        intro hne
        have ha1_le : a + 1 ≤ p ^ topRow p a := by omega
        have hJ'_le : J' ≤ topRow p a := ceilLog_le_of_le_pow hp ha1_le
        omega
      have hj_eq : j = topRow p a := by
        have hJ'_le : J' ≤ topRow p a + 1 := by
          apply ceilLog_le_of_le_pow hp
          rw [Nat.pow_succ, ← ha_eq]
          have : a * 2 ≤ a * p := Nat.mul_le_mul_left a hp
          omega
        omega
      subst hj_eq
      rw [rowL_top hp hq, ← ha_eq]
      have : 2 * a ≤ q * a := Nat.mul_le_mul_right a hq
      omega
  have hB_ge_p : ∀ j, rowL p q a j < q * a → p ≤ B j := by
    intro j hLj
    have hE_pos := ceilLog_succ_pos hp hq
    have hlt_Pa : q ^ (ceilLog q (p + 1) - 1) * rowL p q a j < leastPowGt p q * a := by
      unfold leastPowGt
      have hpow : q ^ ceilLog q (p + 1) = q ^ (ceilLog q (p + 1) - 1) * q := by
        have : ceilLog q (p + 1) = (ceilLog q (p + 1) - 1) + 1 := by omega
        conv => lhs; rw [this, Nat.pow_succ]
      rw [hpow, Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left hLj (Nat.pow_pos (by omega))
    have hk_gt : ceilLog q (p + 1) - 1 < rowMaxK p q a j :=
      lt_rowMaxK_of_mul_rowL_lt hp hq hlt_Pa
    have hE_le : ceilLog q (p + 1) ≤ rowMaxK p q a j := by omega
    have hP_le : leastPowGt p q ≤ q ^ rowMaxK p q a j :=
      Nat.pow_le_pow_right (by omega) hE_le
    have hp_lt := p_lt_leastPowGt (p := p) hq
    dsimp only [B, rowCap]
    omega
  have hB0 : p ≤ B 0 := by
    apply hB_ge_p 0
    by_cases ha_eq1 : a = 1
    · rw [ha_eq1]
      have h0 : rowExp p q 1 0 = 0 := by unfold rowExp ceilLog; simp [hq]
      unfold rowL rowS; rw [h0]; simp; omega
    · have hJ_pos : 1 ≤ topRow p a := by
        unfold topRow ceilLog; simp [hp, show ¬ a ≤ 1 by omega]
      exact rowL_lt_mul_cutoff hp hq (by omega)
  have hBp : ∀ j, 1 ≤ j → j < J' → p - 1 ≤ B j := fun j _ hj => by
    have := hB_ge_p j (hL_lt_qa j hj); omega
  -- Step 2: `r_j - 1 ≤ B j` for all `1 ≤ j ≤ J'`.
  have hBr : ∀ j, 1 ≤ j → j ≤ J' → rowR p q a j - 1 ≤ B j := by
    intro j hj1 hj2
    by_cases hr1 : rowR p q a j ≤ 1
    · omega
    · -- `e_{j-1} - e_j ≥ 1`, so `(r_j / q) * L_j = p * (p^{j-1} * q^{e_{j-1}-1}) < p * a < P * a`!
      have hexp_gt : rowExp p q a j < rowExp p q a (j - 1) := by
        apply Classical.byContradiction
        intro hle
        have h0 : rowExp p q a (j - 1) - rowExp p q a j = 0 := by omega
        unfold rowR at hr1; rw [h0, Nat.pow_zero] at hr1; omega
      have hpred_lt : p ^ (j - 1) * q ^ (rowExp p q a (j - 1) - 1) < a := by
        have hlt_top : j - 1 < topRow p a := by
          apply Classical.byContradiction
          intro hge
          have h0 := rowExp_eq_zero_of_ge_top (p := p) (q := q) (x := a) hp hq (by omega : topRow p a ≤ j - 1)
          omega
        exact row_pred_lt_cutoff hp hq hlt_top
      have hlt_Pa : q ^ (rowExp p q a (j - 1) - rowExp p q a j - 1) * rowL p q a j < leastPowGt p q * a := by
        unfold rowL rowS
        have hpj : p ^ j = p * p ^ (j - 1) := by
          have : j = (j - 1) + 1 := by omega
          conv => lhs; rw [this, Nat.pow_succ, Nat.mul_comm]
        have hqpow : q ^ (rowExp p q a (j - 1) - rowExp p q a j - 1) * q ^ rowExp p q a j =
            q ^ (rowExp p q a (j - 1) - 1) := by
          rw [← Nat.pow_add]; congr 1; omega
        have hre : q ^ (rowExp p q a (j - 1) - rowExp p q a j - 1) * (p ^ j * q ^ rowExp p q a j) =
            p * (p ^ (j - 1) * q ^ (rowExp p q a (j - 1) - 1)) := by
          rw [Nat.mul_left_comm, hqpow, hpj, Nat.mul_assoc]
        rw [hre]
        have h1 : p * (p ^ (j - 1) * q ^ (rowExp p q a (j - 1) - 1)) < p * a :=
          Nat.mul_lt_mul_of_pos_left hpred_lt (by omega)
        have h2 : p * a < leastPowGt p q * a :=
          Nat.mul_lt_mul_of_pos_right (p_lt_leastPowGt hq) (by omega)
        exact Nat.lt_trans h1 h2
      have hk_lt := lt_rowMaxK_of_mul_rowL_lt hp hq hlt_Pa
      have hle_exp : rowExp p q a (j - 1) - rowExp p q a j ≤ rowMaxK p q a j := by omega
      have hpow_le : rowR p q a j ≤ q ^ rowMaxK p q a j :=
        Nat.pow_le_pow_right (by omega) hle_exp
      dsimp only [B, rowCap]
      omega
  -- Step 3: Lower witness on `0 .. J'` from `canonicalRep p q a ... n`!
  have hlower : ∃ u : Nat → Nat,
      ((List.range' 0 (J' + 1)).map (fun j => u j * rowL p q a j)).sum ≤ n ∧
      ((List.range' 0 (J' + 1)).map (fun j => u j * rowL p q a j)).sum % rowS p q a 0 = n % rowS p q a 0 := by
    obtain ⟨c, _, hc_sum⟩ := canonicalDigits_as_range p q a hp hq hcop n
    let u : Nat → Nat := fun j => if 1 ≤ j ∧ j ≤ topRow p a then c j else 0
    refine ⟨u, ?_, ?_⟩
    · have hsum_eq : ((List.range' 0 (J' + 1)).map (fun j => u j * rowL p q a j)).sum =
          canonicalVal p q a hp hq hcop n := by
        rw [List.range'_succ, List.map_cons, List.sum_cons]
        simp only [u, show ¬ (1 ≤ 0 ∧ 0 ≤ topRow p a) by omega, ↓reduceIte, Nat.zero_mul, Nat.zero_add]
        have hlen : J' = topRow p a + (J' - topRow p a) := by omega
        conv => lhs; rw [hlen, ← List.range'_append]
        rw [List.map_append, List.sum_append]
        have hlow : ((List.range' 1 (topRow p a)).map (fun j => (if 1 ≤ j ∧ j ≤ topRow p a then c j else 0) * rowL p q a j)).sum =
            ((List.range' 1 (topRow p a)).map (fun j => c j * rowL p q a j)).sum := by
          congr 1; apply List.map_congr_left; intro j hj
          rw [List.mem_range'] at hj
          simp [show 1 ≤ j ∧ j ≤ topRow p a by omega]
        have hhigh : ((List.range' (1 + 1 * topRow p a) (J' - topRow p a)).map
            (fun j => (if 1 ≤ j ∧ j ≤ topRow p a then c j else 0) * rowL p q a j)).sum = 0 := by
          have h0 : ∀ L : List Nat, (∀ j ∈ L, ¬ (1 ≤ j ∧ j ≤ topRow p a)) →
              (L.map (fun j => (if 1 ≤ j ∧ j ≤ topRow p a then c j else 0) * rowL p q a j)).sum = 0 := by
            intro L; induction L with
            | nil => intro _; simp
            | cons b bs ihL =>
              intro hall
              have hb := hall b (List.mem_cons_self ..)
              rw [List.map_cons, List.sum_cons, if_neg hb, Nat.zero_mul, Nat.zero_add]
              exact ihL (fun j hj => hall j (List.mem_cons_of_mem b hj))
          exact h0 _ (fun j hj => by rw [List.mem_range'] at hj; omega)
        rw [hlow, hhigh, Nat.add_zero, hc_sum]
      rw [hsum_eq]; exact hm_a_le
    · have hsum_eq : ((List.range' 0 (J' + 1)).map (fun j => u j * rowL p q a j)).sum =
          canonicalVal p q a hp hq hcop n := by
        rw [List.range'_succ, List.map_cons, List.sum_cons]
        simp only [u, show ¬ (1 ≤ 0 ∧ 0 ≤ topRow p a) by omega, ↓reduceIte, Nat.zero_mul, Nat.zero_add]
        have hlen : J' = topRow p a + (J' - topRow p a) := by omega
        conv => lhs; rw [hlen, ← List.range'_append]
        rw [List.map_append, List.sum_append]
        have hlow : ((List.range' 1 (topRow p a)).map (fun j => (if 1 ≤ j ∧ j ≤ topRow p a then c j else 0) * rowL p q a j)).sum =
            ((List.range' 1 (topRow p a)).map (fun j => c j * rowL p q a j)).sum := by
          congr 1; apply List.map_congr_left; intro j hj
          rw [List.mem_range'] at hj
          simp [show 1 ≤ j ∧ j ≤ topRow p a by omega]
        have hhigh : ((List.range' (1 + 1 * topRow p a) (J' - topRow p a)).map
            (fun j => (if 1 ≤ j ∧ j ≤ topRow p a then c j else 0) * rowL p q a j)).sum = 0 := by
          have h0 : ∀ L : List Nat, (∀ j ∈ L, ¬ (1 ≤ j ∧ j ≤ topRow p a)) →
              (L.map (fun j => (if 1 ≤ j ∧ j ≤ topRow p a then c j else 0) * rowL p q a j)).sum = 0 := by
            intro L; induction L with
            | nil => intro _; simp
            | cons b bs ihL =>
              intro hall
              have hb := hall b (List.mem_cons_self ..)
              rw [List.map_cons, List.sum_cons, if_neg hb, Nat.zero_mul, Nat.zero_add]
              exact ihL (fun j hj => hall j (List.mem_cons_of_mem b hj))
          exact h0 _ (fun j hj => by rw [List.mem_range'] at hj; omega)
        rw [hlow, hhigh, Nat.add_zero, hc_sum]
      rw [hsum_eq]; exact canonicalVal_mod p q a hp hq hcop n
  -- Step 4: Upper witness on `0 .. J'` from `canonicalRep p q (a + 1) ... n`!
  let S_hi := canonicalRep p q (a + 1) hp hq hcop n
  have hS_hi_valid := canonicalRep_valid p q (a + 1) hp hq hcop n
  obtain ⟨h, hh_le, hh_sum⟩ := rep_in_window_as_bounded_comb (a := a) (J' := J') hp hq hcop S_hi
    (fun w hw => by
      obtain ⟨⟨i, j, _, hj2, _, heq⟩, _, _⟩ := canonicalRep_mem_bounds p q (a + 1) hp hq hcop n w hw
      exact ⟨i, j, hj2, heq⟩)
    hS_hi_valid.2.1
    (fun w hw => by
      have := (canonicalRep_mem_bounds p q (a + 1) hp hq hcop n w hw).2.1; omega)
    (fun w hw => by
      have h1 := (canonicalRep_mem_bounds p q (a + 1) hp hq hcop n w hw).2.2
      rw [show a + 1 - 1 = a by omega] at h1
      have h2 : p * a < leastPowGt p q * a := Nat.mul_lt_mul_of_pos_right (p_lt_leastPowGt hq) (by omega)
      omega)
  have hupper : ∃ h' : Nat → Nat, (∀ j ≤ J', h' j ≤ B j) ∧
      n ≤ ((List.range' 0 (J' + 1)).map (fun j => h' j * rowL p q a j)).sum ∧
      ((List.range' 0 (J' + 1)).map (fun j => h' j * rowL p q a j)).sum % rowS p q a 0 = n % rowS p q a 0 := by
    refine ⟨h, hh_le, ?_, ?_⟩
    · rw [hh_sum, canonicalRep_sum]; omega
    · rw [hh_sum, canonicalRep_sum]
      have hmod_a1 := canonicalVal_mod p q (a + 1) hp hq hcop n
      have hdvd : rowS p q a 0 ∣ rowS p q (a + 1) 0 := by
        unfold rowS
        have hle : rowExp p q a 0 ≤ rowExp p q (a + 1) 0 :=
          rowExp_le_of_le hp hq (by have := rowL_ge_cutoff (p := p) (q := q) (x := a + 1) (j := 0) hp hq; unfold rowL rowS at this; omega)
        refine ⟨q ^ (rowExp p q (a + 1) 0 - rowExp p q a 0), ?_⟩
        rw [← Nat.pow_add]; congr 1; omega
      have := congrArg (· % rowS p q a 0) hmod_a1
      rwa [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd] at this
  -- Step 5: Apply `interval_between_lower_and_upper` to get `d_j ≤ B_j` summing to `n`!
  obtain ⟨d, hd_le, hd_sum⟩ := interval_between_lower_and_upper hp hq hcop B J' n hB0 hBp hBr hlower hupper
  -- Step 6: Expand each `d_j` in base `q` inside row `j` to build the valid `(p, q)`-representation `S`!
  let S : List Nat := ((List.range' 0 (J' + 1)).map (fun j => rowRep p q a j (d j) hq)).flatten
  have hS_sum : S.sum = n := by
    dsimp only [S]
    have haux : ∀ (L : List Nat),
        ((L.map (fun j => rowRep p q a j (d j) hq)).flatten).sum =
        (L.map (fun j => d j * rowL p q a j)).sum := by
      intro L; induction L with
      | nil => simp
      | cons j js ihL => simp [rowRep_sum hq, ihL]
    rw [haux, hd_sum]
  have hS_valid : IsPQRep p q n S := by
    refine ⟨?_, ?_, hS_sum⟩
    · intro w hw
      obtain ⟨L, hL, hwL⟩ := List.mem_flatten.mp hw
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hL
      obtain ⟨i, _, heq⟩ := rowRep_mem hq hwL
      exact ⟨i, j, heq⟩
    · intro w
      have hcnt_flat : ∀ (M : List Nat), M.Nodup →
          ((M.map (fun j => rowRep p q a j (d j) hq)).flatten).count w ≤ q - 1 := by
        intro M; induction M with
        | nil => intro _; simp
        | cons j js ihM =>
          intro hnd
          rw [List.nodup_cons] at hnd
          simp only [List.map_cons, List.flatten_cons, List.count_append]
          by_cases hwj : w ∈ rowRep p q a j (d j) hq
          · have h0 : ((js.map (fun j' => rowRep p q a j' (d j') hq)).flatten).count w = 0 := by
              apply List.count_eq_zero.mpr
              intro hwjs
              obtain ⟨L, hL, hwL⟩ := List.mem_flatten.mp hwjs
              obtain ⟨j', hj', rfl⟩ := List.mem_map.mp hL
              obtain ⟨i₁, _, heq₁⟩ := rowRep_mem hq hwj
              obtain ⟨i₂, _, heq₂⟩ := rowRep_mem hq hwL
              have hjeq := (pq_denom_unique hp hq hcop (heq₁.symm.trans heq₂)).2
              exact hnd.1 (hjeq ▸ hj')
            rw [h0, Nat.add_zero]
            exact rowRep_count hp hq
          · rw [List.count_eq_zero.mpr hwj, Nat.zero_add]
            exact ihM hnd.2
      exact hcnt_flat (List.range' 0 (J' + 1)) List.nodup_range'
  have hS_ge : AllGe a S := by
    intro w hw
    obtain ⟨L, hL, hwL⟩ := List.mem_flatten.mp hw
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hL
    exact rowRep_ge_cutoff hp hq hwL
  have hS_lt : AllLt (leastPowGt p q * a) S := by
    intro w hw
    obtain ⟨L, hL, hwL⟩ := List.mem_flatten.mp hw
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hL
    rw [List.mem_range'] at hj
    have hdj_le : d j ≤ B j := hd_le j (by omega)
    have hdj_lt : d j < q ^ rowMaxK p q a j := by
      dsimp only [B, rowCap] at hdj_le
      have hpos : 1 ≤ q ^ rowMaxK p q a j := Nat.pow_pos (by omega)
      omega
    unfold rowRep at hwL
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hwL
    have ht_lt : t < q ^ (rowExp p q a j + rowMaxK p q a j) := baseQRep_lt_bound q hq hdj_lt t ht
    obtain ⟨i, hi, rfl⟩ := baseQRep_mem q hq (d j) (rowExp p q a j) t ht
    have hi_lt : i < rowExp p q a j + rowMaxK p q a j := by
      apply Classical.byContradiction
      intro hge
      have := Nat.pow_le_pow_right (n := q) (by omega) (show rowExp p q a j + rowMaxK p q a j ≤ i by omega)
      omega
    have hk_lt : i - rowExp p q a j < rowMaxK p q a j := by omega
    have hbound := pow_mul_rowL_lt_of_lt_rowMaxK (p := p) (q := q) (a := a) (j := j) hp hq hk_lt
    unfold rowL rowS at hbound
    have heq : p ^ j * q ^ i = q ^ (i - rowExp p q a j) * (p ^ j * q ^ rowExp p q a j) := by
      rw [Nat.mul_left_comm, ← Nat.pow_add, show i - rowExp p q a j + rowExp p q a j = i by omega]
    rw [heq]; exact hbound
  exact ⟨S, hS_valid, mem_of_allGe_maxLeastTerm hq hn hS_valid hS_ge, hS_ge, hS_lt⟩

/-! ### Corollaries of Theorem 2 -/

/-- **Corollary 2a**: Every `n ≥ 1` has a distinct `3`-smooth representation whose least term is
    `M_{3,2}(n)` and whose every term is strictly less than `4 * M_{3,2}(n)` (ratio strictly `< 4`). -/
theorem thm_uniform_3smooth {n : Nat} (hn : 1 ≤ n) :
    let a := maxLeastTerm 3 2 n (by omega) hn
    ∃ S : List Nat,
      IsDistinct3SmoothRep n S ∧
      a ∈ S ∧
      AllGe a S ∧
      AllLt (4 * a) S := by
  have hcop : Nat.Coprime 3 2 := by decide
  obtain ⟨S, hrep, hmem, hge, hlt⟩ := thm_uniform (p := 3) (q := 2) (by omega) (by omega) hcop hn
  rw [leastPowGt_three_two] at hlt
  exact ⟨S, (isDistinct3SmoothRep_iff n S).mpr hrep, hmem, hge, hlt⟩

/-- **Corollary 2b**: For every odd `p ≥ 3`, every `n ≥ 1` has a distinct `2^i * p^j`-representation
    whose least term is `M_{p,2}(n)` and whose every term is strictly less than `2 * p * M_{p,2}(n)`. -/
theorem thm_uniform_odd_p {p n : Nat} (hp : 2 ≤ p) (hodd : p % 2 = 1) (hn : 1 ≤ n) :
    let a := maxLeastTerm p 2 n (by omega) hn
    ∃ S : List Nat,
      S.Nodup ∧
      (∀ w ∈ S, IsPQDenom p 2 w) ∧
      S.sum = n ∧
      a ∈ S ∧
      AllGe a S ∧
      AllLt (2 * p * a) S := by
  have hcop : Nat.Coprime p 2 := by
    have : Nat.gcd p 2 = Nat.gcd (p % 2) 2 := by rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
    rw [Nat.Coprime, this, hodd]; decide
  obtain ⟨S, hrep, hmem, hge, hlt⟩ := thm_uniform (p := p) (q := 2) hp (by omega) hcop hn
  obtain ⟨hnd, hden, hsum⟩ := (isPQRep_two_iff_nodup p n S).mp hrep
  have hP_lt : leastPowGt p 2 < 2 * p := leastPowGt_two_lt hp hodd
  have ha_pos : 1 ≤ maxLeastTerm p 2 n (by omega) hn := (maxLeastTerm_spec (p := p) (by omega) hn).1
  refine ⟨S, hnd, hden, hsum, hmem, hge, fun w hw => ?_⟩
  exact Nat.lt_trans (hlt w hw) (Nat.mul_lt_mul_of_pos_right hP_lt (by omega))

end Erdos845
