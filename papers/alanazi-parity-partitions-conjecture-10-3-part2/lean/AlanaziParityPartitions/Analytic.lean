import AlanaziParityPartitions.Peeling

/-!
# Alanazi–Kalita–Mahanta–Saikia (arXiv:2611.38934v1) Conjecture 10.3, Part 2
## Exponential Lower Bound on `p_o(M)` and Regime 3 Closure (`n ≥ 3320`)

This module proves:
1. `two_pow_le_po`: whenever `r * (r + 1) / 2 ≤ M`, we have `2 ^ r ≤ (M + 1) * p_o M`
   (by injecting all `2^r` subsets of `{1, ..., r}` into `⋃_{s ≤ M} D(s)` and using `d s = p_o s ≤ p_o M`).
2. `exp_dominates_poly`: for all `r ≥ 80`, `(r + 1) * (r + 2) * ((r + 1) * (r + 2) + 176) ^ 7 < 4128768 * 2 ^ r`.
3. `regime3`: for all `n ≥ 3320`, `2 * p_ed_ou_BW n < p_ou_ed_BW n`.
-/

namespace AlanaziParityPartitions

/-! ### 1. Subsets of `{1, ..., r}` and Exponential Lower Bound on `p_o(M)` -/

/-- All strictly decreasing sublists of `[r, r - 1, ..., 1]`. -/
def subsets : Nat → List (List Nat)
  | 0 => [[]]
  | r + 1 => (subsets r).map ((r + 1) :: ·) ++ subsets r

theorem length_subsets (r : Nat) : (subsets r).length = 2 ^ r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [subsets, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

theorem subsets_props (r : Nat) :
    ∀ xs ∈ subsets r, StrictDesc r xs ∧ (∀ x ∈ xs, 1 ≤ x) ∧ sumList xs ≤ r * (r + 1) / 2 := by
  induction r with
  | zero =>
    intro xs hxs
    simp only [subsets, List.mem_singleton] at hxs
    subst hxs
    exact ⟨trivial, (fun _ h => by cases h), by simp⟩
  | succ r ih =>
    intro xs hxs
    simp only [subsets, List.mem_append, List.mem_map] at hxs
    have htri : r * (r + 1) / 2 + (r + 1) = (r + 1) * (r + 1 + 1) / 2 := by
      have h1 : (r + 1) * (r + 1 + 1) = r * (r + 1) + 2 * (r + 1) := by
        have : r + 1 + 1 = r + 2 := by omega
        rw [this, Nat.mul_comm (r + 1), Nat.add_mul]
      rw [h1, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
    rcases hxs with ⟨ys, hys, rfl⟩ | hys
    · have ⟨hsd, hpos, hsum⟩ := ih ys hys
      refine ⟨⟨Nat.le_refl _, fun y hy => by have := strictDesc_le_bound hsd y hy; omega,
        strictDesc_mono (by omega) hsd⟩, ?_, ?_⟩
      · intro x hx
        cases hx with
        | head => omega
        | tail _ h => exact hpos x h
      · simp only [sumList_cons]; omega
    · have ⟨hsd, hpos, hsum⟩ := ih xs hys
      exact ⟨strictDesc_mono (by omega) hsd, hpos, by omega⟩

theorem nodup_subsets (r : Nat) : Nodup (subsets r) := by
  induction r with
  | zero => simp [subsets, Nodup]
  | succ r ih =>
    simp only [subsets]
    apply nodup_append (nodup_map (fun _ _ _ _ h => (List.cons.inj h).2) ih) ih
    intro xs hx1 hx2
    rcases List.mem_map.mp hx1 with ⟨ys, _, rfl⟩
    have hsd := (subsets_props r ((r + 1) :: ys) hx2).1
    have : r + 1 ≤ r := hsd.1
    omega

theorem sumList_le_mul_max {L : List Nat} {B : Nat} (h : ∀ x ∈ L, x ≤ B) :
    sumList L ≤ L.length * B := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    simp only [sumList_cons, List.length_cons, Nat.succ_mul]
    have ha := h a (List.mem_cons_self ..)
    have htl := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

/-- Exponential lower bound: `r * (r + 1) / 2 ≤ M → 2 ^ r ≤ (M + 1) * p_o M`. -/
theorem two_pow_le_po {r M : Nat} (h : r * (r + 1) / 2 ≤ M) :
    2 ^ r ≤ (M + 1) * p_o M := by
  let U := (List.range (M + 1)).flatMap (fun s => distinctEnum s s)
  have hsub : ∀ xs ∈ subsets r, xs ∈ U := by
    intro xs hxs
    have ⟨hsd, hpos, hsum⟩ := subsets_props r xs hxs
    apply List.mem_flatMap.mpr
    refine ⟨sumList xs, List.mem_range.mpr (by omega), ?_⟩
    apply (mem_distinctEnum (sumList xs) (sumList xs) xs).mpr
    refine ⟨rfl, ?_, hpos⟩
    cases xs with
    | nil => trivial
    | cons a tl => exact ⟨by simp, hsd.2.1, hsd.2.2⟩
  have hle := length_le_of_subset_nodup (nodup_subsets r) hsub
  rw [length_subsets r] at hle
  have hU_len : U.length = sumList ((List.range (M + 1)).map d) := by
    unfold U d
    exact length_flatMap_sum (fun s => distinctEnum s s) (List.range (M + 1))
  have hsum_le : sumList ((List.range (M + 1)).map d) ≤ (M + 1) * p_o M := by
    have h1 := sumList_le_mul_max (L := (List.range (M + 1)).map d) (B := p_o M) (by
      intro y hy
      rcases List.mem_map.mp hy with ⟨s, hs, rfl⟩
      rw [d_eq_p_o s]
      exact p_o_mono (by have := List.mem_range.mp hs; omega))
    simp only [List.length_map, List.length_range] at h1
    exact h1
  omega

/-! ### 2. Analytic Polynomial-vs-Exponential Induction (`r ≥ 80`) -/

theorem nat_pow_le_pow_mul {a b c d : Nat} (h : a * b ≤ c * d) (k : Nat) :
    a ^ k * b ^ k ≤ c ^ k * d ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : a ^ (k + 1) * b ^ (k + 1) = (a ^ k * b ^ k) * (a * b) := by
      rw [Nat.pow_succ, Nat.pow_succ]; ac_rfl
    have h2 : c ^ (k + 1) * d ^ (k + 1) = (c ^ k * d ^ k) * (c * d) := by
      rw [Nat.pow_succ, Nat.pow_succ]; ac_rfl
    rw [h1, h2]
    exact Nat.mul_le_mul ih h

theorem exp_dominates_poly (r : Nat) (hr : 80 ≤ r) :
    (r + 1) * (r + 2) * ((r + 1) * (r + 2) + 176) ^ 7 < 4128768 * 2 ^ r := by
  have hbase : 81 * 82 * (81 * 82 + 176) ^ 7 < 4128768 * 2 ^ 80 := by decide
  have h83 : 83 ^ 8 < 2 * 81 ^ 8 := by decide
  -- Induction on k = r - 80
  have haux : ∀ k, (80 + k + 1) * (80 + k + 2) * ((80 + k + 1) * (80 + k + 2) + 176) ^ 7 <
      4128768 * 2 ^ (80 + k) := by
    intro k
    induction k with
    | zero => exact hbase
    | succ k ih =>
      let m := 80 + k
      have hm : 80 ≤ m := by omega
      have hratio1 : 81 * ((m + 2) * (m + 3)) ≤ 83 * ((m + 1) * (m + 2)) := by
        have h1 : 81 * (m + 3) ≤ 83 * (m + 1) := by omega
        have h2 := Nat.mul_le_mul_right (m + 2) h1
        have heq1 : 81 * (m + 3) * (m + 2) = 81 * ((m + 2) * (m + 3)) := by ac_rfl
        have heq2 : 83 * (m + 1) * (m + 2) = 83 * ((m + 1) * (m + 2)) := by ac_rfl
        omega
      have hratio2 : 81 * ((m + 2) * (m + 3) + 176) ≤ 83 * ((m + 1) * (m + 2) + 176) := by
        rw [Nat.mul_add 81, Nat.mul_add 83]
        exact Nat.add_le_add hratio1 (by omega)
      have hpow7 := nat_pow_le_pow_mul hratio2 7
      have hcomb := Nat.mul_le_mul hratio1 hpow7
      have hlhs : 81 ^ 8 * ((m + 2) * (m + 3) * ((m + 2) * (m + 3) + 176) ^ 7) =
          81 * ((m + 2) * (m + 3)) * (81 ^ 7 * ((m + 2) * (m + 3) + 176) ^ 7) := by
        have h8 : 81 ^ 8 = 81 * 81 ^ 7 := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [h8]; ac_rfl
      have hrhs : 83 ^ 8 * ((m + 1) * (m + 2) * ((m + 1) * (m + 2) + 176) ^ 7) =
          83 * ((m + 1) * (m + 2)) * (83 ^ 7 * ((m + 1) * (m + 2) + 176) ^ 7) := by
        have h8 : 83 ^ 8 = 83 * 83 ^ 7 := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [h8]; ac_rfl
      have hstep1 : 81 ^ 8 * ((m + 2) * (m + 3) * ((m + 2) * (m + 3) + 176) ^ 7) ≤
          83 ^ 8 * ((m + 1) * (m + 2) * ((m + 1) * (m + 2) + 176) ^ 7) := by
        rw [hlhs, hrhs]; exact hcomb
      have hstep2 : 83 ^ 8 * ((m + 1) * (m + 2) * ((m + 1) * (m + 2) + 176) ^ 7) <
          83 ^ 8 * (4128768 * 2 ^ m) :=
        Nat.mul_lt_mul_of_pos_left ih (by decide)
      have hstep3 : 83 ^ 8 * (4128768 * 2 ^ m) < (2 * 81 ^ 8) * (4128768 * 2 ^ m) :=
        Nat.mul_lt_mul_of_pos_right h83 (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))
      have hstep4 : (2 * 81 ^ 8) * (4128768 * 2 ^ m) = 81 ^ 8 * (4128768 * 2 ^ (m + 1)) := by
        rw [Nat.pow_succ 2 m]; ac_rfl
      have htot : 81 ^ 8 * ((m + 2) * (m + 3) * ((m + 2) * (m + 3) + 176) ^ 7) <
          81 ^ 8 * (4128768 * 2 ^ (m + 1)) :=
        Nat.lt_of_le_of_lt hstep1 (Nat.lt_trans hstep2 (hstep4 ▸ hstep3))
      have hfin := Nat.lt_of_mul_lt_mul_left htot
      have heq1 : 80 + (k + 1) + 1 = m + 2 := by omega
      have heq2 : 80 + (k + 1) + 2 = m + 3 := by omega
      have heq3 : 80 + (k + 1) = m + 1 := by omega
      rw [heq1, heq2, heq3]
      exact hfin
  have h := haux (r - 80)
  have hreq : 80 + (r - 80) = r := by omega
  rwa [hreq] at h

/-- Find the unique `r ≥ 80` with `r*(r+1)/2 ≤ M < (r+1)*(r+2)/2` whenever `M ≥ 3240`. -/
theorem exists_tri_index {M : Nat} (hM : 3240 ≤ M) :
    ∃ r, 80 ≤ r ∧ r * (r + 1) / 2 ≤ M ∧ M < (r + 1) * (r + 2) / 2 := by
  have haux : ∀ k, ∀ m, 3240 ≤ m → m ≤ 3240 + k →
      ∃ r, 80 ≤ r ∧ r * (r + 1) / 2 ≤ m ∧ m < (r + 1) * (r + 2) / 2 := by
    intro k
    induction k with
    | zero =>
      intro m h1 h2
      have hm : m = 3240 := by omega
      subst hm
      exact ⟨80, Nat.le_refl 80, by decide, by decide⟩
    | succ k ih =>
      intro m h1 h2
      by_cases hle : m ≤ 3240 + k
      · exact ih m h1 hle
      · have hm : m = 3240 + k + 1 := by omega
        rcases ih (3240 + k) (by omega) (Nat.le_refl _) with ⟨r, hr80, hr1, hr2⟩
        by_cases hlt : m < (r + 1) * (r + 2) / 2
        · exact ⟨r, hr80, by omega, hlt⟩
        · have hr11 : r + 1 + 1 = r + 2 := by omega
          have hr12 : r + 1 + 2 = r + 3 := by omega
          refine ⟨r + 1, by omega, by rw [hr11]; omega, ?_⟩
          have hstep : (r + 1) * (r + 2) / 2 + (r + 2) = (r + 2) * (r + 3) / 2 := by
            have heq : (r + 2) * (r + 3) = (r + 1) * (r + 2) + 2 * (r + 2) := by
              have : (r + 2) * (r + 3) = (r + 1 + 2) * (r + 2) := by
                rw [Nat.mul_comm]
              rw [this, Nat.add_mul]
            rw [heq, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
          rw [hr11, hr12]
          omega
  exact haux (M - 3240) M hM (by omega)

/-- Regime 3: for all `n ≥ 3320`, `2 * p_ed_ou_BW n < p_ou_ed_BW n`. -/
theorem regime3 {n : Nat} (hn : 3320 ≤ n) : 2 * p_ed_ou_BW n < p_ou_ed_BW n := by
  apply reduction_peeling (by omega)
  let M := n - 72
  have hM : 3240 ≤ M := by omega
  rcases exists_tri_index hM with ⟨r, hr80, hr_le, hr_lt⟩
  have hpo := two_pow_le_po hr_le
  have hch := choose_7_bound (n / 2)
  have hexp := exp_dominates_poly r hr80
  -- Show 4 * (n / 2 + 8) ≤ (r + 1) * (r + 2) + 176
  have hu : 4 * (n / 2 + 8) ≤ (r + 1) * (r + 2) + 176 := by
    have hM2 : 2 * M ≤ (r + 1) * (r + 2) := by omega
    omega
  have hM1 : 2 * (M + 1) ≤ (r + 1) * (r + 2) := by omega
  have hu7 : 4 ^ 7 * (n / 2 + 8) ^ 7 ≤ ((r + 1) * (r + 2) + 176) ^ 7 := by
    have h := nat_pow_le_pow_mul (a := 4) (b := n / 2 + 8) (c := 1)
      (d := (r + 1) * (r + 2) + 176) (by simpa using hu) 7
    simpa using h
  -- Multiply 2*(M+1) and 4^7*(n/2+8)^7:
  have hprod : 2 * (M + 1) * (4 ^ 7 * (n / 2 + 8) ^ 7) ≤
      (r + 1) * (r + 2) * ((r + 1) * (r + 2) + 176) ^ 7 :=
    Nat.mul_le_mul hM1 hu7
  -- Hence 2 * 4^7 * (M+1) * (n/2+8)^7 < 4128768 * 2^r
  have h1 : 32768 * ((M + 1) * (n / 2 + 8) ^ 7) < 4128768 * 2 ^ r := by
    have heq : 32768 * ((M + 1) * (n / 2 + 8) ^ 7) = 2 * (M + 1) * (4 ^ 7 * (n / 2 + 8) ^ 7) := by
      have : 2 * 4 ^ 7 = 32768 := rfl
      rw [← this]; ac_rfl
    rw [heq]
    exact Nat.lt_of_le_of_lt hprod hexp
  -- Multiply by 20: 40 * (M+1) * (n/2+8)^7 * 16384 < 5040 * 16384 * 2^r
  -- Cancel 16384: 40 * (M+1) * (n/2+8)^7 < 5040 * 2^r
  -- Wait: 4128768 = 252 * 16384, and 32768 = 2 * 16384!
  -- So 2 * ((M+1) * (n/2+8)^7) < 252 * 2^r, i.e., 40 * (M+1) * (n/2+8)^7 < 5040 * 2^r!
  have h2 : 2 * ((M + 1) * (n / 2 + 8) ^ 7) < 252 * 2 ^ r := by
    have hmul : 16384 * (2 * ((M + 1) * (n / 2 + 8) ^ 7)) < 16384 * (252 * 2 ^ r) := by
      have ha : 16384 * (2 * ((M + 1) * (n / 2 + 8) ^ 7)) = 32768 * ((M + 1) * (n / 2 + 8) ^ 7) := by
        have : 16384 * 2 = 32768 := rfl; rw [← this, Nat.mul_assoc]
      have hb : 16384 * (252 * 2 ^ r) = 4128768 * 2 ^ r := by
        have : 16384 * 252 = 4128768 := rfl; rw [← this, Nat.mul_assoc]
      rw [ha, hb]; exact h1
    exact Nat.lt_of_mul_lt_mul_left hmul
  have h3 : 40 * ((M + 1) * (n / 2 + 8) ^ 7) < 5040 * 2 ^ r := by
    have hmul := Nat.mul_lt_mul_of_pos_left h2 (by omega : 0 < 20)
    have ha : 20 * (2 * ((M + 1) * (n / 2 + 8) ^ 7)) = 40 * ((M + 1) * (n / 2 + 8) ^ 7) := by
      rw [← Nat.mul_assoc]
    have hb : 20 * (252 * 2 ^ r) = 5040 * 2 ^ r := by
      rw [← Nat.mul_assoc]
    rwa [ha, hb] at hmul
  -- Combine with 5040 * choose (n/2+8) 7 ≤ (n/2+8)^7 and 2^r ≤ (M+1) * p_o M:
  have h4 : 5040 * (M + 1) * (40 * choose (n / 2 + 8) 7) ≤ 40 * ((M + 1) * (n / 2 + 8) ^ 7) := by
    have hlhs : 5040 * (M + 1) * (40 * choose (n / 2 + 8) 7) =
        40 * ((M + 1) * (5040 * choose (n / 2 + 8) 7)) := by ac_rfl
    rw [hlhs]
    exact Nat.mul_le_mul_left 40 (Nat.mul_le_mul_left (M + 1) hch)
  have h5 : 5040 * 2 ^ r ≤ 5040 * (M + 1) * p_o M := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left 5040 hpo
  have h6 : 5040 * (M + 1) * (40 * choose (n / 2 + 8) 7) < 5040 * (M + 1) * p_o M :=
    Nat.lt_of_le_of_lt h4 (Nat.lt_of_lt_of_le h3 h5)
  exact Nat.lt_of_mul_lt_mul_left h6

end AlanaziParityPartitions
