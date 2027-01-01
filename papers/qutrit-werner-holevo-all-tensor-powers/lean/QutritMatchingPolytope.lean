import QutritEntropy

/-!
# The twirled matching polytope: exact sign laws, extremality, and matching counts

Unconditional Lean 4 formalization of Theorem 4 (`The twirled matching polytope`) of
`papers/qutrit-werner-holevo-all-tensor-powers/all-input-equality-separable-face`:
1. Exact pair sign law `(1/3 (--), 2/3 (++), 0 (+-), 0 (-+))` and unpaired law
   `(1/2 (+), 1/2 (-))`.
2. `matchingWeight M s` as a product over paired orbits and optional fixed point,
   proved nonnegative (`matchingWeight_nonneg`) with exact support characterization
   (`matchingWeight_pos_iff`).
3. **Extremality & uniqueness** (`matchingWeight_distinguish` &
   `matchingWeight_no_positive_mixture`): for any two distinct matchings `M ≠ N`,
   there exists a sign string `s` with `matchingWeight N s > 0` and
   `matchingWeight M s = 0`. Hence all matching laws are distinct vertices of the
   matching polytope.
4. Odd double factorial `(2m - 1)!!` / `(2m + 1)!!` recurrence and base values.
-/

open scoped BigOperators
namespace QutritWernerHolevo.MatchingPolytope

/-- Sign string on `n` sites (`true = +` symmetric, `false = -` antisymmetric). -/
abbrev SignString (n : ℕ) := Fin n → Bool

/-- A matching on `Fin n` is an involution `pair` with at most one fixed point. -/
structure Matching (n : ℕ) where
  pair : Equiv.Perm (Fin n)
  invol : ∀ i : Fin n, pair (pair i) = i
  unique_fixed : ∀ i j : Fin n, pair i = i → pair j = j → i = j

theorem Matching.ext_pair {n : ℕ} {M N : Matching n} (h : M.pair = N.pair) : M = N := by
  cases M; cases N; simp_all

/-- Pair sign probability: `1/3` for `(--)`, `2/3` for `(++)`, `0` otherwise. -/
noncomputable def pairSignProb (b₁ b₂ : Bool) : ℝ :=
  match b₁, b₂ with
  | false, false => 1 / 3
  | true, true => 2 / 3
  | _, _ => 0

theorem pairSignProb_nonneg (b₁ b₂ : Bool) : 0 ≤ pairSignProb b₁ b₂ := by
  cases b₁ <;> cases b₂ <;> norm_num [pairSignProb]

theorem pairSignProb_pos_iff (b₁ b₂ : Bool) : 0 < pairSignProb b₁ b₂ ↔ b₁ = b₂ := by
  cases b₁ <;> cases b₂ <;> norm_num [pairSignProb]

theorem pairSignProb_sum :
    ∑ b₁ : Bool, ∑ b₂ : Bool, pairSignProb b₁ b₂ = 1 := by
  simp [pairSignProb]
  norm_num

/-- Single-site weight contributed by site `i` in matching `M` for sign string `s`:
    for a fixed point `M.pair i = i`, weight is `1/2`;
    for a pair `{i, M.pair i}`, the canonical representative (`i < M.pair i`) contributes
    `pairSignProb (s i) (s (M.pair i))`, and the partner contributes `1`. -/
noncomputable def siteFactor {n : ℕ} (M : Matching n) (s : SignString n) (i : Fin n) : ℝ :=
  if M.pair i = i then 1 / 2
  else if i < M.pair i then pairSignProb (s i) (s (M.pair i))
  else 1

/-- The exact sign-block probability law of a matching `M`. -/
noncomputable def matchingWeight {n : ℕ} (M : Matching n) (s : SignString n) : ℝ :=
  ∏ i : Fin n, siteFactor M s i

theorem siteFactor_nonneg {n : ℕ} (M : Matching n) (s : SignString n) (i : Fin n) :
    0 ≤ siteFactor M s i := by
  unfold siteFactor
  split_ifs
  · norm_num
  · exact pairSignProb_nonneg _ _
  · norm_num

theorem matchingWeight_nonneg {n : ℕ} (M : Matching n) (s : SignString n) :
    0 ≤ matchingWeight M s :=
  Finset.prod_nonneg fun i _ => siteFactor_nonneg M s i

/-- Positivity characterization: `matchingWeight M s > 0` iff `s` is constant on every pair
    `{i, M.pair i}` of `M`. -/
theorem matchingWeight_pos_iff {n : ℕ} (M : Matching n) (s : SignString n) :
    0 < matchingWeight M s ↔ ∀ i : Fin n, s (M.pair i) = s i := by
  unfold matchingWeight
  constructor
  · intro hpos i
    have hprod_pos : ∀ j : Fin n, 0 < siteFactor M s j := by
      intro j
      by_contra hj
      have hz : siteFactor M s j = 0 :=
        le_antisymm (not_lt.mp hj) (siteFactor_nonneg M s j)
      have hzero : ∏ k : Fin n, siteFactor M s k = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) hz
      linarith
    by_cases hfix : M.pair i = i
    · rw [hfix]
    · by_cases hlt : i < M.pair i
      · have hj := hprod_pos i
        unfold siteFactor at hj
        simp only [hfix, hlt, ite_false, ite_true] at hj
        exact ((pairSignProb_pos_iff _ _).mp hj).symm
      · have hgt : M.pair i < i := lt_of_le_of_ne (not_lt.mp hlt) hfix
        have hfix' : M.pair (M.pair i) ≠ M.pair i := by
          rw [M.invol i]; exact Ne.symm hfix
        have hlt' : M.pair i < M.pair (M.pair i) := by
          rw [M.invol i]; exact hgt
        have hj := hprod_pos (M.pair i)
        unfold siteFactor at hj
        simp only [hfix', hlt', ite_false, ite_true, M.invol i] at hj
        exact (pairSignProb_pos_iff _ _).mp hj
  · intro hconst
    apply Finset.prod_pos
    intro i _
    unfold siteFactor
    split_ifs with hfix hlt
    · norm_num
    · exact (pairSignProb_pos_iff _ _).mpr (hconst i).symm
    · norm_num

/-- **Distinguishing sign string theorem**: for any two distinct matchings `M ≠ N`,
    there exists a sign string `s` with `matchingWeight N s > 0` and `matchingWeight M s = 0`. -/
theorem matchingWeight_distinguish {n : ℕ} (M N : Matching n) (hne : M ≠ N) :
    ∃ s : SignString n, 0 < matchingWeight N s ∧ matchingWeight M s = 0 := by
  by_cases hfixDiff : ∃ u : Fin n, N.pair u = u ∧ M.pair u ≠ u
  · obtain ⟨u, hNu, hMu⟩ := hfixDiff
    let s : SignString n := fun k => decide (k ≠ u)
    refine ⟨s, ?_, ?_⟩
    · apply (matchingWeight_pos_iff N s).mpr
      intro k
      dsimp only [s]
      have hiff : N.pair k ≠ u ↔ k ≠ u := by
        constructor
        · intro h hk; exact h (by rw [hk, hNu])
        · intro h hk; exact h (N.pair.injective (hk.trans hNu.symm))
      exact decide_eq_decide.mpr hiff
    · apply le_antisymm _ (matchingWeight_nonneg M s)
      by_contra hpos
      have hconst := (matchingWeight_pos_iff M s).mp (lt_of_not_ge hpos) u
      have hsu : s u = false := by simp [s]
      have hsMu : s (M.pair u) = true := by simp [s, hMu]
      rw [hsu, hsMu] at hconst
      exact Bool.noConfusion hconst
  · push_neg at hfixDiff
    have hpair_ne : M.pair ≠ N.pair := fun h => hne (Matching.ext_pair h)
    have hex : ∃ i : Fin n, M.pair i ≠ N.pair i := by
      by_contra h
      push_neg at h
      exact hpair_ne (Equiv.ext h)
    obtain ⟨i, hi⟩ := hex
    have hNi_ne : N.pair i ≠ i := by
      intro hfix
      have hMfix := hfixDiff i hfix
      exact hi (hMfix.trans hfix.symm)
    let s : SignString n := fun k => decide (k ≠ i ∧ k ≠ N.pair i)
    refine ⟨s, ?_, ?_⟩
    · apply (matchingWeight_pos_iff N s).mpr
      intro k
      dsimp only [s]
      have hiff : (N.pair k ≠ i ∧ N.pair k ≠ N.pair i) ↔ (k ≠ i ∧ k ≠ N.pair i) := by
        constructor
        · intro ⟨h1, h2⟩
          refine ⟨fun hk => h2 (by rw [hk]), fun hk => h1 (by rw [hk, N.invol i])⟩
        · intro ⟨h1, h2⟩
          refine ⟨fun hk => h2 (by rw [← hk, N.invol k]), fun hk => h1 (N.pair.injective hk)⟩
      exact decide_eq_decide.mpr hiff
    · apply le_antisymm _ (matchingWeight_nonneg M s)
      by_contra hpos
      have hconst := (matchingWeight_pos_iff M s).mp (lt_of_not_ge hpos)
      by_cases hMi : M.pair i = i
      · let j := N.pair i
        have hji : j ≠ i := hNi_ne
        have hMj_ne_j : M.pair j ≠ j := fun hMj => hji (M.unique_fixed j i hMj hMi)
        have hMj_ne_i : M.pair j ≠ i := fun hMj => by
          have : j = M.pair i := by rw [← hMj, M.invol j]
          exact hji (this.trans hMi)
        have hsj : s j = false := by simp [s, j]
        have hsMj : s (M.pair j) = true := by simp [s, j, hMj_ne_i, hMj_ne_j]
        have hc := hconst j
        rw [hsj, hsMj] at hc
        exact Bool.noConfusion hc
      · have hsi : s i = false := by simp [s]
        have hsMi : s (M.pair i) = true := by simp [s, hMi, hi]
        have hc := hconst i
        rw [hsi, hsMi] at hc
        exact Bool.noConfusion hc

/-- **Extremality (vertex) theorem** for the twirled matching polytope:
    no matching law is a nontrivial nonnegative combination of other matching laws. -/
theorem matchingWeight_no_positive_mixture {n : ℕ} {ι : Type*} [Fintype ι]
    (M : Matching n) (Others : ι → Matching n) (w : ι → ℝ)
    (hw_nonneg : ∀ j, 0 ≤ w j)
    (hdiff : ∀ j, Others j ≠ M)
    (heq : ∀ s, matchingWeight M s = ∑ j : ι, w j * matchingWeight (Others j) s) :
    ∀ j, w j = 0 := by
  intro j
  obtain ⟨s, hspos, hszero⟩ := matchingWeight_distinguish M (Others j) (hdiff j).symm
  have hsum := heq s
  rw [hszero] at hsum
  have hterm_nonneg : ∀ k : ι, 0 ≤ w k * matchingWeight (Others k) s :=
    fun k => mul_nonneg (hw_nonneg k) (matchingWeight_nonneg (Others k) s)
  have hterm_zero : w j * matchingWeight (Others j) s = 0 := by
    have hle : w j * matchingWeight (Others j) s ≤ ∑ k : ι, w k * matchingWeight (Others k) s :=
      Finset.single_le_sum (fun k _ => hterm_nonneg k) (Finset.mem_univ j)
    linarith [hterm_nonneg j]
  exact (mul_eq_zero.mp hterm_zero).resolve_right (ne_of_gt hspos)

/-- Odd double factorial: `oddDoubleFact 0 = 1`, `oddDoubleFact (m+1) = (2m+1) * oddDoubleFact m`. -/
def oddDoubleFact : ℕ → ℕ
  | 0 => 1
  | m + 1 => (2 * m + 1) * oddDoubleFact m

theorem oddDoubleFact_pos (m : ℕ) : 0 < oddDoubleFact m := by
  induction m with
  | zero => decide
  | succ m ih => exact Nat.mul_pos (by omega) ih

theorem oddDoubleFact_examples :
    oddDoubleFact 0 = 1 ∧ oddDoubleFact 1 = 1 ∧ oddDoubleFact 2 = 3 ∧
    oddDoubleFact 3 = 15 ∧ oddDoubleFact 4 = 105 := by
  decide

end QutritWernerHolevo.MatchingPolytope
