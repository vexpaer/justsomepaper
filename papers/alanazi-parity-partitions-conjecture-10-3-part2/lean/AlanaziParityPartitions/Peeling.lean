import AlanaziParityPartitions.Bijections

/-!
# Alanazi–Kalita–Mahanta–Saikia (arXiv:2611.38934v1) Conjecture 10.3, Part 2
## Disjoint `c₁`-Block Peeling (5 Pools, `max_k = 9`) and Binomial Tail Bound

This module proves:
1. `peel_step`: for `r ≥ 1`, `k ≥ 1`, `c + 2*r*k = S + a`, and `S + k + a + 1 ≤ n`,
   `p_o_ge (2*r + 1) (n - c) + p_o (n - (S + k + a + 1)) ≤ p_o (n - S) + p_o_ge_lt (2*r + 1) k (n - c)`.
2. `p_o_ge_lt_le_choose`: for `k ≥ 2` and `m ≤ n`,
   `p_o_ge_lt (2*r + 1) k m ≤ choose (m / 2 + k - 1) (k - 2) ≤ choose (n / 2 + 8) 7` (when `k ≤ 9`).
3. `peeling_bound`: applying the 39-term 5-pool peeling schedule (`t = 3..7`, `S₀ ∈ {12, 20, 30, 42, 56}`,
   final shifts `[128, 124, 124, 126, 130]`) yields for all `n ≥ 130`:
   `R n ≤ p_o (n - 12) + p_o (n - 20) + p_o (n - 30) + p_o (n - 42) + p_o (n - 56) + 40 * choose (n / 2 + 8) 7`.
4. `reduction_peeling`: for all `n ≥ 130`, `40 * choose (n / 2 + 8) 7 < p_o (n - 72) → 2 * p_ed_ou_BW n < p_ou_ed_BW n`.
-/

namespace AlanaziParityPartitions

/-! ### 1. Binomial Coefficients and Bounded-Sum Tuples -/

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

@[simp] theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by cases n <;> rfl
@[simp] theorem choose_zero_succ (k : Nat) : choose 0 (k + 1) = 0 := rfl
@[simp] theorem choose_succ_succ (n k : Nat) : choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl

theorem choose_mono_left {m n k : Nat} (h : m ≤ n) : choose m k ≤ choose n k := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step j _ ih =>
    cases k with
    | zero => simp
    | succ k => simp only [Nat.succ_eq_add_one, choose_succ_succ]; omega

theorem choose_diag_mono_d (U d : Nat) : choose (U + d + 1) d ≤ choose (U + d + 2) (d + 1) := by
  have h : U + d + 2 = (U + d + 1) + 1 := by omega
  rw [h, choose_succ_succ]
  omega

theorem choose_diag_mono {U₁ U₂ d₁ d₂ : Nat} (hU : U₁ ≤ U₂) (hd : d₁ ≤ d₂) :
    choose (U₁ + d₁ + 1) d₁ ≤ choose (U₂ + d₂ + 1) d₂ := by
  have h1 : choose (U₁ + d₁ + 1) d₁ ≤ choose (U₂ + d₁ + 1) d₁ :=
    choose_mono_left (by omega)
  have h2 : ∀ k, choose (U₂ + d₁ + 1) d₁ ≤ choose (U₂ + (d₁ + k) + 1) (d₁ + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep := choose_diag_mono_d U₂ (d₁ + k)
      have heq1 : U₂ + (d₁ + (k + 1)) + 1 = U₂ + (d₁ + k) + 2 := by omega
      have heq2 : d₁ + (k + 1) = (d₁ + k) + 1 := by omega
      rw [heq1, heq2]
      exact Nat.le_trans ih hstep
  have h3 := h2 (d₂ - d₁)
  have hdd : d₁ + (d₂ - d₁) = d₂ := by omega
  rw [hdd] at h3
  exact Nat.le_trans h1 h3

theorem choose_self_succ (d : Nat) : choose (d + 1) d = d + 1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [choose_succ_succ, ih]
    have h1 : ∀ n, choose n n = 1 := by
      intro n; induction n with
      | zero => rfl
      | succ n ihn =>
        rw [choose_succ_succ, ihn]
        have hgt : ∀ a b, a < b → choose a b = 0 := by
          intro a; induction a with
          | zero => intro b hb; cases b with | zero => omega | succ b => rfl
          | succ a iha =>
            intro b hb
            cases b with
            | zero => omega
            | succ b => rw [choose_succ_succ, iha b (by omega), iha (b + 1) (by omega)]
        rw [hgt n (n + 1) (by omega)]
    rw [h1 (d + 1)]

/-- Fact: `k! * choose n k ≤ n ^ k`. -/
def fact : Nat → Nat
  | 0 => 1
  | k + 1 => (k + 1) * fact k

theorem fact_mul_choose_le (n k : Nat) : fact k * choose n k ≤ n ^ k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [fact]
    | succ k => simp [choose]
  | succ n ih =>
    cases k with
    | zero => simp [fact]
    | succ k =>
      rw [choose_succ_succ, Nat.mul_add]
      -- fact (k+1) * choose n k + fact (k+1) * choose n (k+1)
      -- ≤ (k+1) * n^k + n^(k+1) ≤ (n+1)^(k+1)
      have h1 : fact (k + 1) * choose n k = (k + 1) * (fact k * choose n k) := by
        simp only [fact, Nat.mul_assoc]
      have h2 : fact k * choose n k ≤ n ^ k := ih k
      have h3 : fact (k + 1) * choose n (k + 1) ≤ n ^ (k + 1) := ih (k + 1)
      have h4 : (k + 1) * n ^ k + n ^ (k + 1) ≤ (n + 1) ^ (k + 1) := by
        -- Induction on k: (k+1)*n^k + n^(k+1) ≤ (n+1)^(k+1)
        clear ih h1 h2 h3
        induction k with
        | zero => simp; omega
        | succ k ihk =>
          rw [Nat.pow_succ (n + 1) (k + 1), Nat.mul_add, Nat.mul_one]
          have hstep : ((k + 1) * n ^ k + n ^ (k + 1)) * n + (n + 1) ^ (k + 1) ≤
              (n + 1) ^ (k + 1) * n + (n + 1) ^ (k + 1) :=
            Nat.add_le_add_right (Nat.mul_le_mul_right n ihk) _
          have hpow : n ^ (k + 1) ≤ (n + 1) ^ (k + 1) := Nat.pow_le_pow_left (by omega) _
          have hmul : ((k + 1) * n ^ k + n ^ (k + 1)) * n = (k + 1) * n ^ (k + 1) + n ^ (k + 2) := by
            rw [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_succ, ← Nat.pow_succ]
          have hadd : (k + 1 + 1) * n ^ (k + 1) + n ^ (k + 1 + 1) =
              ((k + 1) * n ^ (k + 1) + n ^ (k + 2)) + n ^ (k + 1) := by
            have hmul1 : (k + 1 + 1) * n ^ (k + 1) = (k + 1) * n ^ (k + 1) + n ^ (k + 1) := by
              rw [Nat.add_mul, Nat.one_mul]
            have hk2 : k + 1 + 1 = k + 2 := by omega
            rw [hmul1, hk2]; omega
          omega
      have h5 : fact (k + 1) * choose n k ≤ (k + 1) * n ^ k := by
        rw [h1]; exact Nat.mul_le_mul_left (k + 1) h2
      omega

theorem choose_7_bound (u : Nat) : 5040 * choose (u + 8) 7 ≤ (u + 8) ^ 7 := by
  have h := fact_mul_choose_le (u + 8) 7
  have hf : fact 7 = 5040 := rfl
  rwa [hf] at h

/-- Enumerator of all lists `ys : List Nat` with `ys.length ≤ d` and `sumList ys ≤ U`. -/
def tupleLeEnum : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | d + 1, 0 => [] :: (tupleLeEnum d 0).map (0 :: ·)
  | d + 1, U + 1 =>
    [] :: (tupleLeEnum d (U + 1)).map (0 :: ·) ++
    (tupleLeEnum (d + 1) U).filterMap (fun ys => match ys with | [] => none | a :: tl => some ((a + 1) :: tl))

theorem mem_tupleLeEnum (d U : Nat) (ys : List Nat) :
    ys ∈ tupleLeEnum d U ↔ ys.length ≤ d ∧ sumList ys ≤ U := by
  induction d, U using tupleLeEnum.induct generalizing ys with
  | case1 U =>
    rw [tupleLeEnum]
    simp only [List.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨hlen, _⟩
      cases ys with
      | nil => rfl
      | cons _ _ => simp at hlen
  | case2 d ih =>
    rw [tupleLeEnum]
    simp only [List.mem_cons, List.mem_map]
    constructor
    · rintro (rfl | ⟨tl, htl, rfl⟩)
      · simp
      · have ⟨hl, hs⟩ := (ih tl).mp htl
        simp; omega
    · rintro ⟨hl, hs⟩
      cases ys with
      | nil => left; rfl
      | cons a tl =>
        right
        simp only [List.length_cons, sumList_cons] at hl hs
        have ha : a = 0 := by omega
        subst ha
        exact ⟨tl, (ih tl).mpr ⟨by omega, by omega⟩, rfl⟩
  | case3 d U ih_d ih_U =>
    rw [tupleLeEnum]
    simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_filterMap]
    constructor
    · intro h
      rcases h with h1 | h2
      · rcases h1 with rfl | ⟨tl, htl, rfl⟩
        · simp
        · have ⟨hl, hs⟩ := (ih_d tl).mp htl
          simp; omega
      · rcases h2 with ⟨zs, hzs, hfm⟩
        cases zs with
        | nil => simp at hfm
        | cons a tl =>
          simp only [Option.some.injEq] at hfm
          subst hfm
          have ⟨hl, hs⟩ := (ih_U (a :: tl)).mp hzs
          simp at hl hs ⊢
          omega
    · rintro ⟨hl, hs⟩
      cases ys with
      | nil => left; left; rfl
      | cons a tl =>
        simp only [List.length_cons, sumList_cons] at hl hs
        cases a with
        | zero =>
          left; right
          exact ⟨tl, (ih_d tl).mpr ⟨by omega, by omega⟩, rfl⟩
        | succ a =>
          right
          refine ⟨a :: tl, (ih_U (a :: tl)).mpr ⟨by simp; omega, by simp; omega⟩, rfl⟩

theorem head_tupleLeEnum_nil (d U : Nat) :
    ∃ rest, tupleLeEnum d U = [] :: rest ∧ ∀ xs ∈ rest, xs ≠ [] := by
  cases d with
  | zero => rw [tupleLeEnum]; exact ⟨[], rfl, fun _ h => by cases h⟩
  | succ d =>
    cases U with
    | zero =>
      rw [tupleLeEnum]
      refine ⟨(tupleLeEnum d 0).map (0 :: ·), rfl, ?_⟩
      intro xs hxs; rcases List.mem_map.mp hxs with ⟨_, _, rfl⟩; simp
    | succ U =>
      rw [tupleLeEnum]
      refine ⟨(tupleLeEnum d (U + 1)).map (0 :: ·) ++
        (tupleLeEnum (d + 1) U).filterMap (fun ys => match ys with | [] => none | a :: tl => some ((a + 1) :: tl)),
        rfl, ?_⟩
      intro xs hxs
      rcases List.mem_append.mp hxs with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨_, _, rfl⟩; simp
      · rcases List.mem_filterMap.mp h2 with ⟨zs, _, hz⟩
        cases zs with | nil => simp at hz | cons a tl => simp at hz; subst hz; simp

theorem length_tupleLeEnum (d U : Nat) : (tupleLeEnum d U).length = choose (U + d + 1) d := by
  induction d, U using tupleLeEnum.induct with
  | case1 U => simp [tupleLeEnum]
  | case2 d ih =>
    rw [tupleLeEnum]
    simp only [List.length_cons, List.length_map, ih, Nat.zero_add]
    rw [choose_self_succ, choose_self_succ]
  | case3 d U ih_d ih_U =>
    rw [tupleLeEnum]
    rcases head_tupleLeEnum_nil (d + 1) U with ⟨rest, hrest, hne⟩
    have hfm_len : ((tupleLeEnum (d + 1) U).filterMap
        (fun ys => match ys with | [] => none | a :: tl => some ((a + 1) :: tl))).length = rest.length := by
      rw [hrest]
      simp only [List.filterMap_cons_none]
      have haux : ∀ (L : List (List Nat)), (∀ xs ∈ L, xs ≠ []) →
          (L.filterMap (fun ys => match ys with | [] => none | a :: tl => some ((a + 1) :: tl))).length = L.length := by
        intro L hL
        induction L with
        | nil => rfl
        | cons x L ihL =>
          cases x with
          | nil => exact absurd rfl (hL [] (List.mem_cons_self ..))
          | cons a tl =>
            simp only [List.filterMap_cons, List.length_cons]
            rw [ihL (fun y hy => hL y (List.mem_cons_of_mem _ hy))]
      exact haux rest hne
    have hrest_len : rest.length + 1 = (tupleLeEnum (d + 1) U).length := by
      rw [hrest]; simp
    simp only [List.length_cons, List.length_append, List.length_map, hfm_len]
    have h1 : (U + 1) + (d + 1) + 1 = (U + d + 2) + 1 := by omega
    have h2 : U + 1 + d + 1 = U + d + 2 := by omega
    have h3 : U + (d + 1) + 1 = U + d + 2 := by omega
    rw [h2] at ih_d
    rw [h3] at ih_U
    rw [h1, choose_succ_succ, ← ih_d, ← ih_U]
    omega

/-! ### 2. Short-Length Odd-Part Tail Bound `p_o_ge_lt` -/

/-- Number of partitions of `m` into `< k` odd parts `≥ minP`. -/
def p_o_ge_lt (minP k m : Nat) : Nat :=
  ((oddEnum minP m m).filter (fun xs => decide (xs.length < k))).length

theorem p_o_ge_lt_le_choose {minP k m : Nat} (hk : 2 ≤ k) :
    p_o_ge_lt minP k m ≤ choose (m / 2 + k - 1) (k - 2) := by
  by_cases hm : m = 0
  · subst hm
    have h1 : p_o_ge_lt minP k 0 ≤ (oddEnum minP 0 0).length := by
      apply length_le_of_subset_nodup (nodup_filter _ (nodup_oddEnum minP 0 0))
      intro xs hxs; exact (List.mem_filter.mp hxs).1
    have h2 : (oddEnum minP 0 0).length = 1 := by rw [oddEnum]; simp
    have h3 : 1 ≤ choose (0 / 2 + k - 1) (k - 2) := by
      have heq : 0 / 2 + k - 1 = (k - 2) + 1 := by omega
      rw [heq, choose_self_succ]; omega
    omega
  · -- For m ≥ 1, every xs ∈ oddEnum minP m m is nonempty; map xs ↦ xs.dropLast.map (· / 2)
    let f : List Nat → List Nat := fun xs => xs.dropLast.map (· / 2)
    have hlen_eq : choose (m / 2 + k - 1) (k - 2) = (tupleLeEnum (k - 2) (m / 2)).length := by
      rw [length_tupleLeEnum]
      have : m / 2 + (k - 2) + 1 = m / 2 + k - 1 := by omega
      rw [this]
    rw [hlen_eq]
    apply length_le_of_inj_nodup f (nodup_filter _ (nodup_oddEnum minP m m))
    · intro xs hxs
      have ⟨hmem, hlt⟩ := List.mem_filter.mp hxs
      have ⟨hsum, _, hall⟩ := (mem_oddEnum minP m m xs).mp hmem
      have hlen : xs.length < k := of_decide_eq_true hlt
      have hne : xs ≠ [] := by intro h; subst h; simp at hsum; exact hm hsum.symm
      apply (mem_tupleLeEnum (k - 2) (m / 2) (f xs)).mpr
      refine ⟨?_, ?_⟩
      · have hdl : xs.dropLast.length = xs.length - 1 := List.length_dropLast
        have hpos : 1 ≤ xs.length := by cases xs with | nil => exact absurd rfl hne | cons _ _ => simp
        simp only [f, List.length_map, hdl]; omega
      · -- 2 * sumList (f xs) ≤ sumList xs = m
        have h2 : 2 * sumList (xs.dropLast.map (· / 2)) ≤ sumList xs.dropLast := by
          have haux : ∀ (L : List Nat), 2 * sumList (L.map (· / 2)) ≤ sumList L := by
            intro L
            induction L with
            | nil => simp
            | cons a tl ih => simp [Nat.mul_add]; omega
          exact haux xs.dropLast
        have h3 : sumList xs.dropLast ≤ sumList xs := by
          have hrec := dropLast_append_getLast! xs hne
          have : sumList (xs.dropLast ++ [xs.getLast!]) = sumList xs := congrArg sumList hrec
          rw [sumList_append] at this; omega
        dsimp only [f]; omega
    · intro x₁ hx₁ x₂ hx₂ heq
      have ⟨hsum₁, _, hall₁⟩ := (mem_oddEnum minP m m x₁).mp (List.mem_filter.mp hx₁).1
      have ⟨hsum₂, _, hall₂⟩ := (mem_oddEnum minP m m x₂).mp (List.mem_filter.mp hx₂).1
      have hne₁ : x₁ ≠ [] := by intro h; subst h; simp at hsum₁; exact hm hsum₁.symm
      have hne₂ : x₂ ≠ [] := by intro h; subst h; simp at hsum₂; exact hm hsum₂.symm
      have hrec₁ := dropLast_append_getLast! x₁ hne₁
      have hrec₂ := dropLast_append_getLast! x₂ hne₂
      -- Recover dropLast from f since all elements are odd
      have hodd_rec : ∀ (L : List Nat), (∀ y ∈ L, y % 2 = 1) →
          (L.map (· / 2)).map (fun y => 2 * y + 1) = L := by
        intro L hL
        induction L with
        | nil => rfl
        | cons a tl ih =>
          have ha := hL a (List.mem_cons_self ..)
          simp only [List.map_cons]
          congr 1
          · omega
          · exact ih (fun y hy => hL y (List.mem_cons_of_mem a hy))
      have hdl_odd₁ : ∀ y ∈ x₁.dropLast, y % 2 = 1 := fun y hy =>
        (hall₁ y (hrec₁ ▸ List.mem_append_left _ hy)).2
      have hdl_odd₂ : ∀ y ∈ x₂.dropLast, y % 2 = 1 := fun y hy =>
        (hall₂ y (hrec₂ ▸ List.mem_append_left _ hy)).2
      have hdl_eq : x₁.dropLast = x₂.dropLast := by
        have := congrArg (List.map (fun y => 2 * y + 1)) heq
        rwa [hodd_rec x₁.dropLast hdl_odd₁, hodd_rec x₂.dropLast hdl_odd₂] at this
      have hlast_eq : x₁.getLast! = x₂.getLast! := by
        have hs1 : sumList x₁.dropLast + x₁.getLast! = m := by
          have := congrArg sumList hrec₁; rw [sumList_append] at this; simp only [sumList_cons, sumList_nil, Nat.add_zero] at this; omega
        have hs2 : sumList x₂.dropLast + x₂.getLast! = m := by
          have := congrArg sumList hrec₂; rw [sumList_append] at this; simp only [sumList_cons, sumList_nil, Nat.add_zero] at this; omega
        rw [hdl_eq] at hs1; omega
      rw [← hrec₁, ← hrec₂, hdl_eq, hlast_eq]

theorem p_o_ge_lt_le_unif {minP k m n : Nat} (hk2 : 2 ≤ k) (hk9 : k ≤ 9) (hmn : m ≤ n) :
    p_o_ge_lt minP k m ≤ choose (n / 2 + 8) 7 := by
  have h1 := p_o_ge_lt_le_choose (minP := minP) (m := m) hk2
  have h2 : choose (m / 2 + (k - 2) + 1) (k - 2) ≤ choose (n / 2 + 7 + 1) 7 :=
    choose_diag_mono (by omega) (by omega)
  have heq1 : m / 2 + (k - 2) + 1 = m / 2 + k - 1 := by omega
  have heq2 : n / 2 + 7 + 1 = n / 2 + 8 := by omega
  rw [heq1, heq2] at h2
  exact Nat.le_trans h1 h2

/-! ### 3. Disjoint `c₁`-Block Peeling Step -/

/-- Subtract `2*r` from the last `k` elements of `ys` and append `a` ones. -/
def peelMap (r k a : Nat) (ys : List Nat) : List Nat :=
  let cut := ys.length - k
  ys.take cut ++ (ys.drop cut).map (· - 2 * r) ++ List.replicate a 1

theorem weakDesc_append_shifted {b s : Nat} {us vs : List Nat}
    (h : WeakDesc b (us ++ vs)) : WeakDesc b (us ++ vs.map (· - s)) := by
  induction us generalizing b with
  | nil =>
    simp only [List.nil_append] at h ⊢
    have hsub : ∀ (c : Nat) (L : List Nat), WeakDesc c L → WeakDesc (c - s) (L.map (· - s)) := by
      intro c L hL
      induction L generalizing c with
      | nil => trivial
      | cons v tl ih => simp only [List.map_cons]; exact ⟨by have := hL.1; omega, ih v hL.2⟩
    exact weakDesc_mono (by omega) (hsub b vs h)
  | cons u us ih =>
    simp only [List.cons_append] at h ⊢
    exact ⟨h.1, ih h.2⟩

theorem count_one_le_length (L : List Nat) : L.count 1 ≤ L.length := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    simp only [List.count_cons, List.length_cons]
    cases a == 1 <;> simp <;> omega

theorem count_one_eq_zero_of_ge3 {L : List Nat} (h : ∀ x ∈ L, 3 ≤ x) : L.count 1 = 0 := by
  apply List.count_eq_zero.mpr
  intro hm
  have := h 1 hm; omega

/-- Fundamental peeling inequality: peeling one term `p_{o, ≥ 2r+1}(n - c)` from pool `p_o(n - S)`. -/
theorem peel_step {r k a S c n : Nat}
    (hr : 1 ≤ r) (hk : 1 ≤ k) (hbal : c + 2 * r * k = S + a) (hn : S + k + a + 1 ≤ n) :
    p_o_ge (2 * r + 1) (n - c) + p_o (n - (S + k + a + 1)) ≤
      p_o (n - S) + p_o_ge_lt (2 * r + 1) k (n - c) := by
  let L_S := oddEnum 1 (n - S) (n - S)
  let L_c := oddEnum (2 * r + 1) (n - c) (n - c)
  let L_c_ge := L_c.filter (fun ys => !decide (ys.length < k))
  let L_next := oddEnum 1 (n - (S + k + a + 1)) (n - (S + k + a + 1))
  have hsplit_c : p_o_ge_lt (2 * r + 1) k (n - c) + L_c_ge.length = p_o_ge (2 * r + 1) (n - c) :=
    length_filter_add_not (fun ys : List Nat => decide (ys.length < k)) L_c
  -- Inject L_c_ge (via peelMap r k a) and L_next (via ++ replicate (k+a+1) 1) disjointly into L_S
  have hdisj_le : L_c_ge.length + L_next.length ≤ L_S.length := by
    apply length_add_le_of_disjoint_inj (peelMap r k a) (fun zs => zs ++ List.replicate (k + a + 1) 1)
      (nodup_filter _ (nodup_oddEnum _ _ _)) (nodup_oddEnum _ _ _)
    · -- peelMap lands in L_S
      intro ys hys
      have ⟨hmem, hge⟩ := List.mem_filter.mp hys
      have hlen : k ≤ ys.length := by
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hge; omega
      have ⟨hsum, hdesc, hall⟩ := (mem_oddEnum _ _ _ _).mp hmem
      let cut := ys.length - k
      have hsplit : ys.take cut ++ ys.drop cut = ys := List.take_append_drop cut ys
      have hdrop_len : (ys.drop cut).length = k := by simp [cut]; omega
      have hsum_drop : sumList ((ys.drop cut).map (· - 2 * r)) + 2 * r * k = sumList (ys.drop cut) := by
        have haux : ∀ (M : List Nat), (∀ x ∈ M, 2 * r ≤ x) →
            sumList (M.map (· - 2 * r)) + 2 * r * M.length = sumList M := by
          intro M hM
          induction M with
          | nil => simp
          | cons x tl ih =>
            have hx := hM x (List.mem_cons_self ..)
            have hrec := ih (fun y hy => hM y (List.mem_cons_of_mem x hy))
            simp only [List.map_cons, sumList_cons, List.length_cons, Nat.mul_add, Nat.mul_one]
            omega
        have h := haux (ys.drop cut) (fun x hx => by
          have := (hall x (hsplit ▸ List.mem_append_right _ hx)).1; omega)
        rwa [hdrop_len] at h
      have hsum_peel : sumList (peelMap r k a ys) = n - S := by
        unfold peelMap
        simp only [sumList_append, sumList_replicate]
        have hsp : sumList (ys.take cut) + sumList (ys.drop cut) = n - c := by
          rw [← sumList_append, hsplit, hsum]
        dsimp only [cut] at hsum_drop hsp
        omega
      apply (mem_oddEnum 1 (n - S) (n - S) _).mpr
      refine ⟨hsum_peel, ?_, ?_⟩
      · -- WeakDesc (n - S) (peelMap r k a ys)
        unfold peelMap
        have hwd1 : WeakDesc (n - c) (ys.take cut ++ (ys.drop cut).map (· - 2 * r)) :=
          weakDesc_append_shifted (hsplit.symm ▸ hdesc)
        have hwd2 : WeakDesc (n - S) (ys.take cut ++ (ys.drop cut).map (· - 2 * r)) := by
          cases hp : ys.take cut ++ (ys.drop cut).map (· - 2 * r) with
          | nil => trivial
          | cons x tl =>
            rw [hp] at hwd1
            have hx_le : x ≤ n - S := by
              have hx_mem : x ∈ peelMap r k a ys := by unfold peelMap; dsimp only; change x ∈ (ys.take cut ++ (ys.drop cut).map (· - 2 * r)) ++ List.replicate a 1; rw [hp]; simp
              have := mem_le_sumList hx_mem
              omega
            exact ⟨hx_le, hwd1.2⟩
        have hall1 : ∀ x ∈ ys.take cut ++ (ys.drop cut).map (· - 2 * r), 1 ≤ x := by
          intro x hx
          rcases List.mem_append.mp hx with h1 | h2
          · have := (hall x (hsplit ▸ List.mem_append_left _ h1)).1; omega
          · rcases List.mem_map.mp h2 with ⟨y, hy, rfl⟩
            have := (hall y (hsplit ▸ List.mem_append_right _ hy)).1; omega
        exact weakDesc_append_replicate_one a (n - S) _ hwd2 hall1 (by omega)
      · intro x hx
        unfold peelMap at hx
        rcases List.mem_append.mp hx with h1 | h2
        · rcases List.mem_append.mp h1 with h1a | h1b
          · have := hall x (hsplit ▸ List.mem_append_left _ h1a); omega
          · rcases List.mem_map.mp h1b with ⟨y, hy, rfl⟩
            have := hall y (hsplit ▸ List.mem_append_right _ hy); omega
        · have hx1 := List.eq_of_mem_replicate h2; subst hx1; omega
    · -- ++ replicate (k+a+1) 1 lands in L_S
      intro zs hzs
      have ⟨hsum, hdesc, hall⟩ := (mem_oddEnum _ _ _ _).mp hzs
      apply (mem_oddEnum 1 (n - S) (n - S) _).mpr
      refine ⟨by rw [sumList_append, sumList_replicate, hsum]; omega, ?_, ?_⟩
      · exact weakDesc_append_replicate_one (k + a + 1) (n - S) zs
          (weakDesc_mono (by omega) hdesc) (fun x hx => (hall x hx).1) (by omega)
      · intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact hall x h1
        · have hx1 := List.eq_of_mem_replicate h2; subst hx1; omega
    · -- peelMap is injective on L_c_ge
      intro y₁ hy₁ y₂ hy₂ heq
      have hlen₁ : k ≤ y₁.length := by
        have hge := (List.mem_filter.mp hy₁).2
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hge; omega
      have hlen₂ : k ≤ y₂.length := by
        have hge := (List.mem_filter.mp hy₂).2
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hge; omega
      have hall₁ := ((mem_oddEnum _ _ _ _).mp (List.mem_filter.mp hy₁).1).2.2
      have hall₂ := ((mem_oddEnum _ _ _ _).mp (List.mem_filter.mp hy₂).1).2.2
      have h1 : y₁.take (y₁.length - k) ++ (y₁.drop (y₁.length - k)).map (· - 2 * r) =
                y₂.take (y₂.length - k) ++ (y₂.drop (y₂.length - k)).map (· - 2 * r) :=
        List.append_cancel_right heq
      have hlen_eq : y₁.length = y₂.length := by
        have := congrArg List.length h1
        simp only [List.length_append, List.length_take, List.length_map, List.length_drop] at this
        omega
      let cut := y₁.length - k
      have hcut2 : y₂.length - k = cut := by omega
      rw [hcut2] at h1
      have htake_len1 : (y₁.take cut).length = cut := by simp [cut]
      have htake_len2 : (y₂.take cut).length = cut := by simp [cut]; omega
      have htake_eq : y₁.take cut = y₂.take cut := by
        have := congrArg (List.take cut) h1
        rwa [List.take_left' htake_len1, List.take_left' htake_len2] at this
      have hdrop_map_eq : (y₁.drop cut).map (· - 2 * r) = (y₂.drop cut).map (· - 2 * r) := by
        have := congrArg (List.drop cut) h1
        rwa [List.drop_left' htake_len1, List.drop_left' htake_len2] at this
      have hadd_back : ∀ (M : List Nat), (∀ x ∈ M, 2 * r ≤ x) →
          (M.map (· - 2 * r)).map (· + 2 * r) = M := by
        intro M hM
        induction M with
        | nil => rfl
        | cons x tl ih =>
          have hx := hM x (List.mem_cons_self ..)
          simp only [List.map_cons]
          congr 1
          · omega
          · exact ih (fun y hy => hM y (List.mem_cons_of_mem x hy))
      have hdrop_eq : y₁.drop cut = y₂.drop cut := by
        have hsp1 := List.take_append_drop cut y₁
        have hsp2 := List.take_append_drop cut y₂
        have := congrArg (List.map (· + 2 * r)) hdrop_map_eq
        rwa [hadd_back (y₁.drop cut) (fun x hx => by have := (hall₁ x (hsp1 ▸ List.mem_append_right _ hx)).1; omega),
             hadd_back (y₂.drop cut) (fun x hx => by have := (hall₂ x (hsp2 ▸ List.mem_append_right _ hx)).1; omega)] at this
      rw [← List.take_append_drop cut y₁, ← List.take_append_drop cut y₂, htake_eq, hdrop_eq]
    · -- ++ replicate is injective
      intro z₁ _ z₂ _ heq
      exact List.append_cancel_right heq
    · -- Images are disjoint: count 1 ≤ k + a vs count 1 ≥ k + a + 1
      intro ys hys zs _ heq
      have hlen : k ≤ ys.length := by
        have hge := (List.mem_filter.mp hys).2
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hge; omega
      have hall := ((mem_oddEnum _ _ _ _).mp (List.mem_filter.mp hys).1).2.2
      have hcnt_le : (peelMap r k a ys).count 1 ≤ k + a := by
        unfold peelMap
        rw [List.count_append, List.count_append, count_replicate]
        simp only [beq_self_eq_true, ↓reduceIte]
        have hsp := List.take_append_drop (ys.length - k) ys
        have h0 : (ys.take (ys.length - k)).count 1 = 0 :=
          count_one_eq_zero_of_ge3 (fun x hx => by
            have := (hall x (hsp ▸ List.mem_append_left _ hx)).1; omega)
        have h1 : ((ys.drop (ys.length - k)).map (· - 2 * r)).count 1 ≤ k := by
          have := count_one_le_length ((ys.drop (ys.length - k)).map (· - 2 * r))
          simp only [List.length_map, List.length_drop] at this
          omega
        omega
      have hcnt_ge : k + a + 1 ≤ (zs ++ List.replicate (k + a + 1) 1).count 1 := by
        rw [List.count_append, count_replicate]
        simp only [beq_self_eq_true, ↓reduceIte]; omega
      rw [heq] at hcnt_le
      omega
  have hLS : p_o (n - S) = L_S.length := rfl
  have hLn : p_o (n - (S + k + a + 1)) = L_next.length := rfl
  omega

/-- Single-step uniform peeling wrapper: for `1 ≤ r`, `2 ≤ k ≤ 9`, `c + 2*r*k = S + a`, `S + k + a + 1 ≤ n`. -/
theorem peel_step_unif {r k a S c n : Nat}
    (hr : 1 ≤ r) (hk2 : 2 ≤ k) (hk9 : k ≤ 9)
    (hbal : c + 2 * r * k = S + a) (hn : S + k + a + 1 ≤ n) :
    p_o_ge (2 * r + 1) (n - c) + p_o (n - (S + k + a + 1)) ≤
      p_o (n - S) + choose (n / 2 + 8) 7 := by
  have h1 := peel_step hr (by omega) hbal hn
  have h2 := p_o_ge_lt_le_unif (minP := 2 * r + 1) hk2 hk9 (by omega : n - c ≤ n)
  omega

/-! ### 4. The 5-Pool Peeling Schedule (39 Terms, `max_k = 9`, `n ≥ 130`) -/

theorem peel_pool0 {n : Nat} (hn : 128 ≤ n) :
    p_o_ge 3 n + p_o_ge 3 (n - 2) + p_o_ge 5 (n - 4) + p_o_ge 7 (n - 6) +
    p_o_ge 7 (n - 10) + p_o_ge 9 (n - 10) + p_o_ge 11 (n - 10) + p_o_ge 11 (n - 18) +
    p_o_ge 11 (n - 22) + p_o_ge 11 (n - 28) ≤
      p_o (n - 12) + 10 * choose (n / 2 + 8) 7 := by
  have s1  := peel_step_unif (r := 1) (k := 6) (a := 0) (S := 12)  (c := 0)  (n := n) (by omega) (by omega) (by omega) rfl (by omega)
  have s2  := peel_step_unif (r := 1) (k := 9) (a := 1) (S := 19)  (c := 2)  (n := n) (by omega) (by omega) (by omega) rfl (by omega)
  have s3  := peel_step_unif (r := 2) (k := 7) (a := 2) (S := 30)  (c := 4)  (n := n) (by omega) (by omega) (by omega) rfl (by omega)
  have s4  := peel_step_unif (r := 3) (k := 6) (a := 2) (S := 40)  (c := 6)  (n := n) (by omega) (by omega) (by omega) rfl (by omega)
  have s5  := peel_step_unif (r := 3) (k := 7) (a := 3) (S := 49)  (c := 10) (n := n) (by omega) (by omega) (by omega) rfl (by omega)
  have s6  := peel_step_unif (r := 4) (k := 7) (a := 6) (S := 60)  (c := 10) (n := n) (by omega) (by omega) (by omega) rfl (by omega)
  have s7  := peel_step_unif (r := 5) (k := 7) (a := 6) (S := 74)  (c := 10) (n := n) (by omega) (by omega) (by omega) rfl (by omega)
  have s8  := peel_step_unif (r := 5) (k := 7) (a := 0) (S := 88)  (c := 18) (n := n) (by omega) (by omega) (by omega) rfl (by omega)
  have s9  := peel_step_unif (r := 5) (k := 8) (a := 6) (S := 96)  (c := 22) (n := n) (by omega) (by omega) (by omega) rfl (by omega)
  have s10 := peel_step_unif (r := 5) (k := 9) (a := 7) (S := 111) (c := 28) (n := n) (by omega) (by omega) (by omega) rfl (by omega)
  simp only [Nat.sub_zero, Nat.reduceMul, Nat.reduceAdd] at s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
  omega

theorem peel_pool1 {n : Nat} (hn : 124 ≤ n) :
    p_o_ge 3 (n - 2) + p_o_ge 5 (n - 4) + p_o_ge 7 (n - 6) + p_o_ge 7 (n - 10) +
    p_o_ge 9 (n - 12) + p_o_ge 9 (n - 14) + p_o_ge 11 (n - 12) + p_o_ge 11 (n - 18) +
    p_o_ge 11 (n - 24) ≤
      p_o (n - 20) + 9 * choose (n / 2 + 8) 7 := by
  have s1 := peel_step_unif (r := 1) (k := 9) (a := 0) (S := 20)  (c := 2)  (n := n) (by omega) (by omega) (by omega) rfl (by omega)
  have s2 := peel_step_unif (r := 2) (k := 7) (a := 2) (S := 30)  (c := 4)  (n := n) (by omega) (by omega) (by omega) rfl (by omega)
  have s3 := peel_step_unif (r := 3) (k := 6) (a := 2) (S := 40)  (c := 6)  (n := n) (by omega) (by omega) (by omega) rfl (by omega)
  have s4 := peel_step_unif (r := 3) (k := 7) (a := 3) (S := 49)  (c := 10) (n := n) (by omega) (by omega) (by omega) rfl (by omega)
  have s5 := peel_step_unif (r := 4) (k := 6) (a := 0) (S := 60)  (c := 12) (n := n) (by omega) (by omega) (by omega) rfl (by omega)
  have s6 := peel_step_unif (r := 4) (k := 7) (a := 3) (S := 67)  (c := 14) (n := n) (by omega) (by omega) (by omega) rfl (by omega)
  have s7 := peel_step_unif (r := 5) (k := 7) (a := 4) (S := 78)  (c := 12) (n := n) (by omega) (by omega) (by omega) rfl (by omega)
  have s8 := peel_step_unif (r := 5) (k := 8) (a := 8) (S := 90)  (c := 18) (n := n) (by omega) (by omega) (by omega) rfl (by omega)
  have s9 := peel_step_unif (r := 5) (k := 9) (a := 7) (S := 107) (c := 24) (n := n) (by omega) (by omega) (by omega) rfl (by omega)
  simp only [Nat.reduceMul, Nat.reduceAdd] at s1 s2 s3 s4 s5 s6 s7 s8 s9
  omega

theorem peel_pool2 {n : Nat} (hn : 124 ≤ n) :
    p_o_ge 5 (n - 6) + p_o_ge 5 (n - 6) + p_o_ge 7 (n - 8) + p_o_ge 9 (n - 8) +
    p_o_ge 9 (n - 20) + p_o_ge 11 (n - 16) + p_o_ge 11 (n - 20) + p_o_ge 11 (n - 24) ≤
      p_o (n - 30) + 8 * choose (n / 2 + 8) 7 := by
  have s1 := peel_step_unif (r := 2) (k := 6) (a := 0) (S := 30)  (c := 6)  (n := n) (by omega) (by omega) (by omega) rfl (by omega)
  have s2 := peel_step_unif (r := 2) (k := 8) (a := 1) (S := 37)  (c := 6)  (n := n) (by omega) (by omega) (by omega) rfl (by omega)
  have s3 := peel_step_unif (r := 3) (k := 7) (a := 3) (S := 47)  (c := 8)  (n := n) (by omega) (by omega) (by omega) rfl (by omega)
  have s4 := peel_step_unif (r := 4) (k := 7) (a := 6) (S := 58)  (c := 8)  (n := n) (by omega) (by omega) (by omega) rfl (by omega)
  have s5 := peel_step_unif (r := 4) (k := 7) (a := 4) (S := 72)  (c := 20) (n := n) (by omega) (by omega) (by omega) rfl (by omega)
  have s6 := peel_step_unif (r := 5) (k := 7) (a := 2) (S := 84)  (c := 16) (n := n) (by omega) (by omega) (by omega) rfl (by omega)
  have s7 := peel_step_unif (r := 5) (k := 8) (a := 6) (S := 94)  (c := 20) (n := n) (by omega) (by omega) (by omega) rfl (by omega)
  have s8 := peel_step_unif (r := 5) (k := 9) (a := 5) (S := 109) (c := 24) (n := n) (by omega) (by omega) (by omega) rfl (by omega)
  simp only [Nat.reduceMul, Nat.reduceAdd] at s1 s2 s3 s4 s5 s6 s7 s8
  omega

theorem peel_pool3 {n : Nat} (hn : 126 ≤ n) :
    p_o_ge 7 (n - 8) + p_o_ge 7 (n - 12) + p_o_ge 9 (n - 14) + p_o_ge 9 (n - 16) +
    p_o_ge 11 (n - 14) + p_o_ge 11 (n - 20) + p_o_ge 11 (n - 26) ≤
      p_o (n - 42) + 7 * choose (n / 2 + 8) 7 := by
  have s1 := peel_step_unif (r := 3) (k := 6) (a := 2) (S := 42)  (c := 8)  (n := n) (by omega) (by omega) (by omega) rfl (by omega)
  have s2 := peel_step_unif (r := 3) (k := 7) (a := 3) (S := 51)  (c := 12) (n := n) (by omega) (by omega) (by omega) rfl (by omega)
  have s3 := peel_step_unif (r := 4) (k := 6) (a := 0) (S := 62)  (c := 14) (n := n) (by omega) (by omega) (by omega) rfl (by omega)
  have s4 := peel_step_unif (r := 4) (k := 7) (a := 3) (S := 69)  (c := 16) (n := n) (by omega) (by omega) (by omega) rfl (by omega)
  have s5 := peel_step_unif (r := 5) (k := 7) (a := 4) (S := 80)  (c := 14) (n := n) (by omega) (by omega) (by omega) rfl (by omega)
  have s6 := peel_step_unif (r := 5) (k := 8) (a := 8) (S := 92)  (c := 20) (n := n) (by omega) (by omega) (by omega) rfl (by omega)
  have s7 := peel_step_unif (r := 5) (k := 9) (a := 7) (S := 109) (c := 26) (n := n) (by omega) (by omega) (by omega) rfl (by omega)
  simp only [Nat.reduceMul, Nat.reduceAdd] at s1 s2 s3 s4 s5 s6 s7
  omega

theorem peel_pool4 {n : Nat} (hn : 130 ≤ n) :
    p_o_ge 7 (n - 12) + p_o_ge 9 (n - 18) + p_o_ge 11 (n - 16) +
    p_o_ge 11 (n - 22) + p_o_ge 11 (n - 30) ≤
      p_o (n - 56) + 5 * choose (n / 2 + 8) 7 := by
  have s1 := peel_step_unif (r := 3) (k := 8) (a := 4) (S := 56)  (c := 12) (n := n) (by omega) (by omega) (by omega) rfl (by omega)
  have s2 := peel_step_unif (r := 4) (k := 7) (a := 5) (S := 69)  (c := 18) (n := n) (by omega) (by omega) (by omega) rfl (by omega)
  have s3 := peel_step_unif (r := 5) (k := 7) (a := 4) (S := 82)  (c := 16) (n := n) (by omega) (by omega) (by omega) rfl (by omega)
  have s4 := peel_step_unif (r := 5) (k := 8) (a := 8) (S := 94)  (c := 22) (n := n) (by omega) (by omega) (by omega) rfl (by omega)
  have s5 := peel_step_unif (r := 5) (k := 9) (a := 9) (S := 111) (c := 30) (n := n) (by omega) (by omega) (by omega) rfl (by omega)
  simp only [Nat.reduceMul, Nat.reduceAdd] at s1 s2 s3 s4 s5
  omega

/-- Combined 5-pool peeling bound for all `n ≥ 130`. -/
theorem peeling_bound {n : Nat} (hn : 130 ≤ n) :
    R n ≤ p_o (n - 12) + p_o (n - 20) + p_o (n - 30) + p_o (n - 42) + p_o (n - 56) +
          40 * choose (n / 2 + 8) 7 := by
  have h0 := peel_pool0 (n := n) (by omega)
  have h1 := peel_pool1 (n := n) (by omega)
  have h2 := peel_pool2 (n := n) (by omega)
  have h3 := peel_pool3 (n := n) (by omega)
  have h4 := peel_pool4 (n := n) (by omega)
  have hmod : n % 2 ≤ choose (n / 2 + 8) 7 := by
    have hc : 1 ≤ choose (n / 2 + 8) 7 := by
      have := choose_mono_left (k := 7) (m := 8) (n := n / 2 + 8) (by omega)
      have h8 : choose 8 7 = 8 := rfl
      omega
    omega
  unfold R
  omega

/-- Master peeling reduction: for all `n ≥ 130`, `p_o(n - 72) > 40 * C(n/2 + 8, 7)` implies the conjecture. -/
theorem reduction_peeling {n : Nat} (hn : 130 ≤ n)
    (hgt : 40 * choose (n / 2 + 8) 7 < p_o (n - 72)) :
    2 * p_ed_ou_BW n < p_ou_ed_BW n := by
  apply main_reduction_72 (by omega)
  have hp := peeling_bound hn
  omega

end AlanaziParityPartitions
