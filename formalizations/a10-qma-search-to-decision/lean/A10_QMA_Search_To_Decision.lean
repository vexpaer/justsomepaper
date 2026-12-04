/-
  Open Quantum Problem A10: Quantum Search-to-Decision Reductions for QMA
  Standalone Lean 4.36.0 (`Init`-only) formalization.


  Scope: `Improved` (exact structural, algorithmic, and arbitrary-ring algebraic
  formalization of classical prefix-fixing search-to-decision, dyadic energy
  binary search, PP-oracle amplitude-prefix weight trees, and unitary-symmetry /
  Bell-pair marginal phase-blindness obstructions). The full official A10
  question (whether an unrelativized polynomial-time quantum algorithm making
  polynomially many coherent queries to a QMA-complete decision oracle can
  prepare an accepting witness for every YES instance) remains open.


  Zero `sorry`, zero warnings, zero custom axioms, zero `native_decide`.
-/


namespace A10QMASearchToDecision


-- ============================================================================
-- SECTION 1: Adaptive Prefix-Fixing Search-to-Decision Reduction (Theorem 1)
-- ============================================================================


/-- Exact decidable prefix-extension oracle: `hasExt P k pref = true` iff there
    exists a `k`-bit suffix `ext` such that `P (pref ++ ext) = true`. -/
def hasExt (P : List Bool → Bool) : Nat → List Bool → Bool
  | 0, pref => P pref
  | k + 1, pref => hasExt P k (pref ++ [false]) || hasExt P k (pref ++ [true])


/-- Exact equivalence between `hasExt` and existential suffix extension. -/
theorem hasExt_iff (P : List Bool → Bool) :
    ∀ (k : Nat) (pref : List Bool),
      hasExt P k pref = true ↔ ∃ ext : List Bool, ext.length = k ∧ P (pref ++ ext) = true
  | 0, pref => by
      constructor
      · intro h
        exact ⟨[], rfl, by simpa [hasExt] using h⟩
      · rintro ⟨ext, hlen, hP⟩
        cases ext with
        | nil => simpa [hasExt] using hP
        | cons _ _ => simp at hlen
  | k + 1, pref => by
      simp only [hasExt, Bool.or_eq_true]
      constructor
      · intro h
        cases h with
        | inl h0 =>
            obtain ⟨ext, hlen, hP⟩ := (hasExt_iff P k (pref ++ [false])).mp h0
            refine ⟨false :: ext, by simp [hlen], ?_⟩
            simpa [List.append_assoc] using hP
        | inr h1 =>
            obtain ⟨ext, hlen, hP⟩ := (hasExt_iff P k (pref ++ [true])).mp h1
            refine ⟨true :: ext, by simp [hlen], ?_⟩
            simpa [List.append_assoc] using hP
      · rintro ⟨ext, hlen, hP⟩
        cases ext with
        | nil => simp at hlen
        | cons b rest =>
            have hrest : rest.length = k := by simpa using hlen
            cases b with
            | false =>
                left
                apply (hasExt_iff P k (pref ++ [false])).mpr
                exact ⟨rest, hrest, by simpa [List.append_assoc] using hP⟩
            | true =>
                right
                apply (hasExt_iff P k (pref ++ [true])).mpr
                exact ⟨rest, hrest, by simpa [List.append_assoc] using hP⟩


/-- Deterministic adaptive prefix-fixing search algorithm using a decision
    oracle `O : Nat → List Bool → Bool` (querying remaining depth and prefix). -/
def prefixSearch (O : Nat → List Bool → Bool) : Nat → List Bool → List Bool
  | 0, pref => pref
  | k + 1, pref =>
      if O k (pref ++ [false]) then
        prefixSearch O k (pref ++ [false])
      else
        prefixSearch O k (pref ++ [true])


/-- Exact adaptive oracle query counter for `prefixSearch`. -/
def prefixSearchQueries (O : Nat → List Bool → Bool) : Nat → List Bool → Nat
  | 0, _ => 0
  | k + 1, pref =>
      1 + if O k (pref ++ [false]) then
            prefixSearchQueries O k (pref ++ [false])
          else
            prefixSearchQueries O k (pref ++ [true])


/-- Output length invariant of `prefixSearch`. -/
theorem prefixSearch_length (O : Nat → List Bool → Bool) :
    ∀ (k : Nat) (pref : List Bool), (prefixSearch O k pref).length = pref.length + k
  | 0, pref => by simp [prefixSearch]
  | k + 1, pref => by
      simp only [prefixSearch]
      split
      · rw [prefixSearch_length O k (pref ++ [false])]
        simp; omega
      · rw [prefixSearch_length O k (pref ++ [true])]
        simp; omega


/-- Exact query complexity: `prefixSearch` makes exactly `k` adaptive queries. -/
theorem prefixSearch_queries_eq (O : Nat → List Bool → Bool) :
    ∀ (k : Nat) (pref : List Bool), prefixSearchQueries O k pref = k
  | 0, _ => rfl
  | k + 1, pref => by
      simp only [prefixSearchQueries]
      split
      · rw [prefixSearch_queries_eq O k (pref ++ [false])]; omega
      · rw [prefixSearch_queries_eq O k (pref ++ [true])]; omega


/-- Inductive soundness of `prefixSearch` with the exact prefix-extension oracle. -/
theorem prefixSearch_sound_aux (P : List Bool → Bool) :
    ∀ (k : Nat) (pref : List Bool),
      hasExt P k pref = true → P (prefixSearch (hasExt P) k pref) = true
  | 0, pref, h => by simpa [hasExt, prefixSearch] using h
  | k + 1, pref, h => by
      simp only [prefixSearch]
      by_cases h0 : hasExt P k (pref ++ [false]) = true
      · simp only [h0, ↓reduceIte]
        exact prefixSearch_sound_aux P k (pref ++ [false]) h0
      · simp only [h0]
        have h1 : hasExt P k (pref ++ [true]) = true := by
          simp only [hasExt, Bool.or_eq_true] at h
          cases h with
          | inl hl => exact False.elim (h0 hl)
          | inr hr => exact hr
        exact prefixSearch_sound_aux P k (pref ++ [true]) h1


/-- Theorem 1(a): Universal soundness, exact length, and exact query count of `prefixSearch`. -/
theorem prefixSearch_sound (P : List Bool → Bool) (n : Nat)
    (hex : ∃ w : List Bool, w.length = n ∧ P w = true) :
    (prefixSearch (hasExt P) n []).length = n ∧
      P (prefixSearch (hasExt P) n []) = true ∧
      prefixSearchQueries (hasExt P) n [] = n := by
  have hroot : hasExt P n [] = true := (hasExt_iff P n []).mpr hex
  refine ⟨?_, prefixSearch_sound_aux P n [] hroot, prefixSearch_queries_eq (hasExt P) n []⟩
  simpa using prefixSearch_length (hasExt P) n []


/-- Strict lexicographic order on bitstrings (`false < true`). -/
inductive lexLt : List Bool → List Bool → Prop
  | head (xs ys : List Bool) : lexLt (false :: xs) (true :: ys)
  | tail (b : Bool) {xs ys : List Bool} : lexLt xs ys → lexLt (b :: xs) (b :: ys)


/-- Prefix invariance of strict lexicographic order. -/
theorem lexLt_append_left (pref : List Bool) :
    ∀ {xs ys : List Bool}, lexLt (pref ++ xs) (pref ++ ys) ↔ lexLt xs ys := by
  induction pref with
  | nil => intro xs ys; simp
  | cons a rest ih =>
      intro xs ys
      constructor
      · intro h
        cases h with
        | tail _ h' => exact ih.mp h'
      · intro h
        exact lexLt.tail a (ih.mpr h)


/-- `prefixSearch O k pref` always extends `pref` by a `k`-bit suffix. -/
theorem prefixSearch_is_ext (O : Nat → List Bool → Bool) :
    ∀ (k : Nat) (pref : List Bool),
      ∃ ext : List Bool, ext.length = k ∧ prefixSearch O k pref = pref ++ ext
  | 0, pref => ⟨[], rfl, by simp [prefixSearch]⟩
  | k + 1, pref => by
      simp only [prefixSearch]
      by_cases h0 : O k (pref ++ [false]) = true
      · simp only [h0, ↓reduceIte]
        obtain ⟨ext, hlen, heq⟩ := prefixSearch_is_ext O k (pref ++ [false])
        refine ⟨false :: ext, by simp [hlen], ?_⟩
        simpa [List.append_assoc] using heq
      · simp only [h0]
        obtain ⟨ext, hlen, heq⟩ := prefixSearch_is_ext O k (pref ++ [true])
        refine ⟨true :: ext, by simp [hlen], ?_⟩
        simpa [List.append_assoc] using heq


/-- Inductive lexicographic minimality of `prefixSearch`. -/
theorem prefixSearch_lex_min_aux (P : List Bool → Bool) :
    ∀ (k : Nat) (pref ext : List Bool),
      ext.length = k → P (pref ++ ext) = true →
      ¬ lexLt (pref ++ ext) (prefixSearch (hasExt P) k pref)
  | 0, pref, ext, hlen, _ => by
      cases ext with
      | nil =>
          simp only [prefixSearch, List.append_nil]
          intro hlt
          have hnil : lexLt [] [] := (lexLt_append_left pref).mp (by simpa using hlt)
          cases hnil
      | cons _ _ => simp at hlen
  | k + 1, pref, ext, hlen, hP => by
      cases ext with
      | nil => simp at hlen
      | cons b rest =>
          have hrest : rest.length = k := by simpa using hlen
          simp only [prefixSearch]
          by_cases h0 : hasExt P k (pref ++ [false]) = true
          · simp only [h0, ↓reduceIte]
            cases b with
            | false =>
                have hP' : P ((pref ++ [false]) ++ rest) = true := by
                  simpa [List.append_assoc] using hP
                have ih := prefixSearch_lex_min_aux P k (pref ++ [false]) rest hrest hP'
                simpa [List.append_assoc] using ih
            | true =>
                obtain ⟨s, _, hs⟩ := prefixSearch_is_ext (hasExt P) k (pref ++ [false])
                rw [hs]
                intro hlt
                have hlt' : lexLt (true :: rest) (false :: s) :=
                  (lexLt_append_left pref).mp (by simpa [List.append_assoc] using hlt)
                cases hlt'
          · simp only [h0]
            cases b with
            | false =>
                have hcontra : hasExt P k (pref ++ [false]) = true :=
                  (hasExt_iff P k (pref ++ [false])).mpr
                    ⟨rest, hrest, by simpa [List.append_assoc] using hP⟩
                exact False.elim (h0 hcontra)
            | true =>
                have hP' : P ((pref ++ [true]) ++ rest) = true := by
                  simpa [List.append_assoc] using hP
                have ih := prefixSearch_lex_min_aux P k (pref ++ [true]) rest hrest hP'
                simpa [List.append_assoc] using ih


/-- Theorem 1(b): `prefixSearch` recovers the lexicographically smallest witness. -/
theorem prefixSearch_lex_min (P : List Bool → Bool) (n : Nat) (w : List Bool)
    (hlen : w.length = n) (hP : P w = true) :
    ¬ lexLt w (prefixSearch (hasExt P) n []) := by
  simpa using prefixSearch_lex_min_aux P n [] w hlen (by simpa using hP)


/-- Trichotomy of `lexLt` on equal-length bitstrings. -/
theorem lexLt_trichotomy :
    ∀ (xs ys : List Bool), xs.length = ys.length → xs = ys ∨ lexLt xs ys ∨ lexLt ys xs
  | [], [], _ => Or.inl rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
      have hlen : xs.length = ys.length := by simpa using h
      cases x <;> cases y
      · rcases lexLt_trichotomy xs ys hlen with rfl | h1 | h2
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (lexLt.tail false h1))
        · exact Or.inr (Or.inr (lexLt.tail false h2))
      · exact Or.inr (Or.inl (lexLt.head xs ys))
      · exact Or.inr (Or.inr (lexLt.head ys xs))
      · rcases lexLt_trichotomy xs ys hlen with rfl | h1 | h2
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (lexLt.tail true h1))
        · exact Or.inr (Or.inr (lexLt.tail true h2))


/-- Theorem 1(c): Unique witness recovery. -/
theorem prefixSearch_unique_witness (P : List Bool → Bool) (n : Nat) (w0 : List Bool)
    (hlen : w0.length = n) (hP : P w0 = true)
    (huniq : ∀ w : List Bool, w.length = n → P w = true → w = w0) :
    prefixSearch (hasExt P) n [] = w0 := by
  have ⟨hl, hp, _⟩ := prefixSearch_sound P n ⟨w0, hlen, hP⟩
  exact huniq _ hl hp


-- ============================================================================
-- SECTION 2: Dyadic Binary-Search Decision-to-Optimization (Theorem 2)
-- ============================================================================


/-- Dyadic binary search over `[lo, lo + 2^k - 1]` using a threshold decision
    oracle `T : Nat → Bool` answering whether `E0 ≤ τ`. -/
def binSearch (T : Nat → Bool) : Nat → Nat → Nat
  | 0, lo => lo
  | k + 1, lo =>
      if T (lo + 2 ^ k - 1) then
        binSearch T k lo
      else
        binSearch T k (lo + 2 ^ k)


/-- Exact adaptive query counter for `binSearch`. -/
def binSearchQueries (T : Nat → Bool) : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, lo =>
      1 + if T (lo + 2 ^ k - 1) then
            binSearchQueries T k lo
          else
            binSearchQueries T k (lo + 2 ^ k)


/-- Theorem 2(a): Exact query complexity of dyadic binary search is `k`. -/
theorem binSearch_queries_eq (T : Nat → Bool) :
    ∀ (k lo : Nat), binSearchQueries T k lo = k
  | 0, _ => rfl
  | k + 1, lo => by
      simp only [binSearchQueries]
      split
      · rw [binSearch_queries_eq T k lo]; omega
      · rw [binSearch_queries_eq T k (lo + 2 ^ k)]; omega


/-- Helper: `2^k ≥ 1` for all `k`. -/
theorem two_pow_pos (k : Nat) : 1 ≤ 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
      rw [Nat.pow_succ]
      omega


/-- Theorem 2(b): Output of `binSearch` always stays within `[lo, lo + 2^k)`. -/
theorem binSearch_window (T : Nat → Bool) :
    ∀ (k lo : Nat), lo ≤ binSearch T k lo ∧ binSearch T k lo < lo + 2 ^ k
  | 0, lo => by simp [binSearch]
  | k + 1, lo => by
      simp only [binSearch]
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
        rw [Nat.pow_succ]; omega
      split
      · have ⟨h1, h2⟩ := binSearch_window T k lo
        exact ⟨h1, by omega⟩
      · have ⟨h1, h2⟩ := binSearch_window T k (lo + 2 ^ k)
        exact ⟨by omega, by omega⟩


/-- Theorem 2(c): Universal exact pinpointing of any target `E0 ∈ [lo, lo + 2^k)`
    from a monotone threshold decision oracle `T τ = true ↔ E0 ≤ τ`. -/
theorem binSearch_exact (T : Nat → Bool) (E0 : Nat)
    (hT : ∀ τ : Nat, T τ = true ↔ E0 ≤ τ) :
    ∀ (k lo : Nat), lo ≤ E0 → E0 < lo + 2 ^ k → binSearch T k lo = E0
  | 0, lo, hlo, hhi => by
      simp only [binSearch]
      omega
  | k + 1, lo, hlo, hhi => by
      simp only [binSearch]
      have hpos := two_pow_pos k
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
        rw [Nat.pow_succ]; omega
      by_cases hmid : T (lo + 2 ^ k - 1) = true
      · simp only [hmid, ↓reduceIte]
        have hle : E0 ≤ lo + 2 ^ k - 1 := (hT _).mp hmid
        exact binSearch_exact T E0 hT k lo hlo (by omega)
      · simp only [hmid]
        have hgt : ¬ (E0 ≤ lo + 2 ^ k - 1) := fun hle => hmid ((hT _).mpr hle)
        exact binSearch_exact T E0 hT k (lo + 2 ^ k) (by omega) (by omega)


/-- Corollary: Exact recovery of any `E0 < 2^k` in `k` queries from `lo = 0`. -/
theorem binSearch_zero_exact (T : Nat → Bool) (k E0 : Nat)
    (hT : ∀ τ : Nat, T τ = true ↔ E0 ≤ τ) (hhi : E0 < 2 ^ k) :
    binSearch T k 0 = E0 ∧ binSearchQueries T k 0 = k :=
  ⟨binSearch_exact T E0 hT k 0 (Nat.zero_le E0) (by simpa using hhi),
   binSearch_queries_eq T k 0⟩


-- ============================================================================
-- SECTION 3: Abstract CRing / StarCRing Algebra, Amplitude-Prefix Trees &
--            Unitary-Symmetry / Bell-Pair Marginal Obstructions (Theorem 3)
-- ============================================================================


/-- Abstract commutative ring with unity (valid over ℤ, ℚ, ℝ, ℂ, 𝔽_p, etc.). -/
class CRing (R : Type u) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_neg : ∀ a : R, add a (neg a) = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)


namespace CRing


variable {R : Type u} [CRing R]


theorem add_zero (a : R) : add a zero = a := by
  rw [add_comm, zero_add]


theorem mul_one (a : R) : mul a one = a := by
  rw [mul_comm, one_mul]


theorem right_distrib (a b c : R) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]


theorem add_left_cancel {a b c : R} (h : add a b = add a c) : b = c := by
  have h1 : add (neg a) (add a b) = add (neg a) (add a c) := congrArg (add (neg a)) h
  rw [← add_assoc, ← add_assoc, add_comm (neg a) a, add_neg, zero_add, zero_add] at h1
  exact h1


theorem mul_zero (a : R) : mul a zero = zero := by
  have h : add (mul a zero) (mul a zero) = add (mul a zero) zero := by
    rw [← left_distrib, zero_add, add_zero]
  exact add_left_cancel h


theorem zero_mul (a : R) : mul zero a = zero := by
  rw [mul_comm, mul_zero]


theorem mul_neg (a b : R) : mul a (neg b) = neg (mul a b) := by
  have h : add (mul a b) (mul a (neg b)) = add (mul a b) (neg (mul a b)) := by
    rw [← left_distrib, add_neg, mul_zero, add_neg]
  exact add_left_cancel h


theorem neg_mul (a b : R) : mul (neg a) b = neg (mul a b) := by
  rw [mul_comm, mul_neg, mul_comm]


theorem neg_zero : neg (zero : R) = zero := by
  have h : add (zero : R) (neg zero) = add zero zero := by
    rw [add_neg, zero_add]
  exact add_left_cancel h


theorem neg_neg (a : R) : neg (neg a) = a := by
  have h : add (neg a) (neg (neg a)) = add (neg a) a := by
    rw [add_neg, add_comm, add_neg]
  exact add_left_cancel h


theorem neg_add (a b : R) : neg (add a b) = add (neg a) (neg b) := by
  have h : add (add a b) (neg (add a b)) = add (add a b) (add (neg a) (neg b)) := by
    rw [add_neg]
    calc (zero : R) = add zero zero := (zero_add zero).symm
      _ = add (add a (neg a)) (add b (neg b)) := by rw [add_neg, add_neg]
      _ = add a (add (neg a) (add b (neg b))) := by rw [add_assoc]
      _ = add a (add (add (neg a) b) (neg b)) := by rw [← add_assoc (neg a) b (neg b)]
      _ = add a (add (add b (neg a)) (neg b)) := by rw [add_comm (neg a) b]
      _ = add a (add b (add (neg a) (neg b))) := by rw [add_assoc b (neg a) (neg b)]
      _ = add (add a b) (add (neg a) (neg b)) := by rw [← add_assoc]
  exact add_left_cancel h


end CRing


/-- Commutative ring equipped with an involutive ring automorphism `star`
    (captures both real orthogonal structure `star = id` and complex
    Hermitian/unitary conjugation `star (a + bi) = a - bi`). -/
class StarCRing (R : Type u) extends CRing R where
  star : R → R
  star_zero : star CRing.zero = CRing.zero
  star_one : star CRing.one = CRing.one
  star_add : ∀ a b : R, star (CRing.add a b) = CRing.add (star a) (star b)
  star_neg : ∀ a : R, star (CRing.neg a) = CRing.neg (star a)
  star_mul : ∀ a b : R, star (CRing.mul a b) = CRing.mul (star a) (star b)
  star_star : ∀ a : R, star (star a) = a


/-- Canonical `CRing` instance on `Int`. -/
instance : CRing Int where
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_neg := Int.add_right_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  left_distrib := Int.mul_add


/-- Canonical `StarCRing` instance on `Int` (trivial involution `id`). -/
instance : StarCRing Int where
  star := id
  star_zero := rfl
  star_one := rfl
  star_add _ _ := rfl
  star_neg _ := rfl
  star_mul _ _ := rfl
  star_star _ := rfl


/-- Complexification `Gauss R = R[i]` over any commutative ring `R`
    (yields Gaussian integers ℤ[i] for `R = Int` and ℂ for `R = ℝ`). -/
structure Gauss (R : Type u) where
  re : R
  im : R
  deriving DecidableEq, Repr


namespace Gauss


theorem ext {R : Type u} {z w : Gauss R} (h1 : z.re = w.re) (h2 : z.im = w.im) : z = w := by
  cases z; cases w; simp_all


variable {R : Type u} [CRing R]


def zero : Gauss R := ⟨CRing.zero, CRing.zero⟩
def one : Gauss R := ⟨CRing.one, CRing.zero⟩
def imag : Gauss R := ⟨CRing.zero, CRing.one⟩


def add (z w : Gauss R) : Gauss R :=
  ⟨CRing.add z.re w.re, CRing.add z.im w.im⟩


def neg (z : Gauss R) : Gauss R :=
  ⟨CRing.neg z.re, CRing.neg z.im⟩


def mul (z w : Gauss R) : Gauss R :=
  ⟨CRing.add (CRing.mul z.re w.re) (CRing.neg (CRing.mul z.im w.im)),
   CRing.add (CRing.mul z.re w.im) (CRing.mul z.im w.re)⟩


def conj (z : Gauss R) : Gauss R :=
  ⟨z.re, CRing.neg z.im⟩


instance : CRing (Gauss R) where
  zero := Gauss.zero
  one := Gauss.one
  add := Gauss.add
  neg := Gauss.neg
  mul := Gauss.mul
  add_assoc a b c := ext (CRing.add_assoc _ _ _) (CRing.add_assoc _ _ _)
  add_comm a b := ext (CRing.add_comm _ _) (CRing.add_comm _ _)
  zero_add a := ext (CRing.zero_add _) (CRing.zero_add _)
  add_neg a := ext (CRing.add_neg _) (CRing.add_neg _)
  mul_assoc a b c := by
    apply ext
    · dsimp [mul]
      rw [CRing.right_distrib, CRing.right_distrib, CRing.left_distrib, CRing.left_distrib]
      rw [CRing.neg_mul, CRing.mul_neg, CRing.neg_add, CRing.neg_add]
      rw [CRing.mul_assoc, CRing.mul_assoc, CRing.mul_assoc, CRing.mul_assoc]
      rw [CRing.add_assoc, CRing.add_assoc]
      apply congrArg (CRing.add _)
      rw [← CRing.add_assoc, ← CRing.add_assoc]
      rw [CRing.add_comm (CRing.neg (CRing.mul a.im (CRing.mul b.im c.re)))]
      rw [CRing.add_assoc, CRing.add_assoc]
      apply congrArg (CRing.add _)
      rw [CRing.add_comm]
    · dsimp [mul]
      rw [CRing.right_distrib, CRing.right_distrib, CRing.left_distrib, CRing.left_distrib]
      rw [CRing.neg_mul, CRing.mul_neg]
      rw [CRing.mul_assoc, CRing.mul_assoc, CRing.mul_assoc, CRing.mul_assoc]
      rw [CRing.add_assoc, CRing.add_assoc]
      apply congrArg (CRing.add _)
      rw [← CRing.add_assoc, ← CRing.add_assoc]
      rw [CRing.add_comm (CRing.neg (CRing.mul a.im (CRing.mul b.im c.im)))]
      rw [CRing.add_assoc, CRing.add_assoc]
      apply congrArg (CRing.add _)
      rw [CRing.add_comm]
  mul_comm a b := by
    apply ext
    · dsimp [mul]; rw [CRing.mul_comm a.re b.re, CRing.mul_comm a.im b.im]
    · dsimp [mul]; rw [CRing.mul_comm a.re b.im, CRing.mul_comm a.im b.re, CRing.add_comm]
  one_mul a := by
    apply ext
    · dsimp [mul, one]
      rw [CRing.one_mul, CRing.zero_mul, CRing.neg_zero, CRing.add_zero]
    · dsimp [mul, one]
      rw [CRing.one_mul, CRing.zero_mul, CRing.add_zero]
  left_distrib a b c := by
    apply ext
    · dsimp [mul, add]
      rw [CRing.left_distrib, CRing.left_distrib, CRing.neg_add]
      rw [CRing.add_assoc, CRing.add_assoc]
      apply congrArg (CRing.add _)
      rw [← CRing.add_assoc, CRing.add_comm (CRing.mul a.re c.re), CRing.add_assoc]
    · dsimp [mul, add]
      rw [CRing.left_distrib, CRing.left_distrib]
      rw [CRing.add_assoc, CRing.add_assoc]
      apply congrArg (CRing.add _)
      rw [← CRing.add_assoc, CRing.add_comm (CRing.mul a.re c.im), CRing.add_assoc]


instance : StarCRing (Gauss R) where
  star := Gauss.conj
  star_zero := ext rfl CRing.neg_zero
  star_one := ext rfl CRing.neg_zero
  star_add a b := ext rfl (CRing.neg_add _ _)
  star_neg a := ext rfl rfl
  star_mul a b := by
    apply ext
    · dsimp [conj, CRing.mul, mul]
      rw [CRing.neg_mul, CRing.mul_neg, CRing.neg_neg]
    · dsimp [conj, CRing.mul, mul]
      rw [CRing.neg_add, CRing.mul_neg, CRing.neg_mul]
  star_star a := ext rfl (CRing.neg_neg _)


end Gauss


-- ----------------------------------------------------------------------------
-- Part 3A: Amplitude-Prefix Weight Tree & Cleared-Denominator Telescoping Law
-- ----------------------------------------------------------------------------


section AmplitudeTree


variable {R : Type u} [CRing R]


/-- Prefix-sum weight tree on `{0,1}^n` over any commutative ring `R`. -/
def treeWeight (w : List Bool → R) : Nat → List Bool → R
  | 0, pref => w pref
  | k + 1, pref =>
      CRing.add (treeWeight w k (pref ++ [false])) (treeWeight w k (pref ++ [true]))


/-- Local conservation law at every internal node of the prefix weight tree. -/
theorem treeWeight_split (w : List Bool → R) (k : Nat) (pref : List Bool) :
    treeWeight w (k + 1) pref =
      CRing.add (treeWeight w k (pref ++ [false])) (treeWeight w k (pref ++ [true])) :=
  rfl


/-- Exact scaling homogeneity of `treeWeight`. -/
theorem treeWeight_scale (c : R) (w : List Bool → R) :
    ∀ (k : Nat) (pref : List Bool),
      treeWeight (fun x => CRing.mul c (w x)) k pref = CRing.mul c (treeWeight w k pref)
  | 0, _ => rfl
  | k + 1, pref => by
      simp only [treeWeight]
      rw [treeWeight_scale c w k (pref ++ [false]),
          treeWeight_scale c w k (pref ++ [true]),
          CRing.left_distrib]


/-- Exact additivity of `treeWeight`. -/
theorem treeWeight_add (w1 w2 : List Bool → R) :
    ∀ (k : Nat) (pref : List Bool),
      treeWeight (fun x => CRing.add (w1 x) (w2 x)) k pref =
        CRing.add (treeWeight w1 k pref) (treeWeight w2 k pref)
  | 0, _ => rfl
  | k + 1, pref => by
      simp only [treeWeight]
      rw [treeWeight_add w1 w2 k (pref ++ [false]),
          treeWeight_add w1 w2 k (pref ++ [true])]
      rw [CRing.add_assoc, CRing.add_assoc]
      apply congrArg (CRing.add _)
      rw [← CRing.add_assoc, CRing.add_comm (treeWeight w2 k (pref ++ [false])), CRing.add_assoc]


/-- List of all `2^k` bitstrings of length `k` in lexicographic order. -/
def allBits : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 =>
      (allBits k).map (fun ext => false :: ext) ++ (allBits k).map (fun ext => true :: ext)


/-- Ring sum over a list. -/
def listSum : List R → R
  | [] => CRing.zero
  | x :: xs => CRing.add x (listSum xs)


theorem listSum_append (xs ys : List R) :
    listSum (xs ++ ys) = CRing.add (listSum xs) (listSum ys) := by
  induction xs with
  | nil => simp [listSum, CRing.zero_add]
  | cons a rest ih => simp [listSum, ih, CRing.add_assoc]


/-- Theorem 3(a): Global normalization — `treeWeight w k pref` equals the exact
    sum over all `2^k` leaf extensions `pref ++ ext`. -/
theorem treeWeight_eq_sum_leaves (w : List Bool → R) :
    ∀ (k : Nat) (pref : List Bool),
      treeWeight w k pref = listSum ((allBits k).map (fun ext => w (pref ++ ext)))
  | 0, pref => by
      simp [treeWeight, allBits, listSum, CRing.add_zero]
  | k + 1, pref => by
      simp only [treeWeight, allBits, List.map_append, listSum_append, List.map_map]
      rw [treeWeight_eq_sum_leaves w k (pref ++ [false]),
          treeWeight_eq_sum_leaves w k (pref ++ [true])]
      have h0 : (fun ext => w (pref ++ [false] ++ ext)) =
          ((fun ext => w (pref ++ ext)) ∘ (fun ext => false :: ext)) := by
        funext ext; simp [Function.comp, List.append_assoc]
      have h1 : (fun ext => w (pref ++ [true] ++ ext)) =
          ((fun ext => w (pref ++ ext)) ∘ (fun ext => true :: ext)) := by
        funext ext; simp [Function.comp, List.append_assoc]
      rw [h0, h1]


/-- Product of parent node weights along a root-to-leaf path `rem` from `pref`. -/
def pathParentProd (w : List Bool → R) : List Bool → List Bool → R
  | _, [] => CRing.one
  | pref, b :: rest =>
      CRing.mul (treeWeight w (rest.length + 1) pref)
        (pathParentProd w (pref ++ [b]) rest)


/-- Product of child node weights along a root-to-leaf path `rem` from `pref`. -/
def pathChildProd (w : List Bool → R) : List Bool → List Bool → R
  | _, [] => CRing.one
  | pref, b :: rest =>
      CRing.mul (treeWeight w rest.length (pref ++ [b]))
        (pathChildProd w (pref ++ [b]) rest)


/-- Inductive cleared-denominator telescoping identity along any path `rem`. -/
theorem treeWeight_telescope_aux (w : List Bool → R) :
    ∀ (rem pref : List Bool),
      CRing.mul (treeWeight w rem.length pref) (pathChildProd w pref rem) =
        CRing.mul (pathParentProd w pref rem) (w (pref ++ rem))
  | [], pref => by
      simp [treeWeight, pathParentProd, pathChildProd, CRing.mul_one, CRing.one_mul]
  | b :: rest, pref => by
      simp only [List.length_cons, pathParentProd, pathChildProd]
      have ih := treeWeight_telescope_aux w rest (pref ++ [b])
      rw [← CRing.mul_assoc, CRing.mul_assoc (treeWeight w (rest.length + 1) pref)]
      rw [ih]
      rw [← CRing.mul_assoc]
      simp [List.append_assoc]


/-- Theorem 3(b): Exact cleared-denominator conditional-probability telescoping
    law over ANY commutative ring `R`:
      `W([]) · ∏_j W(x_{≤j}) = (∏_j W(x_{<j})) · w(x)`. -/
theorem treeWeight_telescope (w : List Bool → R) (x : List Bool) :
    CRing.mul (treeWeight w x.length []) (pathChildProd w [] x) =
      CRing.mul (pathParentProd w [] x) (w x) := by
  simpa using treeWeight_telescope_aux w x []


end AmplitudeTree


/-- Squared-modulus weight `|a|^2 = a^* · a` in any `StarCRing R`. -/
def sqNorm {R : Type u} [StarCRing R] (a : R) : R :=
  CRing.mul (StarCRing.star a) a


/-- Theorem 3(c): Exact global-phase invariance of squared norms and of the
    entire amplitude-prefix weight tree over any `StarCRing R`. -/
theorem sqNorm_unit_phase {R : Type u} [StarCRing R] (u a : R)
    (hu : CRing.mul (StarCRing.star u) u = CRing.one) :
    sqNorm (CRing.mul u a) = sqNorm a := by
  dsimp [sqNorm]
  rw [StarCRing.star_mul]
  calc CRing.mul (CRing.mul (StarCRing.star u) (StarCRing.star a)) (CRing.mul u a)
      = CRing.mul (StarCRing.star u) (CRing.mul (StarCRing.star a) (CRing.mul u a)) :=
          CRing.mul_assoc _ _ _
    _ = CRing.mul (StarCRing.star u) (CRing.mul u (CRing.mul (StarCRing.star a) a)) := by
          rw [← CRing.mul_assoc (StarCRing.star a) u a,
              CRing.mul_comm (StarCRing.star a) u, CRing.mul_assoc]
    _ = CRing.mul (CRing.mul (StarCRing.star u) u) (CRing.mul (StarCRing.star a) a) :=
          (CRing.mul_assoc _ _ _).symm
    _ = CRing.mul (StarCRing.star a) a := by rw [hu, CRing.one_mul]


theorem treeWeight_global_phase_invariance {R : Type u} [StarCRing R]
    (u : R) (hu : CRing.mul (StarCRing.star u) u = CRing.one)
    (amp : List Bool → R) (k : Nat) (pref : List Bool) :
    treeWeight (fun x => sqNorm (CRing.mul u (amp x))) k pref =
      treeWeight (fun x => sqNorm (amp x)) k pref := by
  have hfun : (fun x => sqNorm (CRing.mul u (amp x))) = (fun x => sqNorm (amp x)) := by
    funext x; exact sqNorm_unit_phase u (amp x) hu
  rw [hfun]


-- ----------------------------------------------------------------------------
-- Part 3B: Finite-Dimensional StarCRing Linear Algebra, Unitary Symmetry &
--          Bell-Pair Marginal / Probability-Tree Phase Blindness
-- ----------------------------------------------------------------------------


section LinearAlgebra


variable {R : Type u} [CRing R]


/-- Finite sum `∑_{i : Fin n} f i` over any commutative ring `R`. -/
def finSum : (n : Nat) → (Fin n → R) → R
  | 0, _ => CRing.zero
  | n + 1, f => CRing.add (f ⟨0, Nat.zero_lt_succ n⟩) (finSum n (fun i => f i.succ))


theorem finSum_zero (n : Nat) : finSum n (fun _ => (CRing.zero : R)) = CRing.zero := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finSum, ih, CRing.zero_add]


theorem finSum_congr {n : Nat} {f g : Fin n → R} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [finSum]
      rw [h ⟨0, Nat.zero_lt_succ n⟩, ih (fun i => h i.succ)]


theorem finSum_add (n : Nat) (f g : Fin n → R) :
    finSum n (fun i => CRing.add (f i) (g i)) = CRing.add (finSum n f) (finSum n g) := by
  induction n with
  | zero => simp [finSum, CRing.zero_add]
  | succ n ih =>
      simp only [finSum]
      rw [ih (fun i => f i.succ) (fun i => g i.succ)]
      rw [CRing.add_assoc, CRing.add_assoc]
      apply congrArg (CRing.add _)
      rw [← CRing.add_assoc, CRing.add_comm (g ⟨0, Nat.zero_lt_succ n⟩), CRing.add_assoc]


theorem finSum_scale_left (n : Nat) (c : R) (f : Fin n → R) :
    finSum n (fun i => CRing.mul c (f i)) = CRing.mul c (finSum n f) := by
  induction n with
  | zero => simp [finSum, CRing.mul_zero]
  | succ n ih =>
      simp only [finSum]
      rw [ih (fun i => f i.succ), CRing.left_distrib]


theorem finSum_scale_right (n : Nat) (f : Fin n → R) (c : R) :
    finSum n (fun i => CRing.mul (f i) c) = CRing.mul (finSum n f) c := by
  induction n with
  | zero => simp [finSum, CRing.zero_mul]
  | succ n ih =>
      simp only [finSum]
      rw [ih (fun i => f i.succ), CRing.right_distrib]


theorem finSum_comm (m n : Nat) (f : Fin m → Fin n → R) :
    finSum m (fun i => finSum n (fun j => f i j)) =
      finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero => simp [finSum, finSum_zero]
  | succ m ih =>
      simp only [finSum]
      rw [ih (fun i j => f i.succ j)]
      rw [← finSum_add]


/-- Kronecker delta on `Fin d`. -/
def delta (i j : Fin d) : R :=
  if i = j then CRing.one else CRing.zero


theorem finSum_delta_left :
    ∀ (d : Nat) (i : Fin d) (f : Fin d → R),
      finSum d (fun k => CRing.mul (delta i k) (f k)) = f i
  | 0, i, _ => Fin.elim0 i
  | d + 1, i, f => by
      refine Fin.cases ?_ ?_ i
      · have h0eq : delta (R := R) (0 : Fin (d + 1)) ⟨0, Nat.zero_lt_succ d⟩ = CRing.one := by
          simp [delta]
        have hz : finSum d (fun k => CRing.mul (delta (R := R) (0 : Fin (d + 1)) k.succ) (f k.succ)) = CRing.zero := by
          calc finSum d (fun k => CRing.mul (delta (R := R) (0 : Fin (d + 1)) k.succ) (f k.succ))
              = finSum d (fun _ => (CRing.zero : R)) := by
                  apply finSum_congr
                  intro k
                  have hne : (0 : Fin (d + 1)) ≠ k.succ := (Fin.succ_ne_zero k).symm
                  simp [delta, hne, CRing.zero_mul]
            _ = CRing.zero := finSum_zero d
        simp only [finSum, h0eq, CRing.one_mul, hz, CRing.add_zero]
        rfl
      · intro j
        have hd0 : delta (R := R) j.succ ⟨0, Nat.zero_lt_succ d⟩ = CRing.zero := by
          have hne : j.succ ≠ (0 : Fin (d + 1)) := Fin.succ_ne_zero j
          exact ite_eq_right (fun h => False.elim (hne h))
        simp only [finSum, hd0, CRing.zero_mul, CRing.zero_add]
        have hcongr : finSum d (fun k => CRing.mul (delta (R := R) j.succ k.succ) (f k.succ)) =
            finSum d (fun k => CRing.mul (delta (R := R) j k) (f k.succ)) := by
          apply finSum_congr
          intro k
          simp [delta, Fin.succ_inj]
        rw [hcongr]
        exact finSum_delta_left d j (fun k => f k.succ)


abbrev Vec (R : Type u) (d : Nat) := Fin d → R
abbrev Mat (R : Type u) (d : Nat) := Fin d → Fin d → R


def matId (d : Nat) : Mat R d := fun i j => delta i j
def diagMat {d : Nat} (v : Vec R d) : Mat R d :=
  fun i j => CRing.mul (delta i j) (v i)
def matMul {d : Nat} (A B : Mat R d) : Mat R d :=
  fun i j => finSum d (fun k => CRing.mul (A i k) (B k j))
def matVec {d : Nat} (A : Mat R d) (v : Vec R d) : Vec R d :=
  fun i => finSum d (fun j => CRing.mul (A i j) (v j))
def vecAdd {d : Nat} (u v : Vec R d) : Vec R d :=
  fun i => CRing.add (u i) (v i)
def vecScale {d : Nat} (c : R) (v : Vec R d) : Vec R d :=
  fun i => CRing.mul c (v i)


theorem matVec_diagMat {d : Nat} (u v : Vec R d) :
    matVec (diagMat u) v = fun i => CRing.mul (u i) (v i) := by
  funext i
  dsimp [matVec, diagMat]
  calc finSum d (fun j => CRing.mul (CRing.mul (delta i j) (u i)) (v j))
      = finSum d (fun j => CRing.mul (delta i j) (CRing.mul (u i) (v j))) := by
          apply finSum_congr; intro j; exact CRing.mul_assoc _ _ _
    _ = CRing.mul (u i) (v i) := finSum_delta_left d i _


theorem matMul_diagMat {d : Nat} (u v : Vec R d) :
    matMul (diagMat u) (diagMat v) = diagMat (fun i => CRing.mul (u i) (v i)) := by
  funext i j
  dsimp [matMul, diagMat]
  calc finSum d (fun k => CRing.mul (CRing.mul (delta i k) (u i)) (CRing.mul (delta k j) (v k)))
      = finSum d (fun k => CRing.mul (delta i k) (CRing.mul (u i) (CRing.mul (delta k j) (v k)))) := by
          apply finSum_congr; intro k; exact CRing.mul_assoc _ _ _
    _ = CRing.mul (u i) (CRing.mul (delta i j) (v i)) := finSum_delta_left d i _
    _ = CRing.mul (delta i j) (CRing.mul (u i) (v i)) := by
          rw [← CRing.mul_assoc, CRing.mul_comm (u i) (delta i j), CRing.mul_assoc]


theorem diagMat_comm {d : Nat} (u v : Vec R d) :
    matMul (diagMat u) (diagMat v) = matMul (diagMat v) (diagMat u) := by
  rw [matMul_diagMat, matMul_diagMat]
  apply congrArg diagMat
  funext i; exact CRing.mul_comm (u i) (v i)


theorem diagMat_one (d : Nat) :
    diagMat (fun _ : Fin d => (CRing.one : R)) = matId d := by
  funext i j
  dsimp [diagMat, matId]
  exact CRing.mul_one _


theorem matMul_matVec {d : Nat} (A B : Mat R d) (v : Vec R d) :
    matVec (matMul A B) v = matVec A (matVec B v) := by
  funext i
  dsimp [matVec, matMul]
  calc finSum d (fun j => CRing.mul (finSum d (fun k => CRing.mul (A i k) (B k j))) (v j))
      = finSum d (fun j => finSum d (fun k => CRing.mul (CRing.mul (A i k) (B k j)) (v j))) := by
          apply finSum_congr; intro j; exact (finSum_scale_right d _ (v j)).symm
    _ = finSum d (fun k => finSum d (fun j => CRing.mul (CRing.mul (A i k) (B k j)) (v j))) :=
          finSum_comm d d _
    _ = finSum d (fun k => CRing.mul (A i k) (finSum d (fun j => CRing.mul (B k j) (v j)))) := by
          apply finSum_congr; intro k
          rw [← finSum_scale_left]
          apply finSum_congr; intro j
          exact CRing.mul_assoc (A i k) (B k j) (v j)


theorem matVec_id {d : Nat} (v : Vec R d) : matVec (matId d) v = v := by
  funext i
  exact finSum_delta_left d i v


theorem matVec_add {d : Nat} (A : Mat R d) (u v : Vec R d) :
    matVec A (vecAdd u v) = vecAdd (matVec A u) (matVec A v) := by
  funext i
  dsimp [matVec, vecAdd]
  rw [← finSum_add]
  apply finSum_congr; intro j
  exact CRing.left_distrib (A i j) (u j) (v j)


theorem matVec_scale {d : Nat} (A : Mat R d) (c : R) (v : Vec R d) :
    matVec A (vecScale c v) = vecScale c (matVec A v) := by
  funext i
  dsimp [matVec, vecScale]
  rw [← finSum_scale_left]
  apply finSum_congr; intro j
  rw [← CRing.mul_assoc, CRing.mul_comm (A i j) c, CRing.mul_assoc]


/-- Theorem 3(d): Eigenspace linear closure over any commutative ring `R`. -/
theorem eigenspace_linear_closed {d : Nat} (H : Mat R d) (lam α β : R) (v w : Vec R d)
    (hv : matVec H v = vecScale lam v) (hw : matVec H w = vecScale lam w) :
    matVec H (vecAdd (vecScale α v) (vecScale β w)) =
      vecScale lam (vecAdd (vecScale α v) (vecScale β w)) := by
  rw [matVec_add, matVec_scale, matVec_scale, hv, hw]
  funext i
  dsimp [vecAdd, vecScale]
  rw [CRing.left_distrib]
  have h1 : CRing.mul α (CRing.mul lam (v i)) = CRing.mul lam (CRing.mul α (v i)) := by
    rw [← CRing.mul_assoc, CRing.mul_comm α lam, CRing.mul_assoc]
  have h2 : CRing.mul β (CRing.mul lam (w i)) = CRing.mul lam (CRing.mul β (w i)) := by
    rw [← CRing.mul_assoc, CRing.mul_comm β lam, CRing.mul_assoc]
  rw [h1, h2]


/-- Symmetry invariance of eigenstates: if `U H = H U` and `H v = λ v`, then `H (U v) = λ (U v)`. -/
theorem sym_eigenvector_preserved {d : Nat} (U H : Mat R d) (lam : R) (v : Vec R d)
    (hcomm : matMul U H = matMul H U) (hv : matVec H v = vecScale lam v) :
    matVec H (matVec U v) = vecScale lam (matVec U v) := by
  rw [← matMul_matVec, ← hcomm, matMul_matVec, hv, matVec_scale]


end LinearAlgebra


section StarLinearAlgebra


variable {R : Type u} [StarCRing R]


theorem finSum_star (n : Nat) (f : Fin n → R) :
    StarCRing.star (finSum n f) = finSum n (fun i => StarCRing.star (f i)) := by
  induction n with
  | zero => exact StarCRing.star_zero
  | succ n ih =>
      simp only [finSum, StarCRing.star_add]
      rw [ih (fun i => f i.succ)]


/-- Conjugate transpose `A†` over any `StarCRing R`. -/
def dag {d : Nat} (A : Mat R d) : Mat R d :=
  fun i j => StarCRing.star (A j i)


theorem dag_diagMat {d : Nat} (u : Vec R d) :
    dag (diagMat u) = diagMat (fun i => StarCRing.star (u i)) := by
  funext i j
  dsimp [dag, diagMat, delta]
  by_cases h : i = j
  · subst h
    simp [StarCRing.star_mul, StarCRing.star_one]
  · have hji : j ≠ i := fun heq => h heq.symm
    simp [h, hji, CRing.zero_mul, StarCRing.star_zero]


/-- Sesquilinear inner product `⟨u, v⟩ = ∑_i u_i^* v_i` over any `StarCRing R`. -/
def innerProd {d : Nat} (u v : Vec R d) : R :=
  finSum d (fun i => CRing.mul (StarCRing.star (u i)) (v i))


/-- Exact adjointness identity `⟨A u, v⟩ = ⟨u, A† v⟩` over any `StarCRing R`. -/
theorem innerProd_dag_left {d : Nat} (A : Mat R d) (u v : Vec R d) :
    innerProd (matVec A u) v = innerProd u (matVec (dag A) v) := by
  dsimp [innerProd, matVec, dag]
  calc finSum d (fun i => CRing.mul (StarCRing.star (finSum d (fun j => CRing.mul (A i j) (u j)))) (v i))
      = finSum d (fun i => finSum d (fun j => CRing.mul (CRing.mul (StarCRing.star (A i j)) (StarCRing.star (u j))) (v i))) := by
          apply finSum_congr; intro i
          rw [finSum_star, ← finSum_scale_right]
          apply finSum_congr; intro j
          rw [StarCRing.star_mul]
    _ = finSum d (fun j => finSum d (fun i => CRing.mul (CRing.mul (StarCRing.star (A i j)) (StarCRing.star (u j))) (v i))) :=
          finSum_comm d d _
    _ = finSum d (fun j => CRing.mul (StarCRing.star (u j)) (finSum d (fun i => CRing.mul (StarCRing.star (A i j)) (v i)))) := by
          apply finSum_congr; intro j
          rw [← finSum_scale_left]
          apply finSum_congr; intro i
          rw [CRing.mul_comm (StarCRing.star (A i j)) (StarCRing.star (u j)), CRing.mul_assoc]


/-- Theorem 3(e): Exact unitary invariance of inner products and Rayleigh quotients
    over any `StarCRing R` (valid over ℝ, ℂ, ℤ[i], etc.). -/
theorem unitary_innerProd_preserved {d : Nat} (U : Mat R d) (u v : Vec R d)
    (hU : matMul (dag U) U = matId d) :
    innerProd (matVec U u) (matVec U v) = innerProd u v := by
  rw [innerProd_dag_left, ← matMul_matVec, hU, matVec_id]


theorem sym_rayleigh_preserved {d : Nat} (U H : Mat R d) (v : Vec R d)
    (hU : matMul (dag U) U = matId d) (hcomm : matMul U H = matMul H U) :
    innerProd (matVec U v) (matVec H (matVec U v)) = innerProd v (matVec H v) := by
  rw [← matMul_matVec, ← hcomm, matMul_matVec]
  exact unitary_innerProd_preserved U v (matVec H v) hU


-- ----------------------------------------------------------------------------
-- Universal Bell-Pair Marginal & Probability-Tree Phase-Blindness Obstruction
-- ----------------------------------------------------------------------------


/-- Unnormalized Bell state `|Φ^+⟩ = (1, 0, 0, 1)` over any `StarCRing R`. -/
def phiPlus : Vec R 4
  | ⟨0, _⟩ => CRing.one
  | ⟨1, _⟩ => CRing.zero
  | ⟨2, _⟩ => CRing.zero
  | ⟨3, _⟩ => CRing.one


/-- Unnormalized Bell state `|Φ^-⟩ = (1, 0, 0, -1)` over any `StarCRing R`. -/
def phiMinus : Vec R 4
  | ⟨0, _⟩ => CRing.one
  | ⟨1, _⟩ => CRing.zero
  | ⟨2, _⟩ => CRing.zero
  | ⟨3, _⟩ => CRing.neg CRing.one


/-- Decode a 2-bit list into a `Fin 4` index (default 0 for non-2-bit lists). -/
def bitsToFin4 : List Bool → Fin 4
  | [false, false] => ⟨0, by decide⟩
  | [false, true] => ⟨1, by decide⟩
  | [true, false] => ⟨2, by decide⟩
  | [true, true] => ⟨3, by decide⟩
  | _ => ⟨0, by decide⟩


/-- Computational-basis squared-norm weight function of a 2-qubit state. -/
def vecSqWeight (v : Vec R 4) (bs : List Bool) : R :=
  sqNorm (v (bitsToFin4 bs))


/-- Unnormalized partial-trace operator `Tr_B(|v⟩⟨v|)` of a 2-qubit vector `v`.
    It is a normalized reduced density matrix only when `v` is normalized. -/
def rdmA (v : Vec R 4) : Mat R 2 :=
  fun a ap =>
    let idx0 : Fin 4 := ⟨2 * a.val, by omega⟩
    let idx1 : Fin 4 := ⟨2 * a.val + 1, by omega⟩
    let jdx0 : Fin 4 := ⟨2 * ap.val, by omega⟩
    let jdx1 : Fin 4 := ⟨2 * ap.val + 1, by omega⟩
    CRing.add
      (CRing.mul (v idx0) (StarCRing.star (v jdx0)))
      (CRing.mul (v idx1) (StarCRing.star (v jdx1)))


/-- Diagonal entries of `H_Bell = diag(0, 1, 1, 0)` and `U_{I⊗Z} = diag(1, -1, 1, -1)`. -/
def diagBellH : Vec R 4
  | ⟨0, _⟩ => CRing.zero
  | ⟨1, _⟩ => CRing.one
  | ⟨2, _⟩ => CRing.one
  | ⟨3, _⟩ => CRing.zero


def diagIZ : Vec R 4
  | ⟨0, _⟩ => CRing.one
  | ⟨1, _⟩ => CRing.neg CRing.one
  | ⟨2, _⟩ => CRing.one
  | ⟨3, _⟩ => CRing.neg CRing.one


/-- 2-qubit diagonal Hamiltonian `H_Bell = diag(0, 1, 1, 0)`. Its kernel consists
    of vectors supported on `|00⟩` and `|11⟩`. Both Bell vectors below lie in
    this kernel. Over a ring where `2` is a unit they span the kernel; over an
    arbitrary `StarCRing`, only their kernel membership is asserted. -/
def H_Bell : Mat R 4 := diagMat (diagBellH (R := R))


/-- Phase-flip unitary symmetry `U_{I⊗Z} = diag(1, -1, 1, -1)`. -/
def U_IZ : Mat R 4 := diagMat (diagIZ (R := R))


/-- Helper: `sqNorm (-1) = 1` in any `StarCRing R`. -/
theorem sqNorm_neg_one : sqNorm (CRing.neg (CRing.one : R)) = CRing.one := by
  dsimp [sqNorm]
  rw [StarCRing.star_neg, StarCRing.star_one, CRing.neg_mul, CRing.mul_neg, CRing.neg_neg, CRing.one_mul]


/-- Theorem 3(f): Bell-pair phase blindness over any `StarCRing R`:
    `|Φ^+⟩` and `|Φ^-⟩` have identical computational-basis squared weights,
    identical amplitude-prefix weight trees, and identical unnormalized
    one-qubit partial-trace operators (`I_2`); their inner product is zero.
    Distinctness requires `2 ≠ 0`; spanning the full kernel requires `2` to be
    a unit. -/
theorem bell_same_sqNorm (i : Fin 4) :
    sqNorm (phiPlus (R := R) i) = sqNorm (phiMinus (R := R) i) := by
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ =>
      dsimp [phiPlus, phiMinus]
      rw [sqNorm_neg_one]
      dsimp [sqNorm]
      rw [StarCRing.star_one, CRing.one_mul]


theorem bell_same_treeWeight (k : Nat) (pref : List Bool) :
    treeWeight (vecSqWeight (phiPlus (R := R))) k pref =
      treeWeight (vecSqWeight (phiMinus (R := R))) k pref := by
  have hfun : vecSqWeight (phiPlus (R := R)) = vecSqWeight (phiMinus (R := R)) := by
    funext bs; exact bell_same_sqNorm (bitsToFin4 bs)
  rw [hfun]


theorem bell_same_rdmA :
    rdmA (phiPlus (R := R)) = matId 2 ∧ rdmA (phiMinus (R := R)) = matId 2 := by
  constructor
  · funext a ap
    match a, ap with
    | ⟨0, _⟩, ⟨0, _⟩ =>
        simp [rdmA, phiPlus, matId, delta, StarCRing.star_one, StarCRing.star_zero,
              CRing.one_mul, CRing.zero_mul, CRing.add_zero]
    | ⟨0, _⟩, ⟨1, _⟩ =>
        simp [rdmA, phiPlus, matId, delta, StarCRing.star_one, StarCRing.star_zero,
              CRing.zero_mul, CRing.mul_zero, CRing.add_zero]
    | ⟨1, _⟩, ⟨0, _⟩ =>
        simp [rdmA, phiPlus, matId, delta, StarCRing.star_one, StarCRing.star_zero,
              CRing.zero_mul, CRing.mul_zero, CRing.add_zero]
    | ⟨1, _⟩, ⟨1, _⟩ =>
        simp [rdmA, phiPlus, matId, delta, StarCRing.star_one, StarCRing.star_zero,
              CRing.one_mul, CRing.zero_mul, CRing.zero_add]
  · funext a ap
    match a, ap with
    | ⟨0, _⟩, ⟨0, _⟩ =>
        simp [rdmA, phiMinus, matId, delta, StarCRing.star_one, StarCRing.star_zero,
              CRing.one_mul, CRing.zero_mul, CRing.add_zero]
    | ⟨0, _⟩, ⟨1, _⟩ =>
        simp [rdmA, phiMinus, matId, delta, StarCRing.star_one, StarCRing.star_zero,
              StarCRing.star_neg, CRing.zero_mul, CRing.mul_zero, CRing.add_zero]
    | ⟨1, _⟩, ⟨0, _⟩ =>
        simp [rdmA, phiMinus, matId, delta, StarCRing.star_one, StarCRing.star_zero,
              CRing.zero_mul, CRing.mul_zero, CRing.add_zero]
    | ⟨1, _⟩, ⟨1, _⟩ =>
        simp [rdmA, phiMinus, matId, delta, StarCRing.star_one, StarCRing.star_zero,
              StarCRing.star_neg, CRing.one_mul, CRing.zero_mul, CRing.zero_add,
              CRing.neg_mul, CRing.mul_neg, CRing.neg_neg]


theorem bell_orthogonal : innerProd (phiPlus (R := R)) (phiMinus (R := R)) = CRing.zero := by
  dsimp [innerProd, finSum, phiPlus, phiMinus]
  rw [StarCRing.star_one, StarCRing.star_zero, CRing.one_mul, CRing.zero_mul,
      CRing.zero_add, CRing.zero_add, CRing.add_zero, CRing.mul_neg, CRing.mul_one, CRing.add_neg]


/-- Theorem 3(g): `U_{I⊗Z}` is a unitary symmetry of `H_Bell` (`U† U = I`,
    `U H = H U`) mapping `|Φ^+⟩ ↦ |Φ^-⟩` within the kernel of `H_Bell`. -/
theorem bell_U_IZ_unitary :
    matMul (dag (U_IZ (R := R))) (U_IZ (R := R)) = matId 4 := by
  dsimp [U_IZ]
  rw [dag_diagMat, matMul_diagMat, ← diagMat_one (R := R) 4]
  apply congrArg diagMat
  funext i
  match i with
  | ⟨0, _⟩ => dsimp [diagIZ]; rw [StarCRing.star_one, CRing.one_mul]
  | ⟨1, _⟩ => dsimp [diagIZ]; exact sqNorm_neg_one (R := R)
  | ⟨2, _⟩ => dsimp [diagIZ]; rw [StarCRing.star_one, CRing.one_mul]
  | ⟨3, _⟩ => dsimp [diagIZ]; exact sqNorm_neg_one (R := R)


theorem bell_U_IZ_comm_H_Bell :
    matMul (U_IZ (R := R)) (H_Bell (R := R)) = matMul (H_Bell (R := R)) (U_IZ (R := R)) :=
  diagMat_comm (diagIZ (R := R)) (diagBellH (R := R))


theorem bell_U_IZ_maps_phiPlus :
    matVec (U_IZ (R := R)) (phiPlus (R := R)) = phiMinus (R := R) := by
  dsimp [U_IZ]
  rw [matVec_diagMat]
  funext i
  match i with
  | ⟨0, _⟩ => dsimp [diagIZ, phiPlus, phiMinus]; exact CRing.one_mul _
  | ⟨1, _⟩ => dsimp [diagIZ, phiPlus, phiMinus]; exact CRing.mul_zero _
  | ⟨2, _⟩ => dsimp [diagIZ, phiPlus, phiMinus]; exact CRing.mul_zero _
  | ⟨3, _⟩ => dsimp [diagIZ, phiPlus, phiMinus]; exact CRing.mul_one _


/-- Both Bell vectors lie in the kernel of `H_Bell`. This does not assert that
    they span the entire kernel over an arbitrary `StarCRing`. -/
theorem bell_ground_states :
    matVec (H_Bell (R := R)) (phiPlus (R := R)) = vecScale CRing.zero (phiPlus (R := R)) ∧
    matVec (H_Bell (R := R)) (phiMinus (R := R)) = vecScale CRing.zero (phiMinus (R := R)) := by
  dsimp [H_Bell]
  constructor
  · rw [matVec_diagMat]
    funext i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => dsimp [diagBellH, phiPlus, vecScale]; rw [CRing.mul_zero, CRing.zero_mul]
    | ⟨2, _⟩ => dsimp [diagBellH, phiPlus, vecScale]; rw [CRing.mul_zero, CRing.zero_mul]
    | ⟨3, _⟩ => rfl
  · rw [matVec_diagMat]
    funext i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => dsimp [diagBellH, phiMinus, vecScale]; rw [CRing.mul_zero, CRing.zero_mul]
    | ⟨2, _⟩ => dsimp [diagBellH, phiMinus, vecScale]; rw [CRing.mul_zero, CRing.zero_mul]
    | ⟨3, _⟩ => rfl


end StarLinearAlgebra


-- ============================================================================
-- SECTION 4: Concrete Machine-Checked Certificates (Theorem 4)
-- ============================================================================


/-- Concrete 4-bit predicate with accepting set `{0110, 1001, 1111}`. -/
def P4 (w : List Bool) : Bool :=
  w == [false, true, true, false] ||
  w == [true, false, false, true] ||
  w == [true, true, true, true]


/-- Certificate 4(a): `prefixSearch` recovers the lexicographically first witness
    `0110` in exactly 4 adaptive queries. -/
theorem cert_prefixSearch_n4 :
    prefixSearch (hasExt P4) 4 [] = [false, true, true, false] ∧
    P4 (prefixSearch (hasExt P4) 4 []) = true ∧
    prefixSearchQueries (hasExt P4) 4 [] = 4 := by
  decide


/-- Certificate 4(b): Dyadic binary search recovers exact energy level `173`
    in `[0, 255]` in exactly 8 threshold queries. -/
theorem cert_binSearch_k8 :
    binSearch (fun τ => decide (173 ≤ τ)) 8 0 = 173 ∧
    binSearchQueries (fun τ => decide (173 ≤ τ)) 8 0 = 8 := by
  decide


/-- Squared-modulus weight function of the genuinely entangled 2-qubit state
    `a = (1, 2, 3, 4)` (entanglement determinant `1*4 - 2*3 = -2 ≠ 0`). -/
def entangledWeight2Q : List Bool → Int
  | [false, false] => 1
  | [false, true] => 4
  | [true, false] => 9
  | [true, true] => 16
  | _ => 0


/-- Certificate 4(c): Entanglement determinant, exact amplitude-prefix weight tree,
    and cleared-denominator telescoping product on all 4 basis leaves. -/
theorem cert_entangled_tree_2qubit :
    (1 : Int) * 4 - 2 * 3 = -2 ∧
    treeWeight entangledWeight2Q 2 [] = 30 ∧
    treeWeight entangledWeight2Q 1 [false] = 5 ∧
    treeWeight entangledWeight2Q 1 [true] = 25 ∧
    (CRing.mul (treeWeight entangledWeight2Q 2 []) (pathChildProd entangledWeight2Q [] [false, false]) =
      CRing.mul (pathParentProd entangledWeight2Q [] [false, false]) (entangledWeight2Q [false, false])) ∧
    (CRing.mul (treeWeight entangledWeight2Q 2 []) (pathChildProd entangledWeight2Q [] [false, true]) =
      CRing.mul (pathParentProd entangledWeight2Q [] [false, true]) (entangledWeight2Q [false, true])) ∧
    (CRing.mul (treeWeight entangledWeight2Q 2 []) (pathChildProd entangledWeight2Q [] [true, false]) =
      CRing.mul (pathParentProd entangledWeight2Q [] [true, false]) (entangledWeight2Q [true, false])) ∧
    (CRing.mul (treeWeight entangledWeight2Q 2 []) (pathChildProd entangledWeight2Q [] [true, true]) =
      CRing.mul (pathParentProd entangledWeight2Q [] [true, true]) (entangledWeight2Q [true, true])) := by
  decide


/-- Certificate 4(d): Explicit `Gauss Int` (ℤ[i] ⊂ ℂ) instantiation of unit-modulus
    global phase `i`, Bell-pair orthogonality, and identical 1-qubit RDM. -/
theorem cert_bell_gauss_int :
    CRing.mul (StarCRing.star (Gauss.imag (R := Int))) (Gauss.imag (R := Int)) = CRing.one ∧
    innerProd (phiPlus (R := Gauss Int)) (phiMinus (R := Gauss Int)) = CRing.zero ∧
    rdmA (phiPlus (R := Gauss Int)) ⟨0, by decide⟩ ⟨0, by decide⟩ = CRing.one ∧
    rdmA (phiMinus (R := Gauss Int)) ⟨0, by decide⟩ ⟨0, by decide⟩ = CRing.one := by
  refine ⟨?_, bell_orthogonal (R := Gauss Int), ?_, ?_⟩
  · decide
  · have h := (bell_same_rdmA (R := Gauss Int)).1
    rw [h]; decide
  · have h := (bell_same_rdmA (R := Gauss Int)).2
    rw [h]; decide


end A10QMASearchToDecision


-- Axiom audit of main theorems
#print axioms A10QMASearchToDecision.prefixSearch_sound
#print axioms A10QMASearchToDecision.prefixSearch_lex_min
#print axioms A10QMASearchToDecision.prefixSearch_unique_witness
#print axioms A10QMASearchToDecision.binSearch_exact
#print axioms A10QMASearchToDecision.treeWeight_eq_sum_leaves
#print axioms A10QMASearchToDecision.treeWeight_telescope
#print axioms A10QMASearchToDecision.treeWeight_global_phase_invariance
#print axioms A10QMASearchToDecision.eigenspace_linear_closed
#print axioms A10QMASearchToDecision.sym_rayleigh_preserved
#print axioms A10QMASearchToDecision.bell_same_treeWeight
#print axioms A10QMASearchToDecision.bell_same_rdmA
#print axioms A10QMASearchToDecision.bell_orthogonal
#print axioms A10QMASearchToDecision.bell_U_IZ_unitary
#print axioms A10QMASearchToDecision.bell_U_IZ_comm_H_Bell
#print axioms A10QMASearchToDecision.bell_U_IZ_maps_phiPlus
#print axioms A10QMASearchToDecision.bell_ground_states
#print axioms A10QMASearchToDecision.cert_prefixSearch_n4
#print axioms A10QMASearchToDecision.cert_binSearch_k8
#print axioms A10QMASearchToDecision.cert_entangled_tree_2qubit
#print axioms A10QMASearchToDecision.cert_bell_gauss_int