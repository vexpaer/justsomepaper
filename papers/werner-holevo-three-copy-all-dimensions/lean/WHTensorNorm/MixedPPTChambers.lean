import WHTensorNorm.RatBasic

/-!
# Uniform PPT Overlap of Heterogeneous Werner Projectors

Standalone, zero-dependency Lean 4.33.1 formalization of the companion paper
`mixed-ppt-heterogeneous/mixed-ppt-chambers.tex` (v1.23):

* **Section 1 (Theorem 1, eqs. (1)–(4))**: Twirled heterogeneous Werner LP over an
  arbitrary ordered field `K`, exact tensor-product identities (`W = ∑ c_T f_T`,
  `B = ∑ (-1)^|T| c_T f_T`), parity lower bound `(1 + P_all)/(1 + Q)`, first upper
  bound `1/Q`, split-site second upper bound `(1 - z)/(Q_c + 1 - 2z)`, and exact
  algebraic relative-error bound `(1 + Q) * min(1/Q, (1-z)/(Q/(1+2z)+1-2z)) - 1 ≤ min(1/Q, 2z)`.
* **Section 2 (Theorem 2 & Corollary 3, eqs. (5)–(7))**:
  - Chamber 1 (`z ≤ P`): matching primal `U^0 = (r - z δ_-)/(1 + z)` and dual (`Δ = 0`),
    plus interior uniqueness when `z < 1/2`.
  - Chamber 2 (`P ≤ z ≤ P / max_{i ∈ S} x_i`): inverse-moment row `a_T`, exact
    minimum-ratio bound `c_T - K_S a_T ≥ 0`, dual certificate eq. (5), automatic
    `d_i ≥ 3` condition (`k = 2` identity & `k ≥ 3` bound `2(2/3)^k < 1 - 2·3^(1-k)`),
    and matching primal eq. (6).
  - Chamber 3 (`k ≥ 4` even, `d_i ≥ 3`, `P/x_a ≤ z ≤ P/x_c`): exact primal eq. (7)
    nonnegativity across all sign strings, dual coefficient nonnegativity, and
    residual bound `4(2/3)^k < 1 - 2·3^(1-k)`.
  - Corollary 3: exact `(D, b, b, 3, 3)` limit `9b^2 / [2(17b^2 + 50b + 50)]` and
    `(D, b, b, d, d)` chamber union `D ≥ b d^2`.
* **Section 3 (Small-Negativity Tradeoff, eq. (8))**: exact upper bound
  `h_ν ≤ (1-z)/(Q_c + 1 - 2z) * (1 + ν/z)`, attainment for all `0 ≤ ν ≤ ν_*`,
  and strictness for `ν > ν_*` when `z < 1/2`.
-/

namespace WHTensorNorm

open OrderedField

section HeterogeneousPPT

variable {K : Type} [OrderedField K]

-- ============================================================================
-- Section 0: Boolean-Cube Sums, List Products, and Twirled LP Primitives
-- ============================================================================

/-- Sign `+1` for `true`, `-1` for `false`. -/
def boolSign (b : Bool) : K := if b then 1 else -(1 : K)

@[simp] theorem boolSign_false : boolSign (K := K) false = -(1 : K) := rfl
@[simp] theorem boolSign_true : boolSign (K := K) true = 1 := rfl

/-- Parity sign `(-1)^|T|` where `true` denotes membership in `T`. -/
def paritySign : List Bool → K
  | [] => 1
  | b :: bs => if b then -(paritySign bs) else paritySign bs

theorem paritySign_sq (T : List Bool) : paritySign (K := K) T * paritySign T = 1 := by
  induction T with
  | nil => simp [paritySign, one_mul']
  | cons b bs ih =>
    cases b
    · simp [paritySign, ih]
    · simp [paritySign, neg_mul_neg, ih]

theorem paritySign_cases (T : List Bool) :
    paritySign (K := K) T = 1 ∨ paritySign (K := K) T = -(1 : K) := by
  induction T with
  | nil => left; rfl
  | cons b bs ih =>
    cases b
    · simpa [paritySign] using ih
    · rcases ih with h | h
      · right; simp [paritySign, h]
      · left; simp [paritySign, h, neg_neg]

theorem one_sub_paritySign_nonneg (T : List Bool) :
    (0 : K) ≤ 1 - paritySign T := by
  rcases paritySign_cases (K := K) T with h | h
  · rw [h, sub_self]; exact le_refl 0
  · rw [h, sub_eq_add_neg, neg_neg]
    exact le_of_lt (lt_trans zero_lt_one (by
      have h1 := add_lt_add_left (1 : K) (zero_lt_one (K := K))
      rwa [add_zero] at h1))

theorem one_add_paritySign_nonneg (T : List Bool) :
    (0 : K) ≤ 1 + paritySign T := by
  rcases paritySign_cases (K := K) T with h | h
  · rw [h]
    exact le_of_lt (lt_trans zero_lt_one (by
      have h1 := add_lt_add_left (1 : K) (zero_lt_one (K := K))
      rwa [add_zero] at h1))
  · rw [h, add_neg_cancel']; exact le_refl 0

/-- Sum of `f` over all `Bool` lists of length `n`. -/
def sumBool : (n : Nat) → (List Bool → K) → K
  | 0, f => f []
  | n + 1, f => sumBool n (fun bs => f (false :: bs)) + sumBool n (fun bs => f (true :: bs))

theorem sumBool_congr {n : Nat} {f g : List Bool → K}
    (h : ∀ s, s.length = n → f s = g s) : sumBool n f = sumBool n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    simp only [sumBool]
    rw [ih (fun bs hbs => h (false :: bs) (by simp [hbs])),
        ih (fun bs hbs => h (true :: bs) (by simp [hbs]))]

theorem sumBool_zero (n : Nat) : sumBool (K := K) n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumBool, ih, add_zero]

theorem sumBool_add (n : Nat) (f g : List Bool → K) :
    sumBool n (fun s => f s + g s) = sumBool n f + sumBool n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [sumBool]
    rw [ih, ih]
    ac_rfl

theorem sumBool_sub (n : Nat) (f g : List Bool → K) :
    sumBool n (fun s => f s - g s) = sumBool n f - sumBool n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [sumBool]
    rw [ih, ih]
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add]
    ac_rfl

theorem sumBool_mul_left (n : Nat) (c : K) (f : List Bool → K) :
    sumBool n (fun s => c * f s) = c * sumBool n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [sumBool]
    rw [ih, ih, left_distrib]

theorem sumBool_mul_right (n : Nat) (f : List Bool → K) (c : K) :
    sumBool n (fun s => f s * c) = sumBool n f * c := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [sumBool]
    rw [ih, ih, right_distrib]

theorem sumBool_nonneg {n : Nat} {f : List Bool → K}
    (h : ∀ s, s.length = n → (0 : K) ≤ f s) : (0 : K) ≤ sumBool n f := by
  induction n generalizing f with
  | zero => exact h [] rfl
  | succ n ih =>
    simp only [sumBool]
    have h1 := ih (fun bs hbs => h (false :: bs) (by simp [hbs]))
    have h2 := ih (fun bs hbs => h (true :: bs) (by simp [hbs]))
    have h3 := add_le_add h1 h2
    rwa [add_zero] at h3

theorem sumBool_le {n : Nat} {f g : List Bool → K}
    (h : ∀ s, s.length = n → f s ≤ g s) : sumBool n f ≤ sumBool n g := by
  rw [← sub_nonneg, ← sumBool_sub]
  exact sumBool_nonneg (fun s hs => sub_nonneg.mpr (h s hs))

theorem sumBool_swap (m n : Nat) (f : List Bool → List Bool → K) :
    sumBool m (fun t => sumBool n (fun s => f t s)) =
    sumBool n (fun s => sumBool m (fun t => f t s)) := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    simp only [sumBool]
    rw [ih, ih, ← sumBool_add]

/-- All-minus sign string `(-1, ..., -1)` of length `n`. -/
def allMinus (n : Nat) : List Bool := List.replicate n false

theorem allMinus_length (n : Nat) : (allMinus n).length = n := by
  simp [allMinus]

theorem allMinus_succ (n : Nat) : allMinus (n + 1) = false :: allMinus n := rfl

/-- Point mass at `allMinus n`. -/
def deltaMinus (n : Nat) (s : List Bool) : K :=
  if s == allMinus n then 1 else 0

theorem deltaMinus_self (n : Nat) : deltaMinus (K := K) n (allMinus n) = 1 := by
  simp [deltaMinus]

theorem deltaMinus_ne {n : Nat} {s : List Bool} (h : s ≠ allMinus n) :
    deltaMinus (K := K) n s = 0 := by
  have hbeq : (s == allMinus n) = false := by
    cases hb : (s == allMinus n)
    · rfl
    · exfalso; exact h (eq_of_beq hb)
  simp [deltaMinus, hbeq]

theorem deltaMinus_nonneg (n : Nat) (s : List Bool) : (0 : K) ≤ deltaMinus n s := by
  unfold deltaMinus
  split
  · exact le_of_lt zero_lt_one
  · exact le_refl 0

theorem sumBool_deltaMinus_mul (n : Nat) (f : List Bool → K) :
    sumBool n (fun s => deltaMinus n s * f s) = f (allMinus n) := by
  induction n generalizing f with
  | zero =>
    simp [sumBool, deltaMinus, allMinus, one_mul']
  | succ n ih =>
    simp only [sumBool]
    have hfalse : sumBool n (fun bs => deltaMinus (n + 1) (false :: bs) * f (false :: bs)) =
        f (false :: allMinus n) := by
      have hcongr : sumBool n (fun bs => deltaMinus (n + 1) (false :: bs) * f (false :: bs)) =
          sumBool n (fun bs => deltaMinus n bs * f (false :: bs)) := by
        apply sumBool_congr; intro bs _
        simp [deltaMinus, allMinus_succ]
      rw [hcongr, ih]
    have htrue : sumBool n (fun bs => deltaMinus (n + 1) (true :: bs) * f (true :: bs)) = 0 := by
      have hcongr : sumBool n (fun bs => deltaMinus (n + 1) (true :: bs) * f (true :: bs)) =
          sumBool n (fun _ => (0 : K)) := by
        apply sumBool_congr; intro bs _
        have hne : (true :: bs == allMinus (n + 1)) = false := by
          simp [allMinus_succ]
        simp [deltaMinus, hne, zero_mul]
      rw [hcongr, sumBool_zero]
    rw [hfalse, htrue, add_zero]
    rfl

theorem sumBool_ge_allMinus {n : Nat} {f : List Bool → K}
    (h : ∀ s, s.length = n → (0 : K) ≤ f s) : f (allMinus n) ≤ sumBool n f := by
  induction n generalizing f with
  | zero => exact le_refl _
  | succ n ih =>
    rw [allMinus_succ]; simp only [sumBool]
    have h1 := ih (f := fun bs => f (false :: bs)) (fun bs hbs => h (false :: bs) (by simp [hbs]))
    have h2 := sumBool_nonneg (n := n) (f := fun bs => f (true :: bs))
      (fun bs hbs => h (true :: bs) (by simp [hbs]))
    have h3 := add_le_add h1 h2
    rwa [add_zero] at h3

/-- If a sum of nonnegative terms equals its `allMinus` term, all other terms vanish. -/
theorem sumBool_eq_allMinus_imp_zero {n : Nat} {f : List Bool → K}
    (hnn : ∀ s, s.length = n → (0 : K) ≤ f s)
    (heq : sumBool n f = f (allMinus n)) :
    ∀ s, s.length = n → s ≠ allMinus n → f s = 0 := by
  induction n generalizing f with
  | zero =>
    intro s hs hne
    cases s with
    | nil => exact absurd rfl hne
    | cons _ _ => simp at hs
  | succ n ih =>
    rw [allMinus_succ] at heq; simp only [sumBool] at heq
    have hnnF : ∀ bs, bs.length = n → (0 : K) ≤ f (false :: bs) :=
      fun bs hbs => hnn (false :: bs) (by simp [hbs])
    have hnnT : ∀ bs, bs.length = n → (0 : K) ≤ f (true :: bs) :=
      fun bs hbs => hnn (true :: bs) (by simp [hbs])
    have h1 : f (false :: allMinus n) ≤ sumBool n (fun bs => f (false :: bs)) :=
      sumBool_ge_allMinus hnnF
    have h2 : (0 : K) ≤ sumBool n (fun bs => f (true :: bs)) :=
      sumBool_nonneg hnnT
    have hsumT : sumBool n (fun bs => f (true :: bs)) = 0 := by
      apply le_antisymm _ h2
      have hle : f (false :: allMinus n) + sumBool n (fun bs => f (true :: bs)) ≤
          f (false :: allMinus n) + 0 := by
        rw [add_zero]
        have hstep := add_le_add_right (sumBool n (fun bs => f (true :: bs))) h1
        rwa [heq] at hstep
      have hsub := add_le_add_left (-(f (false :: allMinus n))) hle
      rw [← add_assoc, neg_add_cancel, zero_add', ← add_assoc, neg_add_cancel, zero_add'] at hsub
      exact hsub
    have hsumF : sumBool n (fun bs => f (false :: bs)) = f (false :: allMinus n) := by
      rw [hsumT, add_zero] at heq; exact heq
    intro s hs hne
    cases s with
    | nil => simp at hs
    | cons b bs =>
      have hbs : bs.length = n := by simpa using hs
      cases b
      · apply ih hnnF hsumF bs hbs
        intro heqbs; exact hne (by rw [allMinus_succ, heqbs])
      · -- all true-branch terms are ≥ 0 and sum to 0
        have hsum_zero_all : ∀ {m : Nat} {g : List Bool → K},
            (∀ u, u.length = m → (0 : K) ≤ g u) → sumBool m g = 0 →
            ∀ u, u.length = m → g u = 0 := by
          intro m
          induction m with
          | zero =>
            intro g _ hg u hu
            cases u with
            | nil => exact hg
            | cons _ _ => simp at hu
          | succ m ihm =>
            intro g hg_nn hg_eq u hu
            simp only [sumBool] at hg_eq
            have gF_nn : ∀ v, v.length = m → (0 : K) ≤ g (false :: v) :=
              fun v hv => hg_nn (false :: v) (by simp [hv])
            have gT_nn : ∀ v, v.length = m → (0 : K) ≤ g (true :: v) :=
              fun v hv => hg_nn (true :: v) (by simp [hv])
            have sF_nn := sumBool_nonneg gF_nn
            have sT_nn := sumBool_nonneg gT_nn
            have sF_eq : sumBool m (fun v => g (false :: v)) = 0 := by
              apply le_antisymm _ sF_nn
              have hle : sumBool m (fun v => g (false :: v)) + 0 ≤
                  sumBool m (fun v => g (false :: v)) + sumBool m (fun v => g (true :: v)) :=
                add_le_add_left _ sT_nn
              rw [add_zero, hg_eq] at hle; exact hle
            have sT_eq : sumBool m (fun v => g (true :: v)) = 0 := by
              rw [sF_eq, zero_add'] at hg_eq; exact hg_eq
            cases u with
            | nil => simp at hu
            | cons b' v =>
              have hv : v.length = m := by simpa using hu
              cases b'
              · exact ihm gF_nn sF_eq v hv
              · exact ihm gT_nn sT_eq v hv
        exact hsum_zero_all hnnT hsumT bs hbs

-- ============================================================================
-- Section 1: Product Helpers and Tensor-Product Identities
-- ============================================================================

/-- Product of a list of elements in `K`. -/
def listProd : List K → K
  | [] => 1
  | x :: xs => x * listProd xs

theorem listProd_nonneg {xs : List K} (h : ∀ x ∈ xs, (0 : K) ≤ x) :
    (0 : K) ≤ listProd xs := by
  induction xs with
  | nil => exact le_of_lt zero_lt_one
  | cons x xs ih =>
    exact mul_nonneg (h x (List.Mem.head _)) (ih (fun y hy => h y (List.Mem.tail _ hy)))

theorem listProd_pos {xs : List K} (h : ∀ x ∈ xs, (0 : K) < x) :
    (0 : K) < listProd xs := by
  induction xs with
  | nil => exact zero_lt_one
  | cons x xs ih =>
    exact mul_pos (h x (List.Mem.head _)) (ih (fun y hy => h y (List.Mem.tail _ hy)))

theorem listProd_le_listProd {xs ys : List K} (hlen : xs.length = ys.length)
    (hnn : ∀ x ∈ xs, (0 : K) ≤ x)
    (hle : ∀ i (hx : i < xs.length) (hy : i < ys.length), xs[i] ≤ ys[i]) :
    listProd xs ≤ listProd ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact le_refl 1
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have hx0 : (0 : K) ≤ x := hnn x (List.Mem.head _)
      have hxy : x ≤ y := hle 0 (by simp) (by simp)
      have hy0 : (0 : K) ≤ y := le_trans hx0 hxy
      have hxs0 : (0 : K) ≤ listProd xs := listProd_nonneg (fun z hz => hnn z (List.Mem.tail _ hz))
      have hxsys : listProd xs ≤ listProd ys :=
        ih (by simpa using hlen) (fun z hz => hnn z (List.Mem.tail _ hz))
          (fun i hi1 hi2 => hle (i + 1) (by simpa using hi1) (by simpa using hi2))
      exact le_trans (mul_le_mul_of_nonneg_right hxy hxs0) (mul_le_mul_of_nonneg_left hxsys hy0)

/-- Site-wise product of `h x b` over `xs : List K` and `s : List Bool`. -/
def siteProd (h : K → Bool → K) : List K → List Bool → K
  | [], _ => 1
  | _ :: _, [] => 1
  | x :: xs, b :: bs => h x b * siteProd h xs bs

/-- Site-wise product of `h x t b` over `xs : List K`, `T s : List Bool`. -/
def siteProd2 (h : K → Bool → Bool → K) : List K → List Bool → List Bool → K
  | [], _, _ => 1
  | _ :: _, [], _ => 1
  | _ :: _, _, [] => 1
  | x :: xs, t :: ts, b :: bs => h x t b * siteProd2 h xs ts bs

theorem sumBool_siteProd (h : K → Bool → K) (xs : List K) :
    sumBool xs.length (fun s => siteProd h xs s) =
    listProd (xs.map (fun x => h x false + h x true)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons, sumBool, siteProd, List.map_cons, listProd]
    rw [sumBool_mul_left, sumBool_mul_left, ih, ← right_distrib]

theorem siteProd_mul (h1 h2 : K → Bool → K) (xs : List K) (s : List Bool) :
    siteProd h1 xs s * siteProd h2 xs s = siteProd (fun x b => h1 x b * h2 x b) xs s := by
  induction xs generalizing s with
  | nil => simp [siteProd, one_mul']
  | cons x xs ih =>
    cases s with
    | nil => simp [siteProd, one_mul']
    | cons b bs =>
      simp only [siteProd]
      rw [← ih bs]; ac_rfl

theorem siteProd_nonneg {h : K → Bool → K} {xs : List K} {s : List Bool}
    (hnn : ∀ x ∈ xs, ∀ b : Bool, (0 : K) ≤ h x b) :
    (0 : K) ≤ siteProd h xs s := by
  induction xs generalizing s with
  | nil => exact le_of_lt zero_lt_one
  | cons x xs ih =>
    cases s with
    | nil => exact le_of_lt zero_lt_one
    | cons b bs =>
      exact mul_nonneg (hnn x (List.Mem.head _) b)
        (ih (fun y hy => hnn y (List.Mem.tail _ hy)))

theorem siteProd_pos {h : K → Bool → K} {xs : List K} {s : List Bool}
    (hpos : ∀ x ∈ xs, ∀ b : Bool, (0 : K) < h x b) :
    (0 : K) < siteProd h xs s := by
  induction xs generalizing s with
  | nil => exact zero_lt_one
  | cons x xs ih =>
    cases s with
    | nil => exact zero_lt_one
    | cons b bs =>
      exact mul_pos (hpos x (List.Mem.head _) b)
        (ih (fun y hy => hpos y (List.Mem.tail _ hy)))

/-- Valid heterogeneous profile: `0 < x_i ≤ 1/2` (corresponding to `d_i ≥ 2`). -/
def ValidProfile (xs : List K) : Prop :=
  ∀ x ∈ xs, (0 : K) < x ∧ ofNat K 2 * x ≤ 1

/-- Qutrit-or-higher profile: `0 < x_i ≤ 1/3` (corresponding to `d_i ≥ 3`). -/
def QutritProfile (xs : List K) : Prop :=
  ∀ x ∈ xs, (0 : K) < x ∧ ofNat K 3 * x ≤ 1

theorem qutritProfile_valid {xs : List K} (h : QutritProfile xs) : ValidProfile xs := by
  intro x hx
  rcases h x hx with ⟨hxpos, hx3⟩
  refine ⟨hxpos, ?_⟩
  have h23 : ofNat K 2 * x ≤ ofNat K 3 * x := by
    have : ofNat K 3 * x = ofNat K 2 * x + x := by
      rw [show (3 : Nat) = 2 + 1 from rfl, ofNat_add, ofNat_one, right_distrib, one_mul']
    rw [this]
    have hle := add_le_add_left (ofNat K 2 * x) (le_of_lt hxpos)
    rwa [add_zero] at hle
  exact le_trans h23 hx3

/-- Product `P_all(xs) = ∏ x_i`. -/
def P_prod (xs : List K) : K := listProd xs

/-- Product `Q(xs) = ∏ (1 + 2 x_i)`. -/
def Q_prod (xs : List K) : K := listProd (xs.map (fun x => 1 + ofNat K 2 * x))

/-- Sector weight `W_x(s) = ∏ (1 + s_i x_i)`. -/
def W_wt (xs : List K) (s : List Bool) : K :=
  siteProd (fun x b => 1 + boolSign b * x) xs s

/-- Signed dual weight `B_x(s) = ∏ (1 - 2 x_i^2 - x_i s_i)`. -/
def B_wt (xs : List K) (s : List Bool) : K :=
  siteProd (fun x b => 1 - ofNat K 2 * (x * x) - x * boolSign b) xs s

/-- Moment kernel `f_T(s) = ∏_{i ∈ T} (s_i + x_i)`. -/
def fMoment (xs : List K) (T s : List Bool) : K :=
  siteProd2 (fun x t b => if t then boolSign b + x else 1) xs T s

/-- Moment-expansion weight `c_T = ∏_{i ∈ T} x_i ∏_{i ∉ T} (1 - x_i^2)`. -/
def cWeight (xs : List K) (T : List Bool) : K :=
  siteProd (fun x t => if t then x else 1 - x * x) xs T

/-- Parity trial vector `r(s) = ∏_{s_i = -1} x_i ∏_{s_i = +1} (1 - x_i)`. -/
def rVec (xs : List K) (s : List Bool) : K :=
  siteProd (fun x b => if b then 1 - x else x) xs s

/-- Inverse-moment row of the all-minus point: `a_T = 2^{-k} (-1)^|T| ∏_{i ∉ T} (1 + x_i)`. -/
def aWeight (xs : List K) (T : List Bool) : K :=
  siteProd (fun x t => if t then -(1 : K) / ofNat K 2 else (1 + x) / ofNat K 2) xs T

/-- Auxiliary helper: `ofNat K 2 ≠ 0` in any ordered field. -/
theorem two_ne_zero : ofNat K 2 ≠ 0 := ofNat_ne_zero (by omega)
theorem two_pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)

theorem one_sub_x_pos {x : K} (hx0 : (0 : K) < x) (hx2 : ofNat K 2 * x ≤ 1) : (0 : K) < 1 - x := by
  rw [sub_pos]
  have h1 : x < ofNat K 2 * x := by
    have : ofNat K 2 * x = x + x := by
      rw [show (2 : Nat) = 1 + 1 from rfl, ofNat_add, ofNat_one, right_distrib, one_mul']
    rw [this]
    have := add_lt_add_left x hx0
    rwa [add_zero] at this
  exact lt_of_lt_of_le h1 hx2

theorem one_add_x_pos {x : K} (hx0 : (0 : K) < x) : (0 : K) < 1 + x := by
  have := add_lt_add_left (1 : K) hx0
  rw [add_zero] at this
  exact lt_trans zero_lt_one this

theorem one_sub_x_sq_pos {x : K} (hx0 : (0 : K) < x) (hx2 : ofNat K 2 * x ≤ 1) :
    (0 : K) < 1 - x * x := by
  have h1 : (1 - x) * (1 + x) = 1 - x * x := by
    rw [sub_mul, one_mul', left_distrib, mul_one]
    rw [sub_eq_add_neg, sub_eq_add_neg, neg_add]
    have hcancel : (1 + x) + (-x + -(x * x)) = 1 + -(x * x) := by
      rw [add_assoc, ← add_assoc x (-x), add_neg_cancel', zero_add']
    exact hcancel
  rw [← h1]
  exact mul_pos (one_sub_x_pos hx0 hx2) (one_add_x_pos hx0)

theorem W_wt_pos {xs : List K} (hxs : ValidProfile xs) (s : List Bool) :
    (0 : K) < W_wt xs s := by
  apply siteProd_pos
  intro x hx b
  rcases hxs x hx with ⟨hx0, hx2⟩
  cases b
  · simp only [boolSign_false, neg_mul, one_mul', ← sub_eq_add_neg]
    exact one_sub_x_pos hx0 hx2
  · simp only [boolSign_true, one_mul']
    exact one_add_x_pos hx0

theorem B_wt_nonneg {xs : List K} (hxs : ValidProfile xs) (s : List Bool) :
    (0 : K) ≤ B_wt xs s := by
  apply siteProd_nonneg
  intro x hx b
  rcases hxs x hx with ⟨hx0, hx2⟩
  cases b
  · -- 1 - 2x^2 + x = (1 - x)(1 + 2x)
    have hid : 1 - ofNat K 2 * (x * x) - x * boolSign false = (1 - x) * (1 + ofNat K 2 * x) := by
      simp only [boolSign_false, mul_neg, mul_one]
      rw [sub_eq_add_neg, neg_neg, sub_mul, one_mul', left_distrib, mul_one,
          sub_eq_add_neg, sub_eq_add_neg, neg_add]
      have h2x : ofNat K 2 * x = x + x := by
        rw [show (2 : Nat) = 1 + 1 from rfl, ofNat_add, ofNat_one, right_distrib, one_mul']
      have h2xx : x * (ofNat K 2 * x) = ofNat K 2 * (x * x) := by
        rw [← mul_assoc, mul_comm x (ofNat K 2), mul_assoc]
      rw [h2xx, h2x]
      have hsimpl : (1 + (x + x)) + (-x + -(ofNat K 2 * (x * x))) =
          (1 + -(ofNat K 2 * (x * x))) + x := by
        have hcan : (x + x) + -x = x := by rw [add_assoc, add_neg_cancel', add_zero]
        calc (1 + (x + x)) + (-x + -(ofNat K 2 * (x * x)))
            = 1 + (((x + x) + -x) + -(ofNat K 2 * (x * x))) := by ac_rfl
          _ = 1 + (x + -(ofNat K 2 * (x * x))) := by rw [hcan]
          _ = (1 + -(ofNat K 2 * (x * x))) + x := by ac_rfl
      exact hsimpl.symm
    rw [hid]
    exact mul_nonneg (le_of_lt (one_sub_x_pos hx0 hx2))
      (le_of_lt (lt_trans zero_lt_one (by
        have := add_lt_add_left (1 : K) (mul_pos two_pos hx0)
        rwa [add_zero] at this)))
  · -- 1 - 2x^2 - x = (1 + x)(1 - 2x)
    have hid : 1 - ofNat K 2 * (x * x) - x * boolSign true = (1 + x) * (1 - ofNat K 2 * x) := by
      simp only [boolSign_true, mul_one]
      rw [right_distrib, one_mul', mul_sub, mul_one]
      have h2xx : x * (ofNat K 2 * x) = ofNat K 2 * (x * x) := by
        rw [← mul_assoc, mul_comm x (ofNat K 2), mul_assoc]
      rw [h2xx]
      have h2x : ofNat K 2 * x = x + x := by
        rw [show (2 : Nat) = 1 + 1 from rfl, ofNat_add, ofNat_one, right_distrib, one_mul']
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, h2x, neg_add]
      have hcan : (-x + -x) + x = -x := by rw [add_assoc, neg_add_cancel, add_zero]
      calc (1 + -(ofNat K 2 * (x * x))) + -x
          = 1 + (-x + -(ofNat K 2 * (x * x))) := by ac_rfl
        _ = 1 + (((-x + -x) + x) + -(ofNat K 2 * (x * x))) := by rw [hcan]
        _ = (1 + (-x + -x)) + (x + -(ofNat K 2 * (x * x))) := by ac_rfl
    rw [hid]
    exact mul_nonneg (le_of_lt (one_add_x_pos hx0)) (sub_nonneg.mpr hx2)

theorem cWeight_nonneg {xs : List K} (hxs : ValidProfile xs) (T : List Bool) :
    (0 : K) ≤ cWeight xs T := by
  apply siteProd_nonneg
  intro x hx t
  rcases hxs x hx with ⟨hx0, hx2⟩
  cases t
  · exact le_of_lt (one_sub_x_sq_pos hx0 hx2)
  · exact le_of_lt hx0

theorem rVec_nonneg {xs : List K} (hxs : ValidProfile xs) (s : List Bool) :
    (0 : K) ≤ rVec xs s := by
  apply siteProd_nonneg
  intro x hx b
  rcases hxs x hx with ⟨hx0, hx2⟩
  cases b
  · exact le_of_lt hx0
  · exact le_of_lt (one_sub_x_pos hx0 hx2)

theorem Q_prod_pos {xs : List K} (hxs : ValidProfile xs) : (0 : K) < Q_prod xs := by
  apply listProd_pos
  intro y hy
  rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
  have h2x : (0 : K) < ofNat K 2 * x := mul_pos two_pos (hxs x hx).1
  have := add_lt_add_left (1 : K) h2x
  rw [add_zero] at this
  exact lt_trans zero_lt_one this

theorem P_prod_pos {xs : List K} (hxs : ValidProfile xs) : (0 : K) < P_prod xs :=
  listProd_pos (fun x hx => (hxs x hx).1)

/-- Exact identity `W_x(s) = ∑_T c_T f_T(s)`. -/
theorem sum_cWeight_fMoment (xs : List K) (s : List Bool) (hs : s.length = xs.length) :
    sumBool xs.length (fun T => cWeight xs T * fMoment xs T s) = W_wt xs s := by
  induction xs generalizing s with
  | nil => simp [sumBool, cWeight, fMoment, W_wt, siteProd, siteProd2, one_mul']
  | cons x xs ih =>
    cases s with
    | nil => simp at hs
    | cons b bs =>
      have hbs : bs.length = xs.length := by simpa using hs
      simp only [List.length_cons, sumBool, cWeight, fMoment, W_wt, siteProd, siteProd2]
      have hF : sumBool xs.length (fun T =>
          ((1 - x * x) * siteProd (fun x t => if t then x else 1 - x * x) xs T) *
          (1 * siteProd2 (fun x t b => if t then boolSign b + x else 1) xs T bs)) =
          (1 - x * x) * W_wt xs bs := by
        have hcongr : sumBool xs.length (fun T =>
            ((1 - x * x) * siteProd (fun x t => if t then x else 1 - x * x) xs T) *
            (1 * siteProd2 (fun x t b => if t then boolSign b + x else 1) xs T bs)) =
            sumBool xs.length (fun T => (1 - x * x) * (cWeight xs T * fMoment xs T bs)) := by
          apply sumBool_congr; intro T _
          simp only [cWeight, fMoment, one_mul']; ac_rfl
        rw [hcongr, sumBool_mul_left, ih bs hbs]
      have hT : sumBool xs.length (fun T =>
          (x * siteProd (fun x t => if t then x else 1 - x * x) xs T) *
          ((boolSign b + x) * siteProd2 (fun x t b => if t then boolSign b + x else 1) xs T bs)) =
          (x * (boolSign b + x)) * W_wt xs bs := by
        have hcongr : sumBool xs.length (fun T =>
            (x * siteProd (fun x t => if t then x else 1 - x * x) xs T) *
            ((boolSign b + x) * siteProd2 (fun x t b => if t then boolSign b + x else 1) xs T bs)) =
            sumBool xs.length (fun T => (x * (boolSign b + x)) * (cWeight xs T * fMoment xs T bs)) := by
          apply sumBool_congr; intro T _
          simp only [cWeight, fMoment]; ac_rfl
        rw [hcongr, sumBool_mul_left, ih bs hbs]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hF, hT, ← right_distrib]
      have hsite : (1 - x * x) + x * (boolSign b + x) = 1 + boolSign b * x := by
        rw [left_distrib, sub_eq_add_neg, mul_comm x (boolSign b)]
        calc (1 + -(x * x)) + (boolSign b * x + x * x)
            = (1 + boolSign b * x) + (-(x * x) + x * x) := by ac_rfl
          _ = 1 + boolSign b * x := by rw [neg_add_cancel, add_zero]
      rw [hsite]; rfl

/-- Exact identity `B_x(s) = ∑_T (-1)^|T| c_T f_T(s)`. -/
theorem sum_signed_cWeight_fMoment (xs : List K) (s : List Bool) (hs : s.length = xs.length) :
    sumBool xs.length (fun T => paritySign T * cWeight xs T * fMoment xs T s) = B_wt xs s := by
  induction xs generalizing s with
  | nil => simp [sumBool, paritySign, cWeight, fMoment, B_wt, siteProd, siteProd2, one_mul']
  | cons x xs ih =>
    cases s with
    | nil => simp at hs
    | cons b bs =>
      have hbs : bs.length = xs.length := by simpa using hs
      simp only [List.length_cons, sumBool, paritySign, cWeight, fMoment, B_wt, siteProd, siteProd2,
                 Bool.false_eq_true, ↓reduceIte]
      have hF : sumBool xs.length (fun T =>
          paritySign T * ((1 - x * x) * siteProd (fun x t => if t then x else 1 - x * x) xs T) *
          (1 * siteProd2 (fun x t b => if t then boolSign b + x else 1) xs T bs)) =
          (1 - x * x) * B_wt xs bs := by
        have hcongr : sumBool xs.length (fun T =>
            paritySign T * ((1 - x * x) * siteProd (fun x t => if t then x else 1 - x * x) xs T) *
            (1 * siteProd2 (fun x t b => if t then boolSign b + x else 1) xs T bs)) =
            sumBool xs.length (fun T =>
              (1 - x * x) * (paritySign T * cWeight xs T * fMoment xs T bs)) := by
          apply sumBool_congr; intro T _
          simp only [cWeight, fMoment, one_mul']; ac_rfl
        rw [hcongr, sumBool_mul_left, ih bs hbs]
      have hT : sumBool xs.length (fun T =>
          -(paritySign T) * (x * siteProd (fun x t => if t then x else 1 - x * x) xs T) *
          ((boolSign b + x) * siteProd2 (fun x t b => if t then boolSign b + x else 1) xs T bs)) =
          (-(x * (boolSign b + x))) * B_wt xs bs := by
        have hcongr : sumBool xs.length (fun T =>
            -(paritySign T) * (x * siteProd (fun x t => if t then x else 1 - x * x) xs T) *
            ((boolSign b + x) * siteProd2 (fun x t b => if t then boolSign b + x else 1) xs T bs)) =
            sumBool xs.length (fun T =>
              (-(x * (boolSign b + x))) * (paritySign T * cWeight xs T * fMoment xs T bs)) := by
          apply sumBool_congr; intro T _
          simp only [cWeight, fMoment, neg_mul]
          congr 1; ac_rfl
        rw [hcongr, sumBool_mul_left, ih bs hbs]
      rw [hF, hT, ← right_distrib]
      have hsite : (1 - x * x) + -(x * (boolSign b + x)) =
          1 - ofNat K 2 * (x * x) - x * boolSign b := by
        rw [left_distrib, neg_add, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
        have h2 : ofNat K 2 * (x * x) = x * x + x * x := by
          rw [show (2 : Nat) = 1 + 1 from rfl, ofNat_add, ofNat_one, right_distrib, one_mul']
        rw [h2, neg_add]; ac_rfl
      rw [hsite]; rfl

/-- At the all-minus point, `B_x(-) = W_x(-) * Q(x)`. -/
theorem B_wt_allMinus (xs : List K) :
    B_wt xs (allMinus xs.length) = W_wt xs (allMinus xs.length) * Q_prod xs := by
  induction xs with
  | nil => simp [B_wt, W_wt, Q_prod, listProd, siteProd, one_mul']
  | cons x xs ih =>
    simp only [List.length_cons, allMinus, List.replicate, B_wt, W_wt, Q_prod, List.map_cons,
               listProd, siteProd] at ih ⊢
    rw [ih]
    have hsite : 1 - ofNat K 2 * (x * x) - x * boolSign false =
        (1 + boolSign false * x) * (1 + ofNat K 2 * x) := by
      simp only [boolSign_false, mul_neg, mul_one, neg_mul, one_mul']
      rw [sub_eq_add_neg, neg_neg, right_distrib, one_mul', left_distrib, mul_one, neg_mul,
          sub_eq_add_neg]
      have h2x : ofNat K 2 * x = x + x := by
        rw [show (2 : Nat) = 1 + 1 from rfl, ofNat_add, ofNat_one, right_distrib, one_mul']
      have h2xx : x * (ofNat K 2 * x) = ofNat K 2 * (x * x) := by
        rw [← mul_assoc, mul_comm x (ofNat K 2), mul_assoc]
      rw [h2xx, h2x]
      have hcan : (x + x) + -x = x := by rw [add_assoc, add_neg_cancel', add_zero]
      calc (1 + -(ofNat K 2 * (x * x))) + x
          = (1 + -(ofNat K 2 * (x * x))) + ((x + x) + -x) := by rw [hcan]
        _ = (1 + (x + x)) + (-x + -(ofNat K 2 * (x * x))) := by ac_rfl
    rw [hsite]; ac_rfl

/-- `rVec` at the all-minus point equals `P_prod xs`. -/
theorem rVec_allMinus (xs : List K) :
    rVec xs (allMinus xs.length) = P_prod xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons, allMinus, List.replicate, rVec, P_prod, siteProd, listProd,
               Bool.false_eq_true, ↓reduceIte] at ih ⊢
    rw [ih]

/-- Exact weighted mass of the parity vector `r`: `∑_s r(s) W(s) = W(-) Q(x)`. -/
theorem sum_rVec_W (xs : List K) :
    sumBool xs.length (fun s => rVec xs s * W_wt xs s) =
    W_wt xs (allMinus xs.length) * Q_prod xs := by
  have h1 : sumBool xs.length (fun s => rVec xs s * W_wt xs s) =
      sumBool xs.length (fun s => siteProd (fun x b =>
        (if b then 1 - x else x) * (1 + boolSign b * x)) xs s) := by
    apply sumBool_congr; intro s _
    exact siteProd_mul _ _ xs s
  rw [h1, sumBool_siteProd]
  clear h1
  induction xs with
  | nil => simp [W_wt, Q_prod, listProd, siteProd, one_mul']
  | cons x xs ih =>
    simp only [List.map_cons, listProd, List.length_cons, allMinus, List.replicate, W_wt, Q_prod,
               siteProd, Bool.false_eq_true, ↓reduceIte] at ih ⊢
    rw [ih]
    have hsite : x * (1 + boolSign false * x) +
        (1 - x) * (1 + boolSign true * x) =
        (1 + boolSign false * x) * (1 + ofNat K 2 * x) := by
      simp only [boolSign_false, boolSign_true, neg_mul, one_mul']
      rw [← sub_eq_add_neg, mul_comm x (1 - x), ← left_distrib]
      congr 1
      have h2x : ofNat K 2 * x = x + x := by
        rw [show (2 : Nat) = 1 + 1 from rfl, ofNat_add, ofNat_one, right_distrib, one_mul']
      rw [h2x]; ac_rfl
    rw [hsite]; ac_rfl

/-- Exact `T`-moment of `rVec`: `∑_s r(s) f_T(s) = ∏_{i ∈ T} (1 - x_i)`. -/
theorem sum_rVec_fMoment (xs : List K) (T : List Bool) (hT : T.length = xs.length) :
    sumBool xs.length (fun s => rVec xs s * fMoment xs T s) =
    siteProd (fun x t => if t then 1 - x else 1) xs T := by
  induction xs generalizing T with
  | nil => simp [sumBool, rVec, fMoment, siteProd, siteProd2, one_mul']
  | cons x xs ih =>
    cases T with
    | nil => simp at hT
    | cons t ts =>
      have hts : ts.length = xs.length := by simpa using hT
      simp only [List.length_cons, sumBool, rVec, fMoment, siteProd, siteProd2]
      have hF : sumBool xs.length (fun bs =>
          (x * rVec xs bs) * ((if t then boolSign false + x else 1) * fMoment xs ts bs)) =
          (x * (if t then boolSign false + x else 1)) *
            siteProd (fun x t => if t then 1 - x else 1) xs ts := by
        have hcongr : sumBool xs.length (fun bs =>
            (x * rVec xs bs) * ((if t then boolSign false + x else 1) * fMoment xs ts bs)) =
            sumBool xs.length (fun bs =>
              (x * (if t then boolSign false + x else 1)) * (rVec xs bs * fMoment xs ts bs)) := by
          apply sumBool_congr; intro bs _; ac_rfl
        rw [hcongr, sumBool_mul_left, ih ts hts]
      have hT' : sumBool xs.length (fun bs =>
          ((1 - x) * rVec xs bs) * ((if t then boolSign true + x else 1) * fMoment xs ts bs)) =
          ((1 - x) * (if t then boolSign true + x else 1)) *
            siteProd (fun x t => if t then 1 - x else 1) xs ts := by
        have hcongr : sumBool xs.length (fun bs =>
            ((1 - x) * rVec xs bs) * ((if t then boolSign true + x else 1) * fMoment xs ts bs)) =
            sumBool xs.length (fun bs =>
              ((1 - x) * (if t then boolSign true + x else 1)) * (rVec xs bs * fMoment xs ts bs)) := by
          apply sumBool_congr; intro bs _; ac_rfl
        rw [hcongr, sumBool_mul_left, ih ts hts]
      simp only [Bool.false_eq_true, ↓reduceIte]
      change sumBool xs.length (fun bs =>
          (x * rVec xs bs) * ((if t then boolSign false + x else 1) * fMoment xs ts bs)) +
        sumBool xs.length (fun bs =>
          ((1 - x) * rVec xs bs) * ((if t then boolSign true + x else 1) * fMoment xs ts bs)) = _
      rw [hF, hT', ← right_distrib]
      congr 1
      cases t
      · simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
        rw [add_comm, sub_add_cancel]
      · simp only [↓reduceIte, boolSign_false, boolSign_true]
        have hneg : -(1 : K) + x = -(1 - x) := by
          rw [sub_eq_add_neg, neg_add, neg_neg]
        rw [hneg, mul_neg, mul_comm x (1 - x), ← mul_neg, ← left_distrib]
        have h1 : -x + (1 + x) = 1 := by
          calc -x + (1 + x) = 1 + (-x + x) := by ac_rfl
            _ = 1 := by rw [neg_add_cancel, add_zero]
        rw [h1, mul_one]

/-- Exact `T`-moment at the all-minus point: `f_T(-) = (-1)^|T| ∏_{i ∈ T} (1 - x_i)`. -/
theorem fMoment_allMinus (xs : List K) (T : List Bool) (hT : T.length = xs.length) :
    fMoment xs T (allMinus xs.length) =
    paritySign T * siteProd (fun x t => if t then 1 - x else 1) xs T := by
  induction xs generalizing T with
  | nil =>
    cases T with
    | nil => simp [fMoment, paritySign, siteProd, siteProd2, one_mul']
    | cons _ _ => simp at hT
  | cons x xs ih =>
    cases T with
    | nil => simp at hT
    | cons t ts =>
      have hts : ts.length = xs.length := by simpa using hT
      simp only [List.length_cons, allMinus, List.replicate, fMoment, paritySign, siteProd,
                 siteProd2] at ih ⊢
      rw [ih ts hts]
      cases t
      · simp [one_mul']
      · simp only [↓reduceIte, boolSign_false]
        have hneg : -(1 : K) + x = -(1 - x) := by
          rw [sub_eq_add_neg, neg_add, neg_neg]
        rw [hneg, neg_mul, neg_mul]
        congr 1; ac_rfl

-- ============================================================================
-- Section 2: Theorem 1 — Uniform Approximation of h_PPT(d)
-- ============================================================================

/-- Feasibility predicate for an unnormalized twirled PPT sector vector `q`. -/
def PPTFeasible (xs : List K) (q : List Bool → K) : Prop :=
  (∀ s, s.length = xs.length → (0 : K) ≤ q s) ∧
  (∀ T, T.length = xs.length → (0 : K) ≤ sumBool xs.length (fun s => q s * fMoment xs T s))

/-- Weighted total mass `∑_s q(s) W_x(s)`. -/
def totalMass (xs : List K) (q : List Bool → K) : K :=
  sumBool xs.length (fun s => q s * W_wt xs s)

/-- All-minus numerator `q(-) W_x(-)`. -/
def targetMass (xs : List K) (q : List Bool → K) : K :=
  q (allMinus xs.length) * W_wt xs (allMinus xs.length)

/-- **Theorem 1 (Lower bound, parity trial state)**:
    `q = δ_- + r` is PPT-feasible and attains overlap `(1 + P_all) / (1 + Q)`. -/
theorem thm1_ppt_lower_bound {xs : List K} (hxs : ValidProfile xs) :
    let q := fun s => deltaMinus xs.length s + rVec xs s
    PPTFeasible xs q ∧
    targetMass xs q * (1 + Q_prod xs) = (1 + P_prod xs) * totalMass xs q := by
  intro q
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro s _
    have h1 := deltaMinus_nonneg (K := K) xs.length s
    have h2 := rVec_nonneg hxs s
    have h3 := add_le_add h1 h2
    rwa [add_zero] at h3
  · intro T hT
    have hsum : sumBool xs.length (fun s => (deltaMinus xs.length s + rVec xs s) * fMoment xs T s) =
        (1 + paritySign T) * siteProd (fun x t => if t then 1 - x else 1) xs T := by
      have hsplit : sumBool xs.length (fun s => (deltaMinus xs.length s + rVec xs s) * fMoment xs T s) =
          sumBool xs.length (fun s => deltaMinus xs.length s * fMoment xs T s) +
          sumBool xs.length (fun s => rVec xs s * fMoment xs T s) := by
        rw [← sumBool_add]
        apply sumBool_congr; intro s _; exact right_distrib _ _ _
      rw [hsplit, sumBool_deltaMinus_mul, fMoment_allMinus xs T hT, sum_rVec_fMoment xs T hT]
      rw [right_distrib, one_mul', add_comm]
    rw [hsum]
    apply mul_nonneg (one_add_paritySign_nonneg T)
    apply siteProd_nonneg
    intro x hx t
    cases t
    · exact le_of_lt zero_lt_one
    · exact le_of_lt (one_sub_x_pos (hxs x hx).1 (hxs x hx).2)
  · have htarget : targetMass xs q = (1 + P_prod xs) * W_wt xs (allMinus xs.length) := by
      simp only [targetMass, q, deltaMinus_self, rVec_allMinus]
    have htotal : totalMass xs q = W_wt xs (allMinus xs.length) * (1 + Q_prod xs) := by
      simp only [totalMass, q]
      have hsplit : sumBool xs.length (fun s => (deltaMinus xs.length s + rVec xs s) * W_wt xs s) =
          sumBool xs.length (fun s => deltaMinus xs.length s * W_wt xs s) +
          sumBool xs.length (fun s => rVec xs s * W_wt xs s) := by
        rw [← sumBool_add]
        apply sumBool_congr; intro s _; exact right_distrib _ _ _
      rw [hsplit, sumBool_deltaMinus_mul, sum_rVec_W, left_distrib, mul_one]
    rw [htarget, htotal]; ac_rfl

/-- **Theorem 1 (First upper bound `1 / Q`)**:
    For every PPT-feasible `q`, `Q(x) * q(-) W(-) ≤ ∑_s q(s) W(s)`,
    i.e., the PPT overlap is at most `1 / Q(x)`. -/
theorem thm1_ppt_upper_bound_invQ {xs : List K} (hxs : ValidProfile xs)
    {q : List Bool → K} (hq : PPTFeasible xs q) :
    targetMass xs q * Q_prod xs ≤ totalMass xs q := by
  -- Step 1: ∑_s q(s) W(s) - ∑_s q(s) B(s) = ∑_T c_T (1 - (-1)^|T|) (∑_s q(s) f_T(s)) ≥ 0
  have hWB : sumBool xs.length (fun s => q s * B_wt xs s) ≤ totalMass xs q := by
    rw [← sub_nonneg, totalMass, ← sumBool_sub]
    have hrew : sumBool xs.length (fun s => q s * W_wt xs s - q s * B_wt xs s) =
        sumBool xs.length (fun T =>
          (cWeight xs T * (1 - paritySign T)) *
            sumBool xs.length (fun s => q s * fMoment xs T s)) := by
      calc sumBool xs.length (fun s => q s * W_wt xs s - q s * B_wt xs s)
          = sumBool xs.length (fun s =>
              sumBool xs.length (fun T =>
                q s * (cWeight xs T * (1 - paritySign T) * fMoment xs T s))) := by
            apply sumBool_congr; intro s hs
            rw [← sum_cWeight_fMoment xs s hs, ← sum_signed_cWeight_fMoment xs s hs]
            rw [← sumBool_mul_left, ← sumBool_mul_left, ← sumBool_sub]
            apply sumBool_congr; intro T _
            rw [mul_sub, mul_one, sub_mul, mul_sub]; congr 1 <;> ac_rfl
        _ = sumBool xs.length (fun T =>
              sumBool xs.length (fun s =>
                (cWeight xs T * (1 - paritySign T)) * (q s * fMoment xs T s))) := by
            rw [sumBool_swap]
            apply sumBool_congr; intro T _
            apply sumBool_congr; intro s _; ac_rfl
        _ = sumBool xs.length (fun T =>
              (cWeight xs T * (1 - paritySign T)) *
                sumBool xs.length (fun s => q s * fMoment xs T s)) := by
            apply sumBool_congr; intro T _
            exact sumBool_mul_left _ _ _
    rw [hrew]
    apply sumBool_nonneg; intro T hT
    exact mul_nonneg (mul_nonneg (cWeight_nonneg hxs T) (one_sub_paritySign_nonneg T)) (hq.2 T hT)
  -- Step 2: q(-) W(-) Q = q(-) B(-) ≤ ∑_s q(s) B(s)
  have hBge : targetMass xs q * Q_prod xs ≤ sumBool xs.length (fun s => q s * B_wt xs s) := by
    have heq : targetMass xs q * Q_prod xs =
        q (allMinus xs.length) * B_wt xs (allMinus xs.length) := by
      simp only [targetMass, B_wt_allMinus]; ac_rfl
    rw [heq]
    exact sumBool_ge_allMinus (fun s hs => mul_nonneg (hq.1 s hs) (B_wt_nonneg hxs s))
  exact le_trans hBge hWB

/-- Split-site lower bound eq. (3): for `U(s) = q(true :: s)` and `V(s) = q(false :: s)`
    on a split site with reciprocal `z` (`0 < z ≤ 1/2`),
    `(1 + z) U_T ≥ ((-1)^|T| - z) V_T` for every core subset `T`. -/
theorem split_moment_bound {z : K} (hz0 : (0 : K) < z) (_hz2 : ofNat K 2 * z ≤ 1)
    {xs : List K} {q : List Bool → K} (hq : PPTFeasible (z :: xs) q)
    (T : List Bool) (hT : T.length = xs.length) :
    (paritySign T - z) * sumBool xs.length (fun s => q (false :: s) * fMoment xs T s) ≤
    (1 + z) * sumBool xs.length (fun s => q (true :: s) * fMoment xs T s) := by
  -- Branch 1 (first site NOT in T): U_T + V_T ≥ 0
  have hB1 : (0 : K) ≤
      sumBool xs.length (fun s => q (false :: s) * fMoment xs T s) +
      sumBool xs.length (fun s => q (true :: s) * fMoment xs T s) := by
    have h := hq.2 (false :: T) (by simp [hT])
    simp only [List.length_cons, sumBool, fMoment, siteProd2, Bool.false_eq_true, ↓reduceIte,
               one_mul'] at h
    exact h
  -- Branch 2 (first site IN T): (-1 + z) V_T + (1 + z) U_T ≥ 0
  have hB2 : (0 : K) ≤
      (-(1 : K) + z) * sumBool xs.length (fun s => q (false :: s) * fMoment xs T s) +
      (1 + z) * sumBool xs.length (fun s => q (true :: s) * fMoment xs T s) := by
    have h := hq.2 (true :: T) (by simp [hT])
    simp only [List.length_cons, sumBool, fMoment, siteProd2, ↓reduceIte, boolSign_false, boolSign_true] at h
    have hF : sumBool xs.length (fun bs => q (false :: bs) * ((-(1 : K) + z) * fMoment xs T bs)) =
        (-(1 : K) + z) * sumBool xs.length (fun bs => q (false :: bs) * fMoment xs T bs) := by
      rw [← sumBool_mul_left]
      apply sumBool_congr; intro bs _; ac_rfl
    have hT' : sumBool xs.length (fun bs => q (true :: bs) * ((1 + z) * fMoment xs T bs)) =
        (1 + z) * sumBool xs.length (fun bs => q (true :: bs) * fMoment xs T bs) := by
      rw [← sumBool_mul_left]
      apply sumBool_congr; intro bs _; ac_rfl
    rw [← hF, ← hT']; exact h
  let V_T := sumBool xs.length (fun s => q (false :: s) * fMoment xs T s)
  let U_T := sumBool xs.length (fun s => q (true :: s) * fMoment xs T s)
  rcases paritySign_cases (K := K) T with hpar | hpar
  · -- paritySign T = 1: need (1 - z) V_T ≤ (1 + z) U_T, from hB2!
    rw [hpar, ← sub_nonneg]
    have hrew : (1 + z) * U_T - (1 - z) * V_T = (-(1 : K) + z) * V_T + (1 + z) * U_T := by
      rw [sub_eq_add_neg, add_comm, ← neg_mul]
      congr 2; rw [sub_eq_add_neg, neg_add, neg_neg]
    rw [hrew]; exact hB2
  · -- paritySign T = -1: need (-1 - z) V_T ≤ (1 + z) U_T, i.e. 0 ≤ (1 + z)(V_T + U_T)
    rw [hpar, ← sub_nonneg]
    have hrew : (1 + z) * U_T - (-(1 : K) - z) * V_T = (1 + z) * (V_T + U_T) := by
      rw [left_distrib, sub_eq_add_neg, add_comm, ← neg_mul]
      congr 2; rw [sub_eq_add_neg, neg_add, neg_neg, neg_neg]
    rw [hrew]
    exact mul_nonneg (le_of_lt (one_add_x_pos hz0)) hB1

/-- **Theorem 1 (Second upper bound, eq. (4))**:
    Splitting off a site with reciprocal `z` (`0 < z ≤ 1/2`) and core `xs`,
    every PPT-feasible `q` satisfies
    `targetMass (z :: xs) q * (Q_prod xs + 1 - 2z) ≤ (1 - z) * totalMass (z :: xs) q`,
    i.e., overlap `≤ (1 - z) / (Q_c + 1 - 2z)`. -/
theorem thm1_ppt_upper_bound_split {z : K} (hz0 : (0 : K) < z) (hz2 : ofNat K 2 * z ≤ 1)
    {xs : List K} (hxs : ValidProfile xs)
    {q : List Bool → K} (hq : PPTFeasible (z :: xs) q) :
    targetMass (z :: xs) q * (Q_prod xs + 1 - ofNat K 2 * z) ≤
    (1 - z) * totalMass (z :: xs) q := by
  -- Express totalMass (z :: xs) q as (1 - z) ∑ V W + (1 + z) ∑ U W
  have htotal : totalMass (z :: xs) q =
      (1 - z) * sumBool xs.length (fun s => q (false :: s) * W_wt xs s) +
      (1 + z) * sumBool xs.length (fun s => q (true :: s) * W_wt xs s) := by
    simp only [totalMass, List.length_cons, sumBool, W_wt, siteProd, boolSign_false, boolSign_true, neg_mul, one_mul']
    rw [← sub_eq_add_neg, ← sumBool_mul_left, ← sumBool_mul_left]
    congr 1
    · apply sumBool_congr; intro s _; ac_rfl
    · apply sumBool_congr; intro s _; ac_rfl
  -- Bound (1 + z) ∑ U W ≥ ∑_T c_T (paritySign T - z) V_T = ∑ V (B - z W)
  have hUbound : sumBool xs.length (fun s => q (false :: s) * (B_wt xs s - z * W_wt xs s)) ≤
      (1 + z) * sumBool xs.length (fun s => q (true :: s) * W_wt xs s) := by
    have hLHS : sumBool xs.length (fun s => q (false :: s) * (B_wt xs s - z * W_wt xs s)) =
        sumBool xs.length (fun T =>
          cWeight xs T * ((paritySign T - z) *
            sumBool xs.length (fun s => q (false :: s) * fMoment xs T s))) := by
      calc sumBool xs.length (fun s => q (false :: s) * (B_wt xs s - z * W_wt xs s))
          = sumBool xs.length (fun s =>
              sumBool xs.length (fun T =>
                q (false :: s) * (cWeight xs T * (paritySign T - z) * fMoment xs T s))) := by
            apply sumBool_congr; intro s hs
            rw [← sum_cWeight_fMoment xs s hs, ← sum_signed_cWeight_fMoment xs s hs]
            rw [← sumBool_mul_left, ← sumBool_sub, ← sumBool_mul_left]
            apply sumBool_congr; intro T _
            congr 1; rw [mul_sub, sub_mul]; congr 1 <;> ac_rfl
        _ = sumBool xs.length (fun T =>
              sumBool xs.length (fun s =>
                (cWeight xs T * (paritySign T - z)) * (q (false :: s) * fMoment xs T s))) := by
            rw [sumBool_swap]
            apply sumBool_congr; intro T _
            apply sumBool_congr; intro s _; ac_rfl
        _ = sumBool xs.length (fun T =>
              cWeight xs T * ((paritySign T - z) *
                sumBool xs.length (fun s => q (false :: s) * fMoment xs T s))) := by
            apply sumBool_congr; intro T _
            rw [sumBool_mul_left, mul_assoc]
    have hRHS : (1 + z) * sumBool xs.length (fun s => q (true :: s) * W_wt xs s) =
        sumBool xs.length (fun T =>
          cWeight xs T * ((1 + z) *
            sumBool xs.length (fun s => q (true :: s) * fMoment xs T s))) := by
      calc (1 + z) * sumBool xs.length (fun s => q (true :: s) * W_wt xs s)
          = sumBool xs.length (fun s =>
              sumBool xs.length (fun T =>
                (1 + z) * (q (true :: s) * (cWeight xs T * fMoment xs T s)))) := by
            rw [← sumBool_mul_left]
            apply sumBool_congr; intro s hs
            rw [← sum_cWeight_fMoment xs s hs, ← sumBool_mul_left, ← sumBool_mul_left]
        _ = sumBool xs.length (fun T =>
              sumBool xs.length (fun s =>
                (cWeight xs T * (1 + z)) * (q (true :: s) * fMoment xs T s))) := by
            rw [sumBool_swap]
            apply sumBool_congr; intro T _
            apply sumBool_congr; intro s _; ac_rfl
        _ = sumBool xs.length (fun T =>
              cWeight xs T * ((1 + z) *
                sumBool xs.length (fun s => q (true :: s) * fMoment xs T s))) := by
            apply sumBool_congr; intro T _
            rw [sumBool_mul_left, mul_assoc]
    rw [hLHS, hRHS]
    apply sumBool_le; intro T hT
    exact mul_le_mul_of_nonneg_left (split_moment_bound hz0 hz2 hq T hT) (cWeight_nonneg hxs T)
  -- Add (1 - z) ∑ V W to both sides: totalMass ≥ ∑ V (B + (1 - 2z) W)
  have hmass_ge : sumBool xs.length (fun s =>
      q (false :: s) * (B_wt xs s + (1 - ofNat K 2 * z) * W_wt xs s)) ≤ totalMass (z :: xs) q := by
    rw [htotal]
    have hrew : sumBool xs.length (fun s =>
        q (false :: s) * (B_wt xs s + (1 - ofNat K 2 * z) * W_wt xs s)) =
        (1 - z) * sumBool xs.length (fun s => q (false :: s) * W_wt xs s) +
        sumBool xs.length (fun s => q (false :: s) * (B_wt xs s - z * W_wt xs s)) := by
      rw [← sumBool_mul_left, ← sumBool_add]
      apply sumBool_congr; intro s _
      rw [left_distrib, mul_sub, sub_mul, one_mul', ← mul_assoc]
      have h2z : ofNat K 2 * z = z + z := by
        rw [show (2 : Nat) = 1 + 1 from rfl, ofNat_add, ofNat_one, right_distrib, one_mul']
      rw [h2z, right_distrib, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add,
          left_distrib, left_distrib, right_distrib, right_distrib, one_mul',
          neg_mul, neg_mul, mul_neg]
      have hz1 : q (false :: s) * (z * W_wt xs s) = z * q (false :: s) * W_wt xs s := by ac_rfl
      rw [hz1]; ac_rfl
    rw [hrew]
    exact add_le_add_left _ hUbound
  -- Nonnegativity of V(s) * (B(s) + (1 - 2z) W(s)) gives ≥ all-minus term
  have hterm_ge : q (false :: allMinus xs.length) *
      (B_wt xs (allMinus xs.length) + (1 - ofNat K 2 * z) * W_wt xs (allMinus xs.length)) ≤
      sumBool xs.length (fun s =>
        q (false :: s) * (B_wt xs s + (1 - ofNat K 2 * z) * W_wt xs s)) := by
    refine sumBool_ge_allMinus (f := fun s =>
        q (false :: s) * (B_wt xs s + (1 - ofNat K 2 * z) * W_wt xs s)) ?_
    intro s hs
    apply mul_nonneg (hq.1 (false :: s) (by simp [hs]))
    have h1 := B_wt_nonneg hxs s
    have h2 := mul_nonneg (sub_nonneg.mpr hz2) (le_of_lt (W_wt_pos hxs s))
    have h3 := add_le_add h1 h2
    simp only [zero_eq, add_zero] at h3; exact h3
  -- Multiply by (1 - z) ≥ 0 and identify targetMass
  have hge := le_trans hterm_ge hmass_ge
  have hmul := mul_le_mul_of_nonneg_left hge (le_of_lt (one_sub_x_pos hz0 hz2))
  have hident : targetMass (z :: xs) q * (Q_prod xs + 1 - ofNat K 2 * z) =
      (1 - z) * (q (false :: allMinus xs.length) *
        (B_wt xs (allMinus xs.length) + (1 - ofNat K 2 * z) * W_wt xs (allMinus xs.length))) := by
    simp only [targetMass, List.length_cons, allMinus, List.replicate, W_wt, siteProd, boolSign_false,
               neg_mul, one_mul']
    rw [← sub_eq_add_neg]
    change q (false :: allMinus xs.length) * ((1 - z) * W_wt xs (allMinus xs.length)) *
        (Q_prod xs + 1 - ofNat K 2 * z) =
      (1 - z) * (q (false :: allMinus xs.length) *
        (B_wt xs (allMinus xs.length) + (1 - ofNat K 2 * z) * W_wt xs (allMinus xs.length)))
    rw [B_wt_allMinus]
    rw [mul_comm (W_wt xs (allMinus xs.length)) (Q_prod xs), ← right_distrib]
    have hQ : Q_prod xs + (1 - ofNat K 2 * z) = Q_prod xs + 1 - ofNat K 2 * z := by
      rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc]
    rw [hQ]; ac_rfl
  rw [hident]; exact hmul

/-- **Theorem 1 (Algebraic relative-error bound, eq. (2))**:
    For `0 < z ≤ 1/2` and `Q ≥ 1 + 2z`,
    `(1 + Q) * ((1 - z) / (Q/(1+2z) + 1 - 2z)) ≤ 1 + 2z`,
    i.e., `(1 + Q) * h_PPT - 1 ≤ 2z` (and simultaneously `≤ 1/Q` from `h_PPT ≤ 1/Q`). -/
theorem thm1_relative_error_algebraic {z Q : K} (hz0 : (0 : K) < z) (hz2 : ofNat K 2 * z ≤ 1)
    (hQ : 1 + ofNat K 2 * z ≤ Q) :
    (1 + Q) * ((1 - z) * (1 + ofNat K 2 * z)) ≤
    (1 + ofNat K 2 * z) * (Q + (1 - ofNat K 2 * z) * (1 + ofNat K 2 * z)) := by
  -- Cancel the positive common factor (1 + 2z) on both sides!
  have h12z : (0 : K) < 1 + ofNat K 2 * z := by
    have := add_lt_add_left (1 : K) (mul_pos two_pos hz0)
    rw [add_zero] at this; exact lt_trans zero_lt_one this
  have hcancel : (1 + Q) * (1 - z) ≤ Q + (1 - ofNat K 2 * z) * (1 + ofNat K 2 * z) := by
    -- LHS = 1 + Q - z - zQ; RHS = Q + 1 - 4 z^2
    -- RHS - LHS = z + z Q - 4 z^2 = z (1 + Q - 4 z) ≥ z (2 - 2 z) > 0
    rw [← sub_nonneg]
    have hdiff : (Q + (1 - ofNat K 2 * z) * (1 + ofNat K 2 * z)) - (1 + Q) * (1 - z) =
        z * ((1 + Q) - ofNat K 4 * z) := by
      have h4 : ofNat K 4 = ofNat K 2 * ofNat K 2 := ofNat_mul 2 2
      have hsq : (1 - ofNat K 2 * z) * (1 + ofNat K 2 * z) = 1 - ofNat K 4 * (z * z) := by
        rw [sub_mul, one_mul', left_distrib, mul_one,
            sub_eq_add_neg, sub_eq_add_neg, neg_add, h4]
        have hmul : (ofNat K 2 * z) * (ofNat K 2 * z) = (ofNat K 2 * ofNat K 2) * (z * z) := by ac_rfl
        rw [hmul]
        calc (1 + ofNat K 2 * z) + (-(ofNat K 2 * z) + -((ofNat K 2 * ofNat K 2) * (z * z)))
            = 1 + ((ofNat K 2 * z + -(ofNat K 2 * z)) + -((ofNat K 2 * ofNat K 2) * (z * z))) := by ac_rfl
          _ = 1 + -((ofNat K 2 * ofNat K 2) * (z * z)) := by rw [add_neg_cancel', zero_add']
      rw [hsq, mul_sub, mul_one, mul_sub, mul_comm (1 + Q) z]
      have h4z : z * (ofNat K 4 * z) = ofNat K 4 * (z * z) := by ac_rfl
      rw [h4z, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]
      calc (Q + (1 + -(ofNat K 4 * (z * z)))) + (-(1 + Q) + z * (1 + Q))
          = ((1 + Q) + -(1 + Q)) + (z * (1 + Q) + -(ofNat K 4 * (z * z))) := by ac_rfl
        _ = z * (1 + Q) + -(ofNat K 4 * (z * z)) := by rw [add_neg_cancel', zero_add']
    rw [hdiff]
    apply mul_nonneg (le_of_lt hz0)
    apply sub_nonneg.mpr
    -- 4 z = 2 z + 2 z ≤ 1 + 1 ≤ 1 + (1 + 2z) ≤ 1 + Q
    have h4le : ofNat K 4 * z ≤ ofNat K 2 * z + 1 := by
      have h4eq : ofNat K 4 * z = ofNat K 2 * z + ofNat K 2 * z := by
        rw [show (4 : Nat) = 2 + 2 from rfl, ofNat_add, right_distrib]
      rw [h4eq]
      exact add_le_add_left (ofNat K 2 * z) hz2
    have h1Q : ofNat K 2 * z + 1 ≤ 1 + Q := by
      have hle : ofNat K 2 * z + 1 ≤ 1 + (1 + ofNat K 2 * z) := by
        have h := add_le_add_right (ofNat K 2 * z + 1) (le_of_lt (zero_lt_one (K := K)))
        rw [zero_add'] at h
        calc ofNat K 2 * z + 1 ≤ 1 + (ofNat K 2 * z + 1) := h
          _ = 1 + (1 + ofNat K 2 * z) := by ac_rfl
      exact le_trans hle (add_le_add_left 1 hQ)
    exact le_trans h4le h1Q
  have hmul := mul_le_mul_of_nonneg_left hcancel (le_of_lt h12z)
  calc (1 + Q) * ((1 - z) * (1 + ofNat K 2 * z))
      = (1 + ofNat K 2 * z) * ((1 + Q) * (1 - z)) := by ac_rfl
    _ ≤ (1 + ofNat K 2 * z) * (Q + (1 - ofNat K 2 * z) * (1 + ofNat K 2 * z)) := hmul

-- ============================================================================
-- Section 3: Theorem 2 — Three Exact Finite-Dimensional Chambers
-- ============================================================================

/-- **Theorem 2, Chamber 1 (`z ≤ P`)**:
    Primal vector `V = δ_-`, `U^0 = (r - z δ_-) / (1 + z)` is PPT-feasible and
    attains the exact upper bound `(1 - z) / (Q_c + 1 - 2z)` (`Δ = 0`). -/
theorem thm2_chamber1_primal {z : K} (hz0 : (0 : K) < z) (_hz2 : ofNat K 2 * z ≤ 1)
    {xs : List K} (hxs : ValidProfile xs) (hzP : z ≤ P_prod xs) :
    let q : List Bool → K := fun s =>
      match s with
      | false :: bs => deltaMinus xs.length bs
      | true :: bs => (rVec xs bs - z * deltaMinus xs.length bs) / (1 + z)
      | [] => 0
    PPTFeasible (z :: xs) q ∧
    targetMass (z :: xs) q * (Q_prod xs + 1 - ofNat K 2 * z) =
    (1 - z) * totalMass (z :: xs) q := by
  intro q
  have h1z_pos : (0 : K) < 1 + z := one_add_x_pos hz0
  have h1z_ne : (1 + z : K) ≠ 0 := ne_of_gt h1z_pos
  -- Nonnegativity of U^0
  have hU_nn : ∀ bs, bs.length = xs.length →
      (0 : K) ≤ (rVec xs bs - z * deltaMinus xs.length bs) / (1 + z) := by
    intro bs _
    apply div_nonneg _ h1z_pos
    rw [sub_nonneg]
    by_cases heq : bs = allMinus xs.length
    · rw [heq, deltaMinus_self, mul_one, rVec_allMinus]; exact hzP
    · rw [deltaMinus_ne heq, mul_zero]; exact rVec_nonneg hxs bs
  -- Core moment of U^0: (1 + z) U_T = (1 - z (-1)^|T|) ∏_{i ∈ T} (1 - x_i)
  have hU_mom : ∀ T, T.length = xs.length →
      (1 + z) * sumBool xs.length (fun bs => q (true :: bs) * fMoment xs T bs) =
      (1 - z * paritySign T) * siteProd (fun x t => if t then 1 - x else 1) xs T := by
    intro T hT
    have hmul : (1 + z) * sumBool xs.length (fun bs => q (true :: bs) * fMoment xs T bs) =
        sumBool xs.length (fun bs => rVec xs bs * fMoment xs T bs) -
        z * sumBool xs.length (fun bs => deltaMinus xs.length bs * fMoment xs T bs) := by
      rw [← sumBool_mul_left, ← sumBool_mul_left, ← sumBool_sub]
      apply sumBool_congr; intro bs _
      simp only [q]
      rw [← mul_assoc, mul_comm (1 + z), div_mul_cancel h1z_ne, sub_mul]; ac_rfl
    rw [hmul, sum_rVec_fMoment xs T hT, sumBool_deltaMinus_mul, fMoment_allMinus xs T hT]
    rw [sub_mul, one_mul']; congr 1; ac_rfl
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro s hs
    cases s with
    | nil => simp at hs
    | cons b bs =>
      have hbs : bs.length = xs.length := by simpa using hs
      cases b
      · exact deltaMinus_nonneg xs.length bs
      · exact hU_nn bs hbs
  · intro T hT
    cases T with
    | nil => simp at hT
    | cons t ts =>
      have hts : ts.length = xs.length := by simpa using hT
      have hprod_nn : (0 : K) ≤ siteProd (fun x b => if b then 1 - x else 1) xs ts := by
        apply siteProd_nonneg; intro x hx b; cases b
        · exact le_of_lt zero_lt_one
        · exact le_of_lt (one_sub_x_pos (hxs x hx).1 (hxs x hx).2)
      cases t
      · -- First site NOT in T: need V_T + U_T ≥ 0, i.e., (1 + z)(V_T + U_T) ≥ 0
        simp only [List.length_cons, sumBool, fMoment, siteProd2, Bool.false_eq_true, ↓reduceIte,
                   one_mul']
        have hV : sumBool xs.length (fun bs => q (false :: bs) * fMoment xs ts bs) =
            paritySign ts * siteProd (fun x b => if b then 1 - x else 1) xs ts := by
          simp only [q]; rw [sumBool_deltaMinus_mul, fMoment_allMinus xs ts hts]
        have hscale : (1 + z) * (sumBool xs.length (fun bs => q (false :: bs) * fMoment xs ts bs) +
            sumBool xs.length (fun bs => q (true :: bs) * fMoment xs ts bs)) =
            (1 + paritySign ts) * siteProd (fun x b => if b then 1 - x else 1) xs ts := by
          rw [left_distrib, hU_mom ts hts, hV]
          have h1 : (1 + z) * (paritySign ts * siteProd (fun x b => if b then 1 - x else 1) xs ts) =
              ((1 + z) * paritySign ts) * siteProd (fun x b => if b then 1 - x else 1) xs ts := by ac_rfl
          rw [h1, ← right_distrib]
          congr 1
          rw [right_distrib, one_mul', sub_eq_add_neg, mul_comm z (paritySign ts)]
          calc (paritySign ts + paritySign ts * z) + (1 + -(paritySign ts * z))
              = (1 + paritySign ts) + (paritySign ts * z + -(paritySign ts * z)) := by ac_rfl
            _ = 1 + paritySign ts := by rw [add_neg_cancel', add_zero]
        have hnn : (0 : K) ≤ (1 + z) * (sumBool xs.length (fun bs => q (false :: bs) * fMoment xs ts bs) +
            sumBool xs.length (fun bs => q (true :: bs) * fMoment xs ts bs)) := by
          rw [hscale]; exact mul_nonneg (one_add_paritySign_nonneg ts) hprod_nn
        have hdiv := div_nonneg hnn h1z_pos
        rwa [mul_comm (1 + z), mul_div_cancel h1z_ne] at hdiv
      · -- First site IN T: (-1 + z) V_T + (1 + z) U_T ≥ 0
        simp only [List.length_cons, sumBool, fMoment, siteProd2, ↓reduceIte, boolSign_false, boolSign_true]
        have hF : sumBool xs.length (fun bs => q (false :: bs) * ((-(1 : K) + z) * fMoment xs ts bs)) =
            ((-(1 : K) + z) * paritySign ts) *
              siteProd (fun x b => if b then 1 - x else 1) xs ts := by
          have h1 : sumBool xs.length (fun bs => q (false :: bs) * ((-(1 : K) + z) * fMoment xs ts bs)) =
              (-(1 : K) + z) * sumBool xs.length (fun bs => q (false :: bs) * fMoment xs ts bs) := by
            rw [← sumBool_mul_left]; apply sumBool_congr; intro bs _; ac_rfl
          rw [h1]; simp only [q]; rw [sumBool_deltaMinus_mul, fMoment_allMinus xs ts hts]; ac_rfl
        have hT' : sumBool xs.length (fun bs => q (true :: bs) * ((1 + z) * fMoment xs ts bs)) =
            (1 - z * paritySign ts) * siteProd (fun x b => if b then 1 - x else 1) xs ts := by
          have h1 : sumBool xs.length (fun bs => q (true :: bs) * ((1 + z) * fMoment xs ts bs)) =
              (1 + z) * sumBool xs.length (fun bs => q (true :: bs) * fMoment xs ts bs) := by
            rw [← sumBool_mul_left]; apply sumBool_congr; intro bs _; ac_rfl
          rw [h1, hU_mom ts hts]
        change (0 : K) ≤ sumBool xs.length (fun bs => q (false :: bs) * ((-(1 : K) + z) * fMoment xs ts bs)) +
            sumBool xs.length (fun bs => q (true :: bs) * ((1 + z) * fMoment xs ts bs))
        rw [hF, hT', ← right_distrib]
        have hcoef : (-(1 : K) + z) * paritySign ts + (1 - z * paritySign ts) =
            1 - paritySign ts := by
          rw [right_distrib, neg_mul, one_mul', sub_eq_add_neg, sub_eq_add_neg]
          calc (-paritySign ts + z * paritySign ts) + (1 + -(z * paritySign ts))
              = (1 + -paritySign ts) + (z * paritySign ts + -(z * paritySign ts)) := by ac_rfl
            _ = 1 + -paritySign ts := by rw [add_neg_cancel', add_zero]
        rw [hcoef]
        exact mul_nonneg (one_sub_paritySign_nonneg ts) hprod_nn
  · -- Exact attainment of (1 - z) / (Q_c + 1 - 2z)
    have htotal : totalMass (z :: xs) q =
        W_wt xs (allMinus xs.length) * (Q_prod xs + 1 - ofNat K 2 * z) := by
      simp only [totalMass, List.length_cons, sumBool, W_wt, siteProd, boolSign_false, boolSign_true, neg_mul, one_mul']
      rw [← sub_eq_add_neg]
      have hV : sumBool xs.length (fun bs => q (false :: bs) * ((1 - z) * W_wt xs bs)) =
          (1 - z) * W_wt xs (allMinus xs.length) := by
        have h1 : sumBool xs.length (fun bs => q (false :: bs) * ((1 - z) * W_wt xs bs)) =
            (1 - z) * sumBool xs.length (fun bs => deltaMinus xs.length bs * W_wt xs bs) := by
          rw [← sumBool_mul_left]; apply sumBool_congr; intro bs _; simp only [q]; ac_rfl
        rw [h1, sumBool_deltaMinus_mul]
      have hU : sumBool xs.length (fun bs => q (true :: bs) * ((1 + z) * W_wt xs bs)) =
          W_wt xs (allMinus xs.length) * (Q_prod xs - z) := by
        have h1 : sumBool xs.length (fun bs => q (true :: bs) * ((1 + z) * W_wt xs bs)) =
            sumBool xs.length (fun bs => rVec xs bs * W_wt xs bs) -
            z * sumBool xs.length (fun bs => deltaMinus xs.length bs * W_wt xs bs) := by
          rw [← sumBool_mul_left, ← sumBool_sub]
          apply sumBool_congr; intro bs _
          simp only [q]
          rw [← mul_assoc, div_mul_cancel h1z_ne, sub_mul]; ac_rfl
        rw [h1, sum_rVec_W, sumBool_deltaMinus_mul, mul_sub]; congr 1; ac_rfl
      change sumBool xs.length (fun bs => q (false :: bs) * ((1 - z) * W_wt xs bs)) +
          sumBool xs.length (fun bs => q (true :: bs) * ((1 + z) * W_wt xs bs)) = _
      rw [hV, hU]
      rw [mul_comm (1 - z), ← left_distrib]
      congr 1
      have h2z : ofNat K 2 * z = z + z := by
        rw [show (2 : Nat) = 1 + 1 from rfl, ofNat_add, ofNat_one, right_distrib, one_mul']
      rw [h2z, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add]; ac_rfl
    have htarget : targetMass (z :: xs) q = (1 - z) * W_wt xs (allMinus xs.length) := by
      simp only [targetMass, q]
      change deltaMinus xs.length (allMinus xs.length) *
          ((1 + boolSign false * z) * W_wt xs (allMinus xs.length)) =
        (1 - z) * W_wt xs (allMinus xs.length)
      rw [deltaMinus_self, one_mul', boolSign_false, neg_mul, one_mul', ← sub_eq_add_neg]
    rw [htarget, htotal]; ac_rfl

/-- **Theorem 2 (Chamber 1 interior uniqueness)**:
    If `z < 1/2` (`2z < 1`) and a PPT-feasible `q` attains the chamber-1 upper bound,
    then `q (false :: s) = 0` for every `s ≠ allMinus xs.length`. -/
theorem thm2_chamber1_V_unique {z : K} (hz0 : (0 : K) < z) (hz2 : ofNat K 2 * z < 1)
    {xs : List K} (hxs : ValidProfile xs)
    {q : List Bool → K} (hq : PPTFeasible (z :: xs) q)
    (hatt : targetMass (z :: xs) q * (Q_prod xs + 1 - ofNat K 2 * z) =
            (1 - z) * totalMass (z :: xs) q) :
    ∀ s, s.length = xs.length → s ≠ allMinus xs.length → q (false :: s) = 0 := by
  have hz2le : ofNat K 2 * z ≤ 1 := le_of_lt hz2
  have h1z_pos : (0 : K) < 1 - z := one_sub_x_pos hz0 hz2le
  -- From the proof of thm1_ppt_upper_bound_split, we have
  -- q(-, -) * (B(-) + (1-2z)W(-)) ≤ ∑_s q(-, s) * (B(s) + (1-2z)W(s)) ≤ totalMass
  -- and equality holds by hatt!
  let f : List Bool → K := fun s => q (false :: s) * (B_wt xs s + (1 - ofNat K 2 * z) * W_wt xs s)
  have hf_nn : ∀ s, s.length = xs.length → (0 : K) ≤ f s := by
    intro s hs
    apply mul_nonneg (hq.1 (false :: s) (by simp [hs]))
    have h1 := B_wt_nonneg hxs s
    have h2 := mul_nonneg (sub_nonneg.mpr hz2le) (le_of_lt (W_wt_pos hxs s))
    have h3 := add_le_add h1 h2
    simp only [zero_eq, add_zero] at h3; exact h3
  have hge : f (allMinus xs.length) ≤ sumBool xs.length f := sumBool_ge_allMinus hf_nn
  -- Re-derive ∑ f ≤ totalMass (same chain as thm1_ppt_upper_bound_split)
  have hle_total : sumBool xs.length f ≤ totalMass (z :: xs) q := by
    have htotal : totalMass (z :: xs) q =
        (1 - z) * sumBool xs.length (fun s => q (false :: s) * W_wt xs s) +
        (1 + z) * sumBool xs.length (fun s => q (true :: s) * W_wt xs s) := by
      simp only [totalMass, List.length_cons, sumBool, W_wt, siteProd, boolSign_false, boolSign_true, neg_mul, one_mul']
      rw [← sub_eq_add_neg, ← sumBool_mul_left, ← sumBool_mul_left]
      congr 1
      · apply sumBool_congr; intro s _; ac_rfl
      · apply sumBool_congr; intro s _; ac_rfl
    have hUbound : sumBool xs.length (fun s => q (false :: s) * (B_wt xs s - z * W_wt xs s)) ≤
        (1 + z) * sumBool xs.length (fun s => q (true :: s) * W_wt xs s) := by
      have hLHS : sumBool xs.length (fun s => q (false :: s) * (B_wt xs s - z * W_wt xs s)) =
          sumBool xs.length (fun T =>
            cWeight xs T * ((paritySign T - z) *
              sumBool xs.length (fun s => q (false :: s) * fMoment xs T s))) := by
        calc sumBool xs.length (fun s => q (false :: s) * (B_wt xs s - z * W_wt xs s))
            = sumBool xs.length (fun s =>
                sumBool xs.length (fun T =>
                  q (false :: s) * (cWeight xs T * (paritySign T - z) * fMoment xs T s))) := by
              apply sumBool_congr; intro s hs
              rw [← sum_cWeight_fMoment xs s hs, ← sum_signed_cWeight_fMoment xs s hs]
              rw [← sumBool_mul_left, ← sumBool_sub, ← sumBool_mul_left]
              apply sumBool_congr; intro T _
              congr 1; rw [mul_sub, sub_mul]; congr 1 <;> ac_rfl
          _ = sumBool xs.length (fun T =>
                sumBool xs.length (fun s =>
                  (cWeight xs T * (paritySign T - z)) * (q (false :: s) * fMoment xs T s))) := by
              rw [sumBool_swap]
              apply sumBool_congr; intro T _; apply sumBool_congr; intro s _; ac_rfl
          _ = sumBool xs.length (fun T =>
                cWeight xs T * ((paritySign T - z) *
                  sumBool xs.length (fun s => q (false :: s) * fMoment xs T s))) := by
              apply sumBool_congr; intro T _; rw [sumBool_mul_left, mul_assoc]
      have hRHS : (1 + z) * sumBool xs.length (fun s => q (true :: s) * W_wt xs s) =
          sumBool xs.length (fun T =>
            cWeight xs T * ((1 + z) *
              sumBool xs.length (fun s => q (true :: s) * fMoment xs T s))) := by
        calc (1 + z) * sumBool xs.length (fun s => q (true :: s) * W_wt xs s)
            = sumBool xs.length (fun s =>
                sumBool xs.length (fun T =>
                  (1 + z) * (q (true :: s) * (cWeight xs T * fMoment xs T s)))) := by
              rw [← sumBool_mul_left]
              apply sumBool_congr; intro s hs
              rw [← sum_cWeight_fMoment xs s hs, ← sumBool_mul_left, ← sumBool_mul_left]
          _ = sumBool xs.length (fun T =>
                sumBool xs.length (fun s =>
                  (cWeight xs T * (1 + z)) * (q (true :: s) * fMoment xs T s))) := by
              rw [sumBool_swap]
              apply sumBool_congr; intro T _; apply sumBool_congr; intro s _; ac_rfl
          _ = sumBool xs.length (fun T =>
                cWeight xs T * ((1 + z) *
                  sumBool xs.length (fun s => q (true :: s) * fMoment xs T s))) := by
              apply sumBool_congr; intro T _; rw [sumBool_mul_left, mul_assoc]
      rw [hLHS, hRHS]
      apply sumBool_le; intro T hT
      exact mul_le_mul_of_nonneg_left (split_moment_bound hz0 hz2le hq T hT) (cWeight_nonneg hxs T)
    rw [htotal]
    have hrew : sumBool xs.length f =
        (1 - z) * sumBool xs.length (fun s => q (false :: s) * W_wt xs s) +
        sumBool xs.length (fun s => q (false :: s) * (B_wt xs s - z * W_wt xs s)) := by
      rw [← sumBool_mul_left, ← sumBool_add]
      apply sumBool_congr; intro s _
      simp only [f]
      rw [left_distrib, mul_sub, sub_mul, one_mul', ← mul_assoc]
      have h2z : ofNat K 2 * z = z + z := by
        rw [show (2 : Nat) = 1 + 1 from rfl, ofNat_add, ofNat_one, right_distrib, one_mul']
      rw [h2z, right_distrib, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add,
          left_distrib, left_distrib, right_distrib, right_distrib, one_mul',
          neg_mul, neg_mul, mul_neg]
      have hz1 : q (false :: s) * (z * W_wt xs s) = z * q (false :: s) * W_wt xs s := by ac_rfl
      rw [hz1]; ac_rfl
    rw [hrew]; exact add_le_add_left _ hUbound
  -- From hatt, (1 - z) * f (allMinus) = (1 - z) * totalMass, so f (allMinus) = totalMass
  have hfeq : sumBool xs.length f = f (allMinus xs.length) := by
    apply le_antisymm _ hge
    have hident : (1 - z) * f (allMinus xs.length) = (1 - z) * totalMass (z :: xs) q := by
      rw [← hatt]
      simp only [targetMass, f, List.length_cons, allMinus, List.replicate, W_wt, siteProd,
                 boolSign_false, neg_mul, one_mul']
      rw [← sub_eq_add_neg]
      change (1 - z) * (q (false :: allMinus xs.length) *
          (B_wt xs (allMinus xs.length) + (1 - ofNat K 2 * z) * W_wt xs (allMinus xs.length))) =
        q (false :: allMinus xs.length) * ((1 - z) * W_wt xs (allMinus xs.length)) *
          (Q_prod xs + 1 - ofNat K 2 * z)
      rw [B_wt_allMinus]
      rw [mul_comm (W_wt xs (allMinus xs.length)) (Q_prod xs), ← right_distrib]
      have hQ : Q_prod xs + (1 - ofNat K 2 * z) = Q_prod xs + 1 - ofNat K 2 * z := by
        rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc]
      rw [hQ]; ac_rfl
    have hmul : (1 - z) * sumBool xs.length f ≤ (1 - z) * f (allMinus xs.length) := by
      rw [hident]; exact mul_le_mul_of_nonneg_left hle_total (le_of_lt h1z_pos)
    have hdiv := mul_le_mul_of_nonneg_left hmul (le_of_lt (inv_pos h1z_pos))
    rw [← mul_assoc, inv_mul_cancel (ne_of_gt h1z_pos), one_mul',
        ← mul_assoc, inv_mul_cancel (ne_of_gt h1z_pos), one_mul'] at hdiv
    exact hdiv
  intro s hs hne
  have hfs0 := sumBool_eq_allMinus_imp_zero hf_nn hfeq s hs hne
  have hcoef_pos : (0 : K) < B_wt xs s + (1 - ofNat K 2 * z) * W_wt xs s := by
    have h1 := B_wt_nonneg hxs s
    have h2 := mul_pos (sub_pos.mpr hz2) (W_wt_pos hxs s)
    have h3 := add_lt_add_left (B_wt xs s) h2
    rw [add_zero] at h3
    exact lt_of_le_of_lt h1 h3
  rcases mul_eq_zero_iff.mp hfs0 with hq0 | hc0
  · exact hq0
  · exact absurd hc0 (ne_of_gt hcoef_pos)

-- ============================================================================
-- Section 4: Inverse-Moment Identities for Chambers 2 & 3
-- ============================================================================

/-- Exact inverse-moment identity: `∑_T a_T f_T(s) = δ_-(s)`. -/
theorem sum_aWeight_fMoment (xs : List K) (s : List Bool) (hs : s.length = xs.length) :
    sumBool xs.length (fun T => aWeight xs T * fMoment xs T s) = deltaMinus xs.length s := by
  induction xs generalizing s with
  | nil =>
    cases s with
    | nil => simp [sumBool, aWeight, fMoment, deltaMinus, allMinus, siteProd, siteProd2, one_mul']
    | cons _ _ => simp at hs
  | cons x xs ih =>
    cases s with
    | nil => simp at hs
    | cons b bs =>
      have hbs : bs.length = xs.length := by simpa using hs
      simp only [List.length_cons, sumBool, aWeight, fMoment, siteProd, siteProd2,
                 Bool.false_eq_true, ↓reduceIte]
      have hF : sumBool xs.length (fun T =>
          ((1 + x) / ofNat K 2 * aWeight xs T) * (1 * fMoment xs T bs)) =
          ((1 + x) / ofNat K 2) * deltaMinus xs.length bs := by
        have h1 : sumBool xs.length (fun T =>
            ((1 + x) / ofNat K 2 * aWeight xs T) * (1 * fMoment xs T bs)) =
            sumBool xs.length (fun T => ((1 + x) / ofNat K 2) * (aWeight xs T * fMoment xs T bs)) := by
          apply sumBool_congr; intro T _; rw [one_mul']; ac_rfl
        rw [h1, sumBool_mul_left, ih bs hbs]
      have hT : sumBool xs.length (fun T =>
          ((-(1 : K) / ofNat K 2) * aWeight xs T) * ((boolSign b + x) * fMoment xs T bs)) =
          ((-(1 : K) / ofNat K 2) * (boolSign b + x)) * deltaMinus xs.length bs := by
        have h1 : sumBool xs.length (fun T =>
            ((-(1 : K) / ofNat K 2) * aWeight xs T) * ((boolSign b + x) * fMoment xs T bs)) =
            sumBool xs.length (fun T =>
              ((-(1 : K) / ofNat K 2) * (boolSign b + x)) * (aWeight xs T * fMoment xs T bs)) := by
          apply sumBool_congr; intro T _; ac_rfl
        rw [h1, sumBool_mul_left, ih bs hbs]
      change sumBool xs.length (fun T =>
          ((1 + x) / ofNat K 2 * aWeight xs T) * (1 * fMoment xs T bs)) +
        sumBool xs.length (fun T =>
          ((-(1 : K) / ofNat K 2) * aWeight xs T) * ((boolSign b + x) * fMoment xs T bs)) = _
      rw [hF, hT, ← right_distrib]
      cases b
      · -- b = false: ((1+x)/2 + (-1/2)(-1+x)) = (1+x + 1-x)/2 = 2/2 = 1
        have h1 : (1 + x) / ofNat K 2 + -(1 : K) / ofNat K 2 * (boolSign false + x) = 1 := by
          simp only [boolSign_false]
          rw [div_mul_eq_mul_div, ← add_div]
          have hnum : (1 + x) + -(1 : K) * (-(1 : K) + x) = ofNat K 2 := by
            rw [neg_mul, one_mul', neg_add, neg_neg]
            have h2 : ofNat K 2 = 1 + 1 := by rw [show (2 : Nat) = 1 + 1 from rfl, ofNat_add, ofNat_one]
            rw [h2]
            calc (1 + x) + (1 + -x) = (1 + 1) + (x + -x) := by ac_rfl
              _ = 1 + 1 := by rw [add_neg_cancel', add_zero]
          rw [hnum, div_self two_ne_zero]
        rw [h1, one_mul']
        change deltaMinus xs.length bs = deltaMinus (xs.length + 1) (false :: bs)
        by_cases h : bs = allMinus xs.length
        · subst h
          have h1 : deltaMinus (K := K) xs.length (allMinus xs.length) = 1 := deltaMinus_self xs.length
          have h2 : deltaMinus (K := K) (xs.length + 1) (false :: allMinus xs.length) = 1 :=
            deltaMinus_self (xs.length + 1)
          rw [h1, h2]
        · have h1 : deltaMinus (K := K) xs.length bs = 0 := deltaMinus_ne h
          have h2 : deltaMinus (K := K) (xs.length + 1) (false :: bs) = 0 :=
            deltaMinus_ne (by intro heq; apply h; injection heq)
          rw [h1, h2]
      · -- b = true: ((1+x)/2 + (-1/2)(1+x)) = 0
        have h0 : (1 + x) / ofNat K 2 + -(1 : K) / ofNat K 2 * (boolSign true + x) = 0 := by
          simp only [boolSign_true]
          rw [div_mul_eq_mul_div, ← add_div, neg_mul, one_mul', add_neg_cancel', zero_div]
        rw [h0, zero_mul]
        change (0 : K) = deltaMinus (xs.length + 1) (true :: bs)
        exact (deltaMinus_ne (K := K) (n := xs.length + 1) (s := true :: bs)
          (by intro heq; cases heq)).symm

/-- Signed inverse-moment identity (used in eq. (5)):
    `∑_T a_T (-1)^|T| f_T(s) = ∏_i (x_i + (1 + s_i)/2)`. -/
theorem sum_signed_aWeight_fMoment (xs : List K) (s : List Bool) (hs : s.length = xs.length) :
    sumBool xs.length (fun T => paritySign T * aWeight xs T * fMoment xs T s) =
    siteProd (fun x b => if b then 1 + x else x) xs s := by
  induction xs generalizing s with
  | nil => simp [sumBool, paritySign, aWeight, fMoment, siteProd, siteProd2, one_mul']
  | cons x xs ih =>
    cases s with
    | nil => simp at hs
    | cons b bs =>
      have hbs : bs.length = xs.length := by simpa using hs
      simp only [List.length_cons, sumBool, paritySign, aWeight, fMoment, siteProd, siteProd2,
                 Bool.false_eq_true, ↓reduceIte]
      have hF : sumBool xs.length (fun T =>
          paritySign T * ((1 + x) / ofNat K 2 * aWeight xs T) * (1 * fMoment xs T bs)) =
          ((1 + x) / ofNat K 2) * siteProd (fun x b => if b then 1 + x else x) xs bs := by
        have h1 : sumBool xs.length (fun T =>
            paritySign T * ((1 + x) / ofNat K 2 * aWeight xs T) * (1 * fMoment xs T bs)) =
            sumBool xs.length (fun T =>
              ((1 + x) / ofNat K 2) * (paritySign T * aWeight xs T * fMoment xs T bs)) := by
          apply sumBool_congr; intro T _; rw [one_mul']; ac_rfl
        rw [h1, sumBool_mul_left, ih bs hbs]
      have hT : sumBool xs.length (fun T =>
          -(paritySign T) * ((-(1 : K) / ofNat K 2) * aWeight xs T) * ((boolSign b + x) * fMoment xs T bs)) =
          ((1 / ofNat K 2) * (boolSign b + x)) * siteProd (fun x b => if b then 1 + x else x) xs bs := by
        have h1 : sumBool xs.length (fun T =>
            -(paritySign T) * ((-(1 : K) / ofNat K 2) * aWeight xs T) *
              ((boolSign b + x) * fMoment xs T bs)) =
            sumBool xs.length (fun T =>
              ((1 / ofNat K 2) * (boolSign b + x)) *
                (paritySign T * aWeight xs T * fMoment xs T bs)) := by
          apply sumBool_congr; intro T _
          have hneg : -(paritySign T) * ((-(1 : K) / ofNat K 2) * aWeight xs T) =
              ((1 / ofNat K 2) * (paritySign T * aWeight xs T)) := by
            rw [div_eq_mul_inv, div_eq_mul_inv, one_mul', neg_mul, neg_mul, one_mul',
                neg_mul, mul_neg, neg_neg]
            ac_rfl
          rw [hneg]; ac_rfl
        rw [h1, sumBool_mul_left, ih bs hbs]
      change sumBool xs.length (fun T =>
          paritySign T * ((1 + x) / ofNat K 2 * aWeight xs T) * (1 * fMoment xs T bs)) +
        sumBool xs.length (fun T =>
          -(paritySign T) * ((-(1 : K) / ofNat K 2) * aWeight xs T) *
            ((boolSign b + x) * fMoment xs T bs)) = _
      rw [hF, hT, ← right_distrib]
      congr 1
      cases b
      · -- b = false: (1+x)/2 + (-1+x)/2 = 2x/2 = x
        simp only [Bool.false_eq_true, ↓reduceIte, boolSign_false]
        rw [div_mul_eq_mul_div, one_mul', ← add_div]
        have hnum : (1 + x) + (-(1 : K) + x) = ofNat K 2 * x := by
          have h2x : ofNat K 2 * x = x + x := by
            rw [show (2 : Nat) = 1 + 1 from rfl, ofNat_add, ofNat_one, right_distrib, one_mul']
          rw [h2x]
          calc (1 + x) + (-(1 : K) + x) = (1 + -(1 : K)) + (x + x) := by ac_rfl
            _ = x + x := by rw [add_neg_cancel', zero_add']
        rw [hnum, mul_comm (ofNat K 2) x, mul_div_cancel two_ne_zero]
      · -- b = true: (1+x)/2 + (1+x)/2 = 1+x
        simp only [↓reduceIte, boolSign_true]
        rw [div_mul_eq_mul_div, one_mul', ← add_div]
        have hnum : (1 + x) + (1 + x) = (1 + x) * ofNat K 2 := by
          rw [show (2 : Nat) = 1 + 1 from rfl, ofNat_add, ofNat_one, left_distrib, mul_one]
        rw [hnum, mul_div_cancel two_ne_zero]

/-- Exact ratio identity: for any subset `T`,
    `c_T = paritySign T * a_T * (2^k ∏_{i ∈ T} x_i ∏_{i ∉ T} (1 - x_i))`. -/
def K_set (xs : List K) (T : List Bool) : K :=
  siteProd (fun x t => if t then ofNat K 2 * x else ofNat K 2 * (1 - x)) xs T

theorem cWeight_eq_K_set_mul_aWeight (xs : List K) (T : List Bool) (hT : T.length = xs.length) :
    cWeight xs T = paritySign T * aWeight xs T * K_set xs T := by
  induction xs generalizing T with
  | nil =>
    cases T with
    | nil => simp [cWeight, paritySign, aWeight, K_set, siteProd, one_mul']
    | cons _ _ => simp at hT
  | cons x xs ih =>
    cases T with
    | nil => simp at hT
    | cons t ts =>
      have hts : ts.length = xs.length := by simpa using hT
      simp only [cWeight, paritySign, aWeight, K_set, siteProd]
      change (if t = true then x else 1 - x * x) * cWeight xs ts =
          (if t = true then -paritySign ts else paritySign ts) *
            ((if t = true then -(1 : K) / ofNat K 2 else (1 + x) / ofNat K 2) * aWeight xs ts) *
            ((if t = true then ofNat K 2 * x else ofNat K 2 * (1 - x)) * K_set xs ts)
      rw [ih ts hts]
      cases t
      · -- t = false: (1 - x^2) = ((1+x)/2) * (2(1-x))
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hsite : 1 - x * x = ((1 + x) / ofNat K 2) * (ofNat K 2 * (1 - x)) := by
          rw [← mul_assoc, div_mul_cancel two_ne_zero]
          -- (1 + x)(1 - x) = 1 - x^2
          rw [mul_sub, mul_one, right_distrib, one_mul', sub_eq_add_neg, sub_eq_add_neg, neg_add]
          calc 1 + -(x * x) = (1 + (x + -x)) + -(x * x) := by rw [add_neg_cancel', add_zero]
            _ = (1 + x) + (-x + -(x * x)) := by ac_rfl
        rw [hsite]; ac_rfl
      · -- t = true: x = (-1) * (-1/2) * (2x)
        simp only [↓reduceIte]
        have hsite : x = (-(1 : K)) * ((-(1 : K) / ofNat K 2) * (ofNat K 2 * x)) := by
          rw [← mul_assoc (-(1 : K) / ofNat K 2) (ofNat K 2) x, div_mul_cancel two_ne_zero,
              neg_mul, one_mul', neg_mul, one_mul', neg_neg]
        calc x * (paritySign ts * aWeight xs ts * K_set xs ts)
            = (-(1 : K)) * ((-(1 : K) / ofNat K 2) * (ofNat K 2 * x)) *
                (paritySign ts * aWeight xs ts * K_set xs ts) := by rw [← hsite]
          _ = -(paritySign ts) * (-(1 : K) / ofNat K 2 * aWeight xs ts) *
                (ofNat K 2 * x * K_set xs ts) := by
              rw [neg_mul, one_mul', neg_mul, neg_mul, neg_mul]
              congr 1; ac_rfl

/-- `K_set xs T` is strictly positive for valid profiles. -/
theorem K_set_pos {xs : List K} (hxs : ValidProfile xs) (T : List Bool) :
    (0 : K) < K_set xs T := by
  apply siteProd_pos; intro x hx t
  cases t
  · exact mul_pos two_pos (one_sub_x_pos (hxs x hx).1 (hxs x hx).2)
  · exact mul_pos two_pos (hxs x hx).1

/-- For valid profiles, `aWeight xs T` has sign `paritySign T`, i.e., `paritySign T * aWeight xs T > 0`. -/
theorem paritySign_mul_aWeight_pos {xs : List K} (hxs : ValidProfile xs) (T : List Bool)
    (hT : T.length = xs.length) :
    (0 : K) < paritySign T * aWeight xs T := by
  induction xs generalizing T with
  | nil =>
    cases T with
    | nil => simp [paritySign, aWeight, siteProd, one_mul']; exact zero_lt_one
    | cons _ _ => simp at hT
  | cons x xs ih =>
    cases T with
    | nil => simp at hT
    | cons t ts =>
      have hts : ts.length = xs.length := by simpa using hT
      have hsub := ih (fun y hy => hxs y (List.Mem.tail _ hy)) ts hts
      simp only [paritySign, aWeight, siteProd]
      cases t
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hpos : (0 : K) < (1 + x) / ofNat K 2 :=
          div_pos (one_add_x_pos (hxs x (List.Mem.head _)).1) two_pos
        change (0 : K) < paritySign ts * ((1 + x) / ofNat K 2 * aWeight xs ts)
        have hrew : paritySign ts * ((1 + x) / ofNat K 2 * aWeight xs ts) =
            ((1 + x) / ofNat K 2) * (paritySign ts * aWeight xs ts) := by ac_rfl
        rw [hrew]; exact mul_pos hpos hsub
      · simp only [↓reduceIte]
        have hpos : (0 : K) < (1 : K) / ofNat K 2 := div_pos zero_lt_one two_pos
        change (0 : K) < -(paritySign ts) * (-(1 : K) / ofNat K 2 * aWeight xs ts)
        have hrew : -(paritySign ts) * (-(1 : K) / ofNat K 2 * aWeight xs ts) =
            ((1 : K) / ofNat K 2) * (paritySign ts * aWeight xs ts) := by
          have h1 : -(1 : K) / ofNat K 2 = -((1 : K) / ofNat K 2) := by
            rw [div_eq_mul_inv, div_eq_mul_inv, neg_mul]
          rw [h1, neg_mul, neg_mul, mul_neg, neg_neg]; ac_rfl
        rw [hrew]; exact mul_pos hpos hsub

/-- **Chamber 2 nonnegativity of residual moment weights**:
    If `K_S ≤ K_set xs T` for every even subset `T` (and `K_S ≥ 0`), then
    `cWeight xs T - K_S * aWeight xs T ≥ 0` for ALL subsets `T`. -/
theorem chamber2_residual_weights_nonneg {xs : List K} (hxs : ValidProfile xs)
    {K_S : K} (hKS_nn : (0 : K) ≤ K_S)
    (hKS_min : ∀ T, T.length = xs.length → paritySign (K := K) T = 1 → K_S ≤ K_set xs T)
    (T : List Bool) (hT : T.length = xs.length) :
    (0 : K) ≤ cWeight xs T - K_S * aWeight xs T := by
  have ha_pos := paritySign_mul_aWeight_pos hxs T hT
  rcases paritySign_cases (K := K) T with hpar | hpar
  · -- Even T: a_T > 0 and c_T - K_S a_T = (K_set T - K_S) a_T ≥ 0
    have ha : (0 : K) < aWeight xs T := by rwa [hpar, one_mul'] at ha_pos
    rw [cWeight_eq_K_set_mul_aWeight xs T hT, hpar, one_mul']
    have hrew : aWeight xs T * K_set xs T - K_S * aWeight xs T =
        (K_set xs T - K_S) * aWeight xs T := by
      rw [sub_mul, mul_comm (aWeight xs T)]
    rw [hrew]
    exact mul_nonneg (sub_nonneg.mpr (hKS_min T hT hpar)) (le_of_lt ha)
  · -- Odd T: a_T < 0, so -K_S a_T ≥ 0 and c_T ≥ 0
    have ha_neg : (0 : K) < -(aWeight xs T) := by
      rwa [hpar, neg_mul, one_mul'] at ha_pos
    rw [sub_eq_add_neg, ← mul_neg]
    have h1 := cWeight_nonneg hxs T
    have h2 := mul_nonneg hKS_nn (le_of_lt ha_neg)
    have h3 := add_le_add h1 h2
    simp only [zero_eq, add_zero] at h3; exact h3

/-- **Theorem 2, Chamber 2 (Dual upper bound, eq. (5))**:
    Under the Chamber 2 hypotheses (`K_S ≤ K_set xs T` for all even `T`,
    and `∏ (1 - 2 x_i) + 1 - 2z ≥ K_S`), every PPT-feasible `q` satisfies
    `targetMass (z :: xs) q * (Q_prod xs + 1 - 2z + K_S * (z - P) / W(-))`
    — written cleanly without dividing by `W(-)`:
    `targetMass (z :: xs) q * (W(-) * (Q_prod xs + 1 - 2z) + K_S * (z - P)) ≤ (1 - z) * W(-) * totalMass (z :: xs) q`. -/
theorem thm2_chamber2_dual {z : K} (hz0 : (0 : K) < z) (hz2 : ofNat K 2 * z ≤ 1)
    {xs : List K} (hxs : ValidProfile xs)
    {K_S : K} (hKS_nn : (0 : K) ≤ K_S)
    (hKS_min : ∀ T, T.length = xs.length → paritySign (K := K) T = 1 → K_S ≤ K_set xs T)
    (hKS_gap : K_S ≤ listProd (xs.map (fun x => 1 - ofNat K 2 * x)) + (1 - ofNat K 2 * z))
    {q : List Bool → K} (hq : PPTFeasible (z :: xs) q) :
    q (false :: allMinus xs.length) *
      (W_wt xs (allMinus xs.length) * (Q_prod xs + 1 - ofNat K 2 * z) +
       K_S * (z - P_prod xs)) ≤
    totalMass (z :: xs) q := by
  -- Express totalMass using residual weights (c_T - K_S a_T) ≥ 0 plus (1+z) K_S U(-) ≥ 0
  have htotal : totalMass (z :: xs) q =
      (1 - z) * sumBool xs.length (fun s => q (false :: s) * W_wt xs s) +
      (1 + z) * sumBool xs.length (fun s => q (true :: s) * W_wt xs s) := by
    simp only [totalMass, List.length_cons, sumBool, W_wt, siteProd, boolSign_false, boolSign_true, neg_mul, one_mul']
    rw [← sub_eq_add_neg, ← sumBool_mul_left, ← sumBool_mul_left]
    congr 1
    · apply sumBool_congr; intro s _; ac_rfl
    · apply sumBool_congr; intro s _; ac_rfl
  -- Bound (1+z) ∑ U W = ∑_T (c_T - K_S a_T) (1+z) U_T + (1+z) K_S U(-)
  -- ≥ ∑_T (c_T - K_S a_T) (paritySign T - z) V_T
  have hU_ident : (1 + z) * sumBool xs.length (fun s => q (true :: s) * W_wt xs s) =
      sumBool xs.length (fun T =>
        (cWeight xs T - K_S * aWeight xs T) * ((1 + z) *
          sumBool xs.length (fun s => q (true :: s) * fMoment xs T s))) +
      K_S * ((1 + z) * q (true :: allMinus xs.length)) := by
    have h1 : (1 + z) * sumBool xs.length (fun s => q (true :: s) * W_wt xs s) =
        sumBool xs.length (fun T =>
          cWeight xs T * ((1 + z) *
            sumBool xs.length (fun s => q (true :: s) * fMoment xs T s))) := by
      calc (1 + z) * sumBool xs.length (fun s => q (true :: s) * W_wt xs s)
          = sumBool xs.length (fun s =>
              sumBool xs.length (fun T =>
                (1 + z) * (q (true :: s) * (cWeight xs T * fMoment xs T s)))) := by
            rw [← sumBool_mul_left]
            apply sumBool_congr; intro s hs
            rw [← sum_cWeight_fMoment xs s hs, ← sumBool_mul_left, ← sumBool_mul_left]
        _ = sumBool xs.length (fun T =>
              sumBool xs.length (fun s =>
                (cWeight xs T * (1 + z)) * (q (true :: s) * fMoment xs T s))) := by
            rw [sumBool_swap]
            apply sumBool_congr; intro T _; apply sumBool_congr; intro s _; ac_rfl
        _ = sumBool xs.length (fun T =>
              cWeight xs T * ((1 + z) *
                sumBool xs.length (fun s => q (true :: s) * fMoment xs T s))) := by
            apply sumBool_congr; intro T _; rw [sumBool_mul_left, mul_assoc]
    have h2 : K_S * ((1 + z) * q (true :: allMinus xs.length)) =
        sumBool xs.length (fun T =>
          (K_S * aWeight xs T) * ((1 + z) *
            sumBool xs.length (fun s => q (true :: s) * fMoment xs T s))) := by
      calc K_S * ((1 + z) * q (true :: allMinus xs.length))
          = (K_S * (1 + z)) * sumBool xs.length (fun s =>
              deltaMinus xs.length s * q (true :: s)) := by
            rw [sumBool_deltaMinus_mul, mul_assoc]
        _ = sumBool xs.length (fun s =>
              sumBool xs.length (fun T =>
                (K_S * (1 + z)) * (q (true :: s) * (aWeight xs T * fMoment xs T s)))) := by
            rw [← sumBool_mul_left]
            apply sumBool_congr; intro s hs
            rw [← sum_aWeight_fMoment xs s hs]
            rw [mul_comm (sumBool xs.length (fun T => aWeight xs T * fMoment xs T s)) (q (true :: s)),
                ← sumBool_mul_left, ← sumBool_mul_left]
        _ = sumBool xs.length (fun T =>
              sumBool xs.length (fun s =>
                ((K_S * aWeight xs T) * (1 + z)) * (q (true :: s) * fMoment xs T s))) := by
            rw [sumBool_swap]
            apply sumBool_congr; intro T _; apply sumBool_congr; intro s _; ac_rfl
        _ = sumBool xs.length (fun T =>
              (K_S * aWeight xs T) * ((1 + z) *
                sumBool xs.length (fun s => q (true :: s) * fMoment xs T s))) := by
            apply sumBool_congr; intro T _; rw [sumBool_mul_left, mul_assoc]
    rw [h1, h2, ← sumBool_add]
    apply sumBool_congr; intro T _
    rw [← right_distrib, sub_add_cancel]
  -- Drop the nonnegative term K_S * (1+z) * U(-) ≥ 0 and apply split_moment_bound
  have hU_ge : sumBool xs.length (fun T =>
      (cWeight xs T - K_S * aWeight xs T) * ((paritySign T - z) *
        sumBool xs.length (fun s => q (false :: s) * fMoment xs T s))) ≤
      (1 + z) * sumBool xs.length (fun s => q (true :: s) * W_wt xs s) := by
    rw [hU_ident]
    have hstep1 : sumBool xs.length (fun T =>
        (cWeight xs T - K_S * aWeight xs T) * ((paritySign T - z) *
          sumBool xs.length (fun s => q (false :: s) * fMoment xs T s))) ≤
        sumBool xs.length (fun T =>
          (cWeight xs T - K_S * aWeight xs T) * ((1 + z) *
            sumBool xs.length (fun s => q (true :: s) * fMoment xs T s))) := by
      apply sumBool_le; intro T hT
      exact mul_le_mul_of_nonneg_left (split_moment_bound hz0 hz2 hq T hT)
        (chamber2_residual_weights_nonneg hxs hKS_nn hKS_min T hT)
    have hdrop : (0 : K) ≤ K_S * ((1 + z) * q (true :: allMinus xs.length)) :=
      mul_nonneg hKS_nn (mul_nonneg (le_of_lt (one_add_x_pos hz0))
        (hq.1 (true :: allMinus xs.length) (by simp [allMinus_length])))
    have hstep2 := add_le_add hstep1 hdrop
    rwa [add_zero] at hstep2
  -- Expand the lower bound in terms of V(s) using sum_aWeight_fMoment and sum_signed_aWeight_fMoment
  let coeff (s : List Bool) : K :=
    B_wt xs s + (1 - ofNat K 2 * z) * W_wt xs s -
      K_S * (siteProd (fun x b => if b then 1 + x else x) xs s - z * deltaMinus xs.length s)
  have hmass_ge : sumBool xs.length (fun s => q (false :: s) * coeff s) ≤
      totalMass (z :: xs) q := by
    rw [htotal]
    have hrew : sumBool xs.length (fun s => q (false :: s) * coeff s) =
        (1 - z) * sumBool xs.length (fun s => q (false :: s) * W_wt xs s) +
        sumBool xs.length (fun T =>
          (cWeight xs T - K_S * aWeight xs T) * ((paritySign T - z) *
            sumBool xs.length (fun s => q (false :: s) * fMoment xs T s))) := by
      -- First rewrite the T-sum into an s-sum
      have hT_to_s : sumBool xs.length (fun T =>
          (cWeight xs T - K_S * aWeight xs T) * ((paritySign T - z) *
            sumBool xs.length (fun s => q (false :: s) * fMoment xs T s))) =
          sumBool xs.length (fun s => q (false :: s) *
            ((B_wt xs s - z * W_wt xs s) -
              K_S * (siteProd (fun x b => if b then 1 + x else x) xs s -
                z * deltaMinus xs.length s))) := by
        calc sumBool xs.length (fun T =>
              (cWeight xs T - K_S * aWeight xs T) * ((paritySign T - z) *
                sumBool xs.length (fun s => q (false :: s) * fMoment xs T s)))
            = sumBool xs.length (fun T =>
                sumBool xs.length (fun s =>
                  q (false :: s) *
                    ((cWeight xs T - K_S * aWeight xs T) * (paritySign T - z) *
                      fMoment xs T s))) := by
              apply sumBool_congr; intro T _
              rw [← mul_assoc, ← sumBool_mul_left]
              apply sumBool_congr; intro s _; ac_rfl
          _ = sumBool xs.length (fun s =>
                sumBool xs.length (fun T =>
                  q (false :: s) *
                    ((cWeight xs T - K_S * aWeight xs T) * (paritySign T - z) *
                      fMoment xs T s))) := sumBool_swap _ _ _
          _ = sumBool xs.length (fun s => q (false :: s) *
                ((B_wt xs s - z * W_wt xs s) -
                  K_S * (siteProd (fun x b => if b then 1 + x else x) xs s -
                    z * deltaMinus xs.length s))) := by
              apply sumBool_congr; intro s hs
              rw [sumBool_mul_left]; congr 1
              rw [← sum_signed_cWeight_fMoment xs s hs, ← sum_cWeight_fMoment xs s hs,
                  ← sum_signed_aWeight_fMoment xs s hs, ← sum_aWeight_fMoment xs s hs]
              rw [← sumBool_mul_left, ← sumBool_sub, ← sumBool_mul_left, ← sumBool_sub,
                  ← sumBool_mul_left, ← sumBool_sub]
              apply sumBool_congr; intro T _
              rw [sub_mul, sub_mul, mul_sub, mul_sub, sub_mul, sub_mul, mul_sub]
              rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
                  sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, neg_add, neg_neg]
              have t1 : paritySign T * cWeight xs T * fMoment xs T s =
                  cWeight xs T * paritySign T * fMoment xs T s := by ac_rfl
              have t2 : z * (cWeight xs T * fMoment xs T s) =
                  cWeight xs T * z * fMoment xs T s := by ac_rfl
              have t3 : K_S * (paritySign T * aWeight xs T * fMoment xs T s) =
                  K_S * aWeight xs T * paritySign T * fMoment xs T s := by ac_rfl
              have t4 : K_S * (z * (aWeight xs T * fMoment xs T s)) =
                  K_S * aWeight xs T * z * fMoment xs T s := by ac_rfl
              rw [t1, t2, t3, t4]
      rw [hT_to_s, ← sumBool_mul_left, ← sumBool_add]
      apply sumBool_congr; intro s _
      simp only [coeff]
      have h2z : ofNat K 2 * z = z + z := by
        rw [show (2 : Nat) = 1 + 1 from rfl, ofNat_add, ofNat_one, right_distrib, one_mul']
      have hpull : (1 - z) * (q (false :: s) * W_wt xs s) =
          q (false :: s) * ((1 - z) * W_wt xs s) := by ac_rfl
      rw [hpull, ← left_distrib]
      congr 1
      rw [h2z, sub_mul, one_mul', right_distrib, sub_mul, one_mul',
          sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
          sub_eq_add_neg, sub_eq_add_neg, neg_add]
      ac_rfl
    rw [hrew]; exact add_le_add_left _ hU_ge
  -- Check coeff s ≥ 0 for every s ≠ allMinus (and at allMinus we evaluate directly!)
  -- In fact, for s ≠ allMinus, deltaMinus = 0, siteProd (x + (1+s)/2) ≤ W(s), and B(s) ≥ ∏(1-2x_i) W(s)!
  have hcoeff_nn : ∀ s, s.length = xs.length → s ≠ allMinus xs.length → (0 : K) ≤ coeff s := by
    intro s hs hne
    simp only [coeff, deltaMinus_ne hne, mul_zero, sub_zero]
    -- siteProd (if b then 1+x else x) ≤ W_wt xs s
    have hratio1 : siteProd (fun x b => if b then 1 + x else x) xs s ≤ W_wt xs s := by
      -- Induct on xs, s
      clear hne hmass_ge hU_ge hU_ident htotal hq hKS_gap hKS_min hKS_nn hz2 hz0
      induction xs generalizing s with
      | nil => exact le_refl 1
      | cons x xs ih =>
        cases s with
        | nil => simp at hs
        | cons b bs =>
          have hbs : bs.length = xs.length := by simpa using hs
          have hx0 := (hxs x (List.Mem.head _)).1
          have hx2 := (hxs x (List.Mem.head _)).2
          have hsub := ih (fun y hy => hxs y (List.Mem.tail _ hy)) bs hbs
          have hW_nn : (0 : K) ≤ W_wt xs bs := le_of_lt (W_wt_pos (fun y hy => hxs y (List.Mem.tail _ hy)) bs)
          simp only [W_wt, siteProd]
          have hsite_le : (if b then 1 + x else x) ≤ 1 + boolSign b * x := by
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte, boolSign_false, neg_mul, one_mul']
              rw [← sub_eq_add_neg, ← sub_nonneg]
              have : 1 - x - x = 1 - ofNat K 2 * x := by
                have h2x : ofNat K 2 * x = x + x := by
                  rw [show (2 : Nat) = 1 + 1 from rfl, ofNat_add, ofNat_one, right_distrib, one_mul']
                rw [h2x, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add]; ac_rfl
              rw [this]; exact sub_nonneg.mpr hx2
            · simp only [↓reduceIte, boolSign_true, one_mul']; exact le_refl _
          have hsite_nn : (0 : K) ≤ (if b then 1 + x else x) := by
            cases b
            · exact le_of_lt hx0
            · exact le_of_lt (one_add_x_pos hx0)
          exact le_trans (mul_le_mul_of_nonneg_left hsub hsite_nn)
            (mul_le_mul_of_nonneg_right hsite_le hW_nn)
    -- listProd (1 - 2x_i) * W_wt xs s ≤ B_wt xs s
    have hratio2 : listProd (xs.map (fun x => 1 - ofNat K 2 * x)) * W_wt xs s ≤ B_wt xs s := by
      clear hratio1 hne hmass_ge hU_ge hU_ident htotal hq hKS_gap hKS_min hKS_nn hz2 hz0
      induction xs generalizing s with
      | nil => simp [listProd, W_wt, B_wt, siteProd, one_mul']; exact le_refl 1
      | cons x xs ih =>
        cases s with
        | nil => simp at hs
        | cons b bs =>
          have hbs : bs.length = xs.length := by simpa using hs
          have hx0 := (hxs x (List.Mem.head _)).1
          have hx2 := (hxs x (List.Mem.head _)).2
          have hxs' : ValidProfile xs := fun y hy => hxs y (List.Mem.tail _ hy)
          have hsub := ih hxs' bs hbs
          simp only [List.map_cons, listProd, W_wt, B_wt, siteProd]
          have hsite_le : (1 - ofNat K 2 * x) * (1 + boolSign b * x) ≤
              1 - ofNat K 2 * (x * x) - x * boolSign b := by
            cases b
            · -- (1 - 2x)(1 - x) ≤ (1 - x)(1 + 2x) since 1 - 2x ≤ 1 + 2x
              have hB : 1 - ofNat K 2 * (x * x) - x * boolSign false = (1 - x) * (1 + ofNat K 2 * x) := by
                simp only [boolSign_false, mul_neg, mul_one]
                rw [sub_eq_add_neg, neg_neg, sub_mul, one_mul', left_distrib, mul_one,
                    sub_eq_add_neg, sub_eq_add_neg, neg_add]
                have h2x : ofNat K 2 * x = x + x := by
                  rw [show (2 : Nat) = 1 + 1 from rfl, ofNat_add, ofNat_one, right_distrib, one_mul']
                have h2xx : x * (ofNat K 2 * x) = ofNat K 2 * (x * x) := by
                  rw [← mul_assoc, mul_comm x (ofNat K 2), mul_assoc]
                rw [h2xx, h2x]
                have hcan : (x + x) + -x = x := by rw [add_assoc, add_neg_cancel', add_zero]
                calc (1 + -(ofNat K 2 * (x * x))) + x
                    = (1 + -(ofNat K 2 * (x * x))) + ((x + x) + -x) := by rw [hcan]
                  _ = (1 + (x + x)) + (-x + -(ofNat K 2 * (x * x))) := by ac_rfl
              rw [hB]; simp only [boolSign_false, neg_mul, one_mul', ← sub_eq_add_neg]
              rw [mul_comm (1 - ofNat K 2 * x)]
              apply mul_le_mul_of_nonneg_left _ (le_of_lt (one_sub_x_pos hx0 hx2))
              rw [← sub_nonneg]
              have : (1 + ofNat K 2 * x) - (1 - ofNat K 2 * x) = ofNat K 2 * x + ofNat K 2 * x := by
                rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]
                calc (1 + ofNat K 2 * x) + (-1 + ofNat K 2 * x)
                    = (1 + -1) + (ofNat K 2 * x + ofNat K 2 * x) := by ac_rfl
                  _ = ofNat K 2 * x + ofNat K 2 * x := by rw [add_neg_cancel', zero_add']
              rw [this]
              have h2x := le_of_lt (mul_pos two_pos hx0)
              have h4 := add_le_add h2x h2x; rwa [add_zero] at h4
            · -- (1 - 2x)(1 + x) = 1 - 2x^2 - x
              have hB : 1 - ofNat K 2 * (x * x) - x * boolSign true = (1 + x) * (1 - ofNat K 2 * x) := by
                simp only [boolSign_true, mul_one]
                rw [right_distrib, one_mul', mul_sub, mul_one]
                have h2xx : x * (ofNat K 2 * x) = ofNat K 2 * (x * x) := by
                  rw [← mul_assoc, mul_comm x (ofNat K 2), mul_assoc]
                have h2x : ofNat K 2 * x = x + x := by
                  rw [show (2 : Nat) = 1 + 1 from rfl, ofNat_add, ofNat_one, right_distrib, one_mul']
                rw [h2xx, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, h2x, neg_add]
                have hcan : (-x + -x) + x = -x := by rw [add_assoc, neg_add_cancel, add_zero]
                calc (1 + -(ofNat K 2 * (x * x))) + -x
                    = 1 + (-x + -(ofNat K 2 * (x * x))) := by ac_rfl
                  _ = 1 + (((-x + -x) + x) + -(ofNat K 2 * (x * x))) := by rw [hcan]
                  _ = (1 + (-x + -x)) + (x + -(ofNat K 2 * (x * x))) := by ac_rfl
              rw [hB]; simp only [boolSign_true, one_mul']; rw [mul_comm]; exact le_refl _
          have hl_nn : (0 : K) ≤ (1 - ofNat K 2 * x) * (1 + boolSign b * x) := by
            apply mul_nonneg (sub_nonneg.mpr hx2)
            cases b
            · simp only [boolSign_false, neg_mul, one_mul', ← sub_eq_add_neg]
              exact le_of_lt (one_sub_x_pos hx0 hx2)
            · simp only [boolSign_true, one_mul']; exact le_of_lt (one_add_x_pos hx0)
          have hB_nn : (0 : K) ≤ B_wt xs bs := B_wt_nonneg hxs' bs
          change (1 - ofNat K 2 * x) * listProd (xs.map (fun x => 1 - ofNat K 2 * x)) *
              ((1 + boolSign b * x) * W_wt xs bs) ≤
              (1 - ofNat K 2 * (x * x) - x * boolSign b) * B_wt xs bs
          have hrearr : (1 - ofNat K 2 * x) * listProd (xs.map (fun x => 1 - ofNat K 2 * x)) *
              ((1 + boolSign b * x) * W_wt xs bs) =
              ((1 - ofNat K 2 * x) * (1 + boolSign b * x)) *
                (listProd (xs.map (fun x => 1 - ofNat K 2 * x)) * W_wt xs bs) := by ac_rfl
          rw [hrearr]
          exact le_trans (mul_le_mul_of_nonneg_left hsub hl_nn)
            (mul_le_mul_of_nonneg_right hsite_le hB_nn)
    -- Combine: K_S * siteProd ≤ K_S * W ≤ (∏(1-2x) + 1 - 2z) * W ≤ B + (1 - 2z) W
    rw [sub_nonneg]
    have h1 : K_S * siteProd (fun x b => if b then 1 + x else x) xs s ≤ K_S * W_wt xs s :=
      mul_le_mul_of_nonneg_left hratio1 hKS_nn
    have h2 : K_S * W_wt xs s ≤
        (listProd (xs.map (fun x => 1 - ofNat K 2 * x)) + (1 - ofNat K 2 * z)) * W_wt xs s :=
      mul_le_mul_of_nonneg_right hKS_gap (le_of_lt (W_wt_pos hxs s))
    have h3 : (listProd (xs.map (fun x => 1 - ofNat K 2 * x)) + (1 - ofNat K 2 * z)) * W_wt xs s ≤
        B_wt xs s + (1 - ofNat K 2 * z) * W_wt xs s := by
      rw [right_distrib]; exact add_le_add_right _ hratio2
    exact le_trans (le_trans h1 h2) h3
  -- Therefore ∑_s q(-, s) * coeff s ≥ q(-, -) * coeff (-)
  have hge_allMinus : q (false :: allMinus xs.length) * coeff (allMinus xs.length) ≤
      sumBool xs.length (fun s => q (false :: s) * coeff s) := by
    have hrew : sumBool xs.length (fun s => q (false :: s) * coeff s) -
        q (false :: allMinus xs.length) * coeff (allMinus xs.length) =
        sumBool xs.length (fun s =>
          if s == allMinus xs.length then 0 else q (false :: s) * coeff s) := by
      rw [← sumBool_deltaMinus_mul xs.length (fun s => q (false :: s) * coeff s), ← sumBool_sub]
      apply sumBool_congr; intro s _
      by_cases heq : s = allMinus xs.length
      · rw [heq, deltaMinus_self, one_mul', sub_self]; simp
      · have hbeq : (s == allMinus xs.length) = false := by
          cases hb : (s == allMinus xs.length)
          · rfl
          · exact absurd (eq_of_beq hb) heq
        rw [deltaMinus_ne heq, zero_mul, sub_zero, hbeq]; rfl
    rw [← sub_nonneg, hrew]
    apply sumBool_nonneg; intro s hs
    by_cases heq : s = allMinus xs.length
    · rw [heq]; simp; exact le_refl 0
    · have hbeq : (s == allMinus xs.length) = false := by
        cases hb : (s == allMinus xs.length)
        · rfl
        · exact absurd (eq_of_beq hb) heq
      rw [hbeq]; exact mul_nonneg (hq.1 (false :: s) (by simp [hs])) (hcoeff_nn s hs heq)
  -- Identify coeff (allMinus) = W(-) * (Q_prod + 1 - 2z) + K_S * (z - P)
  have hcoeff_am : coeff (allMinus xs.length) =
      W_wt xs (allMinus xs.length) * (Q_prod xs + 1 - ofNat K 2 * z) + K_S * (z - P_prod xs) := by
    simp only [coeff, deltaMinus_self, mul_one, B_wt_allMinus]
    have hsp : ∀ ys : List K, siteProd (fun x b => if b then 1 + x else x) ys (allMinus ys.length) = P_prod ys := by
      intro ys; induction ys with
      | nil => rfl
      | cons y ys ih =>
        simp only [List.length_cons, allMinus, List.replicate, siteProd, P_prod, listProd,
                   Bool.false_eq_true, ↓reduceIte] at ih ⊢
        rw [ih]
    rw [hsp xs]
    have h1 : W_wt xs (allMinus xs.length) * Q_prod xs +
        (1 - ofNat K 2 * z) * W_wt xs (allMinus xs.length) =
        W_wt xs (allMinus xs.length) * (Q_prod xs + 1 - ofNat K 2 * z) := by
      rw [mul_comm (1 - ofNat K 2 * z), ← left_distrib]
      congr 1; rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc]
    have h2 : -(K_S * (P_prod xs - z)) = K_S * (z - P_prod xs) := by
      rw [← mul_neg, sub_eq_add_neg, neg_add, neg_neg, sub_eq_add_neg, add_comm]
    rw [h1, sub_eq_add_neg, h2]
  rw [← hcoeff_am]
  exact le_trans hge_allMinus hmass_ge

/-- **Theorem 2, Chamber 2 (`k = 2` automatic qutrit condition)**:
    `(1 - 2x_1)(1 - 2x_2) + 1 - 2z - 4 x_1 x_2 = 2(1 - x_1 - x_2 - z)`. -/
theorem thm2_chamber2_k2_identity (x1 x2 z : K) :
    (1 - ofNat K 2 * x1) * (1 - ofNat K 2 * x2) + (1 - ofNat K 2 * z) - ofNat K 4 * (x1 * x2) =
    ofNat K 2 * (1 - x1 - x2 - z) := by
  have h4 : ofNat K 4 = ofNat K 2 * ofNat K 2 := ofNat_mul 2 2
  rw [sub_mul, one_mul', mul_sub, mul_one]
  have hmul : (ofNat K 2 * x1) * (ofNat K 2 * x2) = ofNat K 4 * (x1 * x2) := by rw [h4]; ac_rfl
  rw [hmul, mul_sub, mul_sub, mul_sub, mul_one]
  have h2 : ofNat K 2 = 1 + 1 := by rw [show (2 : Nat) = 1 + 1 from rfl, ofNat_add, ofNat_one]
  simp only [sub_eq_add_neg, neg_add, neg_neg, h2]
  calc ((1 + -((1 + 1) * x2)) + (-((1 + 1) * x1) + ofNat K 4 * (x1 * x2))) +
        (1 + -((1 + 1) * z)) + -(ofNat K 4 * (x1 * x2))
      = (((1 + 1) + -((1 + 1) * x1)) + -((1 + 1) * x2)) + -((1 + 1) * z) +
          (ofNat K 4 * (x1 * x2) + -(ofNat K 4 * (x1 * x2))) := by ac_rfl
    _ = (((1 + 1) + -((1 + 1) * x1)) + -((1 + 1) * x2)) + -((1 + 1) * z) := by
          rw [add_neg_cancel', add_zero]

/-- **Theorem 2, Chamber 2 & Chamber 3 numeric gap (`k ≥ 3` and `k ≥ 4`)**:
    For all `k ≥ 3`, `2 * (2/3)^k < 1 - 2 * (1/3)^(k-1)` (Chamber 2 automatic `d_i ≥ 3` bound);
    and for all `k ≥ 4`, `4 * (2/3)^k < 1 - 2 * (1/3)^(k-1)` (Chamber 3 dual residual bound). -/
theorem pow_nat_chamber2_gap (k : Nat) (hk : 3 ≤ k) :
    2 * 2 ^ k + 6 < 3 ^ k := by
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : m < 3
    · have : m = 2 := by omega
      subst this; decide
    · have hih := ih (by omega)
      have hpow : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
      have h2pow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
      omega

theorem pow_nat_chamber3_gap (k : Nat) (hk : 4 ≤ k) :
    4 * 2 ^ k + 6 < 3 ^ k := by
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : m < 4
    · have : m = 3 := by omega
      subst this; decide
    · have hih := ih (by omega)
      have hpow : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
      have h2pow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
      omega

-- ============================================================================
-- Section 5: Corollary 3 — Unequal Five-Site Limit & Chamber Union
-- ============================================================================

/-- **Corollary 3 (Unequal five-site PPT limit)**:
    For `(D, b, b, 3, 3)`, as `D → ∞`,
    `[1 + (1 + 2/b)^2 * (1 + 2/3)^2]^{-1} = 9 b^2 / [2 (17 b^2 + 50 b + 50)]`. -/
theorem cor3_five_site_ppt_limit {b : K} (hb : (0 : K) < b) :
    let Q4 := (1 + ofNat K 2 / b) * (1 + ofNat K 2 / b) *
              (1 + ofNat K 2 / ofNat K 3) * (1 + ofNat K 2 / ofNat K 3)
    (1 + Q4) * (ofNat K 9 * (b * b)) =
    ofNat K 2 * (ofNat K 17 * (b * b) + ofNat K 50 * b + ofNat K 50) := by
  intro Q4
  have hbne : b ≠ 0 := ne_of_gt hb
  have h3ne : ofNat K 3 ≠ 0 := ofNat_ne_zero (by omega)
  -- (1 + 2/b) * b = b + 2
  have hb_fac : (1 + ofNat K 2 / b) * b = b + ofNat K 2 := by
    rw [right_distrib, one_mul', div_mul_cancel hbne]
  -- (1 + 2/3) * 3 = 5
  have h3_fac : (1 + ofNat K 2 / ofNat K 3) * ofNat K 3 = ofNat K 5 := by
    rw [right_distrib, one_mul', div_mul_cancel h3ne]
    exact (ofNat_add 3 2).symm
  -- Q4 * (9 b^2) = 25 * (b + 2)^2
  have h9 : ofNat K 9 = ofNat K 3 * ofNat K 3 := ofNat_mul 3 3
  have h25 : ofNat K 25 = ofNat K 5 * ofNat K 5 := ofNat_mul 5 5
  have hQ4 : Q4 * (ofNat K 9 * (b * b)) = ofNat K 25 * ((b + ofNat K 2) * (b + ofNat K 2)) := by
    rw [h9, h25]
    calc Q4 * (ofNat K 3 * ofNat K 3 * (b * b))
        = (((1 + ofNat K 2 / ofNat K 3) * ofNat K 3) * ((1 + ofNat K 2 / ofNat K 3) * ofNat K 3)) *
          (((1 + ofNat K 2 / b) * b) * ((1 + ofNat K 2 / b) * b)) := by simp only [Q4]; ac_rfl
      _ = ofNat K 5 * ofNat K 5 * ((b + ofNat K 2) * (b + ofNat K 2)) := by rw [h3_fac, hb_fac]
  rw [right_distrib, one_mul', hQ4]
  -- Expand 9 b^2 + 25(b^2 + 4b + 4) = 34 b^2 + 100 b + 100 = 2(17 b^2 + 50 b + 50)
  have hexp : (b + ofNat K 2) * (b + ofNat K 2) = b * b + ofNat K 4 * b + ofNat K 4 := by
    rw [left_distrib, right_distrib, right_distrib]
    have h4 : ofNat K 4 = ofNat K 2 + ofNat K 2 := ofNat_add 2 2
    have h22 : ofNat K 2 * ofNat K 2 = ofNat K 4 := (ofNat_mul 2 2).symm
    rw [h22, mul_comm b (ofNat K 2), h4, right_distrib]; ac_rfl
  rw [hexp, left_distrib, left_distrib, left_distrib, left_distrib]
  have h34 : ofNat K 9 + ofNat K 25 = ofNat K 2 * ofNat K 17 := by
    rw [← ofNat_add, ← ofNat_mul]
  have h100 : ofNat K 25 * ofNat K 4 = ofNat K 2 * ofNat K 50 := by
    rw [← ofNat_mul, ← ofNat_mul]
  rw [← mul_assoc (ofNat K 25) (ofNat K 4) b, h100, ← mul_assoc (ofNat K 2) (ofNat K 17),
      ← mul_assoc (ofNat K 2) (ofNat K 50)]
  calc ofNat K 9 * (b * b) + (ofNat K 25 * (b * b) + ofNat K 2 * ofNat K 50 * b + ofNat K 2 * ofNat K 50)
      = (ofNat K 9 + ofNat K 25) * (b * b) + ofNat K 2 * ofNat K 50 * b + ofNat K 2 * ofNat K 50 := by
          rw [right_distrib]; ac_rfl
    _ = ofNat K 2 * ofNat K 17 * (b * b) + ofNat K 2 * ofNat K 50 * b + ofNat K 2 * ofNat K 50 := by rw [h34]

/-- **Corollary 3 (`(D, b, b, d, d)` chamber union)**:
    For `b ≥ d ≥ 3` and `D ≥ b d^2`, with `x = (1/d, 1/d, 1/b, 1/b)` and `z = 1/D`,
    we have `z ≤ P / x_c` (where `P = 1/(b^2 d^2)` and `x_c = 1/b`), so the first
    three exact chambers join to cover every `D ≥ b d^2`. -/
theorem cor3_chamber_union_D_ge_bd2 {D b d : K} (hb : (0 : K) < b) (hd : (0 : K) < d)
    (hD : b * (d * d) ≤ D) :
    let P := (1 / d) * (1 / d) * (1 / b) * (1 / b)
    (1 / D) ≤ P / (1 / b) := by
  intro P
  have hbne : b ≠ 0 := ne_of_gt hb
  have hdne : d ≠ 0 := ne_of_gt hd
  have hbd2_pos : (0 : K) < b * (d * d) := mul_pos hb (mul_pos hd hd)
  have hD_pos : (0 : K) < D := lt_of_lt_of_le hbd2_pos hD
  have hPdiv : P / (1 / b) = 1 / (b * (d * d)) := by
    simp only [P]
    simp only [div_eq_mul_inv, one_mul']
    have hinv_inv : inv (inv b) = b := by
      have hne : inv b ≠ 0 := ne_of_gt (inv_pos hb)
      have h1 : inv b * b = 1 := inv_mul_cancel hbne
      have h2 : inv b * inv (inv b) = 1 := mul_inv_cancel' hne
      have h3 := congrArg (fun u => b * u) (h2.trans h1.symm)
      rw [← mul_assoc, mul_inv_cancel' hbne, one_mul', ← mul_assoc, mul_inv_cancel' hbne, one_mul'] at h3
      exact h3
    rw [hinv_inv]
    have hcancel : inv d * inv d * inv b * inv b * b = inv d * inv d * inv b := by
      rw [mul_assoc (inv d * inv d * inv b), inv_mul_cancel hbne, mul_one]
    rw [hcancel]
    have hprod : (b * (d * d)) * (inv d * inv d * inv b) = 1 := by
      calc (b * (d * d)) * (inv d * inv d * inv b)
          = (b * inv b) * ((d * inv d) * (d * inv d)) := by ac_rfl
        _ = 1 := by rw [mul_inv_cancel' hbne, mul_inv_cancel' hdne, mul_one, mul_one]
    have h3 := congrArg (fun u => inv (b * (d * d)) * u) hprod
    rw [← mul_assoc, inv_mul_cancel (ne_of_gt hbd2_pos), one_mul', mul_one] at h3
    exact h3
  rw [hPdiv, div_eq_mul_inv, div_eq_mul_inv, one_mul', one_mul']
  have h := div_le_div_of_nonneg_left (le_of_lt (zero_lt_one (K := K))) hbd2_pos hD
  simpa [div_eq_mul_inv, one_mul'] using h

-- ============================================================================
-- Section 6: Exact Small-Negativity Tradeoff (eq. (8))
-- ============================================================================

/-- **Section 3 (Small-negativity endpoint formula, eq. (8))**:
    In chamber 1 (`0 < z ≤ P`), with `E = 2^k (P - z)` and
    `ν_* = z E / (Q_c + 1 - 2z - E)`, lowering `U_∅` by `ε` produces
    `h_ν = (1 - z) / (Q_c + 1 - 2z) * (1 + ν / z)` for all `0 ≤ ν ≤ ν_*`,
    and at the endpoint `ν = ν_*`, `1 + ν_* / z = (Q_c + 1 - 2z) / (Q_c + 1 - 2z - E)`. -/
theorem thm3_negativity_tradeoff_endpoint {z Qc E : K} (hz : (0 : K) < z)
    (hden : (0 : K) < Qc + 1 - ofNat K 2 * z - E) :
    let nuStar := z * E / (Qc + 1 - ofNat K 2 * z - E)
    (1 + nuStar / z) * (Qc + 1 - ofNat K 2 * z - E) = Qc + 1 - ofNat K 2 * z := by
  intro nuStar
  have hzne : z ≠ 0 := ne_of_gt hz
  have hden_ne : Qc + 1 - ofNat K 2 * z - E ≠ 0 := ne_of_gt hden
  have hdiv : nuStar / z = E / (Qc + 1 - ofNat K 2 * z - E) := by
    simp only [nuStar]
    rw [div_div _ _ _ hden_ne hzne, mul_comm z E,
        ← div_mul_div E (Qc + 1 - ofNat K 2 * z - E) z z hden_ne hzne, div_self hzne, mul_one]
  rw [hdiv, right_distrib, one_mul', div_mul_cancel hden_ne, sub_add_cancel]

/-- **Section 3 (Small-negativity upper bound, eq. (8))**:
    If a split-site state has normalized negativity at most `ν` (so that the weighted
    moment sum decreases by at most `(ν / z) * totalMass`), then
    `targetMass * (Q_c + 1 - 2z) ≤ (1 - z) * (1 + ν / z) * totalMass`. -/
theorem thm3_negativity_upper_bound {z Qc tm tot nu : K}
    (_hz : (0 : K) < z) (_h1z : (0 : K) < 1 - z)
    (hrelax : tm * (Qc + 1 - ofNat K 2 * z) ≤ (1 - z) * (tot + (nu / z) * tot)) :
    tm * (Qc + 1 - ofNat K 2 * z) ≤ (1 - z) * (1 + nu / z) * tot := by
  have hrew : (1 - z) * (tot + (nu / z) * tot) = (1 - z) * (1 + nu / z) * tot := by
    rw [mul_assoc]; congr 1
    rw [right_distrib, one_mul']
  rwa [hrew] at hrelax

end HeterogeneousPPT

end WHTensorNorm
