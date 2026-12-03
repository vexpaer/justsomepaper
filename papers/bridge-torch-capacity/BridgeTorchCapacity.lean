import Mathlib

/-!
# Universal Dual Bounds and Exact Closed-Form Formulas for the Capacity-$c$ Bridge and Torch Problem

We study the Bridge and Torch problem for $n$ people with consecutive crossing times
$\{1, 2, \dots, n\}$ and bridge capacity $c \ge 3$, resolving the open conjecture of
Thang Pang Ern and Gerard Sayson (*Journal of Integer Sequences* 29 (2026), Article 26.5.6;
arXiv:2608.05190) for every capacity $c \in \{3, 4, 5, 6, 7, 8\}$ and establishing a universal
dual lower bound and period-$2c$ block reduction for all capacities $c \ge 3$.

## Main Results
1. `universal_lower_bound`: For all $c \ge 3$, all $n \ge 3c - 2$, and every valid schedule $\sigma$
   (with unrestricted return sizes),
   $$2c \cdot \mathrm{cost}(\sigma) \ge n^2 + (c + 9)n - 17c + 18,$$
   hence $\mathrm{cost}(\sigma) \ge \lceil (n^2 + (c + 9)n - 17c + 18) / (2c) \rceil$.
2. `block_reduction`: For all $c \ge 3$ and all $n \ge 2c + 3$,
   $T_c(n) \le T_c(n - 2c) + 2n + 9 - c$.
3. `bridge_torch_c3`, `bridge_torch_c4`, `bridge_torch_c5`, `bridge_torch_c6`,
   `bridge_torch_c7`, `bridge_torch_c8`: Exact closed-form formulas
   $$T_c(n) = \left\lceil \frac{n^2 + (c + 9)n - 17c + 18}{2c} \right\rceil$$
   for all $n \ge N_0(c)$ ($N_0(3) = 7$, and $N_0(c) = 5c - 5$ for $c \in \{4, 5, 6, 7, 8\}$),
   together with the period-$2c$ recurrences $T_c(n) = T_c(n - 2c) + 2n + 9 - c$ for all
   $n \ge N_0(c) + 2c$.
-/

open Finset

namespace BridgeTorchCapacity

/-! ## Section 1: Bridge and Torch Model -/

/-- The set of people `{1, 2, ..., n}`, where person `i` has crossing time `i`. -/
def people (n : ℕ) : Finset ℕ := Finset.Icc 1 n

/-- A single valid crossing of size `1 ≤ |A| ≤ c` from the side holding the torch. -/
def ValidStep (c n : ℕ) (L : Finset ℕ) (torchLeft : Bool) (A : Finset ℕ) : Prop :=
  A.Nonempty ∧ A.card ≤ c ∧
  if torchLeft then A ⊆ L else A ⊆ people n \ L

/-- State transition after group `A` crosses with the torch. -/
def nextState (L : Finset ℕ) (torchLeft : Bool) (A : Finset ℕ) : Finset ℕ × Bool :=
  if torchLeft then (L \ A, false) else (L ∪ A, true)

/-- Validity of a sequence of moves starting from `(L, torchLeft)` and ending at `(∅, false)`. -/
def ValidFrom (c n : ℕ) : Finset ℕ → Bool → List (Finset ℕ) → Prop
  | L, b, [] => L = ∅ ∧ b = false
  | L, b, A :: rest =>
      ValidStep c n L b A ∧
      ValidFrom c n (nextState L b A).1 (nextState L b A).2 rest

/-- A valid bridge-and-torch schedule for `{1, ..., n}` with bridge capacity `c`. -/
def ValidSchedule (c n : ℕ) (σ : List (Finset ℕ)) : Prop :=
  ValidFrom c n (people n) true σ

/-- The crossing time of a move `A` is `max A` (0 if empty). -/
def moveCost (A : Finset ℕ) : ℕ := A.sup id

/-- Total crossing time of a schedule. -/
def scheduleCost (σ : List (Finset ℕ)) : ℕ :=
  (σ.map moveCost).sum

/-- The optimal crossing time `T c n` over all valid schedules. -/
noncomputable def T (c n : ℕ) : ℕ :=
  sInf { k : ℕ | ∃ σ, ValidSchedule c n σ ∧ scheduleCost σ = k }

/-- The universal ceiling bound `⌈(n^2 + (c + 9)n - 17c + 18) / (2c)⌉`. -/
def Vceil (c n : ℕ) : ℕ :=
  (n * n + (c + 9) * n + 18 + 2 * c - 1 - 17 * c) / (2 * c)

lemma moveCost_ge {A : Finset ℕ} {i : ℕ} (hi : i ∈ A) : i ≤ moveCost A :=
  Finset.le_sup (f := id) hi

lemma exists_mem_moveCost {A : Finset ℕ} (hA : A.Nonempty) :
    ∃ m ∈ A, m = moveCost A := by
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image A id hA
  refine ⟨m, hm, le_antisymm (moveCost_ge hm) ?_⟩
  exact Finset.sup_le fun x hx => hmax x hx

lemma moveCost_Icc {a b : ℕ} (hab : a ≤ b) : moveCost (Finset.Icc a b) = b := by
  apply le_antisymm
  · exact Finset.sup_le fun x hx => (Finset.mem_Icc.mp hx).2
  · exact moveCost_ge (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩)

lemma validFrom_subset {c n : ℕ} {L : Finset ℕ} {b : Bool} {σ : List (Finset ℕ)}
    (hL : L ⊆ people n) (h : ValidFrom c n L b σ) :
    ∀ A ∈ σ, A ⊆ people n := by
  induction σ generalizing L b with
  | nil => intro A hA; simp at hA
  | cons A rest ih =>
    rcases h with ⟨⟨_, _, hsub⟩, hrest⟩
    have hAsub : A ⊆ people n := by
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at hsub
        exact hsub.trans sdiff_subset
      · simp only [↓reduceIte] at hsub
        exact hsub.trans hL
    have hL' : (nextState L b A).1 ⊆ people n := by
      cases b
      · simp only [nextState, Bool.false_eq_true, ↓reduceIte]
        exact union_subset hL hAsub
      · simp only [nextState, ↓reduceIte]
        exact sdiff_subset.trans hL
    intro B hB
    rcases List.mem_cons.mp hB with rfl | hB'
    · exact hAsub
    · exact ih hL' hrest B hB'

/-! ## Section 2: Forward/Return Decomposition and Parity Balance -/

mutual
  /-- Moves at even indices `0, 2, 4, ...`. -/
  def evenMoves {α : Type*} : List α → List α
    | [] => []
    | x :: xs => x :: oddMoves xs

  /-- Moves at odd indices `1, 3, 5, ...`. -/
  def oddMoves {α : Type*} : List α → List α
    | [] => []
    | _ :: xs => evenMoves xs
end

lemma sum_map_even_add_odd {α : Type*} (f : α → ℤ) (l : List α) :
    ((evenMoves l).map f).sum + ((oddMoves l).map f).sum = (l.map f).sum := by
  induction l with
  | nil => simp [evenMoves, oddMoves]
  | cons x xs ih =>
    simp only [evenMoves, oddMoves, List.map_cons, List.sum_cons]
    linarith

lemma mem_of_mem_even_or_odd {α : Type*} {A : α} {l : List α}
    (h : A ∈ evenMoves l ∨ A ∈ oddMoves l) : A ∈ l := by
  induction l with
  | nil => simp [evenMoves, oddMoves] at h
  | cons x xs ih =>
    simp only [evenMoves, oddMoves, List.mem_cons] at h
    rcases h with (rfl | h1) | h2
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem x (ih (Or.inr h1))
    · exact List.mem_cons_of_mem x (ih (Or.inl h2))

lemma list_map_sum_le {α : Type*} (l : List α) (f g : α → ℤ)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hx := h x List.mem_cons_self
    have hxs := ih fun y hy => h y (List.mem_cons_of_mem x hy)
    linarith

lemma length_even_odd_validFrom {c n : ℕ} {L : Finset ℕ} {b : Bool} {σ : List (Finset ℕ)}
    (h : ValidFrom c n L b σ) :
    ((evenMoves σ).length : ℤ) - ((oddMoves σ).length : ℤ) = if b then 1 else 0 := by
  induction σ generalizing L b with
  | nil =>
    rcases h with ⟨_, rfl⟩
    simp [evenMoves, oddMoves]
  | cons A rest ih =>
    rcases h with ⟨_, hrest⟩
    have hrec := ih hrest
    cases b <;> simp [evenMoves, oddMoves, nextState] at hrec ⊢ <;> linarith

/-- Count of occurrences of person `i` in a list of moves. -/
def occCount (σ : List (Finset ℕ)) (i : ℕ) : ℤ :=
  (σ.map fun A => if i ∈ A then (1 : ℤ) else 0).sum

lemma occCount_validFrom {c n : ℕ} {L : Finset ℕ} {b : Bool} {σ : List (Finset ℕ)}
    (hL : L ⊆ people n) (h : ValidFrom c n L b σ) (i : ℕ) :
    (if b then occCount (evenMoves σ) i - occCount (oddMoves σ) i
          else occCount (oddMoves σ) i - occCount (evenMoves σ) i) =
    if i ∈ L then 1 else 0 := by
  induction σ generalizing L b with
  | nil =>
    rcases h with ⟨rfl, rfl⟩
    simp [evenMoves, oddMoves, occCount]
  | cons A rest ih =>
    rcases h with ⟨⟨_, _, hsub⟩, hrest⟩
    have hAsub : A ⊆ people n := by
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at hsub
        exact hsub.trans sdiff_subset
      · simp only [↓reduceIte] at hsub
        exact hsub.trans hL
    have hL' : (nextState L b A).1 ⊆ people n := by
      cases b
      · simp only [nextState, Bool.false_eq_true, ↓reduceIte]
        exact union_subset hL hAsub
      · simp only [nextState, ↓reduceIte]
        exact sdiff_subset.trans hL
    have hrec := ih hL' hrest
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, nextState, evenMoves, oddMoves,
        occCount, List.map_cons, List.sum_cons] at hsub hrec ⊢
      by_cases hiA : i ∈ A
      · have hiL : i ∉ L := (Finset.mem_sdiff.mp (hsub hiA)).2
        have hiU : i ∈ L ∪ A := Finset.mem_union_right L hiA
        simp [hiA, hiL, hiU] at hrec ⊢; linarith
      · have hiU : (i ∈ L ∪ A) ↔ (i ∈ L) := by simp [hiA]
        simp [hiA, hiU] at hrec ⊢; linarith
    · simp only [↓reduceIte, nextState, evenMoves, oddMoves,
        occCount, List.map_cons, List.sum_cons] at hsub hrec ⊢
      by_cases hiA : i ∈ A
      · have hiL : i ∈ L := hsub hiA
        have hiD : i ∉ L \ A := by simp [hiA]
        simp [hiA, hiL, hiD] at hrec ⊢; linarith
      · have hiD : (i ∈ L \ A) ↔ (i ∈ L) := by simp [hiA]
        simp [hiA, hiD] at hrec ⊢; linarith

lemma sum_move_sum_eq_sum_occCount (f : ℕ → ℤ) (P : Finset ℕ) (σ : List (Finset ℕ))
    (hσ : ∀ A ∈ σ, A ⊆ P) :
    (σ.map fun A => ∑ i ∈ A, f i).sum = ∑ i ∈ P, occCount σ i * f i := by
  induction σ with
  | nil => simp [occCount]
  | cons A rest ih =>
    have hA : A ⊆ P := hσ A List.mem_cons_self
    have hrest : ∀ B ∈ rest, B ⊆ P := fun B hB => hσ B (List.mem_cons_of_mem A hB)
    simp only [List.map_cons, List.sum_cons, ih hrest, occCount]
    have h1 : ∑ i ∈ A, f i = ∑ i ∈ P, (if i ∈ A then (1 : ℤ) else 0) * f i := by
      rw [← Finset.sum_subset hA]
      · refine Finset.sum_congr rfl fun i hi => by simp [hi]
      · intro i _ hiA; simp [hiA]
    rw [h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring

/-! ## Section 3: Universal 6-Piece Integer-Scaled Dual Weights -/

/-- Integer-scaled dual weight `dScaled c i = 2c * (y_c(i) - i)` for capacity `c ≥ 3`. -/
def dScaled (c i : ℕ) : ℤ :=
  if i = 0 then 0
  else if i ≤ 3 then -2 * (c : ℤ) * i
  else if i ≤ c then -7 * c
  else if i ≤ 2 * c - 3 then -5 * c
  else if i = 2 * c - 2 then -4 * c
  else if i ≤ 3 * c - 5 then -3 * c
  else if i ≤ 3 * c - 3 then -2 * c
  else 2 * (i : ℤ) - 8 * c + 8

lemma dScaled_ge (c i : ℕ) (hc : 3 ≤ c) (hi : 1 ≤ i) :
    -7 * (c : ℤ) ≤ dScaled c i := by
  unfold dScaled
  by_cases h0 : i = 0; · omega
  simp only [h0, ↓reduceIte]
  by_cases h1 : i ≤ 3; · simp only [h1, ↓reduceIte]; nlinarith
  simp only [h1, ↓reduceIte]
  by_cases h2 : i ≤ c; · simp only [h2, ↓reduceIte]; linarith
  simp only [h2, ↓reduceIte]
  by_cases h3 : i ≤ 2 * c - 3; · simp only [h3, ↓reduceIte]; linarith
  simp only [h3, ↓reduceIte]
  by_cases h4 : i = 2 * c - 2; · simp only [h4, ↓reduceIte]; linarith
  simp only [h4, ↓reduceIte]
  by_cases h5 : i ≤ 3 * c - 5; · simp only [h5, ↓reduceIte]; linarith
  simp only [h5, ↓reduceIte]
  by_cases h6 : i ≤ 3 * c - 3; · simp only [h6, ↓reduceIte]; linarith
  simp only [h6, ↓reduceIte]; omega

lemma yScaled_nonneg (c i : ℕ) (hc : 3 ≤ c) (hi : 1 ≤ i) :
    0 ≤ dScaled c i + 2 * (c : ℤ) * i := by
  unfold dScaled
  by_cases h0 : i = 0; · omega
  simp only [h0, ↓reduceIte]
  by_cases h1 : i ≤ 3; · simp only [h1, ↓reduceIte]; linarith
  simp only [h1, ↓reduceIte]
  by_cases h2 : i ≤ c; · simp only [h2, ↓reduceIte]; nlinarith
  simp only [h2, ↓reduceIte]
  by_cases h3 : i ≤ 2 * c - 3; · simp only [h3, ↓reduceIte]; nlinarith
  simp only [h3, ↓reduceIte]
  by_cases h4 : i = 2 * c - 2; · simp only [h4, ↓reduceIte]; nlinarith
  simp only [h4, ↓reduceIte]
  by_cases h5 : i ≤ 3 * c - 5; · simp only [h5, ↓reduceIte]; nlinarith
  simp only [h5, ↓reduceIte]
  by_cases h6 : i ≤ 3 * c - 3; · simp only [h6, ↓reduceIte]; nlinarith
  simp only [h6, ↓reduceIte]; nlinarith

lemma dScaled_step_mono (c i : ℕ) (hc : 3 ≤ c) (hi : 4 ≤ i) :
    dScaled c i ≤ dScaled c (i + 1) := by
  unfold dScaled
  have hi0 : i ≠ 0 := by omega
  have hi3 : ¬ i ≤ 3 := by omega
  have hs0 : i + 1 ≠ 0 := by omega
  have hs3 : ¬ i + 1 ≤ 3 := by omega
  simp only [hi0, hi3, hs0, hs3, ↓reduceIte]
  by_cases h2 : i ≤ c
  · simp only [h2, ↓reduceIte]
    by_cases h2' : i + 1 ≤ c
    · simp only [h2', ↓reduceIte]; linarith
    · simp only [h2', ↓reduceIte]
      by_cases h3' : i + 1 ≤ 2 * c - 3; · simp only [h3', ↓reduceIte]; linarith
      simp only [h3', ↓reduceIte]
      by_cases h4' : i + 1 = 2 * c - 2; · simp only [h4', ↓reduceIte]; linarith
      simp only [h4', ↓reduceIte]; omega
  simp only [h2, ↓reduceIte]
  have hs2 : ¬ i + 1 ≤ c := by omega
  simp only [hs2, ↓reduceIte]
  by_cases h3 : i ≤ 2 * c - 3
  · simp only [h3, ↓reduceIte]
    by_cases h3' : i + 1 ≤ 2 * c - 3; · simp only [h3', ↓reduceIte]; linarith
    simp only [h3', ↓reduceIte]
    by_cases h4' : i + 1 = 2 * c - 2; · simp only [h4', ↓reduceIte]; linarith
    omega
  simp only [h3, ↓reduceIte]
  have hs3' : ¬ i + 1 ≤ 2 * c - 3 := by omega
  simp only [hs3', ↓reduceIte]
  by_cases h4 : i = 2 * c - 2
  · have hs4 : i + 1 ≠ 2 * c - 2 := by omega
    simp only [hs4, ↓reduceIte]
    by_cases h5' : i + 1 ≤ 3 * c - 5
    · simp only [h5', ↓reduceIte]; simp only [h4, ↓reduceIte]; linarith
    simp only [h5', ↓reduceIte]
    by_cases h6' : i + 1 ≤ 3 * c - 3
    · simp only [h6', ↓reduceIte]; simp only [h4, ↓reduceIte]; linarith
    omega
  simp only [h4, ↓reduceIte]
  have hs4 : i + 1 ≠ 2 * c - 2 := by omega
  simp only [hs4, ↓reduceIte]
  by_cases h5 : i ≤ 3 * c - 5
  · simp only [h5, ↓reduceIte]
    by_cases h5' : i + 1 ≤ 3 * c - 5; · simp only [h5', ↓reduceIte]; linarith
    simp only [h5', ↓reduceIte]
    by_cases h6' : i + 1 ≤ 3 * c - 3; · simp only [h6', ↓reduceIte]; linarith
    omega
  simp only [h5, ↓reduceIte]
  have hs5 : ¬ i + 1 ≤ 3 * c - 5 := by omega
  simp only [hs5, ↓reduceIte]
  by_cases h6 : i ≤ 3 * c - 3
  · simp only [h6, ↓reduceIte]
    by_cases h6' : i + 1 ≤ 3 * c - 3; · simp only [h6', ↓reduceIte]; linarith
    simp only [h6', ↓reduceIte]; omega
  simp only [h6, ↓reduceIte]
  have hs6 : ¬ i + 1 ≤ 3 * c - 3 := by omega
  simp only [hs6, ↓reduceIte]; omega

lemma dScaled_mono (c i j : ℕ) (hc : 3 ≤ c) (hi : 4 ≤ i) (hij : i ≤ j) :
    dScaled c i ≤ dScaled c j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => exact le_rfl
  | succ k ih =>
    calc dScaled c i ≤ dScaled c (i + k) := ih (by omega)
      _ ≤ dScaled c (i + k + 1) := dScaled_step_mono c (i + k) hc (by omega)

/-- Universal return inequality (holds for all `c ≥ 3` and any non-empty return `R`). -/
lemma return_ineq (c : ℕ) (hc : 3 ≤ c) (R : Finset ℕ) (hR : R.Nonempty)
    (hpos : ∀ i ∈ R, 1 ≤ i) :
    0 ≤ 9 * (c : ℤ) * ((R.card : ℤ) - 1) + 2 * (c : ℤ) * (moveCost R : ℤ) +
        ∑ i ∈ R, dScaled c i := by
  obtain ⟨m, hm, hm_eq⟩ := exists_mem_moveCost hR
  have hsum : ∑ i ∈ R, dScaled c i = dScaled c m + ∑ i ∈ R.erase m, dScaled c i :=
    (Finset.add_sum_erase _ _ hm).symm
  have herase : ∑ i ∈ R.erase m, (-7 * (c : ℤ)) ≤ ∑ i ∈ R.erase m, dScaled c i :=
    Finset.sum_le_sum fun i hi => dScaled_ge c i hc (hpos i (Finset.mem_of_mem_erase hi))
  have hcard : (R.erase m).card = R.card - 1 := Finset.card_erase_of_mem hm
  have hcard1 : 1 ≤ R.card := Finset.Nonempty.card_pos hR
  simp only [Finset.sum_const, nsmul_eq_mul, hcard] at herase
  have hy := yScaled_nonneg c m hc (hpos m hm)
  rw [← hm_eq, hsum]
  have hcast : ((R.card - 1 : ℕ) : ℤ) = (R.card : ℤ) - 1 := by omega
  rw [hcast] at herase
  nlinarith

/-- Exact closed form for the prefix sum `∑_{i=4}^k dScaled c i`. -/
def dPrefix4 (c k : ℕ) : ℤ :=
  if k ≤ 3 then 0
  else if k ≤ c then -7 * (c : ℤ) * (k - 3)
  else if k ≤ 2 * c - 3 then -7 * (c : ℤ) * (c - 3) - 5 * c * (k - c)
  else if k = 2 * c - 2 then (-12 * (c : ℤ) + 32) * c
  else if k ≤ 3 * c - 5 then (-12 * (c : ℤ) + 32) * c - 3 * c * (k - (2 * c - 2))
  else if k ≤ 3 * c - 3 then (-15 * (c : ℤ) + 41) * c - 2 * c * (k - (3 * c - 5))
  else (-15 * (c : ℤ) + 37) * c + ((k : ℤ) - (3 * c - 2) + 1) * ((3 * c - 2 : ℤ) + k - 8 * c + 8)

lemma dPrefix4_step (c m : ℕ) (hc : 3 ≤ c) (hm : 3 ≤ m) :
    dPrefix4 c (m + 1) = dPrefix4 c m + dScaled c (m + 1) := by
  unfold dPrefix4 dScaled
  have hs0 : m + 1 ≠ 0 := by omega
  have hs3 : ¬ m + 1 ≤ 3 := by omega
  simp only [hs0, hs3, ↓reduceIte]
  by_cases h1 : m ≤ 3
  · have hm3 : m = 3 := by omega
    subst hm3
    simp only [le_refl, ↓reduceIte]
    by_cases h2 : 4 ≤ c
    · simp only [h2, ↓reduceIte]; ring
    · have hc3 : c = 3 := by omega
      subst hc3; norm_num
  simp only [h1, ↓reduceIte]
  by_cases h2 : m ≤ c
  · simp only [h2, ↓reduceIte]
    by_cases h2' : m + 1 ≤ c
    · simp only [h2', ↓reduceIte]; push_cast; ring
    · have hmc : m = c := by omega
      simp only [h2', ↓reduceIte]
      by_cases h3' : m + 1 ≤ 2 * c - 3
      · simp only [h3', ↓reduceIte]; have : (m : ℤ) = (c : ℤ) := by omega
        push_cast; nlinarith
      · have hc4 : c = 4 := by omega
        have hm4 : m = 4 := by omega
        subst hc4; subst hm4; norm_num
  simp only [h2, ↓reduceIte]
  have hs2 : ¬ m + 1 ≤ c := by omega
  simp only [hs2, ↓reduceIte]
  by_cases h3 : m ≤ 2 * c - 3
  · simp only [h3, ↓reduceIte]
    by_cases h3' : m + 1 ≤ 2 * c - 3
    · simp only [h3', ↓reduceIte]; push_cast; ring
    · have hmeq : m + 1 = 2 * c - 2 := by omega
      simp only [h3', ↓reduceIte]
      simp only [hmeq, ↓reduceIte]
      have hm_z : (m : ℤ) = 2 * (c : ℤ) - 3 := by omega
      rw [hm_z]; ring
  simp only [h3, ↓reduceIte]
  have hs3' : ¬ m + 1 ≤ 2 * c - 3 := by omega
  simp only [hs3', ↓reduceIte]
  by_cases h4 : m = 2 * c - 2
  · have hs4 : m + 1 ≠ 2 * c - 2 := by omega
    simp only [hs4, ↓reduceIte]
    simp only [h4, ↓reduceIte]
    by_cases h5' : 2 * c - 2 + 1 ≤ 3 * c - 5
    · simp only [h5', ↓reduceIte]
      have hz : ((2 * c - 2 + 1 : ℕ) : ℤ) = 2 * (c : ℤ) - 1 := by omega
      rw [hz]; ring
    · have hc3 : c = 3 := by omega
      subst hc3; norm_num
  simp only [h4, ↓reduceIte]
  have hs4 : m + 1 ≠ 2 * c - 2 := by omega
  simp only [hs4, ↓reduceIte]
  by_cases h5 : m ≤ 3 * c - 5
  · simp only [h5, ↓reduceIte]
    by_cases h5' : m + 1 ≤ 3 * c - 5
    · simp only [h5', ↓reduceIte]; push_cast; ring
    · have hmeq : m = 3 * c - 5 := by omega
      have hs6 : m + 1 ≤ 3 * c - 3 := by omega
      simp only [h5', hs6, ↓reduceIte]
      have hm_z : (m : ℤ) = 3 * (c : ℤ) - 5 := by omega
      have hs_z : ((m + 1 : ℕ) : ℤ) = 3 * (c : ℤ) - 4 := by omega
      rw [hm_z, hs_z]; ring
  simp only [h5, ↓reduceIte]
  have hs5 : ¬ m + 1 ≤ 3 * c - 5 := by omega
  simp only [hs5, ↓reduceIte]
  by_cases h6 : m ≤ 3 * c - 3
  · simp only [h6, ↓reduceIte]
    by_cases h6' : m + 1 ≤ 3 * c - 3
    · simp only [h6', ↓reduceIte]; push_cast; ring
    · have hmeq : m = 3 * c - 3 := by omega
      simp only [h6', ↓reduceIte]
      have hm_z : (m : ℤ) = 3 * (c : ℤ) - 3 := by omega
      have hs_z : ((m + 1 : ℕ) : ℤ) = 3 * (c : ℤ) - 2 := by omega
      rw [hm_z, hs_z]; ring
  simp only [h6, ↓reduceIte]
  have hs6 : ¬ m + 1 ≤ 3 * c - 3 := by omega
  simp only [hs6, ↓reduceIte]
  push_cast; ring

lemma sum_Icc4_dScaled (c k : ℕ) (hc : 3 ≤ c) :
    ∑ i ∈ Finset.Icc 4 k, dScaled c i = dPrefix4 c k := by
  induction k with
  | zero => simp [dPrefix4]
  | succ m ih =>
    by_cases hm : 3 ≤ m
    · rw [Finset.sum_Icc_succ_top (by omega : 4 ≤ m + 1), ih, dPrefix4_step c m hc hm]
    · have hempty : Finset.Icc 4 (m + 1) = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hempty, Finset.sum_empty]
      unfold dPrefix4
      have hle : m + 1 ≤ 3 := by omega
      simp [hle]

lemma sum_Icc_dScaled_eq_sub (c a b : ℕ) (hc : 3 ≤ c) (ha : 4 ≤ a) (hab : a ≤ b) :
    ∑ i ∈ Finset.Icc a b, dScaled c i = dPrefix4 c b - dPrefix4 c (a - 1) := by
  have h1 : Finset.Icc 4 b = Finset.Icc 4 (a - 1) ∪ Finset.Icc a b := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 4 (a - 1)) (Finset.Icc a b) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_Icc] at hx1 hx2; omega
  have hsum := sum_Icc4_dScaled c b hc
  rw [h1, Finset.sum_union hdisj, sum_Icc4_dScaled c (a - 1) hc] at hsum
  linarith

/-- Closed-form sum `∑_{i=1}^n dScaled c i + 9c(n - 1) = n^2 + (c + 9)n - 17c + 18` for `n ≥ 3c - 2`. -/
lemma sum_dScaled_prefix (c n : ℕ) (hc : 3 ≤ c) (hn : 3 * c - 2 ≤ n) :
    (∑ i ∈ people n, dScaled c i) + 9 * (c : ℤ) * ((n : ℤ) - 1) =
    (n : ℤ) * n + ((c : ℤ) + 9) * n - 17 * c + 18 := by
  unfold people
  have hsplit : Finset.Icc 1 n = Finset.Icc 1 3 ∪ Finset.Icc 4 n := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 3) (Finset.Icc 4 n) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_Icc] at hx1 hx2; omega
  have h123 : ∑ i ∈ Finset.Icc 1 3, dScaled c i = -12 * (c : ℤ) := by
    have hset : Finset.Icc 1 3 = {1, 2, 3} := by decide
    rw [hset]; simp [dScaled]; ring
  rw [hsplit, Finset.sum_union hdisj, h123, sum_Icc4_dScaled c n hc]
  unfold dPrefix4
  have h1 : ¬ n ≤ 3 := by omega
  have h2 : ¬ n ≤ c := by omega
  have h3 : ¬ n ≤ 2 * c - 3 := by omega
  have h4 : n ≠ 2 * c - 2 := by omega
  have h5 : ¬ n ≤ 3 * c - 5 := by omega
  have h6 : ¬ n ≤ 3 * c - 3 := by omega
  simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte]
  ring

/-! ### Proof of the Universal Local Inequality -/

/-- Upper bound for the sum of a monotone function over any subset `S ⊆ [a, m - 1]` by the top `|S|` elements. -/
lemma sum_le_sum_top_Icc {f : ℕ → ℤ} {a m : ℕ} (ha1 : 1 ≤ a) (ham : a ≤ m)
    (hf : ∀ i j, a ≤ i → i ≤ j → f i ≤ f j)
    (S : Finset ℕ) (hS : S ⊆ Finset.Icc a (m - 1)) :
    ∑ i ∈ S, f i ≤ ∑ i ∈ Finset.Icc (m - S.card) (m - 1), f i := by
  have hcard_le : S.card ≤ m - a := by
    have h1 := Finset.card_le_card hS
    rw [Nat.card_Icc] at h1
    omega
  set W := Finset.Icc (m - S.card) (m - 1) with hW_def
  have hW_card : W.card = S.card := by
    rw [hW_def, Nat.card_Icc]; omega
  have hcard_eq : (S \ W).card = (W \ S).card := by
    have h1 := Finset.card_sdiff_add_card_inter S W
    have h2 := Finset.card_sdiff_add_card_inter W S
    rw [Finset.inter_comm] at h2
    omega
  have hsplitS : ∑ i ∈ S, f i = ∑ i ∈ S \ W, f i + ∑ i ∈ S ∩ W, f i := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter S W), Finset.sdiff_union_inter]
  have hsplitW : ∑ i ∈ W, f i = ∑ i ∈ W \ S, f i + ∑ i ∈ W ∩ S, f i := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter W S), Finset.sdiff_union_inter]
  rw [hsplitS, hsplitW, Finset.inter_comm W S]
  have hle : ∑ i ∈ S \ W, f i ≤ ∑ i ∈ W \ S, f i := by
    have h1 : ∑ i ∈ S \ W, f i ≤ ∑ _i ∈ S \ W, f (m - S.card) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hiS := (Finset.mem_sdiff.mp hi).1
      have hiW := (Finset.mem_sdiff.mp hi).2
      have hiI := Finset.mem_Icc.mp (hS hiS)
      rw [hW_def, Finset.mem_Icc] at hiW
      exact hf i (m - S.card) hiI.1 (by omega)
    have h2 : ∑ _i ∈ W \ S, f (m - S.card) ≤ ∑ i ∈ W \ S, f i := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hiW := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hi).1
      exact hf (m - S.card) i (by omega) hiW.1
    simp only [Finset.sum_const, nsmul_eq_mul, hcard_eq] at h1 h2
    exact h1.trans h2
  linarith

/-- Sum of `dScaled c` over any subset of `{1, 2, 3}` of size `k` is at most `-c * k * (k + 1)`. -/
lemma sum_dScaled_small (c : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 3) :
    ∑ i ∈ S, dScaled c i ≤ -(c : ℤ) * S.card * (S.card + 1) := by
  have h1 : S ∈ (Finset.Icc 1 3).powerset := Finset.mem_powerset.mpr hS
  fin_cases h1 <;> simp [dScaled] <;> nlinarith

/-- Left branch of `window_max_ineq`: `m - 4 ≤ c - 1 - k`. -/
lemma window_max_ineq_left (c m k : ℕ) (hc : 3 ≤ c) (hm : 4 ≤ m) (hk : k ≤ 3) (hk_lt : k ≤ c - 1)
    (hcmp : m - 4 ≤ c - 1 - k) :
    -(c : ℤ) * k * (k + 1) + 9 * (c : ℤ) * (k + (m - 4)) + dPrefix4 c m ≤ 2 * (c : ℤ) * m := by
  have hcz : (3 : ℤ) ≤ c := by omega
  have hkz : (k : ℤ) = 0 ∨ (k : ℤ) = 1 ∨ (k : ℤ) = 2 ∨ (k : ℤ) = 3 := by omega
  have hmz_ge : (4 : ℤ) ≤ m := by omega
  have hmz_le : (m : ℤ) ≤ (c : ℤ) + 3 - k := by omega
  unfold dPrefix4
  have hm3 : ¬ m ≤ 3 := by omega
  simp only [hm3, ↓reduceIte]
  by_cases h2 : m ≤ c
  · simp only [h2, ↓reduceIte]; rcases hkz with hk0 | hk0 | hk0 | hk0 <;> (simp only [hk0] at *; nlinarith only [hcz])
  simp only [h2, ↓reduceIte]
  have hmc_gt : (c : ℤ) + 1 ≤ m := by omega
  by_cases h3 : m ≤ 2 * c - 3
  · simp only [h3, ↓reduceIte]; rcases hkz with hk0 | hk0 | hk0 | hk0 <;> (simp only [hk0] at *; nlinarith only [hcz, hmc_gt, hmz_le])
  simp only [h3, ↓reduceIte]
  by_cases h4 : m = 2 * c - 2
  · have hmz_eq : (m : ℤ) = 2 * (c : ℤ) - 2 := by omega
    simp only [h4, ↓reduceIte]
    have h2c : ((2 * c - 2 : ℕ) : ℤ) = 2 * (c : ℤ) - 2 := by omega
    rw [h2c]; rcases hkz with hk0 | hk0 | hk0 | hk0 <;> (simp only [hk0] at *; nlinarith only [hcz, hmz_le, hmz_eq])
  simp only [h4, ↓reduceIte]
  by_cases h5 : m ≤ 3 * c - 5
  · have hcase : c = 4 ∧ m = 7 ∧ k = 0 := by omega
    rcases hcase with ⟨rfl, rfl, rfl⟩
    simp only [h5, ↓reduceIte]; norm_num
  simp only [h5, ↓reduceIte]
  by_cases h6 : m ≤ 3 * c - 3
  · simp only [h6, ↓reduceIte]
    have hcase : (c = 3 ∧ m = 5 ∧ k = 0) ∨ (c = 3 ∧ m = 5 ∧ k = 1) ∨ (c = 3 ∧ m = 6 ∧ k = 0) := by omega
    rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> norm_num
  · omega

/-- Right branch (middle range `m ≤ 3c - 3`) of `window_max_ineq`. -/
lemma window_max_ineq_right_mid (c m k : ℕ) (hc : 3 ≤ c) (hm : 4 ≤ m) (hk : k ≤ 3)
    (hk_lt : k ≤ c - 1) (hcmp : ¬ m - 4 ≤ c - 1 - k) (hm_mid : m ≤ 3 * c - 3) :
    -(c : ℤ) * k * (k + 1) + 9 * (c : ℤ) * ((c : ℤ) - 1) +
      (dPrefix4 c m - dPrefix4 c (m - (c - 1 - k) - 1)) ≤ 2 * (c : ℤ) * m := by
  set a := m - (c - 1 - k) - 1 with ha_def
  have ha_ge : 4 ≤ a := by omega
  have ha_eq : (a : ℤ) = (m : ℤ) - (c : ℤ) + (k : ℤ) := by omega
  have hcz : (3 : ℤ) ≤ c := by omega
  have hkz : (k : ℤ) = 0 ∨ (k : ℤ) = 1 ∨ (k : ℤ) = 2 ∨ (k : ℤ) = 3 := by omega
  unfold dPrefix4
  have hm3 : ¬ m ≤ 3 := by omega
  have ha3 : ¬ a ≤ 3 := by omega
  have hm_c : ¬ m ≤ c := by omega
  simp only [hm3, ha3, hm_c, ↓reduceIte]
  by_cases hm_2c3 : m ≤ 2 * c - 3
  · simp only [hm_2c3, ↓reduceIte]
    have ha_c : a ≤ c := by omega
    simp only [ha_c, ↓reduceIte]; rw [ha_eq]
    have hmz : (m : ℤ) ≤ 2 * (c : ℤ) - 3 := by omega
    rcases hkz with hk0 | hk0 | hk0 | hk0 <;> (simp only [hk0] at *; nlinarith only [hcz, hmz])
  simp only [hm_2c3, ↓reduceIte]
  by_cases hm_2c2 : m = 2 * c - 2
  · simp only [hm_2c2, ↓reduceIte]
    have hmz : (m : ℤ) = 2 * (c : ℤ) - 2 := by omega
    have h2c : ((2 * c - 2 : ℕ) : ℤ) = 2 * (c : ℤ) - 2 := by omega
    by_cases ha_c : a ≤ c
    · simp only [ha_c, ↓reduceIte]; rw [ha_eq, hmz, h2c]
      have hkz2 : (k : ℤ) ≤ 2 := by omega
      rcases hkz with hk0 | hk0 | hk0 | hk0 <;> (simp only [hk0] at *; nlinarith only [hcz, hkz2])
    · simp only [ha_c, ↓reduceIte]
      have ha_2c3 : a ≤ 2 * c - 3 := by omega
      simp only [ha_2c3, ↓reduceIte]; rw [ha_eq, hmz, h2c]
      have hk3 : (k : ℤ) = 3 := by omega
      rw [hk3]; nlinarith only [hcz]
  simp only [hm_2c2, ↓reduceIte]
  by_cases hm_3c5 : m ≤ 3 * c - 5
  · simp only [hm_3c5, ↓reduceIte]
    have hmz1 : 2 * (c : ℤ) - 1 ≤ m := by omega
    have hmz2 : (m : ℤ) ≤ 3 * (c : ℤ) - 5 := by omega
    by_cases ha_c : a ≤ c
    · simp only [ha_c, ↓reduceIte]; rw [ha_eq]
      have ha_le : (m : ℤ) - c + k ≤ c := by omega
      rcases hkz with hk0 | hk0 | hk0 | hk0 <;> (simp only [hk0] at *; nlinarith only [hcz, hmz1, ha_le])
    simp only [ha_c, ↓reduceIte]
    by_cases ha_2c3 : a ≤ 2 * c - 3
    · simp only [ha_2c3, ↓reduceIte]; rw [ha_eq]
      have ha_le : (m : ℤ) - c + k ≤ 2 * c - 3 := by omega
      rcases hkz with hk0 | hk0 | hk0 | hk0 <;> (simp only [hk0] at *; nlinarith only [hcz, hmz1, hmz2, ha_le])
    simp only [ha_2c3, ↓reduceIte]
    have ha_2c2 : a = 2 * c - 2 := by omega
    simp only [ha_2c2, ↓reduceIte]
    have ha_eq2 : (m : ℤ) - c + k = 2 * c - 2 := by omega
    rcases hkz with hk0 | hk0 | hk0 | hk0 <;> (simp only [hk0] at *; nlinarith only [hcz, ha_eq2])
  simp only [hm_3c5, ↓reduceIte]
  simp only [hm_mid, ↓reduceIte]
  have hmz1 : 3 * (c : ℤ) - 4 ≤ m := by omega
  have hmz2 : (m : ℤ) ≤ 3 * (c : ℤ) - 3 := by omega
  by_cases ha_c : a ≤ c
  · simp only [ha_c, ↓reduceIte]; rw [ha_eq]
    have ha_le : (m : ℤ) - c + k ≤ c := by omega
    rcases hkz with hk0 | hk0 | hk0 | hk0 <;> (simp only [hk0] at *; nlinarith only [hcz, hmz1, ha_le])
  simp only [ha_c, ↓reduceIte]
  by_cases ha_2c3 : a ≤ 2 * c - 3
  · simp only [ha_2c3, ↓reduceIte]; rw [ha_eq]
    have ha_le : (m : ℤ) - c + k ≤ 2 * c - 3 := by omega
    rcases hkz with hk0 | hk0 | hk0 | hk0 <;> (simp only [hk0] at *; nlinarith only [hcz, hmz1, hmz2, ha_le])
  simp only [ha_2c3, ↓reduceIte]
  by_cases ha_2c2 : a = 2 * c - 2
  · simp only [ha_2c2, ↓reduceIte]
    have ha_eq2 : (m : ℤ) - c + k = 2 * c - 2 := by omega
    rcases hkz with hk0 | hk0 | hk0 | hk0 <;> (simp only [hk0] at *; nlinarith only [hcz, hmz1, hmz2, ha_eq2])
  simp only [ha_2c2, ↓reduceIte]
  by_cases ha_3c5 : a ≤ 3 * c - 5
  · simp only [ha_3c5, ↓reduceIte]; rw [ha_eq]
    have ha_ge2 : 2 * (c : ℤ) - 1 ≤ (m : ℤ) - c + k := by omega
    rcases hkz with hk0 | hk0 | hk0 | hk0 <;> (simp only [hk0] at *; nlinarith only [hcz, hmz1, hmz2, ha_ge2])
  simp only [ha_3c5, ↓reduceIte]
  have ha_3c3 : a ≤ 3 * c - 3 := by omega
  simp only [ha_3c3, ↓reduceIte]; rw [ha_eq]
  have ha_ge2 : 3 * (c : ℤ) - 4 ≤ (m : ℤ) - c + k := by omega
  rcases hkz with hk0 | hk0 | hk0 | hk0 <;> (simp only [hk0] at *; nlinarith only [hcz, hmz1, hmz2, ha_ge2])

/-- Right branch (tail range `m ≥ 3c - 2`) of `window_max_ineq`. -/
lemma window_max_ineq_right_tail (c m k : ℕ) (hc : 3 ≤ c) (hm : 3 * c - 2 ≤ m) (hk : k ≤ 3)
    (hk_lt : k ≤ c - 1) :
    -(c : ℤ) * k * (k + 1) + 9 * (c : ℤ) * ((c : ℤ) - 1) +
      (dPrefix4 c m - dPrefix4 c (m - (c - 1 - k) - 1)) ≤ 2 * (c : ℤ) * m := by
  set a := m - (c - 1 - k) - 1 with ha_def
  have ha_eq : (a : ℤ) = (m : ℤ) - (c : ℤ) + (k : ℤ) := by omega
  have hcz : (3 : ℤ) ≤ c := by omega
  have hkz : (k : ℤ) = 0 ∨ (k : ℤ) = 1 ∨ (k : ℤ) = 2 ∨ (k : ℤ) = 3 := by omega
  have hmz : 3 * (c : ℤ) - 2 ≤ m := by omega
  unfold dPrefix4
  have hm3 : ¬ m ≤ 3 := by omega
  have hm_c : ¬ m ≤ c := by omega
  have hm_2c3 : ¬ m ≤ 2 * c - 3 := by omega
  have hm_2c2 : m ≠ 2 * c - 2 := by omega
  have hm_3c5 : ¬ m ≤ 3 * c - 5 := by omega
  have hm_3c3 : ¬ m ≤ 3 * c - 3 := by omega
  have ha3 : ¬ a ≤ 3 := by omega
  have ha_not_c : ¬ a ≤ c := by omega
  have ha_not_2c3 : ¬ a ≤ 2 * c - 3 := by omega
  simp only [hm3, hm_c, hm_2c3, hm_2c2, hm_3c5, hm_3c3, ha3, ha_not_c, ha_not_2c3, ↓reduceIte]
  by_cases ha_2c2 : a = 2 * c - 2
  · simp only [ha_2c2, ↓reduceIte]
    have haz : (m : ℤ) - c + k = 2 * c - 2 := by omega
    rcases hkz with hk0 | hk0 | hk0 | hk0 <;> (simp only [hk0] at *; nlinarith only [hcz, hmz, haz])
  simp only [ha_2c2, ↓reduceIte]
  by_cases ha_3c5 : a ≤ 3 * c - 5
  · simp only [ha_3c5, ↓reduceIte]; rw [ha_eq]
    have haz1 : 2 * (c : ℤ) - 1 ≤ (m : ℤ) - c + k := by omega
    have haz2 : (m : ℤ) - c + k ≤ 3 * c - 5 := by omega
    rcases hkz with hk0 | hk0 | hk0 | hk0 <;> (simp only [hk0] at *; nlinarith only [hcz, hmz, haz1, haz2])
  simp only [ha_3c5, ↓reduceIte]
  by_cases ha_3c3 : a ≤ 3 * c - 3
  · simp only [ha_3c3, ↓reduceIte]; rw [ha_eq]
    have haz1 : 3 * (c : ℤ) - 4 ≤ (m : ℤ) - c + k := by omega
    have haz2 : (m : ℤ) - c + k ≤ 3 * c - 3 := by omega
    rcases hkz with hk0 | hk0 | hk0 | hk0 <;> (simp only [hk0] at *; nlinarith only [hcz, hmz, haz1, haz2])
  simp only [ha_3c3, ↓reduceIte]; rw [ha_eq]
  have haz : 3 * (c : ℤ) - 2 ≤ (m : ℤ) - c + k := by omega
  rcases hkz with hk0 | hk0 | hk0 | hk0 <;> (simp only [hk0] at *; nlinarith only [hcz, hmz, haz])

lemma window_max_ineq (c m k : ℕ) (hc : 3 ≤ c) (hm : 4 ≤ m) (hk : k ≤ 3) (hk_lt : k ≤ c - 1) :
    -(c : ℤ) * k * (k + 1) + 9 * (c : ℤ) * (k + min (c - 1 - k) (m - 4)) +
      (dPrefix4 c m - dPrefix4 c (m - min (c - 1 - k) (m - 4) - 1)) ≤ 2 * (c : ℤ) * m := by
  by_cases hcmp : m - 4 ≤ c - 1 - k
  · rw [min_eq_right hcmp]
    have hsub : m - (m - 4) - 1 = 3 := by omega
    have hd3 : dPrefix4 c 3 = 0 := by simp [dPrefix4]
    have hcast : ((m - 4 : ℕ) : ℤ) = (m : ℤ) - 4 := by omega
    rw [hsub, hd3, sub_zero, hcast]
    exact window_max_ineq_left c m k hc hm hk hk_lt hcmp
  · rw [min_eq_left (by omega)]
    have hkr_cast : (k : ℤ) + ((c - 1 - k : ℕ) : ℤ) = (c : ℤ) - 1 := by omega
    rw [hkr_cast]
    by_cases hmid : m ≤ 3 * c - 3
    · exact window_max_ineq_right_mid c m k hc hm hk hk_lt hcmp hmid
    · exact window_max_ineq_right_tail c m k hc (by omega) hk hk_lt

/-- Key window inequality: for all `c ≥ 3`, `m ≥ 4`, `k ≤ 3`, `r' ≤ c - 1 - k`, `r' ≤ m - 4`. -/
lemma window_ineq (c m k r' : ℕ) (hc : 3 ≤ c) (hm : 4 ≤ m) (hk : k ≤ 3)
    (hkr : k + r' ≤ c - 1) (hrm : r' ≤ m - 4) :
    -(c : ℤ) * k * (k + 1) + 9 * (c : ℤ) * (k + r') +
      (dPrefix4 c m - dPrefix4 c (m - r' - 1)) ≤ 2 * (c : ℤ) * m := by
  have hstep : ∀ t : ℕ, t + 1 ≤ m - 4 →
      9 * (c : ℤ) * (k + t) + (dPrefix4 c m - dPrefix4 c (m - t - 1)) ≤
      9 * (c : ℤ) * (k + (t + 1)) + (dPrefix4 c m - dPrefix4 c (m - (t + 1) - 1)) := by
    intro t ht
    have hsucc : m - t - 1 = (m - (t + 1) - 1) + 1 := by omega
    have hdiff : dPrefix4 c (m - t - 1) = dPrefix4 c (m - (t + 1) - 1) + dScaled c (m - t - 1) := by
      conv_lhs => rw [hsucc]
      rw [dPrefix4_step c (m - (t + 1) - 1) hc (by omega), ← hsucc]
    have hge := dScaled_ge c (m - t - 1) hc (by omega)
    linarith
  set rmax := min (c - 1 - k) (m - 4) with hrmax_def
  have hle_rmax : r' ≤ rmax := le_min (by omega) hrm
  have hrmax_le : rmax ≤ m - 4 := min_le_right _ _
  have hmono_gen : ∀ d : ℕ, r' + d ≤ m - 4 →
      9 * (c : ℤ) * (k + r') + (dPrefix4 c m - dPrefix4 c (m - r' - 1)) ≤
      9 * (c : ℤ) * (k + ((r' + d : ℕ) : ℤ)) + (dPrefix4 c m - dPrefix4 c (m - (r' + d) - 1)) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ e ih =>
      intro hle
      have h1 := ih (by omega)
      have h2 := hstep (r' + e) (by omega)
      have hcast1 : ((r' + (e + 1) : ℕ) : ℤ) = ((r' + e : ℕ) : ℤ) + 1 := by push_cast; ring
      have hsub : m - (r' + (e + 1)) - 1 = m - (r' + e + 1) - 1 := by omega
      rw [hsub, hcast1]
      linarith
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle_rmax
  have hmono := hmono_gen d (by omega)
  rw [← hd] at hmono
  have hmax := window_max_ineq c m k hc hm hk (by omega)
  linarith

/-- Universal local forward inequality for ALL capacities `c ≥ 3` and all non-empty `T` with `|T| ≤ c`. -/
lemma local_ineq (c : ℕ) (hc : 3 ≤ c) (T : Finset ℕ) (hT : T.Nonempty) (hcard : T.card ≤ c)
    (hpos : ∀ i ∈ T, 1 ≤ i) :
    (∑ i ∈ T, dScaled c i) + 9 * (c : ℤ) * ((T.card : ℤ) - 1) ≤
    2 * (c : ℤ) * (moveCost T : ℤ) := by
  obtain ⟨m, hm, hm_eq⟩ := exists_mem_moveCost hT
  rw [← hm_eq]
  set S := T.erase m with hS_def
  have hS_card : S.card = T.card - 1 := Finset.card_erase_of_mem hm
  have hS_le : S.card ≤ c - 1 := by omega
  have hT_sum : ∑ i ∈ T, dScaled c i = dScaled c m + ∑ i ∈ S, dScaled c i :=
    (Finset.add_sum_erase T (dScaled c) hm).symm
  have hS_sub : S ⊆ Finset.Icc 1 (m - 1) := by
    intro i hi
    have hiT := Finset.mem_of_mem_erase hi
    have hine : i ≠ m := Finset.ne_of_mem_erase hi
    have hile : i ≤ m := by rw [hm_eq]; exact moveCost_ge hiT
    exact Finset.mem_Icc.mpr ⟨hpos i hiT, by omega⟩
  have hcard_cast : ((T.card : ℤ) - 1) = (S.card : ℤ) := by
    have : 1 ≤ T.card := Finset.Nonempty.card_pos hT
    omega
  rw [hT_sum, hcard_cast]
  by_cases hm4 : m ≤ 3
  · have hS3 : S ⊆ Finset.Icc 1 3 := hS_sub.trans (Finset.Icc_subset_Icc_right (by omega))
    have hS_bound := sum_dScaled_small c S hS3
    have hS_cm : S.card ≤ m - 1 := by
      have := Finset.card_le_card hS_sub; rw [Nat.card_Icc] at this; omega
    have hm1 : 1 ≤ m := hpos m hm
    have hdm : dScaled c m = -2 * (c : ℤ) * m := by
      unfold dScaled; have : m ≠ 0 := by omega
      simp [this, hm4]
    rw [hdm]
    have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases hm_cases with rfl | rfl | rfl
    · have h0 : S.card = 0 := by omega
      rw [h0] at hS_bound ⊢; norm_num at hS_bound ⊢; nlinarith
    · have h01 : S.card = 0 ∨ S.card = 1 := by omega
      rcases h01 with h | h <;> rw [h] at hS_bound ⊢ <;> norm_num at hS_bound ⊢ <;> nlinarith
    · have h012 : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
      rcases h012 with h | h | h <;> rw [h] at hS_bound ⊢ <;> norm_num at hS_bound ⊢ <;> nlinarith
  · push Not at hm4
    set S1 := S.filter (· ≤ 3) with hS1_def
    set S2 := S.filter (fun x => ¬ x ≤ 3) with hS2_def
    have hS_part : ∑ i ∈ S, dScaled c i = ∑ i ∈ S1, dScaled c i + ∑ i ∈ S2, dScaled c i :=
      (Finset.sum_filter_add_sum_filter_not S (· ≤ 3) (dScaled c)).symm
    have hS_cards : S1.card + S2.card = S.card :=
      Finset.card_filter_add_card_filter_not (· ≤ 3)
    have hS1_sub : S1 ⊆ Finset.Icc 1 3 := by
      intro i hi
      have ⟨hiS, hi3⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hS_sub hiS)).1, hi3⟩
    have hS2_sub : S2 ⊆ Finset.Icc 4 (m - 1) := by
      intro i hi
      have ⟨hiS, hi4⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp (hS_sub hiS)).2⟩
    have hS1_le : S1.card ≤ 3 := by
      have := Finset.card_le_card hS1_sub; rw [Nat.card_Icc] at this; omega
    have hS2_le : S2.card ≤ m - 4 := by
      have := Finset.card_le_card hS2_sub; rw [Nat.card_Icc] at this; omega
    have hb1 := sum_dScaled_small c S1 hS1_sub
    have hb2 := sum_le_sum_top_Icc (f := dScaled c) (a := 4) (m := m) (by omega) hm4
      (fun i j hi hij => dScaled_mono c i j hc hi hij) S2 hS2_sub
    have htop_add : dScaled c m + ∑ i ∈ Finset.Icc (m - S2.card) (m - 1), dScaled c i =
        dPrefix4 c m - dPrefix4 c (m - S2.card - 1) := by
      by_cases h0 : S2.card = 0
      · rw [h0]
        have hempty : Finset.Icc (m - 0) (m - 1) = ∅ := Finset.Icc_eq_empty (by omega)
        rw [hempty, Finset.sum_empty, add_zero]
        have h1 := sum_Icc_dScaled_eq_sub c m m hc hm4 le_rfl
        simp only [Finset.Icc_self, Finset.sum_singleton] at h1
        simpa using h1
      · have hsucc : Finset.Icc (m - S2.card) m = insert m (Finset.Icc (m - S2.card) (m - 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hm_not : m ∉ Finset.Icc (m - S2.card) (m - 1) := by simp; omega
        have h1 := sum_Icc_dScaled_eq_sub c (m - S2.card) m hc (by omega) (by omega)
        rw [hsucc, Finset.sum_insert hm_not] at h1
        linarith
    have hw := window_ineq c m S1.card S2.card hc hm4 hS1_le (by omega) hS2_le
    rw [hS_part]
    have hScast : (S.card : ℤ) = (S1.card : ℤ) + (S2.card : ℤ) := by exact_mod_cast hS_cards.symm
    rw [hScast]
    linarith

/-! ## Section 4: Universal Lower Bound Theorem (All `c ≥ 3`, All `n ≥ 3c - 2`) -/

/-- Main Theorem 1: Universal dual lower bound for EVERY capacity `c ≥ 3`, EVERY `n ≥ 3c - 2`,
and EVERY valid schedule `σ` (with no restriction on return sizes). -/
theorem universal_lower_bound_int (c n : ℕ) (hc : 3 ≤ c) (hn : 3 * c - 2 ≤ n)
    (σ : List (Finset ℕ)) (hσ : ValidSchedule c n σ) :
    (n : ℤ) * n + ((c : ℤ) + 9) * n - 17 * c + 18 ≤ 2 * (c : ℤ) * (scheduleCost σ : ℤ) := by
  have hsub_all : ∀ A ∈ σ, A ⊆ people n := validFrom_subset Subset.rfl hσ
  have hmem_even : ∀ A ∈ evenMoves σ, A ∈ σ := fun A hA => mem_of_mem_even_or_odd (Or.inl hA)
  have hmem_odd : ∀ A ∈ oddMoves σ, A ∈ σ := fun A hA => mem_of_mem_even_or_odd (Or.inr hA)
  have hsub_even : ∀ A ∈ evenMoves σ, A ⊆ people n := fun A hA => hsub_all A (hmem_even A hA)
  have hsub_odd : ∀ A ∈ oddMoves σ, A ⊆ people n := fun A hA => hsub_all A (hmem_odd A hA)
  have hvalid_moves : ∀ A ∈ σ, A.Nonempty ∧ A.card ≤ c ∧ ∀ i ∈ A, 1 ≤ i := by
    intro A hA
    have hgen : ∀ (L : Finset ℕ) (b : Bool) (l : List (Finset ℕ)),
        ValidFrom c n L b l → ∀ B ∈ l, B.Nonempty ∧ B.card ≤ c := by
      intro L b l hl
      induction l generalizing L b with
      | nil => intro B hB; simp at hB
      | cons X xs ih =>
        rcases hl with ⟨⟨hne, hle, _⟩, hrest⟩
        intro B hB
        rcases List.mem_cons.mp hB with rfl | hB'
        · exact ⟨hne, hle⟩
        · exact ih _ _ hrest B hB'
    obtain ⟨hne, hle⟩ := hgen (people n) true σ hσ A hA
    exact ⟨hne, hle, fun i hi => (Finset.mem_Icc.mp (hsub_all A hA hi)).1⟩
  have hfwd : ((evenMoves σ).map fun A => (∑ i ∈ A, dScaled c i) + 9 * (c : ℤ) * ((A.card : ℤ) - 1)).sum ≤
      ((evenMoves σ).map fun A => 2 * (c : ℤ) * (moveCost A : ℤ)).sum :=
    list_map_sum_le (evenMoves σ) _ _ fun A hA => by
      have h := hvalid_moves A (hmem_even A hA)
      exact local_ineq c hc A h.1 h.2.1 h.2.2
  have hret : (0 : ℤ) ≤
      ((oddMoves σ).map fun R => 9 * (c : ℤ) * ((R.card : ℤ) - 1) +
        2 * (c : ℤ) * (moveCost R : ℤ) + ∑ i ∈ R, dScaled c i).sum := by
    have h0 : ((oddMoves σ).map fun _ => (0 : ℤ)).sum = 0 := by simp
    rw [← h0]
    exact list_map_sum_le (oddMoves σ) _ _ fun R hR => by
      have h := hvalid_moves R (hmem_odd R hR)
      exact return_ineq c hc R h.1 h.2.2
  have hsum_add : ∀ (l : List (Finset ℕ)) (f g : Finset ℕ → ℤ),
      (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
    intro l f g; induction l with
    | nil => simp
    | cons x xs ih => simp [ih]; ring
  have hsum_mul : ∀ (l : List (Finset ℕ)) (a : ℤ) (f : Finset ℕ → ℤ),
      (l.map fun x => a * f x).sum = a * (l.map f).sum := by
    intro l a f; induction l with
    | nil => simp
    | cons x xs ih => simp [ih]; ring
  have hsum_sub : ∀ (l : List (Finset ℕ)) (f g : Finset ℕ → ℤ),
      (l.map fun x => f x - g x).sum = (l.map f).sum - (l.map g).sum := by
    intro l f g; induction l with
    | nil => simp
    | cons x xs ih => simp [ih]; ring
  have hf1 := hsum_add (evenMoves σ) (fun A : Finset ℕ => ∑ i ∈ A, dScaled c i) (fun A : Finset ℕ => 9 * (c : ℤ) * ((A.card : ℤ) - 1))
  have hf2 := hsum_mul (evenMoves σ) (9 * (c : ℤ)) (fun A : Finset ℕ => (A.card : ℤ) - 1)
  have hf3 := hsum_mul (evenMoves σ) (2 * (c : ℤ)) (fun A : Finset ℕ => (moveCost A : ℤ))
  have hr1 := hsum_add (oddMoves σ) (fun R : Finset ℕ => 9 * (c : ℤ) * ((R.card : ℤ) - 1) + 2 * (c : ℤ) * (moveCost R : ℤ)) (fun R : Finset ℕ => ∑ i ∈ R, dScaled c i)
  have hr2 := hsum_add (oddMoves σ) (fun R : Finset ℕ => 9 * (c : ℤ) * ((R.card : ℤ) - 1)) (fun R : Finset ℕ => 2 * (c : ℤ) * (moveCost R : ℤ))
  have hr3 := hsum_mul (oddMoves σ) (9 * (c : ℤ)) (fun R : Finset ℕ => (R.card : ℤ) - 1)
  have hr4 := hsum_mul (oddMoves σ) (2 * (c : ℤ)) (fun R : Finset ℕ => (moveCost R : ℤ))
  rw [hf1, hf2, hf3] at hfwd
  rw [hr1, hr2, hr3, hr4] at hret
  have hd_even := sum_move_sum_eq_sum_occCount (dScaled c) (people n) (evenMoves σ) hsub_even
  have hd_odd := sum_move_sum_eq_sum_occCount (dScaled c) (people n) (oddMoves σ) hsub_odd
  have h1_even := sum_move_sum_eq_sum_occCount (fun _ => (1 : ℤ)) (people n) (evenMoves σ) hsub_even
  have h1_odd := sum_move_sum_eq_sum_occCount (fun _ => (1 : ℤ)) (people n) (oddMoves σ) hsub_odd
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1_even h1_odd
  have hbal : ∀ i ∈ people n, occCount (evenMoves σ) i - occCount (oddMoves σ) i = 1 := by
    intro i hi
    have h := occCount_validFrom Subset.rfl hσ i
    simpa [hi] using h
  have hd_diff : ((evenMoves σ).map fun A => ∑ i ∈ A, dScaled c i).sum -
      ((oddMoves σ).map fun R => ∑ i ∈ R, dScaled c i).sum =
      ∑ i ∈ people n, dScaled c i := by
    rw [hd_even, hd_odd, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← sub_mul, hbal i hi, one_mul]
  have hcard_diff : ((evenMoves σ).map fun A => (A.card : ℤ)).sum -
      ((oddMoves σ).map fun R => (R.card : ℤ)).sum = (n : ℤ) := by
    rw [h1_even, h1_odd, ← Finset.sum_sub_distrib]
    have hpeop : (people n).card = n := by unfold people; rw [Nat.card_Icc]; omega
    calc ∑ i ∈ people n, (occCount (evenMoves σ) i - occCount (oddMoves σ) i)
        = ∑ _i ∈ people n, (1 : ℤ) := Finset.sum_congr rfl fun i hi => hbal i hi
      _ = (n : ℤ) := by simp [hpeop]
  have hlen_diff := length_even_odd_validFrom hσ
  simp only [↓reduceIte] at hlen_diff
  have hprog_diff : ((evenMoves σ).map fun A => (A.card : ℤ) - 1).sum -
      ((oddMoves σ).map fun R => (R.card : ℤ) - 1).sum = (n : ℤ) - 1 := by
    rw [hsum_sub, hsum_sub]
    have hc1 : ((evenMoves σ).map fun _ => (1 : ℤ)).sum = ((evenMoves σ).length : ℤ) := by simp
    have hc2 : ((oddMoves σ).map fun _ => (1 : ℤ)).sum = ((oddMoves σ).length : ℤ) := by simp
    rw [hc1, hc2]
    linarith
  have hcost_eq : ((evenMoves σ).map fun A => (moveCost A : ℤ)).sum +
      ((oddMoves σ).map fun R => (moveCost R : ℤ)).sum = (scheduleCost σ : ℤ) := by
    rw [sum_map_even_add_odd]
    unfold scheduleCost
    simp [Function.comp_def]
  have hpref := sum_dScaled_prefix c n hc hn
  have hprog_mul : 9 * (c : ℤ) * ((evenMoves σ).map fun A => (A.card : ℤ) - 1).sum -
      9 * (c : ℤ) * ((oddMoves σ).map fun R => (R.card : ℤ) - 1).sum =
      9 * (c : ℤ) * ((n : ℤ) - 1) := by
    rw [← mul_sub, hprog_diff]
  have hcost_mul : 2 * (c : ℤ) * ((evenMoves σ).map fun A => (moveCost A : ℤ)).sum +
      2 * (c : ℤ) * ((oddMoves σ).map fun R => (moveCost R : ℤ)).sum =
      2 * (c : ℤ) * (scheduleCost σ : ℤ) := by
    rw [← mul_add, hcost_eq]
  linarith

/-- Natural-number ceiling form of the universal lower bound. -/
theorem universal_lower_bound (c n : ℕ) (hc : 3 ≤ c) (hn : 3 * c - 2 ≤ n)
    (σ : List (Finset ℕ)) (hσ : ValidSchedule c n σ) :
    Vceil c n ≤ scheduleCost σ := by
  have hint := universal_lower_bound_int c n hc hn σ hσ
  unfold Vceil
  have hpos : 0 < 2 * c := by omega
  rw [Nat.div_le_iff_le_mul_add_pred hpos]
  have hn' : 3 * c ≤ n + 2 := by omega
  have h1 : 1 ≤ n * n + (c + 9) * n + 18 + 2 * c := by omega
  have h2' : 17 * c + 1 ≤ n * n + (c + 9) * n + 18 + 2 * c := by nlinarith
  have h2 : 17 * c ≤ n * n + (c + 9) * n + 18 + 2 * c - 1 := by omega
  have h3 : 1 ≤ 2 * c := by omega
  zify [h2, h1, h3]
  nlinarith

/-! ## Section 5: Universal Period-`2c` Block Reduction (All `c ≥ 3`, All `n ≥ 2c + 3`) -/

/-- Lifting a valid schedule for `(c, n - 2c)` to `(c, n)` by prepending the universal 6-move
`{1, 2, 3}`-shuttle block of cost `2n + 9 - c`. -/
theorem block_reduction (c n : ℕ) (hc : 3 ≤ c) (hn : 2 * c + 3 ≤ n)
    (σ' : List (Finset ℕ)) (hσ' : ValidSchedule c (n - 2 * c) σ') :
    ∃ σ, ValidSchedule c n σ ∧ scheduleCost σ = scheduleCost σ' + 2 * n + 9 - c := by
  set B1 : Finset ℕ := Finset.Icc (n - c + 1) n with hB1_def
  set B2 : Finset ℕ := Finset.Icc (n - 2 * c + 1) (n - c) with hB2_def
  set M1 : Finset ℕ := {1, 2, 3} with hM1_def
  set σ : List (Finset ℕ) := [M1, {1}, B1, {2}, B2, {3}] ++ σ' with hσ_def
  refine ⟨σ, ?_, ?_⟩
  · have hlift : ∀ (L : Finset ℕ) (b : Bool) (l : List (Finset ℕ)),
        ValidFrom c (n - 2 * c) L b l → ValidFrom c n L b l := by
      intro L b l hl
      induction l generalizing L b with
      | nil => exact hl
      | cons A rest ih =>
        rcases hl with ⟨⟨hne, hle, hsub⟩, hrest⟩
        refine ⟨⟨hne, hle, ?_⟩, ih _ _ hrest⟩
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hsub ⊢
          exact hsub.trans (Finset.sdiff_subset_sdiff
            (Finset.Icc_subset_Icc_right (by omega)) Subset.rfl)
        · exact hsub
    have h123_sub : M1 ⊆ people n := by
      intro x hx; simp [hM1_def, people] at hx ⊢; omega
    have h123_card : M1.card ≤ c := by
      have : M1.card = 3 := by decide
      omega
    have hB1_card : B1.card ≤ c := by rw [hB1_def, Nat.card_Icc]; omega
    have hB2_card : B2.card ≤ c := by rw [hB2_def, Nat.card_Icc]; omega
    have hL6 : ((((people n \ M1 ∪ {1}) \ B1 ∪ {2}) \ B2) ∪ {3}) = people (n - 2 * c) := by
      ext x
      simp only [people, hM1_def, hB1_def, hB2_def, Finset.mem_union, Finset.mem_sdiff,
        Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      omega
    simp only [ValidSchedule, hσ_def, List.cons_append, List.nil_append, ValidFrom, ValidStep,
      nextState, ↓reduceIte, Bool.false_eq_true]
    refine ⟨⟨by decide, h123_card, h123_sub⟩,
            ⟨by decide, by simp; omega, ?_⟩,
            ⟨⟨n, by rw [hB1_def, Finset.mem_Icc]; omega⟩, hB1_card, ?_⟩,
            ⟨by decide, by simp; omega, ?_⟩,
            ⟨⟨n - c, by rw [hB2_def, Finset.mem_Icc]; omega⟩, hB2_card, ?_⟩,
            ⟨by decide, by simp; omega, ?_⟩,
            ?_⟩
    · intro x hx; simp [people, hM1_def] at hx ⊢; omega
    · intro x hx; simp [people, hM1_def, hB1_def] at hx ⊢; omega
    · intro x hx; simp [people, hM1_def, hB1_def] at hx ⊢; omega
    · intro x hx; simp [people, hM1_def, hB1_def, hB2_def] at hx ⊢; omega
    · intro x hx; simp [people, hM1_def, hB1_def, hB2_def] at hx ⊢; omega
    · rw [hL6]; exact hlift (people (n - 2 * c)) true σ' hσ'
  · have hcM1 : moveCost M1 = 3 := by decide
    have hc1 : moveCost {1} = 1 := by decide
    have hc2 : moveCost {2} = 2 := by decide
    have hc3 : moveCost {3} = 3 := by decide
    have hcB1 : moveCost B1 = n := moveCost_Icc (by omega)
    have hcB2 : moveCost B2 = n - c := moveCost_Icc (by omega)
    simp only [scheduleCost, hσ_def, List.map_append, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, hcM1, hc1, hc2, hc3, hcB1, hcB2]
    omega

/-! ## Section 6: Decidable Certificate Checker & Period Induction Lemma -/

/-- Decidable step checker on `List ℕ` moves (converted to `Finset ℕ`). -/
def checkStep (c n : ℕ) (L : Finset ℕ) (b : Bool) (A : Finset ℕ) : Bool :=
  decide (A.Nonempty ∧ A.card ≤ c ∧ if b then A ⊆ L else A ⊆ people n \ L)

/-- Decidable schedule validator on `List (List ℕ)`. -/
def checkFrom (c n : ℕ) : Finset ℕ → Bool → List (List ℕ) → Bool
  | L, b, [] => decide (L = ∅ ∧ b = false)
  | L, b, m :: rest =>
      let A := m.toFinset
      checkStep c n L b A && checkFrom c n (nextState L b A).1 (nextState L b A).2 rest

def checkSchedule (c n : ℕ) (moves : List (List ℕ)) : Bool :=
  checkFrom c n (people n) true moves

def checkCost (moves : List (List ℕ)) : ℕ :=
  (moves.map fun m => m.foldr max 0).sum

lemma toFinset_moveCost (m : List ℕ) : moveCost m.toFinset = m.foldr max 0 := by
  induction m with
  | nil => simp [moveCost]
  | cons a t ih =>
    simp only [List.toFinset_cons, moveCost, Finset.sup_insert, id_eq, List.foldr_cons]
    exact congrArg (max a) ih

lemma checkFrom_sound (c n : ℕ) (L : Finset ℕ) (b : Bool) (moves : List (List ℕ))
    (h : checkFrom c n L b moves = true) :
    ValidFrom c n L b (moves.map List.toFinset) := by
  induction moves generalizing L b with
  | nil =>
    simp only [checkFrom, decide_eq_true_eq] at h
    exact h
  | cons m rest ih =>
    simp only [checkFrom, Bool.and_eq_true, checkStep, decide_eq_true_eq] at h
    exact ⟨h.1, ih _ _ h.2⟩

lemma checkSchedule_sound (c n : ℕ) (moves : List (List ℕ))
    (h : checkSchedule c n moves = true) :
    ValidSchedule c n (moves.map List.toFinset) ∧
    scheduleCost (moves.map List.toFinset) = checkCost moves := by
  refine ⟨checkFrom_sound c n (people n) true moves h, ?_⟩
  unfold scheduleCost checkCost
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun m _ => toFinset_moveCost m

/-- Period-`2c` shift of `Vceil c n`: `Vceil c (n + 2c) = Vceil c n + 2(n + 2c) + 9 - c`. -/
lemma Vceil_add_two_mul (c n : ℕ) (hc : 3 ≤ c) (hn : 3 * c - 2 ≤ n) :
    Vceil c (n + 2 * c) = Vceil c n + 2 * (n + 2 * c) + 9 - c := by
  unfold Vceil
  have hn' : 3 * c ≤ n + 2 := by omega
  have ha1 : 1 ≤ n * n + (c + 9) * n + 18 + 2 * c := by omega
  have ha2' : 17 * c + 1 ≤ n * n + (c + 9) * n + 18 + 2 * c := by nlinarith
  have ha2 : 17 * c ≤ n * n + (c + 9) * n + 18 + 2 * c - 1 := by omega
  have hb1 : 1 ≤ (n + 2 * c) * (n + 2 * c) + (c + 9) * (n + 2 * c) + 18 + 2 * c := by omega
  have hb2' : 17 * c + 1 ≤ (n + 2 * c) * (n + 2 * c) + (c + 9) * (n + 2 * c) + 18 + 2 * c := by
    nlinarith
  have hb2 : 17 * c ≤ (n + 2 * c) * (n + 2 * c) + (c + 9) * (n + 2 * c) + 18 + 2 * c - 1 := by omega
  have hc3 : c ≤ 2 * (n + 2 * c) + 9 := by omega
  have h1 : (n + 2 * c) * (n + 2 * c) + (c + 9) * (n + 2 * c) + 18 + 2 * c - 1 - 17 * c =
      (n * n + (c + 9) * n + 18 + 2 * c - 1 - 17 * c) + (2 * (n + 2 * c) + 9 - c) * (2 * c) := by
    zify [ha2, ha1, hb2, hb1, hc3]
    ring
  rw [h1, Nat.add_mul_div_right _ _ (by omega : 0 < 2 * c), ← Nat.add_sub_assoc hc3, ← Nat.add_assoc]

/-- Master induction principle: once `T c n ≤ Vceil c n` is certified on one full period
`[N0, N0 + 2c - 1]` (with `N0 ≥ 3c - 2`), we get `T c n = Vceil c n` for ALL `n ≥ N0`! -/
theorem exact_from_period_base (c N0 : ℕ) (hc : 3 ≤ c) (hN0 : 3 * c - 2 ≤ N0)
    (hbase : ∀ n, N0 ≤ n → n < N0 + 2 * c →
      ∃ σ, ValidSchedule c n σ ∧ scheduleCost σ = Vceil c n) :
    ∀ n, N0 ≤ n → T c n = Vceil c n := by
  have hex : ∀ n, N0 ≤ n → ∃ σ, ValidSchedule c n σ ∧ scheduleCost σ = Vceil c n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases hlt : n < N0 + 2 * c
      · exact hbase n hn hlt
      · have hprev_ge : N0 ≤ n - 2 * c := by omega
        obtain ⟨σ', hσ', hcost'⟩ := ih (n - 2 * c) (by omega) hprev_ge
        obtain ⟨σ, hσ, hcost⟩ := block_reduction c n hc (by omega) σ' hσ'
        refine ⟨σ, hσ, ?_⟩
        rw [hcost, hcost']
        have hshift := Vceil_add_two_mul c (n - 2 * c) hc (by omega)
        have heq : n - 2 * c + 2 * c = n := by omega
        rw [heq] at hshift
        omega
  intro n hn
  obtain ⟨σ, hσ, hcost⟩ := hex n hn
  unfold T
  apply le_antisymm
  · exact Nat.sInf_le ⟨σ, hσ, hcost⟩
  · refine le_csInf (⟨Vceil c n, σ, hσ, hcost⟩ :
      { k : ℕ | ∃ σ, ValidSchedule c n σ ∧ scheduleCost σ = k }.Nonempty) ?_
    rintro k ⟨τ, hτ, rfl⟩
    exact universal_lower_bound c n hc (by omega) τ hτ


/-! ## Section 7: Certified Base Schedules and Exact Closed-Form Formulas (`c = 3, 4, 5, 6, 7, 8`) -/

lemma exists_of_checkSchedule (c n : ℕ) (moves : List (List ℕ))
    (h1 : checkSchedule c n moves = true) (h2 : checkCost moves = Vceil c n) :
    ∃ σ, ValidSchedule c n σ ∧ scheduleCost σ = Vceil c n := by
  obtain ⟨hv, hc⟩ := checkSchedule_sound c n moves h1
  exact ⟨moves.map List.toFinset, hv, hc.trans h2⟩

/-- Certified optimal base schedules for capacity `c = 3`, `n ∈ [7, 12]`. -/
def baseMoves_c3 (n : ℕ) : List (List ℕ) :=
  match n with
  | 7 => [[1, 2, 3], [1], [5, 6, 7], [2], [1, 2, 4]]
  | 8 => [[1, 2, 3], [1], [6, 7, 8], [2], [1, 4, 5], [1], [1, 2]]
  | 9 => [[1, 2, 3], [1], [7, 8, 9], [2], [1, 5, 6], [1], [1, 2, 4]]
  | 10 => [[1, 2, 3], [1], [8, 9, 10], [2], [1, 4, 5], [1], [1, 6, 7], [1], [1, 2]]
  | 11 => [[1, 2, 3], [1], [9, 10, 11], [2], [1, 5, 6], [1], [1, 7, 8], [1], [1, 2, 4]]
  | 12 => [[1, 2, 3], [1], [10, 11, 12], [2], [1, 2], [1], [7, 8, 9], [2], [1, 5, 6], [1], [1, 2, 4]]
  | _ => []

/-- Exact closed-form formula for capacity `c = 3` and all `n ≥ 7`:
    `T 3 n = ⌈(n^2 + 12n - 33) / 6⌉`. -/
theorem bridge_torch_c3 (n : ℕ) (hn : 7 ≤ n) : T 3 n = Vceil 3 n := by
  refine exact_from_period_base 3 7 (by omega) (by omega) ?_ n hn
  intro m hm1 hm2
  refine exists_of_checkSchedule 3 m (baseMoves_c3 m) ?_ ?_
  · have hcases : m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · have hcases : m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Certified optimal base schedules for capacity `c = 4`, `n ∈ [15, 22]`. -/
def baseMoves_c4 (n : ℕ) : List (List ℕ) :=
  match n with
  | 15 => [[1, 2, 3], [1], [12, 13, 14, 15], [2], [1, 6, 7, 8], [1], [1, 9, 10, 11], [1], [1, 2, 4, 5]]
  | 16 => [[1, 2, 3, 4], [1], [13, 14, 15, 16], [2], [1, 7, 8, 9], [1], [1, 10, 11, 12], [1], [1, 2, 5, 6]]
  | 17 => [[1, 2], [1], [14, 15, 16, 17], [2], [1, 2, 3, 4], [1], [10, 11, 12, 13], [2], [1, 7, 8, 9], [1], [1, 2, 5, 6]]
  | 18 => [[1, 2, 3], [1], [15, 16, 17, 18], [2], [11, 12, 13, 14], [3], [1, 2, 3, 4], [1], [7, 8, 9, 10], [2], [1, 2, 5, 6]]
  | 19 => [[1, 2, 3, 4], [1], [16, 17, 18, 19], [2], [12, 13, 14, 15], [3], [1, 2, 3, 5], [1], [8, 9, 10, 11], [2], [1, 2, 6, 7]]
  | 20 => [[1, 2, 3], [1], [17, 18, 19, 20], [2], [13, 14, 15, 16], [3], [1, 2, 3], [1], [9, 10, 11, 12], [2], [1, 6, 7, 8], [1], [1, 2, 4, 5]]
  | 21 => [[1, 2, 3], [1], [18, 19, 20, 21], [2], [14, 15, 16, 17], [3], [1, 2, 3, 4], [1], [10, 11, 12, 13], [2], [1, 7, 8, 9], [1], [1, 2, 5, 6]]
  | 22 => [[1, 2, 3, 4], [1], [19, 20, 21, 22], [2], [15, 16, 17, 18], [3], [1, 2, 3, 5], [1], [11, 12, 13, 14], [2], [1, 8, 9, 10], [1], [1, 2, 6, 7]]
  | _ => []

/-- Exact closed-form formula for capacity `c = 4` and all `n ≥ 15`:
    `T 4 n = ⌈(n^2 + 13n - 50) / 8⌉`. -/
theorem bridge_torch_c4 (n : ℕ) (hn : 15 ≤ n) : T 4 n = Vceil 4 n := by
  refine exact_from_period_base 4 15 (by omega) (by omega) ?_ n hn
  intro m hm1 hm2
  refine exists_of_checkSchedule 4 m (baseMoves_c4 m) ?_ ?_
  · have hcases : m = 15 ∨ m = 16 ∨ m = 17 ∨ m = 18 ∨ m = 19 ∨ m = 20 ∨ m = 21 ∨ m = 22 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · have hcases : m = 15 ∨ m = 16 ∨ m = 17 ∨ m = 18 ∨ m = 19 ∨ m = 20 ∨ m = 21 ∨ m = 22 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Certified optimal base schedules for capacity `c = 5`, `n ∈ [20, 29]`. -/
def baseMoves_c5 (n : ℕ) : List (List ℕ) :=
  match n with
  | 20 => [[1, 2, 3, 4], [1], [16, 17, 18, 19, 20], [2], [1, 8, 9, 10, 11], [1], [1, 12, 13, 14, 15], [1], [1, 2, 5, 6, 7]]
  | 21 => [[1, 2, 3, 4, 5], [1], [17, 18, 19, 20, 21], [2], [1, 9, 10, 11, 12], [1], [1, 13, 14, 15, 16], [1], [1, 2, 6, 7, 8]]
  | 22 => [[1, 2], [1], [18, 19, 20, 21, 22], [2], [1, 2, 3, 4, 5], [1], [13, 14, 15, 16, 17], [2], [1, 9, 10, 11, 12], [1], [1, 2, 6, 7, 8]]
  | 23 => [[1, 2, 3], [1], [19, 20, 21, 22, 23], [2], [14, 15, 16, 17, 18], [3], [1, 2, 3, 4, 5], [1], [9, 10, 11, 12, 13], [2], [1, 2, 6, 7, 8]]
  | 24 => [[1, 2, 3, 4], [1], [20, 21, 22, 23, 24], [2], [15, 16, 17, 18, 19], [3], [1, 2, 3, 5, 6], [1], [10, 11, 12, 13, 14], [2], [1, 2, 7, 8, 9]]
  | 25 => [[1, 2, 3, 4, 5], [1], [21, 22, 23, 24, 25], [2], [16, 17, 18, 19, 20], [3], [1, 2, 3, 6, 7], [1], [11, 12, 13, 14, 15], [2], [1, 2, 8, 9, 10]]
  | 26 => [[1, 2, 3], [1], [22, 23, 24, 25, 26], [2], [17, 18, 19, 20, 21], [3], [1, 2, 3, 4], [1], [12, 13, 14, 15, 16], [2], [1, 8, 9, 10, 11], [1], [1, 2, 5, 6, 7]]
  | 27 => [[1, 2, 3], [1], [23, 24, 25, 26, 27], [2], [18, 19, 20, 21, 22], [3], [1, 2, 3, 4, 5], [1], [13, 14, 15, 16, 17], [2], [1, 9, 10, 11, 12], [1], [1, 2, 6, 7, 8]]
  | 28 => [[1, 2, 3, 4], [1], [24, 25, 26, 27, 28], [2], [19, 20, 21, 22, 23], [3], [1, 2, 3, 5, 6], [1], [14, 15, 16, 17, 18], [2], [1, 10, 11, 12, 13], [1], [1, 2, 7, 8, 9]]
  | 29 => [[1, 2, 3, 4, 5], [1], [25, 26, 27, 28, 29], [2], [20, 21, 22, 23, 24], [3], [1, 2, 3, 6, 7], [1], [15, 16, 17, 18, 19], [2], [1, 11, 12, 13, 14], [1], [1, 2, 8, 9, 10]]
  | _ => []

/-- Exact closed-form formula for capacity `c = 5` and all `n ≥ 20`:
    `T 5 n = ⌈(n^2 + 14n - 67) / 10⌉`. -/
theorem bridge_torch_c5 (n : ℕ) (hn : 20 ≤ n) : T 5 n = Vceil 5 n := by
  refine exact_from_period_base 5 20 (by omega) (by omega) ?_ n hn
  intro m hm1 hm2
  refine exists_of_checkSchedule 5 m (baseMoves_c5 m) ?_ ?_
  · have hcases : m = 20 ∨ m = 21 ∨ m = 22 ∨ m = 23 ∨ m = 24 ∨ m = 25 ∨ m = 26 ∨ m = 27 ∨ m = 28 ∨ m = 29 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · have hcases : m = 20 ∨ m = 21 ∨ m = 22 ∨ m = 23 ∨ m = 24 ∨ m = 25 ∨ m = 26 ∨ m = 27 ∨ m = 28 ∨ m = 29 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Certified optimal base schedules for capacity `c = 6`, `n ∈ [25, 36]`. -/
def baseMoves_c6 (n : ℕ) : List (List ℕ) :=
  match n with
  | 25 => [[1, 2, 3, 4, 5], [1], [20, 21, 22, 23, 24, 25], [2], [1, 10, 11, 12, 13, 14], [1], [1, 15, 16, 17, 18, 19], [1], [1, 2, 6, 7, 8, 9]]
  | 26 => [[1, 2, 3, 4, 5, 6], [1], [21, 22, 23, 24, 25, 26], [2], [1, 11, 12, 13, 14, 15], [1], [1, 16, 17, 18, 19, 20], [1], [1, 2, 7, 8, 9, 10]]
  | 27 => [[1, 2], [1], [22, 23, 24, 25, 26, 27], [2], [1, 2, 3, 4, 5, 6], [1], [16, 17, 18, 19, 20, 21], [2], [1, 11, 12, 13, 14, 15], [1], [1, 2, 7, 8, 9, 10]]
  | 28 => [[1, 2, 3], [1], [23, 24, 25, 26, 27, 28], [2], [17, 18, 19, 20, 21, 22], [3], [1, 2, 3, 4, 5, 6], [1], [11, 12, 13, 14, 15, 16], [2], [1, 2, 7, 8, 9, 10]]
  | 29 => [[1, 2, 3, 4], [1], [24, 25, 26, 27, 28, 29], [2], [18, 19, 20, 21, 22, 23], [3], [1, 2, 3, 5, 6, 7], [1], [12, 13, 14, 15, 16, 17], [2], [1, 2, 8, 9, 10, 11]]
  | 30 => [[1, 2, 3, 4, 5], [1], [25, 26, 27, 28, 29, 30], [2], [19, 20, 21, 22, 23, 24], [3], [1, 2, 3, 6, 7, 8], [1], [13, 14, 15, 16, 17, 18], [2], [1, 2, 9, 10, 11, 12]]
  | 31 => [[1, 2, 3, 4, 5, 6], [1], [26, 27, 28, 29, 30, 31], [2], [20, 21, 22, 23, 24, 25], [3], [1, 2, 3, 7, 8, 9], [1], [14, 15, 16, 17, 18, 19], [2], [1, 2, 10, 11, 12, 13]]
  | 32 => [[1, 2, 3], [1], [27, 28, 29, 30, 31, 32], [2], [21, 22, 23, 24, 25, 26], [3], [1, 2, 3, 4, 5], [1], [15, 16, 17, 18, 19, 20], [2], [1, 10, 11, 12, 13, 14], [1], [1, 2, 6, 7, 8, 9]]
  | 33 => [[1, 2, 3], [1], [28, 29, 30, 31, 32, 33], [2], [22, 23, 24, 25, 26, 27], [3], [1, 2, 3, 4, 5, 6], [1], [16, 17, 18, 19, 20, 21], [2], [1, 11, 12, 13, 14, 15], [1], [1, 2, 7, 8, 9, 10]]
  | 34 => [[1, 2, 3, 4], [1], [29, 30, 31, 32, 33, 34], [2], [23, 24, 25, 26, 27, 28], [3], [1, 2, 3, 5, 6, 7], [1], [17, 18, 19, 20, 21, 22], [2], [1, 12, 13, 14, 15, 16], [1], [1, 2, 8, 9, 10, 11]]
  | 35 => [[1, 2, 3, 4, 5], [1], [30, 31, 32, 33, 34, 35], [2], [24, 25, 26, 27, 28, 29], [3], [1, 2, 3, 6, 7, 8], [1], [18, 19, 20, 21, 22, 23], [2], [1, 13, 14, 15, 16, 17], [1], [1, 2, 9, 10, 11, 12]]
  | 36 => [[1, 2, 3, 4, 5, 6], [1], [31, 32, 33, 34, 35, 36], [2], [25, 26, 27, 28, 29, 30], [3], [1, 2, 3, 7, 8, 9], [1], [19, 20, 21, 22, 23, 24], [2], [1, 14, 15, 16, 17, 18], [1], [1, 2, 10, 11, 12, 13]]
  | _ => []

/-- Exact closed-form formula for capacity `c = 6` and all `n ≥ 25`:
    `T 6 n = ⌈(n^2 + 15n - 84) / 12⌉`. -/
theorem bridge_torch_c6 (n : ℕ) (hn : 25 ≤ n) : T 6 n = Vceil 6 n := by
  refine exact_from_period_base 6 25 (by omega) (by omega) ?_ n hn
  intro m hm1 hm2
  refine exists_of_checkSchedule 6 m (baseMoves_c6 m) ?_ ?_
  · have hcases : m = 25 ∨ m = 26 ∨ m = 27 ∨ m = 28 ∨ m = 29 ∨ m = 30 ∨ m = 31 ∨ m = 32 ∨ m = 33 ∨ m = 34 ∨ m = 35 ∨ m = 36 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · have hcases : m = 25 ∨ m = 26 ∨ m = 27 ∨ m = 28 ∨ m = 29 ∨ m = 30 ∨ m = 31 ∨ m = 32 ∨ m = 33 ∨ m = 34 ∨ m = 35 ∨ m = 36 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Certified optimal base schedules for capacity `c = 7`, `n ∈ [30, 43]`. -/
def baseMoves_c7 (n : ℕ) : List (List ℕ) :=
  match n with
  | 30 => [[1, 2, 3, 4, 5, 6], [1], [24, 25, 26, 27, 28, 29, 30], [2], [1, 12, 13, 14, 15, 16, 17], [1], [1, 18, 19, 20, 21, 22, 23], [1], [1, 2, 7, 8, 9, 10, 11]]
  | 31 => [[1, 2, 3, 4, 5, 6, 7], [1], [25, 26, 27, 28, 29, 30, 31], [2], [1, 13, 14, 15, 16, 17, 18], [1], [1, 19, 20, 21, 22, 23, 24], [1], [1, 2, 8, 9, 10, 11, 12]]
  | 32 => [[1, 2], [1], [26, 27, 28, 29, 30, 31, 32], [2], [1, 2, 3, 4, 5, 6, 7], [1], [19, 20, 21, 22, 23, 24, 25], [2], [1, 13, 14, 15, 16, 17, 18], [1], [1, 2, 8, 9, 10, 11, 12]]
  | 33 => [[1, 2, 3], [1], [27, 28, 29, 30, 31, 32, 33], [2], [20, 21, 22, 23, 24, 25, 26], [3], [1, 2, 3, 4, 5, 6, 7], [1], [13, 14, 15, 16, 17, 18, 19], [2], [1, 2, 8, 9, 10, 11, 12]]
  | 34 => [[1, 2, 3, 4], [1], [28, 29, 30, 31, 32, 33, 34], [2], [21, 22, 23, 24, 25, 26, 27], [3], [1, 2, 3, 5, 6, 7, 8], [1], [14, 15, 16, 17, 18, 19, 20], [2], [1, 2, 9, 10, 11, 12, 13]]
  | 35 => [[1, 2, 3, 4, 5], [1], [29, 30, 31, 32, 33, 34, 35], [2], [22, 23, 24, 25, 26, 27, 28], [3], [1, 2, 3, 6, 7, 8, 9], [1], [15, 16, 17, 18, 19, 20, 21], [2], [1, 2, 10, 11, 12, 13, 14]]
  | 36 => [[1, 2, 3, 4, 5, 6], [1], [30, 31, 32, 33, 34, 35, 36], [2], [23, 24, 25, 26, 27, 28, 29], [3], [1, 2, 3, 7, 8, 9, 10], [1], [16, 17, 18, 19, 20, 21, 22], [2], [1, 2, 11, 12, 13, 14, 15]]
  | 37 => [[1, 2, 3, 4, 5, 6, 7], [1], [31, 32, 33, 34, 35, 36, 37], [2], [24, 25, 26, 27, 28, 29, 30], [3], [1, 2, 3, 8, 9, 10, 11], [1], [17, 18, 19, 20, 21, 22, 23], [2], [1, 2, 12, 13, 14, 15, 16]]
  | 38 => [[1, 2, 3], [1], [32, 33, 34, 35, 36, 37, 38], [2], [25, 26, 27, 28, 29, 30, 31], [3], [1, 2, 3, 4, 5, 6], [1], [18, 19, 20, 21, 22, 23, 24], [2], [1, 12, 13, 14, 15, 16, 17], [1], [1, 2, 7, 8, 9, 10, 11]]
  | 39 => [[1, 2, 3], [1], [33, 34, 35, 36, 37, 38, 39], [2], [26, 27, 28, 29, 30, 31, 32], [3], [1, 2, 3, 4, 5, 6, 7], [1], [19, 20, 21, 22, 23, 24, 25], [2], [1, 13, 14, 15, 16, 17, 18], [1], [1, 2, 8, 9, 10, 11, 12]]
  | 40 => [[1, 2, 3, 4], [1], [34, 35, 36, 37, 38, 39, 40], [2], [27, 28, 29, 30, 31, 32, 33], [3], [1, 2, 3, 5, 6, 7, 8], [1], [20, 21, 22, 23, 24, 25, 26], [2], [1, 14, 15, 16, 17, 18, 19], [1], [1, 2, 9, 10, 11, 12, 13]]
  | 41 => [[1, 2, 3, 4, 5], [1], [35, 36, 37, 38, 39, 40, 41], [2], [28, 29, 30, 31, 32, 33, 34], [3], [1, 2, 3, 6, 7, 8, 9], [1], [21, 22, 23, 24, 25, 26, 27], [2], [1, 15, 16, 17, 18, 19, 20], [1], [1, 2, 10, 11, 12, 13, 14]]
  | 42 => [[1, 2, 3, 4, 5, 6], [1], [36, 37, 38, 39, 40, 41, 42], [2], [29, 30, 31, 32, 33, 34, 35], [3], [1, 2, 3, 7, 8, 9, 10], [1], [22, 23, 24, 25, 26, 27, 28], [2], [1, 16, 17, 18, 19, 20, 21], [1], [1, 2, 11, 12, 13, 14, 15]]
  | 43 => [[1, 2, 3, 4, 5, 6, 7], [1], [37, 38, 39, 40, 41, 42, 43], [2], [30, 31, 32, 33, 34, 35, 36], [3], [1, 2, 3, 8, 9, 10, 11], [1], [23, 24, 25, 26, 27, 28, 29], [2], [1, 17, 18, 19, 20, 21, 22], [1], [1, 2, 12, 13, 14, 15, 16]]
  | _ => []

/-- Exact closed-form formula for capacity `c = 7` and all `n ≥ 30`:
    `T 7 n = ⌈(n^2 + 16n - 101) / 14⌉`. -/
theorem bridge_torch_c7 (n : ℕ) (hn : 30 ≤ n) : T 7 n = Vceil 7 n := by
  refine exact_from_period_base 7 30 (by omega) (by omega) ?_ n hn
  intro m hm1 hm2
  refine exists_of_checkSchedule 7 m (baseMoves_c7 m) ?_ ?_
  · have hcases : m = 30 ∨ m = 31 ∨ m = 32 ∨ m = 33 ∨ m = 34 ∨ m = 35 ∨ m = 36 ∨ m = 37 ∨ m = 38 ∨ m = 39 ∨ m = 40 ∨ m = 41 ∨ m = 42 ∨ m = 43 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · have hcases : m = 30 ∨ m = 31 ∨ m = 32 ∨ m = 33 ∨ m = 34 ∨ m = 35 ∨ m = 36 ∨ m = 37 ∨ m = 38 ∨ m = 39 ∨ m = 40 ∨ m = 41 ∨ m = 42 ∨ m = 43 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Certified optimal base schedules for capacity `c = 8`, `n ∈ [35, 50]`. -/
def baseMoves_c8 (n : ℕ) : List (List ℕ) :=
  match n with
  | 35 => [[1, 2, 3, 4, 5, 6, 7], [1], [28, 29, 30, 31, 32, 33, 34, 35], [2], [1, 14, 15, 16, 17, 18, 19, 20], [1], [1, 21, 22, 23, 24, 25, 26, 27], [1], [1, 2, 8, 9, 10, 11, 12, 13]]
  | 36 => [[1, 2, 3, 4, 5, 6, 7, 8], [1], [29, 30, 31, 32, 33, 34, 35, 36], [2], [1, 15, 16, 17, 18, 19, 20, 21], [1], [1, 22, 23, 24, 25, 26, 27, 28], [1], [1, 2, 9, 10, 11, 12, 13, 14]]
  | 37 => [[1, 2], [1], [30, 31, 32, 33, 34, 35, 36, 37], [2], [1, 2, 3, 4, 5, 6, 7, 8], [1], [22, 23, 24, 25, 26, 27, 28, 29], [2], [1, 15, 16, 17, 18, 19, 20, 21], [1], [1, 2, 9, 10, 11, 12, 13, 14]]
  | 38 => [[1, 2, 3], [1], [31, 32, 33, 34, 35, 36, 37, 38], [2], [23, 24, 25, 26, 27, 28, 29, 30], [3], [1, 2, 3, 4, 5, 6, 7, 8], [1], [15, 16, 17, 18, 19, 20, 21, 22], [2], [1, 2, 9, 10, 11, 12, 13, 14]]
  | 39 => [[1, 2, 3, 4], [1], [32, 33, 34, 35, 36, 37, 38, 39], [2], [24, 25, 26, 27, 28, 29, 30, 31], [3], [1, 2, 3, 5, 6, 7, 8, 9], [1], [16, 17, 18, 19, 20, 21, 22, 23], [2], [1, 2, 10, 11, 12, 13, 14, 15]]
  | 40 => [[1, 2, 3, 4, 5], [1], [33, 34, 35, 36, 37, 38, 39, 40], [2], [25, 26, 27, 28, 29, 30, 31, 32], [3], [1, 2, 3, 6, 7, 8, 9, 10], [1], [17, 18, 19, 20, 21, 22, 23, 24], [2], [1, 2, 11, 12, 13, 14, 15, 16]]
  | 41 => [[1, 2, 3, 4, 5, 6], [1], [34, 35, 36, 37, 38, 39, 40, 41], [2], [26, 27, 28, 29, 30, 31, 32, 33], [3], [1, 2, 3, 7, 8, 9, 10, 11], [1], [18, 19, 20, 21, 22, 23, 24, 25], [2], [1, 2, 12, 13, 14, 15, 16, 17]]
  | 42 => [[1, 2, 3, 4, 5, 6, 7], [1], [35, 36, 37, 38, 39, 40, 41, 42], [2], [27, 28, 29, 30, 31, 32, 33, 34], [3], [1, 2, 3, 8, 9, 10, 11, 12], [1], [19, 20, 21, 22, 23, 24, 25, 26], [2], [1, 2, 13, 14, 15, 16, 17, 18]]
  | 43 => [[1, 2, 3, 4, 5, 6, 7, 8], [1], [36, 37, 38, 39, 40, 41, 42, 43], [2], [28, 29, 30, 31, 32, 33, 34, 35], [3], [1, 2, 3, 9, 10, 11, 12, 13], [1], [20, 21, 22, 23, 24, 25, 26, 27], [2], [1, 2, 14, 15, 16, 17, 18, 19]]
  | 44 => [[1, 2, 3], [1], [37, 38, 39, 40, 41, 42, 43, 44], [2], [29, 30, 31, 32, 33, 34, 35, 36], [3], [1, 2, 3, 4, 5, 6, 7], [1], [21, 22, 23, 24, 25, 26, 27, 28], [2], [1, 14, 15, 16, 17, 18, 19, 20], [1], [1, 2, 8, 9, 10, 11, 12, 13]]
  | 45 => [[1, 2, 3], [1], [38, 39, 40, 41, 42, 43, 44, 45], [2], [30, 31, 32, 33, 34, 35, 36, 37], [3], [1, 2, 3, 4, 5, 6, 7, 8], [1], [22, 23, 24, 25, 26, 27, 28, 29], [2], [1, 15, 16, 17, 18, 19, 20, 21], [1], [1, 2, 9, 10, 11, 12, 13, 14]]
  | 46 => [[1, 2, 3, 4], [1], [39, 40, 41, 42, 43, 44, 45, 46], [2], [31, 32, 33, 34, 35, 36, 37, 38], [3], [1, 2, 3, 5, 6, 7, 8, 9], [1], [23, 24, 25, 26, 27, 28, 29, 30], [2], [1, 16, 17, 18, 19, 20, 21, 22], [1], [1, 2, 10, 11, 12, 13, 14, 15]]
  | 47 => [[1, 2, 3, 4, 5], [1], [40, 41, 42, 43, 44, 45, 46, 47], [2], [32, 33, 34, 35, 36, 37, 38, 39], [3], [1, 2, 3, 6, 7, 8, 9, 10], [1], [24, 25, 26, 27, 28, 29, 30, 31], [2], [1, 17, 18, 19, 20, 21, 22, 23], [1], [1, 2, 11, 12, 13, 14, 15, 16]]
  | 48 => [[1, 2, 3, 4, 5, 6], [1], [41, 42, 43, 44, 45, 46, 47, 48], [2], [33, 34, 35, 36, 37, 38, 39, 40], [3], [1, 2, 3, 7, 8, 9, 10, 11], [1], [25, 26, 27, 28, 29, 30, 31, 32], [2], [1, 18, 19, 20, 21, 22, 23, 24], [1], [1, 2, 12, 13, 14, 15, 16, 17]]
  | 49 => [[1, 2, 3, 4, 5, 6, 7], [1], [42, 43, 44, 45, 46, 47, 48, 49], [2], [34, 35, 36, 37, 38, 39, 40, 41], [3], [1, 2, 3, 8, 9, 10, 11, 12], [1], [26, 27, 28, 29, 30, 31, 32, 33], [2], [1, 19, 20, 21, 22, 23, 24, 25], [1], [1, 2, 13, 14, 15, 16, 17, 18]]
  | 50 => [[1, 2, 3, 4, 5, 6, 7, 8], [1], [43, 44, 45, 46, 47, 48, 49, 50], [2], [35, 36, 37, 38, 39, 40, 41, 42], [3], [1, 2, 3, 9, 10, 11, 12, 13], [1], [27, 28, 29, 30, 31, 32, 33, 34], [2], [1, 20, 21, 22, 23, 24, 25, 26], [1], [1, 2, 14, 15, 16, 17, 18, 19]]
  | _ => []

/-- Exact closed-form formula for capacity `c = 8` and all `n ≥ 35`:
    `T 8 n = ⌈(n^2 + 17n - 118) / 16⌉`. -/
theorem bridge_torch_c8 (n : ℕ) (hn : 35 ≤ n) : T 8 n = Vceil 8 n := by
  refine exact_from_period_base 8 35 (by omega) (by omega) ?_ n hn
  intro m hm1 hm2
  refine exists_of_checkSchedule 8 m (baseMoves_c8 m) ?_ ?_
  · have hcases : m = 35 ∨ m = 36 ∨ m = 37 ∨ m = 38 ∨ m = 39 ∨ m = 40 ∨ m = 41 ∨ m = 42 ∨ m = 43 ∨ m = 44 ∨ m = 45 ∨ m = 46 ∨ m = 47 ∨ m = 48 ∨ m = 49 ∨ m = 50 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · have hcases : m = 35 ∨ m = 36 ∨ m = 37 ∨ m = 38 ∨ m = 39 ∨ m = 40 ∨ m = 41 ∨ m = 42 ∨ m = 43 ∨ m = 44 ∨ m = 45 ∨ m = 46 ∨ m = 47 ∨ m = 48 ∨ m = 49 ∨ m = 50 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- Unified exact closed-form theorem for all capacities `c ∈ {3, 4, 5, 6, 7, 8}`:
for `c = 3` and `n ≥ 7`, or `4 ≤ c ≤ 8` and `n ≥ 5c - 5`,
`T c n = ⌈(n^2 + (c + 9)n - 17c + 18) / (2c)⌉`. -/
theorem bridge_torch_exact_c3_to_c8 (c n : ℕ) (hc1 : 3 ≤ c) (hc2 : c ≤ 8)
    (hn : (if c = 3 then 7 else 5 * c - 5) ≤ n) :
    T c n = Vceil c n := by
  have hc_cases : c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 := by omega
  rcases hc_cases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact bridge_torch_c3 n (by simpa using hn)
  · exact bridge_torch_c4 n (by simpa using hn)
  · exact bridge_torch_c5 n (by simpa using hn)
  · exact bridge_torch_c6 n (by simpa using hn)
  · exact bridge_torch_c7 n (by simpa using hn)
  · exact bridge_torch_c8 n (by simpa using hn)

/-- Unified bounded-order period-`2c` recurrence for all capacities `c ∈ {3, 4, 5, 6, 7, 8}`:
for all `n ≥ N_0(c) + 2c`, `T c n = T c (n - 2c) + 2n + 9 - c`. -/
theorem bridge_torch_recurrence (c n : ℕ) (hc1 : 3 ≤ c) (hc2 : c ≤ 8)
    (hn : (if c = 3 then 7 else 5 * c - 5) + 2 * c ≤ n) :
    T c n = T c (n - 2 * c) + 2 * n + 9 - c := by
  have h1 : T c n = Vceil c n :=
    bridge_torch_exact_c3_to_c8 c n hc1 hc2 (by omega)
  have h2 : T c (n - 2 * c) = Vceil c (n - 2 * c) :=
    bridge_torch_exact_c3_to_c8 c (n - 2 * c) hc1 hc2 (by omega)
  rw [h1, h2]
  have hshift := Vceil_add_two_mul c (n - 2 * c) hc1 (by split_ifs at hn <;> omega)
  have heq : n - 2 * c + 2 * c = n := by omega
  rw [heq] at hshift
  exact hshift

/-- Explicit period-8 recurrence for capacity `c = 4` (`n ≥ 23`), resolving the primary open case
of Ern and Sayson (2026). -/
theorem bridge_torch_c4_recurrence (n : ℕ) (hn : 23 ≤ n) :
    T 4 n = T 4 (n - 8) + 2 * n + 5 := by
  have h := bridge_torch_recurrence 4 n (by omega) (by omega) (by simpa using hn)
  norm_num at h
  omega

/-- Exact agreement of `Vceil 3 n` with Ern and Sayson's (2026) Theorem 20 period-6 formula
for `c = 3` (OEIS A392834). -/
theorem bridge_torch_c3_period6 (n : ℕ) (hn : 13 ≤ n) :
    T 3 n = T 3 (n - 6) + 2 * n + 6 := by
  have h := bridge_torch_recurrence 3 n (by omega) (by omega) (by simpa using hn)
  norm_num at h
  omega

/-! ## Capacity nine: strict dual slack for the residue nine -/

private def fSlack9 (A : Finset ℕ) : ℤ :=
  18*(moveCost A : ℤ)-((∑ i ∈ A, dScaled 9 i)+81*((A.card : ℤ)-1))

private def rSlack9 (A : Finset ℕ) : ℤ :=
  81*((A.card : ℤ)-1)+18*(moveCost A : ℤ)+∑ i ∈ A, dScaled 9 i

lemma c9_total_slack (n : ℕ) (hn : 25 ≤ n)
    (σ : List (Finset ℕ)) (hσ : ValidSchedule 9 n σ) :
    ((evenMoves σ).map fSlack9).sum + ((oddMoves σ).map rSlack9).sum =
      18*(scheduleCost σ : ℤ) - ((n : ℤ)*n+18*n-135) := by
  let c : ℕ := 9
  have hc : 3 ≤ c := by decide
  have hn' : 3*c-2 ≤ n := by dsimp [c]; omega
  have hsub_all : ∀ A ∈ σ, A ⊆ people n := validFrom_subset (by intro i hi; exact hi) hσ
  have hmem_even : ∀ A ∈ evenMoves σ, A ∈ σ := fun A hA => mem_of_mem_even_or_odd (Or.inl hA)
  have hmem_odd : ∀ A ∈ oddMoves σ, A ∈ σ := fun A hA => mem_of_mem_even_or_odd (Or.inr hA)
  have hsub_even : ∀ A ∈ evenMoves σ, A ⊆ people n := fun A hA => hsub_all A (hmem_even A hA)
  have hsub_odd : ∀ A ∈ oddMoves σ, A ⊆ people n := fun A hA => hsub_all A (hmem_odd A hA)
  have hsum_add : ∀ (l : List (Finset ℕ)) (f g : Finset ℕ → ℤ),
      (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
    intro l f g; induction l with
    | nil => simp
    | cons x xs ih => simp [ih]; ring
  have hsum_mul : ∀ (l : List (Finset ℕ)) (a : ℤ) (f : Finset ℕ → ℤ),
      (l.map fun x => a * f x).sum = a * (l.map f).sum := by
    intro l a f; induction l with
    | nil => simp
    | cons x xs ih => simp [ih]; ring
  have hsum_sub : ∀ (l : List (Finset ℕ)) (f g : Finset ℕ → ℤ),
      (l.map fun x => f x - g x).sum = (l.map f).sum - (l.map g).sum := by
    intro l f g; induction l with
    | nil => simp
    | cons x xs ih => simp [ih]; ring
  have hd_even := sum_move_sum_eq_sum_occCount (dScaled c) (people n) (evenMoves σ) hsub_even
  have hd_odd := sum_move_sum_eq_sum_occCount (dScaled c) (people n) (oddMoves σ) hsub_odd
  have h1_even := sum_move_sum_eq_sum_occCount (fun _ => (1 : ℤ)) (people n) (evenMoves σ) hsub_even
  have h1_odd := sum_move_sum_eq_sum_occCount (fun _ => (1 : ℤ)) (people n) (oddMoves σ) hsub_odd
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1_even h1_odd
  have hbal : ∀ i ∈ people n, occCount (evenMoves σ) i - occCount (oddMoves σ) i = 1 := by
    intro i hi
    have h := occCount_validFrom (by intro i hi; exact hi) hσ i
    simpa [hi] using h
  have hd_diff : ((evenMoves σ).map fun A => ∑ i ∈ A, dScaled c i).sum -
      ((oddMoves σ).map fun R => ∑ i ∈ R, dScaled c i).sum =
      ∑ i ∈ people n, dScaled c i := by
    rw [hd_even, hd_odd, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← sub_mul, hbal i hi, one_mul]
  have hcard_diff : ((evenMoves σ).map fun A => (A.card : ℤ)).sum -
      ((oddMoves σ).map fun R => (R.card : ℤ)).sum = (n : ℤ) := by
    rw [h1_even, h1_odd, ← Finset.sum_sub_distrib]
    have hpeop : (people n).card = n := by unfold people; rw [Nat.card_Icc]; omega
    calc ∑ i ∈ people n, (occCount (evenMoves σ) i - occCount (oddMoves σ) i)
        = ∑ _i ∈ people n, (1 : ℤ) := Finset.sum_congr rfl fun i hi => hbal i hi
      _ = (n : ℤ) := by simp [hpeop]
  have hlen_diff := length_even_odd_validFrom hσ
  simp only [↓reduceIte] at hlen_diff
  have hprog_diff : ((evenMoves σ).map fun A => (A.card : ℤ) - 1).sum -
      ((oddMoves σ).map fun R => (R.card : ℤ) - 1).sum = (n : ℤ) - 1 := by
    rw [hsum_sub, hsum_sub]
    have hc1 : ((evenMoves σ).map fun _ => (1 : ℤ)).sum = ((evenMoves σ).length : ℤ) := by simp
    have hc2 : ((oddMoves σ).map fun _ => (1 : ℤ)).sum = ((oddMoves σ).length : ℤ) := by simp
    rw [hc1, hc2]
    linarith
  have hcost_eq : ((evenMoves σ).map fun A => (moveCost A : ℤ)).sum +
      ((oddMoves σ).map fun R => (moveCost R : ℤ)).sum = (scheduleCost σ : ℤ) := by
    rw [sum_map_even_add_odd]
    unfold scheduleCost
    simp [Function.comp_def]
  have hpref := sum_dScaled_prefix c n hc hn'

  unfold fSlack9 rSlack9
  rw [hsum_sub, hsum_add, hsum_add, hsum_add]
  rw [hsum_mul, hsum_mul, hsum_mul, hsum_mul]
  norm_num [c] at hpref hd_diff
  omega

private lemma c9_tail {i : ℕ} (hi : 25 ≤ i) : dScaled 9 i = 2*(i : ℤ)-64 := by
  unfold dScaled
  omega

private lemma c9_return_positive {A : Finset ℕ} (ha : A.Nonempty)
    (hp : ∀ i ∈ A, 1 ≤ i) (hm : 4 ≤ moveCost A) : 0 < rSlack9 A := by
  obtain ⟨m, hmA, hm_eq⟩ := exists_mem_moveCost ha
  have hsum : ∑ i ∈ A, dScaled 9 i = dScaled 9 m + ∑ i ∈ A.erase m, dScaled 9 i :=
    (Finset.add_sum_erase _ _ hmA).symm
  have herase : (∑ i ∈ A.erase m, (-63 : ℤ)) ≤ ∑ i ∈ A.erase m, dScaled 9 i := by
    exact Finset.sum_le_sum fun i hi => dScaled_ge 9 i (by decide)
      (hp i (Finset.mem_of_mem_erase hi))
  have hcard := Finset.card_erase_of_mem hmA
  have hc1 := ha.card_pos
  simp only [Finset.sum_const, nsmul_eq_mul, hcard] at herase
  have hm4 : 4 ≤ m := by omega
  unfold rSlack9
  rw [← hm_eq, hsum]
  have hy : 0 < 18*(m : ℤ)+dScaled 9 m := by
    by_cases ht : 25 ≤ m
    · rw [c9_tail ht]; omega
    · have h := dScaled_ge 9 m (by decide) (hp m hmA)
      norm_num at h
      omega
  omega

private lemma c9_strict_at_27 {A : Finset ℕ} (hc : A.card ≤ 9)
    (hp : ∀ i ∈ A, 1 ≤ i) (hm : moveCost A = 27) : 0 < fSlack9 A := by
  let g (i : ℕ) := max (dScaled 9 i + 27) 0
  have hsub : A ⊆ people 27 := by
    intro i hi
    exact Finset.mem_Icc.mpr ⟨hp i hi, hm ▸ moveCost_ge hi⟩
  have hsum : (∑ i ∈ A, (dScaled 9 i + 27)) ≤ ∑ i ∈ people 27, g i := by
    apply le_trans (Finset.sum_le_sum fun i _ => le_max_left _ _)
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => le_max_right _ _)
  have h72 : (∑ i ∈ people 27, g i) = 72 := by decide +kernel
  rw [h72, Finset.sum_add_distrib] at hsum
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  unfold fSlack9
  rw [hm]
  omega

/-- A legal 45-person schedule costing 151. -/
def baseMoves_c9_residue9 : List (List ℕ) :=
  [[1,2,12,13,14,15,16,17,18], [1], [19,20,21,22,23,24,25,26,27], [2],
    [1,2,3,4,5], [1], [28,29,30,31,32,33,34,35,36], [2],
    [37,38,39,40,41,42,43,44,45], [3], [1,2,3,6,7,8,9,10,11]]

set_option maxRecDepth 100000 in
lemma c9_base45 : ∃ σ, ValidSchedule 9 45 σ ∧ scheduleCost σ = Vceil 9 45+1 := by
  obtain ⟨hv,hc⟩ := checkSchedule_sound 9 45 baseMoves_c9_residue9 (by decide +kernel)
  exact ⟨_, hv, hc.trans (by decide +kernel)⟩

theorem c9_residue9_upper_schedule (n : ℕ) (hn : 45 ≤ n) (hr : n % 18 = 9) :
    ∃ σ, ValidSchedule 9 n σ ∧ scheduleCost σ = Vceil 9 n+1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : n = 45
    · subst n; exact c9_base45
    · have hprev : 45 ≤ n-18 := by omega
      obtain ⟨τ,hτ,hcost⟩ := ih (n-18) (by omega) hprev (by omega)
      obtain ⟨σ,hσ,heq⟩ := block_reduction 9 n (by decide) (by omega) τ hτ
      have hshift := Vceil_add_two_mul 9 (n-18) (by decide) (by omega)
      have hn' : n-18+2*9 = n := by omega
      rw [hn'] at hshift
      exact ⟨σ,hσ,by rw [heq,hcost]; omega⟩

private lemma c9_prefix_tail {i : ℕ} (hi : 25 ≤ i) :
    dPrefix4 9 i = -882 + ((i : ℤ)-24)*((i : ℤ)-39) := by
  unfold dPrefix4
  have h1 : ¬ i ≤ 3 := by omega
  have h2 : ¬ i ≤ 9 := by omega
  have h3 : ¬ i ≤ 2*9-3 := by omega
  have h4 : i ≠ 2*9-2 := by omega
  have h5 : ¬ i ≤ 3*9-5 := by omega
  have h6 : ¬ i ≤ 3*9-3 := by omega
  simp only [h1,h2,h3,h4,h5,h6, ↓reduceIte]
  ring

private lemma c9_forced_tail {A : Finset ℕ} (hc : A.card ≤ 9)
    (hp : ∀ i ∈ A, 1 ≤ i) (hm : 36 ≤ moveCost A)
    (hz : fSlack9 A = 0) : A = Finset.Icc (moveCost A-8) (moveCost A) := by
  let m := moveCost A
  let B := Finset.Icc (m-8) m
  let q : ℤ := 2*(m : ℤ)-81
  let g (i : ℕ) := dScaled 9 i-q
  have hBc : B.card = 9 := by dsimp [B]; rw [Nat.card_Icc]; omega
  have hout (i : ℕ) (hi : i ∈ A) (hB : i ∉ B) : g i < 0 := by
    have hi₁ := hp i hi
    have him : i ≤ m := moveCost_ge hi
    have hij : i < m-8 := by
      simp only [B, Finset.mem_Icc] at hB
      omega
    dsimp [g,q]
    by_cases h : 25 ≤ i
    · rw [c9_tail h]; omega
    · by_cases h4 : 4 ≤ i
      · have hw := dScaled_mono 9 i 25 (by decide) h4 (by omega)
        rw [c9_tail (i := 25) (by decide)] at hw
        norm_num at hw
        omega
      · interval_cases i <;> norm_num [dScaled] <;> omega
  have hin (i : ℕ) (hi : i ∈ B) : 0 < g i := by
    have hb := (Finset.mem_Icc.mp hi).1
    dsimp [g,q]
    rw [c9_tail (by omega)]
    omega
  have hscore : (∑ i ∈ B, dScaled 9 i) + 81*((B.card : ℤ)-1) = 18*(m : ℤ) := by
    have hh := sum_Icc_dScaled_eq_sub 9 (m-8) m (by decide) (by omega) (by omega)
    change (∑ i ∈ B, dScaled 9 i) = _ at hh
    have hsub : m-8-1 = m-9 := by omega
    rw [hsub, c9_prefix_tail (by omega), c9_prefix_tail (by omega)] at hh
    rw [hBc,hh, Nat.cast_sub (by omega : 9 ≤ m)]
    push_cast
    ring
  by_contra hne
  have hnotSub : ¬ B ⊆ A := by
    intro h
    have hc' : A.card ≤ B.card := by omega
    exact hne (Finset.eq_of_subset_of_card_le h hc').symm
  obtain ⟨j,hj,hjA⟩ := Finset.not_subset.mp hnotSub
  have htrim : (∑ i ∈ A, max (g i) 0) = ∑ i ∈ A∩B, g i := by
    calc
      _ = ∑ i ∈ A∩B, max (g i) 0 := by
        symm
        exact Finset.sum_subset Finset.inter_subset_left fun i hi hi' =>
          max_eq_right (hout i hi (fun hB => hi' (Finset.mem_inter.mpr ⟨hi,hB⟩))).le
      _ = _ := Finset.sum_congr rfl fun i hi => max_eq_left (hin i (Finset.mem_inter.mp hi).2).le
  have hsub : A∩B ⊆ B.erase j := by
    intro i hi
    obtain ⟨ha,hb⟩ := Finset.mem_inter.mp hi
    exact Finset.mem_erase.mpr ⟨fun he => hjA (he ▸ ha),hb⟩
  have hlt : (∑ i ∈ A, g i) < ∑ i ∈ B, g i := calc
    _ ≤ ∑ i ∈ A, max (g i) 0 := Finset.sum_le_sum fun _ _ => le_max_left _ _
    _ = ∑ i ∈ A∩B, g i := htrim
    _ ≤ ∑ i ∈ B.erase j, g i := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun i hi _ => (hin i (Finset.mem_of_mem_erase hi)).le)
    _ < ∑ i ∈ B, g i := by
      have hpj := hin j hj
      have he := Finset.add_sum_erase B g hj
      omega
  have hc' : (A.card : ℤ) ≤ (B.card : ℤ) := by omega
  have hq : 0 ≤ q+81 := by dsimp [q]; omega
  have hmuls := mul_le_mul_of_nonneg_right hc' hq
  dsimp only [g] at hlt
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hlt
  unfold fSlack9 at hz
  change 18*(m : ℤ)-_ = 0 at hz
  nlinarith only [hz,hscore,hlt,hmuls]

private lemma c9_zero_family_impossible (k : ℕ) (F : Finset (Finset ℕ))
    (hv : ∀ A ∈ F, A ⊆ people (27+9*k) ∧ A.card ≤ 9 ∧ fSlack9 A = 0)
    (hcover : ∀ i, 4 ≤ i → i ≤ 27+9*k → ∃ A ∈ F, i ∈ A)
    (hu : ∀ A ∈ F, ∀ B ∈ F, ∀ i, 4 ≤ i → i ∈ A → i ∈ B → A = B) : False := by
  induction k generalizing F with
  | zero =>
    obtain ⟨A,hAF,h27⟩ := hcover 27 (by omega) (by omega)
    obtain ⟨hsub,hcard,hz⟩ := hv A hAF
    have hm : moveCost A = 27 := by
      apply le_antisymm _ (moveCost_ge h27)
      exact Finset.sup_le fun i hi => (Finset.mem_Icc.mp (hsub hi)).2.trans (by omega)
    have hpos := c9_strict_at_27 hcard (fun i hi => (Finset.mem_Icc.mp (hsub hi)).1) hm
    omega
  | succ k ih =>
    let n := 27+9*(k+1)
    change ∀ A ∈ F, A ⊆ people n ∧ A.card ≤ 9 ∧ fSlack9 A = 0 at hv
    change ∀ i, 4 ≤ i → i ≤ n → ∃ A ∈ F, i ∈ A at hcover
    obtain ⟨A,hAF,hnA⟩ := hcover n (by dsimp [n]; omega) le_rfl
    obtain ⟨hsub,hcard,hz⟩ := hv A hAF
    have hm : moveCost A = n := by
      exact le_antisymm (Finset.sup_le fun i hi => (Finset.mem_Icc.mp (hsub hi)).2) (moveCost_ge hnA)
    have hblock := c9_forced_tail hcard (fun i hi => (Finset.mem_Icc.mp (hsub hi)).1)
      (by rw [hm]; dsimp [n]; omega) hz
    rw [hm] at hblock
    apply ih (F.erase A)
    · intro B hB
      obtain ⟨hneq,hBF⟩ := Finset.mem_erase.mp hB
      obtain ⟨hBsub,hBc,hBz⟩ := hv B hBF
      refine ⟨?_,hBc,hBz⟩
      intro i hiB
      obtain ⟨hi1,hin⟩ := Finset.mem_Icc.mp (hBsub hiB)
      refine Finset.mem_Icc.mpr ⟨hi1,?_⟩
      by_contra! h
      have hiA : i ∈ A := by rw [hblock]; exact Finset.mem_Icc.mpr ⟨by dsimp [n] at *; omega,hin⟩
      exact hneq (hu B hBF A hAF i (by omega) hiB hiA)
    · intro i h4 hin
      obtain ⟨B,hBF,hiB⟩ := hcover i h4 (by dsimp [n]; omega)
      refine ⟨B,Finset.mem_erase.mpr ⟨?_,hBF⟩,hiB⟩
      intro he
      subst B
      rw [hblock, Finset.mem_Icc] at hiB
      dsimp [n] at hiB
      omega
    · intro B hBF C hCF i hi hiB hiC
      exact hu B (Finset.mem_of_mem_erase hBF) C (Finset.mem_of_mem_erase hCF) i hi hiB hiC

private lemma c9_valid_move_properties {c n : ℕ} {σ : List (Finset ℕ)}
    (hσ : ValidSchedule c n σ) :
    ∀ A ∈ σ, A.Nonempty ∧ A.card ≤ c ∧ A ⊆ people n := by
  have hsub := validFrom_subset (by intro i hi; exact hi) hσ
  suffices h : ∀ (L : Finset ℕ) (b : Bool) (l : List (Finset ℕ)),
      ValidFrom c n L b l → ∀ B ∈ l, B.Nonempty ∧ B.card ≤ c by
    intro A hA
    exact ⟨(h _ _ _ hσ A hA).1,(h _ _ _ hσ A hA).2,hsub A hA⟩
  intro L b l hl
  induction l generalizing L b with
  | nil => simp
  | cons X xs ih =>
    rcases hl with ⟨⟨hne, hle, _⟩, hrest⟩
    intro B hB
    rcases List.mem_cons.mp hB with rfl | hB'
    · exact ⟨hne,hle⟩
    · exact ih _ _ hrest B hB'

private lemma c9_sum_nonneg {α : Type*} (L : List α) (f : α → ℤ)
    (h : ∀ A ∈ L, 0 ≤ f A) : 0 ≤ (L.map f).sum := by
  simpa using list_map_sum_le L (fun _ => (0 : ℤ)) f h

private lemma c9_each_zero {α : Type*} (L : List α) (f : α → ℤ)
    (h : ∀ A ∈ L, 0 ≤ f A) (hz : (L.map f).sum = 0) :
    ∀ A ∈ L, f A = 0 := by
  induction L with
  | nil => simp
  | cons B L ih =>
    have hb := h B (by simp)
    have ht : ∀ C ∈ L, 0 ≤ f C := fun C hC => h C (List.mem_cons_of_mem _ hC)
    have hr := c9_sum_nonneg L f ht
    simp only [List.map_cons, List.sum_cons] at hz
    intro A hA
    rcases List.mem_cons.mp hA with rfl | hA
    · omega
    · exact ih ht (by omega) A hA

private lemma c9_occ_len (L : List (Finset ℕ)) (i : ℕ) :
    occCount L i = ((L.filter fun A => i ∈ A).length : ℤ) := by
  induction L with
  | nil => rfl
  | cons A L ih =>
    have hh : occCount (A::L) i = (if i ∈ A then 1 else 0)+occCount L i := by simp [occCount]
    rw [hh, ih]
    by_cases h : i ∈ A <;> simp [h, add_comm]

private lemma c9_no_zero_total {n : ℕ} (hn : 27 ≤ n) (hr : n % 9 = 0)
    (σ : List (Finset ℕ)) (hσ : ValidSchedule 9 n σ) :
    18*(scheduleCost σ : ℤ) ≠ (n : ℤ)*n+18*n-135 := by
  intro heq
  have htot := c9_total_slack n (by omega) σ hσ
  have hv := c9_valid_move_properties hσ
  have hE : ∀ A ∈ evenMoves σ, A.Nonempty ∧ A.card ≤ 9 ∧ A ⊆ people n :=
    fun A hA => hv A (mem_of_mem_even_or_odd (Or.inl hA))
  have hO : ∀ A ∈ oddMoves σ, A.Nonempty ∧ A.card ≤ 9 ∧ A ⊆ people n :=
    fun A hA => hv A (mem_of_mem_even_or_odd (Or.inr hA))
  have hFpos : ∀ A ∈ evenMoves σ, 0 ≤ fSlack9 A := by
    intro A hA
    obtain ⟨hne,hc,hsub⟩ := hE A hA
    have h := local_ineq 9 (by decide) A hne hc (fun i hi => (Finset.mem_Icc.mp (hsub hi)).1)
    norm_num at h
    unfold fSlack9
    omega
  have hRpos : ∀ A ∈ oddMoves σ, 0 ≤ rSlack9 A := by
    intro A hA
    obtain ⟨hne,_,hsub⟩ := hO A hA
    have h := return_ineq 9 (by decide) A hne (fun i hi => (Finset.mem_Icc.mp (hsub hi)).1)
    norm_num at h
    exact h
  have hf := c9_sum_nonneg _ _ hFpos
  have hr' := c9_sum_nonneg _ _ hRpos
  have hFzero := c9_each_zero _ _ hFpos (by omega)
  have hRzero := c9_each_zero _ _ hRpos (by omega)
  have hnoReturn (i : ℕ) (hi : 4 ≤ i) (R : Finset ℕ) (hR : R ∈ oddMoves σ) : i ∉ R := by
    intro hiR
    obtain ⟨hne,_,hsub⟩ := hO R hR
    have hpos := c9_return_positive hne (fun x hx => (Finset.mem_Icc.mp (hsub hx)).1)
      (hi.trans (moveCost_ge hiR))
    exact hpos.ne' (hRzero R hR)
  have hsingle (i : ℕ) (hi : 4 ≤ i) (hin : i ≤ n) :
      ∃ A, (evenMoves σ).filter (fun R => i ∈ R) = [A] := by
    have ho : occCount (oddMoves σ) i = 0 := by
      unfold occCount
      have he : (oddMoves σ).map (fun R => if i ∈ R then (1 : ℤ) else 0) =
          (oddMoves σ).map (fun _ => (0 : ℤ)) :=
        List.map_congr_left fun R hR => if_neg (hnoReturn i hi R hR)
      rw [he]
      simp
    have hb := occCount_validFrom (by intro i hi; exact hi) hσ i
    have hip : i ∈ people n := Finset.mem_Icc.mpr ⟨by omega,hin⟩
    simp only [hip, ho, sub_zero, ↓reduceIte] at hb
    rw [c9_occ_len] at hb
    generalize he : (evenMoves σ).filter (fun R => i ∈ R) = L at hb ⊢
    cases L with
    | nil => simp at hb
    | cons A L =>
      cases L with
      | nil => exact ⟨A,rfl⟩
      | cons B L => simp at hb; omega
  have hform : n = 27+9*(n/9-3) := by omega
  apply c9_zero_family_impossible (n/9-3) (evenMoves σ).toFinset
  · intro A hA
    have hh := List.mem_toFinset.mp hA
    obtain ⟨_,hc,hsub⟩ := hE A hh
    exact ⟨hform ▸ hsub,hc,hFzero A hh⟩
  · intro i hi hi'
    obtain ⟨A,hA⟩ := hsingle i hi (by omega)
    have hmem : A ∈ (evenMoves σ).filter (fun R => i ∈ R) := by simp [hA]
    obtain ⟨ha,hia⟩ := List.mem_filter.mp hmem
    exact ⟨A,List.mem_toFinset.mpr ha,by simpa using hia⟩
  · intro A hA B hB i hi hiA hiB
    have hin := (Finset.mem_Icc.mp ((hE A (List.mem_toFinset.mp hA)).2.2 hiA)).2
    obtain ⟨C,hC⟩ := hsingle i hi hin
    have ha : A ∈ (evenMoves σ).filter (fun R => i ∈ R) := by
      exact List.mem_filter.mpr ⟨List.mem_toFinset.mp hA,by simpa using hiA⟩
    have hb : B ∈ (evenMoves σ).filter (fun R => i ∈ R) := by
      exact List.mem_filter.mpr ⟨List.mem_toFinset.mp hB,by simpa using hiB⟩
    rw [hC] at ha hb
    exact (List.mem_singleton.mp ha).trans (List.mem_singleton.mp hb).symm

private lemma c9_rounding_identity (n : ℕ) (hr : n % 18 = 9) :
    18*(Vceil 9 n : ℤ) = (n : ℤ)*n+18*n-135 := by
  let q := n/18
  let s := 18*q*q+36*q+6
  have he : n = 18*q+9 := by dsimp [q]; omega
  have hp : n*n+18*n = 18*s+135 := by rw [he]; dsimp [s,q]; ring
  have hc : Vceil 9 n = s := by unfold Vceil; norm_num; omega
  rw [hc]
  have hz : (n : ℤ)*n+18*n = 18*(s : ℤ)+135 := by exact_mod_cast hp
  omega

/-- The old ceiling misses by at least one in residue nine.
This excludes all cheaper schedules, not only a restricted schedule model. -/
theorem c9_residue9_lower_schedule (n : ℕ) (hn : 27 ≤ n) (hr : n % 18 = 9)
    (τ : List (Finset ℕ)) (hτ : ValidSchedule 9 n τ) :
    Vceil 9 n+1 ≤ scheduleCost τ := by
  have hle := universal_lower_bound 9 n (by decide) (by omega) τ hτ
  by_contra! hh
  have he : scheduleCost τ = Vceil 9 n := by omega
  apply c9_no_zero_total (by omega) (by omega) τ hτ
  rw [he, c9_rounding_identity n hr]


/-- Exact capacity-nine formula on the residue nine, starting at 45. -/
theorem bridge_torch_c9_residue9 (n : ℕ) (hn : 45 ≤ n) (hr : n % 18 = 9) :
    T 9 n = Vceil 9 n+1 := by
  obtain ⟨σ,hσ,hcost⟩ := c9_residue9_upper_schedule n hn hr
  unfold T
  refine le_antisymm (Nat.sInf_le ⟨σ,hσ,hcost⟩) ?_
  refine le_csInf (⟨Vceil 9 n+1,σ,hσ,hcost⟩ :
    {k : ℕ | ∃ τ, ValidSchedule 9 n τ ∧ scheduleCost τ = k}.Nonempty) ?_
  rintro k ⟨τ,hτ,rfl⟩
  exact c9_residue9_lower_schedule n (by omega) hr τ hτ

/-! ## All eighteen residue classes -/

/-- Closed form for capacity nine from 40 people onward. -/
def c9Formula (n : ℕ) : ℕ := Vceil 9 n + if n % 18 = 9 then 1 else 0

/-- A full period of concrete capacity-nine base schedules. -/
def baseMoves_c9 : ℕ → List (List ℕ)
  | 40 => [[1, 15, 16, 17, 18, 19, 20, 21, 22], [1], [1, 2, 3, 4, 5, 6, 7, 8], [1], [23, 24, 25, 26, 27, 28, 29, 30, 31], [2], [32, 33, 34, 35, 36, 37, 38, 39, 40], [3], [1, 2, 3, 9, 10, 11, 12, 13, 14]]
  | 41 => [[1, 16, 17, 18, 19, 20, 21, 22, 23], [1], [1, 2, 3, 4, 5, 6, 7, 8, 9], [1], [24, 25, 26, 27, 28, 29, 30, 31, 32], [2], [33, 34, 35, 36, 37, 38, 39, 40, 41], [3], [1, 2, 3, 10, 11, 12, 13, 14, 15]]
  | 42 => [[1, 17, 18, 19, 20, 21, 22, 23, 24], [1], [1, 2, 10, 11, 12, 13, 14, 15, 16], [1], [25, 26, 27, 28, 29, 30, 31, 32, 33], [2], [1, 2, 3, 4, 5, 6, 7, 8, 9], [1], [34, 35, 36, 37, 38, 39, 40, 41, 42], [2], [1, 2]]
  | 43 => [[1, 2, 10, 11, 12, 13, 14, 15, 16], [1], [17, 18, 19, 20, 21, 22, 23, 24, 25], [2], [1, 2, 3, 4, 5, 6, 7, 8, 9], [1], [26, 27, 28, 29, 30, 31, 32, 33, 34], [2], [35, 36, 37, 38, 39, 40, 41, 42, 43], [3], [1, 2, 3]]
  | 44 => [[1, 2, 11, 12, 13, 14, 15, 16, 17], [1], [18, 19, 20, 21, 22, 23, 24, 25, 26], [2], [1, 2, 3, 4], [1], [27, 28, 29, 30, 31, 32, 33, 34, 35], [2], [36, 37, 38, 39, 40, 41, 42, 43, 44], [3], [1, 2, 3, 5, 6, 7, 8, 9, 10]]
  | 45 => baseMoves_c9_residue9
  | 46 => [[1, 2, 13, 14, 15, 16, 17, 18, 19], [1], [20, 21, 22, 23, 24, 25, 26, 27, 28], [2], [1, 2, 3, 4, 5, 6], [1], [29, 30, 31, 32, 33, 34, 35, 36, 37], [2], [38, 39, 40, 41, 42, 43, 44, 45, 46], [3], [1, 2, 3, 7, 8, 9, 10, 11, 12]]
  | 47 => [[1, 2, 14, 15, 16, 17, 18, 19, 20], [1], [21, 22, 23, 24, 25, 26, 27, 28, 29], [2], [1, 2, 3, 4, 5, 6, 7], [1], [30, 31, 32, 33, 34, 35, 36, 37, 38], [2], [39, 40, 41, 42, 43, 44, 45, 46, 47], [3], [1, 2, 3, 8, 9, 10, 11, 12, 13]]
  | 48 => [[1, 2, 15, 16, 17, 18, 19, 20, 21], [1], [22, 23, 24, 25, 26, 27, 28, 29, 30], [2], [1, 2, 3, 4, 5, 6, 7, 8], [1], [31, 32, 33, 34, 35, 36, 37, 38, 39], [2], [40, 41, 42, 43, 44, 45, 46, 47, 48], [3], [1, 2, 3, 9, 10, 11, 12, 13, 14]]
  | 49 => [[1, 2, 16, 17, 18, 19, 20, 21, 22], [1], [23, 24, 25, 26, 27, 28, 29, 30, 31], [2], [1, 2, 3, 4, 5, 6, 7, 8, 9], [1], [32, 33, 34, 35, 36, 37, 38, 39, 40], [2], [41, 42, 43, 44, 45, 46, 47, 48, 49], [3], [1, 2, 3, 10, 11, 12, 13, 14, 15]]
  | 50 => [[1, 16, 17, 18, 19, 20, 21, 22, 23], [1], [1, 2, 9, 10, 11, 12, 13, 14, 15], [1], [24, 25, 26, 27, 28, 29, 30, 31, 32], [2], [1, 2, 3, 4, 5, 6, 7, 8], [1], [33, 34, 35, 36, 37, 38, 39, 40, 41], [2], [42, 43, 44, 45, 46, 47, 48, 49, 50], [3], [1, 2, 3]]
  | 51 => [[1, 17, 18, 19, 20, 21, 22, 23, 24], [1], [1, 2, 10, 11, 12, 13, 14, 15, 16], [1], [25, 26, 27, 28, 29, 30, 31, 32, 33], [2], [1, 2, 3, 4, 5, 6, 7, 8, 9], [1], [34, 35, 36, 37, 38, 39, 40, 41, 42], [2], [43, 44, 45, 46, 47, 48, 49, 50, 51], [3], [1, 2, 3]]
  | 52 => [[1, 18, 19, 20, 21, 22, 23, 24, 25], [1], [1, 2, 11, 12, 13, 14, 15, 16, 17], [1], [26, 27, 28, 29, 30, 31, 32, 33, 34], [2], [1, 2, 3, 4], [1], [35, 36, 37, 38, 39, 40, 41, 42, 43], [2], [44, 45, 46, 47, 48, 49, 50, 51, 52], [3], [1, 2, 3, 5, 6, 7, 8, 9, 10]]
  | 53 => [[1, 19, 20, 21, 22, 23, 24, 25, 26], [1], [1, 2, 12, 13, 14, 15, 16, 17, 18], [1], [27, 28, 29, 30, 31, 32, 33, 34, 35], [2], [1, 2, 3, 4, 5], [1], [36, 37, 38, 39, 40, 41, 42, 43, 44], [2], [45, 46, 47, 48, 49, 50, 51, 52, 53], [3], [1, 2, 3, 6, 7, 8, 9, 10, 11]]
  | 54 => [[1, 20, 21, 22, 23, 24, 25, 26, 27], [1], [1, 2, 13, 14, 15, 16, 17, 18, 19], [1], [28, 29, 30, 31, 32, 33, 34, 35, 36], [2], [1, 2, 3, 4, 5, 6], [1], [37, 38, 39, 40, 41, 42, 43, 44, 45], [2], [46, 47, 48, 49, 50, 51, 52, 53, 54], [3], [1, 2, 3, 7, 8, 9, 10, 11, 12]]
  | 55 => [[1, 21, 22, 23, 24, 25, 26, 27, 28], [1], [1, 2, 14, 15, 16, 17, 18, 19, 20], [1], [29, 30, 31, 32, 33, 34, 35, 36, 37], [2], [1, 2, 3, 4, 5, 6, 7], [1], [38, 39, 40, 41, 42, 43, 44, 45, 46], [2], [47, 48, 49, 50, 51, 52, 53, 54, 55], [3], [1, 2, 3, 8, 9, 10, 11, 12, 13]]
  | 56 => [[1, 22, 23, 24, 25, 26, 27, 28, 29], [1], [1, 2, 15, 16, 17, 18, 19, 20, 21], [1], [30, 31, 32, 33, 34, 35, 36, 37, 38], [2], [1, 2, 3, 4, 5, 6, 7, 8], [1], [39, 40, 41, 42, 43, 44, 45, 46, 47], [2], [48, 49, 50, 51, 52, 53, 54, 55, 56], [3], [1, 2, 3, 9, 10, 11, 12, 13, 14]]
  | 57 => [[1, 23, 24, 25, 26, 27, 28, 29, 30], [1], [1, 2, 16, 17, 18, 19, 20, 21, 22], [1], [31, 32, 33, 34, 35, 36, 37, 38, 39], [2], [1, 2, 3, 4, 5, 6, 7, 8, 9], [1], [40, 41, 42, 43, 44, 45, 46, 47, 48], [2], [49, 50, 51, 52, 53, 54, 55, 56, 57], [3], [1, 2, 3, 10, 11, 12, 13, 14, 15]]
  | _ => []

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
lemma c9_period_base (n : ℕ) (hn : 40 ≤ n) (hh : n < 58) :
    ∃ σ, ValidSchedule 9 n σ ∧ scheduleCost σ = c9Formula n := by
  have hcheck : checkSchedule 9 n (baseMoves_c9 n) = true := by
    interval_cases n <;> decide +kernel
  have hcost : checkCost (baseMoves_c9 n) = c9Formula n := by
    interval_cases n <;> decide +kernel
  obtain ⟨hv,hc⟩ := checkSchedule_sound 9 n (baseMoves_c9 n) hcheck
  exact ⟨_,hv,hc.trans hcost⟩

lemma c9Formula_add_eighteen (n : ℕ) (hn : 25 ≤ n) :
    c9Formula (n+18) = c9Formula n + 2*(n+18) := by
  have h := Vceil_add_two_mul 9 n (by decide) (by omega)
  norm_num at h
  have hmod : (n+18)%18 = n%18 := by omega
  unfold c9Formula
  rw [hmod,h]
  omega

/-- Exact minimum over unrestricted legal schedules for all 18 residues. -/
theorem bridge_torch_c9 (n : ℕ) (hn : 40 ≤ n) : T 9 n = c9Formula n := by
  have hex : ∀ m, 40 ≤ m → ∃ σ, ValidSchedule 9 m σ ∧ scheduleCost σ = c9Formula m := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      by_cases hb : m < 58
      · exact c9_period_base m hm hb
      · have hprev : 40 ≤ m-18 := by omega
        obtain ⟨τ,hτ,hcost⟩ := ih (m-18) (by omega) hprev
        obtain ⟨σ,hσ,hσcost⟩ := block_reduction 9 m (by decide) (by omega) τ hτ
        have hshift := c9Formula_add_eighteen (m-18) (by omega)
        have hm' : m-18+18 = m := by omega
        rw [hm'] at hshift
        exact ⟨σ,hσ,by rw [hσcost,hcost]; omega⟩
  obtain ⟨σ,hσ,hcost⟩ := hex n hn
  unfold T
  refine le_antisymm (Nat.sInf_le ⟨σ,hσ,hcost⟩) ?_
  refine le_csInf (⟨c9Formula n,σ,hσ,hcost⟩ :
    {k : ℕ | ∃ τ, ValidSchedule 9 n τ ∧ scheduleCost τ = k}.Nonempty) ?_
  rintro k ⟨τ,hτ,rfl⟩
  unfold c9Formula
  split
  · rename_i h
    exact c9_residue9_lower_schedule n (by omega) h τ hτ
  · simpa using universal_lower_bound 9 n (by decide) (by omega) τ hτ

/-- The corrected ceiling written as a single integer quotient plus a
residue-class correction. -/
theorem bridge_torch_c9_closed_form (n : ℕ) (hn : 40 ≤ n) :
    T 9 n = (n*n+18*n-118)/18 + if n%18 = 9 then 1 else 0 := by
  rw [bridge_torch_c9 n hn]
  unfold c9Formula Vceil
  norm_num
  omega

/-- Exact period-18 recurrence, whenever both sizes are at least 40. -/
theorem bridge_torch_c9_period18 (n : ℕ) (hn : 58 ≤ n) :
    T 9 n = T 9 (n-18)+2*n := by
  have hprev : 40 ≤ n-18 := by omega
  have hs := c9Formula_add_eighteen (n-18) (by omega)
  have he : n-18+18 = n := by omega
  rw [he] at hs
  rw [bridge_torch_c9 n (by omega), bridge_torch_c9 (n-18) hprev, hs]

end BridgeTorchCapacity
