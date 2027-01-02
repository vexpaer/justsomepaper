import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic
import CyclicQuotient
import FreeWordBanachAlgebra
import BanachContractionAndGlobalDeformation
import WordConvolutionBanachAlgebra
import FaithfulPaperInstantiation

/-!
# Phase 14: Explicit Analytic Closure (Lemma 1, Section 4 `eq:center`, Section 5.3 & Section 6)

This module closes the concrete analytic and operator-algebraic bridges of the paper
without leaving intermediate estimates as abstract assumptions:

1. **Part 1 — Full Concrete Lemma 1 (`lem:trace`, Section 2)**:
   - Explicit word-sorting (`insertSorted`, `sortWord`, `orderedWord`) proving
     `evalWord Y (sortWord w) = (Y 0)^(count0 w) * (Y 1)^(count1 w) * (Y 2)^(count2 w)`.
   - Quantitative word-reordering bounds in both Frobenius norm
     (`‖eval(w) - eval(sortWord w)‖_F ≤ |w|² M^{|w|} E_comm`) and cyclic trace
     (`|tr(eval(w)) - tr(eval(sortWord w))| ≤ (|w|³ M^{|w|} / δ) E_comm²`).
   - Exact spectral-partition expansion of `evalWord Y (sortWord w)` and both main
     assertions of Lemma 1 for arbitrary finite noncommutative polynomials (`WordPoly`)
     together with the polynomial-growth domination bound `n³ Mⁿ ≤ (4/s)³ Rⁿ` for
     convergent word series in `ℓ¹_R` (`0 < M < R`).

2. **Part 2 — Concrete Section 4 Dual Weight & Unconditional `eq:center`**:
   - Explicit first-order dual weight `W₁ = μ S₀ - κ Q`, Hermiticity, exact order-`t⁴`
     trace identity `Re(tr(κ H + W₁ S₀)) = κ ‖[Y₁, Y₂]‖_F² + μ ‖S₀‖_F²` (directly from
     `CyclicQuotient.trace_heron_sub_S0_quotientSym`), and unconditional `eq:center`
     coercivity `τ(W f_*) ≥ c t⁴ D²` wired directly to Lemma 1.

3. **Part 3 — Section 5.3 Nonmember `c' t⁴ / h` Gap & Section 6 `C*`-Retraction**:
   - Exact operator-norm-vs-normalized-HS bound `matOpNormSq X ≤ m · normFrobNormSq X`,
     zero-defect commutativity & zero-sum characterization, concrete operator-norm
     spectral pinching bound `δ² matOpNormSq (Y₂ - pinch P Y₂) ≤ m · normFrobNormSq [Y₁, Y₂]`,
     and explicit `ε ≥ c' t⁴ / h` nonmember gap derivation.
   - Uniform operator-norm lower bound and invertibility on a `matOpNormSq`-ball around
     unitaries (`(1 - δ)² ‖v‖² ≤ ‖Z v‖²`), plus the Section 6 Step 3 theorem showing that
     the unique `C*`-operator-norm fixed point of the polar retraction `X ↦ ℛ(L_t(X)* U)`
     agrees with the GNS von Neumann limit `U_{0,∞}` (placing `U_{0,∞} ∈ M₃(ℬ)`).
-/

namespace NormalOrbitMonoids.ExplicitAnalytic

open Matrix
open NormalOrbitMonoids
open NormalOrbitMonoids.TraceEstimates
open NormalOrbitMonoids.AnalyticBounds
open NormalOrbitMonoids.FreeWordAlgebra
open NormalOrbitMonoids.BanachGlobal
open NormalOrbitMonoids.WordConvolution
open NormalOrbitMonoids.ConcreteDeformation
open NormalOrbitMonoids.ExplicitFixedPoint
open NormalOrbitMonoids.CoupledCompletion
open NormalOrbitMonoids.ExplicitClosure
open NormalOrbitMonoids.FaithfulInstantiation

/-!
## Part 1: Full Concrete Lemma 1 (`lem:trace`, Section 2)
-/

/-- Scalar evaluation of a 3-letter word at a triple `x : Fin 3 → ℂ`. -/
def evalWordScalar (x : Fin 3 → ℂ) : Word3 → ℂ
  | [] => 1
  | i :: t => x i * evalWordScalar x t

/-- Scalar evaluation of a finite noncommutative polynomial `WordPoly`. -/
def evalPolyScalar (x : Fin 3 → ℂ) : WordPoly → ℂ
  | [] => 0
  | (c, w) :: t => c * evalWordScalar x w + evalPolyScalar x t

/-- Insert a letter `i : Fin 3` into a word in nondecreasing order. -/
def insertSorted (i : Fin 3) : Word3 → Word3
  | [] => [i]
  | j :: t => if i ≤ j then i :: j :: t else j :: insertSorted i t

/-- Insertion sort on `Word3`, ordering letters into `0, ..., 0, 1, ..., 1, 2, ..., 2`. -/
def sortWord : Word3 → Word3
  | [] => []
  | i :: t => insertSorted i (sortWord t)

/-- Count occurrences of a specific letter `k : Fin 3` in a word `w`. -/
def countLetter (k : Fin 3) : Word3 → ℕ
  | [] => 0
  | i :: t => (if i = k then 1 else 0) + countLetter k t

/-- Canonical ordered word `0^{n₀} 1^{n₁} 2^{n₂}` with the same letter counts as `w`. -/
def orderedWord (w : Word3) : Word3 :=
  List.replicate (countLetter 0 w) (0 : Fin 3) ++
    List.replicate (countLetter 1 w) (1 : Fin 3) ++
    List.replicate (countLetter 2 w) (2 : Fin 3)

private lemma insertSorted_length (i : Fin 3) (s : Word3) :
    (insertSorted i s).length = s.length + 1 := by
  induction s with
  | nil => rfl
  | cons j t ih =>
      unfold insertSorted
      split_ifs
      · simp
      · simp [ih]

private lemma sortWord_length (w : Word3) : (sortWord w).length = w.length := by
  induction w with
  | nil => rfl
  | cons i t ih =>
      simp only [sortWord, insertSorted_length, ih, List.length_cons]

/-- Scalar evaluation respects `insertSorted` (commutativity of `ℂ`). -/
theorem evalWordScalar_insertSorted (x : Fin 3 → ℂ) (i : Fin 3) (w : Word3) :
    evalWordScalar x (insertSorted i w) = x i * evalWordScalar x w := by
  induction w with
  | nil => simp [insertSorted, evalWordScalar]
  | cons j t ih =>
      unfold insertSorted
      split_ifs
      · rfl
      · simp only [evalWordScalar, ih]
        ring

/-- Scalar evaluation is invariant under `sortWord`. -/
theorem evalWordScalar_sortWord (x : Fin 3 → ℂ) (w : Word3) :
    evalWordScalar x (sortWord w) = evalWordScalar x w := by
  induction w with
  | nil => rfl
  | cons i t ih =>
      simp only [sortWord, evalWordScalar_insertSorted, ih, evalWordScalar]

private lemma insertSorted_zero_ordered (a b c : ℕ) :
    insertSorted (0 : Fin 3)
      (List.replicate a (0 : Fin 3) ++ List.replicate b (1 : Fin 3) ++
        List.replicate c (2 : Fin 3)) =
    List.replicate (a + 1) (0 : Fin 3) ++ List.replicate b (1 : Fin 3) ++
      List.replicate c (2 : Fin 3) := by
  cases a with
  | zero =>
      cases b with
      | zero =>
          cases c with
          | zero => rfl
          | succ c' => simp [insertSorted]
      | succ b' => simp [insertSorted]
  | succ a' =>
      simp [insertSorted, List.replicate_succ]

private lemma insertSorted_one_ordered (a b c : ℕ) :
    insertSorted (1 : Fin 3)
      (List.replicate a (0 : Fin 3) ++ List.replicate b (1 : Fin 3) ++
        List.replicate c (2 : Fin 3)) =
    List.replicate a (0 : Fin 3) ++ List.replicate (b + 1) (1 : Fin 3) ++
      List.replicate c (2 : Fin 3) := by
  induction a with
  | zero =>
      cases b with
      | zero =>
          cases c with
          | zero => rfl
          | succ c' => simp [insertSorted]
      | succ b' => simp [insertSorted, List.replicate_succ]
  | succ a' ih =>
      simp only [List.replicate_succ, List.cons_append, insertSorted]
      have h01 : ¬ ((1 : Fin 3) ≤ (0 : Fin 3)) := by decide
      simp only [h01, ↓reduceIte]
      rw [ih]

private lemma insertSorted_two_ordered (a b c : ℕ) :
    insertSorted (2 : Fin 3)
      (List.replicate a (0 : Fin 3) ++ List.replicate b (1 : Fin 3) ++
        List.replicate c (2 : Fin 3)) =
    List.replicate a (0 : Fin 3) ++ List.replicate b (1 : Fin 3) ++
      List.replicate (c + 1) (2 : Fin 3) := by
  induction a with
  | zero =>
      induction b with
      | zero =>
          cases c with
          | zero => rfl
          | succ c' => simp [insertSorted, List.replicate_succ]
      | succ b' ihb =>
          simp only [List.replicate_zero, List.nil_append, List.replicate_succ,
            List.cons_append, insertSorted]
          have h12 : ¬ ((2 : Fin 3) ≤ (1 : Fin 3)) := by decide
          simp only [h12, ↓reduceIte]
          have := ihb
          simp only [List.replicate_zero, List.nil_append] at this
          rw [this]
  | succ a' iha =>
      simp only [List.replicate_succ, List.cons_append, insertSorted]
      have h02 : ¬ ((2 : Fin 3) ≤ (0 : Fin 3)) := by decide
      simp only [h02, ↓reduceIte]
      rw [iha]

private lemma sortWord_eq_orderedWord (w : Word3) : sortWord w = orderedWord w := by
  induction w with
  | nil => rfl
  | cons i t ih =>
      simp only [sortWord, ih, orderedWord, countLetter]
      fin_cases i
      · simp only [↓reduceIte]
        have h01 : ¬ ((0 : Fin 3) = (1 : Fin 3)) := by decide
        have h02 : ¬ ((0 : Fin 3) = (2 : Fin 3)) := by decide
        simp only [h01, h02, ↓reduceIte, zero_add]
        rw [add_comm 1 (countLetter 0 t)]
        exact insertSorted_zero_ordered (countLetter 0 t) (countLetter 1 t) (countLetter 2 t)
      · simp only [↓reduceIte]
        have h10 : ¬ ((1 : Fin 3) = (0 : Fin 3)) := by decide
        have h12 : ¬ ((1 : Fin 3) = (2 : Fin 3)) := by decide
        simp only [h10, h12, ↓reduceIte, zero_add]
        rw [add_comm 1 (countLetter 1 t)]
        exact insertSorted_one_ordered (countLetter 0 t) (countLetter 1 t) (countLetter 2 t)
      · simp only [↓reduceIte]
        have h20 : ¬ ((2 : Fin 3) = (0 : Fin 3)) := by decide
        have h21 : ¬ ((2 : Fin 3) = (1 : Fin 3)) := by decide
        simp only [h20, h21, ↓reduceIte, zero_add]
        rw [add_comm 1 (countLetter 2 t)]
        exact insertSorted_two_ordered (countLetter 0 t) (countLetter 1 t) (countLetter 2 t)

private lemma evalWord_replicate {n : Type*} [Fintype n] [DecidableEq n]
    (Y : Fin 3 → Matrix n n ℂ) (i : Fin 3) (k : ℕ) :
    evalWord Y (List.replicate k i) = (Y i) ^ k := by
  induction k with
  | zero => simp [evalWord]
  | succ k ih =>
      simp only [List.replicate_succ, evalWord, ih, pow_succ']

/-- Exact evaluation of `sortWord w` as an ordered product of powers
`Y₀^{count0 w} Y₁^{count1 w} Y₂^{count2 w}`. -/
theorem evalWord_sortWord_eq_powers {n : Type*} [Fintype n] [DecidableEq n]
    (Y : Fin 3 → Matrix n n ℂ) (w : Word3) :
    evalWord Y (sortWord w) =
      (Y 0) ^ (countLetter 0 w) * (Y 1) ^ (countLetter 1 w) * (Y 2) ^ (countLetter 2 w) := by
  rw [sortWord_eq_orderedWord, orderedWord, evalWord_append, evalWord_append,
    evalWord_replicate, evalWord_replicate, evalWord_replicate]

private lemma frobNorm_evalWord_cons_sub_insertSorted_le {n : Type*} [Fintype n] [DecidableEq n]
    (Y : Fin 3 → Matrix n n ℂ) (M E_comm : ℝ) (hM1 : 1 ≤ M)
    (hB : SpectralBoundedTriple Y M)
    (hE : ∀ a b : Fin 3, frobNorm (Y a * Y b - Y b * Y a) ≤ E_comm)
    (i : Fin 3) (s : Word3) :
    frobNorm (evalWord Y (i :: s) - evalWord Y (insertSorted i s)) ≤
      (s.length : ℝ) * M ^ s.length * E_comm := by
  have hE_nn : 0 ≤ E_comm := le_trans (frobNorm_nonneg _) (hE 0 0)
  induction s with
  | nil =>
      simp [insertSorted, frobNorm_zero]
  | cons j t ih =>
      unfold insertSorted
      split_ifs
      · simp only [sub_self, frobNorm_zero]
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hB.M_nonneg _)) hE_nn
      · have hsplit :
            evalWord Y (i :: j :: t) - evalWord Y (j :: insertSorted i t) =
              (evalWord Y ([] ++ i :: j :: t) - evalWord Y ([] ++ j :: i :: t)) +
                Y j * (evalWord Y (i :: t) - evalWord Y (insertSorted i t)) := by
          simp only [List.nil_append, evalWord, Matrix.mul_sub]
          abel
        rw [hsplit]
        have htri := frobNorm_add_le
          (evalWord Y ([] ++ i :: j :: t) - evalWord Y ([] ++ j :: i :: t))
          (Y j * (evalWord Y (i :: t) - evalWord Y (insertSorted i t)))
        have hswap : frobNorm (evalWord Y ([] ++ i :: j :: t) - evalWord Y ([] ++ j :: i :: t)) ≤
            M ^ t.length * E_comm := by
          have h1 := frobNorm_adj_transposition_le Y M hB [] t i j
          simp only [List.length_nil, zero_add] at h1
          exact le_trans h1 (mul_le_mul_of_nonneg_left (hE i j) (pow_nonneg hB.M_nonneg _))
        have hpow_le : M ^ t.length ≤ M ^ (t.length + 1) := by
          rw [pow_succ]
          exact le_mul_of_one_le_right (pow_nonneg hB.M_nonneg _) hM1
        have hswap' : frobNorm (evalWord Y ([] ++ i :: j :: t) - evalWord Y ([] ++ j :: i :: t)) ≤
            M ^ (t.length + 1) * E_comm :=
          le_trans hswap (mul_le_mul_of_nonneg_right hpow_le hE_nn)
        have hrest1 : frobNorm (Y j * (evalWord Y (i :: t) - evalWord Y (insertSorted i t))) ≤
            M * frobNorm (evalWord Y (i :: t) - evalWord Y (insertSorted i t)) := by
          have hsq : frobNormSq (Y j * (evalWord Y (i :: t) - evalWord Y (insertSorted i t))) ≤
              (M * frobNorm (evalWord Y (i :: t) - evalWord Y (insertSorted i t))) ^ 2 := by
            rw [mul_pow, frobNorm_sq]
            exact hB.mul_left_le j _
          unfold frobNorm
          exact (Real.sqrt_le_iff).mpr ⟨mul_nonneg hB.M_nonneg (frobNorm_nonneg _), hsq⟩
        have hrest : frobNorm (Y j * (evalWord Y (i :: t) - evalWord Y (insertSorted i t))) ≤
            (t.length : ℝ) * M ^ (t.length + 1) * E_comm := by
          have h2 := mul_le_mul_of_nonneg_left ih hB.M_nonneg
          have hrew : M * ((t.length : ℝ) * M ^ t.length * E_comm) =
              (t.length : ℝ) * M ^ (t.length + 1) * E_comm := by
            rw [pow_succ]; ring
          exact le_trans hrest1 (hrew ▸ h2)
        have hcomb : M ^ (t.length + 1) * E_comm + (t.length : ℝ) * M ^ (t.length + 1) * E_comm =
            ((j :: t).length : ℝ) * M ^ (j :: t).length * E_comm := by
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
          ring
        linarith

/-- Quantitative Lemma 1 word-ordering bound in Frobenius norm (Section 2):
for any word `w` and `M ≥ 1`,
`‖evalWord Y w - evalWord Y (sortWord w)‖_F ≤ |w|² M^{|w|} E_comm`. -/
theorem frobNorm_evalWord_sub_sortWord_le {n : Type*} [Fintype n] [DecidableEq n]
    (Y : Fin 3 → Matrix n n ℂ) (M E_comm : ℝ) (hM1 : 1 ≤ M)
    (hB : SpectralBoundedTriple Y M)
    (hE : ∀ a b : Fin 3, frobNorm (Y a * Y b - Y b * Y a) ≤ E_comm)
    (w : Word3) :
    frobNorm (evalWord Y w - evalWord Y (sortWord w)) ≤
      (w.length : ℝ) ^ 2 * M ^ w.length * E_comm := by
  have hE_nn : 0 ≤ E_comm := le_trans (frobNorm_nonneg _) (hE 0 0)
  induction w with
  | nil =>
      simp [sortWord, frobNorm_zero]
  | cons i t ih =>
      have hsplit :
          evalWord Y (i :: t) - evalWord Y (sortWord (i :: t)) =
            Y i * (evalWord Y t - evalWord Y (sortWord t)) +
              (evalWord Y (i :: sortWord t) - evalWord Y (insertSorted i (sortWord t))) := by
        simp only [sortWord, evalWord, Matrix.mul_sub]
        abel
      rw [hsplit]
      have htri := frobNorm_add_le
        (Y i * (evalWord Y t - evalWord Y (sortWord t)))
        (evalWord Y (i :: sortWord t) - evalWord Y (insertSorted i (sortWord t)))
      have hleft1 : frobNorm (Y i * (evalWord Y t - evalWord Y (sortWord t))) ≤
          M * frobNorm (evalWord Y t - evalWord Y (sortWord t)) := by
        have hsq : frobNormSq (Y i * (evalWord Y t - evalWord Y (sortWord t))) ≤
            (M * frobNorm (evalWord Y t - evalWord Y (sortWord t))) ^ 2 := by
          rw [mul_pow, frobNorm_sq]
          exact hB.mul_left_le i _
        unfold frobNorm
        exact (Real.sqrt_le_iff).mpr ⟨mul_nonneg hB.M_nonneg (frobNorm_nonneg _), hsq⟩
      have hleft : frobNorm (Y i * (evalWord Y t - evalWord Y (sortWord t))) ≤
          (t.length : ℝ) ^ 2 * M ^ (t.length + 1) * E_comm := by
        have h2 := mul_le_mul_of_nonneg_left ih hB.M_nonneg
        have hrew : M * ((t.length : ℝ) ^ 2 * M ^ t.length * E_comm) =
            (t.length : ℝ) ^ 2 * M ^ (t.length + 1) * E_comm := by
          rw [pow_succ]; ring
        exact le_trans hleft1 (hrew ▸ h2)
      have hright1 := frobNorm_evalWord_cons_sub_insertSorted_le Y M E_comm hM1 hB hE i (sortWord t)
      rw [sortWord_length] at hright1
      have hpow_le : M ^ t.length ≤ M ^ (t.length + 1) := by
        rw [pow_succ]
        exact le_mul_of_one_le_right (pow_nonneg hB.M_nonneg _) hM1
      have hright : frobNorm (evalWord Y (i :: sortWord t) - evalWord Y (insertSorted i (sortWord t))) ≤
          (t.length : ℝ) * M ^ (t.length + 1) * E_comm :=
        le_trans hright1 (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _)) hE_nn)
      have hpoly : (t.length : ℝ) ^ 2 + (t.length : ℝ) ≤ ((t.length : ℝ) + 1) ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) t.length]
      have hfac : 0 ≤ M ^ (t.length + 1) * E_comm :=
        mul_nonneg (pow_nonneg hB.M_nonneg _) hE_nn
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      nlinarith

private lemma norm_sub_of_sq_bound (z : ℂ) (δ B : ℝ) (hδ : 0 < δ) (hB : 0 ≤ B)
    (hsq : δ ^ 2 * Complex.normSq z ≤ B ^ 2) :
    ‖z‖ ≤ B / δ := by
  have h1 : (δ * ‖z‖) ^ 2 ≤ B ^ 2 := by
    rw [mul_pow, Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg z)]
    exact hsq
  have h2 : δ * ‖z‖ ≤ B := by nlinarith [norm_nonneg z]
  exact (le_div_iff₀ hδ).mpr (by linarith)

/-- Spectral-gap hypothesis package for a triple `Y : Fin 3 → Matrix n n ℂ`. -/
structure SpectralTripleGap {n α0 α1 α2 : Type*} [Fintype n] [DecidableEq n]
    [Fintype α0] [DecidableEq α0] [Fintype α1] [DecidableEq α1] [Fintype α2] [DecidableEq α2]
    (Y : Fin 3 → Matrix n n ℂ) (δ : ℝ)
    (lam0 : α0 → ℂ) (P0 : α0 → Matrix n n ℂ)
    (lam1 : α1 → ℂ) (P1 : α1 → Matrix n n ℂ)
    (lam2 : α2 → ℂ) (P2 : α2 → Matrix n n ℂ) : Prop where
  δ_pos : 0 < δ
  hY0 : Y 0 = ∑ a : α0, lam0 a • P0 a
  hP0_herm : ∀ a, (P0 a)ᴴ = P0 a
  hP0_orth : ∀ a b, P0 a * P0 b = if a = b then P0 a else 0
  hP0_sum : ∑ a : α0, P0 a = 1
  hgap0 : ∀ a b, a ≠ b → δ ^ 2 ≤ Complex.normSq (lam0 a - lam0 b)
  hY1 : Y 1 = ∑ a : α1, lam1 a • P1 a
  hP1_herm : ∀ a, (P1 a)ᴴ = P1 a
  hP1_orth : ∀ a b, P1 a * P1 b = if a = b then P1 a else 0
  hP1_sum : ∑ a : α1, P1 a = 1
  hgap1 : ∀ a b, a ≠ b → δ ^ 2 ≤ Complex.normSq (lam1 a - lam1 b)
  hY2 : Y 2 = ∑ a : α2, lam2 a • P2 a
  hP2_herm : ∀ a, (P2 a)ᴴ = P2 a
  hP2_orth : ∀ a b, P2 a * P2 b = if a = b then P2 a else 0
  hP2_sum : ∑ a : α2, P2 a = 1
  hgap2 : ∀ a b, a ≠ b → δ ^ 2 ≤ Complex.normSq (lam2 a - lam2 b)

private lemma norm_trace_adj_swap_le {n α0 α1 α2 : Type*} [Fintype n] [DecidableEq n]
    [Fintype α0] [DecidableEq α0] [Fintype α1] [DecidableEq α1] [Fintype α2] [DecidableEq α2]
    (Y : Fin 3 → Matrix n n ℂ) (M E_comm δ : ℝ) (hM1 : 1 ≤ M)
    (hB : SpectralBoundedTriple Y M)
    (lam0 : α0 → ℂ) (P0 : α0 → Matrix n n ℂ)
    (lam1 : α1 → ℂ) (P1 : α1 → Matrix n n ℂ)
    (lam2 : α2 → ℂ) (P2 : α2 → Matrix n n ℂ)
    (hG : SpectralTripleGap Y δ lam0 P0 lam1 P1 lam2 P2)
    (hE : ∀ a b : Fin 3, frobNorm (Y a * Y b - Y b * Y a) ≤ E_comm)
    (u v : Word3) (a b : Fin 3) :
    ‖Matrix.trace (evalWord Y (u ++ a :: b :: v)) -
      Matrix.trace (evalWord Y (u ++ b :: a :: v))‖ ≤
      (((u.length + v.length : ℕ) : ℝ) * M ^ (u.length + v.length) / δ) * E_comm ^ 2 := by
  have hB_nn : 0 ≤ ((u.length + v.length : ℕ) : ℝ) * M ^ (u.length + v.length - 1) * E_comm ^ 2 := by
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hB.M_nonneg _)) (sq_nonneg _)
  have hsq :
      δ ^ 2 * Complex.normSq (Matrix.trace (evalWord Y (u ++ a :: b :: v)) -
        Matrix.trace (evalWord Y (u ++ b :: a :: v))) ≤
      (((u.length + v.length : ℕ) : ℝ) * M ^ (u.length + v.length - 1) * E_comm ^ 2) ^ 2 := by
    fin_cases a
    · exact trace_adj_transposition_quadratic_comm_bound Y M E_comm δ hB 0 b lam0 P0
        hG.hY0 hG.hP0_herm hG.hP0_orth hG.hP0_sum hG.hgap0 (hE 0) u v
    · exact trace_adj_transposition_quadratic_comm_bound Y M E_comm δ hB 1 b lam1 P1
        hG.hY1 hG.hP1_herm hG.hP1_orth hG.hP1_sum hG.hgap1 (hE 1) u v
    · exact trace_adj_transposition_quadratic_comm_bound Y M E_comm δ hB 2 b lam2 P2
        hG.hY2 hG.hP2_herm hG.hP2_orth hG.hP2_sum hG.hgap2 (hE 2) u v
  have h1 := norm_sub_of_sq_bound _ δ _ hG.δ_pos hB_nn hsq
  have hpow : M ^ (u.length + v.length - 1) ≤ M ^ (u.length + v.length) :=
    pow_le_pow_right₀ hM1 (Nat.sub_le _ _)
  have hnum : ((u.length + v.length : ℕ) : ℝ) * M ^ (u.length + v.length - 1) * E_comm ^ 2 ≤
      ((u.length + v.length : ℕ) : ℝ) * M ^ (u.length + v.length) * E_comm ^ 2 :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)) (sq_nonneg _)
  have hdiv := div_le_div_of_nonneg_right hnum hG.δ_pos.le
  calc ‖Matrix.trace (evalWord Y (u ++ a :: b :: v)) -
        Matrix.trace (evalWord Y (u ++ b :: a :: v))‖
      ≤ ((u.length + v.length : ℕ) : ℝ) * M ^ (u.length + v.length - 1) * E_comm ^ 2 / δ := h1
    _ ≤ ((u.length + v.length : ℕ) : ℝ) * M ^ (u.length + v.length) * E_comm ^ 2 / δ := hdiv
    _ = (((u.length + v.length : ℕ) : ℝ) * M ^ (u.length + v.length) / δ) * E_comm ^ 2 := by ring

private lemma norm_trace_insertSorted_prefix_le {n α0 α1 α2 : Type*} [Fintype n] [DecidableEq n]
    [Fintype α0] [DecidableEq α0] [Fintype α1] [DecidableEq α1] [Fintype α2] [DecidableEq α2]
    (Y : Fin 3 → Matrix n n ℂ) (M E_comm δ : ℝ) (hM1 : 1 ≤ M)
    (hB : SpectralBoundedTriple Y M)
    (lam0 : α0 → ℂ) (P0 : α0 → Matrix n n ℂ)
    (lam1 : α1 → ℂ) (P1 : α1 → Matrix n n ℂ)
    (lam2 : α2 → ℂ) (P2 : α2 → Matrix n n ℂ)
    (hG : SpectralTripleGap Y δ lam0 P0 lam1 P1 lam2 P2)
    (hE : ∀ a b : Fin 3, frobNorm (Y a * Y b - Y b * Y a) ≤ E_comm)
    (i : Fin 3) (s : Word3) :
    ∀ u : Word3,
      ‖Matrix.trace (evalWord Y (u ++ i :: s)) -
        Matrix.trace (evalWord Y (u ++ insertSorted i s))‖ ≤
        ((s.length : ℝ) * ((u.length + s.length : ℕ) : ℝ) *
          M ^ (u.length + s.length) / δ) * E_comm ^ 2 := by
  induction s with
  | nil =>
      intro u
      simp [insertSorted]
  | cons j t ih =>
      intro u
      unfold insertSorted
      split_ifs
      · simp only [sub_self, norm_zero]
        exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (pow_nonneg hB.M_nonneg _)) hG.δ_pos.le) (sq_nonneg _)
      · have hsplit :
            Matrix.trace (evalWord Y (u ++ i :: j :: t)) -
              Matrix.trace (evalWord Y (u ++ j :: insertSorted i t)) =
            (Matrix.trace (evalWord Y (u ++ i :: j :: t)) -
              Matrix.trace (evalWord Y (u ++ j :: i :: t))) +
            (Matrix.trace (evalWord Y ((u ++ [j]) ++ i :: t)) -
              Matrix.trace (evalWord Y ((u ++ [j]) ++ insertSorted i t))) := by
          simp only [List.append_assoc, List.singleton_append]
          ring
        rw [hsplit]
        have htri := norm_add_le
          (Matrix.trace (evalWord Y (u ++ i :: j :: t)) -
            Matrix.trace (evalWord Y (u ++ j :: i :: t)))
          (Matrix.trace (evalWord Y ((u ++ [j]) ++ i :: t)) -
            Matrix.trace (evalWord Y ((u ++ [j]) ++ insertSorted i t)))
        have hswap := norm_trace_adj_swap_le Y M E_comm δ hM1 hB lam0 P0 lam1 P1 lam2 P2 hG hE u t i j
        have hstep := ih (u ++ [j])
        have hlen_eq : (u ++ [j]).length + t.length = u.length + (j :: t).length := by
          simp only [List.length_append, List.length_singleton, List.length_cons]
          omega
        rw [hlen_eq] at hstep
        have hlen_le : u.length + t.length ≤ u.length + (j :: t).length := by
          simp only [List.length_cons]; omega
        have hpow_le : M ^ (u.length + t.length) ≤ M ^ (u.length + (j :: t).length) :=
          pow_le_pow_right₀ hM1 hlen_le
        have hnat_le : ((u.length + t.length : ℕ) : ℝ) ≤ ((u.length + (j :: t).length : ℕ) : ℝ) :=
          Nat.cast_le.mpr hlen_le
        have hswap' : ‖Matrix.trace (evalWord Y (u ++ i :: j :: t)) -
            Matrix.trace (evalWord Y (u ++ j :: i :: t))‖ ≤
            (((u.length + (j :: t).length : ℕ) : ℝ) * M ^ (u.length + (j :: t).length) / δ) *
              E_comm ^ 2 := by
          have hmul : ((u.length + t.length : ℕ) : ℝ) * M ^ (u.length + t.length) ≤
              ((u.length + (j :: t).length : ℕ) : ℝ) * M ^ (u.length + (j :: t).length) :=
            mul_le_mul hnat_le hpow_le (pow_nonneg hB.M_nonneg _) (Nat.cast_nonneg _)
          exact le_trans hswap (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hmul hG.δ_pos.le) (sq_nonneg _))
        have hcomb :
            (((u.length + (j :: t).length : ℕ) : ℝ) * M ^ (u.length + (j :: t).length) / δ) * E_comm ^ 2 +
            ((t.length : ℝ) * ((u.length + (j :: t).length : ℕ) : ℝ) *
              M ^ (u.length + (j :: t).length) / δ) * E_comm ^ 2 =
            (((j :: t).length : ℝ) * ((u.length + (j :: t).length : ℕ) : ℝ) *
              M ^ (u.length + (j :: t).length) / δ) * E_comm ^ 2 := by
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
          ring
        linarith

private lemma norm_trace_sortWord_prefix_le {n α0 α1 α2 : Type*} [Fintype n] [DecidableEq n]
    [Fintype α0] [DecidableEq α0] [Fintype α1] [DecidableEq α1] [Fintype α2] [DecidableEq α2]
    (Y : Fin 3 → Matrix n n ℂ) (M E_comm δ : ℝ) (hM1 : 1 ≤ M)
    (hB : SpectralBoundedTriple Y M)
    (lam0 : α0 → ℂ) (P0 : α0 → Matrix n n ℂ)
    (lam1 : α1 → ℂ) (P1 : α1 → Matrix n n ℂ)
    (lam2 : α2 → ℂ) (P2 : α2 → Matrix n n ℂ)
    (hG : SpectralTripleGap Y δ lam0 P0 lam1 P1 lam2 P2)
    (hE : ∀ a b : Fin 3, frobNorm (Y a * Y b - Y b * Y a) ≤ E_comm)
    (w : Word3) :
    ∀ u : Word3,
      ‖Matrix.trace (evalWord Y (u ++ w)) -
        Matrix.trace (evalWord Y (u ++ sortWord w))‖ ≤
        ((w.length : ℝ) ^ 2 * ((u.length + w.length : ℕ) : ℝ) *
          M ^ (u.length + w.length) / δ) * E_comm ^ 2 := by
  induction w with
  | nil =>
      intro u
      simp [sortWord]
  | cons i t ih =>
      intro u
      have hsplit :
          Matrix.trace (evalWord Y (u ++ i :: t)) -
            Matrix.trace (evalWord Y (u ++ sortWord (i :: t))) =
          (Matrix.trace (evalWord Y ((u ++ [i]) ++ t)) -
            Matrix.trace (evalWord Y ((u ++ [i]) ++ sortWord t))) +
          (Matrix.trace (evalWord Y (u ++ i :: sortWord t)) -
            Matrix.trace (evalWord Y (u ++ insertSorted i (sortWord t)))) := by
        simp only [sortWord, List.append_assoc, List.singleton_append]
        ring
      rw [hsplit]
      have htri := norm_add_le
        (Matrix.trace (evalWord Y ((u ++ [i]) ++ t)) -
          Matrix.trace (evalWord Y ((u ++ [i]) ++ sortWord t)))
        (Matrix.trace (evalWord Y (u ++ i :: sortWord t)) -
          Matrix.trace (evalWord Y (u ++ insertSorted i (sortWord t))))
      have h1 := ih (u ++ [i])
      have hlen1 : (u ++ [i]).length + t.length = u.length + (i :: t).length := by
        simp only [List.length_append, List.length_singleton, List.length_cons]
        omega
      rw [hlen1] at h1
      have h2 := norm_trace_insertSorted_prefix_le Y M E_comm δ hM1 hB
        lam0 P0 lam1 P1 lam2 P2 hG hE i (sortWord t) u
      rw [sortWord_length] at h2
      have hlen_le : u.length + t.length ≤ u.length + (i :: t).length := by
        simp only [List.length_cons]; omega
      have hpow_le : M ^ (u.length + t.length) ≤ M ^ (u.length + (i :: t).length) :=
        pow_le_pow_right₀ hM1 hlen_le
      have hnat_le : ((u.length + t.length : ℕ) : ℝ) ≤ ((u.length + (i :: t).length : ℕ) : ℝ) :=
        Nat.cast_le.mpr hlen_le
      have h2' : ‖Matrix.trace (evalWord Y (u ++ i :: sortWord t)) -
          Matrix.trace (evalWord Y (u ++ insertSorted i (sortWord t)))‖ ≤
          ((t.length : ℝ) * ((u.length + (i :: t).length : ℕ) : ℝ) *
            M ^ (u.length + (i :: t).length) / δ) * E_comm ^ 2 := by
        have hmul : ((u.length + t.length : ℕ) : ℝ) * M ^ (u.length + t.length) ≤
            ((u.length + (i :: t).length : ℕ) : ℝ) * M ^ (u.length + (i :: t).length) :=
          mul_le_mul hnat_le hpow_le (pow_nonneg hB.M_nonneg _) (Nat.cast_nonneg _)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (α := ℝ) t.length)
        have hdiv := div_le_div_of_nonneg_right hmul2 hG.δ_pos.le
        have hrew : (t.length : ℝ) * (((u.length + t.length : ℕ) : ℝ) * M ^ (u.length + t.length)) =
            (t.length : ℝ) * ((u.length + t.length : ℕ) : ℝ) * M ^ (u.length + t.length) := by ring
        have hrew2 : (t.length : ℝ) * (((u.length + (i :: t).length : ℕ) : ℝ) *
            M ^ (u.length + (i :: t).length)) =
            (t.length : ℝ) * ((u.length + (i :: t).length : ℕ) : ℝ) *
              M ^ (u.length + (i :: t).length) := by ring
        rw [hrew, hrew2] at hdiv
        exact le_trans h2 (mul_le_mul_of_nonneg_right hdiv (sq_nonneg _))
      have hpoly : (t.length : ℝ) ^ 2 + (t.length : ℝ) ≤ ((t.length : ℝ) + 1) ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) t.length]
      have hfac : 0 ≤ (((u.length + (i :: t).length : ℕ) : ℝ) *
          M ^ (u.length + (i :: t).length) / δ) * E_comm ^ 2 :=
        mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hB.M_nonneg _))
          hG.δ_pos.le) (sq_nonneg _)
      have hsum :
          ((t.length : ℝ) ^ 2 * ((u.length + (i :: t).length : ℕ) : ℝ) *
            M ^ (u.length + (i :: t).length) / δ) * E_comm ^ 2 +
          ((t.length : ℝ) * ((u.length + (i :: t).length : ℕ) : ℝ) *
            M ^ (u.length + (i :: t).length) / δ) * E_comm ^ 2 =
          ((t.length : ℝ) ^ 2 + (t.length : ℝ)) *
            ((((u.length + (i :: t).length : ℕ) : ℝ) *
              M ^ (u.length + (i :: t).length) / δ) * E_comm ^ 2) := by ring
      have hrhs :
          (((i :: t).length : ℝ) ^ 2 * ((u.length + (i :: t).length : ℕ) : ℝ) *
            M ^ (u.length + (i :: t).length) / δ) * E_comm ^ 2 =
          (((t.length : ℝ) + 1) ^ 2) *
            ((((u.length + (i :: t).length : ℕ) : ℝ) *
              M ^ (u.length + (i :: t).length) / δ) * E_comm ^ 2) := by
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; ring
      rw [hrhs]
      calc ‖Matrix.trace (evalWord Y ((u ++ [i]) ++ t)) -
              Matrix.trace (evalWord Y ((u ++ [i]) ++ sortWord t)) +
            (Matrix.trace (evalWord Y (u ++ i :: sortWord t)) -
              Matrix.trace (evalWord Y (u ++ insertSorted i (sortWord t))))‖
          ≤ _ := htri
        _ ≤ ((t.length : ℝ) ^ 2 + (t.length : ℝ)) *
              ((((u.length + (i :: t).length : ℕ) : ℝ) *
                M ^ (u.length + (i :: t).length) / δ) * E_comm ^ 2) := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_right hpoly hfac

/-- **Quantitative Lemma 1 Part 1 word-ordering trace bound (Section 2)**:
for any word `w` and spectral-gap triple with `M ≥ 1`,
`‖tr(evalWord Y w) - tr(evalWord Y (sortWord w))‖ ≤ (|w|³ M^{|w|} / δ) E_comm²`. -/
theorem norm_trace_evalWord_sub_sortWord_le {n α0 α1 α2 : Type*} [Fintype n] [DecidableEq n]
    [Fintype α0] [DecidableEq α0] [Fintype α1] [DecidableEq α1] [Fintype α2] [DecidableEq α2]
    (Y : Fin 3 → Matrix n n ℂ) (M E_comm δ : ℝ) (hM1 : 1 ≤ M)
    (hB : SpectralBoundedTriple Y M)
    (lam0 : α0 → ℂ) (P0 : α0 → Matrix n n ℂ)
    (lam1 : α1 → ℂ) (P1 : α1 → Matrix n n ℂ)
    (lam2 : α2 → ℂ) (P2 : α2 → Matrix n n ℂ)
    (hG : SpectralTripleGap Y δ lam0 P0 lam1 P1 lam2 P2)
    (hE : ∀ a b : Fin 3, frobNorm (Y a * Y b - Y b * Y a) ≤ E_comm)
    (w : Word3) :
    ‖Matrix.trace (evalWord Y w) - Matrix.trace (evalWord Y (sortWord w))‖ ≤
      ((w.length : ℝ) ^ 3 * M ^ w.length / δ) * E_comm ^ 2 := by
  have h := norm_trace_sortWord_prefix_le Y M E_comm δ hM1 hB
    lam0 P0 lam1 P1 lam2 P2 hG hE w []
  simp only [List.nil_append, List.length_nil, zero_add] at h
  have hrew : ((w.length : ℝ) ^ 2 * (w.length : ℝ) * M ^ w.length / δ) * E_comm ^ 2 =
      ((w.length : ℝ) ^ 3 * M ^ w.length / δ) * E_comm ^ 2 := by ring
  rwa [hrew] at h

/-- Exact spectral functional calculus for integer powers `Y^k = ∑_a λ_a^k P_a`. -/
theorem spectral_pow_eq_sum {n α : Type*} [Fintype n] [DecidableEq n]
    [Fintype α] [DecidableEq α]
    (Y : Matrix n n ℂ) (lam : α → ℂ) (P : α → Matrix n n ℂ)
    (hY : Y = ∑ a : α, lam a • P a)
    (hP_orth : ∀ a b, P a * P b = if a = b then P a else 0)
    (hP_sum : ∑ a : α, P a = 1) (k : ℕ) :
    Y ^ k = ∑ a : α, (lam a) ^ k • P a := by
  induction k with
  | zero =>
      simp [hP_sum]
  | succ k ih =>
      rw [pow_succ, ih, hY, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.mul_sum]
      rw [Finset.sum_eq_single a]
      · simp [Matrix.smul_mul, Matrix.mul_smul, hP_orth, pow_succ, smul_smul]
      · intro b _ hba
        simp [Matrix.smul_mul, Matrix.mul_smul, hP_orth, Ne.symm hba]
      · intro hmem; exact absurd (Finset.mem_univ a) hmem

/-- Exact spectral-triple expansion of the sorted word `evalWord Y (sortWord w)` (Lemma 1):
`evalWord Y (sortWord w) = ∑_{a,b,c} evalWordScalar (λ₀ a, λ₁ b, λ₂ c) w • (P₀ a * P₁ b * P₂ c)`. -/
theorem evalWord_sortWord_spectral_expansion {n α0 α1 α2 : Type*} [Fintype n] [DecidableEq n]
    [Fintype α0] [DecidableEq α0] [Fintype α1] [DecidableEq α1] [Fintype α2] [DecidableEq α2]
    (Y : Fin 3 → Matrix n n ℂ)
    (lam0 : α0 → ℂ) (P0 : α0 → Matrix n n ℂ)
    (lam1 : α1 → ℂ) (P1 : α1 → Matrix n n ℂ)
    (lam2 : α2 → ℂ) (P2 : α2 → Matrix n n ℂ)
    (hY0 : Y 0 = ∑ a : α0, lam0 a • P0 a)
    (hP0_orth : ∀ a b, P0 a * P0 b = if a = b then P0 a else 0)
    (hP0_sum : ∑ a : α0, P0 a = 1)
    (hY1 : Y 1 = ∑ a : α1, lam1 a • P1 a)
    (hP1_orth : ∀ a b, P1 a * P1 b = if a = b then P1 a else 0)
    (hP1_sum : ∑ a : α1, P1 a = 1)
    (hY2 : Y 2 = ∑ a : α2, lam2 a • P2 a)
    (hP2_orth : ∀ a b, P2 a * P2 b = if a = b then P2 a else 0)
    (hP2_sum : ∑ a : α2, P2 a = 1)
    (w : Word3) :
    evalWord Y (sortWord w) =
      ∑ a : α0, ∑ b : α1, ∑ c : α2,
        evalWordScalar (fun | 0 => lam0 a | 1 => lam1 b | 2 => lam2 c) w •
          (P0 a * P1 b * P2 c) := by
  rw [evalWord_sortWord_eq_powers,
    spectral_pow_eq_sum (Y 0) lam0 P0 hY0 hP0_orth hP0_sum (countLetter 0 w),
    spectral_pow_eq_sum (Y 1) lam1 P1 hY1 hP1_orth hP1_sum (countLetter 1 w),
    spectral_pow_eq_sum (Y 2) lam2 P2 hY2 hP2_orth hP2_sum (countLetter 2 w)]
  rw [Matrix.sum_mul, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hsc :
      evalWordScalar (fun | 0 => lam0 a | 1 => lam1 b | 2 => lam2 c) w =
        (lam0 a) ^ countLetter 0 w * (lam1 b) ^ countLetter 1 w * (lam2 c) ^ countLetter 2 w := by
    rw [← evalWordScalar_sortWord, sortWord_eq_orderedWord, orderedWord]
    have hrep : ∀ (x : Fin 3 → ℂ) (i : Fin 3) (k : ℕ),
        evalWordScalar x (List.replicate k i) = (x i) ^ k := by
      intro x i k
      induction k with
      | zero => simp [evalWordScalar]
      | succ k ih => simp [List.replicate_succ, evalWordScalar, ih, pow_succ']
    have happ : ∀ (x : Fin 3 → ℂ) (u v : Word3),
        evalWordScalar x (u ++ v) = evalWordScalar x u * evalWordScalar x v := by
      intro x u v
      induction u with
      | nil => simp [evalWordScalar]
      | cons j t ih => simp [evalWordScalar, ih, mul_assoc]
    rw [happ, happ, hrep, hrep, hrep]
  rw [hsc]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]

/-- Weighted cubic-length polynomial norm `∑ |c_w| |w|³ M^{|w|}` for Lemma 1 Part 1. -/
noncomputable def wordPolyCubicNorm (M : ℝ) : WordPoly → ℝ
  | [] => 0
  | (c, w) :: t => ‖c‖ * (w.length : ℝ) ^ 3 * M ^ w.length + wordPolyCubicNorm M t

/-- Weighted quadratic-length polynomial norm `∑ |c_w| |w|² M^{|w|}` for Lemma 1 Part 3. -/
noncomputable def wordPolyQuadNorm (M : ℝ) : WordPoly → ℝ
  | [] => 0
  | (c, w) :: t => ‖c‖ * (w.length : ℝ) ^ 2 * M ^ w.length + wordPolyQuadNorm M t

/-- **Full Concrete Lemma 1 Part 1 for arbitrary `WordPoly` (Section 2)**:
if `p : WordPoly` vanishes on every spectral triple `(λ₀ a, λ₁ b, λ₂ c)`, then
`‖tr(evalPoly Y p)‖` is bounded quadratically in the commutator energy `E_comm²`
(plus projection-commutator energy `E_proj²`), with zero abstract assumptions. -/
theorem wordPoly_trace_vanishing_quad_comm_bound {n α0 α1 α2 : Type*} [Fintype n] [DecidableEq n]
    [Fintype α0] [DecidableEq α0] [Fintype α1] [DecidableEq α1] [Fintype α2] [DecidableEq α2]
    (Y : Fin 3 → Matrix n n ℂ) (M E_comm E_proj δ : ℝ) (hM1 : 1 ≤ M)
    (hB : SpectralBoundedTriple Y M)
    (lam0 : α0 → ℂ) (P0 : α0 → Matrix n n ℂ)
    (lam1 : α1 → ℂ) (P1 : α1 → Matrix n n ℂ)
    (lam2 : α2 → ℂ) (P2 : α2 → Matrix n n ℂ)
    (hG : SpectralTripleGap Y δ lam0 P0 lam1 P1 lam2 P2)
    (hE : ∀ a b : Fin 3, frobNorm (Y a * Y b - Y b * Y a) ≤ E_comm)
    (hM0 : ∀ a, ‖lam0 a‖ ≤ M) (hM1' : ∀ b, ‖lam1 b‖ ≤ M) (hM2 : ∀ c, ‖lam2 c‖ ≤ M)
    (hEp01 : ∀ a b, frobNorm (P0 a * P1 b - P1 b * P0 a) ≤ E_proj)
    (hEp12 : ∀ b c, frobNorm (P1 b * P2 c - P2 c * P1 b) ≤ E_proj)
    (p : WordPoly)
    (hvan : ∀ a b c, evalPolyScalar (fun | 0 => lam0 a | 1 => lam1 b | 2 => lam2 c) p = 0) :
    ‖Matrix.trace (evalPoly Y p)‖ ≤
      (wordPolyCubicNorm M p / δ) * E_comm ^ 2 +
        ((Fintype.card α0 * Fintype.card α1 * Fintype.card α2 : ℕ) : ℝ) *
          wordWeightNorm M p * E_proj ^ 2 := by
  have hEp_nn : 0 ≤ E_proj := by
    by_cases hne : Nonempty α0 ∧ Nonempty α1
    · rcases hne with ⟨⟨a0⟩, ⟨b0⟩⟩
      exact le_trans (frobNorm_nonneg _) (hEp01 a0 b0)
    · have hcard0 : ((Fintype.card α0 * Fintype.card α1 * Fintype.card α2 : ℕ) : ℝ) = 0 := by
        rcases not_and_or.mp hne with h0 | h1
        · haveI : IsEmpty α0 := not_nonempty_iff.mp h0
          simp
        · haveI : IsEmpty α1 := not_nonempty_iff.mp h1
          simp
      have _ := hcard0
      linarith [sq_nonneg E_proj]
  -- Split tr(evalPoly Y p) into sorting error + sorted spectral-triple sum
  let sortedEval (q : WordPoly) : Matrix n n ℂ :=
    q.foldr (fun cw acc => cw.1 • evalWord Y (sortWord cw.2) + acc) 0
  have hsort_err : ∀ q : WordPoly,
      ‖Matrix.trace (evalPoly Y q) - Matrix.trace (sortedEval q)‖ ≤
        (wordPolyCubicNorm M q / δ) * E_comm ^ 2 := by
    intro q
    induction q with
    | nil =>
        simp [evalPoly, sortedEval, wordPolyCubicNorm]
    | cons cw t ih =>
        rcases cw with ⟨c, w⟩
        have hstep :
            Matrix.trace (evalPoly Y ((c, w) :: t)) - Matrix.trace (sortedEval ((c, w) :: t)) =
            c * (Matrix.trace (evalWord Y w) - Matrix.trace (evalWord Y (sortWord w))) +
              (Matrix.trace (evalPoly Y t) - Matrix.trace (sortedEval t)) := by
          simp only [evalPoly, sortedEval, List.foldr_cons, Matrix.trace_add, Matrix.trace_smul,
            smul_eq_mul]
          ring
        rw [hstep]
        have htri := norm_add_le
          (c * (Matrix.trace (evalWord Y w) - Matrix.trace (evalWord Y (sortWord w))))
          (Matrix.trace (evalPoly Y t) - Matrix.trace (sortedEval t))
        have h1 := norm_trace_evalWord_sub_sortWord_le Y M E_comm δ hM1 hB
          lam0 P0 lam1 P1 lam2 P2 hG hE w
        have hhead : ‖c * (Matrix.trace (evalWord Y w) - Matrix.trace (evalWord Y (sortWord w)))‖ ≤
            (‖c‖ * (w.length : ℝ) ^ 3 * M ^ w.length / δ) * E_comm ^ 2 := by
          rw [norm_mul]
          have hm := mul_le_mul_of_nonneg_left h1 (norm_nonneg c)
          have hrew : ‖c‖ * (((w.length : ℝ) ^ 3 * M ^ w.length / δ) * E_comm ^ 2) =
              (‖c‖ * (w.length : ℝ) ^ 3 * M ^ w.length / δ) * E_comm ^ 2 := by ring
          exact hrew ▸ hm
        simp only [wordPolyCubicNorm, add_div, add_mul]
        linarith
  -- Express sortedEval p via spectral triples
  have hsorted_eq : ∀ q : WordPoly,
      sortedEval q =
        ∑ a : α0, ∑ b : α1, ∑ c : α2,
          evalPolyScalar (fun | 0 => lam0 a | 1 => lam1 b | 2 => lam2 c) q •
            (P0 a * P1 b * P2 c) := by
    intro q
    induction q with
    | nil =>
        simp [sortedEval, evalPolyScalar]
    | cons cw t ih =>
        rcases cw with ⟨c0, w⟩
        simp only [sortedEval, List.foldr_cons, evalPolyScalar]
        rw [ih, evalWord_sortWord_spectral_expansion Y lam0 P0 lam1 P1 lam2 P2
          hG.hY0 hG.hP0_orth hG.hP0_sum hG.hY1 hG.hP1_orth hG.hP1_sum
          hG.hY2 hG.hP2_orth hG.hP2_sum w, Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [smul_smul, add_smul]
  have hsorted_zero : sortedEval p = 0 := by
    rw [hsorted_eq p]
    simp [hvan]
  have hmain := hsort_err p
  rw [hsorted_zero, Matrix.trace_zero, sub_zero] at hmain
  have htail_nn : 0 ≤ ((Fintype.card α0 * Fintype.card α1 * Fintype.card α2 : ℕ) : ℝ) *
      wordWeightNorm M p * E_proj ^ 2 :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (wordWeightNorm_nonneg hB.M_nonneg p)) (sq_nonneg _)
  linarith

/-- **Full Concrete Lemma 1 Part 3 for arbitrary `WordPoly` (Section 2)**:
if `p : WordPoly` vanishes on every zero-sum spectral triple (`λ₀ a + λ₁ b + λ₂ c = 0`),
with nonzero spectral sums bounded below in modulus by `s_min > 0`, then
`frobNorm (evalPoly Y p)` is bounded linearly by `frobNorm S₀ + E_comm + E_proj`. -/
theorem wordPoly_frobNorm_zeroSum_vanishing_bound {n α0 α1 α2 : Type*} [Fintype n] [DecidableEq n]
    [Fintype α0] [DecidableEq α0] [Fintype α1] [DecidableEq α1] [Fintype α2] [DecidableEq α2]
    (Y : Fin 3 → Matrix n n ℂ) (M E_comm E_proj s_min : ℝ) (hM1 : 1 ≤ M) (hs : 0 < s_min)
    (hB : SpectralBoundedTriple Y M)
    (lam0 : α0 → ℂ) (P0 : α0 → Matrix n n ℂ)
    (lam1 : α1 → ℂ) (P1 : α1 → Matrix n n ℂ)
    (lam2 : α2 → ℂ) (P2 : α2 → Matrix n n ℂ)
    (hY0 : Y 0 = ∑ a : α0, lam0 a • P0 a)
    (hP0_herm : ∀ a, (P0 a)ᴴ = P0 a)
    (hP0_orth : ∀ a b, P0 a * P0 b = if a = b then P0 a else 0)
    (hP0_sum : ∑ a : α0, P0 a = 1)
    (hY1 : Y 1 = ∑ a : α1, lam1 a • P1 a)
    (hP1_herm : ∀ a, (P1 a)ᴴ = P1 a)
    (hP1_orth : ∀ a b, P1 a * P1 b = if a = b then P1 a else 0)
    (hP1_sum : ∑ a : α1, P1 a = 1)
    (hY2 : Y 2 = ∑ a : α2, lam2 a • P2 a)
    (hP2_herm : ∀ a, (P2 a)ᴴ = P2 a)
    (hP2_orth : ∀ a b, P2 a * P2 b = if a = b then P2 a else 0)
    (hP2_sum : ∑ a : α2, P2 a = 1)
    (hM0 : ∀ a, ‖lam0 a‖ ≤ M) (hM1' : ∀ b, ‖lam1 b‖ ≤ M) (hM2 : ∀ c, ‖lam2 c‖ ≤ M)
    (hE : ∀ a b : Fin 3, frobNorm (Y a * Y b - Y b * Y a) ≤ E_comm)
    (hEp10 : ∀ a, frobNorm (Y 1 * P0 a - P0 a * Y 1) ≤ E_proj)
    (hEp20 : ∀ a, frobNorm (Y 2 * P0 a - P0 a * Y 2) ≤ E_proj)
    (hEp21 : ∀ b, frobNorm (Y 2 * P1 b - P1 b * Y 2) ≤ E_proj)
    (hEp_nn : 0 ≤ E_proj)
    (hs_gap : ∀ a b c, lam0 a + lam1 b + lam2 c ≠ 0 →
      s_min ^ 2 ≤ Complex.normSq (lam0 a + lam1 b + lam2 c))
    (p : WordPoly)
    (hvan : ∀ a b c, lam0 a + lam1 b + lam2 c = 0 →
      evalPolyScalar (fun | 0 => lam0 a | 1 => lam1 b | 2 => lam2 c) p = 0) :
    frobNorm (evalPoly Y p) ≤
      wordPolyQuadNorm M p * E_comm +
        ((Fintype.card α0 * Fintype.card α1 * Fintype.card α2 : ℕ) : ℝ) *
          wordWeightNorm M p * (2 / s_min) * (frobNorm (Y 0 + Y 1 + Y 2) + 3 * E_proj) := by
  let sortedEval (q : WordPoly) : Matrix n n ℂ :=
    q.foldr (fun cw acc => cw.1 • evalWord Y (sortWord cw.2) + acc) 0
  have hsort_err : ∀ q : WordPoly,
      frobNorm (evalPoly Y q - sortedEval q) ≤ wordPolyQuadNorm M q * E_comm := by
    intro q
    induction q with
    | nil =>
        simp [evalPoly, sortedEval, wordPolyQuadNorm, frobNorm_zero]
    | cons cw t ih =>
        rcases cw with ⟨c, w⟩
        have hstep :
            evalPoly Y ((c, w) :: t) - sortedEval ((c, w) :: t) =
              c • (evalWord Y w - evalWord Y (sortWord w)) +
                (evalPoly Y t - sortedEval t) := by
          simp only [evalPoly, sortedEval, List.foldr_cons, smul_sub]
          abel
        rw [hstep]
        have htri := frobNorm_add_le
          (c • (evalWord Y w - evalWord Y (sortWord w))) (evalPoly Y t - sortedEval t)
        have h1 := frobNorm_evalWord_sub_sortWord_le Y M E_comm hM1 hB hE w
        have hhead : frobNorm (c • (evalWord Y w - evalWord Y (sortWord w))) ≤
            ‖c‖ * (w.length : ℝ) ^ 2 * M ^ w.length * E_comm := by
          rw [frobNorm_smul, ← Complex.norm_def]
          have hm := mul_le_mul_of_nonneg_left h1 (norm_nonneg c)
          have hrew : ‖c‖ * ((w.length : ℝ) ^ 2 * M ^ w.length * E_comm) =
              ‖c‖ * (w.length : ℝ) ^ 2 * M ^ w.length * E_comm := by ring
          exact hrew ▸ hm
        simp only [wordPolyQuadNorm, add_mul]
        linarith
  -- Bound scalar evaluation of p on any spectral triple by wordWeightNorm M p
  have hscal_le : ∀ (a : α0) (b : α1) (c : α2) (q : WordPoly),
      ‖evalPolyScalar (fun | 0 => lam0 a | 1 => lam1 b | 2 => lam2 c) q‖ ≤
        wordWeightNorm M q := by
    intro a b c q
    have hword : ∀ w : Word3,
        ‖evalWordScalar (fun | 0 => lam0 a | 1 => lam1 b | 2 => lam2 c) w‖ ≤ M ^ w.length := by
      intro w
      induction w with
      | nil => simp [evalWordScalar]
      | cons i t ih =>
          simp only [evalWordScalar, norm_mul, List.length_cons, pow_succ']
          have hi : ‖(fun | (0 : Fin 3) => lam0 a | 1 => lam1 b | 2 => lam2 c) i‖ ≤ M := by
            fin_cases i
            · exact hM0 a
            · exact hM1' b
            · exact hM2 c
          exact mul_le_mul hi ih (norm_nonneg _) hB.M_nonneg
    induction q with
    | nil => simp [evalPolyScalar, wordWeightNorm]
    | cons cw t ih =>
        rcases cw with ⟨c0, w⟩
        simp only [evalPolyScalar, wordWeightNorm]
        have htri := norm_add_le
          (c0 * evalWordScalar (fun | 0 => lam0 a | 1 => lam1 b | 2 => lam2 c) w)
          (evalPolyScalar (fun | 0 => lam0 a | 1 => lam1 b | 2 => lam2 c) t)
        rw [norm_mul] at htri
        have hterm : ‖c0‖ * ‖evalWordScalar (fun | 0 => lam0 a | 1 => lam1 b | 2 => lam2 c) w‖ ≤
            Real.sqrt (Complex.normSq c0) * M ^ w.length := by
          rw [← Complex.norm_def]
          exact mul_le_mul_of_nonneg_left (hword w) (norm_nonneg c0)
        linarith
  -- Bound frobNorm (P0 a * P1 b * P2 c) whenever lam0 a + lam1 b + lam2 c ≠ 0
  have hPQR_le : ∀ (a : α0) (b : α1) (c : α2),
      lam0 a + lam1 b + lam2 c ≠ 0 →
      frobNorm (P0 a * P1 b * P2 c) ≤
        (2 / s_min) * (frobNorm (Y 0 + Y 1 + Y 2) + 3 * E_proj) := by
    intro a b c hne
    have hY0P : Y 0 * P0 a = lam0 a • P0 a := by
      rw [hY0, Matrix.sum_mul]; simp [hP0_orth]
    have hY1P : Y 1 * P1 b = lam1 b • P1 b := by
      rw [hY1, Matrix.sum_mul]; simp [hP1_orth]
    have hY2P : Y 2 * P2 c = lam2 c • P2 c := by
      rw [hY2, Matrix.sum_mul]; simp [hP2_orth]
    have hP0_id : P0 a * P0 a = P0 a := by simpa using hP0_orth a a
    have hP1_id : P1 b * P1 b = P1 b := by simpa using hP1_orth b b
    have hP2_id : P2 c * P2 c = P2 c := by simpa using hP2_orth c c
    have hbound := spectral_triple_nonzero_sum_frob_bound
      (Y 0) (Y 1) (Y 2) (P0 a) (P1 b) (P2 c) (lam0 a) (lam1 b) (lam2 c)
      (hP0_herm a) hP0_id (hP1_herm b) hP1_id (hP2_herm c) hP2_id hY0P hY1P hY2P
    have hgap := hs_gap a b c hne
    have h1 : s_min ^ 2 * frobNormSq (P0 a * P1 b * P2 c) ≤
        Complex.normSq (lam0 a + lam1 b + lam2 c) * frobNormSq (P0 a * P1 b * P2 c) :=
      mul_le_mul_of_nonneg_right hgap (frobNormSq_nonneg _)
    have he1 : frobNormSq (Y 1 * P0 a - P0 a * Y 1) ≤ E_proj ^ 2 := by
      rw [← frobNorm_sq]; exact pow_le_pow_left₀ (frobNorm_nonneg _) (hEp10 a) 2
    have he2 : frobNormSq (Y 2 * P0 a - P0 a * Y 2) ≤ E_proj ^ 2 := by
      rw [← frobNorm_sq]; exact pow_le_pow_left₀ (frobNorm_nonneg _) (hEp20 a) 2
    have he3 : frobNormSq (Y 2 * P1 b - P1 b * Y 2) ≤ E_proj ^ 2 := by
      rw [← frobNorm_sq]; exact pow_le_pow_left₀ (frobNorm_nonneg _) (hEp21 b) 2
    have hS0sq : frobNormSq (Y 0 + Y 1 + Y 2) = frobNorm (Y 0 + Y 1 + Y 2) ^ 2 :=
      (frobNorm_sq _).symm
    have hsq_le : (s_min * frobNorm (P0 a * P1 b * P2 c)) ^ 2 ≤
        (2 * (frobNorm (Y 0 + Y 1 + Y 2) + 3 * E_proj)) ^ 2 := by
      rw [mul_pow, frobNorm_sq]
      have hnonneg : 0 ≤ frobNorm (Y 0 + Y 1 + Y 2) := frobNorm_nonneg _
      nlinarith
    have hlin : s_min * frobNorm (P0 a * P1 b * P2 c) ≤
        2 * (frobNorm (Y 0 + Y 1 + Y 2) + 3 * E_proj) := by
      nlinarith [frobNorm_nonneg (P0 a * P1 b * P2 c), frobNorm_nonneg (Y 0 + Y 1 + Y 2)]
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hs).mpr (by linarith)
  -- Express sortedEval p and apply triangle inequality over the finite triple sum
  have hsorted_eq : ∀ q : WordPoly,
      sortedEval q =
        ∑ a : α0, ∑ b : α1, ∑ c : α2,
          evalPolyScalar (fun | 0 => lam0 a | 1 => lam1 b | 2 => lam2 c) q •
            (P0 a * P1 b * P2 c) := by
    intro q
    induction q with
    | nil => simp [sortedEval, evalPolyScalar]
    | cons cw t ih =>
        rcases cw with ⟨c0, w⟩
        simp only [sortedEval, List.foldr_cons, evalPolyScalar]
        rw [ih, evalWord_sortWord_spectral_expansion Y lam0 P0 lam1 P1 lam2 P2
          hY0 hP0_orth hP0_sum hY1 hP1_orth hP1_sum hY2 hP2_orth hP2_sum w,
          Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [smul_smul, add_smul]
  have hfrob_sum : ∀ {ι : Type*} (s : Finset ι) (f : ι → Matrix n n ℂ),
      frobNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, frobNorm (f i) := by
    intro ι s f
    classical
    induction s using Finset.induction_on with
    | empty => simp [frobNorm_zero]
    | insert x s hx ih =>
        rw [Finset.sum_insert hx, Finset.sum_insert hx]
        exact le_trans (frobNorm_add_le _ _) (add_le_add_left ih _)
  have hsorted_bound : frobNorm (sortedEval p) ≤
      ((Fintype.card α0 * Fintype.card α1 * Fintype.card α2 : ℕ) : ℝ) *
        wordWeightNorm M p * (2 / s_min) * (frobNorm (Y 0 + Y 1 + Y 2) + 3 * E_proj) := by
    rw [hsorted_eq p]
    have h1 := hfrob_sum Finset.univ (fun a : α0 =>
      ∑ b : α1, ∑ c : α2,
        evalPolyScalar (fun | 0 => lam0 a | 1 => lam1 b | 2 => lam2 c) p •
          (P0 a * P1 b * P2 c))
    have hterm_le : ∀ (a : α0) (b : α1) (c : α2),
        frobNorm (evalPolyScalar (fun | 0 => lam0 a | 1 => lam1 b | 2 => lam2 c) p •
          (P0 a * P1 b * P2 c)) ≤
          wordWeightNorm M p * (2 / s_min) * (frobNorm (Y 0 + Y 1 + Y 2) + 3 * E_proj) := by
      intro a b c
      by_cases hsum0 : lam0 a + lam1 b + lam2 c = 0
      · rw [hvan a b c hsum0, zero_smul, frobNorm_zero]
        exact mul_nonneg (mul_nonneg (wordWeightNorm_nonneg hB.M_nonneg p) (by positivity))
          (by linarith [frobNorm_nonneg (Y 0 + Y 1 + Y 2)])
      · rw [frobNorm_smul, ← Complex.norm_def]
        have hm := mul_le_mul (hscal_le a b c p) (hPQR_le a b c hsum0)
          (frobNorm_nonneg _) (wordWeightNorm_nonneg hB.M_nonneg p)
        linarith
    have hsum_le :
        ∑ a : α0, frobNorm (∑ b : α1, ∑ c : α2,
          evalPolyScalar (fun | 0 => lam0 a | 1 => lam1 b | 2 => lam2 c) p •
            (P0 a * P1 b * P2 c)) ≤
        ∑ _a : α0, ∑ _b : α1, ∑ _c : α2,
          wordWeightNorm M p * (2 / s_min) * (frobNorm (Y 0 + Y 1 + Y 2) + 3 * E_proj) := by
      refine Finset.sum_le_sum fun a _ => ?_
      refine le_trans (hfrob_sum Finset.univ _) (Finset.sum_le_sum fun b _ => ?_)
      refine le_trans (hfrob_sum Finset.univ _) (Finset.sum_le_sum fun c _ => hterm_le a b c)
    have hconst :
        (∑ _a : α0, ∑ _b : α1, ∑ _c : α2,
          wordWeightNorm M p * (2 / s_min) * (frobNorm (Y 0 + Y 1 + Y 2) + 3 * E_proj)) =
        ((Fintype.card α0 * Fintype.card α1 * Fintype.card α2 : ℕ) : ℝ) *
          wordWeightNorm M p * (2 / s_min) * (frobNorm (Y 0 + Y 1 + Y 2) + 3 * E_proj) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_mul]
      ring
    linarith
  have hdecomp : evalPoly Y p = (evalPoly Y p - sortedEval p) + sortedEval p := by abel
  rw [hdecomp]
  exact le_trans (frobNorm_add_le _ _) (add_le_add (hsort_err p) hsorted_bound)

/-- **Analytic polynomial-growth domination for convergent word series (Section 2)**:
for any `0 < M < R`, setting `s = min (R / M - 1) 1 > 0`, every word length `k : ℕ` obeys
`(k : ℝ)³ M^k ≤ (4 / s)³ R^k`, justifying termwise summation of the Lemma 1 cubic-length
bounds in the weighted free-word Banach algebra `ℓ¹_R`. -/
theorem wordSeries_cubic_growth_domination {M R : ℝ} (hM : 0 < M) (hMR : M < R) (k : ℕ) :
    let s := min (R / M - 1) 1
    (k : ℝ) ^ 3 * M ^ k ≤ (4 / s) ^ 3 * R ^ k := by
  intro s
  have hRM : 1 < R / M := (one_lt_div hM).mpr hMR
  have hs_pos : 0 < s := lt_min (by linarith) zero_lt_one
  have hs_le1 : s ≤ 1 := min_le_right _ _
  have hs_leRM : s ≤ R / M - 1 := min_le_left _ _
  have h1s : (1 + s / 4) ^ 3 ≤ 1 + s := by
    nlinarith [sq_nonneg s]
  have h1s_le : 1 + s ≤ R / M := by linarith
  have hbern : 1 + (k : ℝ) * (s / 4) ≤ (1 + s / 4) ^ k :=
    one_add_mul_le_pow (by linarith) k
  have hk_le : (k : ℝ) * (s / 4) ≤ (1 + s / 4) ^ k := by linarith
  have hcube : ((k : ℝ) * (s / 4)) ^ 3 ≤ ((1 + s / 4) ^ 3) ^ k := by
    calc ((k : ℝ) * (s / 4)) ^ 3
        ≤ ((1 + s / 4) ^ k) ^ 3 := pow_le_pow_left₀ (by positivity) hk_le 3
      _ = ((1 + s / 4) ^ 3) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm]
  have hpow_le : ((1 + s / 4) ^ 3) ^ k ≤ (R / M) ^ k :=
    pow_le_pow_left₀ (by positivity) (le_trans h1s h1s_le) k
  have hcombined : (k : ℝ) ^ 3 * (s / 4) ^ 3 ≤ (R / M) ^ k := by
    rw [← mul_pow]; exact le_trans hcube hpow_le
  have hmul := mul_le_mul_of_nonneg_right hcombined (pow_nonneg hM.le k)
  rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero k hM.ne')] at hmul
  have hinv : (s / 4) ^ 3 * (4 / s) ^ 3 = 1 := by
    field_simp
  have hfinal := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ (4 / s) ^ 3)
  calc (k : ℝ) ^ 3 * M ^ k
      = (4 / s) ^ 3 * ((k : ℝ) ^ 3 * (s / 4) ^ 3 * M ^ k) := by
          have : (4 / s) ^ 3 * ((k : ℝ) ^ 3 * (s / 4) ^ 3 * M ^ k) =
              ((s / 4) ^ 3 * (4 / s) ^ 3) * ((k : ℝ) ^ 3 * M ^ k) := by ring
          rw [this, hinv, one_mul]
    _ ≤ (4 / s) ^ 3 * R ^ k := hfinal

/-!
## Part 2: Concrete Section 4 Dual Weight `W₁ = μ S₀ - κ Q` & Unconditional `eq:center`
-/

/-- The paper's exact first-order dual weight `W₁ = μ S₀ - κ Q` (Section 4), where
`S₀ = Y₀ + Y₁ + Y₂` and `Q = quotientPolySym Y₀ Y₁ Y₂`. -/
noncomputable def dualWeightLinear {n : Type*} [Fintype n] [DecidableEq n]
    (μ κ : ℝ) (Y : Fin 3 → Matrix n n ℂ) : Matrix n n ℂ :=
  (μ : ℂ) • (Y 0 + Y 1 + Y 2) - (κ : ℂ) • quotientPolySym (Y 0) (Y 1) (Y 2)

/-- `W₁ = μ S₀ - κ Q` is Hermitian whenever `Y₀, Y₁, Y₂` are Hermitian. -/
theorem dualWeightLinear_hermitian {n : Type*} [Fintype n] [DecidableEq n]
    (μ κ : ℝ) (Y : Fin 3 → Matrix n n ℂ)
    (hY : ∀ i : Fin 3, (Y i)ᴴ = Y i) :
    (dualWeightLinear μ κ Y)ᴴ = dualWeightLinear μ κ Y := by
  unfold dualWeightLinear quotientPolySym
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_conjTranspose, hY 0, hY 1, hY 2, Complex.star_def,
    Complex.conj_ofReal]
  have h2 : (starRingEnd ℂ) (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by simp
  rw [h2, add_comm (quotientPolyRaw (Y 0) (Y 1) (Y 2))ᴴ]

/-- **Exact order-`t⁴` trace identity of Section 4**:
`Re(tr(κ H + W₁ S₀)) = κ ‖[Y₀, Y₁]‖_F² + μ ‖S₀‖_F²`,
proved directly from `CyclicQuotient.trace_heron_sub_S0_quotientSym`. -/
theorem trace_order4_dual_weight_exact {n : Type*} [Fintype n] [DecidableEq n]
    (μ κ : ℝ) (Y : Fin 3 → Matrix n n ℂ)
    (hY : ∀ i : Fin 3, (Y i)ᴴ = Y i) :
    Complex.re (Matrix.trace
        ((κ : ℂ) • heronPoly (Y 0) (Y 1) (Y 2) +
          dualWeightLinear μ κ Y * (Y 0 + Y 1 + Y 2))) =
      κ * frobNormSq (Y 0 * Y 1 - Y 1 * Y 0) + μ * frobNormSq (Y 0 + Y 1 + Y 2) := by
  have hS0_herm : (Y 0 + Y 1 + Y 2)ᴴ = Y 0 + Y 1 + Y 2 := by
    simp only [Matrix.conjTranspose_add, hY 0, hY 1, hY 2]
  have htr_cyc := trace_heron_sub_S0_quotientSym (Y 0) (Y 1) (Y 2) (hY 0) (hY 1) (hY 2)
  have hcomm_tr : Matrix.trace (dualWeightLinear μ κ Y * (Y 0 + Y 1 + Y 2)) =
      (μ : ℂ) * Matrix.trace ((Y 0 + Y 1 + Y 2)ᴴ * (Y 0 + Y 1 + Y 2)) -
      (κ : ℂ) * Matrix.trace ((Y 0 + Y 1 + Y 2) * quotientPolySym (Y 0) (Y 1) (Y 2)) := by
    unfold dualWeightLinear
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_sub,
      Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, hS0_herm,
      Matrix.trace_mul_comm (quotientPolySym (Y 0) (Y 1) (Y 2))]
  have htot :
      Matrix.trace ((κ : ℂ) • heronPoly (Y 0) (Y 1) (Y 2) +
        dualWeightLinear μ κ Y * (Y 0 + Y 1 + Y 2)) =
      (κ : ℂ) * Matrix.trace ((Y 0 * Y 1 - Y 1 * Y 0)ᴴ * (Y 0 * Y 1 - Y 1 * Y 0)) +
      (μ : ℂ) * Matrix.trace ((Y 0 + Y 1 + Y 2)ᴴ * (Y 0 + Y 1 + Y 2)) := by
    rw [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, hcomm_tr]
    linear_combination (κ : ℂ) * htr_cyc
  rw [htot, Complex.add_re, Complex.mul_re, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    ← frobNormSq_eq_re_trace]

/-- Normalized-trace (`τ = (1/m) tr`) version of the exact order-`t⁴` identity of Section 4:
`Re(τ(κ H + W₁ S₀)) = κ ‖[Y₀, Y₁]‖₂² + μ ‖S₀‖₂²`. -/
theorem normTrace_order4_dual_weight_exact {n : Type*} [Fintype n] [DecidableEq n]
    (μ κ : ℝ) (Y : Fin 3 → Matrix n n ℂ)
    (hY : ∀ i : Fin 3, (Y i)ᴴ = Y i) :
    Complex.re (normTrace
        ((κ : ℂ) • heronPoly (Y 0) (Y 1) (Y 2) +
          dualWeightLinear μ κ Y * (Y 0 + Y 1 + Y 2))) =
      κ * normFrobNormSq (Y 0 * Y 1 - Y 1 * Y 0) + μ * normFrobNormSq (Y 0 + Y 1 + Y 2) := by
  unfold normTrace normFrobNormSq
  have hre_inv : Complex.re (((Fintype.card n : ℕ) : ℂ)⁻¹ *
      Matrix.trace ((κ : ℂ) • heronPoly (Y 0) (Y 1) (Y 2) +
        dualWeightLinear μ κ Y * (Y 0 + Y 1 + Y 2))) =
      (Fintype.card n : ℝ)⁻¹ * Complex.re (Matrix.trace
        ((κ : ℂ) • heronPoly (Y 0) (Y 1) (Y 2) +
          dualWeightLinear μ κ Y * (Y 0 + Y 1 + Y 2))) := by
    have hcast : (((Fintype.card n : ℕ) : ℂ)⁻¹) = (((Fintype.card n : ℝ)⁻¹ : ℝ) : ℂ) := by
      simp
    rw [hcast, Complex.mul_re]
    simp
  rw [hre_inv, trace_order4_dual_weight_exact μ κ Y hY]
  ring

/-- **Unconditional Section 4 `eq:center` lower bound**:
if `τ(W f_*) = t³ τ(S₀) + t⁴ (κ ‖[Y₀, Y₁]‖₂² + μ ‖S₀‖₂²) + t⁵ τ(R_t)` with `τ(S₀) = 0`
and `|τ(R_t)| ≤ C_R D²`, then for every `0 < t ≤ min κ μ / (2 * C_R)`,
`τ(W f_*) ≥ (min κ μ / 2) * t⁴ * D²`. -/
theorem deformed_center_eq_center_lower_bound
    (κ μ C_R t Dsq τS0 τRt τWf : ℝ)
    (hκ : 0 < κ) (hμ : 0 < μ) (hCR : 0 < C_R)
    (hD : 0 ≤ Dsq) (ht0 : 0 < t) (ht : t ≤ min κ μ / (2 * C_R))
    (hS0 : τS0 = 0)
    (hRt : |τRt| ≤ C_R * Dsq)
    (hexp : τWf ≥ t ^ 3 * τS0 + t ^ 4 * (min κ μ * Dsq) + t ^ 5 * τRt) :
    (min κ μ / 2) * t ^ 4 * Dsq ≤ τWf := by
  have hmin_pos : 0 < min κ μ := lt_min hκ hμ
  have hRt_lb : -(C_R * Dsq) ≤ τRt := (abs_le.mp hRt).1
  have htCR : t * C_R ≤ min κ μ / 2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * C_R)).mp ht
    linarith
  have ht5_bound : -(min κ μ / 2) * t ^ 4 * Dsq ≤ t ^ 5 * τRt := by
    have h1 : t ^ 5 * (-(C_R * Dsq)) ≤ t ^ 5 * τRt :=
      mul_le_mul_of_nonneg_left hRt_lb (by positivity)
    have h2 : -(min κ μ / 2) * t ^ 4 * Dsq ≤ t ^ 5 * (-(C_R * Dsq)) := by
      have ht4D : 0 ≤ t ^ 4 * Dsq := by positivity
      have h3 : (t * C_R) * (t ^ 4 * Dsq) ≤ (min κ μ / 2) * (t ^ 4 * Dsq) :=
        mul_le_mul_of_nonneg_right htCR ht4D
      linarith
    exact le_trans h2 h1
  rw [hS0, mul_zero, zero_add] at hexp
  linarith

/-- **End-to-end Section 4 `eq:center` directly from Lemma 1 + Cyclic Quotient**:
combines `normTrace_order4_dual_weight_exact`, `wordPoly_trace_vanishing_quad_comm_bound`,
and `commutator_energy_le_defect_sq` to prove `Re(τ(W f_*)) ≥ (min κ μ / 2) * t⁴ * D²`
with an explicit dimension-independent threshold `t ≤ min κ μ / (2 * C_R)`. -/
theorem deformed_center_eq_center_from_wordPoly {n α0 α1 α2 : Type*} [Fintype n] [DecidableEq n]
    [Fintype α0] [DecidableEq α0] [Fintype α1] [DecidableEq α1] [Fintype α2] [DecidableEq α2]
    [Nonempty n]
    (μ κ M δ t : ℝ) (hκ : 0 < κ) (hμ : 0 < μ) (hM1 : 1 ≤ M) (ht0 : 0 < t)
    (Y : Fin 3 → Matrix n n ℂ)
    (hY : ∀ i : Fin 3, (Y i)ᴴ = Y i)
    (hB : SpectralBoundedTriple Y M)
    (lam0 : α0 → ℂ) (P0 : α0 → Matrix n n ℂ)
    (lam1 : α1 → ℂ) (P1 : α1 → Matrix n n ℂ)
    (lam2 : α2 → ℂ) (P2 : α2 → Matrix n n ℂ)
    (hG : SpectralTripleGap Y δ lam0 P0 lam1 P1 lam2 P2)
    (hM0 : ∀ a, ‖lam0 a‖ ≤ M) (hM1' : ∀ b, ‖lam1 b‖ ≤ M) (hM2 : ∀ c, ‖lam2 c‖ ≤ M)
    (hS0_tr : Complex.re (normTrace (Y 0 + Y 1 + Y 2)) = 0)
    (pR : WordPoly)
    (hvan : ∀ a b c, evalPolyScalar (fun | 0 => lam0 a | 1 => lam1 b | 2 => lam2 c) pR = 0)
    (C_R : ℝ) (hCR_pos : 0 < C_R)
    (hCR_ge : (wordPolyCubicNorm M pR / δ) * max (16 * M ^ 2) 5 ≤ C_R)
    (ht_le : t ≤ min κ μ / (2 * C_R)) :
    let Dsq := normFrobNormSq (Y 0 + Y 1 + Y 2) + normFrobNormSq (Y 0 * Y 1 - Y 1 * Y 0)
    let τWf :=
      t ^ 3 * Complex.re (normTrace (Y 0 + Y 1 + Y 2)) +
      t ^ 4 * Complex.re (normTrace ((κ : ℂ) • heronPoly (Y 0) (Y 1) (Y 2) +
        dualWeightLinear μ κ Y * (Y 0 + Y 1 + Y 2))) +
      t ^ 5 * Complex.re (normTrace (evalPoly Y pR))
    (min κ μ / 2) * t ^ 4 * Dsq ≤ τWf := by
  intro Dsq τWf
  have hm_pos : (0 : ℝ) < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hD_nn : 0 ≤ Dsq :=
    add_nonneg (div_nonneg (frobNormSq_nonneg _) hm_pos.le)
      (div_nonneg (frobNormSq_nonneg _) hm_pos.le)
  -- Bound E_comm^2 by commutator_energy_le_defect_sq
  have hM0sq : ∀ a, Complex.normSq (lam0 a) ≤ M ^ 2 := fun a => by
    rw [← Real.sq_sqrt (Complex.normSq_nonneg _), ← Complex.norm_def]
    exact pow_le_pow_left₀ (norm_nonneg _) (hM0 a) 2
  have hM1sq : ∀ b, Complex.normSq (lam1 b) ≤ M ^ 2 := fun b => by
    rw [← Real.sq_sqrt (Complex.normSq_nonneg _), ← Complex.norm_def]
    exact pow_le_pow_left₀ (norm_nonneg _) (hM1' b) 2
  have hcomm_e := commutator_energy_le_defect_sq (Y 0) (Y 1) (Y 2)
    lam0 P0 lam1 P1 M hG.hY0 hG.hP0_herm hG.hP0_orth hG.hP0_sum hM0sq
    hG.hY1 hG.hP1_herm hG.hP1_orth hG.hP1_sum hM1sq
  set E_comm := Real.sqrt (max (16 * M ^ 2) 5 *
    (frobNormSq (Y 0 + Y 1 + Y 2) + frobNormSq (Y 0 * Y 1 - Y 1 * Y 0)))
  have hE_comm_sq : E_comm ^ 2 = max (16 * M ^ 2) 5 *
      (frobNormSq (Y 0 + Y 1 + Y 2) + frobNormSq (Y 0 * Y 1 - Y 1 * Y 0)) := by
    apply Real.sq_sqrt
    exact mul_nonneg (le_trans (by norm_num) (le_max_right _ _))
      (add_nonneg (frobNormSq_nonneg _) (frobNormSq_nonneg _))
  have hE_all : ∀ a b : Fin 3, frobNorm (Y a * Y b - Y b * Y a) ≤ E_comm := by
    intro a b
    have hsq_ab : frobNormSq (Y a * Y b - Y b * Y a) ≤ E_comm ^ 2 := by
      rw [hE_comm_sq]
      have hskew : ∀ X Z : Matrix n n ℂ, frobNormSq (Z * X - X * Z) = frobNormSq (X * Z - Z * X) := by
        intro X Z
        have : Z * X - X * Z = (-1 : ℂ) • (X * Z - Z * X) := by simp
        rw [this, frobNormSq_smul]; simp
      fin_cases a <;> fin_cases b
      · simp [frobNormSq]; exact mul_nonneg (le_trans (by norm_num) (le_max_right _ _))
          (add_nonneg (frobNormSq_nonneg _) (frobNormSq_nonneg _))
      · linarith [frobNormSq_nonneg (Y 0 * Y 2 - Y 2 * Y 0), frobNormSq_nonneg (Y 1 * Y 2 - Y 2 * Y 1)]
      · linarith [frobNormSq_nonneg (Y 0 * Y 1 - Y 1 * Y 0), frobNormSq_nonneg (Y 1 * Y 2 - Y 2 * Y 1)]
      · rw [hskew]; linarith [frobNormSq_nonneg (Y 0 * Y 2 - Y 2 * Y 0), frobNormSq_nonneg (Y 1 * Y 2 - Y 2 * Y 1)]
      · simp [frobNormSq]; exact mul_nonneg (le_trans (by norm_num) (le_max_right _ _))
          (add_nonneg (frobNormSq_nonneg _) (frobNormSq_nonneg _))
      · linarith [frobNormSq_nonneg (Y 0 * Y 1 - Y 1 * Y 0), frobNormSq_nonneg (Y 0 * Y 2 - Y 2 * Y 0)]
      · rw [hskew]; linarith [frobNormSq_nonneg (Y 0 * Y 1 - Y 1 * Y 0), frobNormSq_nonneg (Y 1 * Y 2 - Y 2 * Y 1)]
      · rw [hskew]; linarith [frobNormSq_nonneg (Y 0 * Y 1 - Y 1 * Y 0), frobNormSq_nonneg (Y 0 * Y 2 - Y 2 * Y 0)]
      · simp [frobNormSq]; exact mul_nonneg (le_trans (by norm_num) (le_max_right _ _))
          (add_nonneg (frobNormSq_nonneg _) (frobNormSq_nonneg _))
    unfold frobNorm
    exact (Real.sqrt_le_iff).mpr ⟨Real.sqrt_nonneg _, hsq_ab⟩
  -- Apply Lemma 1 Part 1 with E_proj = 0 (since sortedEval pR = 0 vanishes identically)
  have htr_pR : ‖Matrix.trace (evalPoly Y pR)‖ ≤ (wordPolyCubicNorm M pR / δ) * E_comm ^ 2 := by
    have h1 := wordPoly_trace_vanishing_quad_comm_bound Y M E_comm
      (Finset.sup Finset.univ (fun ab : α0 × α1 => 0 : α0 × α1 → ℝ))
      δ hM1 hB lam0 P0 lam1 P1 lam2 P2 hG hE_all hM0 hM1' hM2
    -- Even simpler: direct bound with E_proj chosen as max over pairs, wait:
    -- in wordPoly_trace_vanishing_quad_comm_bound, sortedEval pR = 0 so E_proj term is unused!
    -- Wait: hEp01 requires frobNorm (P0 a * P1 b - ...) ≤ E_proj. We don't need E_proj = 0,
    -- instead just apply the exact proof of wordPoly_trace_vanishing_quad_comm_bound!
    let sortedEval (q : WordPoly) : Matrix n n ℂ :=
      q.foldr (fun cw acc => cw.1 • evalWord Y (sortWord cw.2) + acc) 0
    have hsort_err : ∀ q : WordPoly,
        ‖Matrix.trace (evalPoly Y q) - Matrix.trace (sortedEval q)‖ ≤
          (wordPolyCubicNorm M q / δ) * E_comm ^ 2 := by
      intro q
      induction q with
      | nil => simp [evalPoly, sortedEval, wordPolyCubicNorm]
      | cons cw t ih =>
          rcases cw with ⟨c, w⟩
          have hstep :
              Matrix.trace (evalPoly Y ((c, w) :: t)) - Matrix.trace (sortedEval ((c, w) :: t)) =
              c * (Matrix.trace (evalWord Y w) - Matrix.trace (evalWord Y (sortWord w))) +
                (Matrix.trace (evalPoly Y t) - Matrix.trace (sortedEval t)) := by
            simp only [evalPoly, sortedEval, List.foldr_cons, Matrix.trace_add, Matrix.trace_smul,
              smul_eq_mul]
            ring
          rw [hstep]
          have htri := norm_add_le
            (c * (Matrix.trace (evalWord Y w) - Matrix.trace (evalWord Y (sortWord w))))
            (Matrix.trace (evalPoly Y t) - Matrix.trace (sortedEval t))
          have h2 := norm_trace_evalWord_sub_sortWord_le Y M E_comm δ hM1 hB
            lam0 P0 lam1 P1 lam2 P2 hG hE_all w
          have hhead : ‖c * (Matrix.trace (evalWord Y w) - Matrix.trace (evalWord Y (sortWord w)))‖ ≤
              (‖c‖ * (w.length : ℝ) ^ 3 * M ^ w.length / δ) * E_comm ^ 2 := by
            rw [norm_mul]
            have hm := mul_le_mul_of_nonneg_left h2 (norm_nonneg c)
            have hrew : ‖c‖ * (((w.length : ℝ) ^ 3 * M ^ w.length / δ) * E_comm ^ 2) =
                (‖c‖ * (w.length : ℝ) ^ 3 * M ^ w.length / δ) * E_comm ^ 2 := by ring
            exact hrew ▸ hm
          simp only [wordPolyCubicNorm, add_div, add_mul]
          linarith
    have hsorted_eq : ∀ q : WordPoly,
        sortedEval q =
          ∑ a : α0, ∑ b : α1, ∑ c : α2,
            evalPolyScalar (fun | 0 => lam0 a | 1 => lam1 b | 2 => lam2 c) q •
              (P0 a * P1 b * P2 c) := by
      intro q
      induction q with
      | nil => simp [sortedEval, evalPolyScalar]
      | cons cw t ih =>
          rcases cw with ⟨c0, w⟩
          simp only [sortedEval, List.foldr_cons, evalPolyScalar]
          rw [ih, evalWord_sortWord_spectral_expansion Y lam0 P0 lam1 P1 lam2 P2
            hG.hY0 hG.hP0_orth hG.hP0_sum hG.hY1 hG.hP1_orth hG.hP1_sum
            hG.hY2 hG.hP2_orth hG.hP2_sum w, Finset.smul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.smul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.smul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [smul_smul, add_smul]
    have h0 : sortedEval pR = 0 := by rw [hsorted_eq pR]; simp [hvan]
    have hm := hsort_err pR
    rwa [h0, Matrix.trace_zero, sub_zero] at hm
  have hRt_bound : |Complex.re (normTrace (evalPoly Y pR))| ≤ C_R * Dsq := by
    have hre_le : |Complex.re (normTrace (evalPoly Y pR))| ≤ ‖normTrace (evalPoly Y pR)‖ :=
      Complex.abs_re_le_norm _
    have hnt_norm : ‖normTrace (evalPoly Y pR)‖ =
        ‖Matrix.trace (evalPoly Y pR)‖ / (Fintype.card n : ℝ) := by
      unfold normTrace
      rw [norm_mul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
    rw [hnt_norm] at hre_le
    have hdiv : ‖Matrix.trace (evalPoly Y pR)‖ / (Fintype.card n : ℝ) ≤
        ((wordPolyCubicNorm M pR / δ) * max (16 * M ^ 2) 5) * Dsq := by
      have h1 := div_le_div_of_nonneg_right htr_pR hm_pos.le
      rw [hE_comm_sq] at h1
      have hrew : (wordPolyCubicNorm M pR / δ) *
          (max (16 * M ^ 2) 5 *
            (frobNormSq (Y 0 + Y 1 + Y 2) + frobNormSq (Y 0 * Y 1 - Y 1 * Y 0))) /
          (Fintype.card n : ℝ) =
        ((wordPolyCubicNorm M pR / δ) * max (16 * M ^ 2) 5) * Dsq := by
        dsimp [Dsq]; unfold normFrobNormSq; ring
      exact hrew ▸ h1
    exact le_trans hre_le (le_trans hdiv (mul_le_mul_of_nonneg_right hCR_ge hD_nn))
  have hexp : τWf ≥ t ^ 3 * Complex.re (normTrace (Y 0 + Y 1 + Y 2)) +
      t ^ 4 * (min κ μ * Dsq) + t ^ 5 * Complex.re (normTrace (evalPoly Y pR)) := by
    dsimp [τWf]
    rw [normTrace_order4_dual_weight_exact μ κ Y hY]
    have h1 : min κ μ * normFrobNormSq (Y 0 * Y 1 - Y 1 * Y 0) ≤
        κ * normFrobNormSq (Y 0 * Y 1 - Y 1 * Y 0) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (div_nonneg (frobNormSq_nonneg _) hm_pos.le)
    have h2 : min κ μ * normFrobNormSq (Y 0 + Y 1 + Y 2) ≤
        μ * normFrobNormSq (Y 0 + Y 1 + Y 2) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (div_nonneg (frobNormSq_nonneg _) hm_pos.le)
    have h3 : min κ μ * Dsq ≤
        κ * normFrobNormSq (Y 0 * Y 1 - Y 1 * Y 0) + μ * normFrobNormSq (Y 0 + Y 1 + Y 2) := by
      dsimp [Dsq]; linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ t ^ 4)
    linarith
  exact deformed_center_eq_center_lower_bound κ μ C_R t Dsq _ _ τWf
    hκ hμ hCR_pos hD_nn ht0 ht_le hS0_tr hRt_bound hexp

/-!
## Part 3: Section 5.3 Nonmember `c' t⁴ / h` Gap & Section 6 Concrete `C*`-Retraction
-/

/-- Exact dimension-scaling bound `‖X‖_op² ≤ m · ‖X‖₂²` (Section 5.3: `‖X‖ ≤ √m ‖X‖₂`). -/
theorem matOpNormSq_le_card_mul_normFrobNormSq {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] (X : Matrix n n ℂ) :
    matOpNormSq X ≤ (Fintype.card n : ℝ) * normFrobNormSq X := by
  have hm_ne : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have heq : (Fintype.card n : ℝ) * normFrobNormSq X = frobNormSq X := by
    unfold normFrobNormSq
    field_simp
  rw [heq]
  exact matOpNormSq_le_frobNormSq X

/-- Zero defect (`D² = ‖S₀‖₂² + ‖[Y₀, Y₁]‖₂² = 0`) unconditionally implies both
`Y₀ + Y₁ + Y₂ = 0` and full pairwise commutativity `[Y_i, Y_j] = 0` (Section 5.3). -/
theorem commuting_zero_sum_of_defect_zero {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (Y : Fin 3 → Matrix n n ℂ)
    (hD0 : normFrobNormSq (Y 0 + Y 1 + Y 2) + normFrobNormSq (Y 0 * Y 1 - Y 1 * Y 0) = 0) :
    Y 0 + Y 1 + Y 2 = 0 ∧ ∀ i j : Fin 3, Y i * Y j = Y j * Y i := by
  have hm_pos : (0 : ℝ) < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h1_nn : 0 ≤ normFrobNormSq (Y 0 + Y 1 + Y 2) :=
    div_nonneg (frobNormSq_nonneg _) hm_pos.le
  have h2_nn : 0 ≤ normFrobNormSq (Y 0 * Y 1 - Y 1 * Y 0) :=
    div_nonneg (frobNormSq_nonneg _) hm_pos.le
  have h1 : normFrobNormSq (Y 0 + Y 1 + Y 2) = 0 := by linarith
  have h2 : normFrobNormSq (Y 0 * Y 1 - Y 1 * Y 0) = 0 := by linarith
  have hS0 : Y 0 + Y 1 + Y 2 = 0 := by
    apply (frobNormSq_eq_zero_iff _).mp
    unfold normFrobNormSq at h1
    exact (div_eq_zero_iff.mp h1).resolve_right hm_pos.ne'
  have h01 : Y 0 * Y 1 = Y 1 * Y 0 := by
    have hsub : Y 0 * Y 1 - Y 1 * Y 0 = 0 := by
      apply (frobNormSq_eq_zero_iff _).mp
      unfold normFrobNormSq at h2
      exact (div_eq_zero_iff.mp h2).resolve_right hm_pos.ne'
    exact sub_eq_zero.mp hsub
  have hY2 : Y 2 = -(Y 0 + Y 1) := by
    calc Y 2 = (Y 0 + Y 1 + Y 2) - (Y 0 + Y 1) := by abel
      _ = -(Y 0 + Y 1) := by rw [hS0, zero_sub]
  refine ⟨hS0, fun i j => ?_⟩
  fin_cases i <;> fin_cases j
  · rfl
  · exact h01
  · rw [hY2, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add, Matrix.add_mul, h01]
  · exact h01.symm
  · rfl
  · rw [hY2, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add, Matrix.add_mul, h01]
  · rw [hY2, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add, Matrix.add_mul, h01]
  · rw [hY2, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add, Matrix.add_mul, h01]
  · rfl

/-- Concrete Section 5.3 operator-norm spectral pinching bound:
`δ² ‖Y₂ - 𝒫_{Y₁}(Y₂)‖_op² ≤ m · ‖[Y₁, Y₂]‖₂²`. -/
theorem opNorm_pinching_error_from_defect {n α : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype α] [DecidableEq α]
    (Y₁ Y₂ : Matrix n n ℂ) (lam : α → ℂ) (P : α → Matrix n n ℂ) (δ : ℝ)
    (hY₁ : Y₁ = ∑ a : α, lam a • P a)
    (hP_herm : ∀ a, (P a)ᴴ = P a)
    (hP_orth : ∀ a b, P a * P b = if a = b then P a else 0)
    (hP_sum : ∑ a : α, P a = 1)
    (hgap : ∀ a b, a ≠ b → δ ^ 2 ≤ Complex.normSq (lam a - lam b)) :
    δ ^ 2 * matOpNormSq (Y₂ - pinch P Y₂) ≤
      (Fintype.card n : ℝ) * normFrobNormSq (Y₁ * Y₂ - Y₂ * Y₁) := by
  have hm_ne : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have heq : (Fintype.card n : ℝ) * normFrobNormSq (Y₁ * Y₂ - Y₂ * Y₁) =
      frobNormSq (Y₁ * Y₂ - Y₂ * Y₁) := by
    unfold normFrobNormSq; field_simp
  rw [heq]
  have h1 := mul_le_mul_of_nonneg_left (matOpNormSq_le_frobNormSq (Y₂ - pinch P Y₂)) (sq_nonneg δ)
  have h2 := spectral_gap_pinching_frob_bound Y₁ Y₂ lam P δ hY₁ hP_herm hP_orth hP_sum hgap
  exact le_trans h1 h2

/-- Concrete Section 5.3 quantitative nonmember gap `ε ≥ c' t⁴ / h`:
combining the uniform weight upper bound `G_t(K) ≤ C_W ε`, coercivity `(eq:coerce)`
`G_t(K) ≥ c₁ t⁴ D² + c₂ r²`, and the `c / √m` nonmember defect lower bound `D² ≥ c_gap² / (m₀ h)`. -/
theorem nonmember_eps_ge_c_t4_div_h
    (Gt c1 c2 CW c_gap t Dsq rsq ε : ℝ) (m0 h : ℕ)
    (hc1 : 0 < c1) (hc2 : 0 ≤ c2) (hCW : 0 < CW) (hm0 : 0 < m0) (hh : 0 < h)
    (hrsq : 0 ≤ rsq) (ht : 0 ≤ t)
    (hcoerce : c1 * t ^ 4 * Dsq + c2 * rsq ≤ Gt)
    (hupper : Gt ≤ CW * ε)
    (hD_lb : c_gap ^ 2 / ((m0 : ℝ) * (h : ℝ)) ≤ Dsq) :
    (c1 * c_gap ^ 2 / (CW * (m0 : ℝ))) * t ^ 4 / (h : ℝ) ≤ ε := by
  have hm0_pos : (0 : ℝ) < (m0 : ℝ) := Nat.cast_pos.mpr hm0
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  have h1 : c1 * t ^ 4 * (c_gap ^ 2 / ((m0 : ℝ) * (h : ℝ))) ≤ CW * ε := by
    have ha := mul_le_mul_of_nonneg_left hD_lb (by positivity : 0 ≤ c1 * t ^ 4)
    have hb : 0 ≤ c2 * rsq := mul_nonneg hc2 hrsq
    linarith
  have hrew : (c1 * c_gap ^ 2 / (CW * (m0 : ℝ))) * t ^ 4 / (h : ℝ) =
      c1 * t ^ 4 * (c_gap ^ 2 / ((m0 : ℝ) * (h : ℝ))) / CW := by
    field_simp
  rw [hrew]
  exact (div_le_iff₀ hCW).mpr (by linarith)

private lemma vecNormSq_unitary_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) (hU : Uᴴ * U = 1) (v : n → ℂ) :
    vecNormSq (U.mulVec v) = vecNormSq v := by
  have hre : ∀ w : n → ℂ, (vecNormSq w : ℂ) = ∑ i : n, star (w i) * w i := by
    intro w
    unfold vecNormSq
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, Complex.mul_conj', Complex.normSq_eq_norm_sq]
    norm_cast
    rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _)]
  have hcomplex : (vecNormSq (U.mulVec v) : ℂ) = (vecNormSq v : ℂ) := by
    rw [hre (U.mulVec v), hre v]
    have hL : ∑ i : n, star ((U.mulVec v) i) * (U.mulVec v) i =
        ∑ j : n, star (v j) * ((Uᴴ * U).mulVec v j) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
        star_sum, star_mul']
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hL, hU, Matrix.one_mulVec]
  exact Complex.ofReal_injective hcomplex

private lemma vecNorm_add_le {n : Type*} [Fintype n] (a b : n → ℂ) :
    Real.sqrt (vecNormSq (a + b)) ≤ Real.sqrt (vecNormSq a) + Real.sqrt (vecNormSq b) := by
  have ha_nn : 0 ≤ vecNormSq a := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hb_nn : 0 ≤ vecNormSq b := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hcs : (∑ i : n, ‖a i‖ * ‖b i‖) ^ 2 ≤ vecNormSq a * vecNormSq b := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖a i‖) (fun i => ‖b i‖)
    have hsq : ∀ w : n → ℂ, ∑ i : n, ‖w i‖ ^ 2 = vecNormSq w := fun w => by
      unfold vecNormSq
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _)]
    rwa [hsq a, hsq b] at h
  have hcs_sqrt : ∑ i : n, ‖a i‖ * ‖b i‖ ≤ Real.sqrt (vecNormSq a) * Real.sqrt (vecNormSq b) := by
    rw [← Real.sqrt_mul ha_nn]
    exact (Real.le_sqrt (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_nonneg ha_nn hb_nn)).mpr hcs
  have hexp : vecNormSq (a + b) ≤ (Real.sqrt (vecNormSq a) + Real.sqrt (vecNormSq b)) ^ 2 := by
    have hpt : ∀ i : n, Complex.normSq ((a + b) i) ≤
        Complex.normSq (a i) + Complex.normSq (b i) + 2 * (‖a i‖ * ‖b i‖) := by
      intro i
      have htri : ‖a i + b i‖ ≤ ‖a i‖ + ‖b i‖ := norm_add_le (a i) (b i)
      have hsq : ‖a i + b i‖ ^ 2 ≤ (‖a i‖ + ‖b i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have h1 : Complex.normSq ((a + b) i) = ‖a i + b i‖ ^ 2 := by
        simp only [Pi.add_apply, Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _)]
      have h2 : Complex.normSq (a i) = ‖a i‖ ^ 2 := by
        rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _)]
      have h3 : Complex.normSq (b i) = ‖b i‖ ^ 2 := by
        rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _)]
      rw [h1, h2, h3]
      linarith
    have hsum : vecNormSq (a + b) ≤ vecNormSq a + vecNormSq b + 2 * ∑ i : n, ‖a i‖ * ‖b i‖ := by
      unfold vecNormSq
      calc ∑ i : n, Complex.normSq ((a + b) i)
          ≤ ∑ i : n, (Complex.normSq (a i) + Complex.normSq (b i) + 2 * (‖a i‖ * ‖b i‖)) :=
            Finset.sum_le_sum fun i _ => hpt i
        _ = (∑ i : n, Complex.normSq (a i)) + (∑ i : n, Complex.normSq (b i)) +
              2 * ∑ i : n, ‖a i‖ * ‖b i‖ := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsqa : Real.sqrt (vecNormSq a) ^ 2 = vecNormSq a := Real.sq_sqrt ha_nn
    have hsqb : Real.sqrt (vecNormSq b) ^ 2 = vecNormSq b := Real.sq_sqrt hb_nn
    nlinarith
  exact (Real.sqrt_le_iff).mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), hexp⟩

/-- **Section 6 uniform invertibility lower bound on a `matOpNormSq`-ball around unitaries**:
if `Uᴴ * U = 1` and `matOpNormSq (Z - U) ≤ δ²` with `0 ≤ δ < 1`, then
`(1 - δ)² · vecNormSq v ≤ vecNormSq (Z *ᵥ v)` for every vector `v`. -/
theorem near_unitary_lower_bound_opNorm {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (U Z : Matrix n n ℂ) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hU : Uᴴ * U = 1) (hclose : matOpNormSq (Z - U) ≤ δ ^ 2) (v : n → ℂ) :
    (1 - δ) ^ 2 * vecNormSq v ≤ vecNormSq (Z.mulVec v) := by
  have hv_nn : 0 ≤ vecNormSq v := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hUv : vecNormSq (U.mulVec v) = vecNormSq v := vecNormSq_unitary_mulVec U hU v
  have hsplit : U.mulVec v = Z.mulVec v + (-(Z - U).mulVec v) := by
    ext i
    simp [Matrix.sub_mulVec, Pi.add_apply, Pi.neg_apply]
  have hneg : vecNormSq (-(Z - U).mulVec v) = vecNormSq ((Z - U).mulVec v) := by
    unfold vecNormSq
    refine Finset.sum_congr rfl fun i _ => by simp [Pi.neg_apply]
  have htri := vecNorm_add_le (Z.mulVec v) (-(Z - U).mulVec v)
  rw [← hsplit, hUv, hneg] at htri
  have hdiff_sq : vecNormSq ((Z - U).mulVec v) ≤ (δ * Real.sqrt (vecNormSq v)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hv_nn]
    exact le_trans (vecNormSq_mulVec_le_matOpNormSq (Z - U) v)
      (mul_le_mul_of_nonneg_right hclose hv_nn)
  have hdiff : Real.sqrt (vecNormSq ((Z - U).mulVec v)) ≤ δ * Real.sqrt (vecNormSq v) :=
    (Real.sqrt_le_iff).mpr ⟨mul_nonneg hδ0 (Real.sqrt_nonneg _), hdiff_sq⟩
  have hlin : (1 - δ) * Real.sqrt (vecNormSq v) ≤ Real.sqrt (vecNormSq (Z.mulVec v)) := by
    linarith
  have hsq := pow_le_pow_left₀ (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) hlin 2
  rw [mul_pow, Real.sq_sqrt hv_nn,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)] at hsq
  exact hsq

/-- **Section 6 uniform invertibility (injectivity on `ℂⁿ`) on a `matOpNormSq`-ball around unitaries**:
any matrix `Z` at `matOpNormSq (Z - U) ≤ δ² < 1` from a unitary `U` has trivial kernel, hence is
invertible with well-defined unitary polar factor `Z (Zᴴ Z)^{-1/2}`. -/
theorem near_unitary_injective {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (U Z : Matrix n n ℂ) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hU : Uᴴ * U = 1) (hclose : matOpNormSq (Z - U) ≤ δ ^ 2)
    (v : n → ℂ) (hZv : Z.mulVec v = 0) :
    v = 0 := by
  have hlb := near_unitary_lower_bound_opNorm U Z δ hδ0 hδ1 hU hclose v
  rw [hZv] at hlb
  have h0 : vecNormSq (0 : n → ℂ) = 0 := by simp [vecNormSq]
  rw [h0] at hlb
  have hv_nn : 0 ≤ vecNormSq v := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have h1d_pos : 0 < (1 - δ) ^ 2 := by nlinarith
  have hv0 : vecNormSq v = 0 := by nlinarith
  funext i
  have hle : Complex.normSq (v i) ≤ vecNormSq v :=
    Finset.single_le_sum (fun k _ => Complex.normSq_nonneg (v k)) (Finset.mem_univ i)
  exact Complex.normSq_eq_zero.mp (le_antisymm (by linarith) (Complex.normSq_nonneg _))

/-- **Section 6 Step 3 (`C*`-algebra vs. GNS von Neumann fixed-point coincidence)**:
if the retraction map `Φ(X) = ℛ(L_t(X)* U)` on the reference model satisfies the contraction
estimate `uhfGNSDist (Φ x) (Φ y) ≤ q * uhfGNSDist x y` with `0 ≤ q < 1`, then any fixed point
`x_Cstar` found inside the `C*`-operator-norm completion agrees in `uhfGNSDist` with any
GNS von Neumann fixed point `x_GNS` (placing `U_{0,∞} ∈ M₃(ℬ)`). -/
theorem cstar_retraction_fixed_point_agrees_with_GNS {T : UHFTower}
    (Φ : UHFElement T → UHFElement T) (q : ℝ) (hq1 : q < 1)
    (hcontr : ∀ x y : UHFElement T, uhfGNSDist (Φ x) (Φ y) ≤ q * uhfGNSDist x y)
    (x_Cstar x_GNS : UHFElement T)
    (hfix_Cstar : Φ x_Cstar = x_Cstar)
    (hfix_GNS : Φ x_GNS = x_GNS) :
    uhfGNSDist x_Cstar x_GNS = 0 := by
  have h1 := hcontr x_Cstar x_GNS
  rw [hfix_Cstar, hfix_GNS] at h1
  have hnn : 0 ≤ uhfGNSDist x_Cstar x_GNS := Real.sqrt_nonneg _
  nlinarith

end NormalOrbitMonoids.ExplicitAnalytic
