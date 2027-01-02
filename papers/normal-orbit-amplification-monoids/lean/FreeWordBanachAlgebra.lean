import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
import TraceEstimatesAndPinching
import AnalyticBoundsAndRigidity

namespace NormalOrbitMonoids.FreeWordAlgebra

open Matrix NormalOrbitMonoids.TraceEstimates NormalOrbitMonoids.AnalyticBounds

/-- Euclidean Frobenius (Hilbert--Schmidt) norm `‖A‖_F = √(frobNormSq A)`. -/
noncomputable def frobNorm {n : Type*} [Fintype n] (A : Matrix n n ℂ) : ℝ :=
  Real.sqrt (frobNormSq A)

/-- Nonnegativity of the Frobenius norm. -/
theorem frobNorm_nonneg {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    0 ≤ frobNorm A :=
  Real.sqrt_nonneg _

/-- Exact square of the Frobenius norm: `‖A‖_F^2 = frobNormSq A`. -/
theorem frobNorm_sq {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    (frobNorm A) ^ 2 = frobNormSq A :=
  Real.sq_sqrt (frobNormSq_nonneg A)

private lemma re_trace_conjTranspose_mul_comm {n : Type*} [Fintype n] (A B : Matrix n n ℂ) :
    (Matrix.trace (Bᴴ * A)).re = (Matrix.trace (Aᴴ * B)).re := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.mul_re]
  ring

private lemma frobNormSq_add_expand {n : Type*} [Fintype n] (A B : Matrix n n ℂ) :
    frobNormSq (A + B) =
      frobNormSq A + 2 * (Matrix.trace (Aᴴ * B)).re + frobNormSq B := by
  rw [← frobNormSq_eq_re_trace, ← frobNormSq_eq_re_trace, ← frobNormSq_eq_re_trace]
  have hmul : (A + B)ᴴ * (A + B) = Aᴴ * A + Aᴴ * B + Bᴴ * A + Bᴴ * B := by
    rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    abel
  rw [hmul, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
    Complex.add_re, Complex.add_re, Complex.add_re, re_trace_conjTranspose_mul_comm A B]
  ring

/-- True triangle inequality for the Frobenius norm: `‖A + B‖_F ≤ ‖A‖_F + ‖B‖_F`. -/
theorem frobNorm_add_le {n : Type*} [Fintype n] (A B : Matrix n n ℂ) :
    frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  have hre : (Matrix.trace (Aᴴ * B)).re ≤ frobNorm A * frobNorm B := by
    have hsq : (Matrix.trace (Aᴴ * B)).re ^ 2 ≤ frobNormSq A * frobNormSq B := by
      have h1 : (Matrix.trace (Aᴴ * B)).re ^ 2 ≤ Complex.normSq (Matrix.trace (Aᴴ * B)) := by
        simp only [Complex.normSq_apply]
        nlinarith [sq_nonneg (Matrix.trace (Aᴴ * B)).im]
      exact le_trans h1 (hilbert_schmidt_cauchy_schwarz A B)
    have hmul : (frobNorm A * frobNorm B) ^ 2 = frobNormSq A * frobNormSq B := by
      rw [mul_pow, frobNorm_sq, frobNorm_sq]
    have hnn : 0 ≤ frobNorm A * frobNorm B :=
      mul_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B)
    by_cases hpos : (Matrix.trace (Aᴴ * B)).re ≤ 0
    · linarith
    · push Not at hpos
      nlinarith
  have hsq_le : frobNormSq (A + B) ≤ (frobNorm A + frobNorm B) ^ 2 := by
    rw [frobNormSq_add_expand]
    have hA : (frobNorm A) ^ 2 = frobNormSq A := frobNorm_sq A
    have hB : (frobNorm B) ^ 2 = frobNormSq B := frobNorm_sq B
    nlinarith
  unfold frobNorm
  exact (Real.sqrt_le_iff).mpr ⟨add_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B), hsq_le⟩

/-- Scalar homogeneity of the Frobenius norm: `‖c • A‖_F = √(normSq c) · ‖A‖_F`. -/
theorem frobNorm_smul {n : Type*} [Fintype n] (c : ℂ) (A : Matrix n n ℂ) :
    frobNorm (c • A) = Real.sqrt (Complex.normSq c) * frobNorm A := by
  unfold frobNorm
  rw [frobNormSq_smul, Real.sqrt_mul (Complex.normSq_nonneg c)]

private lemma frobNorm_zero {n : Type*} [Fintype n] :
    frobNorm (0 : Matrix n n ℂ) = 0 := by
  unfold frobNorm frobNormSq
  simp

private lemma frobNormSq_one {n : Type*} [Fintype n] [DecidableEq n] :
    frobNormSq (1 : Matrix n n ℂ) = (Fintype.card n : ℝ) := by
  unfold frobNormSq
  have hrow : ∀ i : n, ∑ j : n, Complex.normSq ((1 : Matrix n n ℂ) i j) = 1 := by
    intro i
    have hterm : ∀ j : n, Complex.normSq ((1 : Matrix n n ℂ) i j) = if i = j then 1 else 0 := by
      intro j
      by_cases hij : i = j
      · subst hij; simp
      · simp [Matrix.one_apply_ne hij, hij]
    rw [Finset.sum_congr rfl fun j _ => hterm j]
    simp
  rw [Finset.sum_congr rfl fun i _ => hrow i]
  simp

/-- A noncommutative word in the three Hermitian generators `(Y₁, Y₂, Y₃)`. -/
abbrev Word3 := List (Fin 3)

/-- Matrix evaluation of a noncommutative word `w : Word3` at a triple `Y : Fin 3 → Matrix n n ℂ`. -/
def evalWord {n : Type*} [Fintype n] [DecidableEq n]
    (Y : Fin 3 → Matrix n n ℂ) : Word3 → Matrix n n ℂ
  | [] => 1
  | i :: w => Y i * evalWord Y w

/-- Multiplicativity of word evaluation under word concatenation. -/
theorem evalWord_append {n : Type*} [Fintype n] [DecidableEq n]
    (Y : Fin 3 → Matrix n n ℂ) (u v : Word3) :
    evalWord Y (u ++ v) = evalWord Y u * evalWord Y v := by
  induction u with
  | nil => simp [evalWord]
  | cons a u ih => simp [evalWord, ih, Matrix.mul_assoc]

/-- Adjoint reverses words when all three generators `Y i` are Hermitian (Section 3.2). -/
theorem evalWord_reverse_conjTranspose {n : Type*} [Fintype n] [DecidableEq n]
    (Y : Fin 3 → Matrix n n ℂ) (hY_herm : ∀ i : Fin 3, (Y i)ᴴ = Y i) (w : Word3) :
    (evalWord Y w)ᴴ = evalWord Y w.reverse := by
  induction w with
  | nil => simp [evalWord]
  | cons a w ih =>
      rw [List.reverse_cons, evalWord_append]
      simp only [evalWord, Matrix.conjTranspose_mul, ih, hY_herm a, Matrix.mul_one]

/-- Spectral bound package for the three finite-spectrum generators `Y : Fin 3 → Matrix n n ℂ`:
every left or right multiplication by `Y i` scales Frobenius squared norm by at most `M^2`. -/
structure SpectralBoundedTriple {n : Type*} [Fintype n] [DecidableEq n]
    (Y : Fin 3 → Matrix n n ℂ) (M : ℝ) : Prop where
  M_nonneg : 0 ≤ M
  mul_left_le : ∀ (i : Fin 3) (S : Matrix n n ℂ), frobNormSq (Y i * S) ≤ M ^ 2 * frobNormSq S
  mul_right_le : ∀ (i : Fin 3) (S : Matrix n n ℂ), frobNormSq (S * Y i) ≤ M ^ 2 * frobNormSq S

/-- Dimension-uniform left multiplication bound for arbitrary noncommutative words:
`‖evalWord Y w * S‖_F ≤ M^{|w|} ‖S‖_F`. -/
theorem frobNorm_evalWord_mul_le {n : Type*} [Fintype n] [DecidableEq n]
    (Y : Fin 3 → Matrix n n ℂ) (M : ℝ) (hB : SpectralBoundedTriple Y M)
    (w : Word3) (S : Matrix n n ℂ) :
    frobNorm (evalWord Y w * S) ≤ M ^ w.length * frobNorm S := by
  have hsq : frobNormSq (evalWord Y w * S) ≤ (M ^ 2) ^ w.length * frobNormSq S := by
    induction w with
    | nil => simp [evalWord]
    | cons i t ih =>
        simp only [evalWord, List.length_cons, pow_succ', Matrix.mul_assoc]
        have h1 := hB.mul_left_le i (evalWord Y t * S)
        have h2 := mul_le_mul_of_nonneg_left ih (sq_nonneg M)
        calc frobNormSq (Y i * (evalWord Y t * S))
            ≤ M ^ 2 * frobNormSq (evalWord Y t * S) := h1
          _ ≤ M ^ 2 * ((M ^ 2) ^ t.length * frobNormSq S) := h2
          _ = M ^ 2 * (M ^ 2) ^ t.length * frobNormSq S := by ring
  have hrew : (M ^ 2) ^ w.length * frobNormSq S = (M ^ w.length * frobNorm S) ^ 2 := by
    rw [mul_pow, frobNorm_sq, ← pow_mul, ← pow_mul, mul_comm 2 w.length]
  rw [hrew] at hsq
  unfold frobNorm
  exact (Real.sqrt_le_iff).mpr
    ⟨mul_nonneg (pow_nonneg hB.M_nonneg _) (frobNorm_nonneg S), hsq⟩

/-- Dimension-uniform right multiplication bound for arbitrary noncommutative words:
`‖S * evalWord Y w‖_F ≤ M^{|w|} ‖S‖_F`. -/
theorem frobNorm_mul_evalWord_le {n : Type*} [Fintype n] [DecidableEq n]
    (Y : Fin 3 → Matrix n n ℂ) (M : ℝ) (hB : SpectralBoundedTriple Y M)
    (w : Word3) (S : Matrix n n ℂ) :
    frobNorm (S * evalWord Y w) ≤ M ^ w.length * frobNorm S := by
  have hsq : frobNormSq (S * evalWord Y w) ≤ (M ^ 2) ^ w.length * frobNormSq S := by
    induction w generalizing S with
    | nil => simp [evalWord]
    | cons i t ih =>
        simp only [evalWord, List.length_cons, pow_succ']
        rw [← Matrix.mul_assoc]
        have h1 := ih (S * Y i)
        have h2 := mul_le_mul_of_nonneg_left (hB.mul_right_le i S) (pow_nonneg (sq_nonneg M) t.length)
        calc frobNormSq (S * Y i * evalWord Y t)
            ≤ (M ^ 2) ^ t.length * frobNormSq (S * Y i) := h1
          _ ≤ (M ^ 2) ^ t.length * (M ^ 2 * frobNormSq S) := h2
          _ = M ^ 2 * (M ^ 2) ^ t.length * frobNormSq S := by ring
  have hrew : (M ^ 2) ^ w.length * frobNormSq S = (M ^ w.length * frobNorm S) ^ 2 := by
    rw [mul_pow, frobNorm_sq, ← pow_mul, ← pow_mul, mul_comm 2 w.length]
  rw [hrew] at hsq
  unfold frobNorm
  exact (Real.sqrt_le_iff).mpr
    ⟨mul_nonneg (pow_nonneg hB.M_nonneg _) (frobNorm_nonneg S), hsq⟩

/-- Exact adjacent-transposition commutator factorization in word evaluation (Lemma 1, Section 2):
`eval(u ++ [a, b] ++ v) - eval(u ++ [b, a] ++ v) = eval(u) [Y_a, Y_b] eval(v)`. -/
theorem evalWord_adj_transposition {n : Type*} [Fintype n] [DecidableEq n]
    (Y : Fin 3 → Matrix n n ℂ) (u v : Word3) (a b : Fin 3) :
    evalWord Y (u ++ a :: b :: v) - evalWord Y (u ++ b :: a :: v) =
      evalWord Y u * (Y a * Y b - Y b * Y a) * evalWord Y v := by
  rw [evalWord_append, evalWord_append]
  simp only [evalWord, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

/-- Quantitative Hilbert--Schmidt bound on a single adjacent transposition (Lemma 1 Part 3):
`‖eval(u ++ [a, b] ++ v) - eval(u ++ [b, a] ++ v)‖_F ≤ M^{|u| + |v|} ‖[Y_a, Y_b]‖_F`. -/
theorem frobNorm_adj_transposition_le {n : Type*} [Fintype n] [DecidableEq n]
    (Y : Fin 3 → Matrix n n ℂ) (M : ℝ) (hB : SpectralBoundedTriple Y M)
    (u v : Word3) (a b : Fin 3) :
    frobNorm (evalWord Y (u ++ a :: b :: v) - evalWord Y (u ++ b :: a :: v)) ≤
      M ^ (u.length + v.length) * frobNorm (Y a * Y b - Y b * Y a) := by
  rw [evalWord_adj_transposition]
  have h1 := frobNorm_mul_evalWord_le Y M hB v (evalWord Y u * (Y a * Y b - Y b * Y a))
  have h2 := frobNorm_evalWord_mul_le Y M hB u (Y a * Y b - Y b * Y a)
  have h3 := mul_le_mul_of_nonneg_left h2 (pow_nonneg hB.M_nonneg v.length)
  have hpow : M ^ v.length * (M ^ u.length * frobNorm (Y a * Y b - Y b * Y a)) =
      M ^ (u.length + v.length) * frobNorm (Y a * Y b - Y b * Y a) := by
    rw [pow_add]; ring
  exact le_trans h1 (hpow ▸ h3)

/-- Exact cyclic trace reduction for an adjacent transposition (Lemma 1 Part 1, Section 2):
`tr(eval(u ++ [a, b] ++ v)) - tr(eval(u ++ [b, a] ++ v)) = tr([Y_a, Y_b] eval(v ++ u))`. -/
theorem trace_evalWord_adj_transposition {n : Type*} [Fintype n] [DecidableEq n]
    (Y : Fin 3 → Matrix n n ℂ) (u v : Word3) (a b : Fin 3) :
    Matrix.trace (evalWord Y (u ++ a :: b :: v)) - Matrix.trace (evalWord Y (u ++ b :: a :: v)) =
      Matrix.trace ((Y a * Y b - Y b * Y a) * evalWord Y (v ++ u)) := by
  rw [← Matrix.trace_sub, evalWord_adj_transposition, evalWord_append]
  calc Matrix.trace (evalWord Y u * (Y a * Y b - Y b * Y a) * evalWord Y v)
      = Matrix.trace (evalWord Y u * ((Y a * Y b - Y b * Y a) * evalWord Y v)) := by
          rw [Matrix.mul_assoc]
    _ = Matrix.trace (((Y a * Y b - Y b * Y a) * evalWord Y v) * evalWord Y u) :=
          Matrix.trace_mul_comm _ _
    _ = Matrix.trace ((Y a * Y b - Y b * Y a) * (evalWord Y v * evalWord Y u)) := by
          rw [Matrix.mul_assoc]

/-- Exact Leibniz/derivation commutator bound for words of arbitrary length (Lemma 1, Section 2):
if `‖[X, Y_i]‖_F ≤ E_comm` for all `i`, then `‖[X, evalWord Y w]‖_F ≤ |w| · M^{|w| - 1} · E_comm`. -/
theorem frobNorm_comm_evalWord_le {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℂ) (Y : Fin 3 → Matrix n n ℂ) (M E_comm : ℝ)
    (hB : SpectralBoundedTriple Y M)
    (hE : ∀ i : Fin 3, frobNorm (X * Y i - Y i * X) ≤ E_comm)
    (w : Word3) :
    frobNorm (X * evalWord Y w - evalWord Y w * X) ≤
      (w.length : ℝ) * M ^ (w.length - 1) * E_comm := by
  induction w with
  | nil =>
      simp only [evalWord, Matrix.mul_one, Matrix.one_mul, sub_self, frobNorm_zero,
        List.length_nil, Nat.cast_zero, zero_mul, le_refl]
  | cons i t ih =>
      cases t with
      | nil =>
          simp only [evalWord, Matrix.mul_one, List.length_singleton, Nat.cast_one,
            Nat.sub_self, pow_zero, one_mul]
          exact hE i
      | cons j t' =>
          set w' : Word3 := j :: t'
          have hdecomp :
              X * evalWord Y (i :: w') - evalWord Y (i :: w') * X =
                (X * Y i - Y i * X) * evalWord Y w' +
                  Y i * (X * evalWord Y w' - evalWord Y w' * X) := by
            simp only [evalWord, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
            abel
          rw [hdecomp]
          have htri := frobNorm_add_le
            ((X * Y i - Y i * X) * evalWord Y w')
            (Y i * (X * evalWord Y w' - evalWord Y w' * X))
          have hleft : frobNorm ((X * Y i - Y i * X) * evalWord Y w') ≤
              M ^ w'.length * E_comm := by
            have h1 := frobNorm_mul_evalWord_le Y M hB w' (X * Y i - Y i * X)
            exact le_trans h1 (mul_le_mul_of_nonneg_left (hE i) (pow_nonneg hB.M_nonneg _))
          have hright_sq : frobNormSq (Y i * (X * evalWord Y w' - evalWord Y w' * X)) ≤
              (M * frobNorm (X * evalWord Y w' - evalWord Y w' * X)) ^ 2 := by
            rw [mul_pow, frobNorm_sq]
            exact hB.mul_left_le i _
          have hright1 : frobNorm (Y i * (X * evalWord Y w' - evalWord Y w' * X)) ≤
              M * frobNorm (X * evalWord Y w' - evalWord Y w' * X) := by
            unfold frobNorm
            exact (Real.sqrt_le_iff).mpr
              ⟨mul_nonneg hB.M_nonneg (frobNorm_nonneg _), hright_sq⟩
          have hright : frobNorm (Y i * (X * evalWord Y w' - evalWord Y w' * X)) ≤
              (w'.length : ℝ) * M ^ w'.length * E_comm := by
            have hmul := mul_le_mul_of_nonneg_left ih hB.M_nonneg
            have hlen : w'.length - 1 + 1 = w'.length := by simp [w']
            have hpow : M * ((w'.length : ℝ) * M ^ (w'.length - 1) * E_comm) =
                (w'.length : ℝ) * M ^ w'.length * E_comm := by
              calc M * ((w'.length : ℝ) * M ^ (w'.length - 1) * E_comm)
                  = (w'.length : ℝ) * (M ^ (w'.length - 1) * M) * E_comm := by ring
                _ = (w'.length : ℝ) * M ^ (w'.length - 1 + 1) * E_comm := by rw [pow_succ]
                _ = (w'.length : ℝ) * M ^ w'.length * E_comm := by rw [hlen]
            exact le_trans hright1 (hpow ▸ hmul)
          have hcomb : M ^ w'.length * E_comm + (w'.length : ℝ) * M ^ w'.length * E_comm =
              ((i :: w').length : ℝ) * M ^ ((i :: w').length - 1) * E_comm := by
            simp only [List.length_cons, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
            ring
          linarith

/-- Quantitative Lemma 1 Part 1 word-transposition trace bound (Section 2):
for any word `u ++ [a, b] ++ v`, the trace transposition error obeys the exact
polynomial-in-length × `M^{|u|+|v|-1}` × `E_comm^2` bound:
`δ^2 |tr(eval(u ++ [a, b] ++ v)) - tr(eval(u ++ [b, a] ++ v))|^2 ≤ ((|u|+|v|) M^{|u|+|v|-1} E_comm^2)^2`. -/
theorem trace_adj_transposition_quadratic_comm_bound {n α : Type*} [Fintype n] [DecidableEq n]
    [Fintype α] [DecidableEq α]
    (Y : Fin 3 → Matrix n n ℂ) (M E_comm δ : ℝ)
    (hB : SpectralBoundedTriple Y M)
    (a b : Fin 3) (lam : α → ℂ) (P : α → Matrix n n ℂ)
    (hYa : Y a = ∑ x : α, lam x • P x)
    (hP_herm : ∀ x, (P x)ᴴ = P x)
    (hP_orth : ∀ x y, P x * P y = if x = y then P x else 0)
    (hP_sum : ∑ x : α, P x = 1)
    (hgap : ∀ x y, x ≠ y → δ ^ 2 ≤ Complex.normSq (lam x - lam y))
    (hE : ∀ i : Fin 3, frobNorm (Y a * Y i - Y i * Y a) ≤ E_comm)
    (u v : Word3) :
    δ ^ 2 * Complex.normSq
        (Matrix.trace (evalWord Y (u ++ a :: b :: v)) -
          Matrix.trace (evalWord Y (u ++ b :: a :: v))) ≤
      (((u.length + v.length : ℕ) : ℝ) * M ^ (u.length + v.length - 1) * E_comm ^ 2) ^ 2 := by
  rw [trace_evalWord_adj_transposition]
  have htr := trace_comm_mul_sq_bound (Y a) (Y b) (evalWord Y (v ++ u)) lam P δ
    hYa hP_herm hP_orth hP_sum hgap
  have h1 : frobNorm (Y a * Y b - Y b * Y a) ≤ E_comm := hE b
  have h2 := frobNorm_comm_evalWord_le (Y a) Y M E_comm hB hE (v ++ u)
  have hlen : (v ++ u).length = u.length + v.length := by rw [List.length_append, add_comm]
  rw [hlen] at h2
  have hE_nn : 0 ≤ E_comm := le_trans (frobNorm_nonneg _) (hE b)
  have h1sq : frobNormSq (Y a * Y b - Y b * Y a) ≤ E_comm ^ 2 := by
    rw [← frobNorm_sq]
    exact pow_le_pow_left₀ (frobNorm_nonneg _) h1 2
  have h2sq : frobNormSq (Y a * evalWord Y (v ++ u) - evalWord Y (v ++ u) * Y a) ≤
      (((u.length + v.length : ℕ) : ℝ) * M ^ (u.length + v.length - 1) * E_comm) ^ 2 := by
    rw [← frobNorm_sq]
    exact pow_le_pow_left₀ (frobNorm_nonneg _) h2 2
  have hprod :
      frobNormSq (Y a * Y b - Y b * Y a) *
        frobNormSq (Y a * evalWord Y (v ++ u) - evalWord Y (v ++ u) * Y a) ≤
      E_comm ^ 2 *
        (((u.length + v.length : ℕ) : ℝ) * M ^ (u.length + v.length - 1) * E_comm) ^ 2 :=
    mul_le_mul h1sq h2sq (frobNormSq_nonneg _) (sq_nonneg E_comm)
  have hrew :
      E_comm ^ 2 *
        (((u.length + v.length : ℕ) : ℝ) * M ^ (u.length + v.length - 1) * E_comm) ^ 2 =
      (((u.length + v.length : ℕ) : ℝ) * M ^ (u.length + v.length - 1) * E_comm ^ 2) ^ 2 := by
    ring
  exact le_trans htr (hrew ▸ hprod)

/-- A finite noncommutative polynomial in `(Y₁, Y₂, Y₃)`, represented as a list of
`(coefficient, word)` terms. -/
abbrev WordPoly := List (ℂ × Word3)

/-- Weighted free-word Banach-algebra norm `‖p‖_R = ∑_w |c_w| R^{|w|}` (Section 2). -/
noncomputable def wordWeightNorm (R : ℝ) : WordPoly → ℝ
  | [] => 0
  | (c, w) :: t => Real.sqrt (Complex.normSq c) * R ^ w.length + wordWeightNorm R t

/-- Adjoint involution on the free word algebra, conjugating coefficients and reversing words. -/
def adjointPoly (p : WordPoly) : WordPoly :=
  p.map fun cw => (star cw.1, cw.2.reverse)

/-- Noncommutative multiplication on the free word algebra. -/
def mulPoly (p q : WordPoly) : WordPoly :=
  p.flatMap fun cw => q.map fun dv => (cw.1 * dv.1, cw.2 ++ dv.2)

/-- Matrix evaluation of a free noncommutative polynomial. -/
def evalPoly {n : Type*} [Fintype n] [DecidableEq n]
    (Y : Fin 3 → Matrix n n ℂ) : WordPoly → Matrix n n ℂ
  | [] => 0
  | (c, w) :: t => c • evalWord Y w + evalPoly Y t

/-- Nonnegativity of the weighted free-word norm for `R ≥ 0`. -/
theorem wordWeightNorm_nonneg {R : ℝ} (hR : 0 ≤ R) (p : WordPoly) :
    0 ≤ wordWeightNorm R p := by
  induction p with
  | nil => simp [wordWeightNorm]
  | cons cw t ih =>
      rcases cw with ⟨c, w⟩
      simp only [wordWeightNorm]
      exact add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hR _)) ih

/-- Additivity of the weighted free-word norm under concatenation (representing polynomial sum). -/
theorem wordWeightNorm_add_le (R : ℝ) (p q : WordPoly) :
    wordWeightNorm R (p ++ q) = wordWeightNorm R p + wordWeightNorm R q := by
  induction p with
  | nil => simp [wordWeightNorm]
  | cons cw t ih =>
      rcases cw with ⟨c, w⟩
      simp only [List.cons_append, wordWeightNorm, ih, add_assoc]

/-- Exact adjoint-reversal isometry on the weighted free-word algebra (Section 3.2):
`‖p*‖_R = ‖p‖_R`. -/
theorem wordWeightNorm_adjoint (R : ℝ) (p : WordPoly) :
    wordWeightNorm R (adjointPoly p) = wordWeightNorm R p := by
  induction p with
  | nil => simp [adjointPoly, wordWeightNorm]
  | cons cw t ih =>
      rcases cw with ⟨c, w⟩
      have hns : Complex.normSq (star c) = Complex.normSq c := by
        simp [Complex.normSq_apply]
      simp only [adjointPoly, List.map_cons, wordWeightNorm, List.length_reverse, hns]
      exact congrArg (Real.sqrt (Complex.normSq c) * R ^ w.length + ·) ih

/-- Banach-algebra submultiplicativity (here exact multiplicativity on term lists)
of the weighted free-word norm for `R ≥ 0`: `‖p * q‖_R = ‖p‖_R · ‖q‖_R` (Section 2). -/
theorem wordWeightNorm_mul_le {R : ℝ} (_hR : 0 ≤ R) (p q : WordPoly) :
    wordWeightNorm R (mulPoly p q) ≤ wordWeightNorm R p * wordWeightNorm R q := by
  have hsingle : ∀ (c : ℂ) (u : Word3) (q : WordPoly),
      wordWeightNorm R (q.map fun dv => (c * dv.1, u ++ dv.2)) =
        (Real.sqrt (Complex.normSq c) * R ^ u.length) * wordWeightNorm R q := by
    intro c u q
    induction q with
    | nil => simp [wordWeightNorm]
    | cons dv t ih =>
        rcases dv with ⟨d, v⟩
        simp only [List.map_cons, wordWeightNorm, List.length_append, pow_add,
          Complex.normSq_mul, Real.sqrt_mul (Complex.normSq_nonneg c), ih]
        ring
  have heq : wordWeightNorm R (mulPoly p q) = wordWeightNorm R p * wordWeightNorm R q := by
    induction p with
    | nil => simp [mulPoly, wordWeightNorm]
    | cons cw t ih =>
        rcases cw with ⟨c, u⟩
        simp only [mulPoly, List.flatMap_cons, wordWeightNorm, wordWeightNorm_add_le,
          hsingle c u q]
        rw [show wordWeightNorm R (t.flatMap fun cw => q.map fun dv => (cw.1 * dv.1, cw.2 ++ dv.2)) =
            wordWeightNorm R (mulPoly t q) from rfl, ih]
        ring
  linarith

/-- Dimension-uniform matrix evaluation bound for the weighted free-word algebra (Section 2):
`‖evalPoly Y p‖_F ≤ ‖p‖_M · √(card n)` (so in normalized HS norm `‖·‖_2`, `‖evalPoly Y p‖_2 ≤ ‖p‖_M`). -/
theorem frobNorm_evalPoly_le {n : Type*} [Fintype n] [DecidableEq n]
    (Y : Fin 3 → Matrix n n ℂ) (M : ℝ) (hB : SpectralBoundedTriple Y M) (p : WordPoly) :
    frobNorm (evalPoly Y p) ≤ wordWeightNorm M p * Real.sqrt (Fintype.card n : ℝ) := by
  induction p with
  | nil =>
      simp [evalPoly, wordWeightNorm, frobNorm_zero]
  | cons cw t ih =>
      rcases cw with ⟨c, w⟩
      simp only [evalPoly, wordWeightNorm, add_mul]
      have htri := frobNorm_add_le (c • evalWord Y w) (evalPoly Y t)
      have hword : frobNorm (evalWord Y w) ≤ M ^ w.length * Real.sqrt (Fintype.card n : ℝ) := by
        have h := frobNorm_evalWord_mul_le Y M hB w (1 : Matrix n n ℂ)
        rw [Matrix.mul_one] at h
        have hone : frobNorm (1 : Matrix n n ℂ) = Real.sqrt (Fintype.card n : ℝ) := by
          unfold frobNorm
          rw [frobNormSq_one]
        rwa [hone] at h
      have hhead : frobNorm (c • evalWord Y w) ≤
          Real.sqrt (Complex.normSq c) * M ^ w.length * Real.sqrt (Fintype.card n : ℝ) := by
        rw [frobNorm_smul]
        have hmul := mul_le_mul_of_nonneg_left hword (Real.sqrt_nonneg (Complex.normSq c))
        linarith
      linarith

/-- Exact Neumann series partial-sum identity `(1 - A) * ∑_{k<m} A^k = 1 - A^m`
in any associative ring (used for the transverse Neumann inverse in Section 5.2). -/
theorem neumann_series_mul_sub {R : Type*} [Ring R] (A : R) (m : ℕ) :
    (1 - A) * (∑ k ∈ Finset.range m, A ^ k) = 1 - A ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']
      abel

/-- Contraction fixed-point uniqueness (Sections 3.2 & 6):
if `f` is `q`-Lipschitz with `q < 1` on a metric space, any two fixed points coincide. -/
theorem contraction_fixed_point_unique {α : Type*} [PseudoMetricSpace α]
    (f : α → α) (q : ℝ) (hq : q < 1)
    (hlip : ∀ x y, dist (f x) (f y) ≤ q * dist x y)
    {x y : α} (hx : f x = x) (hy : f y = y) :
    dist x y = 0 := by
  have h1 : dist x y ≤ q * dist x y := by
    have h := hlip x y
    rwa [hx, hy] at h
  have hnn : 0 ≤ dist x y := dist_nonneg
  nlinarith

/-- Contraction a priori fixed-point distance bound (Sections 3.2, 4 & 6):
if `f x = x` and `f` is `q`-Lipschitz, then `(1 - q) * dist x y ≤ dist y (f y)`. -/
theorem contraction_apriori_bound {α : Type*} [PseudoMetricSpace α]
    (f : α → α) (q : ℝ)
    (hlip : ∀ u v, dist (f u) (f v) ≤ q * dist u v)
    {x : α} (hx : f x = x) (y : α) :
    (1 - q) * dist x y ≤ dist y (f y) := by
  have htri : dist x y ≤ dist x (f y) + dist (f y) y := dist_triangle x (f y) y
  have hlip' : dist x (f y) ≤ q * dist x y := by
    have h := hlip x y
    rwa [hx] at h
  rw [dist_comm (f y) y] at htri
  linarith

end NormalOrbitMonoids.FreeWordAlgebra
