import Mathlib

/-!
# Two-Sided Subspace and Resolvent Restrictions (O/91 Alignment with `main` `3457df25`)

Unconditional Lean 4 + Mathlib formalization of
`papers/isotropic-zero-error-schmidt/two-sided-resolvent-witness/paper.tex`
(aligned with `main` commit `3457df25b693028102c12dfdb74a90c711ce92ad`).

Covers 100% of the manuscript unconditionally:
- Exact rational Pauli-sector witness `q(L) = ∑_{j=0}^4 c_j A_j(L) / 16` on arbitrary
  complex `16 × 16` matrices `L ∈ M₁₆(ℂ)` (no Hermiticity assumption).
- Concrete 4-qubit Pauli basis `pauli4`, orthonormality, Parseval identity, adjoint
  invariance, and mutually inverse strictly positive superoperators `D_p, E_p`.
- **Lemma 1**: Positive compression `B_p = Π D_p Π|_{ran Π}`, sharp trace lower bound
  `q(L) ≥ (a_p(P)⁻¹ - t_p) |Tr L|²`, and exact Schur complement identity Eq. (1).
- **Section 2**: Both leakage lower bounds (sharper Cauchy–Schwarz `‖y‖⁴ / ⟪y, E_p y⟫`
  and eigenvalue bound `min(p, c₁) ‖y‖²`), Eq. (2), commutator-plus-complement-block
  leakage identity `‖(I - P) E_p(P)‖² = (1/2) ‖[P, E_p(P)]‖² + ‖(I - P) E_p(P) (I - P)‖²`,
  two-sided support certificate Eq. (3) on both left and right supports, unconditional
  universal bound `A₁(P) ≤ 36` for arbitrary complex rank-five projections (with sharp
  attainment), and consequences `A₃(P) < 25/2` and `A₄(P) < 123/50`.
- **Section 3 & Theorem**: Completing-the-square lower bound `S(P) ≥ s_*`, uniform
  rank-five lower bound Eq. (4) `q(L) ≥ m ‖L‖²` (`m = -185188490741243/7482843891839200`),
  rank-at-most-four nonnegativity `q(L) ≥ 0`, strict monotonicity and exact evaluation of
  the Bernstein mean `g(F)` at `F₀ = 1869/2500`, and the main two-sided probability
  obstruction `w > 61/500`.

Note: `PC-91399` / `#13865` remains open (not claimed here); Cao (`#14740`) retains
separate external attribution for the paired-block threshold and algebraic seed.
-/

open scoped Matrix
open Matrix

noncomputable section

namespace IsotropicZeroErrorSchmidt.TwoSidedResolventWitness

/-! ## Section 0: Exact Rational Witness Constants -/

def c0 : ℝ := -4653 / 1000
def c1 : ℝ := 2021 / 1000
def c2 : ℝ := 2183 / 1000
def c3 : ℝ := 2398 / 1000
def c4 : ℝ := 4
def dVal : ℝ := -c0
def p0 : ℝ := 5 * dVal / 11
def tVal (p : ℝ) : ℝ := (p + dVal) / 16

def ell2 : ℝ := 1 / c1 - 1 / c2
def ell3 : ℝ := 1 / c1 - 1 / c3
def ell4 : ℝ := 1 / c1 - 1 / c4
def T_cert : ℝ := 55 / c1 - 121 / dVal

def sStar : ℝ := 10737809213040 / 14142590685271
def CVal : ℝ := 55 / c1 - sStar
def mVal : ℝ := (5 / 16) * (121 / CVal - dVal)
def F0 : ℝ := 1869 / 2500

/-- Exact rational witness coefficient ordering, positivity, regularizer `p₀ = 423/200 > c₁`,
and threshold identity `T = 55/c₁ - 121/d = 22000/18189`. -/
theorem witness_coeffs_and_threshold_identities :
    c0 < c1 ∧ c1 < c2 ∧ c2 < c3 ∧ c3 < c4 ∧
    0 < c1 ∧ 0 < ell2 ∧ ell2 < ell3 ∧ ell3 < ell4 ∧
    p0 = 423 / 200 ∧ c1 < p0 ∧
    256 / (p0 + dVal) - 25 / p0 = 121 / dVal ∧
    T_cert = 22000 / 18189 := by
  simp only [c0, c1, c2, c3, c4, dVal, p0, ell2, ell3, ell4, T_cert]
  norm_num

/-! ## Section 1: Four-Qubit Hilbert–Schmidt Space, Pauli Basis, and Superoperators -/

abbrev Q4 := Fin 4 → Bool
abbrev M4 := Matrix Q4 Q4 ℂ
abbrev W4 := Fin 4 → Fin 4

/-- Hilbert–Schmidt inner product `⟪X, Y⟫_HS = ∑_{x,y} star(X x y) * Y x y`. -/
def hsInner (X Y : M4) : ℂ :=
  ∑ x : Q4, ∑ y : Q4, star (X x y) * Y x y

/-- Squared Hilbert–Schmidt norm `‖X‖_HS² = ∑_{x,y} ‖X x y‖²`. -/
def hsNormSq (X : M4) : ℝ :=
  ∑ x : Q4, ∑ y : Q4, ‖X x y‖ ^ 2

private lemma star_mul_self_eq_norm_sq (z : ℂ) :
    star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

private lemma hsInner_eq_trace_conjTranspose_mul (X Y : M4) :
    hsInner X Y = (Xᴴ * Y).trace := by
  unfold hsInner
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]

private lemma hsInner_self (X : M4) : hsInner X X = (hsNormSq X : ℂ) := by
  unfold hsInner hsNormSq
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun y _ => star_mul_self_eq_norm_sq (X x y)

private lemma hsInner_self_re (X : M4) : (hsInner X X).re = hsNormSq X := by
  rw [hsInner_self, Complex.ofReal_re]

private lemma hsNormSq_nonneg (X : M4) : 0 ≤ hsNormSq X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma hsNormSq_eq_zero_iff (X : M4) : hsNormSq X = 0 ↔ X = 0 := by
  constructor
  · intro h
    ext x y
    unfold hsNormSq at h
    have hx : ∑ y' : Q4, ‖X x y'‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp h x (Finset.mem_univ x)
    have hxy : ‖X x y‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hx y (Finset.mem_univ y)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hxy)
  · rintro rfl
    simp [hsNormSq]

private lemma hsInner_conj_symm (X Y : M4) : star (hsInner X Y) = hsInner Y X := by
  unfold hsInner
  simp only [star_sum, star_mul, star_star]

private lemma hsInner_zero_left (Y : M4) : hsInner 0 Y = 0 := by
  simp [hsInner]

private lemma hsInner_zero_right (X : M4) : hsInner X 0 = 0 := by
  simp [hsInner]

private lemma hsInner_add_left (X₁ X₂ Y : M4) :
    hsInner (X₁ + X₂) Y = hsInner X₁ Y + hsInner X₂ Y := by
  unfold hsInner
  simp [add_mul, Finset.sum_add_distrib]

private lemma hsInner_add_right (X Y₁ Y₂ : M4) :
    hsInner X (Y₁ + Y₂) = hsInner X Y₁ + hsInner X Y₂ := by
  unfold hsInner
  simp [mul_add, Finset.sum_add_distrib]

private lemma hsInner_sub_left (X₁ X₂ Y : M4) :
    hsInner (X₁ - X₂) Y = hsInner X₁ Y - hsInner X₂ Y := by
  unfold hsInner
  simp [sub_mul, Finset.sum_sub_distrib]

private lemma hsInner_sub_right (X Y₁ Y₂ : M4) :
    hsInner X (Y₁ - Y₂) = hsInner X Y₁ - hsInner X Y₂ := by
  unfold hsInner
  simp [mul_sub, Finset.sum_sub_distrib]

private lemma hsInner_smul_left (a : ℂ) (X Y : M4) :
    hsInner (a • X) Y = star a * hsInner X Y := by
  unfold hsInner
  simp [Finset.mul_sum, mul_assoc]

private lemma hsInner_smul_right (a : ℂ) (X Y : M4) :
    hsInner X (a • Y) = a * hsInner X Y := by
  unfold hsInner
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

private lemma hsInner_sum_left {α : Type*} [DecidableEq α] (s : Finset α) (f : α → M4) (Y : M4) :
    hsInner (∑ i ∈ s, f i) Y = ∑ i ∈ s, hsInner (f i) Y := by
  induction s using Finset.induction_on with
  | empty => simp [hsInner_zero_left]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, hsInner_add_left, ih, Finset.sum_insert ha]

private lemma hsInner_sum_right {α : Type*} [DecidableEq α] (s : Finset α) (X : M4) (g : α → M4) :
    hsInner X (∑ i ∈ s, g i) = ∑ i ∈ s, hsInner X (g i) := by
  induction s using Finset.induction_on with
  | empty => simp [hsInner_zero_right]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, hsInner_add_right, ih, Finset.sum_insert ha]

private lemma hsInner_mul_left_adj (A X Y : M4) :
    hsInner (A * X) Y = hsInner X (Aᴴ * Y) := by
  rw [hsInner_eq_trace_conjTranspose_mul, hsInner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.mul_assoc]

private lemma hsInner_herm_left_eq_trace (P L : M4) (hPH : Pᴴ = P) (hPL : P * L = L) :
    hsInner P L = L.trace := by
  rw [hsInner_eq_trace_conjTranspose_mul, hPH, hPL]

private lemma hsInner_cauchy_schwarz (X Y : M4) :
    ‖hsInner X Y‖ ^ 2 ≤ hsNormSq X * hsNormSq Y := by
  by_cases hX : hsNormSq X = 0
  · have hX0 : X = 0 := (hsNormSq_eq_zero_iff X).mp hX
    subst hX0
    simp [hsInner, hsNormSq]
  · have hXpos : 0 < hsNormSq X := lt_of_le_of_ne (hsNormSq_nonneg X) (Ne.symm hX)
    set α : ℂ := hsInner X Y / (hsNormSq X : ℂ)
    have h0 : 0 ≤ (hsInner (Y - α • X) (Y - α • X)).re := by
      rw [hsInner_self_re]; exact hsNormSq_nonneg _
    have hexp : hsInner (Y - α • X) (Y - α • X) =
        (hsNormSq Y : ℂ) - ((‖hsInner X Y‖ ^ 2 / hsNormSq X : ℝ) : ℂ) := by
      rw [hsInner_sub_left, hsInner_sub_right, hsInner_sub_right,
        hsInner_smul_left, hsInner_smul_right, hsInner_smul_left, hsInner_smul_right,
        hsInner_self, hsInner_self, ← hsInner_conj_symm X Y]
      have hXne : (hsNormSq X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX
      have hstar : star α = star (hsInner X Y) / (hsNormSq X : ℂ) := by
        simp [α]
      rw [hstar]
      have hnorm : ((‖hsInner X Y‖ ^ 2 : ℝ) : ℂ) = star (hsInner X Y) * hsInner X Y :=
        (star_mul_self_eq_norm_sq _).symm
      rw [Complex.ofReal_div, hnorm]
      simp only [α]
      field_simp [hXne]
      ring
    have hre := congrArg Complex.re hexp
    rw [Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re] at hre
    have hdiv : ‖hsInner X Y‖ ^ 2 / hsNormSq X ≤ hsNormSq Y := by linarith
    have hmul := (div_le_iff₀ hXpos).mp hdiv
    linarith

/-- Single-qubit Pauli matrices indexed by `0 = I, 1 = X, 2 = Y, 3 = Z`. -/
def pauli1 : Fin 4 → Matrix Bool Bool ℂ
  | 0 => fun i j => if i = j then 1 else 0
  | 1 => fun i j => if i = j then 0 else 1
  | 2 => fun i j => match i, j with
    | false, true => -Complex.I
    | true, false => Complex.I
    | _, _ => 0
  | 3 => fun i j => match i, j with
    | false, false => 1
    | true, true => -1
    | _, _ => 0

private lemma pauli1_hermitian (a : Fin 4) : (pauli1 a)ᴴ = pauli1 a := by
  fin_cases a <;> ext i j <;> rw [Matrix.conjTranspose_apply] <;> cases i <;> cases j <;>
    simp [pauli1]

private lemma pauli1_ortho (a b : Fin 4) :
    (∑ i : Bool, ∑ j : Bool, star (pauli1 a i j) * pauli1 b i j) =
      if a = b then 2 else 0 := by
  fin_cases a <;> fin_cases b <;> simp [pauli1] <;> norm_num

private lemma pauli1_complete (i j i' j' : Bool) :
    (∑ a : Fin 4, star (pauli1 a i j) * pauli1 a i' j') =
      if i = i' ∧ j = j' then 2 else 0 := by
  cases i <;> cases j <;> cases i' <;> cases j' <;>
    simp [Fin.sum_univ_four, pauli1] <;> norm_num

/-- Four-qubit Hermitian Pauli word `pauli4 w = ⨂_{k=0}^3 pauli1 (w k)`. -/
def pauli4 (w : W4) : M4 :=
  fun x y => ∏ k : Fin 4, pauli1 (w k) (x k) (y k)

/-- Pauli weight `wt(w) ∈ {0, 1, 2, 3, 4}`. -/
def pauliWeight (w : W4) : ℕ :=
  (Finset.univ.filter (fun k : Fin 4 => w k ≠ 0)).card

private lemma pauliWeight_lt_five (w : W4) : pauliWeight w < 5 := by
  unfold pauliWeight
  have hle : (Finset.univ.filter (fun k : Fin 4 => w k ≠ 0)).card ≤
      (Finset.univ : Finset (Fin 4)).card := Finset.card_filter_le _ _
  simp only [Finset.card_univ, Fintype.card_fin] at hle
  omega

private lemma pauli4_hermitian (w : W4) : (pauli4 w)ᴴ = pauli4 w := by
  ext x y
  rw [Matrix.conjTranspose_apply]
  unfold pauli4
  rw [star_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  have h := congr_fun (congr_fun (pauli1_hermitian (w k)) (x k)) (y k)
  simpa [Matrix.conjTranspose_apply] using h

private lemma pauli4_zero : pauli4 (fun _ => 0) = 1 := by
  ext x y
  by_cases hxy : x = y
  · subst hxy
    simp [pauli4, pauli1]
  · simp only [pauli4, Matrix.one_apply, hxy, ↓reduceIte]
    have hex : ∃ k : Fin 4, x k ≠ y k := by
      by_contra h
      push Not at h
      exact hxy (funext h)
    rcases hex with ⟨k, hk⟩
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [pauli1, hk])

private lemma pauliWeight_eq_zero_iff (w : W4) : pauliWeight w = 0 ↔ w = fun _ => 0 := by
  unfold pauliWeight
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h
    funext k
    by_contra hk
    exact h (Finset.mem_univ k) hk
  · rintro rfl k _
    simp

private lemma hsInner_pauli4 (w₁ w₂ : W4) :
    hsInner (pauli4 w₁) (pauli4 w₂) = if w₁ = w₂ then 16 else 0 := by
  let e : Q4 × Q4 ≃ (Fin 4 → Bool × Bool) :=
    { toFun := fun p k => (p.1 k, p.2 k)
      invFun := fun f => (fun k => (f k).1, fun k => (f k).2)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  have h1 : hsInner (pauli4 w₁) (pauli4 w₂) =
      ∑ xy : Fin 4 → Bool × Bool,
        ∏ k : Fin 4, star (pauli1 (w₁ k) (xy k).1 (xy k).2) *
          pauli1 (w₂ k) (xy k).1 (xy k).2 := by
    unfold hsInner pauli4
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv e _ _ ?_
    intro ⟨x, y⟩
    rw [star_prod, ← Finset.prod_mul_distrib]
    rfl
  rw [h1]
  have hps := (Fintype.prod_sum (fun k (p : Bool × Bool) =>
      star (pauli1 (w₁ k) p.1 p.2) * pauli1 (w₂ k) p.1 p.2)).symm
  rw [hps]
  have hfac : ∀ k : Fin 4,
      (∑ p : Bool × Bool, star (pauli1 (w₁ k) p.1 p.2) * pauli1 (w₂ k) p.1 p.2) =
        if w₁ k = w₂ k then 2 else 0 := fun k => by
    rw [Fintype.sum_prod_type]
    exact pauli1_ortho (w₁ k) (w₂ k)
  simp_rw [hfac]
  by_cases h : w₁ = w₂
  · subst h
    simp only [↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  · simp only [h, ↓reduceIte]
    have hex : ∃ k : Fin 4, w₁ k ≠ w₂ k := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    rcases hex with ⟨k, hk⟩
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

private lemma pauli4_complete (x y x' y' : Q4) :
    (∑ w : W4, star (pauli4 w x y) * pauli4 w x' y') =
      if x = x' ∧ y = y' then 16 else 0 := by
  have h1 : (∑ w : W4, star (pauli4 w x y) * pauli4 w x' y') =
      ∏ k : Fin 4, ∑ a : Fin 4, star (pauli1 a (x k) (y k)) * pauli1 a (x' k) (y' k) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    unfold pauli4
    rw [star_prod, ← Finset.prod_mul_distrib]
  rw [h1]
  simp_rw [pauli1_complete]
  by_cases h : x = x' ∧ y = y'
  · rcases h with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  · simp only [h, ↓reduceIte]
    have hex : ∃ k : Fin 4, ¬ (x k = x' k ∧ y k = y' k) := by
      by_contra hall
      push Not at hall
      exact h ⟨funext fun k => (hall k).1, funext fun k => (hall k).2⟩
    rcases hex with ⟨k, hk⟩
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

private lemma pauli4_trace_eq_hsInner (w : W4) (L : M4) :
    (pauli4 w * L).trace = hsInner (pauli4 w) L := by
  rw [hsInner_eq_trace_conjTranspose_mul, pauli4_hermitian]

private lemma pauli4_expansion (L : M4) :
    L = (1 / 16 : ℂ) • ∑ w : W4, (pauli4 w * L).trace • pauli4 w := by
  ext x' y'
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, pauli4_trace_eq_hsInner]
  unfold hsInner
  have hlhs : L x' y' = (1 / 16 : ℂ) * ∑ x : Q4, ∑ y : Q4,
      L x y * ∑ w : W4, star (pauli4 w x y) * pauli4 w x' y' := by
    simp_rw [pauli4_complete]
    have hsum : (∑ x : Q4, ∑ y : Q4, L x y * (if x = x' ∧ y = y' then (16 : ℂ) else 0)) =
        L x' y' * 16 := by
      trans (∑ x : Q4, if x = x' then L x y' * 16 else 0)
      · refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x = x'
        · subst hx
          simp [Finset.sum_ite_eq']
        · simp [hx]
      · simp [Finset.sum_ite_eq']
    rw [hsum]
    ring
  rw [hlhs]
  apply congrArg ((1 / 16 : ℂ) * ·)
  have h1 : ∀ w : W4,
      (∑ x : Q4, ∑ y : Q4, star (pauli4 w x y) * L x y) * pauli4 w x' y' =
        ∑ x : Q4, ∑ y : Q4, L x y * (star (pauli4 w x y) * pauli4 w x' y') := by
    intro w
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => by ring
  simp_rw [h1]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.mul_sum]

/-- Pauli weight-`j` sector weight `A_j(L) = ∑_{wt(W)=j} |Tr(W L)|²`. -/
def A_sec (j : ℕ) (L : M4) : ℝ :=
  ∑ w ∈ Finset.univ.filter (fun w : W4 => pauliWeight w = j), ‖(pauli4 w * L).trace‖ ^ 2

private lemma A_sec_nonneg (j : ℕ) (L : M4) : 0 ≤ A_sec j L :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma A_sec_zero (L : M4) : A_sec 0 L = ‖L.trace‖ ^ 2 := by
  unfold A_sec
  have hfilt : Finset.univ.filter (fun w : W4 => pauliWeight w = 0) = {fun _ => 0} := by
    ext w
    simp [pauliWeight_eq_zero_iff]
  rw [hfilt, Finset.sum_singleton, pauli4_zero, one_mul]

private lemma sum_A_sec_eq_sum_all (L : M4) :
    ∑ j ∈ Finset.range 5, A_sec j L = ∑ w : W4, ‖(pauli4 w * L).trace‖ ^ 2 := by
  unfold A_sec
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ => trivial, fun _ => ⟨pauliWeight w, pauliWeight_lt_five w, rfl⟩⟩
  · intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro w hwi hwj
    simp only [Finset.mem_filter] at hwi hwj
    exact hij (hwi.2.symm.trans hwj.2)

/-- Rational Pauli-sector witness `q(L) = ∑_{j=0}^4 c_j A_j(L) / 16`. -/
def qWit (L : M4) : ℝ :=
  (c0 * A_sec 0 L + c1 * A_sec 1 L + c2 * A_sec 2 L + c3 * A_sec 3 L + c4 * A_sec 4 L) / 16

private lemma pauli4_trace_conjTranspose (w : W4) (L : M4) :
    (pauli4 w * Lᴴ).trace = star ((pauli4 w * L).trace) := by
  calc (pauli4 w * Lᴴ).trace
      = (L * pauli4 w)ᴴ.trace := by rw [Matrix.conjTranspose_mul, pauli4_hermitian]
    _ = star (L * pauli4 w).trace := Matrix.trace_conjTranspose _
    _ = star (pauli4 w * L).trace := by rw [Matrix.trace_mul_comm]

/-- **Theorem (Four-qubit Pauli orthonormality, Parseval, and adjoint invariance)**:
`pauli4 w` are Hermitian and orthogonal with norm squared `16`, satisfy Parseval
`∑_{j=0}^4 A_j(L) = 16 ‖L‖_HS²`, and preserve all sectors and `q(L)` under `L ↦ Lᴴ`. -/
theorem pauli4_orthonormal_and_parseval (L : M4) :
    (∀ w : W4, (pauli4 w)ᴴ = pauli4 w) ∧
    (∀ w₁ w₂ : W4, hsInner (pauli4 w₁) (pauli4 w₂) = if w₁ = w₂ then 16 else 0) ∧
    (∑ j ∈ Finset.range 5, A_sec j L = 16 * hsNormSq L) ∧
    (∀ j : ℕ, A_sec j Lᴴ = A_sec j L) ∧
    qWit Lᴴ = qWit L := by
  have hparseval : ∑ j ∈ Finset.range 5, A_sec j L = 16 * hsNormSq L := by
    rw [sum_A_sec_eq_sum_all]
    have hc : ((∑ w : W4, ‖(pauli4 w * L).trace‖ ^ 2 : ℝ) : ℂ) = (16 * hsNormSq L : ℂ) := by
      have hexp := pauli4_expansion L
      have hhs : hsInner L L = (1 / 16 : ℂ) * ∑ w : W4,
          star ((pauli4 w * L).trace) * (pauli4 w * L).trace := by
        conv_lhs => rw [hexp]
        rw [hsInner_smul_left, hsInner_smul_right, hsInner_sum_left]
        have hterm : ∀ w : W4,
            hsInner ((pauli4 w * L).trace • pauli4 w) (∑ w' : W4, (pauli4 w' * L).trace • pauli4 w') =
              16 * (star (pauli4 w * L).trace * (pauli4 w * L).trace) := by
          intro w
          rw [hsInner_sum_right]
          have hsub : ∀ w' : W4,
              hsInner ((pauli4 w * L).trace • pauli4 w) ((pauli4 w' * L).trace • pauli4 w') =
                if w = w' then 16 * (star (pauli4 w * L).trace * (pauli4 w * L).trace) else 0 := by
            intro w'
            rw [hsInner_smul_left, hsInner_smul_right, hsInner_pauli4]
            by_cases hww : w = w'
            · subst hww; simp; ring
            · simp [hww]
          simp_rw [hsub]
          simp [Finset.sum_ite_eq]
        simp_rw [hterm]
        have hstar16 : star (1 / 16 : ℂ) = (1 / 16 : ℂ) := by norm_num
        rw [hstar16, ← Finset.mul_sum]
        ring
      rw [hsInner_self] at hhs
      have h16 : (16 : ℂ) * (hsNormSq L : ℂ) =
          ∑ w : W4, star ((pauli4 w * L).trace) * (pauli4 w * L).trace := by
        rw [hhs]; ring
      rw [Complex.ofReal_sum, h16]
      refine Finset.sum_congr rfl fun w _ => (star_mul_self_eq_norm_sq _).symm
    exact_mod_cast hc
  have hadj : ∀ j : ℕ, A_sec j Lᴴ = A_sec j L := fun j => by
    unfold A_sec
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [pauli4_trace_conjTranspose, norm_star]
  refine ⟨pauli4_hermitian, hsInner_pauli4, hparseval, hadj, ?_⟩
  unfold qWit
  simp_rw [hadj]

/-- Weight eigenvalue of `D_p`: `(p, c₁, c₂, c₃, c₄)` by Pauli weight. -/
def eigD (p : ℝ) : ℕ → ℝ
  | 0 => p
  | 1 => c1
  | 2 => c2
  | 3 => c3
  | _ => c4

private lemma eigD_pos {p : ℝ} (hp : 0 < p) (j : ℕ) : 0 < eigD p j := by
  have hc := witness_coeffs_and_threshold_identities
  match j with
  | 0 => exact hp
  | 1 => exact hc.2.2.2.2.1
  | 2 => change 0 < c2; linarith [hc.2.1, hc.2.2.2.2.1]
  | 3 => change 0 < c3; linarith [hc.2.1, hc.2.2.1, hc.2.2.2.2.1]
  | _ + 4 => change 0 < c4; linarith [hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1]

private lemma eigD_ge_min {p : ℝ} (j : ℕ) : min p c1 ≤ eigD p j := by
  have hc := witness_coeffs_and_threshold_identities
  match j with
  | 0 => exact min_le_left p c1
  | 1 => exact min_le_right p c1
  | 2 => exact le_trans (min_le_right p c1) (le_of_lt hc.2.1)
  | 3 => exact le_trans (min_le_right p c1) (le_of_lt (lt_trans hc.2.1 hc.2.2.1))
  | j + 4 =>
    exact le_trans (min_le_right p c1)
      (le_of_lt (lt_trans hc.2.1 (lt_trans hc.2.2.1 hc.2.2.2.1)))

/-- Strictly positive Pauli-diagonal superoperator `D_p` as a `ℂ`-linear map on `M₁₆(ℂ)`. -/
def Dp (p : ℝ) : M4 →ₗ[ℂ] M4 where
  toFun L := (1 / 16 : ℂ) • ∑ w : W4, ((eigD p (pauliWeight w) : ℂ) * (pauli4 w * L).trace) • pauli4 w
  map_add' X Y := by
    rw [← smul_add, ← Finset.sum_add_distrib]
    apply congrArg ((1 / 16 : ℂ) • ·)
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [mul_add, Matrix.trace_add, mul_add, add_smul]
  map_smul' a X := by
    simp only [RingHom.id_apply]
    rw [smul_comm (a : ℂ) (1 / 16 : ℂ)]
    apply congrArg ((1 / 16 : ℂ) • ·)
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, smul_smul]
    exact congrArg (· • pauli4 w) (by ring)

/-- Inverse superoperator `E_p = D_p⁻¹` as a `ℂ`-linear map on `M₁₆(ℂ)`. -/
def Ep (p : ℝ) : M4 →ₗ[ℂ] M4 where
  toFun L := (1 / 16 : ℂ) • ∑ w : W4, ((((eigD p (pauliWeight w))⁻¹ : ℝ) : ℂ) * (pauli4 w * L).trace) • pauli4 w
  map_add' X Y := by
    rw [← smul_add, ← Finset.sum_add_distrib]
    apply congrArg ((1 / 16 : ℂ) • ·)
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [mul_add, Matrix.trace_add, mul_add, add_smul]
  map_smul' a X := by
    simp only [RingHom.id_apply]
    rw [smul_comm (a : ℂ) (1 / 16 : ℂ)]
    apply congrArg ((1 / 16 : ℂ) • ·)
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, smul_smul]
    exact congrArg (· • pauli4 w) (by ring)

private lemma hsInner_pauli4_sum (f : W4 → ℂ) (w₀ : W4) :
    hsInner (pauli4 w₀) ((1 / 16 : ℂ) • ∑ w : W4, f w • pauli4 w) = f w₀ := by
  rw [hsInner_smul_right, hsInner_sum_right]
  have hterm : ∀ w : W4, hsInner (pauli4 w₀) (f w • pauli4 w) =
      if w₀ = w then f w₀ * 16 else 0 := by
    intro w
    rw [hsInner_smul_right, hsInner_pauli4]
    by_cases h : w₀ = w
    · subst h; simp
    · simp [h]
  simp_rw [hterm]
  simp [Finset.sum_ite_eq]
  ring

private lemma trace_pauli4_Dp (p : ℝ) (w : W4) (L : M4) :
    (pauli4 w * Dp p L).trace = (eigD p (pauliWeight w) : ℂ) * (pauli4 w * L).trace := by
  rw [pauli4_trace_eq_hsInner]
  exact hsInner_pauli4_sum _ w

private lemma trace_pauli4_Ep (p : ℝ) (w : W4) (L : M4) :
    (pauli4 w * Ep p L).trace = (((eigD p (pauliWeight w))⁻¹ : ℝ) : ℂ) * (pauli4 w * L).trace := by
  rw [pauli4_trace_eq_hsInner]
  exact hsInner_pauli4_sum _ w

private lemma hsInner_diag_superop (lam : W4 → ℝ) (X Y : M4) :
    hsInner X ((1 / 16 : ℂ) • ∑ w : W4, ((lam w : ℂ) * (pauli4 w * Y).trace) • pauli4 w) =
      (1 / 16 : ℂ) * ∑ w : W4, (lam w : ℂ) * star ((pauli4 w * X).trace) * (pauli4 w * Y).trace := by
  rw [hsInner_smul_right, hsInner_sum_right]
  apply congrArg ((1 / 16 : ℂ) * ·)
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [hsInner_smul_right, ← hsInner_conj_symm (pauli4 w) X, ← pauli4_trace_eq_hsInner]
  ring

private lemma hsInner_Dp (p : ℝ) (X Y : M4) :
    hsInner X (Dp p Y) =
      (1 / 16 : ℂ) * ∑ w : W4,
        (eigD p (pauliWeight w) : ℂ) * star ((pauli4 w * X).trace) * (pauli4 w * Y).trace :=
  hsInner_diag_superop (fun w => eigD p (pauliWeight w)) X Y

private lemma hsInner_Ep (p : ℝ) (X Y : M4) :
    hsInner X (Ep p Y) =
      (1 / 16 : ℂ) * ∑ w : W4,
        (((eigD p (pauliWeight w))⁻¹ : ℝ) : ℂ) * star ((pauli4 w * X).trace) * (pauli4 w * Y).trace :=
  hsInner_diag_superop (fun w => (eigD p (pauliWeight w))⁻¹) X Y

private lemma sum_weighted_pauli_sectors (f : ℕ → ℝ) (L : M4) :
    ∑ w : W4, f (pauliWeight w) * ‖(pauli4 w * L).trace‖ ^ 2 =
      ∑ j ∈ Finset.range 5, f j * A_sec j L := by
  have hdisj : Set.PairwiseDisjoint (Finset.range 5 : Set ℕ)
      (fun j => Finset.univ.filter (fun w : W4 => pauliWeight w = j)) := by
    intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro w hwi hwj
    simp only [Finset.mem_filter] at hwi hwj
    exact hij (hwi.2.symm.trans hwj.2)
  have huniv : (Finset.range 5).biUnion (fun j => Finset.univ.filter (fun w : W4 => pauliWeight w = j)) =
      Finset.univ := by
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ => trivial, fun _ => ⟨pauliWeight w, pauliWeight_lt_five w, rfl⟩⟩
  rw [← huniv, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold A_sec
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  simp only [Finset.mem_filter] at hw
  rw [hw.2]

private lemma hsInner_self_Dp (p : ℝ) (L : M4) :
    hsInner L (Dp p L) =
      (((∑ j ∈ Finset.range 5, eigD p j * A_sec j L) / 16 : ℝ) : ℂ) := by
  rw [hsInner_Dp, ← sum_weighted_pauli_sectors, Complex.ofReal_div, Complex.ofReal_sum]
  have h : ∑ w : W4, (eigD p (pauliWeight w) : ℂ) * star (pauli4 w * L).trace * (pauli4 w * L).trace =
      ∑ w : W4, ((eigD p (pauliWeight w) * ‖(pauli4 w * L).trace‖ ^ 2 : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [mul_assoc, star_mul_self_eq_norm_sq, Complex.ofReal_mul]
  rw [h]
  push_cast
  ring

private lemma hsInner_self_Ep (p : ℝ) (L : M4) :
    hsInner L (Ep p L) =
      (((∑ j ∈ Finset.range 5, (eigD p j)⁻¹ * A_sec j L) / 16 : ℝ) : ℂ) := by
  rw [hsInner_Ep, ← sum_weighted_pauli_sectors, Complex.ofReal_div, Complex.ofReal_sum]
  have h : ∑ w : W4, (((eigD p (pauliWeight w))⁻¹ : ℝ) : ℂ) * star (pauli4 w * L).trace * (pauli4 w * L).trace =
      ∑ w : W4, (((eigD p (pauliWeight w))⁻¹ * ‖(pauli4 w * L).trace‖ ^ 2 : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [mul_assoc, star_mul_self_eq_norm_sq, Complex.ofReal_mul]
  rw [h]
  push_cast
  ring

/-- **Theorem (Superoperators `D_p` and `E_p` properties)**:
For `p > 0`, `D_p` and `E_p` are mutually inverse, self-adjoint, strictly positive,
represent `q(L) = ⟪L, D_p L⟫_HS - t_p |Tr L|²`, evaluate `⟪P, E_p P⟫_HS`, and obey
`⟪v, E_p v⟫_HS ≤ (min p c₁)⁻¹ ‖v‖_HS²`. -/
theorem superop_Dp_Ep_properties {p : ℝ} (hp : 0 < p) :
    (∀ L : M4, Dp p (Ep p L) = L) ∧
    (∀ L : M4, Ep p (Dp p L) = L) ∧
    (∀ X Y : M4, hsInner (Dp p X) Y = hsInner X (Dp p Y)) ∧
    (∀ X Y : M4, hsInner (Ep p X) Y = hsInner X (Ep p Y)) ∧
    (∀ L : M4, qWit L = (hsInner L (Dp p L)).re - tVal p * ‖L.trace‖ ^ 2) ∧
    (∀ L : M4, (hsInner L (Ep p L)).re =
      (∑ j ∈ Finset.range 5, (eigD p j)⁻¹ * A_sec j L) / 16) ∧
    (∀ v : M4, (hsInner v (Ep p v)).re ≤ (min p c1)⁻¹ * hsNormSq v) := by
  have hDE : ∀ L : M4, Dp p (Ep p L) = L := fun L => by
    conv_rhs => rw [pauli4_expansion L]
    change (1 / 16 : ℂ) • ∑ w : W4,
      ((eigD p (pauliWeight w) : ℂ) * (pauli4 w * Ep p L).trace) • pauli4 w = _
    apply congrArg ((1 / 16 : ℂ) • ·)
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [trace_pauli4_Ep]
    have hne : (eigD p (pauliWeight w) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (eigD_pos hp _))
    exact congrArg (· • pauli4 w) (by rw [Complex.ofReal_inv]; field_simp [hne])
  have hED : ∀ L : M4, Ep p (Dp p L) = L := fun L => by
    conv_rhs => rw [pauli4_expansion L]
    change (1 / 16 : ℂ) • ∑ w : W4,
      ((((eigD p (pauliWeight w))⁻¹ : ℝ) : ℂ) * (pauli4 w * Dp p L).trace) • pauli4 w = _
    apply congrArg ((1 / 16 : ℂ) • ·)
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [trace_pauli4_Dp]
    have hne : (eigD p (pauliWeight w) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (eigD_pos hp _))
    exact congrArg (· • pauli4 w) (by rw [Complex.ofReal_inv]; field_simp [hne])
  have hDsa : ∀ X Y : M4, hsInner (Dp p X) Y = hsInner X (Dp p Y) := fun X Y => by
    rw [← hsInner_conj_symm Y (Dp p X), hsInner_Dp, hsInner_Dp]
    simp only [star_mul, star_sum, star_star]
    have h16 : star (1 / 16 : ℂ) = (1 / 16 : ℂ) := by norm_num
    rw [h16, mul_comm _ (1 / 16 : ℂ)]
    apply congrArg ((1 / 16 : ℂ) * ·)
    refine Finset.sum_congr rfl fun w _ => ?_
    have hr : star (eigD p (pauliWeight w) : ℂ) = (eigD p (pauliWeight w) : ℂ) :=
      Complex.conj_ofReal _
    rw [hr]
    ring
  have hEsa : ∀ X Y : M4, hsInner (Ep p X) Y = hsInner X (Ep p Y) := fun X Y => by
    rw [← hsInner_conj_symm Y (Ep p X), hsInner_Ep, hsInner_Ep]
    simp only [star_mul, star_sum, star_star]
    have h16 : star (1 / 16 : ℂ) = (1 / 16 : ℂ) := by norm_num
    rw [h16, mul_comm _ (1 / 16 : ℂ)]
    apply congrArg ((1 / 16 : ℂ) * ·)
    refine Finset.sum_congr rfl fun w _ => ?_
    have hr : star (((eigD p (pauliWeight w))⁻¹ : ℝ) : ℂ) = (((eigD p (pauliWeight w))⁻¹ : ℝ) : ℂ) :=
      Complex.conj_ofReal _
    rw [hr]
    ring
  have hq : ∀ L : M4, qWit L = (hsInner L (Dp p L)).re - tVal p * ‖L.trace‖ ^ 2 := fun L => by
    rw [hsInner_self_Dp, Complex.ofReal_re]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, eigD]
    unfold qWit tVal dVal
    rw [A_sec_zero]
    ring
  have hEre : ∀ L : M4, (hsInner L (Ep p L)).re =
      (∑ j ∈ Finset.range 5, (eigD p j)⁻¹ * A_sec j L) / 16 := fun L => by
    rw [hsInner_self_Ep, Complex.ofReal_re]
  have hEub : ∀ v : M4, (hsInner v (Ep p v)).re ≤ (min p c1)⁻¹ * hsNormSq v := fun v => by
    rw [hEre]
    have hc1pos : 0 < c1 := witness_coeffs_and_threshold_identities.2.2.2.2.1
    have hminpos : 0 < min p c1 := lt_min hp hc1pos
    have hle : ∑ j ∈ Finset.range 5, (eigD p j)⁻¹ * A_sec j v ≤
        ∑ j ∈ Finset.range 5, (min p c1)⁻¹ * A_sec j v := by
      refine Finset.sum_le_sum fun j _ => ?_
      exact mul_le_mul_of_nonneg_right
        ((inv_le_inv₀ (eigD_pos hp j) hminpos).mpr (eigD_ge_min j)) (A_sec_nonneg j v)
    rw [← Finset.mul_sum, (pauli4_orthonormal_and_parseval v).2.2.1] at hle
    linarith
  exact ⟨hDE, hED, hDsa, hEsa, hq, hEre, hEub⟩

attribute [irreducible] Dp Ep hsInner A_sec

/-! ## Section 2: Lemma 1 (Positive Compression, Sharpness, and Schur Complement Eq. (1)) -/

/-- Left-support subspace `{X ∈ M₁₆(ℂ) | P X = X}`. -/
def leftSubspace (P : M4) : Submodule ℂ M4 where
  carrier := {X : M4 | P * X = X}
  add_mem' := by intro X Y hX hY; change P * (X + Y) = X + Y; rw [mul_add, hX, hY]
  zero_mem' := by change P * 0 = 0; simp
  smul_mem' := by intro a X hX; change P * (a • X) = a • X; rw [Matrix.mul_smul, hX]

/-- Compression `X ↦ P * T(X)` restricted to `leftSubspace P`. -/
def compressMap (T : M4 →ₗ[ℂ] M4) (P : M4) (hP2 : P * P = P) :
    leftSubspace P →ₗ[ℂ] leftSubspace P where
  toFun X := ⟨P * T X.1, by change P * (P * T X.1) = P * T X.1; rw [← Matrix.mul_assoc, hP2]⟩
  map_add' X Y := by ext; simp [mul_add]
  map_smul' a X := by ext; simp

private lemma compressMap_bijective_of_pos (T : M4 →ₗ[ℂ] M4) (P : M4)
    (hPH : Pᴴ = P) (hP2 : P * P = P)
    (hTpos : ∀ X : M4, X ≠ 0 → 0 < (hsInner X (T X)).re) :
    Function.Bijective (compressMap T P hP2) := by
  have hker : ∀ X : M4, P * X = X → P * T X = 0 → X = 0 := by
    intro X hX hPTX
    have hinner : hsInner X (T X) = 0 := by
      calc hsInner X (T X) = hsInner (P * X) (T X) := by rw [hX]
        _ = hsInner X (Pᴴ * T X) := hsInner_mul_left_adj P X (T X)
        _ = hsInner X (P * T X) := by rw [hPH]
        _ = hsInner X 0 := by rw [hPTX]
        _ = 0 := hsInner_zero_right X
    by_contra hne
    have hpos := hTpos X hne
    rw [hinner, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  have hinj : Function.Injective (compressMap T P hP2) := by
    rw [injective_iff_map_eq_zero]
    intro ⟨X, hX⟩ h0
    exact Subtype.ext (hker X hX (congrArg Subtype.val h0))
  refine ⟨hinj, ?_⟩
  let S : M4 →ₗ[ℂ] M4 :=
    { toFun := fun X => P * T (P * X) + (1 - P) * X
      map_add' := fun X Y => by simp only [mul_add, map_add]; abel
      map_smul' := fun a X => by simp only [Matrix.mul_smul, map_smul, smul_add, RingHom.id_apply] }
  have hSinj : Function.Injective S := by
    rw [injective_iff_map_eq_zero]
    intro X hSX
    have hP0 : P * T (P * X) = 0 := by
      have hmul := congrArg (P * ·) hSX
      have hPsub : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hP2, sub_self]
      have h1 : P * S X = P * T (P * X) := by
        change P * (P * T (P * X) + (1 - P) * X) = P * T (P * X)
        rw [mul_add, ← Matrix.mul_assoc, hP2, ← Matrix.mul_assoc, hPsub, zero_mul, add_zero]
      rw [h1, mul_zero] at hmul
      exact hmul
    have hPX0 : P * X = 0 := hker (P * X) (by rw [← Matrix.mul_assoc, hP2]) hP0
    have hQX0 : (1 - P) * X = 0 := by
      change P * T (P * X) + (1 - P) * X = 0 at hSX
      rw [hP0, zero_add] at hSX
      exact hSX
    calc X = P * X + (1 - P) * X := by rw [sub_mul, one_mul, add_sub_cancel]
      _ = 0 := by rw [hPX0, hQX0, add_zero]
  let eM : M4 ≃ₗ[ℂ] (Q4 × Q4 → ℂ) :=
    { toFun := fun A p => A p.1 p.2
      invFun := fun f x y => f (x, y)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let S' : (Q4 × Q4 → ℂ) →ₗ[ℂ] (Q4 × Q4 → ℂ) :=
    eM.toLinearMap.comp (S.comp eM.symm.toLinearMap)
  have hS'inj : Function.Injective S' :=
    eM.injective.comp (hSinj.comp eM.symm.injective)
  have hS'surj : Function.Surjective S' := LinearMap.injective_iff_surjective.mp hS'inj
  intro ⟨Y, hY⟩
  obtain ⟨v, hv⟩ := hS'surj (eM Y)
  have hSX : S (eM.symm v) = Y := eM.injective hv
  refine ⟨⟨P * eM.symm v, by change P * (P * eM.symm v) = P * eM.symm v; rw [← Matrix.mul_assoc, hP2]⟩, ?_⟩
  apply Subtype.ext
  change P * T (P * eM.symm v) = Y
  have hPsub : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hP2, sub_self]
  have hmul := congrArg (P * ·) hSX
  change P * (P * T (P * eM.symm v) + (1 - P) * eM.symm v) = P * Y at hmul
  rw [mul_add, ← Matrix.mul_assoc, hP2, ← Matrix.mul_assoc, hPsub, zero_mul, add_zero, hY] at hmul
  exact hmul

private lemma Dp_strictly_pos {p : ℝ} (hp : 0 < p) (X : M4) (hX : X ≠ 0) :
    0 < (hsInner X (Dp p X)).re := by
  rw [hsInner_self_Dp, Complex.ofReal_re]
  have hc1pos : 0 < c1 := witness_coeffs_and_threshold_identities.2.2.2.2.1
  have hminpos : 0 < min p c1 := lt_min hp hc1pos
  have hge : ∑ j ∈ Finset.range 5, min p c1 * A_sec j X ≤
      ∑ j ∈ Finset.range 5, eigD p j * A_sec j X :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (eigD_ge_min j) (A_sec_nonneg j X)
  rw [← Finset.mul_sum, (pauli4_orthonormal_and_parseval X).2.2.1] at hge
  have hnormpos : 0 < hsNormSq X :=
    lt_of_le_of_ne (hsNormSq_nonneg X) (Ne.symm (mt (hsNormSq_eq_zero_iff X).mp hX))
  have hpos : 0 < min p c1 * (16 * hsNormSq X) :=
    mul_pos hminpos (mul_pos (by norm_num : (0 : ℝ) < 16) hnormpos)
  have hsum_pos : 0 < ∑ j ∈ Finset.range 5, eigD p j * A_sec j X := lt_of_lt_of_le hpos hge
  exact div_pos hsum_pos (by norm_num)

private lemma Ep_strictly_pos {p : ℝ} (hp : 0 < p) (X : M4) (hX : X ≠ 0) :
    0 < (hsInner X (Ep p X)).re := by
  rw [hsInner_self_Ep, Complex.ofReal_re]
  have hmax : ∀ j : ℕ, eigD p j ≤ max p c4 := by
    have hc := witness_coeffs_and_threshold_identities
    intro j
    match j with
    | 0 => exact le_max_left p c4
    | 1 => exact le_trans (le_of_lt (lt_trans hc.2.1 (lt_trans hc.2.2.1 hc.2.2.2.1))) (le_max_right p c4)
    | 2 => exact le_trans (le_of_lt (lt_trans hc.2.2.1 hc.2.2.2.1)) (le_max_right p c4)
    | 3 => exact le_trans (le_of_lt hc.2.2.2.1) (le_max_right p c4)
    | j + 4 => exact le_max_right p c4
  have hmaxpos : 0 < max p c4 := lt_of_lt_of_le hp (le_max_left p c4)
  have hge : ∑ j ∈ Finset.range 5, (max p c4)⁻¹ * A_sec j X ≤
      ∑ j ∈ Finset.range 5, (eigD p j)⁻¹ * A_sec j X :=
    Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right ((inv_le_inv₀ hmaxpos (eigD_pos hp j)).mpr (hmax j))
        (A_sec_nonneg j X)
  rw [← Finset.mul_sum, (pauli4_orthonormal_and_parseval X).2.2.1] at hge
  have hnormpos : 0 < hsNormSq X :=
    lt_of_le_of_ne (hsNormSq_nonneg X) (Ne.symm (mt (hsNormSq_eq_zero_iff X).mp hX))
  have hinvpos : 0 < (max p c4)⁻¹ := inv_pos.mpr hmaxpos
  have hpos : 0 < (max p c4)⁻¹ * (16 * hsNormSq X) :=
    mul_pos hinvpos (mul_pos (by norm_num : (0 : ℝ) < 16) hnormpos)
  have hsum_pos : 0 < ∑ j ∈ Finset.range 5, (eigD p j)⁻¹ * A_sec j X := lt_of_lt_of_le hpos hge
  exact div_pos hsum_pos (by norm_num)

/-- **Lemma 1 (Part 1 — Positive compression bound and sharpness)**:
For any `p > 0`, any nonzero Hermitian orthogonal projection `P` (`Pᴴ = P`, `P² = P`),
there exists a unique `X₀` with `P X₀ = X₀` and `P D_p(X₀) = P`. Writing
`a_p(P) = Re ⟪P, X₀⟫_HS > 0`, every `L ∈ M₁₆(ℂ)` with `P L = L` satisfies
`q(L) ≥ (a_p(P)⁻¹ - t_p) |Tr L|²`, with equality at `L = α • X₀` for every `α : ℂ`. -/
theorem lemma1_compression_bound_and_sharpness {p : ℝ} (hp : 0 < p)
    (P : M4) (hPH : Pᴴ = P) (hP2 : P * P = P) (hPne : P ≠ 0) :
    ∃! X₀ : M4, P * X₀ = X₀ ∧ P * Dp p X₀ = P ∧
      let a := (hsInner P X₀).re
      0 < a ∧
      (∀ L : M4, P * L = L → qWit L ≥ (a⁻¹ - tVal p) * ‖L.trace‖ ^ 2) ∧
      (∀ α : ℂ, qWit (α • X₀) = (a⁻¹ - tVal p) * ‖(α • X₀).trace‖ ^ 2) := by
  have hbij := compressMap_bijective_of_pos (Dp p) P hPH hP2 (Dp_strictly_pos hp)
  have hPmem : P ∈ leftSubspace P := hP2
  obtain ⟨⟨X₀, hX₀mem⟩, hX₀eq⟩ := hbij.2 ⟨P, hPmem⟩
  have hPX₀ : P * X₀ = X₀ := hX₀mem
  have hPDX₀ : P * Dp p X₀ = P := congrArg Subtype.val hX₀eq
  have hX₀ne : X₀ ≠ 0 := by
    intro h0
    rw [h0, map_zero, mul_zero] at hPDX₀
    exact hPne hPDX₀.symm
  have hinner_eq : hsInner P X₀ = hsInner X₀ (Dp p X₀) := by
    calc hsInner P X₀ = hsInner (P * Dp p X₀) X₀ := by rw [hPDX₀]
      _ = hsInner (Dp p X₀) (Pᴴ * X₀) := hsInner_mul_left_adj P (Dp p X₀) X₀
      _ = hsInner (Dp p X₀) X₀ := by rw [hPH, hPX₀]
      _ = hsInner X₀ (Dp p X₀) := (superop_Dp_Ep_properties hp).2.2.1 X₀ X₀
  have ha_real : hsInner P X₀ = ((hsInner P X₀).re : ℂ) := by
    rw [hinner_eq, hsInner_self_Dp, Complex.ofReal_re]
  have ha_pos : 0 < (hsInner P X₀).re := by
    rw [hinner_eq]
    exact Dp_strictly_pos hp X₀ hX₀ne
  have hbound : ∀ L : M4, P * L = L →
      qWit L ≥ ((hsInner P X₀).re⁻¹ - tVal p) * ‖L.trace‖ ^ 2 := by
    intro L hPL
    rw [(superop_Dp_Ep_properties hp).2.2.2.2.1 L]
    set a : ℝ := (hsInner P X₀).re
    set α : ℂ := L.trace / (a : ℂ)
    have h0 : 0 ≤ (hsInner (L - α • X₀) (Dp p (L - α • X₀))).re := by
      by_cases hsub : L - α • X₀ = 0
      · rw [hsub, map_zero, hsInner_zero_left, Complex.zero_re]
      · exact le_of_lt (Dp_strictly_pos hp _ hsub)
    have hLDX₀ : hsInner L (Dp p X₀) = star L.trace := by
      calc hsInner L (Dp p X₀) = hsInner (P * L) (Dp p X₀) := by rw [hPL]
        _ = hsInner L (Pᴴ * Dp p X₀) := hsInner_mul_left_adj P L (Dp p X₀)
        _ = hsInner L P := by rw [hPH, hPDX₀]
        _ = star (hsInner P L) := (hsInner_conj_symm P L).symm
        _ = star L.trace := by rw [hsInner_herm_left_eq_trace P L hPH hPL]
    have hX₀DL : hsInner X₀ (Dp p L) = L.trace := by
      rw [← (superop_Dp_Ep_properties hp).2.2.1 X₀ L, ← hsInner_conj_symm L (Dp p X₀), hLDX₀,
        star_star]
    have hexp : hsInner (L - α • X₀) (Dp p (L - α • X₀)) =
        hsInner L (Dp p L) - ((‖L.trace‖ ^ 2 / a : ℝ) : ℂ) := by
      rw [map_sub, map_smul, hsInner_sub_left, hsInner_sub_right, hsInner_sub_right,
        hsInner_smul_left, hsInner_smul_right, hsInner_smul_left, hsInner_smul_right,
        hLDX₀, hX₀DL, ← hinner_eq, ha_real]
      have hane : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ha_pos)
      have hstarα : star α = star L.trace / (a : ℂ) := by simp [α]
      rw [hstarα]
      have hnorm : ((‖L.trace‖ ^ 2 : ℝ) : ℂ) = star L.trace * L.trace :=
        (star_mul_self_eq_norm_sq _).symm
      rw [Complex.ofReal_div, hnorm]
      simp only [α]
      field_simp [hane]
      ring
    have hre := congrArg Complex.re hexp
    rw [Complex.sub_re, Complex.ofReal_re] at hre
    have hinv : a⁻¹ * ‖L.trace‖ ^ 2 ≤ (hsInner L (Dp p L)).re := by
      have : ‖L.trace‖ ^ 2 / a = a⁻¹ * ‖L.trace‖ ^ 2 := by ring
      linarith
    linarith
  have hsharp : ∀ α : ℂ, qWit (α • X₀) =
      ((hsInner P X₀).re⁻¹ - tVal p) * ‖(α • X₀).trace‖ ^ 2 := by
    intro α
    rw [(superop_Dp_Ep_properties hp).2.2.2.2.1 (α • X₀)]
    have htrX₀ : X₀.trace = ((hsInner P X₀).re : ℂ) :=
      (hsInner_herm_left_eq_trace P X₀ hPH hPX₀).symm.trans ha_real
    have htrα : (α • X₀).trace = α * ((hsInner P X₀).re : ℂ) := by
      rw [Matrix.trace_smul, smul_eq_mul, htrX₀]
    have hDα : hsInner (α • X₀) (Dp p (α • X₀)) =
        ((‖α‖ ^ 2 * (hsInner P X₀).re : ℝ) : ℂ) := by
      rw [map_smul, hsInner_smul_left, hsInner_smul_right, ← hinner_eq, ha_real]
      have hst : star α * α = ((‖α‖ ^ 2 : ℝ) : ℂ) := star_mul_self_eq_norm_sq α
      rw [Complex.ofReal_mul]
      linear_combination hst * ((hsInner P X₀).re : ℂ)
    rw [hDα, Complex.ofReal_re, htrα, norm_mul, Complex.norm_of_nonneg (le_of_lt ha_pos)]
    have hane : (hsInner P X₀).re ≠ 0 := ne_of_gt ha_pos
    field_simp [hane]
  refine ⟨X₀, ⟨hPX₀, hPDX₀, ha_pos, hbound, hsharp⟩, ?_⟩
  intro Y ⟨hPY, hPDY, _⟩
  have hsub : compressMap (Dp p) P hP2 ⟨Y, hPY⟩ = compressMap (Dp p) P hP2 ⟨X₀, hPX₀⟩ := by
    apply Subtype.ext; change P * Dp p Y = P * Dp p X₀; rw [hPDY, hPDX₀]
  exact congrArg Subtype.val (hbij.1 hsub)

/-- **Lemma 1 (Part 2 — Exact Schur complement identity Eq. (1))**:
For `p > 0`, Hermitian projection `P` (`Pᴴ = P`, `P² = P`), and `Q = 1 - P`,
writing `y = Q * E_p(P)`, there exists a unique `z` with `Q * z = z` and
`Q * E_p(z) = y`, and the compression parameter `a_p(P) = Re ⟪P, X₀⟫_HS` satisfies
`a_p(P) = Re ⟪P, E_p(P)⟫_HS - Re ⟪y, z⟫_HS`. -/
theorem lemma1_schur_complement_identity {p : ℝ} (hp : 0 < p)
    (P X₀ : M4) (hPH : Pᴴ = P) (hP2 : P * P = P)
    (hPX₀ : P * X₀ = X₀) (hPDX₀ : P * Dp p X₀ = P) :
    let Q := (1 : M4) - P
    let y := Q * Ep p P
    ∃! z : M4, Q * z = z ∧ Q * Ep p z = y ∧
      (hsInner P X₀).re = (hsInner P (Ep p P)).re - (hsInner y z).re := by
  dsimp only
  set Q : M4 := 1 - P
  set y : M4 := Q * Ep p P
  have hQH : Qᴴ = Q := by simp [Q, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPH]
  have hQ2 : Q * Q = Q := by simp [Q, mul_sub, sub_mul, hP2]
  have hPQ : P * Q = 0 := by simp [Q, mul_sub, hP2]
  have hQy : Q * y = y := by simp [y, ← Matrix.mul_assoc, hQ2]
  have hbij := compressMap_bijective_of_pos (Ep p) Q hQH hQ2 (Ep_strictly_pos hp)
  obtain ⟨⟨z, hzmem⟩, hzeq⟩ := hbij.2 ⟨y, hQy⟩
  have hQz : Q * z = z := hzmem
  have hQEz : Q * Ep p z = y := congrArg Subtype.val hzeq
  have hPz : P * z = 0 := by rw [← hQz, ← Matrix.mul_assoc, hPQ, zero_mul]
  set U : M4 := Ep p (P - z)
  have hQU : Q * U = 0 := by
    simp only [U, map_sub, mul_sub, hQEz]
    exact sub_self y
  have hPU : P * U = U := by
    have : (1 - P) * U = 0 := hQU
    rw [sub_mul, one_mul, sub_eq_zero] at this
    exact this.symm
  have hPDU : P * Dp p U = P := by
    rw [show Dp p U = P - z from (superop_Dp_Ep_properties hp).1 (P - z),
      mul_sub, hP2, hPz, sub_zero]
  have hUX₀ : U = X₀ := by
    have hbijD := compressMap_bijective_of_pos (Dp p) P hPH hP2 (Dp_strictly_pos hp)
    have heq : compressMap (Dp p) P hP2 ⟨U, hPU⟩ = compressMap (Dp p) P hP2 ⟨X₀, hPX₀⟩ := by
      apply Subtype.ext; change P * Dp p U = P * Dp p X₀; rw [hPDU, hPDX₀]
    exact congrArg Subtype.val (hbijD.1 heq)
  have hschur : hsInner P X₀ = hsInner P (Ep p P) - hsInner y z := by
    rw [← hUX₀]
    simp only [U, map_sub, hsInner_sub_right]
    have h1 : hsInner P (Ep p z) = hsInner y z := by
      calc hsInner P (Ep p z) = hsInner (Ep p P) z := ((superop_Dp_Ep_properties hp).2.2.2.1 P z).symm
        _ = hsInner (Ep p P) (Qᴴ * z) := by rw [hQH, hQz]
        _ = hsInner (Q * Ep p P) z := (hsInner_mul_left_adj Q (Ep p P) z).symm
        _ = hsInner y z := rfl
    rw [h1]
  refine ⟨z, ⟨hQz, hQEz, ?_⟩, ?_⟩
  · rw [hschur, Complex.sub_re]
  · intro z' ⟨hQz', hQEz', _⟩
    have heq : compressMap (Ep p) Q hQ2 ⟨z', hQz'⟩ = compressMap (Ep p) Q hQ2 ⟨z, hQz⟩ := by
      apply Subtype.ext; change Q * Ep p z' = Q * Ep p z; rw [hQEz', hQEz]
    exact congrArg Subtype.val (hbij.1 heq)

/-! ## Section 3: Leakage Lower Bounds, Eq. (2), Commutator Identity, and Eq. (3) -/

/-- Weighted profile sum `S(P) = ℓ₂ A₂(P) + ℓ₃ A₃(P) + ℓ₄ A₄(P)`. -/
def S_prof (P : M4) : ℝ :=
  ell2 * A_sec 2 P + ell3 * A_sec 3 P + ell4 * A_sec 4 P

private lemma weighted_cauchy_schwarz {ι : Type*} (s : Finset ι)
    (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (a b : ι → ℂ) :
    ‖∑ i ∈ s, (w i : ℂ) * star (a i) * b i‖ ^ 2 ≤
      (∑ i ∈ s, w i * ‖a i‖ ^ 2) * (∑ i ∈ s, w i * ‖b i‖ ^ 2) := by
  have h1 : ‖∑ i ∈ s, (w i : ℂ) * star (a i) * b i‖ ≤
      ∑ i ∈ s, Real.sqrt (w i) * ‖a i‖ * (Real.sqrt (w i) * ‖b i‖) := by
    calc ‖∑ i ∈ s, (w i : ℂ) * star (a i) * b i‖
        ≤ ∑ i ∈ s, ‖(w i : ℂ) * star (a i) * b i‖ := norm_sum_le _ _
      _ = ∑ i ∈ s, Real.sqrt (w i) * ‖a i‖ * (Real.sqrt (w i) * ‖b i‖) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw i hi), norm_star]
          have hsq : Real.sqrt (w i) * Real.sqrt (w i) = w i := Real.mul_self_sqrt (hw i hi)
          calc w i * ‖a i‖ * ‖b i‖
              = (Real.sqrt (w i) * Real.sqrt (w i)) * ‖a i‖ * ‖b i‖ := by rw [hsq]
            _ = Real.sqrt (w i) * ‖a i‖ * (Real.sqrt (w i) * ‖b i‖) := by ring
  have h2 : (∑ i ∈ s, Real.sqrt (w i) * ‖a i‖ * (Real.sqrt (w i) * ‖b i‖)) ^ 2 ≤
      (∑ i ∈ s, (Real.sqrt (w i) * ‖a i‖) ^ 2) * (∑ i ∈ s, (Real.sqrt (w i) * ‖b i‖) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq s
      (fun i => Real.sqrt (w i) * ‖a i‖)
      (fun i => Real.sqrt (w i) * ‖b i‖)
  have ha : ∑ i ∈ s, (Real.sqrt (w i) * ‖a i‖) ^ 2 = ∑ i ∈ s, w i * ‖a i‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mul_pow, Real.sq_sqrt (hw i hi)]
  have hb : ∑ i ∈ s, (Real.sqrt (w i) * ‖b i‖) ^ 2 = ∑ i ∈ s, w i * ‖b i‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mul_pow, Real.sq_sqrt (hw i hi)]
  rw [ha, hb] at h2
  exact le_trans (pow_le_pow_left₀ (norm_nonneg _) h1 2) h2

private lemma Ep_inner_pos_cauchy_schwarz {p : ℝ} (hp : 0 < p) (u v : M4) :
    ‖hsInner u (Ep p v)‖ ^ 2 ≤ (hsInner u (Ep p u)).re * (hsInner v (Ep p v)).re := by
  rw [hsInner_Ep, hsInner_self_Ep, hsInner_self_Ep, Complex.ofReal_re, Complex.ofReal_re,
    ← sum_weighted_pauli_sectors, ← sum_weighted_pauli_sectors]
  rw [norm_mul, mul_pow]
  have h16 : ‖(1 / 16 : ℂ)‖ ^ 2 = (1 / 16 : ℝ) * (1 / 16 : ℝ) := by
    have hcast : ((1 / 16 : ℝ) : ℂ) = (1 / 16 : ℂ) := by push_cast; rfl
    rw [← hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    ring
  rw [h16]
  have hcs := weighted_cauchy_schwarz Finset.univ
    (fun w : W4 => (eigD p (pauliWeight w))⁻¹)
    (fun w _ => le_of_lt (inv_pos.mpr (eigD_pos hp _)))
    (fun w => (pauli4 w * u).trace)
    (fun w => (pauli4 w * v).trace)
  calc (1 / 16 : ℝ) * (1 / 16 : ℝ) *
        ‖∑ w : W4, (((eigD p (pauliWeight w))⁻¹ : ℝ) : ℂ) *
          star ((pauli4 w * u).trace) * (pauli4 w * v).trace‖ ^ 2
      ≤ (1 / 16 : ℝ) * (1 / 16 : ℝ) *
        ((∑ w : W4, (eigD p (pauliWeight w))⁻¹ * ‖(pauli4 w * u).trace‖ ^ 2) *
         (∑ w : W4, (eigD p (pauliWeight w))⁻¹ * ‖(pauli4 w * v).trace‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = ((∑ w : W4, (eigD p (pauliWeight w))⁻¹ * ‖(pauli4 w * u).trace‖ ^ 2) / 16) *
        ((∑ w : W4, (eigD p (pauliWeight w))⁻¹ * ‖(pauli4 w * v).trace‖ ^ 2) / 16) := by
        ring

private lemma hsInner_P_Ep_P_rank5 {p : ℝ} (hp : 0 < p) (P : M4)
    (hPH : Pᴴ = P) (hP2 : P * P = P) (hPtr : P.trace = 5) :
    A_sec 0 P = 25 ∧
    ∑ j ∈ Finset.range 5, A_sec j P = 80 ∧
    (hsInner P (Ep p P)).re = (25 / p + 55 / c1 - S_prof P) / 16 := by
  have hA0 : A_sec 0 P = 25 := by
    rw [A_sec_zero, hPtr]
    norm_num
  have hnormP : hsNormSq P = 5 := by
    have h : hsInner P P = (5 : ℂ) := by
      rw [hsInner_eq_trace_conjTranspose_mul, hPH, hP2, hPtr]
    rw [hsInner_self] at h
    exact_mod_cast h
  have hsum : ∑ j ∈ Finset.range 5, A_sec j P = 80 := by
    rw [(pauli4_orthonormal_and_parseval P).2.2.1, hnormP]
    norm_num
  have hEp : (hsInner P (Ep p P)).re = (25 / p + 55 / c1 - S_prof P) / 16 := by
    rw [(superop_Dp_Ep_properties hp).2.2.2.2.2.1 P]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, eigD] at hsum ⊢
    rw [hA0] at hsum ⊢
    unfold S_prof ell2 ell3 ell4
    have hA1 : A_sec 1 P = 55 - A_sec 2 P - A_sec 3 P - A_sec 4 P := by linarith
    rw [hA1]
    ring
  exact ⟨hA0, hsum, hEp⟩

/-- **Theorem (Leakage Cauchy–Schwarz and eigenvalue lower bounds & Eq. (2))**:
For `p > 0`, rank-five orthogonal projection `P`, `Q = 1 - P`, `y = Q * E_p(P)`, and
`z` solving `Q z = z, Q E_p(z) = y`:
1. If `y ≠ 0`, `‖y‖_HS⁴ / Re ⟪y, E_p y⟫_HS ≤ Re ⟪y, z⟫_HS` (sharper Cauchy–Schwarz bound);
2. `min(p, c₁) * ‖y‖_HS² ≤ Re ⟪y, z⟫_HS` (eigenvalue bound);
3. Eq. (2): `a_p(P) ≤ (25/p + 55/c₁ - S(P)) / 16 - min(p, c₁) * ‖y‖_HS²`. -/
theorem leakage_cauchy_schwarz_and_eigenvalue_bounds {p : ℝ} (hp : 0 < p)
    (P X₀ z : M4) (hPH : Pᴴ = P) (hP2 : P * P = P) (hPtr : P.trace = 5)
    (hPX₀ : P * X₀ = X₀) (hPDX₀ : P * Dp p X₀ = P)
    (hQz : (1 - P) * z = z) (hQEz : (1 - P) * Ep p z = (1 - P) * Ep p P) :
    let y := (1 - P) * Ep p P
    (y ≠ 0 → hsNormSq y ^ 2 / (hsInner y (Ep p y)).re ≤ (hsInner y z).re) ∧
    min p c1 * hsNormSq y ≤ (hsInner y z).re ∧
    (hsInner P X₀).re ≤ (25 / p + 55 / c1 - S_prof P) / 16 - min p c1 * hsNormSq y := by
  dsimp only
  set Q : M4 := 1 - P
  set y : M4 := Q * Ep p P
  have hQH : Qᴴ = Q := by simp [Q, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPH]
  have hQ2 : Q * Q = Q := by simp [Q, mul_sub, sub_mul, hP2]
  have hQy : Q * y = y := by simp [y, ← Matrix.mul_assoc, hQ2]
  have hyEz : hsInner y (Ep p z) = (hsNormSq y : ℂ) := by
    calc hsInner y (Ep p z) = hsInner (Q * y) (Ep p z) := by rw [hQy]
      _ = hsInner y (Qᴴ * Ep p z) := hsInner_mul_left_adj Q y (Ep p z)
      _ = hsInner y (Q * Ep p z) := by rw [hQH]
      _ = hsInner y y := by rw [hQEz]
      _ = (hsNormSq y : ℂ) := hsInner_self y
  have hzEz : hsInner z (Ep p z) = hsInner z y := by
    calc hsInner z (Ep p z) = hsInner (Q * z) (Ep p z) := by rw [hQz]
      _ = hsInner z (Qᴴ * Ep p z) := hsInner_mul_left_adj Q z (Ep p z)
      _ = hsInner z (Q * Ep p z) := by rw [hQH]
      _ = hsInner z y := by rw [hQEz]
  have hyz_eq : (hsInner y z).re = (hsInner z (Ep p z)).re := by
    rw [hzEz, ← hsInner_conj_symm y z, Complex.star_def, Complex.conj_re]
  have hcs : hsNormSq y ^ 2 ≤ (hsInner y (Ep p y)).re * (hsInner y z).re := by
    have h := Ep_inner_pos_cauchy_schwarz hp y z
    rw [hyEz, Complex.norm_of_nonneg (hsNormSq_nonneg y), ← hyz_eq] at h
    exact h
  have hsharp_cs : y ≠ 0 → hsNormSq y ^ 2 / (hsInner y (Ep p y)).re ≤ (hsInner y z).re := by
    intro hyne
    exact (div_le_iff₀ (Ep_strictly_pos hp y hyne)).mpr (by linarith)
  have heig : min p c1 * hsNormSq y ≤ (hsInner y z).re := by
    by_cases hy0 : y = 0
    · rw [hy0]
      simp [hsNormSq, hsInner_zero_left]
    · have hc1pos : 0 < c1 := witness_coeffs_and_threshold_identities.2.2.2.2.1
      have hminpos : 0 < min p c1 := lt_min hp hc1pos
      have hEub := (superop_Dp_Ep_properties hp).2.2.2.2.2.2 y
      have hynorm : 0 < hsNormSq y :=
        lt_of_le_of_ne (hsNormSq_nonneg y) (Ne.symm (mt (hsNormSq_eq_zero_iff y).mp hy0))
      have hyz_nn : 0 ≤ (hsInner y z).re := by
        rw [hyz_eq]
        by_cases hz0 : z = 0
        · subst hz0; simp [hsInner_zero_left]
        · exact le_of_lt (Ep_strictly_pos hp z hz0)
      have hmul : hsNormSq y ^ 2 ≤ (min p c1)⁻¹ * hsNormSq y * (hsInner y z).re :=
        le_trans hcs (mul_le_mul_of_nonneg_right hEub hyz_nn)
      have hcancel : hsNormSq y ≤ (min p c1)⁻¹ * (hsInner y z).re := by
        have hmul' : hsNormSq y * hsNormSq y ≤ hsNormSq y * ((min p c1)⁻¹ * (hsInner y z).re) := by
          calc hsNormSq y * hsNormSq y = hsNormSq y ^ 2 := (sq _).symm
            _ ≤ (min p c1)⁻¹ * hsNormSq y * (hsInner y z).re := hmul
            _ = hsNormSq y * ((min p c1)⁻¹ * (hsInner y z).re) := by ring
        exact le_of_mul_le_mul_left hmul' hynorm
      have hfin := mul_le_mul_of_nonneg_left hcancel (le_of_lt hminpos)
      rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hminpos), one_mul] at hfin
  have hschur : (hsInner P X₀).re = (hsInner P (Ep p P)).re - (hsInner y z).re := by
    obtain ⟨z', ⟨hQz', hQEz', hsc⟩, _⟩ :=
      lemma1_schur_complement_identity hp P X₀ hPH hP2 hPX₀ hPDX₀
    have hzz' : z = z' := by
      have hbij := compressMap_bijective_of_pos (Ep p) Q hQH hQ2 (Ep_strictly_pos hp)
      have heq : compressMap (Ep p) Q hQ2 ⟨z, hQz⟩ = compressMap (Ep p) Q hQ2 ⟨z', hQz'⟩ := by
        apply Subtype.ext; change Q * Ep p z = Q * Ep p z'; rw [hQEz, hQEz']
      exact congrArg Subtype.val (hbij.1 heq)
    rw [hzz']
    exact hsc
  have hEq2 : (hsInner P X₀).re ≤ (25 / p + 55 / c1 - S_prof P) / 16 - min p c1 * hsNormSq y := by
    rw [hschur, (hsInner_P_Ep_P_rank5 hp P hPH hP2 hPtr).2.2]
    exact sub_le_sub_left heig _
  exact ⟨hsharp_cs, heig, hEq2⟩

/-- **Theorem (Commutator + complement-block leakage identity)**:
For any Hermitian projection `P` (`Pᴴ = P`, `P² = P`) and Hermitian `M` (`Mᴴ = M`,
in particular `M = E_p(P)`),
`‖(1 - P) M‖_HS² = (1/2) ‖[P, M]‖_HS² + ‖(1 - P) M (1 - P)‖_HS²`. -/
theorem leakage_commutator_block_identity (P M : M4)
    (hPH : Pᴴ = P) (hP2 : P * P = P) (hMH : Mᴴ = M) :
    let Q := (1 : M4) - P
    hsNormSq (Q * M) =
      (1 / 2) * hsNormSq (P * M - M * P) + hsNormSq (Q * M * Q) := by
  dsimp only
  set Q : M4 := 1 - P
  have hQH : Qᴴ = Q := by simp [Q, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPH]
  have hPQ : P * Q = 0 := by simp [Q, mul_sub, hP2]
  have hQP : Q * P = 0 := by simp [Q, sub_mul, hP2]
  have hdecomp : Q * M = Q * M * P + Q * M * Q := by
    have h1 : P + Q = 1 := by simp [Q]
    calc Q * M = Q * M * (P + Q) := by rw [h1, mul_one]
      _ = Q * M * P + Q * M * Q := by rw [mul_add]
  have horth1 : hsInner (Q * M * P) (Q * M * Q) = 0 := by
    rw [hsInner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      hPH, hMH, hQH, Matrix.trace_mul_comm]
    have hzero : Q * M * Q * (P * (M * Q)) = 0 := by
      calc Q * M * Q * (P * (M * Q)) = Q * M * (Q * P) * (M * Q) := by simp [Matrix.mul_assoc]
        _ = 0 := by rw [hQP]; simp
    rw [hzero, Matrix.trace_zero]
  have hQM_norm : hsNormSq (Q * M) = hsNormSq (Q * M * P) + hsNormSq (Q * M * Q) := by
    have h : hsInner (Q * M) (Q * M) = hsInner (Q * M * P) (Q * M * P) +
        hsInner (Q * M * Q) (Q * M * Q) := by
      conv_lhs => rw [hdecomp]
      rw [hsInner_add_left, hsInner_add_right, hsInner_add_right, horth1,
        ← hsInner_conj_symm (Q * M * P) (Q * M * Q), horth1, star_zero, add_zero, zero_add]
    have hre := congrArg Complex.re h
    simpa only [hsInner_self_re, Complex.add_re] using hre
  have hcomm_decomp : P * M - M * P = P * M * Q - Q * M * P := by
    have h1 : P + Q = 1 := by simp [Q]
    calc P * M - M * P = P * M * (P + Q) - (P + Q) * M * P := by rw [h1, mul_one, one_mul]
      _ = P * M * Q - Q * M * P := by rw [mul_add, add_mul, add_mul]; abel
  have horth2 : hsInner (P * M * Q) (Q * M * P) = 0 := by
    rw [hsInner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      hPH, hMH, hQH]
    have hzero : Q * (M * P) * (Q * M * P) = 0 := by
      calc Q * (M * P) * (Q * M * P) = Q * M * (P * Q) * M * P := by simp [Matrix.mul_assoc]
        _ = 0 := by rw [hPQ]; simp
    rw [hzero, Matrix.trace_zero]
  have hPMQ_eq : hsNormSq (P * M * Q) = hsNormSq (Q * M * P) := by
    have hadj : (Q * M * P)ᴴ = P * M * Q := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPH, hMH, hQH, Matrix.mul_assoc]
    have h : hsNormSq (Q * M * P)ᴴ = hsNormSq (Q * M * P) := by
      unfold hsNormSq
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      simp [Matrix.conjTranspose_apply]
    rw [← hadj, h]
  have hcomm_norm : hsNormSq (P * M - M * P) = 2 * hsNormSq (Q * M * P) := by
    have h : hsInner (P * M - M * P) (P * M - M * P) =
        hsInner (P * M * Q) (P * M * Q) + hsInner (Q * M * P) (Q * M * P) := by
      rw [hcomm_decomp, hsInner_sub_left, hsInner_sub_right, hsInner_sub_right, horth2,
        ← hsInner_conj_symm (P * M * Q) (Q * M * P), horth2, star_zero]
      ring
    have hre := congrArg Complex.re h
    simp only [hsInner_self_re, Complex.add_re] at hre
    linarith
  linarith

private lemma left_support_certificate_eq3 (L P : M4)
    (hPH : Pᴴ = P) (hP2 : P * P = P) (hPtr : P.trace = 5) (hPL : P * L = L)
    (hcert : S_prof P + 16 * c1 * hsNormSq ((1 - P) * Ep p0 P) ≥ T_cert) :
    0 ≤ qWit L := by
  have hc := witness_coeffs_and_threshold_identities
  have hp0_pos : 0 < p0 := by linarith [hc.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.1]
  have hPne : P ≠ 0 := by
    intro h0; rw [h0, Matrix.trace_zero] at hPtr; norm_num at hPtr
  obtain ⟨X₀, ⟨hPX₀, hPDX₀, ha_pos, hbound, _⟩, _⟩ :=
    lemma1_compression_bound_and_sharpness hp0_pos P hPH hP2 hPne
  obtain ⟨z, ⟨hQz, hQEz, _⟩, _⟩ :=
    lemma1_schur_complement_identity hp0_pos P X₀ hPH hP2 hPX₀ hPDX₀
  have hEq2 := (leakage_cauchy_schwarz_and_eigenvalue_bounds hp0_pos P X₀ z
    hPH hP2 hPtr hPX₀ hPDX₀ hQz hQEz).2.2
  have hmin : min p0 c1 = c1 := min_eq_right (le_of_lt hc.2.2.2.2.2.2.2.2.2.1)
  rw [hmin] at hEq2
  have ha_le : (hsInner P X₀).re ≤ (tVal p0)⁻¹ := by
    have hident : (25 / p0 + 55 / c1 - T_cert) / 16 = (tVal p0)⁻¹ := by
      simp only [T_cert, tVal, p0, dVal, c0, c1]
      norm_num
    linarith
  have htpos : 0 < tVal p0 := by
    simp only [tVal, p0, dVal, c0]
    norm_num
  have hinv_ge : tVal p0 ≤ (hsInner P X₀).re⁻¹ := by
    have h := (inv_le_inv₀ (inv_pos.mpr htpos) ha_pos).mpr ha_le
    rwa [inv_inv] at h
  have hqL := hbound L hPL
  have hnonneg : 0 ≤ ((hsInner P X₀).re⁻¹ - tVal p0) * ‖L.trace‖ ^ 2 :=
    mul_nonneg (sub_nonneg.mpr hinv_ge) (sq_nonneg _)
  linarith

/-- **Theorem (Two-sided support certificate Eq. (3))**:
For any complex matrix `L ∈ M₁₆(ℂ)` (not necessarily Hermitian), if EITHER a rank-five
left support `P_L` (`P_L L = L`) OR a rank-five right support `P_R` (`L P_R = L`) satisfies
`S(P) + 16 c₁ ‖(1 - P) E_{p₀}(P)‖_HS² ≥ T`, then `q(L) ≥ 0`. -/
theorem two_sided_support_certificate_eq3 (L P_L P_R : M4)
    (hPLH : P_Lᴴ = P_L) (hPL2 : P_L * P_L = P_L) (hPLtr : P_L.trace = 5) (hPLL : P_L * L = L)
    (hPRH : P_Rᴴ = P_R) (hPR2 : P_R * P_R = P_R) (hPRtr : P_R.trace = 5) (hLPR : L * P_R = L)
    (hcert : S_prof P_L + 16 * c1 * hsNormSq ((1 - P_L) * Ep p0 P_L) ≥ T_cert ∨
             S_prof P_R + 16 * c1 * hsNormSq ((1 - P_R) * Ep p0 P_R) ≥ T_cert) :
    0 ≤ qWit L := by
  rcases hcert with hL | hR
  · exact left_support_certificate_eq3 L P_L hPLH hPL2 hPLtr hPLL hL
  · rw [← (pauli4_orthonormal_and_parseval L).2.2.2.2]
    have hPRLh : P_R * Lᴴ = Lᴴ := by
      calc P_R * Lᴴ = P_Rᴴ * Lᴴ := by rw [hPRH]
        _ = (L * P_R)ᴴ := (Matrix.conjTranspose_mul L P_R).symm
        _ = Lᴴ := by rw [hLPR]
    exact left_support_certificate_eq3 Lᴴ P_R hPRH hPR2 hPRtr hPRLh hR

/-! ## Section 4: Universal Bound `A₁(P) ≤ 36` on Arbitrary Complex Rank-Five Projections -/

/-- Exact 4D chord-convexity bound on sorted marginals `0 ≤ m₀ ≤ m₁ ≤ m₂ ≤ m₃ ≤ 5/2`. -/
private lemma sorted_marginals_quad_le_36 (m0 m1 m2 m3 : ℝ)
    (h0 : 0 ≤ m0) (h01 : m0 ≤ m1) (h12 : m1 ≤ m2) (h23 : m2 ≤ m3) (h3 : m3 ≤ 5 / 2)
    (h12_sum : 1 ≤ m0 + m1) (h123_sum : 3 ≤ m0 + m1 + m2)
    (hweight : 5 ≤ 2 * m0 + m1 + m2 + m3) :
    (5 - 2 * m0) ^ 2 + (5 - 2 * m1) ^ 2 + (5 - 2 * m2) ^ 2 + (5 - 2 * m3) ^ 2 ≤ 36 := by
  have hgoal : m0 ^ 2 - 5 * m0 + (m1 ^ 2 - 5 * m1) + (m2 ^ 2 - 5 * m2) + (m3 ^ 2 - 5 * m3) ≤ -16 := by
    have hf01 : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t ^ 2 - 5 * t ≤ -4 * t := fun t ht0 ht1 => by nlinarith
    have hf12 : ∀ t : ℝ, 1 ≤ t → t ≤ 2 → t ^ 2 - 5 * t ≤ -2 * t - 2 := fun t ht1 ht2 => by nlinarith
    have hf15 : ∀ t : ℝ, 1 ≤ t → t ≤ 5 / 2 → t ^ 2 - 5 * t ≤ -4 := fun t ht1 ht5 => by nlinarith
    have hf25 : ∀ t : ℝ, 2 ≤ t → t ≤ 5 / 2 → t ^ 2 - 5 * t ≤ -6 := fun t ht2 ht5 => by nlinarith
    by_cases hm0 : 1 ≤ m0
    · linarith [hf15 m0 hm0 (by linarith), hf15 m1 (by linarith) (by linarith),
        hf15 m2 (by linarith) (by linarith), hf15 m3 (by linarith) h3]
    · push Not at hm0
      by_cases hm2 : 2 ≤ m2
      · have hf2 := hf25 m2 hm2 (by linarith)
        have hf3 := hf25 m3 (by linarith) h3
        by_cases hm1 : 1 ≤ m1
        · linarith [hf01 m0 h0 (le_of_lt hm0), hf15 m1 hm1 (by linarith)]
        · push Not at hm1
          linarith [hf01 m0 h0 (le_of_lt hm0), hf01 m1 (by linarith) (le_of_lt hm1)]
      · push Not at hm2
        by_cases hm1 : 1 ≤ m1
        · have hf0 := hf01 m0 h0 (le_of_lt hm0)
          have hf1 := hf12 m1 hm1 (by linarith)
          have hf2 := hf12 m2 (by linarith) (le_of_lt hm2)
          by_cases hm3 : 2 ≤ m3
          · linarith [hf25 m3 hm3 h3]
          · push Not at hm3
            linarith [hf12 m3 (by linarith) (le_of_lt hm3)]
        · push Not at hm1
          have hf0 := hf01 m0 h0 (le_of_lt hm0)
          have hf1 := hf01 m1 (by linarith) (le_of_lt hm1)
          have hm2_ge1 : 1 ≤ m2 := by linarith
          have hf2 := hf12 m2 hm2_ge1 (le_of_lt hm2)
          by_cases hm3 : 2 ≤ m3
          · linarith [hf25 m3 hm3 h3]
          · push Not at hm3
            have hf3 := hf12 m3 (by linarith) (le_of_lt hm3)
            linarith
  linarith

private def vec4 (b0 b1 b2 b3 : Bool) : Q4
  | ⟨0, _⟩ => b0
  | ⟨1, _⟩ => b1
  | ⟨2, _⟩ => b2
  | ⟨3, _⟩ => b3

private lemma sum_Q4 {α : Type*} [AddCommMonoid α] (f : Q4 → α) :
    ∑ x : Q4, f x =
      ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool, f (vec4 b0 b1 b2 b3) := by
  let e : (Bool × Bool × Bool × Bool) ≃ Q4 :=
    { toFun := fun ⟨b0, b1, b2, b3⟩ => vec4 b0 b1 b2 b3
      invFun := fun x => (x 0, x 1, x 2, x 3)
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun x => by ext i; fin_cases i <;> rfl }
  rw [← Fintype.sum_equiv e _ (fun t => f (e t)) (fun _ => rfl)]
  simp only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk]

private lemma sum_Q4_perm {α : Type*} [AddCommMonoid α] (σ : Equiv.Perm (Fin 4)) (f : Q4 → α) :
    ∑ x : Q4, f x =
      ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool,
        f (fun k => vec4 b0 b1 b2 b3 (σ.symm k)) := by
  let e : (Bool × Bool × Bool × Bool) ≃ Q4 :=
    { toFun := fun ⟨b0, b1, b2, b3⟩ => fun k => vec4 b0 b1 b2 b3 (σ.symm k)
      invFun := fun x => (x (σ 0), x (σ 1), x (σ 2), x (σ 3))
      left_inv := fun ⟨_, _, _, _⟩ => by simp only [Equiv.symm_apply_apply]; rfl
      right_inv := fun x => by
        ext k
        have h : σ (σ.symm k) = k := σ.apply_symm_apply k
        generalize hj : σ.symm k = j at h ⊢
        fin_cases j <;> simp only [vec4, ← h] }
  rw [← Fintype.sum_equiv e _ (fun t => f (e t)) (fun _ => rfl)]
  simp only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk]

private lemma card_filter_Q4_eq_sum (p : Q4 → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card = ∑ x : Q4, if p x then 1 else 0 := by
  rw [Finset.card_filter]

private lemma card_filter_two_false (i j : Fin 4) (hij : i ≠ j) :
    (Finset.univ.filter (fun x : Q4 => x i = false ∧ x j = false)).card = 4 := by
  rw [card_filter_Q4_eq_sum, sum_Q4]
  fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl hij | (simp only [Fintype.sum_bool]; rfl)

private lemma card_filter_three_false (i j k : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (Finset.univ.filter (fun x : Q4 => x i = false ∧ x j = false ∧ x k = false)).card = 2 := by
  rw [card_filter_Q4_eq_sum, sum_Q4]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first | exact absurd rfl hij | exact absurd rfl hik | exact absurd rfl hjk |
      (simp only [Fintype.sum_bool]; rfl)

private lemma card_filter_weight_zero_one (σ : Equiv.Perm (Fin 4)) :
    (Finset.univ.filter (fun x : Q4 =>
      (2 * (if x (σ 0) then 1 else 0) + (if x (σ 1) then 1 else 0) +
       (if x (σ 2) then 1 else 0) + (if x (σ 3) then 1 else 0) : ℕ) = 0)).card = 1 ∧
    (Finset.univ.filter (fun x : Q4 =>
      (2 * (if x (σ 0) then 1 else 0) + (if x (σ 1) then 1 else 0) +
       (if x (σ 2) then 1 else 0) + (if x (σ 3) then 1 else 0) : ℕ) = 1)).card = 3 := by
  constructor <;>
    (rw [card_filter_Q4_eq_sum, sum_Q4_perm σ]
     simp only [Equiv.symm_apply_apply, Fintype.sum_bool]
     rfl)

/-- Hypercube `[0, 1]¹⁶` sum-5 bound with non-negative site magnetizations. -/
private lemma diag_polytope_nonneg_A1_le_36 (d' : Q4 → ℝ)
    (hd'0 : ∀ x, 0 ≤ d' x) (hd'1 : ∀ x, d' x ≤ 1) (hsum' : ∑ x : Q4, d' x = 5)
    (hnonneg_all : ∀ k : Fin 4, 0 ≤ ∑ x : Q4, (if x k then (-1 : ℝ) else 1) * d' x) :
    ∑ k : Fin 4, (∑ x : Q4, (if x k then (-1 : ℝ) else 1) * d' x) ^ 2 ≤ 36 := by
  let m : Fin 4 → ℝ := fun k => ∑ x : Q4, (if x k then (1 : ℝ) else 0) * d' x
  have hs_eq_m : ∀ k : Fin 4,
      ∑ x : Q4, (if x k then (-1 : ℝ) else 1) * d' x = 5 - 2 * m k := by
    intro k
    have h : ∑ x : Q4, (if x k then (-1 : ℝ) else 1) * d' x =
        ∑ x : Q4, d' x - 2 * ∑ x : Q4, (if x k then (1 : ℝ) else 0) * d' x := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      cases x k
      · simp
      · simp; ring
    rw [h, hsum']
  simp_rw [hs_eq_m]
  have hm_nonneg : ∀ k : Fin 4, 0 ≤ m k := fun k =>
    Finset.sum_nonneg fun x _ => mul_nonneg (by split_ifs <;> norm_num) (hd'0 x)
  have hm_le : ∀ k : Fin 4, m k ≤ 5 / 2 := by
    intro k
    have hnonneg := hnonneg_all k
    rw [hs_eq_m] at hnonneg
    linarith
  let σ : Equiv.Perm (Fin 4) := Tuple.sort m
  have hmono : Monotone (m ∘ σ) := Tuple.monotone_sort m
  have hm01 : m (σ 0) ≤ m (σ 1) := hmono (by decide)
  have hm12 : m (σ 1) ≤ m (σ 2) := hmono (by decide)
  have hm23 : m (σ 2) ≤ m (σ 3) := hmono (by decide)
  have hc1_sum : 1 ≤ m (σ 0) + m (σ 1) := by
    let S := Finset.univ.filter (fun x : Q4 => x (σ 0) = false ∧ x (σ 1) = false)
    have hcard : S.card = 4 :=
      card_filter_two_false (σ 0) (σ 1) (σ.injective.ne (by decide))
    have hpt : ∀ x : Q4, d' x ≤ (if x ∈ S then (1 : ℝ) else 0) +
        ((if x (σ 0) then (1 : ℝ) else 0) + (if x (σ 1) then (1 : ℝ) else 0)) * d' x := by
      intro x
      by_cases hx : x ∈ S
      · simp only [hx, ↓reduceIte]
        have hnn : 0 ≤ ((if x (σ 0) then (1 : ℝ) else 0) + (if x (σ 1) then (1 : ℝ) else 0)) * d' x :=
          mul_nonneg (add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)) (hd'0 x)
        linarith [hd'1 x]
      · simp only [hx, ↓reduceIte, zero_add]
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        cases h0 : x (σ 0) <;> cases h1 : x (σ 1)
        · exact absurd ⟨h0, h1⟩ hx
        · simp
        · simp
        · simp; linarith [hd'0 x]
    have htot := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hpt x
    rw [hsum', Finset.sum_add_distrib] at htot
    have hS : ∑ x : Q4, (if x ∈ S then (1 : ℝ) else 0) = 4 := by
      simp [hcard]
    have hm01_eq : ∑ x : Q4, ((if x (σ 0) then (1 : ℝ) else 0) +
        (if x (σ 1) then (1 : ℝ) else 0)) * d' x = m (σ 0) + m (σ 1) := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      rfl
    rw [hS, hm01_eq] at htot
    linarith
  have hc2_sum : 3 ≤ m (σ 0) + m (σ 1) + m (σ 2) := by
    let S := Finset.univ.filter (fun x : Q4 =>
      x (σ 0) = false ∧ x (σ 1) = false ∧ x (σ 2) = false)
    have hcard : S.card = 2 :=
      card_filter_three_false (σ 0) (σ 1) (σ 2)
        (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    have hpt : ∀ x : Q4, d' x ≤ (if x ∈ S then (1 : ℝ) else 0) +
        ((if x (σ 0) then (1 : ℝ) else 0) + (if x (σ 1) then (1 : ℝ) else 0) +
         (if x (σ 2) then (1 : ℝ) else 0)) * d' x := by
      intro x
      by_cases hx : x ∈ S
      · simp only [hx, ↓reduceIte]
        have hnn : 0 ≤ ((if x (σ 0) then (1 : ℝ) else 0) + (if x (σ 1) then (1 : ℝ) else 0) +
            (if x (σ 2) then (1 : ℝ) else 0)) * d' x :=
          mul_nonneg (by split_ifs <;> norm_num) (hd'0 x)
        linarith [hd'1 x]
      · simp only [hx, ↓reduceIte, zero_add]
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        cases h0 : x (σ 0) <;> cases h1 : x (σ 1) <;> cases h2 : x (σ 2)
        · exact absurd ⟨h0, h1, h2⟩ hx
        all_goals (simp; first | done | linarith [hd'0 x])
    have htot := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hpt x
    rw [hsum', Finset.sum_add_distrib] at htot
    have hS : ∑ x : Q4, (if x ∈ S then (1 : ℝ) else 0) = 2 := by simp [hcard]
    have hm012_eq : ∑ x : Q4, ((if x (σ 0) then (1 : ℝ) else 0) +
        (if x (σ 1) then (1 : ℝ) else 0) + (if x (σ 2) then (1 : ℝ) else 0)) * d' x =
        m (σ 0) + m (σ 1) + m (σ 2) := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      rfl
    rw [hS, hm012_eq] at htot
    linarith
  have hc3_sum : 5 ≤ 2 * m (σ 0) + m (σ 1) + m (σ 2) + m (σ 3) := by
    let wt : Q4 → ℕ := fun x =>
      2 * (if x (σ 0) then 1 else 0) + (if x (σ 1) then 1 else 0) +
      (if x (σ 2) then 1 else 0) + (if x (σ 3) then 1 else 0)
    have hcards := card_filter_weight_zero_one σ
    have hpt : ∀ x : Q4, 2 * d' x - (wt x : ℝ) * d' x ≤
        (if wt x = 0 then (2 : ℝ) else 0) + (if wt x = 1 then (1 : ℝ) else 0) := by
      intro x
      by_cases h0 : wt x = 0
      · simp only [h0, Nat.cast_zero, zero_mul, sub_zero, ↓reduceIte, zero_ne_one, add_zero]
        linarith [hd'1 x]
      · by_cases h1 : wt x = 1
        · simp only [h1, Nat.cast_one, one_mul, one_ne_zero, ↓reduceIte, zero_add]
          linarith [hd'1 x]
        · have hge2 : (2 : ℝ) ≤ (wt x : ℝ) := by exact_mod_cast (show 2 ≤ wt x by omega)
          simp only [h0, h1, ↓reduceIte, add_zero]
          nlinarith [hd'0 x]
    have htot := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hpt x
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum', Finset.sum_add_distrib] at htot
    have hS0 : ∑ x : Q4, (if wt x = 0 then (2 : ℝ) else 0) = 2 := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
      change ((Finset.univ.filter (fun x : Q4 => wt x = 0)).card : ℝ) * 2 = 2
      rw [hcards.1]; norm_num
    have hS1 : ∑ x : Q4, (if wt x = 1 then (1 : ℝ) else 0) = 3 := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
      change ((Finset.univ.filter (fun x : Q4 => wt x = 1)).card : ℝ) * 1 = 3
      rw [hcards.2]; norm_num
    have hwt_eq : ∑ x : Q4, (wt x : ℝ) * d' x =
        2 * m (σ 0) + m (σ 1) + m (σ 2) + m (σ 3) := by
      have hcast : ∀ x : Q4, (wt x : ℝ) * d' x =
          2 * ((if x (σ 0) then (1 : ℝ) else 0) * d' x) +
          (if x (σ 1) then (1 : ℝ) else 0) * d' x +
          (if x (σ 2) then (1 : ℝ) else 0) * d' x +
          (if x (σ 3) then (1 : ℝ) else 0) * d' x := by
        intro x
        simp only [wt, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        have hb : ∀ b : Bool, ((if b then (1 : ℕ) else 0 : ℕ) : ℝ) = if b then 1 else 0 :=
          fun b => by cases b <;> simp
        rw [hb, hb, hb, hb]
        ring
      simp_rw [hcast, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [m]
    rw [hS0, hS1, hwt_eq] at htot
    linarith
  have hperm : ∑ k : Fin 4, (5 - 2 * m k) ^ 2 =
      (5 - 2 * m (σ 0)) ^ 2 + (5 - 2 * m (σ 1)) ^ 2 +
      (5 - 2 * m (σ 2)) ^ 2 + (5 - 2 * m (σ 3)) ^ 2 := by
    rw [← Equiv.sum_comp σ (fun k => (5 - 2 * m k) ^ 2), Fin.sum_univ_four]
  rw [hperm]
  exact sorted_marginals_quad_le_36 (m (σ 0)) (m (σ 1)) (m (σ 2)) (m (σ 3))
    (hm_nonneg (σ 0)) hm01 hm12 hm23 (hm_le (σ 3)) hc1_sum hc2_sum hc3_sum

/-- Hypercube `[0, 1]¹⁶` sum-5 bound: `∑_{k=0}^3 (∑_x (-1)^{x_k} d_x)² ≤ 36`. -/
private lemma diag_polytope_A1_le_36 (d : Q4 → ℝ)
    (hd0 : ∀ x, 0 ≤ d x) (hd1 : ∀ x, d x ≤ 1) (hsum : ∑ x : Q4, d x = 5) :
    ∑ k : Fin 4, (∑ x : Q4, (if x k then (-1 : ℝ) else 1) * d x) ^ 2 ≤ 36 := by
  let flip : Q4 := fun k => decide ((∑ x : Q4, (if x k then (-1 : ℝ) else 1) * d x) < 0)
  let e : Q4 ≃ Q4 :=
    { toFun := fun x k => xor (x k) (flip k)
      invFun := fun x k => xor (x k) (flip k)
      left_inv := fun x => funext fun k => by dsimp only; cases x k <;> cases flip k <;> rfl
      right_inv := fun x => funext fun k => by dsimp only; cases x k <;> cases flip k <;> rfl }
  let d' : Q4 → ℝ := fun x => d (e x)
  have h1 : ∀ k : Fin 4, ∑ x : Q4, (if x k then (-1 : ℝ) else 1) * d' x =
      (if flip k then (-1 : ℝ) else 1) *
        ∑ x : Q4, (if x k then (-1 : ℝ) else 1) * d x := by
    intro k
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv e _ _ fun x => ?_
    change (if x k then (-1 : ℝ) else 1) * d (e x) =
      (if flip k then (-1 : ℝ) else 1) * ((if xor (x k) (flip k) then (-1 : ℝ) else 1) * d (e x))
    cases x k <;> cases flip k <;> simp
  have hsq_eq : ∀ k : Fin 4,
      (∑ x : Q4, (if x k then (-1 : ℝ) else 1) * d x) ^ 2 =
        (∑ x : Q4, (if x k then (-1 : ℝ) else 1) * d' x) ^ 2 := by
    intro k
    rw [h1 k, mul_pow]
    cases flip k <;> norm_num
  simp_rw [hsq_eq]
  refine diag_polytope_nonneg_A1_le_36 d' (fun x => hd0 (e x)) (fun x => hd1 (e x))
    ((Fintype.sum_equiv e _ _ (fun _ => rfl)).trans hsum) (fun k => ?_)
  rw [h1 k]
  by_cases hneg : ∑ x : Q4, (if x k then (-1 : ℝ) else 1) * d x < 0
  · have hfk : flip k = true := decide_eq_true hneg
    rw [hfk]; simp only [↓reduceIte, neg_mul, one_mul]; linarith
  · have hfk : flip k = false := decide_eq_false hneg
    rw [hfk]; simp only [Bool.false_eq_true, ↓reduceIte, one_mul]; linarith

/-- Explicit single-qubit `2 × 2` unitary `U` satisfying
`Uᴴ * Z * U = nx • X + ny • Y + nz • Z` for any unit vector `(nx, ny, nz) ∈ ℝ³`. -/
private lemma exists_unitary_bloch_axis (nx ny nz : ℝ) (hunit : nx ^ 2 + ny ^ 2 + nz ^ 2 = 1) :
    ∃ U : Matrix Bool Bool ℂ, U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
      Uᴴ * pauli1 3 * U = (nx : ℂ) • pauli1 1 + (ny : ℂ) • pauli1 2 + (nz : ℂ) • pauli1 3 := by
  by_cases hnz : nz = -1
  · have hxy : nx = 0 ∧ ny = 0 := by
      have : nx ^ 2 + ny ^ 2 = 0 := by nlinarith
      exact ⟨by nlinarith, by nlinarith⟩
    refine ⟨pauli1 1, ?_, ?_, ?_⟩
    · ext i j
      rw [Matrix.mul_apply]
      simp only [Matrix.conjTranspose_apply, Matrix.one_apply, Fintype.sum_bool]
      cases i <;> cases j <;> simp [pauli1]
    · ext i j
      rw [Matrix.mul_apply]
      simp only [Matrix.conjTranspose_apply, Matrix.one_apply, Fintype.sum_bool]
      cases i <;> cases j <;> simp [pauli1]
    · rw [hnz, hxy.1, hxy.2]
      ext i j
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul, Fintype.sum_bool]
      cases i <;> cases j <;> simp [pauli1]
  · have h1nz : 0 < 1 + nz := by
      have hle : nz ^ 2 ≤ 1 := by nlinarith
      have hge : -1 ≤ nz := by nlinarith
      exact lt_of_le_of_ne (by linarith) (by intro h; apply hnz; linarith)
    set r : ℝ := Real.sqrt (2 * (1 + nz))
    have hrpos : 0 < r := Real.sqrt_pos.mpr (by linarith)
    have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hrpos)
    have hrsq : r ^ 2 = 2 * (1 + nz) := Real.sq_sqrt (by linarith)
    set a : ℂ := ((1 + nz : ℝ) : ℂ) / (r : ℂ)
    set b' : ℂ := ((nx : ℂ) - (ny : ℂ) * Complex.I) / (r : ℂ)
    let U : Matrix Bool Bool ℂ := fun i j =>
      match i, j with
      | false, false => a
      | false, true => b'
      | true, false => -star b'
      | true, true => a
    have ha_star : star a = a := by simp [a]
    have hstar_b' : star b' = ((nx : ℂ) + (ny : ℂ) * Complex.I) / (r : ℂ) := by
      simp [b']
    have hab_sum : a * a + b' * star b' = 1 := by
      rw [hstar_b']
      simp only [a, b']
      field_simp [hrne]
      push_cast
      have hc : ((r : ℂ) ^ 2) = 2 * (1 + (nz : ℂ)) := by exact_mod_cast hrsq
      have hu : (nx : ℂ) ^ 2 + (ny : ℂ) ^ 2 + (nz : ℂ) ^ 2 = 1 := by exact_mod_cast hunit
      linear_combination hu - hc - (ny : ℂ) ^ 2 * Complex.I_sq
    have hab_diff : a * a - b' * star b' = (nz : ℂ) := by
      rw [hstar_b']
      simp only [a, b']
      field_simp [hrne]
      push_cast
      have hc : ((r : ℂ) ^ 2) = 2 * (1 + (nz : ℂ)) := by exact_mod_cast hrsq
      have hu : (nx : ℂ) ^ 2 + (ny : ℂ) ^ 2 + (nz : ℂ) ^ 2 = 1 := by exact_mod_cast hunit
      linear_combination -hu - (nz : ℂ) * hc + (ny : ℂ) ^ 2 * Complex.I_sq
    have h2ab : 2 * a * b' = (nx : ℂ) - (ny : ℂ) * Complex.I := by
      simp only [a, b']
      field_simp [hrne]
      push_cast
      have hc : ((r : ℂ) ^ 2) = 2 * (1 + (nz : ℂ)) := by exact_mod_cast hrsq
      linear_combination -((nx : ℂ) - (ny : ℂ) * Complex.I) * hc
    have h2asb : 2 * a * star b' = (nx : ℂ) + (ny : ℂ) * Complex.I := by
      rw [hstar_b']
      simp only [a]
      field_simp [hrne]
      push_cast
      have hc : ((r : ℂ) ^ 2) = 2 * (1 + (nz : ℂ)) := by exact_mod_cast hrsq
      linear_combination -((nx : ℂ) + (ny : ℂ) * Complex.I) * hc
    refine ⟨U, ?_, ?_, ?_⟩
    · ext i j
      rw [Matrix.mul_apply]
      simp only [Matrix.conjTranspose_apply, Matrix.one_apply, Fintype.sum_bool]
      cases i <;> cases j <;> simp only [U, ha_star, star_neg, star_star, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
      · linear_combination hab_sum
      · ring
      · ring
      · linear_combination hab_sum
    · ext i j
      rw [Matrix.mul_apply]
      simp only [Matrix.conjTranspose_apply, Matrix.one_apply, Fintype.sum_bool]
      cases i <;> cases j <;> simp only [U, ha_star, star_neg, star_star, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
      · linear_combination hab_sum
      · ring
      · ring
      · linear_combination hab_sum
    · ext i j
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.conjTranspose_apply, Fintype.sum_bool]
      cases i <;> cases j <;>
        simp only [U, pauli1, ha_star, star_neg, star_star, ↓reduceIte,
          Bool.false_eq_true, Bool.true_eq_false]
      · linear_combination hab_diff
      · linear_combination h2ab
      · linear_combination h2asb
      · linear_combination -hab_diff

/-- Single-site Pauli word `pauliSite k a` acting as `pauli1 a` on qubit `k` and `I` elsewhere. -/
private def pauliSite (k : Fin 4) (a : Fin 4) : M4 :=
  pauli4 (Function.update (fun _ => 0) k a)

attribute [semireducible] A_sec

private lemma A_sec_one_eq_sum_sites (P : M4) :
    A_sec 1 P = ∑ k : Fin 4,
      (‖(pauliSite k 1 * P).trace‖ ^ 2 +
       ‖(pauliSite k 2 * P).trace‖ ^ 2 +
       ‖(pauliSite k 3 * P).trace‖ ^ 2) := by
  unfold A_sec
  let g : Fin 4 × Fin 3 → W4 := fun ⟨k, a⟩ =>
    Function.update (fun _ => 0) k ⟨a.1 + 1, by omega⟩
  have hbij : Finset.univ.filter (fun w : W4 => pauliWeight w = 1) =
      Finset.univ.image g := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hw
      unfold pauliWeight at hw
      obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hw
      have hk_ne : w k ≠ 0 := by
        have hmem : k ∈ Finset.univ.filter (fun j : Fin 4 => w j ≠ 0) := by
          rw [hk]; exact Finset.mem_singleton_self k
        exact (Finset.mem_filter.mp hmem).2
      have hpos : 0 < (w k).1 := Nat.pos_of_ne_zero (fun h => hk_ne (Fin.ext h))
      refine ⟨(k, ⟨(w k).1 - 1, by omega⟩), ?_⟩
      funext j
      by_cases hjk : j = k
      · subst hjk
        simp only [g, Function.update_self]
        apply Fin.ext
        dsimp only
        omega
      · simp only [g, Function.update_of_ne hjk]
        by_contra hjne
        have hmem : j ∈ Finset.univ.filter (fun j' : Fin 4 => w j' ≠ 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, Ne.symm hjne⟩
        rw [hk, Finset.mem_singleton] at hmem
        exact hjk hmem
    · rintro ⟨⟨k, a⟩, rfl⟩
      unfold pauliWeight
      have hfilt : Finset.univ.filter (fun j : Fin 4 => g (k, a) j ≠ 0) = {k} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, g]
        by_cases hjk : j = k
        · subst hjk
          simp only [Function.update_self, iff_true]
          intro h0
          have := congrArg Fin.val h0
          simp at this
        · simp [hjk]
      rw [hfilt, Finset.card_singleton]
  have hinj : Function.Injective g := by
    intro ⟨k₁, a₁⟩ ⟨k₂, a₂⟩ heq
    have hk : k₁ = k₂ := by
      by_contra hne
      have h1 := congr_fun heq k₁
      simp only [g, Function.update_self, Function.update_of_ne hne] at h1
      have := congrArg Fin.val h1
      simp at this
    subst hk
    have ha := congr_fun heq k₁
    simp only [g, Function.update_self] at ha
    have hv := congrArg Fin.val ha
    ext
    · rfl
    · simp at hv; omega
  rw [hbij, Finset.sum_image (fun x _ y _ h => hinj h), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fin.sum_univ_three]
  rfl

attribute [irreducible] A_sec

private lemma trace_herm_mul_real (A B : M4) (hA : Aᴴ = A) (hB : Bᴴ = B) :
    ((A * B).trace).im = 0 := by
  have h : star ((A * B).trace) = (A * B).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA, hB, Matrix.trace_mul_comm]
  have him := congrArg Complex.im h
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

private lemma norm_sq_of_im_zero (z : ℂ) (hz : z.im = 0) : ‖z‖ ^ 2 = z.re ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hz]
  ring

private def tensorMat (U : Fin 4 → Matrix Bool Bool ℂ) : M4 :=
  fun x y : Q4 => ∏ k : Fin 4, U k (x k) (y k)

private lemma tensor_unitary_mul (U V : Fin 4 → Matrix Bool Bool ℂ) :
    tensorMat U * tensorMat V = tensorMat (fun k => U k * V k) := by
  ext x y
  rw [Matrix.mul_apply]
  simp only [tensorMat]
  trans (∏ k : Fin 4, ∑ b : Bool, U k (x k) b * V k b (y k))
  · symm
    rw [Fintype.prod_sum (ι := Fin 4) (κ := fun _ => Bool) (R := ℂ)
      (fun k b => U k (x k) b * V k b (y k))]
    refine Finset.sum_congr rfl fun z _ => ?_
    exact Finset.prod_mul_distrib
  · rfl

private lemma tensor_unitary_conjTranspose (U : Fin 4 → Matrix Bool Bool ℂ) :
    (tensorMat U)ᴴ = tensorMat (fun k => (U k)ᴴ) := by
  ext x y
  change star (∏ k : Fin 4, U k (y k) (x k)) = ∏ k : Fin 4, star (U k (y k) (x k))
  exact map_prod (starRingEnd ℂ) _ _

private lemma tensor_one :
    tensorMat (fun _ => (1 : Matrix Bool Bool ℂ)) = (1 : M4) := by
  ext x y
  by_cases hxy : x = y
  · subst hxy
    simp [tensorMat]
  · simp only [tensorMat, Matrix.one_apply, hxy, ↓reduceIte]
    have hex : ∃ k : Fin 4, x k ≠ y k := by
      by_contra h; push Not at h; exact hxy (funext h)
    rcases hex with ⟨k, hk⟩
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

private lemma pauliSite_Z_trace_diag (k : Fin 4) (P' : M4) :
    ((pauliSite k 3 * P').trace).re =
      ∑ x : Q4, (if x k then (-1 : ℝ) else 1) * (P' x x).re := by
  have hdiag : ∀ x y : Q4, pauliSite k 3 x y =
      if x = y then (if x k then (-1 : ℂ) else 1) else 0 := by
    intro x y
    unfold pauliSite pauli4
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
      have hrest : ∏ j ∈ Finset.univ.erase k,
          pauli1 (Function.update (fun _ => (0 : Fin 4)) k 3 j) (x j) (x j) = 1 := by
        refine Finset.prod_eq_one fun j hj => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        simp [pauli1]
      rw [hrest, mul_one, Function.update_self]
      cases x k <;> simp [pauli1]
    · simp only [hxy, ↓reduceIte]
      have hex : ∃ j : Fin 4, x j ≠ y j := by
        by_contra h; push Not at h; exact hxy (funext h)
      rcases hex with ⟨j, hj⟩
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      by_cases hjk : j = k
      · subst hjk
        rw [Function.update_self]
        cases h1 : x j <;> cases h2 : y j
        · exact absurd (h1.trans h2.symm) hj
        · simp [pauli1]
        · simp [pauli1]
        · exact absurd (h1.trans h2.symm) hj
      · rw [Function.update_of_ne hjk]
        simp [pauli1, hj]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hdiag, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  cases x k <;> simp

private lemma exists_unitary_for_bloch_vec (x y z : ℝ) :
    let r := Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)
    ∃ U : Matrix Bool Bool ℂ, U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
      ((r : ℂ) • (Uᴴ * pauli1 3 * U) =
        (x : ℂ) • pauli1 1 + (y : ℂ) • pauli1 2 + (z : ℂ) • pauli1 3) := by
  dsimp only
  set r : ℝ := Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)
  by_cases hr0 : r = 0
  · have hxyz : x = 0 ∧ y = 0 ∧ z = 0 := by
      have hsq : x ^ 2 + y ^ 2 + z ^ 2 = 0 := by
        have := Real.sq_sqrt (show 0 ≤ x ^ 2 + y ^ 2 + z ^ 2 by positivity)
        nlinarith
      exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
    refine ⟨1, by simp, by simp, ?_⟩
    rw [hr0, hxyz.1, hxyz.2.1, hxyz.2.2]
    simp
  · have hrpos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr0)
    have hunit : (x / r) ^ 2 + (y / r) ^ 2 + (z / r) ^ 2 = 1 := by
      have hsq : r ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := Real.sq_sqrt (by positivity)
      field_simp [ne_of_gt hrpos]
      linarith
    obtain ⟨U, hU1, hU2, hUZ⟩ := exists_unitary_bloch_axis (x / r) (y / r) (z / r) hunit
    refine ⟨U, hU1, hU2, ?_⟩
    rw [hUZ, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
    have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hrpos)
    simp only [Complex.ofReal_div]
    rw [mul_div_cancel₀ _ hrne, mul_div_cancel₀ _ hrne, mul_div_cancel₀ _ hrne]

private lemma proj_diag_nonneg (P' : M4) (hP'H : P'ᴴ = P') (hP'2 : P' * P' = P') (x : Q4) :
    0 ≤ (P' x x).re := by
  have h : P' x x = ∑ y : Q4, ((‖P' y x‖ ^ 2 : ℝ) : ℂ) := by
    have h1 := congr_fun (congr_fun hP'2 x) x
    rw [← h1]
    simp only [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hxy : P' x y = star (P' y x) := by
      have := congr_fun (congr_fun hP'H x) y
      simpa [Matrix.conjTranspose_apply] using this.symm
    rw [hxy, star_mul_self_eq_norm_sq]
  rw [h, Complex.re_sum]
  exact Finset.sum_nonneg fun y _ => by rw [Complex.ofReal_re]; exact sq_nonneg _

private lemma proj_diag_le_one (P' : M4) (hP'H : P'ᴴ = P') (hP'2 : P' * P' = P') (x : Q4) :
    (P' x x).re ≤ 1 := by
  have hQ'H : (1 - P')ᴴ = 1 - P' := by simp [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP'H]
  have hQ'2 : (1 - P') * (1 - P') = 1 - P' := by simp [mul_sub, sub_mul, hP'2]
  have hnn : 0 ≤ ((1 - P') x x).re := proj_diag_nonneg (1 - P') hQ'H hQ'2 x
  have hQxx : ((1 - P') x x).re = 1 - (P' x x).re := by simp
  linarith

private lemma proj_diag_sum (P' : M4) (hP'tr : P'.trace = 5) :
    ∑ x : Q4, (P' x x).re = 5 := by
  have h := congrArg Complex.re hP'tr
  simpa [Matrix.trace, Matrix.diag_apply, Complex.re_sum] using h

/-- **Theorem (Universal `A₁(P) ≤ 36` on arbitrary complex rank-five projections & sharpness)**:
Every complex orthogonal projection `P ∈ M₁₆(ℂ)` of trace `5` obeys `A₁(P) ≤ 36`,
attained sharply with `A₁(P₀) = 36` on the diagonal 5-element support
`{0000, 0001, 0010, 0100, 1000}`. -/
private lemma universal_rank5_A1_le_36_upper :
    ∀ P : M4, Pᴴ = P → P * P = P → P.trace = 5 → A_sec 1 P ≤ 36 := by
    intro P hPH hP2 hPtr
    let rx : Fin 4 → ℝ := fun k => ((pauliSite k 1 * P).trace).re
    let ry : Fin 4 → ℝ := fun k => ((pauliSite k 2 * P).trace).re
    let rz : Fin 4 → ℝ := fun k => ((pauliSite k 3 * P).trace).re
    let r : Fin 4 → ℝ := fun k => Real.sqrt (rx k ^ 2 + ry k ^ 2 + rz k ^ 2)
    have hA1_eq : A_sec 1 P = ∑ k : Fin 4, r k ^ 2 := by
      rw [A_sec_one_eq_sum_sites]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hx := norm_sq_of_im_zero ((pauliSite k 1 * P).trace)
        (trace_herm_mul_real (pauliSite k 1) P (pauli4_hermitian _) hPH)
      have hy := norm_sq_of_im_zero ((pauliSite k 2 * P).trace)
        (trace_herm_mul_real (pauliSite k 2) P (pauli4_hermitian _) hPH)
      have hz := norm_sq_of_im_zero ((pauliSite k 3 * P).trace)
        (trace_herm_mul_real (pauliSite k 3) P (pauli4_hermitian _) hPH)
      rw [hx, hy, hz, Real.sq_sqrt (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))]
    have hUk : ∀ k : Fin 4, ∃ U : Matrix Bool Bool ℂ, U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
        ((r k : ℂ) • (Uᴴ * pauli1 3 * U) =
          (rx k : ℂ) • pauli1 1 + (ry k : ℂ) • pauli1 2 + (rz k : ℂ) • pauli1 3) :=
      fun k => exists_unitary_for_bloch_vec (rx k) (ry k) (rz k)
    choose Uf hUf1 hUf2 hUfZ using hUk
    let U : M4 := tensorMat Uf
    have hUhU : Uᴴ * U = 1 := by
      dsimp only [U]
      rw [tensor_unitary_conjTranspose, tensor_unitary_mul]
      simp_rw [hUf2]
      exact tensor_one
    let P' : M4 := U * P * Uᴴ
    have hP'H : P'ᴴ = P' := by
      simp [P', Matrix.conjTranspose_mul, hPH, Matrix.mul_assoc]
    have hP'2 : P' * P' = P' := by
      calc U * P * Uᴴ * (U * P * Uᴴ) = U * P * (Uᴴ * U) * P * Uᴴ := by simp [Matrix.mul_assoc]
        _ = U * (P * P) * Uᴴ := by rw [hUhU]; simp [Matrix.mul_assoc]
        _ = P' := by rw [hP2]
    have hP'tr : P'.trace = 5 := by
      calc (U * P * Uᴴ).trace = (Uᴴ * (U * P)).trace := Matrix.trace_mul_comm _ _
        _ = ((Uᴴ * U) * P).trace := by rw [Matrix.mul_assoc]
        _ = P.trace := by rw [hUhU, one_mul]
        _ = 5 := hPtr
    have hd0 : ∀ x : Q4, 0 ≤ (P' x x).re := proj_diag_nonneg P' hP'H hP'2
    have hd1 : ∀ x : Q4, (P' x x).re ≤ 1 := proj_diag_le_one P' hP'H hP'2
    have hdsum : ∑ x : Q4, (P' x x).re = 5 := proj_diag_sum P' hP'tr
    have hsite_sq : ∀ k : Fin 4, r k ^ 2 ≤ ((pauliSite k 3 * P').trace).re ^ 2 := by
      intro k
      by_cases hr0 : r k = 0
      · rw [hr0]; simp [sq_nonneg]
      · have hconj : (r k : ℂ) • (Uᴴ * pauliSite k 3 * U) =
            (rx k : ℂ) • pauliSite k 1 + (ry k : ℂ) • pauliSite k 2 + (rz k : ℂ) • pauliSite k 3 := by
          have h1 : Uᴴ * pauliSite k 3 * U =
              tensorMat (fun j => (Uf j)ᴴ * pauli1 (Function.update (fun _ => (0 : Fin 4)) k 3 j) * Uf j) := by
            have hps : pauliSite k 3 =
                tensorMat (fun j => pauli1 (Function.update (fun _ => (0 : Fin 4)) k 3 j)) := rfl
            dsimp only [U]
            rw [hps, tensor_unitary_conjTranspose, tensor_unitary_mul, tensor_unitary_mul]
          rw [h1]
          ext x y
          simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, tensorMat]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
          have hrest : ∀ a : Fin 4,
              ∏ j ∈ Finset.univ.erase k,
                pauli1 (Function.update (fun _ => (0 : Fin 4)) k a j) (x j) (y j) =
              ∏ j ∈ Finset.univ.erase k, pauli1 0 (x j) (y j) := fun a =>
            Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          have hrestU : ∏ j ∈ Finset.univ.erase k,
              ((Uf j)ᴴ * pauli1 (Function.update (fun _ => (0 : Fin 4)) k 3 j) * Uf j) (x j) (y j) =
              ∏ j ∈ Finset.univ.erase k, pauli1 0 (x j) (y j) := by
            refine Finset.prod_congr rfl fun j hj => ?_
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
            have hp0_one : pauli1 0 = (1 : Matrix Bool Bool ℂ) := by
              ext i j'; cases i <;> cases j' <;> simp [pauli1]
            rw [hp0_one, mul_one, hUf2 j]
          rw [hrestU, Function.update_self]
          unfold pauliSite pauli4
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
            Function.update_self, Function.update_self, Function.update_self,
            hrest 1, hrest 2, hrest 3]
          have hentry := congr_fun (congr_fun (hUfZ k) (x k)) (y k)
          simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] at hentry
          linear_combination hentry * (∏ j ∈ Finset.univ.erase k, pauli1 0 (x j) (y j))
        have htr : (r k : ℂ) * (pauliSite k 3 * P').trace =
            (rx k : ℂ) * (pauliSite k 1 * P).trace +
            (ry k : ℂ) * (pauliSite k 2 * P).trace +
            (rz k : ℂ) * (pauliSite k 3 * P).trace := by
          have hcyc : (pauliSite k 3 * P').trace = (Uᴴ * pauliSite k 3 * U * P).trace := by
            calc (pauliSite k 3 * (U * P * Uᴴ)).trace
                = (Uᴴ * (pauliSite k 3 * (U * P))).trace := by
                  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
              _ = (Uᴴ * pauliSite k 3 * U * P).trace := by simp [Matrix.mul_assoc]
          rw [hcyc]
          have := congrArg (fun M => (M * P).trace) hconj
          simpa [Matrix.smul_mul, add_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul] using this
        have hre := congrArg Complex.re htr
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.add_re] at hre
        have hsq : r k ^ 2 = rx k ^ 2 + ry k ^ 2 + rz k ^ 2 := Real.sq_sqrt (by positivity)
        have heq : r k * ((pauliSite k 3 * P').trace).re = r k * r k := by
          have hre' : r k * ((pauliSite k 3 * P').trace).re =
              rx k * rx k + ry k * ry k + rz k * rz k := hre
          rw [hre']
          linear_combination -hsq
        have hval : ((pauliSite k 3 * P').trace).re = r k := mul_left_cancel₀ hr0 heq
        rw [hval]
    rw [hA1_eq]
    calc ∑ k : Fin 4, r k ^ 2
        ≤ ∑ k : Fin 4, ((pauliSite k 3 * P').trace).re ^ 2 :=
          Finset.sum_le_sum fun k _ => hsite_sq k
      _ = ∑ k : Fin 4, (∑ x : Q4, (if x k then (-1 : ℝ) else 1) * (P' x x).re) ^ 2 := by
          simp_rw [pauliSite_Z_trace_diag]
      _ ≤ 36 := diag_polytope_A1_le_36 (fun x => (P' x x).re) hd0 hd1 hdsum

private lemma universal_rank5_A1_le_36_sharp :
    ∃ P₀ : M4, P₀ᴴ = P₀ ∧ P₀ * P₀ = P₀ ∧ P₀.trace = 5 ∧ A_sec 1 P₀ = 36 := by
    let wt4 : Q4 → ℕ := fun x =>
      (if x 0 then 1 else 0) + (if x 1 then 1 else 0) +
      (if x 2 then 1 else 0) + (if x 3 then 1 else 0)
    let S : Q4 → Bool := fun x => decide (wt4 x ≤ 1)
    let P₀ : M4 := fun x y => if x = y ∧ S x = true then 1 else 0
    have hP₀H : P₀ᴴ = P₀ := by
      ext x y
      rw [Matrix.conjTranspose_apply]
      simp only [P₀]
      by_cases h : x = y
      · subst h; split_ifs <;> simp
      · have hyx : y ≠ x := Ne.symm h
        simp [h, hyx]
    have hP₀2 : P₀ * P₀ = P₀ := by
      ext x y
      rw [Matrix.mul_apply]
      simp only [P₀]
      by_cases h : x = y
      · subst h
        trans (if S x = true then (1 : ℂ) else 0)
        · rw [Finset.sum_eq_single x]
          · by_cases hs : S x = true <;> simp [hs]
          · intro z _ hzx; simp [Ne.symm hzx]
          · intro hx; exact absurd (Finset.mem_univ x) hx
        · simp
      · simp only [h, false_and, ↓reduceIte]
        refine Finset.sum_eq_zero fun z _ => ?_
        by_cases hxz : x = z
        · subst hxz; simp [h]
        · simp [hxz]
    have hScard : (∑ x : Q4, if S x = true then (1 : ℕ) else 0) = 5 := by
      rw [sum_Q4]
      simp only [Fintype.sum_bool, S, wt4, vec4]
      rfl
    have hP₀tr : P₀.trace = 5 := by
      rw [Matrix.trace]
      simp only [Matrix.diag_apply]
      simp only [P₀, true_and]
      have hcast : (∑ x : Q4, if S x = true then (1 : ℂ) else 0) =
          ((∑ x : Q4, if S x = true then (1 : ℕ) else 0 : ℕ) : ℂ) := by
        push_cast
        refine Finset.sum_congr rfl fun x _ => ?_
        cases S x <;> simp
      rw [hcast, hScard]
      norm_num
    have hA1_36 : A_sec 1 P₀ = 36 := by
      rw [A_sec_one_eq_sum_sites]
      have hXY : ∀ k : Fin 4, ∀ a ∈ ({1, 2} : Finset (Fin 4)), (pauliSite k a * P₀).trace = 0 := by
        intro k a ha
        simp only [Matrix.trace, Matrix.diag_apply]
        refine Finset.sum_eq_zero fun x _ => ?_
        rw [Matrix.mul_apply]
        simp only [P₀]
        rw [Finset.sum_eq_single x]
        · have hdiag0 : pauliSite k a x x = 0 := by
            unfold pauliSite pauli4
            refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
            rw [Function.update_self]
            fin_cases ha <;> cases x k <;> simp [pauli1]
          simp [hdiag0]
        · intro z _ hzx; simp [hzx]
        · intro hx; exact absurd (Finset.mem_univ x) hx
      have hZ : ∀ k : Fin 4, ((pauliSite k 3 * P₀).trace).re = 3 := by
        intro k
        rw [pauliSite_Z_trace_diag]
        have hdiag_re : ∀ x : Q4, (P₀ x x).re = if S x = true then 1 else 0 := fun x => by
          simp only [P₀, true_and]; split_ifs <;> simp
        simp_rw [hdiag_re]
        have hsum_k : (∑ x : Q4, if S x = true then (if x k then (-1 : ℤ) else 1) else 0) = 3 := by
          rw [sum_Q4]
          fin_cases k <;> (simp only [Fintype.sum_bool, S, wt4, vec4]; rfl)
        have hcast : (∑ x : Q4, (if x k then (-1 : ℝ) else 1) * (if S x = true then 1 else 0)) =
            ((∑ x : Q4, if S x = true then (if x k then (-1 : ℤ) else 1) else 0 : ℤ) : ℝ) := by
          push_cast
          refine Finset.sum_congr rfl fun x _ => ?_
          cases S x <;> cases x k <;> simp
        rw [hcast, hsum_k]
        norm_num
      have hterm : ∀ k : Fin 4,
          ‖(pauliSite k 1 * P₀).trace‖ ^ 2 + ‖(pauliSite k 2 * P₀).trace‖ ^ 2 +
            ‖(pauliSite k 3 * P₀).trace‖ ^ 2 = 9 := by
        intro k
        rw [hXY k 1 (by simp), hXY k 2 (by simp)]
        rw [norm_sq_of_im_zero ((pauliSite k 3 * P₀).trace)
          (trace_herm_mul_real (pauliSite k 3) P₀ (pauli4_hermitian _) hP₀H), hZ k]
        norm_num
      simp_rw [hterm]
      norm_num
    exact ⟨P₀, hP₀H, hP₀2, hP₀tr, hA1_36⟩

/-- **Theorem (Universal `A₁(P) ≤ 36` on arbitrary complex rank-five projections & sharpness)**:
For any complex `16 × 16` Hermitian orthogonal projection `P` with `Tr(P) = 5`,
`A₁(P) ≤ 36`, and equality is attained by the explicit diagonal rank-five projection
onto `{0000, 0001, 0010, 0100, 1000}`. -/
theorem universal_rank5_A1_le_36 :
    (∀ P : M4, Pᴴ = P → P * P = P → P.trace = 5 → A_sec 1 P ≤ 36) ∧
    (∃ P₀ : M4, P₀ᴴ = P₀ ∧ P₀ * P₀ = P₀ ∧ P₀.trace = 5 ∧ A_sec 1 P₀ = 36) :=
  ⟨universal_rank5_A1_le_36_upper, universal_rank5_A1_le_36_sharp⟩

/-- **Theorem (Consequences of failing the certificate `S(P) < T`)**:
For any complex rank-five orthogonal projection `P` with `S(P) < T` (in particular,
any projection strictly failing Eq. (3)), we have `A₂(P) + A₃(P) + A₄(P) ≥ 19`,
`A₃(P) < 25/2`, and `A₄(P) < 123/50`. -/
theorem failed_certificate_A3_A4_bounds (P : M4)
    (hPH : Pᴴ = P) (hP2 : P * P = P) (hPtr : P.trace = 5)
    (hfail : S_prof P < T_cert) :
    19 ≤ A_sec 2 P + A_sec 3 P + A_sec 4 P ∧
    A_sec 3 P < 25 / 2 ∧
    A_sec 4 P < 123 / 50 := by
  have hc := witness_coeffs_and_threshold_identities
  have hp0_pos : 0 < p0 := by linarith [hc.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.1]
  have h5 := hsInner_P_Ep_P_rank5 hp0_pos P hPH hP2 hPtr
  have hA1 : A_sec 1 P ≤ 36 := universal_rank5_A1_le_36.1 P hPH hP2 hPtr
  have hsum := h5.2.1
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hsum
  rw [h5.1] at hsum
  have htail : 19 ≤ A_sec 2 P + A_sec 3 P + A_sec 4 P := by linarith only [hsum, hA1]
  have hA3nn : 0 ≤ A_sec 3 P := A_sec_nonneg 3 P
  have hA4nn : 0 ≤ A_sec 4 P := A_sec_nonneg 4 P
  unfold S_prof at hfail
  set a2 : ℝ := A_sec 2 P
  set a3 : ℝ := A_sec 3 P
  set a4 : ℝ := A_sec 4 P
  have hS_lb : 19 * ell2 + (ell3 - ell2) * a3 + (ell4 - ell2) * a4 ≤
      ell2 * a2 + ell3 * a3 + ell4 * a4 := by
    have h1 : 0 < ell2 := hc.2.2.2.2.2.1
    have h2 : 19 * ell2 ≤ ell2 * (a2 + a3 + a4) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left htail (le_of_lt h1)
    linarith only [h2]
  have h3_test : T_cert < 19 * ell2 + (ell3 - ell2) * (25 / 2) := by
    simp only [T_cert, ell2, ell3, c0, c1, c2, c3, dVal]
    norm_num
  have h4_test : T_cert < 19 * ell2 + (ell4 - ell2) * (123 / 50) := by
    simp only [T_cert, ell2, ell4, c0, c1, c2, c4, dVal]
    norm_num
  have hA3 : a3 < 25 / 2 := by
    have h3pos : 0 < ell3 - ell2 := sub_pos.mpr hc.2.2.2.2.2.2.1
    have h4nn : 0 ≤ (ell4 - ell2) * a4 :=
      mul_nonneg (le_of_lt (sub_pos.mpr (lt_trans hc.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.1))) hA4nn
    have hlt : (ell3 - ell2) * a3 < (ell3 - ell2) * (25 / 2) := by
      linarith only [hS_lb, hfail, h3_test, h4nn]
    exact lt_of_mul_lt_mul_left hlt (le_of_lt h3pos)
  have hA4 : a4 < 123 / 50 := by
    have h4pos : 0 < ell4 - ell2 :=
      sub_pos.mpr (lt_trans hc.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.1)
    have h3nn : 0 ≤ (ell3 - ell2) * a3 :=
      mul_nonneg (le_of_lt (sub_pos.mpr hc.2.2.2.2.2.2.1)) hA3nn
    have hlt : (ell4 - ell2) * a4 < (ell4 - ell2) * (123 / 50) := by
      linarith only [hS_lb, hfail, h4_test, h3nn]
    exact lt_of_mul_lt_mul_left hlt (le_of_lt h4pos)
  exact ⟨htail, hA3, hA4⟩

/-! ## Section 5: Completing the Square, Uniform Lower Bound Eq. (4), and Rank ≤ 4 -/

/-- **Theorem (Completing-the-square lower bound `s_*` and `C`)**:
Given the rank-five branch-parity envelope
`A₁(P) ≤ 856/25 + (32/25) √(A₄(P)) + (18/25) A₄(P)`, we have
`S(P) ≥ s_* = 10737809213040 / 14142590685271`,
`C = 55/c₁ - s_* = 374142194591960 / 14142590685271`, and
`a_p(P) ≤ (25/p + C) / 16` for all `p > 0`. -/
theorem completing_square_S_min_and_C (P : M4)
    (hPH : Pᴴ = P) (hP2 : P * P = P) (hPtr : P.trace = 5)
    (hbp : A_sec 1 P ≤ 856 / 25 + (32 / 25) * Real.sqrt (A_sec 4 P) + (18 / 25) * A_sec 4 P) :
    sStar ≤ S_prof P ∧
    CVal = 374142194591960 / 14142590685271 ∧
    (∀ p : ℝ, 0 < p → ∀ X₀ : M4, P * X₀ = X₀ → P * Dp p X₀ = P →
      (hsInner P X₀).re ≤ (25 / p + CVal) / 16) := by
  have hc := witness_coeffs_and_threshold_identities
  have hp0_pos : 0 < p0 := by linarith [hc.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.1]
  have h5 := hsInner_P_Ep_P_rank5 hp0_pos P hPH hP2 hPtr
  have hsum := h5.2.1
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hsum
  rw [h5.1] at hsum
  set x : ℝ := Real.sqrt (A_sec 4 P)
  have hxsq : x ^ 2 = A_sec 4 P := Real.sq_sqrt (A_sec_nonneg 4 P)
  set u : ℝ := ell2 * (55 - 856 / 25)
  set b : ℝ := (32 / 25) * ell2
  set a : ℝ := ell4 - (43 / 25) * ell2
  have ha_pos : 0 < a := by
    simp only [a, ell2, ell4, c1, c2, c4]
    norm_num
  have hquad_ident : u - b ^ 2 / (4 * a) = sStar := by
    simp only [u, b, a, sStar, ell2, ell4, c1, c2, c4]
    norm_num
  have hS_ge : sStar ≤ S_prof P := by
    have hA2 : 55 - (856 / 25 + (32 / 25) * x + (18 / 25) * x ^ 2) - A_sec 3 P - x ^ 2 ≤
        A_sec 2 P := by
      linarith only [hsum, hbp, hxsq]
    have h3nn : 0 ≤ (ell3 - ell2) * A_sec 3 P :=
      mul_nonneg (le_of_lt (sub_pos.mpr hc.2.2.2.2.2.2.1)) (A_sec_nonneg 3 P)
    have h1 : u - b * x + a * x ^ 2 ≤ S_prof P := by
      unfold S_prof u b a
      rw [← hxsq]
      nlinarith only [hc.2.2.2.2.2.1, hA2, h3nn]
    have hcsq : u - b ^ 2 / (4 * a) ≤ u - b * x + a * x ^ 2 := by
      have hsq : 0 ≤ a * (x - b / (2 * a)) ^ 2 := mul_nonneg (le_of_lt ha_pos) (sq_nonneg _)
      have hne : a ≠ 0 := ne_of_gt ha_pos
      have hident : u - b * x + a * x ^ 2 - (u - b ^ 2 / (4 * a)) =
          a * (x - b / (2 * a)) ^ 2 := by
        field_simp [hne]; ring
      linarith only [hsq, hident]
    linarith only [h1, hcsq, hquad_ident]
  have hCeq : CVal = 374142194591960 / 14142590685271 := by
    simp only [CVal, sStar, c1]
    norm_num
  have ha_ub : ∀ p : ℝ, 0 < p → ∀ X₀ : M4, P * X₀ = X₀ → P * Dp p X₀ = P →
      (hsInner P X₀).re ≤ (25 / p + CVal) / 16 := by
    intro p hp X₀ hPX₀ hPDX₀
    obtain ⟨z, ⟨hQz, hQEz, _⟩, _⟩ :=
      lemma1_schur_complement_identity hp P X₀ hPH hP2 hPX₀ hPDX₀
    have hEq2 := (leakage_cauchy_schwarz_and_eigenvalue_bounds hp P X₀ z
      hPH hP2 hPtr hPX₀ hPDX₀ hQz hQEz).2.2
    have hminpos : 0 < min p c1 := lt_min hp hc.2.2.2.2.1
    have hleak_nn : 0 ≤ min p c1 * hsNormSq ((1 - P) * Ep p P) :=
      mul_nonneg (le_of_lt hminpos) (hsNormSq_nonneg _)
    unfold CVal
    linarith only [hEq2, hS_ge, hleak_nn]
  exact ⟨hS_ge, hCeq, ha_ub⟩

private lemma left_support_uniform_lower_eq4 (L P : M4)
    (hPH : Pᴴ = P) (hP2 : P * P = P) (hPtr : P.trace = 5) (hPL : P * L = L)
    (hbp : A_sec 1 P ≤ 856 / 25 + (32 / 25) * Real.sqrt (A_sec 4 P) + (18 / 25) * A_sec 4 P) :
    mVal * hsNormSq L ≤ qWit L := by
  have hCeq : CVal = 374142194591960 / 14142590685271 := by simp only [CVal, sStar, c1]; norm_num
  have hCpos : 0 < CVal := by rw [hCeq]; norm_num
  have hm_neg : mVal < 0 := by simp only [mVal, CVal, sStar, dVal, c0, c1]; norm_num
  set p1 : ℝ := 55 / CVal
  have hp1_pos : 0 < p1 := div_pos (by norm_num) hCpos
  have hPne : P ≠ 0 := by
    intro h0; rw [h0, Matrix.trace_zero] at hPtr; norm_num at hPtr
  obtain ⟨X₀, ⟨hPX₀, hPDX₀, ha_pos, hbound, _⟩, _⟩ :=
    lemma1_compression_bound_and_sharpness hp1_pos P hPH hP2 hPne
  have ha_ub := (completing_square_S_min_and_C P hPH hP2 hPtr hbp).2.2 p1 hp1_pos X₀ hPX₀ hPDX₀
  have hden_pos : 0 < (25 / p1 + CVal) / 16 := by
    have : (25 / p1 + CVal) / 16 = (16 / 11) * CVal / 16 := by
      unfold p1; field_simp [ne_of_gt hCpos]; ring
    linarith [hCpos]
  have hinv_ge : ((25 / p1 + CVal) / 16)⁻¹ ≤ (hsInner P X₀).re⁻¹ :=
    (inv_le_inv₀ hden_pos ha_pos).mpr ha_ub
  have hcoeff : ((25 / p1 + CVal) / 16)⁻¹ - tVal p1 = (121 / CVal - dVal) / 16 := by
    unfold p1 tVal
    field_simp [ne_of_gt hCpos]
    ring
  have htr_le : ‖L.trace‖ ^ 2 ≤ 5 * hsNormSq L := by
    have h1 := hsInner_cauchy_schwarz P L
    rw [hsInner_herm_left_eq_trace P L hPH hPL] at h1
    have hnormP : hsNormSq P = 5 := by
      have h : hsInner P P = (5 : ℂ) := by
        rw [hsInner_eq_trace_conjTranspose_mul, hPH, hP2, hPtr]
      rw [hsInner_self] at h
      exact_mod_cast h
    rwa [hnormP] at h1
  have hneg_coeff : (121 / CVal - dVal) / 16 < 0 := by
    unfold mVal at hm_neg; linarith
  have hqL := hbound L hPL
  have hstep1 : ((121 / CVal - dVal) / 16) * ‖L.trace‖ ^ 2 ≤
      ((hsInner P X₀).re⁻¹ - tVal p1) * ‖L.trace‖ ^ 2 := by
    rw [← hcoeff]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hstep2 : mVal * hsNormSq L ≤ ((121 / CVal - dVal) / 16) * ‖L.trace‖ ^ 2 := by
    unfold mVal
    nlinarith
  linarith

/-- **Theorem (Uniform rank-five lower bound Eq. (4))**:
For any complex matrix `L ∈ M₁₆(ℂ)` admitting a rank-five left or right support projection
satisfying the branch-parity envelope, `q(L) ≥ m * ‖L‖_HS²` with
`m = -185188490741243 / 7482843891839200 < 0`. -/
theorem uniform_rank5_lower_bound_eq4 :
    mVal = -185188490741243 / 7482843891839200 ∧
    mVal < 0 ∧
    (∀ L P : M4, Pᴴ = P → P * P = P → P.trace = 5 → (P * L = L ∨ L * P = L) →
      A_sec 1 P ≤ 856 / 25 + (32 / 25) * Real.sqrt (A_sec 4 P) + (18 / 25) * A_sec 4 P →
      mVal * hsNormSq L ≤ qWit L) := by
  have hm_eq : mVal = -185188490741243 / 7482843891839200 := by
    simp only [mVal, CVal, sStar, dVal, c0, c1]
    norm_num
  refine ⟨hm_eq, by rw [hm_eq]; norm_num, ?_⟩
  intro L P hPH hP2 hPtr hside hbp
  rcases hside with hPL | hLP
  · exact left_support_uniform_lower_eq4 L P hPH hP2 hPtr hPL hbp
  · rw [← (pauli4_orthonormal_and_parseval L).2.2.2.2]
    have hnorm : hsNormSq Lᴴ = hsNormSq L := by
      unfold hsNormSq
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      simp [Matrix.conjTranspose_apply]
    rw [← hnorm]
    have hPLh : P * Lᴴ = Lᴴ := by
      calc P * Lᴴ = Pᴴ * Lᴴ := by rw [hPH]
        _ = (L * P)ᴴ := (Matrix.conjTranspose_mul L P).symm
        _ = Lᴴ := by rw [hLP]
    exact left_support_uniform_lower_eq4 Lᴴ P hPH hP2 hPtr hPLh hbp

/-- **Theorem (Rank-at-most-four nonnegativity)**:
Every complex matrix `L ∈ M₁₆(ℂ)` admitting an orthogonal projection `P` with
`Re(Tr P) ≤ 4` and `P L = L` satisfies `q(L) ≥ 0`. -/
theorem rank_le_four_witness_nonneg (L P : M4)
    (hPH : Pᴴ = P) (hP2 : P * P = P) (hPtr : (P.trace).re ≤ 4) (hPL : P * L = L) :
    0 ≤ qWit L := by
  have hc := witness_coeffs_and_threshold_identities
  have hc1pos : 0 < c1 := hc.2.2.2.2.1
  rw [(superop_Dp_Ep_properties hc1pos).2.2.2.2.1 L]
  have hDge : c1 * hsNormSq L ≤ (hsInner L (Dp c1 L)).re := by
    rw [hsInner_self_Dp, Complex.ofReal_re]
    have h1 : ∑ j ∈ Finset.range 5, c1 * A_sec j L ≤
        ∑ j ∈ Finset.range 5, eigD c1 j * A_sec j L :=
      Finset.sum_le_sum fun j _ => by
        have hge : c1 ≤ eigD c1 j := by simpa using eigD_ge_min (p := c1) j
        exact mul_le_mul_of_nonneg_right hge (A_sec_nonneg j L)
    rw [← Finset.mul_sum, (pauli4_orthonormal_and_parseval L).2.2.1] at h1
    linarith
  have hnormP : hsNormSq P ≤ 4 := by
    have h : hsInner P P = P.trace := by
      rw [hsInner_eq_trace_conjTranspose_mul, hPH, hP2]
    rw [← hsInner_self_re, h]
    exact hPtr
  have htr_le : ‖L.trace‖ ^ 2 ≤ 4 * hsNormSq L := by
    have h1 := hsInner_cauchy_schwarz P L
    rw [hsInner_herm_left_eq_trace P L hPH hPL] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_right hnormP (hsNormSq_nonneg L))
  have htpos : 0 ≤ tVal c1 := by simp only [tVal, dVal, c0, c1]; norm_num
  have hmargin : 0 ≤ c1 - 4 * tVal c1 := by simp only [tVal, dVal, c0, c1]; norm_num
  have h1 : 4 * tVal c1 * hsNormSq L ≤ c1 * hsNormSq L :=
    mul_le_mul_of_nonneg_right (by linarith only [hmargin]) (hsNormSq_nonneg L)
  have h2 : tVal c1 * ‖L.trace‖ ^ 2 ≤ tVal c1 * (4 * hsNormSq L) :=
    mul_le_mul_of_nonneg_left htr_le htpos
  linarith only [hDge, h1, h2]

/-! ## Section 6: Bernstein Expectation `g(F)` and Main Two-Sided Probability Obstruction -/

/-- Exact Bernstein expectation `g(F) = ∑_{j=0}^4 c_j C(4,j) F^{4-j} (1 - F)^j`. -/
def gBernstein (F : ℝ) : ℝ :=
  c0 * F ^ 4 + 4 * c1 * F ^ 3 * (1 - F) + 6 * c2 * F ^ 2 * (1 - F) ^ 2 +
    4 * c3 * F * (1 - F) ^ 3 + c4 * (1 - F) ^ 4

/-- **Theorem (Bernstein expectation monotonicity and exact rational ratio at `F₀ = 1869/2500`)**:
1. `g(F)` is strictly decreasing on `[0, 1]`;
2. `g(1869/2500) = -118256394478751 / 39062500000000000 < 0`;
3. `g(1869/2500) / m = 1106117673870311019883386049 / 9042406774474755859375000000 > 61/500`. -/
theorem bernstein_mean_antitone_and_F0_ratio :
    (∀ F₁ F₂ : ℝ, 0 ≤ F₁ → F₁ < F₂ → F₂ ≤ 1 → gBernstein F₂ < gBernstein F₁) ∧
    gBernstein F0 = -118256394478751 / 39062500000000000 ∧
    gBernstein F0 < 0 ∧
    gBernstein F0 / mVal = 1106117673870311019883386049 / 9042406774474755859375000000 ∧
    (61 : ℝ) / 500 < gBernstein F0 / mVal := by
  have hanti : ∀ F₁ F₂ : ℝ, 0 ≤ F₁ → F₁ < F₂ → F₂ ≤ 1 → gBernstein F₂ < gBernstein F₁ := by
    intro F₁ F₂ h0 h12 h1
    have hderiv : ∀ x : ℝ, HasDerivAt gBernstein
        (-4 * ((c1 - c0) * x ^ 3 + 3 * (c2 - c1) * x ^ 2 * (1 - x) +
          3 * (c3 - c2) * x * (1 - x) ^ 2 + (c4 - c3) * (1 - x) ^ 3)) x := by
      intro x
      unfold gBernstein
      have h := (((((hasDerivAt_pow 4 x).const_mul c0).add
        ((((hasDerivAt_pow 3 x).const_mul (4 * c1)).mul ((hasDerivAt_const x 1).sub (hasDerivAt_id x))))).add
        ((((hasDerivAt_pow 2 x).const_mul (6 * c2)).mul (((hasDerivAt_const x 1).sub (hasDerivAt_id x)).pow 2)))).add
        ((((hasDerivAt_id x).const_mul (4 * c3)).mul (((hasDerivAt_const x 1).sub (hasDerivAt_id x)).pow 3)))).add
        (((((hasDerivAt_const x 1).sub (hasDerivAt_id x)).pow 4).const_mul c4))
      convert h using 1
      · funext F; simp
      · simp; ring
    have hneg : ∀ x ∈ Set.Icc F₁ F₂,
        -4 * ((c1 - c0) * x ^ 3 + 3 * (c2 - c1) * x ^ 2 * (1 - x) +
          3 * (c3 - c2) * x * (1 - x) ^ 2 + (c4 - c3) * (1 - x) ^ 3) < 0 := by
      intro x hx
      have hx0 : 0 ≤ x := le_trans h0 hx.1
      have hx1 : 0 ≤ 1 - x := by linarith [hx.2]
      have hc := witness_coeffs_and_threshold_identities
      have hd0 : 0 < c1 - c0 := sub_pos.mpr hc.1
      have hd1 : 0 < c2 - c1 := sub_pos.mpr hc.2.1
      have hd2 : 0 < c3 - c2 := sub_pos.mpr hc.2.2.1
      have hd3 : 0 < c4 - c3 := sub_pos.mpr hc.2.2.2.1
      have hpos : 0 < (c1 - c0) * x ^ 3 + 3 * (c2 - c1) * x ^ 2 * (1 - x) +
          3 * (c3 - c2) * x * (1 - x) ^ 2 + (c4 - c3) * (1 - x) ^ 3 := by
        by_cases hxpos : 0 < x
        · have t0 : 0 < (c1 - c0) * x ^ 3 := mul_pos hd0 (pow_pos hxpos 3)
          have t1 : 0 ≤ 3 * (c2 - c1) * x ^ 2 * (1 - x) := by positivity
          have t2 : 0 ≤ 3 * (c3 - c2) * x * (1 - x) ^ 2 := by positivity
          have t3 : 0 ≤ (c4 - c3) * (1 - x) ^ 3 := by positivity
          linarith
        · have hxzero : x = 0 := le_antisymm (not_lt.mp hxpos) hx0
          rw [hxzero]; simp; exact hc.2.2.2.1
      linarith
    have hstrict := strictAntiOn_of_deriv_neg (convex_Icc F₁ F₂)
      (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
      (fun x hx => by
        rw [interior_Icc] at hx
        rw [(hderiv x).deriv]
        exact hneg x ⟨le_of_lt hx.1, le_of_lt hx.2⟩)
    exact hstrict ⟨le_rfl, le_of_lt h12⟩ ⟨le_of_lt h12, le_rfl⟩ h12
  have hgF0 : gBernstein F0 = -118256394478751 / 39062500000000000 := by
    simp only [gBernstein, F0, c0, c1, c2, c3, c4]
    norm_num
  have hratio : gBernstein F0 / mVal = 1106117673870311019883386049 / 9042406774474755859375000000 := by
    rw [hgF0, uniform_rank5_lower_bound_eq4.1]
    norm_num
  exact ⟨hanti, hgF0, by rw [hgF0]; norm_num, hratio, by rw [hratio]; norm_num⟩

/-- **Main Theorem (Two-sided subspace and resolvent probability obstruction)**:
Let `{(w_i, L_i)}_{i ∈ s}` be any finite unit-norm (`‖L_i‖_HS² = 1`) ensemble with
weights `w_i ≥ 0`, `∑ w_i = 1`, and witness expectation `∑ w_i q(L_i) = g(F)` at
`F ∈ [1869/2500, 1]`, where every seed `L_i` is either of rank `≤ 4` (admitting a
projection of trace `≤ 4`) or of rank `5` with left/right support projections
`(P_{L,i}, P_{R,i})` obeying the branch-parity envelope.
Let `Bad ⊆ s` be the sub-ensemble of rank-five seeds whose **both** support projections
strictly fail Eq. (3) (`S(P) + 16 c₁ ‖(1 - P) E_{p₀}(P)‖_HS² < T`). Then:
1. Every `i ∈ Bad` satisfies `A₃(P) < 25/2` and `A₄(P) < 123/50` on **both** supports;
2. `∑_{i ∈ Bad} w_i ≥ g(F) / m ≥ g(F₀) / m > 61/500`. -/
theorem thm_two_sided_resolvent_obstruction {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (w : ι → ℝ) (L : ι → M4) (isR5 : ι → Prop) [DecidablePred isR5]
    (P4 : ι → M4) (PL PR : ι → M4) (F : ℝ)
    (hF_lo : F0 ≤ F) (hF_hi : F ≤ 1)
    (hw_nn : ∀ i ∈ s, 0 ≤ w i)
    (hL_unit : ∀ i ∈ s, hsNormSq (L i) = 1)
    (hR4 : ∀ i ∈ s, ¬ isR5 i →
      (P4 i)ᴴ = P4 i ∧ P4 i * P4 i = P4 i ∧ ((P4 i).trace).re ≤ 4 ∧ P4 i * L i = L i)
    (hR5 : ∀ i ∈ s, isR5 i →
      (PL i)ᴴ = PL i ∧ PL i * PL i = PL i ∧ (PL i).trace = 5 ∧ PL i * L i = L i ∧
      (PR i)ᴴ = PR i ∧ PR i * PR i = PR i ∧ (PR i).trace = 5 ∧ L i * PR i = L i ∧
      A_sec 1 (PL i) ≤ 856 / 25 + (32 / 25) * Real.sqrt (A_sec 4 (PL i)) + (18 / 25) * A_sec 4 (PL i))
    (hexp : ∑ i ∈ s, w i * qWit (L i) = gBernstein F) :
    let fail3 (P : M4) : Prop := S_prof P + 16 * c1 * hsNormSq ((1 - P) * Ep p0 P) < T_cert
    let Bad := s.filter (fun i => isR5 i ∧ fail3 (PL i) ∧ fail3 (PR i))
    (∀ i ∈ Bad,
      A_sec 3 (PL i) < 25 / 2 ∧ A_sec 4 (PL i) < 123 / 50 ∧
      A_sec 3 (PR i) < 25 / 2 ∧ A_sec 4 (PR i) < 123 / 50) ∧
    (61 : ℝ) / 500 < ∑ i ∈ Bad, w i ∧
    gBernstein F0 / mVal ≤ ∑ i ∈ Bad, w i ∧
    gBernstein F / mVal ≤ ∑ i ∈ Bad, w i := by
  classical
  dsimp only
  let fail3 : M4 → Prop := fun P => S_prof P + 16 * c1 * hsNormSq ((1 - P) * Ep p0 P) < T_cert
  let Bad := s.filter (fun i => isR5 i ∧ fail3 (PL i) ∧ fail3 (PR i))
  have hc1pos : 0 < c1 := witness_coeffs_and_threshold_identities.2.2.2.2.1
  have hBad_A34 : ∀ i ∈ Bad,
      A_sec 3 (PL i) < 25 / 2 ∧ A_sec 4 (PL i) < 123 / 50 ∧
      A_sec 3 (PR i) < 25 / 2 ∧ A_sec 4 (PR i) < 123 / 50 := by
    intro i hi
    have his : i ∈ s := (Finset.mem_filter.mp hi).1
    rcases (Finset.mem_filter.mp hi).2 with ⟨hr5, hfailL, hfailR⟩
    rcases hR5 i his hr5 with ⟨hPLH, hPL2, hPLtr, _, hPRH, hPR2, hPRtr, _, _⟩
    have hSL : S_prof (PL i) < T_cert := by
      have hnn : 0 ≤ 16 * c1 * hsNormSq ((1 - PL i) * Ep p0 (PL i)) :=
        mul_nonneg (by positivity) (hsNormSq_nonneg _)
      exact lt_of_le_of_lt (le_add_of_nonneg_right hnn) hfailL
    have hSR : S_prof (PR i) < T_cert := by
      have hnn : 0 ≤ 16 * c1 * hsNormSq ((1 - PR i) * Ep p0 (PR i)) :=
        mul_nonneg (by positivity) (hsNormSq_nonneg _)
      exact lt_of_le_of_lt (le_add_of_nonneg_right hnn) hfailR
    have hL34 := failed_certificate_A3_A4_bounds (PL i) hPLH hPL2 hPLtr hSL
    have hR34 := failed_certificate_A3_A4_bounds (PR i) hPRH hPR2 hPRtr hSR
    exact ⟨hL34.2.1, hL34.2.2, hR34.2.1, hR34.2.2⟩
  have hpt : ∀ i ∈ s, (if i ∈ Bad then mVal * w i else 0) ≤ w i * qWit (L i) := by
    intro i his
    by_cases hiBad : i ∈ Bad
    · simp only [hiBad, ↓reduceIte]
      rcases (Finset.mem_filter.mp hiBad).2 with ⟨hr5, _, _⟩
      rcases hR5 i his hr5 with ⟨hPLH, hPL2, hPLtr, hPLL, _, _, _, _, hbp⟩
      have hlb := uniform_rank5_lower_bound_eq4.2.2 (L i) (PL i) hPLH hPL2 hPLtr (Or.inl hPLL) hbp
      rw [hL_unit i his, mul_one] at hlb
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hlb (hw_nn i his)
    · simp only [hiBad, ↓reduceIte]
      have hq_nn : 0 ≤ qWit (L i) := by
        by_cases hr5 : isR5 i
        · rcases hR5 i his hr5 with ⟨hPLH, hPL2, hPLtr, hPLL, hPRH, hPR2, hPRtr, hLPR, _⟩
          have hnotboth : ¬ (fail3 (PL i) ∧ fail3 (PR i)) := fun h =>
            hiBad (Finset.mem_filter.mpr ⟨his, hr5, h⟩)
          have hcert : S_prof (PL i) + 16 * c1 * hsNormSq ((1 - PL i) * Ep p0 (PL i)) ≥ T_cert ∨
              S_prof (PR i) + 16 * c1 * hsNormSq ((1 - PR i) * Ep p0 (PR i)) ≥ T_cert := by
            by_contra h
            push Not at h
            exact hnotboth h
          exact two_sided_support_certificate_eq3 (L i) (PL i) (PR i)
            hPLH hPL2 hPLtr hPLL hPRH hPR2 hPRtr hLPR hcert
        · rcases hR4 i his hr5 with ⟨hP4H, hP42, hP4tr, hP4L⟩
          exact rank_le_four_witness_nonneg (L i) (P4 i) hP4H hP42 hP4tr hP4L
      exact mul_nonneg (hw_nn i his) hq_nn
  have hsum_le : mVal * ∑ i ∈ Bad, w i ≤ gBernstein F := by
    have h1 := Finset.sum_le_sum hpt
    rw [hexp] at h1
    have hbad_sum : ∑ i ∈ s, (if i ∈ Bad then mVal * w i else 0) = mVal * ∑ i ∈ Bad, w i := by
      rw [← Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext i
      simp [Bad]
    linarith only [h1, hbad_sum]
  have hm_neg : mVal < 0 := uniform_rank5_lower_bound_eq4.2.1
  have hF_ge : gBernstein F / mVal ≤ ∑ i ∈ Bad, w i := by
    exact (div_le_iff_of_neg hm_neg).mpr (by linarith only [hsum_le])
  have hbern := bernstein_mean_antitone_and_F0_ratio
  have hgF_le : gBernstein F ≤ gBernstein F0 := by
    by_cases hEq : F0 = F
    · rw [hEq]
    · exact le_of_lt (hbern.1 F0 F (by unfold F0; norm_num)
        (lt_of_le_of_ne hF_lo hEq) hF_hi)
  have hF0_le : gBernstein F0 / mVal ≤ gBernstein F / mVal :=
    (div_le_iff_of_neg hm_neg).mpr (by
      rw [div_mul_cancel₀ _ (ne_of_lt hm_neg)]
      exact hgF_le)
  exact ⟨hBad_A34, lt_of_lt_of_le hbern.2.2.2.2 (le_trans hF0_le hF_ge),
    le_trans hF0_le hF_ge, hF_ge⟩

end IsotropicZeroErrorSchmidt.TwoSidedResolventWitness
