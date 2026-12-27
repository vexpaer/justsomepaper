import TwoQubitREE.RatBasic
import TwoQubitREE.ModularKernel
import TwoQubitREE.FullRankCriteria
import TwoQubitREE.AllRanksAndMixed

/-!
# End-to-End Concrete Matrix, Spectral, Algebraic, and STP Bridges

This module closes the concrete finite-dimensional matrix, spectral, algebraic,
and strictly totally positive (STP) proof bridges across all three manuscripts
of the `two-qubit-ree-additivity` paper suite over any `OrderedField K`:

1. **Concrete 4×4 Two-Qubit Partial Transpose & Schmidt Witness (`paper.tex` Lemma 1 & Theorem 2)**:
   - Exact 4×4 partial transpose `pt4` on `ℂ² ⊗ ℂ²` (involution, trace-preserving).
   - Concrete 4×4 Schmidt projector `P = |w⟩⟨w|` and witness `W = P^Γ` for general
     `w = a|00⟩ + b|11⟩` (`a² + b² = 1`): exact trace, Hilbert–Schmidt norm,
     and all four explicit 4×4 eigen-equations in the generalized Horodecki basis.
   - Concrete 4×4 witness state `τ = (I₄ - W)/3`: exact trace 1, orthogonality
     `Tr(τ W) = 0`, explicit `τ^Γ = (I₄ - P)/3`, and sum-of-squares PSD + PPT proofs
     for all `v ∈ K⁴`.
   - Concrete 4×4 commuting-locus theorem: any symmetric 4×4 matrix `A` commuting
     with `W(a,b)` for `0 < a, 0 < b, a ≠ b` is strictly diagonal in the generalized
     Horodecki basis (`A 0 1 = A 0 2 = A 0 3 = A 1 3 = A 2 3 = 0` and `A 1 1 = A 2 2`).

2. **KKT Saddle-Matrix Nonsingularity & Obstruction Non-Commutation (`paper.tex` Theorem 4)**:
   - Exact finite-dimensional KKT saddle-matrix nonsingularity (`H x + c g = 0` and
     `⟨g, x⟩ = 0` force `x = 0` and `c = 0` whenever `H` is strictly positive definite
     and `g ≠ 0`).
   - Exact 2×2 outer-block non-commutation characterization for the obstruction curve `σ(t)`.

3. **Concrete 3×3 Complex Symmetric-Subspace & Real-Inversion Bridge (`all-ranks.tex` §2)**:
   - Exact 4×3 symmetric-subspace reduction `Fᵀ W F = a² diag(1, -2, 1)` for
     `w = a(|00⟩ - |11⟩)` (`all-ranks.tex` Eq. (3)).
   - Full 3×3 complex matrix derivation of `D† W̄ D = W` from `P† W P = c J`,
     `P̄ K = D P`, and invertibility of `P` (`all-ranks.tex` Eq. (4)), directly
     discharging the hypothesis of `rank3_geometric_progression_contradiction` to
     yield the end-to-end theorem `rank3_real_inversion_forces_zero`.

4. **3×3 Cauchy / Schur-Complement STP Determinants, Non-Orthogonality & Rains Block Pinching
   (`mixed-products.tex` §§1–4)**:
   - Exact 3×3 Cauchy determinant identity `cauchy_det3_eq` and strict positivity
     `cauchy_det3_pos`.
   - Exact 3×3 centered Cauchy kernel determinant `schur_centered_det3_eq` and
     strict positivity `schur_centered_det3_pos`.
   - Full-column-rank non-orthogonality `stp_non_orthogonal_3x3` via the 3×3 adjugate
     identity `adj3_mul_self`.
   - Concrete 4×4 sign-flip pinching identity `(X - S X S)/2 = [[0, B], [C, 0]]`
     and induced unitarily invariant norm bound `rains_offdiag_norm_le` (`mixed-products.tex` §4).
-/

namespace TwoQubitREE

open OrderedField

/-! ## Private OrderedField Helpers -/

section FieldHelpers

variable {K : Type} [OrderedField K]

private theorem add_nonneg' {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := add_le_add ha hb
  rwa [add_zero] at h

private theorem add_pos' {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by
  have h1 : b + 0 < b + a := add_lt_add_left b ha
  rw [add_zero] at h1
  have h2 : 0 < b + a := lt_trans hb h1
  rwa [add_comm] at h2

private theorem sub_eq_zero_iff {a b : K} : a - b = 0 ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun x => x + b) h
    rwa [sub_add_cancel, zero_add'] at h1
  · intro h; rw [h, sub_self]

private theorem ofNat2_eq : ofNat K 2 = 1 + 1 := by
  simp only [ofNat, zero_add']

private theorem ofNat3_eq : ofNat K 3 = 1 + 1 + 1 := by
  simp only [ofNat, zero_add']

end FieldHelpers

/-! ## Section 1: Concrete 4×4 Two-Qubit Partial Transpose, Schmidt Witness, & Commutation -/

section ConcreteTwoQubit4x4

variable {K : Type} [OrderedField K]

/-- Concrete 4×4 matrix over `K` in the computational basis `(|00⟩, |01⟩, |10⟩, |11⟩)`. -/
abbrev Mat4 (K : Type) := Fin 4 → Fin 4 → K

/-- Concrete 4-vector over `K`. -/
abbrev Vec4 (K : Type) := Fin 4 → K

/-- 4×4 identity matrix. -/
def id4 : Mat4 K := fun i j => if i = j then 1 else 0

/-- 4×4 matrix multiplication. -/
def matMul4 (A B : Mat4 K) : Mat4 K := fun i j =>
  A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j

/-- 4×4 matrix-vector product. -/
def matVec4 (A : Mat4 K) (v : Vec4 K) : Vec4 K := fun i =>
  A i 0 * v 0 + A i 1 * v 1 + A i 2 * v 2 + A i 3 * v 3

/-- 4×4 matrix trace. -/
def tr4 (A : Mat4 K) : K :=
  A 0 0 + A 1 1 + A 2 2 + A 3 3

/-- 4×4 quadratic form `vᵀ A v`. -/
def quad4 (A : Mat4 K) (v : Vec4 K) : K :=
  v 0 * matVec4 A v 0 + v 1 * matVec4 A v 1 + v 2 * matVec4 A v 2 + v 3 * matVec4 A v 3

/-- Partial transpose on the second qubit `T_B : (i,j; k,l) ↦ (i,l; k,j)` in basis `(00,01,10,11)`. -/
def pt4 (A : Mat4 K) : Mat4 K := fun r c =>
  match r.val, c.val with
  | 0, 0 => A 0 0 | 0, 1 => A 1 0 | 0, 2 => A 0 2 | 0, 3 => A 1 2
  | 1, 0 => A 0 1 | 1, 1 => A 1 1 | 1, 2 => A 0 3 | 1, 3 => A 1 3
  | 2, 0 => A 2 0 | 2, 1 => A 3 0 | 2, 2 => A 2 2 | 2, 3 => A 3 2
  | 3, 0 => A 2 1 | 3, 1 => A 3 1 | 3, 2 => A 2 3 | 3, 3 => A 3 3
  | _, _ => 0

/-- `pt4` is an involution on 4×4 matrices. -/
theorem pt4_involution (A : Mat4 K) (r c : Fin 4) :
    pt4 (pt4 A) r c = A r c := by
  match r, c with
  | ⟨0, _⟩, ⟨0, _⟩ => rfl | ⟨0, _⟩, ⟨1, _⟩ => rfl | ⟨0, _⟩, ⟨2, _⟩ => rfl | ⟨0, _⟩, ⟨3, _⟩ => rfl
  | ⟨1, _⟩, ⟨0, _⟩ => rfl | ⟨1, _⟩, ⟨1, _⟩ => rfl | ⟨1, _⟩, ⟨2, _⟩ => rfl | ⟨1, _⟩, ⟨3, _⟩ => rfl
  | ⟨2, _⟩, ⟨0, _⟩ => rfl | ⟨2, _⟩, ⟨1, _⟩ => rfl | ⟨2, _⟩, ⟨2, _⟩ => rfl | ⟨2, _⟩, ⟨3, _⟩ => rfl
  | ⟨3, _⟩, ⟨0, _⟩ => rfl | ⟨3, _⟩, ⟨1, _⟩ => rfl | ⟨3, _⟩, ⟨2, _⟩ => rfl | ⟨3, _⟩, ⟨3, _⟩ => rfl

/-- `pt4` preserves the trace of any 4×4 matrix. -/
theorem tr4_pt4 (A : Mat4 K) : tr4 (pt4 A) = tr4 A := rfl

/-- Rank-1 Schmidt projector `P(a,b) = |w⟩⟨w|` for `w = a|00⟩ + b|11⟩`. -/
def schmidtProj4 (a b : K) : Mat4 K := fun i j =>
  match i.val, j.val with
  | 0, 0 => a * a
  | 0, 3 => a * b
  | 3, 0 => a * b
  | 3, 3 => b * b
  | _, _ => 0

/-- Partial transpose witness `W(a,b) = (|w⟩⟨w|)^Γ` for `w = a|00⟩ + b|11⟩`. -/
def schmidtW4 (a b : K) : Mat4 K := pt4 (schmidtProj4 a b)

/-- Concrete entry formula for `W(a,b) = P(a,b)^Γ`. -/
theorem schmidtW4_entries (a b : K) :
    schmidtW4 a b 0 0 = a * a ∧
    schmidtW4 a b 3 3 = b * b ∧
    schmidtW4 a b 1 2 = a * b ∧
    schmidtW4 a b 2 1 = a * b ∧
    schmidtW4 a b 0 1 = 0 ∧ schmidtW4 a b 0 2 = 0 ∧ schmidtW4 a b 0 3 = 0 ∧
    schmidtW4 a b 1 0 = 0 ∧ schmidtW4 a b 1 1 = 0 ∧ schmidtW4 a b 1 3 = 0 ∧
    schmidtW4 a b 2 0 = 0 ∧ schmidtW4 a b 2 2 = 0 ∧ schmidtW4 a b 2 3 = 0 ∧
    schmidtW4 a b 3 0 = 0 ∧ schmidtW4 a b 3 1 = 0 ∧ schmidtW4 a b 3 2 = 0 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `W(a,b)` is symmetric. -/
theorem schmidtW4_symm (a b : K) (i j : Fin 4) :
    schmidtW4 a b i j = schmidtW4 a b j i := by
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => rfl | ⟨0, _⟩, ⟨1, _⟩ => rfl | ⟨0, _⟩, ⟨2, _⟩ => rfl | ⟨0, _⟩, ⟨3, _⟩ => rfl
  | ⟨1, _⟩, ⟨0, _⟩ => rfl | ⟨1, _⟩, ⟨1, _⟩ => rfl | ⟨1, _⟩, ⟨2, _⟩ => rfl | ⟨1, _⟩, ⟨3, _⟩ => rfl
  | ⟨2, _⟩, ⟨0, _⟩ => rfl | ⟨2, _⟩, ⟨1, _⟩ => rfl | ⟨2, _⟩, ⟨2, _⟩ => rfl | ⟨2, _⟩, ⟨3, _⟩ => rfl
  | ⟨3, _⟩, ⟨0, _⟩ => rfl | ⟨3, _⟩, ⟨1, _⟩ => rfl | ⟨3, _⟩, ⟨2, _⟩ => rfl | ⟨3, _⟩, ⟨3, _⟩ => rfl

/-- Exact 4×4 trace `Tr(W(a,b)) = 1` when `a² + b² = 1`. -/
theorem schmidtW4_trace {a b : K} (hunit : a * a + b * b = 1) :
    tr4 (schmidtW4 a b) = 1 := by
  change a * a + 0 + 0 + b * b = 1
  rw [add_zero, add_zero]
  exact hunit

/-- Exact 4×4 Hilbert–Schmidt norm `Tr(W(a,b)²) = 1` when `a² + b² = 1`. -/
theorem schmidtW4_hs_norm {a b : K} (hunit : a * a + b * b = 1) :
    tr4 (matMul4 (schmidtW4 a b) (schmidtW4 a b)) = 1 := by
  have h1 : tr4 (matMul4 (schmidtW4 a b) (schmidtW4 a b)) =
      a * a * (a * a) + a * b * (a * b) + a * b * (a * b) + b * b * (b * b) := by
    change ((a * a * (a * a) + 0 * 0 + 0 * 0 + 0 * 0) +
            (0 * 0 + 0 * 0 + a * b * (a * b) + 0 * 0) +
            (0 * 0 + a * b * (a * b) + 0 * 0 + 0 * 0) +
            (0 * 0 + 0 * 0 + 0 * 0 + b * b * (b * b))) = _
    simp only [mul_zero, add_zero, zero_add']
  rw [h1]
  have hsq : (a * a + b * b) * (a * a + b * b) = 1 := by rw [hunit, mul_one]
  have hexp : (a * a + b * b) * (a * a + b * b) =
      a * a * (a * a) + a * b * (a * b) + a * b * (a * b) + b * b * (b * b) := by
    rw [right_distrib, left_distrib, left_distrib]
    have ha : a * a * (b * b) = a * b * (a * b) := by ac_rfl
    have hb : b * b * (a * a) = a * b * (a * b) := by ac_rfl
    rw [ha, hb]; ac_rfl
  rw [← hexp, hsq]

/-- Generalized Horodecki basis vectors `|00⟩, |11⟩, |01⟩ + |10⟩, |01⟩ - |10⟩`. -/
def vec00 : Vec4 K := fun i => if i = 0 then 1 else 0
def vec11 : Vec4 K := fun i => if i = 3 then 1 else 0
def vecPlus : Vec4 K := fun i => if i = 1 ∨ i = 2 then 1 else 0
def vecMinus : Vec4 K := fun i => if i = 1 then 1 else if i = 2 then -(1 : K) else 0

/-- Exact 4×4 eigen-equations for `W(a,b)` on all four Horodecki basis vectors
    with eigenvalues `a², b², ab, -ab`. -/
theorem schmidtW4_eigenbasis (a b : K) :
    (∀ i, matVec4 (schmidtW4 a b) vec00 i = (a * a) * vec00 i) ∧
    (∀ i, matVec4 (schmidtW4 a b) vec11 i = (b * b) * vec11 i) ∧
    (∀ i, matVec4 (schmidtW4 a b) vecPlus i = (a * b) * vecPlus i) ∧
    (∀ i, matVec4 (schmidtW4 a b) vecMinus i = (-(a * b)) * vecMinus i) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i; match i with
    | ⟨0, _⟩ => change a * a * 1 + 0 * 0 + 0 * 0 + 0 * 0 = a * a * 1; simp only [mul_zero, add_zero]
    | ⟨1, _⟩ => change 0 * 1 + 0 * 0 + a * b * 0 + 0 * 0 = a * a * 0; simp only [mul_zero, zero_mul, add_zero]
    | ⟨2, _⟩ => change 0 * 1 + a * b * 0 + 0 * 0 + 0 * 0 = a * a * 0; simp only [mul_zero, zero_mul, add_zero]
    | ⟨3, _⟩ => change 0 * 1 + 0 * 0 + 0 * 0 + b * b * 0 = a * a * 0; simp only [mul_zero, zero_mul, add_zero]
  · intro i; match i with
    | ⟨0, _⟩ => change a * a * 0 + 0 * 0 + 0 * 0 + 0 * 1 = b * b * 0; simp only [mul_zero, zero_mul, add_zero]
    | ⟨1, _⟩ => change 0 * 0 + 0 * 0 + a * b * 0 + 0 * 1 = b * b * 0; simp only [mul_zero, zero_mul, add_zero]
    | ⟨2, _⟩ => change 0 * 0 + a * b * 0 + 0 * 0 + 0 * 1 = b * b * 0; simp only [mul_zero, zero_mul, add_zero]
    | ⟨3, _⟩ => change 0 * 0 + 0 * 0 + 0 * 0 + b * b * 1 = b * b * 1; simp only [mul_zero, add_zero, zero_add']
  · intro i; match i with
    | ⟨0, _⟩ => change a * a * 0 + 0 * 1 + 0 * 1 + 0 * 0 = a * b * 0; simp only [mul_zero, zero_mul, add_zero]
    | ⟨1, _⟩ => change 0 * 0 + 0 * 1 + a * b * 1 + 0 * 0 = a * b * 1; simp only [mul_zero, zero_mul, add_zero, zero_add']
    | ⟨2, _⟩ => change 0 * 0 + a * b * 1 + 0 * 1 + 0 * 0 = a * b * 1; simp only [mul_zero, zero_mul, add_zero, zero_add']
    | ⟨3, _⟩ => change 0 * 0 + 0 * 1 + 0 * 1 + b * b * 0 = a * b * 0; simp only [mul_zero, zero_mul, add_zero]
  · intro i; match i with
    | ⟨0, _⟩ => change a * a * 0 + 0 * 1 + 0 * -(1 : K) + 0 * 0 = -(a * b) * 0; simp only [mul_zero, zero_mul, add_zero]
    | ⟨1, _⟩ => change 0 * 0 + 0 * 1 + a * b * -(1 : K) + 0 * 0 = -(a * b) * 1; simp only [mul_zero, zero_mul, add_zero, zero_add', mul_neg, neg_mul]
    | ⟨2, _⟩ => change 0 * 0 + a * b * 1 + 0 * -(1 : K) + 0 * 0 = -(a * b) * -(1 : K); simp only [mul_zero, zero_mul, add_zero, zero_add', neg_mul_neg]
    | ⟨3, _⟩ => change 0 * 0 + 0 * 1 + 0 * -(1 : K) + b * b * 0 = -(a * b) * 0; simp only [mul_zero, zero_mul, add_zero]

/-- Concrete 4×4 universal witness state `τ(a,b) = (I₄ - W(a,b)) / 3` (`paper.tex` Theorem 3). -/
def witnessTau4 (a b : K) : Mat4 K := fun i j =>
  (id4 i j - schmidtW4 a b i j) / ofNat K 3

/-- `Tr(τ(a,b)) = 1` when `a² + b² = 1`. -/
theorem witnessTau4_trace {a b : K} (hunit : a * a + b * b = 1) :
    tr4 (witnessTau4 a b) = 1 := by
  have h3ne : ofNat K 3 ≠ 0 := ne_of_gt (ofNat_pos (K := K) (n := 3) (by omega))
  change (1 - a * a) / ofNat K 3 + (1 - 0) / ofNat K 3 +
         (1 - 0) / ofNat K 3 + (1 - b * b) / ofNat K 3 = 1
  rw [sub_zero, ← add_div, ← add_div, ← add_div]
  have hnum : (1 - a * a) + 1 + 1 + (1 - b * b) = ofNat K 3 := by
    have h4 : (1 : K) + 1 + 1 + 1 = ofNat K 3 + 1 := by rw [ofNat3_eq]
    have hcalc : (1 - a * a) + 1 + 1 + (1 - b * b) =
        ((1 : K) + 1 + 1 + 1) - (a * a + b * b) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add]; ac_rfl
    rw [hcalc, hunit, h4, add_sub_cancel]
  rw [hnum, div_self h3ne]

/-- Exact 4×4 orthogonality `Tr(τ(a,b) W(a,b)) = 0` when `a² + b² = 1`. -/
theorem witnessTau4_orth_W {a b : K} (hunit : a * a + b * b = 1) :
    tr4 (matMul4 (witnessTau4 a b) (schmidtW4 a b)) = 0 := by
  have htr : tr4 (matMul4 (witnessTau4 a b) (schmidtW4 a b)) =
      ((1 - a * a) * (a * a) + -(a * b) * (a * b) + -(a * b) * (a * b) +
       (1 - b * b) * (b * b)) / ofNat K 3 := by
    change (((1 - a * a) / ofNat K 3 * (a * a) + (0 - 0) / ofNat K 3 * 0 +
             (0 - 0) / ofNat K 3 * 0 + (0 - 0) / ofNat K 3 * 0) +
            ((0 - 0) / ofNat K 3 * 0 + (1 - 0) / ofNat K 3 * 0 +
             (0 - a * b) / ofNat K 3 * (a * b) + (0 - 0) / ofNat K 3 * 0) +
            ((0 - 0) / ofNat K 3 * 0 + (0 - a * b) / ofNat K 3 * (a * b) +
             (1 - 0) / ofNat K 3 * 0 + (0 - 0) / ofNat K 3 * 0) +
            ((0 - 0) / ofNat K 3 * 0 + (0 - 0) / ofNat K 3 * 0 +
             (0 - 0) / ofNat K 3 * 0 + (1 - b * b) / ofNat K 3 * (b * b))) = _
    simp only [mul_zero, add_zero, zero_add', zero_sub, div_mul_eq_mul_div, ← add_div]
  rw [htr]
  have hnum : (1 - a * a) * (a * a) + -(a * b) * (a * b) + -(a * b) * (a * b) +
      (1 - b * b) * (b * b) = 0 := by
    have h1 : (1 - a * a) * (a * a) = a * a - a * a * (a * a) := by rw [sub_mul, one_mul']
    have h2 : (1 - b * b) * (b * b) = b * b - b * b * (b * b) := by rw [sub_mul, one_mul']
    have h3 : (a * a + b * b) * (a * a + b * b) =
        a * a * (a * a) + a * b * (a * b) + a * b * (a * b) + b * b * (b * b) := by
      rw [right_distrib, left_distrib, left_distrib]
      have ha : a * a * (b * b) = a * b * (a * b) := by ac_rfl
      have hb : b * b * (a * a) = a * b * (a * b) := by ac_rfl
      rw [ha, hb]; ac_rfl
    rw [h1, h2, sub_eq_add_neg, sub_eq_add_neg, neg_mul]
    have hgroup : a * a + -(a * a * (a * a)) + -(a * b * (a * b)) + -(a * b * (a * b)) +
        (b * b + -(b * b * (b * b))) =
        (a * a + b * b) + -(a * a * (a * a) + a * b * (a * b) + a * b * (a * b) + b * b * (b * b)) := by
      rw [neg_add, neg_add, neg_add]; ac_rfl
    rw [hgroup, ← h3, hunit, mul_one, add_neg_cancel']
  rw [hnum, zero_div]

/-- Exact partial transpose `τ(a,b)^Γ = (I₄ - P(a,b)) / 3`. -/
theorem witnessTau4_pt_eq (a b : K) (i j : Fin 4) :
    pt4 (witnessTau4 a b) i j = (id4 i j - schmidtProj4 a b i j) / ofNat K 3 := by
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => rfl | ⟨0, _⟩, ⟨1, _⟩ => rfl | ⟨0, _⟩, ⟨2, _⟩ => rfl | ⟨0, _⟩, ⟨3, _⟩ => rfl
  | ⟨1, _⟩, ⟨0, _⟩ => rfl | ⟨1, _⟩, ⟨1, _⟩ => rfl | ⟨1, _⟩, ⟨2, _⟩ => rfl | ⟨1, _⟩, ⟨3, _⟩ => rfl
  | ⟨2, _⟩, ⟨0, _⟩ => rfl | ⟨2, _⟩, ⟨1, _⟩ => rfl | ⟨2, _⟩, ⟨2, _⟩ => rfl | ⟨2, _⟩, ⟨3, _⟩ => rfl
  | ⟨3, _⟩, ⟨0, _⟩ => rfl | ⟨3, _⟩, ⟨1, _⟩ => rfl | ⟨3, _⟩, ⟨2, _⟩ => rfl | ⟨3, _⟩, ⟨3, _⟩ => rfl

/-- Exact sum-of-squares positive semidefiniteness of `τ(a,b)`:
    `∀ v ∈ K⁴, 0 ≤ vᵀ τ(a,b) v` whenever `a² + b² = 1`. -/
theorem witnessTau4_psd {a b : K} (hunit : a * a + b * b = 1) (v : Vec4 K) :
    (0 : K) ≤ quad4 (witnessTau4 a b) v := by
  have h3pos : (0 : K) < ofNat K 3 := ofNat_pos (K := K) (n := 3) (by omega)
  have h1a : 1 - a * a = b * b := by
    have h := congrArg (fun x => x - a * a) hunit
    rw [add_comm (a * a) (b * b), add_sub_cancel] at h
    exact h.symm
  have h1b : 1 - b * b = a * a := by
    have h := congrArg (fun x => x - b * b) hunit
    rw [add_sub_cancel] at h
    exact h.symm
  have hq0 : quad4 (witnessTau4 a b) v =
      (v 0 * ((1 - a * a) * v 0) +
       v 1 * (1 * v 1 + -(a * b) * v 2) +
       v 2 * (-(a * b) * v 1 + 1 * v 2) +
       v 3 * ((1 - b * b) * v 3)) / ofNat K 3 := by
    change v 0 * ((1 - a * a) / ofNat K 3 * v 0 + (0 - 0) / ofNat K 3 * v 1 +
                  (0 - 0) / ofNat K 3 * v 2 + (0 - 0) / ofNat K 3 * v 3) +
           v 1 * ((0 - 0) / ofNat K 3 * v 0 + (1 - 0) / ofNat K 3 * v 1 +
                  (0 - a * b) / ofNat K 3 * v 2 + (0 - 0) / ofNat K 3 * v 3) +
           v 2 * ((0 - 0) / ofNat K 3 * v 0 + (0 - a * b) / ofNat K 3 * v 1 +
                  (1 - 0) / ofNat K 3 * v 2 + (0 - 0) / ofNat K 3 * v 3) +
           v 3 * ((0 - 0) / ofNat K 3 * v 0 + (0 - 0) / ofNat K 3 * v 1 +
                  (0 - 0) / ofNat K 3 * v 2 + (1 - b * b) / ofNat K 3 * v 3) = _
    simp only [sub_self, zero_div, zero_mul, add_zero, zero_add', sub_zero, zero_sub,
               div_mul_eq_mul_div, ← add_div, mul_div_assoc]
  rw [hq0, h1a, h1b]
  have hnum : v 0 * (b * b * v 0) + v 1 * (1 * v 1 + -(a * b) * v 2) +
      v 2 * (-(a * b) * v 1 + 1 * v 2) + v 3 * (a * a * v 3) =
      (b * v 0) * (b * v 0) + (a * v 3) * (a * v 3) +
      (a * v 1 - b * v 2) * (a * v 1 - b * v 2) +
      (b * v 1) * (b * v 1) + (a * v 2) * (a * v 2) := by
    have h0 : v 0 * (b * b * v 0) = (b * v 0) * (b * v 0) := by ac_rfl
    have h3 : v 3 * (a * a * v 3) = (a * v 3) * (a * v 3) := by ac_rfl
    have hmid : v 1 * (1 * v 1 + -(a * b) * v 2) + v 2 * (-(a * b) * v 1 + 1 * v 2) =
        (a * v 1 - b * v 2) * (a * v 1 - b * v 2) + (b * v 1) * (b * v 1) + (a * v 2) * (a * v 2) := by
      have hsq : (a * v 1 - b * v 2) * (a * v 1 - b * v 2) =
          a * a * (v 1 * v 1) + -(a * b * (v 1 * v 2)) + -(a * b * (v 1 * v 2)) + b * b * (v 2 * v 2) := by
        rw [sub_mul, mul_sub, mul_sub, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]
        have t1 : a * v 1 * (a * v 1) = a * a * (v 1 * v 1) := by ac_rfl
        have t2 : a * v 1 * (b * v 2) = a * b * (v 1 * v 2) := by ac_rfl
        have t3 : b * v 2 * (a * v 1) = a * b * (v 1 * v 2) := by ac_rfl
        have t4 : b * v 2 * (b * v 2) = b * b * (v 2 * v 2) := by ac_rfl
        rw [t1, t2, t3, t4]; ac_rfl
      have hbv1 : (b * v 1) * (b * v 1) = b * b * (v 1 * v 1) := by ac_rfl
      have hav2 : (a * v 2) * (a * v 2) = a * a * (v 2 * v 2) := by ac_rfl
      rw [hsq, hbv1, hav2]
      have hlhs : v 1 * (1 * v 1 + -(a * b) * v 2) + v 2 * (-(a * b) * v 1 + 1 * v 2) =
          (a * a + b * b) * (v 1 * v 1) + (a * a + b * b) * (v 2 * v 2) +
          -(a * b * (v 1 * v 2)) + -(a * b * (v 1 * v 2)) := by
        rw [hunit, one_mul', one_mul', one_mul', one_mul', left_distrib, left_distrib,
            neg_mul, neg_mul, mul_neg, mul_neg]
        have s1 : v 1 * (a * b * v 2) = a * b * (v 1 * v 2) := by ac_rfl
        have s2 : v 2 * (a * b * v 1) = a * b * (v 1 * v 2) := by ac_rfl
        rw [s1, s2]; ac_rfl
      rw [hlhs, right_distrib, right_distrib]; ac_rfl
    rw [h0, h3]
    calc (b * v 0) * (b * v 0) + v 1 * (1 * v 1 + -(a * b) * v 2) +
           v 2 * (-(a * b) * v 1 + 1 * v 2) + (a * v 3) * (a * v 3)
        = (b * v 0) * (b * v 0) + (a * v 3) * (a * v 3) +
          (v 1 * (1 * v 1 + -(a * b) * v 2) + v 2 * (-(a * b) * v 1 + 1 * v 2)) := by ac_rfl
      _ = (b * v 0) * (b * v 0) + (a * v 3) * (a * v 3) +
          ((a * v 1 - b * v 2) * (a * v 1 - b * v 2) + (b * v 1) * (b * v 1) + (a * v 2) * (a * v 2)) := by
            rw [hmid]
      _ = _ := by ac_rfl
  rw [hnum]
  exact div_nonneg
    (add_nonneg' (add_nonneg' (add_nonneg' (add_nonneg' (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
      (sq_nonneg _)) (sq_nonneg _)) h3pos

/-- Exact sum-of-squares PPT property of `τ(a,b)`:
    `∀ v ∈ K⁴, 0 ≤ vᵀ τ(a,b)^Γ v` whenever `a² + b² = 1`. -/
theorem witnessTau4_ppt {a b : K} (hunit : a * a + b * b = 1) (v : Vec4 K) :
    (0 : K) ≤ quad4 (pt4 (witnessTau4 a b)) v := by
  have h3pos : (0 : K) < ofNat K 3 := ofNat_pos (K := K) (n := 3) (by omega)
  have h1a : 1 - a * a = b * b := by
    have h := congrArg (fun x => x - a * a) hunit
    rw [add_comm (a * a) (b * b), add_sub_cancel] at h
    exact h.symm
  have h1b : 1 - b * b = a * a := by
    have h := congrArg (fun x => x - b * b) hunit
    rw [add_sub_cancel] at h
    exact h.symm
  have hq0 : quad4 (pt4 (witnessTau4 a b)) v =
      (v 0 * ((1 - a * a) * v 0 + -(a * b) * v 3) +
       v 1 * (1 * v 1) + v 2 * (1 * v 2) +
       v 3 * (-(a * b) * v 0 + (1 - b * b) * v 3)) / ofNat K 3 := by
    change v 0 * ((1 - a * a) / ofNat K 3 * v 0 + (0 - 0) / ofNat K 3 * v 1 +
                  (0 - 0) / ofNat K 3 * v 2 + (0 - a * b) / ofNat K 3 * v 3) +
           v 1 * ((0 - 0) / ofNat K 3 * v 0 + (1 - 0) / ofNat K 3 * v 1 +
                  (0 - 0) / ofNat K 3 * v 2 + (0 - 0) / ofNat K 3 * v 3) +
           v 2 * ((0 - 0) / ofNat K 3 * v 0 + (0 - 0) / ofNat K 3 * v 1 +
                  (1 - 0) / ofNat K 3 * v 2 + (0 - 0) / ofNat K 3 * v 3) +
           v 3 * ((0 - a * b) / ofNat K 3 * v 0 + (0 - 0) / ofNat K 3 * v 1 +
                  (0 - 0) / ofNat K 3 * v 2 + (1 - b * b) / ofNat K 3 * v 3) = _
    simp only [sub_self, zero_div, zero_mul, add_zero, zero_add', sub_zero, zero_sub,
               div_mul_eq_mul_div, ← add_div, mul_div_assoc]
  rw [hq0, h1a, h1b]
  have hnum : v 0 * (b * b * v 0 + -(a * b) * v 3) + v 1 * (1 * v 1) + v 2 * (1 * v 2) +
      v 3 * (-(a * b) * v 0 + a * a * v 3) =
      (b * v 0 - a * v 3) * (b * v 0 - a * v 3) + v 1 * v 1 + v 2 * v 2 := by
    have hsq : (b * v 0 - a * v 3) * (b * v 0 - a * v 3) =
        b * b * (v 0 * v 0) + -(a * b * (v 0 * v 3)) + -(a * b * (v 0 * v 3)) + a * a * (v 3 * v 3) := by
      rw [sub_mul, mul_sub, mul_sub, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]
      have t1 : b * v 0 * (b * v 0) = b * b * (v 0 * v 0) := by ac_rfl
      have t2 : b * v 0 * (a * v 3) = a * b * (v 0 * v 3) := by ac_rfl
      have t3 : a * v 3 * (b * v 0) = a * b * (v 0 * v 3) := by ac_rfl
      have t4 : a * v 3 * (a * v 3) = a * a * (v 3 * v 3) := by ac_rfl
      rw [t1, t2, t3, t4]; ac_rfl
    rw [hsq, one_mul', one_mul', left_distrib, left_distrib, neg_mul, neg_mul, mul_neg, mul_neg]
    have u1 : v 0 * (b * b * v 0) = b * b * (v 0 * v 0) := by ac_rfl
    have u2 : v 0 * (a * b * v 3) = a * b * (v 0 * v 3) := by ac_rfl
    have u3 : v 3 * (a * b * v 0) = a * b * (v 0 * v 3) := by ac_rfl
    have u4 : v 3 * (a * a * v 3) = a * a * (v 3 * v 3) := by ac_rfl
    rw [u1, u2, u3, u4]; ac_rfl
  rw [hnum]
  exact div_nonneg (add_nonneg' (add_nonneg' (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)) h3pos

/-- Concrete 4×4 commuting-locus diagonalization (`paper.tex` Theorem 2):
    if a symmetric 4×4 matrix `A` commutes with `W(a,b)` and `0 < a, 0 < b, a ≠ b`,
    then `A` is strictly diagonal in the generalized Horodecki basis:
    all entries outside `{(0,0), (3,3), (1,1), (2,2), (1,2), (2,1)}` vanish and `A 1 1 = A 2 2`. -/
theorem comm4_schmidtW4_unequal_diag {A : Mat4 K} {a b : K}
    (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b)
    (hSymm : ∀ i j, A i j = A j i)
    (hComm : ∀ i j, matMul4 A (schmidtW4 a b) i j = matMul4 (schmidtW4 a b) A i j) :
    A 0 1 = 0 ∧ A 0 2 = 0 ∧ A 0 3 = 0 ∧ A 1 3 = 0 ∧ A 2 3 = 0 ∧ A 1 1 = A 2 2 := by
  have ha_ne : a ≠ 0 := ne_of_gt ha
  have hb_ne : b ≠ 0 := ne_of_gt hb
  have hab_ne : a * b ≠ 0 := mul_ne_zero ha_ne hb_ne
  have hsub_ne : a - b ≠ 0 := fun h => hne (sub_eq_zero_iff.mp h)
  have hadd_pos : 0 < a + b := add_pos' ha hb
  have hadd_ne : a + b ≠ 0 := ne_of_gt hadd_pos
  have h2_ne : (1 : K) + 1 ≠ 0 := ne_of_gt (add_pos' zero_lt_one zero_lt_one)
  have hsq_ne : a * a - b * b ≠ 0 := by
    have hfac : a * a - b * b = (a - b) * (a + b) := by
      rw [sub_mul, left_distrib, left_distrib, sub_eq_add_neg, sub_eq_add_neg, neg_add]
      have hba : b * a = a * b := mul_comm b a
      rw [hba]
      calc a * a + -(b * b) = a * a + (a * b + -(a * b)) + -(b * b) := by rw [add_neg_cancel', add_zero]
        _ = a * a + a * b + (-(a * b) + -(b * b)) := by ac_rfl
    rw [hfac]
    exact mul_ne_zero hsub_ne hadd_ne
  -- (0,3) entry: A 0 3 * (b*b) = (a*a) * A 0 3
  have h03 : A 0 3 = 0 := by
    have h : A 0 0 * 0 + A 0 1 * 0 + A 0 2 * 0 + A 0 3 * (b * b) =
             a * a * A 0 3 + 0 * A 1 3 + 0 * A 2 3 + 0 * A 3 3 := hComm 0 3
    simp only [mul_zero, zero_mul, add_zero, zero_add'] at h
    have hzero : (a * a - b * b) * A 0 3 = 0 := by
      rw [sub_mul, sub_eq_zero_iff]
      have hr : b * b * A 0 3 = A 0 3 * (b * b) := mul_comm ..
      rw [hr]; exact h.symm
    rcases mul_eq_zero_iff.mp hzero with hbad | hres
    · exact absurd hbad hsq_ne
    · exact hres
  -- (0,1) and (0,2): A 0 2 * (a*b) = (a*a) * A 0 1 and A 0 1 * (a*b) = (a*a) * A 0 2
  have h01_eq : A 0 2 * (a * b) = (a * a) * A 0 1 := by
    have h : A 0 0 * 0 + A 0 1 * 0 + A 0 2 * (a * b) + A 0 3 * 0 =
             a * a * A 0 1 + 0 * A 1 1 + 0 * A 2 1 + 0 * A 3 1 := hComm 0 1
    simp only [mul_zero, zero_mul, add_zero, zero_add'] at h
    exact h
  have h02_eq : A 0 1 * (a * b) = (a * a) * A 0 2 := by
    have h : A 0 0 * 0 + A 0 1 * (a * b) + A 0 2 * 0 + A 0 3 * 0 =
             a * a * A 0 2 + 0 * A 1 2 + 0 * A 2 2 + 0 * A 3 2 := hComm 0 2
    simp only [mul_zero, zero_mul, add_zero, zero_add'] at h
    exact h
  have h01_02 : A 0 1 = 0 ∧ A 0 2 = 0 := by
    have hsum : (a * (a - b)) * (A 0 1 + A 0 2) = 0 := by
      have hadd : A 0 2 * (a * b) + A 0 1 * (a * b) = (a * a) * A 0 1 + (a * a) * A 0 2 := by
        rw [h01_eq, h02_eq]
      have h1 : (a * a) * A 0 1 + (a * a) * A 0 2 = (a * a) * (A 0 1 + A 0 2) := (left_distrib ..).symm
      have h2 : A 0 2 * (a * b) + A 0 1 * (a * b) = (a * b) * (A 0 1 + A 0 2) := by
        rw [← right_distrib, mul_comm, add_comm]
      rw [h1, h2] at hadd
      have hdiff : (a * a - a * b) * (A 0 1 + A 0 2) = 0 := by
        rw [sub_mul, sub_eq_zero_iff]; exact hadd.symm
      rwa [← mul_sub] at hdiff
    have hsum0 : A 0 1 + A 0 2 = 0 := by
      rcases mul_eq_zero_iff.mp hsum with hbad | hres
      · exact absurd hbad (mul_ne_zero ha_ne hsub_ne)
      · exact hres
    have hdiff_eq : (a * (a + b)) * (A 0 1 - A 0 2) = 0 := by
      have hsub : A 0 2 * (a * b) - A 0 1 * (a * b) = (a * a) * A 0 1 - (a * a) * A 0 2 := by
        rw [h01_eq, h02_eq]
      have h1 : (a * a) * A 0 1 - (a * a) * A 0 2 = (a * a) * (A 0 1 - A 0 2) := (mul_sub ..).symm
      have h2 : A 0 2 * (a * b) - A 0 1 * (a * b) = -((a * b) * (A 0 1 - A 0 2)) := by
        rw [mul_sub, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]
        have t1 : A 0 2 * (a * b) = a * b * A 0 2 := mul_comm ..
        have t2 : A 0 1 * (a * b) = a * b * A 0 1 := mul_comm ..
        rw [t1, t2]; ac_rfl
      rw [h1, h2] at hsub
      have hzero : (a * a) * (A 0 1 - A 0 2) + (a * b) * (A 0 1 - A 0 2) = 0 := by
        rw [← hsub, neg_add_cancel]
      rw [← right_distrib, ← left_distrib] at hzero
      exact hzero
    have hdiff0 : A 0 1 - A 0 2 = 0 := by
      rcases mul_eq_zero_iff.mp hdiff_eq with hbad | hres
      · exact absurd hbad (mul_ne_zero ha_ne hadd_ne)
      · exact hres
    have heq : A 0 1 = A 0 2 := sub_eq_zero_iff.mp hdiff0
    rw [heq] at hsum0
    have h2mul : ((1 : K) + 1) * A 0 2 = 0 := by
      rw [right_distrib, one_mul']; exact hsum0
    have h02 : A 0 2 = 0 := by
      rcases mul_eq_zero_iff.mp h2mul with hbad | hres
      · exact absurd hbad h2_ne
      · exact hres
    exact ⟨by rw [heq, h02], h02⟩
  -- (3,1) and (3,2) -> (1,3) and (2,3) by symmetry
  have h31_eq : A 3 2 * (a * b) = (b * b) * A 3 1 := by
    have h : A 3 0 * 0 + A 3 1 * 0 + A 3 2 * (a * b) + A 3 3 * 0 =
             0 * A 0 1 + 0 * A 1 1 + 0 * A 2 1 + b * b * A 3 1 := hComm 3 1
    simp only [mul_zero, zero_mul, add_zero, zero_add'] at h
    exact h
  have h32_eq : A 3 1 * (a * b) = (b * b) * A 3 2 := by
    have h : A 3 0 * 0 + A 3 1 * (a * b) + A 3 2 * 0 + A 3 3 * 0 =
             0 * A 0 2 + 0 * A 1 2 + 0 * A 2 2 + b * b * A 3 2 := hComm 3 2
    simp only [mul_zero, zero_mul, add_zero, zero_add'] at h
    exact h
  have h31_32 : A 3 1 = 0 ∧ A 3 2 = 0 := by
    have hbsub_ne : b - a ≠ 0 := fun h => hne (sub_eq_zero_iff.mp h).symm
    have hsum : (b * (b - a)) * (A 3 1 + A 3 2) = 0 := by
      have hadd : A 3 2 * (a * b) + A 3 1 * (a * b) = (b * b) * A 3 1 + (b * b) * A 3 2 := by
        rw [h31_eq, h32_eq]
      have h1 : (b * b) * A 3 1 + (b * b) * A 3 2 = (b * b) * (A 3 1 + A 3 2) := (left_distrib ..).symm
      have h2 : A 3 2 * (a * b) + A 3 1 * (a * b) = (b * a) * (A 3 1 + A 3 2) := by
        rw [← right_distrib, mul_comm a b, mul_comm, add_comm]
      rw [h1, h2] at hadd
      have hdiff : (b * b - b * a) * (A 3 1 + A 3 2) = 0 := by
        rw [sub_mul, sub_eq_zero_iff]; exact hadd.symm
      rwa [← mul_sub] at hdiff
    have hsum0 : A 3 1 + A 3 2 = 0 := by
      rcases mul_eq_zero_iff.mp hsum with hbad | hres
      · exact absurd hbad (mul_ne_zero hb_ne hbsub_ne)
      · exact hres
    have hdiff_eq : (b * (b + a)) * (A 3 1 - A 3 2) = 0 := by
      have hsub : A 3 2 * (a * b) - A 3 1 * (a * b) = (b * b) * A 3 1 - (b * b) * A 3 2 := by
        rw [h31_eq, h32_eq]
      have h1 : (b * b) * A 3 1 - (b * b) * A 3 2 = (b * b) * (A 3 1 - A 3 2) := (mul_sub ..).symm
      have h2 : A 3 2 * (a * b) - A 3 1 * (a * b) = -((b * a) * (A 3 1 - A 3 2)) := by
        rw [mul_sub, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]
        have t1 : A 3 2 * (a * b) = b * a * A 3 2 := by ac_rfl
        have t2 : A 3 1 * (a * b) = b * a * A 3 1 := by ac_rfl
        rw [t1, t2]; ac_rfl
      rw [h1, h2] at hsub
      have hzero : (b * b) * (A 3 1 - A 3 2) + (b * a) * (A 3 1 - A 3 2) = 0 := by
        rw [← hsub, neg_add_cancel]
      rw [← right_distrib, ← left_distrib] at hzero
      exact hzero
    have hdiff0 : A 3 1 - A 3 2 = 0 := by
      rcases mul_eq_zero_iff.mp hdiff_eq with hbad | hres
      · exact absurd hbad (mul_ne_zero hb_ne (by rw [add_comm]; exact hadd_ne))
      · exact hres
    have heq : A 3 1 = A 3 2 := sub_eq_zero_iff.mp hdiff0
    rw [heq] at hsum0
    have h2mul : ((1 : K) + 1) * A 3 2 = 0 := by
      rw [right_distrib, one_mul']; exact hsum0
    have h32 : A 3 2 = 0 := by
      rcases mul_eq_zero_iff.mp h2mul with hbad | hres
      · exact absurd hbad h2_ne
      · exact hres
    exact ⟨by rw [heq, h32], h32⟩
  -- (1,2) entry: A 1 1 * (a*b) = (a*b) * A 2 2
  have h11_22 : A 1 1 = A 2 2 := by
    have h : A 1 0 * 0 + A 1 1 * (a * b) + A 1 2 * 0 + A 1 3 * 0 =
             0 * A 0 2 + 0 * A 1 2 + a * b * A 2 2 + 0 * A 3 2 := hComm 1 2
    simp only [mul_zero, zero_mul, add_zero, zero_add'] at h
    have hzero : (a * b) * (A 1 1 - A 2 2) = 0 := by
      rw [mul_sub, sub_eq_zero_iff, mul_comm (a * b) (A 1 1)]
      exact h
    rcases mul_eq_zero_iff.mp hzero with hbad | hres
    · exact absurd hbad hab_ne
    · exact sub_eq_zero_iff.mp hres
  exact ⟨h01_02.1, h01_02.2, h03, by rw [hSymm 1 3]; exact h31_32.1,
         by rw [hSymm 2 3]; exact h31_32.2, h11_22⟩

end ConcreteTwoQubit4x4

/-! ## Section 2: KKT Saddle-Matrix Nonsingularity & Obstruction Non-Commutation -/

section KKTSaddleAndObstruction

variable {K : Type} [OrderedField K]

/-- Finite-dimensional KKT saddle-matrix nonsingularity (`paper.tex` Theorem 4):
    if `H` is strictly positive definite (`H 0 = 0` and `⟨x, H x⟩ > 0` for all `x ≠ 0`)
    and `g ≠ 0`, then the bordered KKT linear system `H x + c g = 0, ⟨g, x⟩ = 0`
    admits only the trivial solution `x = 0, c = 0`. -/
theorem kkt_saddle_nonsingular {n : Nat}
    (H : (Fin n → K) → (Fin n → K)) (g x : Fin n → K) (c : K)
    (hH0 : ∀ i, H (fun _ => 0) i = 0)
    (hPD : ∀ v : Fin n → K, (∃ i, v i ≠ 0) → 0 < fsum n (fun i => v i * H v i))
    (hg : ∃ i, g i ≠ 0)
    (hStat : ∀ i, H x i + c * g i = 0)
    (hConstr : fsum n (fun i => g i * x i) = 0) :
    (∀ i, x i = 0) ∧ c = 0 := by
  have hx0 : ∀ i, x i = 0 := by
    intro i
    exact Classical.byContradiction (fun hxi => by
      have hpos : (0 : K) < fsum n (fun k => x k * H x k) := hPD x ⟨i, hxi⟩
      have hzero : fsum n (fun k => x k * H x k) + c * fsum n (fun k => g k * x k) = 0 := by
        rw [← fsum_mul_left, ← fsum_add]
        have hterm : ∀ k : Fin n, x k * H x k + c * (g k * x k) = 0 := by
          intro k
          have hk : x k * (H x k + c * g k) = 0 := by rw [hStat k, mul_zero]
          rw [left_distrib] at hk
          have hre : x k * (c * g k) = c * (g k * x k) := by ac_rfl
          rwa [hre] at hk
        rw [fsum_congr hterm, fsum_zero]
      rw [hConstr, mul_zero, add_zero] at hzero
      rw [hzero] at hpos
      exact lt_irrefl 0 hpos)
  have hxeq : x = fun _ => 0 := funext hx0
  have hc0 : c = 0 := by
    rcases hg with ⟨i, hgi⟩
    have hi := hStat i
    rw [hxeq, hH0 i, zero_add'] at hi
    rcases mul_eq_zero_iff.mp hi with hc | hbad
    · exact hc
    · exact absurd hbad hgi
  exact ⟨hx0, hc0⟩

/-- Concrete 2×2 outer-block non-commutation for `paper.tex` Theorem 4:
    the `(0,1)` entry of `[B, diag(u, v)]` for symmetric `B = [[α, β], [β, δ]]`
    equals `β * (v - u)`, which is nonzero whenever `β ≠ 0` and `u ≠ v`. -/
theorem outer_block_commutator_ne_zero {β u v : K}
    (hβ : β ≠ 0) (huv : u ≠ v) :
    β * v - u * β ≠ 0 := by
  have hfac : β * v - u * β = β * (v - u) := by
    rw [mul_sub, mul_comm u β]
  rw [hfac]
  exact mul_ne_zero hβ (fun h => huv (sub_eq_zero_iff.mp h).symm)

end KKTSaddleAndObstruction

/-! ## Section 3: Concrete 3×3 Complex Symmetric-Subspace & Real-Inversion Bridge (`all-ranks.tex` §2) -/

section Rank3ComplexBridge

variable {K : Type} [OrderedField K]

namespace C

theorem add_comm (z w : C K) : add z w = add w z := by
  apply ext <;> exact OrderedField.add_comm ..

theorem add_assoc (a b c : C K) : add (add a b) c = add a (add b c) := by
  apply ext <;> exact OrderedField.add_assoc ..

theorem left_distrib (a b c : C K) : mul a (add b c) = add (mul a b) (mul a c) := by
  apply ext
  · simp only [mul, add]
    rw [OrderedField.left_distrib, OrderedField.left_distrib, sub_eq_add_neg,
        sub_eq_add_neg, sub_eq_add_neg, neg_add]
    ac_rfl
  · simp only [mul, add]
    rw [OrderedField.left_distrib, OrderedField.left_distrib]
    ac_rfl

theorem right_distrib (a b c : C K) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem mul_assoc (a b c : C K) : mul (mul a b) c = mul a (mul b c) := by
  apply ext
  · simp only [mul]
    rw [sub_mul, OrderedField.right_distrib, OrderedField.left_distrib, mul_sub]
    simp only [sub_eq_add_neg, neg_add]
    have t1 : a.re * b.re * c.re = a.re * (b.re * c.re) := OrderedField.mul_assoc ..
    have t2 : a.im * b.im * c.re = a.im * (b.im * c.re) := OrderedField.mul_assoc ..
    have t3 : a.re * b.im * c.im = a.re * (b.im * c.im) := OrderedField.mul_assoc ..
    have t4 : a.im * b.re * c.im = a.im * (b.re * c.im) := OrderedField.mul_assoc ..
    rw [t1, t2, t3, t4]; ac_rfl
  · simp only [mul]
    rw [sub_mul, OrderedField.right_distrib, OrderedField.left_distrib, mul_sub]
    simp only [sub_eq_add_neg]
    have t1 : a.re * b.re * c.im = a.re * (b.re * c.im) := OrderedField.mul_assoc ..
    have t2 : a.im * b.im * c.im = a.im * (b.im * c.im) := OrderedField.mul_assoc ..
    have t3 : a.re * b.im * c.re = a.re * (b.im * c.re) := OrderedField.mul_assoc ..
    have t4 : a.im * b.re * c.re = a.im * (b.re * c.re) := OrderedField.mul_assoc ..
    rw [t1, t2, t3, t4]; ac_rfl

theorem conj_add (z w : C K) : conj (add z w) = add (conj z) (conj w) := by
  apply ext
  · rfl
  · exact neg_add z.im w.im

theorem conj_mul (z w : C K) : conj (mul z w) = mul (conj z) (conj w) := by
  apply ext
  · simp only [conj, mul, neg_mul_neg]
  · simp only [conj, mul, neg_add, mul_neg, neg_mul]

end C

/-- 3×3 complex identity matrix. -/
def id3C : Mat3C K := fun i j =>
  match i.val, j.val with
  | 0, 0 | 1, 1 | 2, 2 => C.one
  | _, _ => C.zero

/-- Real scalar multiplication of a 3×3 complex matrix. -/
def scale3C (c : K) (A : Mat3C K) : Mat3C K := fun i j => C.mul (C.ofK c) (A i j)

theorem mul3C_assoc (A B D : Mat3C K) :
    mul3C (mul3C A B) D = mul3C A (mul3C B D) := by
  funext i j
  simp only [mul3C, C.right_distrib, C.left_distrib, C.mul_assoc]
  apply C.ext
  · simp only [C.add]; ac_rfl
  · simp only [C.add]; ac_rfl

theorem mul3C_id3C (A : Mat3C K) : mul3C A id3C = A := by
  funext i j
  match j with
  | ⟨0, _⟩ =>
      change C.add (C.add (C.mul (A i 0) C.one) (C.mul (A i 1) C.zero)) (C.mul (A i 2) C.zero) = A i 0
      rw [C.mul_one, C.mul_zero, C.mul_zero, C.add_zero, C.add_zero]
  | ⟨1, _⟩ =>
      change C.add (C.add (C.mul (A i 0) C.zero) (C.mul (A i 1) C.one)) (C.mul (A i 2) C.zero) = A i 1
      rw [C.mul_zero, C.mul_one, C.mul_zero, C.zero_add, C.add_zero]
  | ⟨2, _⟩ =>
      change C.add (C.add (C.mul (A i 0) C.zero) (C.mul (A i 1) C.zero)) (C.mul (A i 2) C.one) = A i 2
      rw [C.mul_zero, C.mul_zero, C.mul_one, C.add_zero, C.zero_add]

theorem id3C_mul3C (A : Mat3C K) : mul3C id3C A = A := by
  funext i j
  match i with
  | ⟨0, _⟩ =>
      change C.add (C.add (C.mul C.one (A 0 j)) (C.mul C.zero (A 1 j))) (C.mul C.zero (A 2 j)) = A 0 j
      rw [C.one_mul, C.zero_mul, C.zero_mul, C.add_zero, C.add_zero]
  | ⟨1, _⟩ =>
      change C.add (C.add (C.mul C.zero (A 0 j)) (C.mul C.one (A 1 j))) (C.mul C.zero (A 2 j)) = A 1 j
      rw [C.zero_mul, C.one_mul, C.zero_mul, C.zero_add, C.add_zero]
  | ⟨2, _⟩ =>
      change C.add (C.add (C.mul C.zero (A 0 j)) (C.mul C.zero (A 1 j))) (C.mul C.one (A 2 j)) = A 2 j
      rw [C.zero_mul, C.zero_mul, C.one_mul, C.add_zero, C.zero_add]

theorem dag3C_id3C : dag3C (id3C (K := K)) = id3C := by
  funext i j
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => simp only [dag3C, id3C, C.conj, C.one, neg_zero]
  | ⟨0, _⟩, ⟨1, _⟩ => simp only [dag3C, id3C, C.conj, C.zero, neg_zero]
  | ⟨0, _⟩, ⟨2, _⟩ => simp only [dag3C, id3C, C.conj, C.zero, neg_zero]
  | ⟨1, _⟩, ⟨0, _⟩ => simp only [dag3C, id3C, C.conj, C.zero, neg_zero]
  | ⟨1, _⟩, ⟨1, _⟩ => simp only [dag3C, id3C, C.conj, C.one, neg_zero]
  | ⟨1, _⟩, ⟨2, _⟩ => simp only [dag3C, id3C, C.conj, C.zero, neg_zero]
  | ⟨2, _⟩, ⟨0, _⟩ => simp only [dag3C, id3C, C.conj, C.zero, neg_zero]
  | ⟨2, _⟩, ⟨1, _⟩ => simp only [dag3C, id3C, C.conj, C.zero, neg_zero]
  | ⟨2, _⟩, ⟨2, _⟩ => simp only [dag3C, id3C, C.conj, C.one, neg_zero]

theorem dag3C_mul3C (A B : Mat3C K) :
    dag3C (mul3C A B) = mul3C (dag3C B) (dag3C A) := by
  funext i j
  simp only [dag3C, mul3C, C.conj_add, C.conj_mul]
  rw [C.mul_comm (C.conj (A j 0)), C.mul_comm (C.conj (A j 1)), C.mul_comm (C.conj (A j 2))]

theorem conj3C_mul3C (A B : Mat3C K) :
    conj3C (mul3C A B) = mul3C (conj3C A) (conj3C B) := by
  funext i j
  simp only [conj3C, mul3C, C.conj_add, C.conj_mul]

theorem conj3C_dag3C (A : Mat3C K) :
    conj3C (dag3C A) = dag3C (conj3C A) := by
  funext i j; rfl

theorem dag3C_Krev : dag3C (Krev (K := K)) = Krev := by
  funext i j
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => simp only [dag3C, Krev, C.conj, C.zero, neg_zero]
  | ⟨0, _⟩, ⟨1, _⟩ => simp only [dag3C, Krev, C.conj, C.zero, neg_zero]
  | ⟨0, _⟩, ⟨2, _⟩ => simp only [dag3C, Krev, C.conj, C.one, neg_zero]
  | ⟨1, _⟩, ⟨0, _⟩ => simp only [dag3C, Krev, C.conj, C.zero, neg_zero]
  | ⟨1, _⟩, ⟨1, _⟩ => simp only [dag3C, Krev, C.conj, C.one, neg_zero]
  | ⟨1, _⟩, ⟨2, _⟩ => simp only [dag3C, Krev, C.conj, C.zero, neg_zero]
  | ⟨2, _⟩, ⟨0, _⟩ => simp only [dag3C, Krev, C.conj, C.one, neg_zero]
  | ⟨2, _⟩, ⟨1, _⟩ => simp only [dag3C, Krev, C.conj, C.zero, neg_zero]
  | ⟨2, _⟩, ⟨2, _⟩ => simp only [dag3C, Krev, C.conj, C.zero, neg_zero]

theorem conj3C_Jdiag : conj3C (Jdiag (K := K)) = Jdiag := by
  funext i j
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => simp only [conj3C, Jdiag, C.conj, C.one, neg_zero]
  | ⟨0, _⟩, ⟨1, _⟩ => simp only [conj3C, Jdiag, C.conj, C.zero, neg_zero]
  | ⟨0, _⟩, ⟨2, _⟩ => simp only [conj3C, Jdiag, C.conj, C.zero, neg_zero]
  | ⟨1, _⟩, ⟨0, _⟩ => simp only [conj3C, Jdiag, C.conj, C.zero, neg_zero]
  | ⟨1, _⟩, ⟨1, _⟩ => simp only [conj3C, Jdiag, C.conj, C.ofK, neg_zero]
  | ⟨1, _⟩, ⟨2, _⟩ => simp only [conj3C, Jdiag, C.conj, C.zero, neg_zero]
  | ⟨2, _⟩, ⟨0, _⟩ => simp only [conj3C, Jdiag, C.conj, C.zero, neg_zero]
  | ⟨2, _⟩, ⟨1, _⟩ => simp only [conj3C, Jdiag, C.conj, C.zero, neg_zero]
  | ⟨2, _⟩, ⟨2, _⟩ => simp only [conj3C, Jdiag, C.conj, C.one, neg_zero]

theorem conj3C_scale3C (c : K) (A : Mat3C K) :
    conj3C (scale3C c A) = scale3C c (conj3C A) := by
  funext i j
  simp only [conj3C, scale3C, C.conj_mul, C.conj_ofK]

theorem mul3C_scale3C_right (c : K) (A B : Mat3C K) :
    mul3C A (scale3C c B) = scale3C c (mul3C A B) := by
  funext i j
  simp only [mul3C, scale3C, C.left_distrib]
  have h0 : C.mul (A i 0) (C.mul (C.ofK c) (B 0 j)) = C.mul (C.ofK c) (C.mul (A i 0) (B 0 j)) := by
    rw [← C.mul_assoc, C.mul_comm (A i 0) (C.ofK c), C.mul_assoc]
  have h1 : C.mul (A i 1) (C.mul (C.ofK c) (B 1 j)) = C.mul (C.ofK c) (C.mul (A i 1) (B 1 j)) := by
    rw [← C.mul_assoc, C.mul_comm (A i 1) (C.ofK c), C.mul_assoc]
  have h2 : C.mul (A i 2) (C.mul (C.ofK c) (B 2 j)) = C.mul (C.ofK c) (C.mul (A i 2) (B 2 j)) := by
    rw [← C.mul_assoc, C.mul_comm (A i 2) (C.ofK c), C.mul_assoc]
  rw [h0, h1, h2]

theorem mul3C_scale3C_left (c : K) (A B : Mat3C K) :
    mul3C (scale3C c A) B = scale3C c (mul3C A B) := by
  funext i j
  simp only [mul3C, scale3C, C.left_distrib, C.mul_assoc]

/-- Symmetric-subspace embedding `F = [|00⟩, |01⟩+|10⟩, |11⟩]` (`all-ranks.tex` §2). -/
def symEmbed4x3 : Fin 4 → Fin 3 → K := fun r c =>
  match r.val, c.val with
  | 0, 0 => 1
  | 1, 1 => 1
  | 2, 1 => 1
  | 3, 2 => 1
  | _, _ => 0

/-- Signature matrix `J = diag(1, -2, 1)` on the symmetric subspace (`all-ranks.tex` Eq. (3)). -/
def JdiagReal : Fin 3 → Fin 3 → K := fun i j =>
  match i.val, j.val with
  | 0, 0 => 1
  | 1, 1 => -(ofNat K 2)
  | 2, 2 => 1
  | _, _ => 0

/-- Exact 4×3 symmetric-subspace reduction (`all-ranks.tex` Eq. (3)):
    for `w = a(|00⟩ - |11⟩)`, `Fᵀ W(a, -a) F = a² diag(1, -2, 1)`. -/
theorem sym_subspace_F_W_F (a : K) (i j : Fin 3) :
    (symEmbed4x3 0 i * matVec4 (schmidtW4 a (-a)) (fun r => symEmbed4x3 r j) 0 +
     symEmbed4x3 1 i * matVec4 (schmidtW4 a (-a)) (fun r => symEmbed4x3 r j) 1 +
     symEmbed4x3 2 i * matVec4 (schmidtW4 a (-a)) (fun r => symEmbed4x3 r j) 2 +
     symEmbed4x3 3 i * matVec4 (schmidtW4 a (-a)) (fun r => symEmbed4x3 r j) 3) =
      (a * a) * JdiagReal i j := by
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ =>
      change 1 * (a * a * 1 + 0 * 0 + 0 * 0 + 0 * 0) + 0 * _ + 0 * _ + 0 * _ = a * a * 1
      simp only [mul_zero, zero_mul, add_zero, one_mul']
  | ⟨0, _⟩, ⟨1, _⟩ =>
      change 1 * (a * a * 0 + 0 * 1 + 0 * 1 + 0 * 0) + 0 * _ + 0 * _ + 0 * _ = a * a * 0
      simp only [mul_zero, zero_mul, add_zero]
  | ⟨0, _⟩, ⟨2, _⟩ =>
      change 1 * (a * a * 0 + 0 * 0 + 0 * 0 + 0 * 1) + 0 * _ + 0 * _ + 0 * _ = a * a * 0
      simp only [mul_zero, zero_mul, add_zero]
  | ⟨1, _⟩, ⟨0, _⟩ =>
      change 0 * _ + 1 * (0 * 1 + 0 * 0 + a * -a * 0 + 0 * 0) +
             1 * (0 * 1 + a * -a * 0 + 0 * 0 + 0 * 0) + 0 * _ = a * a * 0
      simp only [mul_zero, zero_mul, add_zero]
  | ⟨1, _⟩, ⟨1, _⟩ =>
      change 0 * _ + 1 * (0 * 0 + 0 * 1 + a * -a * 1 + 0 * 0) +
             1 * (0 * 0 + a * -a * 1 + 0 * 1 + 0 * 0) + 0 * _ = a * a * -(ofNat K 2)
      simp only [mul_zero, zero_mul, add_zero, zero_add', one_mul', mul_one, mul_neg, ofNat2_eq,
                 left_distrib, neg_add]
  | ⟨1, _⟩, ⟨2, _⟩ =>
      change 0 * _ + 1 * (0 * 0 + 0 * 0 + a * -a * 0 + 0 * 1) +
             1 * (0 * 0 + a * -a * 0 + 0 * 0 + 0 * 1) + 0 * _ = a * a * 0
      simp only [mul_zero, zero_mul, add_zero]
  | ⟨2, _⟩, ⟨0, _⟩ =>
      change 0 * _ + 0 * _ + 0 * _ + 1 * (0 * 1 + 0 * 0 + 0 * 0 + -a * -a * 0) = a * a * 0
      simp only [mul_zero, zero_mul, add_zero]
  | ⟨2, _⟩, ⟨1, _⟩ =>
      change 0 * _ + 0 * _ + 0 * _ + 1 * (0 * 0 + 0 * 1 + 0 * 1 + -a * -a * 0) = a * a * 0
      simp only [mul_zero, zero_mul, add_zero]
  | ⟨2, _⟩, ⟨2, _⟩ =>
      change 0 * _ + 0 * _ + 0 * _ + 1 * (0 * 0 + 0 * 0 + 0 * 0 + -a * -a * 1) = a * a * 1
      simp only [mul_zero, zero_mul, add_zero, zero_add', one_mul', neg_mul_neg]

/-- Concrete 3×3 complex matrix derivation of `D† W̄ D = W` (`all-ranks.tex` §2, Eq. (4)):
    from `P† W P = c J`, `P̄ K = D P`, and invertibility `P · Pinv = I`, we deduce
    `D† W̄ D = W`, directly supplying the hypothesis of `rank3_geometric_progression_contradiction`. -/
theorem rank3_D_conjW_D_eq_W {W P Pinv : Mat3C K} {c k : K}
    (hPinv : mul3C P Pinv = id3C)
    (hPWP : mul3C (mul3C (dag3C P) W) P = scale3C c Jdiag)
    (hPK : mul3C (conj3C P) Krev = mul3C (Dmat k) P) :
    mul3C (mul3C (dag3C (Dmat k)) (conj3C W)) (Dmat k) = W := by
  have hKJK : mul3C (mul3C Krev (Jdiag (K := K))) Krev = Jdiag := by
    funext i j; exact Krev_J_Krev i j
  have hconj : mul3C (mul3C (dag3C (conj3C P)) (conj3C W)) (conj3C P) = scale3C c Jdiag := by
    have h := congrArg conj3C hPWP
    rw [conj3C_mul3C, conj3C_mul3C, conj3C_dag3C, conj3C_scale3C, conj3C_Jdiag] at h
    exact h
  have hsand : mul3C (mul3C (dag3C (mul3C (conj3C P) Krev)) (conj3C W))
      (mul3C (conj3C P) Krev) = scale3C c Jdiag := by
    rw [dag3C_mul3C, dag3C_Krev]
    calc mul3C (mul3C (mul3C Krev (dag3C (conj3C P))) (conj3C W)) (mul3C (conj3C P) Krev)
        = mul3C (mul3C Krev (mul3C (mul3C (dag3C (conj3C P)) (conj3C W)) (conj3C P))) Krev := by
            simp only [mul3C_assoc]
      _ = mul3C (mul3C Krev (scale3C c Jdiag)) Krev := by rw [hconj]
      _ = scale3C c (mul3C (mul3C Krev Jdiag) Krev) := by
            rw [mul3C_scale3C_right, mul3C_scale3C_left]
      _ = scale3C c Jdiag := by rw [hKJK]
  rw [hPK, dag3C_mul3C] at hsand
  have hEq : mul3C (mul3C (dag3C P) (mul3C (mul3C (dag3C (Dmat k)) (conj3C W)) (Dmat k))) P =
      mul3C (mul3C (dag3C P) W) P := by
    rw [hPWP]
    simpa only [mul3C_assoc] using hsand
  have hPdag : mul3C (dag3C Pinv) (dag3C P) = id3C := by
    rw [← dag3C_mul3C, hPinv, dag3C_id3C]
  have hL := congrArg (fun M => mul3C (dag3C Pinv) (mul3C M Pinv)) hEq
  simpa only [mul3C_assoc, hPinv, mul3C_id3C, ← mul3C_assoc (dag3C Pinv) (dag3C P),
              hPdag, id3C_mul3C] using hL

/-- End-to-end rank-3 real-inversion rigidity (`all-ranks.tex` §2):
    combining `rank3_D_conjW_D_eq_W` and `rank3_geometric_progression_contradiction`,
    any invertible 3×3 matrix `P` satisfying `P† W P = c J`, `P̄ K = D(k) P` (`k > 0`),
    with Hermitian `W` and cancellation `W 0 1 + k W 1 2 = 0` forces `W 0 1 = 0 ∧ W 1 2 = 0`. -/
theorem rank3_real_inversion_forces_zero {W P Pinv : Mat3C K} {c k : K}
    (hk : 0 < k)
    (hHerm : IsHerm3C W)
    (hPinv : mul3C P Pinv = id3C)
    (hPWP : mul3C (mul3C (dag3C P) W) P = scale3C c Jdiag)
    (hPK : mul3C (conj3C P) Krev = mul3C (Dmat k) P)
    (hcancel : C.add (W 0 1) (C.mul (C.ofK k) (W 1 2)) = C.zero) :
    W 0 1 = C.zero ∧ W 1 2 = C.zero :=
  rank3_geometric_progression_contradiction hk hHerm
    (congrFun (congrFun (rank3_D_conjW_D_eq_W hPinv hPWP hPK) 0) 1) hcancel

end Rank3ComplexBridge

/-! ## Section 4: 3×3 Cauchy & Schur-Complement STP Determinants, Non-Orthogonality & Rains Pinching -/

section STP3x3AndRains

variable {K : Type} [OrderedField K]

/-- Concrete 3×3 matrix over `K`. -/
abbrev Mat3 (K : Type) := Fin 3 → Fin 3 → K

/-- Determinant of a 3×3 matrix `Mat3 K`. -/
def det3M (M : Mat3 K) : K :=
  M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) -
  M 0 1 * (M 1 0 * M 2 2 - M 1 2 * M 2 0) +
  M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0)

/-- 3×3 adjugate (classical adjoint) matrix. -/
def adj3 (M : Mat3 K) : Mat3 K := fun i j =>
  match i.val, j.val with
  | 0, 0 =>   M 1 1 * M 2 2 - M 1 2 * M 2 1
  | 0, 1 => -(M 0 1 * M 2 2 - M 0 2 * M 2 1)
  | 0, 2 =>   M 0 1 * M 1 2 - M 0 2 * M 1 1
  | 1, 0 => -(M 1 0 * M 2 2 - M 1 2 * M 2 0)
  | 1, 1 =>   M 0 0 * M 2 2 - M 0 2 * M 2 0
  | 1, 2 => -(M 0 0 * M 1 2 - M 0 2 * M 1 0)
  | 2, 0 =>   M 1 0 * M 2 1 - M 1 1 * M 2 0
  | 2, 1 => -(M 0 0 * M 2 1 - M 0 1 * M 2 0)
  | 2, 2 =>   M 0 0 * M 1 1 - M 0 1 * M 1 0
  | _, _ => 0

/-- 3×3 matrix-vector product. -/
def matVec3 (M : Mat3 K) (v : Fin 3 → K) : Fin 3 → K := fun i =>
  M i 0 * v 0 + M i 1 * v 1 + M i 2 * v 2

/-- Classical 3×3 adjugate identity `(adj3 M · M) i j = δ_{ij} det3M M`. -/
theorem adj3_mul_self (M : Mat3 K) (i j : Fin 3) :
    adj3 M i 0 * M 0 j + adj3 M i 1 * M 1 j + adj3 M i 2 * M 2 j =
      if i.val = j.val then det3M M else 0 := by
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ =>
      change (M 1 1 * M 2 2 - M 1 2 * M 2 1) * M 0 0 +
             -(M 0 1 * M 2 2 - M 0 2 * M 2 1) * M 1 0 +
             (M 0 1 * M 1 2 - M 0 2 * M 1 1) * M 2 0 = det3M M
      simp only [det3M, left_distrib, right_distrib, mul_neg, neg_mul, sub_eq_add_neg, neg_add, neg_neg]
      have t1 : M 1 1 * M 2 2 * M 0 0 = M 0 0 * (M 1 1 * M 2 2) := by ac_rfl
      have t2 : M 1 2 * M 2 1 * M 0 0 = M 0 0 * (M 1 2 * M 2 1) := by ac_rfl
      have t3 : M 0 1 * M 2 2 * M 1 0 = M 0 1 * (M 1 0 * M 2 2) := by ac_rfl
      have t4 : M 0 2 * M 2 1 * M 1 0 = M 0 2 * (M 1 0 * M 2 1) := by ac_rfl
      have t5 : M 0 1 * M 1 2 * M 2 0 = M 0 1 * (M 1 2 * M 2 0) := by ac_rfl
      have t6 : M 0 2 * M 1 1 * M 2 0 = M 0 2 * (M 1 1 * M 2 0) := by ac_rfl
      rw [t1, t2, t3, t4, t5, t6]; ac_rfl
  | ⟨0, _⟩, ⟨1, _⟩ =>
      change (M 1 1 * M 2 2 - M 1 2 * M 2 1) * M 0 1 +
             -(M 0 1 * M 2 2 - M 0 2 * M 2 1) * M 1 1 +
             (M 0 1 * M 1 2 - M 0 2 * M 1 1) * M 2 1 = 0
      simp only [right_distrib, neg_mul, sub_eq_add_neg, neg_add, neg_neg]
      have t1 : M 1 1 * M 2 2 * M 0 1 = M 0 1 * M 2 2 * M 1 1 := by ac_rfl
      have t2 : M 1 2 * M 2 1 * M 0 1 = M 0 1 * M 1 2 * M 2 1 := by ac_rfl
      have t3 : M 0 2 * M 2 1 * M 1 1 = M 0 2 * M 1 1 * M 2 1 := by ac_rfl
      rw [t1, t2, t3]
      calc M 0 1 * M 2 2 * M 1 1 + -(M 0 1 * M 1 2 * M 2 1) +
           (-(M 0 1 * M 2 2 * M 1 1) + M 0 2 * M 1 1 * M 2 1) +
           (M 0 1 * M 1 2 * M 2 1 + -(M 0 2 * M 1 1 * M 2 1))
          = (M 0 1 * M 2 2 * M 1 1 + -(M 0 1 * M 2 2 * M 1 1)) +
            (M 0 1 * M 1 2 * M 2 1 + -(M 0 1 * M 1 2 * M 2 1)) +
            (M 0 2 * M 1 1 * M 2 1 + -(M 0 2 * M 1 1 * M 2 1)) := by ac_rfl
        _ = 0 := by rw [add_neg_cancel', add_neg_cancel', add_neg_cancel', add_zero, add_zero]
  | ⟨0, _⟩, ⟨2, _⟩ =>
      change (M 1 1 * M 2 2 - M 1 2 * M 2 1) * M 0 2 +
             -(M 0 1 * M 2 2 - M 0 2 * M 2 1) * M 1 2 +
             (M 0 1 * M 1 2 - M 0 2 * M 1 1) * M 2 2 = 0
      simp only [right_distrib, neg_mul, sub_eq_add_neg, neg_add, neg_neg]
      have t1 : M 1 1 * M 2 2 * M 0 2 = M 0 2 * M 1 1 * M 2 2 := by ac_rfl
      have t2 : M 1 2 * M 2 1 * M 0 2 = M 0 2 * M 2 1 * M 1 2 := by ac_rfl
      have t3 : M 0 1 * M 2 2 * M 1 2 = M 0 1 * M 1 2 * M 2 2 := by ac_rfl
      rw [t1, t2, t3]
      calc M 0 2 * M 1 1 * M 2 2 + -(M 0 2 * M 2 1 * M 1 2) +
           (-(M 0 1 * M 1 2 * M 2 2) + M 0 2 * M 2 1 * M 1 2) +
           (M 0 1 * M 1 2 * M 2 2 + -(M 0 2 * M 1 1 * M 2 2))
          = (M 0 2 * M 1 1 * M 2 2 + -(M 0 2 * M 1 1 * M 2 2)) +
            (M 0 2 * M 2 1 * M 1 2 + -(M 0 2 * M 2 1 * M 1 2)) +
            (M 0 1 * M 1 2 * M 2 2 + -(M 0 1 * M 1 2 * M 2 2)) := by ac_rfl
        _ = 0 := by rw [add_neg_cancel', add_neg_cancel', add_neg_cancel', add_zero, add_zero]
  | ⟨1, _⟩, ⟨0, _⟩ =>
      change -(M 1 0 * M 2 2 - M 1 2 * M 2 0) * M 0 0 +
             (M 0 0 * M 2 2 - M 0 2 * M 2 0) * M 1 0 +
             -(M 0 0 * M 1 2 - M 0 2 * M 1 0) * M 2 0 = 0
      simp only [right_distrib, neg_mul, sub_eq_add_neg, neg_add, neg_neg]
      have t1 : M 1 0 * M 2 2 * M 0 0 = M 0 0 * M 2 2 * M 1 0 := by ac_rfl
      have t2 : M 1 2 * M 2 0 * M 0 0 = M 0 0 * M 1 2 * M 2 0 := by ac_rfl
      have t3 : M 0 2 * M 2 0 * M 1 0 = M 0 2 * M 1 0 * M 2 0 := by ac_rfl
      rw [t1, t2, t3]
      calc -(M 0 0 * M 2 2 * M 1 0) + M 0 0 * M 1 2 * M 2 0 +
           (M 0 0 * M 2 2 * M 1 0 + -(M 0 2 * M 1 0 * M 2 0)) +
           (-(M 0 0 * M 1 2 * M 2 0) + M 0 2 * M 1 0 * M 2 0)
          = (M 0 0 * M 2 2 * M 1 0 + -(M 0 0 * M 2 2 * M 1 0)) +
            (M 0 0 * M 1 2 * M 2 0 + -(M 0 0 * M 1 2 * M 2 0)) +
            (M 0 2 * M 1 0 * M 2 0 + -(M 0 2 * M 1 0 * M 2 0)) := by ac_rfl
        _ = 0 := by rw [add_neg_cancel', add_neg_cancel', add_neg_cancel', add_zero, add_zero]
  | ⟨1, _⟩, ⟨1, _⟩ =>
      change -(M 1 0 * M 2 2 - M 1 2 * M 2 0) * M 0 1 +
             (M 0 0 * M 2 2 - M 0 2 * M 2 0) * M 1 1 +
             -(M 0 0 * M 1 2 - M 0 2 * M 1 0) * M 2 1 = det3M M
      simp only [det3M, left_distrib, right_distrib, mul_neg, neg_mul, sub_eq_add_neg, neg_add, neg_neg]
      have t1 : M 1 0 * M 2 2 * M 0 1 = M 0 1 * (M 1 0 * M 2 2) := by ac_rfl
      have t2 : M 1 2 * M 2 0 * M 0 1 = M 0 1 * (M 1 2 * M 2 0) := by ac_rfl
      have t3 : M 0 0 * M 2 2 * M 1 1 = M 0 0 * (M 1 1 * M 2 2) := by ac_rfl
      have t4 : M 0 2 * M 2 0 * M 1 1 = M 0 2 * (M 1 1 * M 2 0) := by ac_rfl
      have t5 : M 0 0 * M 1 2 * M 2 1 = M 0 0 * (M 1 2 * M 2 1) := by ac_rfl
      have t6 : M 0 2 * M 1 0 * M 2 1 = M 0 2 * (M 1 0 * M 2 1) := by ac_rfl
      rw [t1, t2, t3, t4, t5, t6]; ac_rfl
  | ⟨1, _⟩, ⟨2, _⟩ =>
      change -(M 1 0 * M 2 2 - M 1 2 * M 2 0) * M 0 2 +
             (M 0 0 * M 2 2 - M 0 2 * M 2 0) * M 1 2 +
             -(M 0 0 * M 1 2 - M 0 2 * M 1 0) * M 2 2 = 0
      simp only [right_distrib, neg_mul, sub_eq_add_neg, neg_add, neg_neg]
      have t1 : M 1 0 * M 2 2 * M 0 2 = M 0 2 * M 1 0 * M 2 2 := by ac_rfl
      have t2 : M 1 2 * M 2 0 * M 0 2 = M 0 2 * M 2 0 * M 1 2 := by ac_rfl
      have t3 : M 0 0 * M 2 2 * M 1 2 = M 0 0 * M 1 2 * M 2 2 := by ac_rfl
      rw [t1, t2, t3]
      calc -(M 0 2 * M 1 0 * M 2 2) + M 0 2 * M 2 0 * M 1 2 +
           (M 0 0 * M 1 2 * M 2 2 + -(M 0 2 * M 2 0 * M 1 2)) +
           (-(M 0 0 * M 1 2 * M 2 2) + M 0 2 * M 1 0 * M 2 2)
          = (M 0 2 * M 1 0 * M 2 2 + -(M 0 2 * M 1 0 * M 2 2)) +
            (M 0 2 * M 2 0 * M 1 2 + -(M 0 2 * M 2 0 * M 1 2)) +
            (M 0 0 * M 1 2 * M 2 2 + -(M 0 0 * M 1 2 * M 2 2)) := by ac_rfl
        _ = 0 := by rw [add_neg_cancel', add_neg_cancel', add_neg_cancel', add_zero, add_zero]
  | ⟨2, _⟩, ⟨0, _⟩ =>
      change (M 1 0 * M 2 1 - M 1 1 * M 2 0) * M 0 0 +
             -(M 0 0 * M 2 1 - M 0 1 * M 2 0) * M 1 0 +
             (M 0 0 * M 1 1 - M 0 1 * M 1 0) * M 2 0 = 0
      simp only [right_distrib, neg_mul, sub_eq_add_neg, neg_add, neg_neg]
      have t1 : M 1 0 * M 2 1 * M 0 0 = M 0 0 * M 2 1 * M 1 0 := by ac_rfl
      have t2 : M 1 1 * M 2 0 * M 0 0 = M 0 0 * M 1 1 * M 2 0 := by ac_rfl
      have t3 : M 0 1 * M 2 0 * M 1 0 = M 0 1 * M 1 0 * M 2 0 := by ac_rfl
      rw [t1, t2, t3]
      calc M 0 0 * M 2 1 * M 1 0 + -(M 0 0 * M 1 1 * M 2 0) +
           (-(M 0 0 * M 2 1 * M 1 0) + M 0 1 * M 1 0 * M 2 0) +
           (M 0 0 * M 1 1 * M 2 0 + -(M 0 1 * M 1 0 * M 2 0))
          = (M 0 0 * M 2 1 * M 1 0 + -(M 0 0 * M 2 1 * M 1 0)) +
            (M 0 0 * M 1 1 * M 2 0 + -(M 0 0 * M 1 1 * M 2 0)) +
            (M 0 1 * M 1 0 * M 2 0 + -(M 0 1 * M 1 0 * M 2 0)) := by ac_rfl
        _ = 0 := by rw [add_neg_cancel', add_neg_cancel', add_neg_cancel', add_zero, add_zero]
  | ⟨2, _⟩, ⟨1, _⟩ =>
      change (M 1 0 * M 2 1 - M 1 1 * M 2 0) * M 0 1 +
             -(M 0 0 * M 2 1 - M 0 1 * M 2 0) * M 1 1 +
             (M 0 0 * M 1 1 - M 0 1 * M 1 0) * M 2 1 = 0
      simp only [right_distrib, neg_mul, sub_eq_add_neg, neg_add, neg_neg]
      have t1 : M 1 0 * M 2 1 * M 0 1 = M 0 1 * M 1 0 * M 2 1 := by ac_rfl
      have t2 : M 1 1 * M 2 0 * M 0 1 = M 0 1 * M 2 0 * M 1 1 := by ac_rfl
      have t3 : M 0 0 * M 2 1 * M 1 1 = M 0 0 * M 1 1 * M 2 1 := by ac_rfl
      rw [t1, t2, t3]
      calc M 0 1 * M 1 0 * M 2 1 + -(M 0 1 * M 2 0 * M 1 1) +
           (-(M 0 0 * M 1 1 * M 2 1) + M 0 1 * M 2 0 * M 1 1) +
           (M 0 0 * M 1 1 * M 2 1 + -(M 0 1 * M 1 0 * M 2 1))
          = (M 0 1 * M 1 0 * M 2 1 + -(M 0 1 * M 1 0 * M 2 1)) +
            (M 0 1 * M 2 0 * M 1 1 + -(M 0 1 * M 2 0 * M 1 1)) +
            (M 0 0 * M 1 1 * M 2 1 + -(M 0 0 * M 1 1 * M 2 1)) := by ac_rfl
        _ = 0 := by rw [add_neg_cancel', add_neg_cancel', add_neg_cancel', add_zero, add_zero]
  | ⟨2, _⟩, ⟨2, _⟩ =>
      change (M 1 0 * M 2 1 - M 1 1 * M 2 0) * M 0 2 +
             -(M 0 0 * M 2 1 - M 0 1 * M 2 0) * M 1 2 +
             (M 0 0 * M 1 1 - M 0 1 * M 1 0) * M 2 2 = det3M M
      simp only [det3M, left_distrib, right_distrib, mul_neg, neg_mul, sub_eq_add_neg, neg_add, neg_neg]
      have t1 : M 1 0 * M 2 1 * M 0 2 = M 0 2 * (M 1 0 * M 2 1) := by ac_rfl
      have t2 : M 1 1 * M 2 0 * M 0 2 = M 0 2 * (M 1 1 * M 2 0) := by ac_rfl
      have t3 : M 0 0 * M 2 1 * M 1 2 = M 0 0 * (M 1 2 * M 2 1) := by ac_rfl
      have t4 : M 0 1 * M 2 0 * M 1 2 = M 0 1 * (M 1 2 * M 2 0) := by ac_rfl
      have t5 : M 0 0 * M 1 1 * M 2 2 = M 0 0 * (M 1 1 * M 2 2) := by ac_rfl
      have t6 : M 0 1 * M 1 0 * M 2 2 = M 0 1 * (M 1 0 * M 2 2) := by ac_rfl
      rw [t1, t2, t3, t4, t5, t6]; ac_rfl

/-- Full-column-rank non-orthogonality for 3×3 STP kernel matrices (`mixed-products.tex` §2):
    if `det3M M ≠ 0` and `v ≠ 0`, then `M v ≠ 0`. -/
theorem stp_non_orthogonal_3x3 {M : Mat3 K} {v : Fin 3 → K}
    (hdet : det3M M ≠ 0) (hv : ∃ j : Fin 3, v j ≠ 0) :
    ∃ i : Fin 3, matVec3 M v i ≠ 0 := by
  exact Classical.byContradiction (fun hall => by
    have hzero : ∀ i : Fin 3, matVec3 M v i = 0 := fun i =>
      Classical.byContradiction (fun hi => hall ⟨i, hi⟩)
    rcases hv with ⟨j, hvj⟩
    have hcomb : adj3 M j 0 * matVec3 M v 0 + adj3 M j 1 * matVec3 M v 1 +
        adj3 M j 2 * matVec3 M v 2 = 0 := by
      rw [hzero 0, hzero 1, hzero 2, mul_zero, mul_zero, mul_zero, add_zero, add_zero]
    have hre : adj3 M j 0 * matVec3 M v 0 + adj3 M j 1 * matVec3 M v 1 +
        adj3 M j 2 * matVec3 M v 2 =
        (adj3 M j 0 * M 0 0 + adj3 M j 1 * M 1 0 + adj3 M j 2 * M 2 0) * v 0 +
        (adj3 M j 0 * M 0 1 + adj3 M j 1 * M 1 1 + adj3 M j 2 * M 2 1) * v 1 +
        (adj3 M j 0 * M 0 2 + adj3 M j 1 * M 1 2 + adj3 M j 2 * M 2 2) * v 2 := by
      simp only [matVec3, left_distrib, right_distrib, mul_assoc]
      ac_rfl
    rw [hre, adj3_mul_self M j 0, adj3_mul_self M j 1, adj3_mul_self M j 2] at hcomb
    have hj : det3M M * v j = 0 := by
      match j with
      | ⟨0, _⟩ =>
          change det3M M * v 0 + 0 * v 1 + 0 * v 2 = 0 at hcomb
          change det3M M * v 0 = 0
          simpa only [zero_mul, add_zero] using hcomb
      | ⟨1, _⟩ =>
          change 0 * v 0 + det3M M * v 1 + 0 * v 2 = 0 at hcomb
          change det3M M * v 1 = 0
          simpa only [zero_mul, add_zero, zero_add'] using hcomb
      | ⟨2, _⟩ =>
          change 0 * v 0 + 0 * v 1 + det3M M * v 2 = 0 at hcomb
          change det3M M * v 2 = 0
          simpa only [zero_mul, add_zero, zero_add'] using hcomb
    rcases mul_eq_zero_iff.mp hj with hbad | hbad
    · exact hdet hbad
    · exact hvj hbad)

/-- Row-scaling and column-scaling of `det3M`. -/
theorem det3M_mul_row_col (r c : Fin 3 → K) (M : Mat3 K) :
    det3M (fun i j => r i * c j * M i j) =
      (r 0 * r 1 * r 2) * (c 0 * c 1 * c 2) * det3M M := by
  simp only [det3M, left_distrib, sub_eq_add_neg, neg_add, mul_neg]
  have t1 : r 0 * c 0 * M 0 0 * (r 1 * c 1 * M 1 1 * (r 2 * c 2 * M 2 2)) =
      r 0 * r 1 * r 2 * (c 0 * c 1 * c 2) * (M 0 0 * (M 1 1 * M 2 2)) := by ac_rfl
  have t2 : r 0 * c 0 * M 0 0 * (r 1 * c 2 * M 1 2 * (r 2 * c 1 * M 2 1)) =
      r 0 * r 1 * r 2 * (c 0 * c 1 * c 2) * (M 0 0 * (M 1 2 * M 2 1)) := by ac_rfl
  have t3 : r 0 * c 1 * M 0 1 * (r 1 * c 0 * M 1 0 * (r 2 * c 2 * M 2 2)) =
      r 0 * r 1 * r 2 * (c 0 * c 1 * c 2) * (M 0 1 * (M 1 0 * M 2 2)) := by ac_rfl
  have t4 : r 0 * c 1 * M 0 1 * (r 1 * c 2 * M 1 2 * (r 2 * c 0 * M 2 0)) =
      r 0 * r 1 * r 2 * (c 0 * c 1 * c 2) * (M 0 1 * (M 1 2 * M 2 0)) := by ac_rfl
  have t5 : r 0 * c 2 * M 0 2 * (r 1 * c 0 * M 1 0 * (r 2 * c 1 * M 2 1)) =
      r 0 * r 1 * r 2 * (c 0 * c 1 * c 2) * (M 0 2 * (M 1 0 * M 2 1)) := by ac_rfl
  have t6 : r 0 * c 2 * M 0 2 * (r 1 * c 1 * M 1 1 * (r 2 * c 0 * M 2 0)) =
      r 0 * r 1 * r 2 * (c 0 * c 1 * c 2) * (M 0 2 * (M 1 1 * M 2 0)) := by ac_rfl
  rw [t1, t2, t3, t4, t5, t6]

/-- Subtracting row 0 from rows 1 and 2 preserves `det3M`. -/
theorem det3M_sub_row0 (M : Mat3 K) :
    det3M M = det3M (fun i j => if i = 0 then M 0 j else M i j - M 0 j) := by
  simp only [det3M, Fin.isValue, ↓reduceIte, Fin.reduceEq,
             left_distrib, right_distrib, sub_eq_add_neg, neg_add, neg_neg,
             mul_neg, neg_mul]
  have c1 : M 0 0 * (M 1 1 * M 0 2) = M 0 2 * (M 0 0 * M 1 1) := by ac_rfl
  have c2 : M 0 0 * (M 0 1 * M 2 2) = M 0 1 * (M 0 0 * M 2 2) := by ac_rfl
  have c3 : M 0 0 * (M 0 1 * M 0 2) = M 0 0 * (M 0 2 * M 0 1) := by ac_rfl
  have c4 : M 0 0 * (M 1 2 * M 0 1) = M 0 1 * (M 0 0 * M 1 2) := by ac_rfl
  have c5 : M 0 0 * (M 0 2 * M 2 1) = M 0 2 * (M 0 0 * M 2 1) := by ac_rfl
  have c6 : M 0 1 * (M 1 0 * M 0 2) = M 0 2 * (M 1 0 * M 0 1) := by ac_rfl
  have c7 : M 0 1 * (M 0 0 * M 0 2) = M 0 1 * (M 0 2 * M 0 0) := by ac_rfl
  have c8 : M 0 1 * (M 0 2 * M 2 0) = M 0 2 * (M 0 1 * M 2 0) := by ac_rfl
  have c9 : M 0 2 * (M 0 0 * M 0 1) = M 0 2 * (M 0 1 * M 0 0) := by ac_rfl
  have c10 : M 0 1 * (M 1 2 * M 0 0) = M 0 1 * (M 0 0 * M 1 2) := by ac_rfl
  have c11 : M 0 2 * (M 1 1 * M 0 0) = M 0 2 * (M 0 0 * M 1 1) := by ac_rfl
  rw [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11]
  have z1 : M 0 2 * (M 0 0 * M 1 1) + -(M 0 2 * (M 0 0 * M 1 1)) = 0 := add_neg_cancel' _
  have z2 : M 0 1 * (M 0 0 * M 2 2) + -(M 0 1 * (M 0 0 * M 2 2)) = 0 := add_neg_cancel' _
  have z3 : M 0 0 * (M 0 2 * M 0 1) + -(M 0 0 * (M 0 2 * M 0 1)) = 0 := add_neg_cancel' _
  have z4 : M 0 1 * (M 0 0 * M 1 2) + -(M 0 1 * (M 0 0 * M 1 2)) = 0 := add_neg_cancel' _
  have z5 : M 0 2 * (M 0 0 * M 2 1) + -(M 0 2 * (M 0 0 * M 2 1)) = 0 := add_neg_cancel' _
  have z6 : M 0 2 * (M 1 0 * M 0 1) + -(M 0 2 * (M 1 0 * M 0 1)) = 0 := add_neg_cancel' _
  have z7 : M 0 1 * (M 0 2 * M 0 0) + -(M 0 1 * (M 0 2 * M 0 0)) = 0 := add_neg_cancel' _
  have z8 : M 0 2 * (M 0 1 * M 2 0) + -(M 0 2 * (M 0 1 * M 2 0)) = 0 := add_neg_cancel' _
  have z9 : M 0 2 * (M 0 1 * M 0 0) + -(M 0 2 * (M 0 1 * M 0 0)) = 0 := add_neg_cancel' _
  have hRHS :
      M 0 0 * (M 1 1 * M 2 2) + -(M 0 1 * (M 0 0 * M 2 2)) +
      (-(M 0 2 * (M 0 0 * M 1 1)) + M 0 0 * (M 0 2 * M 0 1)) +
      (-(M 0 0 * (M 1 2 * M 2 1)) + M 0 2 * (M 0 0 * M 2 1) +
       (M 0 1 * (M 0 0 * M 1 2) + -(M 0 0 * (M 0 2 * M 0 1)))) +
      (-(M 0 1 * (M 1 0 * M 2 2)) + M 0 1 * (M 0 0 * M 2 2) +
       (M 0 2 * (M 1 0 * M 0 1) + -(M 0 1 * (M 0 2 * M 0 0))) +
       (M 0 1 * (M 1 2 * M 2 0) + -(M 0 2 * (M 0 1 * M 2 0)) +
        (-(M 0 1 * (M 0 0 * M 1 2)) + M 0 1 * (M 0 2 * M 0 0)))) +
      (M 0 2 * (M 1 0 * M 2 1) + -(M 0 2 * (M 0 0 * M 2 1)) +
       (-(M 0 2 * (M 1 0 * M 0 1)) + M 0 2 * (M 0 1 * M 0 0)) +
       (-(M 0 2 * (M 1 1 * M 2 0)) + M 0 2 * (M 0 1 * M 2 0) +
        (M 0 2 * (M 0 0 * M 1 1) + -(M 0 2 * (M 0 1 * M 0 0))))) =
      M 0 0 * (M 1 1 * M 2 2) + -(M 0 0 * (M 1 2 * M 2 1)) +
      (-(M 0 1 * (M 1 0 * M 2 2)) + M 0 1 * (M 1 2 * M 2 0)) +
      (M 0 2 * (M 1 0 * M 2 1) + -(M 0 2 * (M 1 1 * M 2 0))) +
      ((M 0 2 * (M 0 0 * M 1 1) + -(M 0 2 * (M 0 0 * M 1 1))) +
       (M 0 1 * (M 0 0 * M 2 2) + -(M 0 1 * (M 0 0 * M 2 2))) +
       (M 0 0 * (M 0 2 * M 0 1) + -(M 0 0 * (M 0 2 * M 0 1))) +
       (M 0 1 * (M 0 0 * M 1 2) + -(M 0 1 * (M 0 0 * M 1 2))) +
       (M 0 2 * (M 0 0 * M 2 1) + -(M 0 2 * (M 0 0 * M 2 1))) +
       (M 0 2 * (M 1 0 * M 0 1) + -(M 0 2 * (M 1 0 * M 0 1))) +
       (M 0 1 * (M 0 2 * M 0 0) + -(M 0 1 * (M 0 2 * M 0 0))) +
       (M 0 2 * (M 0 1 * M 2 0) + -(M 0 2 * (M 0 1 * M 2 0))) +
       (M 0 2 * (M 0 1 * M 0 0) + -(M 0 2 * (M 0 1 * M 0 0)))) := by ac_rfl
  rw [hRHS, z1, z2, z3, z4, z5, z6, z7, z8, z9]
  simp only [add_zero]

/-- Determinant of a 3×3 matrix with first row `(1, 1, 1)` reduces to the 2×2
    column-difference determinant. -/
theorem det3M_first_row_ones (a0 a1 a2 b0 b1 b2 : K) :
    det3M (fun i j : Fin 3 =>
      match i.val, j.val with
      | 0, _ => 1
      | 1, 0 => a0 | 1, 1 => a1 | 1, 2 => a2
      | 2, 0 => b0 | 2, 1 => b1 | 2, 2 => b2
      | _, _ => 0) =
    (a1 - a0) * (b2 - b0) - (a2 - a0) * (b1 - b0) := by
  change 1 * (a1 * b2 - a2 * b1) - 1 * (a0 * b2 - a2 * b0) + 1 * (a0 * b1 - a1 * b0) =
      (a1 - a0) * (b2 - b0) - (a2 - a0) * (b1 - b0)
  simp only [one_mul', left_distrib, right_distrib, mul_neg, neg_mul, sub_eq_add_neg, neg_add, neg_neg]
  have h1 : a0 * b0 + -(a0 * b0) = 0 := add_neg_cancel' _
  calc a1 * b2 + -(a2 * b1) + (-(a0 * b2) + a2 * b0) + (a0 * b1 + -(a1 * b0))
      = a1 * b2 + -(a2 * b1) + (-(a0 * b2) + a2 * b0) + (a0 * b1 + -(a1 * b0)) +
        (a0 * b0 + -(a0 * b0)) := by rw [h1, add_zero]
    _ = a1 * b2 + -(a0 * b2) + (-(a1 * b0) + a0 * b0) +
        (-(a2 * b1) + a0 * b1 + (a2 * b0 + -(a0 * b0))) := by ac_rfl

/-- Exact 3×3 Cauchy determinant identity (`mixed-products.tex` §2):
    `det3M(1 / (1 - x_i y_j)) =
      (x₁-x₀)(x₂-x₀)(x₂-x₁)(y₁-y₀)(y₂-y₀)(y₂-y₁) / ∏_{i,j} (1 - x_i y_j)`. -/
theorem cauchy_det3_eq (x y : Fin 3 → K)
    (hden : ∀ i j : Fin 3, 1 - x i * y j ≠ 0) :
    det3M (fun i j => 1 / (1 - x i * y j)) =
      ((x 1 - x 0) * (x 2 - x 0) * (x 2 - x 1) *
       ((y 1 - y 0) * (y 2 - y 0) * (y 2 - y 1))) /
      (((1 - x 0 * y 0) * (1 - x 0 * y 1) * (1 - x 0 * y 2)) *
       ((1 - x 1 * y 0) * (1 - x 1 * y 1) * (1 - x 1 * y 2)) *
       ((1 - x 2 * y 0) * (1 - x 2 * y 1) * (1 - x 2 * y 2))) := by
  have hrow_diff : ∀ (i j : Fin 3),
      1 / (1 - x i * y j) - 1 / (1 - x 0 * y j) =
        (x i - x 0) * (1 / (1 - x 0 * y j)) * (y j / (1 - x i * y j)) := by
    intro i j
    rw [div_sub_div _ _ _ _ (hden i j) (hden 0 j), one_mul', one_mul']
    have hnum : (1 - x 0 * y j) - (1 - x i * y j) = (x i - x 0) * y j := by
      rw [sub_mul, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]
      calc 1 + -(x 0 * y j) + (-1 + x i * y j)
          = (1 + -1) + (x i * y j + -(x 0 * y j)) := by ac_rfl
        _ = x i * y j + -(x 0 * y j) := by rw [add_neg_cancel', zero_add']
    rw [hnum, mul_div_assoc (x i - x 0), mul_one, div_mul_div _ _ _ _ (hden 0 j) (hden i j)]
    congr 1; exact mul_comm ..
  have hcol_diff : ∀ (i j : Fin 3),
      y j / (1 - x i * y j) - y 0 / (1 - x i * y 0) =
        (y j - y 0) / ((1 - x i * y j) * (1 - x i * y 0)) := by
    intro i j
    rw [div_sub_div _ _ _ _ (hden i j) (hden i 0)]
    congr 1
    rw [mul_sub, mul_sub, mul_one, mul_one, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
        neg_add, neg_neg]
    have hc : y j * (x i * y 0) = y 0 * (x i * y j) := by ac_rfl
    rw [hc]
    calc y j + -(y 0 * (x i * y j)) + (-(y 0) + y 0 * (x i * y j))
        = y j + -(y 0) + (y 0 * (x i * y j) + -(y 0 * (x i * y j))) := by ac_rfl
      _ = y j + -(y 0) := by rw [add_neg_cancel', add_zero]
      _ = y j - y 0 := (sub_eq_add_neg ..).symm
  -- Step 1: subtract row 0 from rows 1 and 2
  rw [det3M_sub_row0]
  -- Step 2: factor r = (1, x1-x0, x2-x0) and c = (1/(1-x0 y0), 1/(1-x0 y1), 1/(1-x0 y2))
  let r : Fin 3 → K := fun i => if i = 0 then 1 else x i - x 0
  let c : Fin 3 → K := fun j => 1 / (1 - x 0 * y j)
  let N : Mat3 K := fun i j => if i = 0 then 1 else y j / (1 - x i * y j)
  have hmat : (fun i j => if i = 0 then 1 / (1 - x 0 * y j)
      else 1 / (1 - x i * y j) - 1 / (1 - x 0 * y j)) =
      (fun i j => r i * c j * N i j) := by
    funext i j
    by_cases hi : i = 0
    · subst hi; simp only [↓reduceIte, r, c, N, one_mul', mul_one]
    · simp only [hi, ↓reduceIte, r, c, N]
      exact hrow_diff i j
  rw [hmat, det3M_mul_row_col]
  -- Step 3: reduce det3M N via first row = (1, 1, 1)
  have hN : det3M N =
      (y 1 / (1 - x 1 * y 1) - y 0 / (1 - x 1 * y 0)) *
      (y 2 / (1 - x 2 * y 2) - y 0 / (1 - x 2 * y 0)) -
      (y 2 / (1 - x 1 * y 2) - y 0 / (1 - x 1 * y 0)) *
      (y 1 / (1 - x 2 * y 1) - y 0 / (1 - x 2 * y 0)) := by
    have hNeq : N = (fun i j : Fin 3 =>
      match i.val, j.val with
      | 0, _ => 1
      | 1, 0 => y 0 / (1 - x 1 * y 0) | 1, 1 => y 1 / (1 - x 1 * y 1) | 1, 2 => y 2 / (1 - x 1 * y 2)
      | 2, 0 => y 0 / (1 - x 2 * y 0) | 2, 1 => y 1 / (1 - x 2 * y 1) | 2, 2 => y 2 / (1 - x 2 * y 2)
      | _, _ => 0) := by
      funext i j
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => rfl | ⟨0, _⟩, ⟨1, _⟩ => rfl | ⟨0, _⟩, ⟨2, _⟩ => rfl
      | ⟨1, _⟩, ⟨0, _⟩ => rfl | ⟨1, _⟩, ⟨1, _⟩ => rfl | ⟨1, _⟩, ⟨2, _⟩ => rfl
      | ⟨2, _⟩, ⟨0, _⟩ => rfl | ⟨2, _⟩, ⟨1, _⟩ => rfl | ⟨2, _⟩, ⟨2, _⟩ => rfl
    rw [hNeq, det3M_first_row_ones]
  rw [hN, hcol_diff 1 1, hcol_diff 2 2, hcol_diff 1 2, hcol_diff 2 1]
  -- Step 4: combine the 2×2 Cauchy difference
  have h22 :
      (y 1 - y 0) / ((1 - x 1 * y 1) * (1 - x 1 * y 0)) *
      ((y 2 - y 0) / ((1 - x 2 * y 2) * (1 - x 2 * y 0))) -
      (y 2 - y 0) / ((1 - x 1 * y 2) * (1 - x 1 * y 0)) *
      ((y 1 - y 0) / ((1 - x 2 * y 1) * (1 - x 2 * y 0))) =
      ((y 1 - y 0) * (y 2 - y 0) * (x 2 - x 1) * (y 2 - y 1)) /
      (((1 - x 1 * y 0) * (1 - x 1 * y 1) * (1 - x 1 * y 2)) *
       ((1 - x 2 * y 0) * (1 - x 2 * y 1) * (1 - x 2 * y 2))) := by
    have hd11 := mul_ne_zero (hden 1 1) (hden 1 0)
    have hd22 := mul_ne_zero (hden 2 2) (hden 2 0)
    have hd12 := mul_ne_zero (hden 1 2) (hden 1 0)
    have hd21 := mul_ne_zero (hden 2 1) (hden 2 0)
    rw [div_mul_div _ _ _ _ hd11 hd22, div_mul_div _ _ _ _ hd12 hd21]
    have hsplit1 : (y 1 - y 0) * (y 2 - y 0) /
        ((1 - x 1 * y 1) * (1 - x 1 * y 0) * ((1 - x 2 * y 2) * (1 - x 2 * y 0))) =
        ((y 1 - y 0) * (y 2 - y 0) / ((1 - x 1 * y 0) * (1 - x 2 * y 0))) *
        (1 / ((1 - x 1 * y 1) * (1 - x 2 * y 2))) := by
      rw [div_mul_div _ _ _ _ (mul_ne_zero (hden 1 0) (hden 2 0)) (mul_ne_zero (hden 1 1) (hden 2 2)),
          mul_one]
      congr 1; ac_rfl
    have hsplit2 : (y 2 - y 0) * (y 1 - y 0) /
        ((1 - x 1 * y 2) * (1 - x 1 * y 0) * ((1 - x 2 * y 1) * (1 - x 2 * y 0))) =
        ((y 1 - y 0) * (y 2 - y 0) / ((1 - x 1 * y 0) * (1 - x 2 * y 0))) *
        (1 / ((1 - x 1 * y 2) * (1 - x 2 * y 1))) := by
      rw [div_mul_div _ _ _ _ (mul_ne_zero (hden 1 0) (hden 2 0)) (mul_ne_zero (hden 1 2) (hden 2 1)),
          mul_one, mul_comm (y 2 - y 0) (y 1 - y 0)]
      congr 1; ac_rfl
    rw [hsplit1, hsplit2, ← mul_sub]
    have hcauchy2 :
        1 / ((1 - x 1 * y 1) * (1 - x 2 * y 2)) - 1 / ((1 - x 1 * y 2) * (1 - x 2 * y 1)) =
        ((x 2 - x 1) * (y 2 - y 1)) /
        (((1 - x 1 * y 1) * (1 - x 2 * y 2)) * ((1 - x 1 * y 2) * (1 - x 2 * y 1))) := by
      rw [div_sub_div _ _ _ _ (mul_ne_zero (hden 1 1) (hden 2 2))
          (mul_ne_zero (hden 1 2) (hden 2 1)), one_mul', one_mul']
      congr 1
      simp only [sub_mul, mul_sub, one_mul', mul_one]
      simp only [sub_eq_add_neg, neg_add, neg_neg]
      have hquad : x 1 * y 2 * (x 2 * y 1) = x 1 * y 1 * (x 2 * y 2) := by ac_rfl
      rw [hquad]
      have h1 : (1 : K) + -(1 : K) = 0 := add_neg_cancel' 1
      have h2 : x 1 * y 1 * (x 2 * y 2) + -(x 1 * y 1 * (x 2 * y 2)) = 0 := add_neg_cancel' _
      calc 1 + -(x 1 * y 2) + (-(x 2 * y 1) + x 1 * y 1 * (x 2 * y 2)) +
           (-1 + x 1 * y 1 + (x 2 * y 2 + -(x 1 * y 1 * (x 2 * y 2))))
          = (1 + -1) + (x 1 * y 1 * (x 2 * y 2) + -(x 1 * y 1 * (x 2 * y 2))) +
            (x 2 * y 2 + -(x 1 * y 2) + (-(x 2 * y 1) + x 1 * y 1)) := by ac_rfl
        _ = x 2 * y 2 + -(x 1 * y 2) + (-(x 2 * y 1) + x 1 * y 1) := by rw [h1, h2, add_zero, zero_add']
    rw [hcauchy2, div_mul_div _ _ _ _ (mul_ne_zero (hden 1 0) (hden 2 0))
        (mul_ne_zero (mul_ne_zero (hden 1 1) (hden 2 2)) (mul_ne_zero (hden 1 2) (hden 2 1)))]
    congr 1 <;> ac_rfl
  rw [h22]
  simp only [r, c, Fin.isValue, ↓reduceIte, Fin.reduceEq, one_mul']
  have hrow0 : (1 / (1 - x 0 * y 0)) * (1 / (1 - x 0 * y 1)) * (1 / (1 - x 0 * y 2)) =
      1 / ((1 - x 0 * y 0) * (1 - x 0 * y 1) * (1 - x 0 * y 2)) := by
    rw [div_mul_div _ _ _ _ (hden 0 0) (hden 0 1),
        div_mul_div _ _ _ _ (mul_ne_zero (hden 0 0) (hden 0 1)) (hden 0 2),
        mul_one, mul_one]
  rw [hrow0, mul_assoc ((x 1 - x 0) * (x 2 - x 0)),
      div_mul_div _ _ _ _ (mul_ne_zero (mul_ne_zero (hden 0 0) (hden 0 1)) (hden 0 2))
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (hden 1 0) (hden 1 1)) (hden 1 2))
                     (mul_ne_zero (mul_ne_zero (hden 2 0) (hden 2 1)) (hden 2 2))),
      one_mul', mul_div_assoc]
  congr 1 <;> ac_rfl

/-- Strict positivity of the 3×3 Cauchy determinant (`mixed-products.tex` §2). -/
theorem cauchy_det3_pos {x y : Fin 3 → K}
    (hx01 : x 0 < x 1) (hx12 : x 1 < x 2)
    (hy01 : y 0 < y 1) (hy12 : y 1 < y 2)
    (hden : ∀ i j : Fin 3, 0 < 1 - x i * y j) :
    0 < det3M (fun i j => 1 / (1 - x i * y j)) := by
  rw [cauchy_det3_eq x y (fun i j => ne_of_gt (hden i j))]
  have hx02 : x 0 < x 2 := lt_trans hx01 hx12
  have hy02 : y 0 < y 2 := lt_trans hy01 hy12
  have hnum : 0 < (x 1 - x 0) * (x 2 - x 0) * (x 2 - x 1) *
      ((y 1 - y 0) * (y 2 - y 0) * (y 2 - y 1)) :=
    mul_pos (mul_pos (mul_pos (sub_pos.mpr hx01) (sub_pos.mpr hx02)) (sub_pos.mpr hx12))
            (mul_pos (mul_pos (sub_pos.mpr hy01) (sub_pos.mpr hy02)) (sub_pos.mpr hy12))
  have hden_pos : 0 < ((1 - x 0 * y 0) * (1 - x 0 * y 1) * (1 - x 0 * y 2)) *
      ((1 - x 1 * y 0) * (1 - x 1 * y 1) * (1 - x 1 * y 2)) *
      ((1 - x 2 * y 0) * (1 - x 2 * y 1) * (1 - x 2 * y 2)) :=
    mul_pos (mul_pos (mul_pos (mul_pos (hden 0 0) (hden 0 1)) (hden 0 2))
                     (mul_pos (mul_pos (hden 1 0) (hden 1 1)) (hden 1 2)))
            (mul_pos (mul_pos (hden 2 0) (hden 2 1)) (hden 2 2))
  exact div_pos hnum hden_pos

/-- Exact 3×3 centered Cauchy kernel determinant (`mixed-products.tex` §2):
    since `1/(1 - x_i y_j) - 1 = x_i y_j / (1 - x_i y_j)`, factoring `x_i` from row `i`
    and `y_j` from col `j` yields `(x₀ x₁ x₂)(y₀ y₁ y₂) det3M(1/(1 - x_i y_j))`. -/
theorem schur_centered_det3_eq (x y : Fin 3 → K)
    (hden : ∀ i j : Fin 3, 1 - x i * y j ≠ 0) :
    det3M (fun i j => 1 / (1 - x i * y j) - 1) =
      (x 0 * x 1 * x 2) * (y 0 * y 1 * y 2) * det3M (fun i j => 1 / (1 - x i * y j)) := by
  have hentry : (fun i j : Fin 3 => 1 / (1 - x i * y j) - 1) =
      (fun i j : Fin 3 => x i * y j * (1 / (1 - x i * y j))) := by
    funext i j
    have hd := hden i j
    have hsub : 1 / (1 - x i * y j) - (1 - x i * y j) / (1 - x i * y j) =
        x i * y j * (1 / (1 - x i * y j)) := by
      rw [← sub_div]
      have hnum : (1 : K) - (1 - x i * y j) = x i * y j := by
        rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, ← add_assoc,
            add_neg_cancel', zero_add']
      rw [hnum, mul_div_assoc, mul_one]
    rwa [div_self hd] at hsub
  rw [hentry, det3M_mul_row_col]

/-- Strict positivity of the 3×3 centered Cauchy kernel determinant (`mixed-products.tex` §2). -/
theorem schur_centered_det3_pos {x y : Fin 3 → K}
    (hx0 : 0 < x 0) (hx01 : x 0 < x 1) (hx12 : x 1 < x 2)
    (hy0 : 0 < y 0) (hy01 : y 0 < y 1) (hy12 : y 1 < y 2)
    (hden : ∀ i j : Fin 3, 0 < 1 - x i * y j) :
    0 < det3M (fun i j => 1 / (1 - x i * y j) - 1) := by
  rw [schur_centered_det3_eq x y (fun i j => ne_of_gt (hden i j))]
  have hx1 : 0 < x 1 := lt_trans hx0 hx01
  have hx2 : 0 < x 2 := lt_trans hx1 hx12
  have hy1 : 0 < y 1 := lt_trans hy0 hy01
  have hy2 : 0 < y 2 := lt_trans hy1 hy12
  exact mul_pos (mul_pos (mul_pos (mul_pos hx0 hx1) hx2) (mul_pos (mul_pos hy0 hy1) hy2))
                (cauchy_det3_pos hx01 hx12 hy01 hy12 hden)

/-- Concrete 4×4 sign-flip diagonal matrix `S = diag(1, 1, -1, -1)` for `mixed-products.tex` §4. -/
def signFlip4 : Mat4 K := fun i j =>
  match i.val, j.val with
  | 0, 0 | 1, 1 => 1
  | 2, 2 | 3, 3 => -(1 : K)
  | _, _ => 0

/-- Off-diagonal 2×2 block projection `[[0, B], [C, 0]]` of a 4×4 matrix. -/
def offDiagBlock4 (X : Mat4 K) : Mat4 K := fun i j =>
  match i.val, j.val with
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, 2 | 2, 3 | 3, 2 | 3, 3 => 0
  | _, _ => X i j

/-- Exact 4×4 sign-flip pinching identity (`mixed-products.tex` §4 Rains bound):
    `(X - S X S) / 2 = [[0, B], [C, 0]]`. -/
theorem block_offdiag_sign_flip_avg (X : Mat4 K) (i j : Fin 4) :
    (X i j - matMul4 (matMul4 signFlip4 X) signFlip4 i j) / ofNat K 2 = offDiagBlock4 X i j := by
  have h2ne : ofNat K 2 ≠ 0 := ne_of_gt (ofNat_pos (K := K) (n := 2) (by omega))
  have h2eq : ∀ x : K, (x - -x) / ofNat K 2 = x := by
    intro x
    rw [sub_eq_add_neg, neg_neg]
    have hmul : x + x = x * ofNat K 2 := by rw [ofNat2_eq, left_distrib, mul_one]
    rw [hmul, mul_div_cancel h2ne]
  have h0eq : ∀ x : K, (x - x) / ofNat K 2 = 0 := by
    intro x; rw [sub_self, zero_div]
  have hL : ∀ (r c : Fin 4), matMul4 signFlip4 X r c =
      match r.val with
      | 0 | 1 => X r c
      | _ => -(X r c) := by
    intro r c
    match r with
    | ⟨0, _⟩ =>
        change 1 * X 0 c + 0 * X 1 c + 0 * X 2 c + 0 * X 3 c = X 0 c
        rw [one_mul', zero_mul, zero_mul, zero_mul, add_zero, add_zero, add_zero]
    | ⟨1, _⟩ =>
        change 0 * X 0 c + 1 * X 1 c + 0 * X 2 c + 0 * X 3 c = X 1 c
        rw [zero_mul, one_mul', zero_mul, zero_mul, zero_add', add_zero, add_zero]
    | ⟨2, _⟩ =>
        change 0 * X 0 c + 0 * X 1 c + -(1 : K) * X 2 c + 0 * X 3 c = -(X 2 c)
        rw [zero_mul, zero_mul, zero_mul, add_zero, zero_add', zero_add', neg_mul, one_mul']
    | ⟨3, _⟩ =>
        change 0 * X 0 c + 0 * X 1 c + 0 * X 2 c + -(1 : K) * X 3 c = -(X 3 c)
        rw [zero_mul, zero_mul, zero_mul, add_zero, add_zero, zero_add', neg_mul, one_mul']
  have hR : ∀ (Y : Mat4 K) (r c : Fin 4), matMul4 Y signFlip4 r c =
      match c.val with
      | 0 | 1 => Y r c
      | _ => -(Y r c) := by
    intro Y r c
    match c with
    | ⟨0, _⟩ =>
        change Y r 0 * 1 + Y r 1 * 0 + Y r 2 * 0 + Y r 3 * 0 = Y r 0
        rw [mul_one, mul_zero, mul_zero, mul_zero, add_zero, add_zero, add_zero]
    | ⟨1, _⟩ =>
        change Y r 0 * 0 + Y r 1 * 1 + Y r 2 * 0 + Y r 3 * 0 = Y r 1
        rw [mul_zero, mul_one, mul_zero, mul_zero, zero_add', add_zero, add_zero]
    | ⟨2, _⟩ =>
        change Y r 0 * 0 + Y r 1 * 0 + Y r 2 * -(1 : K) + Y r 3 * 0 = -(Y r 2)
        rw [mul_zero, mul_zero, mul_zero, add_zero, zero_add', zero_add', mul_neg, mul_one]
    | ⟨3, _⟩ =>
        change Y r 0 * 0 + Y r 1 * 0 + Y r 2 * 0 + Y r 3 * -(1 : K) = -(Y r 3)
        rw [mul_zero, mul_zero, mul_zero, add_zero, add_zero, zero_add', mul_neg, mul_one]
  rw [hR, hL]
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => exact h0eq (X 0 0)
  | ⟨0, _⟩, ⟨1, _⟩ => exact h0eq (X 0 1)
  | ⟨0, _⟩, ⟨2, _⟩ => exact h2eq (X 0 2)
  | ⟨0, _⟩, ⟨3, _⟩ => exact h2eq (X 0 3)
  | ⟨1, _⟩, ⟨0, _⟩ => exact h0eq (X 1 0)
  | ⟨1, _⟩, ⟨1, _⟩ => exact h0eq (X 1 1)
  | ⟨1, _⟩, ⟨2, _⟩ => exact h2eq (X 1 2)
  | ⟨1, _⟩, ⟨3, _⟩ => exact h2eq (X 1 3)
  | ⟨2, _⟩, ⟨0, _⟩ => exact h2eq (X 2 0)
  | ⟨2, _⟩, ⟨1, _⟩ => exact h2eq (X 2 1)
  | ⟨2, _⟩, ⟨2, _⟩ => simp only [neg_neg]; exact h0eq (X 2 2)
  | ⟨2, _⟩, ⟨3, _⟩ => simp only [neg_neg]; exact h0eq (X 2 3)
  | ⟨3, _⟩, ⟨0, _⟩ => exact h2eq (X 3 0)
  | ⟨3, _⟩, ⟨1, _⟩ => exact h2eq (X 3 1)
  | ⟨3, _⟩, ⟨2, _⟩ => simp only [neg_neg]; exact h0eq (X 3 2)
  | ⟨3, _⟩, ⟨3, _⟩ => simp only [neg_neg]; exact h0eq (X 3 3)

/-- Induced unitarily invariant off-diagonal block norm bound (`mixed-products.tex` §4):
    for any seminorm `N` on 4×4 matrices that is homogeneous of degree `1/2`, subadditive,
    and invariant under `X ↦ -S X S`, we have `N([[0, B], [C, 0]]) ≤ N(X)`. -/
theorem rains_offdiag_norm_le {N : Mat4 K → K} (X : Mat4 K)
    (hScale : ∀ A : Mat4 K, N (fun i j => A i j / ofNat K 2) = N A / ofNat K 2)
    (hSub : ∀ A B : Mat4 K, N (fun i j => A i j + B i j) ≤ N A + N B)
    (hFlip : N (fun i j => -(matMul4 (matMul4 signFlip4 X) signFlip4 i j)) = N X) :
    N (offDiagBlock4 X) ≤ N X := by
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (K := K) (n := 2) (by omega)
  have h2ne : ofNat K 2 ≠ 0 := ne_of_gt h2pos
  have heq : offDiagBlock4 X =
      fun i j => (X i j + -(matMul4 (matMul4 signFlip4 X) signFlip4 i j)) / ofNat K 2 := by
    funext i j
    rw [← sub_eq_add_neg]
    exact (block_offdiag_sign_flip_avg X i j).symm
  rw [heq, hScale]
  have hle : N (fun i j => X i j + -(matMul4 (matMul4 signFlip4 X) signFlip4 i j)) ≤ N X + N X := by
    have h := hSub X (fun i j => -(matMul4 (matMul4 signFlip4 X) signFlip4 i j))
    rwa [hFlip] at h
  have hdiv : N (fun i j => X i j + -(matMul4 (matMul4 signFlip4 X) signFlip4 i j)) / ofNat K 2 ≤
      (N X + N X) / ofNat K 2 :=
    div_le_div_of_nonneg_right hle h2pos
  have h2x : (N X + N X) / ofNat K 2 = N X := by
    have hmul : N X + N X = N X * ofNat K 2 := by rw [ofNat2_eq, left_distrib, mul_one]
    rw [hmul, mul_div_cancel h2ne]
  rwa [h2x] at hdiv

end STP3x3AndRains

end TwoQubitREE
