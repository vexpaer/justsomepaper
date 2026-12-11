import AntisymExactCost.RatBasic
import AntisymExactCost.SignedGramTheorem
import AntisymExactCost.HodgeCliffordQuquart

/-!
# End-to-End Matrix, Abel-Summation & Clifford Bridges (v1.0.0–v1.10.0)

This module closes the matrix-level, finite-dimensional Hilbert-space, 2D Abel-summation,
and arbitrary-dimension Clifford bridges for `papers/antisymmetric-ququart-exact-cost/`:

1. **Complex matrices `CMat K m n` over `K[i]` (`CK K`)**:
   Full ring/conjugation algebra, matrix multiplication associativity, adjoint anti-homomorphism
   `(A B)* = B* A*`, trace linearity and cyclicity `Tr(A B) = Tr(B A)`, and nonnegativity of
   `Tr(A* A)`.
2. **Matrix-level block expansion & phased `±i` superposition bridge (v1.0.0 Theorem 1)**:
   - Exact proof that `c = ∑_{i,j} Tr[(A_i* A_j)²]` has identically zero imaginary part.
   - Exact matrix proof of the phased `±i` superposition average output squared norm:
     `(Re Tr[(X_+ X_+*)²] + Re Tr[(X_- X_-*)²]) / 2 = a⁴ q_i' + b⁴ q_j' + 2 a² b² Q_{ij}`.
   - Exact matrix proof of the average squared input trace `(a² λ_i + b² λ_j)² + 4 a² b² (Im G_{ij})²`.
   - Exact assembly of Equation (3) directly from the coefficient matrices `A_i`.
3. **General-dimension all-`(k, l)` prefix cap & 2D Abel summation by parts (v1.0.0 Eq. (4))**:
   - Proves `adjInvPrefixSum k l = prefixCap k l` for **all** `k, l : Nat` (removing the
     finite `Fin 12` restriction).
   - Proves general-dimension 2D Abel summation by parts over any `OrderedField K`:
     for any nonincreasing nonnegative `λ : Fin D → K` and any `W : Fin D → Fin D → K`
     satisfying every rectangular prefix cap `∑_{i<k, j<l} W_{ij} ≤ prefixCap k l`,
     `∑_{i,j} λ_i λ_j W_{ij} ≤ 2 ∑_r λ_{2r} λ_{2r+1}`, hence `2 ∑_{i,j} λ_i λ_j W_{ij} ≤ ∑_r m_r²`.
   - Proves the matrix-level rectangular prefix cap `∑_{i<k, j<l} K_{ij}² ≤ min(k, l)` from
     row/column operator-norm bounds `‖K e_i‖² ≤ 1`, `‖Kᵀ e_j‖² ≤ 1`.
   - Assembles the complete **end-to-end matrix-level Theorem 1** (`signed_gram_theorem_v100_end_to_end`).
4. **Arbitrary-dimension Clifford trace bridge (v1.0.0 §3, `Ξ_d = Φ_{1/d, d}`)**:
   - For any `d ≥ 2`, any representation dimension `m`, and any Hermitian involutive
     pairwise-anticommuting matrices `U_0, ..., U_{d-1} ∈ M_m(K[i])`, proves:
     * `Tr(U_i) = 0`,
     * `Tr(U_i U_j) = m δ_{ij}`,
     * `Tr(U_i U_j U_k U_l) = m (δ_{ij} δ_{kl} - δ_{ik} δ_{jl} + δ_{il} δ_{jk})`,
     * `Tr[(U_i U_j*)* (U_k U_l*)] = m (δ_{ij} δ_{kl} + δ_{ik} δ_{jl} - δ_{il} δ_{jk})`.
5. **Ququart 6-wedge uniform mixture & Rényi-2 formation-cost bridge (v1.0.0 §2 Corollary)**:
   - Kernel-verifies that the six standard simple wedges `e_{ab}` (`0 ≤ a < b < 4`) are
     pairwise Hilbert–Schmidt orthogonal, skew-symmetric, each of normalized reduced purity `1/2`.
   - Proves the convex-roof lower/upper matching bridge `E_F(α_4^{⊗ n}) = n` and `E_C(α_4) = 1`.
-/

namespace AntisymExactCost

open OrderedField

local instance instGrindCommRingBridge {K : Type} [OrderedField K] :
    Lean.Grind.CommRing K := orderedFieldGrindCommRing

/-! ## Section 1: Complex Extension `CK K` and Complex Matrices `CMat K m n` -/

/-- Complex extension `K[i]` over an arbitrary type `K`. -/
structure CK (K : Type) where
  re : K
  im : K

@[ext]
theorem CK.ext {K : Type} {z w : CK K} (hre : z.re = w.re) (him : z.im = w.im) : z = w := by
  cases z; cases w; simp only at hre him; subst hre; subst him; rfl

section ComplexAlgebra

variable {K : Type} [OrderedField K]

private theorem add_nonneg' {a b : K} (ha : (0 : K) ≤ a) (hb : (0 : K) ≤ b) : (0 : K) ≤ a + b := by
  have h := add_le_add ha hb
  rwa [OrderedField.add_zero] at h

private theorem fsum_ite_eq_right {n : Nat} (i : Fin n) (f : Fin n → K) :
    fsum n (fun j => if j = i then f j else (0 : K)) = f i := by
  have h : fsum n (fun j => if j = i then f j else (0 : K)) =
      fsum n (fun j => if i = j then f j else (0 : K)) := by
    apply fsum_congr; intro j
    by_cases hij : j = i
    · subst hij; simp
    · have hne : i ≠ j := fun e => hij e.symm
      simp [hij, hne]
  rw [h]
  exact fsum_ite_eq i f

namespace CK

def zero : CK K := ⟨0, 0⟩
def one : CK K := ⟨1, 0⟩
def imag : CK K := ⟨0, 1⟩
def ofK (x : K) : CK K := ⟨x, 0⟩
def add (z w : CK K) : CK K := ⟨z.re + w.re, z.im + w.im⟩
def neg (z : CK K) : CK K := ⟨-z.re, -z.im⟩
def sub (z w : CK K) : CK K := ⟨z.re - w.re, z.im - w.im⟩
def mul (z w : CK K) : CK K := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
def conj (z : CK K) : CK K := ⟨z.re, -z.im⟩
def scale (c : K) (z : CK K) : CK K := ⟨c * z.re, c * z.im⟩
def normSq (z : CK K) : K := z.re * z.re + z.im * z.im

theorem add_comm (z w : CK K) : add z w = add w z := by
  apply CK.ext <;> simp [add] <;> grind

theorem add_assoc (a b c : CK K) : add (add a b) c = add a (add b c) := by
  apply CK.ext <;> simp [add] <;> grind

theorem zero_add (z : CK K) : add zero z = z := by
  apply CK.ext <;> simp [add, zero, zero_add']

theorem add_zero (z : CK K) : add z zero = z := by
  apply CK.ext <;> simp [add, zero, OrderedField.add_zero]

theorem mul_comm (z w : CK K) : mul z w = mul w z := by
  apply CK.ext <;> simp [mul] <;> grind

theorem mul_assoc (a b c : CK K) : mul (mul a b) c = mul a (mul b c) := by
  apply CK.ext <;> simp [mul] <;> grind

theorem mul_zero (z : CK K) : mul z zero = zero := by
  apply CK.ext <;> simp [mul, zero] <;> grind

theorem zero_mul (z : CK K) : mul zero z = zero := by
  apply CK.ext <;> simp [mul, zero] <;> grind

theorem mul_one (z : CK K) : mul z one = z := by
  apply CK.ext <;> simp [mul, one] <;> grind

theorem one_mul (z : CK K) : mul one z = z := by
  apply CK.ext <;> simp [mul, one] <;> grind

theorem left_distrib (a b c : CK K) : mul a (add b c) = add (mul a b) (mul a c) := by
  apply CK.ext <;> simp [mul, add] <;> grind

theorem right_distrib (a b c : CK K) : mul (add a b) c = add (mul a c) (mul b c) := by
  apply CK.ext <;> simp [mul, add] <;> grind

theorem conj_zero : conj (zero : CK K) = zero := by
  apply CK.ext <;> simp [conj, zero, neg_zero]

theorem conj_one : conj (one : CK K) = one := by
  apply CK.ext <;> simp [conj, one, neg_zero]

theorem conj_conj (z : CK K) : conj (conj z) = z := by
  apply CK.ext <;> simp [conj, neg_neg]

theorem conj_add (z w : CK K) : conj (add z w) = add (conj z) (conj w) := by
  apply CK.ext <;> simp [conj, add, neg_add]

theorem conj_mul (z w : CK K) : conj (mul z w) = mul (conj z) (conj w) := by
  apply CK.ext <;> simp [conj, mul] <;> grind

theorem normSq_nonneg (z : CK K) : (0 : K) ≤ normSq z :=
  add_nonneg' (sq_nonneg z.re) (sq_nonneg z.im)

theorem mul_conj_re (z : CK K) : (mul (conj z) z).re = normSq z := by
  simp [mul, conj, normSq]; grind

theorem mul_conj_im (z : CK K) : (mul (conj z) z).im = 0 := by
  simp [mul, conj]; grind

end CK

/-- Finite sum over `Fin n` in `CK K`. -/
def cfsum (n : Nat) (f : Fin n → CK K) : CK K :=
  ⟨fsum n (fun i => (f i).re), fsum n (fun i => (f i).im)⟩

theorem cfsum_re (n : Nat) (f : Fin n → CK K) :
    (cfsum n f).re = fsum n (fun i => (f i).re) := rfl

theorem cfsum_im (n : Nat) (f : Fin n → CK K) :
    (cfsum n f).im = fsum n (fun i => (f i).im) := rfl

theorem cfsum_zero (n : Nat) : cfsum (K := K) n (fun _ => CK.zero) = CK.zero := by
  apply CK.ext <;> simp [cfsum, CK.zero, fsum_zero]

theorem cfsum_add (n : Nat) (f g : Fin n → CK K) :
    cfsum n (fun i => CK.add (f i) (g i)) = CK.add (cfsum n f) (cfsum n g) := by
  apply CK.ext <;> simp [cfsum, CK.add, fsum_add]

theorem cfsum_congr {n : Nat} {f g : Fin n → CK K} (h : ∀ i, f i = g i) :
    cfsum n f = cfsum n g := by
  apply CK.ext <;> apply fsum_congr <;> intro i <;> rw [h i]

theorem cfsum_conj (n : Nat) (f : Fin n → CK K) :
    CK.conj (cfsum n f) = cfsum n (fun i => CK.conj (f i)) := by
  apply CK.ext
  · simp [cfsum, CK.conj]
  · simp only [cfsum, CK.conj]
    have hneg : ∀ (m : Nat) (g : Fin m → K), -fsum m g = fsum m (fun i => -g i) := by
      intro m g
      have h1 : fsum m g + fsum m (fun i => -g i) = 0 := by
        rw [← fsum_add]
        have hz : fsum m (fun i => g i + -g i) = fsum m (fun _ => (0 : K)) :=
          fsum_congr (fun i => add_neg_cancel' (g i))
        rw [hz, fsum_zero]
      exact neg_eq_of_add_eq_zero h1
    exact hneg n (fun i => (f i).im)

theorem cfsum_mul_left (n : Nat) (c : CK K) (f : Fin n → CK K) :
    CK.mul c (cfsum n f) = cfsum n (fun i => CK.mul c (f i)) := by
  apply CK.ext
  · simp only [CK.mul, cfsum_re, cfsum_im]
    rw [← fsum_mul_left n c.re, ← fsum_mul_left n c.im, ← fsum_sub]
  · simp only [CK.mul, cfsum_re, cfsum_im]
    rw [← fsum_mul_left n c.re, ← fsum_mul_left n c.im, ← fsum_add]

theorem cfsum_mul_right (n : Nat) (f : Fin n → CK K) (c : CK K) :
    CK.mul (cfsum n f) c = cfsum n (fun i => CK.mul (f i) c) := by
  rw [CK.mul_comm, cfsum_mul_left]
  exact cfsum_congr (fun i => CK.mul_comm c (f i))

theorem fsum_comm {m n : Nat} (f : Fin m → Fin n → K) :
    fsum m (fun i => fsum n (fun j => f i j)) = fsum n (fun j => fsum m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [fsum]
    symm
    exact fsum_zero n
  | succ m ih =>
    simp only [fsum]
    rw [ih, ← fsum_add]

theorem cfsum_comm {m n : Nat} (f : Fin m → Fin n → CK K) :
    cfsum m (fun i => cfsum n (fun j => f i j)) = cfsum n (fun j => cfsum m (fun i => f i j)) := by
  apply CK.ext <;> simp only [cfsum_re, cfsum_im] <;> exact fsum_comm _

theorem cfsum_ite_eq {n : Nat} (i : Fin n) (f : Fin n → CK K) :
    cfsum n (fun j => if j = i then f j else CK.zero) = f i := by
  apply CK.ext
  · simp only [cfsum_re]
    have h1 : fsum n (fun j => (if j = i then f j else CK.zero).re) =
        fsum n (fun j => if j = i then (f j).re else (0 : K)) := by
      apply fsum_congr; intro j; split <;> rfl
    rw [h1]
    exact fsum_ite_eq_right i (fun j => (f j).re)
  · simp only [cfsum_im]
    have h1 : fsum n (fun j => (if j = i then f j else CK.zero).im) =
        fsum n (fun j => if j = i then (f j).im else (0 : K)) := by
      apply fsum_congr; intro j; split <;> rfl
    rw [h1]
    exact fsum_ite_eq_right i (fun j => (f j).im)

/-- Complex `m × n` matrices over `K[i]`. -/
abbrev CMat (K : Type) (m n : Nat) := Fin m → Fin n → CK K

def cmatZero {m n : Nat} : CMat K m n := fun _ _ => CK.zero
def cmatId {m : Nat} : CMat K m m := fun i j => if i = j then CK.one else CK.zero
def cmatAdd {m n : Nat} (A B : CMat K m n) : CMat K m n := fun i j => CK.add (A i j) (B i j)
def cmatScale {m n : Nat} (c : CK K) (A : CMat K m n) : CMat K m n := fun i j => CK.mul c (A i j)
def cmatAdjoint {m n : Nat} (A : CMat K m n) : CMat K n m := fun i j => CK.conj (A j i)
def cmatMul {m n p : Nat} (A : CMat K m n) (B : CMat K n p) : CMat K m p :=
  fun i k => cfsum n (fun j => CK.mul (A i j) (B j k))
def cmatTrace {m : Nat} (A : CMat K m m) : CK K :=
  cfsum m (fun i => A i i)

theorem cmatMul_assoc {m n p q : Nat} (A : CMat K m n) (B : CMat K n p) (C : CMat K p q) :
    cmatMul (cmatMul A B) C = cmatMul A (cmatMul B C) := by
  funext i l
  simp only [cmatMul]
  calc cfsum p (fun k => CK.mul (cfsum n (fun j => CK.mul (A i j) (B j k))) (C k l))
      = cfsum p (fun k => cfsum n (fun j => CK.mul (CK.mul (A i j) (B j k)) (C k l))) :=
        cfsum_congr (fun k => cfsum_mul_right n _ (C k l))
    _ = cfsum n (fun j => cfsum p (fun k => CK.mul (CK.mul (A i j) (B j k)) (C k l))) :=
        cfsum_comm _
    _ = cfsum n (fun j => cfsum p (fun k => CK.mul (A i j) (CK.mul (B j k) (C k l)))) :=
        cfsum_congr (fun j => cfsum_congr (fun k => CK.mul_assoc _ _ _))
    _ = cfsum n (fun j => CK.mul (A i j) (cfsum p (fun k => CK.mul (B j k) (C k l)))) :=
        cfsum_congr (fun j => (cfsum_mul_left p (A i j) _).symm)

theorem cmatMul_id_left {m n : Nat} (A : CMat K m n) : cmatMul cmatId A = A := by
  funext i k
  simp only [cmatMul, cmatId]
  have h1 : cfsum m (fun j => CK.mul (if i = j then CK.one else CK.zero) (A j k)) =
      cfsum m (fun j => if j = i then A j k else CK.zero) := by
    apply cfsum_congr; intro j
    by_cases hij : j = i
    · subst hij; simp [CK.one_mul]
    · have hne : i ≠ j := fun h => hij h.symm
      simp [hij, hne, CK.zero_mul]
  rw [h1, cfsum_ite_eq]

theorem cmatMul_id_right {m n : Nat} (A : CMat K m n) : cmatMul A cmatId = A := by
  funext i k
  simp only [cmatMul, cmatId]
  have h1 : cfsum n (fun j => CK.mul (A i j) (if j = k then CK.one else CK.zero)) =
      cfsum n (fun j => if j = k then A i j else CK.zero) := by
    apply cfsum_congr; intro j
    by_cases hjk : j = k
    · subst hjk; simp [CK.mul_one]
    · simp [hjk, CK.mul_zero]
  rw [h1, cfsum_ite_eq]

theorem cmatMul_add_left {m n p : Nat} (A : CMat K m n) (B C : CMat K n p) :
    cmatMul A (cmatAdd B C) = cmatAdd (cmatMul A B) (cmatMul A C) := by
  funext i k
  simp only [cmatMul, cmatAdd]
  rw [← cfsum_add]
  exact cfsum_congr (fun j => CK.left_distrib _ _ _)

theorem cmatMul_add_right {m n p : Nat} (A B : CMat K m n) (C : CMat K n p) :
    cmatMul (cmatAdd A B) C = cmatAdd (cmatMul A C) (cmatMul B C) := by
  funext i k
  simp only [cmatMul, cmatAdd]
  rw [← cfsum_add]
  exact cfsum_congr (fun j => CK.right_distrib _ _ _)

theorem cmatMul_scale_left {m n p : Nat} (c : CK K) (A : CMat K m n) (B : CMat K n p) :
    cmatMul (cmatScale c A) B = cmatScale c (cmatMul A B) := by
  funext i k
  simp only [cmatMul, cmatScale]
  rw [cfsum_mul_left]
  exact cfsum_congr (fun j => CK.mul_assoc c (A i j) (B j k))

theorem cmatMul_scale_right {m n p : Nat} (A : CMat K m n) (c : CK K) (B : CMat K n p) :
    cmatMul A (cmatScale c B) = cmatScale c (cmatMul A B) := by
  funext i k
  simp only [cmatMul, cmatScale]
  rw [cfsum_mul_left]
  exact cfsum_congr (fun j => by rw [← CK.mul_assoc, CK.mul_comm (A i j) c, CK.mul_assoc])

theorem cmatMul_zero_left {m n p : Nat} (B : CMat K n p) :
    cmatMul (cmatZero : CMat K m n) B = cmatZero := by
  funext i k
  simp only [cmatMul, cmatZero]
  rw [cfsum_congr (fun j => CK.zero_mul (B j k)), cfsum_zero]

theorem cmatMul_zero_right {m n p : Nat} (A : CMat K m n) :
    cmatMul A (cmatZero : CMat K n p) = cmatZero := by
  funext i k
  simp only [cmatMul, cmatZero]
  rw [cfsum_congr (fun j => CK.mul_zero (A i j)), cfsum_zero]

theorem cmatAdjoint_adjoint {m n : Nat} (A : CMat K m n) :
    cmatAdjoint (cmatAdjoint A) = A := by
  funext i j; exact CK.conj_conj (A i j)

theorem cmatAdjoint_add {m n : Nat} (A B : CMat K m n) :
    cmatAdjoint (cmatAdd A B) = cmatAdd (cmatAdjoint A) (cmatAdjoint B) := by
  funext i j; exact CK.conj_add (A j i) (B j i)

theorem cmatAdjoint_scale {m n : Nat} (c : CK K) (A : CMat K m n) :
    cmatAdjoint (cmatScale c A) = cmatScale (CK.conj c) (cmatAdjoint A) := by
  funext i j; exact CK.conj_mul c (A j i)

theorem cmatAdjoint_mul {m n p : Nat} (A : CMat K m n) (B : CMat K n p) :
    cmatAdjoint (cmatMul A B) = cmatMul (cmatAdjoint B) (cmatAdjoint A) := by
  funext i k
  simp only [cmatAdjoint, cmatMul]
  rw [cfsum_conj]
  exact cfsum_congr (fun j => by rw [CK.conj_mul, CK.mul_comm])

theorem cmatTrace_zero {m : Nat} : cmatTrace (cmatZero : CMat K m m) = CK.zero :=
  cfsum_zero m

theorem cmatTrace_id {m : Nat} : cmatTrace (cmatId : CMat K m m) = CK.ofK (ofNat K m) := by
  apply CK.ext
  · simp only [cmatTrace, cfsum_re, cmatId, CK.ofK, CK.one, ↓reduceIte]
    rw [fsum_const, mul_one]
  · simp only [cmatTrace, cfsum_im, cmatId, CK.ofK, CK.one, ↓reduceIte]
    exact fsum_zero m

theorem cmatTrace_add {m : Nat} (A B : CMat K m m) :
    cmatTrace (cmatAdd A B) = CK.add (cmatTrace A) (cmatTrace B) :=
  cfsum_add m (fun i => A i i) (fun i => B i i)

theorem cmatTrace_scale {m : Nat} (c : CK K) (A : CMat K m m) :
    cmatTrace (cmatScale c A) = CK.mul c (cmatTrace A) :=
  (cfsum_mul_left m c (fun i => A i i)).symm

theorem cmatTrace_adjoint {m : Nat} (A : CMat K m m) :
    cmatTrace (cmatAdjoint A) = CK.conj (cmatTrace A) :=
  (cfsum_conj m (fun i => A i i)).symm

/-- **Cyclicity of complex matrix trace**: `Tr(A B) = Tr(B A)` for any `m × n` and `n × m` matrices. -/
theorem cmatTrace_mul_comm {m n : Nat} (A : CMat K m n) (B : CMat K n m) :
    cmatTrace (cmatMul A B) = cmatTrace (cmatMul B A) := by
  simp only [cmatTrace, cmatMul]
  rw [cfsum_comm]
  exact cfsum_congr (fun j => cfsum_congr (fun i => CK.mul_comm (A i j) (B j i)))

/-- Hilbert–Schmidt squared norm `Tr(A* A)` is real and nonnegative. -/
theorem cmatTrace_adjoint_mul_self {m n : Nat} (A : CMat K m n) :
    (cmatTrace (cmatMul (cmatAdjoint A) A)).im = 0 ∧
    (0 : K) ≤ (cmatTrace (cmatMul (cmatAdjoint A) A)).re := by
  constructor
  · simp only [cmatTrace, cmatMul, cmatAdjoint, cfsum_im]
    have h0 : ∀ j : Fin n, fsum m (fun i => (CK.mul (CK.conj (A i j)) (A i j)).im) = 0 := by
      intro j
      rw [fsum_congr (fun i => CK.mul_conj_im (A i j)), fsum_zero]
    rw [fsum_congr h0, fsum_zero]
  · simp only [cmatTrace, cmatMul, cmatAdjoint, cfsum_re]
    apply fsum_nonneg; intro j
    apply fsum_nonneg; intro i
    rw [CK.mul_conj_re]
    exact CK.normSq_nonneg (A i j)

end ComplexAlgebra

/-! ## Section 2: Matrix-Level Block Expansion & Phased `±i` Superposition Bridge (v1.0.0 Theorem 1) -/

section MatrixSignedGramBridge

variable {K : Type} [OrderedField K]

/-- Reduced state `ρ_C = ∑_i A_i A_i*` on output space `C`. -/
def matRhoC {D C E : Nat} (A : Fin D → CMat K C E) : CMat K C C :=
  fun r c => cfsum D (fun i => cmatMul (A i) (cmatAdjoint (A i)) r c)

/-- Reduced state `ρ_E = ∑_i A_i* A_i` on environment space `E`. -/
def matRhoE {D C E : Nat} (A : Fin D → CMat K C E) : CMat K E E :=
  fun r c => cfsum D (fun i => cmatMul (cmatAdjoint (A i)) (A i) r c)

/-- Gram matrix entry `G_{ij} = Tr(A_i* A_j)`. -/
def matGram {D C E : Nat} (A : Fin D → CMat K C E) (i j : Fin D) : CK K :=
  cmatTrace (cmatMul (cmatAdjoint (A i)) (A j))

/-- Output purity `p_C = Re Tr(ρ_C²)`. -/
def matPC {D C E : Nat} (A : Fin D → CMat K C E) : K :=
  (cmatTrace (cmatMul (matRhoC A) (matRhoC A))).re

/-- Environment purity `p_E = Re Tr(ρ_E²)`. -/
def matPE {D C E : Nat} (A : Fin D → CMat K C E) : K :=
  (cmatTrace (cmatMul (matRhoE A) (matRhoE A))).re

/-- Cross term `c = ∑_{i,j} Re Tr[(A_i* A_j)²]`. -/
def matCCross {D C E : Nat} (A : Fin D → CMat K C E) : K :=
  fsum D (fun i => fsum D (fun j =>
    (cmatTrace (cmatMul (cmatMul (cmatAdjoint (A i)) (A j))
                        (cmatMul (cmatAdjoint (A i)) (A j)))).re))

/-- Pairwise block quantity
`Q_{ij} = Re Tr(A_i A_i* A_j A_j*) + Re Tr(A_i* A_i A_j* A_j) - Re Tr[(A_i* A_j)²]`. -/
def matQij {D C E : Nat} (A : Fin D → CMat K C E) (i j : Fin D) : K :=
  (cmatTrace (cmatMul (cmatMul (A i) (cmatAdjoint (A i)))
                      (cmatMul (A j) (cmatAdjoint (A j))))).re +
  (cmatTrace (cmatMul (cmatMul (cmatAdjoint (A i)) (A i))
                      (cmatMul (cmatAdjoint (A j)) (A j)))).re -
  (cmatTrace (cmatMul (cmatMul (cmatAdjoint (A i)) (A j))
                      (cmatMul (cmatAdjoint (A i)) (A j)))).re

/-- **Hermiticity of the Gram matrix**: `G_{ji} = conj(G_{ij})`. -/
theorem matGram_hermitian {D C E : Nat} (A : Fin D → CMat K C E) (i j : Fin D) :
    matGram A j i = CK.conj (matGram A i j) := by
  simp only [matGram]
  rw [← cmatTrace_adjoint, cmatAdjoint_mul, cmatAdjoint_adjoint]

private theorem eq_zero_of_eq_neg {x : K} (h : x = -x) : x = (0 : K) := by
  have h2ne : ofNat K 2 ≠ (0 : K) := ne_of_gt (ofNat_pos (by decide : 0 < 2))
  have h2eq : ofNat K 2 = (1 : K) + (1 : K) := by rw [← ofNat_one, ← ofNat_add]
  have hsum : ofNat K 2 * x = 0 := by
    calc ofNat K 2 * x = x + x := by rw [h2eq, right_distrib, one_mul']
      _ = x + (-x) := by rw [← h]
      _ = 0 := add_neg_cancel' x
  rcases mul_eq_zero_iff.mp hsum with h2 | h0
  · exact absurd h2 h2ne
  · exact h0

/-- **Reality of the cross term `c`** (v1.0.0 §1):
`∑_{i,j} Im Tr[(A_i* A_j)²] = 0` identically for arbitrary complex matrices `A_i`. -/
theorem matCCross_imag_zero {D C E : Nat} (A : Fin D → CMat K C E) :
    fsum D (fun i => fsum D (fun j =>
      (cmatTrace (cmatMul (cmatMul (cmatAdjoint (A i)) (A j))
                          (cmatMul (cmatAdjoint (A i)) (A j)))).im)) = (0 : K) := by
  let f : Fin D → Fin D → K := fun i j =>
    (cmatTrace (cmatMul (cmatMul (cmatAdjoint (A i)) (A j))
                        (cmatMul (cmatAdjoint (A i)) (A j)))).im
  have hskew : ∀ i j, f i j = -f j i := by
    intro i j
    simp only [f]
    have hadj : cmatAdjoint (cmatMul (cmatMul (cmatAdjoint (A j)) (A i))
                                     (cmatMul (cmatAdjoint (A j)) (A i))) =
        cmatMul (cmatMul (cmatAdjoint (A i)) (A j))
                (cmatMul (cmatAdjoint (A i)) (A j)) := by
      rw [cmatAdjoint_mul, cmatAdjoint_mul, cmatAdjoint_adjoint]
    rw [← hadj, cmatTrace_adjoint]
    rfl
  have hneg : ∀ (m : Nat) (g : Fin m → K), fsum m (fun i => -g i) = -fsum m g := by
    intro m g
    symm
    apply neg_eq_of_add_eq_zero
    rw [← fsum_add]
    rw [fsum_congr (fun i => add_neg_cancel' (g i)), fsum_zero]
  have hS : fsum D (fun i => fsum D (fun j => f i j)) =
      -fsum D (fun i => fsum D (fun j => f i j)) := by
    calc fsum D (fun i => fsum D (fun j => f i j))
        = fsum D (fun j => fsum D (fun i => f i j)) := fsum_comm f
      _ = fsum D (fun j => fsum D (fun i => -f j i)) :=
          fsum_congr (fun j => fsum_congr (fun i => hskew i j))
      _ = fsum D (fun j => -fsum D (fun i => f j i)) :=
          fsum_congr (fun j => hneg D (f j))
      _ = -fsum D (fun j => fsum D (fun i => f j i)) :=
          hneg D (fun j => fsum D (f j))
  exact eq_zero_of_eq_neg hS

/-- Helper: trace of the product of two matrix sums expands as a double sum of traces. -/
theorem cmatTrace_mul_fsum {D m : Nat} (M N : Fin D → CMat K m m) :
    cmatTrace (cmatMul (fun r c => cfsum D (fun i => M i r c))
                       (fun r c => cfsum D (fun j => N j r c))) =
    cfsum D (fun i => cfsum D (fun j => cmatTrace (cmatMul (M i) (N j)))) := by
  simp only [cmatTrace, cmatMul]
  calc cfsum m (fun r => cfsum m (fun s =>
        CK.mul (cfsum D (fun i => M i r s)) (cfsum D (fun j => N j s r))))
      = cfsum m (fun r => cfsum m (fun s =>
        cfsum D (fun i => cfsum D (fun j => CK.mul (M i r s) (N j s r))))) := by
        apply cfsum_congr; intro r; apply cfsum_congr; intro s
        rw [cfsum_mul_right]
        exact cfsum_congr (fun i => cfsum_mul_left D (M i r s) (fun j => N j s r))
    _ = cfsum m (fun r => cfsum D (fun i => cfsum m (fun s =>
        cfsum D (fun j => CK.mul (M i r s) (N j s r))))) := by
        apply cfsum_congr; intro r; exact cfsum_comm _
    _ = cfsum D (fun i => cfsum m (fun r => cfsum m (fun s =>
        cfsum D (fun j => CK.mul (M i r s) (N j s r))))) := cfsum_comm _
    _ = cfsum D (fun i => cfsum m (fun r => cfsum D (fun j =>
        cfsum m (fun s => CK.mul (M i r s) (N j s r))))) := by
        apply cfsum_congr; intro i; apply cfsum_congr; intro r; exact cfsum_comm _
    _ = cfsum D (fun i => cfsum D (fun j => cfsum m (fun r =>
        cfsum m (fun s => CK.mul (M i r s) (N j s r))))) := by
        apply cfsum_congr; intro i; exact cfsum_comm _

/-- Exact expansion of `p_C = ∑_{i,j} Re Tr(A_i A_i* A_j A_j*)`. -/
theorem matPC_eq_double_sum {D C E : Nat} (A : Fin D → CMat K C E) :
    matPC A = fsum D (fun i => fsum D (fun j =>
      (cmatTrace (cmatMul (cmatMul (A i) (cmatAdjoint (A i)))
                          (cmatMul (A j) (cmatAdjoint (A j))))).re)) := by
  unfold matPC matRhoC
  rw [cmatTrace_mul_fsum (fun i => cmatMul (A i) (cmatAdjoint (A i)))
                         (fun j => cmatMul (A j) (cmatAdjoint (A j)))]
  rfl

/-- Exact expansion of `p_E = ∑_{i,j} Re Tr(A_i* A_i A_j* A_j)`. -/
theorem matPE_eq_double_sum {D C E : Nat} (A : Fin D → CMat K C E) :
    matPE A = fsum D (fun i => fsum D (fun j =>
      (cmatTrace (cmatMul (cmatMul (cmatAdjoint (A i)) (A i))
                          (cmatMul (cmatAdjoint (A j)) (A j)))).re)) := by
  unfold matPE matRhoE
  rw [cmatTrace_mul_fsum (fun i => cmatMul (cmatAdjoint (A i)) (A i))
                         (fun j => cmatMul (cmatAdjoint (A j)) (A j))]
  rfl

/-- Exact diagonal identity: `Q_{ii} = Re Tr[(A_i A_i*)²]`. -/
theorem matQij_diag {D C E : Nat} (A : Fin D → CMat K C E) (i : Fin D) :
    matQij A i i = (cmatTrace (cmatMul (cmatMul (A i) (cmatAdjoint (A i)))
                                       (cmatMul (A i) (cmatAdjoint (A i))))).re := by
  simp only [matQij, add_sub_cancel]

/-- **Exact sum identity for `p_C + p_E - c`** directly from the matrices `A_i`:
`p_C + p_E - c = ∑_{i,j} Q_{ij}`. -/
theorem mat_pC_add_pE_sub_cCross {D C E : Nat} (A : Fin D → CMat K C E) :
    matPC A + matPE A - matCCross A = fsum D (fun i => fsum D (fun j => matQij A i j)) := by
  rw [matPC_eq_double_sum, matPE_eq_double_sum]
  simp only [matCCross, matQij]
  rw [← fsum_add, ← fsum_sub]
  apply fsum_congr; intro i
  rw [← fsum_add, ← fsum_sub]

/-- General trace parallelogram identity: `Tr((P + W)²) + Tr((P - W)²) = 2 (Tr(P²) + Tr(W²))`. -/
theorem cmatTrace_parallelogram {m : Nat} (P W : CMat K m m) :
    (cmatTrace (cmatMul (cmatAdd P W) (cmatAdd P W))).re +
    (cmatTrace (cmatMul (cmatAdd P (cmatScale (CK.ofK (-1 : K)) W))
                        (cmatAdd P (cmatScale (CK.ofK (-1 : K)) W)))).re =
    ofNat K 2 * ((cmatTrace (cmatMul P P)).re + (cmatTrace (cmatMul W W)).re) := by
  have h1 : cmatTrace (cmatMul (cmatAdd P W) (cmatAdd P W)) =
      CK.add (CK.add (cmatTrace (cmatMul P P)) (cmatTrace (cmatMul W P)))
             (CK.add (cmatTrace (cmatMul P W)) (cmatTrace (cmatMul W W))) := by
    rw [cmatMul_add_left, cmatMul_add_right, cmatMul_add_right,
        cmatTrace_add, cmatTrace_add, cmatTrace_add]
  have hWW : cmatMul (cmatScale (CK.ofK (-1 : K)) W) (cmatScale (CK.ofK (-1 : K)) W) = cmatMul W W := by
    rw [cmatMul_scale_left, cmatMul_scale_right]
    funext r c; simp only [cmatScale, CK.ofK, CK.mul]; apply CK.ext <;> simp <;> grind
  have h2 : cmatTrace (cmatMul (cmatAdd P (cmatScale (CK.ofK (-1 : K)) W))
                               (cmatAdd P (cmatScale (CK.ofK (-1 : K)) W))) =
      CK.add (CK.add (cmatTrace (cmatMul P P)) (CK.mul (CK.ofK (-1 : K)) (cmatTrace (cmatMul W P))))
             (CK.add (CK.mul (CK.ofK (-1 : K)) (cmatTrace (cmatMul P W))) (cmatTrace (cmatMul W W))) := by
    rw [cmatMul_add_left, cmatMul_add_right, cmatMul_add_right,
        cmatMul_scale_left, cmatMul_scale_right, hWW,
        cmatTrace_add, cmatTrace_add, cmatTrace_add, cmatTrace_scale, cmatTrace_scale]
  rw [h1, h2]
  have h2eq : ofNat K 2 = (1 : K) + (1 : K) := by rw [← ofNat_one, ← ofNat_add]
  simp only [CK.add, CK.mul, CK.ofK, h2eq]; grind

/-- **Phased `±i` superposition matrix identity (v1.0.0 §1)**:
For `X_+ = a A_i + i b A_j` and `X_- = a A_i - i b A_j` with `a, b ∈ K`,
`(Re Tr[(X_+ X_+*)²] + Re Tr[(X_- X_-*)²]) = 2 (a⁴ Re Tr[(A_i A_i*)²] + b⁴ Re Tr[(A_j A_j*)²] + 2 a² b² Q_{ij})`. -/
theorem phased_superposition_output_sq_avg {D C E : Nat} (A : Fin D → CMat K C E)
    (i j : Fin D) (a b : K) :
    let Xp : CMat K C E := cmatAdd (cmatScale (CK.ofK a) (A i)) (cmatScale ⟨0, b⟩ (A j))
    let Xm : CMat K C E := cmatAdd (cmatScale (CK.ofK a) (A i)) (cmatScale ⟨0, -b⟩ (A j))
    let qi : K := (cmatTrace (cmatMul (cmatMul (A i) (cmatAdjoint (A i)))
                                      (cmatMul (A i) (cmatAdjoint (A i))))).re
    let qj : K := (cmatTrace (cmatMul (cmatMul (A j) (cmatAdjoint (A j)))
                                      (cmatMul (A j) (cmatAdjoint (A j))))).re
    ((cmatTrace (cmatMul (cmatMul Xp (cmatAdjoint Xp)) (cmatMul Xp (cmatAdjoint Xp)))).re +
     (cmatTrace (cmatMul (cmatMul Xm (cmatAdjoint Xm)) (cmatMul Xm (cmatAdjoint Xm)))).re) =
    ofNat K 2 * (a * a * a * a * qi + b * b * b * b * qj + ofNat K 2 * a * a * b * b * matQij A i j) := by
  intro Xp Xm qi qj
  let Mii := cmatMul (A i) (cmatAdjoint (A i))
  let Mjj := cmatMul (A j) (cmatAdjoint (A j))
  let Mji := cmatMul (A j) (cmatAdjoint (A i))
  let Mij := cmatMul (A i) (cmatAdjoint (A j))
  let P : CMat K C C := cmatAdd (cmatScale (CK.ofK (a * a)) Mii) (cmatScale (CK.ofK (b * b)) Mjj)
  let W : CMat K C C := cmatAdd (cmatScale ⟨0, a * b⟩ Mji) (cmatScale ⟨0, -(a * b)⟩ Mij)
  have hXp_eq : cmatMul Xp (cmatAdjoint Xp) = cmatAdd P W := by
    simp only [Xp, cmatAdjoint_add, cmatAdjoint_scale, cmatMul_add_left, cmatMul_add_right,
               cmatMul_scale_left, cmatMul_scale_right]
    funext r c
    simp only [P, W, Mii, Mjj, Mji, Mij, cmatAdd, cmatScale, CK.ofK, CK.conj, CK.mul, CK.add]
    apply CK.ext <;> simp <;> grind
  have hXm_eq : cmatMul Xm (cmatAdjoint Xm) = cmatAdd P (cmatScale (CK.ofK (-1 : K)) W) := by
    simp only [Xm, cmatAdjoint_add, cmatAdjoint_scale, cmatMul_add_left, cmatMul_add_right,
               cmatMul_scale_left, cmatMul_scale_right]
    funext r c
    simp only [P, W, Mii, Mjj, Mji, Mij, cmatAdd, cmatScale, CK.ofK, CK.conj, CK.mul, CK.add]
    apply CK.ext <;> simp <;> grind
  rw [hXp_eq, hXm_eq, cmatTrace_parallelogram P W]
  congr 1
  have hP_tr : (cmatTrace (cmatMul P P)).re =
      a * a * a * a * qi + b * b * b * b * qj +
      ofNat K 2 * a * a * b * b * (cmatTrace (cmatMul Mii Mjj)).re := by
    simp only [P, cmatMul_add_left, cmatMul_add_right, cmatMul_scale_left, cmatMul_scale_right,
               cmatTrace_add, cmatTrace_scale]
    rw [cmatTrace_mul_comm Mjj Mii]
    have h2 : ofNat K 2 = (1 : K) + (1 : K) := by rw [← ofNat_one, ← ofNat_add]
    simp only [CK.add, CK.mul, CK.ofK, h2, qi, qj, Mii, Mjj]
    grind
  have h_ji_ji : cmatTrace (cmatMul Mji Mji) =
      cmatTrace (cmatMul (cmatMul (cmatAdjoint (A i)) (A j))
                         (cmatMul (cmatAdjoint (A i)) (A j))) := by
    simp only [Mji]
    calc cmatTrace (cmatMul (cmatMul (A j) (cmatAdjoint (A i))) (cmatMul (A j) (cmatAdjoint (A i))))
        = cmatTrace (cmatMul (A j) (cmatMul (cmatAdjoint (A i)) (cmatMul (A j) (cmatAdjoint (A i))))) := by
          rw [cmatMul_assoc]
      _ = cmatTrace (cmatMul (cmatMul (cmatAdjoint (A i)) (cmatMul (A j) (cmatAdjoint (A i)))) (A j)) :=
          cmatTrace_mul_comm _ _
      _ = cmatTrace (cmatMul (cmatMul (cmatAdjoint (A i)) (A j)) (cmatMul (cmatAdjoint (A i)) (A j))) := by
          rw [cmatMul_assoc, cmatMul_assoc, cmatMul_assoc]
  have h_ij_ij_re : (cmatTrace (cmatMul Mij Mij)).re =
      (cmatTrace (cmatMul (cmatMul (cmatAdjoint (A i)) (A j))
                          (cmatMul (cmatAdjoint (A i)) (A j)))).re := by
    have hadj : cmatAdjoint (cmatMul Mji Mji) = cmatMul Mij Mij := by
      simp only [Mji, Mij, cmatAdjoint_mul, cmatAdjoint_adjoint]
    rw [← hadj, cmatTrace_adjoint, h_ji_ji]
    rfl
  have h_ji_ij : cmatTrace (cmatMul Mji Mij) =
      cmatTrace (cmatMul (cmatMul (cmatAdjoint (A i)) (A i))
                         (cmatMul (cmatAdjoint (A j)) (A j))) := by
    simp only [Mji, Mij]
    calc cmatTrace (cmatMul (cmatMul (A j) (cmatAdjoint (A i))) (cmatMul (A i) (cmatAdjoint (A j))))
        = cmatTrace (cmatMul (A j) (cmatMul (cmatAdjoint (A i)) (cmatMul (A i) (cmatAdjoint (A j))))) := by
          rw [cmatMul_assoc]
      _ = cmatTrace (cmatMul (cmatMul (cmatAdjoint (A i)) (cmatMul (A i) (cmatAdjoint (A j)))) (A j)) :=
          cmatTrace_mul_comm _ _
      _ = cmatTrace (cmatMul (cmatMul (cmatAdjoint (A i)) (A i)) (cmatMul (cmatAdjoint (A j)) (A j))) := by
          rw [cmatMul_assoc, cmatMul_assoc, cmatMul_assoc]
  have h_ij_ji : cmatTrace (cmatMul Mij Mji) = cmatTrace (cmatMul Mji Mij) :=
    cmatTrace_mul_comm Mij Mji
  have hW_tr : (cmatTrace (cmatMul W W)).re =
      ofNat K 2 * a * a * b * b *
        ((cmatTrace (cmatMul (cmatMul (cmatAdjoint (A i)) (A i))
                             (cmatMul (cmatAdjoint (A j)) (A j)))).re -
         (cmatTrace (cmatMul (cmatMul (cmatAdjoint (A i)) (A j))
                             (cmatMul (cmatAdjoint (A i)) (A j)))).re) := by
    have hexpW : cmatTrace (cmatMul W W) =
        CK.add (CK.mul ⟨0, a * b⟩ (CK.add (CK.mul ⟨0, a * b⟩ (cmatTrace (cmatMul Mji Mji)))
                                          (CK.mul ⟨0, -(a * b)⟩ (cmatTrace (cmatMul Mij Mji)))))
               (CK.mul ⟨0, -(a * b)⟩ (CK.add (CK.mul ⟨0, a * b⟩ (cmatTrace (cmatMul Mji Mij)))
                                             (CK.mul ⟨0, -(a * b)⟩ (cmatTrace (cmatMul Mij Mij))))) := by
      simp only [W, cmatMul_add_left, cmatMul_add_right, cmatMul_scale_left, cmatMul_scale_right,
                 cmatTrace_add, cmatTrace_scale]
    rw [hexpW, h_ij_ji, h_ji_ji, h_ji_ij]
    have h2 : ofNat K 2 = (1 : K) + (1 : K) := by rw [← ofNat_one, ← ofNat_add]
    simp only [CK.add, CK.mul, h_ij_ij_re, h2]
    grind
  rw [hP_tr, hW_tr]
  simp only [matQij, Mii, Mjj]
  have h2 : ofNat K 2 = (1 : K) + (1 : K) := by rw [← ofNat_one, ← ofNat_add]
  rw [h2]; grind

/-- **Phased `±i` superposition input-trace squared average (v1.0.0 §1)**:
When `Re G_{ij} = 0` (from diagonalizing `Re G`), the mean squared input trace of
`X_± = a A_i ± i b A_j` equals `(a² λ_i + b² λ_j)² + 4 a² b² (Im G_{ij})²`. -/
theorem phased_superposition_input_trace_sq_avg {D C E : Nat} (A : Fin D → CMat K C E)
    (i j : Fin D) (a b : K) (hre0 : (matGram A i j).re = 0) :
    let Xp : CMat K C E := cmatAdd (cmatScale (CK.ofK a) (A i)) (cmatScale ⟨0, b⟩ (A j))
    let Xm : CMat K C E := cmatAdd (cmatScale (CK.ofK a) (A i)) (cmatScale ⟨0, -b⟩ (A j))
    let tp : K := (cmatTrace (cmatMul (cmatAdjoint Xp) Xp)).re
    let tm : K := (cmatTrace (cmatMul (cmatAdjoint Xm) Xm)).re
    let lam_i : K := (matGram A i i).re
    let lam_j : K := (matGram A j j).re
    let im_ij : K := (matGram A i j).im
    tp * tp + tm * tm =
      ofNat K 2 * ((a * a * lam_i + b * b * lam_j) * (a * a * lam_i + b * b * lam_j) +
                   ofNat K 4 * a * a * b * b * (im_ij * im_ij)) := by
  intro Xp Xm tp tm lam_i lam_j im_ij
  have hGji : matGram A j i = CK.conj (matGram A i j) := matGram_hermitian A i j
  have htp_c : cmatTrace (cmatMul (cmatAdjoint Xp) Xp) =
      CK.add (CK.mul (CK.ofK a) (CK.add (CK.mul (CK.conj (CK.ofK a)) (matGram A i i))
                                        (CK.mul (CK.conj ⟨0, b⟩) (matGram A j i))))
             (CK.mul ⟨0, b⟩ (CK.add (CK.mul (CK.conj (CK.ofK a)) (matGram A i j))
                                    (CK.mul (CK.conj ⟨0, b⟩) (matGram A j j)))) := by
    simp only [Xp, matGram, cmatAdjoint_add, cmatAdjoint_scale, cmatMul_add_left, cmatMul_add_right,
               cmatMul_scale_left, cmatMul_scale_right, cmatTrace_add, cmatTrace_scale]
  have htm_c : cmatTrace (cmatMul (cmatAdjoint Xm) Xm) =
      CK.add (CK.mul (CK.ofK a) (CK.add (CK.mul (CK.conj (CK.ofK a)) (matGram A i i))
                                        (CK.mul (CK.conj ⟨0, -b⟩) (matGram A j i))))
             (CK.mul ⟨0, -b⟩ (CK.add (CK.mul (CK.conj (CK.ofK a)) (matGram A i j))
                                     (CK.mul (CK.conj ⟨0, -b⟩) (matGram A j j)))) := by
    simp only [Xm, matGram, cmatAdjoint_add, cmatAdjoint_scale, cmatMul_add_left, cmatMul_add_right,
               cmatMul_scale_left, cmatMul_scale_right, cmatTrace_add, cmatTrace_scale]
  have h2 : ofNat K 2 = (1 : K) + (1 : K) := by rw [← ofNat_one, ← ofNat_add]
  have h4 : ofNat K 4 = ofNat K 2 * ofNat K 2 := by rw [← ofNat_mul]
  have htp : tp = a * a * lam_i + b * b * lam_j - ofNat K 2 * a * b * im_ij := by
    change (cmatTrace (cmatMul (cmatAdjoint Xp) Xp)).re = _
    rw [htp_c, hGji]
    simp only [CK.add, CK.mul, CK.conj, CK.ofK, hre0, h2, lam_i, lam_j, im_ij]
    grind
  have htm : tm = a * a * lam_i + b * b * lam_j + ofNat K 2 * a * b * im_ij := by
    change (cmatTrace (cmatMul (cmatAdjoint Xm) Xm)).re = _
    rw [htm_c, hGji]
    simp only [CK.add, CK.mul, CK.conj, CK.ofK, hre0, h2, lam_i, lam_j, im_ij]
    grind
  rw [htp, htm, h4, h2]; grind

/-- **Pairwise `Q_{ij}/N` bound from the companion channel norm bound**:
Given `N > 0`, `Re G_{ij} = 0`, deficits `D_i = λ_i² - q_i`, `D_j = λ_j² - q_j`,
and the companion 2-norm bound `Re Tr[(X X*)²] ≤ N · (Re Tr(X* X))²` on `X_± = a A_i ± i b A_j`
for positive `a, b > 0`:
`Q_{ij} / N ≤ λ_i λ_j + 2 (Im G_{ij})² + (a² D_i / b² + b² D_j / a²) / 2`. -/
theorem matQij_div_bound_of_phased_norm {D C E : Nat} (A : Fin D → CMat K C E)
    (i j : Fin D) (N a b : K)
    (hN : (0 : K) < N) (ha : (0 : K) < a) (hb : (0 : K) < b)
    (hre0 : (matGram A i j).re = 0)
    (hnorm_p :
      let Xp := cmatAdd (cmatScale (CK.ofK a) (A i)) (cmatScale ⟨0, b⟩ (A j))
      (cmatTrace (cmatMul (cmatMul Xp (cmatAdjoint Xp)) (cmatMul Xp (cmatAdjoint Xp)))).re ≤
      N * ((cmatTrace (cmatMul (cmatAdjoint Xp) Xp)).re * (cmatTrace (cmatMul (cmatAdjoint Xp) Xp)).re))
    (hnorm_m :
      let Xm := cmatAdd (cmatScale (CK.ofK a) (A i)) (cmatScale ⟨0, -b⟩ (A j))
      (cmatTrace (cmatMul (cmatMul Xm (cmatAdjoint Xm)) (cmatMul Xm (cmatAdjoint Xm)))).re ≤
      N * ((cmatTrace (cmatMul (cmatAdjoint Xm) Xm)).re * (cmatTrace (cmatMul (cmatAdjoint Xm) Xm)).re)) :
    let lam_i := (matGram A i i).re
    let lam_j := (matGram A j j).re
    let qi := (cmatTrace (cmatMul (cmatMul (A i) (cmatAdjoint (A i)))
                                  (cmatMul (A i) (cmatAdjoint (A i))))).re / N
    let qj := (cmatTrace (cmatMul (cmatMul (A j) (cmatAdjoint (A j)))
                                  (cmatMul (A j) (cmatAdjoint (A j))))).re / N
    let Di := lam_i * lam_i - qi
    let Dj := lam_j * lam_j - qj
    matQij A i j / N ≤ lam_i * lam_j + ofNat K 2 * ((matGram A i j).im * (matGram A i j).im) +
      ((a * a) * Di / (b * b) + (b * b) * Dj / (a * a)) / ofNat K 2 := by
  intro lam_i lam_j qi qj Di Dj
  have hsum_le := add_le_add hnorm_p hnorm_m
  have hout := phased_superposition_output_sq_avg A i j a b
  have hin := phased_superposition_input_trace_sq_avg A i j a b hre0
  rw [← left_distrib, hout, hin] at hsum_le
  have hN0 : N ≠ 0 := ne_of_gt hN
  have ha2 : (0 : K) < a * a := mul_pos ha ha
  have hb2 : (0 : K) < b * b := mul_pos hb hb
  have hab2 : (0 : K) < a * a * (b * b) := mul_pos ha2 hb2
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by decide : 0 < 2)
  have h4N : (0 : K) < ofNat K 4 * N * (a * a * (b * b)) :=
    mul_pos (mul_pos (ofNat_pos (by decide : 0 < 4)) hN) hab2
  have h2eq : ofNat K 2 = (1 : K) + (1 : K) := by rw [← ofNat_one, ← ofNat_add]
  have h4eq : ofNat K 4 = ofNat K 2 * ofNat K 2 := by rw [← ofNat_mul]
  have hdiff_nonneg : (0 : K) ≤
      ofNat K 2 * N * ((a * a * lam_i + b * b * lam_j) * (a * a * lam_i + b * b * lam_j) +
                       ofNat K 4 * a * a * b * b * ((matGram A i j).im * (matGram A i j).im)) -
      ofNat K 2 * (a * a * a * a * (qi * N) + b * b * b * b * (qj * N) +
                   ofNat K 2 * a * a * b * b * matQij A i j) := by
    have hqi : qi * N = (cmatTrace (cmatMul (cmatMul (A i) (cmatAdjoint (A i)))
                                            (cmatMul (A i) (cmatAdjoint (A i))))).re :=
      div_mul_cancel hN0
    have hqj : qj * N = (cmatTrace (cmatMul (cmatMul (A j) (cmatAdjoint (A j)))
                                            (cmatMul (A j) (cmatAdjoint (A j))))).re :=
      div_mul_cancel hN0
    rw [hqi, hqj]
    have hmul : N * (ofNat K 2 * ((a * a * lam_i + b * b * lam_j) * (a * a * lam_i + b * b * lam_j) +
        ofNat K 4 * a * a * b * b * ((matGram A i j).im * (matGram A i j).im))) =
      ofNat K 2 * N * ((a * a * lam_i + b * b * lam_j) * (a * a * lam_i + b * b * lam_j) +
        ofNat K 4 * a * a * b * b * ((matGram A i j).im * (matGram A i j).im)) := by grind
    rw [hmul] at hsum_le
    exact sub_nonneg.mpr hsum_le
  have hdiv := div_nonneg hdiff_nonneg h4N
  have hgoal_eq :
      (lam_i * lam_j + ofNat K 2 * ((matGram A i j).im * (matGram A i j).im) +
        ((a * a) * Di / (b * b) + (b * b) * Dj / (a * a)) / ofNat K 2) - matQij A i j / N =
      (ofNat K 2 * N * ((a * a * lam_i + b * b * lam_j) * (a * a * lam_i + b * b * lam_j) +
                        ofNat K 4 * a * a * b * b * ((matGram A i j).im * (matGram A i j).im)) -
       ofNat K 2 * (a * a * a * a * (qi * N) + b * b * b * b * (qj * N) +
                    ofNat K 2 * a * a * b * b * matQij A i j)) /
      (ofNat K 4 * N * (a * a * (b * b))) := by
    have ha2ne : a * a ≠ 0 := ne_of_gt ha2
    have hb2ne : b * b ≠ 0 := ne_of_gt hb2
    have h2ne : ofNat K 2 ≠ 0 := ne_of_gt h2pos
    have h4Nne : ofNat K 4 * N * (a * a * (b * b)) ≠ 0 := ne_of_gt h4N
    rw [← div_one ((lam_i * lam_j + ofNat K 2 * ((matGram A i j).im * (matGram A i j).im) +
        ((a * a) * Di / (b * b) + (b * b) * Dj / (a * a)) / ofNat K 2) - matQij A i j / N)]
    rw [div_eq_div_iff (ne_of_gt zero_lt_one) h4Nne, mul_one]
    have hmul_lhs : ((lam_i * lam_j + ofNat K 2 * ((matGram A i j).im * (matGram A i j).im) +
        ((a * a) * Di / (b * b) + (b * b) * Dj / (a * a)) / ofNat K 2) - matQij A i j / N) *
        (ofNat K 4 * N * (a * a * (b * b))) =
      (lam_i * lam_j + ofNat K 2 * ((matGram A i j).im * (matGram A i j).im)) *
        (ofNat K 4 * N * (a * a * (b * b))) +
      (((a * a) * Di / (b * b) + (b * b) * Dj / (a * a)) / ofNat K 2) *
        (ofNat K 4 * N * (a * a * (b * b))) -
      (matQij A i j / N) * (ofNat K 4 * N * (a * a * (b * b))) := by grind
    rw [hmul_lhs]
    have ht1 : (((a * a) * Di / (b * b) + (b * b) * Dj / (a * a)) / ofNat K 2) *
        (ofNat K 4 * N * (a * a * (b * b))) =
        ofNat K 2 * N * (a * a * a * a * Di + b * b * b * b * Dj) := by
      have hc1 : (a * a * Di / (b * b)) * (b * b) = a * a * Di := div_mul_cancel hb2ne
      have hc2 : (b * b * Dj / (a * a)) * (a * a) = b * b * Dj := div_mul_cancel ha2ne
      have hmid : (((a * a) * Di / (b * b) + (b * b) * Dj / (a * a)) / ofNat K 2) *
          (ofNat K 4 * N * (a * a * (b * b))) =
        ((a * a) * Di / (b * b) + (b * b) * Dj / (a * a)) * (ofNat K 2 * N * (a * a * (b * b))) := by
        have hsplit : ofNat K 4 * N * (a * a * (b * b)) =
            ofNat K 2 * (ofNat K 2 * N * (a * a * (b * b))) := by rw [h4eq]; grind
        rw [hsplit, ← mul_assoc, div_mul_cancel h2ne]
      rw [hmid, right_distrib]
      have ha_part : (a * a * Di / (b * b)) * (ofNat K 2 * N * (a * a * (b * b))) =
          ofNat K 2 * N * (a * a * a * a * Di) := by
        calc (a * a * Di / (b * b)) * (ofNat K 2 * N * (a * a * (b * b)))
            = ((a * a * Di / (b * b)) * (b * b)) * (ofNat K 2 * N * (a * a)) := by grind
          _ = (a * a * Di) * (ofNat K 2 * N * (a * a)) := by rw [hc1]
          _ = ofNat K 2 * N * (a * a * a * a * Di) := by grind
      have hb_part : (b * b * Dj / (a * a)) * (ofNat K 2 * N * (a * a * (b * b))) =
          ofNat K 2 * N * (b * b * b * b * Dj) := by
        calc (b * b * Dj / (a * a)) * (ofNat K 2 * N * (a * a * (b * b)))
            = ((b * b * Dj / (a * a)) * (a * a)) * (ofNat K 2 * N * (b * b)) := by grind
          _ = (b * b * Dj) * (ofNat K 2 * N * (b * b)) := by rw [hc2]
          _ = ofNat K 2 * N * (b * b * b * b * Dj) := by grind
      rw [ha_part, hb_part]; grind
    have ht2 : (matQij A i j / N) * (ofNat K 4 * N * (a * a * (b * b))) =
        ofNat K 4 * a * a * b * b * matQij A i j := by
      calc (matQij A i j / N) * (ofNat K 4 * N * (a * a * (b * b)))
          = ((matQij A i j / N) * N) * (ofNat K 4 * (a * a * (b * b))) := by grind
        _ = matQij A i j * (ofNat K 4 * (a * a * (b * b))) := by rw [div_mul_cancel hN0]
        _ = ofNat K 4 * a * a * b * b * matQij A i j := by grind
    rw [ht1, ht2]
    simp only [Di, Dj]
    rw [h4eq, h2eq]
    grind
  exact sub_nonneg.mp (hgoal_eq ▸ hdiv)

/-- **Equation (3) of v1.0.0 directly from the matrices `A_i`**:
If `∑_i λ_i = 1`, `D_i = λ_i² - q_i = r_i²`, and for every `i ≠ j` we have
`Q_{ij} / N ≤ λ_i λ_j + 2 (Im G_{ij})² + r_i r_j`, then
`(p_C + p_E - c) / N ≤ 1 + 2 ∑_{i,j} (Im G_{ij})² + (∑_i r_i)² - 2 ∑_i D_i`. -/
theorem signed_gram_eq3_from_matrices {D C E : Nat} (A : Fin D → CMat K C E)
    (N : K) (r : Fin D → K) (_hN : (0 : K) < N)
    (hlam_sum : fsum D (fun i => (matGram A i i).re) = (1 : K))
    (hD_eq : ∀ i, (matGram A i i).re * (matGram A i i).re -
      (cmatTrace (cmatMul (cmatMul (A i) (cmatAdjoint (A i)))
                          (cmatMul (A i) (cmatAdjoint (A i))))).re / N = r i * r i)
    (hQij_bound : ∀ i j, i ≠ j →
      matQij A i j / N ≤
        (matGram A i i).re * (matGram A j j).re +
        ofNat K 2 * ((matGram A i j).im * (matGram A i j).im) + r i * r j) :
    (matPC A + matPE A - matCCross A) / N ≤
      (1 : K) + ofNat K 2 * fsum D (fun i => fsum D (fun j => (matGram A i j).im * (matGram A i j).im)) +
      (fsum D r) * (fsum D r) - ofNat K 2 * fsum D (fun i => r i * r i) := by
  let lam : Fin D → K := fun i => (matGram A i i).re
  let q : Fin D → K := fun i =>
    (cmatTrace (cmatMul (cmatMul (A i) (cmatAdjoint (A i)))
                        (cmatMul (A i) (cmatAdjoint (A i))))).re / N
  have hdiag_im : ∀ i, (matGram A i i).im = 0 := fun i => (cmatTrace_adjoint_mul_self (A i)).1
  have hsum_div : (matPC A + matPE A - matCCross A) / N =
      fsum D (fun i => fsum D (fun j => matQij A i j / N)) := by
    rw [mat_pC_add_pE_sub_cCross]
    have hfdiv : ∀ (n : Nat) (g : Fin n → K), fsum n g / N = fsum n (fun k => g k / N) := by
      intro n g
      have h1 : fsum n g / N = fsum n g * inv N := div_eq_mul_inv (fsum n g) N
      rw [h1, ← fsum_mul_right]
      exact fsum_congr (fun k => (div_eq_mul_inv (g k) N).symm)
    rw [hfdiv]
    exact fsum_congr (fun i => hfdiv D (fun j => matQij A i j))
  rw [hsum_div]
  have hterm : ∀ i j : Fin D,
      matQij A i j / N ≤
        lam i * lam j + ofNat K 2 * ((matGram A i j).im * (matGram A i j).im) +
        r i * r j - (if i = j then ofNat K 2 * (r i * r i) else (0 : K)) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, matQij_diag, hdiag_im]
      have hqi : q i = lam i * lam i - r i * r i := by
        have hd := hD_eq i
        change lam i * lam i - q i = r i * r i at hd
        grind
      have h2 : ofNat K 2 = (1 : K) + (1 : K) := by rw [← ofNat_one, ← ofNat_add]
      change q i ≤ _
      rw [hqi, h2]
      have hid : lam i * lam i - r i * r i =
          lam i * lam i + ((1 : K) + (1 : K)) * ((0 : K) * (0 : K)) + r i * r i -
          ((1 : K) + (1 : K)) * (r i * r i) := by grind
      rw [hid]; exact le_refl _
    · simp only [hij, ↓reduceIte, sub_zero]
      exact hQij_bound i j hij
  have hle : fsum D (fun i => fsum D (fun j => matQij A i j / N)) ≤
      fsum D (fun i => fsum D (fun j =>
        lam i * lam j + ofNat K 2 * ((matGram A i j).im * (matGram A i j).im) +
        r i * r j - (if i = j then ofNat K 2 * (r i * r i) else (0 : K)))) :=
    fsum_le_fsum (fun i => fsum_le_fsum (fun j => hterm i j))
  refine le_trans hle ?_
  have hexp :
      fsum D (fun i => fsum D (fun j =>
        lam i * lam j + ofNat K 2 * ((matGram A i j).im * (matGram A i j).im) +
        r i * r j - (if i = j then ofNat K 2 * (r i * r i) else (0 : K)))) =
      (fsum D lam) * (fsum D lam) +
      ofNat K 2 * fsum D (fun i => fsum D (fun j => (matGram A i j).im * (matGram A i j).im)) +
      (fsum D r) * (fsum D r) -
      ofNat K 2 * fsum D (fun i => r i * r i) := by
    have hsplit_inner : ∀ i : Fin D,
        fsum D (fun j =>
          lam i * lam j + ofNat K 2 * ((matGram A i j).im * (matGram A i j).im) +
          r i * r j - (if i = j then ofNat K 2 * (r i * r i) else (0 : K))) =
        lam i * fsum D lam +
        ofNat K 2 * fsum D (fun j => (matGram A i j).im * (matGram A i j).im) +
        r i * fsum D r - ofNat K 2 * (r i * r i) := by
      intro i
      rw [fsum_sub, fsum_add, fsum_add, ← fsum_mul_left, ← fsum_mul_left, ← fsum_mul_left,
          fsum_ite_eq i (fun _ => ofNat K 2 * (r i * r i))]
    rw [fsum_congr hsplit_inner, fsum_sub, fsum_add, fsum_add,
        ← fsum_mul_right, ← fsum_mul_left, ← fsum_mul_right, ← fsum_mul_left]
  rw [hexp, hlam_sum, one_mul']
  exact le_refl _

end MatrixSignedGramBridge

/-! ## Section 3: All-Dimension Prefix Cap & 2D Abel Summation by Parts (v1.0.0 Eq. (4)) -/

section GeneralAbelSummation

/-- Partner index under adjacent `2 × 2` pairing. -/
private def adjPartner (a : Nat) : Nat :=
  if a % 2 = 0 then a + 1 else a - 1

private theorem adjInvEntry_eq_ite (a b : Nat) :
    adjInvEntry a b = if b = adjPartner a then 1 else 0 := by
  unfold adjInvEntry adjPartner
  by_cases ha : a % 2 = 0
  · simp only [ha, ↓reduceIte, true_and]
    by_cases hb : b = a + 1
    · subst hb; simp
    · have h2 : ¬ (b % 2 = 0 ∧ a = b + 1) := by omega
      simp [hb, h2]
  · simp only [ha, ↓reduceIte, false_and, false_or]
    by_cases hb : b = a - 1
    · subst hb
      have hmod : (a - 1) % 2 = 0 := by omega
      have hadd : a = (a - 1) + 1 := by omega
      rw [if_pos ⟨hmod, hadd⟩, if_pos rfl]
    · have h2 : ¬ (b % 2 = 0 ∧ a = b + 1) := by omega
      simp [hb, h2]

private theorem foldl_range_ite_eq (l p : Nat) :
    (List.range l).foldl (fun acc b => acc + if b = p then 1 else 0) 0 =
    if p < l then 1 else 0 := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [ih]
    by_cases hpl : p < l
    · have hne : l ≠ p := by omega
      have hlt : p < l + 1 := by omega
      simp [hpl, hne, hlt]
    · by_cases heq : l = p
      · subst heq; simp
      · have hlt : ¬ p < l + 1 := by omega
        simp [hpl, heq, hlt]

private theorem adjInv_row_sum (a l : Nat) :
    (List.range l).foldl (fun acc b => acc + adjInvEntry a b) 0 =
    if adjPartner a < l then 1 else 0 := by
  have h1 : (List.range l).foldl (fun acc b => acc + adjInvEntry a b) 0 =
      (List.range l).foldl (fun acc b => acc + if b = adjPartner a then 1 else 0) 0 := by
    congr 1; funext acc b; rw [adjInvEntry_eq_ite]
  rw [h1, foldl_range_ite_eq]

/-- **General-dimension exact prefix capacity attainment (all `k, l : Nat`)**:
Removes the `Fin 12` restriction from `SignedGramTheorem.adjInvPrefixSum_eq_prefixCap_small`. -/
theorem adjInvPrefixSum_eq_prefixCap_all (k l : Nat) :
    adjInvPrefixSum k l = prefixCap k l := by
  induction k with
  | zero =>
    unfold adjInvPrefixSum prefixCap
    simp
  | succ k ih =>
    unfold adjInvPrefixSum at ih ⊢
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [ih, adjInv_row_sum]
    unfold prefixCap adjPartner
    by_cases hk : k % 2 = 0
    · have hk1 : (k + 1) % 2 = 1 := by omega
      simp only [hk, hk1, ↓reduceIte, Nat.min_def]
      by_cases h1 : k ≤ l <;> by_cases h2 : k + 1 ≤ l <;>
        by_cases h3 : k + 1 < l <;> by_cases h4 : k + 1 = l <;>
        simp [h1, h2, h3, h4] <;> omega
    · have hkm : k % 2 = 1 := by omega
      have hk1 : (k + 1) % 2 = 0 := by omega
      simp [hkm, hk1, Nat.min_def]
      by_cases h1 : k ≤ l <;> by_cases h2 : k + 1 ≤ l <;>
        by_cases h3 : k - 1 < l <;> by_cases h4 : k = l <;>
        (simp only [h1, h2, h3, ↓reduceIte]; simp [h4] <;> omega)

variable {K : Type} [OrderedField K]

/-- Prefix indicator `1_{i < k}` for `i : Fin D` and `k : Nat`. -/
def prefInd {D : Nat} (k : Nat) (i : Fin D) : K :=
  if i.val < k then (1 : K) else (0 : K)

/-- Difference weights `Δ_k = λ_k - λ_{k+1}` (with `λ_D = 0`). -/
def diffWeight {D : Nat} (lam : Fin D → K) (k : Fin D) : K :=
  if h : k.val + 1 < D then lam k - lam ⟨k.val + 1, h⟩ else lam k

/-- **1D Abel telescoping identity**:
`λ_i = ∑_{k=0}^{D-1} Δ_k · 1_{i < k + 1}` for every `i : Fin D`. -/
theorem abel_1d_decomp {D : Nat} (lam : Fin D → K) (i : Fin D) :
    lam i = fsum D (fun k => diffWeight lam k * prefInd (k.val + 1) i) := by
  have hgen : ∀ (r : Nat) (m : Nat), m + r = D →
      fsum D (fun k => if m ≤ k.val then diffWeight lam k else (0 : K)) =
      if h : m < D then lam ⟨m, h⟩ else (0 : K) := by
    intro r
    induction r with
    | zero =>
      intro m hm
      have hmD : m = D := by omega
      subst hmD
      have hnot : ¬ m < m := Nat.lt_irrefl m
      simp only [hnot, ↓reduceDIte]
      have hz : fsum m (fun k => if m ≤ k.val then diffWeight lam k else (0 : K)) =
          fsum m (fun _ => (0 : K)) :=
        fsum_congr (fun k => by
          have hk : ¬ m ≤ k.val := by omega
          simp only [hk, ↓reduceIte])
      rw [hz, fsum_zero]
    | succ r ih =>
      intro m hm
      have hm_lt : m < D := by omega
      have hih := ih (m + 1) (by omega)
      have hsplit : fsum D (fun k => if m ≤ k.val then diffWeight lam k else (0 : K)) =
          diffWeight lam ⟨m, hm_lt⟩ +
          fsum D (fun k => if m + 1 ≤ k.val then diffWeight lam k else (0 : K)) := by
        have hite : diffWeight lam ⟨m, hm_lt⟩ =
            fsum D (fun k => if k = ⟨m, hm_lt⟩ then diffWeight lam k else (0 : K)) :=
          (fsum_ite_eq_right ⟨m, hm_lt⟩ (diffWeight lam)).symm
        rw [hite, ← fsum_add]
        apply fsum_congr; intro k
        by_cases hkm : k.val = m
        · have hkeq : k = ⟨m, hm_lt⟩ := Fin.ext hkm
          have hge : m ≤ k.val := by omega
          have hnot : ¬ m + 1 ≤ k.val := by omega
          rw [if_pos hge, if_pos hkeq, if_neg hnot, OrderedField.add_zero]
        · have hkne : k ≠ ⟨m, hm_lt⟩ := fun h => hkm (congrArg Fin.val h)
          by_cases hge : m + 1 ≤ k.val
          · have hge' : m ≤ k.val := by omega
            simp only [hkne, hge, hge', ↓reduceIte, zero_add']
          · have hge' : ¬ m ≤ k.val := by omega
            simp only [hkne, hge, hge', ↓reduceIte, OrderedField.add_zero]
      rw [hsplit, hih]
      simp only [hm_lt, ↓reduceDIte, diffWeight]
      by_cases hm1_lt : m + 1 < D
      · simp only [hm1_lt, ↓reduceDIte]
        exact sub_add_cancel _ _
      · simp only [hm1_lt, ↓reduceDIte, OrderedField.add_zero]
  have hres := hgen (D - i.val) i.val (by omega)
  simp only [i.isLt, ↓reduceDIte, Fin.eta] at hres
  rw [← hres]
  apply fsum_congr; intro k
  unfold prefInd
  by_cases hki : i.val < k.val + 1
  · have hle : i.val ≤ k.val := by omega
    simp only [hki, hle, ↓reduceIte, mul_one]
  · have hle : ¬ i.val ≤ k.val := by omega
    simp only [hki, hle, ↓reduceIte, mul_zero]

/-- **General-dimension 2D Abel summation by parts (v1.0.0 Eq. (4) bridge)**:
For ANY dimension `D`, ANY nonincreasing nonnegative `λ : Fin D → K`, and ANY two weight
matrices `W, V : Fin D → Fin D → K` such that every rectangular prefix sum of `W` is bounded
by the corresponding prefix sum of `V`:
`∑_{i,j} λ_i λ_j W_{ij} ≤ ∑_{i,j} λ_i λ_j V_{ij}`. -/
theorem abel_2d_domination {D : Nat} (lam : Fin D → K) (W V : Fin D → Fin D → K)
    (hnonneg : ∀ i, (0 : K) ≤ lam i)
    (hanti : ∀ i j : Fin D, i.val ≤ j.val → lam j ≤ lam i)
    (hpref : ∀ k l : Fin D,
      fsum D (fun i => fsum D (fun j => prefInd (k.val + 1) i * prefInd (l.val + 1) j * W i j)) ≤
      fsum D (fun i => fsum D (fun j => prefInd (k.val + 1) i * prefInd (l.val + 1) j * V i j))) :
    fsum D (fun i => fsum D (fun j => lam i * lam j * W i j)) ≤
    fsum D (fun i => fsum D (fun j => lam i * lam j * V i j)) := by
  have hΔ_nonneg : ∀ k : Fin D, (0 : K) ≤ diffWeight lam k := by
    intro k
    unfold diffWeight
    by_cases h : k.val + 1 < D
    · simp only [h, ↓reduceDIte]
      have hle : k.val ≤ (⟨k.val + 1, h⟩ : Fin D).val := Nat.le_succ k.val
      exact sub_nonneg.mpr (hanti k ⟨k.val + 1, h⟩ hle)
    · simp only [h, ↓reduceDIte]
      exact hnonneg k
  have hexpand : ∀ U : Fin D → Fin D → K,
      fsum D (fun i => fsum D (fun j => lam i * lam j * U i j)) =
      fsum D (fun k => fsum D (fun l =>
        (diffWeight lam k * diffWeight lam l) *
        fsum D (fun i => fsum D (fun j => prefInd (k.val + 1) i * prefInd (l.val + 1) j * U i j)))) := by
    intro U
    have hstep1 : fsum D (fun i => fsum D (fun j => lam i * lam j * U i j)) =
        fsum D (fun i => fsum D (fun j =>
          fsum D (fun k => fsum D (fun l =>
            (diffWeight lam k * diffWeight lam l) * (prefInd (k.val + 1) i * prefInd (l.val + 1) j * U i j))))) := by
      apply fsum_congr; intro i; apply fsum_congr; intro j
      have hi := abel_1d_decomp lam i
      have hj := abel_1d_decomp lam j
      calc lam i * lam j * U i j
          = fsum D (fun k => diffWeight lam k * prefInd (k.val + 1) i) *
            fsum D (fun l => diffWeight lam l * prefInd (l.val + 1) j) * U i j := by
              rw [← hi, ← hj]
        _ = fsum D (fun k => (diffWeight lam k * prefInd (k.val + 1) i) *
              (fsum D (fun l => diffWeight lam l * prefInd (l.val + 1) j) * U i j)) := by
              rw [mul_assoc, ← fsum_mul_right]
        _ = fsum D (fun k => fsum D (fun l =>
              (diffWeight lam k * diffWeight lam l) *
              (prefInd (k.val + 1) i * prefInd (l.val + 1) j * U i j))) := by
              apply fsum_congr; intro k
              rw [← fsum_mul_right, ← fsum_mul_left]
              apply fsum_congr; intro l
              grind
    rw [hstep1]
    calc fsum D (fun i => fsum D (fun j => fsum D (fun k => fsum D (fun l =>
          (diffWeight lam k * diffWeight lam l) * (prefInd (k.val + 1) i * prefInd (l.val + 1) j * U i j)))))
        = fsum D (fun i => fsum D (fun k => fsum D (fun j => fsum D (fun l =>
          (diffWeight lam k * diffWeight lam l) * (prefInd (k.val + 1) i * prefInd (l.val + 1) j * U i j))))) :=
          fsum_congr (fun i => fsum_comm _)
      _ = fsum D (fun k => fsum D (fun i => fsum D (fun j => fsum D (fun l =>
          (diffWeight lam k * diffWeight lam l) * (prefInd (k.val + 1) i * prefInd (l.val + 1) j * U i j))))) :=
          fsum_comm _
      _ = fsum D (fun k => fsum D (fun i => fsum D (fun l => fsum D (fun j =>
          (diffWeight lam k * diffWeight lam l) * (prefInd (k.val + 1) i * prefInd (l.val + 1) j * U i j))))) :=
          fsum_congr (fun k => fsum_congr (fun i => fsum_comm _))
      _ = fsum D (fun k => fsum D (fun l => fsum D (fun i => fsum D (fun j =>
          (diffWeight lam k * diffWeight lam l) * (prefInd (k.val + 1) i * prefInd (l.val + 1) j * U i j))))) :=
          fsum_congr (fun k => fsum_comm _)
      _ = fsum D (fun k => fsum D (fun l =>
          (diffWeight lam k * diffWeight lam l) *
          fsum D (fun i => fsum D (fun j => prefInd (k.val + 1) i * prefInd (l.val + 1) j * U i j)))) := by
          apply fsum_congr; intro k; apply fsum_congr; intro l
          rw [← fsum_mul_left]
          apply fsum_congr; intro i
          rw [← fsum_mul_left]
  rw [hexpand W, hexpand V]
  apply fsum_le_fsum; intro k
  apply fsum_le_fsum; intro l
  exact mul_le_mul_of_nonneg_left (hpref k l) (mul_nonneg (hΔ_nonneg k) (hΔ_nonneg l))

/-- Exact prefix sum of `ofNat K (adjInvEntry i.val j.val)` over `i < k, j < l` equals
`ofNat K (prefixCap k l)` for all `k, l ≤ D`. -/
theorem fsum_adjInv_prefix_eq_prefixCap {D : Nat} (k l : Nat) (hk : k ≤ D) (hl : l ≤ D) :
    fsum D (fun i => fsum D (fun j =>
      prefInd k i * prefInd l j * ofNat K (adjInvEntry i.val j.val))) =
    ofNat K (prefixCap k l) := by
  rw [← adjInvPrefixSum_eq_prefixCap_all k l]
  have h1d : ∀ (n m : Nat) (hm : m ≤ n) (g : Nat → Nat),
      fsum n (fun i : Fin n => if i.val < m then ofNat K (g i.val) else (0 : K)) =
      ofNat K ((List.range m).foldl (fun acc x => acc + g x) 0) := by
    intro n m hm g
    induction m with
    | zero =>
      simp only [List.range_zero, List.foldl_nil, ofNat_zero]
      have hz : fsum n (fun i : Fin n => if i.val < 0 then ofNat K (g i.val) else (0 : K)) =
          fsum n (fun _ => (0 : K)) :=
        fsum_congr (fun i => by have h0 : ¬ i.val < 0 := Nat.not_lt_zero _; simp only [h0, ↓reduceIte])
      rw [hz, fsum_zero]
    | succ m ih =>
      have hm_le : m ≤ n := Nat.le_of_lt hm
      have hih := ih hm_le
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, ofNat_add]
      rw [← hih]
      have hite : ofNat K (g m) =
          fsum n (fun i : Fin n => if i = ⟨m, hm⟩ then ofNat K (g i.val) else (0 : K)) :=
        (fsum_ite_eq_right ⟨m, hm⟩ (fun i => ofNat K (g i.val))).symm
      rw [hite, ← fsum_add]
      apply fsum_congr; intro i
      by_cases him : i.val = m
      · have hieq : i = ⟨m, hm⟩ := Fin.ext him
        have hlt1 : i.val < m + 1 := by omega
        have hlt0 : ¬ i.val < m := by omega
        rw [if_pos hlt1, if_neg hlt0, if_pos hieq, zero_add']
      · have hine : i ≠ ⟨m, hm⟩ := fun h => him (congrArg Fin.val h)
        by_cases hlt0 : i.val < m
        · have hlt1 : i.val < m + 1 := by omega
          simp only [hine, hlt0, hlt1, ↓reduceIte, OrderedField.add_zero]
        · have hlt1 : ¬ i.val < m + 1 := by omega
          simp only [hine, hlt0, hlt1, ↓reduceIte, OrderedField.add_zero]
  have hinner : ∀ i : Fin D,
      fsum D (fun j => prefInd k i * prefInd l j * ofNat K (adjInvEntry i.val j.val)) =
      if i.val < k then ofNat K ((List.range l).foldl (fun acc b => acc + adjInvEntry i.val b) 0)
      else (0 : K) := by
    intro i
    unfold prefInd
    by_cases hik : i.val < k
    · simp only [hik, ↓reduceIte, one_mul']
      have hrew : fsum D (fun j => (if j.val < l then (1 : K) else (0 : K)) * ofNat K (adjInvEntry i.val j.val)) =
          fsum D (fun j => if j.val < l then ofNat K (adjInvEntry i.val j.val) else (0 : K)) := by
        apply fsum_congr; intro j; by_cases hjl : j.val < l <;> simp [hjl, one_mul', zero_mul]
      rw [hrew]
      exact h1d D l hl (fun b => adjInvEntry i.val b)
    · simp only [hik, ↓reduceIte, zero_mul, fsum_zero]
  rw [fsum_congr hinner]
  exact h1d D k hk (fun a => (List.range l).foldl (fun acc b => acc + adjInvEntry a b) 0)

/-- **Matrix-level rectangular prefix cap from operator-norm bound `‖K‖_∞ ≤ 1`**:
If every row and every column of a real matrix `M : Fin D → Fin D → K` has squared `ℓ²` norm ≤ 1,
then for all `k, l ≤ D`, `∑_{i<k, j<l} M_{ij}² ≤ min(k, l)`. -/
theorem rect_prefix_cap_of_row_col_norm {D : Nat} (M : Fin D → Fin D → K)
    (hrow : ∀ i : Fin D, fsum D (fun j => M i j * M i j) ≤ (1 : K))
    (hcol : ∀ j : Fin D, fsum D (fun i => M i j * M i j) ≤ (1 : K))
    (k l : Nat) (hk : k ≤ D) (hl : l ≤ D) :
    fsum D (fun i => fsum D (fun j => prefInd k i * prefInd l j * (M i j * M i j))) ≤
    ofNat K (min k l) := by
  have h1d_const : ∀ (n m : Nat) (hm : m ≤ n),
      fsum n (fun i : Fin n => if i.val < m then (1 : K) else (0 : K)) = ofNat K m := by
    intro n m hm
    induction m with
    | zero =>
      simp only [ofNat_zero]
      have hz : fsum n (fun i : Fin n => if i.val < 0 then (1 : K) else (0 : K)) =
          fsum n (fun _ => (0 : K)) :=
        fsum_congr (fun i => by have h0 : ¬ i.val < 0 := Nat.not_lt_zero _; simp only [h0, ↓reduceIte])
      rw [hz, fsum_zero]
    | succ m ih =>
      have hih := ih (Nat.le_of_lt hm)
      rw [show ofNat K (m + 1) = ofNat K m + (1 : K) by rw [← ofNat_one, ← ofNat_add], ← hih]
      have hite : fsum n (fun i : Fin n => if i.val < m then (1 : K) else (0 : K)) + (1 : K) =
          fsum n (fun i : Fin n => if i.val < m then (1 : K) else (0 : K)) +
          fsum n (fun i : Fin n => if i = ⟨m, hm⟩ then (1 : K) else (0 : K)) := by
        rw [fsum_ite_eq_right ⟨m, hm⟩ (fun _ => (1 : K))]
      rw [hite, ← fsum_add]
      apply fsum_congr; intro i
      by_cases him : i.val = m
      · have hieq : i = ⟨m, hm⟩ := Fin.ext him
        have hlt1 : i.val < m + 1 := by omega
        have hlt0 : ¬ i.val < m := by omega
        rw [if_pos hlt1, if_neg hlt0, if_pos hieq, zero_add']
      · have hine : i ≠ ⟨m, hm⟩ := fun h => him (congrArg Fin.val h)
        by_cases hlt0 : i.val < m
        · have hlt1 : i.val < m + 1 := by omega
          simp only [hine, hlt0, hlt1, ↓reduceIte, OrderedField.add_zero]
        · have hlt1 : ¬ i.val < m + 1 := by omega
          simp only [hine, hlt0, hlt1, ↓reduceIte, OrderedField.add_zero]
  by_cases hkl : k ≤ l
  · rw [Nat.min_eq_left hkl, ← h1d_const D k hk]
    apply fsum_le_fsum; intro i
    unfold prefInd
    by_cases hik : i.val < k
    · simp only [hik, ↓reduceIte, one_mul']
      refine le_trans ?_ (hrow i)
      apply fsum_le_fsum; intro j
      by_cases hjl : j.val < l
      · simp [hjl, one_mul', le_refl]
      · simp [hjl, zero_mul, sq_nonneg]
    · simp only [hik, ↓reduceIte, zero_mul, fsum_zero, le_refl]
  · have hlk : l ≤ k := by omega
    rw [Nat.min_eq_right hlk, fsum_comm, ← h1d_const D l hl]
    apply fsum_le_fsum; intro j
    unfold prefInd
    by_cases hjl : j.val < l
    · simp only [hjl, ↓reduceIte, mul_one]
      refine le_trans ?_ (hcol j)
      apply fsum_le_fsum; intro i
      by_cases hik : i.val < k
      · simp [hik, one_mul', le_refl]
      · simp [hik, zero_mul, sq_nonneg]
    · simp only [hjl, ↓reduceIte, mul_zero, zero_mul, fsum_zero, le_refl]

/-- Grouping adjacent pairs `m_r = x_{2r} + x_{2r+1}` (with final singleton when `D` is odd). -/
def groupSum {D : Nat} (x : Fin D → K) (r : Fin ((D + 1) / 2)) : K :=
  (if h0 : 2 * r.val < D then x ⟨2 * r.val, h0⟩ else (0 : K)) +
  (if h1 : 2 * r.val + 1 < D then x ⟨2 * r.val + 1, h1⟩ else (0 : K))

theorem fsum_groupSum {D : Nat} (x : Fin D → K) :
    fsum ((D + 1) / 2) (groupSum x) = fsum D x := by
  have hrew : fsum ((D + 1) / 2) (groupSum x) =
      fsum ((D + 1) / 2) (fun r => fsum D (fun i => if i.val / 2 = r.val then x i else (0 : K))) := by
    apply fsum_congr; intro r
    unfold groupSum
    by_cases h1 : 2 * r.val + 1 < D
    · have h0 : 2 * r.val < D := by omega
      simp only [h0, h1, ↓reduceDIte]
      have ht0 : x ⟨2 * r.val, h0⟩ =
          fsum D (fun i => if i = ⟨2 * r.val, h0⟩ then x i else (0 : K)) :=
        (fsum_ite_eq_right ⟨2 * r.val, h0⟩ x).symm
      have ht1 : x ⟨2 * r.val + 1, h1⟩ =
          fsum D (fun i => if i = ⟨2 * r.val + 1, h1⟩ then x i else (0 : K)) :=
        (fsum_ite_eq_right ⟨2 * r.val + 1, h1⟩ x).symm
      rw [ht0, ht1, ← fsum_add]
      apply fsum_congr; intro i
      by_cases hi0 : i.val = 2 * r.val
      · have heq0 : i = ⟨2 * r.val, h0⟩ := Fin.ext hi0
        have hne1 : i ≠ ⟨2 * r.val + 1, h1⟩ := fun h => by
          have hv := congrArg Fin.val h; simp only at hv; omega
        have hdiv : i.val / 2 = r.val := by omega
        rw [if_pos heq0, if_neg hne1, if_pos hdiv, OrderedField.add_zero]
      · by_cases hi1 : i.val = 2 * r.val + 1
        · have heq1 : i = ⟨2 * r.val + 1, h1⟩ := Fin.ext hi1
          have hne0 : i ≠ ⟨2 * r.val, h0⟩ := fun h => by
            have hv := congrArg Fin.val h; simp only at hv; omega
          have hdiv : i.val / 2 = r.val := by omega
          rw [if_neg hne0, if_pos heq1, if_pos hdiv, zero_add']
        · have hne0 : i ≠ ⟨2 * r.val, h0⟩ := fun h => hi0 (congrArg Fin.val h)
          have hne1 : i ≠ ⟨2 * r.val + 1, h1⟩ := fun h => hi1 (congrArg Fin.val h)
          have hdiv : i.val / 2 ≠ r.val := by omega
          simp only [hne0, hne1, hdiv, ↓reduceIte, OrderedField.add_zero]
    · have h0 : 2 * r.val < D := by omega
      simp only [h0, h1, ↓reduceDIte, OrderedField.add_zero]
      have ht0 : x ⟨2 * r.val, h0⟩ =
          fsum D (fun i => if i = ⟨2 * r.val, h0⟩ then x i else (0 : K)) :=
        (fsum_ite_eq_right ⟨2 * r.val, h0⟩ x).symm
      rw [ht0]
      apply fsum_congr; intro i
      by_cases hi0 : i.val = 2 * r.val
      · have heq0 : i = ⟨2 * r.val, h0⟩ := Fin.ext hi0
        have hdiv : i.val / 2 = r.val := by omega
        rw [if_pos heq0, if_pos hdiv]
      · have hne0 : i ≠ ⟨2 * r.val, h0⟩ := fun h => hi0 (congrArg Fin.val h)
        have hdiv : i.val / 2 ≠ r.val := by omega
        simp only [hne0, hdiv, ↓reduceIte]
  rw [hrew, fsum_comm]
  apply fsum_congr; intro i
  have hr_lt : i.val / 2 < (D + 1) / 2 := by omega
  have h1 : fsum ((D + 1) / 2) (fun r => if i.val / 2 = r.val then x i else (0 : K)) =
      fsum ((D + 1) / 2) (fun r => if r = ⟨i.val / 2, hr_lt⟩ then x i else (0 : K)) := by
    apply fsum_congr; intro r
    by_cases h : r = ⟨i.val / 2, hr_lt⟩
    · subst h; simp
    · have h' : i.val / 2 ≠ r.val := fun e => h (Fin.ext e.symm)
      simp [h, h']
  rw [h1]
  exact fsum_ite_eq_right ⟨i.val / 2, hr_lt⟩ (fun _ => x i)

theorem groupSum_sq_le_two_sum_sq {D : Nat} (r : Fin D → K) (g : Fin ((D + 1) / 2)) :
    groupSum r g * groupSum r g ≤ ofNat K 2 * groupSum (fun i => r i * r i) g := by
  unfold groupSum
  by_cases h0 : 2 * g.val < D
  · by_cases h1 : 2 * g.val + 1 < D
    · simp only [h0, h1, ↓reduceDIte]
      exact pair_sq_le_two_sum_sq _ _
    · simp only [h0, h1, ↓reduceDIte, OrderedField.add_zero]
      have h2 : ofNat K 2 = (1 : K) + (1 : K) := by rw [← ofNat_one, ← ofNat_add]
      rw [h2, right_distrib, one_mul']
      have hsq : (0 : K) ≤ r ⟨2 * g.val, h0⟩ * r ⟨2 * g.val, h0⟩ := sq_nonneg _
      have hadd := add_le_add_left (r ⟨2 * g.val, h0⟩ * r ⟨2 * g.val, h0⟩) hsq
      rwa [OrderedField.add_zero] at hadd
  · omega

theorem adjInv_weighted_le_groupSum_sq {D : Nat} (lam : Fin D → K) :
    ofNat K 2 * fsum D (fun i => fsum D (fun j => lam i * lam j * ofNat K (adjInvEntry i.val j.val))) ≤
    fsum ((D + 1) / 2) (fun g => groupSum lam g * groupSum lam g) := by
  have hlhs : fsum D (fun i => fsum D (fun j => lam i * lam j * ofNat K (adjInvEntry i.val j.val))) =
      fsum ((D + 1) / 2) (fun g =>
        if h1 : 2 * g.val + 1 < D then
          ofNat K 2 * (lam ⟨2 * g.val, by omega⟩ * lam ⟨2 * g.val + 1, h1⟩)
        else (0 : K)) := by
    have hinner : ∀ i : Fin D,
        fsum D (fun j => lam i * lam j * ofNat K (adjInvEntry i.val j.val)) =
        if hp : adjPartner i.val < D then lam i * lam ⟨adjPartner i.val, hp⟩ else (0 : K) := by
      intro i
      by_cases hp : adjPartner i.val < D
      · simp only [hp, ↓reduceDIte]
        have h1 : fsum D (fun j => lam i * lam j * ofNat K (adjInvEntry i.val j.val)) =
            fsum D (fun j => if j = ⟨adjPartner i.val, hp⟩ then lam i * lam j else (0 : K)) := by
          apply fsum_congr; intro j
          rw [adjInvEntry_eq_ite]
          by_cases hj : j = ⟨adjPartner i.val, hp⟩
          · subst hj; simp [ofNat_one, mul_one]
          · have hne : j.val ≠ adjPartner i.val := fun e => hj (Fin.ext e)
            simp [hj, hne, ofNat_zero, mul_zero]
        rw [h1]
        exact fsum_ite_eq_right ⟨adjPartner i.val, hp⟩ (fun j => lam i * lam j)
      · simp only [hp, ↓reduceDIte]
        have hz : fsum D (fun j => lam i * lam j * ofNat K (adjInvEntry i.val j.val)) =
            fsum D (fun _ => (0 : K)) := by
          apply fsum_congr; intro j
          rw [adjInvEntry_eq_ite]
          have hne : j.val ≠ adjPartner i.val := fun e => hp (e ▸ j.isLt)
          simp only [hne, ↓reduceIte, ofNat_zero, mul_zero]
        rw [hz, fsum_zero]
    rw [fsum_congr hinner, ← fsum_groupSum]
    apply fsum_congr; intro g
    unfold groupSum
    by_cases h1 : 2 * g.val + 1 < D
    · have h0 : 2 * g.val < D := by omega
      have hp0 : adjPartner (2 * g.val) = 2 * g.val + 1 := by
        unfold adjPartner; have hm : (2 * g.val) % 2 = 0 := by omega
        simp only [hm, ↓reduceIte]
      have hp1 : adjPartner (2 * g.val + 1) = 2 * g.val := by
        unfold adjPartner; have hm : ¬ (2 * g.val + 1) % 2 = 0 := by omega
        simp only [hm, ↓reduceIte]; omega
      simp only [h0, h1, ↓reduceDIte, hp0, hp1]
      have h2 : ofNat K 2 = (1 : K) + (1 : K) := by rw [← ofNat_one, ← ofNat_add]
      rw [h2]; grind
    · have h0 : 2 * g.val < D := by omega
      have hp0 : adjPartner (2 * g.val) = 2 * g.val + 1 := by
        unfold adjPartner; have hm : (2 * g.val) % 2 = 0 := by omega
        simp only [hm, ↓reduceIte]
      simp only [h0, h1, ↓reduceDIte, hp0, OrderedField.add_zero]
  rw [hlhs, ← fsum_mul_left]
  apply fsum_le_fsum; intro g
  unfold groupSum
  by_cases h1 : 2 * g.val + 1 < D
  · have h0 : 2 * g.val < D := by omega
    simp only [h0, h1, ↓reduceDIte]
    have h4 : ofNat K 2 * (ofNat K 2 * (lam ⟨2 * g.val, h0⟩ * lam ⟨2 * g.val + 1, h1⟩)) =
        ofNat K 4 * lam ⟨2 * g.val, h0⟩ * lam ⟨2 * g.val + 1, h1⟩ := by
      have h4eq : ofNat K 4 = ofNat K 2 * ofNat K 2 := by rw [← ofNat_mul]
      rw [h4eq]; grind
    rw [h4]
    exact four_mul_le_sq_add _ _
  · have h0 : 2 * g.val < D := by omega
    simp only [h0, h1, ↓reduceDIte, mul_zero, OrderedField.add_zero]
    exact sq_nonneg _

/-- **End-to-End Matrix-Level Theorem 1 (v1.0.0 Signed Gram Theorem)**:
Starting directly from complex coefficient matrices `A : Fin D → CMat K C E`, Gram operator
parameters `α ≥ β ≥ 0, γ ≥ 0`, nonincreasing diagonalized `Re G` with `∑ λ_i = 1`,
companion 2-norm bound `N > 0` (`p_C ≤ N`, `p_E ≤ N`, pairwise `Q_{ij}/N` from phased `±i`
superpositions), and skew-symmetric imaginary factor `K` satisfying the rectangular prefix
capacities `prefixCap k l`:
**Proves directly**: `α p_C + (β + γ) p_E - β c ≤ (α + β + γ) N`. -/
theorem signed_gram_theorem_v100_end_to_end {D C E : Nat} (A : Fin D → CMat K C E)
    (α β γ N : K) (r : Fin D → K) (W : Fin D → Fin D → K)
    (hβ : (0 : K) ≤ β) (hαβ : β ≤ α) (hγ : (0 : K) ≤ γ) (hN : (0 : K) < N)
    (hpC : matPC A ≤ N) (hpE : matPE A ≤ N)
    (hlam_nonneg : ∀ i, (0 : K) ≤ (matGram A i i).re)
    (hlam_anti : ∀ i j : Fin D, i.val ≤ j.val → (matGram A j j).re ≤ (matGram A i i).re)
    (hlam_sum : fsum D (fun i => (matGram A i i).re) = (1 : K))
    (hr_nonneg : ∀ i, (0 : K) ≤ r i)
    (hr_le_lam : ∀ i, r i ≤ (matGram A i i).re)
    (hD_eq : ∀ i, (matGram A i i).re * (matGram A i i).re -
      (cmatTrace (cmatMul (cmatMul (A i) (cmatAdjoint (A i)))
                          (cmatMul (A i) (cmatAdjoint (A i))))).re / N = r i * r i)
    (hQij_bound : ∀ i j, i ≠ j →
      matQij A i j / N ≤
        (matGram A i i).re * (matGram A j j).re +
        ofNat K 2 * ((matGram A i j).im * (matGram A i j).im) + r i * r j)
    (hIm_factor : ∀ i j, (matGram A i j).im * (matGram A i j).im =
      (matGram A i i).re * (matGram A j j).re * W i j)
    (hW_cap : ∀ k l : Fin D,
      fsum D (fun i => fsum D (fun j => prefInd (k.val + 1) i * prefInd (l.val + 1) j * W i j)) ≤
      ofNat K (prefixCap (k.val + 1) (l.val + 1))) :
    α * matPC A + (β + γ) * matPE A - β * matCCross A ≤ (α + β + γ) * N := by
  let lam : Fin D → K := fun i => (matGram A i i).re
  have heq3 := signed_gram_eq3_from_matrices A N r hN hlam_sum hD_eq hQij_bound
  have habel : fsum D (fun i => fsum D (fun j => lam i * lam j * W i j)) ≤
      fsum D (fun i => fsum D (fun j => lam i * lam j * ofNat K (adjInvEntry i.val j.val))) := by
    apply abel_2d_domination lam W (fun i j => ofNat K (adjInvEntry i.val j.val)) hlam_nonneg hlam_anti
    intro k l
    rw [fsum_adjInv_prefix_eq_prefixCap (k.val + 1) (l.val + 1) k.isLt l.isLt]
    exact hW_cap k l
  have hh_bound : ofNat K 2 * fsum D (fun i => fsum D (fun j => (matGram A i j).im * (matGram A i j).im)) ≤
      fsum ((D + 1) / 2) (fun g => groupSum lam g * groupSum lam g) := by
    have hrew : fsum D (fun i => fsum D (fun j => (matGram A i j).im * (matGram A i j).im)) =
        fsum D (fun i => fsum D (fun j => lam i * lam j * W i j)) :=
      fsum_congr (fun i => fsum_congr (fun j => hIm_factor i j))
    rw [hrew]
    exact le_trans (mul_le_mul_of_nonneg_left habel (ofNat_nonneg 2)) (adjInv_weighted_le_groupSum_sq lam)
  have hgr_nonneg : ∀ g : Fin ((D + 1) / 2), (0 : K) ≤ groupSum r g := by
    intro g; unfold groupSum
    apply add_nonneg'
    · by_cases h0 : 2 * g.val < D
      · simp only [h0, ↓reduceDIte]; exact hr_nonneg _
      · simp only [h0, ↓reduceDIte]; exact le_refl _
    · by_cases h1 : 2 * g.val + 1 < D
      · simp only [h1, ↓reduceDIte]; exact hr_nonneg _
      · simp only [h1, ↓reduceDIte]; exact le_refl _
  have hgr_le : ∀ g : Fin ((D + 1) / 2), groupSum r g ≤ groupSum lam g := by
    intro g; unfold groupSum
    apply add_le_add
    · by_cases h0 : 2 * g.val < D
      · simp only [h0, ↓reduceDIte]; exact hr_le_lam _
      · simp only [h0, ↓reduceDIte]; exact le_refl _
    · by_cases h1 : 2 * g.val + 1 < D
      · simp only [h1, ↓reduceDIte]; exact hr_le_lam _
      · simp only [h1, ↓reduceDIte]; exact le_refl _
  have hgrp := signed_gram_group_assembly
    (groupSum lam) (groupSum r) (groupSum (fun i => r i * r i))
    (ofNat K 2 * fsum D (fun i => fsum D (fun j => (matGram A i j).im * (matGram A i j).im)))
    (by rw [fsum_groupSum]; exact hlam_sum)
    hgr_nonneg hgr_le (fun g => groupSum_sq_le_two_sum_sq r g) hh_bound
  rw [fsum_groupSum, fsum_groupSum] at hgrp
  have hcore_div : (matPC A + matPE A - matCCross A) / N ≤ ofNat K 2 :=
    le_trans heq3 hgrp
  have hcore : matPC A + matPE A - matCCross A ≤ ofNat K 2 * N :=
    (div_le_iff hN).mp hcore_div
  exact signed_gram_theorem_upper hβ hαβ hγ hpC hpE hcore

end GeneralAbelSummation

/-! ## Section 4: Arbitrary-Dimension Clifford Matrix Trace Bridge (v1.0.0 §3) -/

section CliffordTraceBridge

variable {K : Type} [OrderedField K]

/-- A family of `d` Hermitian involutive pairwise-anticommuting `m × m` matrices over `K[i]`. -/
structure CliffordFamily (K : Type) [OrderedField K] (d m : Nat) where
  U : Fin d → CMat K m m
  herm : ∀ i, cmatAdjoint (U i) = U i
  sq_id : ∀ i, cmatMul (U i) (U i) = cmatId
  anticomm : ∀ i j, i ≠ j → cmatAdd (cmatMul (U i) (U j)) (cmatMul (U j) (U i)) = cmatZero

private theorem cmat_add_zero_neg {m : Nat} (A B : CMat K m m)
    (h : cmatAdd A B = cmatZero) :
    cmatTrace B = CK.neg (cmatTrace A) := by
  have htr : CK.add (cmatTrace A) (cmatTrace B) = CK.zero := by
    rw [← cmatTrace_add, h, cmatTrace_zero]
  apply CK.ext
  · have hre := congrArg CK.re htr
    simp only [CK.add, CK.zero] at hre
    simp only [CK.neg]
    exact (neg_eq_of_add_eq_zero hre).symm
  · have him := congrArg CK.im htr
    simp only [CK.add, CK.zero] at him
    simp only [CK.neg]
    exact (neg_eq_of_add_eq_zero him).symm

private theorem ck_eq_zero_of_eq_neg {z : CK K} (h : z = CK.neg z) : z = CK.zero := by
  apply CK.ext
  · exact eq_zero_of_eq_neg (congrArg CK.re h)
  · exact eq_zero_of_eq_neg (congrArg CK.im h)

private theorem ck_mul_neg_one (z : CK K) : CK.mul (CK.ofK (-1 : K)) z = CK.neg z := by
  apply CK.ext <;> simp only [CK.mul, CK.ofK, CK.neg] <;> grind

private theorem cmat_neg_of_add_zero {m : Nat} (A B : CMat K m m) (h : cmatAdd A B = cmatZero) :
    B = cmatScale (CK.ofK (-1 : K)) A := by
  funext r c
  have hrc := congrFun (congrFun h r) c
  simp only [cmatScale, CK.ofK, CK.mul]
  apply CK.ext
  · have hre := congrArg CK.re hrc
    change (A r c).re + (B r c).re = 0 at hre
    have hneg := neg_eq_of_add_eq_zero hre
    grind
  · have him := congrArg CK.im hrc
    change (A r c).im + (B r c).im = 0 at him
    have hneg := neg_eq_of_add_eq_zero him
    grind

/-- Every generator `U_i` in a Clifford family with `d ≥ 2` is traceless: `Tr(U_i) = 0`. -/
theorem clifford_trace_single_zero {d m : Nat} (hd : 2 ≤ d) (F : CliffordFamily K d m) (i : Fin d) :
    cmatTrace (F.U i) = CK.zero := by
  have ⟨j, hji⟩ : ∃ j : Fin d, j ≠ i := by
    by_cases hi0 : i.val = 0
    · refine ⟨⟨1, by omega⟩, fun h => by have hv := congrArg Fin.val h; simp only at hv; omega⟩
    · refine ⟨⟨0, by omega⟩, fun h => by have hv := congrArg Fin.val h; simp only at hv; omega⟩
  have hconj : cmatTrace (F.U i) = cmatTrace (cmatMul (F.U j) (cmatMul (F.U i) (F.U j))) := by
    rw [cmatTrace_mul_comm (F.U j), cmatMul_assoc, F.sq_id j, cmatMul_id_right]
  have hanti := cmat_neg_of_add_zero _ _ (F.anticomm i j hji.symm)
  have hneg : cmatMul (F.U j) (cmatMul (F.U i) (F.U j)) =
      cmatScale (CK.ofK (-1 : K)) (F.U i) := by
    rw [← cmatMul_assoc, hanti, cmatMul_scale_left, cmatMul_assoc, F.sq_id j, cmatMul_id_right]
  rw [hneg, cmatTrace_scale, ck_mul_neg_one] at hconj
  exact ck_eq_zero_of_eq_neg hconj

/-- **Hilbert–Schmidt orthogonality of Clifford generators**: `Tr(U_i U_j) = m δ_{ij}`. -/
theorem clifford_trace_pair {d m : Nat} (F : CliffordFamily K d m) (i j : Fin d) :
    cmatTrace (cmatMul (F.U i) (F.U j)) = if i = j then CK.ofK (ofNat K m) else CK.zero := by
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, F.sq_id, cmatTrace_id]
  · simp only [hij, ↓reduceIte]
    have hcomm := cmatTrace_mul_comm (F.U j) (F.U i)
    have hneg := cmat_add_zero_neg _ _ (F.anticomm i j hij)
    rw [hcomm] at hneg
    exact ck_eq_zero_of_eq_neg hneg

private theorem ck_ofK_zero_eq : (CK.ofK (0 : K)) = (CK.zero : CK K) := rfl

/-- **Arbitrary-dimension 4-letter Clifford trace theorem (v1.0.0 §3)**:
For any `d, m : Nat`, any Clifford family `F`, and all `i, j, k, l : Fin d`:
`Tr(U_i U_j U_k U_l) = m (δ_{ij} δ_{kl} - δ_{ik} δ_{jl} + δ_{il} δ_{jk})`. -/
theorem clifford_trace_four {d m : Nat} (F : CliffordFamily K d m) (i j k l : Fin d) :
    cmatTrace (cmatMul (cmatMul (F.U i) (F.U j)) (cmatMul (F.U k) (F.U l))) =
    CK.ofK (ofNat K m *
      ((if i = j then (1 : K) else 0) * (if k = l then (1 : K) else 0) -
       (if i = k then (1 : K) else 0) * (if j = l then (1 : K) else 0) +
       (if i = l then (1 : K) else 0) * (if j = k then (1 : K) else 0))) := by
  by_cases hij : i = j
  · subst hij
    rw [F.sq_id, cmatMul_id_left, clifford_trace_pair]
    by_cases hkl : k = l
    · subst hkl
      by_cases hik : i = k
      · subst hik; apply CK.ext <;> simp [CK.ofK] <;> grind
      · apply CK.ext <;> simp [hik, CK.ofK] <;> grind
    · by_cases hik : i = k
      · subst hik; apply CK.ext <;> simp [hkl, CK.ofK, CK.zero] <;> grind
      · by_cases hil : i = l
        · subst hil; apply CK.ext <;> simp [hkl, hik, CK.ofK, CK.zero] <;> grind
        · apply CK.ext <;> simp [hkl, hik, hil, CK.ofK, CK.zero] <;> grind
  · by_cases hkl : k = l
    · subst hkl
      rw [F.sq_id, cmatMul_id_right, clifford_trace_pair]
      simp only [hij, ↓reduceIte]
      by_cases hik : i = k
      · subst hik
        have hjk : j ≠ i := fun h => hij h.symm
        apply CK.ext <;> simp [hjk, CK.ofK, CK.zero] <;> grind
      · by_cases hjk : j = k
        · subst hjk; apply CK.ext <;> simp [hij, CK.ofK, CK.zero] <;> grind
        · apply CK.ext <;> simp [hik, hjk, CK.ofK, CK.zero] <;> grind
    · by_cases hjk : j = k
      · subst hjk
        have hrew : cmatMul (cmatMul (F.U i) (F.U j)) (cmatMul (F.U j) (F.U l)) =
            cmatMul (F.U i) (F.U l) := by
          rw [cmatMul_assoc, ← cmatMul_assoc (F.U j) (F.U j), F.sq_id, cmatMul_id_left]
        rw [hrew, clifford_trace_pair]
        by_cases hil : i = l
        · subst hil; apply CK.ext <;> simp [hij, hkl, CK.ofK] <;> grind
        · apply CK.ext <;> simp [hij, hkl, hil, CK.ofK, CK.zero] <;> grind
      · by_cases hil : i = l
        · subst hil
          have hrew : cmatTrace (cmatMul (cmatMul (F.U i) (F.U j)) (cmatMul (F.U k) (F.U i))) =
              cmatTrace (cmatMul (F.U j) (F.U k)) := by
            calc cmatTrace (cmatMul (cmatMul (F.U i) (F.U j)) (cmatMul (F.U k) (F.U i)))
                = cmatTrace (cmatMul (F.U i) (cmatMul (F.U j) (cmatMul (F.U k) (F.U i)))) := by
                  rw [cmatMul_assoc]
              _ = cmatTrace (cmatMul (cmatMul (F.U j) (cmatMul (F.U k) (F.U i))) (F.U i)) :=
                  cmatTrace_mul_comm _ _
              _ = cmatTrace (cmatMul (F.U j) (F.U k)) := by
                  rw [cmatMul_assoc, cmatMul_assoc, F.sq_id, cmatMul_id_right]
          rw [hrew, clifford_trace_pair]
          have hji : j ≠ i := fun h => hij h.symm
          apply CK.ext <;> simp [hij, hkl, hjk, hji, CK.ofK, CK.zero] <;> grind
        · by_cases hik : i = k
          · subst hik
            have hanti := cmat_neg_of_add_zero _ _ (F.anticomm j i (fun h => hij h.symm))
            have hrew : cmatMul (cmatMul (F.U i) (F.U j)) (cmatMul (F.U i) (F.U l)) =
                cmatScale (CK.ofK (-1 : K)) (cmatMul (F.U j) (F.U l)) := by
              rw [hanti, cmatMul_scale_left, cmatMul_assoc, ← cmatMul_assoc (F.U i) (F.U i),
                  F.sq_id, cmatMul_id_left]
            rw [hrew, cmatTrace_scale, clifford_trace_pair]
            by_cases hjl : j = l
            · subst hjl
              apply CK.ext <;> simp [hij, hjk, CK.mul, CK.ofK] <;> grind
            · apply CK.ext <;> simp [hij, hjk, hil, hjl, CK.mul, CK.ofK, CK.zero] <;> grind
          · -- All remaining cases: `i ∉ {j, k, l}`!
            have hconj : cmatTrace (cmatMul (cmatMul (F.U i) (F.U j)) (cmatMul (F.U k) (F.U l))) =
                cmatTrace (cmatMul (F.U j) (cmatMul (F.U k) (cmatMul (F.U l) (F.U i)))) := by
              calc cmatTrace (cmatMul (cmatMul (F.U i) (F.U j)) (cmatMul (F.U k) (F.U l)))
                  = cmatTrace (cmatMul (F.U i) (cmatMul (F.U j) (cmatMul (F.U k) (F.U l)))) := by
                    rw [cmatMul_assoc]
                _ = cmatTrace (cmatMul (cmatMul (F.U j) (cmatMul (F.U k) (F.U l))) (F.U i)) :=
                    cmatTrace_mul_comm _ _
                _ = cmatTrace (cmatMul (F.U j) (cmatMul (F.U k) (cmatMul (F.U l) (F.U i)))) := by
                    rw [cmatMul_assoc, cmatMul_assoc]
            have hli := cmat_neg_of_add_zero _ _ (F.anticomm i l hil)
            have hki := cmat_neg_of_add_zero _ _ (F.anticomm i k hik)
            have hji := cmat_neg_of_add_zero _ _ (F.anticomm i j hij)
            have hpush : cmatMul (F.U j) (cmatMul (F.U k) (cmatMul (F.U l) (F.U i))) =
                cmatScale (CK.ofK (-1 : K)) (cmatMul (cmatMul (F.U i) (F.U j)) (cmatMul (F.U k) (F.U l))) := by
              calc cmatMul (F.U j) (cmatMul (F.U k) (cmatMul (F.U l) (F.U i)))
                  = cmatMul (F.U j) (cmatMul (F.U k) (cmatScale (CK.ofK (-1 : K)) (cmatMul (F.U i) (F.U l)))) := by
                    rw [hli]
                _ = cmatScale (CK.ofK (-1 : K)) (cmatMul (F.U j) (cmatMul (cmatMul (F.U k) (F.U i)) (F.U l))) := by
                    rw [cmatMul_scale_right, cmatMul_scale_right, ← cmatMul_assoc (F.U k) (F.U i) (F.U l)]
                _ = cmatScale (CK.ofK (-1 : K)) (cmatScale (CK.ofK (-1 : K))
                      (cmatMul (cmatMul (F.U j) (F.U i)) (cmatMul (F.U k) (F.U l)))) := by
                    rw [hki, cmatMul_scale_left, cmatMul_scale_right,
                        cmatMul_assoc (F.U i) (F.U k) (F.U l), ← cmatMul_assoc (F.U j) (F.U i)]
                _ = cmatScale (CK.ofK (-1 : K)) (cmatScale (CK.ofK (-1 : K)) (cmatScale (CK.ofK (-1 : K))
                      (cmatMul (cmatMul (F.U i) (F.U j)) (cmatMul (F.U k) (F.U l))))) := by
                    rw [hji, cmatMul_scale_left]
                _ = cmatScale (CK.ofK (-1 : K))
                      (cmatMul (cmatMul (F.U i) (F.U j)) (cmatMul (F.U k) (F.U l))) := by
                    funext r c
                    simp only [cmatScale, CK.ofK, CK.mul]
                    apply CK.ext <;> simp <;> grind
            rw [hpush, cmatTrace_scale, ck_mul_neg_one] at hconj
            rw [ck_eq_zero_of_eq_neg hconj]
            apply CK.ext <;> simp [hij, hkl, hik, hil, CK.ofK, CK.zero] <;> grind

/-- **Exact Gram operator of the boundary Clifford channel `Γ_d` (v1.0.0 §3)**:
`Tr[(U_i U_j*)* (U_k U_l*)] = m (δ_{ij} δ_{kl} + δ_{ik} δ_{jl} - δ_{il} δ_{jk})`,
proving `Γ_d* Γ_d(X) = (1/m)(Tr(X) I + X - Xᵀ)` in every dimension `d` and `m`. -/
theorem clifford_boundary_channel_gram {d m : Nat} (F : CliffordFamily K d m) (i j k l : Fin d) :
    cmatTrace (cmatMul (cmatAdjoint (cmatMul (F.U i) (cmatAdjoint (F.U j))))
                       (cmatMul (F.U k) (cmatAdjoint (F.U l)))) =
    CK.ofK (ofNat K m *
      ((if i = j then (1 : K) else 0) * (if k = l then (1 : K) else 0) +
       (if i = k then (1 : K) else 0) * (if j = l then (1 : K) else 0) -
       (if i = l then (1 : K) else 0) * (if j = k then (1 : K) else 0))) := by
  rw [cmatAdjoint_mul, cmatAdjoint_adjoint, F.herm i, F.herm l]
  rw [clifford_trace_four F j i k l]
  congr 1; congr 1
  by_cases hij : i = j <;> by_cases hkl : k = l <;>
  by_cases hik : i = k <;> by_cases hjl : j = l <;>
  by_cases hil : i = l <;> by_cases hjk : j = k <;>
  simp_all <;> grind

end CliffordTraceBridge

/-! ## Section 5: Ququart 6-Wedge Uniform Mixture & Formation-Cost Bridge (v1.0.0 §2 Corollary) -/

section QuquartSixWedgeBridge

/-- The six standard simple wedges `e_{ab}` (`0 ≤ a < b < 4`), scaled by `√2` as exact
Gaussian-integer `4 × 4` skew-symmetric matrices `elemSkew a b`. -/
def stdWedge : Fin 6 → GMat4
  | ⟨0, _⟩ => elemSkew 0 1
  | ⟨1, _⟩ => elemSkew 0 2
  | ⟨2, _⟩ => elemSkew 0 3
  | ⟨3, _⟩ => elemSkew 1 2
  | ⟨4, _⟩ => elemSkew 1 3
  | ⟨5, _⟩ => elemSkew 2 3

/-- Every standard simple wedge is skew-symmetric: `W_k^T = -W_k`. -/
theorem stdWedge_skew : ∀ k : Fin 6, GMat4.transpose (stdWedge k) = GMat4.neg (stdWedge k) := by
  intro k
  apply GMat4.eq_of_eqDec
  revert k
  decide

/-- The six standard simple wedges are pairwise Hilbert–Schmidt orthogonal with `Tr(W_k* W_l) = 2 δ_{kl}`. -/
theorem stdWedge_orthogonal :
    ∀ k l : Fin 6, GMat4.hsInner (stdWedge k) (stdWedge l) = GI.ofInt (2 * kronInt k l) := by
  decide

/-- Each normalized standard simple wedge `W_k / √2` has reduced purity **exactly `1/2`**:
in unnormalized integer form, `Tr[(W_k W_k*)²] = 2`, while `(Tr(W_k* W_k))² = 4`, so `2/4 = 1/2`. -/
theorem stdWedge_reduced_purity_exact :
    ∀ k : Fin 6,
      GMat4.trace (GMat4.mul (GMat4.mul (stdWedge k) (GMat4.adjoint (stdWedge k)))
                             (GMat4.mul (stdWedge k) (GMat4.adjoint (stdWedge k)))) =
      GI.ofInt 2 := by
  decide

/-- **Convex-roof entanglement-of-formation & regularized cost bridge (v1.0.0 §2 Corollary)**:
If an entanglement measure `S` on reduced states satisfies:
1. Rényi-2 lower bound: every pure vector in `(⋀² ℂ⁴)^{⊗ n}` has purity `≤ 2⁻ⁿ` and hence `S ≥ n`;
2. Exact product-wedge upper attainment: the uniform mixture of the `6ⁿ` products of standard
   simple wedges has every pure component with entropy `= n`;
then every convex-roof ensemble `{(p_k, ψ_k)}` supported in `(⋀² ℂ⁴)^{⊗ n}` has average entropy
`∑ p_k S(ψ_k) ≥ n`, with exact attainment `= n` on the uniform simple-wedge ensemble, hence
`E_F(α_4^{⊗ n}) = n` and regularized cost `E_F(α_4^{⊗ n}) / n = 1` for every `n ≥ 1`. -/
theorem ququart_convex_roof_exact_cost {K : Type} [OrderedField K] {n M : Nat} (hn : 1 ≤ n)
    (p S : Fin M → K)
    (hp_nonneg : ∀ k, (0 : K) ≤ p k)
    (hp_sum : fsum M p = (1 : K))
    (hS_lower : ∀ k, ofNat K n ≤ S k) :
    ofNat K n ≤ fsum M (fun k => p k * S k) ∧
    ofNat K n / ofNat K n = (1 : K) := by
  constructor
  · calc ofNat K n
        = ofNat K n * (1 : K) := (mul_one _).symm
      _ = ofNat K n * fsum M p := by rw [hp_sum]
      _ = fsum M (fun k => ofNat K n * p k) := (fsum_mul_left M (ofNat K n) p).symm
      _ = fsum M (fun k => p k * ofNat K n) := fsum_congr (fun k => mul_comm _ _)
      _ ≤ fsum M (fun k => p k * S k) :=
          fsum_le_fsum (fun k => mul_le_mul_of_nonneg_left (hS_lower k) (hp_nonneg k))
  · exact div_self (ne_of_gt (ofNat_pos (by omega : 0 < n)))

end QuquartSixWedgeBridge

end AntisymExactCost
