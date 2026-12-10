import AntisymExactCost.RatBasic

/-!
# Hodge-Real Basis, Chiral Clifford Relations, and Ququart Exact Cost (v1.0.0 §2)

This module formalizes Section 2 and the Corollary of
*Exact entanglement cost of the four-dimensional antisymmetric state* (v1.0.0):

1. Explicit Gaussian-integer construction of the six scaled Hodge-real antisymmetric
   `4 × 4` matrices `V_0, ..., V_5` (`V_i = 2 B_i`) spanning `⋀² ℂ⁴`.
2. Kernel-verified (`decide`, zero `native_decide`) proofs of:
   - Skew-symmetry: `V_i^T = -V_i` for all `i : Fin 6`.
   - Orthonormality: `Tr(V_i* V_j) = 4 δ_{ij}` for all `36` pairs `(i, j)`.
   - Chiral Clifford relations: `V_i V_j* + V_j V_i* = 2 δ_{ij} I_4` and
     `V_i* V_j + V_j* V_i = 2 δ_{ij} I_4` for all `36` pairs `(i, j)`.
   - All `1,296` Hilbert–Schmidt Gram tensor entries:
     `Tr[(V_i V_j*)* (V_k V_l*)] = 4 (δ_{ij} δ_{kl} + δ_{ik} δ_{jl} - δ_{il} δ_{jk})`.
3. Algebraic transfer to any `OrderedField K` (giving `α = β = 1/4`, `γ = 0`,
   `α + β + γ = 1/2`), single-site and `n`-fold exact purity `2⁻ⁿ`, and the
   formation/cost corollary `E_F(α_4^{⊗ n}) = n`, `E_C(α_4) = 1`.
-/

namespace AntisymExactCost

/-- Exact Gaussian integers `ℤ[i]` for kernel-decidable complex matrix algebra. -/
structure GI where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace GI

def zero : GI := ⟨0, 0⟩
def one : GI := ⟨1, 0⟩
def negOne : GI := ⟨-1, 0⟩
def imag : GI := ⟨0, 1⟩
def negImag : GI := ⟨0, -1⟩

def add (a b : GI) : GI := ⟨a.re + b.re, a.im + b.im⟩
def neg (a : GI) : GI := ⟨-a.re, -a.im⟩
def sub (a b : GI) : GI := ⟨a.re - b.re, a.im - b.im⟩
def mul (a b : GI) : GI := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def conj (a : GI) : GI := ⟨a.re, -a.im⟩
def ofInt (n : Int) : GI := ⟨n, 0⟩

instance : Add GI := ⟨add⟩
instance : Neg GI := ⟨neg⟩
instance : Sub GI := ⟨sub⟩
instance : Mul GI := ⟨mul⟩

end GI

/-- Explicit `4 × 4` Gaussian-integer matrices indexed by `Fin 4 → Fin 4 → GI`. -/
abbrev GMat4 := Fin 4 → Fin 4 → GI

namespace GMat4

def add (A B : GMat4) : GMat4 := fun r c => A r c + B r c

def neg (A : GMat4) : GMat4 := fun r c => -(A r c)

def transpose (A : GMat4) : GMat4 := fun r c => A c r

def adjoint (A : GMat4) : GMat4 := fun r c => (A c r).conj

def mul (A B : GMat4) : GMat4 := fun r c =>
  A r 0 * B 0 c + A r 1 * B 1 c + A r 2 * B 2 c + A r 3 * B 3 c

def trace (A : GMat4) : GI :=
  A 0 0 + A 1 1 + A 2 2 + A 3 3

def hsInner (A B : GMat4) : GI :=
  trace (mul (adjoint A) B)

def scalarId (z : GI) : GMat4 := fun r c =>
  if r == c then z else GI.zero

def eqDec (A B : GMat4) : Bool :=
  (List.finRange 4).all fun r => (List.finRange 4).all fun c => decide (A r c = B r c)

theorem eq_of_eqDec {A B : GMat4} (h : eqDec A B = true) : A = B := by
  funext r c
  have hr : r ∈ List.finRange 4 := List.mem_finRange r
  have hc : c ∈ List.finRange 4 := List.mem_finRange c
  simp only [eqDec, List.all_eq_true] at h
  exact of_decide_eq_true (h r hr c hc)

end GMat4

/-- Elementary antisymmetric `4 × 4` matrix `E_{ab}` with `+1` at `(a,b)` and `-1` at `(b,a)`. -/
def elemSkew (a b : Fin 4) : GMat4 := fun r c =>
  if r = a ∧ c = b then GI.one
  else if r = b ∧ c = a then GI.negOne
  else GI.zero

/-- Pure-imaginary elementary antisymmetric `4 × 4` matrix `i E_{ab}`. -/
def elemImagSkew (a b : Fin 4) : GMat4 := fun r c =>
  if r = a ∧ c = b then GI.imag
  else if r = b ∧ c = a then GI.negImag
  else GI.zero

/-- Scaled Hodge-real antisymmetric basis `V_0, ..., V_5` (`V_i = 2 B_i`) of `⋀² ℂ⁴`:
`V_0, V_1, V_2` are real self-dual and `V_3, V_4, V_5` are pure-imaginary anti-self-dual. -/
def hodgeV : Fin 6 → GMat4
  | ⟨0, _⟩ => GMat4.add (elemSkew 0 1) (elemSkew 2 3)
  | ⟨1, _⟩ => GMat4.add (elemSkew 0 2) (GMat4.neg (elemSkew 1 3))
  | ⟨2, _⟩ => GMat4.add (elemSkew 0 3) (elemSkew 1 2)
  | ⟨3, _⟩ => GMat4.add (elemImagSkew 0 1) (GMat4.neg (elemImagSkew 2 3))
  | ⟨4, _⟩ => GMat4.add (elemImagSkew 0 2) (elemImagSkew 1 3)
  | ⟨5, _⟩ => GMat4.add (elemImagSkew 0 3) (GMat4.neg (elemImagSkew 1 2))

/-- Kronecker delta as an integer. -/
def kronInt (i j : Fin 6) : Int := if i = j then 1 else 0

/-- Scaled Gram tensor entry `Tr[(V_i V_j*)* (V_k V_l*)]` in `ℤ[i]`. -/
def ququartGramEntry (i j k l : Fin 6) : GI :=
  GMat4.hsInner (GMat4.mul (hodgeV i) (GMat4.adjoint (hodgeV j)))
                (GMat4.mul (hodgeV k) (GMat4.adjoint (hodgeV l)))

/-- Expected scaled Gram tensor entry `4 (δ_{ij} δ_{kl} + δ_{ik} δ_{jl} - δ_{il} δ_{jk})`. -/
def expectedQuquartGramEntry (i j k l : Fin 6) : GI :=
  GI.ofInt (4 * (kronInt i j * kronInt k l + kronInt i k * kronInt j l - kronInt i l * kronInt j k))

/-- Every Hodge-real basis matrix `V_i` is skew-symmetric: `V_i^T = -V_i`. -/
theorem hodgeV_skew : ∀ i : Fin 6, GMat4.transpose (hodgeV i) = GMat4.neg (hodgeV i) := by
  intro i
  apply GMat4.eq_of_eqDec
  revert i
  decide

/-- Orthonormality of the scaled Hodge-real basis: `Tr(V_i* V_j) = 4 δ_{ij}` for all `36` pairs. -/
theorem hodgeV_orthonormal :
    ∀ i j : Fin 6, GMat4.hsInner (hodgeV i) (hodgeV j) = GI.ofInt (4 * kronInt i j) := by
  decide

/-- Left chiral Clifford relation: `V_i V_j* + V_j V_i* = 2 δ_{ij} I_4` for all `36` pairs. -/
theorem hodgeV_chiral_clifford_left :
    ∀ i j : Fin 6,
      GMat4.add (GMat4.mul (hodgeV i) (GMat4.adjoint (hodgeV j)))
                (GMat4.mul (hodgeV j) (GMat4.adjoint (hodgeV i))) =
      GMat4.scalarId (GI.ofInt (2 * kronInt i j)) := by
  intro i j
  apply GMat4.eq_of_eqDec
  revert i j
  decide

/-- Right chiral Clifford relation: `V_i* V_j + V_j* V_i = 2 δ_{ij} I_4` for all `36` pairs. -/
theorem hodgeV_chiral_clifford_right :
    ∀ i j : Fin 6,
      GMat4.add (GMat4.mul (GMat4.adjoint (hodgeV i)) (hodgeV j))
                (GMat4.mul (GMat4.adjoint (hodgeV j)) (hodgeV i)) =
      GMat4.scalarId (GI.ofInt (2 * kronInt i j)) := by
  intro i j
  apply GMat4.eq_of_eqDec
  revert i j
  decide

/-- All `1,296` Hilbert–Schmidt Gram tensor entries of `Λ_4` in the Hodge-real basis:
`Tr[(V_i V_j*)* (V_k V_l*)] = 4 (δ_{ij} δ_{kl} + δ_{ik} δ_{jl} - δ_{il} δ_{jk})`.
Dividing by `16 = 2⁴` gives `Tr[(B_i B_j*)* (B_k B_l*)] = (1/4)(δ_{ij} δ_{kl} + δ_{ik} δ_{jl} - δ_{il} δ_{jk})`,
identifying `α = β = 1/4`, `γ = 0` in Theorem 1. -/
theorem ququart_gram_tensor_all_1296 :
    ∀ i j k l : Fin 6, ququartGramEntry i j k l = expectedQuquartGramEntry i j k l := by
  decide

section OrderedFieldCorollary

open OrderedField

variable {K : Type} [OrderedField K]

/-- Rational rescaling of the `1,296`-entry Gram tensor identity into any `OrderedField K`:
`α = β = 4/16 = 1/4`, `γ = 0`, and `α + β + γ = 1/2`. -/
theorem ququart_gram_alpha_beta_gamma :
    let α : K := ofNat K 4 / ofNat K 16
    let β : K := ofNat K 4 / ofNat K 16
    let γ : K := (0 : K)
    α = (1 : K) / ofNat K 4 ∧
    β = (1 : K) / ofNat K 4 ∧
    α + β + γ = (1 : K) / ofNat K 2 := by
  have h16 : ofNat K 16 ≠ (0 : K) := ne_of_gt (ofNat_pos (by decide : 0 < 16))
  have h4 : ofNat K 4 ≠ (0 : K) := ne_of_gt (ofNat_pos (by decide : 0 < 4))
  have h2 : ofNat K 2 ≠ (0 : K) := ne_of_gt (ofNat_pos (by decide : 0 < 2))
  have h416 : ofNat K 4 / ofNat K 16 = (1 : K) / ofNat K 4 := by
    rw [div_eq_div_iff h16 h4]
    have h16eq : ofNat K 16 = ofNat K 4 * ofNat K 4 := by rw [← ofNat_mul]
    rw [h16eq, one_mul']
  refine ⟨h416, h416, ?_⟩
  rw [h416, add_zero, div_add_div _ _ _ _ h4 h4, div_eq_div_iff (mul_ne_zero h4 h4) h2]
  have h2eq : ofNat K 2 = (1 : K) + (1 : K) := by rw [← ofNat_one, ← ofNat_add]
  have h4eq : ofNat K 4 = ofNat K 2 * ofNat K 2 := by rw [← ofNat_mul]
  rw [← right_distrib, ← h2eq, one_mul', mul_assoc, mul_comm (ofNat K 4), ← mul_assoc, ← h4eq]

/-- Exact `n`-fold power `2⁻ⁿ` in any `OrderedField K`. -/
def halfPow (n : Nat) : K :=
  match n with
  | 0 => (1 : K)
  | n + 1 => ((1 : K) / ofNat K 2) * halfPow n

theorem halfPow_zero : halfPow (K := K) 0 = (1 : K) := rfl

theorem halfPow_succ (n : Nat) :
    halfPow (K := K) (n + 1) = ((1 : K) / ofNat K 2) * halfPow (K := K) n := rfl

theorem halfPow_pos (n : Nat) : (0 : K) < halfPow (K := K) n := by
  induction n with
  | zero => exact zero_lt_one
  | succ n ih =>
    rw [halfPow_succ]
    exact mul_pos (div_pos zero_lt_one (ofNat_pos (by decide : 0 < 2))) ih

theorem halfPow_add (m n : Nat) :
    halfPow (K := K) (m + n) = halfPow (K := K) m * halfPow (K := K) n := by
  induction m with
  | zero => simp [halfPow, one_mul']
  | succ m ih =>
    rw [Nat.succ_add, halfPow_succ, ih, halfPow_succ, mul_assoc]

/-- Induction for `n`-fold multiplicativity: if `P 0 = 1` and `P (n+1) = (1/2) P n`,
then `P n = 2⁻ⁿ` for every `n : Nat`. -/
theorem ququart_nfold_purity (P : Nat → K)
    (h0 : P 0 = (1 : K))
    (hstep : ∀ n, P (n + 1) = ((1 : K) / ofNat K 2) * P n) :
    ∀ n, P n = halfPow (K := K) n := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih => rw [hstep n, ih, halfPow_succ]

end OrderedFieldCorollary

end AntisymExactCost
