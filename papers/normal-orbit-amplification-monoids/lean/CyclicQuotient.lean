import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

namespace NormalOrbitMonoids

open Matrix

/-- The noncommutative Heron quartic polynomial `H(X, Z, C)`. -/
def heronPoly {R : Type*} [Ring R] (X Z C : R) : R :=
  X ^ 2 * Z ^ 2 + Z ^ 2 * X ^ 2 + X ^ 2 * C ^ 2 + C ^ 2 * X ^ 2 +
    Z ^ 2 * C ^ 2 + C ^ 2 * Z ^ 2 - X ^ 4 - Z ^ 4 - C ^ 4

/-- The asymmetric cubic quotient polynomial `Q₀(X, Z, C)` from Section 2 of the main paper. -/
def quotientPolyRaw {R : Type*} [Ring R] (X Z C : R) : R :=
  let L := -(X + Z)
  let P := X ^ 2 + Z ^ 2
  2 * (P * C + L * P) - (C ^ 3 + L * C ^ 2 + L ^ 2 * C + L ^ 3)

/-- The scalar Heron identity `H(x, z, c) = (x + z + c) * Q₀(x, z, c)` in any commutative ring. -/
theorem scalar_heron_eq_mul_quotient {R : Type*} [CommRing R] (x z c : R) :
    heronPoly x z c = (x + z + c) * quotientPolyRaw x z c := by
  unfold heronPoly quotientPolyRaw
  ring

private lemma trace_mul_cycle3 {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [CommRing R] (A B C : Matrix n n R) :
    Matrix.trace (A * B * C) = Matrix.trace (C * A * B) := by
  rw [Matrix.trace_mul_comm (A * B) C, Matrix.mul_assoc]

private lemma trace_sub_mul_telescoping {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [CommRing R] (C L : Matrix n n R) :
    Matrix.trace ((C - L) * (C ^ 3 + L * C ^ 2 + L ^ 2 * C + L ^ 3)) =
      Matrix.trace (C ^ 4) - Matrix.trace (L ^ 4) := by
  have hexp :
      (C - L) * (C ^ 3 + L * C ^ 2 + L ^ 2 * C + L ^ 3) =
        C ^ 4 + C * (L * C ^ 2) + C * (L ^ 2 * C) + C * L ^ 3 -
          (L * C ^ 3 + L ^ 2 * C ^ 2 + L ^ 3 * C + L ^ 4) := by
    noncomm_ring
  rw [hexp]
  simp only [Matrix.trace_sub, Matrix.trace_add]
  have h1 : Matrix.trace (C * (L * C ^ 2)) = Matrix.trace (L * C ^ 3) := by
    have : L * C ^ 3 = (L * C ^ 2) * C := by noncomm_ring
    rw [this, Matrix.trace_mul_comm]
  have h2 : Matrix.trace (C * (L ^ 2 * C)) = Matrix.trace (L ^ 2 * C ^ 2) := by
    have : L ^ 2 * C ^ 2 = (L ^ 2 * C) * C := by noncomm_ring
    rw [this, Matrix.trace_mul_comm]
  have h3 : Matrix.trace (C * L ^ 3) = Matrix.trace (L ^ 3 * C) :=
    Matrix.trace_mul_comm C (L ^ 3)
  rw [h1, h2, h3]
  ring

private lemma trace_sub_mul_telescoping_rev {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [CommRing R] (C L : Matrix n n R) :
    Matrix.trace ((C - L) * (C ^ 3 + C ^ 2 * L + C * L ^ 2 + L ^ 3)) =
      Matrix.trace (C ^ 4) - Matrix.trace (L ^ 4) := by
  have hexp :
      (C - L) * (C ^ 3 + C ^ 2 * L + C * L ^ 2 + L ^ 3) =
        C ^ 4 + C ^ 3 * L + C ^ 2 * L ^ 2 + C * L ^ 3 -
          (L * C ^ 3 + L * (C ^ 2 * L) + L * (C * L ^ 2) + L ^ 4) := by
    noncomm_ring
  rw [hexp]
  simp only [Matrix.trace_sub, Matrix.trace_add]
  have h1 : Matrix.trace (L * C ^ 3) = Matrix.trace (C ^ 3 * L) :=
    Matrix.trace_mul_comm L (C ^ 3)
  have h2 : Matrix.trace (L * (C ^ 2 * L)) = Matrix.trace (C ^ 2 * L ^ 2) := by
    have : C ^ 2 * L ^ 2 = (C ^ 2 * L) * L := by noncomm_ring
    rw [this, Matrix.trace_mul_comm]
  have h3 : Matrix.trace (L * (C * L ^ 2)) = Matrix.trace (C * L ^ 3) := by
    have : C * L ^ 3 = (C * L ^ 2) * L := by noncomm_ring
    rw [this, Matrix.trace_mul_comm]
  rw [h1, h2, h3]
  ring

private lemma trace_sub_mul_P_part {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [CommRing R] (C L P : Matrix n n R) :
    Matrix.trace ((C - L) * (P * C + L * P)) =
      Matrix.trace (P * C ^ 2) - Matrix.trace (P * L ^ 2) := by
  have hexp :
      (C - L) * (P * C + L * P) =
        C * (P * C) + C * (L * P) - (L * (P * C) + L ^ 2 * P) := by
    noncomm_ring
  rw [hexp]
  simp only [Matrix.trace_sub, Matrix.trace_add]
  have h1 : Matrix.trace (C * (P * C)) = Matrix.trace (P * C ^ 2) := by
    have : P * C ^ 2 = (P * C) * C := by noncomm_ring
    rw [this, Matrix.trace_mul_comm]
  have h2 : Matrix.trace (C * (L * P)) = Matrix.trace (L * (P * C)) := by
    rw [Matrix.trace_mul_comm C (L * P), Matrix.mul_assoc]
  have h3 : Matrix.trace (L ^ 2 * P) = Matrix.trace (P * L ^ 2) :=
    Matrix.trace_mul_comm (L ^ 2) P
  rw [h1, h2, h3]
  ring

private lemma trace_sub_mul_P_part_rev {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [CommRing R] (C L P : Matrix n n R) :
    Matrix.trace ((C - L) * (C * P + P * L)) =
      Matrix.trace (P * C ^ 2) - Matrix.trace (P * L ^ 2) := by
  have hexp :
      (C - L) * (C * P + P * L) =
        C ^ 2 * P + C * (P * L) - (L * (C * P) + L * (P * L)) := by
    noncomm_ring
  rw [hexp]
  simp only [Matrix.trace_sub, Matrix.trace_add]
  have h1 : Matrix.trace (C ^ 2 * P) = Matrix.trace (P * C ^ 2) :=
    Matrix.trace_mul_comm (C ^ 2) P
  have h2 : Matrix.trace (L * (C * P)) = Matrix.trace (C * (P * L)) := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (L * C) P, Matrix.mul_assoc,
      Matrix.trace_mul_comm P (L * C)]
    -- simpler: L * (C * P) -> (C * P) * L = C * (P * L)
    rw [Matrix.trace_mul_comm L (C * P), Matrix.mul_assoc]
  have h3 : Matrix.trace (L * (P * L)) = Matrix.trace (P * L ^ 2) := by
    have : P * L ^ 2 = (P * L) * L := by noncomm_ring
    rw [this, Matrix.trace_mul_comm]
  rw [h1, h2, h3]
  ring

private lemma trace_two_var_reduction {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [CommRing R] (X Z : Matrix n n R) :
    let L := -(X + Z)
    let P := X ^ 2 + Z ^ 2
    2 * Matrix.trace (X ^ 2 * Z ^ 2) - Matrix.trace (X ^ 4) - Matrix.trace (Z ^ 4) +
        2 * Matrix.trace (P * L ^ 2) - Matrix.trace (L ^ 4) =
      Matrix.trace ((Z * X - X * Z) * (X * Z - Z * X)) := by
  intro L P
  set M := X * Z + Z * X
  have hL2 : L ^ 2 = P + M := by
    dsimp [L, P, M]
    noncomm_ring
  have hL4 : L ^ 4 = P ^ 2 + P * M + M * P + M ^ 2 := by
    have : L ^ 4 = L ^ 2 * L ^ 2 := by noncomm_ring
    rw [this, hL2]
    noncomm_ring
  have hPL2 : P * L ^ 2 = P ^ 2 + P * M := by
    rw [hL2]
    noncomm_ring
  have htr_MP : Matrix.trace (M * P) = Matrix.trace (P * M) := Matrix.trace_mul_comm M P
  have hP2 : P ^ 2 = X ^ 4 + X ^ 2 * Z ^ 2 + Z ^ 2 * X ^ 2 + Z ^ 4 := by
    dsimp [P]; noncomm_ring
  have htr_Z2X2 : Matrix.trace (Z ^ 2 * X ^ 2) = Matrix.trace (X ^ 2 * Z ^ 2) :=
    Matrix.trace_mul_comm (Z ^ 2) (X ^ 2)
  have hM2 : M ^ 2 = X * Z * X * Z + X * (Z ^ 2 * X) + Z * (X ^ 2 * Z) + Z * X * Z * X := by
    dsimp [M]; noncomm_ring
  have htr_XZ2X : Matrix.trace (X * (Z ^ 2 * X)) = Matrix.trace (X ^ 2 * Z ^ 2) := by
    have : X ^ 2 * Z ^ 2 = X * (X * Z ^ 2) := by noncomm_ring
    rw [Matrix.trace_mul_comm X (Z ^ 2 * X)]
    have h4 : Z ^ 2 * X * X = Z ^ 2 * X ^ 2 := by noncomm_ring
    rw [h4, htr_Z2X2]
  have htr_ZX2Z : Matrix.trace (Z * (X ^ 2 * Z)) = Matrix.trace (X ^ 2 * Z ^ 2) := by
    rw [Matrix.trace_mul_comm Z (X ^ 2 * Z)]
    have h4 : X ^ 2 * Z * Z = X ^ 2 * Z ^ 2 := by noncomm_ring
    rw [h4]
  have htr_ZXZX : Matrix.trace (Z * X * Z * X) = Matrix.trace (X * Z * X * Z) := by
    have h4 : Z * X * Z * X = Z * (X * Z * X) := by noncomm_ring
    have h5 : X * Z * X * Z = (X * Z * X) * Z := by noncomm_ring
    rw [h4, h5, Matrix.trace_mul_comm]
  have hcomm :
      (Z * X - X * Z) * (X * Z - Z * X) =
        Z * (X ^ 2 * Z) - Z * X * Z * X - X * Z * X * Z + X * (Z ^ 2 * X) := by
    noncomm_ring
  rw [hPL2, hL4, hP2, hM2, hcomm]
  simp only [Matrix.trace_add, Matrix.trace_sub]
  rw [htr_MP, htr_Z2X2, htr_XZ2X, htr_ZX2Z, htr_ZXZX]
  ring

/-- Exact cyclic quartic polynomial identity (Equation (1) of the main paper) with raw `Q₀`,
holding over any commutative ring `R` and any finite matrix size `n`, without assuming `S₀ = 0`. -/
theorem trace_heron_sub_S0_quotientRaw {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [CommRing R] (X Z C : Matrix n n R) :
    Matrix.trace (heronPoly X Z C) - Matrix.trace ((X + Z + C) * quotientPolyRaw X Z C) =
      Matrix.trace ((Z * X - X * Z) * (X * Z - Z * X)) := by
  set L := -(X + Z)
  set P := X ^ 2 + Z ^ 2
  have hS : X + Z + C = C - L := by dsimp [L]; noncomm_ring
  have hQ : (C - L) * quotientPolyRaw X Z C =
      2 • ((C - L) * (P * C + L * P)) -
        (C - L) * (C ^ 3 + L * C ^ 2 + L ^ 2 * C + L ^ 3) := by
    dsimp [quotientPolyRaw, L, P]
    rw [nsmul_eq_mul]
    noncomm_ring
  have htr_heron : Matrix.trace (heronPoly X Z C) =
      2 * Matrix.trace (X ^ 2 * Z ^ 2) + 2 * Matrix.trace (P * C ^ 2) -
        Matrix.trace (X ^ 4) - Matrix.trace (Z ^ 4) - Matrix.trace (C ^ 4) := by
    unfold heronPoly
    have h1 : Matrix.trace (Z ^ 2 * X ^ 2) = Matrix.trace (X ^ 2 * Z ^ 2) :=
      Matrix.trace_mul_comm (Z ^ 2) (X ^ 2)
    have h2 : Matrix.trace (C ^ 2 * X ^ 2) = Matrix.trace (X ^ 2 * C ^ 2) :=
      Matrix.trace_mul_comm (C ^ 2) (X ^ 2)
    have h3 : Matrix.trace (C ^ 2 * Z ^ 2) = Matrix.trace (Z ^ 2 * C ^ 2) :=
      Matrix.trace_mul_comm (C ^ 2) (Z ^ 2)
    have hP : P * C ^ 2 = X ^ 2 * C ^ 2 + Z ^ 2 * C ^ 2 := by dsimp [P]; noncomm_ring
    simp only [Matrix.trace_sub, Matrix.trace_add, hP]
    rw [h1, h2, h3]
    ring
  rw [hS, hQ, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
    trace_sub_mul_P_part, trace_sub_mul_telescoping, htr_heron]
  have hred := trace_two_var_reduction X Z
  dsimp only at hred
  linarith

/-- Self-adjoint quotient polynomial `Q = (1/2) (Q₀ + Q₀ᴴ)` on complex matrices. -/
def quotientPolySym {n : Type*} [Fintype n] [DecidableEq n]
    (X Z C : Matrix n n ℂ) : Matrix n n ℂ :=
  ((1 : ℂ) / 2) • (quotientPolyRaw X Z C + (quotientPolyRaw X Z C)ᴴ)

/-- Exact cyclic quartic factorization (Equation (1) of the main paper) for Hermitian matrices
`X, Z, C : Matrix n n ℂ` with the symmetrized Hermitian quotient `Q = (Q₀ + Q₀ᴴ)/2`:
`tr(H) - tr(S₀ Q) = tr([X, Z]ᴴ [X, Z])`. -/
theorem trace_heron_sub_S0_quotientSym {n : Type*} [Fintype n] [DecidableEq n]
    (X Z C : Matrix n n ℂ) (hX : Xᴴ = X) (hZ : Zᴴ = Z) (hC : Cᴴ = C) :
    Matrix.trace (heronPoly X Z C) - Matrix.trace ((X + Z + C) * quotientPolySym X Z C) =
      Matrix.trace ((X * Z - Z * X)ᴴ * (X * Z - Z * X)) := by
  set L := -(X + Z)
  set P := X ^ 2 + Z ^ 2
  have hL : Lᴴ = L := by
    dsimp [L]
    rw [Matrix.conjTranspose_neg, Matrix.conjTranspose_add, hX, hZ]
  have hP : Pᴴ = P := by
    dsimp [P]
    simp only [Matrix.conjTranspose_add, sq, Matrix.conjTranspose_mul, hX, hZ]
  have hQ0_adj :
      (quotientPolyRaw X Z C)ᴴ =
        2 * (C * P + P * L) - (C ^ 3 + C ^ 2 * L + C * L ^ 2 + L ^ 3) := by
    dsimp [quotientPolyRaw, L, P]
    have hpow2 : ∀ A : Matrix n n ℂ, Aᴴ = A → (A ^ 2)ᴴ = A ^ 2 := by
      intro A hA; rw [sq, Matrix.conjTranspose_mul, hA, ← sq]
    have hpow3 : ∀ A : Matrix n n ℂ, Aᴴ = A → (A ^ 3)ᴴ = A ^ 3 := by
      intro A hA
      have : A ^ 3 = A * A ^ 2 := by noncomm_ring
      rw [this, Matrix.conjTranspose_mul, hpow2 A hA, hA]
      noncomm_ring
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_ofNat, hC, hL, hP, hpow2 C hC, hpow2 L hL, hpow3 C hC, hpow3 L hL]
    noncomm_ring
  have hS : X + Z + C = C - L := by dsimp [L]; noncomm_ring
  have htr_adj : Matrix.trace ((X + Z + C) * (quotientPolyRaw X Z C)ᴴ) =
      Matrix.trace ((X + Z + C) * quotientPolyRaw X Z C) := by
    rw [hS, hQ0_adj]
    have h1 : (C - L) * (2 * (C * P + P * L) - (C ^ 3 + C ^ 2 * L + C * L ^ 2 + L ^ 3)) =
        2 • ((C - L) * (C * P + P * L)) -
          (C - L) * (C ^ 3 + C ^ 2 * L + C * L ^ 2 + L ^ 3) := by
      rw [nsmul_eq_mul]; noncomm_ring
    have h2 : (C - L) * quotientPolyRaw X Z C =
        2 • ((C - L) * (P * C + L * P)) -
          (C - L) * (C ^ 3 + L * C ^ 2 + L ^ 2 * C + L ^ 3) := by
      dsimp [quotientPolyRaw, L, P]; rw [nsmul_eq_mul]; noncomm_ring
    rw [h1, h2, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul, trace_sub_mul_P_part_rev, trace_sub_mul_P_part,
      trace_sub_mul_telescoping_rev, trace_sub_mul_telescoping]
  have hsym : Matrix.trace ((X + Z + C) * quotientPolySym X Z C) =
      Matrix.trace ((X + Z + C) * quotientPolyRaw X Z C) := by
    unfold quotientPolySym
    rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_add, Matrix.trace_add, htr_adj, smul_eq_mul]
    ring
  have hcomm_adj : (X * Z - Z * X)ᴴ = Z * X - X * Z := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hX, hZ]
  rw [hsym, hcomm_adj]
  exact trace_heron_sub_S0_quotientRaw X Z C

end NormalOrbitMonoids
