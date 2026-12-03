module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Set.Finite.Basic

@[expose] public section

/-! Finite-dimensional Hermitian charging Hamiltonians with bounded entanglement depth along the full evolution, from the all-down to the all-up state up to phase. -/

namespace O13Battery

open Complex Matrix Finset Real

abbrev QubitBasis (N : ℕ) := Fin N → Bool

abbrev QubitState (N : ℕ) := QubitBasis N → ℂ

def qInner {N : ℕ} (u v : QubitState N) : ℂ :=
  ∑ x : QubitBasis N, starRingEnd ℂ (u x) * v x

def qNormSq {N : ℕ} (u : QubitState N) : ℝ :=
  ∑ x : QubitBasis N, Complex.normSq (u x)

def allDown (N : ℕ) : QubitState N :=
  fun x => if x = (fun _ => false) then 1 else 0

def allUp (N : ℕ) : QubitState N :=
  fun x => if x = (fun _ => true) then 1 else 0

structure BlockPartition (N m : ℕ) where
  block : Fin m → Finset (Fin N)
  nonempty : ∀ α, (block α).Nonempty
  disjoint : ∀ α β, α ≠ β → Disjoint (block α) (block β)
  cover : ∀ i : Fin N, ∃ α : Fin m, i ∈ block α

abbrev BlockBasis {N m : ℕ} (P : BlockPartition N m) (α : Fin m) :=
  {i : Fin N // i ∈ P.block α} → Bool

abbrev BlockState {N m : ℕ} (P : BlockPartition N m) (α : Fin m) :=
  BlockBasis P α → ℂ

def restrictBasis {N m : ℕ} (P : BlockPartition N m) (α : Fin m) (x : QubitBasis N) :
    BlockBasis P α :=
  fun i => x i.1

def IsProductAcross {N m : ℕ} (P : BlockPartition N m) (ψ : QubitState N) : Prop :=
  ∃ φ : ∀ α : Fin m, BlockState P α, ∀ x : QubitBasis N, ψ x = ∏ α : Fin m, φ α (restrictBasis P α x)

def EntDepthLe {N : ℕ} (k : ℕ) (ψ : QubitState N) : Prop :=
  ∃ (m : ℕ) (P : BlockPartition N m), (∀ α, (P.block α).card ≤ k) ∧ IsProductAcross P ψ

noncomputable def toEuc {N : ℕ} (ψ : QubitState N) : EuclideanSpace ℂ (QubitBasis N) :=
  (EuclideanSpace.equiv (QubitBasis N) ℂ).symm ψ

noncomputable def unitaryEvolution {N : ℕ}
    (H : Matrix (QubitBasis N) (QubitBasis N) ℂ) (hH : H.IsHermitian)
    (t : ℝ) (ψ₀ : QubitState N) : QubitState N :=
  fun x => ∑ n : QubitBasis N,
    Complex.exp (-Complex.I * (hH.eigenvalues n : ℂ) * (t : ℂ)) *
    (inner ℂ (hH.eigenvectorBasis n) (toEuc ψ₀)) * (hH.eigenvectorBasis n).ofLp x

noncomputable def minSpec {N : ℕ}
    (H : Matrix (QubitBasis N) (QubitBasis N) ℂ) (hH : H.IsHermitian) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty hH.eigenvalues

noncomputable def energyExpect {N : ℕ}
    (H : Matrix (QubitBasis N) (QubitBasis N) ℂ) (ψ₀ : QubitState N) : ℝ :=
  (qInner ψ₀ (H.mulVec ψ₀)).re

noncomputable def energyVar {N : ℕ}
    (H : Matrix (QubitBasis N) (QubitBasis N) ℂ) (ψ₀ : QubitState N) : ℝ :=
  qNormSq (H.mulVec ψ₀) - (energyExpect H ψ₀) ^ 2

noncomputable def energySD {N : ℕ}
    (H : Matrix (QubitBasis N) (QubitBasis N) ℂ) (ψ₀ : QubitState N) : ℝ :=
  Real.sqrt (energyVar H ψ₀)

noncomputable def mlEnergyGlobal {N : ℕ}
    (H : Matrix (QubitBasis N) (QubitBasis N) ℂ) (hH : H.IsHermitian)
    (ψ₀ : QubitState N) : ℝ :=
  energyExpect H ψ₀ - minSpec H hH

theorem o13_global_conjecture {N k : ℕ} (hN : 0 < N) (hk : 0 < k)
    (H : Matrix (QubitBasis N) (QubitBasis N) ℂ) (hH : H.IsHermitian)
    {T θ : ℝ} (hT : 0 < T)
    (hfinal : unitaryEvolution H hH T (allDown N) =
      fun x => Complex.exp (Complex.I * (θ : ℂ)) * allUp N x)
    (hdepth : ∀ t ∈ Set.Icc 0 T, EntDepthLe k (unitaryEvolution H hH t (allDown N))) :
    let η := max (Real.pi / (2 * energySD H (allDown N)))
                 (Real.pi / (2 * mlEnergyGlobal H hH (allDown N))) / T
    0 < η ∧
    η ≤ 1 / Real.sqrt (Nat.ceil ((N : ℝ) / k)) ∧
    Nat.ceil ((N : ℝ) / (Nat.floor (η⁻¹ ^ 2) : ℝ)) ≤ k ∧
    Nat.ceil ((N : ℝ) * η ^ 2) ≤ k := by
  sorry

end O13Battery
