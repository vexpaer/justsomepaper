module
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Instances.Irrational
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set Filter Topology

namespace AdditiveEuclidReal

def XR : Set (ℝ × ℝ) := {p | p.1 < 1 ∧ p.2 ≤ p.1 ∧ 0 ≤ p.2}

noncomputable def stepMult (x₁ x₂ : ℝ) : ℕ := Int.toNat ⌈(1 - x₁) / x₂⌉

noncomputable def step (p : ℝ × ℝ) : ℝ × ℝ :=
  if p.2 = 0 then p
  else (p.2, p.1 + (stepMult p.1 p.2 : ℝ) * p.2 - 1)

noncomputable def traj (p : ℝ × ℝ) (k : ℕ) : ℝ × ℝ := step^[k] p

noncomputable def assocSeq (p : ℝ × ℝ) (k : ℕ) : ℕ :=
  stepMult (traj p k).1 (traj p k).2

def E : Set (ℝ × ℝ) := {p ∈ XR | ∃ k : ℕ, (traj p k).2 = 0}

def Q2 : Set (ℝ × ℝ) := {p | ∃ q₁ q₂ : ℚ, p = ((q₁ : ℝ), (q₂ : ℝ))}

def E_irrat : Set (ℝ × ℝ) := E \ Q2

def backAffine : List ℕ → ℝ → ℝ × ℝ
  | [], t => (t, 0)
  | a :: rest, t =>
    let q := backAffine rest t
    (1 - (a : ℝ) * q.1 + q.2, q.1)

def backCoeffs : List ℕ → ℤ × ℤ × ℤ × ℤ
  | [] => (1, 0, 0, 0)
  | a :: rest =>
    let (m1, b1, m2, b2) := backCoeffs rest
    (-(a : ℤ) * m1 + m2, 1 - (a : ℤ) * b1 + b2, m1, b1)

def backValid : List ℕ → ℝ → Prop
  | [], t => 0 ≤ t ∧ t < 1
  | a :: rest, t =>
    1 ≤ a ∧
    backValid rest t ∧
    let q := backAffine rest t
    0 < q.1 ∧ (1 - (a : ℝ) * q.1 + q.2) < 1 ∧ q.1 ≤ 1 - (a : ℝ) * q.1 + q.2 ∧ q.2 < q.1

def backValidStrict : List ℕ → ℝ → Prop
  | [], t => 0 < t ∧ t < 1
  | a :: rest, t =>
    1 ≤ a ∧
    backValidStrict rest t ∧
    let q := backAffine rest t
    0 < q.1 ∧ (1 - (a : ℝ) * q.1 + q.2) < 1 ∧ q.1 < 1 - (a : ℝ) * q.1 + q.2 ∧ q.2 < q.1

def cfP (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | k + 2 => cfP a k + a k * cfP a (k + 1)

def cfQ (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | k + 2 => cfQ a k + a k * cfQ a (k + 1)

noncomputable def cfConv (a : ℕ → ℕ) (k : ℕ) : ℝ := (cfP a k : ℝ) / (cfQ a k : ℝ)

noncomputable def cfAlpha (a : ℕ → ℕ) : ℝ := ⨆ m : ℕ, cfConv a (2 * m + 1)

noncomputable def cfTheta (a : ℕ → ℕ) (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * ((cfP a k : ℝ) - cfAlpha a * (cfQ a k : ℝ))

noncomputable def cfTailSum (a : ℕ → ℕ) (k : ℕ) : ℝ := ∑' j : ℕ, cfTheta a (k + j)

noncomputable def cfThresh (a : ℕ → ℕ) (k : ℕ) : ℝ :=
  cfTailSum a (k + 1) / (cfTheta a k + cfTheta a (k + 1))


lemma terminating_iff_backValid {p : ℝ × ℝ} :
    p ∈ E ↔ ∃ (l : List ℕ) (t : ℝ), backValid l t ∧ p = backAffine l t := by
  sorry

theorem E_measurableSet_and_volume_zero : MeasurableSet E ∧ volume E = 0 := by
  sorry

theorem E_irrat_measurableSet_and_volume_zero :
    MeasurableSet E_irrat ∧ volume E_irrat = 0 := by
  sorry

theorem E_irrat_dense : ∀ p ∈ XR, ∀ ε > 0,
    ∃ q ∈ E_irrat, |q.1 - p.1| < ε ∧ |q.2 - p.2| < ε := by
  sorry

theorem bounded_seq_not_realizable (a : ℕ → ℕ) (M : ℕ) (hbdd : ∀ k, a k ≤ M) :
    ¬∃ p ∈ XR, p ∉ E ∧ assocSeq p = a := by
  sorry

theorem strictly_increasing_not_realizable (c : ℕ) (hc : 12 ≤ c) :
    ¬∃ p ∈ XR, p ∉ E ∧
      assocSeq p 0 = 1 ∧ assocSeq p 1 = 2 ∧ assocSeq p 2 = c ∧ assocSeq p 3 = c + 1 := by
  sorry

theorem conservation_law {p : ℝ × ℝ} (hp : p ∈ XR) (hnt : p ∉ E) (k : ℕ) :
    let a := assocSeq p
    cfTheta a (k + 1) * (traj p k).1 + cfTheta a k * (traj p k).2 = cfTailSum a (k + 1) := by
  sorry

theorem algebraic_growth_realizable (a : ℕ → ℕ)
    (ha2 : ∀ k, 2 ≤ a k)
    (hinc : ∀ k, a k + 1 ≤ a (k + 1))
    (halg : ∀ k ≥ 1,
      ((a k : ℝ) + 1 - (a (k - 1) : ℝ)) / ((a k : ℝ) * (a (k - 1) : ℝ)) ≤
        1 - (((a k : ℝ) + 1) * (a (k + 2) : ℝ)) / (((a (k + 1) : ℝ) + 1) * ((a (k + 2) : ℝ) - 1))) :
    let U := min 1 ((cfTailSum a 1 - cfThresh a 1) / cfAlpha a)
    cfThresh a 0 < U ∧
    ∀ x₁ ∈ Set.Ioo (cfThresh a 0) U,
      let p : ℝ × ℝ := (x₁, cfTailSum a 1 - cfAlpha a * x₁)
      p ∈ XR ∧ p ∉ E ∧ assocSeq p = a := by
  sorry

theorem realizable_mul3 :
    let a : ℕ → ℕ := fun k => 3 * (k + 1)
    let U := min 1 ((cfTailSum a 1 - cfThresh a 1) / cfAlpha a)
    cfThresh a 0 < U ∧
    ∀ x₁ ∈ Set.Ioo (cfThresh a 0) U,
      let p : ℝ × ℝ := (x₁, cfTailSum a 1 - cfAlpha a * x₁)
      p ∈ XR ∧ p ∉ E ∧ assocSeq p = a := by
  sorry

theorem realizable_pow2_even :
    let a : ℕ → ℕ := fun k => 2 ^ (k + 1)
    let U := min 1 ((cfTailSum a 1 - cfThresh a 1) / cfAlpha a)
    cfThresh a 0 < U ∧
    ∀ x₁ ∈ Set.Ioo (cfThresh a 0) U,
      let p : ℝ × ℝ := (x₁, cfTailSum a 1 - cfAlpha a * x₁)
      p ∈ XR ∧ p ∉ E ∧ assocSeq p = a := by
  sorry

theorem realizable_all_odd :
    let a : ℕ → ℕ := fun k => 4 * (k + 1) + 1
    let U := min 1 ((cfTailSum a 1 - cfThresh a 1) / cfAlpha a)
    cfThresh a 0 < U ∧
    ∀ x₁ ∈ Set.Ioo (cfThresh a 0) U,
      let p : ℝ × ℝ := (x₁, cfTailSum a 1 - cfAlpha a * x₁)
      p ∈ XR ∧ p ∉ E ∧ assocSeq p = a := by
  sorry

theorem realizable_shifted_fib :
    let a : ℕ → ℕ := fun k => Nat.fib (k + 4)
    let U := min 1 ((cfTailSum a 1 - cfThresh a 1) / cfAlpha a)
    cfThresh a 0 < U ∧
    ∀ x₁ ∈ Set.Ioo (cfThresh a 0) U,
      let p : ℝ × ℝ := (x₁, cfTailSum a 1 - cfAlpha a * x₁)
      p ∈ XR ∧ p ∉ E ∧ assocSeq p = a := by
  sorry

theorem assocSeq_not_injective :
    ∃ p q : ℝ × ℝ, p ∈ XR ∧ p ∉ E ∧ q ∈ XR ∧ q ∉ E ∧ p ≠ q ∧ assocSeq p = assocSeq q := by
  sorry

end AdditiveEuclidReal
