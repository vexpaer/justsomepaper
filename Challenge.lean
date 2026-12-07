module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Card
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

@[expose] public section

namespace MetallicBeatty


/-- The `c`-th metallic mean `x_c = (c + √(c² + 4)) / 2`. -/
noncomputable def metallicMean (c : ℕ) : ℝ :=
  ((c : ℝ) + Real.sqrt ((c : ℝ) ^ 2 + 4)) / 2

/-- The Galois conjugate `x̄_c = (c - √(c² + 4)) / 2 = -x_c⁻¹`. -/
noncomputable def metallicConj (c : ℕ) : ℝ :=
  ((c : ℝ) - Real.sqrt ((c : ℝ) ^ 2 + 4)) / 2

/-- The `c`-Fibonacci sequence: `P_0 = 0, P_1 = 1, P_{n+2} = c P_{n+1} + P_n`. -/
def cFib (c : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => c * cFib c (n + 1) + cFib c n

/-- The `c`-Lucas sequence: `Q_0 = 2, Q_1 = c, Q_{n+2} = c Q_{n+1} + Q_n`. -/
def cLucas (c : ℕ) : ℕ → ℕ
  | 0 => 2
  | 1 => c
  | n + 2 => c * cLucas c (n + 1) + cLucas c n

/-- The golden ratio `φ = (1 + √5) / 2`. -/
noncomputable def goldenRatio : ℝ := metallicMean 1

/-- The classical Lucas sequence `L_0 = 2, L_1 = 1, L_{n+2} = L_{n+1} + L_n`. -/
def lucas : ℕ → ℕ := cLucas 1

/-- `N` lies in the `m`-th row `R_m^(c) = {⌊k x_c^m⌋ : k ≥ 1}`. -/
def inBeattyRow (c N m : ℕ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ Nat.floor ((k : ℝ) * (metallicMean c) ^ m) = N

/-- The finite set of row indices `m ≥ 1` containing `N` (bounded above by `2N + 2`). -/
noncomputable def rowFinset (c N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 (2 * N + 2)).filter (fun m => inBeattyRow c N m)

/-- The multiplicity `a_c(N) = #{m ≥ 1 : N ∈ R_m^(c)}`. -/
noncomputable def occCount (c N : ℕ) : ℕ :=
  (rowFinset c N).card


theorem conjugate_gap_lemma (c : ℕ) (hc : 1 ≤ c) (a b : ℤ) (hb : b ≠ 0)
    (hsmall : |(a : ℝ) + (b : ℝ) * metallicMean c| < 1) :
    metallicMean c ≤ |(a : ℝ) + (b : ℝ) * metallicConj c| ∧
    (¬((a = -(c : ℤ) ∧ b = 1) ∨ (a = (c : ℤ) ∧ b = -1)) →
      metallicMean c + 1 ≤ |(a : ℝ) + (b : ℝ) * metallicConj c|) := by
  sorry

theorem metallic_lower_bound (c v N : ℕ) (hc : 1 ≤ c) (hv : 2 ≤ v)
    (hocc : v ≤ occCount c N) :
    cLucas c (4 * v - 5) ≤ N := by
  sorry

theorem metallic_least_occurrence (c v : ℕ) (hc : 1 ≤ c) (hv : 2 ≤ v) :
    occCount c (cLucas c (4 * v - 5)) = v ∧
    (∀ N : ℕ, occCount c N = v → cLucas c (4 * v - 5) ≤ N) ∧
    (∀ N : ℕ, v ≤ occCount c N → cLucas c (4 * v - 5) ≤ N) := by
  sorry

theorem occCount_log_upper_bound (c N : ℕ) (hc : 1 ≤ c) (hN : 1 ≤ N) :
    4 * (occCount c N : ℝ) - 5 < Real.log ((N : ℝ) + 1) / Real.log (metallicMean c) := by
  sorry

end MetallicBeatty
