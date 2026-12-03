module

/-
Copyright 2026 The Formal Conjectures Authors.


Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at


    https://www.apache.org/licenses/LICENSE-2.0


Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Tactic
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

/-! The general threshold identity for strictly increasing natural sequences, together with Kurkov’s conjecture for the triangular thresholds. The auxiliary Cayley coefficients are prior work. -/

namespace OeisA369425

open Finset PowerSeries

noncomputable def geomOne : ℤ⟦X⟧ :=
  PowerSeries.mk fun _ => 1

noncomputable def cayleySeries : ℤ⟦X⟧ :=
  (1 + X) * geomOne

def A142978 (n k : ℕ) : ℕ :=
  if n = 0 then 0 else ∑ i ∈ range n, Nat.choose (n - 1) i * Nat.choose (k + i) n

def invThreshold (t : ℕ → ℕ) (k : ℕ) : ℕ :=
  (range (k + 1)).sup fun m => if t m ≤ k then m else 0

def tri (m : ℕ) : ℕ := m * (m + 1) / 2

noncomputable def aSeries (t : ℕ → ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n =>
    ∑ m ∈ Icc 1 n, coeff n (X ^ (t m) * cayleySeries ^ m)

noncomputable def aSeq (t : ℕ → ℕ) (n : ℕ) : ℤ :=
  coeff n (aSeries t)

def bSeq (t : ℕ → ℕ) (n : ℕ) : ℤ :=
  ∑ k ∈ Icc 1 n, (A142978 (n - k + 1) (invThreshold t k) : ℤ)

noncomputable def BSeries (t : ℕ → ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk (bSeq t)

noncomputable def a369425 (n : ℕ) : ℤ := aSeq tri n

def b369425 (n : ℕ) : ℤ := bSeq tri n

theorem one_sub_X_sq_mul_BSeries_eq_aSeries {t : ℕ → ℕ} (ht0 : t 0 = 0) (hmono : StrictMono t) :
    (1 - X ^ 2 : ℤ⟦X⟧) * BSeries t = aSeries t := by
  sorry

theorem conjecture_kurkov_a369425 :
    a369425 1 = b369425 1 ∧ ∀ n : ℕ, a369425 (n + 2) = b369425 (n + 2) - b369425 n := by
  sorry

end OeisA369425
