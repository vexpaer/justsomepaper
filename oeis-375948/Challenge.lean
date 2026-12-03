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

module

public import Mathlib

@[expose] public section

/-! An independently auditable statement of the results selected below. -/

namespace OeisA375948

open scoped BigOperators
open Finset PowerSeries

def rfact (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => (r * k + 1) * rfact r k

def cSeq (r n : ℕ) : ℕ :=
  ∑ k ∈ range (n + 1), rfact r k * Nat.stirlingSecond n k

def aSeq (r n : ℕ) : ℕ :=
  ∑ k ∈ range (n + 1), rfact r (k + 1) * Nat.stirlingSecond n k

def kurkovPair (r : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | n + 1 =>
    let a_next := (kurkovPair r n).2 +
      r * ∑ j ∈ (range (n + 1)).attach, Nat.choose (n + 1) j.1 * (kurkovPair r j.1).1
    let b_next := (kurkovPair r n).2 +
      ∑ j ∈ (range (n + 1)).attach, Nat.choose n j.1 *
        (if h : j.1 < n then (kurkovPair r (j.1 + 1)).1 else a_next)
    (a_next, b_next)
termination_by n => n
decreasing_by
  · omega
  · have := Finset.mem_range.mp j.2; omega
  · omega

def aKurkov (r n : ℕ) : ℕ := (kurkovPair r n).1

def bKurkov (r n : ℕ) : ℕ := (kurkovPair r n).2

def a375948 (n : ℕ) : ℕ := aSeq 2 n

def a305404 (n : ℕ) : ℕ := cSeq 2 n

noncomputable def egfA (r : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => (aSeq r n : ℚ) / (n.factorial : ℚ)

theorem kurkovPair_eq (r : ℕ) : ∀ n : ℕ, kurkovPair r n = (aSeq r n, cSeq r (n + 1)) := by
  sorry

theorem conjecture_kurkov_a375948 (n : ℕ) :
    aKurkov 2 n = a375948 n ∧ bKurkov 2 n = a305404 (n + 1) := by
  sorry

theorem egf_a375948_spec :
    (PowerSeries.C (3 : ℚ) - PowerSeries.C (2 : ℚ) * PowerSeries.exp ℚ) ^ 3 *
      (egfA 2) ^ 2 = 1 := by
  sorry

end OeisA375948
