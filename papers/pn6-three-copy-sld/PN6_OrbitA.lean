import Mathlib
import PN6_BridgeBase
import PN6_Three_Copy_SLD

open Matrix
open scoped BigOperators Kronecker

namespace PN6ThreeCopySLD

noncomputable section

namespace MeasurementBridge

/-! A real product-vector realization of the 9-by-9 certificate A. -/

abbrev AOrbitIndex := Fin 4 × Fin 3 × Fin 8

def aWeight (g : AOrbitIndex) : Int :=
  match g.1.val with
  | 0 => 55
  | 1 => 180
  | 2 => 30
  | _ => 27

def aSign (s : Fin 8) (i : Fin 3) : Int :=
  if s.val / (2 ^ i.val) % 2 = 0 then 1 else -1

def aBaseU (n : Fin 4) : Nat → Int :=
  match n.val with
  | 0 => vecAt3 1 1 1
  | 1 => vecAt3 1 0 0
  | 2 => vecAt3 1 2 0
  | _ => vecAt3 1 1 1

def aBaseV (n : Fin 4) : Nat → Int :=
  match n.val with
  | 0 => vecAt3 1 1 1
  | 1 => vecAt3 0 0 1
  | 2 => vecAt3 2 1 0
  | _ => vecAt3 2 1 1

def aU (g : AOrbitIndex) (i : Fin 3) : Int :=
  aSign g.2.2 i * aBaseU g.1 ((i.val + 3 - g.2.1.val) % 3)

def aV (g : AOrbitIndex) (a : Fin 3) : Int :=
  aSign g.2.2 a * aBaseV g.1 ((a.val + 3 - g.2.1.val) % 3)

set_option trace.profiler true in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem aOrbitExpanded :
    ∀ i a j b : Fin 3,
      (∑ g : AOrbitIndex,
        aWeight g * (aU g i * aV g a) * (aU g j * aV g b)) =
      168 * targetA (3*i.val+a.val) (3*j.val+b.val) := by
  decide

def aRealU (g : AOrbitIndex) (i : Fin 3) : ℝ :=
  Real.sqrt ((aWeight g : ℝ) / (168 * 20)) * (aU g i : ℝ)

def aRealV (g : AOrbitIndex) (a : Fin 3) : ℝ := (aV g a : ℝ)

/-- Certificate A, expressed as an actual sum of real product-vector
outer products with no separability hypothesis. -/
theorem aRealFactorization (i a j b : Fin 3) :
    (∑ g : AOrbitIndex,
      (aRealU g i * aRealV g a) * (aRealU g j * aRealV g b)) =
      (targetA (3*i.val+a.val) (3*j.val+b.val) : ℝ) / 20 := by
  have hc : (∑ g : AOrbitIndex,
        (aWeight g : ℝ) * ((aU g i : ℝ) * (aV g a : ℝ)) *
          ((aU g j : ℝ) * (aV g b : ℝ))) =
      168 * (targetA (3*i.val+a.val) (3*j.val+b.val) : ℝ) := by
    exact_mod_cast aOrbitExpanded i a j b
  have hterm (g : AOrbitIndex) :
      (aRealU g i * aRealV g a) * (aRealU g j * aRealV g b) =
        ((aWeight g : ℝ) * ((aU g i : ℝ) * (aV g a : ℝ)) *
          ((aU g j : ℝ) * (aV g b : ℝ))) / (168 * 20) := by
    have hw : 0 ≤ (aWeight g : ℝ) / (168 * 20) := by
      rcases g with ⟨n, sh, sg⟩
      fin_cases n <;> norm_num [aWeight]
    unfold aRealU aRealV
    calc
      _ = (Real.sqrt ((aWeight g : ℝ) / (168 * 20)))^2 *
          ((aU g i : ℝ) * (aV g a : ℝ)) *
          ((aU g j : ℝ) * (aV g b : ℝ)) := by ring
      _ = _ := by rw [Real.sq_sqrt hw]; ring
  rw [Finset.sum_congr rfl (fun g _ => hterm g), ← Finset.sum_div, hc]
  ring

end MeasurementBridge

end

end PN6ThreeCopySLD
