import Mathlib
import PN6_BridgeBase
import PN6_Three_Copy_SLD

open Matrix
open scoped BigOperators Kronecker

namespace PN6ThreeCopySLD

noncomputable section

namespace MeasurementBridge

/-! Certificate B as a finite family of actual product vectors. -/
abbrev BOrbitIndex := Fin 17 × Fin 3 × Fin 2 × Fin 8

def bBaseWeight (n : Fin 17) : Int :=
  match n.val with
  | 0 => 55330387200
  | 1 => 437812000
  | 2 => 1496662200
  | 3 => 305551600
  | 4 => 3238559550
  | 5 => 2126304
  | 6 => 970398675
  | 7 => 1793114400
  | 8 => 768477600
  | 9 => 176747400
  | 10 => 795528000
  | 11 => 387343800
  | 12 => 13832596800
  | 13 => 2485938600
  | 14 => 1038770784
  | 15 => 4923288000
  | _ => 874355850

def bBaseU (n : Fin 17) : Nat → Int :=
  match n.val with
  | 0 => get3 (-2) 1 (-1)
  | 1 => get3 3 0 0
  | 2 => get3 2 (-2) 2
  | 3 => get3 3 (-3) 3
  | 4 => get3 3 0 0
  | 5 => get3 5 0 0
  | 6 => get3 0 4 0
  | 7 => get3 3 0 (-3)
  | 8 => get3 0 3 0
  | 9 => get3 3 2 2
  | 10 => get3 4 2 3
  | 11 => get3 0 (-3) 3
  | 12 => get3 3 (-2) 0
  | 13 => get3 4 2 3
  | 14 => get3 5 0 0
  | 15 => get3 (-1) 2 (-3)
  | _ => get3 (-2) 2 (-4)

def bBaseV (n : Fin 17) : Nat → Int :=
  match n.val with
  | 0 => get9 0 1 0 (-1) 0 0 1 (-1) 1
  | 1 => get9 1 0 0 0 0 0 0 0 (-3)
  | 2 => get9 1 (-1) 1 (-1) 1 (-1) 1 (-1) 1
  | 3 => get9 1 (-2) 2 (-2) 1 (-2) 2 (-2) 1
  | 4 => get9 0 0 0 0 0 (-2) 0 (-2) 0
  | 5 => get9 (-2) 0 0 0 1 0 0 0 4
  | 6 => get9 (-3) 0 0 0 2 0 0 0 0
  | 7 => get9 0 (-2) 0 2 0 (-2) 0 2 0
  | 8 => get9 0 (-2) 0 2 0 0 0 0 0
  | 9 => get9 1 0 2 0 (-1) 1 2 1 2
  | 10 => get9 2 0 2 0 (-1) 1 2 1 3
  | 11 => get9 (-2) 0 0 0 1 (-2) 0 (-2) 2
  | 12 => get9 0 0 (-2) 0 0 1 2 (-1) 0
  | 13 => get9 (-1) 0 (-2) 0 0 (-2) (-2) (-2) (-3)
  | 14 => get9 2 0 0 0 (-1) 0 0 0 (-5)
  | 15 => get9 1 1 0 1 (-2) 2 0 2 (-2)
  | _ => get9 1 2 0 2 (-2) 2 0 2 (-2)

def bSign (s : Fin 8) (i : Nat) : Int :=
  if s.val / (2 ^ i) % 2 = 0 then 1 else -1

def bU (g : BOrbitIndex) (i : Fin 3) : Int :=
  bSign g.2.2.2 i.val * bBaseU g.1 ((i.val + g.2.1.val) % 3)

def bV (g : BOrbitIndex) (a : Fin 9) : Int :=
  let a0 := a.val / 3
  let a1 := a.val % 3
  let x0 := (a0 + g.2.1.val) % 3
  let x1 := (a1 + g.2.1.val) % 3
  let idx := if g.2.2.1.val = 0 then 3*x0+x1 else 3*x1+x0
  bSign g.2.2.2 a0 * bSign g.2.2.2 a1 * bBaseV g.1 idx

-- Split the finite computation by the two parameter indices; this keeps
-- the individual kernel certificates substantially smaller than a single
-- decision over all 729 entries.
set_option trace.profiler true in
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem bOrbitExpanded (i j : Fin 3) :
    ∀ a b : Fin 9,
      (∑ g : BOrbitIndex,
        bBaseWeight g.1 * (bU g i * bV g a) * (bU g j * bV g b)) =
      denomB * targetB (9*i.val+a.val) (9*j.val+b.val) := by
  fin_cases i <;> fin_cases j <;> decide

def bRealU (g : BOrbitIndex) (i : Fin 3) : ℝ :=
  Real.sqrt ((bBaseWeight g.1 : ℝ) / ((denomB : ℝ) * 10)) * (bU g i : ℝ)

def bRealV (g : BOrbitIndex) (a : Fin 9) : ℝ := (bV g a : ℝ)

theorem bRealFactorization (i j : Fin 3) (a b : Fin 9) :
    (∑ g : BOrbitIndex,
      (bRealU g i * bRealV g a) * (bRealU g j * bRealV g b)) =
      (targetB (9*i.val+a.val) (9*j.val+b.val) : ℝ) / 10 := by
  have hc : (∑ g : BOrbitIndex,
        (bBaseWeight g.1 : ℝ) * ((bU g i : ℝ) * (bV g a : ℝ)) *
          ((bU g j : ℝ) * (bV g b : ℝ))) =
      (denomB : ℝ) * (targetB (9*i.val+a.val) (9*j.val+b.val) : ℝ) := by
    exact_mod_cast bOrbitExpanded i j a b
  have hterm (g : BOrbitIndex) :
      (bRealU g i * bRealV g a) * (bRealU g j * bRealV g b) =
        ((bBaseWeight g.1 : ℝ) * ((bU g i : ℝ) * (bV g a : ℝ)) *
          ((bU g j : ℝ) * (bV g b : ℝ))) / ((denomB : ℝ) * 10) := by
    have hw : 0 ≤ (bBaseWeight g.1 : ℝ) / ((denomB : ℝ) * 10) := by
      rcases g with ⟨n, sh, sw, sg⟩
      fin_cases n <;> norm_num [bBaseWeight, denomB]
    unfold bRealU bRealV
    calc
      _ = (Real.sqrt ((bBaseWeight g.1 : ℝ) / ((denomB : ℝ) * 10)))^2 *
          ((bU g i : ℝ) * (bV g a : ℝ)) *
          ((bU g j : ℝ) * (bV g b : ℝ)) := by ring
      _ = _ := by rw [Real.sq_sqrt hw]; ring
  rw [Finset.sum_congr rfl (fun g _ => hterm g), ← Finset.sum_div, hc]
  norm_num [denomB]
  <;> ring

end MeasurementBridge

end

end PN6ThreeCopySLD
