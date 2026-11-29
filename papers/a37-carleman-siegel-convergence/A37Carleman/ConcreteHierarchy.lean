import Mathlib.Analysis.Calculus.Deriv.Mul
import A37Carleman.MainTheorem

/-!
# Concrete tensor-coordinate Carleman hierarchy

This module connects the quadratic ODE in eigen-coordinates to its degree-by-degree
Carleman equations. The coupling block is defined on the full ordered tensor basis
by expanding one slot into an ordered pair. No symmetry quotient is imposed.
-/

namespace A37Carleman

open scoped BigOperators Classical Matrix

variable {N : ℕ}

/-- Coordinates of the ordered tensor power of a vector. -/
def tensorPower (x : Fin N → ℂ) (j : ℕ) (i : Fin j → Fin N) : ℂ :=
  ∏ p : Fin j, x (i p)

/-- Replace the slot r with the two consecutive entries of q. -/
def expandSlot {j : ℕ} (i : Fin j → Fin N) (r : Fin j)
    (q : Fin N × Fin N) : Fin (j + 1) → Fin N :=
  Fin.insertNth (α := fun _ => Fin N) r.castSucc q.1 (Function.update i r q.2)

theorem tensorPower_expandSlot {j : ℕ} (x : Fin N → ℂ)
    (i : Fin j → Fin N) (r : Fin j) (q : Fin N × Fin N) :
    tensorPower x (j + 1) (expandSlot i r q) =
      (∏ p ∈ (Finset.univ : Finset (Fin j)).erase r, x (i p)) *
        (x q.1 * x q.2) := by
  classical
  unfold tensorPower expandSlot
  rw [Fin.prod_univ_succAbove _ r.castSucc]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  have hprod : (∏ p : Fin j, x (Function.update i r q.2 p)) =
      (∏ p ∈ (Finset.univ : Finset (Fin j)).erase r, x (i p)) * x q.2 := by
    calc
      (∏ p : Fin j, x (Function.update i r q.2 p)) =
          (∏ p ∈ (Finset.univ : Finset (Fin j)).erase r,
            x (Function.update i r q.2 p)) * x (Function.update i r q.2 r) :=
        (Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ r)).symm
      _ = _ := by
        rw [Function.update_self]
        congr 1
        apply Finset.prod_congr rfl
        intro p hp
        rw [Function.update_of_ne (Finset.mem_erase.mp hp).1]
  rw [hprod]
  ring

/-- Diagonal degree-j block of the linearized system in spectral coordinates. -/
noncomputable def spectralBlock (lam : Fin N → ℂ) (j : ℕ) :
    Matrix (Fin j → Fin N) (Fin j → Fin N) ℂ :=
  Matrix.diagonal fun i => ∑ r : Fin j, lam (i r)

/-- Superdiagonal degree-j block, acting on degree-(j+1) tensor coordinates.
Each output slot is replaced in turn by two input slots. -/
noncomputable def quadraticBlock (F : Matrix (Fin N) (Fin N × Fin N) ℂ) (j : ℕ) :
    Matrix (Fin j → Fin N) (Fin (j + 1) → Fin N) ℂ :=
  fun i w => ∑ r : Fin j, ∑ q : Fin N × Fin N,
    if w = expandSlot i r q then F (i r) q else 0

/-- Coordinate action of the superdiagonal block on an arbitrary tensor. -/
theorem quadraticBlock_mulVec (F : Matrix (Fin N) (Fin N × Fin N) ℂ) (j : ℕ)
    (v : (Fin (j + 1) → Fin N) → ℂ) (i : Fin j → Fin N) :
    (quadraticBlock F j).mulVec v i =
      ∑ r : Fin j, ∑ q : Fin N × Fin N, F (i r) q * v (expandSlot i r q) := by
  classical
  simp only [quadraticBlock, Matrix.mulVec, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.sum_eq_single (expandSlot i r q)]
  · simp
  · intro w _ hw
    simp [hw]
  · simp

/-- The concrete quadratic part of the lifted ODE on tensor monomials. -/
theorem quadraticBlock_tensorPower (F : Matrix (Fin N) (Fin N × Fin N) ℂ)
    (x : Fin N → ℂ) (j : ℕ) (i : Fin j → Fin N) :
    (quadraticBlock F j).mulVec (tensorPower x (j + 1)) i =
      ∑ r : Fin j, (∏ p ∈ (Finset.univ : Finset (Fin j)).erase r, x (i p)) *
        (∑ q : Fin N × Fin N, F (i r) q * (x q.1 * x q.2)) := by
  rw [quadraticBlock_mulVec]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [tensorPower_expandSlot]
  ring

/-- Product rule for arbitrary tensor order, for real time and complex coordinates. -/
theorem tensorPower_hasDerivAt (x : ℝ → Fin N → ℂ) (v : Fin N → ℂ)
    (t : ℝ) (j : ℕ) (i : Fin j → Fin N)
    (hx : ∀ a, HasDerivAt (fun u => x u a) (v a) t) :
    HasDerivAt (fun u => tensorPower (x u) j i)
      (∑ r : Fin j, (∏ p ∈ (Finset.univ : Finset (Fin j)).erase r, x t (i p)) *
        v (i r)) t := by
  simpa only [tensorPower, smul_eq_mul] using
    (HasDerivAt.fun_finsetProd
      (u := (Finset.univ : Finset (Fin j)))
      (f := fun r u => x u (i r)) (f' := fun r => v (i r))
      (fun r _ => hx (i r)))

/-- Coordinate action of the diagonal block. -/
theorem spectralBlock_apply_mulVec (lam : Fin N → ℂ) (j : ℕ)
    (v : (Fin j → Fin N) → ℂ) (i : Fin j → Fin N) :
    (spectralBlock lam j).mulVec v i = (∑ r : Fin j, lam (i r)) * v i := by
  classical
  exact Matrix.mulVec_diagonal _ _ _

/-- The linear contribution of the product rule is precisely the diagonal block. -/
theorem spectralBlock_tensorPower (lam : Fin N → ℂ) (x : Fin N → ℂ)
    (j : ℕ) (i : Fin j → Fin N) :
    (spectralBlock lam j).mulVec (tensorPower x j) i =
      ∑ r : Fin j, (∏ p ∈ (Finset.univ : Finset (Fin j)).erase r, x (i p)) *
        (lam (i r) * x (i r)) := by
  rw [spectralBlock_apply_mulVec, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  unfold tensorPower
  rw [← Finset.prod_erase_mul Finset.univ (fun p : Fin j => x (i p))
    (Finset.mem_univ r)]
  ring

set_option maxHeartbeats 2000000 in
/-- Exact degree-by-degree Carleman equation for a solution of the quadratic ODE.
The derivative is obtained from the original coordinate ODE, rather than assumed
for the lifted variables. -/
theorem tensorPower_hasDerivAt_carleman (lam : Fin N → ℂ)
    (F : Matrix (Fin N) (Fin N × Fin N) ℂ) (x : ℝ → Fin N → ℂ)
    (t : ℝ) (j : ℕ) (i : Fin j → Fin N)
    (hx : ∀ a, HasDerivAt (fun u => x u a)
      (lam a * x t a + ∑ q : Fin N × Fin N, F a q * (x t q.1 * x t q.2)) t) :
    HasDerivAt (fun u => tensorPower (x u) j i)
      ((spectralBlock lam j).mulVec (tensorPower (x t) j) i +
        (quadraticBlock F j).mulVec (tensorPower (x t) (j + 1)) i) t := by
  rw [spectralBlock_tensorPower, quadraticBlock_tensorPower, ← Finset.sum_add_distrib]
  simp only [← mul_add]
  exact tensorPower_hasDerivAt (N := N) x
    (fun a => lam a * x t a + ∑ q : Fin N × Fin N, F a q * (x t q.1 * x t q.2)) t j i hx

end A37Carleman
