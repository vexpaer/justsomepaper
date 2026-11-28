/-
Copyright 2026 Ximing Wang. All rights reserved.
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


import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.ModEq


/-!
# OEIS A386970: Complete Proof of Carlos Moya Garcia's Conjecture on Langton's Ant on a `(3n+1) × 3` Torus


This file formalizes and proves the conjecture in [OEIS A386970](https://oeis.org/A386970)
(Carlos Moya Garcia, Aug 11, 2025): for every integer `n ≥ 2`, the period of Langton's ant
on the `(3n + 1) × 3` torus (starting from the all-white grid facing vertically along the
height-3 axis) is exactly `96 * n + 16`.


## Proof Architecture
1. **Exact Time-Reversal Symmetry (`psi`, `iter_symm`)**:
   Composing the `180°` spatial rotation `(x, y) ↦ (-x mod m, (1 - y) mod 3)` with the
   canonical time-reversal involution of Langton's ant yields an involution `psi` satisfying
   `psi (step S) = invStep (psi S)` and `psi (initState m) = initState m`.
   Any midpoint `S_T = step^[T] (initState m)` fixed by `psi` automatically satisfies
   `step^[T + k] S₀ = psi (step^[T - k] S₀)` for all `0 ≤ k ≤ T`, whence `step^[2*T] S₀ = S₀`.
2. **Local-to-Global Window Lifting (`runWin`, `runWin_sound`)**:
   A finite-width window simulator on `W` consecutive columns (`W ≤ m`) that checks the ant
   never exits `[0, W)` lifts identically to the full `m × 3` torus while leaving all columns
   outside the window untouched, and tracks strict non-emptiness of the black-cell set.
3. **Five-Phase First-Half Decomposition (`reach_midpoint`)**:
   For `m = 3 * n + 1` (`n ≥ 2`), the first half `0 → 48 * n + 8` decomposes into:
   - Phase 1 (`31` steps, `W = 6`): startup from `initState m` launching the leftward glider.
   - Phase 2 (`n - 2` cycles × `30` steps, `W = 6`): leftward glider shifting `Δx = -3`.
   - Phase 3 (`55` steps, `W = 7`): left-wall bounce launching the rightward glider.
   - Phase 4 (`3n - 6` cycles × `6` steps, `W = 3`): rightward glider shifting `Δx = +1`.
   - Phase 5 (`18` steps, `W = 5`): right-wall collision landing on the exact `psi`-fixed midpoint.
4. **Main Theorems (`conjecture_A386970`, `conjecture_A386970_mirror`)**:
   Exact minimal period `96 * n + 16` (both full-state return and uniform-grid non-return for
   all `1 ≤ t < 96 * n + 16`), proved for both standard (turn-right-on-white) and mirror
   (turn-left-on-white, matching the OEIS C implementation) conventions.
-/


namespace OEIS386970


/-! ### Section 1: Langton's Ant on the `m × 3` Torus & Time-Reversal Involution -/


/-- State of Langton's ant on the `m × 3` torus (`dir`: 0=N, 1=E, 2=S, 3=W). -/
@[ext]
structure AntState (m : ℕ) where
  grid : Fin m → Fin 3 → Bool
  x : Fin m
  y : Fin 3
  dir : Fin 4


/-- Horizontal step `(x + dx(d)) mod m` for `d : Fin 4` (0=N, 1=E, 2=S, 3=W). -/
def moveX {m : ℕ} (hm : 0 < m) (x : Fin m) (d : Fin 4) : Fin m :=
  match d.val with
  | 1 => ⟨(x.val + 1) % m, Nat.mod_lt _ hm⟩
  | 3 => ⟨(x.val + m - 1) % m, Nat.mod_lt _ hm⟩
  | _ => x


/-- Vertical step `(y + dy(d)) mod 3` for `d : Fin 4` (0=N(-1), 1=E, 2=S(+1), 3=W). -/
def moveY (y : Fin 3) (d : Fin 4) : Fin 3 :=
  match d.val with
  | 0 => ⟨(y.val + 2) % 3, Nat.mod_lt _ (by decide)⟩
  | 2 => ⟨(y.val + 1) % 3, Nat.mod_lt _ (by decide)⟩
  | _ => y


/-- Turn direction: right (+1) on white (`false`), left (-1 = +3) on black (`true`). -/
def turnRight (d : Fin 4) (c : Bool) : Fin 4 :=
  ⟨(d.val + if c then 3 else 1) % 4, Nat.mod_lt _ (by decide)⟩


/-- Opposite direction `(d + 2) mod 4`. -/
def oppDir (d : Fin 4) : Fin 4 :=
  ⟨(d.val + 2) % 4, Nat.mod_lt _ (by decide)⟩


/-- Flip a single cell `(x, y)` in the grid. -/
def flipCell {m : ℕ} (g : Fin m → Fin 3 → Bool) (x : Fin m) (y : Fin 3) :
    Fin m → Fin 3 → Bool :=
  fun i r => if i = x ∧ r = y then !(g i r) else g i r


/-- One step of standard Langton's ant (turn right on white, left on black). -/
def step {m : ℕ} (hm : 0 < m) (S : AntState m) : AntState m :=
  let c := S.grid S.x S.y
  let d' := turnRight S.dir c
  { grid := flipCell S.grid S.x S.y
    x := moveX hm S.x d'
    y := moveY S.y d'
    dir := d' }


/-- Inverse step of standard Langton's ant. -/
def invStep {m : ℕ} (hm : 0 < m) (S : AntState m) : AntState m :=
  let px := moveX hm S.x (oppDir S.dir)
  let py := moveY S.y (oppDir S.dir)
  let g' := flipCell S.grid px py
  let c' := g' px py
  let d' := ⟨(S.dir.val + if c' then 1 else 3) % 4, Nat.mod_lt _ (by decide)⟩
  { grid := g'
    x := px
    y := py
    dir := d' }


/-- Initial state: all-white grid, ant at `(0, 0)` facing North (`dir = 0`). -/
def initState {m : ℕ} (hm : 0 < m) : AntState m :=
  { grid := fun _ _ => false
    x := ⟨0, hm⟩
    y := ⟨0, by decide⟩
    dir := ⟨0, by decide⟩ }


/-- Spatial `180°` rotation on `Fin m`: `i ↦ (-i) mod m`. -/
def rotX {m : ℕ} (hm : 0 < m) (i : Fin m) : Fin m :=
  ⟨(m - i.val) % m, Nat.mod_lt _ hm⟩


/-- Spatial `180°` rotation on `Fin 3`: `r ↦ (1 - r) mod 3` (`0 ↔ 1`, `2 ↔ 2`). -/
def rotY (r : Fin 3) : Fin 3 :=
  ⟨(4 - r.val) % 3, Nat.mod_lt _ (by decide)⟩


/-- Combined `180°`-rotation and time-reversal involution `psi`. -/
def psi {m : ℕ} (hm : 0 < m) (S : AntState m) : AntState m :=
  let px := moveX hm S.x (oppDir S.dir)
  let py := moveY S.y (oppDir S.dir)
  { grid := fun i r => S.grid (rotX hm i) (rotY r)
    x := rotX hm px
    y := rotY py
    dir := S.dir }


lemma rotX_invol {m : ℕ} (hm : 0 < m) (i : Fin m) : rotX hm (rotX hm i) = i := by
  ext
  simp only [rotX]
  rcases i with ⟨v, hv⟩
  by_cases hv0 : v = 0
  · subst hv0; simp
  · have h1 : (m - v) % m = m - v := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have h2 : m - (m - v) = v := by omega
    rw [h2, Nat.mod_eq_of_lt hv]


lemma rotY_invol (r : Fin 3) : rotY (rotY r) = r := by
  fin_cases r <;> decide


lemma oppDir_invol (d : Fin 4) : oppDir (oppDir d) = d := by
  fin_cases d <;> decide


lemma moveX_opp {m : ℕ} (hm : 0 < m) (x : Fin m) (d : Fin 4) :
    moveX hm (moveX hm x d) (oppDir d) = x := by
  fin_cases d
  · rfl
  · ext; simp only [moveX, oppDir]
    rcases x with ⟨v, hv⟩
    dsimp only
    by_cases hlast : v + 1 = m
    · rw [hlast, Nat.mod_self, zero_add]
      have : (m - 1) % m = m - 1 := Nat.mod_eq_of_lt (by omega)
      omega
    · have h1 : (v + 1) % m = v + 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1]
      have h2 : v + 1 + m - 1 = v + m := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hv]
  · rfl
  · ext; simp only [moveX, oppDir]
    rcases x with ⟨v, hv⟩
    dsimp only
    by_cases hv0 : v = 0
    · subst hv0
      have h1 : (0 + m - 1) % m = m - 1 := by rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
      rw [h1]
      have h2 : m - 1 + 1 = m := by omega
      rw [h2, Nat.mod_self]
    · have h1 : (v + m - 1) % m = v - 1 := by
        have : v + m - 1 = (v - 1) + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1]
      have h2 : v - 1 + 1 = v := by omega
      rw [h2, Nat.mod_eq_of_lt hv]


lemma moveX_opp' {m : ℕ} (hm : 0 < m) (x : Fin m) (d : Fin 4) :
    moveX hm (moveX hm x (oppDir d)) d = x := by
  simpa only [oppDir_invol] using moveX_opp hm x (oppDir d)


lemma moveY_opp (y : Fin 3) (d : Fin 4) : moveY (moveY y d) (oppDir d) = y := by
  fin_cases y <;> fin_cases d <;> decide


lemma moveY_opp' (y : Fin 3) (d : Fin 4) : moveY (moveY y (oppDir d)) d = y := by
  simpa only [oppDir_invol] using moveY_opp y (oppDir d)


lemma rotX_moveX {m : ℕ} (hm : 0 < m) (x : Fin m) (d : Fin 4) :
    rotX hm (moveX hm x d) = moveX hm (rotX hm x) (oppDir d) := by
  fin_cases d
  · rfl
  · ext; simp only [rotX, moveX, oppDir]
    rcases x with ⟨v, hv⟩
    dsimp only
    by_cases hv0 : v = 0
    · subst hv0
      simp only [Nat.sub_zero, Nat.mod_self, zero_add]
      by_cases hm1 : m = 1
      · subst hm1; decide
      · rw [Nat.mod_eq_of_lt (by omega : 1 < m)]
    · by_cases hlast : v + 1 = m
      · rw [hlast, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
        have h1 : (m - v) % m = 1 := by
          have : m - v = 1 := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]
        rw [h1]
        have h2 : 1 + m - 1 = m := by omega
        rw [h2, Nat.mod_self]
      · have h1 : (v + 1) % m = v + 1 := Nat.mod_eq_of_lt (by omega)
        have h2 : (m - v) % m = m - v := Nat.mod_eq_of_lt (by omega)
        rw [h1, h2]
        have h3 : m - v + m - 1 = (m - (v + 1)) + m := by omega
        rw [h3, Nat.add_mod_right]
  · rfl
  · ext; simp only [rotX, moveX, oppDir]
    rcases x with ⟨v, hv⟩
    dsimp only
    by_cases hv0 : v = 0
    · subst hv0
      simp only [Nat.sub_zero, Nat.mod_self, zero_add]
      by_cases hm1 : m = 1
      · subst hm1; decide
      · have h1 : (m - 1) % m = m - 1 := Nat.mod_eq_of_lt (by omega)
        rw [h1]
        have h2 : m - (m - 1) = 1 := by omega
        rw [h2]
    · have h1 : (v + m - 1) % m = v - 1 := by
        have : v + m - 1 = (v - 1) + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have h2 : (m - v) % m = m - v := Nat.mod_eq_of_lt (by omega)
      rw [h1, h2]
      have h3 : m - (v - 1) = m - v + 1 := by omega
      rw [h3]


lemma rotY_moveY (y : Fin 3) (d : Fin 4) :
    rotY (moveY y d) = moveY (rotY y) (oppDir d) := by
  fin_cases y <;> fin_cases d <;> decide


lemma invStep_step {m : ℕ} (hm : 0 < m) (S : AntState m) : invStep hm (step hm S) = S := by
  ext i r
  · simp only [invStep, step, moveX_opp, moveY_opp, flipCell]
    split_ifs <;> simp
  · simp only [invStep, step, moveX_opp]
  · simp only [invStep, step, moveY_opp]
  · simp only [invStep, step, moveX_opp, moveY_opp, flipCell, turnRight]
    generalize S.grid S.x S.y = c
    generalize S.dir = d
    cases c <;> fin_cases d <;> decide


lemma step_invStep {m : ℕ} (hm : 0 < m) (S : AntState m) : step hm (invStep hm S) = S := by
  have hturn : ∀ (d : Fin 4) (b : Bool),
      (⟨((d.val + if !b then 1 else 3) % 4 + if !b then 3 else 1) % 4,
        Nat.mod_lt _ (by decide)⟩ : Fin 4) = d := by
    intro d b; cases b <;> fin_cases d <;> decide
  ext i r
  · simp only [step, invStep, flipCell]
    split_ifs <;> simp
  · simp only [step, invStep, flipCell, and_self, ↓reduceIte, turnRight]
    rw [hturn, moveX_opp']
  · simp only [step, invStep, flipCell, and_self, ↓reduceIte, turnRight]
    rw [hturn, moveY_opp']
  · simp only [step, invStep, flipCell, and_self, ↓reduceIte, turnRight]
    exact congrArg Fin.val (hturn S.dir _)


lemma psi_invol {m : ℕ} (hm : 0 < m) (S : AntState m) : psi hm (psi hm S) = S := by
  ext i r
  · simp only [psi, rotX_invol, rotY_invol]
  · simp only [psi]
    rw [← rotX_moveX, moveX_opp', rotX_invol]
  · simp only [psi]
    rw [← rotY_moveY, moveY_opp', rotY_invol]
  · rfl


lemma psi_step {m : ℕ} (hm : 0 < m) (S : AntState m) :
    psi hm (step hm S) = invStep hm (psi hm S) := by
  ext i r
  · simp only [psi, step, invStep, flipCell, ← rotX_moveX, ← rotY_moveY,
      moveX_opp, moveY_opp, moveX_opp', moveY_opp', rotX_invol, rotY_invol]
    have hiff : (rotX hm i = S.x ∧ rotY r = S.y) ↔ (i = rotX hm S.x ∧ r = rotY S.y) := by
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by rw [← h1, rotX_invol], by rw [← h2, rotY_invol]⟩
      · rintro ⟨h1, h2⟩; exact ⟨by rw [h1, rotX_invol], by rw [h2, rotY_invol]⟩
    by_cases h : i = rotX hm S.x ∧ r = rotY S.y
    · simp [h, rotX_invol, rotY_invol]
    · have h' : ¬ (rotX hm i = S.x ∧ rotY r = S.y) := fun hc => h (hiff.mp hc)
      simp [h, h']
  · simp only [psi, step, invStep, moveX_opp, ← rotX_moveX, moveX_opp']
  · simp only [psi, step, invStep, moveY_opp, ← rotY_moveY, moveY_opp']
  · simp only [psi, step, invStep, flipCell, ← rotX_moveX, ← rotY_moveY,
      moveX_opp, moveY_opp, moveX_opp', moveY_opp', rotX_invol, rotY_invol, turnRight]
    generalize S.grid S.x S.y = c
    generalize S.dir = d
    cases c <;> fin_cases d <;> decide


lemma step_psi {m : ℕ} (hm : 0 < m) (S : AntState m) :
    step hm (psi hm S) = psi hm (invStep hm S) := by
  have h := psi_step hm (invStep hm S)
  rw [step_invStep] at h
  have h2 := congrArg (step hm) h
  rw [step_invStep] at h2
  exact h2


lemma psi_initState {m : ℕ} (hm : 0 < m) : psi hm (initState hm) = initState hm := by
  ext i r
  · rfl
  · simp [psi, initState, oppDir, moveX, rotX]
  · simp [psi, initState, oppDir, moveY, rotY]
  · rfl


/-- Symmetry lemma: if `S_T = step^[T] S₀` is fixed by `psi`, then
    `step^[T + k] S₀ = psi (step^[T - k] S₀)` for all `0 ≤ k ≤ T`. -/
theorem iter_symm {m : ℕ} (hm : 0 < m) (S₀ : AntState m) (T : ℕ)
    (hmid : psi hm ((step hm)^[T] S₀) = (step hm)^[T] S₀) :
    ∀ k ≤ T, (step hm)^[T + k] S₀ = psi hm ((step hm)^[T - k] S₀) := by
  intro k hk
  induction k with
  | zero =>
    simpa using hmid.symm
  | succ k ih =>
    have hk' : k ≤ T := by omega
    rw [show T + (k + 1) = (T + k) + 1 by ring, Function.iterate_succ_apply', ih hk', step_psi]
    congr 1
    have hsub : T - k = (T - (k + 1)) + 1 := by omega
    rw [hsub, Function.iterate_succ_apply', invStep_step]


/-- Non-empty grid predicate: at least one cell is black (`true`). -/
def hasBlack {m : ℕ} (S : AntState m) : Prop :=
  ∃ i : Fin m, ∃ r : Fin 3, S.grid i r = true


lemma hasBlack_psi {m : ℕ} (hm : 0 < m) {S : AntState m} (h : hasBlack S) :
    hasBlack (psi hm S) := by
  rcases h with ⟨i, r, hir⟩
  refine ⟨rotX hm i, rotY r, ?_⟩
  simp only [psi, rotX_invol, rotY_invol, hir]


/-! ### Section 2: Finite Local-Window Simulator & Local-to-Global Lifting -/


/-- Local window state on `W` consecutive columns × `3` rows. -/
@[ext]
structure WinState (W : ℕ) where
  grid : Fin W → Fin 3 → Bool
  x : Fin W
  y : Fin 3
  dir : Fin 4


def WinState.beq {W : ℕ} (w₁ w₂ : WinState W) : Bool :=
  w₁.x == w₂.x && w₁.y == w₂.y && w₁.dir == w₂.dir &&
    (List.finRange W).all fun i => (List.finRange 3).all fun r => w₁.grid i r == w₂.grid i r


instance {W : ℕ} : DecidableEq (WinState W) := fun w₁ w₂ =>
  if h : WinState.beq w₁ w₂ = true then
    isTrue (by
      unfold WinState.beq at h
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_finRange, true_implies] at h
      ext i r
      · exact h.2 i r
      · exact congrArg Fin.val h.1.1.1
      · exact congrArg Fin.val h.1.1.2
      · exact congrArg Fin.val h.1.2)
  else
    isFalse (fun heq => by
      subst heq
      apply h
      unfold WinState.beq
      simp)


/-- One step inside a `W`-column window; returns `none` if the ant tries to exit `[0, W)`. -/
def winStep {W : ℕ} (w : WinState W) : Option (WinState W) :=
  let c := w.grid w.x w.y
  let d' := turnRight w.dir c
  let g' := flipCell w.grid w.x w.y
  let y' := moveY w.y d'
  match d'.val with
  | 1 =>
    if h : w.x.val + 1 < W then
      some { grid := g', x := ⟨w.x.val + 1, h⟩, y := y', dir := d' }
    else none
  | 3 =>
    if h : 0 < w.x.val then
      some { grid := g', x := ⟨w.x.val - 1, by omega⟩, y := y', dir := d' }
    else none
  | _ =>
    some { grid := g', x := w.x, y := y', dir := d' }


/-- Run `K` steps inside a `W`-column window. -/
def runWin {W : ℕ} : ℕ → WinState W → Option (WinState W)
  | 0, w => some w
  | K + 1, w =>
    match winStep w with
    | none => none
    | some w' => runWin K w'


/-- Decidable check that a window state has at least one black cell. -/
def winHasBlack {W : ℕ} (w : WinState W) : Bool :=
  (List.finRange W).any fun i => (List.finRange 3).any fun r => w.grid i r


/-- Decidable check that every intermediate state `1 ≤ t ≤ K` has at least one black cell. -/
def winAllHasBlack {W : ℕ} : ℕ → WinState W → Bool
  | 0, _ => true
  | K + 1, w =>
    match winStep w with
    | none => false
    | some w' => winHasBlack w' && winAllHasBlack K w'


/-- Matching relation between a global torus state `S` and a local window `w` at offset `base`. -/
structure WinMatch {m W : ℕ} (hm : 0 < m) (base : ℕ) (S : AntState m) (w : WinState W) : Prop where
  x_eq : S.x.val = (base + w.x.val) % m
  y_eq : S.y = w.y
  dir_eq : S.dir = w.dir
  grid_eq : ∀ (i : Fin W) (r : Fin 3), S.grid ⟨(base + i.val) % m, Nat.mod_lt _ hm⟩ r = w.grid i r


lemma winHasBlack_true {W : ℕ} {w : WinState W} (h : winHasBlack w = true) :
    ∃ i : Fin W, ∃ r : Fin 3, w.grid i r = true := by
  unfold winHasBlack at h
  simp only [List.any_eq_true, List.mem_finRange, true_and] at h
  exact h


lemma mod_inj_window {m W : ℕ} (hWm : W ≤ m) (base : ℕ) (i j : Fin W)
    (heq : (base + i.val) % m = (base + j.val) % m) : i = j := by
  have h1 : base + i.val ≡ base + j.val [MOD m] := heq
  have h2 : i.val ≡ j.val [MOD m] := Nat.ModEq.add_left_cancel' base h1
  have hi : i.val % m = i.val := Nat.mod_eq_of_lt (by omega)
  have hj : j.val % m = j.val := Nat.mod_eq_of_lt (by omega)
  ext
  rw [Nat.ModEq, hi, hj] at h2
  exact h2


/-- One-step soundness of the local window simulator. -/
lemma winStep_sound {m W : ℕ} (hm : 0 < m) (hWm : W ≤ m) (base : ℕ)
    {S : AntState m} {w w' : WinState W}
    (hM : WinMatch hm base S w) (hw : winStep w = some w') :
    WinMatch hm base (step hm S) w' ∧
      ∀ (c : Fin m) (r : Fin 3),
        (∀ i : Fin W, c.val ≠ (base + i.val) % m) → (step hm S).grid c r = S.grid c r := by
  have hxS : S.x = ⟨(base + w.x.val) % m, Nat.mod_lt _ hm⟩ := Fin.ext hM.x_eq
  have hc : S.grid S.x S.y = w.grid w.x w.y := by
    rw [hxS, hM.y_eq]; exact hM.grid_eq w.x w.y
  have hd' : turnRight S.dir (S.grid S.x S.y) = turnRight w.dir (w.grid w.x w.y) := by
    rw [hM.dir_eq, hc]
  have hout : ∀ (c : Fin m) (r : Fin 3),
      (∀ i : Fin W, c.val ≠ (base + i.val) % m) → (step hm S).grid c r = S.grid c r := by
    intro c r hne
    simp only [step, flipCell]
    have hcx : c ≠ S.x := fun h => hne w.x (by rw [h, hM.x_eq])
    simp [hcx]
  have hgrid : ∀ (i : Fin W) (r : Fin 3),
      (step hm S).grid ⟨(base + i.val) % m, Nat.mod_lt _ hm⟩ r =
        flipCell w.grid w.x w.y i r := by
    intro i r
    simp only [step, flipCell]
    by_cases hir : i = w.x ∧ r = w.y
    · rcases hir with ⟨rfl, rfl⟩
      simp only [hxS.symm, hM.y_eq, and_self, ↓reduceIte]
      congr 1
      simpa [hM.y_eq] using hc
    · have h1 : ¬ ((⟨(base + i.val) % m, Nat.mod_lt _ hm⟩ : Fin m) = S.x ∧ r = S.y) := by
        rintro ⟨hix, hry⟩
        have hval : (base + i.val) % m = (base + w.x.val) % m := by
          rw [← hM.x_eq]; exact congrArg Fin.val hix
        exact hir ⟨mod_inj_window hWm base i w.x hval, hry.trans hM.y_eq⟩
      simp [hir, h1, hM.grid_eq i r]
  unfold winStep at hw
  dsimp only at hw
  set d := turnRight w.dir (w.grid w.x w.y)
  have hmatch : WinMatch hm base (step hm S) w' := by
    match hdval : d.val with
    | 0 =>
      rw [hdval] at hw
      injection hw with hw'
      subst hw'
      refine ⟨?_, ?_, ?_, hgrid⟩
      · simp only [step, hd', moveX, hdval, hM.x_eq]
      · simp only [step]; rw [hd', hM.y_eq]
      · simp only [step, hd']
    | 1 =>
      rw [hdval] at hw
      by_cases hlt : w.x.val + 1 < W
      · rw [dif_pos hlt] at hw
        injection hw with hw'
        subst hw'
        refine ⟨?_, ?_, ?_, hgrid⟩
        · simp only [step, hd', moveX, hdval, hM.x_eq]
          rw [Nat.mod_add_mod, Nat.add_assoc]
        · simp only [step]; rw [hd', hM.y_eq]
        · simp only [step, hd']
      · rw [dif_neg hlt] at hw; cases hw
    | 2 =>
      rw [hdval] at hw
      injection hw with hw'
      subst hw'
      refine ⟨?_, ?_, ?_, hgrid⟩
      · simp only [step, hd', moveX, hdval, hM.x_eq]
      · simp only [step]; rw [hd', hM.y_eq]
      · simp only [step, hd']
    | 3 =>
      rw [hdval] at hw
      by_cases hpos : 0 < w.x.val
      · rw [dif_pos hpos] at hw
        injection hw with hw'
        subst hw'
        refine ⟨?_, ?_, ?_, hgrid⟩
        · simp only [step, hd', moveX, hdval, hM.x_eq]
          have hsub : (base + w.x.val) % m + m - 1 = (base + w.x.val) % m + (m - 1) := by omega
          rw [hsub, Nat.mod_add_mod]
          have hsub2 : base + w.x.val + (m - 1) = (base + (w.x.val - 1)) + m := by omega
          rw [hsub2, Nat.add_mod_right]
        · simp only [step]; rw [hd', hM.y_eq]
        · simp only [step, hd']
      · rw [dif_neg hpos] at hw; cases hw
    | n + 4 =>
      omega
  exact ⟨hmatch, hout⟩


/-- Multi-step soundness of the local window simulator: lifts `K` steps on `[0, W)` to the full torus. -/
theorem runWin_sound {m W : ℕ} (hm : 0 < m) (hWm : W ≤ m) (base K : ℕ)
    {S : AntState m} {w w' : WinState W}
    (hM : WinMatch hm base S w) (hrun : runWin K w = some w') :
    WinMatch hm base ((step hm)^[K] S) w' ∧
      ∀ (c : Fin m) (r : Fin 3),
        (∀ i : Fin W, c.val ≠ (base + i.val) % m) → ((step hm)^[K] S).grid c r = S.grid c r := by
  induction K generalizing S w with
  | zero =>
    simp only [runWin, Option.some.injEq] at hrun
    subst hrun
    exact ⟨hM, fun _ _ _ => rfl⟩
  | succ K ih =>
    simp only [runWin] at hrun
    cases hstep : winStep w with
    | none => rw [hstep] at hrun; cases hrun
    | some w₁ =>
      rw [hstep] at hrun
      rcases winStep_sound hm hWm base hM hstep with ⟨hM₁, hout₁⟩
      rcases ih hM₁ hrun with ⟨hMf, houtf⟩
      refine ⟨?_, fun c r hne => ?_⟩
      · simpa only [Function.iterate_succ_apply] using hMf
      · simp only [Function.iterate_succ_apply]
        rw [houtf c r hne, hout₁ c r hne]


/-- Soundness of `winAllHasBlack`: guarantees non-empty torus grid for every `1 ≤ t ≤ K`. -/
theorem winAllHasBlack_sound {m W : ℕ} (hm : 0 < m) (hWm : W ≤ m) (base K : ℕ)
    {S : AntState m} {w : WinState W}
    (hM : WinMatch hm base S w) (hall : winAllHasBlack K w = true) :
    ∀ t, 1 ≤ t → t ≤ K → hasBlack ((step hm)^[t] S) := by
  induction K generalizing S w with
  | zero =>
    intro t ht1 ht0; omega
  | succ K ih =>
    simp only [winAllHasBlack] at hall
    cases hstep : winStep w with
    | none => rw [hstep] at hall; cases hall
    | some w₁ =>
      rw [hstep] at hall
      simp only [Bool.and_eq_true] at hall
      rcases winStep_sound hm hWm base hM hstep with ⟨hM₁, _⟩
      intro t ht1 htK
      cases t with
      | zero => omega
      | succ t' =>
        cases t' with
        | zero =>
          rcases winHasBlack_true hall.1 with ⟨i, r, hir⟩
          refine ⟨⟨(base + i.val) % m, Nat.mod_lt _ hm⟩, r, ?_⟩
          simpa [Function.iterate_one] using (hM₁.grid_eq i r).trans hir
        | succ t'' =>
          rw [Function.iterate_succ_apply]
          exact ih hM₁ hall.2 (t'' + 1) (by omega) (by omega)


/-! ### Section 3: Explicit Five-Phase Local Windows & Kernel Verification -/


/-- Helper to build a `W`-column window grid from a list of 3-bit columns (row 0, row 1, row 2). -/
def mkGrid {W : ℕ} (cols : Fin W → Bool × Bool × Bool) : Fin W → Fin 3 → Bool :=
  fun i r =>
    match r.val with
    | 0 => (cols i).1
    | 1 => (cols i).2.1
    | _ => (cols i).2.2


abbrev C000 : Bool × Bool × Bool := (false, false, false)
abbrev C001 : Bool × Bool × Bool := (false, false, true)
abbrev C010 : Bool × Bool × Bool := (false, true, false)
abbrev C011 : Bool × Bool × Bool := (false, true, true)
abbrev C101 : Bool × Bool × Bool := (true, false, true)
abbrev C110 : Bool × Bool × Bool := (true, true, false)
abbrev C111 : Bool × Bool × Bool := (true, true, true)


-- Phase 1 (W = 6, K = 31, base = m - 4)
def win1Init : WinState 6 :=
  { grid := mkGrid ![C000, C000, C000, C000, C000, C000]
    x := ⟨4, by decide⟩, y := ⟨0, by decide⟩, dir := ⟨0, by decide⟩ }


def win1End : WinState 6 :=
  { grid := mkGrid ![C000, C110, C101, C000, C001, C110]
    x := ⟨0, by decide⟩, y := ⟨0, by decide⟩, dir := ⟨3, by decide⟩ }


lemma phase1_win : runWin 31 win1Init = some win1End ∧ winAllHasBlack 31 win1Init = true := by
  decide


-- Phase 2 (W = 6, K = 30, base = c - 3): leftward glider shifting Δx = -3
def win2Init : WinState 6 :=
  { grid := mkGrid ![C000, C000, C000, C000, C110, C101]
    x := ⟨3, by decide⟩, y := ⟨0, by decide⟩, dir := ⟨3, by decide⟩ }


def win2End : WinState 6 :=
  { grid := mkGrid ![C000, C110, C101, C000, C000, C000]
    x := ⟨0, by decide⟩, y := ⟨0, by decide⟩, dir := ⟨3, by decide⟩ }


lemma phase2_win : runWin 30 win2Init = some win2End ∧ winAllHasBlack 30 win2Init = true := by
  decide


-- Phase 3 (W = 7, K = 55, base = m - 1): left-wall bounce
def win3Init : WinState 7 :=
  { grid := mkGrid ![C000, C001, C110, C000, C000, C110, C101]
    x := ⟨4, by decide⟩, y := ⟨0, by decide⟩, dir := ⟨3, by decide⟩ }


def win3End : WinState 7 :=
  { grid := mkGrid ![C011, C111, C000, C011, C101, C010, C000]
    x := ⟨5, by decide⟩, y := ⟨2, by decide⟩, dir := ⟨2, by decide⟩ }


lemma phase3_win : runWin 55 win3Init = some win3End ∧ winAllHasBlack 55 win3Init = true := by
  decide


-- Phase 4 (W = 3, K = 6, base = c - 1): rightward glider shifting Δx = +1
def win4Init : WinState 3 :=
  { grid := mkGrid ![C101, C010, C000]
    x := ⟨1, by decide⟩, y := ⟨2, by decide⟩, dir := ⟨2, by decide⟩ }


def win4End : WinState 3 :=
  { grid := mkGrid ![C000, C101, C010]
    x := ⟨2, by decide⟩, y := ⟨2, by decide⟩, dir := ⟨2, by decide⟩ }


lemma phase4_win : runWin 6 win4Init = some win4End ∧ winAllHasBlack 6 win4Init = true := by
  decide


-- Phase 5 (W = 5, K = 18, base = m - 4): right-wall collision to midpoint
def win5Init : WinState 5 :=
  { grid := mkGrid ![C101, C010, C000, C011, C111]
    x := ⟨1, by decide⟩, y := ⟨2, by decide⟩, dir := ⟨2, by decide⟩ }


def win5End : WinState 5 :=
  { grid := mkGrid ![C000, C000, C101, C000, C110]
    x := ⟨4, by decide⟩, y := ⟨1, by decide⟩, dir := ⟨2, by decide⟩ }


lemma phase5_win : runWin 18 win5Init = some win5End ∧ winAllHasBlack 18 win5Init = true := by
  decide


/-! ### Section 4: Global Phase States & First-Half Trajectory for All `n ≥ 2` -/


/-- Helper to evaluate a 3-bit column at row `r : Fin 3`. -/
def colBit (c : Bool × Bool × Bool) (r : Fin 3) : Bool :=
  match r.val with
  | 0 => c.1
  | 1 => c.2.1
  | _ => c.2.2


/-- Leftward-glider global state at column `c` (`3 ≤ c ≤ m - 4`). -/
def leftState {m : ℕ} (_hm : 0 < m) (c : ℕ) (hc : c < m) : AntState m :=
  { grid := fun i r =>
      if i.val = 0 then colBit C001 r
      else if i.val = 1 then colBit C110 r
      else if i.val = c + 1 then colBit C110 r
      else if i.val = c + 2 then colBit C101 r
      else false
    x := ⟨c, hc⟩
    y := ⟨0, by decide⟩
    dir := ⟨3, by decide⟩ }


/-- Rightward-glider global state at column `c` (`4 ≤ c ≤ m - 3`). -/
def rightState {m : ℕ} (_hm : 0 < m) (c : ℕ) (hc : c < m) : AntState m :=
  { grid := fun i r =>
      if i.val = 0 then colBit C111 r
      else if i.val = 2 then colBit C011 r
      else if i.val = m - 1 then colBit C011 r
      else if i.val = c - 1 then colBit C101 r
      else if i.val = c then colBit C010 r
      else false
    x := ⟨c, hc⟩
    y := ⟨2, by decide⟩
    dir := ⟨2, by decide⟩ }


/-- Exact midpoint state at `t = 48 * n + 8`. -/
def midState {m : ℕ} (hm : 0 < m) : AntState m :=
  { grid := fun i r =>
      if i.val = 0 then colBit C110 r
      else if i.val = 2 then colBit C011 r
      else if i.val = m - 2 then colBit C101 r
      else false
    x := ⟨0, hm⟩
    y := ⟨1, by decide⟩
    dir := ⟨2, by decide⟩ }


lemma psi_midState {m : ℕ} (hm : 7 ≤ m) :
    psi (by omega : 0 < m) (midState (by omega : 0 < m)) = midState (by omega : 0 < m) := by
  ext i r
  · simp only [psi, midState, rotX, rotY, colBit]
    rcases i with ⟨v, hv⟩
    dsimp only
    by_cases hv0 : v = 0
    · subst hv0
      simp only [Nat.sub_zero, Nat.mod_self, ↓reduceIte]
      fin_cases r <;> decide
    · have hrot : (m - v) % m = m - v := Nat.mod_eq_of_lt (by omega)
      rw [hrot]
      by_cases hv2 : v = 2
      · subst hv2
        have h1 : m - 2 ≠ 0 := by omega
        have h2 : m - 2 ≠ 2 := by omega
        simp only [hv0, h1, h2, ↓reduceIte]
        fin_cases r <;> decide
      · by_cases hvm2 : v = m - 2
        · subst hvm2
          have h1 : m - (m - 2) = 2 := by omega
          have h2 : m - 2 ≠ 0 := by omega
          have h3 : m - 2 ≠ 2 := by omega
          simp only [h1, h2, h3, ↓reduceIte]
          fin_cases r <;> decide
        · have h1 : m - v ≠ 0 := by omega
          have h2 : m - v ≠ 2 := by omega
          have h3 : m - v ≠ m - 2 := by omega
          simp only [hv0, hv2, hvm2, h1, h2, h3, ↓reduceIte]
  · simp [psi, midState, oppDir, moveX, rotX]
  · simp [psi, midState, oppDir, moveY, rotY]
  · rfl


/-- Phase 1 on the global torus (`m ≥ 7`): `0 → 31` reaches `leftState (m - 4)`. -/
lemma phase1_global {m : ℕ} (hm : 7 ≤ m) :
    (step (by omega : 0 < m))^[31] (initState (by omega : 0 < m)) =
      leftState (by omega : 0 < m) (m - 4) (by omega) ∧
    ∀ t, 1 ≤ t → t ≤ 31 → hasBlack ((step (by omega : 0 < m))^[t] (initState (by omega : 0 < m))) := by
  have hm0 : 0 < m := by omega
  have hmatch0 : WinMatch hm0 (m - 4) (initState hm0) win1Init := by
    refine ⟨?_, rfl, rfl, fun i r => ?_⟩
    · simp only [initState, win1Init]
      have : m - 4 + 4 = m := by omega
      rw [this, Nat.mod_self]
    · fin_cases i <;> fin_cases r <;> rfl
  rcases runWin_sound hm0 (by omega : 6 ≤ m) (m - 4) 31 hmatch0 phase1_win.1 with ⟨hMe, hout⟩
  refine ⟨?_, winAllHasBlack_sound hm0 (by omega : 6 ≤ m) (m - 4) 31 hmatch0 phase1_win.2⟩
  ext i r
  · rcases i with ⟨v, hv⟩
    by_cases hv0 : v = 0
    · subst hv0
      have h := hMe.grid_eq ⟨4, by decide⟩ r
      have hm4 : (m - 4 + 4) % m = 0 := by rw [show m - 4 + 4 = m by omega, Nat.mod_self]
      have hfin : (⟨(m - 4 + 4) % m, Nat.mod_lt _ hm0⟩ : Fin m) = ⟨0, hm0⟩ := Fin.ext hm4
      rw [hfin] at h; rw [h]; fin_cases r <;> rfl
    · by_cases hv1 : v = 1
      · subst hv1
        have h := hMe.grid_eq ⟨5, by decide⟩ r
        have hm5 : (m - 4 + 5) % m = 1 := by
          rw [show m - 4 + 5 = 1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hfin : (⟨(m - 4 + 5) % m, Nat.mod_lt _ hm0⟩ : Fin m) = ⟨1, by omega⟩ := Fin.ext hm5
        rw [hfin] at h; rw [h]; fin_cases r <;> rfl
      · by_cases hvm4 : v = m - 4
        · subst hvm4
          have h := hMe.grid_eq ⟨0, by decide⟩ r
          have hm0' : (m - 4 + 0) % m = m - 4 := Nat.mod_eq_of_lt (by omega)
          have hfin : (⟨(m - 4 + 0) % m, Nat.mod_lt _ hm0⟩ : Fin m) = ⟨m - 4, by omega⟩ := Fin.ext hm0'
          rw [hfin] at h; rw [h]; simp only [leftState]; split_ifs <;> try omega
          fin_cases r <;> rfl
        · by_cases hvm3 : v = m - 3
          · subst hvm3
            have h := hMe.grid_eq ⟨1, by decide⟩ r
            have hm1' : (m - 4 + 1) % m = m - 3 := by
              rw [show m - 4 + 1 = m - 3 by omega, Nat.mod_eq_of_lt (by omega)]
            have hfin : (⟨(m - 4 + 1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = ⟨m - 3, by omega⟩ := Fin.ext hm1'
            rw [hfin] at h; rw [h]; simp only [leftState]; split_ifs <;> try omega
            fin_cases r <;> rfl
          · by_cases hvm2 : v = m - 2
            · subst hvm2
              have h := hMe.grid_eq ⟨2, by decide⟩ r
              have hm2' : (m - 4 + 2) % m = m - 2 := by
                rw [show m - 4 + 2 = m - 2 by omega, Nat.mod_eq_of_lt (by omega)]
              have hfin : (⟨(m - 4 + 2) % m, Nat.mod_lt _ hm0⟩ : Fin m) = ⟨m - 2, by omega⟩ := Fin.ext hm2'
              rw [hfin] at h; rw [h]; simp only [leftState]; split_ifs <;> try omega
              fin_cases r <;> rfl
            · by_cases hvm1 : v = m - 1
              · subst hvm1
                have h := hMe.grid_eq ⟨3, by decide⟩ r
                have hm3' : (m - 4 + 3) % m = m - 1 := by
                  rw [show m - 4 + 3 = m - 1 by omega, Nat.mod_eq_of_lt (by omega)]
                have hfin : (⟨(m - 4 + 3) % m, Nat.mod_lt _ hm0⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext hm3'
                rw [hfin] at h; rw [h]; simp only [leftState]; split_ifs <;> try omega
                fin_cases r <;> rfl
              · have hne : ∀ j : Fin 6, v ≠ (m - 4 + j.val) % m := by
                  intro j
                  fin_cases j <;> dsimp only
                  · rw [Nat.mod_eq_of_lt (by omega)]; omega
                  · rw [show m - 4 + 1 = m - 3 by omega, Nat.mod_eq_of_lt (by omega)]; omega
                  · rw [show m - 4 + 2 = m - 2 by omega, Nat.mod_eq_of_lt (by omega)]; omega
                  · rw [show m - 4 + 3 = m - 1 by omega, Nat.mod_eq_of_lt (by omega)]; omega
                  · rw [show m - 4 + 4 = m by omega, Nat.mod_self]; omega
                  · rw [show m - 4 + 5 = 1 + m by omega, Nat.add_mod_right,
                        Nat.mod_eq_of_lt (by omega)]; omega
                rw [hout ⟨v, hv⟩ r hne]
                simp only [initState, leftState]
                split_ifs <;> try omega
                rfl
  · rw [hMe.x_eq]; simp only [win1End, leftState]; rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
  · exact congrArg Fin.val hMe.y_eq
  · exact congrArg Fin.val hMe.dir_eq


/-- One 30-step cycle of Phase 2 (`leftState c → leftState (c - 3)` for `6 ≤ c ≤ m - 4`). -/
lemma phase2_step {m c : ℕ} (hm : 7 ≤ m) (hc1 : 6 ≤ c) (hc2 : c ≤ m - 4) :
    (step (by omega : 0 < m))^[30] (leftState (by omega : 0 < m) c (by omega)) =
      leftState (by omega : 0 < m) (c - 3) (by omega) ∧
    ∀ t, 1 ≤ t → t ≤ 30 →
      hasBlack ((step (by omega : 0 < m))^[t] (leftState (by omega : 0 < m) c (by omega))) := by
  have hm0 : 0 < m := by omega
  have hmatch0 : WinMatch hm0 (c - 3) (leftState hm0 c (by omega)) win2Init := by
    refine ⟨?_, rfl, rfl, fun i r => ?_⟩
    · simp only [leftState, win2Init]
      rw [show c - 3 + 3 = c by omega, Nat.mod_eq_of_lt (by omega)]
    · simp only [leftState, win2Init, mkGrid, colBit]
      have hmod : (c - 3 + i.val) % m = c - 3 + i.val := Nat.mod_eq_of_lt (by omega)
      simp only [hmod]
      fin_cases i <;> dsimp only <;> split_ifs <;> first | contradiction | omega | (fin_cases r <;> rfl)
  rcases runWin_sound hm0 (by omega : 6 ≤ m) (c - 3) 30 hmatch0 phase2_win.1 with ⟨hMe, hout⟩
  refine ⟨?_, winAllHasBlack_sound hm0 (by omega : 6 ≤ m) (c - 3) 30 hmatch0 phase2_win.2⟩
  ext i r
  · rcases i with ⟨v, hv⟩
    by_cases hwin : c - 3 ≤ v ∧ v ≤ c + 2
    · set j : Fin 6 := ⟨v - (c - 3), by omega⟩
      have hjval : j.val = v - (c - 3) := rfl
      have hjmod : (c - 3 + j.val) % m = v := by
        rw [show c - 3 + j.val = v by omega, Nat.mod_eq_of_lt hv]
      have hfin : (⟨(c - 3 + j.val) % m, Nat.mod_lt _ hm0⟩ : Fin m) = ⟨v, hv⟩ := Fin.ext hjmod
      have h := hMe.grid_eq j r
      rw [hfin] at h; rw [h]
      simp only [leftState, win2End, mkGrid, colBit]
      clear_value j
      fin_cases j <;> dsimp only at hjval ⊢
      · have : v = c - 3 := by omega
        split_ifs <;> first | contradiction | omega | (fin_cases r <;> rfl)
      · have : v = c - 3 + 1 := by omega
        split_ifs <;> first | contradiction | omega | (fin_cases r <;> rfl)
      · have : v = c - 3 + 2 := by omega
        split_ifs <;> first | contradiction | omega | (fin_cases r <;> rfl)
      · have : v = c := by omega
        split_ifs <;> first | contradiction | omega | (fin_cases r <;> rfl)
      · have : v = c + 1 := by omega
        split_ifs <;> first | contradiction | omega | (fin_cases r <;> rfl)
      · have : v = c + 2 := by omega
        split_ifs <;> first | contradiction | omega | (fin_cases r <;> rfl)
    · have hne : ∀ j : Fin 6, v ≠ (c - 3 + j.val) % m := by
        intro j
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      rw [hout ⟨v, hv⟩ r hne]
      simp only [leftState]
      split_ifs <;> try omega
      all_goals rfl
  · rw [hMe.x_eq]; simp only [win2End, leftState]; rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
  · exact congrArg Fin.val hMe.y_eq
  · exact congrArg Fin.val hMe.dir_eq


/-- Multi-cycle Phase 2: `(n - 2)` cycles of 30 steps take `leftState (3n - 3)` to `leftState 3`. -/
lemma phase2_iter {n : ℕ} (hn : 2 ≤ n) (k : ℕ) (hk : k ≤ n - 2) :
    (step (by omega : 0 < 3 * n + 1))^[30 * k]
        (leftState (by omega : 0 < 3 * n + 1) (3 * n - 3) (by omega)) =
      leftState (by omega : 0 < 3 * n + 1) (3 * n - 3 - 3 * k) (by omega) ∧
    ∀ t, 1 ≤ t → t ≤ 30 * k →
      hasBlack ((step (by omega : 0 < 3 * n + 1))^[t]
        (leftState (by omega : 0 < 3 * n + 1) (3 * n - 3) (by omega))) := by
  induction k with
  | zero =>
    refine ⟨by simp, fun t ht1 ht0 => by omega⟩
  | succ k ih =>
    rcases ih (by omega) with ⟨hreach, hne⟩
    have hstep := phase2_step (m := 3 * n + 1) (c := 3 * n - 3 - 3 * k)
      (by omega) (by omega) (by omega)
    constructor
    · rw [show 30 * (k + 1) = 30 + 30 * k by ring, Function.iterate_add_apply, hreach]
      simpa [show 3 * n - 3 - 3 * k - 3 = 3 * n - 3 - 3 * (k + 1) by omega] using hstep.1
    · intro t ht1 ht2
      by_cases hlt : t ≤ 30 * k
      · exact hne t ht1 hlt
      · rw [show t = (t - 30 * k) + 30 * k by omega, Function.iterate_add_apply, hreach]
        exact hstep.2 (t - 30 * k) (by omega) (by omega)


/-- Phase 3 on the global torus (`m ≥ 7`): `55` steps take `leftState 3` to `rightState 4`. -/
lemma phase3_global {m : ℕ} (hm : 7 ≤ m) :
    (step (by omega : 0 < m))^[55] (leftState (by omega : 0 < m) 3 (by omega)) =
      rightState (by omega : 0 < m) 4 (by omega) ∧
    ∀ t, 1 ≤ t → t ≤ 55 →
      hasBlack ((step (by omega : 0 < m))^[t] (leftState (by omega : 0 < m) 3 (by omega))) := by
  have hm0 : 0 < m := by omega
  have hmatch0 : WinMatch hm0 (m - 1) (leftState hm0 3 (by omega)) win3Init := by
    refine ⟨?_, rfl, rfl, fun i r => ?_⟩
    · simp only [leftState, win3Init]
      rw [show m - 1 + 4 = 3 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · fin_cases i <;> simp only [leftState, win3Init, mkGrid, colBit]
      · simp only [Nat.add_zero, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
        split_ifs <;> first | contradiction | omega | (fin_cases r <;> rfl)
      · simp only [show (m - 1 + 1) % m = 0 by rw [show m - 1 + 1 = m by omega, Nat.mod_self]]
        split_ifs <;> first | contradiction | omega | (fin_cases r <;> rfl)
      · simp only [show (m - 1 + 2) % m = 1 by
          rw [show m - 1 + 2 = 1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]]
        split_ifs <;> first | contradiction | omega | (fin_cases r <;> rfl)
      · simp only [show (m - 1 + 3) % m = 2 by
          rw [show m - 1 + 3 = 2 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]]
        split_ifs <;> first | contradiction | omega | (fin_cases r <;> rfl)
      · simp only [show (m - 1 + 4) % m = 3 by
          rw [show m - 1 + 4 = 3 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]]
        split_ifs <;> first | contradiction | omega | (fin_cases r <;> rfl)
      · simp only [show (m - 1 + 5) % m = 4 by
          rw [show m - 1 + 5 = 4 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]]
        split_ifs <;> first | contradiction | omega | (fin_cases r <;> rfl)
      · simp only [show (m - 1 + 6) % m = 5 by
          rw [show m - 1 + 6 = 5 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]]
        split_ifs <;> first | contradiction | omega | (fin_cases r <;> rfl)
  rcases runWin_sound hm0 hm (m - 1) 55 hmatch0 phase3_win.1 with ⟨hMe, hout⟩
  refine ⟨?_, winAllHasBlack_sound hm0 hm (m - 1) 55 hmatch0 phase3_win.2⟩
  ext i r
  · rcases i with ⟨v, hv⟩
    by_cases hvm1 : v = m - 1
    · subst hvm1
      have h := hMe.grid_eq ⟨0, by decide⟩ r
      have hm1' : (m - 1 + 0) % m = m - 1 := by rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
      have hfin : (⟨(m - 1 + 0) % m, Nat.mod_lt _ hm0⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext hm1'
      rw [hfin] at h; rw [h]; simp only [rightState]
      split_ifs <;> try omega
      all_goals (fin_cases r <;> rfl)
    · by_cases hv5 : v ≤ 5
      · set j : Fin 7 := ⟨v + 1, by omega⟩
        have hjval : j.val = v + 1 := rfl
        have hjmod : (m - 1 + j.val) % m = v := by
          rw [show m - 1 + j.val = v + m by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt hv]
        have hfin : (⟨(m - 1 + j.val) % m, Nat.mod_lt _ hm0⟩ : Fin m) = ⟨v, hv⟩ := Fin.ext hjmod
        have h := hMe.grid_eq j r
        rw [hfin] at h; rw [h]
        simp only [rightState, win3End, mkGrid, colBit]
        clear_value j
        fin_cases j <;> dsimp only at hjval ⊢
        · omega
        · have : v = 0 := by omega
          split_ifs; fin_cases r <;> rfl
        · have : v = 1 := by omega
          split_ifs <;> first | contradiction | omega | (fin_cases r <;> rfl)
        · have : v = 2 := by omega
          split_ifs <;> first | contradiction | omega | (fin_cases r <;> rfl)
        · have : v = 3 := by omega
          split_ifs <;> first | contradiction | omega | (fin_cases r <;> rfl)
        · have : v = 4 := by omega
          split_ifs <;> first | contradiction | omega | (fin_cases r <;> rfl)
        · have : v = 5 := by omega
          split_ifs <;> first | contradiction | omega | (fin_cases r <;> rfl)
      · have hne : ∀ j : Fin 7, v ≠ (m - 1 + j.val) % m := by
          intro j
          fin_cases j <;> dsimp only
          · rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)]; omega
          · rw [show m - 1 + 1 = m by omega, Nat.mod_self]; omega
          · rw [show m - 1 + 2 = 1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
          · rw [show m - 1 + 3 = 2 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
          · rw [show m - 1 + 4 = 3 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
          · rw [show m - 1 + 5 = 4 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
          · rw [show m - 1 + 6 = 5 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
        rw [hout ⟨v, hv⟩ r hne]
        simp only [leftState, rightState]
        split_ifs <;> try omega
        rfl
  · rw [hMe.x_eq]; simp only [win3End, rightState]
    rw [show m - 1 + 5 = 4 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact congrArg Fin.val hMe.y_eq
  · exact congrArg Fin.val hMe.dir_eq


/-- One 6-step cycle of Phase 4 (`rightState c → rightState (c + 1)` for `4 ≤ c ≤ m - 4`). -/
lemma phase4_step {m c : ℕ} (hm : 7 ≤ m) (hc1 : 4 ≤ c) (hc2 : c ≤ m - 4) :
    (step (by omega : 0 < m))^[6] (rightState (by omega : 0 < m) c (by omega)) =
      rightState (by omega : 0 < m) (c + 1) (by omega) ∧
    ∀ t, 1 ≤ t → t ≤ 6 →
      hasBlack ((step (by omega : 0 < m))^[t] (rightState (by omega : 0 < m) c (by omega))) := by
  have hm0 : 0 < m := by omega
  have hmatch0 : WinMatch hm0 (c - 1) (rightState hm0 c (by omega)) win4Init := by
    refine ⟨?_, rfl, rfl, fun i r => ?_⟩
    · simp only [rightState, win4Init]
      rw [show c - 1 + 1 = c by omega, Nat.mod_eq_of_lt (by omega)]
    · simp only [rightState, win4Init, mkGrid, colBit]
      have hmod : (c - 1 + i.val) % m = c - 1 + i.val := Nat.mod_eq_of_lt (by omega)
      simp only [hmod]
      fin_cases i <;> dsimp only <;> split_ifs <;> first | contradiction | omega | (fin_cases r <;> rfl)
  rcases runWin_sound hm0 (by omega : 3 ≤ m) (c - 1) 6 hmatch0 phase4_win.1 with ⟨hMe, hout⟩
  refine ⟨?_, winAllHasBlack_sound hm0 (by omega : 3 ≤ m) (c - 1) 6 hmatch0 phase4_win.2⟩
  ext i r
  · rcases i with ⟨v, hv⟩
    by_cases hwin : c - 1 ≤ v ∧ v ≤ c + 1
    · set j : Fin 3 := ⟨v - (c - 1), by omega⟩
      have hjval : j.val = v - (c - 1) := rfl
      have hjmod : (c - 1 + j.val) % m = v := by
        rw [show c - 1 + j.val = v by omega, Nat.mod_eq_of_lt hv]
      have hfin : (⟨(c - 1 + j.val) % m, Nat.mod_lt _ hm0⟩ : Fin m) = ⟨v, hv⟩ := Fin.ext hjmod
      have h := hMe.grid_eq j r
      rw [hfin] at h; rw [h]
      simp only [rightState, win4End, mkGrid, colBit]
      clear_value j
      fin_cases j <;> dsimp only at hjval ⊢
      · have : v = c - 1 := by omega
        split_ifs <;> first | contradiction | omega | (fin_cases r <;> rfl)
      · have : v = c := by omega
        split_ifs <;> first | contradiction | omega | (fin_cases r <;> rfl)
      · have : v = c + 1 := by omega
        split_ifs <;> first | contradiction | omega | (fin_cases r <;> rfl)
    · have hne : ∀ j : Fin 3, v ≠ (c - 1 + j.val) % m := by
        intro j
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      rw [hout ⟨v, hv⟩ r hne]
      simp only [rightState]
      split_ifs <;> try omega
      all_goals rfl
  · rw [hMe.x_eq]; simp only [win4End, rightState]
    rw [show c - 1 + 2 = c + 1 by omega, Nat.mod_eq_of_lt (by omega)]
  · exact congrArg Fin.val hMe.y_eq
  · exact congrArg Fin.val hMe.dir_eq


/-- Multi-cycle Phase 4: `(3n - 6)` cycles of 6 steps take `rightState 4` to `rightState (3n - 2)`. -/
lemma phase4_iter {n : ℕ} (hn : 2 ≤ n) (k : ℕ) (hk : k ≤ 3 * n - 6) :
    (step (by omega : 0 < 3 * n + 1))^[6 * k]
        (rightState (by omega : 0 < 3 * n + 1) 4 (by omega)) =
      rightState (by omega : 0 < 3 * n + 1) (4 + k) (by omega) ∧
    ∀ t, 1 ≤ t → t ≤ 6 * k →
      hasBlack ((step (by omega : 0 < 3 * n + 1))^[t]
        (rightState (by omega : 0 < 3 * n + 1) 4 (by omega))) := by
  induction k with
  | zero =>
    refine ⟨by simp, fun t ht1 ht0 => by omega⟩
  | succ k ih =>
    rcases ih (by omega) with ⟨hreach, hne⟩
    have hstep := phase4_step (m := 3 * n + 1) (c := 4 + k)
      (by omega) (by omega) (by omega)
    constructor
    · rw [show 6 * (k + 1) = 6 + 6 * k by ring, Function.iterate_add_apply, hreach]
      simpa [show 4 + k + 1 = 4 + (k + 1) by omega] using hstep.1
    · intro t ht1 ht2
      by_cases hlt : t ≤ 6 * k
      · exact hne t ht1 hlt
      · rw [show t = (t - 6 * k) + 6 * k by omega, Function.iterate_add_apply, hreach]
        exact hstep.2 (t - 6 * k) (by omega) (by omega)


/-- Phase 5 on the global torus (`m ≥ 7`): `18` steps take `rightState (m - 3)` to `midState`. -/
lemma phase5_global {m : ℕ} (hm : 7 ≤ m) :
    (step (by omega : 0 < m))^[18] (rightState (by omega : 0 < m) (m - 3) (by omega)) =
      midState (by omega : 0 < m) ∧
    ∀ t, 1 ≤ t → t ≤ 18 →
      hasBlack ((step (by omega : 0 < m))^[t] (rightState (by omega : 0 < m) (m - 3) (by omega))) := by
  have hm0 : 0 < m := by omega
  have hmatch0 : WinMatch hm0 (m - 4) (rightState hm0 (m - 3) (by omega)) win5Init := by
    refine ⟨?_, rfl, rfl, fun i r => ?_⟩
    · simp only [rightState, win5Init]
      rw [show m - 4 + 1 = m - 3 by omega, Nat.mod_eq_of_lt (by omega)]
    · fin_cases i <;> simp only [rightState, win5Init, mkGrid, colBit]
      · simp only [Nat.add_zero, Nat.mod_eq_of_lt (by omega : m - 4 < m)]
        split_ifs <;> first | contradiction | omega | (fin_cases r <;> rfl)
      · simp only [show (m - 4 + 1) % m = m - 3 by
          rw [show m - 4 + 1 = m - 3 by omega, Nat.mod_eq_of_lt (by omega)]]
        split_ifs <;> first | contradiction | omega | (fin_cases r <;> rfl)
      · simp only [show (m - 4 + 2) % m = m - 2 by
          rw [show m - 4 + 2 = m - 2 by omega, Nat.mod_eq_of_lt (by omega)]]
        split_ifs <;> first | contradiction | omega | (fin_cases r <;> rfl)
      · simp only [show (m - 4 + 3) % m = m - 1 by
          rw [show m - 4 + 3 = m - 1 by omega, Nat.mod_eq_of_lt (by omega)]]
        split_ifs <;> first | contradiction | omega | (fin_cases r <;> rfl)
      · simp only [show (m - 4 + 4) % m = 0 by rw [show m - 4 + 4 = m by omega, Nat.mod_self]]
        split_ifs <;> first | contradiction | omega | (fin_cases r <;> rfl)
  rcases runWin_sound hm0 (by omega : 5 ≤ m) (m - 4) 18 hmatch0 phase5_win.1 with ⟨hMe, hout⟩
  refine ⟨?_, winAllHasBlack_sound hm0 (by omega : 5 ≤ m) (m - 4) 18 hmatch0 phase5_win.2⟩
  ext i r
  · rcases i with ⟨v, hv⟩
    by_cases hv0 : v = 0
    · subst hv0
      have h := hMe.grid_eq ⟨4, by decide⟩ r
      have hm4' : (m - 4 + 4) % m = 0 := by rw [show m - 4 + 4 = m by omega, Nat.mod_self]
      have hfin : (⟨(m - 4 + 4) % m, Nat.mod_lt _ hm0⟩ : Fin m) = ⟨0, hm0⟩ := Fin.ext hm4'
      rw [hfin] at h; rw [h]; simp only [midState]; simp; fin_cases r <;> rfl
    · by_cases hwin : m - 4 ≤ v
      · set j : Fin 5 := ⟨v - (m - 4), by omega⟩
        have hjval : j.val = v - (m - 4) := rfl
        have hjmod : (m - 4 + j.val) % m = v := by
          rw [show m - 4 + j.val = v by omega, Nat.mod_eq_of_lt hv]
        have hfin : (⟨(m - 4 + j.val) % m, Nat.mod_lt _ hm0⟩ : Fin m) = ⟨v, hv⟩ := Fin.ext hjmod
        have h := hMe.grid_eq j r
        rw [hfin] at h; rw [h]
        simp only [midState, win5End, mkGrid, colBit]
        clear_value j
        fin_cases j <;> dsimp only at hjval ⊢
        · have : v = m - 4 := by omega
          split_ifs <;> first | contradiction | omega | (fin_cases r <;> rfl)
        · have : v = m - 3 := by omega
          split_ifs <;> first | contradiction | omega | (fin_cases r <;> rfl)
        · have : v = m - 2 := by omega
          split_ifs <;> first | contradiction | omega | (fin_cases r <;> rfl)
        · have : v = m - 1 := by omega
          split_ifs <;> first | contradiction | omega | (fin_cases r <;> rfl)
        · omega
      · have hne : ∀ j : Fin 5, v ≠ (m - 4 + j.val) % m := by
          intro j
          fin_cases j <;> dsimp only
          · rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)]; omega
          · rw [show m - 4 + 1 = m - 3 by omega, Nat.mod_eq_of_lt (by omega)]; omega
          · rw [show m - 4 + 2 = m - 2 by omega, Nat.mod_eq_of_lt (by omega)]; omega
          · rw [show m - 4 + 3 = m - 1 by omega, Nat.mod_eq_of_lt (by omega)]; omega
          · rw [show m - 4 + 4 = m by omega, Nat.mod_self]; omega
        rw [hout ⟨v, hv⟩ r hne]
        simp only [rightState, midState]
        split_ifs <;> try omega
        all_goals rfl
  · rw [hMe.x_eq]; simp only [win5End, midState]
    rw [show m - 4 + 4 = m by omega, Nat.mod_self]
  · exact congrArg Fin.val hMe.y_eq
  · exact congrArg Fin.val hMe.dir_eq


/-- Combining all 5 phases: for all `n ≥ 2`, `step^[48*n + 8] (initState (3*n + 1)) = midState`,
    and every intermediate state `1 ≤ t ≤ 48 * n + 8` has a non-empty black-cell set. -/
theorem reach_midpoint (n : ℕ) (hn : 2 ≤ n) :
    (step (by omega : 0 < 3 * n + 1))^[48 * n + 8] (initState (by omega : 0 < 3 * n + 1)) =
      midState (by omega : 0 < 3 * n + 1) ∧
    ∀ t, 1 ≤ t → t ≤ 48 * n + 8 →
      hasBlack ((step (by omega : 0 < 3 * n + 1))^[t] (initState (by omega : 0 < 3 * n + 1))) := by
  have hm : 7 ≤ 3 * n + 1 := by omega
  have hm0 : 0 < 3 * n + 1 := by omega
  rcases phase1_global hm with ⟨hp1, hb1⟩
  rcases phase2_iter (n := n) hn (n - 2) (le_refl _) with ⟨hp2, hb2⟩
  rcases phase3_global hm with ⟨hp3, hb3⟩
  rcases phase4_iter (n := n) hn (3 * n - 6) (le_refl _) with ⟨hp4, hb4⟩
  rcases phase5_global hm with ⟨hp5, hb5⟩
  have h1 : (step hm0)^[31] (initState hm0) = leftState hm0 (3 * n - 3) (by omega) := by
    simpa [show 3 * n + 1 - 4 = 3 * n - 3 by omega] using hp1
  have h2 : (step hm0)^[30 * n - 29] (initState hm0) = leftState hm0 3 (by omega) := by
    rw [show 30 * n - 29 = 30 * (n - 2) + 31 by omega, Function.iterate_add_apply, h1]
    simpa [show 3 * n - 3 - 3 * (n - 2) = 3 by omega] using hp2
  have h3 : (step hm0)^[30 * n + 26] (initState hm0) = rightState hm0 4 (by omega) := by
    rw [show 30 * n + 26 = 55 + (30 * n - 29) by omega, Function.iterate_add_apply, h2]
    exact hp3
  have h4 : (step hm0)^[48 * n - 10] (initState hm0) = rightState hm0 (3 * n - 2) (by omega) := by
    rw [show 48 * n - 10 = 6 * (3 * n - 6) + (30 * n + 26) by omega, Function.iterate_add_apply, h3]
    simpa [show 4 + (3 * n - 6) = 3 * n - 2 by omega] using hp4
  have h5 : (step hm0)^[48 * n + 8] (initState hm0) = midState hm0 := by
    rw [show 48 * n + 8 = 18 + (48 * n - 10) by omega, Function.iterate_add_apply, h4]
    simpa [show 3 * n + 1 - 3 = 3 * n - 2 by omega] using hp5
  refine ⟨h5, fun t ht1 ht2 => ?_⟩
  by_cases c1 : t ≤ 31
  · exact hb1 t ht1 c1
  · by_cases c2 : t ≤ 30 * n - 29
    · rw [show t = (t - 31) + 31 by omega, Function.iterate_add_apply, h1]
      exact hb2 (t - 31) (by omega) (by omega)
    · by_cases c3 : t ≤ 30 * n + 26
      · rw [show t = (t - (30 * n - 29)) + (30 * n - 29) by omega, Function.iterate_add_apply, h2]
        exact hb3 (t - (30 * n - 29)) (by omega) (by omega)
      · by_cases c4 : t ≤ 48 * n - 10
        · rw [show t = (t - (30 * n + 26)) + (30 * n + 26) by omega, Function.iterate_add_apply, h3]
          exact hb4 (t - (30 * n + 26)) (by omega) (by omega)
        · rw [show t = (t - (48 * n - 10)) + (48 * n - 10) by omega, Function.iterate_add_apply, h4]
          simpa [show 3 * n + 1 - 3 = 3 * n - 2 by omega] using
            hb5 (t - (48 * n - 10)) (by omega) (by omega)


/-! ### Section 5: Main Theorems (OEIS A386970 Conjecture & Mirror Equivalence) -/


/-- **Main Theorem (Conjecture of OEIS A386970, Carlos Moya Garcia 2025)**:
    For every integer `n ≥ 2`, Langton's ant on the `(3n + 1) × 3` torus returns to its
    initial all-white state after `96 * n + 16` steps, and for every `1 ≤ t < 96 * n + 16`
    the torus grid contains at least one black cell (so `96 * n + 16` is the exact minimal
    period, both for full-state return and for all-white grid return). -/
theorem conjecture_A386970 (n : ℕ) (hn : 2 ≤ n) :
    (step (by omega : 0 < 3 * n + 1))^[96 * n + 16] (initState (by omega : 0 < 3 * n + 1)) =
      initState (by omega : 0 < 3 * n + 1) ∧
    (∀ t, 1 ≤ t → t < 96 * n + 16 →
      hasBlack ((step (by omega : 0 < 3 * n + 1))^[t] (initState (by omega : 0 < 3 * n + 1)))) ∧
    (∀ t, 1 ≤ t → t < 96 * n + 16 →
      (step (by omega : 0 < 3 * n + 1))^[t] (initState (by omega : 0 < 3 * n + 1)) ≠
        initState (by omega : 0 < 3 * n + 1)) := by
  have hm : 7 ≤ 3 * n + 1 := by omega
  have hm0 : 0 < 3 * n + 1 := by omega
  rcases reach_midpoint n hn with ⟨hmid, hb_first⟩
  have hpsi_mid : psi hm0 ((step hm0)^[48 * n + 8] (initState hm0)) =
      (step hm0)^[48 * n + 8] (initState hm0) := by
    rw [hmid, psi_midState hm]
  have hsym := iter_symm hm0 (initState hm0) (48 * n + 8) hpsi_mid
  have hret : (step hm0)^[96 * n + 16] (initState hm0) = initState hm0 := by
    rw [show 96 * n + 16 = (48 * n + 8) + (48 * n + 8) by ring, hsym (48 * n + 8) (le_refl _),
        Nat.sub_self, Function.iterate_zero_apply, psi_initState hm0]
  have hblack : ∀ t, 1 ≤ t → t < 96 * n + 16 → hasBlack ((step hm0)^[t] (initState hm0)) := by
    intro t ht1 ht2
    by_cases hle : t ≤ 48 * n + 8
    · exact hb_first t ht1 hle
    · set k := t - (48 * n + 8)
      have hk : k ≤ 48 * n + 8 := by omega
      have ht : t = (48 * n + 8) + k := by omega
      rw [ht, hsym k hk]
      exact hasBlack_psi hm0 (hb_first (48 * n + 8 - k) (by omega) (by omega))
  refine ⟨hret, hblack, fun t ht1 ht2 heq => ?_⟩
  rcases hblack t ht1 ht2 with ⟨i, r, hir⟩
  rw [heq] at hir
  simp [initState] at hir


/-! ### Section 6: Mirror-Image Convention (Left-on-White, Matching OEIS C Code) -/


/-- Mirror turn direction: left (`+3`) on white (`false`), right (`+1`) on black (`true`). -/
def turnLeft (d : Fin 4) (c : Bool) : Fin 4 :=
  ⟨(d.val + if c then 1 else 3) % 4, Nat.mod_lt _ (by decide)⟩


/-- One step of mirror Langton's ant (turn left on white, right on black). -/
def stepMirror {m : ℕ} (hm : 0 < m) (S : AntState m) : AntState m :=
  let c := S.grid S.x S.y
  let d' := turnLeft S.dir c
  { grid := flipCell S.grid S.x S.y
    x := moveX hm S.x d'
    y := moveY S.y d'
    dir := d' }


/-- Horizontal reflection on direction: swaps East (`1`) and West (`3`), fixes North (`0`) and South (`2`). -/
def reflDir (d : Fin 4) : Fin 4 :=
  ⟨(4 - d.val) % 4, Nat.mod_lt _ (by decide)⟩


/-- Horizontal reflection of an `AntState`: `x ↦ (-x) mod m`, `E ↔ W`. -/
def reflState {m : ℕ} (hm : 0 < m) (S : AntState m) : AntState m :=
  { grid := fun i r => S.grid (rotX hm i) r
    x := rotX hm S.x
    y := S.y
    dir := reflDir S.dir }


lemma reflDir_turnRight (d : Fin 4) (c : Bool) :
    reflDir (turnRight d c) = turnLeft (reflDir d) c := by
  cases c <;> fin_cases d <;> decide


lemma rotX_moveX_refl {m : ℕ} (hm : 0 < m) (x : Fin m) (d : Fin 4) :
    rotX hm (moveX hm x d) = moveX hm (rotX hm x) (reflDir d) := by
  fin_cases d
  · rfl
  · exact rotX_moveX hm x ⟨1, by decide⟩
  · rfl
  · exact rotX_moveX hm x ⟨3, by decide⟩


lemma moveY_reflDir (y : Fin 3) (d : Fin 4) : moveY y (reflDir d) = moveY y d := by
  fin_cases y <;> fin_cases d <;> decide


lemma reflState_step {m : ℕ} (hm : 0 < m) (S : AntState m) :
    reflState hm (step hm S) = stepMirror hm (reflState hm S) := by
  ext i r
  · simp only [reflState, step, stepMirror, flipCell]
    have hiff : (rotX hm i = S.x ∧ r = S.y) ↔ (i = rotX hm S.x ∧ r = S.y) := by
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by rw [← h1, rotX_invol], h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨by rw [h1, rotX_invol], h2⟩
    by_cases h : i = rotX hm S.x ∧ r = S.y
    · simp [h, rotX_invol]
    · have h' : ¬ (rotX hm i = S.x ∧ r = S.y) := fun hc => h (hiff.mp hc)
      simp [h, h']
  · simp only [reflState, step, stepMirror, rotX_invol]
    rw [rotX_moveX_refl, reflDir_turnRight]
  · simp only [reflState, step, stepMirror, rotX_invol]
    rw [← reflDir_turnRight, moveY_reflDir]
  · simp only [reflState, step, stepMirror, rotX_invol]
    exact congrArg Fin.val (reflDir_turnRight S.dir (S.grid S.x S.y))


lemma reflState_iter {m : ℕ} (hm : 0 < m) (t : ℕ) (S : AntState m) :
    reflState hm ((step hm)^[t] S) = (stepMirror hm)^[t] (reflState hm S) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [Function.iterate_succ_apply', reflState_step, ih]


lemma reflState_initState {m : ℕ} (hm : 0 < m) :
    reflState hm (initState hm) = initState hm := by
  ext i r <;> simp [reflState, initState, rotX, reflDir]


/-- Mirror-convention corollary (matching the C program in OEIS A386970):
    for every `n ≥ 2`, `stepMirror` has exact minimal period `96 * n + 16`. -/
theorem conjecture_A386970_mirror (n : ℕ) (hn : 2 ≤ n) :
    (stepMirror (by omega : 0 < 3 * n + 1))^[96 * n + 16] (initState (by omega : 0 < 3 * n + 1)) =
      initState (by omega : 0 < 3 * n + 1) ∧
    (∀ t, 1 ≤ t → t < 96 * n + 16 →
      hasBlack ((stepMirror (by omega : 0 < 3 * n + 1))^[t] (initState (by omega : 0 < 3 * n + 1)))) ∧
    (∀ t, 1 ≤ t → t < 96 * n + 16 →
      (stepMirror (by omega : 0 < 3 * n + 1))^[t] (initState (by omega : 0 < 3 * n + 1)) ≠
        initState (by omega : 0 < 3 * n + 1)) := by
  have hm0 : 0 < 3 * n + 1 := by omega
  rcases conjecture_A386970 n hn with ⟨hret, hblack, _⟩
  have hretM : (stepMirror hm0)^[96 * n + 16] (initState hm0) = initState hm0 := by
    rw [← reflState_initState hm0, ← reflState_iter, hret, reflState_initState]
  have hblackM : ∀ t, 1 ≤ t → t < 96 * n + 16 → hasBlack ((stepMirror hm0)^[t] (initState hm0)) := by
    intro t ht1 ht2
    rw [← reflState_initState hm0, ← reflState_iter]
    rcases hblack t ht1 ht2 with ⟨i, r, hir⟩
    refine ⟨rotX hm0 i, r, ?_⟩
    simp only [reflState, rotX_invol, hir]
  refine ⟨hretM, hblackM, fun t ht1 ht2 heq => ?_⟩
  rcases hblackM t ht1 ht2 with ⟨i, r, hir⟩
  rw [heq] at hir
  simp [initState] at hir


end OEIS386970