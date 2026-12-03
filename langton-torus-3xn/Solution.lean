module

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

public import Mathlib.Logic.Function.Iterate
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section


/-!
# Exact Quadratic Periodicity of Langton's Ant on the `3 × n` Torus

This file formalizes and proves the unproved numerical observation recorded on
`langtonsant.es/results.php?lang=en`: for every integer `n ≥ 2`, Langton's ant on
the `3 × n` torus (width `3`, height `n`, starting on the all-white grid at `(0, 0)`
facing vertically North along the variable height-`n` axis) satisfies:
1. **Exact grid-reset period (`first_reset_3xn`)**:
   After `6 * n + 4` steps, the grid returns to all-white with the ant at `(0, (n - 2) % n)`
   facing North; for every `1 ≤ t < 6 * n + 4`, the number of black cells satisfies
   `1 ≤ blackCount S_t ≤ 8` (and `≤ 5` for `n = 2`), hence `< 3 * n`.
2. **Global black-cell bound (`blackCount_le_8`)**:
   For every `t : ℕ`, `blackCount S_t ≤ 8` (and `≤ 5` for `n = 2`), so the grid is never
   all-black.
3. **Exact full-state period (`period_3xn`, `period_3xn_mirror`)**:
   The minimal full-state period is
   `P(n) = if n % 2 = 0 then n * (3 * n + 2) else 2 * n * (3 * n + 2)`,
   proved for both standard (turn-right-on-white) and mirror (turn-left-on-white) conventions.
-/

open Finset

namespace LangtonTorus3xn

/-! ### Section 1: Langton's Ant on the `3 × n` Torus & Vertical Translation Symmetry -/

/-- State of Langton's ant on the `3 × n` torus (`x : Fin 3`, `y : Fin n`, `dir`: 0=N, 1=E, 2=S, 3=W). -/
@[ext]
structure AntState (n : ℕ) where
  grid : Fin n → Fin 3 → Bool
  x : Fin 3
  y : Fin n
  dir : Fin 4

/-- Horizontal step `(x + dx(d)) mod 3`. -/
def moveX (x : Fin 3) (d : Fin 4) : Fin 3 :=
  match d.val with
  | 1 => ⟨(x.val + 1) % 3, Nat.mod_lt _ (by decide)⟩
  | 3 => ⟨(x.val + 2) % 3, Nat.mod_lt _ (by decide)⟩
  | _ => x

/-- Vertical step `(y + dy(d)) mod n` (0=N(-1), 2=S(+1)). -/
def moveY {n : ℕ} (hn : 0 < n) (y : Fin n) (d : Fin 4) : Fin n :=
  match d.val with
  | 0 => ⟨(y.val + n - 1) % n, Nat.mod_lt _ hn⟩
  | 2 => ⟨(y.val + 1) % n, Nat.mod_lt _ hn⟩
  | _ => y

/-- Turn direction: right (`+1`) on white (`false`), left (`+3`) on black (`true`). -/
def turnRight (d : Fin 4) (c : Bool) : Fin 4 :=
  ⟨(d.val + if c then 3 else 1) % 4, Nat.mod_lt _ (by decide)⟩

/-- Flip a single cell `(x, y)` in the grid. -/
def flipCell {n : ℕ} (g : Fin n → Fin 3 → Bool) (y : Fin n) (x : Fin 3) :
    Fin n → Fin 3 → Bool :=
  fun r c => if r = y ∧ c = x then !(g r c) else g r c

/-- One step of standard Langton's ant on the `3 × n` torus. -/
def step {n : ℕ} (hn : 0 < n) (S : AntState n) : AntState n :=
  let c := S.grid S.y S.x
  let d' := turnRight S.dir c
  { grid := flipCell S.grid S.y S.x
    x := moveX S.x d'
    y := moveY hn S.y d'
    dir := d' }

/-- Initial state: all-white grid, ant at `(0, 0)` facing North (`dir = 0`). -/
def initState {n : ℕ} (hn : 0 < n) : AntState n :=
  { grid := fun _ _ => false
    x := ⟨0, by decide⟩
    y := ⟨0, hn⟩
    dir := ⟨0, by decide⟩ }

/-- Number of black cells in row `r`. -/
def rowBlack (row : Fin 3 → Bool) : ℕ :=
  (if row ⟨0, by decide⟩ then 1 else 0) +
  (if row ⟨1, by decide⟩ then 1 else 0) +
  (if row ⟨2, by decide⟩ then 1 else 0)

/-- Total number of black cells on the `3 × n` torus. -/
def blackCount {n : ℕ} (S : AntState n) : ℕ :=
  ∑ r : Fin n, rowBlack (S.grid r)

/-- Exact full-state period `P(n) = n*(3n+2)` if `n` is even, `2n*(3n+2)` if `n` is odd. -/
def targetPeriod (n : ℕ) : ℕ :=
  if n % 2 = 0 then n * (3 * n + 2) else 2 * n * (3 * n + 2)

/-- Vertical translation `shiftY s y = (y + s) mod n`. -/
def shiftY {n : ℕ} (hn : 0 < n) (s : ℕ) (y : Fin n) : Fin n :=
  ⟨(y.val + s) % n, Nat.mod_lt _ hn⟩

/-- Inverse vertical translation `unshiftY s r = (r + n - s % n) mod n`. -/
def unshiftY {n : ℕ} (hn : 0 < n) (s : ℕ) (r : Fin n) : Fin n :=
  ⟨(r.val + (n - s % n)) % n, Nat.mod_lt _ hn⟩

/-- Vertical translation of an `AntState` by `s` rows downward (`y ↦ (y + s) mod n`). -/
def transState {n : ℕ} (hn : 0 < n) (s : ℕ) (S : AntState n) : AntState n :=
  { grid := fun r c => S.grid (unshiftY hn s r) c
    x := S.x
    y := shiftY hn s S.y
    dir := S.dir }

lemma unshiftY_shiftY {n : ℕ} (hn : 0 < n) (s : ℕ) (y : Fin n) :
    unshiftY hn s (shiftY hn s y) = y := by
  ext
  simp only [unshiftY, shiftY]
  have h1 : s % n < n := Nat.mod_lt s hn
  calc
    ((y.val + s) % n + (n - s % n)) % n
      = (y.val + s + (n - s % n)) % n := by rw [Nat.mod_add_mod]
    _ = (y.val + (s / n * n + s % n) + (n - s % n)) % n := by rw [Nat.div_add_mod']
    _ = (y.val + (s / n + 1) * n) % n := by
        congr 1
        have : s % n + (n - s % n) = n := by omega
        linarith
    _ = y.val % n := Nat.add_mul_mod_self_right _ _ _
    _ = y.val := Nat.mod_eq_of_lt y.isLt

lemma shiftY_unshiftY {n : ℕ} (hn : 0 < n) (s : ℕ) (r : Fin n) :
    shiftY hn s (unshiftY hn s r) = r := by
  ext
  simp only [unshiftY, shiftY]
  have h1 : s % n < n := Nat.mod_lt s hn
  calc
    ((r.val + (n - s % n)) % n + s) % n
      = (r.val + (n - s % n) + s) % n := by rw [Nat.mod_add_mod]
    _ = (r.val + (n - s % n) + (s / n * n + s % n)) % n := by rw [Nat.div_add_mod']
    _ = (r.val + (s / n + 1) * n) % n := by
        congr 1
        have : s % n + (n - s % n) = n := by omega
        linarith
    _ = r.val % n := Nat.add_mul_mod_self_right _ _ _
    _ = r.val := Nat.mod_eq_of_lt r.isLt

lemma shiftY_moveY {n : ℕ} (hn : 0 < n) (s : ℕ) (y : Fin n) (d : Fin 4) :
    shiftY hn s (moveY hn y d) = moveY hn (shiftY hn s y) d := by
  fin_cases d
  · ext; simp only [shiftY, moveY]
    rw [Nat.mod_add_mod]
    have h1 : (y.val + s) % n + n - 1 = (y.val + s) % n + (n - 1) := by omega
    rw [h1, Nat.mod_add_mod]
    congr 1; omega
  · rfl
  · ext; simp only [shiftY, moveY]
    rw [Nat.mod_add_mod, Nat.mod_add_mod]
    congr 1; omega
  · rfl

lemma transState_step {n : ℕ} (hn : 0 < n) (s : ℕ) (S : AntState n) :
    transState hn s (step hn S) = step hn (transState hn s S) := by
  ext r c
  · simp only [transState, step, flipCell, unshiftY_shiftY]
    have hiff : (unshiftY hn s r = S.y ∧ c = S.x) ↔ (r = shiftY hn s S.y ∧ c = S.x) := by
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by rw [← h1, shiftY_unshiftY], h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨by rw [h1, unshiftY_shiftY], h2⟩
    by_cases h : r = shiftY hn s S.y ∧ c = S.x
    · simp [h, unshiftY_shiftY]
    · have h' : ¬ (unshiftY hn s r = S.y ∧ c = S.x) := fun hc => h (hiff.mp hc)
      simp [h, h']
  · simp only [transState, step, unshiftY_shiftY]
  · simp only [transState, step, unshiftY_shiftY, shiftY_moveY]
  · simp only [transState, step, unshiftY_shiftY]

lemma transState_iter {n : ℕ} (hn : 0 < n) (s t : ℕ) (S : AntState n) :
    transState hn s ((step hn)^[t] S) = (step hn)^[t] (transState hn s S) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, transState_step]

lemma transState_transState {n : ℕ} (hn : 0 < n) (s₁ s₂ : ℕ) (S : AntState n) :
    transState hn s₁ (transState hn s₂ S) = transState hn (s₁ + s₂) S := by
  ext r c
  · simp only [transState]
    congr 1
    apply Fin.ext
    simp only [unshiftY]
    have h1 : shiftY hn (s₁ + s₂) (unshiftY hn s₂ (unshiftY hn s₁ r)) = r := by
      have hsh : ∀ y, shiftY hn (s₁ + s₂) y = shiftY hn s₁ (shiftY hn s₂ y) := by
        intro y; ext; simp only [shiftY]; rw [Nat.mod_add_mod]; congr 1; ring
      rw [hsh, shiftY_unshiftY, shiftY_unshiftY]
    have h2 := congrArg (unshiftY hn (s₁ + s₂)) h1
    rw [unshiftY_shiftY] at h2
    exact congrArg Fin.val h2
  · rfl
  · simp only [transState, shiftY]
    rw [Nat.mod_add_mod]
    congr 1; ring
  · rfl

lemma blackCount_transState {n : ℕ} (hn : 0 < n) (s : ℕ) (S : AntState n) :
    blackCount (transState hn s S) = blackCount S := by
  unfold blackCount transState
  dsimp only
  refine Fintype.sum_equiv
    { toFun := unshiftY hn s
      invFun := shiftY hn s
      left_inv := shiftY_unshiftY hn s
      right_inv := unshiftY_shiftY hn s } _ _ (fun _ => rfl)

lemma blackCount_initState {n : ℕ} (hn : 0 < n) : blackCount (initState hn) = 0 := by
  simp [blackCount, initState, rowBlack]

/-! ### Section 2: Vertical Local-Window Simulator (`3 × H`) & Soundness -/

/-- Local window state on `H` consecutive rows (`Fin H → Fin 3 → Bool`). -/
@[ext]
structure WinState (H : ℕ) where
  grid : Fin H → Fin 3 → Bool
  x : Fin 3
  y : Fin H
  dir : Fin 4

/-- One step inside an `H`-row window; returns `none` if the ant exits `[0, H)` vertically. -/
def winStep {H : ℕ} (w : WinState H) : Option (WinState H) :=
  let c := w.grid w.y w.x
  let d' := turnRight w.dir c
  let g' := flipCell w.grid w.y w.x
  let x' := moveX w.x d'
  match d'.val with
  | 0 =>
    if h : 0 < w.y.val then
      some { grid := g', x := x', y := ⟨w.y.val - 1, by omega⟩, dir := d' }
    else none
  | 2 =>
    if h : w.y.val + 1 < H then
      some { grid := g', x := x', y := ⟨w.y.val + 1, h⟩, dir := d' }
    else none
  | _ => some { grid := g', x := x', y := w.y, dir := d' }

/-- Iterate `winStep` for `K` steps. -/
def runWin {H : ℕ} : ℕ → WinState H → Option (WinState H)
  | 0, w => some w
  | K + 1, w => (winStep w).bind (runWin K)

/-- Computable recursive black-cell sum over the first `k` rows of a window. -/
def sumRowBlack {H : ℕ} (g : Fin H → Fin 3 → Bool) : ∀ k, k ≤ H → ℕ
  | 0, _ => 0
  | k + 1, hk => sumRowBlack g k (Nat.le_of_succ_le hk) + rowBlack (g ⟨k, hk⟩)

lemma sumRowBlack_eq_sum {H : ℕ} (g : Fin H → Fin 3 → Bool) :
    sumRowBlack g H (le_refl H) = ∑ i : Fin H, rowBlack (g i) := by
  have haux : ∀ k (hk : k ≤ H),
      sumRowBlack g k hk = ∑ i ∈ (univ : Finset (Fin H)).filter (fun i => i.val < k), rowBlack (g i) := by
    intro k hk
    induction k with
    | zero => simp [sumRowBlack]
    | succ k ih =>
      simp only [sumRowBlack]
      rw [ih (Nat.le_of_succ_le hk)]
      have hset : (univ : Finset (Fin H)).filter (fun i => i.val < k + 1) =
          insert ⟨k, hk⟩ ((univ : Finset (Fin H)).filter (fun i => i.val < k)) := by
        ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
      have hnot : (⟨k, hk⟩ : Fin H) ∉ (univ : Finset (Fin H)).filter (fun i => i.val < k) := by
        simp
      rw [hset, sum_insert hnot, add_comm]
  rw [haux H (le_refl H)]
  congr 1; ext i; simp

/-- Total number of black cells inside a window (computable for kernel `decide`). -/
def winBlackCount {H : ℕ} (w : WinState H) : ℕ :=
  sumRowBlack w.grid H (le_refl H)

/-- Check that for every intermediate step `1 ≤ t ≤ K`, `lo ≤ winBlackCount w_t ≤ hi`
    (with optional exemption for `lo` at the final step `t = K` if `checkFinalLo = false`). -/
def winCheckBounds {H : ℕ} (lo hi : ℕ) (checkFinalLo : Bool) : ℕ → WinState H → Bool
  | 0, _ => true
  | K + 1, w =>
    match winStep w with
    | none => false
    | some w' =>
      let bc := winBlackCount w'
      let okLo := if K = 0 ∧ !checkFinalLo then true else decide (lo ≤ bc)
      okLo && decide (bc ≤ hi) && winCheckBounds lo hi checkFinalLo K w'

/-- Embedding relation: global `AntState n` agrees with `WinState H` on rows `base .. base + H - 1 (mod n)`. -/
structure WinMatch {n H : ℕ} (hn : 0 < n) (base : ℕ) (S : AntState n) (w : WinState H) : Prop where
  x_eq : S.x = w.x
  y_eq : S.y.val = (base + w.y.val) % n
  dir_eq : S.dir = w.dir
  grid_eq : ∀ (i : Fin H) (c : Fin 3),
    S.grid ⟨(base + i.val) % n, Nat.mod_lt _ hn⟩ c = w.grid i c

lemma mod_inj_window {n H : ℕ} (hHn : H ≤ n) (base : ℕ) (i j : Fin H)
    (h : (base + i.val) % n = (base + j.val) % n) : i = j := by
  ext
  have hi : i.val < n := lt_of_lt_of_le i.isLt hHn
  have hj : j.val < n := lt_of_lt_of_le j.isLt hHn
  have hmod1 : (base % n + i.val) % n = (base % n + j.val) % n := by
    rwa [Nat.mod_add_mod, Nat.mod_add_mod]
  have hb : base % n < n := Nat.mod_lt base (lt_of_le_of_lt (Nat.zero_le _) hi)
  by_cases h1 : base % n + i.val < n <;> by_cases h2 : base % n + j.val < n
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod1; omega
  · rw [Nat.mod_eq_of_lt h1] at hmod1
    have hsub : (base % n + j.val) % n = base % n + j.val - n := by
      have : (base % n + j.val) % n = ((base % n + j.val - n) + n) % n := by congr 1; omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hsub] at hmod1; omega
  · rw [Nat.mod_eq_of_lt h2] at hmod1
    have hsub : (base % n + i.val) % n = base % n + i.val - n := by
      have : (base % n + i.val) % n = ((base % n + i.val - n) + n) % n := by congr 1; omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hsub] at hmod1; omega
  · have hsub1 : (base % n + i.val) % n = base % n + i.val - n := by
      have : (base % n + i.val) % n = ((base % n + i.val - n) + n) % n := by congr 1; omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hsub2 : (base % n + j.val) % n = base % n + j.val - n := by
      have : (base % n + j.val) % n = ((base % n + j.val - n) + n) % n := by congr 1; omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hsub1, hsub2] at hmod1; omega

lemma winStep_sound {n H : ℕ} (hn : 0 < n) (hHn : H ≤ n) (base : ℕ)
    {S : AntState n} {w w' : WinState H}
    (hM : WinMatch hn base S w) (hw : winStep w = some w') :
    WinMatch hn base (step hn S) w' ∧
      ∀ (r : Fin n) (c : Fin 3),
        (∀ i : Fin H, r.val ≠ (base + i.val) % n) → (step hn S).grid r c = S.grid r c := by
  have hyS : S.y = ⟨(base + w.y.val) % n, Nat.mod_lt _ hn⟩ := Fin.ext hM.y_eq
  have hc : S.grid S.y S.x = w.grid w.y w.x := by
    rw [hyS, hM.x_eq]; exact hM.grid_eq w.y w.x
  have hd' : turnRight S.dir (S.grid S.y S.x) = turnRight w.dir (w.grid w.y w.x) := by
    rw [hM.dir_eq, hc]
  have hout : ∀ (r : Fin n) (c : Fin 3),
      (∀ i : Fin H, r.val ≠ (base + i.val) % n) → (step hn S).grid r c = S.grid r c := by
    intro r c hne
    simp only [step, flipCell]
    have hry : r ≠ S.y := fun heq => hne w.y (by rw [heq, hM.y_eq])
    simp [hry]
  have hgrid : ∀ (i : Fin H) (c : Fin 3),
      (step hn S).grid ⟨(base + i.val) % n, Nat.mod_lt _ hn⟩ c =
        flipCell w.grid w.y w.x i c := by
    intro i c
    simp only [step, flipCell]
    by_cases hic : i = w.y ∧ c = w.x
    · rcases hic with ⟨rfl, rfl⟩
      simp only [hyS.symm, hM.x_eq, and_self, ↓reduceIte]
      congr 1
      simpa [hM.x_eq] using hc
    · have h1 : ¬ ((⟨(base + i.val) % n, Nat.mod_lt _ hn⟩ : Fin n) = S.y ∧ c = S.x) := by
        rintro ⟨hiy, hcx⟩
        have hval : (base + i.val) % n = (base + w.y.val) % n := by
          rw [← hM.y_eq]; exact congrArg Fin.val hiy
        exact hic ⟨mod_inj_window hHn base i w.y hval, hcx.trans hM.x_eq⟩
      simp [hic, h1, hM.grid_eq i c]
  unfold winStep at hw
  dsimp only at hw
  set d := turnRight w.dir (w.grid w.y w.x)
  have hmatch : WinMatch hn base (step hn S) w' := by
    match hdval : d.val with
    | 0 =>
      rw [hdval] at hw
      by_cases hpos : 0 < w.y.val
      · rw [dif_pos hpos] at hw
        injection hw with hw'
        subst hw'
        refine ⟨?_, ?_, ?_, hgrid⟩
        · simp only [step]; rw [hd', hM.x_eq]
        · simp only [step, hd', moveY, hdval, hM.y_eq]
          have hsub : (base + w.y.val) % n + n - 1 = (base + w.y.val) % n + (n - 1) := by omega
          rw [hsub, Nat.mod_add_mod]
          have hsub2 : base + w.y.val + (n - 1) = (base + (w.y.val - 1)) + n := by omega
          rw [hsub2, Nat.add_mod_right]
        · simp only [step, hd']
      · rw [dif_neg hpos] at hw; cases hw
    | 1 =>
      rw [hdval] at hw
      injection hw with hw'
      subst hw'
      refine ⟨?_, ?_, ?_, hgrid⟩
      · simp only [step]; rw [hd', hM.x_eq]
      · simp only [step, hd', moveY, hdval, hM.y_eq]
      · simp only [step, hd']
    | 2 =>
      rw [hdval] at hw
      by_cases hlt : w.y.val + 1 < H
      · rw [dif_pos hlt] at hw
        injection hw with hw'
        subst hw'
        refine ⟨?_, ?_, ?_, hgrid⟩
        · simp only [step]; rw [hd', hM.x_eq]
        · simp only [step, hd', moveY, hdval, hM.y_eq]
          rw [Nat.mod_add_mod, Nat.add_assoc]
        · simp only [step, hd']
      · rw [dif_neg hlt] at hw; cases hw
    | 3 =>
      rw [hdval] at hw
      injection hw with hw'
      subst hw'
      refine ⟨?_, ?_, ?_, hgrid⟩
      · simp only [step]; rw [hd', hM.x_eq]
      · simp only [step, hd', moveY, hdval, hM.y_eq]
      · simp only [step, hd']
    | k + 4 =>
      omega
  exact ⟨hmatch, hout⟩

lemma blackCount_split {n H : ℕ} (hn : 0 < n) (hHn : H ≤ n) (base : ℕ)
    {S : AntState n} {w : WinState H} (hM : WinMatch hn base S w) :
    blackCount S = winBlackCount w +
      ∑ r ∈ (univ : Finset (Fin n)).filter (fun r => ∀ i : Fin H, r.val ≠ (base + i.val) % n),
        rowBlack (S.grid r) := by
  unfold blackCount winBlackCount
  rw [sumRowBlack_eq_sum]
  set inWin : Finset (Fin n) := univ.image (fun i : Fin H => (⟨(base + i.val) % n, Nat.mod_lt _ hn⟩ : Fin n))
  have hcomp : univ.filter (fun r : Fin n => ∀ i : Fin H, r.val ≠ (base + i.val) % n) = univ \ inWin := by
    ext r
    simp only [mem_filter, mem_univ, true_and, mem_sdiff, mem_image, inWin]
    constructor
    · intro h ⟨i, hi⟩; exact h i (congrArg Fin.val hi).symm
    · intro h i hi; exact h ⟨i, Fin.ext hi.symm⟩
  rw [hcomp]
  have hpart : ∑ r : Fin n, rowBlack (S.grid r) =
      (∑ r ∈ inWin, rowBlack (S.grid r)) + (∑ r ∈ univ \ inWin, rowBlack (S.grid r)) := by
    rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset (subset_univ inWin)]
  rw [hpart]
  congr 1
  rw [sum_image]
  · refine sum_congr rfl fun i _ => ?_
    congr 1; funext c; exact hM.grid_eq i c
  · intro i _ j _ h
    exact mod_inj_window hHn base i j (congrArg Fin.val h)

theorem runWin_sound {n H : ℕ} (hn : 0 < n) (hHn : H ≤ n) (base K : ℕ)
    {S : AntState n} {w w' : WinState H}
    (hM : WinMatch hn base S w) (hrun : runWin K w = some w') :
    WinMatch hn base ((step hn)^[K] S) w' ∧
      ∀ (r : Fin n) (c : Fin 3),
        (∀ i : Fin H, r.val ≠ (base + i.val) % n) → ((step hn)^[K] S).grid r c = S.grid r c := by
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
      rcases winStep_sound hn hHn base hM hstep with ⟨hM₁, hout₁⟩
      rcases ih hM₁ hrun with ⟨hMf, houtf⟩
      refine ⟨?_, fun r c hne => ?_⟩
      · simpa only [Function.iterate_succ_apply] using hMf
      · simp only [Function.iterate_succ_apply]
        rw [houtf r c hne, hout₁ r c hne]

theorem winCheckBounds_sound {n H : ℕ} (hn : 0 < n) (hHn : H ≤ n) (base K lo hi : ℕ)
    (checkFinalLo : Bool) (outBlack : ℕ)
    {S : AntState n} {w : WinState H}
    (hM : WinMatch hn base S w)
    (hout_bc : (∑ r ∈ (univ : Finset (Fin n)).filter (fun r => ∀ i : Fin H, r.val ≠ (base + i.val) % n),
      rowBlack (S.grid r)) = outBlack)
    (hchk : winCheckBounds lo hi checkFinalLo K w = true) :
    ∀ t, 1 ≤ t → t ≤ K →
      (if t = K ∧ !checkFinalLo then True else lo + outBlack ≤ blackCount ((step hn)^[t] S)) ∧
      blackCount ((step hn)^[t] S) ≤ hi + outBlack := by
  induction K generalizing S w with
  | zero => intro t ht1 ht0; omega
  | succ K ih =>
    simp only [winCheckBounds] at hchk
    cases hstep : winStep w with
    | none => rw [hstep] at hchk; cases hchk
    | some w₁ =>
      rw [hstep] at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨hlo, hhi⟩, hrest⟩
      rcases winStep_sound hn hHn base hM hstep with ⟨hM₁, hout₁⟩
      have hout_bc₁ :
          (∑ r ∈ (univ : Finset (Fin n)).filter (fun r => ∀ i : Fin H, r.val ≠ (base + i.val) % n),
            rowBlack ((step hn S).grid r)) = outBlack := by
        rw [← hout_bc]
        refine sum_congr rfl fun r hr => ?_
        rw [mem_filter] at hr
        congr 1; funext c; exact hout₁ r c hr.2
      intro t ht1 htK
      cases t with
      | zero => omega
      | succ t' =>
        cases t' with
        | zero =>
          rw [show (0 : ℕ) + 1 = 1 from rfl, Function.iterate_one]
          have hbc := blackCount_split hn hHn base hM₁
          rw [hout_bc₁] at hbc
          rw [hbc]
          constructor
          · by_cases hc : 1 = K + 1 ∧ !checkFinalLo
            · rw [if_pos hc]; trivial
            · rw [if_neg hc]
              have hc' : ¬ (K = 0 ∧ !checkFinalLo) := fun ⟨hK, hcf⟩ => hc ⟨by omega, hcf⟩
              simp only [hc', ↓reduceIte, decide_eq_true_eq] at hlo
              omega
          · omega
        | succ t'' =>
          rw [Function.iterate_succ_apply]
          have hsub := ih hM₁ hout_bc₁ hrest (t'' + 1) (by omega) (by omega)
          have hiff : (t'' + 1 + 1 = K + 1 ∧ !checkFinalLo) ↔ (t'' + 1 = K ∧ !checkFinalLo) := by
            constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
          simpa only [hiff] using hsub

/-! ### Section 3: Explicit Three-Phase Windows & Kernel Verification (`n ≥ 3`) + Base Case `n = 2` -/

def mkRow (b : Bool × Bool × Bool) : Fin 3 → Bool :=
  fun c => match c.val with | 0 => b.1 | 1 => b.2.1 | _ => b.2.2

def mkWinGrid {H : ℕ} (rows : Fin H → Bool × Bool × Bool) : Fin H → Fin 3 → Bool :=
  fun r => mkRow (rows r)

abbrev R000 : Bool × Bool × Bool := (false, false, false)
abbrev R101 : Bool × Bool × Bool := (true, false, true)
abbrev R110 : Bool × Bool × Bool := (true, true, false)

-- Phase 1 (H = 3, K = 10, base = n - 1): startup
def win1Init : WinState 3 :=
  { grid := mkWinGrid ![R000, R000, R000], x := ⟨0, by decide⟩, y := ⟨1, by decide⟩, dir := ⟨0, by decide⟩ }

def win1End : WinState 3 :=
  { grid := mkWinGrid ![R101, R110, R110], x := ⟨2, by decide⟩, y := ⟨2, by decide⟩, dir := ⟨2, by decide⟩ }

/-- Pure-Bool equality check for `Fin 3 → Bool` rows (fast kernel `decide`). -/
def rowEq (r₁ r₂ : Fin 3 → Bool) : Bool :=
  (r₁ ⟨0, by decide⟩ == r₂ ⟨0, by decide⟩) &&
  (r₁ ⟨1, by decide⟩ == r₂ ⟨1, by decide⟩) &&
  (r₁ ⟨2, by decide⟩ == r₂ ⟨2, by decide⟩)

lemma rowEq_sound {r₁ r₂ : Fin 3 → Bool} (h : rowEq r₁ r₂ = true) : r₁ = r₂ := by
  simp only [rowEq, Bool.and_eq_true, beq_iff_eq] at h
  funext c; fin_cases c
  · exact h.1.1
  · exact h.1.2
  · exact h.2

/-- Pure-Bool equality check for the first `k` rows of two grids. -/
def gridEq {H : ℕ} (g₁ g₂ : Fin H → Fin 3 → Bool) : ∀ k, k ≤ H → Bool
  | 0, _ => true
  | k + 1, hk => rowEq (g₁ ⟨k, hk⟩) (g₂ ⟨k, hk⟩) && gridEq g₁ g₂ k (Nat.le_of_succ_le hk)

lemma gridEq_sound {H : ℕ} {g₁ g₂ : Fin H → Fin 3 → Bool} :
    ∀ k (hk : k ≤ H), gridEq g₁ g₂ k hk = true → ∀ i : Fin H, i.val < k → g₁ i = g₂ i
  | 0, _, _, _, hi => by omega
  | k + 1, hk, h, i, hi => by
    simp only [gridEq, Bool.and_eq_true] at h
    by_cases heq : i.val = k
    · have hfin : i = ⟨k, hk⟩ := Fin.ext heq
      rw [hfin]; exact rowEq_sound h.1
    · exact gridEq_sound k (Nat.le_of_succ_le hk) h.2 i (by omega)

/-- Pure-Bool equality check for `WinState H`. -/
def winEq {H : ℕ} (w₁ w₂ : WinState H) : Bool :=
  gridEq w₁.grid w₂.grid H (le_refl H) &&
  (w₁.x.val == w₂.x.val) && (w₁.y.val == w₂.y.val) && (w₁.dir.val == w₂.dir.val)

lemma winEq_sound {H : ℕ} {w₁ w₂ : WinState H} (h : winEq w₁ w₂ = true) : w₁ = w₂ := by
  simp only [winEq, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨hg, hx⟩, hy⟩, hd⟩
  ext r c
  · exact congrFun (gridEq_sound H (le_refl H) hg r r.isLt) c
  · exact hx
  · exact hy
  · exact hd

def runWinCheck {H : ℕ} (K : ℕ) (w₁ w₂ : WinState H) : Bool :=
  match runWin K w₁ with
  | none => false
  | some w => winEq w w₂

lemma runWinCheck_sound {H : ℕ} {K : ℕ} {w₁ w₂ : WinState H}
    (h : runWinCheck K w₁ w₂ = true) : runWin K w₁ = some w₂ := by
  unfold runWinCheck at h
  cases hrun : runWin K w₁ with
  | none => rw [hrun] at h; cases h
  | some w => rw [hrun] at h; rw [winEq_sound h]

lemma phase1_win :
    runWin 10 win1Init = some win1End ∧ winCheckBounds 1 7 true 10 win1Init = true :=
  ⟨runWinCheck_sound (by decide), by decide⟩

-- Phase 2 (H = 2, K = 6, base = r): downward glider shifting Δy = +1
def win2Init : WinState 2 :=
  { grid := mkWinGrid ![R110, R000], x := ⟨2, by decide⟩, y := ⟨0, by decide⟩, dir := ⟨2, by decide⟩ }

def win2End : WinState 2 :=
  { grid := mkWinGrid ![R000, R110], x := ⟨2, by decide⟩, y := ⟨1, by decide⟩, dir := ⟨2, by decide⟩ }

lemma phase2_win :
    runWin 6 win2Init = some win2End ∧ winCheckBounds 2 4 true 6 win2Init = true :=
  ⟨runWinCheck_sound (by decide), by decide⟩

-- Phase 3 (H = 3, K = 12, base = n - 2): annihilation & shifted reset
def win3Init : WinState 3 :=
  { grid := mkWinGrid ![R110, R101, R110], x := ⟨2, by decide⟩, y := ⟨0, by decide⟩, dir := ⟨2, by decide⟩ }

def win3End : WinState 3 :=
  { grid := mkWinGrid ![R000, R000, R000], x := ⟨0, by decide⟩, y := ⟨0, by decide⟩, dir := ⟨0, by decide⟩ }

lemma phase3_win :
    runWin 12 win3Init = some win3End ∧ winCheckBounds 1 7 false 12 win3Init = true :=
  ⟨runWinCheck_sound (by decide), by decide⟩

-- Direct base case `n = 2` (exact 16-step full period, `1 ≤ blackCount ≤ 5` for `1 ≤ t < 16`)
def ant2Eq (S₁ S₂ : AntState 2) : Bool :=
  rowEq (S₁.grid ⟨0, by decide⟩) (S₂.grid ⟨0, by decide⟩) &&
  rowEq (S₁.grid ⟨1, by decide⟩) (S₂.grid ⟨1, by decide⟩) &&
  (S₁.x.val == S₂.x.val) && (S₁.y.val == S₂.y.val) && (S₁.dir.val == S₂.dir.val)

lemma ant2Eq_sound {S₁ S₂ : AntState 2} (h : ant2Eq S₁ S₂ = true) : S₁ = S₂ := by
  simp only [ant2Eq, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨hr0, hr1⟩, hx⟩, hy⟩, hd⟩
  ext r c
  · fin_cases r
    · exact congrFun (rowEq_sound hr0) c
    · exact congrFun (rowEq_sound hr1) c
  · exact hx
  · exact hy
  · exact hd

def checkBase2 : ℕ → AntState 2 → Bool
  | 0, _ => true
  | k + 1, S =>
    let S' := step (by decide) S
    let bc := rowBlack (S'.grid ⟨0, by decide⟩) + rowBlack (S'.grid ⟨1, by decide⟩)
    decide (1 ≤ bc ∧ bc ≤ 5) && checkBase2 k S'

lemma base2_period :
    (step (by decide : 0 < 2))^[16] (initState (by decide : 0 < 2)) = initState (by decide : 0 < 2) :=
  ant2Eq_sound (by decide)

lemma base2_bounds :
    checkBase2 15 (initState (by decide : 0 < 2)) = true := by
  decide

lemma checkBase2_sound (K : ℕ) (S : AntState 2) (h : checkBase2 K S = true) :
    ∀ t, 1 ≤ t → t ≤ K →
      1 ≤ blackCount ((step (by decide : 0 < 2))^[t] S) ∧
      blackCount ((step (by decide : 0 < 2))^[t] S) ≤ 5 := by
  induction K generalizing S with
  | zero => intro t ht1 ht0; omega
  | succ K ih =>
    simp only [checkBase2, Bool.and_eq_true, decide_eq_true_eq] at h
    intro t ht1 htK
    cases t with
    | zero => omega
    | succ t' =>
      cases t' with
      | zero =>
        have hbc : blackCount (step (by decide : 0 < 2) S) =
            rowBlack ((step (by decide : 0 < 2) S).grid ⟨0, by decide⟩) +
            rowBlack ((step (by decide : 0 < 2) S).grid ⟨1, by decide⟩) := by
          unfold blackCount
          have hu : (univ : Finset (Fin 2)) = {⟨0, by decide⟩, ⟨1, by decide⟩} := by decide
          rw [hu, sum_pair (by decide)]
        simpa [Function.iterate_one, hbc] using h.1
      | succ t'' =>
        rw [Function.iterate_succ_apply]
        exact ih (step (by decide) S) h.2 (t'' + 1) (by omega) (by omega)

/-! ### Section 4: Global Three-Phase Trajectory for All `n ≥ 3` -/

/-- Glider global state at row `r` (`1 ≤ r ≤ n - 2`):
    non-zero rows are `n - 1` (`101`), `0` (`110`), and `r` (`110`); ant at `(2, r, S)`. -/
def gliderState {n : ℕ} (_hn : 0 < n) (r : ℕ) (hr : r < n) : AntState n :=
  { grid := fun i c =>
      if i.val = 0 then mkRow R110 c
      else if i.val = n - 1 then mkRow R101 c
      else if i.val = r then mkRow R110 c
      else false
    x := ⟨2, by decide⟩
    y := ⟨r, hr⟩
    dir := ⟨2, by decide⟩ }

lemma phase1_global {n : ℕ} (hn : 3 ≤ n) :
    (step (by omega : 0 < n))^[10] (initState (by omega : 0 < n)) =
      gliderState (by omega : 0 < n) 1 (by omega) ∧
    ∀ t, 1 ≤ t → t ≤ 10 →
      1 ≤ blackCount ((step (by omega : 0 < n))^[t] (initState (by omega : 0 < n))) ∧
      blackCount ((step (by omega : 0 < n))^[t] (initState (by omega : 0 < n))) ≤ 8 := by
  have hn0 : 0 < n := by omega
  have hmatch0 : WinMatch hn0 (n - 1) (initState hn0) win1Init := by
    refine ⟨rfl, ?_, rfl, fun i c => ?_⟩
    · simp only [initState, win1Init]
      rw [show n - 1 + 1 = n by omega, Nat.mod_self]
    · fin_cases i <;> fin_cases c <;> rfl
  have hout0 :
      (∑ r ∈ (univ : Finset (Fin n)).filter (fun r => ∀ i : Fin 3, r.val ≠ (n - 1 + i.val) % n),
        rowBlack ((initState hn0).grid r)) = 0 := by
    simp [initState, rowBlack]
  rcases runWin_sound hn0 hn (n - 1) 10 hmatch0 phase1_win.1 with ⟨hMe, hout⟩
  have hbd := winCheckBounds_sound hn0 hn (n - 1) 10 1 7 true 0 hmatch0 hout0 phase1_win.2
  refine ⟨?_, fun t ht1 ht2 => ?_⟩
  · ext r c
    · rcases r with ⟨v, hv⟩
      by_cases hv0 : v = 0
      · subst hv0
        have h := hMe.grid_eq ⟨1, by decide⟩ c
        have hm1 : (n - 1 + 1) % n = 0 := by rw [show n - 1 + 1 = n by omega, Nat.mod_self]
        have hfin : (⟨(n - 1 + 1) % n, Nat.mod_lt _ hn0⟩ : Fin n) = ⟨0, hn0⟩ := Fin.ext hm1
        rw [hfin] at h; rw [h]; simp only [gliderState, ↓reduceIte]; fin_cases c <;> rfl
      · by_cases hv1 : v = 1
        · subst hv1
          have h := hMe.grid_eq ⟨2, by decide⟩ c
          have hm2 : (n - 1 + 2) % n = 1 := by
            rw [show n - 1 + 2 = 1 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hfin : (⟨(n - 1 + 2) % n, Nat.mod_lt _ hn0⟩ : Fin n) = ⟨1, by omega⟩ := Fin.ext hm2
          have h1n : (1 : ℕ) ≠ n - 1 := by omega
          rw [hfin] at h; rw [h]; simp only [gliderState, one_ne_zero, h1n, ↓reduceIte]; fin_cases c <;> rfl
        · by_cases hvn1 : v = n - 1
          · subst hvn1
            have h := hMe.grid_eq ⟨0, by decide⟩ c
            have hm0 : (n - 1 + 0) % n = n - 1 := Nat.mod_eq_of_lt (by omega)
            have hfin : (⟨(n - 1 + 0) % n, Nat.mod_lt _ hn0⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext hm0
            have hn0' : n - 1 ≠ 0 := by omega
            rw [hfin] at h; rw [h]; simp only [gliderState, hn0', ↓reduceIte]; fin_cases c <;> rfl
          · have hne : ∀ i : Fin 3, v ≠ (n - 1 + i.val) % n := by
              intro i; fin_cases i <;> dsimp only
              · rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)]; omega
              · rw [show n - 1 + 1 = n by omega, Nat.mod_self]; omega
              · rw [show n - 1 + 2 = 1 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
            rw [hout ⟨v, hv⟩ c hne]
            simp only [initState, gliderState, hv0, hv1, hvn1, ↓reduceIte]
    · exact congrArg Fin.val hMe.x_eq
    · rw [hMe.y_eq]; simp only [win1End, gliderState]
      rw [show n - 1 + 2 = 1 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · exact congrArg Fin.val hMe.dir_eq
  · have h := hbd t ht1 ht2
    simp only [Bool.not_true, Bool.false_eq_true, and_false, ↓reduceIte] at h
    omega

lemma phase2_step {n r : ℕ} (hn : 4 ≤ n) (hr1 : 1 ≤ r) (hr2 : r ≤ n - 3) :
    (step (by omega : 0 < n))^[6] (gliderState (by omega : 0 < n) r (by omega)) =
      gliderState (by omega : 0 < n) (r + 1) (by omega) ∧
    ∀ t, 1 ≤ t → t ≤ 6 →
      1 ≤ blackCount ((step (by omega : 0 < n))^[t] (gliderState (by omega : 0 < n) r (by omega))) ∧
      blackCount ((step (by omega : 0 < n))^[t] (gliderState (by omega : 0 < n) r (by omega))) ≤ 8 := by
  have hn0 : 0 < n := by omega
  have hmatch0 : WinMatch hn0 r (gliderState hn0 r (by omega)) win2Init := by
    refine ⟨rfl, ?_, rfl, fun i c => ?_⟩
    · simp only [gliderState, win2Init, Nat.add_zero, Nat.mod_eq_of_lt (by omega : r < n)]
    · simp only [gliderState, win2Init, mkWinGrid]
      have hmod : (r + i.val) % n = r + i.val := Nat.mod_eq_of_lt (by omega)
      simp only [hmod]
      fin_cases i <;> dsimp only <;> split_ifs <;> first | contradiction | omega | (fin_cases c <;> rfl)
  -- Outside `{r, r + 1}`, only rows `0` (`110`, 2 black) and `n - 1` (`101`, 2 black) are non-zero: total 4.
  have hout0 :
      (∑ row ∈ (univ : Finset (Fin n)).filter (fun row => ∀ i : Fin 2, row.val ≠ (r + i.val) % n),
        rowBlack ((gliderState hn0 r (by omega)).grid row)) = 4 := by
    set Sset := (univ : Finset (Fin n)).filter (fun row => ∀ i : Fin 2, row.val ≠ (r + i.val) % n)
    have h0mem : (⟨0, hn0⟩ : Fin n) ∈ Sset := by
      simp only [Sset, mem_filter, mem_univ, true_and]
      intro i; rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hn1mem : (⟨n - 1, by omega⟩ : Fin n) ∈ Sset := by
      simp only [Sset, mem_filter, mem_univ, true_and]
      intro i; rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hne01 : (⟨0, hn0⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp only at this; omega
    have hsum : ∑ row ∈ Sset, rowBlack ((gliderState hn0 r (by omega)).grid row) =
        ∑ row ∈ ({⟨0, hn0⟩, ⟨n - 1, by omega⟩} : Finset (Fin n)),
          rowBlack ((gliderState hn0 r (by omega)).grid row) := by
      refine (sum_subset ?_ ?_).symm
      · intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · intro x hx hnot
        simp only [Sset, mem_filter, mem_univ, true_and] at hx
        simp only [mem_insert, mem_singleton, not_or] at hnot
        have hx0 : x.val ≠ 0 := fun h => hnot.1 (Fin.ext h)
        have hxn1 : x.val ≠ n - 1 := fun h => hnot.2 (Fin.ext h)
        have hxr : x.val ≠ r := by
          have := hx ⟨0, by decide⟩
          rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)] at this
          exact this
        simp [gliderState, rowBlack, hx0, hxn1, hxr]
    rw [hsum, sum_pair hne01]
    have hb0 : rowBlack ((gliderState hn0 r (by omega)).grid ⟨0, hn0⟩) = 2 := by
      simp [gliderState, rowBlack, mkRow]
    have hbn1 : rowBlack ((gliderState hn0 r (by omega)).grid ⟨n - 1, by omega⟩) = 2 := by
      have hne : n - 1 ≠ 0 := by omega
      simp [gliderState, rowBlack, mkRow, hne]
    omega
  rcases runWin_sound hn0 (by omega : 2 ≤ n) r 6 hmatch0 phase2_win.1 with ⟨hMe, hout⟩
  have hbd := winCheckBounds_sound hn0 (by omega : 2 ≤ n) r 6 2 4 true 4 hmatch0 hout0 phase2_win.2
  refine ⟨?_, fun t ht1 ht2 => ?_⟩
  · ext row c
    · rcases row with ⟨v, hv⟩
      by_cases hvr : v = r
      · subst hvr
        have h := hMe.grid_eq ⟨0, by decide⟩ c
        have hm0 : (v + 0) % n = v := Nat.mod_eq_of_lt hv
        have hfin : (⟨(v + 0) % n, Nat.mod_lt _ hn0⟩ : Fin n) = ⟨v, hv⟩ := Fin.ext hm0
        have hr0 : v ≠ 0 := by omega
        have hrn1 : v ≠ n - 1 := by omega
        have hrne : v ≠ v + 1 := by omega
        rw [hfin] at h; rw [h]; simp only [gliderState, hr0, hrn1, hrne, ↓reduceIte]; fin_cases c <;> rfl
      · by_cases hvr1 : v = r + 1
        · subst hvr1
          have h := hMe.grid_eq ⟨1, by decide⟩ c
          have hm1 : (r + 1) % n = r + 1 := Nat.mod_eq_of_lt (by omega)
          have hfin : (⟨(r + 1) % n, Nat.mod_lt _ hn0⟩ : Fin n) = ⟨r + 1, by omega⟩ := Fin.ext hm1
          have hr10 : r + 1 ≠ 0 := by omega
          have hr1n1 : r + 1 ≠ n - 1 := by omega
          rw [hfin] at h; rw [h]; simp only [gliderState, hr10, hr1n1, ↓reduceIte]; fin_cases c <;> rfl
        · have hne : ∀ i : Fin 2, v ≠ (r + i.val) % n := by
            intro i; fin_cases i <;> dsimp only
            · rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)]; omega
            · rw [Nat.mod_eq_of_lt (by omega)]; omega
          rw [hout ⟨v, hv⟩ c hne]
          simp only [gliderState, hvr, hvr1, ↓reduceIte]
    · exact congrArg Fin.val hMe.x_eq
    · rw [hMe.y_eq]; simp only [win2End, gliderState, Nat.mod_eq_of_lt (by omega : r + 1 < n)]
    · exact congrArg Fin.val hMe.dir_eq
  · have h := hbd t ht1 ht2
    simp only [Bool.not_true, Bool.false_eq_true, and_false, ↓reduceIte] at h
    omega

lemma phase2_iter {n : ℕ} (hn : 3 ≤ n) (k : ℕ) (hk : k ≤ n - 3) :
    (step (by omega : 0 < n))^[6 * k] (gliderState (by omega : 0 < n) 1 (by omega)) =
      gliderState (by omega : 0 < n) (1 + k) (by omega) ∧
    ∀ t, 1 ≤ t → t ≤ 6 * k →
      1 ≤ blackCount ((step (by omega : 0 < n))^[t] (gliderState (by omega : 0 < n) 1 (by omega))) ∧
      blackCount ((step (by omega : 0 < n))^[t] (gliderState (by omega : 0 < n) 1 (by omega))) ≤ 8 := by
  induction k with
  | zero => refine ⟨by simp, fun t ht1 ht0 => by omega⟩
  | succ k ih =>
    rcases ih (by omega) with ⟨hreach, hbd⟩
    have hstep := phase2_step (n := n) (r := 1 + k) (by omega) (by omega) (by omega)
    constructor
    · rw [show 6 * (k + 1) = 6 + 6 * k by ring, Function.iterate_add_apply, hreach]
      simpa [show 1 + k + 1 = 1 + (k + 1) by omega] using hstep.1
    · intro t ht1 ht2
      by_cases hlt : t ≤ 6 * k
      · exact hbd t ht1 hlt
      · rw [show t = (t - 6 * k) + 6 * k by omega, Function.iterate_add_apply, hreach]
        exact hstep.2 (t - 6 * k) (by omega) (by omega)

lemma phase3_global {n : ℕ} (hn : 3 ≤ n) :
    (step (by omega : 0 < n))^[12] (gliderState (by omega : 0 < n) (n - 2) (by omega)) =
      transState (by omega : 0 < n) (n - 2) (initState (by omega : 0 < n)) ∧
    ∀ t, 1 ≤ t → t ≤ 11 →
      1 ≤ blackCount ((step (by omega : 0 < n))^[t] (gliderState (by omega : 0 < n) (n - 2) (by omega))) ∧
      blackCount ((step (by omega : 0 < n))^[t] (gliderState (by omega : 0 < n) (n - 2) (by omega))) ≤ 8 := by
  have hn0 : 0 < n := by omega
  have hmatch0 : WinMatch hn0 (n - 2) (gliderState hn0 (n - 2) (by omega)) win3Init := by
    refine ⟨rfl, ?_, rfl, fun i c => ?_⟩
    · simp only [gliderState, win3Init, Nat.add_zero, Nat.mod_eq_of_lt (by omega : n - 2 < n)]
    · fin_cases i <;> simp only [gliderState, win3Init, mkWinGrid]
      · simp only [Nat.add_zero, Nat.mod_eq_of_lt (by omega : n - 2 < n)]
        split_ifs <;> first | omega | (fin_cases c <;> rfl)
      · simp only [show (n - 2 + 1) % n = n - 1 by
          rw [show n - 2 + 1 = n - 1 by omega, Nat.mod_eq_of_lt (by omega)]]
        split_ifs <;> first | omega | (fin_cases c <;> rfl)
      · simp only [show (n - 2 + 2) % n = 0 by rw [show n - 2 + 2 = n by omega, Nat.mod_self]]
        split_ifs <;> first | contradiction | omega | (fin_cases c <;> rfl)
  have hout0 :
      (∑ row ∈ (univ : Finset (Fin n)).filter (fun row => ∀ i : Fin 3, row.val ≠ (n - 2 + i.val) % n),
        rowBlack ((gliderState hn0 (n - 2) (by omega)).grid row)) = 0 := by
    refine sum_eq_zero fun row hrow => ?_
    rw [mem_filter] at hrow
    have h0 : row.val ≠ 0 := by
      have := hrow.2 ⟨2, by decide⟩
      rw [show n - 2 + 2 = n by omega, Nat.mod_self] at this; exact this
    have hn1 : row.val ≠ n - 1 := by
      have := hrow.2 ⟨1, by decide⟩
      rw [show n - 2 + 1 = n - 1 by omega, Nat.mod_eq_of_lt (by omega)] at this; exact this
    have hn2 : row.val ≠ n - 2 := by
      have := hrow.2 ⟨0, by decide⟩
      rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)] at this; exact this
    simp [gliderState, rowBlack, h0, hn1, hn2]
  rcases runWin_sound hn0 hn (n - 2) 12 hmatch0 phase3_win.1 with ⟨hMe, hout⟩
  have hbd := winCheckBounds_sound hn0 hn (n - 2) 12 1 7 false 0 hmatch0 hout0 phase3_win.2
  refine ⟨?_, fun t ht1 ht2 => ?_⟩
  · ext row c
    · rcases row with ⟨v, hv⟩
      by_cases hv0 : v = 0
      · subst hv0
        have h := hMe.grid_eq ⟨2, by decide⟩ c
        have hm2 : (n - 2 + 2) % n = 0 := by rw [show n - 2 + 2 = n by omega, Nat.mod_self]
        have hfin : (⟨(n - 2 + 2) % n, Nat.mod_lt _ hn0⟩ : Fin n) = ⟨0, hn0⟩ := Fin.ext hm2
        rw [hfin] at h; rw [h]; simp only [transState, initState]; fin_cases c <;> rfl
      · by_cases hvn1 : v = n - 1
        · subst hvn1
          have h := hMe.grid_eq ⟨1, by decide⟩ c
          have hm1 : (n - 2 + 1) % n = n - 1 := by
            rw [show n - 2 + 1 = n - 1 by omega, Nat.mod_eq_of_lt (by omega)]
          have hfin : (⟨(n - 2 + 1) % n, Nat.mod_lt _ hn0⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext hm1
          rw [hfin] at h; rw [h]; simp only [transState, initState]; fin_cases c <;> rfl
        · by_cases hvn2 : v = n - 2
          · subst hvn2
            have h := hMe.grid_eq ⟨0, by decide⟩ c
            have hm0 : (n - 2 + 0) % n = n - 2 := Nat.mod_eq_of_lt (by omega)
            have hfin : (⟨(n - 2 + 0) % n, Nat.mod_lt _ hn0⟩ : Fin n) = ⟨n - 2, by omega⟩ := Fin.ext hm0
            rw [hfin] at h; rw [h]; simp only [transState, initState]; fin_cases c <;> rfl
          · have hne : ∀ i : Fin 3, v ≠ (n - 2 + i.val) % n := by
              intro i; fin_cases i <;> dsimp only
              · rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)]; omega
              · rw [show n - 2 + 1 = n - 1 by omega, Nat.mod_eq_of_lt (by omega)]; omega
              · rw [show n - 2 + 2 = n by omega, Nat.mod_self]; omega
            rw [hout ⟨v, hv⟩ c hne]
            simp only [gliderState, transState, initState, hv0, hvn1, hvn2, ↓reduceIte]
    · exact congrArg Fin.val hMe.x_eq
    · rw [hMe.y_eq]; simp only [win3End, transState, initState, shiftY, zero_add, Nat.add_zero]
    · exact congrArg Fin.val hMe.dir_eq
  · have h := hbd t ht1 (by omega)
    have hne12 : ¬ (t = 12 ∧ !false) := by omega
    simp only [hne12, ↓reduceIte] at h
    omega

/-! ### Section 5: First Grid Reset, Global Black-Cell Bound, and Exact Full Period -/

/-- **Theorem 1 (First Grid-Reset Period `6n + 4` for all `n ≥ 2`)**:
    After `6n + 4` steps, the `3 × n` torus resets to all-white with the ant translated by
    `(n - 2) mod n` vertically; for every `1 ≤ t < 6n + 4`, `1 ≤ blackCount S_t ≤ 8`
    (and `≤ 5` for `n = 2`). -/
theorem first_reset_3xn (n : ℕ) (hn : 2 ≤ n) :
    (step (by omega : 0 < n))^[6 * n + 4] (initState (by omega : 0 < n)) =
      transState (by omega : 0 < n) (n - 2) (initState (by omega : 0 < n)) ∧
    ∀ t, 1 ≤ t → t < 6 * n + 4 →
      1 ≤ blackCount ((step (by omega : 0 < n))^[t] (initState (by omega : 0 < n))) ∧
      blackCount ((step (by omega : 0 < n))^[t] (initState (by omega : 0 < n))) ≤ 8 := by
  by_cases hn2 : n = 2
  · subst hn2
    have htr : transState (by decide : 0 < 2) 0 (initState (by decide : 0 < 2)) =
        initState (by decide : 0 < 2) := by
      ext r c <;> simp [transState, initState, shiftY]
    refine ⟨by simpa [htr] using base2_period, fun t ht1 ht2 => ?_⟩
    have h := checkBase2_sound 15 (initState (by decide)) base2_bounds t ht1 (by omega)
    omega
  · have hn3 : 3 ≤ n := by omega
    have hn0 : 0 < n := by omega
    rcases phase1_global hn3 with ⟨hp1, hb1⟩
    rcases phase2_iter hn3 (n - 3) (le_refl _) with ⟨hp2, hb2⟩
    rcases phase3_global hn3 with ⟨hp3, hb3⟩
    have h2 : (step hn0)^[6 * n - 8] (initState hn0) = gliderState hn0 (n - 2) (by omega) := by
      rw [show 6 * n - 8 = 6 * (n - 3) + 10 by omega, Function.iterate_add_apply, hp1]
      simpa [show 1 + (n - 3) = n - 2 by omega] using hp2
    have h3 : (step hn0)^[6 * n + 4] (initState hn0) = transState hn0 (n - 2) (initState hn0) := by
      rw [show 6 * n + 4 = 12 + (6 * n - 8) by omega, Function.iterate_add_apply, h2]
      exact hp3
    refine ⟨h3, fun t ht1 ht2 => ?_⟩
    by_cases c1 : t ≤ 10
    · exact hb1 t ht1 c1
    · by_cases c2 : t ≤ 6 * n - 8
      · rw [show t = (t - 10) + 10 by omega, Function.iterate_add_apply, hp1]
        exact hb2 (t - 10) (by omega) (by omega)
      · rw [show t = (t - (6 * n - 8)) + (6 * n - 8) by omega, Function.iterate_add_apply, h2]
        exact hb3 (t - (6 * n - 8)) (by omega) (by omega)

lemma iter_block_3xn (n : ℕ) (hn : 2 ≤ n) (q : ℕ) :
    (step (by omega : 0 < n))^[q * (6 * n + 4)] (initState (by omega : 0 < n)) =
      transState (by omega : 0 < n) (q * (n - 2)) (initState (by omega : 0 < n)) := by
  have hn0 : 0 < n := by omega
  induction q with
  | zero =>
    ext r c <;> simp [transState, initState, shiftY]
  | succ q ih =>
    rw [show (q + 1) * (6 * n + 4) = (6 * n + 4) + q * (6 * n + 4) by ring,
        Function.iterate_add_apply, ih, ← transState_iter, (first_reset_3xn n hn).1,
        transState_transState]
    congr 1; ring

/-- **Theorem 2 (Global Black-Cell Bound for all `n ≥ 2` and all `t : ℕ`)**:
    For every `t : ℕ`, `blackCount (step^[t] initState) ≤ 8` (and `< 3 * n` for all `n ≥ 2`),
    so the all-black grid is never reached. -/
theorem blackCount_le_8 (n : ℕ) (hn : 2 ≤ n) (t : ℕ) :
    blackCount ((step (by omega : 0 < n))^[t] (initState (by omega : 0 < n))) ≤ 8 ∧
    blackCount ((step (by omega : 0 < n))^[t] (initState (by omega : 0 < n))) < 3 * n := by
  have hn0 : 0 < n := by omega
  set q := t / (6 * n + 4)
  set r := t % (6 * n + 4)
  have ht : t = r + q * (6 * n + 4) := by
    have := Nat.div_add_mod t (6 * n + 4); dsimp only [q, r]; linarith
  have hr : r < 6 * n + 4 := Nat.mod_lt t (by omega)
  rw [ht, Function.iterate_add_apply, iter_block_3xn n hn q, ← transState_iter, blackCount_transState]
  by_cases hr0 : r = 0
  · rw [hr0]; simp [blackCount_initState]; omega
  · by_cases hn2 : n = 2
    · subst hn2
      have h := checkBase2_sound 15 (initState (by decide)) base2_bounds r (by omega) (by omega)
      omega
    · have h := (first_reset_3xn n hn).2 r (by omega) hr
      omega

/-- **Theorem 3 (Main Theorem — Exact Full-State Period on the `3 × n` Torus)**:
    For every `n ≥ 2`, the exact minimal full-state period of Langton's ant on the `3 × n`
    torus is `targetPeriod n = if n % 2 = 0 then n * (3 * n + 2) else 2 * n * (3 * n + 2)`. -/
theorem period_3xn (n : ℕ) (hn : 2 ≤ n) :
    (step (by omega : 0 < n))^[targetPeriod n] (initState (by omega : 0 < n)) =
      initState (by omega : 0 < n) ∧
    (∀ t, 1 ≤ t → t < targetPeriod n →
      (step (by omega : 0 < n))^[t] (initState (by omega : 0 < n)) ≠
        initState (by omega : 0 < n)) := by
  have hn0 : 0 < n := by omega
  set q₀ : ℕ := if n % 2 = 0 then n / 2 else n
  have hP : targetPeriod n = q₀ * (6 * n + 4) := by
    unfold targetPeriod
    by_cases he : n % 2 = 0
    · simp only [q₀, he, ↓reduceIte]
      have : 2 * (n / 2) = n := by omega
      have h1 : n / 2 * (6 * n + 4) = 2 * (n / 2) * (3 * n + 2) := by ring
      rw [h1, this]
    · simp only [q₀, he, ↓reduceIte]; ring
  have hdiv0 : (q₀ * (n - 2)) % n = 0 := by
    by_cases he : n % 2 = 0
    · simp only [q₀, he, ↓reduceIte]
      have hmul : (n / 2) * (n - 2) = ((n / 2) - 1) * n := by
        set m := n / 2
        have h3 : n = 2 * m := by omega
        have h2 : n - 2 = 2 * (m - 1) := by omega
        rw [h2, h3]; ring
      rw [hmul, Nat.mul_mod_left]
    · simp only [q₀, he, ↓reduceIte, Nat.mul_mod_right]
  have hret : (step hn0)^[targetPeriod n] (initState hn0) = initState hn0 := by
    rw [hP, iter_block_3xn n hn q₀]
    ext r c
    · rfl
    · rfl
    · simp [transState, initState, shiftY, hdiv0]
    · rfl
  refine ⟨hret, fun t ht1 ht2 heq => ?_⟩
  set q := t / (6 * n + 4)
  set r := t % (6 * n + 4)
  have ht : t = r + q * (6 * n + 4) := by
    have := Nat.div_add_mod t (6 * n + 4); dsimp only [q, r]; linarith
  have hr : r < 6 * n + 4 := Nat.mod_lt t (by omega)
  by_cases hr0 : r = 0
  · rw [hr0, zero_add] at ht
    have hqpos : 1 ≤ q := by nlinarith
    have hqlt : q < q₀ := by
      rw [hP] at ht2
      have : q * (6 * n + 4) < q₀ * (6 * n + 4) := by linarith
      exact (Nat.mul_lt_mul_right (by omega : 0 < 6 * n + 4)).mp this
    rw [ht, iter_block_3xn n hn q] at heq
    have hy := congrArg (fun S => S.y.val) heq
    simp only [transState, initState, shiftY, zero_add] at hy
    -- `(q * (n - 2)) % n = 0` implies `n ∣ 2 * q`
    have hdvd : n ∣ 2 * q := by
      have h1 : n ∣ q * (n - 2) := Nat.dvd_of_mod_eq_zero hy
      have h2 : q * (n - 2) + 2 * q = q * n := by
        rw [Nat.mul_sub_left_distrib, mul_comm 2 q, Nat.sub_add_cancel (Nat.mul_le_mul_left q hn)]
      have h3 : n ∣ q * n := dvd_mul_left n q
      exact (Nat.dvd_add_right h1).mp (h2 ▸ h3)
    rcases hdvd with ⟨k, hk⟩
    by_cases he : n % 2 = 0
    · simp only [q₀, he, ↓reduceIte] at hqlt
      have : 2 * q < n := by omega
      have hk0 : k = 0 := by nlinarith
      subst hk0; simp at hk; omega
    · simp only [q₀, he, ↓reduceIte] at hqlt
      have h2k : 2 ∣ k := by
        have hmod : (n * k) % 2 = 0 := by rw [← hk]; omega
        rw [Nat.mul_mod] at hmod
        have hn1 : n % 2 = 1 := by omega
        rw [hn1] at hmod
        omega
      rcases h2k with ⟨j, rfl⟩
      have hqj : q = n * j := by linarith
      have hj0 : j = 0 := by nlinarith
      subst hj0; simp at hqj; omega
  · have hbc := congrArg blackCount heq
    rw [ht, Function.iterate_add_apply, iter_block_3xn n hn q, ← transState_iter,
        blackCount_transState, blackCount_initState] at hbc
    have hpos := ((first_reset_3xn n hn).2 r (by omega) hr).1
    omega

/-! ### Section 6: Mirror Convention (Turn Left on White, Right on Black) -/

def turnLeft (d : Fin 4) (c : Bool) : Fin 4 :=
  ⟨(d.val + if c then 1 else 3) % 4, Nat.mod_lt _ (by decide)⟩

def stepMirror {n : ℕ} (hn : 0 < n) (S : AntState n) : AntState n :=
  let c := S.grid S.y S.x
  let d' := turnLeft S.dir c
  { grid := flipCell S.grid S.y S.x
    x := moveX S.x d'
    y := moveY hn S.y d'
    dir := d' }

def reflX (x : Fin 3) : Fin 3 :=
  ⟨(3 - x.val) % 3, Nat.mod_lt _ (by decide)⟩

def reflDir (d : Fin 4) : Fin 4 :=
  ⟨(4 - d.val) % 4, Nat.mod_lt _ (by decide)⟩

def reflState {n : ℕ} (S : AntState n) : AntState n :=
  { grid := fun r c => S.grid r (reflX c)
    x := reflX S.x
    y := S.y
    dir := reflDir S.dir }

lemma reflX_invol (x : Fin 3) : reflX (reflX x) = x := by fin_cases x <;> decide
lemma reflDir_turnRight (d : Fin 4) (c : Bool) : reflDir (turnRight d c) = turnLeft (reflDir d) c := by
  cases c <;> fin_cases d <;> decide
lemma reflX_moveX (x : Fin 3) (d : Fin 4) : reflX (moveX x d) = moveX (reflX x) (reflDir d) := by
  fin_cases x <;> fin_cases d <;> decide
lemma moveY_reflDir {n : ℕ} (hn : 0 < n) (y : Fin n) (d : Fin 4) :
    moveY hn y (reflDir d) = moveY hn y d := by
  fin_cases d <;> rfl

lemma reflState_step {n : ℕ} (hn : 0 < n) (S : AntState n) :
    reflState (step hn S) = stepMirror hn (reflState S) := by
  ext r c
  · simp only [reflState, step, stepMirror, flipCell]
    have hiff : (r = S.y ∧ reflX c = S.x) ↔ (r = S.y ∧ c = reflX S.x) := by
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [← h2, reflX_invol]⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h2, reflX_invol]⟩
    by_cases h : r = S.y ∧ c = reflX S.x
    · simp [h, reflX_invol]
    · have h' : ¬ (r = S.y ∧ reflX c = S.x) := fun hc => h (hiff.mp hc)
      simp [h, h']
  · simp only [reflState, step, stepMirror, reflX_invol]
    rw [reflX_moveX, reflDir_turnRight]
  · simp only [reflState, step, stepMirror, reflX_invol]
    rw [← reflDir_turnRight, moveY_reflDir]
  · simp only [reflState, step, stepMirror, reflX_invol]
    exact congrArg Fin.val (reflDir_turnRight S.dir (S.grid S.y S.x))

lemma reflState_iter {n : ℕ} (hn : 0 < n) (t : ℕ) (S : AntState n) :
    reflState ((step hn)^[t] S) = (stepMirror hn)^[t] (reflState S) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, reflState_step]

lemma reflState_initState {n : ℕ} (hn : 0 < n) : reflState (initState hn) = initState hn := by
  ext r c <;> simp [reflState, initState, reflX, reflDir]

lemma blackCount_reflState {n : ℕ} (S : AntState n) :
    blackCount (reflState S) = blackCount S := by
  unfold blackCount reflState rowBlack
  refine sum_congr rfl fun r _ => ?_
  have h0 : reflX ⟨0, by decide⟩ = ⟨0, by decide⟩ := rfl
  have h1 : reflX ⟨1, by decide⟩ = ⟨2, by decide⟩ := rfl
  have h2 : reflX ⟨2, by decide⟩ = ⟨1, by decide⟩ := rfl
  dsimp only
  simp only [h0, h1, h2]
  omega

/-- **Theorem 4 (Mirror-Convention Main Theorem)**:
    Exact same grid-reset period `6n + 4`, global black-cell bound `≤ 8` (`< 3n`), and
    exact minimal full-state period `targetPeriod n` under `stepMirror`. -/
theorem period_3xn_mirror (n : ℕ) (hn : 2 ≤ n) :
    (stepMirror (by omega : 0 < n))^[targetPeriod n] (initState (by omega : 0 < n)) =
      initState (by omega : 0 < n) ∧
    (∀ t, 1 ≤ t → t < targetPeriod n →
      (stepMirror (by omega : 0 < n))^[t] (initState (by omega : 0 < n)) ≠
        initState (by omega : 0 < n)) ∧
    (∀ t, blackCount ((stepMirror (by omega : 0 < n))^[t] (initState (by omega : 0 < n))) ≤ 8 ∧
      blackCount ((stepMirror (by omega : 0 < n))^[t] (initState (by omega : 0 < n))) < 3 * n) ∧
    (blackCount ((stepMirror (by omega : 0 < n))^[6 * n + 4] (initState (by omega : 0 < n))) = 0 ∧
      ∀ t, 1 ≤ t → t < 6 * n + 4 →
        1 ≤ blackCount ((stepMirror (by omega : 0 < n))^[t] (initState (by omega : 0 < n)))) := by
  have hn0 : 0 < n := by omega
  have hconj : ∀ t, (stepMirror hn0)^[t] (initState hn0) = reflState ((step hn0)^[t] (initState hn0)) := by
    intro t
    conv_lhs => rw [← reflState_initState hn0]
    rw [reflState_iter]
  rcases period_3xn n hn with ⟨hret, hmin⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hconj, hret, reflState_initState]
  · intro t ht1 ht2 heq
    apply hmin t ht1 ht2
    have h2 := congrArg reflState heq
    have hinvol : ∀ S : AntState n, reflState (reflState S) = S := by
      intro S; ext r c
      · simp [reflState, reflX_invol]
      · exact congrArg Fin.val (reflX_invol S.x)
      · rfl
      · simp only [reflState]; have : reflDir (reflDir S.dir) = S.dir := by
          generalize S.dir = d; fin_cases d <;> decide
        exact congrArg Fin.val this
    rw [hconj, hinvol, reflState_initState] at h2
    exact h2
  · intro t; rw [hconj, blackCount_reflState]; exact blackCount_le_8 n hn t
  · constructor
    · rw [hconj, blackCount_reflState, (first_reset_3xn n hn).1, blackCount_transState, blackCount_initState]
    · intro t ht1 ht2; rw [hconj, blackCount_reflState]; exact ((first_reset_3xn n hn).2 t ht1 ht2).1

end LangtonTorus3xn
