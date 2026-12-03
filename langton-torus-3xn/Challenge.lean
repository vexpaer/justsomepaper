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

/-! The grid resets first at 6n+4 steps, the full-state period is n(3n+2) for even n and 2n(3n+2) for odd n, and at most eight cells are black, for n ≥ 2. The mirror convention is covered as well. -/

namespace LangtonTorus3xn

open Finset

structure AntState (n : ℕ) where
  grid : Fin n → Fin 3 → Bool
  x : Fin 3
  y : Fin n
  dir : Fin 4

def moveX (x : Fin 3) (d : Fin 4) : Fin 3 :=
  match d.val with
  | 1 => ⟨(x.val + 1) % 3, Nat.mod_lt _ (by decide)⟩
  | 3 => ⟨(x.val + 2) % 3, Nat.mod_lt _ (by decide)⟩
  | _ => x

def moveY {n : ℕ} (hn : 0 < n) (y : Fin n) (d : Fin 4) : Fin n :=
  match d.val with
  | 0 => ⟨(y.val + n - 1) % n, Nat.mod_lt _ hn⟩
  | 2 => ⟨(y.val + 1) % n, Nat.mod_lt _ hn⟩
  | _ => y

def turnRight (d : Fin 4) (c : Bool) : Fin 4 :=
  ⟨(d.val + if c then 3 else 1) % 4, Nat.mod_lt _ (by decide)⟩

def flipCell {n : ℕ} (g : Fin n → Fin 3 → Bool) (y : Fin n) (x : Fin 3) :
    Fin n → Fin 3 → Bool :=
  fun r c => if r = y ∧ c = x then !(g r c) else g r c

def step {n : ℕ} (hn : 0 < n) (S : AntState n) : AntState n :=
  let c := S.grid S.y S.x
  let d' := turnRight S.dir c
  { grid := flipCell S.grid S.y S.x
    x := moveX S.x d'
    y := moveY hn S.y d'
    dir := d' }

def initState {n : ℕ} (hn : 0 < n) : AntState n :=
  { grid := fun _ _ => false
    x := ⟨0, by decide⟩
    y := ⟨0, hn⟩
    dir := ⟨0, by decide⟩ }

def rowBlack (row : Fin 3 → Bool) : ℕ :=
  (if row ⟨0, by decide⟩ then 1 else 0) +
  (if row ⟨1, by decide⟩ then 1 else 0) +
  (if row ⟨2, by decide⟩ then 1 else 0)

def blackCount {n : ℕ} (S : AntState n) : ℕ :=
  ∑ r : Fin n, rowBlack (S.grid r)

def targetPeriod (n : ℕ) : ℕ :=
  if n % 2 = 0 then n * (3 * n + 2) else 2 * n * (3 * n + 2)

def shiftY {n : ℕ} (hn : 0 < n) (s : ℕ) (y : Fin n) : Fin n :=
  ⟨(y.val + s) % n, Nat.mod_lt _ hn⟩

def unshiftY {n : ℕ} (hn : 0 < n) (s : ℕ) (r : Fin n) : Fin n :=
  ⟨(r.val + (n - s % n)) % n, Nat.mod_lt _ hn⟩

def transState {n : ℕ} (hn : 0 < n) (s : ℕ) (S : AntState n) : AntState n :=
  { grid := fun r c => S.grid (unshiftY hn s r) c
    x := S.x
    y := shiftY hn s S.y
    dir := S.dir }

def turnLeft (d : Fin 4) (c : Bool) : Fin 4 :=
  ⟨(d.val + if c then 1 else 3) % 4, Nat.mod_lt _ (by decide)⟩

def stepMirror {n : ℕ} (hn : 0 < n) (S : AntState n) : AntState n :=
  let c := S.grid S.y S.x
  let d' := turnLeft S.dir c
  { grid := flipCell S.grid S.y S.x
    x := moveX S.x d'
    y := moveY hn S.y d'
    dir := d' }

theorem first_reset_3xn (n : ℕ) (hn : 2 ≤ n) :
    (step (by omega : 0 < n))^[6 * n + 4] (initState (by omega : 0 < n)) =
      transState (by omega : 0 < n) (n - 2) (initState (by omega : 0 < n)) ∧
    ∀ t, 1 ≤ t → t < 6 * n + 4 →
      1 ≤ blackCount ((step (by omega : 0 < n))^[t] (initState (by omega : 0 < n))) ∧
      blackCount ((step (by omega : 0 < n))^[t] (initState (by omega : 0 < n))) ≤ 8 := by
  sorry

theorem blackCount_le_8 (n : ℕ) (hn : 2 ≤ n) (t : ℕ) :
    blackCount ((step (by omega : 0 < n))^[t] (initState (by omega : 0 < n))) ≤ 8 ∧
    blackCount ((step (by omega : 0 < n))^[t] (initState (by omega : 0 < n))) < 3 * n := by
  sorry

theorem period_3xn (n : ℕ) (hn : 2 ≤ n) :
    (step (by omega : 0 < n))^[targetPeriod n] (initState (by omega : 0 < n)) =
      initState (by omega : 0 < n) ∧
    (∀ t, 1 ≤ t → t < targetPeriod n →
      (step (by omega : 0 < n))^[t] (initState (by omega : 0 < n)) ≠
        initState (by omega : 0 < n)) := by
  sorry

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
  sorry

end LangtonTorus3xn
