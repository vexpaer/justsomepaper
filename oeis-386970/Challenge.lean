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
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.ModEq

@[expose] public section

/-! For each n ≥ 2 the exact period from a blank torus of width 3n+1 and height three is 96n+16, in both turn conventions. -/

namespace OEIS386970



structure AntState (m : ℕ) where
  grid : Fin m → Fin 3 → Bool
  x : Fin m
  y : Fin 3
  dir : Fin 4

def moveX {m : ℕ} (hm : 0 < m) (x : Fin m) (d : Fin 4) : Fin m :=
  match d.val with
  | 1 => ⟨(x.val + 1) % m, Nat.mod_lt _ hm⟩
  | 3 => ⟨(x.val + m - 1) % m, Nat.mod_lt _ hm⟩
  | _ => x

def moveY (y : Fin 3) (d : Fin 4) : Fin 3 :=
  match d.val with
  | 0 => ⟨(y.val + 2) % 3, Nat.mod_lt _ (by decide)⟩
  | 2 => ⟨(y.val + 1) % 3, Nat.mod_lt _ (by decide)⟩
  | _ => y

def turnRight (d : Fin 4) (c : Bool) : Fin 4 :=
  ⟨(d.val + if c then 3 else 1) % 4, Nat.mod_lt _ (by decide)⟩

def flipCell {m : ℕ} (g : Fin m → Fin 3 → Bool) (x : Fin m) (y : Fin 3) :
    Fin m → Fin 3 → Bool :=
  fun i r => if i = x ∧ r = y then !(g i r) else g i r

def step {m : ℕ} (hm : 0 < m) (S : AntState m) : AntState m :=
  let c := S.grid S.x S.y
  let d' := turnRight S.dir c
  { grid := flipCell S.grid S.x S.y
    x := moveX hm S.x d'
    y := moveY S.y d'
    dir := d' }

def initState {m : ℕ} (hm : 0 < m) : AntState m :=
  { grid := fun _ _ => false
    x := ⟨0, hm⟩
    y := ⟨0, by decide⟩
    dir := ⟨0, by decide⟩ }

def hasBlack {m : ℕ} (S : AntState m) : Prop :=
  ∃ i : Fin m, ∃ r : Fin 3, S.grid i r = true

def turnLeft (d : Fin 4) (c : Bool) : Fin 4 :=
  ⟨(d.val + if c then 1 else 3) % 4, Nat.mod_lt _ (by decide)⟩

def stepMirror {m : ℕ} (hm : 0 < m) (S : AntState m) : AntState m :=
  let c := S.grid S.x S.y
  let d' := turnLeft S.dir c
  { grid := flipCell S.grid S.x S.y
    x := moveX hm S.x d'
    y := moveY S.y d'
    dir := d' }

theorem conjecture_A386970 (n : ℕ) (hn : 2 ≤ n) :
    (step (by omega : 0 < 3 * n + 1))^[96 * n + 16] (initState (by omega : 0 < 3 * n + 1)) =
      initState (by omega : 0 < 3 * n + 1) ∧
    (∀ t, 1 ≤ t → t < 96 * n + 16 →
      hasBlack ((step (by omega : 0 < 3 * n + 1))^[t] (initState (by omega : 0 < 3 * n + 1)))) ∧
    (∀ t, 1 ≤ t → t < 96 * n + 16 →
      (step (by omega : 0 < 3 * n + 1))^[t] (initState (by omega : 0 < 3 * n + 1)) ≠
        initState (by omega : 0 < 3 * n + 1)) := by
  sorry

theorem conjecture_A386970_mirror (n : ℕ) (hn : 2 ≤ n) :
    (stepMirror (by omega : 0 < 3 * n + 1))^[96 * n + 16] (initState (by omega : 0 < 3 * n + 1)) =
      initState (by omega : 0 < 3 * n + 1) ∧
    (∀ t, 1 ≤ t → t < 96 * n + 16 →
      hasBlack ((stepMirror (by omega : 0 < 3 * n + 1))^[t] (initState (by omega : 0 < 3 * n + 1)))) ∧
    (∀ t, 1 ≤ t → t < 96 * n + 16 →
      (stepMirror (by omega : 0 < 3 * n + 1))^[t] (initState (by omega : 0 < 3 * n + 1)) ≠
        initState (by omega : 0 < 3 * n + 1)) := by
  sorry

end OEIS386970
