module

@[expose] public section

namespace ZombiePendant


/-- A finite simple undirected graph on vertex set `Fin n`. -/
structure FinGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  irrefl : ∀ u, adj u u = false

namespace FinGraph

variable {n : Nat}
def HasWalk (G : FinGraph n) : Nat → Fin n → Fin n → Prop
  | 0, u, v => u = v
  | d + 1, u, v => ∃ w : Fin n, G.adj u w = true ∧ G.HasWalk d w v

def hasWalkBool (G : FinGraph n) : Nat → Fin n → Fin n → Bool
  | 0, u, v => u == v
  | d + 1, u, v =>
    (List.finRange n).any (fun w => G.adj u w && G.hasWalkBool d w v)

def Connected (G : FinGraph n) : Prop :=
  ∀ u v : Fin n, ∃ d : Nat, d < n ∧ G.HasWalk d u v

def distAux (G : FinGraph n) (u v : Fin n) : Nat → Nat → Nat
  | _, 0 => n
  | k, fuel + 1 =>
    if G.hasWalkBool k u v then k else G.distAux u v (k + 1) fuel

def dist (G : FinGraph n) (u v : Fin n) : Nat :=
  G.distAux u v 0 n

def IsGeodesicStep (G : FinGraph n) (u u' s : Fin n) : Prop :=
  if u = s then u' = s else G.adj u u' = true ∧ G.dist u' s + 1 = G.dist u s

def IsSurvivorStep (G : FinGraph n) (s s' : Fin n) : Prop :=
  s' = s ∨ G.adj s s' = true

inductive ZombiesWinFrom (G : FinGraph n) (k : Nat) : (Fin k → Fin n) → Fin n → Prop where
  | captured {pos : Fin k → Fin n} {s : Fin n} :
      (∃ i : Fin k, pos i = s) → ZombiesWinFrom G k pos s
  | captureStep {pos : Fin k → Fin n} {s : Fin n} (pos' : Fin k → Fin n) :
      (∀ i : Fin k, G.IsGeodesicStep (pos i) (pos' i) s) →
      (∃ i : Fin k, pos' i = s) →
      ZombiesWinFrom G k pos s
  | continueStep {pos : Fin k → Fin n} {s : Fin n} (pos' : Fin k → Fin n) :
      (∀ i : Fin k, G.IsGeodesicStep (pos i) (pos' i) s) →
      (∀ s' : Fin n, G.IsSurvivorStep s s' → ZombiesWinFrom G k pos' s') →
      ZombiesWinFrom G k pos s

def ZombiesWin (G : FinGraph n) (k : Nat) : Prop :=
  ∃ pos₀ : Fin k → Fin n, ∀ s : Fin n, G.ZombiesWinFrom k pos₀ s

def addPendant (G : FinGraph n) (v : Fin n) : FinGraph (n + 1) where
  adj x y :=
    if hx : x.val < n then
      if hy : y.val < n then G.adj ⟨x.val, hx⟩ ⟨y.val, hy⟩
      else x.val == v.val
    else
      if hy : y.val < n then y.val == v.val
      else false
  symm x y := by
    by_cases hx : x.val < n <;> by_cases hy : y.val < n
    · simp only [hx, hy, ↓reduceDIte]; exact G.symm _ _
    · simp only [hx, hy, ↓reduceDIte]
    · simp only [hx, hy, ↓reduceDIte]
    · simp only [hx, hy, ↓reduceDIte]
  irrefl x := by
    by_cases hx : x.val < n
    · simp only [hx, ↓reduceDIte]; exact G.irrefl _
    · simp only [hx, ↓reduceDIte]
end FinGraph

end ZombiePendant

namespace ZombiePendant

namespace FinGraph

variable {n : Nat}

theorem zombiesWin_addPendant (G : FinGraph n) (hC : G.Connected) (v : Fin n) (k : Nat)
    (hW : G.ZombiesWin k) : (G.addPendant v).ZombiesWin k := by sorry

theorem zombiesWin_one_iff_addPendant (G : FinGraph n) (hC : G.Connected) (v : Fin n) :
    (G.addPendant v).ZombiesWin 1 ↔ G.ZombiesWin 1 := by sorry

end FinGraph

namespace Counterexample

open FinGraph

theorem bartier_et_al_question_4_1_disproved :
    ∃ (n : Nat) (G : FinGraph n) (v : Fin n),
      G.Connected ∧
      (¬ G.ZombiesWin 2 ∧ G.ZombiesWin 3) ∧
      (¬ (G.addPendant v).ZombiesWin 1 ∧ (G.addPendant v).ZombiesWin 2) := by sorry

end Counterexample

end ZombiePendant
