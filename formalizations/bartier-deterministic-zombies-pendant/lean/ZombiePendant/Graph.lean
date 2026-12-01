/-!
# Finite Simple Graphs, Graph Distance, and Deterministic Zombies & Survivors

Pure Lean 4 (zero Mathlib) formalization of:
1. Finite simple graphs `FinGraph n`.
2. Walks, reachability, connectedness, and exact shortest-path distance `dist`.
3. The deterministic Zombies and Survivors game (Fitzpatrick–Howell–Messinger–Pike 2016;
   Bartier–Bénéteau–Bonamy–La–Narboni 2021).
4. General invariant-based evasion criterion for proving `¬ ZombiesWin G k`.
-/

namespace ZombiePendant

/-- A finite simple undirected graph on vertex set `Fin n`. -/
structure FinGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  irrefl : ∀ u, adj u u = false

namespace FinGraph

variable {n : Nat}

/-- Existence of a walk of exact length `d` from `u` to `v` in `G`. -/
def HasWalk (G : FinGraph n) : Nat → Fin n → Fin n → Prop
  | 0, u, v => u = v
  | d + 1, u, v => ∃ w : Fin n, G.adj u w = true ∧ G.HasWalk d w v

theorem hasWalk_zero (G : FinGraph n) (u : Fin n) : G.HasWalk 0 u u := rfl

theorem hasWalk_one (G : FinGraph n) {u v : Fin n} (h : G.adj u v = true) :
    G.HasWalk 1 u v :=
  ⟨v, h, rfl⟩

theorem hasWalk_trans (G : FinGraph n) :
    ∀ {d₁ d₂ : Nat} {u v w : Fin n},
      G.HasWalk d₁ u v → G.HasWalk d₂ v w → G.HasWalk (d₁ + d₂) u w
  | 0, _, _, _, _, rfl, h2 => by simpa using h2
  | d₁ + 1, d₂, u, v, w, ⟨x, hux, hx⟩, h2 => by
    have ih := G.hasWalk_trans hx h2
    rw [Nat.succ_add]
    exact ⟨x, hux, ih⟩

theorem hasWalk_symm (G : FinGraph n) :
    ∀ {d : Nat} {u v : Fin n}, G.HasWalk d u v → G.HasWalk d v u
  | 0, _, _, rfl => rfl
  | d + 1, u, v, ⟨w, huw, hwv⟩ => by
    have hvw : G.HasWalk d v w := G.hasWalk_symm hwv
    have hwu : G.HasWalk 1 w u := G.hasWalk_one (by rw [G.symm]; exact huw)
    exact G.hasWalk_trans hvw hwu

/-- Decidable check for whether a walk of length `d` exists from `u` to `v`. -/
def hasWalkBool (G : FinGraph n) : Nat → Fin n → Fin n → Bool
  | 0, u, v => u == v
  | d + 1, u, v =>
    (List.finRange n).any (fun w => G.adj u w && G.hasWalkBool d w v)

theorem hasWalkBool_iff (G : FinGraph n) :
    ∀ (d : Nat) (u v : Fin n), G.hasWalkBool d u v = true ↔ G.HasWalk d u v
  | 0, u, v => by
    simp [hasWalkBool, HasWalk]
  | d + 1, u, v => by
    simp only [hasWalkBool, List.any_eq_true, Bool.and_eq_true, List.mem_finRange, true_and]
    constructor
    · rintro ⟨w, huw, hdw⟩
      exact ⟨w, huw, (G.hasWalkBool_iff d w v).mp hdw⟩
    · rintro ⟨w, huw, hdw⟩
      exact ⟨w, huw, (G.hasWalkBool_iff d w v).mpr hdw⟩

/-- A finite graph is connected if every pair of vertices is joined by a walk of length `< n`. -/
def Connected (G : FinGraph n) : Prop :=
  ∀ u v : Fin n, ∃ d : Nat, d < n ∧ G.HasWalk d u v

/-- Helper: smallest `d` in `[k, k+fuel)` with `hasWalkBool d u v = true`, else `n`. -/
def distAux (G : FinGraph n) (u v : Fin n) : Nat → Nat → Nat
  | _, 0 => n
  | k, fuel + 1 =>
    if G.hasWalkBool k u v then k else G.distAux u v (k + 1) fuel

/-- Exact shortest-path distance in `G` (returning `n` if unreachable within `< n` steps). -/
def dist (G : FinGraph n) (u v : Fin n) : Nat :=
  G.distAux u v 0 n

private theorem distAux_spec (G : FinGraph n) (u v : Fin n) :
    ∀ (fuel k : Nat), k + fuel = n →
      (G.distAux u v k fuel < n →
        G.HasWalk (G.distAux u v k fuel) u v ∧
        ∀ d, k ≤ d → d < G.distAux u v k fuel → ¬ G.HasWalk d u v) ∧
      (G.distAux u v k fuel = n →
        ∀ d, k ≤ d → d < n → ¬ G.HasWalk d u v) ∧
      (G.distAux u v k fuel ≤ n)
  | 0, k, hkf => by
    refine ⟨fun h => absurd h (Nat.lt_irrefl n), fun _ d hkd hdn => ?_, Nat.le_refl n⟩
    omega
  | fuel + 1, k, hkf => by
    unfold distAux
    cases h : G.hasWalkBool k u v
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hnotk : ¬ G.HasWalk k u v := by
        intro hw
        have := (G.hasWalkBool_iff k u v).mpr hw
        rw [h] at this; cases this
      have ih := G.distAux_spec u v fuel (k + 1) (by omega)
      refine ⟨fun hlt => ?_, fun heq d hkd hdn => ?_, ih.2.2⟩
      · refine ⟨(ih.1 hlt).1, fun d hkd hdlt => ?_⟩
        by_cases hdk : d = k
        · subst hdk; exact hnotk
        · exact (ih.1 hlt).2 d (by omega) hdlt
      · by_cases hdk : d = k
        · subst hdk; exact hnotk
        · exact ih.2.1 heq d (by omega) hdn
    · simp only [↓reduceIte]
      have hwk : G.HasWalk k u v := (G.hasWalkBool_iff k u v).mp h
      have hkn : k < n := by omega
      refine ⟨fun _ => ⟨hwk, fun d hkd hdlt => by omega⟩, fun heq => by omega, Nat.le_of_lt hkn⟩

theorem dist_le (G : FinGraph n) (u v : Fin n) : G.dist u v ≤ n :=
  (G.distAux_spec u v n 0 (Nat.zero_add n)).2.2

theorem dist_lt_of_connected (G : FinGraph n) (hC : G.Connected) (u v : Fin n) :
    G.dist u v < n := by
  have hle := G.dist_le u v
  cases Nat.lt_or_eq_of_le hle with
  | inl hlt => exact hlt
  | inr heq =>
    obtain ⟨d, hdn, hw⟩ := hC u v
    exact absurd hw ((G.distAux_spec u v n 0 (Nat.zero_add n)).2.1 heq d (Nat.zero_le d) hdn)

theorem hasWalk_dist (G : FinGraph n) (hC : G.Connected) (u v : Fin n) :
    G.HasWalk (G.dist u v) u v :=
  ((G.distAux_spec u v n 0 (Nat.zero_add n)).1 (G.dist_lt_of_connected hC u v)).1

theorem dist_le_of_hasWalk (G : FinGraph n) {d : Nat} {u v : Fin n}
    (hw : G.HasWalk d u v) : G.dist u v ≤ d := by
  unfold dist
  by_cases hdn : d < n
  · cases Nat.lt_or_eq_of_le (G.distAux_spec u v n 0 (Nat.zero_add n)).2.2 with
    | inl hlt =>
      by_cases hle : G.distAux u v 0 n ≤ d
      · exact hle
      · exfalso
        exact ((G.distAux_spec u v n 0 (Nat.zero_add n)).1 hlt).2 d (Nat.zero_le d) (by omega) hw
    | inr heq =>
      exfalso
      exact (G.distAux_spec u v n 0 (Nat.zero_add n)).2.1 heq d (Nat.zero_le d) hdn hw
  · have := (G.distAux_spec u v n 0 (Nat.zero_add n)).2.2
    omega

theorem dist_self (G : FinGraph n) (u : Fin n) : G.dist u u = 0 :=
  Nat.eq_zero_of_le_zero (G.dist_le_of_hasWalk (G.hasWalk_zero u))

theorem eq_of_dist_zero (G : FinGraph n) (hC : G.Connected) {u v : Fin n}
    (h : G.dist u v = 0) : u = v := by
  have hw := G.hasWalk_dist hC u v
  rw [h] at hw
  exact hw

theorem dist_pos_of_ne (G : FinGraph n) (hC : G.Connected) {u v : Fin n}
    (h : u ≠ v) : 0 < G.dist u v := by
  cases hd : G.dist u v with
  | zero => exact absurd (G.eq_of_dist_zero hC hd) h
  | succ _ => exact Nat.succ_pos _

theorem dist_symm (G : FinGraph n) (hC : G.Connected) (u v : Fin n) :
    G.dist u v = G.dist v u :=
  Nat.le_antisymm
    (G.dist_le_of_hasWalk (G.hasWalk_symm (G.hasWalk_dist hC v u)))
    (G.dist_le_of_hasWalk (G.hasWalk_symm (G.hasWalk_dist hC u v)))

theorem dist_triangle (G : FinGraph n) (hC : G.Connected) (u v w : Fin n) :
    G.dist u w ≤ G.dist u v + G.dist v w :=
  G.dist_le_of_hasWalk (G.hasWalk_trans (G.hasWalk_dist hC u v) (G.hasWalk_dist hC v w))

theorem dist_eq_one_of_adj (G : FinGraph n) (hC : G.Connected) {u v : Fin n}
    (hadj : G.adj u v = true) : G.dist u v = 1 := by
  have hle : G.dist u v ≤ 1 := G.dist_le_of_hasWalk (G.hasWalk_one hadj)
  have hne : u ≠ v := by
    intro heq; subst heq; rw [G.irrefl] at hadj; cases hadj
  have hpos := G.dist_pos_of_ne hC hne
  omega

/-- Every non-equal pair in a connected graph admits a geodesic neighbor step. -/
theorem exists_geodesic_step (G : FinGraph n) (hC : G.Connected) {u s : Fin n}
    (hne : u ≠ s) :
    ∃ v : Fin n, G.adj u v = true ∧ G.dist v s + 1 = G.dist u s := by
  have hpos := G.dist_pos_of_ne hC hne
  have hw := G.hasWalk_dist hC u s
  cases hd : G.dist u s with
  | zero => omega
  | succ d =>
    rw [hd] at hw
    obtain ⟨w, huw, hws⟩ := hw
    have hle : G.dist w s ≤ d := G.dist_le_of_hasWalk hws
    have htri : G.dist u s ≤ G.dist u w + G.dist w s := G.dist_triangle hC u w s
    have huw1 : G.dist u w = 1 := G.dist_eq_one_of_adj hC huw
    refine ⟨w, huw, by omega⟩

/-! ### Deterministic Zombies and Survivors Game -/

/-- Valid single-zombie geodesic move from `u` to `u'` toward survivor at `s`. -/
def IsGeodesicStep (G : FinGraph n) (u u' s : Fin n) : Prop :=
  if u = s then u' = s else G.adj u u' = true ∧ G.dist u' s + 1 = G.dist u s

theorem exists_isGeodesicStep (G : FinGraph n) (hC : G.Connected) (u s : Fin n) :
    ∃ u' : Fin n, G.IsGeodesicStep u u' s := by
  by_cases h : u = s
  · exact ⟨s, by simp [IsGeodesicStep, h]⟩
  · obtain ⟨v, hadj, hdist⟩ := G.exists_geodesic_step hC h
    exact ⟨v, by simp [IsGeodesicStep, h, hadj, hdist]⟩

/-- Valid survivor move from `s` to `s'` (stay or move along an edge). -/
def IsSurvivorStep (G : FinGraph n) (s s' : Fin n) : Prop :=
  s' = s ∨ G.adj s s' = true

/--
Inductive definition of winning states for `k` deterministic zombies on `G`:
`ZombiesWinFrom G k pos s` holds iff, with zombies at `pos : Fin k → Fin n` and
survivor at `s : Fin n` (and zombies to move), the zombies can force capture
in finitely many rounds.
-/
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

/-- `k` deterministic zombies can capture the survivor on `G` (i.e., `z(G) ≤ k`). -/
def ZombiesWin (G : FinGraph n) (k : Nat) : Prop :=
  ∃ pos₀ : Fin k → Fin n, ∀ s : Fin n, G.ZombiesWinFrom k pos₀ s

/-- General invariant evasion criterion: if `Safe` is closed under all zombie moves
    (preserving non-capture and admitting a safe survivor reply) and every initial
    placement has a safe survivor start, then `k` zombies cannot win (`z(G) > k`). -/
theorem not_zombiesWin_of_invariant (G : FinGraph n) (k : Nat)
    (Safe : (Fin k → Fin n) → Fin n → Prop)
    (hInit : ∀ pos₀ : Fin k → Fin n, ∃ s : Fin n, Safe pos₀ s)
    (hStep : ∀ pos s, Safe pos s →
      (∀ i, pos i ≠ s) ∧
      ∀ pos', (∀ i, G.IsGeodesicStep (pos i) (pos' i) s) →
        (∀ i, pos' i ≠ s) ∧ ∃ s', G.IsSurvivorStep s s' ∧ Safe pos' s') :
    ¬ G.ZombiesWin k := by
  have hNoWin : ∀ pos s, G.ZombiesWinFrom k pos s → ¬ Safe pos s := by
    intro pos s hwin
    induction hwin with
    | captured hcap =>
      intro hsafe
      obtain ⟨i, hi⟩ := hcap
      exact (hStep _ _ hsafe).1 i hi
    | captureStep pos' hgeo hcap' =>
      intro hsafe
      obtain ⟨hnc', _, _, _⟩ := (hStep _ _ hsafe).2 pos' hgeo
      obtain ⟨i, hi⟩ := hcap'
      exact hnc' i hi
    | continueStep pos' hgeo _ ih =>
      intro hsafe
      obtain ⟨_, s', hss', hsafe'⟩ := (hStep _ _ hsafe).2 pos' hgeo
      exact ih s' hss' hsafe'
  rintro ⟨pos₀, hwin⟩
  obtain ⟨s₀, hsafe₀⟩ := hInit pos₀
  exact hNoWin pos₀ s₀ (hwin s₀) hsafe₀

end FinGraph
end ZombiePendant
