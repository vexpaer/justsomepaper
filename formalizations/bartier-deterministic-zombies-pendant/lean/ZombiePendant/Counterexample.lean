import ZombiePendant.Pendant

/-!
# Explicit 10-Vertex Single-Leaf Counterexample to Bartier et al. (2021) Question 4.1

We define the 10-vertex, 14-edge triangle-free connected graph
`G10 = C_10 + {(0,4), (1,8), (2,6), (2,9)}`
and its single-pendant-vertex extension `G11 = addPendant G10 2` (attaching leaf `10` to vertex `2`),
and prove:
- `G10.Connected` and `G10` is triangle-free,
- `G10.ZombiesWin 3` (1-round capture from the dominating set `{2, 4, 7}`),
- `¬ G10.ZombiesWin 2` (certified via the 258-state survivor evasion invariant),
- `G11.ZombiesWin 2` (explicit 3-round capture strategy starting from `(0, 10)`),
- `¬ G11.ZombiesWin 1` (by Theorem 2 + monotonicity).

Together, these establish `z(G10) = 3` and `z(G11) = 2`, refuting Question 4.1 of
Bartier–Bénéteau–Bonamy–La–Narboni (Discrete Applied Mathematics 301, 2021, 65–68;
arXiv:2008.03587).
-/

namespace ZombiePendant
namespace Counterexample

open FinGraph

/-- Adjacency bitmasks for `G10 = C_10 + {04, 18, 26, 29}`. -/
def adj10Mask : Fin 10 → Nat
  | ⟨0, _⟩ => 530
  | ⟨1, _⟩ => 261
  | ⟨2, _⟩ => 586
  | ⟨3, _⟩ => 20
  | ⟨4, _⟩ => 41
  | ⟨5, _⟩ => 80
  | ⟨6, _⟩ => 164
  | ⟨7, _⟩ => 320
  | ⟨8, _⟩ => 642
  | ⟨9, _⟩ => 261

def adj10 (u v : Fin 10) : Bool :=
  ((adj10Mask u >>> v.val) &&& 1) == 1

/-- The 10-vertex, 14-edge counterexample base graph `G10`. -/
def G10 : FinGraph 10 where
  adj := adj10
  symm := by decide
  irrefl := by decide

/-- Attachment vertex `2` in `G10`. -/
def anchor2 : Fin 10 := ⟨2, by decide⟩

/-- The 11-vertex single-leaf extension `G11 = G10 + (2, 10)`. -/
def G11 : FinGraph 11 := G10.addPendant anchor2

/-- Exact all-pairs shortest-path distance table for `G10`. -/
def d10 : Fin 10 → Fin 10 → Nat

  | ⟨0, _⟩ => fun
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 1
    | ⟨2, _⟩ => 2
    | ⟨3, _⟩ => 2
    | ⟨4, _⟩ => 1
    | ⟨5, _⟩ => 2
    | ⟨6, _⟩ => 3
    | ⟨7, _⟩ => 3
    | ⟨8, _⟩ => 2
    | ⟨9, _⟩ => 1
  | ⟨1, _⟩ => fun
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => 1
    | ⟨3, _⟩ => 2
    | ⟨4, _⟩ => 2
    | ⟨5, _⟩ => 3
    | ⟨6, _⟩ => 2
    | ⟨7, _⟩ => 2
    | ⟨8, _⟩ => 1
    | ⟨9, _⟩ => 2
  | ⟨2, _⟩ => fun
    | ⟨0, _⟩ => 2
    | ⟨1, _⟩ => 1
    | ⟨2, _⟩ => 0
    | ⟨3, _⟩ => 1
    | ⟨4, _⟩ => 2
    | ⟨5, _⟩ => 2
    | ⟨6, _⟩ => 1
    | ⟨7, _⟩ => 2
    | ⟨8, _⟩ => 2
    | ⟨9, _⟩ => 1
  | ⟨3, _⟩ => fun
    | ⟨0, _⟩ => 2
    | ⟨1, _⟩ => 2
    | ⟨2, _⟩ => 1
    | ⟨3, _⟩ => 0
    | ⟨4, _⟩ => 1
    | ⟨5, _⟩ => 2
    | ⟨6, _⟩ => 2
    | ⟨7, _⟩ => 3
    | ⟨8, _⟩ => 3
    | ⟨9, _⟩ => 2
  | ⟨4, _⟩ => fun
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 2
    | ⟨2, _⟩ => 2
    | ⟨3, _⟩ => 1
    | ⟨4, _⟩ => 0
    | ⟨5, _⟩ => 1
    | ⟨6, _⟩ => 2
    | ⟨7, _⟩ => 3
    | ⟨8, _⟩ => 3
    | ⟨9, _⟩ => 2
  | ⟨5, _⟩ => fun
    | ⟨0, _⟩ => 2
    | ⟨1, _⟩ => 3
    | ⟨2, _⟩ => 2
    | ⟨3, _⟩ => 2
    | ⟨4, _⟩ => 1
    | ⟨5, _⟩ => 0
    | ⟨6, _⟩ => 1
    | ⟨7, _⟩ => 2
    | ⟨8, _⟩ => 3
    | ⟨9, _⟩ => 3
  | ⟨6, _⟩ => fun
    | ⟨0, _⟩ => 3
    | ⟨1, _⟩ => 2
    | ⟨2, _⟩ => 1
    | ⟨3, _⟩ => 2
    | ⟨4, _⟩ => 2
    | ⟨5, _⟩ => 1
    | ⟨6, _⟩ => 0
    | ⟨7, _⟩ => 1
    | ⟨8, _⟩ => 2
    | ⟨9, _⟩ => 2
  | ⟨7, _⟩ => fun
    | ⟨0, _⟩ => 3
    | ⟨1, _⟩ => 2
    | ⟨2, _⟩ => 2
    | ⟨3, _⟩ => 3
    | ⟨4, _⟩ => 3
    | ⟨5, _⟩ => 2
    | ⟨6, _⟩ => 1
    | ⟨7, _⟩ => 0
    | ⟨8, _⟩ => 1
    | ⟨9, _⟩ => 2
  | ⟨8, _⟩ => fun
    | ⟨0, _⟩ => 2
    | ⟨1, _⟩ => 1
    | ⟨2, _⟩ => 2
    | ⟨3, _⟩ => 3
    | ⟨4, _⟩ => 3
    | ⟨5, _⟩ => 3
    | ⟨6, _⟩ => 2
    | ⟨7, _⟩ => 1
    | ⟨8, _⟩ => 0
    | ⟨9, _⟩ => 1
  | ⟨9, _⟩ => fun
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 2
    | ⟨2, _⟩ => 1
    | ⟨3, _⟩ => 2
    | ⟨4, _⟩ => 2
    | ⟨5, _⟩ => 3
    | ⟨6, _⟩ => 2
    | ⟨7, _⟩ => 2
    | ⟨8, _⟩ => 1
    | ⟨9, _⟩ => 0

/-- Neighbor lists of `G10` for fast kernel verification. -/
def nbrs10 : Fin 10 → List (Fin 10)

  | ⟨0, _⟩ => [⟨1, by decide⟩, ⟨4, by decide⟩, ⟨9, by decide⟩]
  | ⟨1, _⟩ => [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨8, by decide⟩]
  | ⟨2, _⟩ => [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨6, by decide⟩, ⟨9, by decide⟩]
  | ⟨3, _⟩ => [⟨2, by decide⟩, ⟨4, by decide⟩]
  | ⟨4, _⟩ => [⟨0, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩]
  | ⟨5, _⟩ => [⟨4, by decide⟩, ⟨6, by decide⟩]
  | ⟨6, _⟩ => [⟨2, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩]
  | ⟨7, _⟩ => [⟨6, by decide⟩, ⟨8, by decide⟩]
  | ⟨8, _⟩ => [⟨1, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩]
  | ⟨9, _⟩ => [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨8, by decide⟩]

private theorem mem_nbrs10_iff (u v : Fin 10) : v ∈ nbrs10 u ↔ G10.adj u v = true := by
  decide +revert

private theorem d10_self (u : Fin 10) : d10 u u = 0 := by decide +revert

private theorem d10_zero_iff (u v : Fin 10) : d10 u v = 0 → u = v := by decide +revert

private theorem d10_lt_10 (u v : Fin 10) : d10 u v < 10 := by decide +revert

private theorem d10_adj_step (u w v : Fin 10) :
    G10.adj u w = true → d10 u v ≤ d10 w v + 1 := by decide +revert

private theorem d10_exists_step (u v : Fin 10) :
    0 < d10 u v → ∃ w : Fin 10, G10.adj u w = true ∧ d10 w v + 1 = d10 u v := by decide +revert

private theorem hasWalk_d10 : ∀ (k : Nat) (u v : Fin 10), d10 u v = k → G10.HasWalk k u v
  | 0, u, v, h => d10_zero_iff u v h
  | k + 1, u, v, h => by
    obtain ⟨w, huw, hwv⟩ := d10_exists_step u v (by omega)
    exact ⟨w, huw, hasWalk_d10 k w v (by omega)⟩

private theorem d10_le_of_hasWalk : ∀ {d : Nat} {u v : Fin 10}, G10.HasWalk d u v → d10 u v ≤ d
  | 0, u, _, rfl => by rw [d10_self]; exact Nat.le_refl 0
  | d + 1, u, v, ⟨w, huw, hwv⟩ => by
    have h1 := d10_adj_step u w v huw
    have h2 := d10_le_of_hasWalk hwv
    omega

/-- `G10` is connected. -/
theorem connected_G10 : G10.Connected := fun u v =>
  ⟨d10 u v, d10_lt_10 u v, hasWalk_d10 (d10 u v) u v rfl⟩

/-- `G11` is connected. -/
theorem connected_G11 : G11.Connected :=
  G10.connected_addPendant connected_G10 anchor2

/-- `G10` is triangle-free (girth 4). -/
theorem triangle_free_G10 :
    ∀ a b c : Fin 10, ¬ (G10.adj a b = true ∧ G10.adj b c = true ∧ G10.adj a c = true) := by
  decide

/-- The lookup table `d10` equals the exact graph distance `G10.dist`. -/
theorem dist_G10_eq (u v : Fin 10) : G10.dist u v = d10 u v :=
  Nat.le_antisymm
    (G10.dist_le_of_hasWalk (hasWalk_d10 (d10 u v) u v rfl))
    (d10_le_of_hasWalk (G10.hasWalk_dist connected_G10 u v))

/-! ### Part 1: `z(G10) ≤ 3` via the Dominating Set `{2, 4, 7}` -/

private def domPos : Fin 3 → Fin 10
  | ⟨0, _⟩ => ⟨2, by decide⟩
  | ⟨1, _⟩ => ⟨4, by decide⟩
  | ⟨2, _⟩ => ⟨7, by decide⟩

private theorem domPos_dominates (s : Fin 10) :
    (∃ i : Fin 3, domPos i = s) ∨ (∃ i : Fin 3, G10.adj (domPos i) s = true) := by
  decide +revert

/-- Three zombies capture the survivor on `G10` in at most 1 round (from `{2, 4, 7}`). -/
theorem z10_le_three : G10.ZombiesWin 3 := by
  refine ⟨domPos, fun s => ?_⟩
  rcases domPos_dominates s with hcap | ⟨i₀, hadj⟩
  · exact ZombiesWinFrom.captured hcap
  · have hmove : ∀ j : Fin 3, ∃ y : Fin 10, G10.IsGeodesicStep (domPos j) y s :=
      fun j => G10.exists_isGeodesicStep connected_G10 (domPos j) s
    let pos' : Fin 3 → Fin 10 := fun j => if j = i₀ then s else Classical.choose (hmove j)
    refine ZombiesWinFrom.captureStep pos' (fun j => ?_) ⟨i₀, by simp [pos']⟩
    by_cases hj : j = i₀
    · subst hj
      simp only [pos', ↓reduceIte, IsGeodesicStep]
      have hne : domPos j ≠ s := by
        intro heq; rw [heq, G10.irrefl] at hadj; cases hadj
      rw [ite_eq_right hne]
      refine ⟨hadj, ?_⟩
      rw [G10.dist_self, G10.dist_eq_one_of_adj connected_G10 hadj]
    · simp only [pos', hj, ↓reduceIte]
      exact Classical.choose_spec (hmove j)

/-! ### Part 2: `z(G10) ≥ 3` (`¬ G10.ZombiesWin 2`) via 258-State Evasion Invariant -/

/-- Bitmask of survivor-safe vertices `s` for each zombie pair `(z1, z2)` in `G10`. -/
def safe10Mask : Fin 10 → Fin 10 → Nat

  | ⟨0, _⟩ => fun
    | ⟨0, _⟩ => 492
    | ⟨1, _⟩ => 128
    | ⟨2, _⟩ => 256
    | ⟨3, _⟩ => 32
    | ⟨4, _⟩ => 260
    | ⟨5, _⟩ => 268
    | ⟨6, _⟩ => 256
    | ⟨7, _⟩ => 4
    | ⟨8, _⟩ => 4
    | ⟨9, _⟩ => 128
  | ⟨1, _⟩ => fun
    | ⟨0, _⟩ => 128
    | ⟨1, _⟩ => 728
    | ⟨2, _⟩ => 16
    | ⟨3, _⟩ => 576
    | ⟨4, _⟩ => 576
    | ⟨5, _⟩ => 512
    | ⟨6, _⟩ => 536
    | ⟨7, _⟩ => 520
    | ⟨8, _⟩ => 72
    | ⟨9, _⟩ => 216
  | ⟨2, _⟩ => fun
    | ⟨0, _⟩ => 256
    | ⟨1, _⟩ => 16
    | ⟨2, _⟩ => 433
    | ⟨3, _⟩ => 129
    | ⟨4, _⟩ => 384
    | ⟨5, _⟩ => 385
    | ⟨6, _⟩ => 273
    | ⟨7, _⟩ => 32
    | ⟨8, _⟩ => 1
    | ⟨9, _⟩ => 16
  | ⟨3, _⟩ => fun
    | ⟨0, _⟩ => 32
    | ⟨1, _⟩ => 576
    | ⟨2, _⟩ => 129
    | ⟨3, _⟩ => 995
    | ⟨4, _⟩ => 962
    | ⟨5, _⟩ => 899
    | ⟨6, _⟩ => 514
    | ⟨7, _⟩ => 514
    | ⟨8, _⟩ => 65
    | ⟨9, _⟩ => 66
  | ⟨4, _⟩ => fun
    | ⟨0, _⟩ => 260
    | ⟨1, _⟩ => 576
    | ⟨2, _⟩ => 384
    | ⟨3, _⟩ => 962
    | ⟨4, _⟩ => 966
    | ⟨5, _⟩ => 902
    | ⟨6, _⟩ => 514
    | ⟨7, _⟩ => 518
    | ⟨8, _⟩ => 68
    | ⟨9, _⟩ => 66
  | ⟨5, _⟩ => fun
    | ⟨0, _⟩ => 268
    | ⟨1, _⟩ => 512
    | ⟨2, _⟩ => 385
    | ⟨3, _⟩ => 899
    | ⟨4, _⟩ => 902
    | ⟨5, _⟩ => 911
    | ⟨6, _⟩ => 770
    | ⟨7, _⟩ => 518
    | ⟨8, _⟩ => 5
    | ⟨9, _⟩ => 2
  | ⟨6, _⟩ => fun
    | ⟨0, _⟩ => 256
    | ⟨1, _⟩ => 536
    | ⟨2, _⟩ => 273
    | ⟨3, _⟩ => 514
    | ⟨4, _⟩ => 514
    | ⟨5, _⟩ => 770
    | ⟨6, _⟩ => 795
    | ⟨7, _⟩ => 523
    | ⟨8, _⟩ => 9
    | ⟨9, _⟩ => 26
  | ⟨7, _⟩ => fun
    | ⟨0, _⟩ => 4
    | ⟨1, _⟩ => 520
    | ⟨2, _⟩ => 32
    | ⟨3, _⟩ => 514
    | ⟨4, _⟩ => 518
    | ⟨5, _⟩ => 518
    | ⟨6, _⟩ => 523
    | ⟨7, _⟩ => 575
    | ⟨8, _⟩ => 28
    | ⟨9, _⟩ => 10
  | ⟨8, _⟩ => fun
    | ⟨0, _⟩ => 4
    | ⟨1, _⟩ => 72
    | ⟨2, _⟩ => 1
    | ⟨3, _⟩ => 65
    | ⟨4, _⟩ => 68
    | ⟨5, _⟩ => 5
    | ⟨6, _⟩ => 9
    | ⟨7, _⟩ => 28
    | ⟨8, _⟩ => 125
    | ⟨9, _⟩ => 72
  | ⟨9, _⟩ => fun
    | ⟨0, _⟩ => 128
    | ⟨1, _⟩ => 216
    | ⟨2, _⟩ => 16
    | ⟨3, _⟩ => 66
    | ⟨4, _⟩ => 66
    | ⟨5, _⟩ => 2
    | ⟨6, _⟩ => 26
    | ⟨7, _⟩ => 10
    | ⟨8, _⟩ => 72
    | ⟨9, _⟩ => 218

def safe10 (z1 z2 s : Fin 10) : Bool :=
  ((safe10Mask z1 z2 >>> s.val) &&& 1) == 1

def geo10Bool (u u' s : Fin 10) : Bool :=
  if u == s then u' == s else G10.adj u u' && (d10 u' s + 1 == d10 u s)

def surv10Bool (s s' : Fin 10) : Bool :=
  (s' == s) || G10.adj s s'

private theorem safe10_init :
    ∀ z1 z2 : Fin 10, (List.finRange 10).any (fun s => safe10 z1 z2 s) = true := by
  decide

private theorem safe10_noncap :
    ∀ z1 z2 s : Fin 10, safe10 z1 z2 s = true → (z1 != s) && (z2 != s) = true := by
  decide

private theorem safe10_closed_aux :
    (List.finRange 10).all (fun z1 =>
      (List.finRange 10).all (fun z2 =>
        (List.finRange 10).all (fun s =>
          !(safe10 z1 z2 s) ||
          ((nbrs10 z1).all (fun nz1 =>
            !(geo10Bool z1 nz1 s) ||
            (nbrs10 z2).all (fun nz2 =>
              !(geo10Bool z2 nz2 s) ||
              ((nz1 != s) && (nz2 != s) &&
                (s :: nbrs10 s).any (fun s' => safe10 nz1 nz2 s')))))))) = true := by
  decide

private theorem geo10_of_isGeodesicStep {u u' s : Fin 10}
    (h : G10.IsGeodesicStep u u' s) : geo10Bool u u' s = true := by
  by_cases hus : u = s
  · subst hus
    simp only [IsGeodesicStep, ↓reduceIte] at h
    simp [geo10Bool, h]
  · simp only [IsGeodesicStep, hus, ↓reduceIte] at h
    have hne : (u == s) = false := beq_false_of_ne hus
    simp only [geo10Bool, hne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq]
    rw [← dist_G10_eq u' s, ← dist_G10_eq u s]
    exact h

/-- Two deterministic zombies cannot capture the survivor on `G10` (`z(G10) ≥ 3`). -/
theorem z10_gt_two : ¬ G10.ZombiesWin 2 := by
  apply G10.not_zombiesWin_of_invariant 2
    (fun pos s => safe10 (pos ⟨0, by decide⟩) (pos ⟨1, by decide⟩) s = true)
  · intro pos₀
    have h := safe10_init (pos₀ ⟨0, by decide⟩) (pos₀ ⟨1, by decide⟩)
    rw [List.any_eq_true] at h
    obtain ⟨s, _, hs⟩ := h
    exact ⟨s, hs⟩
  · intro pos s hsafe
    have hnc := safe10_noncap _ _ _ hsafe
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hnc
    have hne0 : pos ⟨0, by decide⟩ ≠ s := hnc.1
    have hne1 : pos ⟨1, by decide⟩ ≠ s := hnc.2
    refine ⟨fun i => ?_, fun pos' hgeo => ?_⟩
    · match i with
      | ⟨0, _⟩ => exact hne0
      | ⟨1, _⟩ => exact hne1
    · have h0 : geo10Bool (pos ⟨0, by decide⟩) (pos' ⟨0, by decide⟩) s = true :=
        geo10_of_isGeodesicStep (hgeo ⟨0, by decide⟩)
      have h1 : geo10Bool (pos ⟨1, by decide⟩) (pos' ⟨1, by decide⟩) s = true :=
        geo10_of_isGeodesicStep (hgeo ⟨1, by decide⟩)
      have hmem0 : pos' ⟨0, by decide⟩ ∈ nbrs10 (pos ⟨0, by decide⟩) := by
        rw [mem_nbrs10_iff]
        have hg0 := hgeo ⟨0, by decide⟩
        simp only [IsGeodesicStep, hne0, ↓reduceIte] at hg0
        exact hg0.1
      have hmem1 : pos' ⟨1, by decide⟩ ∈ nbrs10 (pos ⟨1, by decide⟩) := by
        rw [mem_nbrs10_iff]
        have hg1 := hgeo ⟨1, by decide⟩
        simp only [IsGeodesicStep, hne1, ↓reduceIte] at hg1
        exact hg1.1
      have hcl := safe10_closed_aux
      simp only [List.all_eq_true, List.mem_finRange, forall_const, Bool.or_eq_true,
        Bool.not_eq_true', Bool.and_eq_true, bne_iff_ne, List.any_eq_true] at hcl
      have hsub := hcl (pos ⟨0, by decide⟩) (pos ⟨1, by decide⟩) s
      rcases hsub with hfalse | hsub1
      · rw [hsafe] at hfalse; cases hfalse
      · rcases hsub1 (pos' ⟨0, by decide⟩) hmem0 with hfalse | hsub2
        · rw [h0] at hfalse; cases hfalse
        · rcases hsub2 (pos' ⟨1, by decide⟩) hmem1 with hfalse | ⟨⟨hne0', hne1'⟩, ⟨s', hs'mem, hs'safe⟩⟩
          · rw [h1] at hfalse; cases hfalse
          · refine ⟨fun i => ?_, s', ?_, hs'safe⟩
            · match i with
              | ⟨0, _⟩ => exact hne0'
              | ⟨1, _⟩ => exact hne1'
            · simp only [List.mem_cons] at hs'mem
              rcases hs'mem with rfl | hnbr
              · exact Or.inl rfl
              · exact Or.inr ((mem_nbrs10_iff s s').mp hnbr)

/-! ### Part 3: `z(G11) ≤ 2` via Explicit 3-Round Capture Tree from `(0, 10)` -/

/-- Exact distance function for `G11` via `d10`. -/
def d11 (x y : Fin 11) : Nat :=
  if hx : x.val < 10 then
    if hy : y.val < 10 then d10 ⟨x.val, hx⟩ ⟨y.val, hy⟩
    else d10 ⟨x.val, hx⟩ anchor2 + 1
  else
    if hy : y.val < 10 then d10 anchor2 ⟨y.val, hy⟩ + 1
    else 0

theorem dist_G11_eq (x y : Fin 11) : G11.dist x y = d11 x y := by
  have h10 : ¬ (10 : Fin 11).val < 10 := by decide
  rcases fin_succ_cases x with ⟨u, rfl⟩ | rfl <;> rcases fin_succ_cases y with ⟨w, rfl⟩ | rfl
  · rw [G11, G10.dist_addPendant_castSucc connected_G10, dist_G10_eq]
    simp [d11, u.isLt, w.isLt]
  · rw [G11, G10.dist_addPendant_last_right connected_G10, dist_G10_eq]
    simp [d11, u.isLt, h10]
  · rw [G11, G10.dist_addPendant_last_left connected_G10, dist_G10_eq]
    simp [d11, w.isLt, h10]
  · rw [G11, (G10.addPendant anchor2).dist_self]
    simp [d11, h10]

/-- Helper constructors for `Fin 2 → Fin 11`. -/
def pair11 (a b : Fin 11) : Fin 2 → Fin 11
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b

private theorem geo11_check (u u' s : Fin 11)
    (h : (if u == s then u' == s else G11.adj u u' && (d11 u' s + 1 == d11 u s)) = true) :
    G11.IsGeodesicStep u u' s := by
  by_cases hus : u = s
  · subst hus
    simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq] at h
    simp [IsGeodesicStep, h]
  · have hne : (u == s) = false := beq_false_of_ne hus
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
    simp only [IsGeodesicStep, hus, ↓reduceIte, dist_G11_eq]
    exact h

private theorem win11_cap0 (a b : Fin 11) : G11.ZombiesWinFrom 2 (pair11 a b) a :=
  ZombiesWinFrom.captured ⟨⟨0, by decide⟩, rfl⟩

private theorem win11_cap1 (a b : Fin 11) : G11.ZombiesWinFrom 2 (pair11 a b) b :=
  ZombiesWinFrom.captured ⟨⟨1, by decide⟩, rfl⟩

private theorem win11_1step (a b s a' b' : Fin 11)
    (h1 : (if a == s then a' == s else G11.adj a a' && (d11 a' s + 1 == d11 a s)) = true)
    (h2 : (if b == s then b' == s else G11.adj b b' && (d11 b' s + 1 == d11 b s)) = true)
    (hcap : a' = s ∨ b' = s) :
    G11.ZombiesWinFrom 2 (pair11 a b) s := by
  refine ZombiesWinFrom.captureStep (pair11 a' b') (fun i => ?_) ?_
  · match i with
    | ⟨0, _⟩ => exact geo11_check a a' s h1
    | ⟨1, _⟩ => exact geo11_check b b' s h2
  · cases hcap with
    | inl h => exact ⟨⟨0, by decide⟩, h⟩
    | inr h => exact ⟨⟨1, by decide⟩, h⟩

private theorem win11_cont (a b s a' b' : Fin 11)
    (h1 : (if a == s then a' == s else G11.adj a a' && (d11 a' s + 1 == d11 a s)) = true)
    (h2 : (if b == s then b' == s else G11.adj b b' && (d11 b' s + 1 == d11 b s)) = true)
    (hnext : ∀ s' : Fin 11, G11.IsSurvivorStep s s' → G11.ZombiesWinFrom 2 (pair11 a' b') s') :
    G11.ZombiesWinFrom 2 (pair11 a b) s := by
  refine ZombiesWinFrom.continueStep (pair11 a' b') (fun i => ?_) hnext
  match i with
  | ⟨0, _⟩ => exact geo11_check a a' s h1
  | ⟨1, _⟩ => exact geo11_check b b' s h2

private def v0 : Fin 11 := ⟨0, by decide⟩
private def v1 : Fin 11 := ⟨1, by decide⟩
private def v2 : Fin 11 := ⟨2, by decide⟩
private def v3 : Fin 11 := ⟨3, by decide⟩
private def v4 : Fin 11 := ⟨4, by decide⟩
private def v5 : Fin 11 := ⟨5, by decide⟩
private def v6 : Fin 11 := ⟨6, by decide⟩
private def v7 : Fin 11 := ⟨7, by decide⟩
private def v8 : Fin 11 := ⟨8, by decide⟩
private def v9 : Fin 11 := ⟨9, by decide⟩
private def v10 : Fin 11 := ⟨10, by decide⟩

private theorem surv_in_list (s s' : Fin 11) (L : List (Fin 11))
    (hL : ∀ x : Fin 11, (x == s || G11.adj s x) = true → x ∈ L)
    (hs : G11.IsSurvivorStep s s') : s' ∈ L := by
  apply hL s'
  cases hs with
  | inl h => subst h; simp
  | inr h => simp [h]

private theorem win_from_4_2_at_3 : G11.ZombiesWinFrom 2 (pair11 v4 v2) v3 :=
  win11_1step v4 v2 v3 v3 v3 (by decide) (by decide) (Or.inl rfl)

private theorem win_from_4_2_at_5 : G11.ZombiesWinFrom 2 (pair11 v4 v2) v5 :=
  win11_1step v4 v2 v5 v5 v6 (by decide) (by decide) (Or.inl rfl)

private theorem win_from_4_2_at_6 : G11.ZombiesWinFrom 2 (pair11 v4 v2) v6 :=
  win11_1step v4 v2 v6 v5 v6 (by decide) (by decide) (Or.inr rfl)

private theorem win_from_0_6_at_4 : G11.ZombiesWinFrom 2 (pair11 v0 v6) v4 :=
  win11_1step v0 v6 v4 v4 v5 (by decide) (by decide) (Or.inl rfl)

private theorem win_from_0_6_at_5 : G11.ZombiesWinFrom 2 (pair11 v0 v6) v5 :=
  win11_1step v0 v6 v5 v4 v5 (by decide) (by decide) (Or.inr rfl)

private theorem win_from_8_6_at_7 : G11.ZombiesWinFrom 2 (pair11 v8 v6) v7 :=
  win11_1step v8 v6 v7 v7 v7 (by decide) (by decide) (Or.inl rfl)

private theorem win_from_1_2_at_5 : G11.ZombiesWinFrom 2 (pair11 v1 v2) v5 := by
  refine win11_cont v1 v2 v5 v0 v6 (by decide) (by decide) (fun s' hs' => ?_)
  have hmem := surv_in_list v5 s' [v4, v5, v6] (by decide) hs'
  rcases List.mem_cons.mp hmem with rfl | hmem
  · exact win_from_0_6_at_4
  · rcases List.mem_cons.mp hmem with rfl | hmem
    · exact win_from_0_6_at_5
    · rcases List.mem_cons.mp hmem with rfl | hmem
      · exact win11_cap1 v0 v6
      · cases hmem

private theorem win_from_1_2_at_6 : G11.ZombiesWinFrom 2 (pair11 v1 v2) v6 :=
  win11_1step v1 v2 v6 v2 v6 (by decide) (by decide) (Or.inr rfl)

private theorem win_from_1_2_at_7 : G11.ZombiesWinFrom 2 (pair11 v1 v2) v7 := by
  refine win11_cont v1 v2 v7 v8 v6 (by decide) (by decide) (fun s' hs' => ?_)
  have hmem := surv_in_list v7 s' [v6, v7, v8] (by decide) hs'
  rcases List.mem_cons.mp hmem with rfl | hmem
  · exact win11_cap1 v8 v6
  · rcases List.mem_cons.mp hmem with rfl | hmem
    · exact win_from_8_6_at_7
    · rcases List.mem_cons.mp hmem with rfl | hmem
      · exact win11_cap0 v8 v6
      · cases hmem

private theorem win_from_1_2_at_8 : G11.ZombiesWinFrom 2 (pair11 v1 v2) v8 :=
  win11_1step v1 v2 v8 v8 v1 (by decide) (by decide) (Or.inl rfl)

private theorem win_from_1_2_at_9 : G11.ZombiesWinFrom 2 (pair11 v1 v2) v9 :=
  win11_1step v1 v2 v9 v0 v9 (by decide) (by decide) (Or.inr rfl)

/-- Two deterministic zombies starting at `(0, 10)` capture the survivor on `G11`
    in at most 3 rounds (`z(G11) ≤ 2`). -/
theorem z11_le_two : G11.ZombiesWin 2 := by
  refine ⟨pair11 v0 v10, fun s => ?_⟩
  match s with
  | ⟨0, _⟩ => exact win11_cap0 v0 v10
  | ⟨1, _⟩ => exact win11_1step v0 v10 v1 v1 v2 (by decide) (by decide) (Or.inl rfl)
  | ⟨2, _⟩ => exact win11_1step v0 v10 v2 v1 v2 (by decide) (by decide) (Or.inr rfl)
  | ⟨3, _⟩ =>
    refine win11_cont v0 v10 v3 v4 v2 (by decide) (by decide) (fun s' hs' => ?_)
    have hmem := surv_in_list v3 s' [v2, v3, v4] (by decide) hs'
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact win11_cap1 v4 v2
    · rcases List.mem_cons.mp hmem with rfl | hmem
      · exact win_from_4_2_at_3
      · rcases List.mem_cons.mp hmem with rfl | hmem
        · exact win11_cap0 v4 v2
        · cases hmem
  | ⟨4, _⟩ => exact win11_1step v0 v10 v4 v4 v2 (by decide) (by decide) (Or.inl rfl)
  | ⟨5, _⟩ =>
    refine win11_cont v0 v10 v5 v4 v2 (by decide) (by decide) (fun s' hs' => ?_)
    have hmem := surv_in_list v5 s' [v4, v5, v6] (by decide) hs'
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact win11_cap0 v4 v2
    · rcases List.mem_cons.mp hmem with rfl | hmem
      · exact win_from_4_2_at_5
      · rcases List.mem_cons.mp hmem with rfl | hmem
        · exact win_from_4_2_at_6
        · cases hmem
  | ⟨6, _⟩ =>
    refine win11_cont v0 v10 v6 v1 v2 (by decide) (by decide) (fun s' hs' => ?_)
    have hmem := surv_in_list v6 s' [v2, v5, v6, v7] (by decide) hs'
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact win11_cap1 v1 v2
    · rcases List.mem_cons.mp hmem with rfl | hmem
      · exact win_from_1_2_at_5
      · rcases List.mem_cons.mp hmem with rfl | hmem
        · exact win_from_1_2_at_6
        · rcases List.mem_cons.mp hmem with rfl | hmem
          · exact win_from_1_2_at_7
          · cases hmem
  | ⟨7, _⟩ =>
    refine win11_cont v0 v10 v7 v1 v2 (by decide) (by decide) (fun s' hs' => ?_)
    have hmem := surv_in_list v7 s' [v6, v7, v8] (by decide) hs'
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact win_from_1_2_at_6
    · rcases List.mem_cons.mp hmem with rfl | hmem
      · exact win_from_1_2_at_7
      · rcases List.mem_cons.mp hmem with rfl | hmem
        · exact win_from_1_2_at_8
        · cases hmem
  | ⟨8, _⟩ =>
    refine win11_cont v0 v10 v8 v1 v2 (by decide) (by decide) (fun s' hs' => ?_)
    have hmem := surv_in_list v8 s' [v1, v7, v8, v9] (by decide) hs'
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact win11_cap0 v1 v2
    · rcases List.mem_cons.mp hmem with rfl | hmem
      · exact win_from_1_2_at_7
      · rcases List.mem_cons.mp hmem with rfl | hmem
        · exact win_from_1_2_at_8
        · rcases List.mem_cons.mp hmem with rfl | hmem
          · exact win_from_1_2_at_9
          · cases hmem
  | ⟨9, _⟩ => exact win11_1step v0 v10 v9 v9 v2 (by decide) (by decide) (Or.inl rfl)
  | ⟨10, _⟩ => exact win11_cap1 v0 v10

/-! ### Part 4: `z(G11) ≥ 2` (`¬ G11.ZombiesWin 1`) -/

private theorem zombiesWin_one_imp_two {n : Nat} (G : FinGraph n) (h : G.ZombiesWin 1) :
    G.ZombiesWin 2 := by
  have hDup : ∀ (pos : Fin 1 → Fin n) (s : Fin n),
      G.ZombiesWinFrom 1 pos s →
      G.ZombiesWinFrom 2 (fun _ => pos ⟨0, Nat.zero_lt_one⟩) s := by
    intro pos s hwin
    induction hwin with
    | captured hcap =>
      obtain ⟨i, hi⟩ := hcap
      have hi0 : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
      subst hi0
      exact ZombiesWinFrom.captured ⟨⟨0, by decide⟩, hi⟩
    | captureStep pos' hgeo hcap' =>
      obtain ⟨i, hi⟩ := hcap'
      have hi0 : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
      subst hi0
      exact ZombiesWinFrom.captureStep (fun _ => pos' ⟨0, Nat.zero_lt_one⟩)
        (fun _ => hgeo ⟨0, Nat.zero_lt_one⟩) ⟨⟨0, by decide⟩, hi⟩
    | continueStep pos' hgeo _ ih =>
      exact ZombiesWinFrom.continueStep (fun _ => pos' ⟨0, Nat.zero_lt_one⟩)
        (fun _ => hgeo ⟨0, Nat.zero_lt_one⟩) (fun s' hs' => ih s' hs')
  obtain ⟨pos₀, hwin₀⟩ := h
  exact ⟨fun _ => pos₀ ⟨0, Nat.zero_lt_one⟩, fun s => hDup pos₀ s (hwin₀ s)⟩

/-- One deterministic zombie cannot capture the survivor on `G11` (`z(G11) ≥ 2`). -/
theorem z11_gt_one : ¬ G11.ZombiesWin 1 := by
  intro h1
  have hG10_1 : G10.ZombiesWin 1 :=
    (G10.zombiesWin_one_iff_addPendant connected_G10 anchor2).mp h1
  exact z10_gt_two (zombiesWin_one_imp_two G10 hG10_1)

/-! ### Main Theorem: Disproof of Bartier–Bénéteau–Bonamy–La–Narboni (2021) Question 4.1 -/

/--
**Theorem 3 (Negative Resolution of Question 4.1 of Bartier et al., 2021)**:
There exists a finite connected graph `G` (on 10 vertices, triangle-free) and a vertex `v` of `G`
such that attaching a single degree-1 vertex to `v` strictly decreases the deterministic zombie
number from `z(G) = 3` to `z(G') = 2`.
-/
theorem bartier_et_al_question_4_1_disproved :
    ∃ (n : Nat) (G : FinGraph n) (v : Fin n),
      G.Connected ∧
      (¬ G.ZombiesWin 2 ∧ G.ZombiesWin 3) ∧
      (¬ (G.addPendant v).ZombiesWin 1 ∧ (G.addPendant v).ZombiesWin 2) :=
  ⟨10, G10, anchor2, connected_G10, ⟨z10_gt_two, z10_le_three⟩, ⟨z11_gt_one, z11_le_two⟩⟩

end Counterexample
end ZombiePendant
