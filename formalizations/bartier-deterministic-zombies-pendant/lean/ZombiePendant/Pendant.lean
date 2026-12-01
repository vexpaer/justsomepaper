import ZombiePendant.Graph

/-!
# Pendant-Vertex Extensions: General Monotonicity & Threshold Theorems

Pure Lean 4 formalization of:
1. `addPendant G v`: attaching a single degree-1 vertex `Fin.last n` to `v : Fin n`.
2. Isometric embedding of `G` into `addPendant G v` and exact distance formulas to the leaf.
3. **Theorem 1 (`zombiesWin_addPendant`)**: For every finite connected graph `G`, every
   attachment vertex `v`, and every `k`, `ZombiesWin G k → ZombiesWin (addPendant G v) k`
   (i.e. `z(G') ≤ z(G)`).
4. **Theorem 2 (`zombiesWin_one_iff_addPendant`)**: For every finite connected graph `G`
   and every attachment vertex `v`, `ZombiesWin (addPendant G v) 1 ↔ ZombiesWin G 1`
   (i.e. `z(G') = 1 ↔ z(G) = 1`, so any strict drop requires `z(G) ≥ 3` and `z(G') ≥ 2`).
-/

namespace ZombiePendant
namespace FinGraph

variable {n : Nat}

/-- Retract the pendant vertex `Fin.last n` onto its attachment vertex `v : Fin n`. -/
def retract (v : Fin n) (x : Fin (n + 1)) : Fin n :=
  if h : x.val < n then ⟨x.val, h⟩ else v

@[simp]
theorem retract_castSucc (v u : Fin n) : retract v u.castSucc = u := by
  simp [retract, u.isLt]

@[simp]
theorem retract_last (v : Fin n) : retract v (Fin.last n) = v := by
  simp [retract]

/-- Attach a single degree-1 vertex (`Fin.last n`) adjacent only to `v.castSucc`. -/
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

theorem addPendant_adj_castSucc (G : FinGraph n) (v u w : Fin n) :
    (G.addPendant v).adj u.castSucc w.castSucc = G.adj u w := by
  simp [addPendant, u.isLt, w.isLt]

theorem addPendant_adj_last_left (G : FinGraph n) (v : Fin n) (u : Fin n) :
    (G.addPendant v).adj (Fin.last n) u.castSucc = (u == v) := by
  simp only [addPendant, Fin.val_last, Nat.lt_irrefl, ↓reduceDIte, Fin.val_castSucc, u.isLt]
  cases h : (u == v) <;> simp_all [Fin.ext_iff]

theorem addPendant_adj_last_right (G : FinGraph n) (v : Fin n) (u : Fin n) :
    (G.addPendant v).adj u.castSucc (Fin.last n) = (u == v) := by
  rw [(G.addPendant v).symm, addPendant_adj_last_left]

theorem addPendant_adj_last_self (G : FinGraph n) (v : Fin n) :
    (G.addPendant v).adj (Fin.last n) (Fin.last n) = false :=
  (G.addPendant v).irrefl (Fin.last n)

/-- Every vertex of `Fin (n + 1)` is either `u.castSucc` or `Fin.last n`. -/
theorem fin_succ_cases (x : Fin (n + 1)) : (∃ u : Fin n, x = u.castSucc) ∨ x = Fin.last n := by
  by_cases h : x.val < n
  · exact Or.inl ⟨⟨x.val, h⟩, Fin.ext rfl⟩
  · exact Or.inr (Fin.ext (by have := x.isLt; simp; omega))

theorem hasWalk_addPendant_of_hasWalk (G : FinGraph n) (v : Fin n) :
    ∀ {d : Nat} {u w : Fin n},
      G.HasWalk d u w → (G.addPendant v).HasWalk d u.castSucc w.castSucc
  | 0, _, _, rfl => rfl
  | d + 1, u, w, ⟨x, hux, hxw⟩ =>
    ⟨x.castSucc, by rw [addPendant_adj_castSucc]; exact hux,
      G.hasWalk_addPendant_of_hasWalk v hxw⟩

/-- Connectedness is preserved by attaching a pendant vertex. -/
theorem connected_addPendant (G : FinGraph n) (hC : G.Connected) (v : Fin n) :
    (G.addPendant v).Connected := by
  intro x y
  rcases fin_succ_cases x with ⟨u, rfl⟩ | rfl <;> rcases fin_succ_cases y with ⟨w, rfl⟩ | rfl
  · obtain ⟨d, hdn, hw⟩ := hC u w
    exact ⟨d, by omega, G.hasWalk_addPendant_of_hasWalk v hw⟩
  · obtain ⟨d, hdn, hw⟩ := hC u v
    have h1 : (G.addPendant v).HasWalk 1 v.castSucc (Fin.last n) :=
      (G.addPendant v).hasWalk_one (by simp [addPendant_adj_last_right])
    exact ⟨d + 1, by omega, (G.addPendant v).hasWalk_trans (G.hasWalk_addPendant_of_hasWalk v hw) h1⟩
  · obtain ⟨d, hdn, hw⟩ := hC v w
    have h1 : (G.addPendant v).HasWalk 1 (Fin.last n) v.castSucc :=
      (G.addPendant v).hasWalk_one (by simp [addPendant_adj_last_left])
    exact ⟨1 + d, by omega, (G.addPendant v).hasWalk_trans h1 (G.hasWalk_addPendant_of_hasWalk v hw)⟩
  · exact ⟨0, Nat.succ_pos n, rfl⟩

/-- Any walk in `addPendant G v` retracts to a walk of no greater length in `G`. -/
theorem exists_retract_walk (G : FinGraph n) (v : Fin n) :
    ∀ {d : Nat} {x y : Fin (n + 1)},
      (G.addPendant v).HasWalk d x y →
      ∃ d' : Nat, d' ≤ d ∧ G.HasWalk d' (retract v x) (retract v y)
  | 0, x, _, rfl => ⟨0, Nat.le_refl 0, rfl⟩
  | d + 1, x, y, ⟨z, hxz, hzy⟩ => by
    obtain ⟨d', hd', hw'⟩ := G.exists_retract_walk v hzy
    rcases fin_succ_cases x with ⟨u, rfl⟩ | rfl <;> rcases fin_succ_cases z with ⟨w, rfl⟩ | rfl
    · rw [addPendant_adj_castSucc] at hxz
      exact ⟨d' + 1, Nat.succ_le_succ hd', ⟨w, by simpa using hxz, by simpa using hw'⟩⟩
    · rw [addPendant_adj_last_right] at hxz
      have huv : u = v := by simpa using hxz
      subst huv
      exact ⟨d', Nat.le_trans hd' (Nat.le_succ d), by simpa using hw'⟩
    · rw [addPendant_adj_last_left] at hxz
      have hwv : w = v := by simpa using hxz
      subst hwv
      exact ⟨d', Nat.le_trans hd' (Nat.le_succ d), by simpa using hw'⟩
    · rw [addPendant_adj_last_self] at hxz; cases hxz

/-- `G` embeds isometrically into `addPendant G v`. -/
theorem dist_addPendant_castSucc (G : FinGraph n) (hC : G.Connected) (v u w : Fin n) :
    (G.addPendant v).dist u.castSucc w.castSucc = G.dist u w := by
  have hle : (G.addPendant v).dist u.castSucc w.castSucc ≤ G.dist u w :=
    (G.addPendant v).dist_le_of_hasWalk
      (G.hasWalk_addPendant_of_hasWalk v (G.hasWalk_dist hC u w))
  have hge : G.dist u w ≤ (G.addPendant v).dist u.castSucc w.castSucc := by
    have hw := (G.addPendant v).hasWalk_dist (G.connected_addPendant hC v) u.castSucc w.castSucc
    obtain ⟨d', hd', hgw⟩ := G.exists_retract_walk v hw
    simp only [retract_castSucc] at hgw
    exact Nat.le_trans (G.dist_le_of_hasWalk hgw) hd'
  exact Nat.le_antisymm hle hge

/-- Distance from any vertex `u.castSucc` to the pendant leaf `Fin.last n` is `dist G u v + 1`. -/
theorem dist_addPendant_last_right (G : FinGraph n) (hC : G.Connected) (v u : Fin n) :
    (G.addPendant v).dist u.castSucc (Fin.last n) = G.dist u v + 1 := by
  have hCp := G.connected_addPendant hC v
  have h1 : (G.addPendant v).HasWalk 1 v.castSucc (Fin.last n) :=
    (G.addPendant v).hasWalk_one (by simp [addPendant_adj_last_right])
  have hle : (G.addPendant v).dist u.castSucc (Fin.last n) ≤ G.dist u v + 1 :=
    (G.addPendant v).dist_le_of_hasWalk
      ((G.addPendant v).hasWalk_trans (G.hasWalk_addPendant_of_hasWalk v (G.hasWalk_dist hC u v)) h1)
  have hge : G.dist u v + 1 ≤ (G.addPendant v).dist u.castSucc (Fin.last n) := by
    have hw := (G.addPendant v).hasWalk_symm
      ((G.addPendant v).hasWalk_dist hCp u.castSucc (Fin.last n))
    cases hd : (G.addPendant v).dist u.castSucc (Fin.last n) with
    | zero =>
      have heq := (G.addPendant v).eq_of_dist_zero hCp hd
      have : u.val = n := by simpa [Fin.ext_iff] using heq
      omega
    | succ d =>
      rw [hd] at hw
      obtain ⟨z, hlast_z, hzu⟩ := hw
      rcases fin_succ_cases z with ⟨w, rfl⟩ | rfl
      · rw [addPendant_adj_last_left] at hlast_z
        have hwv : w = v := by simpa using hlast_z
        subst hwv
        obtain ⟨d', hd', hgw⟩ := G.exists_retract_walk w hzu
        simp only [retract_castSucc] at hgw
        have hdv : G.dist w u ≤ d' := G.dist_le_of_hasWalk hgw
        rw [G.dist_symm hC w u] at hdv
        omega
      · rw [addPendant_adj_last_self] at hlast_z; cases hlast_z
  exact Nat.le_antisymm hle hge

theorem dist_addPendant_last_left (G : FinGraph n) (hC : G.Connected) (v u : Fin n) :
    (G.addPendant v).dist (Fin.last n) u.castSucc = G.dist v u + 1 := by
  rw [(G.addPendant v).dist_symm (G.connected_addPendant hC v),
      G.dist_addPendant_last_right hC v u, G.dist_symm hC u v]

theorem isSurvivorStep_retract (G : FinGraph n) (v : Fin n) {s s' : Fin (n + 1)}
    (h : (G.addPendant v).IsSurvivorStep s s') :
    G.IsSurvivorStep (retract v s) (retract v s') := by
  cases h with
  | inl heq => subst heq; exact Or.inl rfl
  | inr hadj =>
    rcases fin_succ_cases s with ⟨u, rfl⟩ | rfl <;> rcases fin_succ_cases s' with ⟨w, rfl⟩ | rfl
    · rw [addPendant_adj_castSucc] at hadj
      exact Or.inr (by simpa using hadj)
    · rw [addPendant_adj_last_right] at hadj
      have huv : u = v := by simpa using hadj
      subst huv; exact Or.inl (by simp)
    · rw [addPendant_adj_last_left] at hadj
      have hwv : w = v := by simpa using hadj
      subst hwv; exact Or.inl (by simp)
    · rw [addPendant_adj_last_self] at hadj; cases hadj

/-- Helper: if some zombie is at `v.castSucc` and the survivor is at `Fin.last n`,
    zombies capture on the very next move! -/
private theorem capture_leaf_from_anchor (G : FinGraph n) (hC : G.Connected) (v : Fin n)
    (k : Nat) (pos : Fin k → Fin n) (hcov : ∃ i : Fin k, pos i = v) :
    (G.addPendant v).ZombiesWinFrom k (fun j => (pos j).castSucc) (Fin.last n) := by
  have hCp := G.connected_addPendant hC v
  have hmove : ∀ j : Fin k, ∃ y : Fin (n + 1),
      (G.addPendant v).IsGeodesicStep (pos j).castSucc y (Fin.last n) :=
    fun j => (G.addPendant v).exists_isGeodesicStep hCp (pos j).castSucc (Fin.last n)
  obtain ⟨i₀, hi₀⟩ := hcov
  let pos' : Fin k → Fin (n + 1) := fun j =>
    if j = i₀ then Fin.last n else Classical.choose (hmove j)
  refine ZombiesWinFrom.captureStep pos' (fun j => ?_) ⟨i₀, by simp [pos']⟩
  by_cases hj : j = i₀
  · subst hj
    simp only [pos', ↓reduceIte, IsGeodesicStep, hi₀]
    have hne : v.castSucc ≠ Fin.last n := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    rw [ite_eq_right hne]
    refine ⟨by simp [addPendant_adj_last_right], ?_⟩
    rw [(G.addPendant v).dist_self, G.dist_addPendant_last_right hC v v, G.dist_self]
  · simp only [pos', hj, ↓reduceIte]
    exact Classical.choose_spec (hmove j)

/-! ### Theorem 1: Universal Monotonicity Under Pendant-Vertex Addition -/

/--
**Theorem 1**: Adding a pendant vertex (of degree 1) never increases the deterministic
zombie number: for every finite connected graph `G`, attachment vertex `v`, and `k : Nat`,
`ZombiesWin G k → ZombiesWin (addPendant G v) k`.
-/
theorem zombiesWin_addPendant (G : FinGraph n) (hC : G.Connected) (v : Fin n) (k : Nat)
    (hW : G.ZombiesWin k) : (G.addPendant v).ZombiesWin k := by
  have hLift : ∀ (pos : Fin k → Fin n) (u : Fin n),
      G.ZombiesWinFrom k pos u →
      ∀ s : Fin (n + 1), retract v s = u →
        (G.addPendant v).ZombiesWinFrom k (fun j => (pos j).castSucc) s := by
    intro pos u hwin
    induction hwin with
    | @captured pos u hcap =>
      intro s hret
      rcases fin_succ_cases s with ⟨w, rfl⟩ | rfl
      · simp only [retract_castSucc] at hret; subst hret
        obtain ⟨i, hi⟩ := hcap
        exact ZombiesWinFrom.captured ⟨i, by simp [hi]⟩
      · simp only [retract_last] at hret; subst hret
        exact G.capture_leaf_from_anchor hC v k pos hcap
    | @captureStep pos u pos' hgeo hcap' =>
      intro s hret
      by_cases hnow : ∃ i : Fin k, pos i = u
      · rcases fin_succ_cases s with ⟨w, rfl⟩ | rfl
        · simp only [retract_castSucc] at hret; subst hret
          obtain ⟨i, hi⟩ := hnow
          exact ZombiesWinFrom.captured ⟨i, by simp [hi]⟩
        · simp only [retract_last] at hret; subst hret
          exact G.capture_leaf_from_anchor hC v k pos hnow
      · have hne : ∀ i, pos i ≠ u := fun i hi => hnow ⟨i, hi⟩
        have hgeo' : ∀ i : Fin k,
            (G.addPendant v).IsGeodesicStep (pos i).castSucc (pos' i).castSucc s := by
          intro i
          have hi := hgeo i
          simp only [IsGeodesicStep, hne i, ↓reduceIte] at hi
          rcases fin_succ_cases s with ⟨w, rfl⟩ | rfl
          · simp only [retract_castSucc] at hret; subst hret
            have hne' : (pos i).castSucc ≠ w.castSucc := fun h => hne i (Fin.castSucc_inj.mp h)
            simp only [IsGeodesicStep]
            rw [ite_eq_right hne', addPendant_adj_castSucc, G.dist_addPendant_castSucc hC,
                G.dist_addPendant_castSucc hC]
            exact hi
          · simp only [retract_last] at hret; subst hret
            have hne' : (pos i).castSucc ≠ Fin.last n := by
              intro h; have := congrArg Fin.val h; simp at this; omega
            simp only [IsGeodesicStep]
            rw [ite_eq_right hne', addPendant_adj_castSucc, G.dist_addPendant_last_right hC,
                G.dist_addPendant_last_right hC]
            exact ⟨hi.1, by omega⟩
        rcases fin_succ_cases s with ⟨w, rfl⟩ | rfl
        · simp only [retract_castSucc] at hret; subst hret
          obtain ⟨i, hi⟩ := hcap'
          exact ZombiesWinFrom.captureStep (fun j => (pos' j).castSucc) hgeo' ⟨i, by simp [hi]⟩
        · simp only [retract_last] at hret; subst hret
          refine ZombiesWinFrom.continueStep (fun j => (pos' j).castSucc) hgeo' (fun s' hs' => ?_)
          rcases fin_succ_cases s' with ⟨w, rfl⟩ | rfl
          · cases hs' with
            | inl h => have := congrArg Fin.val h; simp at this; omega
            | inr hadj =>
              rw [addPendant_adj_last_left] at hadj
              have hwv : w = v := by simpa using hadj
              subst hwv
              obtain ⟨i, hi⟩ := hcap'
              exact ZombiesWinFrom.captured ⟨i, by simp [hi]⟩
          · exact G.capture_leaf_from_anchor hC v k pos' hcap'
    | @continueStep pos u pos' hgeo _ ih =>
      intro s hret
      by_cases hnow : ∃ i : Fin k, pos i = u
      · rcases fin_succ_cases s with ⟨w, rfl⟩ | rfl
        · simp only [retract_castSucc] at hret; subst hret
          obtain ⟨i, hi⟩ := hnow
          exact ZombiesWinFrom.captured ⟨i, by simp [hi]⟩
        · simp only [retract_last] at hret; subst hret
          exact G.capture_leaf_from_anchor hC v k pos hnow
      · have hne : ∀ i, pos i ≠ u := fun i hi => hnow ⟨i, hi⟩
        have hgeo' : ∀ i : Fin k,
            (G.addPendant v).IsGeodesicStep (pos i).castSucc (pos' i).castSucc s := by
          intro i
          have hi := hgeo i
          simp only [IsGeodesicStep, hne i, ↓reduceIte] at hi
          rcases fin_succ_cases s with ⟨w, rfl⟩ | rfl
          · simp only [retract_castSucc] at hret; subst hret
            have hne' : (pos i).castSucc ≠ w.castSucc := fun h => hne i (Fin.castSucc_inj.mp h)
            simp only [IsGeodesicStep]
            rw [ite_eq_right hne', addPendant_adj_castSucc, G.dist_addPendant_castSucc hC,
                G.dist_addPendant_castSucc hC]
            exact hi
          · simp only [retract_last] at hret; subst hret
            have hne' : (pos i).castSucc ≠ Fin.last n := by
              intro h; have := congrArg Fin.val h; simp at this; omega
            simp only [IsGeodesicStep]
            rw [ite_eq_right hne', addPendant_adj_castSucc, G.dist_addPendant_last_right hC,
                G.dist_addPendant_last_right hC]
            exact ⟨hi.1, by omega⟩
        refine ZombiesWinFrom.continueStep (fun j => (pos' j).castSucc) hgeo' (fun s' hs' => ?_)
        have hs_ret : G.IsSurvivorStep u (retract v s') := by
          rw [← hret]; exact G.isSurvivorStep_retract v hs'
        exact ih (retract v s') hs_ret s' rfl
  obtain ⟨pos₀, hwin₀⟩ := hW
  exact ⟨fun j => (pos₀ j).castSucc, fun s => hLift pos₀ (retract v s) (hwin₀ (retract v s)) s rfl⟩

/-! ### Theorem 2: Invariance for `k = 1` (Sharpness of Threshold `z(G) = 3 → 2`) -/

/--
**Theorem 2**: For `k = 1` zombie, attaching a pendant vertex never helps:
`ZombiesWin (addPendant G v) 1 ↔ ZombiesWin G 1`.
Consequently, no counterexample to Question 4.1 can have `z(G) ≤ 2`; the drop
`z(G) = 3 → z(G') = 2` is the minimal possible strict decrease.
-/
theorem zombiesWin_one_iff_addPendant (G : FinGraph n) (hC : G.Connected) (v : Fin n) :
    (G.addPendant v).ZombiesWin 1 ↔ G.ZombiesWin 1 := by
  constructor
  · intro hW
    have hProj : ∀ (pos : Fin 1 → Fin (n + 1)) (sf : Fin (n + 1)),
        (G.addPendant v).ZombiesWinFrom 1 pos sf →
        ∀ s : Fin n, sf = s.castSucc →
          G.ZombiesWinFrom 1 (fun _ => retract v (pos ⟨0, Nat.zero_lt_one⟩)) s := by
      intro pos sf hwin
      induction hwin with
      | @captured pos sf hcap =>
        intro s hsf
        subst hsf
        obtain ⟨i, hi⟩ := hcap
        have hi0 : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
        subst hi0
        exact ZombiesWinFrom.captured ⟨⟨0, Nat.zero_lt_one⟩, by rw [hi, retract_castSucc]⟩
      | @captureStep pos sf pos' hgeo hcap' =>
        intro s hsf
        subst hsf
        have hgeo0 := hgeo ⟨0, Nat.zero_lt_one⟩
        obtain ⟨i, hi⟩ := hcap'
        have hi0 : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
        subst hi0
        rcases fin_succ_cases (pos ⟨0, Nat.zero_lt_one⟩) with ⟨u, hu⟩ | hlast
        · rw [hu] at hgeo0 ⊢
          simp only [retract_castSucc]
          by_cases hus : u = s
          · exact ZombiesWinFrom.captured ⟨⟨0, Nat.zero_lt_one⟩, hus⟩
          · have hne : u.castSucc ≠ s.castSucc := fun h => hus (Fin.castSucc_inj.mp h)
            simp only [IsGeodesicStep, hne, ↓reduceIte, hi] at hgeo0
            rw [addPendant_adj_castSucc, G.dist_addPendant_castSucc hC,
                G.dist_addPendant_castSucc hC] at hgeo0
            refine ZombiesWinFrom.captureStep (fun _ => s) (fun j => ?_) ⟨⟨0, Nat.zero_lt_one⟩, rfl⟩
            simp only [IsGeodesicStep, hus, ↓reduceIte]
            exact hgeo0
        · rw [hlast] at hgeo0 ⊢
          simp only [retract_last]
          have hne : Fin.last n ≠ s.castSucc := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          simp only [IsGeodesicStep, hne, ↓reduceIte, hi] at hgeo0
          rw [addPendant_adj_last_left] at hgeo0
          have hsv : s = v := by simpa using hgeo0.1
          exact ZombiesWinFrom.captured ⟨⟨0, Nat.zero_lt_one⟩, hsv.symm⟩
      | @continueStep pos sf pos' hgeo _ ih =>
        intro s hsf
        subst hsf
        have hgeo0 := hgeo ⟨0, Nat.zero_lt_one⟩
        rcases fin_succ_cases (pos ⟨0, Nat.zero_lt_one⟩) with ⟨u, hu⟩ | hlast
        · rw [hu] at hgeo0 ⊢
          simp only [retract_castSucc]
          by_cases hus : u = s
          · exact ZombiesWinFrom.captured ⟨⟨0, Nat.zero_lt_one⟩, hus⟩
          · have hne : u.castSucc ≠ s.castSucc := fun h => hus (Fin.castSucc_inj.mp h)
            simp only [IsGeodesicStep, hne, ↓reduceIte] at hgeo0
            rcases fin_succ_cases (pos' ⟨0, Nat.zero_lt_one⟩) with ⟨u', hu'⟩ | hlast'
            · rw [hu', addPendant_adj_castSucc, G.dist_addPendant_castSucc hC,
                  G.dist_addPendant_castSucc hC] at hgeo0
              refine ZombiesWinFrom.continueStep (fun _ => u') (fun j => ?_) (fun s' hs' => ?_)
              · simp only [IsGeodesicStep, hus, ↓reduceIte]; exact hgeo0
              · have hs'_p : (G.addPendant v).IsSurvivorStep s.castSucc s'.castSucc := by
                  cases hs' with
                  | inl h => exact Or.inl (by rw [h])
                  | inr h => exact Or.inr (by rw [addPendant_adj_castSucc]; exact h)
                have hres := ih s'.castSucc hs'_p s' rfl
                rw [hu', retract_castSucc] at hres
                exact hres
            · exfalso
              rw [hlast', addPendant_adj_last_right, G.dist_addPendant_last_left hC,
                  G.dist_addPendant_castSucc hC] at hgeo0
              have huv : u = v := by simpa using hgeo0.1
              subst huv
              omega
        · rw [hlast] at hgeo0 ⊢
          simp only [retract_last]
          have hne : Fin.last n ≠ s.castSucc := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          simp only [IsGeodesicStep, hne, ↓reduceIte] at hgeo0
          rcases fin_succ_cases (pos' ⟨0, Nat.zero_lt_one⟩) with ⟨u', hu'⟩ | hlast'
          · rw [hu', addPendant_adj_last_left] at hgeo0
            have hu'v : u' = v := by simpa using hgeo0.1
            have hres := ih s.castSucc (Or.inl rfl) s rfl
            rw [hu', retract_castSucc, hu'v] at hres
            exact hres
          · rw [hlast', addPendant_adj_last_self] at hgeo0
            cases hgeo0.1
    obtain ⟨pos₀, hwin₀⟩ := hW
    exact ⟨fun _ => retract v (pos₀ ⟨0, Nat.zero_lt_one⟩),
      fun s => hProj pos₀ s.castSucc (hwin₀ s.castSucc) s rfl⟩
  · exact G.zombiesWin_addPendant hC v 1

end FinGraph
end ZombiePendant
