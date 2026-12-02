/-
Copyright (c) 2026. All rights reserved.
Pure Lean 4.36.0 formalization (zero Mathlib) of the proof of
Vetrík–Imran–Knor–Škrekovski (2023), Conjecture 1:
for all k ≥ 6 and n ≥ 2k + 1, β(C_n(1, 2, ..., k)) ≥ ⌈2k/3⌉ + 2.
-/

namespace CirculantMetricDim

/-- Clockwise modular addition on `Fin n`. -/
def addMod (n : Nat) (u : Fin n) (s : Nat) : Fin n :=
  ⟨(u.val + s) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt u.isLt)⟩

/-- Next vertex clockwise on the cycle `C_n`. -/
def nextFin (n : Nat) (u : Fin n) : Fin n :=
  addMod n u 1

/-- Clockwise cyclic distance from `v` to `u` in `{0, ..., n - 1}`. -/
def subMod (n : Nat) (u v : Fin n) : Nat :=
  (u.val + n - v.val) % n

/-- Cycle distance on `C_n`: `min (subMod n u v) (subMod n v u)`. -/
def circDist (n : Nat) (u v : Fin n) : Nat :=
  min (subMod n u v) (subMod n v u)

/-- Adjacency in the circulant graph `C_n(1, 2, ..., k)`. -/
def adjCK (n k : Nat) (u v : Fin n) : Prop :=
  1 ≤ circDist n u v ∧ circDist n u v ≤ k

/-- Existence of a walk of length `d` from `u` to `v` in `C_n(1, 2, ..., k)`. -/
inductive ReachCK (n k : Nat) : Nat → Fin n → Fin n → Prop where
  | refl (u : Fin n) : ReachCK n k 0 u u
  | step {d : Nat} {u v w : Fin n} :
      ReachCK n k d u v → adjCK n k v w → ReachCK n k (d + 1) u w

/-- Closed-form shortest-path distance `⌈circDist(u, v) / k⌉` in `C_n(1, ..., k)`. -/
def distCK (n k : Nat) (u v : Fin n) : Nat :=
  (circDist n u v + k - 1) / k

/-- A list `W` of distinct vertices is a resolving set of `C_n(1, ..., k)` if
    every two vertices with identical distance vectors to `W` are equal. -/
def IsResolvingSet (n k : Nat) (W : List (Fin n)) : Prop :=
  W.Nodup ∧ ∀ u v : Fin n, (∀ w ∈ W, distCK n k u w = distCK n k v w) → u = v

/-! ### Basic properties of `addMod`, `subMod`, and `circDist` -/

theorem addMod_zero {n : Nat} (u : Fin n) : addMod n u 0 = u := by
  apply Fin.ext
  simp [addMod, Nat.mod_eq_of_lt u.isLt]

theorem addMod_add {n : Nat} (u : Fin n) (a b : Nat) :
    addMod n (addMod n u a) b = addMod n u (a + b) := by
  apply Fin.ext
  simp [addMod, Nat.add_assoc]

theorem addMod_mod {n : Nat} (u : Fin n) (s : Nat) :
    addMod n u (s % n) = addMod n u s := by
  apply Fin.ext
  simp [addMod]

theorem addMod_n {n : Nat} (u : Fin n) : addMod n u n = u := by
  apply Fin.ext
  simp [addMod, Nat.mod_eq_of_lt u.isLt]

theorem addMod_cancel {n : Nat} (u : Fin n) (s : Nat) :
    addMod n (addMod n u ((n - s % n) % n)) s = u := by
  rw [addMod_add, ← addMod_mod]
  have hn : 0 < n := Nat.zero_lt_of_lt u.isLt
  have hlt : s % n < n := Nat.mod_lt _ hn
  have hsum : ((n - s % n) % n + s) % n = 0 := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h1 : (n - s % n + s) % n = (n - s % n + s % n) % n := by
      rw [Nat.add_mod (n - s % n) s, Nat.add_mod (n - s % n) (s % n), Nat.mod_mod]
    rw [h1]
    have h2 : n - s % n + s % n = n := by omega
    rw [h2, Nat.mod_self]
  rw [hsum, addMod_zero]

theorem addMod_inj {n : Nat} (s : Nat) {u v : Fin n} (h : addMod n u s = addMod n v s) :
    u = v := by
  have h1 := congrArg (fun x => addMod n x ((n - s % n) % n)) h
  rw [addMod_add, addMod_add, Nat.add_comm s, ← addMod_add, ← addMod_add,
      addMod_cancel, addMod_cancel] at h1
  exact h1

theorem nextFin_eq_addMod {n : Nat} (u : Fin n) : nextFin n u = addMod n u 1 := rfl

theorem subMod_lt {n : Nat} (u v : Fin n) : subMod n u v < n :=
  Nat.mod_lt _ (Nat.zero_lt_of_lt u.isLt)

theorem subMod_self {n : Nat} (u : Fin n) : subMod n u u = 0 := by
  have h : u.val + n - u.val = n := by omega
  simp [subMod, h]

theorem subMod_eq_zero_iff {n : Nat} (u v : Fin n) : subMod n u v = 0 ↔ u = v := by
  constructor
  · intro h
    have hu := u.isLt
    have hv := v.isLt
    unfold subMod at h
    apply Fin.ext
    by_cases hge : v.val ≤ u.val
    · have h1 : u.val + n - v.val = (u.val - v.val) + n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h
      omega
    · have h1 : u.val + n - v.val < n := by omega
      rw [Nat.mod_eq_of_lt h1] at h
      omega
  · rintro rfl
    exact subMod_self u

theorem subMod_add_subMod_symm {n : Nat} (u v : Fin n) (hne : u ≠ v) :
    subMod n u v + subMod n v u = n := by
  have hu := u.isLt
  have hv := v.isLt
  have hne' : u.val ≠ v.val := fun h => hne (Fin.ext h)
  unfold subMod
  by_cases hlt : v.val < u.val
  · have h1 : u.val + n - v.val = (u.val - v.val) + n := by omega
    have h2 : v.val + n - u.val < n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2]
    omega
  · have h1 : u.val + n - v.val < n := by omega
    have h2 : v.val + n - u.val = (v.val - u.val) + n := by omega
    rw [Nat.mod_eq_of_lt h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

theorem subMod_addMod_left {n : Nat} (u v : Fin n) (s : Nat) :
    subMod n (addMod n u s) v = (subMod n u v + s) % n := by
  have hu := u.isLt
  have hv := v.isLt
  unfold subMod addMod
  have hmod : ((u.val + s) % n + n - v.val) % n = (u.val + s + n - v.val) % n := by
    have h1 : ((u.val + s) % n + (n - v.val)) % n = (u.val + s + (n - v.val)) % n := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h2 : (u.val + s) % n + n - v.val = (u.val + s) % n + (n - v.val) := by omega
    have h3 : u.val + s + n - v.val = u.val + s + (n - v.val) := by omega
    rw [h2, h3, h1]
  rw [hmod]
  have h4 : (u.val + n - v.val) + s = u.val + s + n - v.val := by omega
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, h4]

theorem subMod_addMod_self {n : Nat} (u : Fin n) (s : Nat) :
    subMod n (addMod n u s) u = s % n := by
  rw [subMod_addMod_left, subMod_self, Nat.zero_add]

theorem addMod_subMod {n : Nat} (u v : Fin n) :
    addMod n v (subMod n u v) = u := by
  have hu := u.isLt
  have hv := v.isLt
  apply Fin.ext
  simp only [addMod, subMod]
  by_cases hge : v.val ≤ u.val
  · have h1 : u.val + n - v.val = (u.val - v.val) + n := by omega
    have hlt : u.val - v.val < n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    have h2 : v.val + (u.val - v.val) = u.val := by omega
    rw [h2, Nat.mod_eq_of_lt hu]
  · have h1 : u.val + n - v.val < n := by omega
    rw [Nat.mod_eq_of_lt h1]
    have h2 : v.val + (u.val + n - v.val) = u.val + n := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hu]

theorem subMod_triangle {n : Nat} (u v w : Fin n) :
    subMod n u w ≤ subMod n u v + subMod n v w := by
  have h : (subMod n u v + subMod n v w) % n = subMod n u w := by
    have h1 : addMod n (addMod n w (subMod n v w)) (subMod n u v) = u := by
      rw [addMod_subMod, addMod_subMod]
    rw [addMod_add] at h1
    have h2 := congrArg (fun x => subMod n x w) h1
    simp only [subMod_addMod_self] at h2
    rw [Nat.add_comm] at h2
    exact h2
  rw [← h]
  exact Nat.mod_le _ _

theorem circDist_symm {n : Nat} (u v : Fin n) : circDist n u v = circDist n v u :=
  Nat.min_comm _ _

theorem circDist_self {n : Nat} (u : Fin n) : circDist n u u = 0 := by
  simp [circDist, subMod_self]

theorem circDist_eq_zero_iff {n : Nat} (u v : Fin n) : circDist n u v = 0 ↔ u = v := by
  unfold circDist
  constructor
  · intro h
    by_cases hle : subMod n u v ≤ subMod n v u
    · have h0 : subMod n u v = 0 := by omega
      exact (subMod_eq_zero_iff u v).mp h0
    · have h0 : subMod n v u = 0 := by omega
      exact ((subMod_eq_zero_iff v u).mp h0).symm
  · rintro rfl
    exact circDist_self u

theorem circDist_le_half {n : Nat} (u v : Fin n) : circDist n u v ≤ n / 2 := by
  by_cases h : u = v
  · subst h; simp [circDist_self]
  · have hsum := subMod_add_subMod_symm u v h
    unfold circDist
    omega

theorem circDist_triangle {n : Nat} (u v w : Fin n) :
    circDist n u w ≤ circDist n u v + circDist n v w := by
  by_cases huv : u = v
  · subst huv; simp [circDist_self]
  by_cases hvw : v = w
  · subst hvw; simp [circDist_self]
  by_cases huw : u = w
  · subst huw; simp [circDist_self]
  have h1 := subMod_triangle u v w
  have h2 := subMod_triangle w v u
  have s1 := subMod_add_subMod_symm u v huv
  have s2 := subMod_add_subMod_symm v w hvw
  have s3 := subMod_add_subMod_symm u w huw
  have h3 : subMod n u w ≤ subMod n u v + subMod n w v ∨
            subMod n w u ≤ subMod n u v + subMod n w v := by
    have ha : subMod n u w = (subMod n u v + subMod n v w) % n := by
      have h' : addMod n (addMod n w (subMod n v w)) (subMod n u v) = u := by
        rw [addMod_subMod, addMod_subMod]
      rw [addMod_add] at h'
      have h'' := congrArg (fun x => subMod n x w) h'
      simp only [subMod_addMod_self] at h''
      rw [Nat.add_comm] at h''
      exact h''.symm
    have hlt1 := subMod_lt u v
    have hlt2 := subMod_lt v w
    by_cases hsum : subMod n u v + subMod n v w < n
    · rw [Nat.mod_eq_of_lt hsum] at ha
      omega
    · have hmod : (subMod n u v + subMod n v w) % n = subMod n u v + subMod n v w - n := by
        have hlt : subMod n u v + subMod n v w - n < n := by omega
        have heq : subMod n u v + subMod n v w = (subMod n u v + subMod n v w - n) + n := by omega
        calc (subMod n u v + subMod n v w) % n
            = ((subMod n u v + subMod n v w - n) + n) % n := congrArg (· % n) heq
          _ = (subMod n u v + subMod n v w - n) % n := Nat.add_mod_right _ _
          _ = subMod n u v + subMod n v w - n := Nat.mod_eq_of_lt hlt
      rw [hmod] at ha
      omega
  have h4 : subMod n u w ≤ subMod n v u + subMod n v w ∨
            subMod n w u ≤ subMod n v u + subMod n v w := by
    have ha : subMod n u w = (subMod n u v + subMod n v w) % n := by
      have h' : addMod n (addMod n w (subMod n v w)) (subMod n u v) = u := by
        rw [addMod_subMod, addMod_subMod]
      rw [addMod_add] at h'
      have h'' := congrArg (fun x => subMod n x w) h'
      simp only [subMod_addMod_self] at h''
      rw [Nat.add_comm] at h''
      exact h''.symm
    have hlt1 := subMod_lt u v
    have hlt2 := subMod_lt v w
    by_cases hsum : subMod n u v + subMod n v w < n
    · rw [Nat.mod_eq_of_lt hsum] at ha
      omega
    · have hmod : (subMod n u v + subMod n v w) % n = subMod n u v + subMod n v w - n := by
        have hlt : subMod n u v + subMod n v w - n < n := by omega
        have heq : subMod n u v + subMod n v w = (subMod n u v + subMod n v w - n) + n := by omega
        calc (subMod n u v + subMod n v w) % n
            = ((subMod n u v + subMod n v w - n) + n) % n := congrArg (· % n) heq
          _ = (subMod n u v + subMod n v w - n) % n := Nat.add_mod_right _ _
          _ = subMod n u v + subMod n v w - n := Nat.mod_eq_of_lt hlt
      rw [hmod] at ha
      omega
  unfold circDist
  omega

theorem circDist_addMod_self {n : Nat} (u : Fin n) (s : Nat) (hs : s < n) :
    circDist n (addMod n u s) u = min s (n - s) := by
  unfold circDist
  have h1 : subMod n (addMod n u s) u = s := by
    rw [subMod_addMod_self, Nat.mod_eq_of_lt hs]
  rw [h1]
  by_cases hs0 : s = 0
  · subst hs0
    have h2 : addMod n u 0 = u := addMod_zero u
    rw [h2, subMod_self]
    omega
  · have hne : addMod n u s ≠ u := by
      intro heq
      have := congrArg (fun x => subMod n x u) heq
      rw [h1, subMod_self] at this
      exact hs0 this
    have hsum := subMod_add_subMod_symm (addMod n u s) u hne
    rw [h1] at hsum
    have h2 : subMod n u (addMod n u s) = n - s := by omega
    rw [h2]

/-! ### Shortest-path characterization of `distCK` -/

theorem distCK_symm {n k : Nat} (u v : Fin n) : distCK n k u v = distCK n k v u := by
  simp [distCK, circDist_symm]

theorem distCK_self {n k : Nat} (hk : 1 ≤ k) (u : Fin n) : distCK n k u u = 0 := by
  unfold distCK
  rw [circDist_self]
  have h : 0 + k - 1 < k := by omega
  exact Nat.div_eq_of_lt h

theorem distCK_eq_zero_iff {n k : Nat} (hk : 1 ≤ k) (u v : Fin n) :
    distCK n k u v = 0 ↔ u = v := by
  unfold distCK
  constructor
  · intro h
    have h1 : circDist n u v + k - 1 < k := by
      by_cases hge : k ≤ circDist n u v + k - 1
      · have hpos : 1 ≤ (circDist n u v + k - 1) / k := Nat.div_pos hge (by omega)
        omega
      · omega
    have h0 : circDist n u v = 0 := by omega
    exact (circDist_eq_zero_iff u v).mp h0
  · rintro rfl
    exact distCK_self hk u

theorem reachCK_circDist_le {n k d : Nat} {u v : Fin n} (hr : ReachCK n k d u v) :
    circDist n u v ≤ d * k := by
  induction hr with
  | refl u => simp [circDist_self]
  | @step d' u' v' w' _ hadj ih =>
    have ht := circDist_triangle u' v' w'
    have hle := hadj.2
    have hmul : (d' + 1) * k = d' * k + k := Nat.succ_mul d' k
    omega

theorem reachCK_distCK_le {n k d : Nat} (hk : 1 ≤ k) {u v : Fin n}
    (hr : ReachCK n k d u v) : distCK n k u v ≤ d := by
  have hc := reachCK_circDist_le hr
  unfold distCK
  have h1 : circDist n u v + k - 1 < (d + 1) * k := by
    rw [Nat.succ_mul]; omega
  have h2 : (circDist n u v + k - 1) / k < d + 1 :=
    (Nat.div_lt_iff_lt_mul (by omega)).mpr h1
  omega

private theorem reachCK_addMod_cw {n k : Nat} (hk : 1 ≤ k) (hn : 2 * k + 1 ≤ n)
    (u : Fin n) : ∀ s : Nat, s ≤ n / 2 → ReachCK n k ((s + k - 1) / k) u (addMod n u s) := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro hs
    by_cases hs0 : s = 0
    · subst hs0
      have h0 : (0 + k - 1) / k = 0 := Nat.div_eq_of_lt (by omega)
      rw [h0, addMod_zero]
      exact ReachCK.refl u
    · by_cases hsk : s ≤ k
      · have h1 : (s + k - 1) / k = 1 := by
          have hlo : k ≤ s + k - 1 := by omega
          have hhi : s + k - 1 < 2 * k := by omega
          have hge : 1 ≤ (s + k - 1) / k := Nat.div_pos hlo (by omega)
          have hlt : (s + k - 1) / k < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hhi
          omega
        rw [h1]
        apply ReachCK.step (ReachCK.refl u)
        unfold adjCK
        rw [circDist_symm, circDist_addMod_self u s (by omega)]
        omega
      · have hprev := ih (s - k) (by omega) (by omega)
        have hdiv : (s + k - 1) / k = ((s - k) + k - 1) / k + 1 := by
          have heq : s + k - 1 = (s - k + k - 1) + k := by omega
          rw [heq, Nat.add_div_right _ (by omega)]
        rw [hdiv]
        apply ReachCK.step hprev
        unfold adjCK
        have heq : addMod n u s = addMod n (addMod n u (s - k)) k := by
          rw [addMod_add]
          congr 1
          omega
        rw [heq, circDist_symm, circDist_addMod_self _ k (by omega)]
        omega

private theorem reachCK_trans {n k d1 d2 : Nat} {a b c : Fin n}
    (h1 : ReachCK n k d1 a b) (h2 : ReachCK n k d2 b c) :
    ReachCK n k (d1 + d2) a c := by
  induction h2 with
  | refl _ => simpa using h1
  | step _ hadj ih => exact ReachCK.step (ih h1) hadj

private theorem reachCK_symm {n k d : Nat} {u v : Fin n} (hr : ReachCK n k d u v) :
    ReachCK n k d v u := by
  induction hr with
  | refl u => exact ReachCK.refl u
  | step _ hadj ih =>
    have h1 : ReachCK n k 1 _ _ :=
      ReachCK.step (ReachCK.refl _) ⟨by rw [circDist_symm]; exact hadj.1,
                                     by rw [circDist_symm]; exact hadj.2⟩
    have h2 := reachCK_trans h1 ih
    rwa [Nat.add_comm] at h2

/-- `distCK n k u v` is the exact shortest-path distance in `C_n(1, 2, ..., k)`. -/
theorem distCK_is_shortest_path {n k : Nat} (hk : 1 ≤ k) (hn : 2 * k + 1 ≤ n)
    (u v : Fin n) :
    ReachCK n k (distCK n k u v) u v ∧
    ∀ d : Nat, ReachCK n k d u v → distCK n k u v ≤ d := by
  refine ⟨?_, fun d hr => reachCK_distCK_le hk hr⟩
  unfold distCK circDist
  by_cases h : subMod n v u ≤ subMod n u v
  · have hmin : min (subMod n u v) (subMod n v u) = subMod n v u := by omega
    rw [hmin]
    have hle : subMod n v u ≤ n / 2 := by
      have := circDist_le_half u v
      unfold circDist at this
      omega
    have hr := reachCK_addMod_cw hk hn u (subMod n v u) hle
    rwa [addMod_subMod] at hr
  · have hmin : min (subMod n u v) (subMod n v u) = subMod n u v := by omega
    rw [hmin]
    have hle : subMod n u v ≤ n / 2 := by
      have := circDist_le_half u v
      unfold circDist at this
      omega
    have hr := reachCK_addMod_cw hk hn v (subMod n u v) hle
    rw [addMod_subMod] at hr
    exact reachCK_symm hr

/-! ### Finite counting and list helpers -/

theorem length_le_of_inj {α β : Type} [DecidableEq α] [DecidableEq β]
    (l1 : List α) (l2 : List β) (f : α → β)
    (hnodup : l1.Nodup)
    (hmem : ∀ x ∈ l1, f x ∈ l2)
    (hinj : ∀ x ∈ l1, ∀ y ∈ l1, f x = f y → x = y) :
    l1.length ≤ l2.length := by
  induction l1 generalizing l2 with
  | nil => simp
  | cons a t ih =>
    have ha_not_in_t : a ∉ t := (List.nodup_cons.mp hnodup).1
    have ht_nodup : t.Nodup := (List.nodup_cons.mp hnodup).2
    have hfa : f a ∈ l2 := hmem a (List.mem_cons_self ..)
    let l2' := l2.erase (f a)
    have hlen_erase : l2'.length + 1 = l2.length := by
      have hlt : 0 < l2.length := List.length_pos_of_mem hfa
      rw [List.length_erase_of_mem hfa]
      omega
    have hmem' : ∀ x ∈ t, f x ∈ l2' := by
      intro x hx
      have hne : f x ≠ f a := by
        intro heq
        have := hinj x (List.mem_cons_of_mem a hx) a (List.mem_cons_self ..) heq
        exact ha_not_in_t (this ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hmem x (List.mem_cons_of_mem a hx))
    have hinj' : ∀ x ∈ t, ∀ y ∈ t, f x = f y → x = y :=
      fun x hx y hy => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)
    have hih := ih l2' ht_nodup hmem' hinj'
    simp only [List.length_cons]
    omega

theorem length_filter_or_add_and {α : Type} (l : List α) (p q : α → Bool) :
    (l.filter (fun x => p x || q x)).length + (l.filter (fun x => p x && q x)).length =
    (l.filter p).length + (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases hp : p a <;> cases hq : q a <;> simp [hp, hq] <;> omega

theorem length_filter_or_le {α : Type} (l : List α) (p q : α → Bool) :
    (l.filter (fun x => p x || q x)).length ≤ (l.filter p).length + (l.filter q).length := by
  have h := length_filter_or_add_and l p q
  omega

theorem length_filter_add_not {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases hp : p a <;> simp [hp] <;> omega

theorem length_filter_mono {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = true → q x = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have iht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    cases hp : p a
    · cases hq : q a <;> simp [hp, hq] <;> omega
    · have hq : q a = true := h a (List.mem_cons_self ..) hp
      simp [hp, hq]
      omega

theorem length_filter_any_le {α β : Type} (l : List α) (W : List β) (p : β → α → Bool) :
    (l.filter (fun x => W.any (fun w => p w x))).length ≤
    (W.map (fun w => (l.filter (p w)).length)).sum := by
  induction W with
  | nil => simp
  | cons w ws ih =>
    simp only [List.any_cons, List.map_cons, List.sum_cons]
    have h1 := length_filter_or_le l (p w) (fun x => ws.any (fun w' => p w' x))
    omega

theorem sum_map_ite_succ {α : Type} (l : List α) (p : α → Bool) (f : α → Nat) :
    (l.map (fun x => if p x = true then f x + 1 else f x)).sum =
    (l.filter p).length + (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases hp : p a <;> simp [hp, ih] <;> omega

/-- Double counting of a boolean relation over two lists. -/
theorem sum_filter_comm {α β : Type} (A : List α) (B : List β) (R : α → β → Bool) :
    (A.map (fun a => (B.filter (R a)).length)).sum =
    (B.map (fun b => (A.filter (fun a => R a b)).length)).sum := by
  induction A with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    induction B with
    | nil => simp
    | cons b bs ihb =>
      simp only [List.map_cons, List.filter_nil, List.length_nil, List.sum_cons, Nat.zero_add]
      exact ihb
  | cons a as iha =>
    simp only [List.map_cons, List.sum_cons]
    rw [iha]
    have hstep :
        (B.map (fun b => ((a :: as).filter (fun x => R x b)).length)).sum =
        (B.filter (R a)).length + (B.map (fun b => (as.filter (fun x => R x b)).length)).sum := by
      have hcongr :
          B.map (fun b => ((a :: as).filter (fun x => R x b)).length) =
          B.map (fun b => if R a b = true then (as.filter (fun x => R x b)).length + 1
                          else (as.filter (fun x => R x b)).length) := by
        apply List.map_congr_left
        intro b _
        cases h : R a b <;> simp [h]
      rw [hcongr, sum_map_ite_succ]
    omega

/-- The sum of degrees of a symmetric irreflexive relation on a `Nodup` list is even. -/
theorem even_sum_symm_irrefl {α : Type} [DecidableEq α] (W : List α) (R : α → α → Bool)
    (hnodup : W.Nodup)
    (hsymm : ∀ a b, R a b = R b a)
    (hirrefl : ∀ a, R a a = false) :
    (W.map (fun a => (W.filter (R a)).length)).sum % 2 = 0 := by
  induction W with
  | nil => simp
  | cons a t ih =>
    have ht_nodup : t.Nodup := (List.nodup_cons.mp hnodup).2
    have iht := ih ht_nodup
    simp only [List.map_cons, List.sum_cons, List.filter_cons, hirrefl, Bool.false_eq_true, ↓reduceIte]
    have hcongr :
        t.map (fun b => (if R b a = true then a :: t.filter (R b) else t.filter (R b)).length) =
        t.map (fun b => if R b a = true then (t.filter (R b)).length + 1 else (t.filter (R b)).length) := by
      apply List.map_congr_left
      intro b _
      cases h : R b a <;> simp
    rw [hcongr, sum_map_ite_succ]
    have hsym_eq : (t.filter (fun b => R b a)).length = (t.filter (R a)).length := by
      congr 1
      apply List.filter_congr
      intro b _
      exact hsymm b a
    rw [hsym_eq]
    omega

/-- Counting `(List.finRange n).filter (fun x => decide (x ∈ W))` equals `W.length` for `W.Nodup`. -/
theorem length_finRange_filter_mem {n : Nat} (W : List (Fin n)) (hnodup : W.Nodup) :
    ((List.finRange n).filter (fun x => decide (x ∈ W))).length = W.length := by
  have h1 : W.length ≤ ((List.finRange n).filter (fun x => decide (x ∈ W))).length := by
    apply length_le_of_inj W _ id hnodup
    · intro x hx
      rw [List.mem_filter]
      exact ⟨List.mem_finRange x, decide_eq_true hx⟩
    · intro x _ y _ h; exact h
  have h2 : ((List.finRange n).filter (fun x => decide (x ∈ W))).length ≤ W.length := by
    apply length_le_of_inj _ W id (List.Pairwise.filter _ (List.nodup_finRange n))
    · intro x hx
      rw [List.mem_filter] at hx
      exact of_decide_eq_true hx.2
    · intro x _ y _ h; exact h
  omega

/-- Number of vertices outside `W` is `n - W.length`. -/
theorem length_finRange_filter_not_mem {n : Nat} (W : List (Fin n)) (hnodup : W.Nodup) :
    ((List.finRange n).filter (fun x => !decide (x ∈ W))).length = n - W.length := by
  have hadd := length_filter_add_not (List.finRange n) (fun x => decide (x ∈ W))
  rw [List.length_finRange, length_finRange_filter_mem W hnodup] at hadd
  omega

/-- Bijection `x ↦ addMod n x s` preserves filter length on `List.finRange n`. -/
theorem length_finRange_filter_addMod {n : Nat} (s : Nat) (p : Fin n → Bool) :
    ((List.finRange n).filter (fun x => p (addMod n x s))).length =
    ((List.finRange n).filter p).length := by
  have h1 : ((List.finRange n).filter (fun x => p (addMod n x s))).length ≤
      ((List.finRange n).filter p).length := by
    apply length_le_of_inj _ _ (fun x => addMod n x s)
      (List.Pairwise.filter _ (List.nodup_finRange n))
    · intro x hx
      rw [List.mem_filter] at hx ⊢
      exact ⟨List.mem_finRange _, hx.2⟩
    · intro x _ y _ heq
      exact addMod_inj s heq
  have h2 : ((List.finRange n).filter p).length ≤
      ((List.finRange n).filter (fun x => p (addMod n x s))).length := by
    let t := (n - s % n) % n
    apply length_le_of_inj _ _ (fun x => addMod n x t)
      (List.Pairwise.filter _ (List.nodup_finRange n))
    · intro x hx
      rw [List.mem_filter] at hx ⊢
      refine ⟨List.mem_finRange _, ?_⟩
      rw [addMod_cancel]
      exact hx.2
    · intro x _ y _ heq
      exact addMod_inj t heq
  omega

end CirculantMetricDim
