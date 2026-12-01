import VolkmannWSR3Trees.SimpleGraphTree

/-!
# Infinite Extremal Family `T_t` Achieving Equality `γ_{sR}^3(T_t) = γ_{wsR}^3(T_t) = (4n + 7) / 5`

For every integer `t : Nat`, we construct an explicit finite tree `extremalTree t`
of order `n = 5 * t + 2` and an explicit signed Roman 3-dominating function
`extremalLabel t` of weight `4 * t + 3 = (4 * n + 7) / 5`.

Together with `volkmann_wsr3_tree_bound` and `volkmann_sr3_tree_bound`, this proves
that the bound `(4n + 7) / 5` is sharp for infinitely many trees for both weak signed
Roman 3-domination and signed Roman 3-domination.
-/

namespace VolkmannWSR3

/-- Parent index of any non-root vertex `v` (`v > 0`) in `T_t`.
    Always strictly smaller than `v`. -/
def parentIdx (v : Nat) : Nat :=
  if v ≤ 1 then 0
  else
    let r := (v - 2) % 5
    if r == 0 then 0          -- u_i = 2 + 5i     -> parent 0
    else if r == 1 then v - 1 -- w_i = 2 + 5i + 1 -> parent u_i
    else if r == 2 then v - 1 -- a_i = 2 + 5i + 2 -> parent w_i
    else if r == 3 then v - 2 -- b_i = 2 + 5i + 3 -> parent w_i
    else 0                    -- c_i = 2 + 5i + 4 -> parent 0

theorem parentIdx_lt {v : Nat} (hv : v > 0) : parentIdx v < v := by
  unfold parentIdx
  split
  · omega
  · dsimp only
    split
    · omega
    · split
      · omega
      · split
        · omega
        · split <;> omega

theorem parentIdx_of_mod {k : Nat} (hk : k ≥ 2) :
    ((k - 2) % 5 = 0 → parentIdx k = 0) ∧
    ((k - 2) % 5 = 1 → parentIdx k = k - 1) ∧
    ((k - 2) % 5 = 2 → parentIdx k = k - 1) ∧
    ((k - 2) % 5 = 3 → parentIdx k = k - 2) ∧
    ((k - 2) % 5 = 4 → parentIdx k = 0) := by
  have hgt1 : ¬ (k ≤ 1) := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro hm <;> unfold parentIdx <;> simp [hgt1, hm]

/-- Classification of `parentIdx u = v` for any `u ≥ 0` and `v ≥ 1`. -/
theorem parentIdx_eq_pos {u v : Nat} (hv : v ≥ 1) (h : parentIdx u = v) :
    u ≥ 2 ∧ (
      ((u - 2) % 5 = 1 ∧ u = v + 1) ∨
      ((u - 2) % 5 = 2 ∧ u = v + 1) ∨
      ((u - 2) % 5 = 3 ∧ u = v + 2)) := by
  by_cases hu1 : u ≤ 1
  · unfold parentIdx at h; simp [hu1] at h; omega
  · have hu2 : u ≥ 2 := by omega
    have hlt5 : (u - 2) % 5 < 5 := Nat.mod_lt _ (by omega)
    by_cases h0 : (u - 2) % 5 = 0
    · rw [(parentIdx_of_mod hu2).1 h0] at h; omega
    · by_cases h1 : (u - 2) % 5 = 1
      · rw [(parentIdx_of_mod hu2).2.1 h1] at h; exact ⟨hu2, Or.inl ⟨h1, by omega⟩⟩
      · by_cases h2 : (u - 2) % 5 = 2
        · rw [(parentIdx_of_mod hu2).2.2.1 h2] at h; exact ⟨hu2, Or.inr (Or.inl ⟨h2, by omega⟩)⟩
        · by_cases h3 : (u - 2) % 5 = 3
          · rw [(parentIdx_of_mod hu2).2.2.2.1 h3] at h; exact ⟨hu2, Or.inr (Or.inr ⟨h3, by omega⟩)⟩
          · have h4 : (u - 2) % 5 = 4 := by omega
            rw [(parentIdx_of_mod hu2).2.2.2.2 h4] at h; omega

/-- Adjacency predicate of `T_t` on `Fin (5 * t + 2)`. -/
def extremalAdj (t : Nat) (u v : Fin (5 * t + 2)) : Bool :=
  (u.val > 0 && parentIdx u.val == v.val) || (v.val > 0 && parentIdx v.val == u.val)

/-- The extremal tree `T_t` of order `5 * t + 2`. -/
def extremalTree (t : Nat) : SimpleGraph (5 * t + 2) where
  adj := extremalAdj t
  symm := by
    intro u v
    unfold extremalAdj
    exact Bool.or_comm _ _
  irrefl := by
    intro u
    unfold extremalAdj
    by_cases hu : u.val > 0
    · have hlt : parentIdx u.val < u.val := parentIdx_lt hu
      have hne : (parentIdx u.val == u.val) = false := beq_false_of_ne (by omega)
      simp [hu, hne]
    · have h0 : u.val = 0 := by omega
      simp [h0]

/-- Explicit optimal SR3DF/WSR3DF labeling on `T_t`. -/
def extremalLabel (t : Nat) (v : Fin (5 * t + 2)) : Label :=
  if v.val == 0 then .two
  else if v.val == 1 then .one
  else
    let r := (v.val - 2) % 5
    if r == 0 then .neg
    else if r == 1 then .two
    else .one

/-! ### Proof that `extremalTree t` is a tree (connected and acyclic) -/

theorem walk_to_root (t : Nat) :
    ∀ k (v : Fin (5 * t + 2)), v.val ≤ k → ∃ p, IsWalk (extremalTree t) v ⟨0, by omega⟩ p := by
  intro k
  induction k with
  | zero =>
    intro v hv
    have hv0 : v = ⟨0, by omega⟩ := Fin.ext (show v.val = 0 by omega)
    rw [hv0]
    exact ⟨[⟨0, by omega⟩], rfl, rfl, trivial⟩
  | succ k ih =>
    intro v hv
    by_cases hv0 : v.val = 0
    · have heq : v = ⟨0, by omega⟩ := Fin.ext hv0
      rw [heq]
      exact ⟨[⟨0, by omega⟩], rfl, rfl, trivial⟩
    · have hpos : v.val > 0 := by omega
      have hlt : parentIdx v.val < v.val := parentIdx_lt hpos
      let pv : Fin (5 * t + 2) := ⟨parentIdx v.val, by omega⟩
      rcases ih pv (by simp [pv]; omega) with ⟨q, hq⟩
      have hadj : (extremalTree t).adj v pv = true := by
        simp [extremalTree, extremalAdj, hpos, pv]
      refine ⟨v :: q, rfl, ?_, ?_⟩
      · cases q with
        | nil => simp [IsWalk] at hq
        | cons y ys => simpa using hq.2.1
      · cases q with
        | nil => simp [IsWalk] at hq
        | cons y ys =>
          have hy : y = pv := by simpa using hq.1
          subst hy
          exact ⟨hadj, hq.2.2⟩

theorem extremalTree_connected (t : Nat) : Connected (extremalTree t) := by
  intro u v
  rcases walk_to_root t u.val u (Nat.le_refl _) with ⟨pu, hpu⟩
  rcases walk_to_root t v.val v (Nat.le_refl _) with ⟨pv, hpv⟩
  have hpv_rev : IsWalk (extremalTree t) ⟨0, by omega⟩ v pv.reverse := by
    refine ⟨?_, ?_, isEdgeChain_reverse hpv.2.2⟩
    · rw [List.head?_reverse]; exact hpv.2.1
    · rw [List.getLast?_reverse]; exact hpv.1
  cases hpr : pv.reverse with
  | nil =>
    rw [hpr] at hpv_rev
    simp [IsWalk] at hpv_rev
  | cons z zs =>
    rw [hpr] at hpv_rev
    have hz : z = ⟨0, by omega⟩ := by simpa using hpv_rev.1
    rw [hz] at hpv_rev
    cases zs with
    | nil =>
      have hv0 : v = ⟨0, by omega⟩ := by simpa using hpv_rev.2.1.symm
      rw [hv0]
      exact ⟨pu, hpu⟩
    | cons w ws =>
      refine ⟨pu ++ w :: ws, ?_, ?_, ?_⟩
      · cases pu with
        | nil => simp [IsWalk] at hpu
        | cons a as => simpa using hpu.1
      · rw [getLast?_append_cons]
        simpa using hpv_rev.2.1
      · exact isEdgeChain_append hpu.2.2 hpv_rev.2.2.2 hpu.2.1 rfl hpv_rev.2.2.1

/-- Helper: every non-empty list of `Fin m` has a maximum element. -/
theorem exists_max_in_list {m : Nat} : ∀ (l : List (Fin m)), l ≠ [] →
    ∃ x ∈ l, ∀ y ∈ l, y.val ≤ x.val := by
  intro l hne
  induction l with
  | nil => exact absurd rfl hne
  | cons a as ih =>
    cases as with
    | nil =>
      refine ⟨a, List.mem_cons_self .., ?_⟩
      intro y hy
      rcases List.mem_singleton.mp hy with rfl
      exact Nat.le_refl _
    | cons b bs =>
      rcases ih (List.cons_ne_nil b bs) with ⟨x, hx, hmax⟩
      by_cases hax : a.val ≥ x.val
      · refine ⟨a, List.mem_cons_self .., ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact Nat.le_refl _
        · have := hmax y hy'; omega
      · refine ⟨x, List.mem_cons_of_mem a hx, ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · omega
        · exact hmax y hy'

/-- In any simple cycle `p` of length `≥ 3`, every vertex `m ∈ p` has two distinct
    neighbors `x, y ∈ p` in `G`. -/
theorem cycle_has_two_neighbors {n : Nat} {G : SimpleGraph n} {p : List (Fin n)}
    (hc : IsSimpleCycle G p) {m : Fin n} (hm : m ∈ p) :
    ∃ x y, x ∈ p ∧ y ∈ p ∧ x ≠ y ∧ G.adj m x = true ∧ G.adj m y = true := by
  rcases hc with ⟨hlen, hnd, hchain, u, v, hhead, hlast, hadj_vu⟩
  rcases List.append_of_mem hm with ⟨a, b, hp_eq⟩
  cases a with
  | nil =>
    cases b with
    | nil => rw [hp_eq] at hlen; simp at hlen
    | cons x b' =>
      cases b' with
      | nil => rw [hp_eq] at hlen; simp at hlen
      | cons y b'' =>
        have hmu : m = u := by rw [hp_eq] at hhead; simpa using hhead
        have hv_eq : (y :: b'').getLast? = some v := by
          rw [hp_eq] at hlast
          simpa using hlast
        have hv_mem : v ∈ y :: b'' := List.mem_of_getLast? hv_eq
        have hxv : x ≠ v := by
          rw [hp_eq, List.nil_append, List.nodup_cons, List.nodup_cons] at hnd
          intro h; subst h; exact hnd.2.1 hv_mem
        have hadj_mx : G.adj m x = true := by
          rw [hp_eq] at hchain; exact hchain.1
        have hadj_mv : G.adj m v = true := by
          rw [hmu, G.symm]; exact hadj_vu
        refine ⟨x, v, ?_, ?_, hxv, hadj_mx, hadj_mv⟩
        · rw [hp_eq]; exact List.mem_cons_of_mem m (List.mem_cons_self ..)
        · rw [hp_eq]; exact List.mem_cons_of_mem m (List.mem_cons_of_mem x hv_mem)
  | cons a₀ as =>
    cases b with
    | nil =>
      have hmv : m = v := by
        rw [hp_eq] at hlast
        have h1 : (a₀ :: as ++ [m]).getLast? = some m := by
          simpa [List.cons_append] using getLast?_append_cons (a₀ :: as) m []
        rw [h1] at hlast
        injection hlast
      have ha₀u : a₀ = u := by rw [hp_eq] at hhead; simpa using hhead
      cases as with
      | nil => rw [hp_eq] at hlen; simp at hlen
      | cons a₁ as' =>
        have hlast_a : ∃ w, (a₁ :: as').getLast? = some w := by
          have hne : a₁ :: as' ≠ [] := List.cons_ne_nil _ _
          exact ⟨(a₁ :: as').getLast hne, List.getLast?_eq_some_getLast hne⟩
        rcases hlast_a with ⟨w, hw⟩
        have hw_mem : w ∈ a₁ :: as' := List.mem_of_getLast? hw
        have ha₀w : a₀ ≠ w := by
          rw [hp_eq] at hnd
          rw [List.cons_append, List.nodup_cons] at hnd
          intro h; subst h
          exact hnd.1 (List.mem_append_left _ hw_mem)
        have hadj_wm : G.adj w m = true := by
          rw [hp_eq] at hchain
          have hrev := isEdgeChain_reverse hchain
          rw [List.reverse_append] at hrev
          have hhead_rev : (a₀ :: a₁ :: as').reverse.head? = some w := by
            rw [List.head?_reverse]
            simpa using hw
          cases hr : (a₀ :: a₁ :: as').reverse with
          | nil => rw [hr] at hhead_rev; simp at hhead_rev
          | cons r rs =>
            rw [hr] at hhead_rev hrev
            simp at hhead_rev
            subst hhead_rev
            rw [G.symm]
            exact hrev.1
        have hadj_mu : G.adj m u = true := by rw [hmv]; exact hadj_vu
        refine ⟨u, w, ?_, ?_, ?_, hadj_mu, by rw [G.symm]; exact hadj_wm⟩
        · rw [hp_eq, ← ha₀u]; exact List.mem_cons_self ..
        · rw [hp_eq]; exact List.mem_append_left _ (List.mem_cons_of_mem a₀ hw_mem)
        · rw [← ha₀u]; exact ha₀w
    | cons x bs =>
      have hlast_a : ∃ w, (a₀ :: as).getLast? = some w :=
        ⟨(a₀ :: as).getLast (List.cons_ne_nil _ _), List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)⟩
      rcases hlast_a with ⟨w, hw⟩
      have hw_mem : w ∈ a₀ :: as := List.mem_of_getLast? hw
      have hwx : w ≠ x := by
        rw [hp_eq, List.nodup_append] at hnd
        intro h; subst h
        exact hnd.2.2 w hw_mem w (List.mem_cons_of_mem m (List.mem_cons_self ..)) rfl
      have hadj_mx : G.adj m x = true := by
        rw [hp_eq] at hchain
        exact (isEdgeChain_right hchain).1
      have hadj_wm : G.adj w m = true := by
        rw [hp_eq] at hchain
        have heq : (a₀ :: as) ++ m :: x :: bs = ((a₀ :: as) ++ [m]) ++ (x :: bs) := by
          simp [List.append_assoc]
        rw [heq] at hchain
        have hleft := isEdgeChain_left hchain
        have hrev := isEdgeChain_reverse hleft
        rw [List.reverse_append] at hrev
        have hhead_rev : (a₀ :: as).reverse.head? = some w := by
          rw [List.head?_reverse]; exact hw
        cases hr : (a₀ :: as).reverse with
        | nil => rw [hr] at hhead_rev; simp at hhead_rev
        | cons r rs =>
          rw [hr] at hhead_rev hrev
          simp at hhead_rev
          subst hhead_rev
          rw [G.symm]
          exact hrev.1
      refine ⟨w, x, ?_, ?_, hwx, by rw [G.symm]; exact hadj_wm, hadj_mx⟩
      · rw [hp_eq]; exact List.mem_append_left _ hw_mem
      · rw [hp_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem m (List.mem_cons_self ..))

theorem extremalTree_acyclic (t : Nat) : Acyclic (extremalTree t) := by
  intro p hc
  have hne : p ≠ [] := by
    have := hc.1
    intro h; subst h; simp at this
  rcases exists_max_in_list p hne with ⟨m, hm, hmax⟩
  rcases cycle_has_two_neighbors hc hm with ⟨x, y, hx, hy, hxy, hadj_mx, hadj_my⟩
  have hx_lt : x.val < m.val := by
    have hle := hmax x hx
    have hne_xm : x ≠ m := by
      intro h; subst h; rw [(extremalTree t).irrefl] at hadj_mx; cases hadj_mx
    have : x.val ≠ m.val := fun h => hne_xm (Fin.ext h)
    omega
  have hy_lt : y.val < m.val := by
    have hle := hmax y hy
    have hne_ym : y ≠ m := by
      intro h; subst h; rw [(extremalTree t).irrefl] at hadj_my; cases hadj_my
    have : y.val ≠ m.val := fun h => hne_ym (Fin.ext h)
    omega
  have hpx : parentIdx m.val = x.val := by
    simp only [extremalTree, extremalAdj, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at hadj_mx
    rcases hadj_mx with ⟨_, h⟩ | ⟨hxpos, h⟩
    · exact h
    · have := parentIdx_lt hxpos; omega
  have hpy : parentIdx m.val = y.val := by
    simp only [extremalTree, extremalAdj, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at hadj_my
    rcases hadj_my with ⟨_, h⟩ | ⟨hypos, h⟩
    · exact h
    · have := parentIdx_lt hypos; omega
  exact hxy (Fin.ext (hpx.symm.trans hpy))

theorem extremalTree_isTree (t : Nat) : IsTree (extremalTree t) :=
  ⟨extremalTree_connected t, extremalTree_acyclic t⟩

/-! ### Proof that `extremalLabel t` is a valid SR3DF of weight `4 * t + 3` -/

/-- Sum of `g 0 + ... + g (m - 1)`. -/
def sumRange (m : Nat) (g : Nat → Int) : Int :=
  match m with
  | 0 => 0
  | k + 1 => sumRange k g + g k

theorem sumRange_add5 (k : Nat) (g : Nat → Int) :
    sumRange (k + 5) g = sumRange k g + g k + g (k + 1) + g (k + 2) + g (k + 3) + g (k + 4) := by
  simp [sumRange]

theorem sumInt_finRange_eq_sumRange {m : Nat} (f : Fin m → Int) (g : Nat → Int)
    (hfg : ∀ x : Fin m, f x = g x.val) :
    sumInt f (List.finRange m) = sumRange m g := by
  induction m with
  | zero => simp [List.finRange, sumInt, sumRange]
  | succ m ih =>
    rw [List.finRange_succ_last, sumInt_append]
    have hmap : sumInt f ((List.finRange m).map Fin.castSucc) =
        sumInt (fun x : Fin m => f x.castSucc) (List.finRange m) := by
      generalize List.finRange m = xs
      induction xs with
      | nil => rfl
      | cons a as iha => simp [sumInt, iha]
    rw [hmap]
    have hih := ih (fun x : Fin m => f x.castSucc) (fun x => hfg x.castSucc)
    rw [hih]
    have hlast : f (Fin.last m) = g m := hfg (Fin.last m)
    simp only [sumInt, sumRange, hlast]
    omega

theorem sumInt_filter_finRange_eq {m : Nat} (p : Fin m → Bool) (f : Fin m → Int) (g : Nat → Int)
    (hfg : ∀ x : Fin m, (if p x then f x else 0) = g x.val) :
    sumInt f ((List.finRange m).filter p) = sumRange m g := by
  have hfilt : ∀ (xs : List (Fin m)),
      sumInt f (xs.filter p) = sumInt (fun x => if p x then f x else 0) xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons a as iha =>
      cases hpa : p a <;> simp [List.filter, hpa, sumInt, iha]
  rw [hfilt]
  exact sumInt_finRange_eq_sumRange (fun x => if p x then f x else 0) g hfg

/-- Label value as a function of raw vertex index `k : Nat`. -/
def extValNat (k : Nat) : Int :=
  if k == 0 then 2
  else if k == 1 then 1
  else
    let r := (k - 2) % 5
    if r == 0 then -1
    else if r == 1 then 2
    else 1

theorem extremalLabel_val (t : Nat) (v : Fin (5 * t + 2)) :
    (extremalLabel t v).val = extValNat v.val := by
  unfold extremalLabel extValNat
  split
  · rfl
  · split
    · rfl
    · dsimp only
      split
      · rfl
      · split <;> rfl

theorem extValNat_of_mod {k : Nat} (hk : k ≥ 2) :
    ((k - 2) % 5 = 0 → extValNat k = -1) ∧
    ((k - 2) % 5 = 1 → extValNat k = 2) ∧
    ((k - 2) % 5 = 2 → extValNat k = 1) ∧
    ((k - 2) % 5 = 3 → extValNat k = 1) ∧
    ((k - 2) % 5 = 4 → extValNat k = 1) := by
  have hne0 : (k == 0) = false := beq_false_of_ne (by omega)
  have hne1 : (k == 1) = false := beq_false_of_ne (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro hm <;> unfold extValNat <;> simp [hne0, hne1, hm]

/-- Total weight of `extremalLabel t` is `4 * t + 3`. -/
theorem extremalLabel_weight (t : Nat) :
    graphWeight (extremalLabel t) = 4 * (t : Int) + 3 := by
  unfold graphWeight
  rw [sumInt_finRange_eq_sumRange _ extValNat (extremalLabel_val t)]
  induction t with
  | zero =>
    simp [sumRange, extValNat]
  | succ t ih =>
    have hstep : 5 * (t + 1) + 2 = (5 * t + 2) + 5 := by omega
    rw [hstep, sumRange_add5]
    have h0 : extValNat (5 * t + 2) = -1 := (extValNat_of_mod (by omega)).1 (by omega)
    have h1 : extValNat (5 * t + 2 + 1) = 2 := (extValNat_of_mod (by omega)).2.1 (by omega)
    have h2 : extValNat (5 * t + 2 + 2) = 1 := (extValNat_of_mod (by omega)).2.2.1 (by omega)
    have h3 : extValNat (5 * t + 2 + 3) = 1 := (extValNat_of_mod (by omega)).2.2.2.1 (by omega)
    have h4 : extValNat (5 * t + 2 + 4) = 1 := (extValNat_of_mod (by omega)).2.2.2.2 (by omega)
    rw [ih, h0, h1, h2, h3, h4]
    omega

/-- Helper: sum over `neighbors G v` equals sum over any `Nodup` list `S` with the same elements. -/
theorem sumInt_neighbors_eq {m : Nat} (G : SimpleGraph m) (f : Fin m → Label) (v : Fin m)
    (S : List (Fin m)) (hS_nd : S.Nodup)
    (hS_eq : ∀ u : Fin m, u ∈ S ↔ G.adj v u = true) :
    sumInt (fun u => (f u).val) (neighbors G v) = sumInt (fun u => (f u).val) S := by
  have hnd₁ : (neighbors G v).Nodup := (List.nodup_finRange m).filter _
  have heq : ∀ u : Fin m, u ∈ neighbors G v ↔ u ∈ S := by
    intro u
    simp only [neighbors, List.mem_filter, List.mem_finRange, true_and]
    exact (hS_eq u).symm
  exact (nodup_equiv_length_and_sum (fun u => (f u).val) hnd₁ hS_nd heq).2

/-- Neighbors of root `0` in `T_t` sum to `1`. -/
theorem root_nbr_sum (t : Nat) :
    sumInt (fun u => (extremalLabel t u).val) (neighbors (extremalTree t) ⟨0, by omega⟩) = 1 := by
  let g : Nat → Int := fun k =>
    if k > 0 && parentIdx k == 0 then extValNat k else 0
  have hfg : ∀ x : Fin (5 * t + 2),
      (if (extremalTree t).adj ⟨0, by omega⟩ x then (extremalLabel t x).val else 0) = g x.val := by
    intro x
    simp only [extremalTree, extremalAdj, extremalLabel_val, g]
    have h0 : ¬ (0 > 0) := by omega
    simp [h0]
  unfold neighbors
  rw [sumInt_filter_finRange_eq _ _ g hfg]
  clear hfg
  induction t with
  | zero =>
    simp [sumRange, g, parentIdx, extValNat]
  | succ t ih =>
    have hstep : 5 * (t + 1) + 2 = (5 * t + 2) + 5 := by omega
    rw [hstep, sumRange_add5]
    have h0 : g (5 * t + 2) = -1 := by
      have hp : parentIdx (5 * t + 2) = 0 := (parentIdx_of_mod (by omega)).1 (by omega)
      have hv : extValNat (5 * t + 2) = -1 := (extValNat_of_mod (by omega)).1 (by omega)
      simp [g, show 5 * t + 2 > 0 by omega, hp, hv]
    have h1 : g (5 * t + 2 + 1) = 0 := by
      have hp : parentIdx (5 * t + 2 + 1) = 5 * t + 2 := (parentIdx_of_mod (by omega)).2.1 (by omega)
      unfold g; rw [hp]; simp
    have h2 : g (5 * t + 2 + 2) = 0 := by
      have hp : parentIdx (5 * t + 2 + 2) = 5 * t + 3 := (parentIdx_of_mod (by omega)).2.2.1 (by omega)
      unfold g; rw [hp]; simp
    have h3 : g (5 * t + 2 + 3) = 0 := by
      have hp : parentIdx (5 * t + 2 + 3) = 5 * t + 3 := (parentIdx_of_mod (by omega)).2.2.2.1 (by omega)
      unfold g; rw [hp]; simp
    have h4 : g (5 * t + 2 + 4) = 1 := by
      have hp : parentIdx (5 * t + 2 + 4) = 0 := (parentIdx_of_mod (by omega)).2.2.2.2 (by omega)
      have hv : extValNat (5 * t + 2 + 4) = 1 := (extValNat_of_mod (by omega)).2.2.2.2 (by omega)
      simp [g, show 5 * t + 2 + 4 > 0 by omega, hp, hv]
    rw [ih, h0, h1, h2, h3, h4]
    omega

/-- `extremalLabel t` is a valid WSR3DF on `extremalTree t`. -/
theorem extremalLabel_isWSR3DF (t : Nat) :
    IsWSR3DF (extremalTree t) (extremalLabel t) := by
  intro v
  unfold closedNbrSum
  by_cases hv0 : v.val = 0
  · have hv_eq : v = ⟨0, by omega⟩ := Fin.ext hv0
    rw [hv_eq, root_nbr_sum t]
    simp [extremalLabel, Label.val]
  · by_cases hv1 : v.val = 1
    · have hv_eq : v = ⟨1, by omega⟩ := Fin.ext hv1
      rw [hv_eq]
      have hnbr := sumInt_neighbors_eq (extremalTree t) (extremalLabel t) ⟨1, by omega⟩
        [⟨0, by omega⟩] (by simp) (by
        intro u
        simp only [List.mem_singleton, extremalTree, extremalAdj, Bool.or_eq_true, Bool.and_eq_true,
          decide_eq_true_eq, beq_iff_eq]
        constructor
        · rintro rfl; left; exact ⟨by omega, by simp [parentIdx]⟩
        · rintro (⟨_, h⟩ | ⟨_, h⟩)
          · apply Fin.ext; simp [parentIdx] at h; exact h.symm
          · rcases parentIdx_eq_pos (by omega) h with ⟨_, ⟨hm, heq⟩ | ⟨hm, heq⟩ | ⟨hm, heq⟩⟩ <;> omega)
      rw [hnbr]
      simp [sumInt, extremalLabel, Label.val]
    · have hv2 : v.val ≥ 2 := by omega
      have hv_lt : v.val < 5 * t + 2 := v.isLt
      by_cases hr0 : (v.val - 2) % 5 = 0
      · -- `u_i`: neighbors are `0` (val 2) and `v + 1` (val 2)
        have hlt1 : v.val + 1 < 5 * t + 2 := by omega
        let w : Fin (5 * t + 2) := ⟨v.val + 1, hlt1⟩
        let r0 : Fin (5 * t + 2) := ⟨0, by omega⟩
        have hS_nd : ([r0, w] : List (Fin (5 * t + 2))).Nodup := by
          simp [r0, w]
        have hnbr := sumInt_neighbors_eq (extremalTree t) (extremalLabel t) v [r0, w] hS_nd (by
          intro u
          simp only [List.mem_cons, List.not_mem_nil, or_false, extremalTree, extremalAdj,
            Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
          constructor
          · rintro (rfl | rfl)
            · left; exact ⟨by omega, (parentIdx_of_mod hv2).1 hr0⟩
            · right; exact ⟨by show v.val + 1 > 0; omega,
                (parentIdx_of_mod (show v.val + 1 ≥ 2 by omega)).2.1 (by omega)⟩
          · rintro (⟨_, h⟩ | ⟨_, h⟩)
            · left; apply Fin.ext; rw [(parentIdx_of_mod hv2).1 hr0] at h; exact h.symm
            · rcases parentIdx_eq_pos (by omega) h with ⟨_, ⟨hm, heq⟩ | ⟨hm, heq⟩ | ⟨hm, heq⟩⟩
              · right; apply Fin.ext; show u.val = v.val + 1; exact heq
              · omega
              · omega)
        rw [hnbr]
        simp only [sumInt, extremalLabel_val]
        have hv_val : extValNat v.val = -1 := (extValNat_of_mod hv2).1 hr0
        have hr0_val : extValNat r0.val = 2 := by simp [r0, extValNat]
        have hw_val : extValNat w.val = 2 :=
          (extValNat_of_mod (show v.val + 1 ≥ 2 by omega)).2.1 (by omega)
        rw [hv_val, hr0_val, hw_val]
        omega
      · by_cases hr1 : (v.val - 2) % 5 = 1
        · -- `w_i`: neighbors are `v - 1` (val -1), `v + 1` (val 1), `v + 2` (val 1)
          let u0 : Fin (5 * t + 2) := ⟨v.val - 1, by omega⟩
          let a0 : Fin (5 * t + 2) := ⟨v.val + 1, by omega⟩
          let b0 : Fin (5 * t + 2) := ⟨v.val + 2, by omega⟩
          have hS_nd : ([u0, a0, b0] : List (Fin (5 * t + 2))).Nodup := by
            rw [List.nodup_cons, List.nodup_cons]
            refine ⟨?_, ?_, by simp⟩
            · simp only [List.mem_cons, List.not_mem_nil, or_false]
              rintro (h | h) <;> have := congrArg Fin.val h <;> simp [u0, a0, b0] at this <;> omega
            · simp only [List.mem_singleton]
              intro h; have := congrArg Fin.val h; simp [a0, b0] at this
          have hnbr := sumInt_neighbors_eq (extremalTree t) (extremalLabel t) v [u0, a0, b0] hS_nd (by
            intro u
            simp only [List.mem_cons, List.not_mem_nil, or_false, extremalTree, extremalAdj,
              Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
            constructor
            · rintro (rfl | rfl | rfl)
              · left; exact ⟨by omega, (parentIdx_of_mod hv2).2.1 hr1⟩
              · right; exact ⟨by show v.val + 1 > 0; omega,
                  (parentIdx_of_mod (show v.val + 1 ≥ 2 by omega)).2.2.1 (by omega)⟩
              · right; exact ⟨by show v.val + 2 > 0; omega,
                  (parentIdx_of_mod (show v.val + 2 ≥ 2 by omega)).2.2.2.1 (by omega)⟩
            · rintro (⟨_, h⟩ | ⟨_, h⟩)
              · left; apply Fin.ext; rw [(parentIdx_of_mod hv2).2.1 hr1] at h; show u.val = v.val - 1; omega
              · rcases parentIdx_eq_pos (by omega) h with ⟨_, ⟨hm, heq⟩ | ⟨hm, heq⟩ | ⟨hm, heq⟩⟩
                · omega
                · right; left; apply Fin.ext; show u.val = v.val + 1; exact heq
                · right; right; apply Fin.ext; show u.val = v.val + 2; exact heq)
          rw [hnbr]
          simp only [sumInt, extremalLabel_val]
          have hv_val : extValNat v.val = 2 := (extValNat_of_mod hv2).2.1 hr1
          have hu_val : extValNat u0.val = -1 :=
            (extValNat_of_mod (show v.val - 1 ≥ 2 by omega)).1 (by omega)
          have ha_val : extValNat a0.val = 1 :=
            (extValNat_of_mod (show v.val + 1 ≥ 2 by omega)).2.2.1 (by omega)
          have hb_val : extValNat b0.val = 1 :=
            (extValNat_of_mod (show v.val + 2 ≥ 2 by omega)).2.2.2.1 (by omega)
          rw [hv_val, hu_val, ha_val, hb_val]
          omega
        · by_cases hr2 : (v.val - 2) % 5 = 2
          · -- `a_i`: unique neighbor `v - 1` (val 2)
            let w0 : Fin (5 * t + 2) := ⟨v.val - 1, by omega⟩
            have hnbr := sumInt_neighbors_eq (extremalTree t) (extremalLabel t) v [w0] (by simp) (by
              intro u
              simp only [List.mem_singleton, extremalTree, extremalAdj, Bool.or_eq_true,
                Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
              constructor
              · rintro rfl; left; exact ⟨by omega, (parentIdx_of_mod hv2).2.2.1 hr2⟩
              · rintro (⟨_, h⟩ | ⟨_, h⟩)
                · apply Fin.ext; rw [(parentIdx_of_mod hv2).2.2.1 hr2] at h; show u.val = v.val - 1; omega
                · rcases parentIdx_eq_pos (by omega) h with ⟨_, ⟨hm, heq⟩ | ⟨hm, heq⟩ | ⟨hm, heq⟩⟩ <;> omega)
            rw [hnbr]
            simp only [sumInt, extremalLabel_val]
            have hv_val : extValNat v.val = 1 := (extValNat_of_mod hv2).2.2.1 hr2
            have hw_val : extValNat w0.val = 2 :=
              (extValNat_of_mod (show v.val - 1 ≥ 2 by omega)).2.1 (by omega)
            rw [hv_val, hw_val]
            omega
          · by_cases hr3 : (v.val - 2) % 5 = 3
            · -- `b_i`: unique neighbor `v - 2` (val 2)
              let w0 : Fin (5 * t + 2) := ⟨v.val - 2, by omega⟩
              have hnbr := sumInt_neighbors_eq (extremalTree t) (extremalLabel t) v [w0] (by simp) (by
                intro u
                simp only [List.mem_singleton, extremalTree, extremalAdj, Bool.or_eq_true,
                  Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
                constructor
                · rintro rfl; left; exact ⟨by omega, (parentIdx_of_mod hv2).2.2.2.1 hr3⟩
                · rintro (⟨_, h⟩ | ⟨_, h⟩)
                  · apply Fin.ext; rw [(parentIdx_of_mod hv2).2.2.2.1 hr3] at h; show u.val = v.val - 2; omega
                  · rcases parentIdx_eq_pos (by omega) h with ⟨_, ⟨hm, heq⟩ | ⟨hm, heq⟩ | ⟨hm, heq⟩⟩ <;> omega)
              rw [hnbr]
              simp only [sumInt, extremalLabel_val]
              have hv_val : extValNat v.val = 1 := (extValNat_of_mod hv2).2.2.2.1 hr3
              have hw_val : extValNat w0.val = 2 :=
                (extValNat_of_mod (show v.val - 2 ≥ 2 by omega)).2.1 (by omega)
              rw [hv_val, hw_val]
              omega
            · -- `c_i` (`r = 4`): unique neighbor `0` (val 2)
              have hr4 : (v.val - 2) % 5 = 4 := by omega
              let r0 : Fin (5 * t + 2) := ⟨0, by omega⟩
              have hnbr := sumInt_neighbors_eq (extremalTree t) (extremalLabel t) v [r0] (by simp) (by
                intro u
                simp only [List.mem_singleton, extremalTree, extremalAdj, Bool.or_eq_true,
                  Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
                constructor
                · rintro rfl; left; exact ⟨by omega, (parentIdx_of_mod hv2).2.2.2.2 hr4⟩
                · rintro (⟨_, h⟩ | ⟨_, h⟩)
                  · apply Fin.ext; rw [(parentIdx_of_mod hv2).2.2.2.2 hr4] at h; exact h.symm
                  · rcases parentIdx_eq_pos (by omega) h with ⟨_, ⟨hm, heq⟩ | ⟨hm, heq⟩ | ⟨hm, heq⟩⟩ <;> omega)
              rw [hnbr]
              simp only [sumInt, extremalLabel_val]
              have hv_val : extValNat v.val = 1 := (extValNat_of_mod hv2).2.2.2.2 hr4
              have hr0_val : extValNat r0.val = 2 := by simp [r0, extValNat]
              rw [hv_val, hr0_val]
              omega

/-- `extremalLabel t` is in fact a valid SR3DF (every `-1` vertex is adjacent to root `0` of label `2`). -/
theorem extremalLabel_isSR3DF (t : Nat) :
    IsSR3DF (extremalTree t) (extremalLabel t) := by
  refine ⟨extremalLabel_isWSR3DF t, ?_⟩
  intro v hv
  refine ⟨⟨0, by omega⟩, ?_, ?_⟩
  · unfold extremalLabel at hv
    have hv0 : v.val ≠ 0 := by intro h; simp [h] at hv
    have hv1 : v.val ≠ 1 := by intro h; simp [h] at hv
    have hr0 : (v.val - 2) % 5 = 0 := by
      have hne0 : (v.val == 0) = false := beq_false_of_ne hv0
      have hne1 : (v.val == 1) = false := beq_false_of_ne hv1
      simp only [hne0, hne1, Bool.false_eq_true, ↓reduceIte] at hv
      by_cases h : (v.val - 2) % 5 = 0
      · exact h
      · have hne : ((v.val - 2) % 5 == 0) = false := beq_false_of_ne h
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at hv
        split at hv <;> cases hv
    simp only [extremalTree, extremalAdj, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    left
    exact ⟨by omega, (parentIdx_of_mod (by omega)).1 hr0⟩
  · simp [extremalLabel]

/-- **Sharpness Theorem**: For every `t : Nat`, the tree `T_t` of order `n = 5 * t + 2`
    admits an SR3DF (hence also WSR3DF) achieving exact equality `5 * ω(f) = 4 * n + 7`. -/
theorem extremal_sharpness (t : Nat) :
    IsTree (extremalTree t) ∧
    IsSR3DF (extremalTree t) (extremalLabel t) ∧
    5 * graphWeight (extremalLabel t) = 4 * ((5 * t + 2 : Nat) : Int) + 7 := by
  refine ⟨extremalTree_isTree t, extremalLabel_isSR3DF t, ?_⟩
  rw [extremalLabel_weight t]
  omega

end VolkmannWSR3
