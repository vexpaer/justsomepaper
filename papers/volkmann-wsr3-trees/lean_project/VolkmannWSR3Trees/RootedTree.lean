/-!
# Rooted Tree Potential Proof of Volkmann's Conjecture (2021)

We prove that for every rooted tree `T` of order `n ≥ 2` and every weak signed
Roman 3-dominating function `f : V(T) → {-1, 1, 2}` (meaning `f(N[v]) ≥ 3` for
every vertex `v`), the total weight satisfies `5 * ω(f) ≥ 4 * n + 7`.

The proof uses an exact 9-entry potential table `φ(a, b)` for `a, b ∈ {-1, 1, 2}`
and linear multipliers `(λ_{-1}, λ_1, λ_2) = (4, 3, 1)` on arbitrary child lists.
-/

namespace VolkmannWSR3

/-- The three allowed vertex labels `{-1, 1, 2}`. -/
inductive Label where
  | neg : Label
  | one : Label
  | two : Label
  deriving DecidableEq, Repr

/-- Integer value of a vertex label. -/
def Label.val : Label → Int
  | .neg => -1
  | .one => 1
  | .two => 2

/-- A labeled rooted tree (arbitrary finite branching). -/
inductive LTree where
  | node (lbl : Label) (children : List LTree) : LTree

/-- Root label of an `LTree`. -/
def LTree.rootLabel : LTree → Label
  | .node lbl _ => lbl

/-- Children of the root of an `LTree`. -/
def LTree.children : LTree → List LTree
  | .node _ cs => cs

mutual
  /-- Number of vertices in a labeled rooted tree. -/
  def LTree.size : LTree → Nat
    | .node _ cs => 1 + LTree.sizeList cs

  /-- Total size of a list of labeled rooted trees. -/
  def LTree.sizeList : List LTree → Nat
    | [] => 0
    | t :: ts => t.size + LTree.sizeList ts
end

mutual
  /-- Total weight `ω(f) = ∑_{v} f(v)` of a labeled rooted tree. -/
  def LTree.weight : LTree → Int
    | .node lbl cs => lbl.val + LTree.weightList cs

  /-- Total weight of a list of labeled rooted trees. -/
  def LTree.weightList : List LTree → Int
    | [] => 0
    | t :: ts => t.weight + LTree.weightList ts
end

/-- Shifted weight `5 * ω(f) - 4 * n`. -/
def LTree.shiftedWeight (t : LTree) : Int :=
  5 * t.weight - 4 * (t.size : Int)

/-- Sum of root label values of a list of child subtrees. -/
def childValSum : List LTree → Int
  | [] => 0
  | t :: ts => t.rootLabel.val + childValSum ts

/-- Sum of shifted weights of a list of child subtrees. -/
def childShiftedSum : List LTree → Int
  | [] => 0
  | t :: ts => t.shiftedWeight + childShiftedSum ts

theorem shiftedWeight_node (lbl : Label) (cs : List LTree) :
    (LTree.node lbl cs).shiftedWeight = (5 * lbl.val - 4) + childShiftedSum cs := by
  unfold LTree.shiftedWeight LTree.weight LTree.size
  suffices h : 5 * LTree.weightList cs - 4 * (LTree.sizeList cs : Int) = childShiftedSum cs by
    omega
  induction cs with
  | nil => simp [LTree.weightList, LTree.sizeList, childShiftedSum]
  | cons t ts ih =>
    simp only [LTree.weightList, LTree.sizeList, childShiftedSum, LTree.shiftedWeight]
    omega

mutual
  /-- Validity of a non-root subtree given parent's label `p`. -/
  def ValidSubtree (p : Label) : LTree → Prop
    | .node lbl cs =>
        lbl.val + p.val + childValSum cs ≥ 3 ∧ ValidChildren lbl cs

  /-- Validity of every child subtree in a list under parent label `parent`. -/
  def ValidChildren (parent : Label) : List LTree → Prop
    | [] => True
    | t :: ts => ValidSubtree parent t ∧ ValidChildren parent ts
end

/-- Validity of a full rooted tree (no parent at the root). -/
def ValidRooted : LTree → Prop
  | .node lbl cs =>
      lbl.val + childValSum cs ≥ 3 ∧ ValidChildren lbl cs

/-- The exact 9-entry potential table `φ(a, b)` for `a = f(v)`, `b = f(parent(v))`. -/
def phi : Label → Label → Int
  | .neg, .neg => 15
  | .neg, .one => 7
  | .neg, .two => -1
  | .one, .neg => 13
  | .one, .one => 7
  | .one, .two => 1
  | .two, .neg => 8
  | .two, .one => 6
  | .two, .two => 5

/-- Sum of `phi c.rootLabel a` over a list of child subtrees. -/
def childPhiSum (a : Label) : List LTree → Int
  | [] => 0
  | t :: ts => phi t.rootLabel a + childPhiSum a ts

/-- Predicate stating every child in `cs` has root label `.two`. -/
def allTwo : List LTree → Prop
  | [] => True
  | t :: ts => t.rootLabel = .two ∧ allTwo ts

theorem allTwo_or_exists_nonTwo (cs : List LTree) :
    allTwo cs ∨ ∃ t ∈ cs, t.rootLabel ≠ .two := by
  induction cs with
  | nil => exact Or.inl trivial
  | cons t ts ih =>
    cases h : t.rootLabel with
    | two =>
      cases ih with
      | inl hall => exact Or.inl ⟨h, hall⟩
      | inr hex =>
        rcases hex with ⟨u, hu, hne⟩
        exact Or.inr ⟨u, List.mem_cons_of_mem t hu, hne⟩
    | neg =>
      exact Or.inr ⟨t, List.mem_cons_self .., by simp [h]⟩
    | one =>
      exact Or.inr ⟨t, List.mem_cons_self .., by simp [h]⟩

/-- When all children have label `2`, `childValSum cs = 2 * cs.length`. -/
theorem childValSum_allTwo {cs : List LTree} (h : allTwo cs) :
    childValSum cs = 2 * (cs.length : Int) := by
  induction cs with
  | nil => simp [childValSum]
  | cons t ts ih =>
    rcases h with ⟨ht, hts⟩
    simp [childValSum, ht, Label.val, ih hts]
    omega

/-- When all children have label `2`, `childPhiSum a cs = phi .two a * cs.length`. -/
theorem childPhiSum_allTwo (a : Label) {cs : List LTree} (h : allTwo cs) :
    childPhiSum a cs = phi .two a * (cs.length : Int) := by
  induction cs with
  | nil => simp [childPhiSum]
  | cons t ts ih =>
    rcases h with ⟨ht, hts⟩
    simp only [childPhiSum, ht, List.length_cons, ih hts]
    have hlen : ((ts.length + 1 : Nat) : Int) = (ts.length : Int) + 1 := by omega
    rw [hlen]
    cases a <;> simp [phi] <;> omega

/-- Linear multiplier lower bound for `a = .neg`: `childPhiSum .neg cs ≥ 4 * childValSum cs`. -/
theorem childPhiSum_neg_ge (cs : List LTree) :
    childPhiSum .neg cs ≥ 4 * childValSum cs := by
  induction cs with
  | nil => simp [childPhiSum, childValSum]
  | cons t ts ih =>
    simp only [childPhiSum, childValSum]
    cases t.rootLabel <;> simp [phi, Label.val] <;> omega

/-- Strengthened bound for `a = .neg` when some child is not labeled `2`: slack `+ 9`. -/
theorem childPhiSum_neg_ge_slack {cs : List LTree} (h : ∃ t ∈ cs, t.rootLabel ≠ .two) :
    childPhiSum .neg cs ≥ 4 * childValSum cs + 9 := by
  induction cs with
  | nil => rcases h with ⟨_, hmem, _⟩; cases hmem
  | cons t ts ih =>
    simp only [childPhiSum, childValSum]
    rcases h with ⟨u, hu, hne⟩
    cases hu with
    | head =>
      have hts := childPhiSum_neg_ge ts
      cases ht : t.rootLabel with
      | two => exact absurd ht hne
      | neg => simp [phi, Label.val]; omega
      | one => simp [phi, Label.val]; omega
    | tail _ hmem =>
      have hts := ih ⟨u, hmem, hne⟩
      cases t.rootLabel <;> simp [phi, Label.val] <;> omega

/-- Linear multiplier lower bound for `a = .one`: `childPhiSum .one cs ≥ 3 * childValSum cs`. -/
theorem childPhiSum_one_ge (cs : List LTree) :
    childPhiSum .one cs ≥ 3 * childValSum cs := by
  induction cs with
  | nil => simp [childPhiSum, childValSum]
  | cons t ts ih =>
    simp only [childPhiSum, childValSum]
    cases t.rootLabel <;> simp [phi, Label.val] <;> omega

/-- Strengthened bound for `a = .one` when some child is not labeled `2`: slack `+ 4`. -/
theorem childPhiSum_one_ge_slack {cs : List LTree} (h : ∃ t ∈ cs, t.rootLabel ≠ .two) :
    childPhiSum .one cs ≥ 3 * childValSum cs + 4 := by
  induction cs with
  | nil => rcases h with ⟨_, hmem, _⟩; cases hmem
  | cons t ts ih =>
    simp only [childPhiSum, childValSum]
    rcases h with ⟨u, hu, hne⟩
    cases hu with
    | head =>
      have hts := childPhiSum_one_ge ts
      cases ht : t.rootLabel with
      | two => exact absurd ht hne
      | neg => simp [phi, Label.val]; omega
      | one => simp [phi, Label.val]; omega
    | tail _ hmem =>
      have hts := ih ⟨u, hmem, hne⟩
      cases t.rootLabel <;> simp [phi, Label.val] <;> omega

/-- Non-negativity of `childPhiSum .one cs`. -/
theorem childPhiSum_one_nonneg (cs : List LTree) :
    childPhiSum .one cs ≥ 0 := by
  induction cs with
  | nil => simp [childPhiSum]
  | cons t ts ih =>
    simp only [childPhiSum]
    cases t.rootLabel <;> simp [phi] <;> omega

/-- Linear multiplier lower bound for `a = .two`: `childPhiSum .two cs ≥ childValSum cs`. -/
theorem childPhiSum_two_ge (cs : List LTree) :
    childPhiSum .two cs ≥ childValSum cs := by
  induction cs with
  | nil => simp [childPhiSum, childValSum]
  | cons t ts ih =>
    simp only [childPhiSum, childValSum]
    cases t.rootLabel <;> simp [phi, Label.val] <;> omega

/-- Step inequality: for any node `(a, cs)` valid under parent `p`,
    `(5 * a.val - 4) + childPhiSum a cs ≥ phi a p`. -/
theorem potential_step (a p : Label) (cs : List LTree)
    (hdom : a.val + p.val + childValSum cs ≥ 3) :
    (5 * a.val - 4) + childPhiSum a cs ≥ phi a p := by
  cases a with
  | neg =>
    cases p with
    | neg =>
      rcases allTwo_or_exists_nonTwo cs with hall | hex
      · have hv := childValSum_allTwo hall
        have hp := childPhiSum_allTwo .neg hall
        simp only [Label.val, phi] at *
        omega
      · have hs := childPhiSum_neg_ge_slack hex
        simp only [Label.val, phi] at *
        omega
    | one =>
      rcases allTwo_or_exists_nonTwo cs with hall | hex
      · have hv := childValSum_allTwo hall
        have hp := childPhiSum_allTwo .neg hall
        simp only [Label.val, phi] at *
        omega
      · have hs := childPhiSum_neg_ge_slack hex
        simp only [Label.val, phi] at *
        omega
    | two =>
      have hge := childPhiSum_neg_ge cs
      simp only [Label.val, phi] at *
      omega
  | one =>
    cases p with
    | neg =>
      rcases allTwo_or_exists_nonTwo cs with hall | hex
      · have hv := childValSum_allTwo hall
        have hp := childPhiSum_allTwo .one hall
        simp only [Label.val, phi] at *
        omega
      · have hs := childPhiSum_one_ge_slack hex
        simp only [Label.val, phi] at *
        omega
    | one =>
      rcases allTwo_or_exists_nonTwo cs with hall | hex
      · have hv := childValSum_allTwo hall
        have hp := childPhiSum_allTwo .one hall
        simp only [Label.val, phi] at *
        omega
      · have hs := childPhiSum_one_ge_slack hex
        simp only [Label.val, phi] at *
        omega
    | two =>
      have hnn := childPhiSum_one_nonneg cs
      simp only [Label.val, phi] at *
      omega
  | two =>
    have hge := childPhiSum_two_ge cs
    cases p <;> simp only [Label.val, phi] at * <;> omega

mutual
  /-- Potential lower bound on every valid non-root subtree. -/
  theorem subtree_potential_bound (p : Label) :
      (t : LTree) → ValidSubtree p t → t.shiftedWeight ≥ phi t.rootLabel p
    | .node lbl cs, hvalid => by
      rcases hvalid with ⟨hdom, hch⟩
      rw [shiftedWeight_node]
      have hsum := children_potential_bound lbl cs hch
      have hstep := potential_step lbl p cs hdom
      simp only [LTree.rootLabel]
      omega

  /-- Potential lower bound on every valid list of child subtrees. -/
  theorem children_potential_bound (a : Label) :
      (cs : List LTree) → ValidChildren a cs → childShiftedSum cs ≥ childPhiSum a cs
    | [], _ => by simp [childShiftedSum, childPhiSum]
    | c :: rest, hch => by
      rcases hch with ⟨hc, hrest⟩
      simp only [childShiftedSum, childPhiSum]
      have h1 := subtree_potential_bound a c hc
      have h2 := children_potential_bound a rest hrest
      omega
end

/-- Main theorem for rooted trees: every valid labeled rooted tree
    satisfies `5 * ω(f) ≥ 4 * n + 7` (validity at the root automatically forces `n ≥ 2`). -/
theorem rooted_tree_wsr3_bound (t : LTree) (hvalid : ValidRooted t) :
    5 * t.weight ≥ 4 * (t.size : Int) + 7 := by
  cases t with
  | node lbl cs =>
    rcases hvalid with ⟨hdom, hch⟩
    have hsw : (LTree.node lbl cs).shiftedWeight = (5 * lbl.val - 4) + childShiftedSum cs :=
      shiftedWeight_node lbl cs
    have hcs := children_potential_bound lbl cs hch
    have hroot : (5 * lbl.val - 4) + childPhiSum lbl cs ≥ 7 := by
      cases lbl with
      | neg =>
        have hge := childPhiSum_neg_ge cs
        simp only [Label.val] at *
        omega
      | one =>
        have hge := childPhiSum_one_ge cs
        simp only [Label.val] at *
        omega
      | two =>
        have hge := childPhiSum_two_ge cs
        simp only [Label.val] at *
        omega
    unfold LTree.shiftedWeight at hsw
    omega

end VolkmannWSR3
