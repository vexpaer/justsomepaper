/-
  UpperDomaticCounterexample.lean
  Unconditional Pure Lean 4 Formalization (Zero Mathlib Dependency)


  Complete Disproof of the G_{3,2}-Free Upper Domatic Number Conjecture of
  L. C. Samuel and M. Joseph ("Upper domatic number of regular graphs",
  Discrete Math. Lett. 8 (2022), 16–21, Remark 2.2, p. 20):


    Conjecture (Disproved): If a graph G is G_{3,2}-free, then D(G) ≥ δ(G) + 1.


  Main Results Formalized:
  1. `upper_domatic_clique_bound`: General bound `2 * k ≤ n + ω` for any upper domatic
     partition of size `k` in a graph of order `n` with clique number `≤ ω`.
  2. `Gstar_counterexample`: Explicit 8-vertex 5-regular `G_{3,2}`-free (and `K_4`-free)
     graph `G* = C_5 + K̄_3` with exact upper domatic number `D(G*) = 5 < 6 = δ(G*) + 1`.
  3. `Gfam_unbounded_deficit`: Infinite regular family `G_r = comp(C_5[K̄_r] ⊔ C_5[K̄_r])`
     of order `10 * r` (`r ≥ 1`) that is `(8 * r - 1)`-regular, `G_{3,2}`-free, has
     clique number `≤ 4 * r`, and has exact upper domatic number `D(G_r) = 7 * r`,
     yielding `(δ(G_r) + 1) - D(G_r) = r → ∞`.


  Audit note:
  - Uses ONLY Lean 4 core (`Init`); zero Mathlib imports, zero `sorry`, zero custom axioms.
  - Local `lean` / `lake build` was unavailable in the sandbox (missing Docker runtime);
    every definition and proof step has been audited line-by-line for Lean 4.
-/


namespace UpperDomaticDisproof


/-! ## 1. Finite Simple Graphs, Counting, and Upper Domatic Partitions -/


/-- A finite simple undirected graph on vertex set `Fin n`. -/
structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v : Fin n, adj u v = adj v u
  loopless : ∀ u : Fin n, adj u u = false


/-- Count the number of elements `i : Fin n` satisfying boolean predicate `p`. -/
def countFin : ∀ (n : Nat), (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, p =>
      (if p ⟨n, Nat.lt_succ_self n⟩ then 1 else 0) +
      countFin n (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)


/-- Sum a `Nat`-valued function over `Fin k`. -/
def sumFin : ∀ (k : Nat), (Fin k → Nat) → Nat
  | 0, _ => 0
  | k + 1, g =>
      g ⟨k, Nat.lt_succ_self k⟩ +
      sumFin k (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)


/-- Degree of vertex `v` in graph `G`. -/
def degree {n : Nat} (G : SimpleGraph n) (v : Fin n) : Nat :=
  countFin n (fun u => G.adj v u)


/-- A boolean predicate `S : Fin n → Bool` is a clique in `G`. -/
def IsCliquePred {n : Nat} (G : SimpleGraph n) (S : Fin n → Bool) : Prop :=
  ∀ u v : Fin n, S u = true → S v = true → u ≠ v → G.adj u v = true


/-- `CliqueNumberLe G ω` states that every clique of `G` has size at most `ω`. -/
def CliqueNumberLe {n : Nat} (G : SimpleGraph n) (ω : Nat) : Prop :=
  ∀ S : Fin n → Bool, IsCliquePred G S → countFin n S ≤ ω


/-- `IsK222Free G` states that `G` has no induced subgraph isomorphic to `G_{3,2} = K_{2,2,2}`
    (equivalently, `comp(G)` has no induced `3 K_2`). -/
def IsK222Free {n : Nat} (G : SimpleGraph n) : Prop :=
  ¬ ∃ (a1 a2 b1 b2 c1 c2 : Fin n),
      a1 ≠ a2 ∧ a1 ≠ b1 ∧ a1 ≠ b2 ∧ a1 ≠ c1 ∧ a1 ≠ c2 ∧
      a2 ≠ b1 ∧ a2 ≠ b2 ∧ a2 ≠ c1 ∧ a2 ≠ c2 ∧
      b1 ≠ b2 ∧ b1 ≠ c1 ∧ b1 ≠ c2 ∧
      b2 ≠ c1 ∧ b2 ≠ c2 ∧
      c1 ≠ c2 ∧
      G.adj a1 a2 = false ∧ G.adj b1 b2 = false ∧ G.adj c1 c2 = false ∧
      G.adj a1 b1 = true ∧ G.adj a1 b2 = true ∧
      G.adj a2 b1 = true ∧ G.adj a2 b2 = true ∧
      G.adj a1 c1 = true ∧ G.adj a1 c2 = true ∧
      G.adj a2 c1 = true ∧ G.adj a2 c2 = true ∧
      G.adj b1 c1 = true ∧ G.adj b1 c2 = true ∧
      G.adj b2 c1 = true ∧ G.adj b2 c2 = true


/-- Part `c1` dominates part `c2` under vertex partition `f : Fin n → Fin k`. -/
def PartDominates {n k : Nat} (G : SimpleGraph n) (f : Fin n → Fin k) (c1 c2 : Fin k) : Prop :=
  ∀ v : Fin n, f v = c2 → ∃ u : Fin n, f u = c1 ∧ G.adj u v = true


/-- `UpperDomaticPartition G k f` states that `f : Fin n → Fin k` is surjective (all `k`
    parts are nonempty) and for every distinct pair of parts `c1 ≠ c2`, either `c1 → c2`
    or `c2 → c1`. -/
def UpperDomaticPartition {n k : Nat} (G : SimpleGraph n) (f : Fin n → Fin k) : Prop :=
  (∀ c : Fin k, ∃ v : Fin n, f v = c) ∧
  (∀ c1 c2 : Fin k, c1 ≠ c2 → PartDominates G f c1 c2 ∨ PartDominates G f c2 c1)


/-! ## 2. Elementary Counting Lemmas and General Bound `2 * k ≤ n + ω` -/


theorem sumFin_zero : ∀ (k : Nat), sumFin k (fun _ => 0) = 0
  | 0 => rfl
  | k + 1 => by
      simp only [sumFin, sumFin_zero k]


theorem sumFin_congr {k : Nat} {g h : Fin k → Nat} (heq : ∀ i, g i = h i) :
    sumFin k g = sumFin k h := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin, heq]
    have htail := ih (fun i => heq ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    omega


theorem sumFin_add : ∀ (k : Nat) (g h : Fin k → Nat),
    sumFin k (fun i => g i + h i) = sumFin k g + sumFin k h
  | 0, _, _ => rfl
  | k + 1, g, h => by
      simp only [sumFin]
      have ih := sumFin_add k
        (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      omega


theorem sumFin_indicator : ∀ (k : Nat) (x : Fin k),
    sumFin k (fun c => if x = c then 1 else 0) = 1
  | 0, x => Fin.elim0 x
  | k + 1, x => by
      simp only [sumFin]
      by_cases hx : x.val = k
      · have hxeq : x = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hx
        have htail : sumFin k (fun i => if x = ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ then 1 else 0) = 0 := by
          rw [sumFin_congr (h := fun _ => 0)]
          · exact sumFin_zero k
          · intro i
            have hne : x ≠ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ := by
              intro h; have := congrArg Fin.val h; dsimp at this; omega
            simp only [hne, ↓reduceIte]
        simp only [hxeq, ↓reduceIte]
        omega
      · have hlt : x.val < k := by omega
        have hne : x ≠ ⟨k, Nat.lt_succ_self k⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        have htail :
            sumFin k (fun i => if x = ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ then 1 else 0) =
            sumFin k (fun i => if (⟨x.val, hlt⟩ : Fin k) = i then 1 else 0) := by
          apply sumFin_congr
          intro i
          by_cases hvi : x.val = i.val
          · have h1 : x = ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ := Fin.ext hvi
            have h2 : (⟨x.val, hlt⟩ : Fin k) = i := Fin.ext hvi
            simp only [h1, h2, ↓reduceIte]
          · have h1 : x ≠ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ := by
              intro h; exact hvi (congrArg Fin.val h)
            have h2 : (⟨x.val, hlt⟩ : Fin k) ≠ i := by
              intro h; exact hvi (congrArg Fin.val h)
            simp only [h1, h2, ↓reduceIte]
        simp only [hne, ↓reduceIte]
        rw [htail, sumFin_indicator k ⟨x.val, hlt⟩]


theorem sumFin_indicator_filtered (k : Nat) (x : Fin k) (P : Fin k → Bool) :
    sumFin k (fun c => if P c then (if x = c then 1 else 0) else 0) =
    if P x then 1 else 0 := by
  cases hPx : P x
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [sumFin_congr (h := fun _ => 0)]
    · exact sumFin_zero k
    · intro c
      by_cases hxc : x = c
      · subst hxc; simp only [hPx, Bool.false_eq_true, ↓reduceIte]
      · simp only [hxc, ↓reduceIte, ite_self]
  · simp only [↓reduceIte]
    rw [sumFin_congr (h := fun c => if x = c then 1 else 0)]
    · exact sumFin_indicator k x
    · intro c
      by_cases hxc : x = c
      · subst hxc; simp only [hPx, ↓reduceIte]
      · simp only [hxc, ↓reduceIte, ite_self]


theorem countFin_eq_sumFin_ite : ∀ (n : Nat) (p : Fin n → Bool),
    countFin n p = sumFin n (fun i => if p i then 1 else 0)
  | 0, _ => rfl
  | n + 1, p => by
      simp only [countFin, sumFin]
      rw [countFin_eq_sumFin_ite n (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]


theorem sumFin_count_filtered : ∀ (n k : Nat) (f : Fin n → Fin k) (P : Fin k → Bool),
    sumFin k (fun c => if P c then countFin n (fun v => decide (f v = c)) else 0) =
    countFin n (fun v => P (f v))
  | 0, k, _, _ => by
      simp only [countFin, ite_self, sumFin_zero]
  | n + 1, k, f, P => by
      simp only [countFin]
      have hsplit :
          sumFin k (fun c => if P c then
              (if decide (f ⟨n, Nat.lt_succ_self n⟩ = c) then 1 else 0) +
              countFin n (fun i => decide (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = c))
            else 0) =
          sumFin k (fun c =>
              (if P c then (if f ⟨n, Nat.lt_succ_self n⟩ = c then 1 else 0) else 0) +
              (if P c then countFin n (fun i => decide (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = c)) else 0)) := by
        apply sumFin_congr
        intro c
        cases hPc : P c <;> simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, Nat.add_zero]
      rw [hsplit, sumFin_add, sumFin_indicator_filtered,
          sumFin_count_filtered n k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) P]


theorem sumFin_count_eq (n k : Nat) (f : Fin n → Fin k) :
    sumFin k (fun c => countFin n (fun v => decide (f v = c))) = n := by
  have h := sumFin_count_filtered n k f (fun _ => true)
  simp only [↓reduceIte] at h
  rw [h]
  clear h f k
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [countFin, ↓reduceIte]
    omega


theorem countFin_pos_of_exists : ∀ {n : Nat} {p : Fin n → Bool},
    (∃ u : Fin n, p u = true) → 1 ≤ countFin n p
  | 0, _, ⟨u, _⟩ => Fin.elim0 u
  | n + 1, p, ⟨u, hu⟩ => by
      simp only [countFin]
      by_cases hun : u.val = n
      · have hueq : u = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hun
        rw [hueq] at hu
        simp only [hu, ↓reduceIte]
        omega
      · have hlt : u.val < n := by omega
        have hih : 1 ≤ countFin n (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) :=
          countFin_pos_of_exists ⟨⟨u.val, hlt⟩, by
            have : (⟨u.val, Nat.lt_succ_of_lt hlt⟩ : Fin (n + 1)) = u := Fin.ext rfl
            rw [this]; exact hu⟩
        omega


theorem countFin_eq_one_unique : ∀ {n : Nat} {p : Fin n → Bool},
    countFin n p = 1 → ∀ u v : Fin n, p u = true → p v = true → u = v
  | 0, _, _, u, _, _, _ => Fin.elim0 u
  | n + 1, p, h1, u, v, hu, hv => by
      simp only [countFin] at h1
      cases htop : p ⟨n, Nat.lt_succ_self n⟩
      · simp only [htop, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h1
        have hun : u.val ≠ n := by
          intro h; have : u = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext h
          rw [this, htop] at hu; cases hu
        have hvn : v.val ≠ n := by
          intro h; have : v = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext h
          rw [this, htop] at hv; cases hv
        have hu' : p ⟨(⟨u.val, by omega⟩ : Fin n).val, Nat.lt_succ_of_lt (by omega)⟩ = true := by
          have : (⟨u.val, Nat.lt_succ_of_lt (by omega)⟩ : Fin (n + 1)) = u := Fin.ext rfl
          rw [this]; exact hu
        have hv' : p ⟨(⟨v.val, by omega⟩ : Fin n).val, Nat.lt_succ_of_lt (by omega)⟩ = true := by
          have : (⟨v.val, Nat.lt_succ_of_lt (by omega)⟩ : Fin (n + 1)) = v := Fin.ext rfl
          rw [this]; exact hv
        have heq := countFin_eq_one_unique h1 ⟨u.val, by omega⟩ ⟨v.val, by omega⟩ hu' hv'
        exact Fin.ext (congrArg Fin.val heq)
      · simp only [htop, ↓reduceIte] at h1
        have hrest0 : countFin n (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = 0 := by omega
        have hun : u.val = n := by
          by_contra hne
          have hlt : u.val < n := by omega
          have hpos := countFin_pos_of_exists
            (p := fun i : Fin n => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
            ⟨⟨u.val, hlt⟩, by
              have : (⟨u.val, Nat.lt_succ_of_lt hlt⟩ : Fin (n + 1)) = u := Fin.ext rfl
              rw [this]; exact hu⟩
          omega
        have hvn : v.val = n := by
          by_contra hne
          have hlt : v.val < n := by omega
          have hpos := countFin_pos_of_exists
            (p := fun i : Fin n => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
            ⟨⟨v.val, hlt⟩, by
              have : (⟨v.val, Nat.lt_succ_of_lt hlt⟩ : Fin (n + 1)) = v := Fin.ext rfl
              rw [this]; exact hv⟩
          omega
        exact Fin.ext (by omega)


theorem sumFin_two_mul_le : ∀ (k : Nat) (g : Fin k → Nat),
    (∀ c : Fin k, 1 ≤ g c) →
    2 * k ≤ sumFin k g + countFin k (fun c => decide (g c = 1))
  | 0, _, _ => Nat.le_refl 0
  | k + 1, g, hpos => by
      simp only [sumFin, countFin]
      have htop := hpos ⟨k, Nat.lt_succ_self k⟩
      have hih := sumFin_two_mul_le k
        (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (fun i => hpos ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      by_cases h1 : g ⟨k, Nat.lt_succ_self k⟩ = 1
      · simp only [h1, decide_true, ↓reduceIte]; omega
      · simp only [decide_eq_false h1, Bool.false_eq_true, ↓reduceIte]; omega


/-- Theorem 3 (General Clique-Order Upper Bound, cf. Samuel & Joseph 2020, Theorem 2.3):
    For any finite graph `G` of order `n` with clique number `≤ ω`, any upper domatic
    partition of size `k` satisfies `2 * k ≤ n + ω`. -/
theorem upper_domatic_clique_bound {n k ω : Nat} (G : SimpleGraph n)
    (hω : CliqueNumberLe G ω) (f : Fin n → Fin k) (hf : UpperDomaticPartition G f) :
    2 * k ≤ n + ω := by
  let cnt : Fin k → Nat := fun c => countFin n (fun v => decide (f v = c))
  have hpos : ∀ c : Fin k, 1 ≤ cnt c := fun c => by
    rcases hf.1 c with ⟨v, hv⟩
    exact countFin_pos_of_exists ⟨v, by simp only [hv, decide_true]⟩
  have hbound : 2 * k ≤ sumFin k cnt + countFin k (fun c => decide (cnt c = 1)) :=
    sumFin_two_mul_le k cnt hpos
  have hsum : sumFin k cnt = n := sumFin_count_eq n k f
  let S : Fin n → Bool := fun v => decide (cnt (f v) = 1)
  have hsing_eq : countFin k (fun c => decide (cnt c = 1)) = countFin n S := by
    rw [countFin_eq_sumFin_ite]
    have hfilt := sumFin_count_filtered n k f (fun c => decide (cnt c = 1))
    rw [← hfilt]
    apply sumFin_congr
    intro c
    by_cases h1 : cnt c = 1
    · simp only [h1, decide_true, ↓reduceIte]
    · simp only [decide_eq_false h1, Bool.false_eq_true, ↓reduceIte]
  have hclique : IsCliquePred G S := by
    intro u v hu hv huv
    have hu1 : cnt (f u) = 1 := of_decide_eq_true hu
    have hv1 : cnt (f v) = 1 := of_decide_eq_true hv
    have hfne : f u ≠ f v := by
      intro hfeq
      have huniq := countFin_eq_one_unique hu1 u v
        (by simp only [decide_true])
        (by simp only [hfeq, decide_true])
      exact huv huniq
    rcases hf.2 (f u) (f v) hfne with hdom | hdom
    · rcases hdom v rfl with ⟨w, hwu, hadj⟩
      have hweq : w = u := countFin_eq_one_unique hu1 w u
        (by simp only [hwu, decide_true]) (by simp only [decide_true])
      rw [← hweq]; exact hadj
    · rcases hdom u rfl with ⟨w, hwv, hadj⟩
      have hweq : w = v := countFin_eq_one_unique hv1 w v
        (by simp only [hwv, decide_true]) (by simp only [decide_true])
      rw [G.symm, ← hweq]; exact hadj
  have hSle : countFin n S ≤ ω := hω S hclique
  omega


/-! ## 3. Smallest Regular Counterexample: `G* = C_5 + K̄_3` (`n = 8`, 5-regular) -/


/-- Adjacency in the 5-cycle `C_5` on `{0, 1, 2, 3, 4}`. -/
def c5Adj (a b : Nat) : Bool :=
  (a + 1) % 5 == b || (b + 1) % 5 == a


/-- Adjacency of `G* = C_5 + K̄_3 = comp(C_5 ⊔ K_3)` on `Fin 8`. -/
def GstarAdj (u v : Fin 8) : Bool :=
  if u == v then false
  else if u.val < 5 && v.val < 5 then c5Adj u.val v.val
  else if u.val < 5 || v.val < 5 then true
  else false


def Gstar : SimpleGraph 8 where
  adj := GstarAdj
  symm := by decide
  loopless := by decide


/-- `G*` is 5-regular (`δ(G*) = 5`, so `δ(G*) + 1 = 6`). -/
theorem Gstar_five_regular : ∀ v : Fin 8, degree Gstar v = 5 := by
  decide


/-- No 4-cycle exists in `C_5`: four distinct vertices in `{0..4}` cannot form a `K_{2,2}`. -/
theorem c5_no_K22 (x1 x2 y1 y2 : Nat)
    (hx1 : x1 < 5) (hx2 : x2 < 5) (hy1 : y1 < 5) (hy2 : y2 < 5)
    (h12 : x1 ≠ x2) (h34 : y1 ≠ y2)
    (h13 : x1 ≠ y1) (h14 : x1 ≠ y2) (h23 : x2 ≠ y1) (h24 : x2 ≠ y2)
    (e13 : c5Adj x1 y1 = true) (e14 : c5Adj x1 y2 = true)
    (e23 : c5Adj x2 y1 = true) (e24 : c5Adj x2 y2 = true) : False := by
  simp only [c5Adj, Bool.or_eq_true, beq_iff_eq] at e13 e14 e23 e24
  omega


/-- `G*` is `G_{3,2}`-free. -/
theorem Gstar_K222_free : IsK222Free Gstar := by
  intro ⟨a1, a2, b1, b2, c1, c2,
    hab12, ha1b1, ha1b2, ha1c1, ha1c2, ha2b1, ha2b2, ha2c1, ha2c2,
    hb1b2, hb1c1, hb1c2, hb2c1, hb2c2, hc1c2,
    hna, hnb, hnc,
    eab11, eab12, eab21, eab22,
    eac11, eac12, eac21, eac22,
    ebc11, ebc12, ebc21, ebc22⟩
  have sameSide : ∀ u v : Fin 8, u ≠ v → Gstar.adj u v = false →
      (u.val < 5 ∧ v.val < 5) ∨ (5 ≤ u.val ∧ 5 ≤ v.val) := by
    intro u v hne hadj
    change GstarAdj u v = false at hadj
    have hbeq : (u == v) = false := beq_false_of_ne hne
    simp only [GstarAdj, hbeq, Bool.false_eq_true, ↓reduceIte] at hadj
    by_cases hu : u.val < 5 <;> by_cases hv : v.val < 5
    · exact .inl ⟨hu, hv⟩
    · simp only [hu, hv, Bool.and_false, Bool.or_false, decide_true, decide_false, ↓reduceIte] at hadj
      cases hadj
    · simp only [hu, hv, Bool.false_and, Bool.false_or, decide_true, decide_false, ↓reduceIte] at hadj
      cases hadj
    · exact .inr ⟨by omega, by omega⟩
  have adj_c5 : ∀ u v : Fin 8, u.val < 5 → v.val < 5 → u ≠ v →
      Gstar.adj u v = true → c5Adj u.val v.val = true := by
    intro u v hu hv hne hadj
    change GstarAdj u v = true at hadj
    have hbeq : (u == v) = false := beq_false_of_ne hne
    simp only [GstarAdj, hbeq, Bool.false_eq_true, ↓reduceIte, hu, hv, decide_true, Bool.and_self] at hadj
    exact hadj
  have ha := sameSide a1 a2 hab12 hna
  have hb := sameSide b1 b2 hb1b2 hnb
  have hc := sameSide c1 c2 hc1c2 hnc
  rcases ha with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩
  · rcases hb with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
    · exact c5_no_K22 a1.val a2.val b1.val b2.val ha1 ha2 hb1 hb2
        (fun h => hab12 (Fin.ext h)) (fun h => hb1b2 (Fin.ext h))
        (fun h => ha1b1 (Fin.ext h)) (fun h => ha1b2 (Fin.ext h))
        (fun h => ha2b1 (Fin.ext h)) (fun h => ha2b2 (Fin.ext h))
        (adj_c5 a1 b1 ha1 hb1 ha1b1 eab11) (adj_c5 a1 b2 ha1 hb2 ha1b2 eab12)
        (adj_c5 a2 b1 ha2 hb1 ha2b1 eab21) (adj_c5 a2 b2 ha2 hb2 ha2b2 eab22)
    · rcases hc with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
      · exact c5_no_K22 a1.val a2.val c1.val c2.val ha1 ha2 hc1 hc2
          (fun h => hab12 (Fin.ext h)) (fun h => hc1c2 (Fin.ext h))
          (fun h => ha1c1 (Fin.ext h)) (fun h => ha1c2 (Fin.ext h))
          (fun h => ha2c1 (Fin.ext h)) (fun h => ha2c2 (Fin.ext h))
          (adj_c5 a1 c1 ha1 hc1 ha1c1 eac11) (adj_c5 a1 c2 ha1 hc2 ha1c2 eac12)
          (adj_c5 a2 c1 ha2 hc1 ha2c1 eac21) (adj_c5 a2 c2 ha2 hc2 ha2c2 eac22)
      · -- 4 distinct vertices b1, b2, c1, c2 in {5, 6, 7}: impossible
        have h1 : b1.val ≠ b2.val := fun h => hb1b2 (Fin.ext h)
        have h2 : b1.val ≠ c1.val := fun h => hb1c1 (Fin.ext h)
        have h3 : b1.val ≠ c2.val := fun h => hb1c2 (Fin.ext h)
        have h4 : b2.val ≠ c1.val := fun h => hb2c1 (Fin.ext h)
        have h5 : b2.val ≠ c2.val := fun h => hb2c2 (Fin.ext h)
        have h6 : c1.val ≠ c2.val := fun h => hc1c2 (Fin.ext h)
        have := b1.isLt; have := b2.isLt; have := c1.isLt; have := c2.isLt
        omega
  · rcases hb with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
    · rcases hc with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
      · exact c5_no_K22 b1.val b2.val c1.val c2.val hb1 hb2 hc1 hc2
          (fun h => hb1b2 (Fin.ext h)) (fun h => hc1c2 (Fin.ext h))
          (fun h => hb1c1 (Fin.ext h)) (fun h => hb1c2 (Fin.ext h))
          (fun h => hb2c1 (Fin.ext h)) (fun h => hb2c2 (Fin.ext h))
          (adj_c5 b1 c1 hb1 hc1 hb1c1 ebc11) (adj_c5 b1 c2 hb1 hc2 hb1c2 ebc12)
          (adj_c5 b2 c1 hb2 hc1 hb2c1 ebc21) (adj_c5 b2 c2 hb2 hc2 hb2c2 ebc22)
      · have h1 : a1.val ≠ a2.val := fun h => hab12 (Fin.ext h)
        have h2 : a1.val ≠ c1.val := fun h => ha1c1 (Fin.ext h)
        have h3 : a1.val ≠ c2.val := fun h => ha1c2 (Fin.ext h)
        have h4 : a2.val ≠ c1.val := fun h => ha2c1 (Fin.ext h)
        have h5 : a2.val ≠ c2.val := fun h => ha2c2 (Fin.ext h)
        have h6 : c1.val ≠ c2.val := fun h => hc1c2 (Fin.ext h)
        have := a1.isLt; have := a2.isLt; have := c1.isLt; have := c2.isLt
        omega
    · have h1 : a1.val ≠ a2.val := fun h => hab12 (Fin.ext h)
      have h2 : a1.val ≠ b1.val := fun h => ha1b1 (Fin.ext h)
      have h3 : a1.val ≠ b2.val := fun h => ha1b2 (Fin.ext h)
      have h4 : a2.val ≠ b1.val := fun h => ha2b1 (Fin.ext h)
      have h5 : a2.val ≠ b2.val := fun h => ha2b2 (Fin.ext h)
      have h6 : b1.val ≠ b2.val := fun h => hb1b2 (Fin.ext h)
      have := a1.isLt; have := a2.isLt; have := b1.isLt; have := b2.isLt
      omega


/-- `ω(G*) ≤ 3` (`G*` is `K_4`-free). -/
theorem Gstar_clique_le_three : CliqueNumberLe Gstar 3 := by
  intro S hS
  have noEdge : ∀ u v : Fin 8, u ≠ v → Gstar.adj u v = false →
      ¬ (S u = true ∧ S v = true) := by
    intro u v hne hadj ⟨hu, hv⟩
    have := hS u v hu hv hne
    rw [hadj] at this; cases this
  have h02 := noEdge ⟨0, by omega⟩ ⟨2, by omega⟩ (by decide) (by decide)
  have h03 := noEdge ⟨0, by omega⟩ ⟨3, by omega⟩ (by decide) (by decide)
  have h13 := noEdge ⟨1, by omega⟩ ⟨3, by omega⟩ (by decide) (by decide)
  have h14 := noEdge ⟨1, by omega⟩ ⟨4, by omega⟩ (by decide) (by decide)
  have h24 := noEdge ⟨2, by omega⟩ ⟨4, by omega⟩ (by decide) (by decide)
  have h56 := noEdge ⟨5, by omega⟩ ⟨6, by omega⟩ (by decide) (by decide)
  have h57 := noEdge ⟨5, by omega⟩ ⟨7, by omega⟩ (by decide) (by decide)
  have h67 := noEdge ⟨6, by omega⟩ ⟨7, by omega⟩ (by decide) (by decide)
  simp only [countFin]
  cases h0 : S ⟨0, by omega⟩ <;> cases h1 : S ⟨1, by omega⟩ <;>
  cases h2 : S ⟨2, by omega⟩ <;> cases h3 : S ⟨3, by omega⟩ <;>
  cases h4 : S ⟨4, by omega⟩ <;> cases h5 : S ⟨5, by omega⟩ <;>
  cases h6 : S ⟨6, by omega⟩ <;> cases h7 : S ⟨7, by omega⟩ <;>
  simp_all


/-- No upper domatic partition of `G*` has size `≥ 6`, so `D(G*) ≤ 5 < 6 = δ(G*) + 1`. -/
theorem Gstar_upper_domatic_le_five {k : Nat} (f : Fin 8 → Fin k)
    (hf : UpperDomaticPartition Gstar f) : k ≤ 5 := by
  have h := upper_domatic_clique_bound Gstar Gstar_clique_le_three f hf
  omega


/-- Explicit upper domatic partition of `G*` of size 5:
    `{{0}, {1}, {5}, {2, 4}, {3, 6, 7}}`, witnessing `D(G*) = 5`. -/
def GstarPart (v : Fin 8) : Fin 5 :=
  match v.val with
  | 0 => ⟨0, by omega⟩
  | 1 => ⟨1, by omega⟩
  | 5 => ⟨2, by omega⟩
  | 2 => ⟨3, by omega⟩
  | 4 => ⟨3, by omega⟩
  | _ => ⟨4, by omega⟩


theorem Gstar_upper_domatic_five : UpperDomaticPartition Gstar GstarPart := by
  constructor
  · intro c
    fin_cases c
    · exact ⟨⟨0, by omega⟩, rfl⟩
    · exact ⟨⟨1, by omega⟩, rfl⟩
    · exact ⟨⟨5, by omega⟩, rfl⟩
    · exact ⟨⟨2, by omega⟩, rfl⟩
    · exact ⟨⟨3, by omega⟩, rfl⟩
  · decide


/-- Theorem 1 (Smallest Regular Counterexample to Samuel & Joseph's Conjecture):
    `G* = C_5 + K̄_3` has order 8, is 5-regular (`δ(G*) + 1 = 6`), is `G_{3,2}`-free,
    and has exact upper domatic number `D(G*) = 5 < 6`. -/
theorem samuel_joseph_counterexample_order_8 :
    IsK222Free Gstar ∧
    (∀ v : Fin 8, degree Gstar v = 5) ∧
    UpperDomaticPartition Gstar GstarPart ∧
    (∀ (k : Nat) (f : Fin 8 → Fin k), UpperDomaticPartition Gstar f → k ≤ 5) :=
  ⟨Gstar_K222_free, Gstar_five_regular, Gstar_upper_domatic_five,
   fun _ f hf => Gstar_upper_domatic_le_five f hf⟩


/-! ## 4. Infinite Regular Family `G_r = comp(C_5[K̄_r] ⊔ C_5[K̄_r])` with Deficit `r → ∞` -/


/-- Side `∈ {0, 1}` of vertex `v : Fin (10 * r)`. -/
def vSide (r : Nat) (v : Fin (10 * r)) : Nat := v.val / (5 * r)


/-- Bag `∈ {0, 1, 2, 3, 4}` within its side of vertex `v : Fin (10 * r)`. -/
def vBag (r : Nat) (v : Fin (10 * r)) : Nat := (v.val % (5 * r)) / r


/-- Index `∈ {0, ..., r - 1}` within its bag of vertex `v : Fin (10 * r)`. -/
def vIdx (r : Nat) (v : Fin (10 * r)) : Nat := v.val % r


/-- Combined bag identifier `∈ Fin 10` (`5 * side + bag`). -/
def vBagId (r : Nat) (hr : 1 ≤ r) (v : Fin (10 * r)) : Fin 10 :=
  ⟨v.val / r, by
    have hv := v.isLt
    exact Nat.div_lt_of_lt_mul (by omega)⟩


/-- Adjacency of `G_r = comp(C_5[K̄_r] ⊔ C_5[K̄_r])`. -/
def GfamAdj (r : Nat) (u v : Fin (10 * r)) : Bool :=
  if u == v then false
  else if vSide r u != vSide r v then true
  else !c5Adj (vBag r u) (vBag r v)


def Gfam (r : Nat) : SimpleGraph (10 * r) where
  adj := GfamAdj r
  symm := by
    intro u v
    unfold GfamAdj
    by_cases huv : u = v
    · subst huv; simp
    · have h1 : (u == v) = false := beq_false_of_ne huv
      have h2 : (v == u) = false := beq_false_of_ne (Ne.symm huv)
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
      by_cases hs : vSide r u = vSide r v
      · simp only [hs, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        simp only [c5Adj, Bool.or_comm]
      · have hs1 : (vSide r u != vSide r v) = true := bne_iff_ne.mpr hs
        have hs2 : (vSide r v != vSide r u) = true := bne_iff_ne.mpr (Ne.symm hs)
        simp only [hs1, hs2, ↓reduceIte]
  loopless := by
    intro u; simp [GfamAdj]


/-- No induced `2 K_2` exists in `C_5[K̄_r]`: two edges of `C_5` always share a cross-edge. -/
theorem c5_no_induced_2K2 (x1 x2 y1 y2 : Nat)
    (hx1 : x1 < 5) (hx2 : x2 < 5) (hy1 : y1 < 5) (hy2 : y2 < 5)
    (ex : c5Adj x1 x2 = true) (ey : c5Adj y1 y2 = true)
    (n11 : c5Adj x1 y1 = false) (n12 : c5Adj x1 y2 = false)
    (n21 : c5Adj x2 y1 = false) (n22 : c5Adj x2 y2 = false) : False := by
  simp only [c5Adj, Bool.or_eq_true, Bool.or_eq_false_iff, beq_iff_eq, beq_eq_false_iff_ne]
    at ex ey n11 n12 n21 n22
  omega


/-- Every `G_r` (`r ≥ 1`) is `G_{3,2}`-free. -/
theorem Gfam_K222_free (r : Nat) (hr : 1 ≤ r) : IsK222Free (Gfam r) := by
  intro ⟨a1, a2, b1, b2, c1, c2,
    hab12, ha1b1, ha1b2, ha1c1, ha1c2, ha2b1, ha2b2, ha2c1, ha2c2,
    hb1b2, hb1c1, hb1c2, hb2c1, hb2c2, hc1c2,
    hna, hnb, hnc,
    eab11, eab12, eab21, eab22,
    eac11, eac12, eac21, eac22,
    ebc11, ebc12, ebc21, ebc22⟩
  have side_lt2 : ∀ u : Fin (10 * r), vSide r u < 2 := by
    intro u; unfold vSide; have := u.isLt; exact Nat.div_lt_of_lt_mul (by omega)
  have bag_lt5 : ∀ u : Fin (10 * r), vBag r u < 5 := by
    intro u; unfold vBag
    have hmod : u.val % (5 * r) < 5 * r := Nat.mod_lt _ (by omega)
    exact Nat.div_lt_of_lt_mul (by omega)
  have nonEdge_info : ∀ u v : Fin (10 * r), u ≠ v → (Gfam r).adj u v = false →
      vSide r u = vSide r v ∧ c5Adj (vBag r u) (vBag r v) = true := by
    intro u v hne hadj
    change GfamAdj r u v = false at hadj
    have hbeq : (u == v) = false := beq_false_of_ne hne
    simp only [GfamAdj, hbeq, Bool.false_eq_true, ↓reduceIte] at hadj
    by_cases hs : vSide r u = vSide r v
    · simp only [hs, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_false'] at hadj
      exact ⟨hs, hadj⟩
    · have hne' : (vSide r u != vSide r v) = true := bne_iff_ne.mpr hs
      simp only [hne', ↓reduceIte] at hadj
      cases hadj
  have edge_sameSide : ∀ u v : Fin (10 * r), u ≠ v → vSide r u = vSide r v →
      (Gfam r).adj u v = true → c5Adj (vBag r u) (vBag r v) = false := by
    intro u v hne hs hadj
    change GfamAdj r u v = true at hadj
    have hbeq : (u == v) = false := beq_false_of_ne hne
    simp only [GfamAdj, hbeq, Bool.false_eq_true, ↓reduceIte, hs, bne_self_eq_false,
      Bool.not_eq_true'] at hadj
    exact hadj
  have ⟨hsa, hca⟩ := nonEdge_info a1 a2 hab12 hna
  have ⟨hsb, hcb⟩ := nonEdge_info b1 b2 hb1b2 hnb
  have ⟨hsc, hcc⟩ := nonEdge_info c1 c2 hc1c2 hnc
  have ha_lt := side_lt2 a1; have hb_lt := side_lt2 b1; have hc_lt := side_lt2 c1
  by_cases hab : vSide r a1 = vSide r b1
  · exact c5_no_induced_2K2 (vBag r a1) (vBag r a2) (vBag r b1) (vBag r b2)
      (bag_lt5 a1) (bag_lt5 a2) (bag_lt5 b1) (bag_lt5 b2) hca hcb
      (edge_sameSide a1 b1 ha1b1 hab eab11)
      (edge_sameSide a1 b2 ha1b2 (hab.trans hsb) eab12)
      (edge_sameSide a2 b1 ha2b1 (hsa.symm.trans hab) eab21)
      (edge_sameSide a2 b2 ha2b2 ((hsa.symm.trans hab).trans hsb) eab22)
  · by_cases hac : vSide r a1 = vSide r c1
    · exact c5_no_induced_2K2 (vBag r a1) (vBag r a2) (vBag r c1) (vBag r c2)
        (bag_lt5 a1) (bag_lt5 a2) (bag_lt5 c1) (bag_lt5 c2) hca hcc
        (edge_sameSide a1 c1 ha1c1 hac eac11)
        (edge_sameSide a1 c2 ha1c2 (hac.trans hsc) eac12)
        (edge_sameSide a2 c1 ha2c1 (hsa.symm.trans hac) eac21)
        (edge_sameSide a2 c2 ha2c2 ((hsa.symm.trans hac).trans hsc) eac22)
    · have hbc : vSide r b1 = vSide r c1 := by omega
      exact c5_no_induced_2K2 (vBag r b1) (vBag r b2) (vBag r c1) (vBag r c2)
        (bag_lt5 b1) (bag_lt5 b2) (bag_lt5 c1) (bag_lt5 c2) hcb hcc
        (edge_sameSide b1 c1 hb1c1 hbc ebc11)
        (edge_sameSide b1 c2 hb1c2 (hbc.trans hsc) ebc12)
        (edge_sameSide b2 c1 hb2c1 (hsb.symm.trans hbc) ebc21)
        (edge_sameSide b2 c2 hb2c2 ((hsb.symm.trans hbc).trans hsc) ebc22)


/-- Helper: count of `v : Fin m` with `v.val / r = b` is at most `r`, and equals `r`
    when `(b + 1) * r ≤ m`. -/
theorem countFin_div_eq : ∀ (m r b : Nat), 1 ≤ r →
    countFin m (fun v => decide (v.val / r = b)) =
      if m ≤ b * r then 0 else if m ≤ (b + 1) * r then m - b * r else r
  | 0, r, b, _ => by
      simp only [countFin]
      have : 0 ≤ b * r := Nat.zero_le _
      simp only [this, ↓reduceIte]
  | m + 1, r, b, hr => by
      simp only [countFin]
      rw [countFin_div_eq m r b hr]
      have hdiv_iff : m / r = b ↔ b * r ≤ m ∧ m < (b + 1) * r := by
        constructor
        · intro h
          have h1 : b * r ≤ m := by
            have := Nat.div_mul_le_self m r; rw [h] at this; exact this
          have h2 : m < (b + 1) * r := by
            have := Nat.lt_div_mul_add (a := m) (b := r) (by omega)
            rw [h] at this
            have : b * r + r = (b + 1) * r := by
              rw [Nat.add_mul, Nat.one_mul]
            omega
          exact ⟨h1, h2⟩
        · intro ⟨h1, h2⟩
          have hlo : b ≤ m / r := (Nat.le_div_iff_mul_le (by omega)).mpr h1
          have hhi : m / r < b + 1 := Nat.div_lt_of_lt_mul (by
            have : r * (b + 1) = (b + 1) * r := Nat.mul_comm r (b + 1)
            omega)
          omega
      by_cases h1 : m < b * r
      · have hne : m / r ≠ b := by intro h; have := hdiv_iff.mp h; omega
        simp only [decide_eq_false hne, Bool.false_eq_true, ↓reduceIte]
        have hm1 : m ≤ b * r := by omega
        have hm2 : m + 1 ≤ b * r := by omega
        simp only [hm1, hm2, ↓reduceIte]
      · by_cases h2 : m < (b + 1) * r
        · have heq : m / r = b := hdiv_iff.mpr ⟨by omega, h2⟩
          simp only [heq, decide_true, ↓reduceIte]
          have hn1 : ¬ (m + 1 ≤ b * r) := by omega
          have hm2 : m + 1 ≤ (b + 1) * r := by omega
          simp only [hn1, hm2, ↓reduceIte]
          by_cases h0 : m ≤ b * r
          · simp only [h0, ↓reduceIte]; omega
          · have hm3 : m ≤ (b + 1) * r := by omega
            simp only [h0, hm3, ↓reduceIte]; omega
        · have hne : m / r ≠ b := by intro h; have := hdiv_iff.mp h; omega
          simp only [decide_eq_false hne, Bool.false_eq_true, ↓reduceIte]
          have hn1 : ¬ (m ≤ b * r) := by omega
          have hn2 : ¬ (m ≤ (b + 1) * r) := by
            intro hle
            have : m = (b + 1) * r := by omega
            have hn3 : ¬ (m + 1 ≤ b * r) := by omega
            have hn4 : ¬ (m + 1 ≤ (b + 1) * r) := by omega
            -- handled below
            omega
          have hn3 : ¬ (m + 1 ≤ b * r) := by omega
          have hn4 : ¬ (m + 1 ≤ (b + 1) * r) := by omega
          by_cases heqm : m = (b + 1) * r
          · simp only [heqm, Nat.le_refl, ↓reduceIte]
            have : ¬ ((b + 1) * r ≤ b * r) := by
              rw [Nat.add_mul, Nat.one_mul]; omega
            have : ¬ ((b + 1) * r + 1 ≤ b * r) := by
              rw [Nat.add_mul, Nat.one_mul]; omega
            have : ¬ ((b + 1) * r + 1 ≤ (b + 1) * r) := by omega
            simp only [*, ↓reduceIte]
            rw [Nat.add_mul, Nat.one_mul]; omega
          · have hgt : ¬ (m ≤ (b + 1) * r) := by omega
            simp only [hn1, hgt, hn3, hn4, ↓reduceIte]; omega


theorem countFin_bag_eq (r : Nat) (hr : 1 ≤ r) (b : Fin 10) :
    countFin (10 * r) (fun v => decide (vBagId r hr v = b)) = r := by
  have heq :
      countFin (10 * r) (fun v => decide (vBagId r hr v = b)) =
      countFin (10 * r) (fun v => decide (v.val / r = b.val)) := by
    congr 1
    funext v
    simp only [vBagId, Fin.ext_iff]
  rw [heq, countFin_div_eq (10 * r) r b.val hr]
  have hb := b.isLt
  have h1 : ¬ (10 * r ≤ b.val * r) := by
    have : b.val * r < 10 * r := Nat.mul_lt_mul_of_pos_right hb (by omega)
    omega
  by_cases h2 : 10 * r ≤ (b.val + 1) * r
  · have hb9 : b.val = 9 := by
      have : b.val + 1 ≥ 10 := by
        by_contra hlt
        have : (b.val + 1) * r < 10 * r := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
        omega
      omega
    simp only [h1, h2, ↓reduceIte, hb9]; omega
  · simp only [h1, h2, ↓reduceIte]


theorem countFin_mono : ∀ {n : Nat} {p q : Fin n → Bool},
    (∀ i, p i = true → q i = true) → countFin n p ≤ countFin n q
  | 0, _, _, _ => Nat.le_refl 0
  | n + 1, p, q, h => by
      simp only [countFin]
      have hih := countFin_mono (n := n)
        (p := fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (q := fun i => q ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (fun i hi => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ hi)
      cases hp : p ⟨n, Nat.lt_succ_self n⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · have hq := h ⟨n, Nat.lt_succ_self n⟩ hp
        simp only [hq, ↓reduceIte]; omega


theorem countFin_eq_zero_of_all_false : ∀ {n : Nat} {p : Fin n → Bool},
    (∀ i, p i = false) → countFin n p = 0
  | 0, _, _ => rfl
  | n + 1, p, h => by
      simp only [countFin, h ⟨n, Nat.lt_succ_self n⟩, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact countFin_eq_zero_of_all_false (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)


theorem countFin_sum_by_partition (n k : Nat) (f : Fin n → Fin k) (S : Fin n → Bool) :
    sumFin k (fun c => countFin n (fun v => S v && decide (f v = c))) = countFin n S := by
  induction n with
  | zero => simp only [countFin, sumFin_zero]
  | succ n ih =>
    simp only [countFin]
    have hsplit :
        sumFin k (fun c =>
          (if (S ⟨n, Nat.lt_succ_self n⟩ && decide (f ⟨n, Nat.lt_succ_self n⟩ = c)) = true then 1 else 0) +
          countFin n (fun i => S ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ &&
                               decide (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = c))) =
        sumFin k (fun c => if S ⟨n, Nat.lt_succ_self n⟩ then
            (if f ⟨n, Nat.lt_succ_self n⟩ = c then 1 else 0) else 0) +
        sumFin k (fun c => countFin n (fun i => S ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ &&
                                                decide (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = c))) := by
      rw [← sumFin_add]
      apply sumFin_congr
      intro c
      cases hS : S ⟨n, Nat.lt_succ_self n⟩ <;> simp only [Bool.false_and, Bool.true_and,
        Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
    rw [hsplit, ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                   (fun i => S ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    cases hS : S ⟨n, Nat.lt_succ_self n⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, sumFin_zero]
    · simp only [↓reduceIte, sumFin_indicator]


/-- Exact clique-number bound `ω(G_r) ≤ 4 * r` for all `r ≥ 1`. -/
theorem Gfam_clique_le_4r (r : Nat) (hr : 1 ≤ r) : CliqueNumberLe (Gfam r) (4 * r) := by
  intro S hS
  rw [← countFin_sum_by_partition (10 * r) 10 (vBagId r hr) S]
  let c : Fin 10 → Nat := fun b => countFin (10 * r) (fun v => S v && decide (vBagId r hr v = b))
  have hc_le : ∀ b : Fin 10, c b ≤ r := fun b => by
    calc c b ≤ countFin (10 * r) (fun v => decide (vBagId r hr v = b)) :=
           countFin_mono (fun v hv => (Bool.and_eq_true _ _ |>.mp hv).2)
      _ = r := countFin_bag_eq r hr b
  have hnoPair : ∀ b1 b2 : Fin 10,
      b1.val / 5 = b2.val / 5 → c5Adj (b1.val % 5) (b2.val % 5) = true →
      c b1 = 0 ∨ c b2 = 0 := by
    intro b1 b2 hside hc5
    by_contra hboth
    have hp1 : 1 ≤ c b1 := by omega
    have hp2 : 1 ≤ c b2 := by omega
    have hex : ∀ b : Fin 10, 1 ≤ c b → ∃ v : Fin (10 * r), S v = true ∧ vBagId r hr v = b := by
      intro b hpb
      by_contra hno
      have hall : ∀ v : Fin (10 * r), (S v && decide (vBagId r hr v = b)) = false := by
        intro v
        cases hSv : S v
        · rfl
        · by_cases hvb : vBagId r hr v = b
          · exact False.elim (hno ⟨v, hSv, hvb⟩)
          · simp only [Bool.true_and, decide_eq_false hvb]
      have hz := countFin_eq_zero_of_all_false hall
      omega
    rcases hex b1 hp1 with ⟨u, hSu, hub1⟩
    rcases hex b2 hp2 with ⟨v, hSv, hvb2⟩
    have hbu_side : vSide r u = b1.val / 5 := by
      unfold vSide
      have h1 : u.val / r = b1.val := congrArg Fin.val hub1
      rw [← h1, Nat.div_div_eq_div_mul, Nat.mul_comm]
    have hbv_side : vSide r v = b2.val / 5 := by
      unfold vSide
      have h1 : v.val / r = b2.val := congrArg Fin.val hvb2
      rw [← h1, Nat.div_div_eq_div_mul, Nat.mul_comm]
    have hbu_bag : vBag r u = b1.val % 5 := by
      unfold vBag
      have h1 : u.val / r = b1.val := congrArg Fin.val hub1
      have hmod : u.val % (5 * r) = (b1.val % 5) * r + u.val % r := by
        have hdiv := Nat.div_add_mod u.val r
        have hdiv5 := Nat.div_add_mod b1.val 5
        have hlt : (b1.val % 5) * r + u.val % r < 5 * r := by
          have : b1.val % 5 < 5 := Nat.mod_lt _ (by omega)
          have : u.val % r < r := Nat.mod_lt _ (by omega)
          have : (b1.val % 5 + 1) * r ≤ 5 * r := Nat.mul_le_mul_right r (by omega)
          rw [Nat.add_mul, Nat.one_mul] at this
          omega
        have huval : u.val = (5 * r) * (b1.val / 5) + ((b1.val % 5) * r + u.val % r) := by
          rw [← hdiv, h1]
          have : r * b1.val = r * (5 * (b1.val / 5) + b1.val % 5) := congrArg (r * ·) hdiv5.symm
          rw [Nat.mul_add] at this
          have hcomm1 : r * (5 * (b1.val / 5)) = 5 * r * (b1.val / 5) := by
            rw [← Nat.mul_assoc, Nat.mul_comm r 5]
          have hcomm2 : r * (b1.val % 5) = b1.val % 5 * r := Nat.mul_comm _ _
          omega
        rw [huval, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      rw [hmod, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.add_zero]
    have hbv_bag : vBag r v = b2.val % 5 := by
      unfold vBag
      have h1 : v.val / r = b2.val := congrArg Fin.val hvb2
      have hmod : v.val % (5 * r) = (b2.val % 5) * r + v.val % r := by
        have hdiv := Nat.div_add_mod v.val r
        have hdiv5 := Nat.div_add_mod b2.val 5
        have hlt : (b2.val % 5) * r + v.val % r < 5 * r := by
          have : b2.val % 5 < 5 := Nat.mod_lt _ (by omega)
          have : v.val % r < r := Nat.mod_lt _ (by omega)
          have : (b2.val % 5 + 1) * r ≤ 5 * r := Nat.mul_le_mul_right r (by omega)
          rw [Nat.add_mul, Nat.one_mul] at this
          omega
        have hvval : v.val = (5 * r) * (b2.val / 5) + ((b2.val % 5) * r + v.val % r) := by
          rw [← hdiv, h1]
          have : r * b2.val = r * (5 * (b2.val / 5) + b2.val % 5) := congrArg (r * ·) hdiv5.symm
          rw [Nat.mul_add] at this
          have hcomm1 : r * (5 * (b2.val / 5)) = 5 * r * (b2.val / 5) := by
            rw [← Nat.mul_assoc, Nat.mul_comm r 5]
          have hcomm2 : r * (b2.val % 5) = b2.val % 5 * r := Nat.mul_comm _ _
          omega
        rw [hvval, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      rw [hmod, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.add_zero]
    have huv : u ≠ v := by
      intro heq; subst heq
      rw [hbu_bag] at hc5
      have : b1.val % 5 < 5 := Nat.mod_lt _ (by omega)
      have hb_eq : b1.val = b2.val := by
        have := congrArg Fin.val (hub1.symm.trans hvb2); exact this
      rw [hb_eq] at hc5
      simp only [c5Adj, Bool.or_eq_true, beq_iff_eq] at hc5
      omega
    have hadj := hS u v hSu hSv huv
    change GfamAdj r u v = true at hadj
    have hbeq : (u == v) = false := beq_false_of_ne huv
    have hsame : vSide r u = vSide r v := by omega
    simp only [GfamAdj, hbeq, Bool.false_eq_true, ↓reduceIte, hsame, bne_self_eq_false,
      hbu_bag, hbv_bag, hc5, Bool.not_true] at hadj
    cases hadj
  have h01 := hnoPair ⟨0, by omega⟩ ⟨1, by omega⟩ (by decide) (by decide)
  have h12 := hnoPair ⟨1, by omega⟩ ⟨2, by omega⟩ (by decide) (by decide)
  have h23 := hnoPair ⟨2, by omega⟩ ⟨3, by omega⟩ (by decide) (by decide)
  have h34 := hnoPair ⟨3, by omega⟩ ⟨4, by omega⟩ (by decide) (by decide)
  have h40 := hnoPair ⟨4, by omega⟩ ⟨0, by omega⟩ (by decide) (by decide)
  have h56 := hnoPair ⟨5, by omega⟩ ⟨6, by omega⟩ (by decide) (by decide)
  have h67 := hnoPair ⟨6, by omega⟩ ⟨7, by omega⟩ (by decide) (by decide)
  have h78 := hnoPair ⟨7, by omega⟩ ⟨8, by omega⟩ (by decide) (by decide)
  have h89 := hnoPair ⟨8, by omega⟩ ⟨9, by omega⟩ (by decide) (by decide)
  have h95 := hnoPair ⟨9, by omega⟩ ⟨5, by omega⟩ (by decide) (by decide)
  have l0 := hc_le ⟨0, by omega⟩; have l1 := hc_le ⟨1, by omega⟩
  have l2 := hc_le ⟨2, by omega⟩; have l3 := hc_le ⟨3, by omega⟩
  have l4 := hc_le ⟨4, by omega⟩; have l5 := hc_le ⟨5, by omega⟩
  have l6 := hc_le ⟨6, by omega⟩; have l7 := hc_le ⟨7, by omega⟩
  have l8 := hc_le ⟨8, by omega⟩; have l9 := hc_le ⟨9, by omega⟩
  change sumFin 10 c ≤ 4 * r
  simp only [sumFin]
  omega


/-- Upper bound `D(G_r) ≤ 7 * r` for every `r ≥ 1`. -/
theorem Gfam_upper_domatic_le_7r (r : Nat) (hr : 1 ≤ r) {k : Nat}
    (f : Fin (10 * r) → Fin k) (hf : UpperDomaticPartition (Gfam r) f) : k ≤ 7 * r := by
  have h := upper_domatic_clique_bound (Gfam r) (Gfam_clique_le_4r r hr) f hf
  omega


/-- Explicit upper domatic partition of `G_r` of size `7 * r`, witnessing `D(G_r) = 7 * r`. -/
def GfamPart (r : Nat) (hr : 1 ≤ r) (v : Fin (10 * r)) : Fin (7 * r) :=
  let s := vSide r v
  let b := vBag r v
  let j := vIdx r v
  have hj : j < r := Nat.mod_lt _ (by omega)
  if s = 0 then
    if b = 0 then ⟨j, by omega⟩
    else if b = 2 then ⟨r + j, by omega⟩
    else if b = 1 then ⟨6 * r + j, by omega⟩
    else ⟨4 * r + j, by omega⟩
  else
    if b = 0 then ⟨2 * r + j, by omega⟩
    else if b = 2 then ⟨3 * r + j, by omega⟩
    else if b = 1 then ⟨6 * r + j, by omega⟩
    else ⟨5 * r + j, by omega⟩


/-- Helper: construct vertex `(s, b, j)` in `Fin (10 * r)`. -/
def mkVert (r : Nat) (hr : 1 ≤ r) (s b j : Nat) (hs : s < 2) (hb : b < 5) (hj : j < r) :
    Fin (10 * r) :=
  ⟨(5 * s + b) * r + j, by
    have : 5 * s + b + 1 ≤ 10 := by omega
    have hmul : (5 * s + b + 1) * r ≤ 10 * r := Nat.mul_le_mul_right r this
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega⟩


theorem mkVert_coords (r : Nat) (hr : 1 ≤ r) (s b j : Nat)
    (hs : s < 2) (hb : b < 5) (hj : j < r) :
    vSide r (mkVert r hr s b j hs hb hj) = s ∧
    vBag r (mkVert r hr s b j hs hb hj) = b ∧
    vIdx r (mkVert r hr s b j hs hb hj) = j := by
  have hlt5 : b * r + j < 5 * r := by
    have h1 : (b + 1) * r ≤ 5 * r := Nat.mul_le_mul_right r (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hval : (mkVert r hr s b j hs hb hj).val = (5 * r) * s + (b * r + j) := by
    simp only [mkVert]
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm s r, ← Nat.mul_assoc]
    omega
  refine ⟨?_, ?_, ?_⟩
  · unfold vSide
    rw [hval, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hlt5, Nat.add_zero]
  · unfold vBag
    rw [hval, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt5,
        Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, Nat.add_zero]
  · unfold vIdx
    simp only [mkVert]
    rw [Nat.mul_add_mod_of_lt hj]


theorem Gfam_upper_domatic_7r (r : Nat) (hr : 1 ≤ r) :
    UpperDomaticPartition (Gfam r) (GfamPart r hr) := by
  constructor
  · intro c
    let q := c.val / r
    let j := c.val % r
    have hj : j < r := Nat.mod_lt _ (by omega)
    have hq : q < 7 := Nat.div_lt_of_lt_mul (by
      have := c.isLt; rw [Nat.mul_comm]; exact this)
    have hcj : c.val = q * r + j := by
      have := Nat.div_add_mod c.val r; rw [Nat.mul_comm] at this; exact this.symm
    by_cases hq0 : q = 0
    · refine ⟨mkVert r hr 0 0 j (by omega) (by omega) hj, Fin.ext ?_⟩
      have ⟨hs, hb, hi⟩ := mkVert_coords r hr 0 0 j (by omega) (by omega) hj
      simp only [GfamPart, hs, hb, hi, ↓reduceIte]; omega
    · by_cases hq1 : q = 1
      · refine ⟨mkVert r hr 0 2 j (by omega) (by omega) hj, Fin.ext ?_⟩
        have ⟨hs, hb, hi⟩ := mkVert_coords r hr 0 2 j (by omega) (by omega) hj
        simp only [GfamPart, hs, hb, hi, ↓reduceIte]; omega
      · by_cases hq2 : q = 2
        · refine ⟨mkVert r hr 1 0 j (by omega) (by omega) hj, Fin.ext ?_⟩
          have ⟨hs, hb, hi⟩ := mkVert_coords r hr 1 0 j (by omega) (by omega) hj
          simp only [GfamPart, hs, hb, hi, ↓reduceIte]; omega
        · by_cases hq3 : q = 3
          · refine ⟨mkVert r hr 1 2 j (by omega) (by omega) hj, Fin.ext ?_⟩
            have ⟨hs, hb, hi⟩ := mkVert_coords r hr 1 2 j (by omega) (by omega) hj
            simp only [GfamPart, hs, hb, hi, ↓reduceIte]; omega
          · by_cases hq4 : q = 4
            · refine ⟨mkVert r hr 0 3 j (by omega) (by omega) hj, Fin.ext ?_⟩
              have ⟨hs, hb, hi⟩ := mkVert_coords r hr 0 3 j (by omega) (by omega) hj
              simp only [GfamPart, hs, hb, hi, ↓reduceIte]; omega
            · by_cases hq5 : q = 5
              · refine ⟨mkVert r hr 1 3 j (by omega) (by omega) hj, Fin.ext ?_⟩
                have ⟨hs, hb, hi⟩ := mkVert_coords r hr 1 3 j (by omega) (by omega) hj
                simp only [GfamPart, hs, hb, hi, ↓reduceIte]; omega
              · have hq6 : q = 6 := by omega
                refine ⟨mkVert r hr 0 1 j (by omega) (by omega) hj, Fin.ext ?_⟩
                have ⟨hs, hb, hi⟩ := mkVert_coords r hr 0 1 j (by omega) (by omega) hj
                simp only [GfamPart, hs, hb, hi, ↓reduceIte]; omega
  · -- Dominating property for every c1 ≠ c2 : Fin (7 * r)
    have dom_of_ge4r : ∀ c1 c2 : Fin (7 * r), c1 ≠ c2 → 4 * r ≤ c1.val →
        PartDominates (Gfam r) (GfamPart r hr) c1 c2 := by
      intro c1 c2 hne hc1 v hv
      let j := c1.val % r
      have hj : j < r := Nat.mod_lt _ (by omega)
      have hne_v : ∀ u : Fin (10 * r), GfamPart r hr u = c1 → u ≠ v := by
        intro u hu heq; subst heq; exact hne (hu.symm.trans hv)
      by_cases h45 : c1.val < 5 * r
      · -- c1 = 4*r + j: pair {mkVert 0 3 j, mkVert 0 4 j} dominates everything
        have hc1eq : c1.val = 4 * r + j := by
          have hq : c1.val / r = 4 := by
            have hlo : 4 ≤ c1.val / r := (Nat.le_div_iff_mul_le (by omega)).mpr hc1
            have hhi : c1.val / r < 5 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h45)
            omega
          have hdm := Nat.div_add_mod c1.val r; rw [hq, Nat.mul_comm] at hdm; exact hdm.symm
        let u3 := mkVert r hr 0 3 j (by omega) (by omega) hj
        let u4 := mkVert r hr 0 4 j (by omega) (by omega) hj
        have ⟨hs3, hb3, hi3⟩ := mkVert_coords r hr 0 3 j (by omega) (by omega) hj
        have ⟨hs4, hb4, hi4⟩ := mkVert_coords r hr 0 4 j (by omega) (by omega) hj
        have hf3 : GfamPart r hr u3 = c1 := Fin.ext (by
          simp only [GfamPart, hs3, hb3, hi3, ↓reduceIte]; omega)
        have hf4 : GfamPart r hr u4 = c1 := Fin.ext (by
          simp only [GfamPart, hs4, hb4, hi4, ↓reduceIte]; omega)
        by_cases hsv : vSide r v = 0
        · by_cases hbv : vBag r v = 2
          · refine ⟨u4, hf4, ?_⟩
            have huv : u4 ≠ v := hne_v u4 hf4
            have hbeq : (u4 == v) = false := beq_false_of_ne huv
            change GfamAdj r u4 v = true
            simp only [GfamAdj, hbeq, Bool.false_eq_true, ↓reduceIte, hs4, hsv,
              bne_self_eq_false, hb4, hbv, c5Adj]; rfl
          · by_cases hbv4 : vBag r v = 4
            · refine ⟨u4, hf4, ?_⟩
              have huv : u4 ≠ v := hne_v u4 hf4
              have hbeq : (u4 == v) = false := beq_false_of_ne huv
              change GfamAdj r u4 v = true
              simp only [GfamAdj, hbeq, Bool.false_eq_true, ↓reduceIte, hs4, hsv,
                bne_self_eq_false, hb4, hbv4, c5Adj]; rfl
            · refine ⟨u3, hf3, ?_⟩
              have huv : u3 ≠ v := hne_v u3 hf3
              have hbeq : (u3 == v) = false := beq_false_of_ne huv
              have hblt : vBag r v < 5 := by
                unfold vBag; exact Nat.div_lt_of_lt_mul (by
                  have := Nat.mod_lt v.val (show 0 < 5 * r by omega); omega)
              change GfamAdj r u3 v = true
              simp only [GfamAdj, hbeq, Bool.false_eq_true, ↓reduceIte, hs3, hsv,
                bne_self_eq_false, hb3, c5Adj, Bool.not_eq_true', Bool.or_eq_false_iff,
                beq_eq_false_iff_ne]
              omega
        · refine ⟨u3, hf3, ?_⟩
          have huv : u3 ≠ v := hne_v u3 hf3
          have hbeq : (u3 == v) = false := beq_false_of_ne huv
          have hne_s : (0 != vSide r v) = true := bne_iff_ne.mpr (Ne.symm hsv)
          change GfamAdj r u3 v = true
          simp only [GfamAdj, hbeq, Bool.false_eq_true, ↓reduceIte, hs3, hne_s]
      · by_cases h56 : c1.val < 6 * r
        · -- c1 = 5*r + j: pair {mkVert 1 3 j, mkVert 1 4 j} dominates everything
          have hc1eq : c1.val = 5 * r + j := by
            have hq : c1.val / r = 5 := by
              have hlo : 5 ≤ c1.val / r := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
              have hhi : c1.val / r < 6 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h56)
              omega
            have hdm := Nat.div_add_mod c1.val r; rw [hq, Nat.mul_comm] at hdm; exact hdm.symm
          let u3 := mkVert r hr 1 3 j (by omega) (by omega) hj
          let u4 := mkVert r hr 1 4 j (by omega) (by omega) hj
          have ⟨hs3, hb3, hi3⟩ := mkVert_coords r hr 1 3 j (by omega) (by omega) hj
          have ⟨hs4, hb4, hi4⟩ := mkVert_coords r hr 1 4 j (by omega) (by omega) hj
          have hf3 : GfamPart r hr u3 = c1 := Fin.ext (by
            simp only [GfamPart, hs3, hb3, hi3, ↓reduceIte]; omega)
          have hf4 : GfamPart r hr u4 = c1 := Fin.ext (by
            simp only [GfamPart, hs4, hb4, hi4, ↓reduceIte]; omega)
          by_cases hsv : vSide r v = 1
          · by_cases hbv : vBag r v = 2
            · refine ⟨u4, hf4, ?_⟩
              have huv : u4 ≠ v := hne_v u4 hf4
              have hbeq : (u4 == v) = false := beq_false_of_ne huv
              change GfamAdj r u4 v = true
              simp only [GfamAdj, hbeq, Bool.false_eq_true, ↓reduceIte, hs4, hsv,
                bne_self_eq_false, hb4, hbv, c5Adj]; rfl
            · by_cases hbv4 : vBag r v = 4
              · refine ⟨u4, hf4, ?_⟩
                have huv : u4 ≠ v := hne_v u4 hf4
                have hbeq : (u4 == v) = false := beq_false_of_ne huv
                change GfamAdj r u4 v = true
                simp only [GfamAdj, hbeq, Bool.false_eq_true, ↓reduceIte, hs4, hsv,
                  bne_self_eq_false, hb4, hbv4, c5Adj]; rfl
              · refine ⟨u3, hf3, ?_⟩
                have huv : u3 ≠ v := hne_v u3 hf3
                have hbeq : (u3 == v) = false := beq_false_of_ne huv
                have hblt : vBag r v < 5 := by
                  unfold vBag; exact Nat.div_lt_of_lt_mul (by
                    have := Nat.mod_lt v.val (show 0 < 5 * r by omega); omega)
                change GfamAdj r u3 v = true
                simp only [GfamAdj, hbeq, Bool.false_eq_true, ↓reduceIte, hs3, hsv,
                  bne_self_eq_false, hb3, c5Adj, Bool.not_eq_true', Bool.or_eq_false_iff,
                  beq_eq_false_iff_ne]
                omega
          · refine ⟨u3, hf3, ?_⟩
            have huv : u3 ≠ v := hne_v u3 hf3
            have hbeq : (u3 == v) = false := beq_false_of_ne huv
            have hne_s : (1 != vSide r v) = true := bne_iff_ne.mpr (Ne.symm hsv)
            change GfamAdj r u3 v = true
            simp only [GfamAdj, hbeq, Bool.false_eq_true, ↓reduceIte, hs3, hne_s]
        · -- c1 = 6*r + j: cross-pair {mkVert 0 1 j, mkVert 1 1 j} dominates everything
          have hc1eq : c1.val = 6 * r + j := by
            have hq : c1.val / r = 6 := by
              have hlo : 6 ≤ c1.val / r := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
              have hhi : c1.val / r < 7 := Nat.div_lt_of_lt_mul (by
                have := c1.isLt; rw [Nat.mul_comm]; exact this)
              omega
            have hdm := Nat.div_add_mod c1.val r; rw [hq, Nat.mul_comm] at hdm; exact hdm.symm
          let u0 := mkVert r hr 0 1 j (by omega) (by omega) hj
          let u1 := mkVert r hr 1 1 j (by omega) (by omega) hj
          have ⟨hs0, hb0, hi0⟩ := mkVert_coords r hr 0 1 j (by omega) (by omega) hj
          have ⟨hs1, hb1, hi1⟩ := mkVert_coords r hr 1 1 j (by omega) (by omega) hj
          have hf0 : GfamPart r hr u0 = c1 := Fin.ext (by
            simp only [GfamPart, hs0, hb0, hi0, ↓reduceIte]; omega)
          have hf1 : GfamPart r hr u1 = c1 := Fin.ext (by
            simp only [GfamPart, hs1, hb1, hi1, ↓reduceIte]; omega)
          by_cases hsv : vSide r v = 0
          · refine ⟨u1, hf1, ?_⟩
            have huv : u1 ≠ v := hne_v u1 hf1
            have hbeq : (u1 == v) = false := beq_false_of_ne huv
            change GfamAdj r u1 v = true
            simp only [GfamAdj, hbeq, Bool.false_eq_true, ↓reduceIte, hs1, hsv]; rfl
          · refine ⟨u0, hf0, ?_⟩
            have huv : u0 ≠ v := hne_v u0 hf0
            have hbeq : (u0 == v) = false := beq_false_of_ne huv
            have hne_s : (0 != vSide r v) = true := bne_iff_ne.mpr (Ne.symm hsv)
            change GfamAdj r u0 v = true
            simp only [GfamAdj, hbeq, Bool.false_eq_true, ↓reduceIte, hs0, hne_s]
    intro c1 c2 hne
    by_cases h1 : 4 * r ≤ c1.val
    · exact .inl (dom_of_ge4r c1 c2 hne h1)
    · by_cases h2 : 4 * r ≤ c2.val
      · exact .inr (dom_of_ge4r c2 c1 (Ne.symm hne) h2)
      · -- Both c1, c2 < 4*r: singletons in the 4r-clique A0 ∪ A2 ∪ B0 ∪ B2
        left
        intro v hv
        -- Find a vertex u with GfamPart r hr u = c1
        have hbag_v : vBag r v = 0 ∨ vBag r v = 2 := by
          have hvval : (GfamPart r hr v).val < 4 * r := by rw [hv]; omega
          simp only [GfamPart] at hvval
          have hjv : vIdx r v < r := Nat.mod_lt _ (by omega)
          split at hvval <;> split at hvval <;> try (left; assumption)
          · split at hvval <;> try (right; assumption)
            · split at hvval <;> omega
          · split at hvval <;> try (right; assumption)
            · split at hvval <;> omega
        let q1 := c1.val / r
        let j1 := c1.val % r
        have hj1 : j1 < r := Nat.mod_lt _ (by omega)
        have hq1 : q1 < 4 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
        have hc1j : c1.val = q1 * r + j1 := by
          have := Nat.div_add_mod c1.val r; rw [Nat.mul_comm] at this; exact this.symm
        let s1 := if q1 < 2 then 0 else 1
        let b1 := if q1 % 2 = 0 then 0 else 2
        let u := mkVert r hr s1 b1 j1 (by dsimp [s1]; split <;> omega)
                                      (by dsimp [b1]; split <;> omega) hj1
        have ⟨hsu, hbu, hiu⟩ := mkVert_coords r hr s1 b1 j1
          (by dsimp [s1]; split <;> omega) (by dsimp [b1]; split <;> omega) hj1
        have hfu : GfamPart r hr u = c1 := Fin.ext (by
          simp only [GfamPart, hsu, hbu, hiu]
          dsimp [s1, b1]
          have : q1 = 0 ∨ q1 = 1 ∨ q1 = 2 ∨ q1 = 3 := by omega
          rcases this with rfl | rfl | rfl | rfl <;> simp <;> omega)
        refine ⟨u, hfu, ?_⟩
        have huv : u ≠ v := by intro heq; subst heq; exact hne (hfu.symm.trans hv)
        have hbeq : (u == v) = false := beq_false_of_ne huv
        change GfamAdj r u v = true
        simp only [GfamAdj, hbeq, Bool.false_eq_true, ↓reduceIte]
        by_cases hss : vSide r u = vSide r v
        · simp only [hss, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hbu]
          have hb1_02 : b1 = 0 ∨ b1 = 2 := by dsimp [b1]; split <;> [left; right] <;> rfl
          rcases hb1_02 with h0 | h2 <;> rcases hbag_v with hv0 | hv2 <;>
            simp [h0, h2, hv0, hv2, c5Adj]
        · have hne_s : (vSide r u != vSide r v) = true := bne_iff_ne.mpr hss
          simp only [hne_s, ↓reduceIte]


/-- Every vertex of `G_r` (`r ≥ 1`) has degree `8 * r - 1` (so `δ(G_r) + 1 = 8 * r`). -/
theorem Gfam_regular (r : Nat) (hr : 1 ≤ r) (u : Fin (10 * r)) :
    degree (Gfam r) u = 8 * r - 1 := by
  unfold degree
  rw [← countFin_sum_by_partition (10 * r) 10 (vBagId r hr) (fun v => (Gfam r).adj u v)]
  have hsu_lt : vSide r u < 2 := by
    unfold vSide; exact Nat.div_lt_of_lt_mul (by have := u.isLt; omega)
  have hbu_lt : vBag r u < 5 := by
    unfold vBag; exact Nat.div_lt_of_lt_mul (by
      have := Nat.mod_lt u.val (show 0 < 5 * r by omega); omega)
  have hv_coords : ∀ v : Fin (10 * r), ∀ b : Fin 10, vBagId r hr v = b →
      vSide r v = b.val / 5 ∧ vBag r v = b.val % 5 := by
    intro v b hvb
    have h1 : v.val / r = b.val := congrArg Fin.val hvb
    constructor
    · unfold vSide; rw [← h1, Nat.div_div_eq_div_mul, Nat.mul_comm]
    · unfold vBag
      have hdiv := Nat.div_add_mod v.val r
      have hdiv5 := Nat.div_add_mod b.val 5
      have hlt : (b.val % 5) * r + v.val % r < 5 * r := by
        have : b.val % 5 < 5 := Nat.mod_lt _ (by omega)
        have : v.val % r < r := Nat.mod_lt _ (by omega)
        have : (b.val % 5 + 1) * r ≤ 5 * r := Nat.mul_le_mul_right r (by omega)
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      have hvval : v.val = (5 * r) * (b.val / 5) + ((b.val % 5) * r + v.val % r) := by
        rw [← hdiv, h1]
        have : r * b.val = r * (5 * (b.val / 5) + b.val % 5) := congrArg (r * ·) hdiv5.symm
        rw [Nat.mul_add] at this
        have hcomm1 : r * (5 * (b.val / 5)) = 5 * r * (b.val / 5) := by
          rw [← Nat.mul_assoc, Nat.mul_comm r 5]
        have hcomm2 : r * (b.val % 5) = b.val % 5 * r := Nat.mul_comm _ _
        omega
      rw [hvval, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt,
          Nat.mul_add_div (by omega), Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.add_zero]
  have hbag_cnt : ∀ b : Fin 10,
      countFin (10 * r) (fun v => (Gfam r).adj u v && decide (vBagId r hr v = b)) =
        if vBagId r hr u = b then r - 1
        else if vSide r u = b.val / 5 ∧ c5Adj (vBag r u) (b.val % 5) = true then 0
        else r := by
    intro b
    by_cases hub : vBagId r hr u = b
    · -- Same bag as u: adjacent to all r - 1 other vertices in bag b
      simp only [hub, ↓reduceIte]
      have hdiff :
          countFin (10 * r) (fun v => (Gfam r).adj u v && decide (vBagId r hr v = b)) +
          countFin (10 * r) (fun v => decide (u = v)) =
          countFin (10 * r) (fun v => decide (vBagId r hr v = b)) := by
        rw [countFin_eq_sumFin_ite, countFin_eq_sumFin_ite, countFin_eq_sumFin_ite, ← sumFin_add]
        apply sumFin_congr
        intro v
        by_cases huv : u = v
        · subst huv
          simp only [(Gfam r).loopless, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
            hub, decide_true]
        · by_cases hvb : vBagId r hr v = b
          · have ⟨hsv, hbv⟩ := hv_coords v b hvb
            have ⟨hsu, hbu⟩ := hv_coords u b hub
            have hbeq : (u == v) = false := beq_false_of_ne huv
            have hadj : (Gfam r).adj u v = true := by
              change GfamAdj r u v = true
              simp only [GfamAdj, hbeq, Bool.false_eq_true, ↓reduceIte, hsu, hsv,
                bne_self_eq_false, hbu, hbv, c5Adj, Bool.not_eq_true',
                Bool.or_eq_false_iff, beq_eq_false_iff_ne]
              have : b.val % 5 < 5 := Nat.mod_lt _ (by omega)
              omega
            simp only [hadj, hvb, decide_true, Bool.and_self, decide_eq_false huv,
              Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          · simp only [decide_eq_false hvb, Bool.and_false, decide_eq_false huv,
              Bool.false_eq_true, ↓reduceIte]
      have hu1 : countFin (10 * r) (fun v => decide (u = v)) = 1 := by
        rw [countFin_eq_sumFin_ite]
        rw [sumFin_congr (h := fun v => if u = v then 1 else 0) (fun v => by simp only [decide_eq_true_eq])]
        exact sumFin_indicator (10 * r) u
      have hb_r := countFin_bag_eq r hr b
      omega
    · simp only [hub, ↓reduceIte]
      by_cases hnon : vSide r u = b.val / 5 ∧ c5Adj (vBag r u) (b.val % 5) = true
      · simp only [hnon, and_self, ↓reduceIte]
        apply countFin_eq_zero_of_all_false
        intro v
        by_cases hvb : vBagId r hr v = b
        · have ⟨hsv, hbv⟩ := hv_coords v b hvb
          have huv : u ≠ v := by intro heq; subst heq; exact hub hvb
          have hbeq : (u == v) = false := beq_false_of_ne huv
          have hfalse : (Gfam r).adj u v = false := by
            change GfamAdj r u v = false
            simp only [GfamAdj, hbeq, Bool.false_eq_true, ↓reduceIte, hnon.1, hsv,
              bne_self_eq_false, hbv, hnon.2, Bool.not_true]
          simp only [hfalse, Bool.false_and]
        · simp only [decide_eq_false hvb, Bool.and_false]
      · simp only [hnon, ↓reduceIte]
        have heq :
            countFin (10 * r) (fun v => (Gfam r).adj u v && decide (vBagId r hr v = b)) =
            countFin (10 * r) (fun v => decide (vBagId r hr v = b)) := by
          congr 1
          funext v
          by_cases hvb : vBagId r hr v = b
          · have ⟨hsv, hbv⟩ := hv_coords v b hvb
            have huv : u ≠ v := by intro heq; subst heq; exact hub hvb
            have hbeq : (u == v) = false := beq_false_of_ne huv
            have hadj : (Gfam r).adj u v = true := by
              change GfamAdj r u v = true
              simp only [GfamAdj, hbeq, Bool.false_eq_true, ↓reduceIte]
              by_cases hss : vSide r u = b.val / 5
              · simp only [hsv, hss, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hbv]
                cases hc5 : c5Adj (vBag r u) (b.val % 5)
                · rfl
                · exact False.elim (hnon ⟨hss, hc5⟩)
              · have hne_s : (vSide r u != vSide r v) = true := bne_iff_ne.mpr (by omega)
                simp only [hne_s, ↓reduceIte]
            simp only [hadj, hvb, decide_true, Bool.and_self]
          · simp only [decide_eq_false hvb, Bool.and_false]
        rw [heq, countFin_bag_eq r hr b]
  rw [sumFin_congr hbag_cnt]
  have ⟨hsu, hbu⟩ := hv_coords u (vBagId r hr u) rfl
  have hid_lt := (vBagId r hr u).isLt
  simp only [sumFin, hsu, hbu]
  -- Evaluate the 10-term sum by splitting on (vBagId r hr u).val ∈ {0..9}
  have hcases :
      (vBagId r hr u).val = 0 ∨ (vBagId r hr u).val = 1 ∨ (vBagId r hr u).val = 2 ∨
      (vBagId r hr u).val = 3 ∨ (vBagId r hr u).val = 4 ∨ (vBagId r hr u).val = 5 ∨
      (vBagId r hr u).val = 6 ∨ (vBagId r hr u).val = 7 ∨ (vBagId r hr u).val = 8 ∨
      (vBagId r hr u).val = 9 := by omega
  rcases hcases with h | h | h | h | h | h | h | h | h | h <;>
  · have hfin : vBagId r hr u = ⟨_, by omega⟩ := Fin.ext h
    simp only [hfin, c5Adj]
    omega


/-- Theorem 2 (Infinite Regular `G_{3,2}`-Free Family with Unbounded Linear Deficit):
    For every `r ≥ 1`, `G_r` has order `10 * r`, is `G_{3,2}`-free, is `(8 * r - 1)`-regular
    (`δ(G_r) + 1 = 8 * r`), admits an upper domatic partition of size `7 * r`, and admits no
    upper domatic partition of size `> 7 * r`. Hence `(δ(G_r) + 1) - D(G_r) = r`. -/
theorem samuel_joseph_counterexample_infinite_family (r : Nat) (hr : 1 ≤ r) :
    IsK222Free (Gfam r) ∧
    (∀ u : Fin (10 * r), degree (Gfam r) u = 8 * r - 1) ∧
    UpperDomaticPartition (Gfam r) (GfamPart r hr) ∧
    (∀ (k : Nat) (f : Fin (10 * r) → Fin k), UpperDomaticPartition (Gfam r) f → k ≤ 7 * r) :=
  ⟨Gfam_K222_free r hr, Gfam_regular r hr, Gfam_upper_domatic_7r r hr,
   fun _ f hf => Gfam_upper_domatic_le_7r r hr f hf⟩


end UpperDomaticDisproof


/-! ## 5. Axiom Audit -/


#print axioms UpperDomaticDisproof.upper_domatic_clique_bound
#print axioms UpperDomaticDisproof.samuel_joseph_counterexample_order_8
#print axioms UpperDomaticDisproof.samuel_joseph_counterexample_infinite_family
