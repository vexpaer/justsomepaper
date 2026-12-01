import Mathlib.Data.Finset.Basic
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Nat.Lattice
import Mathlib.Tactic


/-!
# Disproof of You and Shen (2013) Conjecture 5.3 on Sign Pattern Bases


In L. You and J. Shen, *A survey on bases of sign pattern matrices*,
Linear Algebra and its Applications 439 (2013), 346–357
(DOI: 10.1016/j.laa.2013.03.020,
PDF: https://statics.scnu.edu.cn/pics/userfiles/2024/1211/20241211093944252.pdf),
Section 5 introduces for any primitive digraph `D`:
- `exp2(D)`: the smallest positive integer `k` such that every ordered pair `(u, v)` is
  joined by two essentially different walks of length `k` (walks with distinct arc multisets).
- `b(D) = min_S b(S)`: the minimum base over all non-powerful signings `S` of `D`, where
  `b(S)` is the smallest positive integer `k` such that every ordered pair `(u, v)` is joined
  by a pair of SSSD walks (same start, same end, same length, different signs) of length `k`.


You and Shen proved `exp2(D) ≤ b(D)` (Proposition 5.2) and conjectured in Conjecture 5.3
that `exp2(D) = b(D)` for every primitive digraph `D`.


This file formalizes these definitions verbatim and proves without `sorry`:
1. `proposition_5_2`: `exp2 D ≤ baseDigraph D` whenever `baseDigraph D` is witnessed.
2. `isPrimitive_Dn` and `exp2_Dn`: for every `n ≥ 3`, `Dn n` (the directed `n`-cycle with
   all `n` self-loops) is primitive and satisfies `exp2 (Dn n) = n`.
3. `not_hasSSSDWalks_Dn_odd`: for every odd `n ≥ 3` and every valid signing `s`,
   `¬ HasSSSDWalks (Dn n) s n`.
4. `baseDigraph_Dn_odd`: for every odd `n ≥ 3`, `baseDigraph (Dn n) = n + 1`.
5. `baseDigraph_Dn_even`: for every even `n ≥ 4`, `baseDigraph (Dn n) = n`.
6. `D3_counterexample` and `disproof_YouShenConjecture53`: `exp2 (Dn 3) = 3 < 4 = baseDigraph (Dn 3)`
   and `¬ YouShenConjecture53`.
-/


namespace YouShen2013


/-! ## Section 1: Digraphs, Walks, Arc Multisets, Signings, `exp2`, and `b(D)` -/


/-- A walk of length `k` from `u` to `v` in a digraph `D` on `Fin n`. -/
structure Walk {n : ℕ} (D : Fin n → Fin n → Bool) (u v : Fin n) (k : ℕ) where
  vertices : Fin (k + 1) → Fin n
  start_eq : vertices 0 = u
  end_eq : vertices (Fin.last k) = v
  valid : ∀ i : Fin k, D (vertices i.castSucc) (vertices i.succ) = true


/-- The arc multiset `E(W)` of a walk `W`, counting multiplicities of repeated arcs. -/
def Walk.edgeMultiset {n : ℕ} {D : Fin n → Fin n → Bool} {u v : Fin n} {k : ℕ}
    (w : Walk D u v k) : Multiset (Fin n × Fin n) :=
  (Finset.univ : Finset (Fin k)).val.map fun i => (w.vertices i.castSucc, w.vertices i.succ)


/-- A valid signing assigns `+1` or `-1` to every arc. -/
def IsValidSigning {n : ℕ} (s : Fin n → Fin n → ℤ) : Prop :=
  ∀ u v : Fin n, s u v = 1 ∨ s u v = -1


/-- The sign `sgn_S(W)` of a walk `W` under signing `s`. -/
def Walk.sign {n : ℕ} {D : Fin n → Fin n → Bool} {u v : Fin n} {k : ℕ}
    (s : Fin n → Fin n → ℤ) (w : Walk D u v k) : ℤ :=
  ∏ i : Fin k, s (w.vertices i.castSucc) (w.vertices i.succ)


lemma Walk.sign_eq_multiset_prod {n : ℕ} {D : Fin n → Fin n → Bool} {u v : Fin n} {k : ℕ}
    (s : Fin n → Fin n → ℤ) (w : Walk D u v k) :
    w.sign s = (w.edgeMultiset.map fun e => s e.1 e.2).prod := by
  unfold Walk.sign Walk.edgeMultiset
  rw [Multiset.map_map, Finset.prod_eq_multiset_prod]
  rfl


lemma Walk.edgeMultiset_ne_of_sign_ne {n : ℕ} {D : Fin n → Fin n → Bool} {u v : Fin n} {k : ℕ}
    {s : Fin n → Fin n → ℤ} {w₁ w₂ : Walk D u v k} (h : w₁.sign s ≠ w₂.sign s) :
    w₁.edgeMultiset ≠ w₂.edgeMultiset := by
  intro heq
  apply h
  rw [Walk.sign_eq_multiset_prod, Walk.sign_eq_multiset_prod, heq]


def Walk.castEndLength {n : ℕ} {D : Fin n → Fin n → Bool}
    {u v v' : Fin n} {k k' : ℕ} (hv : v = v') (hk : k = k')
    (w : Walk D u v k) : Walk D u v' k' :=
  cast (congrArg (fun m => Walk D u v' m) hk)
    (cast (congrArg (fun z => Walk D u z k) hv) w)

@[simp] lemma Walk.edgeMultiset_castEndLength {n : ℕ} {D : Fin n → Fin n → Bool}
    {u v v' : Fin n} {k k' : ℕ} (hv : v = v') (hk : k = k')
    (w : Walk D u v k) :
    (Walk.castEndLength hv hk w).edgeMultiset = w.edgeMultiset := by
  cases hv
  cases hk
  rfl

@[simp] lemma Walk.sign_castEndLength {n : ℕ} {D : Fin n → Fin n → Bool}
    {u v v' : Fin n} {k k' : ℕ} {s : Fin n → Fin n → ℤ}
    (hv : v = v') (hk : k = k') (w : Walk D u v k) :
    (Walk.castEndLength hv hk w).sign s = w.sign s := by
  rw [Walk.sign_eq_multiset_prod, Walk.sign_eq_multiset_prod,
    Walk.edgeMultiset_castEndLength]

/-- A digraph `D` is primitive if there exists `k > 0` with a walk of length `k` between all pairs. -/
def IsPrimitive {n : ℕ} (D : Fin n → Fin n → Bool) : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∀ u v : Fin n, Nonempty (Walk D u v k)


/-- Every pair `(u, v)` is joined by two essentially different walks of length `k`. -/
def HasEssDiffWalks {n : ℕ} (D : Fin n → Fin n → Bool) (k : ℕ) : Prop :=
  ∀ u v : Fin n, ∃ w₁ w₂ : Walk D u v k, w₁.edgeMultiset ≠ w₂.edgeMultiset


/-- Every pair `(u, v)` is joined by a pair of SSSD walks of length `k` under signing `s`. -/
def HasSSSDWalks {n : ℕ} (D : Fin n → Fin n → Bool) (s : Fin n → Fin n → ℤ) (k : ℕ) : Prop :=
  ∀ u v : Fin n, ∃ w₁ w₂ : Walk D u v k, w₁.sign s ≠ w₂.sign s


/-- `exp₂(D)` from You & Shen (2013, p. 354). -/
noncomputable def exp2 {n : ℕ} (D : Fin n → Fin n → Bool) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ HasEssDiffWalks D k}


/-- `b(D) = min_S b(S)` from You & Shen (2013, p. 355). -/
noncomputable def baseDigraph {n : ℕ} (D : Fin n → Fin n → Bool) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ ∃ s : Fin n → Fin n → ℤ, IsValidSigning s ∧ HasSSSDWalks D s k}


/-- Proposition 5.2 of You & Shen (2013): `exp₂(D) ≤ b(D)`. -/
theorem proposition_5_2 {n : ℕ} (D : Fin n → Fin n → Bool)
    (hne : {k : ℕ | 0 < k ∧ ∃ s : Fin n → Fin n → ℤ, IsValidSigning s ∧ HasSSSDWalks D s k}.Nonempty) :
    exp2 D ≤ baseDigraph D := by
  apply le_csInf hne
  intro k ⟨hk, s, _, hsssd⟩
  apply Nat.sInf_le
  refine ⟨hk, fun u v => ?_⟩
  rcases hsssd u v with ⟨w₁, w₂, hneq⟩
  exact ⟨w₁, w₂, Walk.edgeMultiset_ne_of_sign_ne hneq⟩


/-- Exact statement of Conjecture 5.3 of You & Shen (LAA 439, 2013, p. 355). -/
def YouShenConjecture53 : Prop :=
  ∀ (n : ℕ) (D : Fin n → Fin n → Bool), IsPrimitive D → exp2 D = baseDigraph D


/-! ## Section 2: The Directed `n`-Cycle with All Self-Loops (`Dn n`) -/


/-- The digraph `D_n` on `Fin n`: all self-loops `(i, i)` and cycle arcs `(i, i + 1 mod n)`. -/
def Dn (n : ℕ) (u v : Fin n) : Bool :=
  decide (v = u ∨ v.val = (u.val + 1) % n)


/-- Next vertex on the directed `n`-cycle. -/
def nextVertex {n : ℕ} (hn : 0 < n) (u : Fin n) : Fin n :=
  ⟨(u.val + 1) % n, Nat.mod_lt _ hn⟩


/-- Vertex reached after `t` cycle steps from `u`. -/
def shiftVertex {n : ℕ} (hn : 0 < n) (u : Fin n) (t : ℕ) : Fin n :=
  ⟨(u.val + t) % n, Nat.mod_lt _ hn⟩


lemma shiftVertex_zero {n : ℕ} (hn : 0 < n) (u : Fin n) :
    shiftVertex hn u 0 = u := by
  ext
  simp [shiftVertex, Nat.mod_eq_of_lt u.isLt]


lemma shiftVertex_succ {n : ℕ} (hn : 0 < n) (u : Fin n) (t : ℕ) :
    shiftVertex hn u (t + 1) = nextVertex hn (shiftVertex hn u t) := by
  ext
  simp only [shiftVertex, nextVertex]
  rw [Nat.mod_add_mod, add_assoc]


lemma Dn_loop {n : ℕ} (u : Fin n) : Dn n u u = true := by
  simp [Dn]


lemma Dn_step {n : ℕ} (hn : 0 < n) (u : Fin n) : Dn n u (nextVertex hn u) = true := by
  simp [Dn, nextVertex]


lemma nextVertex_ne_self {n : ℕ} (hn : 2 ≤ n) (u : Fin n) :
    nextVertex (by omega : 0 < n) u ≠ u := by
  intro h
  have hv : (u.val + 1) % n = u.val := congrArg Fin.val h
  by_cases hlt : u.val + 1 < n
  · rw [Nat.mod_eq_of_lt hlt] at hv
    omega
  · have heq : u.val + 1 = n := by omega
    rw [heq, Nat.mod_self] at hv
    omega


/-- A walk taking `a` loops at `u`, then `b` cycle steps, then `c` loops at `shiftVertex hn u b`. -/
def twoLoopWalk {n : ℕ} (hn : 0 < n) (u : Fin n) (a b c : ℕ) :
    Walk (Dn n) u (shiftVertex hn u b) (a + b + c) where
  vertices j :=
    if j.val ≤ a then u
    else if j.val ≤ a + b then shiftVertex hn u (j.val - a)
    else shiftVertex hn u b
  start_eq := by simp
  end_eq := by
    simp only [Fin.val_last]
    split_ifs with h1 h2
    · have hb : b = 0 := by omega
      subst hb
      exact (shiftVertex_zero hn u).symm
    · have hc : c = 0 := by omega
      have hsub : a + b + c - a = b := by omega
      rw [hsub]
    · rfl
  valid i := by
    have hsucc : i.succ.val = i.val + 1 := by simp
    have hcast : i.castSucc.val = i.val := rfl
    split_ifs with h1 h2 h3 h4 h5 h6
    · exact Dn_loop u
    · have hi : i.val = a := by omega
      have hsub : i.val + 1 - a = 1 := by omega
      rw [hsucc, hsub, show shiftVertex hn u 1 = nextVertex hn u from by
        rw [show (1 : ℕ) = 0 + 1 from rfl, shiftVertex_succ, shiftVertex_zero]]
      exact Dn_step hn u
    · have hb : b = 0 := by omega
      subst b
      rw [shiftVertex_zero]
      exact Dn_loop u
    · omega
    · have hsub : i.val + 1 - a = (i.val - a) + 1 := by omega
      rw [hcast, hsucc, hsub, shiftVertex_succ]
      exact Dn_step hn _
    · have hi : i.val = a + b := by omega
      have hsub : i.val - a = b := by omega
      rw [hcast, hsub]
      exact Dn_loop _
    · omega
    · omega
    · exact Dn_loop _


/-- A walk taking `a` loops at `u`, `r` cycle steps, `1` loop at `u + r`, and `b` cycle steps. -/
def insertLoopWalk {n : ℕ} (hn : 0 < n) (u : Fin n) (a r b : ℕ) :
    Walk (Dn n) u (shiftVertex hn u (r + b)) (a + r + 1 + b) where
  vertices j :=
    if j.val ≤ a then u
    else if j.val ≤ a + r then shiftVertex hn u (j.val - a)
    else if j.val = a + r + 1 then shiftVertex hn u r
    else shiftVertex hn u (j.val - a - 1)
  start_eq := by simp
  end_eq := by
    simp only [Fin.val_last]
    split_ifs with h1 h2 h3
    · omega
    · omega
    · have hb : b = 0 := by omega
      subst hb
      simp
    · have hsub : a + r + 1 + b - a - 1 = r + b := by omega
      rw [hsub]
  valid i := by
    have hsucc : i.succ.val = i.val + 1 := by simp
    have hcast : i.castSucc.val = i.val := rfl
    split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    · exact Dn_loop u
    · have hi : i.val = a := by omega
      have hsub : i.val + 1 - a = 1 := by omega
      rw [hsucc, hsub, show shiftVertex hn u 1 = nextVertex hn u from by
        rw [show (1 : ℕ) = 0 + 1 from rfl, shiftVertex_succ, shiftVertex_zero]]
      exact Dn_step hn u
    · have hi : i.val = a := by omega
      have hr : r = 0 := by omega
      subst hr
      rw [shiftVertex_zero]
      exact Dn_loop u
    · omega
    · omega
    · have hsub : i.val + 1 - a = (i.val - a) + 1 := by omega
      rw [hcast, hsucc, hsub, shiftVertex_succ]
      exact Dn_step hn _
    · have hi : i.val = a + r := by omega
      have hsub : i.val - a = r := by omega
      rw [hcast, hsub]
      exact Dn_loop _
    · omega
    · omega
    · omega
    · omega
    · have hi : i.val = a + r + 1 := by omega
      have hsub : i.val + 1 - a - 1 = r + 1 := by omega
      rw [hsucc, hsub, shiftVertex_succ]
      exact Dn_step hn _
    · omega
    · omega
    · omega
    · have hsub : i.val + 1 - a - 1 = (i.val - a - 1) + 1 := by omega
      rw [hcast, hsucc, hsub, shiftVertex_succ]
      exact Dn_step hn _


/-- Primitivity of `D_n` for `n ≥ 3`. -/
theorem isPrimitive_Dn {n : ℕ} (hn : 3 ≤ n) : IsPrimitive (Dn n) := by
  have hn0 : 0 < n := by omega
  refine ⟨n - 1, by omega, fun u v => ?_⟩
  let d := (v.val + n - u.val) % n
  have hd_lt : d < n := Nat.mod_lt _ hn0
  have hv_eq : shiftVertex hn0 u d = v := by
    ext
    simp only [shiftVertex, d]
    have h1 : u.val + (v.val + n - u.val) % n ≡ u.val + (v.val + n - u.val) [MOD n] :=
      Nat.ModEq.add_left _ (Nat.mod_modEq _ _)
    have h2 : u.val + (v.val + n - u.val) = v.val + n := by omega
    rw [h2] at h1
    change (u.val + (v.val + n - u.val) % n) % n = v.val
    rw [Nat.ModEq] at h1
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt]
  have hlen : (n - 1 - d) + d + 0 = n - 1 := by omega
  let w := twoLoopWalk hn0 u (n - 1 - d) d 0
  exact ⟨hlen ▸ hv_eq ▸ w⟩


/-! ## Section 3: Cycle-Step Invariant and `exp₂(D_n) = n` -/


/-- Set of step indices where walk `w` takes a cycle arc rather than a loop. -/
def cycleSteps {n : ℕ} {u v : Fin n} {k : ℕ} (w : Walk (Dn n) u v k) : Finset (Fin k) :=
  Finset.univ.filter fun i : Fin k => w.vertices i.succ ≠ w.vertices i.castSucc


lemma walk_step_cases {n : ℕ} {u v : Fin n} {k : ℕ} (w : Walk (Dn n) u v k) (i : Fin k) :
    w.vertices i.succ = w.vertices i.castSucc ∨
    (w.vertices i.succ).val = ((w.vertices i.castSucc).val + 1) % n := by
  have hv := w.valid i
  simpa [Dn] using hv


lemma vertices_val_mod_eq {n : ℕ} (hn : 0 < n) {u v : Fin n} {k : ℕ}
    (w : Walk (Dn n) u v k) :
    ∀ j : Fin (k + 1),
      (w.vertices j).val =
        (u.val + (Finset.univ.filter fun i : Fin k =>
          i.val < j.val ∧ w.vertices i.succ ≠ w.vertices i.castSucc).card) % n := by
  intro j
  rcases j with ⟨m, hm⟩
  induction m with
  | zero =>
    have hempty : (Finset.univ.filter fun i : Fin k =>
        i.val < 0 ∧ w.vertices i.succ ≠ w.vertices i.castSucc) = ∅ := by
      ext i
      simp
    rw [hempty, Finset.card_empty, add_zero]
    change (w.vertices 0).val = u.val % n
    rw [w.start_eq, Nat.mod_eq_of_lt u.isLt]
  | succ m ih =>
    have hm_lt : m < k := by omega
    let i₀ : Fin k := ⟨m, hm_lt⟩
    have ih' := ih (by omega)
    have hcast : (⟨m, by omega⟩ : Fin (k + 1)) = i₀.castSucc := rfl
    have hsucc : (⟨m + 1, hm⟩ : Fin (k + 1)) = i₀.succ := rfl
    have hcast_val : i₀.castSucc.val = m := rfl
    have hsucc_val : i₀.succ.val = m + 1 := by simp [i₀]
    rw [hcast] at ih'
    simp only [hcast_val] at ih'
    rw [hsucc]
    simp only [hsucc_val]
    rcases walk_step_cases w i₀ with heq | hstep
    · have hfilt : (Finset.univ.filter fun i : Fin k =>
          i.val < m + 1 ∧ w.vertices i.succ ≠ w.vertices i.castSucc) =
          (Finset.univ.filter fun i : Fin k =>
          i.val < m ∧ w.vertices i.succ ≠ w.vertices i.castSucc) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hlt, hne⟩
          by_cases hlt' : i.val < m
          · exact ⟨hlt', hne⟩
          · have hval : i.val = m := by omega
            have hi : i = i₀ := Fin.ext (by simpa [i₀] using hval)
            have heq' : w.vertices i.succ = w.vertices i.castSucc := by
              simpa [hi] using heq
            exact False.elim (hne heq')
        · rintro ⟨hlt, hne⟩
          exact ⟨by omega, hne⟩
      rw [hfilt, heq]
      exact ih'
    · by_cases heq : w.vertices i₀.succ = w.vertices i₀.castSucc
      · have hfilt : (Finset.univ.filter fun i : Fin k =>
            i.val < m + 1 ∧ w.vertices i.succ ≠ w.vertices i.castSucc) =
            (Finset.univ.filter fun i : Fin k =>
            i.val < m ∧ w.vertices i.succ ≠ w.vertices i.castSucc) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hlt, hne⟩
            by_cases hlt' : i.val < m
            · exact ⟨hlt', hne⟩
            · have hval : i.val = m := by omega
              have hi : i = i₀ := Fin.ext (by simpa [i₀] using hval)
              have heq' : w.vertices i.succ = w.vertices i.castSucc := by
                simpa [hi] using heq
              exact False.elim (hne heq')
          · rintro ⟨hlt, hne⟩
            exact ⟨by omega, hne⟩
        rw [hfilt, heq]
        exact ih'
      · have hfilt : (Finset.univ.filter fun i : Fin k =>
            i.val < m + 1 ∧ w.vertices i.succ ≠ w.vertices i.castSucc) =
            insert i₀ (Finset.univ.filter fun i : Fin k =>
            i.val < m ∧ w.vertices i.succ ≠ w.vertices i.castSucc) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · rintro ⟨hlt, hne⟩
            by_cases hlt' : i.val < m
            · exact Or.inr ⟨hlt', hne⟩
            · have hval : i.val = m := by omega
              exact Or.inl (Fin.ext (by simpa [i₀] using hval))
          · rintro (hi | hi)
            · subst i
              exact ⟨by simp [i₀], heq⟩
            · exact ⟨by omega, hi.2⟩
        have hnotmem : i₀ ∉ Finset.univ.filter (fun i : Fin k =>
            i.val < m ∧ w.vertices i.succ ≠ w.vertices i.castSucc) := by
          simp [i₀]
        rw [hfilt, Finset.card_insert_of_notMem hnotmem, hstep, ih']
        rw [Nat.mod_add_mod, add_assoc]


lemma end_val_mod_eq {n : ℕ} (hn : 0 < n) {u v : Fin n} {k : ℕ}
    (w : Walk (Dn n) u v k) :
    v.val = (u.val + (cycleSteps w).card) % n := by
  have h := vertices_val_mod_eq hn w (Fin.last k)
  rw [w.end_eq] at h
  have hfilt : (Finset.univ.filter fun i : Fin k =>
      i.val < (Fin.last k).val ∧ w.vertices i.succ ≠ w.vertices i.castSucc) = cycleSteps w := by
    ext i
    simp [cycleSteps, i.isLt]
  rw [hfilt] at h
  exact h


lemma walk_all_loops_of_card_zero {n : ℕ} (hn : 0 < n) {u v : Fin n} {k : ℕ}
    (w : Walk (Dn n) u v k) (h0 : (cycleSteps w).card = 0) :
    ∀ j : Fin (k + 1), w.vertices j = u := by
  have hempty : cycleSteps w = ∅ := Finset.card_eq_zero.mp h0
  intro j
  have hv := vertices_val_mod_eq hn w j
  have hsub : (Finset.univ.filter fun i : Fin k =>
      i.val < j.val ∧ w.vertices i.succ ≠ w.vertices i.castSucc) = ∅ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty]
    constructor
    · rintro ⟨_, hne⟩
      have hmem : i ∈ cycleSteps w := by simp [cycleSteps, hne]
      rw [hempty] at hmem
      exact Finset.notMem_empty i hmem
    · intro hfalse
      exact False.elim hfalse
  rw [hsub, Finset.card_empty, add_zero, Nat.mod_eq_of_lt u.isLt] at hv
  exact Fin.ext hv


lemma edgeMultiset_eq_replicate_of_card_zero {n : ℕ} (hn : 0 < n) {u v : Fin n} {k : ℕ}
    (w : Walk (Dn n) u v k) (h0 : (cycleSteps w).card = 0) :
    w.edgeMultiset = Multiset.replicate k (u, u) := by
  have hall := walk_all_loops_of_card_zero hn w h0
  unfold Walk.edgeMultiset
  have hmap : ((Finset.univ : Finset (Fin k)).val.map fun i =>
      (w.vertices i.castSucc, w.vertices i.succ)) =
      (Finset.univ : Finset (Fin k)).val.map (fun _ => (u, u)) := by
    congr 1
    funext i
    rw [hall, hall]
  rw [hmap, Multiset.map_const', Finset.card_val, Finset.card_fin]


lemma not_hasEssDiffWalks_Dn_lt {n : ℕ} (hn : 3 ≤ n) {k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    ¬ HasEssDiffWalks (Dn n) k := by
  intro h
  have hn0 : 0 < n := by omega
  let u0 : Fin n := ⟨0, hn0⟩
  rcases h u0 u0 with ⟨w₁, w₂, hne⟩
  have hc1 : (cycleSteps w₁).card = 0 := by
    have hm := end_val_mod_eq hn0 w₁
    have hle : (cycleSteps w₁).card ≤ k := by
      calc (cycleSteps w₁).card ≤ (Finset.univ : Finset (Fin k)).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
        _ = k := Finset.card_fin k
    simp only [u0, zero_add] at hm
    rw [Nat.mod_eq_of_lt (by omega)] at hm
    exact hm.symm
  have hc2 : (cycleSteps w₂).card = 0 := by
    have hm := end_val_mod_eq hn0 w₂
    have hle : (cycleSteps w₂).card ≤ k := by
      calc (cycleSteps w₂).card ≤ (Finset.univ : Finset (Fin k)).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
        _ = k := Finset.card_fin k
    simp only [u0, zero_add] at hm
    rw [Nat.mod_eq_of_lt (by omega)] at hm
    exact hm.symm
  apply hne
  rw [edgeMultiset_eq_replicate_of_card_zero hn0 w₁ hc1,
      edgeMultiset_eq_replicate_of_card_zero hn0 w₂ hc2]


lemma twoLoopWalk_mem_loop_iff {n : ℕ} (hn : 2 ≤ n) (u : Fin n) (a b c : ℕ)
    (ha : 0 < a) :
    (u, u) ∈ (twoLoopWalk (by omega : 0 < n) u a b c).edgeMultiset := by
  unfold Walk.edgeMultiset
  rw [Multiset.mem_map]
  let i0 : Fin (a + b + c) := ⟨0, by omega⟩
  refine ⟨i0, Finset.mem_univ i0, ?_⟩
  simp [twoLoopWalk, i0, show 1 ≤ a by omega]


lemma twoLoopWalk_not_mem_loop_left {n : ℕ} (hn : 2 ≤ n) (u : Fin n) (b c : ℕ)
    (hb : 0 < b) (hbn : b < n) :
    (u, u) ∉ (twoLoopWalk (by omega : 0 < n) u 0 b c).edgeMultiset := by
  have hn0 : 0 < n := by omega
  unfold Walk.edgeMultiset
  rw [Multiset.mem_map]
  rintro ⟨i, _, hi⟩
  have h1 := congrArg Prod.fst hi
  have h2 := congrArg Prod.snd hi
  dsimp only [twoLoopWalk] at h1 h2
  have hcast : i.castSucc.val = i.val := rfl
  have hsucc : i.succ.val = i.val + 1 := by simp
  simp only [hcast, hsucc] at h1 h2
  have hno_wrap : (u.val + b) % n ≠ u.val := by
    by_cases hsum : u.val + b < n
    · rw [Nat.mod_eq_of_lt hsum]
      omega
    · have hge : n ≤ u.val + b := by omega
      have hlt : u.val + b - n < n := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt]
      omega
  split_ifs at h1 h2 with c1 c2 c3 c4 c5 c6
  · omega
  · have : shiftVertex hn0 u 1 = u := by
      have hi0 : i.val = 0 := by omega
      rw [hi0] at h2
      simpa using h2
    rw [show (1 : ℕ) = 0 + 1 from rfl, shiftVertex_succ, shiftVertex_zero] at this
    exact nextVertex_ne_self hn u this
  · omega
  · omega
  · have hstep : shiftVertex hn0 u (i.val + 1) = shiftVertex hn0 u i.val := by
      simpa using h2.trans h1.symm
    rw [shiftVertex_succ] at hstep
    exact nextVertex_ne_self hn _ hstep
  · have hi_eq : i.val = b := by omega
    rw [hi_eq] at h1
    have hval : (u.val + b) % n = u.val := congrArg Fin.val h1
    have hmod : (u.val + b) % n = (u.val + 0) % n := by
      rw [hval, add_zero, Nat.mod_eq_of_lt u.isLt]
    exact hno_wrap hval
  · omega
  · omega
  · have hval : (u.val + b) % n = u.val := congrArg Fin.val h1
    exact hno_wrap hval


lemma twoLoopWalk_cycle_not_mem_loop {n : ℕ} (hn : 2 ≤ n) (u : Fin n) :
    (u, u) ∉ (twoLoopWalk (by omega : 0 < n) u 0 n 0).edgeMultiset := by
  have hn0 : 0 < n := by omega
  unfold Walk.edgeMultiset
  rw [Multiset.mem_map]
  rintro ⟨i, _, hi⟩
  have h1 := congrArg Prod.fst hi
  have h2 := congrArg Prod.snd hi
  dsimp only [twoLoopWalk] at h1 h2
  have hcast : i.castSucc.val = i.val := rfl
  have hsucc : i.succ.val = i.val + 1 := by simp
  simp only [hcast, hsucc] at h1 h2
  split_ifs at h1 h2 with c1 c2 c3 c4 c5 c6
  · omega
  · have hi0 : i.val = 0 := by omega
    rw [hi0] at h2
    have : shiftVertex hn0 u 1 = u := by simpa using h2
    rw [show (1 : ℕ) = 0 + 1 from rfl, shiftVertex_succ, shiftVertex_zero] at this
    exact nextVertex_ne_self hn u this
  · omega
  · omega
  · have hstep : shiftVertex hn0 u (i.val + 1) = shiftVertex hn0 u i.val := by
      simpa using h2.trans h1.symm
    rw [shiftVertex_succ] at hstep
    exact nextVertex_ne_self hn _ hstep
  · omega
  · omega
  · omega
  · omega


theorem hasEssDiffWalks_Dn_n {n : ℕ} (hn : 3 ≤ n) : HasEssDiffWalks (Dn n) n := by
  have hn0 : 0 < n := by omega
  have hn2 : 2 ≤ n := by omega
  intro u v
  let d := (v.val + n - u.val) % n
  have hd_lt : d < n := Nat.mod_lt _ hn0
  have hv_eq : shiftVertex hn0 u d = v := by
    ext
    simp only [shiftVertex, d]
    have h1 : (u.val + (v.val + n - u.val) % n) % n = (u.val + (v.val + n - u.val)) % n := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h2 : u.val + (v.val + n - u.val) = v.val + n := by omega
    rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt]
  by_cases hd0 : d = 0
  · have huv : u = v := by
      rw [← hv_eq, hd0, shiftVertex_zero]
    subst huv
    have hshift_n : shiftVertex hn0 u n = u := by
      ext
      simp [shiftVertex, Nat.add_mod_right, Nat.mod_eq_of_lt u.isLt]
    have hlen1 : n + 0 + 0 = n := by omega
    have hlen2 : 0 + n + 0 = n := by omega
    have hzero : shiftVertex hn0 u 0 = u := shiftVertex_zero hn0 u
    let w₁ : Walk (Dn n) u u n := Walk.castEndLength hzero hlen1 (twoLoopWalk hn0 u n 0 0)
    let w₂ : Walk (Dn n) u u n := Walk.castEndLength hshift_n hlen2 (twoLoopWalk hn0 u 0 n 0)
    refine ⟨w₁, w₂, ?_⟩
    intro heq
    have hmem : (u, u) ∈ w₁.edgeMultiset := by
      change (u, u) ∈ (Walk.castEndLength hzero hlen1 (twoLoopWalk hn0 u n 0 0)).edgeMultiset
      rw [Walk.edgeMultiset_castEndLength hzero hlen1]
      exact twoLoopWalk_mem_loop_iff hn2 u n 0 0 hn0
    have hnotmem : (u, u) ∉ w₂.edgeMultiset := by
      change (u, u) ∉ (Walk.castEndLength hshift_n hlen2 (twoLoopWalk hn0 u 0 n 0)).edgeMultiset
      rw [Walk.edgeMultiset_castEndLength hshift_n hlen2]
      exact twoLoopWalk_cycle_not_mem_loop hn2 u
    exact hnotmem (heq ▸ hmem)
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
    have hlen1 : (n - d) + d + 0 = n := by omega
    have hlen2 : 0 + d + (n - d) = n := by omega
    let w₁ : Walk (Dn n) u v n := Walk.castEndLength hv_eq hlen1 (twoLoopWalk hn0 u (n - d) d 0)
    let w₂ : Walk (Dn n) u v n := Walk.castEndLength hv_eq hlen2 (twoLoopWalk hn0 u 0 d (n - d))
    refine ⟨w₁, w₂, ?_⟩
    intro heq
    have hmem : (u, u) ∈ w₁.edgeMultiset := by
      change (u, u) ∈ (Walk.castEndLength hv_eq hlen1 (twoLoopWalk hn0 u (n - d) d 0)).edgeMultiset
      rw [Walk.edgeMultiset_castEndLength hv_eq hlen1]
      exact twoLoopWalk_mem_loop_iff hn2 u (n - d) d 0 (by omega)
    have hnotmem : (u, u) ∉ w₂.edgeMultiset := by
      change (u, u) ∉ (Walk.castEndLength hv_eq hlen2 (twoLoopWalk hn0 u 0 d (n - d))).edgeMultiset
      rw [Walk.edgeMultiset_castEndLength hv_eq hlen2]
      exact twoLoopWalk_not_mem_loop_left hn2 u d (n - d) hd_pos hd_lt
    exact hnotmem (heq ▸ hmem)


/-- Exact value `exp₂(D_n) = n` for all `n ≥ 3`. -/
theorem exp2_Dn {n : ℕ} (hn : 3 ≤ n) : exp2 (Dn n) = n := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨by omega, hasEssDiffWalks_Dn_n hn⟩
  · apply le_csInf (s := {k : ℕ | 0 < k ∧ HasEssDiffWalks (Dn n) k})
      ⟨n, ⟨by omega, hasEssDiffWalks_Dn_n hn⟩⟩
    intro k hk
    by_contra hlt
    have hklt : k < n := by omega
    exact not_hasEssDiffWalks_Dn_lt hn hk.1 hklt hk.2


/-! ## Section 4: Global Parity Obstruction for Odd `n ≥ 3` -/


/-- The sign of the directed `n`-cycle in `D_n` under signing `s`. -/
def cycleSign {n : ℕ} (hn : 0 < n) (s : Fin n → Fin n → ℤ) : ℤ :=
  ∏ i : Fin n, s i (nextVertex hn i)


lemma sign_sq_eq_one {n : ℕ} {s : Fin n → Fin n → ℤ} (hs : IsValidSigning s) (u v : Fin n) :
    s u v ^ 2 = 1 := by
  rcases hs u v with h | h <;> simp [h]


lemma sign_pow_odd {n : ℕ} {s : Fin n → Fin n → ℤ} (hs : IsValidSigning s) (u v : Fin n)
    {m : ℕ} (hm : Odd m) : s u v ^ m = s u v := by
  rcases hm with ⟨r, rfl⟩
  rw [pow_add, pow_mul, sign_sq_eq_one hs u v, one_pow, one_mul, pow_one]


lemma sign_pow_even {n : ℕ} {s : Fin n → Fin n → ℤ} (hs : IsValidSigning s) (u v : Fin n)
    {m : ℕ} (hm : Even m) : s u v ^ m = 1 := by
  rcases hm with ⟨r, rfl⟩
  rw [← two_mul, pow_mul, sign_sq_eq_one hs u v, one_pow]


lemma walk_sign_loop_closed {n : ℕ} (hn : 0 < n) {u : Fin n} {k : ℕ}
    (w : Walk (Dn n) u u k) (s : Fin n → Fin n → ℤ) (h0 : (cycleSteps w).card = 0) :
    w.sign s = s u u ^ k := by
  have hall := walk_all_loops_of_card_zero hn w h0
  unfold Walk.sign
  have : ∀ i : Fin k, s (w.vertices i.castSucc) (w.vertices i.succ) = s u u := by
    intro i
    rw [hall, hall]
  simp [this]


lemma walk_sign_full_cycle {n : ℕ} (hn : 0 < n) {u : Fin n}
    (w : Walk (Dn n) u u n) (s : Fin n → Fin n → ℤ) (hfull : (cycleSteps w).card = n) :
    w.sign s = cycleSign hn s := by
  have hall : cycleSteps w = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa [Finset.card_fin] using hfull)
  have hvert : ∀ j : Fin (n + 1), w.vertices j = shiftVertex hn u j.val := by
    intro j
    have hv := vertices_val_mod_eq hn w j
    have hfilt : (Finset.univ.filter fun i : Fin n =>
        i.val < j.val ∧ w.vertices i.succ ≠ w.vertices i.castSucc) =
        Finset.univ.filter (fun i : Fin n => i.val < j.val) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hmem : i ∈ cycleSteps w := hall ▸ Finset.mem_univ i
      simp only [cycleSteps, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact ⟨fun h => h.1, fun h => ⟨h, hmem⟩⟩
    have hcard : (Finset.univ.filter fun i : Fin n => i.val < j.val).card = j.val := by
      have hbij : (Finset.univ.filter fun i : Fin n => i.val < j.val).card =
          (Finset.range j.val).card := by
        apply Finset.card_bij (fun i _ => i.val)
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact Finset.mem_range.mpr hi
        · intro i₁ _ i₂ _ h
          exact Fin.ext h
        · intro b hb
          rw [Finset.mem_range] at hb
          exact ⟨⟨b, by omega⟩, by simp [hb], rfl⟩
      rw [hbij, Finset.card_range]
    rw [hfilt, hcard] at hv
    exact Fin.ext hv
  unfold Walk.sign cycleSign
  let e : Fin n ≃ Fin n :=
    { toFun := fun i => shiftVertex hn u i.val
      invFun := fun v => ⟨(v.val + n - u.val) % n, Nat.mod_lt _ hn⟩
      left_inv := fun i => by
        ext
        simp only [shiftVertex]
        have h1 : ((u.val + i.val) % n + n - u.val) % n = i.val := by
          have : (u.val + i.val) % n + n - u.val ≡ i.val [MOD n] := by
            by_cases hlt : u.val + i.val < n
            · rw [Nat.mod_eq_of_lt hlt]
              have : u.val + i.val + n - u.val = i.val + n := by omega
              rw [this, Nat.ModEq, Nat.add_mod_right]
            · have hge : n ≤ u.val + i.val := by omega
              have hlt2 : u.val + i.val - n < n := by omega
              rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]
              have : u.val + i.val - n + n - u.val = i.val := by omega
              rw [this]
          rw [Nat.ModEq, Nat.mod_eq_of_lt i.isLt] at this
          exact this
        exact h1
      right_inv := fun v => by
        ext
        simp only [shiftVertex]
        have h1 : (u.val + (v.val + n - u.val) % n) % n = (u.val + (v.val + n - u.val)) % n := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have h2 : u.val + (v.val + n - u.val) = v.val + n := by omega
        rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt] }
  refine Fintype.prod_equiv e _ _ fun i => ?_
  rw [hvert i.castSucc, hvert i.succ]
  simp only [e, Equiv.coe_fn_mk, Fin.val_castSucc, Fin.val_succ, shiftVertex_succ]


lemma walk_sign_adjacent_eq {n : ℕ} (hn : 3 ≤ n) {u : Fin n}
    (w : Walk (Dn n) u (nextVertex (by omega : 0 < n) u) n)
    {s : Fin n → Fin n → ℤ} (hs : IsValidSigning s) (hodd : Odd n)
    (heq_loop : s u u = s (nextVertex (by omega : 0 < n) u) (nextVertex (by omega : 0 < n) u)) :
    w.sign s = s u (nextVertex (by omega : 0 < n) u) := by
  have hn0 : 0 < n := by omega
  let v := nextVertex hn0 u
  have hcard1 : (cycleSteps w).card = 1 := by
    have hm := end_val_mod_eq hn0 w
    have hle : (cycleSteps w).card ≤ n := by
      calc (cycleSteps w).card ≤ (Finset.univ : Finset (Fin n)).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
        _ = n := Finset.card_fin n
    change (u.val + 1) % n = (u.val + (cycleSteps w).card) % n at hm
    by_cases hsum1 : u.val + 1 < n
    · by_cases hsum2 : u.val + (cycleSteps w).card < n
      · rw [Nat.mod_eq_of_lt hsum1, Nat.mod_eq_of_lt hsum2] at hm
        omega
      · have hge : n ≤ u.val + (cycleSteps w).card := by omega
        have hlt' : u.val + (cycleSteps w).card - n < n := by omega
        rw [Nat.mod_eq_of_lt hsum1, Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt'] at hm
        omega
    · have hu : u.val + 1 = n := by omega
      have hge : n ≤ u.val + (cycleSteps w).card := by
        by_contra hnot
        have hlt : u.val + (cycleSteps w).card < n := by omega
        rw [hu, Nat.mod_self, Nat.mod_eq_of_lt hlt] at hm
        omega
      have hlt' : u.val + (cycleSteps w).card - n < n := by omega
      rw [hu, Nat.mod_self, Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt'] at hm
      have hcard : (cycleSteps w).card = 1 := by omega
      exact hcard
  rcases Finset.card_eq_one.mp hcard1 with ⟨i₀, hi₀⟩
  have hvert_le : ∀ j : Fin (n + 1), j.val ≤ i₀.val → w.vertices j = u := by
    intro j hj
    have hv := vertices_val_mod_eq hn0 w j
    have hempty : (Finset.univ.filter fun i : Fin n =>
        i.val < j.val ∧ w.vertices i.succ ≠ w.vertices i.castSucc) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨hlt, hne⟩
      have hmem : i ∈ cycleSteps w := by simp [cycleSteps, hne]
      rw [hi₀, Finset.mem_singleton] at hmem
      omega
    rw [hempty, Finset.card_empty, add_zero, Nat.mod_eq_of_lt u.isLt] at hv
    exact Fin.ext hv
  have hvert_gt : ∀ j : Fin (n + 1), i₀.val < j.val → w.vertices j = v := by
    intro j hj
    have hv := vertices_val_mod_eq hn0 w j
    have hsing : (Finset.univ.filter fun i : Fin n =>
        i.val < j.val ∧ w.vertices i.succ ≠ w.vertices i.castSucc) = {i₀} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hne⟩
        have hmem : i ∈ cycleSteps w := by simp [cycleSteps, hne]
        rw [hi₀, Finset.mem_singleton] at hmem
        exact hmem
      · intro hEq
        subst i
        have hmem : i₀ ∈ cycleSteps w := by rw [hi₀]; exact Finset.mem_singleton_self i₀
        simp only [cycleSteps, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        exact ⟨hj, hmem⟩
    rw [hsing, Finset.card_singleton] at hv
    exact Fin.ext hv
  unfold Walk.sign
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  have hi0_term : s (w.vertices i₀.castSucc) (w.vertices i₀.succ) = s u v := by
    rw [hvert_le i₀.castSucc (le_refl _), hvert_gt i₀.succ (by simp)]
  have hother : ∀ i ∈ Finset.univ.erase i₀,
      s (w.vertices i.castSucc) (w.vertices i.succ) = s u u := by
    intro i hi
    have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
    by_cases hlt : i.val < i₀.val
    · rw [hvert_le i.castSucc (by simp; omega), hvert_le i.succ (by simp; omega)]
    · have hgt : i₀.val < i.val := by
        have : i.val ≠ i₀.val := fun h => hne (Fin.ext h)
        omega
      rw [hvert_gt i.castSucc (by simp; omega), hvert_gt i.succ (by simp; omega)]
      exact heq_loop.symm
  rw [hi0_term, Finset.prod_congr rfl hother, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]
  have heven : Even (n - 1) := by
    rcases hodd with ⟨r, rfl⟩
    exact ⟨r, by omega⟩
  rw [sign_pow_even hs u u heven, mul_one]


/-- Key Obstruction Theorem: For every odd `n ≥ 3`, no valid signing achieves `b(S) = n`. -/
theorem not_hasSSSDWalks_Dn_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    {s : Fin n → Fin n → ℤ} (hs : IsValidSigning s) :
    ¬ HasSSSDWalks (Dn n) s n := by
  intro hsssd
  have hn0 : 0 < n := by omega
  let u0 : Fin n := ⟨0, hn0⟩
  let u1 : Fin n := nextVertex hn0 u0
  have hdiag : ∀ u : Fin n, s u u = - cycleSign hn0 s := by
    intro u
    rcases hsssd u u with ⟨w₁, w₂, hne⟩
    have hcases : ∀ w : Walk (Dn n) u u n, w.sign s = s u u ∨ w.sign s = cycleSign hn0 s := by
      intro w
      have hm := end_val_mod_eq hn0 w
      have hle : (cycleSteps w).card ≤ n := by
        calc (cycleSteps w).card ≤ (Finset.univ : Finset (Fin n)).card :=
              Finset.card_le_card (Finset.filter_subset _ _)
          _ = n := Finset.card_fin n
      by_cases h0 : (cycleSteps w).card = 0
      · left
        rw [walk_sign_loop_closed hn0 w s h0, sign_pow_odd hs u u hodd]
      · right
        have hmod := end_val_mod_eq hn0 w
        have hfull : (cycleSteps w).card = n := by
          by_cases hsum : u.val + (cycleSteps w).card < n
          · rw [Nat.mod_eq_of_lt hsum] at hmod
            omega
          · have hge : n ≤ u.val + (cycleSteps w).card := by omega
            have hlt' : u.val + (cycleSteps w).card - n < n := by omega
            rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt'] at hmod
            omega
        exact walk_sign_full_cycle hn0 w s hfull
    have hsuu_ne : s u u ≠ cycleSign hn0 s := by
      intro heq
      apply hne
      rcases hcases w₁ with h1 | h1 <;> rcases hcases w₂ with h2 | h2 <;> omega
    have hcs_pm : cycleSign hn0 s = 1 ∨ cycleSign hn0 s = -1 := by
      unfold cycleSign
      have : ∀ (S : Finset (Fin n)), (∏ i ∈ S, s i (nextVertex hn0 i)) = 1 ∨
          (∏ i ∈ S, s i (nextVertex hn0 i)) = -1 := by
        intro S
        induction S using Finset.induction_on with
        | empty => left; simp
        | @insert a S ha ih =>
          rw [Finset.prod_insert ha]
          rcases hs a (nextVertex hn0 a) with ha' | ha' <;> rcases ih with ih' | ih' <;>
            simp [ha', ih']
      exact this Finset.univ
    rcases hs u u with h1 | h1 <;> rcases hcs_pm with h2 | h2 <;> omega
  have heq_loop : s u0 u0 = s u1 u1 := by
    rw [hdiag u0, hdiag u1]
  rcases hsssd u0 u1 with ⟨w₁, w₂, hne⟩
  apply hne
  rw [walk_sign_adjacent_eq hn w₁ hs hodd heq_loop,
      walk_sign_adjacent_eq hn w₂ hs hodd heq_loop]


/-! ## Section 5: Alternating Signing and Exact Values of `b(D_n)` -/


/-- Alternating signing `S_alt` of `D_n`: even loops `+1`, odd loops `-1`, cycle sign `-1`. -/
def sAlt (n : ℕ) (u v : Fin n) : ℤ :=
  if u = v then (if u.val % 2 = 0 then 1 else -1)
  else (if u.val = n - 1 then -1 else 1)


lemma isValidSigning_sAlt (n : ℕ) : IsValidSigning (sAlt n) := by
  intro u v
  unfold sAlt
  split_ifs <;> simp


lemma cycleSign_sAlt {n : ℕ} (hn : 3 ≤ n) :
    cycleSign (by omega : 0 < n) (sAlt n) = -1 := by
  have hn0 : 0 < n := by omega
  have hn2 : 2 ≤ n := by omega
  unfold cycleSign
  let lastV : Fin n := ⟨n - 1, by omega⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ lastV)]
  have hlast : sAlt n lastV (nextVertex hn0 lastV) = -1 := by
    unfold sAlt
    have hne : lastV ≠ nextVertex hn0 lastV := (nextVertex_ne_self hn2 lastV).symm
    simp [hne, lastV]
  have hother : ∀ i ∈ Finset.univ.erase lastV, sAlt n i (nextVertex hn0 i) = 1 := by
    intro i hi
    have hne_last : i ≠ lastV := (Finset.mem_erase.mp hi).1
    have hval_ne : i.val ≠ n - 1 := fun h => hne_last (Fin.ext h)
    have hne : i ≠ nextVertex hn0 i := (nextVertex_ne_self hn2 i).symm
    simp [sAlt, hne, hval_ne]
  rw [hlast, Finset.prod_congr rfl hother, Finset.prod_const_one, mul_one]


/-- Sign of a path of `b` cycle arcs starting at `u` under `s`. -/
def pathSign {n : ℕ} (hn : 0 < n) (s : Fin n → Fin n → ℤ) (u : Fin n) (b : ℕ) : ℤ :=
  ∏ j : Fin b, s (shiftVertex hn u j.val) (shiftVertex hn u (j.val + 1))


lemma twoLoopWalk_sign {n : ℕ} (hn : 0 < n) (s : Fin n → Fin n → ℤ)
    (u : Fin n) (a b c : ℕ) :
    (twoLoopWalk hn u a b c).sign s =
      s u u ^ a * pathSign hn s u b * s (shiftVertex hn u b) (shiftVertex hn u b) ^ c := by
  unfold Walk.sign pathSign
  have h1 : ∀ k : ℕ, ∀ f : Fin k → ℤ,
      (∏ i : Fin k, f i) = (List.ofFn f).prod := fun k f => (List.prod_ofFn).symm
  -- Direct split of `Fin (a + b + c)` into three intervals `[0, a)`, `[a, a + b)`, `[a + b, a + b + c)`
  have hsplit : ∀ (m₁ m₂ : ℕ) (g : Fin (m₁ + m₂) → ℤ),
      (∏ i : Fin (m₁ + m₂), g i) =
        (∏ i : Fin m₁, g (Fin.castAdd m₂ i)) * (∏ i : Fin m₂, g (Fin.natAdd m₁ i)) := by
    intro m₁ m₂ g
    exact Fin.prod_univ_add g
  rw [hsplit (a + b) c, hsplit a b]
  congr 1
  · congr 1
    · have ha : ∀ i : Fin a,
          s ((twoLoopWalk hn u a b c).vertices (Fin.castAdd c (Fin.castAdd b i)).castSucc)
            ((twoLoopWalk hn u a b c).vertices (Fin.castAdd c (Fin.castAdd b i)).succ) = s u u := by
        intro i
        dsimp only [twoLoopWalk]
        simp only [Fin.val_castAdd, Fin.val_castSucc, Fin.val_succ]
        have hi1 : i.val ≤ a := by omega
        have hi2 : i.val + 1 ≤ a := by omega
        simp [hi1, hi2]
      calc
        (∏ i : Fin a,
          s ((twoLoopWalk hn u a b c).vertices (Fin.castAdd c (Fin.castAdd b i)).castSucc)
            ((twoLoopWalk hn u a b c).vertices (Fin.castAdd c (Fin.castAdd b i)).succ)) =
            ∏ i : Fin a, s u u := by
              apply Finset.prod_congr rfl
              intro i _
              exact ha i
        _ = s u u ^ a := by simp
    · apply Finset.prod_congr rfl
      intro i _
      dsimp only [twoLoopWalk]
      simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.val_castSucc, Fin.val_succ]
      by_cases hi0 : i.val = 0
      · have hle1 : a + i.val ≤ a := by omega
        have hgt2 : ¬ (a + i.val + 1 ≤ a) := by omega
        have hle2 : a + i.val + 1 ≤ a + b := by omega
        simp only [hle1, ↓reduceIte, hgt2, hle2]
        rw [hi0, shiftVertex_zero]
        have : a + 0 + 1 - a = 0 + 1 := by omega
        rw [this]
      · have hgt1 : ¬ (a + i.val ≤ a) := by omega
        have hle1 : a + i.val ≤ a + b := by omega
        have hgt2 : ¬ (a + i.val + 1 ≤ a) := by omega
        have hle2 : a + i.val + 1 ≤ a + b := by omega
        simp only [hgt1, ↓reduceIte, hle1, hgt2, hle2]
        have hs1 : a + i.val - a = i.val := by omega
        have hs2 : a + i.val + 1 - a = i.val + 1 := by omega
        rw [hs1, hs2]
  · have hc : ∀ i : Fin c,
        s ((twoLoopWalk hn u a b c).vertices (Fin.natAdd (a + b) i).castSucc)
          ((twoLoopWalk hn u a b c).vertices (Fin.natAdd (a + b) i).succ) =
          s (shiftVertex hn u b) (shiftVertex hn u b) := by
      intro i
      dsimp only [twoLoopWalk]
      simp only [Fin.val_natAdd, Fin.val_castSucc, Fin.val_succ]
      by_cases hi0 : i.val = 0
      · by_cases hb0 : b = 0
        · subst hb0
          have h1 : a + 0 + i.val ≤ a := by omega
          have h2 : ¬ (a + 0 + i.val + 1 ≤ a) := by omega
          have h3 : ¬ (a + 0 + i.val + 1 ≤ a + 0) := by omega
          simp [hi0, h2, h3, shiftVertex_zero]
        · have h1 : ¬ (a + b + i.val ≤ a) := by omega
          have h2 : a + b + i.val ≤ a + b := by omega
          have h3 : ¬ (a + b + i.val + 1 ≤ a) := by omega
          have h4 : ¬ (a + b + i.val + 1 ≤ a + b) := by omega
          simp only [h1, ↓reduceIte, h2, h3, h4]
          have : a + b + i.val - a = b := by omega
          rw [this]
      · have h1 : ¬ (a + b + i.val ≤ a) := by omega
        have h2 : ¬ (a + b + i.val ≤ a + b) := by omega
        have h3 : ¬ (a + b + i.val + 1 ≤ a) := by omega
        have h4 : ¬ (a + b + i.val + 1 ≤ a + b) := by omega
        simp [h1, h2, h3, h4]
    calc
      (∏ i : Fin c,
        s ((twoLoopWalk hn u a b c).vertices (Fin.natAdd (a + b) i).castSucc)
          ((twoLoopWalk hn u a b c).vertices (Fin.natAdd (a + b) i).succ)) =
          ∏ i : Fin c, s (shiftVertex hn u b) (shiftVertex hn u b) := by
            apply Finset.prod_congr rfl
            intro i _
            exact hc i
      _ = s (shiftVertex hn u b) (shiftVertex hn u b) ^ c := by simp


lemma insertLoopWalk_sign {n : ℕ} (hn : 0 < n) (s : Fin n → Fin n → ℤ)
    (u : Fin n) (a r b : ℕ) :
    (insertLoopWalk hn u a r b).sign s =
      s u u ^ a * pathSign hn s u (r + b) * s (shiftVertex hn u r) (shiftVertex hn u r) := by
  unfold Walk.sign pathSign
  rw [Fin.prod_univ_add, Fin.prod_univ_add, Fin.prod_univ_add]
  have ha : (∏ i : Fin a,
      s ((insertLoopWalk hn u a r b).vertices (Fin.castAdd b (Fin.castAdd 1 (Fin.castAdd r i))).castSucc)
        ((insertLoopWalk hn u a r b).vertices (Fin.castAdd b (Fin.castAdd 1 (Fin.castAdd r i))).succ)) =
      s u u ^ a := by
    have h : ∀ i : Fin a,
        s ((insertLoopWalk hn u a r b).vertices (Fin.castAdd b (Fin.castAdd 1 (Fin.castAdd r i))).castSucc)
          ((insertLoopWalk hn u a r b).vertices (Fin.castAdd b (Fin.castAdd 1 (Fin.castAdd r i))).succ) = s u u := by
      intro i
      dsimp only [insertLoopWalk]
      simp only [Fin.val_castAdd, Fin.val_castSucc, Fin.val_succ]
      have h1 : i.val ≤ a := by omega
      have h2 : i.val + 1 ≤ a := by omega
      simp [h1, h2]
    calc
      (∏ i : Fin a,
        s ((insertLoopWalk hn u a r b).vertices (Fin.castAdd b (Fin.castAdd 1 (Fin.castAdd r i))).castSucc)
          ((insertLoopWalk hn u a r b).vertices (Fin.castAdd b (Fin.castAdd 1 (Fin.castAdd r i))).succ)) =
          ∏ i : Fin a, s u u := by
            apply Finset.prod_congr rfl
            intro i _
            exact h i
      _ = s u u ^ a := by simp
  have hr : (∏ i : Fin r,
      s ((insertLoopWalk hn u a r b).vertices (Fin.castAdd b (Fin.castAdd 1 (Fin.natAdd a i))).castSucc)
        ((insertLoopWalk hn u a r b).vertices (Fin.castAdd b (Fin.castAdd 1 (Fin.natAdd a i))).succ)) =
      ∏ i : Fin r, s (shiftVertex hn u i.val) (shiftVertex hn u (i.val + 1)) := by
    apply Finset.prod_congr rfl
    intro i _
    dsimp only [insertLoopWalk]
    simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.val_castSucc, Fin.val_succ]
    by_cases hi0 : i.val = 0
    · have h1 : a + i.val ≤ a := by omega
      have h2 : ¬ (a + i.val + 1 ≤ a) := by omega
      have h3 : a + i.val + 1 ≤ a + r := by omega
      simp only [h1, ↓reduceIte, h2, h3]
      rw [hi0, shiftVertex_zero]
      have : a + 0 + 1 - a = 0 + 1 := by omega
      rw [this]
    · have h1 : ¬ (a + i.val ≤ a) := by omega
      have h2 : a + i.val ≤ a + r := by omega
      have h3 : ¬ (a + i.val + 1 ≤ a) := by omega
      have h4 : a + i.val + 1 ≤ a + r := by omega
      simp only [h1, ↓reduceIte, h2, h3, h4]
      have hs1 : a + i.val - a = i.val := by omega
      have hs2 : a + i.val + 1 - a = i.val + 1 := by omega
      rw [hs1, hs2]
  have hmid : (∏ i : Fin 1,
      s ((insertLoopWalk hn u a r b).vertices (Fin.castAdd b (Fin.natAdd (a + r) i)).castSucc)
        ((insertLoopWalk hn u a r b).vertices (Fin.castAdd b (Fin.natAdd (a + r) i)).succ)) =
      s (shiftVertex hn u r) (shiftVertex hn u r) := by
    rw [Fin.prod_univ_one]
    dsimp only [insertLoopWalk]
    simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.val_castSucc, Fin.val_succ]
    by_cases hr0 : r = 0
    · subst hr0
      have h1 : a + 0 + 0 ≤ a := by omega
      have h2 : ¬ (a + 0 + 0 + 1 ≤ a) := by omega
      have h3 : ¬ (a + 0 + 0 + 1 ≤ a + 0) := by omega
      have h4 : a + 0 + 0 + 1 = a + 0 + 1 := by omega
      simp [shiftVertex_zero]
    · have h1 : ¬ (a + r + 0 ≤ a) := by omega
      have h2 : a + r + 0 ≤ a + r := by omega
      have h3 : ¬ (a + r + 0 + 1 ≤ a) := by omega
      have h4 : ¬ (a + r + 0 + 1 ≤ a + r) := by omega
      have h5 : a + r + 0 + 1 = a + r + 1 := by omega
      simp [h1, h2, h3, h4, h5]
      simp [hr0]
  have hb : (∏ i : Fin b,
      s ((insertLoopWalk hn u a r b).vertices (Fin.natAdd (a + r + 1) i).castSucc)
        ((insertLoopWalk hn u a r b).vertices (Fin.natAdd (a + r + 1) i).succ)) =
      ∏ i : Fin b, s (shiftVertex hn u (r + i.val)) (shiftVertex hn u (r + i.val + 1)) := by
    apply Finset.prod_congr rfl
    intro i _
    dsimp only [insertLoopWalk]
    simp only [Fin.val_natAdd, Fin.val_castSucc, Fin.val_succ]
    by_cases hi0 : i.val = 0
    · have h1 : ¬ (a + r + 1 + i.val ≤ a) := by omega
      have h2 : ¬ (a + r + 1 + i.val ≤ a + r) := by omega
      have h3 : a + r + 1 + i.val = a + r + 1 := by omega
      have h4 : ¬ (a + r + 1 + i.val + 1 ≤ a) := by omega
      have h5 : ¬ (a + r + 1 + i.val + 1 ≤ a + r) := by omega
      have h4' : ¬ (a + r + 1 + 1 ≤ a) := by omega
      have h5' : ¬ (a + r + 1 + 1 ≤ a + r) := by omega
      have h6' : a + r + 1 + 1 ≠ a + r + 1 := by omega
      simp only [h1, ↓reduceIte, h2, h3, h4', h5', h6']
      have hs : a + r + 1 + 1 - a - 1 = r + 1 := by omega
      rw [hs, hi0, add_zero]
      have h1' : ¬ (a + r + 1 ≤ a) := by omega
      have h2' : ¬ (a + r + 1 ≤ a + r) := by omega
      simp only [h1', h2', if_false]
    · have h1 : ¬ (a + r + 1 + i.val ≤ a) := by omega
      have h2 : ¬ (a + r + 1 + i.val ≤ a + r) := by omega
      have h3 : a + r + 1 + i.val ≠ a + r + 1 := by omega
      have h4 : ¬ (a + r + 1 + i.val + 1 ≤ a) := by omega
      have h5 : ¬ (a + r + 1 + i.val + 1 ≤ a + r) := by omega
      have h6 : a + r + 1 + i.val + 1 ≠ a + r + 1 := by omega
      simp only [h1, ↓reduceIte, h2, h3, h4, h5, h6]
      have hs1 : a + r + 1 + i.val - a - 1 = r + i.val := by omega
      have hs2 : a + r + 1 + i.val + 1 - a - 1 = r + i.val + 1 := by omega
      rw [hs1, hs2]
  have hpath : (∏ j : Fin (r + b), s (shiftVertex hn u j.val) (shiftVertex hn u (j.val + 1))) =
      (∏ i : Fin r, s (shiftVertex hn u i.val) (shiftVertex hn u (i.val + 1))) *
      (∏ i : Fin b, s (shiftVertex hn u (r + i.val)) (shiftVertex hn u (r + i.val + 1))) := by
    rw [Fin.prod_univ_add]
    rfl
  rw [ha, hr, hmid, hb, hpath]
  ring




lemma pathSign_n_eq_cycleSign' {n : ℕ} (hn : 0 < n) (s : Fin n → Fin n → ℤ) (u : Fin n) :
    pathSign hn s u n = cycleSign hn s := by
  unfold pathSign cycleSign
  let e : Fin n ≃ Fin n :=
    { toFun := fun i => shiftVertex hn u i.val
      invFun := fun v => ⟨(v.val + n - u.val) % n, Nat.mod_lt _ hn⟩
      left_inv := fun i => by
        ext
        simp only [shiftVertex]
        by_cases hlt : u.val + i.val < n
        · rw [Nat.mod_eq_of_lt hlt]
          have : u.val + i.val + n - u.val = i.val + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
        · have hge : n ≤ u.val + i.val := by omega
          have hlt2 : u.val + i.val - n < n := by omega
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]
          have : u.val + i.val - n + n - u.val = i.val := by omega
          rw [this, Nat.mod_eq_of_lt i.isLt]
      right_inv := fun v => by
        ext
        simp only [shiftVertex]
        have h1 : (u.val + (v.val + n - u.val) % n) % n = (u.val + (v.val + n - u.val)) % n := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have h2 : u.val + (v.val + n - u.val) = v.val + n := by omega
        rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt] }
  refine Fintype.prod_equiv e _ _ fun i => ?_
  simp only [e, Equiv.coe_fn_mk, shiftVertex_succ]


lemma pathSign_add {n : ℕ} (hn : 0 < n) (s : Fin n → Fin n → ℤ) (u : Fin n) (a b : ℕ) :
    pathSign hn s u (a + b) = pathSign hn s u a * pathSign hn s (shiftVertex hn u a) b := by
  unfold pathSign
  rw [Fin.prod_univ_add]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  simp only [Fin.val_natAdd]
  have h1 : shiftVertex hn u (a + j.val) = shiftVertex hn (shiftVertex hn u a) j.val := by
    ext; simp [shiftVertex, Nat.mod_add_mod, add_assoc]
  have h2 : shiftVertex hn u (a + j.val + 1) = shiftVertex hn (shiftVertex hn u a) (j.val + 1) := by
    ext; simp [shiftVertex, Nat.mod_add_mod, add_assoc]
  rw [h1, h2]


lemma pathSign_ne_zero {n : ℕ} (hn : 0 < n) {s : Fin n → Fin n → ℤ} (hs : IsValidSigning s)
    (u : Fin n) (b : ℕ) : pathSign hn s u b ≠ 0 := by
  unfold pathSign
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  rcases hs (shiftVertex hn u j.val) (shiftVertex hn u (j.val + 1)) with h | h <;> simp [h]


lemma sAlt_loop_adj_ne {n : ℕ} (hn : 3 ≤ n) (u : Fin n) (hu : u.val ≠ n - 1) :
    sAlt n u u ≠ sAlt n (nextVertex (by omega : 0 < n) u) (nextVertex (by omega : 0 < n) u) := by
  have hn0 : 0 < n := by omega
  have hlt : u.val + 1 < n := by omega
  have hv : (nextVertex hn0 u).val = u.val + 1 := Nat.mod_eq_of_lt hlt
  simp only [sAlt, ↓reduceIte, hv]
  omega


/-- Upper bound for even `n ≥ 4`: `HasSSSDWalks (Dn n) (sAlt n) n`. -/
theorem hasSSSDWalks_Dn_even {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    HasSSSDWalks (Dn n) (sAlt n) n := by
  have hn0 : 0 < n := by omega
  have hvalid := isValidSigning_sAlt n
  intro u v
  let d := (v.val + n - u.val) % n
  have hd_lt : d < n := Nat.mod_lt _ hn0
  have hv_eq : shiftVertex hn0 u d = v := by
    ext
    simp only [shiftVertex, d]
    have h1 : (u.val + (v.val + n - u.val) % n) % n = (u.val + (v.val + n - u.val)) % n := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h2 : u.val + (v.val + n - u.val) = v.val + n := by omega
    rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt]
  by_cases hd0 : d = 0
  · have huv : u = v := by rw [← hv_eq, hd0, shiftVertex_zero]
    subst huv
    have hshift_n : shiftVertex hn0 u n = u := by
      ext; simp [shiftVertex, Nat.add_mod_right, Nat.mod_eq_of_lt u.isLt]
    have hlen1 : n + 0 + 0 = n := by omega
    have hlen2 : 0 + n + 0 = n := by omega
    let w₁ : Walk (Dn n) u u n := Walk.castEndLength (shiftVertex_zero hn0 u) hlen1 (twoLoopWalk hn0 u n 0 0)
    let w₂ : Walk (Dn n) u u n := Walk.castEndLength hshift_n hlen2 (twoLoopWalk hn0 u 0 n 0)
    refine ⟨w₁, w₂, ?_⟩
    have hs1 : w₁.sign (sAlt n) = 1 := by
      have h := twoLoopWalk_sign hn0 (sAlt n) u n 0 0
      simp only [pathSign, Fin.prod_univ_zero, pow_zero, mul_one] at h
      rw [sign_pow_even hvalid u u heven] at h
      simpa only [w₁, Walk.sign_castEndLength] using h
    have hs2 : w₂.sign (sAlt n) = -1 := by
      have h := twoLoopWalk_sign hn0 (sAlt n) u 0 n 0
      rw [pow_zero, one_mul, pow_zero, mul_one, pathSign_n_eq_cycleSign',
          cycleSign_sAlt (by omega)] at h
      simpa only [w₂, Walk.sign_castEndLength] using h
    rw [hs1, hs2]
    norm_num
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
    have hlen1 : (n - d) + d + 0 = n := by omega
    have hlen2 : (n - d - 1) + 1 + 1 + (d - 1) = n := by omega
    have hsum : 1 + (d - 1) = d := by omega
    let w₁ : Walk (Dn n) u v n := Walk.castEndLength hv_eq hlen1 (twoLoopWalk hn0 u (n - d) d 0)
    have hwalk_end : shiftVertex hn0 u (1 + (d - 1)) = v := by rw [hsum]; exact hv_eq
    let w₂ : Walk (Dn n) u v n := Walk.castEndLength hwalk_end hlen2 (insertLoopWalk hn0 u (n - d - 1) 1 (d - 1))
    refine ⟨w₁, w₂, ?_⟩
    have hs1 : w₁.sign (sAlt n) = sAlt n u u ^ (n - d) * pathSign hn0 (sAlt n) u d := by
      have h := twoLoopWalk_sign hn0 (sAlt n) u (n - d) d 0
      simp only [pow_zero, mul_one] at h
      simpa only [w₁, Walk.sign_castEndLength] using h
    have hs2 : w₂.sign (sAlt n) =
        sAlt n u u ^ (n - d - 1) * pathSign hn0 (sAlt n) u d *
        sAlt n (nextVertex hn0 u) (nextVertex hn0 u) := by
      have h := insertLoopWalk_sign hn0 (sAlt n) u (n - d - 1) 1 (d - 1)
      have hpath : pathSign hn0 (sAlt n) u (1 + (d - 1)) =
          pathSign hn0 (sAlt n) u d := by rw [hsum]
      have hshift : shiftVertex hn0 u 1 = nextVertex hn0 u := by
        rw [show (1 : ℕ) = 0 + 1 from rfl, shiftVertex_succ, shiftVertex_zero]
      simpa only [w₂, Walk.sign_castEndLength, hpath, hshift] using h
    have hpow : sAlt n u u ^ (n - d) = sAlt n u u ^ (n - d - 1) * sAlt n u u := by
      rw [← pow_succ, show n - d - 1 + 1 = n - d by omega]
    have hne_adj : sAlt n u u ≠ sAlt n (nextVertex hn0 u) (nextVertex hn0 u) := by
      by_cases hu : u.val = n - 1
      · have h0 : (nextVertex hn0 u).val = 0 := by simp [nextVertex, hu, show n - 1 + 1 = n by omega]
        rcases heven with ⟨r, hr⟩
        simp only [sAlt, ↓reduceIte, hu, h0]
        have : (n - 1) % 2 = 1 := by omega
        simp [this]
      · exact sAlt_loop_adj_ne (by omega) u hu
    rw [hs1, hs2, hpow]
    have hne1 : sAlt n u u ^ (n - d - 1) ≠ 0 := by
      apply pow_ne_zero
      rcases hvalid u u with h | h <;> simp [h]
    have hne2 : pathSign hn0 (sAlt n) u d ≠ 0 := pathSign_ne_zero hn0 hvalid u d
    intro heq
    have hmul : (sAlt n u u ^ (n - d - 1) * pathSign hn0 (sAlt n) u d) * sAlt n u u =
        (sAlt n u u ^ (n - d - 1) * pathSign hn0 (sAlt n) u d) *
          sAlt n (nextVertex hn0 u) (nextVertex hn0 u) := by linarith
    exact hne_adj (mul_left_cancel₀ (mul_ne_zero hne1 hne2) hmul)


/-- Upper bound for odd `n ≥ 3`: `HasSSSDWalks (Dn n) (sAlt n) (n + 1)`. -/
theorem hasSSSDWalks_Dn_odd_succ {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    HasSSSDWalks (Dn n) (sAlt n) (n + 1) := by
  have hn0 : 0 < n := by omega
  have hvalid := isValidSigning_sAlt n
  intro u v
  let d := (v.val + n - u.val) % n
  have hd_lt : d < n := Nat.mod_lt _ hn0
  have hv_eq : shiftVertex hn0 u d = v := by
    ext
    simp only [shiftVertex, d]
    have h1 : (u.val + (v.val + n - u.val) % n) % n = (u.val + (v.val + n - u.val)) % n := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h2 : u.val + (v.val + n - u.val) = v.val + n := by omega
    rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt]
  by_cases hd0 : d = 0
  · have huv : u = v := by rw [← hv_eq, hd0, shiftVertex_zero]
    subst huv
    have hshift_n : shiftVertex hn0 u n = u := by
      ext; simp [shiftVertex, Nat.add_mod_right, Nat.mod_eq_of_lt u.isLt]
    have hlen1 : (n + 1) + 0 + 0 = n + 1 := by omega
    let w₁ : Walk (Dn n) u u (n + 1) :=
      Walk.castEndLength (shiftVertex_zero hn0 u) hlen1 (twoLoopWalk hn0 u (n + 1) 0 0)
    have hs1 : w₁.sign (sAlt n) = 1 := by
      have h := twoLoopWalk_sign hn0 (sAlt n) u (n + 1) 0 0
      simp only [pathSign, Fin.prod_univ_zero, pow_zero, mul_one] at h
      have heven : Even (n + 1) := by rcases hodd with ⟨r, rfl⟩; exact ⟨r + 1, by omega⟩
      rw [sign_pow_even hvalid u u heven] at h
      simpa only [w₁, Walk.sign_castEndLength] using h
    by_cases hueven : u.val % 2 = 0
    · have hlen2 : 1 + n + 0 = n + 1 := by omega
      let w₂ : Walk (Dn n) u u (n + 1) :=
        Walk.castEndLength hshift_n hlen2 (twoLoopWalk hn0 u 1 n 0)
      refine ⟨w₁, w₂, ?_⟩
      have hs2 : w₂.sign (sAlt n) = -1 := by
        have h := twoLoopWalk_sign hn0 (sAlt n) u 1 n 0
        rw [pow_one, pow_zero, mul_one, pathSign_n_eq_cycleSign', cycleSign_sAlt hn] at h
        have hsu : sAlt n u u = 1 := by simp [sAlt, hueven]
        rw [hsu] at h
        norm_num at h
        simpa only [w₂, Walk.sign_castEndLength] using h
      rw [hs1, hs2]; norm_num
    · have hlen2 : 0 + 1 + 1 + (n - 1) = n + 1 := by omega
      have hsum : 1 + (n - 1) = n := by omega
      have hwalk_end : shiftVertex hn0 u (1 + (n - 1)) = u := by rw [hsum]; exact hshift_n
      let w₂ : Walk (Dn n) u u (n + 1) :=
        Walk.castEndLength hwalk_end hlen2 (insertLoopWalk hn0 u 0 1 (n - 1))
      refine ⟨w₁, w₂, ?_⟩
      have hs2 : w₂.sign (sAlt n) = -1 := by
        have h := insertLoopWalk_sign hn0 (sAlt n) u 0 1 (n - 1)
        have hpath : pathSign hn0 (sAlt n) u (1 + (n - 1)) = -1 := by
          rw [hsum, pathSign_n_eq_cycleSign', cycleSign_sAlt hn]
        simp only [pow_zero, one_mul] at h
        rw [hpath] at h
        norm_num at h
        have hult : u.val + 1 < n := by
          rcases hodd with ⟨r, hr⟩
          omega
        have hsu1 : sAlt n (shiftVertex hn0 u 1) (shiftVertex hn0 u 1) = 1 := by
          simp only [sAlt, ↓reduceIte, shiftVertex, Nat.mod_eq_of_lt hult]
          have : (u.val + 1) % 2 = 0 := by omega
          simp [this]
        rw [hsu1] at h
        simpa only [w₂, Walk.sign_castEndLength] using h
      rw [hs1, hs2]; norm_num
  · by_cases hd1 : d = 1
    · have hv1 : shiftVertex hn0 u 1 = v := hd1 ▸ hv_eq
      by_cases hu : u.val = n - 1
      · have hlen1 : n + 1 + 0 = n + 1 := by omega
        have hlen2 : 0 + (n + 1) + 0 = n + 1 := by omega
        have hshift_n1 : shiftVertex hn0 u (n + 1) = v := by
          rw [← hv1]; ext; simp [shiftVertex, Nat.add_mod, Nat.mod_self]
        let w₁ : Walk (Dn n) u v (n + 1) :=
          Walk.castEndLength hv1 hlen1 (twoLoopWalk hn0 u n 1 0)
        let w₂ : Walk (Dn n) u v (n + 1) :=
          Walk.castEndLength hshift_n1 hlen2 (twoLoopWalk hn0 u 0 (n + 1) 0)
        refine ⟨w₁, w₂, ?_⟩
        have hs1 : w₁.sign (sAlt n) = pathSign hn0 (sAlt n) u 1 := by
          have h := twoLoopWalk_sign hn0 (sAlt n) u n 1 0
          have hsu : sAlt n u u = 1 := by
            rcases hodd with ⟨r, hr⟩
            simp only [sAlt, ↓reduceIte, hu]
            have : (n - 1) % 2 = 0 := by omega
            simp [this]
          rw [hsu, one_pow, one_mul, pow_zero, mul_one] at h
          simpa only [w₁, Walk.sign_castEndLength] using h
        have hs2 : w₂.sign (sAlt n) = - pathSign hn0 (sAlt n) u 1 := by
          have h := twoLoopWalk_sign hn0 (sAlt n) u 0 (n + 1) 0
          rw [pow_zero, one_mul, pow_zero, mul_one] at h
          have hpath_add : pathSign hn0 (sAlt n) u (n + 1) =
              pathSign hn0 (sAlt n) u 1 *
                pathSign hn0 (sAlt n) (shiftVertex hn0 u 1) n := by
            rw [show n + 1 = 1 + n by omega, pathSign_add]
          rw [hpath_add, pathSign_n_eq_cycleSign', cycleSign_sAlt hn] at h
          ring_nf at h
          simpa only [w₂, Walk.sign_castEndLength] using h
        rw [hs1, hs2]
        have hne := pathSign_ne_zero hn0 hvalid u 1
        omega
      · have hlen1 : n + 1 + 0 = n + 1 := by omega
        have hlen2 : 0 + 1 + n = n + 1 := by omega
        let w₁ : Walk (Dn n) u v (n + 1) :=
          Walk.castEndLength hv1 hlen1 (twoLoopWalk hn0 u n 1 0)
        let w₂ : Walk (Dn n) u v (n + 1) :=
          Walk.castEndLength hv1 hlen2 (twoLoopWalk hn0 u 0 1 n)
        refine ⟨w₁, w₂, ?_⟩
        have hs1 : w₁.sign (sAlt n) = sAlt n u u * pathSign hn0 (sAlt n) u 1 := by
          have h := twoLoopWalk_sign hn0 (sAlt n) u n 1 0
          rw [sign_pow_odd hvalid u u hodd, pow_zero, mul_one] at h
          simpa [w₁] using h
        have hs2 : w₂.sign (sAlt n) =
            pathSign hn0 (sAlt n) u 1 * sAlt n (nextVertex hn0 u) (nextVertex hn0 u) := by
          have h := twoLoopWalk_sign hn0 (sAlt n) u 0 1 n
          have hshift : shiftVertex hn0 u 1 = nextVertex hn0 u := by
            rw [show (1 : ℕ) = 0 + 1 from rfl, shiftVertex_succ, shiftVertex_zero]
          simp only [pow_zero, one_mul, sign_pow_odd hvalid _ _ hodd] at h
          simpa [w₂, hshift] using h
        rw [hs1, hs2]
        have hne_adj := sAlt_loop_adj_ne hn u hu
        have hne_p := pathSign_ne_zero hn0 hvalid u 1
        intro heq
        exact hne_adj (mul_right_cancel₀ hne_p (by linarith))
    · have hd2 : 2 ≤ d := by omega
      by_cases hu : u.val = n - 1
      · have hlen1 : (n - d) + 1 + 1 + (d - 1) = n + 1 := by omega
        have hlen2 : (n - d) + 2 + 1 + (d - 2) = n + 1 := by omega
        have hsum1 : 1 + (d - 1) = d := by omega
        have hsum2 : 2 + (d - 2) = d := by omega
        have hwalk_end1 : shiftVertex hn0 u (1 + (d - 1)) = v := by rw [hsum1]; exact hv_eq
        have hwalk_end2 : shiftVertex hn0 u (2 + (d - 2)) = v := by rw [hsum2]; exact hv_eq
        let w₁ : Walk (Dn n) u v (n + 1) :=
          Walk.castEndLength hwalk_end1 hlen1 (insertLoopWalk hn0 u (n - d) 1 (d - 1))
        let w₂ : Walk (Dn n) u v (n + 1) :=
          Walk.castEndLength hwalk_end2 hlen2 (insertLoopWalk hn0 u (n - d) 2 (d - 2))
        refine ⟨w₁, w₂, ?_⟩
        have hs1 : w₁.sign (sAlt n) =
            sAlt n u u ^ (n - d) * pathSign hn0 (sAlt n) u d *
            sAlt n (shiftVertex hn0 u 1) (shiftVertex hn0 u 1) := by
          have h := insertLoopWalk_sign hn0 (sAlt n) u (n - d) 1 (d - 1)
          have hpath : pathSign hn0 (sAlt n) u (1 + (d - 1)) =
              pathSign hn0 (sAlt n) u d := by rw [hsum1]
          simpa only [w₁, Walk.sign_castEndLength, hpath] using h
        have hs2 : w₂.sign (sAlt n) =
            sAlt n u u ^ (n - d) * pathSign hn0 (sAlt n) u d *
            sAlt n (shiftVertex hn0 u 2) (shiftVertex hn0 u 2) := by
          have h := insertLoopWalk_sign hn0 (sAlt n) u (n - d) 2 (d - 2)
          have hpath : pathSign hn0 (sAlt n) u (2 + (d - 2)) =
              pathSign hn0 (sAlt n) u d := by rw [hsum2]
          simpa only [w₂, Walk.sign_castEndLength, hpath] using h
        have hv1 : (shiftVertex hn0 u 1).val = 0 := by
          simp [shiftVertex, hu, show n - 1 + 1 = n by omega]
        have hv2 : (shiftVertex hn0 u 2).val = 1 := by
          simp only [shiftVertex, hu]
          have : n - 1 + 2 = n + 1 := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : 1 < n)]
        have hne12 : sAlt n (shiftVertex hn0 u 1) (shiftVertex hn0 u 1) ≠
            sAlt n (shiftVertex hn0 u 2) (shiftVertex hn0 u 2) := by
          simp [sAlt, hv1, hv2]
        rw [hs1, hs2]
        have hne1 : sAlt n u u ^ (n - d) ≠ 0 := by
          apply pow_ne_zero
          rcases hvalid u u with h | h <;> simp [h]
        have hne2 := pathSign_ne_zero hn0 hvalid u d
        intro heq
        exact hne12 (mul_left_cancel₀ (mul_ne_zero hne1 hne2) heq)
      · have hlen1 : (n + 1 - d) + d + 0 = n + 1 := by omega
        have hlen2 : (n - d) + 1 + 1 + (d - 1) = n + 1 := by omega
        have hsum : 1 + (d - 1) = d := by omega
        have hwalk_end : shiftVertex hn0 u (1 + (d - 1)) = v := by rw [hsum]; exact hv_eq
        let w₁ : Walk (Dn n) u v (n + 1) :=
          Walk.castEndLength hv_eq hlen1 (twoLoopWalk hn0 u (n + 1 - d) d 0)
        let w₂ : Walk (Dn n) u v (n + 1) :=
          Walk.castEndLength hwalk_end hlen2 (insertLoopWalk hn0 u (n - d) 1 (d - 1))
        refine ⟨w₁, w₂, ?_⟩
        have hs1 : w₁.sign (sAlt n) =
            sAlt n u u ^ (n - d) * pathSign hn0 (sAlt n) u d * sAlt n u u := by
          have h := twoLoopWalk_sign hn0 (sAlt n) u (n + 1 - d) d 0
          rw [pow_zero, mul_one] at h
          have hpow : sAlt n u u ^ (n + 1 - d) =
              sAlt n u u ^ (n - d) * sAlt n u u := by
            rw [show n + 1 - d = (n - d) + 1 by omega, pow_succ]
          rw [hpow] at h
          have hcomm : sAlt n u u ^ (n - d) * sAlt n u u * pathSign hn0 (sAlt n) u d =
              sAlt n u u ^ (n - d) * pathSign hn0 (sAlt n) u d * sAlt n u u := by ring
          rw [hcomm] at h
          simpa only [w₁, Walk.sign_castEndLength] using h
        have hs2 : w₂.sign (sAlt n) =
            sAlt n u u ^ (n - d) * pathSign hn0 (sAlt n) u d *
            sAlt n (nextVertex hn0 u) (nextVertex hn0 u) := by
          have h := insertLoopWalk_sign hn0 (sAlt n) u (n - d) 1 (d - 1)
          have hpath : pathSign hn0 (sAlt n) u (1 + (d - 1)) =
              pathSign hn0 (sAlt n) u d := by rw [hsum]
          have hshift : shiftVertex hn0 u 1 = nextVertex hn0 u := by
            rw [show (1 : ℕ) = 0 + 1 from rfl, shiftVertex_succ, shiftVertex_zero]
          simpa only [w₂, Walk.sign_castEndLength, hpath, hshift] using h
        rw [hs1, hs2]
        have hne1 : sAlt n u u ^ (n - d) ≠ 0 := by
          apply pow_ne_zero
          rcases hvalid u u with h | h <;> simp [h]
        have hne2 := pathSign_ne_zero hn0 hvalid u d
        have hne_adj := sAlt_loop_adj_ne hn u hu
        intro heq
        exact hne_adj (mul_left_cancel₀ (mul_ne_zero hne1 hne2) heq)


/-- Exact value `b(D_n) = n + 1` for every odd `n ≥ 3`. -/
theorem baseDigraph_Dn_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    baseDigraph (Dn n) = n + 1 := by
  have hmem : n + 1 ∈ {k : ℕ | 0 < k ∧ ∃ s : Fin n → Fin n → ℤ,
      IsValidSigning s ∧ HasSSSDWalks (Dn n) s k} :=
    ⟨by omega, sAlt n, isValidSigning_sAlt n, hasSSSDWalks_Dn_odd_succ hn hodd⟩
  apply le_antisymm
  · exact Nat.sInf_le hmem
  · apply le_csInf ⟨n + 1, hmem⟩
    intro k ⟨hk0, s, hs, hsssd⟩
    by_contra hlt
    push_neg at hlt
    have hk_le : k ≤ n := by omega
    rcases lt_or_eq_of_le hk_le with hkn | rfl
    · have hess : HasEssDiffWalks (Dn n) k := fun u v => by
        rcases hsssd u v with ⟨w₁, w₂, hne⟩
        exact ⟨w₁, w₂, Walk.edgeMultiset_ne_of_sign_ne hne⟩
      exact not_hasEssDiffWalks_Dn_lt hn hk0 hkn hess
    · exact not_hasSSSDWalks_Dn_odd hn hodd hs hsssd


/-- Exact value `b(D_n) = n` for every even `n ≥ 4`. -/
theorem baseDigraph_Dn_even {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    baseDigraph (Dn n) = n := by
  have hmem : n ∈ {k : ℕ | 0 < k ∧ ∃ s : Fin n → Fin n → ℤ,
      IsValidSigning s ∧ HasSSSDWalks (Dn n) s k} :=
    ⟨by omega, sAlt n, isValidSigning_sAlt n, hasSSSDWalks_Dn_even hn heven⟩
  apply le_antisymm
  · exact Nat.sInf_le hmem
  · have hprop := proposition_5_2 (Dn n) ⟨n, hmem⟩
    rw [exp2_Dn (by omega)] at hprop
    exact hprop


/-! ## Section 6: Minimal Counterexample `D₃` and Complete Disproof of Conjecture 5.3 -/


theorem D3_counterexample :
    IsPrimitive (Dn 3) ∧ exp2 (Dn 3) = 3 ∧ baseDigraph (Dn 3) = 4 ∧
      exp2 (Dn 3) < baseDigraph (Dn 3) := by
  have hprim : IsPrimitive (Dn 3) := isPrimitive_Dn (le_refl 3)
  have hexp : exp2 (Dn 3) = 3 := exp2_Dn (le_refl 3)
  have hbase : baseDigraph (Dn 3) = 4 := baseDigraph_Dn_odd (le_refl 3) ⟨1, rfl⟩
  exact ⟨hprim, hexp, hbase, by omega⟩


/-- Main Theorem: Complete disproof of You & Shen (2013) Conjecture 5.3. -/
theorem disproof_YouShenConjecture53 : ¬ YouShenConjecture53 := by
  intro hconj
  rcases D3_counterexample with ⟨hprim, hexp, hbase, hlt⟩
  have heq := hconj 3 (Dn 3) hprim
  omega


end YouShen2013


#print axioms YouShen2013.proposition_5_2
#print axioms YouShen2013.exp2_Dn
#print axioms YouShen2013.baseDigraph_Dn_odd
#print axioms YouShen2013.baseDigraph_Dn_even
#print axioms YouShen2013.D3_counterexample
#print axioms YouShen2013.disproof_YouShenConjecture53