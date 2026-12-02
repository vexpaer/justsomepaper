/-
  VolkmannSRkDomatic/Counterexample.lean
  Complete universal disproof of Lutz Volkmann (2016), Conjecture 3.6
  ("The signed Roman k-domatic number of digraphs", Australas. J. Combin. 64(3):444-457)
  for every integer k ≥ 2, via an explicit (2k - 2)-regular simple digraph D_k
  of order n = 4k - 2 attaining d_{sR}^k(D_k) = 2k - 1 and d_{sR}^k(D_k^c) = 2k,
  so d_{sR}^k(D_k) + d_{sR}^k(D_k^c) = 4k - 1 = n + 1 > n.
  Also proves that n = 6 is the strict minimum order for k = 2.
  Pure Lean 4.36.0, zero external dependencies.
-/
import VolkmannSRkDomatic.Basic

namespace VolkmannSRkDomatic

/-- Vertex type of the counterexample digraph `D_k` of order `4k - 2` (for `k ≥ 2`). -/
inductive Vert (k : Nat) : Type where
  | u0 : Vert k
  | w0 : Vert k
  | a : Fin (k - 1) → Vert k
  | abar : Fin (k - 1) → Vert k
  | b : Fin (k - 1) → Vert k
  | bbar : Fin (k - 1) → Vert k
  deriving DecidableEq

/-- Canonical duplicate-free list of all `4k - 2` vertices of `D_k`. -/
def allVerts (k : Nat) : List (Vert k) :=
  [Vert.u0, Vert.w0] ++
  (List.finRange (k - 1)).map Vert.a ++
  (List.finRange (k - 1)).map Vert.abar ++
  (List.finRange (k - 1)).map Vert.b ++
  (List.finRange (k - 1)).map Vert.bbar

theorem allVerts_length (k : Nat) (hk : 1 ≤ k) : (allVerts k).length = 4 * k - 2 := by
  unfold allVerts
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
    List.length_finRange]
  omega

theorem allVerts_mem (k : Nat) (v : Vert k) : v ∈ allVerts k := by
  unfold allVerts
  cases v with
  | u0 => simp
  | w0 => simp
  | a j => simp [List.mem_finRange]
  | abar j => simp [List.mem_finRange]
  | b j => simp [List.mem_finRange]
  | bbar j => simp [List.mem_finRange]

private theorem nodup_map_inj {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y)
    {l : List α} (hl : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hl.2⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨y, hy, hfy⟩
    have := hinj y x hfy
    subst this
    exact hl.1 hy

private theorem nodup_append_of_disjoint {α : Type} {l1 l2 : List α}
    (h1 : l1.Nodup) (h2 : l2.Nodup) (hdisj : ∀ x ∈ l1, x ∉ l2) :
    (l1 ++ l2).Nodup := by
  rw [List.nodup_append]
  refine ⟨h1, h2, fun x hx y hy hxy => hdisj x hx (hxy ▸ hy)⟩

theorem allVerts_nodup (k : Nat) : (allVerts k).Nodup := by
  unfold allVerts
  have hfr : (List.finRange (k - 1)).Nodup := List.nodup_finRange (k - 1)
  have ha : ((List.finRange (k - 1)).map (Vert.a (k := k))).Nodup :=
    nodup_map_inj (fun _ _ h => Vert.a.inj h) hfr
  have habar : ((List.finRange (k - 1)).map (Vert.abar (k := k))).Nodup :=
    nodup_map_inj (fun _ _ h => Vert.abar.inj h) hfr
  have hb : ((List.finRange (k - 1)).map (Vert.b (k := k))).Nodup :=
    nodup_map_inj (fun _ _ h => Vert.b.inj h) hfr
  have hbbar : ((List.finRange (k - 1)).map (Vert.bbar (k := k))).Nodup :=
    nodup_map_inj (fun _ _ h => Vert.bbar.inj h) hfr
  have h0 : ([Vert.u0, Vert.w0] : List (Vert k)).Nodup := by simp
  apply nodup_append_of_disjoint
  · apply nodup_append_of_disjoint
    · apply nodup_append_of_disjoint
      · apply nodup_append_of_disjoint h0 ha
        intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> simp
      · exact habar
      · intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_map] at hx
        rcases hx with (rfl | rfl) | ⟨_, _, rfl⟩ <;> simp
    · exact hb
    · intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map] at hx
      rcases hx with ((rfl | rfl) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> simp
  · exact hbbar
  · intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map] at hx
    rcases hx with (((rfl | rfl) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> simp

/-- Arc predicate `arcD k u v = true` iff `(u, v) ∈ A(D_k)`. -/
def arcD (k : Nat) (u v : Vert k) : Bool :=
  match v with
  | Vert.u0 | Vert.w0 =>
    match u with
    | Vert.a _ | Vert.b _ => true
    | _ => false
  | Vert.a r =>
    match u with
    | Vert.w0 => true
    | Vert.bbar j => decide (j = r)
    | Vert.a j | Vert.b j => decide (j ≠ r)
    | _ => false
  | Vert.abar r =>
    match u with
    | Vert.w0 => true
    | Vert.bbar _ => true
    | Vert.abar j => decide (j ≠ r)
    | _ => false
  | Vert.b r =>
    match u with
    | Vert.u0 => true
    | Vert.abar j => decide (j = r)
    | Vert.a j | Vert.b j => decide (j ≠ r)
    | _ => false
  | Vert.bbar r =>
    match u with
    | Vert.u0 => true
    | Vert.abar _ => true
    | Vert.bbar j => decide (j ≠ r)
    | _ => false

theorem arcD_loopless (k : Nat) (v : Vert k) : arcD k v v = false := by
  cases v <;> simp [arcD]

/-- The `(2k - 2)`-regular counterexample digraph `D_k` of order `4k - 2`. -/
def D_k (k : Nat) : SimpleDigraph (Vert k) where
  verts := allVerts k
  verts_nodup := allVerts_nodup k
  verts_mem := allVerts_mem k
  arc := arcD k
  loopless := arcD_loopless k

theorem D_k_order (k : Nat) (hk : 1 ≤ k) : (D_k k).order = 4 * k - 2 :=
  allVerts_length k hk

/-! ### Helper lemmas for `List.filter` and `List.finRange` -/

private theorem filter_const_true {α : Type} (l : List α) :
    l.filter (fun _ => true) = l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

private theorem filter_const_false {α : Type} (l : List α) :
    l.filter (fun _ => false) = [] := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

private theorem length_filter_eq_finRange {m : Nat} (r : Fin m) :
    ((List.finRange m).filter (fun j => decide (j = r))).length = 1 :=
  length_filter_eq_of_nodup_mem (List.finRange m) (List.nodup_finRange m) r (List.mem_finRange r)

private theorem length_filter_ne_finRange {m : Nat} (r : Fin m) :
    ((List.finRange m).filter (fun j => decide (j ≠ r))).length = m - 1 := by
  have h1 := length_filter_add_not (List.finRange m) (fun j => decide (j = r))
  have h2 := length_filter_eq_finRange r
  have hnot : (fun j : Fin m => !decide (j = r)) = (fun j : Fin m => decide (j ≠ r)) := by
    funext j; by_cases h : j = r <;> simp [h]
  rw [hnot, h2, List.length_finRange] at h1
  omega

private theorem length_filter_ne_symm_finRange {m : Nat} (r : Fin m) :
    ((List.finRange m).filter (fun j => decide (r ≠ j))).length = m - 1 := by
  have hsw : (fun j : Fin m => decide (r ≠ j)) = (fun j : Fin m => decide (j ≠ r)) := by
    funext j; by_cases h : r = j <;> simp [h, eq_comm]
  rw [hsw]
  exact length_filter_ne_finRange r

private theorem length_filter_eq_symm_finRange {m : Nat} (r : Fin m) :
    ((List.finRange m).filter (fun j => decide (r = j))).length = 1 := by
  have hsw : (fun j : Fin m => decide (r = j)) = (fun j : Fin m => decide (j = r)) := by
    funext j; by_cases h : r = j <;> simp [h, eq_comm]
  rw [hsw]
  exact length_filter_eq_finRange r

private theorem intSum_filter_eq_finRange {m : Nat} (r : Fin m) (h : Fin m → Int) :
    intSum (((List.finRange m).filter (fun j => decide (j = r))).map h) = h r :=
  intSum_filter_eq_of_nodup_mem (List.finRange m) (List.nodup_finRange m) r (List.mem_finRange r) h

private theorem intSum_filter_ne_finRange {m : Nat} (r : Fin m) (h : Fin m → Int) :
    intSum (((List.finRange m).filter (fun j => decide (j ≠ r))).map h) + h r =
    intSum ((List.finRange m).map h) := by
  have h1 := intSum_filter_add_not (List.finRange m) (fun j => decide (j = r)) h
  have h2 := intSum_filter_eq_finRange r h
  have hnot : (fun j : Fin m => !decide (j = r)) = (fun j : Fin m => decide (j ≠ r)) := by
    funext j; by_cases hc : j = r <;> simp [hc]
  rw [hnot, h2] at h1
  omega

/-- `D_k` is `(2k - 2)`-regular for every `k ≥ 2`. -/
theorem D_k_isRegular (k : Nat) (hk : 2 ≤ k) : (D_k k).IsRegular (2 * k - 2) := by
  intro v
  constructor
  · unfold SimpleDigraph.inDeg SimpleDigraph.inNeighbors D_k allVerts
    simp only [List.filter_append, List.length_append, List.filter_map]
    cases v with
    | u0 =>
      simp only [arcD, List.filter_cons, List.filter_nil, Bool.false_eq_true, ↓reduceIte,
        List.length_nil, List.length_map, Function.comp_def, filter_const_true, filter_const_false,
        List.length_finRange]
      omega
    | w0 =>
      simp only [arcD, List.filter_cons, List.filter_nil, Bool.false_eq_true, ↓reduceIte,
        List.length_nil, List.length_map, Function.comp_def, filter_const_true, filter_const_false,
        List.length_finRange]
      omega
    | a r =>
      simp only [arcD, List.filter_cons, List.filter_nil, Bool.false_eq_true, ↓reduceIte,
        List.length_cons, List.length_nil, List.length_map, Function.comp_def, filter_const_false,
        length_filter_ne_finRange, length_filter_eq_finRange]
      omega
    | abar r =>
      simp only [arcD, List.filter_cons, List.filter_nil, Bool.false_eq_true, ↓reduceIte,
        List.length_cons, List.length_nil, List.length_map, Function.comp_def, filter_const_true,
        filter_const_false, length_filter_ne_finRange, List.length_finRange]
      omega
    | b r =>
      simp only [arcD, List.filter_cons, List.filter_nil, Bool.false_eq_true, ↓reduceIte,
        List.length_cons, List.length_nil, List.length_map, Function.comp_def, filter_const_false,
        length_filter_ne_finRange, length_filter_eq_finRange]
      omega
    | bbar r =>
      simp only [arcD, List.filter_cons, List.filter_nil, Bool.false_eq_true, ↓reduceIte,
        List.length_cons, List.length_nil, List.length_map, Function.comp_def, filter_const_true,
        filter_const_false, length_filter_ne_finRange, List.length_finRange]
      omega
  · unfold SimpleDigraph.outDeg SimpleDigraph.outNeighbors D_k allVerts
    simp only [List.filter_append, List.length_append, List.filter_map]
    cases v with
    | u0 =>
      simp only [arcD, List.filter_cons, List.filter_nil, Bool.false_eq_true, ↓reduceIte,
        List.length_nil, List.length_map, Function.comp_def, filter_const_true, filter_const_false,
        List.length_finRange]
      omega
    | w0 =>
      simp only [arcD, List.filter_cons, List.filter_nil, Bool.false_eq_true, ↓reduceIte,
        List.length_nil, List.length_map, Function.comp_def, filter_const_true, filter_const_false,
        List.length_finRange]
      omega
    | a r =>
      simp only [arcD, List.filter_cons, List.filter_nil, ↓reduceIte,
        List.length_cons, List.length_nil, List.length_map, Function.comp_def, filter_const_false,
        length_filter_ne_symm_finRange]
      omega
    | abar r =>
      simp only [arcD, List.filter_cons, List.filter_nil, Bool.false_eq_true, ↓reduceIte,
        List.length_nil, List.length_map, Function.comp_def, filter_const_true, filter_const_false,
        length_filter_ne_symm_finRange, length_filter_eq_symm_finRange, List.length_finRange]
      omega
    | b r =>
      simp only [arcD, List.filter_cons, List.filter_nil, ↓reduceIte,
        List.length_cons, List.length_nil, List.length_map, Function.comp_def, filter_const_false,
        length_filter_ne_symm_finRange]
      omega
    | bbar r =>
      simp only [arcD, List.filter_cons, List.filter_nil, Bool.false_eq_true, ↓reduceIte,
        List.length_nil, List.length_map, Function.comp_def, filter_const_true, filter_const_false,
        length_filter_ne_symm_finRange, length_filter_eq_symm_finRange, List.length_finRange]
      omega

/-- `(D_k)^c` is `(2k - 1)`-regular for every `k ≥ 2`. -/
theorem D_k_comp_isRegular (k : Nat) (hk : 2 ≤ k) :
    (D_k k).complement.IsRegular (2 * k - 1) := by
  have h := (D_k k).complement_isRegular (D_k_isRegular k hk)
  rw [D_k_order k (by omega)] at h
  have heq : 4 * k - 2 - 1 - (2 * k - 2) = 2 * k - 1 := by omega
  rw [heq] at h
  exact h

/-! ### SRkD family `F_k` of size `2k - 1` on `D_k` -/

/-- Class index in `{0, 1, ..., 2k - 2}` of each vertex of `D_k`. -/
def vClass (k : Nat) : Vert k → Nat
  | Vert.u0 => 0
  | Vert.w0 => 0
  | Vert.a j => 1 + 2 * j.val
  | Vert.abar j => 1 + 2 * j.val
  | Vert.b j => 2 + 2 * j.val
  | Vert.bbar j => 2 + 2 * j.val

/-- Base vector of length `2k - 1`: `(k - 1)` entries `-1`, one `1`, `(k - 1)` entries `2`. -/
def baseVal (k : Nat) (c : Nat) : Int :=
  if c < k - 1 then -1
  else if c = k - 1 then 1
  else 2

/-- The `i`-th function `f_i` in the SRkD family `F_k` on `D_k`. -/
def fFunc (k : Nat) (i : Fin (2 * k - 1)) (v : Vert k) : Int :=
  baseVal k ((vClass k v + i.val) % (2 * k - 1))

/-- The SRkD family `F_k` of size `2k - 1` on `D_k`. -/
def familyF (k : Nat) : List (Vert k → Int) :=
  (List.finRange (2 * k - 1)).map (fFunc k)

theorem familyF_length (k : Nat) : (familyF k).length = 2 * k - 1 := by
  simp [familyF]

private theorem intSum_range_split (g : Nat → Int) (m a b : Nat) :
    intSum ((List.range (a + b)).map (fun x => g (m + x))) =
    intSum ((List.range a).map (fun x => g (m + x))) +
    intSum ((List.range b).map (fun x => g (m + a + x))) := by
  induction a generalizing m with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_add, List.range_succ_eq_map, List.map_cons, intSum_cons]
    rw [List.range_succ_eq_map, List.map_cons, intSum_cons]
    have h1 : (List.map (fun x => g (m + x)) (List.map Nat.succ (List.range (a + b)))) =
        (List.range (a + b)).map (fun x => g ((m + 1) + x)) := by
      rw [List.map_map]; congr 1; funext x; simp only [Function.comp_def]; congr 1; omega
    have h2 : (List.map (fun x => g (m + x)) (List.map Nat.succ (List.range a))) =
        (List.range a).map (fun x => g ((m + 1) + x)) := by
      rw [List.map_map]; congr 1; funext x; simp only [Function.comp_def]; congr 1; omega
    rw [h1, h2, ih (m + 1)]
    have h3 : (List.range b).map (fun x => g (m + 1 + a + x)) =
        (List.range b).map (fun x => g (m + (a + 1) + x)) := by
      congr 1; funext x; congr 1; omega
    rw [h3]
    omega

private theorem intSum_range_baseVal (k : Nat) (hk : 2 ≤ k) :
    intSum ((List.range (2 * k - 1)).map (baseVal k)) = (k : Int) := by
  have h2k : 2 * k - 1 = (k - 1) + (1 + (k - 1)) := by omega
  have hzero : (List.range (2 * k - 1)).map (baseVal k) =
      (List.range ((k - 1) + (1 + (k - 1)))).map (fun x => baseVal k (0 + x)) := by
    rw [← h2k]; congr 1; funext x; simp
  rw [hzero, intSum_range_split (baseVal k) 0 (k - 1) (1 + (k - 1)),
    intSum_range_split (baseVal k) (0 + (k - 1)) 1 (k - 1)]
  have hneg : intSum ((List.range (k - 1)).map (fun x => baseVal k (0 + x))) =
      ((k - 1 : Nat) : Int) * (-1) := by
    have hc : intSum ((List.range (k - 1)).map (fun _ => (-1 : Int))) = ((k - 1 : Nat) : Int) * (-1) := by
      rw [intSum_map_const, List.length_range]
    rw [← hc]
    apply intSum_map_eq
    intro x hx
    rw [List.mem_range] at hx
    unfold baseVal; simp [hx]
  have hone : intSum ((List.range 1).map (fun x => baseVal k (0 + (k - 1) + x))) = 1 := by
    simp [List.range_succ, baseVal]
  have htwo : intSum ((List.range (k - 1)).map (fun x => baseVal k (0 + (k - 1) + 1 + x))) =
      ((k - 1 : Nat) : Int) * 2 := by
    have hc : intSum ((List.range (k - 1)).map (fun _ => (2 : Int))) = ((k - 1 : Nat) : Int) * 2 := by
      rw [intSum_map_const, List.length_range]
    rw [← hc]
    apply intSum_map_eq
    intro x _
    unfold baseVal
    have h1 : ¬(0 + (k - 1) + 1 + x < k - 1) := by omega
    have h2 : ¬(0 + (k - 1) + 1 + x = k - 1) := by omega
    simp only [h1, h2, ↓reduceIte]
  rw [hneg, hone, htwo]
  omega

private theorem intSum_range_shift (m shift : Nat) (hm : 0 < m) (h : Nat → Int) :
    intSum ((List.range m).map (fun c => h ((c + shift) % m))) =
    intSum ((List.range m).map (fun c => h (c % m))) := by
  induction shift with
  | zero => simp
  | succ s ih =>
    rw [← ih]
    have hstep : ∀ g : Nat → Int,
        intSum ((List.range m).map (fun c => g ((c + 1) % m))) =
        intSum ((List.range m).map (fun c => g (c % m))) := by
      intro g
      cases m with
      | zero => omega
      | succ m' =>
        have hL : intSum ((List.range (m' + 1)).map (fun c => g ((c + 1) % (m' + 1)))) =
            intSum ((List.range m').map (fun c => g ((c + 1) % (m' + 1)))) + g 0 := by
          rw [List.range_succ, List.map_append, intSum_append, List.map_cons, List.map_nil,
            intSum_cons, intSum_nil, Nat.mod_self]
          omega
        have hR : intSum ((List.range (m' + 1)).map (fun c => g (c % (m' + 1)))) =
            g 0 + intSum ((List.range m').map (fun c => g ((c + 1) % (m' + 1)))) := by
          rw [List.range_succ_eq_map, List.map_cons, intSum_cons, Nat.zero_mod, List.map_map]
          rfl
        rw [hL, hR]; omega
    have hL : (List.range m).map (fun c => h ((c + (s + 1)) % m)) =
        (List.range m).map (fun c => h (((c + 1) % m + s) % m)) := by
      congr 1; funext c; congr 1
      have : (c + (s + 1)) % m = ((c + 1) + s) % m := by congr 1; omega
      rw [this, Nat.add_mod, Nat.add_mod ((c + 1) % m) s m, Nat.mod_mod]
    have hR : (List.range m).map (fun c => h ((c + s) % m)) =
        (List.range m).map (fun c => h ((c % m + s) % m)) := by
      congr 1; funext c; congr 1
      rw [Nat.add_mod c s m, Nat.add_mod (c % m) s m, Nat.mod_mod]
    rw [hL, hstep (fun c => h ((c + s) % m)), ← hR]

private theorem intSum_range_shift_baseVal (k : Nat) (hk : 2 ≤ k) (shift : Nat) :
    intSum ((List.range (2 * k - 1)).map (fun c => baseVal k ((c + shift) % (2 * k - 1)))) =
    (k : Int) := by
  rw [intSum_range_shift (2 * k - 1) shift (by omega) (baseVal k)]
  have hmod : intSum ((List.range (2 * k - 1)).map (fun c => baseVal k (c % (2 * k - 1)))) =
      intSum ((List.range (2 * k - 1)).map (baseVal k)) := by
    apply intSum_map_eq
    intro c hc
    rw [List.mem_range] at hc
    rw [Nat.mod_eq_of_lt hc]
  rw [hmod]
  exact intSum_range_baseVal k hk

private theorem map_val_finRange (m : Nat) : (List.finRange m).map Fin.val = List.range m := by
  apply List.ext_getElem <;> simp

private theorem intSum_finRange_eq_range (m : Nat) (g : Nat → Int) :
    intSum ((List.finRange m).map (fun j => g j.val)) = intSum ((List.range m).map g) := by
  rw [← map_val_finRange m, List.map_map]
  rfl

private theorem intSum_range_pairs (m : Nat) (g : Nat → Int) :
    g 0 + intSum ((List.range m).map (fun j => g (1 + 2 * j))) +
    intSum ((List.range m).map (fun j => g (2 + 2 * j))) =
    intSum ((List.range (2 * m + 1)).map g) := by
  induction m with
  | zero => simp [List.range_succ]
  | succ m ih =>
    have h1 : 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 := by omega
    rw [h1, List.range_succ, List.range_succ, List.map_append, List.map_append,
      intSum_append, intSum_append]
    simp only [List.map_cons, List.map_nil, intSum_cons, intSum_nil]
    rw [List.range_succ, List.map_append, List.map_append, intSum_append, intSum_append]
    simp only [List.map_cons, List.map_nil, intSum_cons, intSum_nil]
    have ha : 1 + 2 * m = 2 * m + 1 := by omega
    have hb : 2 + 2 * m = 2 * m + 2 := by omega
    have hc : 2 * m + 1 + 1 = 2 * m + 2 := by omega
    rw [ha, hb, hc]
    omega

private theorem fFunc_closedInNeighbors_sum (k : Nat) (hk : 2 ≤ k)
    (i : Fin (2 * k - 1)) (v : Vert k) :
    intSum (((D_k k).closedInNeighbors v).map (fFunc k i)) = (k : Int) := by
  rw [(D_k k).closedInNeighbors_sum v (fFunc k i)]
  unfold SimpleDigraph.inNeighbors D_k allVerts
  simp only [List.filter_append, List.map_append, intSum_append, List.filter_map, List.map_map]
  have hgoal :
      fFunc k i Vert.u0 +
      intSum ((List.finRange (k - 1)).map (fun j => fFunc k i (Vert.a j))) +
      intSum ((List.finRange (k - 1)).map (fun j => fFunc k i (Vert.b j))) = (k : Int) := by
    let g : Nat → Int := fun c => baseVal k ((c + i.val) % (2 * k - 1))
    have h0 : fFunc k i Vert.u0 = g 0 := rfl
    have ha : (List.finRange (k - 1)).map (fun j => fFunc k i (Vert.a j)) =
        (List.finRange (k - 1)).map (fun j => g (1 + 2 * j.val)) := rfl
    have hb : (List.finRange (k - 1)).map (fun j => fFunc k i (Vert.b j)) =
        (List.finRange (k - 1)).map (fun j => g (2 + 2 * j.val)) := rfl
    rw [h0, ha, hb, intSum_finRange_eq_range (k - 1) (fun j => g (1 + 2 * j)),
      intSum_finRange_eq_range (k - 1) (fun j => g (2 + 2 * j)),
      intSum_range_pairs (k - 1) g]
    have h2m : 2 * (k - 1) + 1 = 2 * k - 1 := by omega
    rw [h2m]
    exact intSum_range_shift_baseVal k hk i.val
  have heq_w0 : fFunc k i Vert.w0 = fFunc k i Vert.u0 := rfl
  have heq_abar : ∀ j : Fin (k - 1), fFunc k i (Vert.abar j) = fFunc k i (Vert.a j) := fun _ => rfl
  have heq_bbar : ∀ j : Fin (k - 1), fFunc k i (Vert.bbar j) = fFunc k i (Vert.b j) := fun _ => rfl
  cases v with
  | u0 =>
    simp only [arcD, List.filter_cons, List.filter_nil, Bool.false_eq_true, ↓reduceIte,
      List.map_nil, intSum_nil, Function.comp_def, filter_const_true, filter_const_false]
    omega
  | w0 =>
    simp only [arcD, List.filter_cons, List.filter_nil, Bool.false_eq_true, ↓reduceIte,
      List.map_nil, intSum_nil, Function.comp_def, filter_const_true, filter_const_false]
    rw [heq_w0]; omega
  | a r =>
    simp only [arcD, List.filter_cons, List.filter_nil, Bool.false_eq_true, ↓reduceIte,
      List.map_cons, List.map_nil, intSum_cons, intSum_nil, Function.comp_def, filter_const_false]
    have h1 := intSum_filter_ne_finRange r (fun j => fFunc k i (Vert.a j))
    have h2 := intSum_filter_ne_finRange r (fun j => fFunc k i (Vert.b j))
    have h3 := intSum_filter_eq_finRange r (fun j => fFunc k i (Vert.bbar j))
    rw [heq_w0, heq_bbar r] at *
    omega
  | abar r =>
    simp only [arcD, List.filter_cons, List.filter_nil, Bool.false_eq_true, ↓reduceIte,
      List.map_cons, List.map_nil, intSum_cons, intSum_nil, Function.comp_def, filter_const_true,
      filter_const_false]
    have h1 := intSum_filter_ne_finRange r (fun j => fFunc k i (Vert.abar j))
    have hmap_a : (List.finRange (k - 1)).map (fun j => fFunc k i (Vert.abar j)) =
        (List.finRange (k - 1)).map (fun j => fFunc k i (Vert.a j)) := rfl
    have hmap_b : (List.finRange (k - 1)).map (fun j => fFunc k i (Vert.bbar j)) =
        (List.finRange (k - 1)).map (fun j => fFunc k i (Vert.b j)) := rfl
    rw [hmap_a] at h1
    rw [heq_abar r] at h1; rw [hmap_b, heq_w0, heq_abar r]
    omega
  | b r =>
    simp only [arcD, List.filter_cons, List.filter_nil, Bool.false_eq_true, ↓reduceIte,
      List.map_cons, List.map_nil, intSum_cons, intSum_nil, Function.comp_def, filter_const_false]
    have h1 := intSum_filter_ne_finRange r (fun j => fFunc k i (Vert.a j))
    have h2 := intSum_filter_ne_finRange r (fun j => fFunc k i (Vert.b j))
    have h3 := intSum_filter_eq_finRange r (fun j => fFunc k i (Vert.abar j))
    rw [heq_abar r] at h3
    omega
  | bbar r =>
    simp only [arcD, List.filter_cons, List.filter_nil, Bool.false_eq_true, ↓reduceIte,
      List.map_cons, List.map_nil, intSum_cons, intSum_nil, Function.comp_def, filter_const_true,
      filter_const_false]
    have h1 := intSum_filter_ne_finRange r (fun j => fFunc k i (Vert.bbar j))
    have hmap_a : (List.finRange (k - 1)).map (fun j => fFunc k i (Vert.abar j)) =
        (List.finRange (k - 1)).map (fun j => fFunc k i (Vert.a j)) := rfl
    have hmap_b : (List.finRange (k - 1)).map (fun j => fFunc k i (Vert.bbar j)) =
        (List.finRange (k - 1)).map (fun j => fFunc k i (Vert.b j)) := rfl
    rw [hmap_b] at h1
    rw [heq_bbar r] at h1; rw [hmap_a, heq_bbar r]
    omega

private theorem exists_inNeighbor_of_class (k : Nat) (u : Vert k) (c : Nat)
    (hc : c < 2 * k - 1) (hne : c ≠ vClass k u) :
    ∃ w : Vert k, arcD k w u = true ∧ vClass k w = c := by
  by_cases hc0 : c = 0
  · subst hc0
    cases u with
    | u0 => exact absurd rfl hne
    | w0 => exact absurd rfl hne
    | a r => exact ⟨Vert.w0, rfl, rfl⟩
    | abar r => exact ⟨Vert.w0, rfl, rfl⟩
    | b r => exact ⟨Vert.u0, rfl, rfl⟩
    | bbar r => exact ⟨Vert.u0, rfl, rfl⟩
  · have hlt : (c - 1) / 2 < k - 1 := by omega
    let j : Fin (k - 1) := ⟨(c - 1) / 2, hlt⟩
    have hjval : j.val = (c - 1) / 2 := rfl
    by_cases hodd : c % 2 = 1
    · have hcls : 1 + 2 * j.val = c := by omega
      cases u with
      | u0 => exact ⟨Vert.a j, rfl, hcls⟩
      | w0 => exact ⟨Vert.a j, rfl, hcls⟩
      | a r =>
        have hjr : j ≠ r := by intro h; subst h; exact hne hcls.symm
        exact ⟨Vert.a j, by simp [arcD, hjr], hcls⟩
      | abar r =>
        have hjr : j ≠ r := by intro h; subst h; exact hne hcls.symm
        exact ⟨Vert.abar j, by simp [arcD, hjr], hcls⟩
      | b r =>
        by_cases hjr : j = r
        · subst hjr; exact ⟨Vert.abar j, by simp [arcD], hcls⟩
        · exact ⟨Vert.a j, by simp [arcD, hjr], hcls⟩
      | bbar r => exact ⟨Vert.abar j, by simp [arcD], hcls⟩
    · have hcls : 2 + 2 * j.val = c := by omega
      cases u with
      | u0 => exact ⟨Vert.b j, rfl, hcls⟩
      | w0 => exact ⟨Vert.b j, rfl, hcls⟩
      | a r =>
        by_cases hjr : j = r
        · subst hjr; exact ⟨Vert.bbar j, by simp [arcD], hcls⟩
        · exact ⟨Vert.b j, by simp [arcD, hjr], hcls⟩
      | abar r => exact ⟨Vert.bbar j, by simp [arcD], hcls⟩
      | b r =>
        have hjr : j ≠ r := by intro h; subst h; exact hne hcls.symm
        exact ⟨Vert.b j, by simp [arcD, hjr], hcls⟩
      | bbar r =>
        have hjr : j ≠ r := by intro h; subst h; exact hne hcls.symm
        exact ⟨Vert.bbar j, by simp [arcD, hjr], hcls⟩

private theorem exists_vert_of_class (k : Nat) (c : Nat) (hc : c < 2 * k - 1) :
    ∃ v : Vert k, vClass k v = c := by
  by_cases hc0 : c = 0
  · subst hc0; exact ⟨Vert.u0, rfl⟩
  · have hlt : (c - 1) / 2 < k - 1 := by omega
    let j : Fin (k - 1) := ⟨(c - 1) / 2, hlt⟩
    have hjval : j.val = (c - 1) / 2 := rfl
    by_cases hodd : c % 2 = 1
    · exact ⟨Vert.a j, by show 1 + 2 * j.val = c; omega⟩
    · exact ⟨Vert.b j, by show 2 + 2 * j.val = c; omega⟩

/-- `F_k` is a valid SRkD family of size `2k - 1` on `D_k` for every `k ≥ 2`. -/
theorem familyF_isSRkDFamily (k : Nat) (hk : 2 ≤ k) :
    IsSRkDFamily (D_k k) k (familyF k) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Pairwise distinctness
    unfold familyF
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (List.nodup_finRange (2 * k - 1))
    intro i j _ _ hij hfeq
    let m := 2 * k - 1
    let c := (k - 1 + m - i.val) % m
    have hc_lt : c < m := Nat.mod_lt _ (by omega)
    rcases exists_vert_of_class k c hc_lt with ⟨v, hv⟩
    have hval := congrFun hfeq v
    unfold fFunc at hval
    rw [hv] at hval
    have hi_lt : i.val < m := i.isLt
    have hj_lt : j.val < m := j.isLt
    have hi_mod : (c + i.val) % m = k - 1 := by
      have : (c + i.val) % m = (k - 1 + m - i.val + i.val) % m := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [this]
      have h1 : k - 1 + m - i.val + i.val = (k - 1) + m := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hj_mod : (c + j.val) % m ≠ k - 1 := by
      intro hjeq
      have h1 : (c + j.val) % m = (k - 1 + m - i.val + j.val) % m := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h1] at hjeq
      have hij_val : i.val = j.val := by
        let X := k - 1 + m - i.val + j.val
        change X % m = k - 1 at hjeq
        have hlt3 : X < 3 * m := by omega
        by_cases h1x : X < m
        · rw [Nat.mod_eq_of_lt h1x] at hjeq; omega
        · by_cases h2x : X < 2 * m
          · have hsub : X % m = X - m := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [hsub] at hjeq; omega
          · have hsub : X % m = X - m - m := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_sub_mod (by omega),
                Nat.mod_eq_of_lt (by omega)]
            rw [hsub] at hjeq; omega
      exact hij (Fin.ext hij_val)
    change baseVal k ((c + i.val) % m) = baseVal k ((c + j.val) % m) at hval
    rw [hi_mod] at hval
    unfold baseVal at hval
    have hlt1 : ¬(k - 1 < k - 1) := by omega
    simp only [hlt1, ↓reduceIte] at hval
    by_cases hc1 : (c + j.val) % m < k - 1
    · simp [hc1] at hval
    · by_cases hc2 : (c + j.val) % m = k - 1
      · exact hj_mod hc2
      · simp [hc1, hc2] at hval
  · -- Each f ∈ F_k is an SRkDF on D_k
    intro f hf
    unfold familyF at hf
    rw [List.mem_map] at hf
    rcases hf with ⟨i, _, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · intro v
      unfold fFunc baseVal
      split
      · exact Or.inl rfl
      · split
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
    · intro v
      rw [fFunc_closedInNeighbors_sum k hk i v]
      omega
    · intro u hu
      let m := 2 * k - 1
      let c := (2 * k - 2 + m - i.val) % m
      have hi_lt : i.val < m := i.isLt
      have hc_lt : c < m := Nat.mod_lt _ (by omega)
      have hc_mod : (c + i.val) % m = 2 * k - 2 := by
        have : (c + i.val) % m = (2 * k - 2 + m - i.val + i.val) % m := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [this]
        have h1 : 2 * k - 2 + m - i.val + i.val = (2 * k - 2) + m := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hbase2 : baseVal k ((c + i.val) % m) = 2 := by
        rw [hc_mod]; unfold baseVal
        have h1 : ¬(2 * k - 2 < k - 1) := by omega
        have h2 : ¬(2 * k - 2 = k - 1) := by omega
        simp [h1, h2]
      have hc_ne : c ≠ vClass k u := by
        intro heq
        rw [heq] at hbase2
        change baseVal k ((vClass k u + i.val) % m) = -1 at hu
        omega
      rcases exists_inNeighbor_of_class k u c hc_lt hc_ne with ⟨w, harc, hcw⟩
      refine ⟨w, harc, ?_⟩
      unfold fFunc
      rw [hcw]
      exact hbase2
  · -- Pointwise sum ≤ k
    intro v
    unfold familyF
    rw [List.map_map]
    have heq : (List.finRange (2 * k - 1)).map ((fun f => f v) ∘ fFunc k) =
        (List.finRange (2 * k - 1)).map (fun i => baseVal k ((i.val + vClass k v) % (2 * k - 1))) := by
      congr 1; funext i; simp only [Function.comp_def, fFunc, Nat.add_comm]
    rw [heq, intSum_finRange_eq_range (2 * k - 1) (fun c => baseVal k ((c + vClass k v) % (2 * k - 1))),
      intSum_range_shift_baseVal k hk (vClass k v)]
    omega

/-! ### SRkD family `G_k` of size `2k` on `(D_k)^c` -/

/-- The `i`-th function `g_i` in the SRkD family `G_k` on `(D_k)^c`. -/
def gFunc (k : Nat) (i : Fin (2 * k)) (v : Vert k) : Int :=
  match v with
  | Vert.u0 => if i.val < k then -1 else 2
  | Vert.w0 => if i.val < k then 2 else -1
  | Vert.abar _ => if i.val < k then 2 else -1
  | Vert.bbar _ => if i.val < k then -1 else 2
  | Vert.a j =>
    if i.val < k then (if i.val = j.val then 2 else -1)
    else (if i.val = k + j.val then -1 else 2)
  | Vert.b j =>
    if i.val < k then (if i.val = j.val then -1 else 2)
    else (if i.val = k + j.val then 2 else -1)

/-- The SRkD family `G_k` of size `2k` on `(D_k)^c`. -/
def familyG (k : Nat) : List (Vert k → Int) :=
  (List.finRange (2 * k)).map (gFunc k)

theorem familyG_length (k : Nat) : (familyG k).length = 2 * k := by
  simp [familyG]

private theorem gFunc_pair_u0_w0 (k : Nat) (i : Fin (2 * k)) :
    gFunc k i Vert.u0 + gFunc k i Vert.w0 = 1 := by
  dsimp only [gFunc]; by_cases h : i.val < k <;> simp [h]

private theorem gFunc_pair_a_b (k : Nat) (i : Fin (2 * k)) (j : Fin (k - 1)) :
    gFunc k i (Vert.a j) + gFunc k i (Vert.b j) = 1 := by
  dsimp only [gFunc]
  by_cases h1 : i.val < k
  · simp only [h1, ↓reduceIte]
    by_cases h2 : i.val = j.val <;> simp only [h2, ↓reduceIte] <;> omega
  · simp only [h1, ↓reduceIte]
    by_cases h2 : i.val = k + j.val <;> simp only [h2, ↓reduceIte] <;> omega

private theorem gFunc_pair_abar_bbar (k : Nat) (i : Fin (2 * k)) (j : Fin (k - 1)) :
    gFunc k i (Vert.abar j) + gFunc k i (Vert.bbar j) = 1 := by
  dsimp only [gFunc]; by_cases h : i.val < k <;> simp [h]

private theorem gFunc_pair_w0_bbar (k : Nat) (i : Fin (2 * k)) (r : Fin (k - 1)) :
    gFunc k i Vert.w0 + gFunc k i (Vert.bbar r) = 1 := by
  dsimp only [gFunc]; by_cases h : i.val < k <;> simp [h]

private theorem gFunc_pair_u0_abar (k : Nat) (i : Fin (2 * k)) (r : Fin (k - 1)) :
    gFunc k i Vert.u0 + gFunc k i (Vert.abar r) = 1 := by
  dsimp only [gFunc]; by_cases h : i.val < k <;> simp [h]

private theorem gFunc_total_sum (k : Nat) (hk : 2 ≤ k) (i : Fin (2 * k)) :
    intSum ((allVerts k).map (gFunc k i)) = (2 * k - 1 : Int) := by
  unfold allVerts
  simp only [List.map_append, intSum_append, List.map_cons, List.map_nil, intSum_cons, intSum_nil]
  have h1 : intSum ((List.finRange (k - 1)).map (fun j => gFunc k i (Vert.a j))) +
      intSum ((List.finRange (k - 1)).map (fun j => gFunc k i (Vert.b j))) = ((k - 1 : Nat) : Int) := by
    rw [← intSum_map_add]
    have hconst : (List.finRange (k - 1)).map (fun j => gFunc k i (Vert.a j) + gFunc k i (Vert.b j)) =
        (List.finRange (k - 1)).map (fun _ => (1 : Int)) := by
      congr 1; funext j; exact gFunc_pair_a_b k i j
    rw [hconst, intSum_map_const, List.length_finRange]; omega
  have h2 : intSum ((List.finRange (k - 1)).map (fun j => gFunc k i (Vert.abar j))) +
      intSum ((List.finRange (k - 1)).map (fun j => gFunc k i (Vert.bbar j))) = ((k - 1 : Nat) : Int) := by
    rw [← intSum_map_add]
    have hconst : (List.finRange (k - 1)).map (fun j => gFunc k i (Vert.abar j) + gFunc k i (Vert.bbar j)) =
        (List.finRange (k - 1)).map (fun _ => (1 : Int)) := by
      congr 1; funext j; exact gFunc_pair_abar_bbar k i j
    rw [hconst, intSum_map_const, List.length_finRange]; omega
  have h0 := gFunc_pair_u0_w0 k i
  simp only [List.map_map, Function.comp_def]
  omega

private theorem gFunc_inNeighbors_D_sum (k : Nat) (i : Fin (2 * k)) (v : Vert k) :
    intSum (((D_k k).inNeighbors v).map (gFunc k i)) = ((k - 1 : Nat) : Int) := by
  unfold SimpleDigraph.inNeighbors D_k allVerts
  simp only [List.filter_append, List.map_append, intSum_append, List.filter_map, List.map_map]
  have hab : intSum ((List.finRange (k - 1)).map (fun j => gFunc k i (Vert.a j))) +
      intSum ((List.finRange (k - 1)).map (fun j => gFunc k i (Vert.b j))) = ((k - 1 : Nat) : Int) := by
    rw [← intSum_map_add]
    have hc : (List.finRange (k - 1)).map (fun j => gFunc k i (Vert.a j) + gFunc k i (Vert.b j)) =
        (List.finRange (k - 1)).map (fun _ => (1 : Int)) := by
      congr 1; funext j; exact gFunc_pair_a_b k i j
    rw [hc, intSum_map_const, List.length_finRange]; omega
  have habbar : intSum ((List.finRange (k - 1)).map (fun j => gFunc k i (Vert.abar j))) +
      intSum ((List.finRange (k - 1)).map (fun j => gFunc k i (Vert.bbar j))) = ((k - 1 : Nat) : Int) := by
    rw [← intSum_map_add]
    have hc : (List.finRange (k - 1)).map (fun j => gFunc k i (Vert.abar j) + gFunc k i (Vert.bbar j)) =
        (List.finRange (k - 1)).map (fun _ => (1 : Int)) := by
      congr 1; funext j; exact gFunc_pair_abar_bbar k i j
    rw [hc, intSum_map_const, List.length_finRange]; omega
  cases v with
  | u0 =>
    simp only [arcD, List.filter_cons, List.filter_nil, Bool.false_eq_true, ↓reduceIte,
      List.map_nil, intSum_nil, Function.comp_def, filter_const_true, filter_const_false]
    omega
  | w0 =>
    simp only [arcD, List.filter_cons, List.filter_nil, Bool.false_eq_true, ↓reduceIte,
      List.map_nil, intSum_nil, Function.comp_def, filter_const_true, filter_const_false]
    omega
  | a r =>
    simp only [arcD, List.filter_cons, List.filter_nil, Bool.false_eq_true, ↓reduceIte,
      List.map_cons, List.map_nil, intSum_cons, intSum_nil, Function.comp_def, filter_const_false]
    have h1 := intSum_filter_ne_finRange r (fun j => gFunc k i (Vert.a j))
    have h2 := intSum_filter_ne_finRange r (fun j => gFunc k i (Vert.b j))
    have h3 := intSum_filter_eq_finRange r (fun j => gFunc k i (Vert.bbar j))
    have hpr := gFunc_pair_a_b k i r
    have hwb := gFunc_pair_w0_bbar k i r
    omega
  | abar r =>
    simp only [arcD, List.filter_cons, List.filter_nil, Bool.false_eq_true, ↓reduceIte,
      List.map_cons, List.map_nil, intSum_cons, intSum_nil, Function.comp_def, filter_const_true,
      filter_const_false]
    have h1 := intSum_filter_ne_finRange r (fun j => gFunc k i (Vert.abar j))
    have hwb := gFunc_pair_w0_bbar k i r
    have hpr := gFunc_pair_abar_bbar k i r
    omega
  | b r =>
    simp only [arcD, List.filter_cons, List.filter_nil, Bool.false_eq_true, ↓reduceIte,
      List.map_cons, List.map_nil, intSum_cons, intSum_nil, Function.comp_def, filter_const_false]
    have h1 := intSum_filter_ne_finRange r (fun j => gFunc k i (Vert.a j))
    have h2 := intSum_filter_ne_finRange r (fun j => gFunc k i (Vert.b j))
    have h3 := intSum_filter_eq_finRange r (fun j => gFunc k i (Vert.abar j))
    have hpr := gFunc_pair_a_b k i r
    have hua := gFunc_pair_u0_abar k i r
    omega
  | bbar r =>
    simp only [arcD, List.filter_cons, List.filter_nil, Bool.false_eq_true, ↓reduceIte,
      List.map_cons, List.map_nil, intSum_cons, intSum_nil, Function.comp_def, filter_const_true,
      filter_const_false]
    have h1 := intSum_filter_ne_finRange r (fun j => gFunc k i (Vert.bbar j))
    have hua := gFunc_pair_u0_abar k i r
    have hpr := gFunc_pair_abar_bbar k i r
    omega

private theorem gFunc_comp_closedInNeighbors_sum (k : Nat) (hk : 2 ≤ k)
    (i : Fin (2 * k)) (v : Vert k) :
    intSum (((D_k k).complement.closedInNeighbors v).map (gFunc k i)) = (k : Int) := by
  have h := (D_k k).complement_closedInNeighbors_sum v (gFunc k i)
  have ht := gFunc_total_sum k hk i
  have hi := gFunc_inNeighbors_D_sum k i v
  change intSum (((D_k k).complement.closedInNeighbors v).map (gFunc k i)) +
    intSum (((D_k k).inNeighbors v).map (gFunc k i)) = intSum ((allVerts k).map (gFunc k i)) at h
  omega

private theorem intSum_range_two_halves (k : Nat) (h : Nat → Int) :
    intSum ((List.range (2 * k)).map h) =
    intSum ((List.range k).map h) + intSum ((List.range k).map (fun x => h (k + x))) := by
  have h2k : 2 * k = k + k := by omega
  rw [h2k]
  have := intSum_range_split h 0 k k
  simpa using this

private theorem intSum_range_indicator (k j : Nat) (hj : j < k) (c1 c2 : Int) :
    intSum ((List.range k).map (fun x => if x = j then c1 else c2)) =
    c1 + ((k - 1 : Nat) : Int) * c2 := by
  have hsplit : ∀ l : List Nat, l.Nodup → j ∈ l →
      intSum (l.map (fun x => if x = j then c1 else c2)) = c1 + ((l.length - 1 : Nat) : Int) * c2 := by
    intro l hnd hmem
    induction l with
    | nil => cases hmem
    | cons x xs ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.mem_cons] at hmem
      by_cases hxj : x = j
      · subst hxj
        have hconst : xs.map (fun y => if y = x then c1 else c2) = xs.map (fun _ => c2) := by
          apply List.map_congr_left
          intro y hy
          have hne : y ≠ x := fun h => hnd.1 (h ▸ hy)
          simp [hne]
        simp only [List.map_cons, intSum_cons, ↓reduceIte, hconst, intSum_map_const,
          List.length_cons]
        have : xs.length + 1 - 1 = xs.length := by omega
        rw [this]
      · have hj' : j ∈ xs := hmem.resolve_left (Ne.symm hxj)
        have hpos : 1 ≤ xs.length := by
          cases xs with
          | nil => cases hj'
          | cons _ _ => simp
        simp only [List.map_cons, intSum_cons, hxj, ↓reduceIte, ih hnd.2 hj', List.length_cons]
        have hcast : ((xs.length + 1 - 1 : Nat) : Int) = ((xs.length - 1 : Nat) : Int) + 1 := by omega
        rw [hcast, Int.add_mul, Int.one_mul]
        omega
  have := hsplit (List.range k) List.nodup_range (List.mem_range.mpr hj)
  rwa [List.length_range] at this

private theorem gFunc_pointwise_sum (k : Nat) (hk : 2 ≤ k) (v : Vert k) :
    intSum ((familyG k).map (fun g => g v)) = (k : Int) := by
  unfold familyG
  rw [List.map_map]
  have hconst_sum : ∀ (c : Int), intSum ((List.range k).map (fun _ => c)) = (k : Int) * c := by
    intro c; rw [intSum_map_const, List.length_range]
  cases v with
  | u0 =>
    rw [show intSum ((List.finRange (2 * k)).map ((fun g => g Vert.u0) ∘ gFunc k)) = intSum ((List.range (2 * k)).map (fun x => if x < k then (-1 : Int) else 2)) from intSum_finRange_eq_range (2 * k) (fun x => if x < k then (-1 : Int) else 2), intSum_range_two_halves]
    have h1 : intSum ((List.range k).map (fun x => if x < k then (-1 : Int) else 2)) = (k : Int) * (-1) := by
      rw [← hconst_sum (-1)]; apply intSum_map_eq; intro x hx; rw [List.mem_range] at hx; simp [hx]
    have h2 : intSum ((List.range k).map (fun x => if k + x < k then (-1 : Int) else 2)) = (k : Int) * 2 := by
      rw [← hconst_sum 2]; apply intSum_map_eq; intro x _; have hnk : ¬(k + x < k) := by omega
      simp only [hnk, ↓reduceIte]
    rw [h1, h2]; omega
  | w0 =>
    rw [show intSum ((List.finRange (2 * k)).map ((fun g => g Vert.w0) ∘ gFunc k)) = intSum ((List.range (2 * k)).map (fun x => if x < k then (2 : Int) else -1)) from intSum_finRange_eq_range (2 * k) (fun x => if x < k then (2 : Int) else -1), intSum_range_two_halves]
    have h1 : intSum ((List.range k).map (fun x => if x < k then (2 : Int) else -1)) = (k : Int) * 2 := by
      rw [← hconst_sum 2]; apply intSum_map_eq; intro x hx; rw [List.mem_range] at hx; simp [hx]
    have h2 : intSum ((List.range k).map (fun x => if k + x < k then (2 : Int) else -1)) = (k : Int) * (-1) := by
      rw [← hconst_sum (-1)]; apply intSum_map_eq; intro x _; have hnk : ¬(k + x < k) := by omega
      simp only [hnk, ↓reduceIte]
    rw [h1, h2]; omega
  | abar j =>
    rw [show intSum ((List.finRange (2 * k)).map ((fun g => g (Vert.abar j)) ∘ gFunc k)) = intSum ((List.range (2 * k)).map (fun x => if x < k then (2 : Int) else -1)) from intSum_finRange_eq_range (2 * k) (fun x => if x < k then (2 : Int) else -1), intSum_range_two_halves]
    have h1 : intSum ((List.range k).map (fun x => if x < k then (2 : Int) else -1)) = (k : Int) * 2 := by
      rw [← hconst_sum 2]; apply intSum_map_eq; intro x hx; rw [List.mem_range] at hx; simp [hx]
    have h2 : intSum ((List.range k).map (fun x => if k + x < k then (2 : Int) else -1)) = (k : Int) * (-1) := by
      rw [← hconst_sum (-1)]; apply intSum_map_eq; intro x _; have hnk : ¬(k + x < k) := by omega
      simp only [hnk, ↓reduceIte]
    rw [h1, h2]; omega
  | bbar j =>
    rw [show intSum ((List.finRange (2 * k)).map ((fun g => g (Vert.bbar j)) ∘ gFunc k)) = intSum ((List.range (2 * k)).map (fun x => if x < k then (-1 : Int) else 2)) from intSum_finRange_eq_range (2 * k) (fun x => if x < k then (-1 : Int) else 2), intSum_range_two_halves]
    have h1 : intSum ((List.range k).map (fun x => if x < k then (-1 : Int) else 2)) = (k : Int) * (-1) := by
      rw [← hconst_sum (-1)]; apply intSum_map_eq; intro x hx; rw [List.mem_range] at hx; simp [hx]
    have h2 : intSum ((List.range k).map (fun x => if k + x < k then (-1 : Int) else 2)) = (k : Int) * 2 := by
      rw [← hconst_sum 2]; apply intSum_map_eq; intro x _; have hnk : ¬(k + x < k) := by omega
      simp only [hnk, ↓reduceIte]
    rw [h1, h2]; omega
  | a j =>
    rw [show intSum ((List.finRange (2 * k)).map ((fun g => g (Vert.a j)) ∘ gFunc k)) = intSum ((List.range (2 * k)).map (fun x => if x < k then (if x = j.val then (2 : Int) else -1) else (if x = k + j.val then -1 else 2))) from intSum_finRange_eq_range (2 * k) (fun x => if x < k then (if x = j.val then (2 : Int) else -1) else (if x = k + j.val then -1 else 2)), intSum_range_two_halves]
    have h1 : intSum ((List.range k).map (fun x =>
        if x < k then (if x = j.val then (2 : Int) else -1)
        else (if x = k + j.val then -1 else 2))) = 2 + ((k - 1 : Nat) : Int) * (-1) := by
      rw [← intSum_range_indicator k j.val (by omega) 2 (-1)]
      apply intSum_map_eq; intro x hx; rw [List.mem_range] at hx; simp [hx]
    have h2 : intSum ((List.range k).map (fun x =>
        if k + x < k then (if k + x = j.val then (2 : Int) else -1)
        else (if k + x = k + j.val then -1 else 2))) = -1 + ((k - 1 : Nat) : Int) * 2 := by
      rw [← intSum_range_indicator k j.val (by omega) (-1) 2]
      apply intSum_map_eq; intro x _
      have hnk : ¬(k + x < k) := by omega
      simp [hnk]
    rw [h1, h2]; omega
  | b j =>
    rw [show intSum ((List.finRange (2 * k)).map ((fun g => g (Vert.b j)) ∘ gFunc k)) = intSum ((List.range (2 * k)).map (fun x => if x < k then (if x = j.val then (-1 : Int) else 2) else (if x = k + j.val then 2 else -1))) from intSum_finRange_eq_range (2 * k) (fun x => if x < k then (if x = j.val then (-1 : Int) else 2) else (if x = k + j.val then 2 else -1)), intSum_range_two_halves]
    have h1 : intSum ((List.range k).map (fun x =>
        if x < k then (if x = j.val then (-1 : Int) else 2)
        else (if x = k + j.val then 2 else -1))) = -1 + ((k - 1 : Nat) : Int) * 2 := by
      rw [← intSum_range_indicator k j.val (by omega) (-1) 2]
      apply intSum_map_eq; intro x hx; rw [List.mem_range] at hx; simp [hx]
    have h2 : intSum ((List.range k).map (fun x =>
        if k + x < k then (if k + x = j.val then (-1 : Int) else 2)
        else (if k + x = k + j.val then 2 else -1))) = 2 + ((k - 1 : Nat) : Int) * (-1) := by
      rw [← intSum_range_indicator k j.val (by omega) 2 (-1)]
      apply intSum_map_eq; intro x _
      have hnk : ¬(k + x < k) := by omega
      simp [hnk]
    rw [h1, h2]; omega

private theorem gFunc_values (k : Nat) (i : Fin (2 * k)) (v : Vert k) :
    gFunc k i v = -1 ∨ gFunc k i v = 2 := by
  cases v with
  | u0 => dsimp only [gFunc]; by_cases h : i.val < k <;> simp [h]
  | w0 => dsimp only [gFunc]; by_cases h : i.val < k <;> simp [h]
  | abar _ => dsimp only [gFunc]; by_cases h : i.val < k <;> simp [h]
  | bbar _ => dsimp only [gFunc]; by_cases h : i.val < k <;> simp [h]
  | a j =>
    dsimp only [gFunc]
    by_cases h1 : i.val < k
    · simp only [h1, ↓reduceIte]
      by_cases h2 : i.val = j.val <;> simp only [h2, ↓reduceIte] <;> decide
    · simp only [h1, ↓reduceIte]
      by_cases h2 : i.val = k + j.val <;> simp only [h2, ↓reduceIte] <;> decide
  | b j =>
    dsimp only [gFunc]
    by_cases h1 : i.val < k
    · simp only [h1, ↓reduceIte]
      by_cases h2 : i.val = j.val <;> simp only [h2, ↓reduceIte] <;> decide
    · simp only [h1, ↓reduceIte]
      by_cases h2 : i.val = k + j.val <;> simp only [h2, ↓reduceIte] <;> decide

/-- `G_k` is a valid SRkD family of size `2k` on `(D_k)^c` for every `k ≥ 2`. -/
theorem familyG_isSRkDFamily (k : Nat) (hk : 2 ≤ k) :
    IsSRkDFamily (D_k k).complement k (familyG k) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Pairwise distinctness
    unfold familyG
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (List.nodup_finRange (2 * k))
    intro i j _ _ hij hgeq
    have hu0 := congrFun hgeq Vert.u0
    unfold gFunc at hu0
    by_cases hi : i.val < k <;> by_cases hj : j.val < k
    · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      by_cases hlt : i.val < j.val
      · let r : Fin (k - 1) := ⟨i.val, by omega⟩
        have ha := congrFun hgeq (Vert.a r)
        unfold gFunc at ha
        simp only [hi, hj, ↓reduceIte, r] at ha
        have hji : ¬(j.val = i.val) := by omega
        simp [hji] at ha
      · let r : Fin (k - 1) := ⟨j.val, by omega⟩
        have ha := congrFun hgeq (Vert.a r)
        unfold gFunc at ha
        simp only [hi, hj, ↓reduceIte, r] at ha
        have hij' : ¬(i.val = j.val) := by omega
        simp [hij'] at ha
    · simp [hi, hj] at hu0
    · simp [hi, hj] at hu0
    · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      have hi_lt : i.val < 2 * k := i.isLt
      have hj_lt : j.val < 2 * k := j.isLt
      by_cases hlt : i.val < j.val
      · let r : Fin (k - 1) := ⟨i.val - k, by omega⟩
        have ha := congrFun hgeq (Vert.a r)
        unfold gFunc at ha
        simp only [hi, hj, ↓reduceIte, r] at ha
        have hi_eq : i.val = k + (i.val - k) := by omega
        have hj_ne : ¬(j.val = k + (i.val - k)) := by omega
        rw [ite_eq_left_iff.mpr (fun h => absurd hi_eq h), ite_eq_right_iff.mpr (fun h => absurd h hj_ne)] at ha
        omega
      · let r : Fin (k - 1) := ⟨j.val - k, by omega⟩
        have ha := congrFun hgeq (Vert.a r)
        unfold gFunc at ha
        simp only [hi, hj, ↓reduceIte, r] at ha
        have hj_eq : j.val = k + (j.val - k) := by omega
        have hi_ne : ¬(i.val = k + (j.val - k)) := by omega
        rw [ite_eq_right_iff.mpr (fun h => absurd h hi_ne), ite_eq_left_iff.mpr (fun h => absurd hj_eq h)] at ha
        omega
  · -- Each g ∈ G_k is an SRkDF on (D_k)^c
    intro g hg
    unfold familyG at hg
    rw [List.mem_map] at hg
    rcases hg with ⟨i, _, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · intro v
      rcases gFunc_values k i v with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · intro v
      rw [gFunc_comp_closedInNeighbors_sum k hk i v]
      omega
    · intro u hu
      apply Classical.byContradiction
      intro hno
      have hall_neg : ∀ w ∈ (D_k k).complement.closedInNeighbors u, gFunc k i w ≤ 0 := by
        intro w hw
        rcases gFunc_values k i w with hneg | hpos
        · omega
        · exfalso
          unfold SimpleDigraph.closedInNeighbors at hw
          rw [List.mem_filter] at hw
          have hcond := hw.2
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hcond
          rcases hcond with rfl | harc
          · omega
          · exact hno ⟨w, harc, hpos⟩
      have hle : intSum (((D_k k).complement.closedInNeighbors u).map (gFunc k i)) ≤ 0 := by
        have h0 := intSum_map_le ((D_k k).complement.closedInNeighbors u) (gFunc k i) (fun _ => 0) hall_neg
        rw [intSum_map_const] at h0
        omega
      rw [gFunc_comp_closedInNeighbors_sum k hk i u] at hle
      omega
  · -- Pointwise sum ≤ k
    intro v
    rw [gFunc_pointwise_sum k hk v]
    omega

/-! ### Exact signed Roman k-domatic numbers & Universal Disproof of Conjecture 3.6 -/

/-- Exact signed Roman `k`-domatic number of `D_k`: `d_{sR}^k(D_k) = 2k - 1`. -/
theorem dk_domatic_exact (k : Nat) (hk : 2 ≤ k) :
    HasDomaticExact (D_k k) k (2 * k - 1) := by
  refine ⟨⟨familyF k, familyF_length k, familyF_isSRkDFamily k hk⟩, ?_⟩
  intro fs hfam
  have h := domatic_le_inDeg_succ (D_k k) (by omega) Vert.u0 fs hfam
  have hdeg := (D_k_isRegular k hk Vert.u0).1
  omega

/-- Exact signed Roman `k`-domatic number of `(D_k)^c`: `d_{sR}^k((D_k)^c) = 2k`. -/
theorem dk_comp_domatic_exact (k : Nat) (hk : 2 ≤ k) :
    HasDomaticExact (D_k k).complement k (2 * k) := by
  refine ⟨⟨familyG k, familyG_length k, familyG_isSRkDFamily k hk⟩, ?_⟩
  intro gs hgam
  have h := domatic_le_inDeg_succ (D_k k).complement (by omega) Vert.u0 gs hgam
  have hdeg := (D_k_comp_isRegular k hk Vert.u0).1
  omega

/-- **Main Theorem (Complete Universal Disproof of Volkmann 2016, Conjecture 3.6):**
    For every integer `k ≥ 2`, there exists a `(2k - 2)`-regular simple digraph `D_k`
    of order `n = 4k - 2` whose complement is `(2k - 1)`-regular (so `δ, δ̄ ≥ k - 1`),
    satisfying `d_{sR}^k(D_k) = 2k - 1`, `d_{sR}^k(D_k^c) = 2k`, and hence
    `d_{sR}^k(D_k) + d_{sR}^k(D_k^c) = 4k - 1 = n + 1 > n`. -/
theorem volkmann_conjecture_3_6_disproof (k : Nat) (hk : 2 ≤ k) :
    ∃ (D : SimpleDigraph (Vert k)) (δ δbar : Nat),
      D.order = 4 * k - 2 ∧
      D.IsRegular δ ∧
      D.complement.IsRegular δbar ∧
      k - 1 ≤ δ ∧
      k - 1 ≤ δbar ∧
      HasDomaticExact D k (2 * k - 1) ∧
      HasDomaticExact D.complement k (2 * k) ∧
      (2 * k - 1) + (2 * k) = D.order + 1 := by
  refine ⟨D_k k, 2 * k - 2, 2 * k - 1,
    D_k_order k (by omega),
    D_k_isRegular k hk,
    D_k_comp_isRegular k hk,
    by omega,
    by omega,
    dk_domatic_exact k hk,
    dk_comp_domatic_exact k hk,
    ?_⟩
  rw [D_k_order k (by omega)]
  omega

/-! ### Strict Minimality of Order `n = 6` for `k = 2` -/

/-- For `k = 2`, no regular digraph of order `n < 6` with `δ, δ̄ ≥ 1` can violate
    `d_{sR}^2(D) + d_{sR}^2(D̄) ≤ n`; hence `D_2` (`n = 6`) has the strict minimum order. -/
theorem k2_no_counterexample_below_six {V : Type} [DecidableEq V]
    (D : SimpleDigraph V) {δ δbar : Nat}
    (v0 : V)
    (hreg : D.IsRegular δ) (hregbar : D.complement.IsRegular δbar)
    (hδ : 1 ≤ δ) (hδbar : 1 ≤ δbar) (hn : D.order < 6)
    (fs gs : List (V → Int))
    (hfam : IsSRkDFamily D 2 fs) (hgam : IsSRkDFamily D.complement 2 gs) :
    fs.length + gs.length ≤ D.order := by
  have h1 := domatic_le_inDeg_succ D (by omega) v0 fs hfam
  have h2 := domatic_le_inDeg_succ D.complement (by omega) v0 gs hgam
  have hdeg1 := (hreg v0).1
  have hdeg2 := (hregbar v0).1
  have hsum := D.complement_inDeg_add v0
  by_cases hle : fs.length + gs.length ≤ D.order
  · exact hle
  · exfalso
    have hf_eq : fs.length = δ + 1 := by omega
    have hg_eq : gs.length = δbar + 1 := by omega
    have hdiv1 : (δ + 1) ∣ 2 * D.order := tight_family_divisibility D hreg fs hfam hf_eq
    have hdiv2 : (δbar + 1) ∣ 2 * D.order :=
      tight_family_divisibility D.complement hregbar gs hgam hg_eq
    have hn3 : D.order = 3 ∧ δ = 1 ∧ δbar = 1 := by
      rcases hdiv1 with ⟨q1, hq1⟩
      rcases hdiv2 with ⟨q2, hq2⟩
      have hcases : (D.order = 3 ∧ δ = 1 ∧ δbar = 1) ∨
          (D.order = 4 ∧ δ = 1 ∧ δbar = 2) ∨
          (D.order = 4 ∧ δ = 2 ∧ δbar = 1) ∨
          (D.order = 5 ∧ δ = 1 ∧ δbar = 3) ∨
          (D.order = 5 ∧ δ = 2 ∧ δbar = 2) ∨
          (D.order = 5 ∧ δ = 3 ∧ δbar = 1) := by omega
      rcases hcases with h | ⟨hA, hB, hC⟩ | ⟨hA, hB, hC⟩ | ⟨hA, hB, hC⟩ | ⟨hA, hB, hC⟩ | ⟨hA, hB, hC⟩
      · exact h
      · rw [hA, hB] at hq1; rw [hA, hC] at hq2; omega
      · rw [hA, hB] at hq1; rw [hA, hC] at hq2; omega
      · rw [hA, hB] at hq1; rw [hA, hC] at hq2; omega
      · rw [hA, hB] at hq1; rw [hA, hC] at hq2; omega
      · rw [hA, hB] at hq1; rw [hA, hC] at hq2; omega
    rcases hn3 with ⟨_, hδ1, _⟩
    subst hδ1
    have hge1 : ∀ f ∈ fs, ∀ v : V, 1 ≤ f v := by
      intro f hf v
      have hsr := hfam.2.1 f hf
      have hsum_v := hsr.2.1 v
      rw [D.closedInNeighbors_sum v f] at hsum_v
      have hlen1 : (D.inNeighbors v).length = 1 := (hreg v).1
      cases hnb : D.inNeighbors v with
      | nil => rw [hnb] at hlen1; simp at hlen1
      | cons u rest =>
        rw [hnb] at hlen1 hsum_v
        have hnil : rest = [] := by
          cases rest with
          | nil => rfl
          | cons _ _ => simp at hlen1
        subst hnil
        simp only [List.map_cons, List.map_nil, intSum_cons, intSum_nil] at hsum_v
        have hu_val := hsr.1 u
        have hv_val := hsr.1 v
        omega
    cases hfs : fs with
    | nil => rw [hfs] at hf_eq; simp at hf_eq
    | cons f1 t1 =>
      cases t1 with
      | nil => rw [hfs] at hf_eq; simp at hf_eq
      | cons f2 t2 =>
        cases t2 with
        | cons _ _ => rw [hfs] at hf_eq; simp at hf_eq
        | nil =>
          have hpw := hfam.1
          rw [hfs, List.pairwise_cons] at hpw
          have hne : f1 ≠ f2 := hpw.1 f2 (by simp)
          apply hne
          funext v
          have hv1 := hge1 f1 (by rw [hfs]; simp) v
          have hv2 := hge1 f2 (by rw [hfs]; simp) v
          have hvsum := hfam.2.2 v
          rw [hfs] at hvsum
          simp only [List.map_cons, List.map_nil, intSum_cons, intSum_nil] at hvsum
          omega

end VolkmannSRkDomatic
