/-
  CirculantECD/Basic.lean


  Core definitions and foundational lemmas for even cycle decompositions (ecds)
  of 4-regular circulant graphs C_n(a, b) (Diko & Mazák, arXiv:2611.41240v1):
    - Proposition 2 local characterization (`IsKEcdColoring4`)
    - Support size of a colour class (`SupportCount4`, `HasSmallSupport3Ecd4`)
    - Proposition 4 odd-order lower bound (`no_2ecd_of_odd`)
    - Automorphism pullback lemmas (`swap_steps`, `pullback_mul`, `pullback_mul_neg_b`)
    - Pure Lean 4 extended Euclidean algorithm & modular inverse (`exists_modInv`)
-/


namespace CirculantECD


/-- Count occurrences of `val` in a list of natural numbers. -/
def countVal (val : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (if x == val then 1 else 0) + countVal val xs


theorem countVal_cons (val x : Nat) (xs : List Nat) :
    countVal val (x :: xs) = (if x == val then 1 else 0) + countVal val xs := rfl


/-- The 4 incident edge colours at vertex `v` in C_n(a, b):
    step-a forward, step-a backward, step-b forward, step-b backward. -/
def inc4 (n a b : Nat) (colA colB : Nat → Nat) (v : Nat) : List Nat :=
  [colA v, colA ((v + n - a) % n), colB v, colB ((v + n - b) % n)]


/-- Proposition 2 local condition at vertex `v` for colour class `cl`:
    either 0 incident edges of class `cl`, or 1 of colour `2*cl` and 1 of `2*cl + 1`. -/
def ClassOkAt (inc : List Nat) (cl : Nat) : Prop :=
  (countVal (2 * cl) inc = 0 ∧ countVal (2 * cl + 1) inc = 0) ∨
  (countVal (2 * cl) inc = 1 ∧ countVal (2 * cl + 1) inc = 1)


/-- A valid k-ecd colouring of C_n(a, b) (Proposition 2 of Diko & Mazák). -/
def IsKEcdColoring4 (n a b k : Nat) (colA colB : Nat → Nat) : Prop :=
  (∀ u, u < n → colA u < 2 * k ∧ colB u < 2 * k) ∧
  (∀ v, v < n → ∀ cl, cl < k → ClassOkAt (inc4 n a b colA colB v) cl)


/-- Existence of a k-ecd colouring of C_n(a, b). -/
def HasKEcd4 (n a b k : Nat) : Prop :=
  ∃ colA colB, IsKEcdColoring4 n a b k colA colB


/-- Boolean indicator: is vertex `v` incident to any edge of class `cl`? -/
def inSupport4 (n a b : Nat) (colA colB : Nat → Nat) (cl v : Nat) : Bool :=
  (countVal (2 * cl) (inc4 n a b colA colB v) > 0) ||
  (countVal (2 * cl + 1) (inc4 n a b colA colB v) > 0)


/-- Sum of `f i` for `i = 0, 1, ..., m - 1`. -/
def sumRange (m : Nat) (f : Nat → Nat) : Nat :=
  match m with
  | 0 => 0
  | k + 1 => sumRange k f + f k


/-- Number of vertices in `{0, ..., n - 1}` in the support of colour class `cl`. -/
def SupportCount4 (n a b : Nat) (colA colB : Nat → Nat) (cl : Nat) : Nat :=
  sumRange n (fun v => if inSupport4 n a b colA colB cl v then 1 else 0)


/-- Existence of a 3-ecd colouring of C_n(a, b) having a colour class of support ≤ bound. -/
def HasSmallSupport3Ecd4 (n a b bound : Nat) : Prop :=
  ∃ colA colB, IsKEcdColoring4 n a b 3 colA colB ∧
    ∃ cl, cl < 3 ∧ SupportCount4 n a b colA colB cl ≤ bound


theorem hasSmallSupport3Ecd4_implies_has3Ecd {n a b bound : Nat}
    (h : HasSmallSupport3Ecd4 n a b bound) : HasKEcd4 n a b 3 := by
  rcases h with ⟨colA, colB, hcol, _⟩
  exact ⟨colA, colB, hcol⟩


/-! ### Sum helpers and bijection invariance -/


theorem sumRange_congr {m : Nat} {f g : Nat → Nat} (h : ∀ i, i < m → f i = g i) :
    sumRange m f = sumRange m g := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]


theorem sumRange_add (m : Nat) (f g : Nat → Nat) :
    sumRange m (fun i => f i + g i) = sumRange m f + sumRange m g := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    rw [ih]
    omega


theorem sumRange_const (m c : Nat) : sumRange m (fun _ => c) = m * c := by
  induction m with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange, ih, Nat.succ_mul]


theorem sumRange_le {m : Nat} {f g : Nat → Nat} (h : ∀ i, i < m → f i ≤ g i) :
    sumRange m f ≤ sumRange m g := by
  induction m with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [sumRange]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h k (by omega))


/-- Splitting `sumRange n f` at `s ≤ n`. -/
theorem sumRange_split (n s : Nat) (hs : s ≤ n) (f : Nat → Nat) :
    sumRange n f = sumRange s f + sumRange (n - s) (fun i => f (s + i)) := by
  induction n with
  | zero =>
    have : s = 0 := by omega
    subst this; rfl
  | succ k ih =>
    by_cases hsk : s ≤ k
    · have h1 : k + 1 - s = (k - s) + 1 := by omega
      rw [h1]
      simp only [sumRange]
      rw [ih hsk]
      have h2 : s + (k - s) = k := by omega
      rw [h2]
      omega
    · have : s = k + 1 := by omega
      subst this
      simp [sumRange]


/-- Cyclic shift invariance of `sumRange n`: shifting index by `s < n` preserves sum. -/
theorem sumRange_shift (n s : Nat) (hs : s < n) (f : Nat → Nat) :
    sumRange n (fun v => f ((v + s) % n)) = sumRange n f := by
  have h1 := sumRange_split n (n - s) (by omega) (fun v => f ((v + s) % n))
  have h2 := sumRange_split n s (by omega) f
  rw [h1, h2]
  have hA : sumRange (n - s) (fun v => f ((v + s) % n)) =
      sumRange (n - s) (fun i => f (s + i)) := by
    apply sumRange_congr
    intro i hi
    have : (i + s) % n = s + i := by
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    rw [this]
  have hB : sumRange (n - (n - s)) (fun i => f (((n - s) + i + s) % n)) =
      sumRange s f := by
    have heq : n - (n - s) = s := by omega
    rw [heq]
    apply sumRange_congr
    intro i hi
    have : ((n - s) + i + s) % n = i := by
      have h3 : (n - s) + i + s = n + i := by omega
      rw [h3, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [this]
  rw [hA, hB]
  omega


/-! ### Proposition 4: Lower bound `¬ HasKEcd4 n a b 2` for odd `n` -/


private theorem countVal_4_sum_bound (x0 x1 x2 x3 : Nat)
    (h0 : x0 < 4) (h1 : x1 < 4) (h2 : x2 < 4) (h3 : x3 < 4) :
    countVal 0 [x0, x1, x2, x3] + countVal 1 [x0, x1, x2, x3] +
    countVal 2 [x0, x1, x2, x3] + countVal 3 [x0, x1, x2, x3] = 4 := by
  simp only [countVal]
  have f : ∀ x, x < 4 →
      (if x == 0 then 1 else 0) + (if x == 1 then 1 else 0) +
      (if x == 2 then 1 else 0) + (if x == 3 then 1 else 0) = 1 := by
    intro x hx
    match x with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | _ + 4 => omega
  have f0 := f x0 h0
  have f1 := f x1 h1
  have f2 := f x2 h2
  have f3 := f x3 h3
  omega


/-- Proposition 4 (Diko & Mazák): No 4-regular circulant C_n(a, b) of odd order `n`
    admits a 2-ecd colouring. -/
theorem no_2ecd_of_odd {n a b : Nat} (hodd : n % 2 = 1) (ha : a < n) (hb : b < n) :
    ¬ HasKEcd4 n a b 2 := by
  rintro ⟨colA, colB, hrange, hok⟩
  have hc0 : ∀ v, v < n → countVal 0 (inc4 n a b colA colB v) = 1 := by
    intro v hv
    have h0 := hok v hv 0 (by omega)
    have h1 := hok v hv 1 (by omega)
    have hr1 := (hrange v hv).1
    have hr2 := (hrange ((v + n - a) % n) (Nat.mod_lt _ (by omega))).1
    have hr3 := (hrange v hv).2
    have hr4 := (hrange ((v + n - b) % n) (Nat.mod_lt _ (by omega))).2
    have hsum := countVal_4_sum_bound
      (colA v) (colA ((v + n - a) % n)) (colB v) (colB ((v + n - b) % n))
      hr1 hr2 hr3 hr4
    unfold ClassOkAt inc4 at h0 h1
    change (countVal 0 [colA v, colA ((v + n - a) % n), colB v, colB ((v + n - b) % n)] = 0 ∧
            countVal 1 [colA v, colA ((v + n - a) % n), colB v, colB ((v + n - b) % n)] = 0) ∨
           (countVal 0 [colA v, colA ((v + n - a) % n), colB v, colB ((v + n - b) % n)] = 1 ∧
            countVal 1 [colA v, colA ((v + n - a) % n), colB v, colB ((v + n - b) % n)] = 1) at h0
    change (countVal 2 [colA v, colA ((v + n - a) % n), colB v, colB ((v + n - b) % n)] = 0 ∧
            countVal 3 [colA v, colA ((v + n - a) % n), colB v, colB ((v + n - b) % n)] = 0) ∨
           (countVal 2 [colA v, colA ((v + n - a) % n), colB v, colB ((v + n - b) % n)] = 1 ∧
            countVal 3 [colA v, colA ((v + n - a) % n), colB v, colB ((v + n - b) % n)] = 1) at h1
    unfold inc4
    omega
  have htotal : sumRange n (fun v => countVal 0 (inc4 n a b colA colB v)) = n := by
    rw [sumRange_congr (fun v hv => hc0 v hv), sumRange_const]
    omega
  have hdecomp : sumRange n (fun v => countVal 0 (inc4 n a b colA colB v)) =
      sumRange n (fun v => if colA v == 0 then 1 else 0) +
      sumRange n (fun v => if colA ((v + n - a) % n) == 0 then 1 else 0) +
      sumRange n (fun v => if colB v == 0 then 1 else 0) +
      sumRange n (fun v => if colB ((v + n - b) % n) == 0 then 1 else 0) := by
    have hstep : ∀ v, countVal 0 (inc4 n a b colA colB v) =
        ((if colA v == 0 then 1 else 0) +
         (if colA ((v + n - a) % n) == 0 then 1 else 0)) +
        ((if colB v == 0 then 1 else 0) +
         (if colB ((v + n - b) % n) == 0 then 1 else 0)) := by
      intro v; simp only [inc4, countVal]; omega
    calc sumRange n (fun v => countVal 0 (inc4 n a b colA colB v))
        = sumRange n (fun v =>
            ((if colA v == 0 then 1 else 0) +
             (if colA ((v + n - a) % n) == 0 then 1 else 0)) +
            ((if colB v == 0 then 1 else 0) +
             (if colB ((v + n - b) % n) == 0 then 1 else 0))) :=
          sumRange_congr (fun v _ => hstep v)
      _ = _ := by
          rw [sumRange_add, sumRange_add, sumRange_add]
          omega
  have hshiftA : sumRange n (fun v => if colA ((v + n - a) % n) == 0 then 1 else 0) =
      sumRange n (fun v => if colA v == 0 then 1 else 0) := by
    by_cases ha0 : a = 0
    · subst ha0
      apply sumRange_congr
      intro v hv
      have : (v + n - 0) % n = v := by
        simp [Nat.add_mod_right, Nat.mod_eq_of_lt hv]
      rw [this]
    · have hlt : n - a < n := by omega
      have := sumRange_shift n (n - a) hlt (fun u => if colA u == 0 then 1 else 0)
      rw [← this]
      apply sumRange_congr
      intro v _
      have : v + n - a = v + (n - a) := by omega
      rw [this]
  have hshiftB : sumRange n (fun v => if colB ((v + n - b) % n) == 0 then 1 else 0) =
      sumRange n (fun v => if colB v == 0 then 1 else 0) := by
    by_cases hb0 : b = 0
    · subst hb0
      apply sumRange_congr
      intro v hv
      have : (v + n - 0) % n = v := by
        simp [Nat.add_mod_right, Nat.mod_eq_of_lt hv]
      rw [this]
    · have hlt : n - b < n := by omega
      have := sumRange_shift n (n - b) hlt (fun u => if colB u == 0 then 1 else 0)
      rw [← this]
      apply sumRange_congr
      intro v _
      have : v + n - b = v + (n - b) := by omega
      rw [this]
  rw [hshiftA, hshiftB] at hdecomp
  omega


/-! ### Permutation invariance of `countVal` on 4-element lists -/


theorem countVal_perm4_swapAB (val x0 x1 y0 y1 : Nat) :
    countVal val [y0, y1, x0, x1] = countVal val [x0, x1, y0, y1] := by
  simp only [countVal]; omega


theorem countVal_perm4_swapB (val x0 x1 y0 y1 : Nat) :
    countVal val [x0, x1, y1, y0] = countVal val [x0, x1, y0, y1] := by
  simp only [countVal]; omega


/-! ### Bijection invariance of `sumRange` -/


private def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs


private theorem sumRange_eq_sumList_range (n : Nat) (f : Nat → Nat) :
    sumRange n f = sumList ((List.range n).map f) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange, List.range_succ, List.map_append, List.map_singleton]
    have happ : ∀ l1 l2, sumList (l1 ++ l2) = sumList l1 + sumList l2 := by
      intro l1 l2; induction l1 with
      | nil => simp [sumList]
      | cons a t iht => simp only [List.cons_append, sumList, iht]; omega
    rw [happ, ih]
    simp [sumList]


private theorem sumList_erase_add (l : List Nat) (x : Nat) (hx : x ∈ l) (f : Nat → Nat) :
    sumList ((l.erase x).map f) + f x = sumList (l.map f) := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    by_cases hax : a = x
    · subst hax
      simp only [List.erase_cons_head, List.map_cons, sumList]
      omega
    · have hneq : ¬ (a == x) = true := by simp [hax]
      have hxt : x ∈ t := by
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact absurd rfl hax
        · exact hmem
      rw [List.erase_cons_tail hneq]
      simp only [List.map_cons, sumList]
      have := ih hxt
      omega


private theorem mem_erase_of_ne {l : List Nat} {x y : Nat} (hy : y ∈ l) (hne : y ≠ x) :
    y ∈ l.erase x := by
  induction l with
  | nil => simp at hy
  | cons a t ih =>
    by_cases hax : a = x
    · subst hax
      simp only [List.erase_cons_head]
      rcases List.mem_cons.mp hy with rfl | hmem
      · exact absurd rfl hne
      · exact hmem
    · have hneq : ¬ (a == x) = true := by simp [hax]
      rw [List.erase_cons_tail hneq]
      rcases List.mem_cons.mp hy with rfl | hmem
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hmem)


private theorem nodup_erase {l : List Nat} (hnd : l.Nodup) (x : Nat) : (l.erase x).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    by_cases hax : a = x
    · subst hax
      simp only [List.erase_cons_head]
      exact hnd.2
    · have hneq : ¬ (a == x) = true := by simp [hax]
      rw [List.erase_cons_tail hneq, List.nodup_cons]
      refine ⟨fun hmem => hnd.1 (List.mem_of_mem_erase hmem), ih hnd.2⟩


private theorem not_mem_erase_of_nodup {l : List Nat} (hnd : l.Nodup) (x : Nat) :
    x ∉ l.erase x := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    by_cases hax : a = x
    · subst hax
      simp only [List.erase_cons_head]
      exact hnd.1
    · have hneq : ¬ (a == x) = true := by simp [hax]
      rw [List.erase_cons_tail hneq, List.mem_cons]
      rintro (rfl | hm)
      · exact hax rfl
      · exact ih hnd.2 hm


private theorem nodup_map_of_inj {l : List Nat} {φ : Nat → Nat}
    (hnd : l.Nodup) (hinj : ∀ x ∈ l, ∀ y ∈ l, φ x = φ y → x = y) :
    (l.map φ).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2 (fun x hx y hy hxy =>
      hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hxy)⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨b, hb, hba⟩
    have := hinj b (List.mem_cons_of_mem _ hb) a List.mem_cons_self hba
    subst this
    exact hnd.1 hb


private theorem sumList_eq_of_nodup_equiv (l1 l2 : List Nat) (hnd1 : l1.Nodup) (hnd2 : l2.Nodup)
    (heq : ∀ x, x ∈ l1 ↔ x ∈ l2) (f : Nat → Nat) :
    sumList (l1.map f) = sumList (l2.map f) := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons b t =>
      have : b ∈ ([] : List Nat) := (heq b).mpr List.mem_cons_self
      simp at this
  | cons a t ih =>
    rw [List.nodup_cons] at hnd1
    have ha2 : a ∈ l2 := (heq a).mp List.mem_cons_self
    have hnd2' : (l2.erase a).Nodup := nodup_erase hnd2 a
    have heq' : ∀ x, x ∈ t ↔ x ∈ l2.erase a := by
      intro x
      constructor
      · intro hx
        have hne : x ≠ a := fun h => hnd1.1 (h ▸ hx)
        exact mem_erase_of_ne ((heq x).mp (List.mem_cons_of_mem _ hx)) hne
      · intro hx
        have hne : x ≠ a := fun h => not_mem_erase_of_nodup hnd2 a (h ▸ hx)
        have hx2 : x ∈ l2 := List.mem_of_mem_erase hx
        rcases List.mem_cons.mp ((heq x).mpr hx2) with rfl | hmem
        · exact absurd rfl hne
        · exact hmem
    have hstep := ih (l2.erase a) hnd1.2 hnd2' heq'
    have hadd := sumList_erase_add l2 a ha2 f
    simp only [List.map_cons, sumList]
    omega


/-- Bijection invariance of `sumRange n` under an invertible map `φ` on `{0, ..., n-1}`. -/
theorem sumRange_bij (n : Nat) (φ ψ : Nat → Nat)
    (hφ_lt : ∀ i, i < n → φ i < n)
    (hψ_lt : ∀ j, j < n → ψ j < n)
    (hψφ : ∀ i, i < n → ψ (φ i) = i)
    (hφψ : ∀ j, j < n → φ (ψ j) = j)
    (f : Nat → Nat) :
    sumRange n (fun i => f (φ i)) = sumRange n f := by
  rw [sumRange_eq_sumList_range, sumRange_eq_sumList_range]
  have hmap : (List.range n).map (fun i => f (φ i)) = ((List.range n).map φ).map f := by
    rw [List.map_map]; rfl
  rw [hmap]
  apply sumList_eq_of_nodup_equiv ((List.range n).map φ) (List.range n)
  · apply nodup_map_of_inj List.nodup_range
    intro x hx y hy hxy
    rw [List.mem_range] at hx hy
    have := congrArg ψ hxy
    rw [hψφ x hx, hψφ y hy] at this
    exact this
  · exact List.nodup_range
  · intro x
    constructor
    · intro hx
      rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
      rw [List.mem_range] at hi ⊢
      exact hφ_lt i hi
    · intro hx
      rw [List.mem_range] at hx
      exact List.mem_map.mpr ⟨ψ x, List.mem_range.mpr (hψ_lt x hx), hφψ x hx⟩


/-! ### Automorphism pullback lemmas -/


theorem swap_steps {n a b k : Nat} {colA colB : Nat → Nat}
    (h : IsKEcdColoring4 n a b k colA colB) :
    IsKEcdColoring4 n b a k colB colA := by
  refine ⟨fun u hu => ⟨(h.1 u hu).2, (h.1 u hu).1⟩, fun v hv cl hcl => ?_⟩
  have hv_ok := h.2 v hv cl hcl
  unfold ClassOkAt inc4 at hv_ok ⊢
  rw [countVal_perm4_swapAB (2 * cl), countVal_perm4_swapAB (2 * cl + 1)]
  exact hv_ok


theorem swap_steps_support {n a b : Nat} {colA colB : Nat → Nat} (cl : Nat) :
    SupportCount4 n b a colB colA cl = SupportCount4 n a b colA colB cl := by
  unfold SupportCount4
  apply sumRange_congr
  intro v _
  simp only [inSupport4, inc4, countVal_perm4_swapAB]; rfl


theorem swap_steps_small {n a b bound : Nat}
    (h : HasSmallSupport3Ecd4 n a b bound) : HasSmallSupport3Ecd4 n b a bound := by
  rcases h with ⟨colA, colB, hcol, cl, hcl, hsupp⟩
  refine ⟨colB, colA, swap_steps hcol, cl, hcl, ?_⟩
  rw [swap_steps_support]
  exact hsupp


/-- Cancellation of addition modulo `n` for residues `< n`. -/
theorem mod_cancel_add {n a x y : Nat} (ha : a < n) (hx : x < n) (hy : y < n)
    (heq : (x + a) % n = (y + a) % n) : x = y := by
  have hmod : ∀ z, z < n → (z + a) % n = if z + a < n then z + a else z + a - n := by
    intro z hz
    split
    · next hlt => exact Nat.mod_eq_of_lt hlt
    · next hge =>
      have hsub : z + a - n < n := by omega
      have hsum : z + a = (z + a - n) + n := by omega
      calc (z + a) % n = ((z + a - n) + n) % n := congrArg (· % n) hsum
        _ = (z + a - n) % n := Nat.add_mod_right _ _
        _ = z + a - n := Nat.mod_eq_of_lt hsub
  rw [hmod x hx, hmod y hy] at heq
  split at heq <;> split at heq <;> omega


/-- Modular arithmetic helper for pullback. -/
theorem mod_mul_sub_eq {n m v a a' : Nat} (hn : n > 0) (ha : a < n) (ha' : a' < n)
    (hma : (m * a) % n = a') :
    (m * ((v + n - a) % n)) % n = ((m * v) % n + n - a') % n := by
  have h1 : (m * ((v + n - a) % n)) % n = (m * (v + n - a)) % n := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  rw [h1]
  have h2 : (m * (v + n - a) + m * a) % n = (m * v) % n := by
    have : m * (v + n - a) + m * a = m * v + m * n := by
      rw [← Nat.mul_add]
      have : v + n - a + a = v + n := by omega
      rw [this, Nat.mul_add]
    rw [this, Nat.mul_comm m n, Nat.add_mul_mod_self_left]
  have h3 : ((m * v) % n + n - a' + a') % n = (m * v) % n := by
    have : (m * v) % n + n - a' + a' = (m * v) % n + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_mod]
  have h4 : ((m * (v + n - a)) % n + a') % n = (((m * v) % n + n - a') % n + a') % n := by
    have hL : ((m * (v + n - a)) % n + a') % n = (m * (v + n - a) + m * a) % n := by
      rw [Nat.add_mod, Nat.mod_mod, ← hma, Nat.mod_mod, ← Nat.add_mod]
    have hR : (((m * v) % n + n - a') % n + a') % n = ((m * v) % n + n - a' + a') % n := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hL, hR, h2, h3]
  exact mod_cancel_add ha' (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) h4


/-- Modular arithmetic helper for negated-b pullback. -/
theorem mod_mul_add_neg_eq {n m v b b' : Nat} (hn : n > 0) (hb' : b' < n)
    (hmb : (m * b + b') % n = 0) :
    (m * (v + b)) % n = ((m * v) % n + n - b') % n := by
  have h1 : (m * (v + b) + b') % n = (m * v) % n := by
    have : m * (v + b) + b' = m * v + (m * b + b') := by rw [Nat.mul_add]; omega
    rw [this, Nat.add_mod, hmb, Nat.add_zero, Nat.mod_mod]
  have h2 : (((m * v) % n + n - b') % n + b') % n = (m * v) % n := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have : (m * v) % n + n - b' + b' = (m * v) % n + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_mod]
  have h3 : ((m * (v + b)) % n + b') % n = (((m * v) % n + n - b') % n + b') % n := by
    have hL : ((m * (v + b)) % n + b') % n = (m * (v + b) + b') % n := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hL, h1, h2]
  exact mod_cancel_add hb' (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) h3


private theorem mul_inv_cancel_mod {n m inv i : Nat} (hi : i < n) (hinv : (m * inv) % n = 1) :
    (inv * ((m * i) % n)) % n = i := by
  calc (inv * ((m * i) % n)) % n
      = (inv * (m * i)) % n := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    _ = ((m * inv) * i) % n := by rw [Nat.mul_left_comm, Nat.mul_assoc]
    _ = (((m * inv) % n) * (i % n)) % n := Nat.mul_mod _ _ _
    _ = (1 * (i % n)) % n := by rw [hinv]
    _ = i := by rw [Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hi]


private theorem inv_mul_cancel_mod {n m inv j : Nat} (hj : j < n) (hinv : (m * inv) % n = 1) :
    (m * ((inv * j) % n)) % n = j := by
  calc (m * ((inv * j) % n)) % n
      = (m * (inv * j)) % n := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    _ = ((m * inv) * j) % n := by rw [Nat.mul_assoc]
    _ = (((m * inv) % n) * (j % n)) % n := Nat.mul_mod _ _ _
    _ = (1 * (j % n)) % n := by rw [hinv]
    _ = j := by rw [Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hj]


/-- Pullback of a k-ecd colouring along `u ↦ (m * u) % n` when `m*a ≡ a'` and `m*b ≡ b'` (mod n). -/
theorem pullback_mul {n a b a' b' m k : Nat} {colA' colB' : Nat → Nat}
    (hn : n > 0) (ha : a < n) (hb : b < n) (ha' : a' < n) (hb' : b' < n)
    (hma : (m * a) % n = a') (hmb : (m * b) % n = b')
    (h : IsKEcdColoring4 n a' b' k colA' colB') :
    IsKEcdColoring4 n a b k (fun u => colA' ((m * u) % n)) (fun u => colB' ((m * u) % n)) := by
  refine ⟨fun u _ => h.1 ((m * u) % n) (Nat.mod_lt _ hn), fun v _ cl hcl => ?_⟩
  have hw : (m * v) % n < n := Nat.mod_lt _ hn
  have hok := h.2 ((m * v) % n) hw cl hcl
  have heqA := mod_mul_sub_eq hn ha ha' hma (v := v)
  have heqB := mod_mul_sub_eq hn hb hb' hmb (v := v)
  simp only [ClassOkAt, inc4] at hok ⊢
  rw [heqA, heqB]
  exact hok


/-- Pullback of a small-support 3-ecd along an invertible multiplier `m` (`(m * inv) % n = 1`). -/
theorem pullback_mul_small {n a b a' b' m inv bound : Nat}
    (hn : n > 0) (ha : a < n) (hb : b < n) (ha' : a' < n) (hb' : b' < n)
    (hma : (m * a) % n = a') (hmb : (m * b) % n = b')
    (hinv : (m * inv) % n = 1)
    (h : HasSmallSupport3Ecd4 n a' b' bound) :
    HasSmallSupport3Ecd4 n a b bound := by
  rcases h with ⟨colA', colB', hcol, cl, hcl, hsupp⟩
  refine ⟨fun u => colA' ((m * u) % n), fun u => colB' ((m * u) % n),
    pullback_mul hn ha hb ha' hb' hma hmb hcol, cl, hcl, ?_⟩
  have hsame : SupportCount4 n a b (fun u => colA' ((m * u) % n)) (fun u => colB' ((m * u) % n)) cl =
      SupportCount4 n a' b' colA' colB' cl := by
    unfold SupportCount4
    have hcongr : sumRange n (fun v => if inSupport4 n a b (fun u => colA' ((m * u) % n)) (fun u => colB' ((m * u) % n)) cl v then 1 else 0) =
        sumRange n (fun v => if inSupport4 n a' b' colA' colB' cl ((m * v) % n) then 1 else 0) := by
      apply sumRange_congr
      intro v _
      simp only [inSupport4, inc4, mod_mul_sub_eq hn ha ha' hma, mod_mul_sub_eq hn hb hb' hmb]; rfl
    rw [hcongr]
    exact sumRange_bij n (fun v => (m * v) % n) (fun w => (inv * w) % n)
      (fun _ _ => Nat.mod_lt _ hn) (fun _ _ => Nat.mod_lt _ hn)
      (fun i hi => mul_inv_cancel_mod hi hinv)
      (fun j hj => inv_mul_cancel_mod hj hinv)
      (fun w => if inSupport4 n a' b' colA' colB' cl w then 1 else 0)
  rw [hsame]
  exact hsupp


/-- Pullback of a k-ecd colouring along `u ↦ (m * u) % n` with negated second generator:
    `(m * a) % n = a'` and `(m * b + b') % n = 0`. -/
theorem pullback_mul_neg_b {n a b a' b' m k : Nat} {colA' colB' : Nat → Nat}
    (hn : n > 0) (ha : a < n) (hb : b < n) (ha' : a' < n) (hb' : b' < n)
    (hma : (m * a) % n = a') (hmb : (m * b + b') % n = 0)
    (h : IsKEcdColoring4 n a' b' k colA' colB') :
    IsKEcdColoring4 n a b k
      (fun u => colA' ((m * u) % n))
      (fun u => colB' ((m * (u + b)) % n)) := by
  have heqB2 : ∀ v, (m * ((v + n - b) % n + b)) % n = (m * v) % n := by
    intro v
    have hmod : ((v + n - b) % n + b) % n = v % n := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : v + n - b + b = v + n := by omega
      rw [this, Nat.add_mod_right]
    rw [Nat.mul_mod, hmod, ← Nat.mul_mod]
  refine ⟨fun u _ => ⟨(h.1 ((m * u) % n) (Nat.mod_lt _ hn)).1,
    (h.1 ((m * (u + b)) % n) (Nat.mod_lt _ hn)).2⟩, fun v _ cl hcl => ?_⟩
  have hw : (m * v) % n < n := Nat.mod_lt _ hn
  have hok := h.2 ((m * v) % n) hw cl hcl
  have heqA := mod_mul_sub_eq hn ha ha' hma (v := v)
  have heqB1 := mod_mul_add_neg_eq hn hb' hmb (v := v)
  simp only [ClassOkAt, inc4] at hok ⊢
  rw [heqA, heqB1, heqB2 v, countVal_perm4_swapB (2 * cl), countVal_perm4_swapB (2 * cl + 1)]
  exact hok


/-- Small-support version of `pullback_mul_neg_b` when `(m * inv) % n = 1`. -/
theorem pullback_mul_neg_b_small {n a b a' b' m inv bound : Nat}
    (hn : n > 0) (ha : a < n) (hb : b < n) (ha' : a' < n) (hb' : b' < n)
    (hma : (m * a) % n = a') (hmb : (m * b + b') % n = 0)
    (hinv : (m * inv) % n = 1)
    (h : HasSmallSupport3Ecd4 n a' b' bound) :
    HasSmallSupport3Ecd4 n a b bound := by
  rcases h with ⟨colA', colB', hcol, cl, hcl, hsupp⟩
  refine ⟨fun u => colA' ((m * u) % n), fun u => colB' ((m * (u + b)) % n),
    pullback_mul_neg_b hn ha hb ha' hb' hma hmb hcol, cl, hcl, ?_⟩
  have heqB2 : ∀ v, (m * ((v + n - b) % n + b)) % n = (m * v) % n := by
    intro v
    have hmod : ((v + n - b) % n + b) % n = v % n := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : v + n - b + b = v + n := by omega
      rw [this, Nat.add_mod_right]
    rw [Nat.mul_mod, hmod, ← Nat.mul_mod]
  have hsame : SupportCount4 n a b
        (fun u => colA' ((m * u) % n)) (fun u => colB' ((m * (u + b)) % n)) cl =
      SupportCount4 n a' b' colA' colB' cl := by
    unfold SupportCount4
    have hcongr : sumRange n (fun v => if inSupport4 n a b (fun u => colA' ((m * u) % n)) (fun u => colB' ((m * (u + b)) % n)) cl v then 1 else 0) =
        sumRange n (fun v => if inSupport4 n a' b' colA' colB' cl ((m * v) % n) then 1 else 0) := by
      apply sumRange_congr
      intro v _
      have hcv : ∀ val,
          countVal val (inc4 n a b (fun u => colA' ((m * u) % n)) (fun u => colB' ((m * (u + b)) % n)) v) =
          countVal val (inc4 n a' b' colA' colB' ((m * v) % n)) := by
        intro val
        simp only [inc4]
        rw [mod_mul_sub_eq hn ha ha' hma, mod_mul_add_neg_eq hn hb' hmb, heqB2 v, countVal_perm4_swapB]
      simp only [inSupport4, hcv]; rfl
    rw [hcongr]
    exact sumRange_bij n (fun v => (m * v) % n) (fun w => (inv * w) % n)
      (fun _ _ => Nat.mod_lt _ hn) (fun _ _ => Nat.mod_lt _ hn)
      (fun i hi => mul_inv_cancel_mod hi hinv)
      (fun j hj => inv_mul_cancel_mod hj hinv)
      (fun w => if inSupport4 n a' b' colA' colB' cl w then 1 else 0)
  rw [hsame]
  exact hsupp


/-! ### Extended Euclidean Algorithm & Modular Inverse (Zero Mathlib) -/


/-- Extended Euclidean algorithm returning `(x, y)` such that `a * x + b * y = gcd a b`. -/
def extGcd : Nat → Nat → Int × Int
  | 0, _ => (0, 1)
  | a + 1, b =>
    let r := b % (a + 1)
    let q := b / (a + 1)
    let (x1, y1) := extGcd r (a + 1)
    (y1 - (q : Int) * x1, x1)
termination_by a _ => a
decreasing_by
  exact Nat.mod_lt b (Nat.succ_pos a)


theorem extGcd_spec (a b : Nat) :
    (a : Int) * (extGcd a b).1 + (b : Int) * (extGcd a b).2 = (Nat.gcd a b : Int) := by
  match a with
  | 0 => simp [extGcd]
  | a + 1 =>
    rw [extGcd]
    have ih := extGcd_spec (b % (a + 1)) (a + 1)
    have hgcd : Nat.gcd (a + 1) b = Nat.gcd (b % (a + 1)) (a + 1) := Nat.gcd_rec (a + 1) b
    rw [hgcd, ← ih]
    have hdiv : (b : Int) = ((b / (a + 1) : Nat) : Int) * ((a + 1 : Nat) : Int) + ((b % (a + 1) : Nat) : Int) := by
      have hnat : (a + 1) * (b / (a + 1)) + b % (a + 1) = b := Nat.div_add_mod b (a + 1)
      have hmul : ((a + 1 : Nat) : Int) * ((b / (a + 1) : Nat) : Int) =
          (((a + 1) * (b / (a + 1)) : Nat) : Int) := (Int.natCast_mul _ _).symm
      rw [Int.mul_comm ((b / (a + 1) : Nat) : Int), hmul]
      omega
    generalize extGcd (b % (a + 1)) (a + 1) = p
    rcases p with ⟨x1, y1⟩
    simp only []
    rw [hdiv]
    have h1 : ((a + 1 : Nat) : Int) * (y1 - ((b / (a + 1) : Nat) : Int) * x1) =
        ((a + 1 : Nat) : Int) * y1 - ((a + 1 : Nat) : Int) * (((b / (a + 1) : Nat) : Int) * x1) :=
      Int.mul_sub _ _ _
    have h2 : (((b / (a + 1) : Nat) : Int) * ((a + 1 : Nat) : Int) + ((b % (a + 1) : Nat) : Int)) * x1 =
        (((b / (a + 1) : Nat) : Int) * ((a + 1 : Nat) : Int)) * x1 + ((b % (a + 1) : Nat) : Int) * x1 :=
      Int.add_mul _ _ _
    have h3 : ((a + 1 : Nat) : Int) * (((b / (a + 1) : Nat) : Int) * x1) =
        (((b / (a + 1) : Nat) : Int) * ((a + 1 : Nat) : Int)) * x1 := by
      rw [← Int.mul_assoc, Int.mul_comm ((a + 1 : Nat) : Int)]
    rw [h1, h2, h3]
    omega
termination_by a
decreasing_by
  exact Nat.mod_lt b (Nat.succ_pos a)


/-- Existence of a modular inverse in `{1, ..., n - 1}` whenever `n ≥ 2` and `gcd n a = 1`. -/
theorem exists_modInv {n a : Nat} (hn : n ≥ 2) (hgcd : Nat.gcd n a = 1) :
    ∃ inv, 0 < inv ∧ inv < n ∧ (a * inv) % n = 1 := by
  have hspec := extGcd_spec a n
  rw [Nat.gcd_comm] at hgcd
  rw [hgcd] at hspec
  let x : Int := (extGcd a n).1
  let y : Int := (extGcd a n).2
  let r : Int := x % (n : Int)
  have hr_nonneg : 0 ≤ r := Int.emod_nonneg x (by omega)
  have hr_lt : r < (n : Int) := Int.emod_lt_of_pos x (by omega)
  let inv : Nat := r.toNat
  have hinv_cast : (inv : Int) = r := Int.toNat_of_nonneg hr_nonneg
  have hinv_lt : inv < n := by omega
  have hmul : ((a * inv : Nat) : Int) % (n : Int) = 1 := by
    have h1 : ((a * inv : Nat) : Int) % (n : Int) = ((a : Int) * x) % (n : Int) := by
      rw [Int.natCast_mul, hinv_cast]
      change ((a : Int) * (x % (n : Int))) % (n : Int) = ((a : Int) * x) % (n : Int)
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    rw [h1]
    have h2 : (a : Int) * x = 1 + (n : Int) * (-y) := by
      have hneg : (n : Int) * (-y) = -((n : Int) * y) := Int.mul_neg _ _
      have hsp : (a : Int) * x + (n : Int) * y = 1 := hspec
      omega
    rw [h2, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  have hmul_nat : (a * inv) % n = 1 := by
    have hcast : (((a * inv) % n : Nat) : Int) = ((a * inv : Nat) : Int) % (n : Int) :=
      Int.natCast_emod (a * inv) n
    omega
  have hinv_pos : 0 < inv := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, Nat.mul_zero, Nat.zero_mod] at hmul_nat
    omega
  exact ⟨inv, hinv_pos, hinv_lt, hmul_nat⟩


end CirculantECD
