import AlanaziParityPartitions.Analytic

/-!
# Alanazi–Kalita–Mahanta–Saikia (arXiv:2611.38934v1) Conjecture 10.3, Part 2
## Verified Linear-List DP Primitives (`poTable`, `diffStep`, `evenDistTable`, `choose7`)
-/

namespace AlanaziParityPartitions

/-! ### 0. Small Helpers -/

theorem oddEnum_zero (minP maxP : Nat) : oddEnum minP maxP 0 = [[]] := by
  rw [oddEnum]; rfl

theorem evenDistEnum_zero (minE maxE : Nat) : evenDistEnum minE maxE 0 = [[]] := by
  rw [evenDistEnum]; rfl

theorem length_oddEnum_le_p_o (maxP n : Nat) : (oddEnum 1 maxP n).length ≤ p_o n := by
  apply length_le_of_subset_nodup (nodup_oddEnum 1 maxP n)
  intro xs hxs
  have ⟨hsum, hdesc, hall⟩ := (mem_oddEnum 1 maxP n xs).mp hxs
  apply (mem_oddEnum 1 n n xs).mpr
  refine ⟨hsum, ?_, hall⟩
  cases xs with
  | nil => trivial
  | cons a tl => exact ⟨by simp at hsum; omega, hdesc.2⟩

theorem getElem!_replicate_zero (m k : Nat) : (List.replicate m 0)[k]! = 0 := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [List.replicate_succ, List.getElem!_cons_succ]
      exact ih k

theorem getLast!_append_singleton (xs : List Nat) (a : Nat) : (xs ++ [a]).getLast! = a := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y tl =>
      change (x :: y :: (tl ++ [a])).getLast! = a
      simpa [List.getLast!] using ih

theorem getElem!_toArray {α : Type} [Inhabited α] (L : List α) (i : Nat) :
    L.toArray[i]! = L[i]! := by
  simp [Array.getElem!_eq_getD, List.getElem!_eq_getElem?_getD]

theorem getElem!_append_left_gen {α : Type} [Inhabited α] {xs ys : List α} {i : Nat}
    (hi : i < xs.length) : (xs ++ ys)[i]! = xs[i]! := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [List.cons_append, List.getElem!_cons_succ]
      exact ih (by simp at hi; omega)

theorem getElem!_append_right_gen {α : Type} [Inhabited α] {xs ys : List α} {i : Nat}
    (hi : xs.length ≤ i) : (xs ++ ys)[i]! = ys[i - xs.length]! := by
  induction xs generalizing i with
  | nil => simp
  | cons a xs ih =>
    cases i with
    | zero => simp at hi
    | succ i =>
      simp only [List.cons_append, List.getElem!_cons_succ, List.length_cons, Nat.succ_sub_succ]
      exact ih (by simp at hi; omega)

theorem getElem!_range_map {α : Type} [Inhabited α] (f : Nat → α) (m i : Nat) (hi : i < m) :
    ((List.range m).map f)[i]! = f i := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil]
    by_cases hlt : i < m
    · rw [getElem!_append_left_gen (by simp; omega)]; exact ih hlt
    · have heq : i = m := by omega
      subst heq
      rw [getElem!_append_right_gen (by simp), List.length_map, List.length_range, Nat.sub_self]; rfl

theorem getElem!_take {xs : List Nat} {k i : Nat} (hi : i < k) :
    (xs.take k)[i]! = xs[i]! := by
  induction xs generalizing k i with
  | nil => simp
  | cons a xs ih =>
    cases k with
    | zero => omega
    | succ k =>
      cases i with
      | zero => rfl
      | succ i =>
        simp only [List.take_succ_cons, List.getElem!_cons_succ]
        exact ih (by omega)

theorem getElem!_drop {xs : List Nat} {k i : Nat} :
    (xs.drop k)[i]! = xs[k + i]! := by
  induction xs generalizing k with
  | nil => simp
  | cons a xs ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.drop_succ_cons]
      have : k + 1 + i = (k + i) + 1 := by omega
      rw [this, List.getElem!_cons_succ]
      exact ih

theorem length_zipWith_add (xs ys : List Nat) :
    (List.zipWith (· + ·) xs ys).length = min xs.length ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    cases ys with
    | nil => simp
    | cons b ys => simp [ih]

theorem getElem!_zipWith_add {xs ys : List Nat} {i : Nat} (hx : i < xs.length) (hy : i < ys.length) :
    (List.zipWith (· + ·) xs ys)[i]! = xs[i]! + ys[i]! := by
  induction xs generalizing ys i with
  | nil => simp at hx
  | cons a xs ih =>
    cases ys with
    | nil => simp at hy
    | cons b ys =>
      cases i with
      | zero => rfl
      | succ i =>
        simp only [List.zipWith_cons_cons, List.getElem!_cons_succ]
        exact ih (by simp at hx; omega) (by simp at hy; omega)

/-! ### 1. Fast Structurally Recursive Linear-List Unbounded-Knapsack Step `addStep` -/

def addStepAux (k : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, _ => []
  | _, _, [] => []
  | fuel + 1, prev, rem =>
    let cur := List.zipWith (· + ·) rem prev
    cur ++ addStepAux k fuel cur (rem.drop k)

def addStep (k1 N : Nat) (old : List Nat) : List Nat :=
  if N < 2 * (k1 + 1) then
    old.take (k1 + 1) ++ List.zipWith (· + ·) (old.drop (k1 + 1)) (old.take (k1 + 1))
  else
    old.take (k1 + 1) ++ addStepAux (k1 + 1) (N / (k1 + 1) + 1) (old.take (k1 + 1)) (old.drop (k1 + 1))

theorem length_addStepAux (k1 fuel : Nat) (prev rem : List Nat)
    (hfuel : rem.length ≤ fuel * (k1 + 1))
    (hprev : prev.length = k1 + 1 ∨ rem = []) :
    (addStepAux (k1 + 1) fuel prev rem).length = rem.length := by
  induction fuel generalizing prev rem with
  | zero =>
    cases rem with
    | nil => rfl
    | cons _ _ => simp at hfuel
  | succ fuel ih =>
    cases rem with
    | nil => rfl
    | cons a tl =>
      simp only [addStepAux]
      have hp : prev.length = k1 + 1 := by rcases hprev with h | h; exact h; cases h
      have hcur_len : (List.zipWith (· + ·) (a :: tl) prev).length = min (a :: tl).length (k1 + 1) := by
        rw [length_zipWith_add, hp]
      have hnext : (List.zipWith (· + ·) (a :: tl) prev).length = k1 + 1 ∨ (a :: tl).drop (k1 + 1) = [] := by
        by_cases hle : k1 + 1 ≤ (a :: tl).length
        · left; omega
        · right; exact List.drop_eq_nil_of_le (by omega)
      have hdrop_le : ((a :: tl).drop (k1 + 1)).length ≤ fuel * (k1 + 1) := by
        rw [List.length_drop]; rw [Nat.succ_mul] at hfuel; omega
      have hrec := ih _ _ hdrop_le hnext
      simp only [List.length_append, hcur_len, hrec, List.length_drop]
      omega

theorem length_addStep (k1 N : Nat) (old : List Nat) (hlen : old.length = N + 1) :
    (addStep k1 N old).length = N + 1 := by
  unfold addStep
  split
  · next hlt =>
    rw [List.length_append, List.length_take, length_zipWith_add, List.length_drop, List.length_take]
    omega
  · next hge =>
    have hprev : (old.take (k1 + 1)).length = k1 + 1 ∨ old.drop (k1 + 1) = [] := by
      left; rw [List.length_take]; omega
    have hfuel : (old.drop (k1 + 1)).length ≤ (N / (k1 + 1) + 1) * (k1 + 1) := by
      rw [List.length_drop, hlen]
      have hdm : (k1 + 1) * (N / (k1 + 1)) + N % (k1 + 1) = N := Nat.div_add_mod N (k1 + 1)
      have hmod : N % (k1 + 1) < k1 + 1 := Nat.mod_lt N (by omega)
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
      omega
    rw [List.length_append, length_addStepAux k1 _ _ _ hfuel hprev, List.length_take, List.length_drop]
    omega

theorem getElem!_addStepAux (k1 fuel : Nat) (prev rem : List Nat)
    (hfuel : rem.length ≤ fuel * (k1 + 1))
    (hprev : prev.length = k1 + 1 ∨ rem = [])
    (i : Nat) (hi : i < rem.length) :
    (addStepAux (k1 + 1) fuel prev rem)[i]! =
      rem[i]! + (if i < k1 + 1 then prev[i]! else (addStepAux (k1 + 1) fuel prev rem)[i - (k1 + 1)]!) := by
  induction fuel generalizing prev rem i with
  | zero =>
    cases rem with
    | nil => simp at hi
    | cons _ _ => simp at hfuel
  | succ fuel ih =>
    cases rem with
    | nil => simp at hi
    | cons a tl =>
      simp only [addStepAux]
      have hp : prev.length = k1 + 1 := by rcases hprev with h | h; exact h; cases h
      let cur := List.zipWith (· + ·) (a :: tl) prev
      have hcur_len : cur.length = min (a :: tl).length (k1 + 1) := by
        simp only [cur, length_zipWith_add, hp]
      by_cases hilt : i < k1 + 1
      · have hi_cur : i < cur.length := by omega
        rw [getElem!_append_left_gen hi_cur]
        simp only [hilt, ↓reduceIte]
        rw [getElem!_zipWith_add hi (by omega)]
      · have hle : k1 + 1 ≤ (a :: tl).length := by omega
        have hcur_eq : cur.length = k1 + 1 := by omega
        have hge : cur.length ≤ i := by omega
        rw [getElem!_append_right_gen hge, hcur_eq]
        simp only [hilt, ↓reduceIte]
        have hdrop_le : ((a :: tl).drop (k1 + 1)).length ≤ fuel * (k1 + 1) := by
          rw [List.length_drop]; rw [Nat.succ_mul] at hfuel; omega
        have hdrop_i : i - (k1 + 1) < ((a :: tl).drop (k1 + 1)).length := by
          rw [List.length_drop]; omega
        have hrec := ih cur ((a :: tl).drop (k1 + 1)) hdrop_le (Or.inl hcur_eq)
          (i - (k1 + 1)) hdrop_i
        rw [hrec, getElem!_drop]
        have hidx : k1 + 1 + (i - (k1 + 1)) = i := by omega
        rw [hidx]
        by_cases hi2 : i - (k1 + 1) < k1 + 1
        · simp only [hi2, ↓reduceIte]
          rw [getElem!_append_left_gen (hcur_eq.symm ▸ hi2)]
        · simp only [hi2, ↓reduceIte]
          rw [getElem!_append_right_gen (by rw [hcur_eq]; omega), hcur_eq]

theorem getElem!_addStep (k1 N : Nat) (old : List Nat) (hlen : old.length = N + 1)
    (i : Nat) (hi : i < N + 1) :
    (addStep k1 N old)[i]! =
      old[i]! + (if k1 + 1 ≤ i then (addStep k1 N old)[i - (k1 + 1)]! else 0) := by
  by_cases hN : N < 2 * (k1 + 1)
  · simp only [addStep, hN, ↓reduceIte]
    by_cases hilt : i < k1 + 1
    · have hlt_init : i < (old.take (k1 + 1)).length := by rw [List.length_take]; omega
      rw [getElem!_append_left_gen hlt_init, getElem!_take hilt]
      simp [show ¬(k1 + 1 ≤ i) by omega]
    · have hinit_len : (old.take (k1 + 1)).length = k1 + 1 := by rw [List.length_take]; omega
      rw [getElem!_append_right_gen (by omega), hinit_len]
      have hrem_i : i - (k1 + 1) < (old.drop (k1 + 1)).length := by rw [List.length_drop]; omega
      have hinit_i : i - (k1 + 1) < (old.take (k1 + 1)).length := by omega
      rw [getElem!_zipWith_add hrem_i hinit_i, getElem!_drop]
      have hidx : k1 + 1 + (i - (k1 + 1)) = i := by omega
      rw [hidx]
      simp only [show k1 + 1 ≤ i by omega, ↓reduceIte]
      rw [getElem!_append_left_gen hinit_i]
  · simp only [addStep, hN, ↓reduceIte]
    by_cases hilt : i < k1 + 1
    · have hlt_init : i < (old.take (k1 + 1)).length := by rw [List.length_take]; omega
      rw [getElem!_append_left_gen hlt_init, getElem!_take hilt]
      simp [show ¬(k1 + 1 ≤ i) by omega]
    · have hinit_len : (old.take (k1 + 1)).length = k1 + 1 := by rw [List.length_take]; omega
      rw [getElem!_append_right_gen (by omega), hinit_len]
      have hfuel : (old.drop (k1 + 1)).length ≤ (N / (k1 + 1) + 1) * (k1 + 1) := by
        rw [List.length_drop, hlen]
        have hdm : (k1 + 1) * (N / (k1 + 1)) + N % (k1 + 1) = N := Nat.div_add_mod N (k1 + 1)
        have hmod : N % (k1 + 1) < k1 + 1 := Nat.mod_lt N (by omega)
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
        omega
      have haux := getElem!_addStepAux k1 (N / (k1 + 1) + 1) (old.take (k1 + 1)) (old.drop (k1 + 1))
        hfuel (Or.inl hinit_len) (i - (k1 + 1)) (by rw [List.length_drop]; omega)
      rw [haux, getElem!_drop]
      have hidx : k1 + 1 + (i - (k1 + 1)) = i := by omega
      rw [hidx]
      simp only [show k1 + 1 ≤ i by omega, ↓reduceIte]
      by_cases hi2 : i - (k1 + 1) < k1 + 1
      · simp only [hi2, ↓reduceIte]
        rw [getElem!_append_left_gen (by omega)]
      · simp only [hi2, ↓reduceIte]
        rw [getElem!_append_right_gen (by omega), hinit_len]

/-! ### 2. Verified `poTableSteps`, `poTable`, `diffStep`, `addDistStep`, `evenDistTable`, `choose7` -/

def poTableSteps (N : Nat) : Nat → List Nat
  | 0 => 1 :: List.replicate N 0
  | j + 1 => addStep (2 * j) N (poTableSteps N j)

theorem length_poTableSteps (N j : Nat) : (poTableSteps N j).length = N + 1 := by
  induction j with
  | zero => simp [poTableSteps]
  | succ j ih => exact length_addStep (2 * j) N (poTableSteps N j) ih

theorem getElem!_poTableSteps (N j : Nat) :
    ∀ i ≤ N, (poTableSteps N j)[i]! = (oddEnum 1 (2 * j) i).length := by
  induction j with
  | zero =>
    intro i hi
    cases i with
    | zero => rw [poTableSteps, oddEnum_zero]; rfl
    | succ i =>
      rw [poTableSteps, List.getElem!_cons_succ, getElem!_replicate_zero, oddEnum]
      simp
  | succ j ih =>
    have hstrong : ∀ (m i : Nat), i ≤ m → i ≤ N →
        (poTableSteps N (j + 1))[i]! = (oddEnum 1 (2 * (j + 1)) i).length := by
      intro m
      induction m with
      | zero =>
        intro i him _
        have hi0 : i = 0 := by omega
        subst hi0
        rw [poTableSteps, getElem!_addStep (2 * j) N _ (length_poTableSteps N j) 0 (by omega)]
        rw [ih 0 (by omega), oddEnum_zero, oddEnum_zero]
        simp
      | succ m ihm =>
        intro i him hiN
        by_cases hle : i ≤ m
        · exact ihm i hle hiN
        · have hi_eq : i = m + 1 := by omega
          rw [poTableSteps, getElem!_addStep (2 * j) N _ (length_poTableSteps N j) i (by omega)]
          rw [ih i hiN]
          have hstep_odd : (oddEnum 1 (2 * (j + 1)) i).length =
              (oddEnum 1 (2 * j) i).length +
              (if 2 * j + 1 ≤ i then (oddEnum 1 (2 * j + 1) (i - (2 * j + 1))).length else 0) := by
            have hi_ne : i ≠ 0 := by omega
            have hev_ge : ¬(2 * (j + 1) < 1) := by omega
            have hev_mod : 2 * (j + 1) % 2 = 0 := by omega
            have hev_ne0 : 2 * (j + 1) ≠ 0 := by omega
            conv => lhs; rw [oddEnum]
            simp only [hi_ne, hev_ge, hev_mod, hev_ne0, ↓reduceIte]
            have hsub1 : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
            rw [hsub1]
            conv => lhs; rw [oddEnum]
            have hodd_ge : ¬(2 * j + 1 < 1) := by omega
            have hodd_mod : ¬((2 * j + 1) % 2 = 0) := by omega
            simp only [hi_ne, hodd_ge, hodd_mod, ↓reduceIte, List.length_append]
            have hsub2 : 2 * j + 1 - 1 = 2 * j := by omega
            rw [hsub2]
            split <;> simp <;> omega
          rw [hstep_odd]
          split
          · next hle_k =>
            have hrec := ihm (i - (2 * j + 1)) (by omega) (by omega)
            rw [poTableSteps] at hrec
            have heq_even : (oddEnum 1 (2 * (j + 1)) (i - (2 * j + 1))).length =
                (oddEnum 1 (2 * j + 1) (i - (2 * j + 1))).length := by
              by_cases hz : i - (2 * j + 1) = 0
              · rw [hz, oddEnum_zero, oddEnum_zero]
              · conv => lhs; rw [oddEnum]
                have h1 : ¬(2 * (j + 1) < 1) := by omega
                have h2 : 2 * (j + 1) % 2 = 0 := by omega
                have h3 : 2 * (j + 1) ≠ 0 := by omega
                simp only [hz, h1, h2, h3, ↓reduceIte]
                have h4 : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
                rw [h4]
            rw [hrec, heq_even]
          · rfl
    intro i hi
    exact hstrong i i (Nat.le_refl i) hi

theorem getElem!_poTableSteps_le_p_o (N K i : Nat) (hi : i ≤ N) :
    (poTableSteps N K)[i]! ≤ p_o i := by
  rw [getElem!_poTableSteps N K i hi]
  exact length_oddEnum_le_p_o (2 * K) i

def poTable (N : Nat) : List Nat := poTableSteps N ((N + 1) / 2)

theorem getElem!_poTable (N i : Nat) (hi : i ≤ N) : (poTable N)[i]! = p_o i := by
  unfold poTable
  rw [getElem!_poTableSteps N ((N + 1) / 2) i hi]
  exact length_oddEnum_maxP_ge (by omega)

def diffStep (k : Nat) (tbl : List Nat) : List Nat :=
  tbl.take k ++ List.zipWith (· - ·) (tbl.drop k) tbl

theorem length_zipWith_sub (xs ys : List Nat) :
    (List.zipWith (· - ·) xs ys).length = min xs.length ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    cases ys with
    | nil => simp
    | cons b ys => simp [ih]

theorem getElem!_zipWith_sub {xs ys : List Nat} {i : Nat} (hx : i < xs.length) (hy : i < ys.length) :
    (List.zipWith (· - ·) xs ys)[i]! = xs[i]! - ys[i]! := by
  induction xs generalizing ys i with
  | nil => simp at hx
  | cons a xs ih =>
    cases ys with
    | nil => simp at hy
    | cons b ys =>
      cases i with
      | zero => rfl
      | succ i =>
        simp only [List.zipWith_cons_cons, List.getElem!_cons_succ]
        exact ih (by simp at hx; omega) (by simp at hy; omega)

theorem length_diffStep (k : Nat) (tbl : List Nat) : (diffStep k tbl).length = tbl.length := by
  unfold diffStep
  rw [List.length_append, List.length_take, length_zipWith_sub, List.length_drop]
  omega

theorem getElem!_diffStep (k : Nat) (tbl : List Nat) (i : Nat) (hi : i < tbl.length) :
    (diffStep k tbl)[i]! = tbl[i]! - (if k ≤ i then tbl[i - k]! else 0) := by
  unfold diffStep
  by_cases hlt : i < k
  · rw [getElem!_append_left_gen (by simp [List.length_take]; omega), getElem!_take hlt]
    simp [show ¬(k ≤ i) by omega]
  · have htake : (tbl.take k).length = k := by simp [List.length_take]; omega
    rw [getElem!_append_right_gen (by omega), htake,
        getElem!_zipWith_sub (by simp [List.length_drop]; omega) (by omega), getElem!_drop]
    have hidx : k + (i - k) = i := by omega
    rw [hidx]
    simp [show k ≤ i by omega]

theorem getElem!_diffStep_po_ge {r N : Nat} {tbl : List Nat}
    (hlen : tbl.length = N + 1)
    (htbl : ∀ i ≤ N, tbl[i]! = p_o_ge (2 * r + 1) i) :
    ∀ i ≤ N, (diffStep (2 * r + 1) tbl)[i]! = p_o_ge (2 * r + 3) i := by
  intro i hi
  rw [getElem!_diffStep (2 * r + 1) tbl i (by omega), htbl i hi]
  have hrec := p_o_ge_rec r i
  split
  · next hle =>
    rw [htbl (i - (2 * r + 1)) (by omega)]
    simp only [hle, ↓reduceIte] at hrec
    omega
  · next hgt =>
    simp only [hgt, ↓reduceIte] at hrec
    omega

def addDistStep (w : Nat) (old : List Nat) : List Nat :=
  old.take w ++ List.zipWith (· + ·) (old.drop w) old

theorem length_addDistStep (w : Nat) (old : List Nat) : (addDistStep w old).length = old.length := by
  unfold addDistStep
  rw [List.length_append, List.length_take, length_zipWith_add, List.length_drop]
  omega

theorem getElem!_addDistStep (w : Nat) (old : List Nat) (i : Nat) (hi : i < old.length) :
    (addDistStep w old)[i]! = old[i]! + (if w ≤ i then old[i - w]! else 0) := by
  unfold addDistStep
  by_cases hlt : i < w
  · rw [getElem!_append_left_gen (by simp [List.length_take]; omega), getElem!_take hlt]
    simp [show ¬(w ≤ i) by omega]
  · have htake : (old.take w).length = w := by simp [List.length_take]; omega
    rw [getElem!_append_right_gen (by omega), htake,
        getElem!_zipWith_add (by simp [List.length_drop]; omega) (by omega), getElem!_drop]
    have hidx : w + (i - w) = i := by omega
    rw [hidx]
    simp [show w ≤ i by omega]

def evenDistTable (N a : Nat) : Nat → List Nat
  | 0 => 1 :: List.replicate N 0
  | b + 1 =>
    if b + 1 < a then evenDistTable N a b
    else addDistStep (2 * (b + 1)) (evenDistTable N a b)

theorem length_evenDistTable (N a b : Nat) : (evenDistTable N a b).length = N + 1 := by
  induction b with
  | zero => simp [evenDistTable]
  | succ b ih =>
    unfold evenDistTable
    split
    · exact ih
    · rw [length_addDistStep, ih]

theorem getElem!_evenDistTable (N a b : Nat) (ha : 1 ≤ a) :
    ∀ s ≤ N, (evenDistTable N a b)[s]! = (evenDistEnum (2 * a) (2 * b) s).length := by
  induction b with
  | zero =>
    intro s hs
    cases s with
    | zero => rw [evenDistTable, evenDistEnum_zero]; rfl
    | succ s =>
      rw [evenDistTable, List.getElem!_cons_succ, getElem!_replicate_zero]
      rw [evenDistEnum]
      simp [show 0 < 2 * a by omega]
  | succ b ih =>
    intro s hs
    unfold evenDistTable
    split
    · next hlt =>
      rw [ih s hs]
      cases s with
      | zero => rw [evenDistEnum_zero, evenDistEnum_zero]
      | succ s =>
        conv => lhs; rw [evenDistEnum]
        conv => rhs; rw [evenDistEnum]
        simp [show 2 * (b + 1) < 2 * a by omega, show 2 * b < 2 * a by omega]
    · next hge =>
      rw [getElem!_addDistStep (2 * (b + 1)) _ s (by rw [length_evenDistTable]; omega)]
      rw [ih s hs]
      cases s with
      | zero =>
        rw [evenDistEnum_zero, evenDistEnum_zero]; simp
      | succ s =>
        have hstep : (evenDistEnum (2 * a) (2 * (b + 1)) (s + 1)).length =
            (evenDistEnum (2 * a) (2 * b) (s + 1)).length +
            (if 2 * (b + 1) ≤ s + 1 then (evenDistEnum (2 * a) (2 * b) (s + 1 - 2 * (b + 1))).length else 0) := by
          conv => lhs; rw [evenDistEnum]
          have h1 : ¬(s + 1 = 0) := by omega
          have h2 : ¬(2 * (b + 1) < 2 * a) := by omega
          have h3 : ¬(2 * (b + 1) % 2 = 1) := by omega
          have h4 : ¬(2 * (b + 1) = 0) := by omega
          simp only [h1, h2, h3, h4, ↓reduceIte, List.length_append]
          have hodd_step : ∀ m, (evenDistEnum (2 * a) (2 * (b + 1) - 1) m).length =
              (evenDistEnum (2 * a) (2 * b) m).length := by
            intro m
            cases m with
            | zero => rw [evenDistEnum_zero, evenDistEnum_zero]
            | succ m =>
              conv => lhs; rw [evenDistEnum]
              have hm1 : ¬(m + 1 = 0) := by omega
              by_cases hlt' : 2 * (b + 1) - 1 < 2 * a
              · simp only [hm1, hlt', ↓reduceIte]
                rw [evenDistEnum]
                simp [show 2 * b < 2 * a by omega]
              · have hm3 : (2 * (b + 1) - 1) % 2 = 1 := by omega
                simp only [hm1, hlt', hm3, ↓reduceIte]
                have hm4 : 2 * (b + 1) - 1 - 1 = 2 * b := by omega
                rw [hm4]
          rw [hodd_step (s + 1)]
          split
          · next hle => simp [hodd_step]; omega
          · simp
        rw [hstep]
        split
        · next hle => rw [ih (s + 1 - 2 * (b + 1)) (by omega)]
        · rfl

def choose7 (u : Nat) : Nat :=
  (u + 8) * (u + 7) * (u + 6) * (u + 5) * (u + 4) * (u + 3) * (u + 2) / 5040

def fallingPow : Nat → Nat → Nat
  | 0, _ => 1
  | j + 1, m => m * fallingPow j (m - 1)

theorem fallingPow_step (j m : Nat) :
    (m + 1) * fallingPow j m = (j + 1) * fallingPow j m + fallingPow (j + 1) m := by
  induction j generalizing m with
  | zero => simp [fallingPow]; omega
  | succ j ih =>
    cases m with
    | zero => simp [fallingPow]
    | succ m =>
      have hrec := ih m
      have hLHS : fallingPow (j + 1) (m + 1) = (m + 1) * fallingPow j m := by
        rw [fallingPow, Nat.add_sub_cancel]
      have hRHS : fallingPow (j + 2) (m + 1) = (m + 1) * fallingPow (j + 1) m := by
        rw [fallingPow, Nat.add_sub_cancel]
      rw [hLHS, hRHS]
      have hA : (m + 1 + 1) * ((m + 1) * fallingPow j m) =
          (m + 1) * ((m + 1) * fallingPow j m) + (m + 1) * fallingPow j m := by
        rw [Nat.add_mul, Nat.one_mul]
      have hB : (j + 1 + 1) * ((m + 1) * fallingPow j m) =
          (m + 1) * ((j + 1) * fallingPow j m) + (m + 1) * fallingPow j m := by
        rw [Nat.add_mul, Nat.one_mul]; ac_rfl
      rw [hA, hB, hrec, Nat.mul_add]
      omega

theorem fact_mul_choose_eq_fallingPow (k n : Nat) :
    fact k * choose n k = fallingPow k n := by
  induction k generalizing n with
  | zero => simp [fact, fallingPow]
  | succ k ih =>
    induction n with
    | zero => simp [choose, fallingPow]
    | succ n ihn =>
      rw [choose_succ_succ, Nat.mul_add]
      have h1 : fact (k + 1) * choose n k = (k + 1) * (fact k * choose n k) := by
        simp only [fact, Nat.mul_assoc]
      rw [h1, ih n, ihn]
      have hfp : fallingPow (k + 1) (n + 1) = (n + 1) * fallingPow k n := by
        rw [fallingPow, Nat.add_sub_cancel]
      rw [hfp, fallingPow_step k n]

theorem choose_eq_choose7_le (u : Nat) : choose (u + 8) 7 ≤ choose7 u := by
  have h7 := fact_mul_choose_eq_fallingPow 7 (u + 8)
  have hf7 : fact 7 = 5040 := rfl
  rw [hf7] at h7
  simp only [fallingPow] at h7
  have h87 : u + 8 - 1 = u + 7 := by omega
  have h76 : u + 7 - 1 = u + 6 := by omega
  have h65 : u + 6 - 1 = u + 5 := by omega
  have h54 : u + 5 - 1 = u + 4 := by omega
  have h43 : u + 4 - 1 = u + 3 := by omega
  have h32 : u + 3 - 1 = u + 2 := by omega
  rw [h87, h76, h65, h54, h43, h32] at h7
  have hprod : (u + 8) * ((u + 7) * ((u + 6) * ((u + 5) * ((u + 4) * ((u + 3) * ((u + 2) * 1)))))) =
      (u + 8) * (u + 7) * (u + 6) * (u + 5) * (u + 4) * (u + 3) * (u + 2) := by
    rw [Nat.mul_one]; ac_rfl
  rw [hprod] at h7
  unfold choose7
  rw [← h7, Nat.mul_div_right _ (by omega : 0 < 5040)]
  exact Nat.le_refl _

end AlanaziParityPartitions
