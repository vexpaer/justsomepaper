/-!
# F₂ Linear Algebra & Off-Diagonal Rank Diagonalization (Theorem 1)

Pure Lean 4.36.0 (zero Mathlib) proof of the algebraic core of our solution to
Harald A. Helfgott's MathOverflow problem `mo-338730` ("Words and ranks"):

If `M : Fin n → Fin n → Bool` has no `(r + 1) × (r + 1)` nonsingular submatrix
over `F₂` with disjoint row and column index sets (`offDiagRankLe M r`), then
there exists a diagonal perturbation `d : Fin n → Bool` such that the row space
of `M + diag d` is spanned by at most `3 * r` vectors (`rankLe (addDiag M d) (3 * r)`).
-/

namespace MO338730Formal

/-- XOR-sum of a list of booleans. -/
def xorList : List Bool → Bool
  | [] => false
  | b :: bs => xor b (xorList bs)

/-- Pointwise XOR of two `F₂` vectors. -/
def vecXor {n : Nat} (u v : Fin n → Bool) : Fin n → Bool :=
  fun j => xor (u j) (v j)

/-- Zero vector in `F₂^n`. -/
def vecZero (n : Nat) : Fin n → Bool :=
  fun _ => false

/-- Standard basis vector `e_i` in `F₂^n`. -/
def stdBasis {n : Nat} (i : Fin n) : Fin n → Bool :=
  fun j => decide (i = j)

/-- Linear combination of a list of vectors with boolean coefficients. -/
def linComb {n : Nat} : List (Bool × (Fin n → Bool)) → (Fin n → Bool)
  | [] => vecZero n
  | (c, v) :: rest => if c then vecXor v (linComb rest) else linComb rest

/-- `v` lies in the `F₂`-span of a list of vectors `B`. -/
def inSpan {n : Nat} (B : List (Fin n → Bool)) (v : Fin n → Bool) : Prop :=
  ∃ cs : List Bool, cs.length = B.length ∧ v = linComb (cs.zip B)

/-- `M + diag d` over `F₂`. -/
def addDiag {n : Nat} (M : Fin n → Fin n → Bool) (d : Fin n → Bool) : Fin n → Fin n → Bool :=
  fun i j => if i = j then xor (M i j) (d i) else M i j

/-- Matrix-vector product `A * x` over `F₂`. -/
def matVec {n : Nat} (A : Fin n → Fin n → Bool) (x : Fin n → Bool) : Fin n → Bool :=
  fun i => xorList ((List.finRange n).map fun j => A i j && x j)

/-- A matrix `A` has `F₂` row-rank at most `s` if all its rows lie in the span of
    some list of at most `s` vectors. -/
def rankLe {n : Nat} (A : Fin n → Fin n → Bool) (s : Nat) : Prop :=
  ∃ B : List (Fin n → Bool), B.length ≤ s ∧ ∀ i : Fin n, inSpan B (A i)

/-- A submatrix `M[I, J]` has linearly independent rows over `F₂` if the only
    coefficient list `cs` of length `I.length` giving `0` on all `j ∈ J` is all-`false`. -/
def submatrixIndep {n : Nat} (M : Fin n → Fin n → Bool) (I J : List (Fin n)) : Prop :=
  ∀ cs : List Bool, cs.length = I.length →
    (∀ j ∈ J, xorList ((cs.zip I).map fun p => p.1 && M p.2 j) = false) →
    ∀ c ∈ cs, c = false

/-- Disjointness of two index lists. -/
def listsDisjoint {α : Type} (I J : List α) : Prop :=
  ∀ x ∈ I, x ∉ J

/-- `M` has off-diagonal `F₂`-rank at most `r`: no disjoint `I, J` of equal length `> r`
    induce a linearly independent submatrix `M[I, J]`. -/
def offDiagRankLe {n : Nat} (M : Fin n → Fin n → Bool) (r : Nat) : Prop :=
  ∀ I J : List (Fin n),
    I.Nodup → J.Nodup → listsDisjoint I J →
    I.length = J.length → submatrixIndep M I J → I.length ≤ r

/-! ### Basic `xor` and `linComb` lemmas -/

theorem xor_assoc_b (a b c : Bool) : xor (xor a b) c = xor a (xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem xor_comm_b (a b : Bool) : xor a b = xor b a := by
  cases a <;> cases b <;> rfl

theorem xor_self_b (a : Bool) : xor a a = false := by
  cases a <;> rfl

theorem xor_false_b (a : Bool) : xor a false = a := by
  cases a <;> rfl

theorem false_xor_b (a : Bool) : xor false a = a := by
  cases a <;> rfl

theorem xorList_append (l1 l2 : List Bool) :
    xorList (l1 ++ l2) = xor (xorList l1) (xorList l2) := by
  induction l1 with
  | nil => simp [xorList]
  | cons b bs ih =>
    simp only [List.cons_append, xorList, ih, xor_assoc_b]

theorem xorList_all_false : ∀ l : List Bool, (∀ b ∈ l, b = false) → xorList l = false
  | [], _ => rfl
  | b :: bs, h => by
    have hb : b = false := h b (List.Mem.head _)
    have hbs : xorList bs = false := xorList_all_false bs (fun x hx => h x (List.Mem.tail _ hx))
    simp [xorList, hb, hbs]

theorem xorList_zipWith_xor : ∀ (l1 l2 : List Bool), l1.length = l2.length →
    xorList (List.zipWith xor l1 l2) = xor (xorList l1) (xorList l2)
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [List.length_cons, Nat.succ.injEq] at h
    simp only [List.zipWith_cons_cons, xorList, xorList_zipWith_xor as bs h]
    cases a <;> cases b <;> cases xorList as <;> cases xorList bs <;> rfl

theorem linComb_eval {n : Nat} (pairs : List (Bool × (Fin n → Bool))) (j : Fin n) :
    linComb pairs j = xorList (pairs.map fun p => p.1 && p.2 j) := by
  induction pairs with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨c, v⟩
    cases c
    · simp [linComb, xorList, ih]
    · simp [linComb, vecXor, xorList, ih]

theorem xorList_zip_xor_aux {α : Type} (f : α → Bool) :
    ∀ (xs : List α) (c1 c2 : List Bool),
      c1.length = xs.length → c2.length = xs.length →
      xorList (((List.zipWith xor c1 c2).zip xs).map fun p => p.1 && f p.2) =
      xor (xorList ((c1.zip xs).map fun p => p.1 && f p.2))
          (xorList ((c2.zip xs).map fun p => p.1 && f p.2))
  | [], [], [], _, _ => rfl
  | x :: xs, a :: as, b :: bs, h1, h2 => by
    simp only [List.length_cons, Nat.succ.injEq] at h1 h2
    simp only [List.zipWith_cons_cons, List.zip_cons_cons, List.map_cons, xorList]
    rw [xorList_zip_xor_aux f xs as bs h1 h2]
    cases a <;> cases b <;> cases f x <;>
      cases xorList ((as.zip xs).map fun p => p.1 && f p.2) <;>
      cases xorList ((bs.zip xs).map fun p => p.1 && f p.2) <;> rfl

theorem eq_of_zipWith_xor_all_false :
    ∀ (c1 c2 : List Bool), c1.length = c2.length →
      (∀ z ∈ List.zipWith xor c1 c2, z = false) → c1 = c2
  | [], [], _, _ => rfl
  | a :: as, b :: bs, hlen, hall => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    have hab : xor a b = false := hall (xor a b) (List.Mem.head _)
    have hEq : a = b := by cases a <;> cases b <;> simp at hab <;> rfl
    have htail : as = bs := eq_of_zipWith_xor_all_false as bs hlen
      (fun z hz => hall z (List.Mem.tail _ hz))
    rw [hEq, htail]

theorem inSpan_zero {n : Nat} (B : List (Fin n → Bool)) : inSpan B (vecZero n) := by
  refine ⟨List.replicate B.length false, by simp, ?_⟩
  funext j
  rw [linComb_eval, vecZero]
  symm
  apply xorList_all_false
  intro b hb
  rw [List.mem_map] at hb
  rcases hb with ⟨⟨c, v⟩, hmem, rfl⟩
  have hc := List.of_mem_zip hmem
  have hcf : c = false := List.eq_of_mem_replicate hc.1
  simp [hcf]

theorem inSpan_xor {n : Nat} {B : List (Fin n → Bool)} {u v : Fin n → Bool}
    (hu : inSpan B u) (hv : inSpan B v) : inSpan B (vecXor u v) := by
  rcases hu with ⟨c1, h1, rfl⟩
  rcases hv with ⟨c2, h2, rfl⟩
  refine ⟨List.zipWith xor c1 c2, by simp [h1, h2], ?_⟩
  funext j
  rw [vecXor, linComb_eval, linComb_eval, linComb_eval]
  exact (xorList_zip_xor_aux (fun w => w j) B c1 c2 h1 h2).symm

theorem inSpan_mem {n : Nat} {B : List (Fin n → Bool)} {v : Fin n → Bool} (hv : v ∈ B) :
    inSpan B v := by
  induction B with
  | nil => cases hv
  | cons w ws ih =>
    cases hv with
    | head =>
      refine ⟨true :: List.replicate ws.length false, by simp, ?_⟩
      funext j
      rw [linComb_eval]
      simp only [List.zip_cons_cons, List.map_cons, xorList, Bool.true_and]
      have hz : xorList (((List.replicate ws.length false).zip ws).map fun p => p.1 && p.2 j) = false := by
        apply xorList_all_false
        intro b hb
        rw [List.mem_map] at hb
        rcases hb with ⟨⟨c, u⟩, hm, rfl⟩
        have hc := (List.of_mem_zip hm).1
        simp [List.eq_of_mem_replicate hc]
      rw [hz, xor_false_b]
    | tail _ hmem =>
      rcases ih hmem with ⟨cs, hlen, heq⟩
      refine ⟨false :: cs, by simp [hlen], ?_⟩
      funext j
      rw [heq, linComb_eval, linComb_eval]
      simp [xorList]

theorem inSpan_mono {n : Nat} {B1 B2 : List (Fin n → Bool)} {v : Fin n → Bool}
    (hsub : ∀ w ∈ B1, inSpan B2 w) (hv : inSpan B1 v) : inSpan B2 v := by
  rcases hv with ⟨cs, hlen, rfl⟩
  induction B1 generalizing cs with
  | nil =>
    cases cs with
    | nil => exact inSpan_zero B2
    | cons _ _ => simp at hlen
  | cons w ws ih =>
    cases cs with
    | nil => simp at hlen
    | cons c cs' =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hrest := ih (fun u hu => hsub u (List.Mem.tail _ hu)) cs' hlen
      simp only [List.zip_cons_cons, linComb]
      cases c
      · exact hrest
      · exact inSpan_xor (hsub w (List.Mem.head _)) hrest

theorem inSpan_append_left {n : Nat} {B1 B2 : List (Fin n → Bool)} {v : Fin n → Bool}
    (hv : inSpan B1 v) : inSpan (B1 ++ B2) v :=
  inSpan_mono (fun _ hw => inSpan_mem (List.mem_append_left B2 hw)) hv

theorem inSpan_append_right {n : Nat} {B1 B2 : List (Fin n → Bool)} {v : Fin n → Bool}
    (hv : inSpan B2 v) : inSpan (B1 ++ B2) v :=
  inSpan_mono (fun _ hw => inSpan_mem (List.mem_append_right B1 hw)) hv

/-! ### Pigeonhole on `F₂^k`: `k` linearly independent vectors in `F₂^k` span `F₂^k` -/

/-- Evaluation of a linear combination of `k` rows of `M` on `J`. -/
def evalOnJ {n : Nat} (M : Fin n → Fin n → Bool) (I J : List (Fin n)) (cs : List Bool) : List Bool :=
  J.map fun j => xorList ((cs.zip I).map fun p => p.1 && M p.2 j)

/-- All `2^k` boolean lists of length `k`. -/
def allBoolLists : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 =>
    (allBoolLists k).map (false :: ·) ++ (allBoolLists k).map (true :: ·)

theorem allBoolLists_length (k : Nat) : (allBoolLists k).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [allBoolLists, ih, Nat.pow_succ]
    omega

theorem mem_allBoolLists : ∀ {k : Nat} (l : List Bool), l.length = k ↔ l ∈ allBoolLists k
  | 0, [] => by simp [allBoolLists]
  | 0, _ :: _ => by simp [allBoolLists]
  | k + 1, [] => by simp [allBoolLists]
  | k + 1, b :: bs => by
    simp only [List.length_cons, Nat.succ.injEq, allBoolLists, List.mem_append, List.mem_map]
    cases b
    · constructor
      · intro h; left; exact ⟨bs, (mem_allBoolLists bs).mp h, rfl⟩
      · rintro (⟨l, hl, heq⟩ | ⟨_, _, heq⟩)
        · cases heq; exact (mem_allBoolLists bs).mpr hl
        · cases heq
    · constructor
      · intro h; right; exact ⟨bs, (mem_allBoolLists bs).mp h, rfl⟩
      · rintro (⟨_, _, heq⟩ | ⟨l, hl, heq⟩)
        · cases heq
        · cases heq; exact (mem_allBoolLists bs).mpr hl

theorem nodup_map_of_inj_on {α β : Type} (L : List α) (f : α → β) (hnd : L.Nodup)
    (hinj : ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) : (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2 (fun x hx y hy => hinj x (List.Mem.tail _ hx) y (List.Mem.tail _ hy))⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨b, hb, hfb⟩
    have hba := hinj b (List.Mem.tail _ hb) a (List.Mem.head _) hfb
    exact hnd.1 (hba ▸ hb)

theorem allBoolLists_nodup : ∀ k : Nat, (allBoolLists k).Nodup
  | 0 => by simp [allBoolLists]
  | k + 1 => by
    have ih := allBoolLists_nodup k
    simp only [allBoolLists, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · exact nodup_map_of_inj_on _ _ ih (fun _ _ _ _ h => (List.cons.inj h).2)
    · exact nodup_map_of_inj_on _ _ ih (fun _ _ _ _ h => (List.cons.inj h).2)
    · intro a ha b hb hab
      rw [List.mem_map] at ha hb
      rcases ha with ⟨_, _, rfl⟩
      rcases hb with ⟨_, _, rfl⟩
      cases hab

theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (A B : List α), A.Nodup → (∀ z ∈ A, z ∈ B) → A.length ≤ B.length
  | [], _, _, _ => Nat.zero_le _
  | a :: as, B, hnd, hs => by
    rw [List.nodup_cons] at hnd
    have haB : a ∈ B := hs a (List.Mem.head _)
    have hsub' : ∀ z ∈ as, z ∈ B.erase a := by
      intro z hz
      have hne : z ≠ a := fun heq => hnd.1 (heq ▸ hz)
      exact (List.mem_erase_of_ne hne).mpr (hs z (List.Mem.tail _ hz))
    have ihle := nodup_length_le_of_subset as (B.erase a) hnd.2 hsub'
    have herase : (B.erase a).length + 1 = B.length := by
      rw [List.length_erase_of_mem haB]
      have hpos : 0 < B.length := List.length_pos_of_mem haB
      omega
    simp only [List.length_cons]
    omega

/-- Pigeonhole surjectivity: an injective function `f : L → L` on a nodup list `L` is surjective. -/
theorem surj_of_inj_on_nodup {α : Type} [DecidableEq α] (L : List α) (hnodup : L.Nodup)
    (f : α → α) (hmem : ∀ x ∈ L, f x ∈ L)
    (hinj : ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) :
    ∀ y ∈ L, ∃ x ∈ L, f x = y := by
  have hmap_nodup : (L.map f).Nodup := nodup_map_of_inj_on L f hnodup hinj
  have hsub : ∀ z ∈ L.map f, z ∈ L := by
    intro z hz
    rw [List.mem_map] at hz
    rcases hz with ⟨x, hx, rfl⟩
    exact hmem x hx
  intro y hy
  have hmem_map : y ∈ L.map f := Classical.byContradiction fun hnot => by
    have hsub2 : ∀ z ∈ L.map f, z ∈ L.erase y := by
      intro z hz
      have hne : z ≠ y := fun heq => hnot (heq ▸ hz)
      exact (List.mem_erase_of_ne hne).mpr (hsub z hz)
    have hle := nodup_length_le_of_subset (L.map f) (L.erase y) hmap_nodup hsub2
    have herase : (L.erase y).length + 1 = L.length := by
      rw [List.length_erase_of_mem hy]
      have hpos : 0 < L.length := List.length_pos_of_mem hy
      omega
    rw [List.length_map] at hle
    omega
  rw [List.mem_map] at hmem_map
  exact hmem_map

theorem map_eq_at_mem {α β : Type} {g1 g2 : α → β} :
    ∀ {L : List α} {x : α}, x ∈ L → L.map g1 = L.map g2 → g1 x = g2 x
  | [], _, hx, _ => nomatch hx
  | a :: as, x, hx, heq => by
    simp only [List.map_cons, List.cons.injEq] at heq
    cases hx with
    | head => exact heq.1
    | tail _ hmem => exact map_eq_at_mem hmem heq.2

/-- If `M[I, J]` is square (`|I| = |J|`) and linearly independent over `F₂`,
    then every target vector `t : Fin n → Bool` restricted to `J` is a linear combination
    of the rows `M[i, J]` (`i ∈ I`). -/
theorem basis_expansion {n : Nat} (M : Fin n → Fin n → Bool) (I J : List (Fin n))
    (hsq : I.length = J.length) (hindep : submatrixIndep M I J) (t : Fin n → Bool) :
    ∃ cs : List Bool, cs.length = I.length ∧
      ∀ j ∈ J, xorList ((cs.zip I).map fun p => p.1 && M p.2 j) = t j := by
  let k := I.length
  let L := allBoolLists k
  let f : List Bool → List Bool := evalOnJ M I J
  have hf_mem : ∀ cs ∈ L, f cs ∈ L := by
    intro cs _
    rw [← mem_allBoolLists]
    simp [f, evalOnJ, hsq, k]
  have hf_inj : ∀ c1 ∈ L, ∀ c2 ∈ L, f c1 = f c2 → c1 = c2 := by
    intro c1 hc1 c2 hc2 heq
    have h1 : c1.length = I.length := (mem_allBoolLists c1).mpr hc1
    have h2 : c2.length = I.length := (mem_allBoolLists c2).mpr hc2
    let diff := List.zipWith xor c1 c2
    have hdiff_len : diff.length = I.length := by simp [diff, h1, h2]
    have hdiff_zero : ∀ j ∈ J, xorList ((diff.zip I).map fun p => p.1 && M p.2 j) = false := by
      intro j hj
      have hj_eq : xorList ((c1.zip I).map fun p => p.1 && M p.2 j) =
                   xorList ((c2.zip I).map fun p => p.1 && M p.2 j) :=
        map_eq_at_mem hj heq
      rw [xorList_zip_xor_aux (fun x => M x j) I c1 c2 h1 h2, hj_eq, xor_self_b]
    have hall := hindep diff hdiff_len hdiff_zero
    exact eq_of_zipWith_xor_all_false c1 c2 (by omega) hall
  let target := J.map t
  have htarget_mem : target ∈ L := by
    rw [← mem_allBoolLists]
    simp [target, hsq, k]
  rcases surj_of_inj_on_nodup L (allBoolLists_nodup k) f hf_mem hf_inj target htarget_mem with
    ⟨cs, hcs_mem, hcs_eq⟩
  refine ⟨cs, (mem_allBoolLists cs).mpr hcs_mem, ?_⟩
  intro j hj
  exact map_eq_at_mem hj hcs_eq

/-- Existence of a maximal disjoint independent pair `(I, J)` when `offDiagRankLe M r`. -/
theorem exists_maximal_indep {n r : Nat} (M : Fin n → Fin n → Bool) (hr : offDiagRankLe M r) :
    ∃ I J : List (Fin n),
      I.Nodup ∧ J.Nodup ∧ listsDisjoint I J ∧ I.length = J.length ∧ I.length ≤ r ∧
      submatrixIndep M I J ∧
      ∀ u v : Fin n, u ≠ v → u ∉ I → u ∉ J → v ∉ I → v ∉ J →
        ¬ submatrixIndep M (u :: I) (v :: J) := by
  have hrec : ∀ d : Nat, ∀ m : Nat, m + d = r →
      (∃ I J : List (Fin n), I.Nodup ∧ J.Nodup ∧ listsDisjoint I J ∧
        I.length = J.length ∧ I.length = m ∧ submatrixIndep M I J) →
      ∃ I J : List (Fin n),
        I.Nodup ∧ J.Nodup ∧ listsDisjoint I J ∧ I.length = J.length ∧ I.length ≤ r ∧
        submatrixIndep M I J ∧
        ∀ u v : Fin n, u ≠ v → u ∉ I → u ∉ J → v ∉ I → v ∉ J →
          ¬ submatrixIndep M (u :: I) (v :: J) := by
    intro d
    induction d with
    | zero =>
      intro m hmr ⟨I, J, hIn, hJn, hdisj, hsq, hlen, hind⟩
      refine ⟨I, J, hIn, hJn, hdisj, hsq, by omega, hind, ?_⟩
      intro u v huv huI huJ hvI hvJ hind'
      have hdisj' : listsDisjoint (u :: I) (v :: J) := by
        intro x hx hx2
        cases hx with
        | head =>
          cases hx2 with
          | head => exact huv rfl
          | tail _ hm => exact huJ hm
        | tail _ hm =>
          cases hx2 with
          | head => exact hvI hm
          | tail _ hm2 => exact hdisj x hm hm2
      have hle := hr (u :: I) (v :: J) (List.nodup_cons.mpr ⟨huI, hIn⟩)
        (List.nodup_cons.mpr ⟨hvJ, hJn⟩) hdisj' (by simp [hsq]) hind'
      simp only [List.length_cons] at hle
      omega
    | succ d ih =>
      intro m hmr ⟨I, J, hIn, hJn, hdisj, hsq, hlen, hind⟩
      by_cases hex2 : ∃ u v : Fin n, u ≠ v ∧ u ∉ I ∧ u ∉ J ∧ v ∉ I ∧ v ∉ J ∧
          submatrixIndep M (u :: I) (v :: J)
      · rcases hex2 with ⟨u, v, huv, huI, huJ, hvI, hvJ, hind'⟩
        have hdisj' : listsDisjoint (u :: I) (v :: J) := by
          intro x hx hx2
          cases hx with
          | head =>
            cases hx2 with
            | head => exact huv rfl
            | tail _ hm => exact huJ hm
          | tail _ hm =>
            cases hx2 with
            | head => exact hvI hm
            | tail _ hm2 => exact hdisj x hm hm2
        exact ih (m + 1) (by omega) ⟨u :: I, v :: J, List.nodup_cons.mpr ⟨huI, hIn⟩,
          List.nodup_cons.mpr ⟨hvJ, hJn⟩, hdisj', by simp [hsq], by simp [hlen], hind'⟩
      · refine ⟨I, J, hIn, hJn, hdisj, hsq, by omega, hind, ?_⟩
        intro u v huv huI huJ hvI hvJ hind'
        exact hex2 ⟨u, v, huv, huI, huJ, hvI, hvJ, hind'⟩
  have hbase : ∃ I J : List (Fin n), I.Nodup ∧ J.Nodup ∧ listsDisjoint I J ∧
      I.length = J.length ∧ I.length = 0 ∧ submatrixIndep M I J := by
    refine ⟨[], [], List.nodup_nil, List.nodup_nil, ?_, rfl, rfl, ?_⟩
    · intro x hx; cases hx
    · intro cs hlen _ c hc
      cases cs with
      | nil => cases hc
      | cons _ _ => simp at hlen
  exact hrec r 0 (Nat.zero_add r) hbase

theorem linComb_map_eval {n : Nat} (A : Fin n → Fin n → Bool) (v : Fin n) :
    ∀ (I : List (Fin n)) (cs : List Bool), cs.length = I.length →
      linComb (cs.zip (I.map A)) v = xorList ((cs.zip I).map fun p => p.1 && A p.2 v)
  | [], [], _ => rfl
  | x :: xs, a :: as, hlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    rw [linComb_eval]
    simp only [List.map_cons, List.zip_cons_cons, xorList]
    have ih := linComb_map_eval A v xs as hlen
    rw [linComb_eval] at ih
    rw [ih]

/-- **Theorem 1 (Schur Complement Diagonalization over `F₂`)**:
    If every disjoint-index submatrix of `M : Fin n → Fin n → Bool` has `F₂`-rank `≤ r`,
    then there exists a diagonal vector `d : Fin n → Bool` such that `M + diag d`
    has `F₂`-rank at most `3 * r`. -/
theorem offDiagRankLe_implies_diag_rankLe {n r : Nat} (M : Fin n → Fin n → Bool)
    (hr : offDiagRankLe M r) :
    ∃ d : Fin n → Bool, rankLe (addDiag M d) (3 * r) := by
  rcases exists_maximal_indep M hr with ⟨I, J, hIn, hJn, hdisj, hsq, hIr, hind, hmax⟩
  have hexp : ∀ u : Fin n, ∃ cs : List Bool, cs.length = I.length ∧
      ∀ j ∈ J, xorList ((cs.zip I).map fun p => p.1 && M p.2 j) = M u j :=
    fun u => basis_expansion M I J hsq hind (M u)
  let coeff : Fin n → List Bool := fun u => Classical.choose (hexp u)
  have hcoeff_len : ∀ u, (coeff u).length = I.length :=
    fun u => (Classical.choose_spec (hexp u)).1
  have hcoeff_J : ∀ u, ∀ j ∈ J,
      xorList (((coeff u).zip I).map fun p => p.1 && M p.2 j) = M u j :=
    fun u => (Classical.choose_spec (hexp u)).2
  have hschur : ∀ u v : Fin n, u ≠ v → u ∉ I → u ∉ J → v ∉ I → v ∉ J →
      M u v = xorList (((coeff u).zip I).map fun p => p.1 && M p.2 v) := by
    intro u v huv huI huJ hvI hvJ
    have hnot := hmax u v huv huI huJ hvI hvJ
    unfold submatrixIndep at hnot
    have hex_rel : ∃ (c0 : Bool) (cs : List Bool), cs.length = I.length ∧
        (∀ j ∈ v :: J, xor (c0 && M u j) (xorList ((cs.zip I).map fun p => p.1 && M p.2 j)) = false) ∧
        (c0 = true ∨ ∃ c ∈ cs, c = true) :=
      Classical.byContradiction fun hnone => hnot fun full hflen hzero c hc => by
        cases full with
        | nil => simp at hflen
        | cons c0 cs =>
          simp only [List.length_cons, Nat.succ.injEq] at hflen
          have hzero' : ∀ j ∈ v :: J,
              xor (c0 && M u j) (xorList ((cs.zip I).map fun p => p.1 && M p.2 j)) = false :=
            fun j hj => hzero j hj
          cases hcb : c
          · rfl
          · exfalso
            apply hnone
            refine ⟨c0, cs, hflen, hzero', ?_⟩
            cases hc with
            | head => left; exact hcb
            | tail _ hm => right; exact ⟨c, hm, hcb⟩
    rcases hex_rel with ⟨c0, cs, hcslen, hzero, hnt⟩
    have hc0 : c0 = true := by
      cases hc0b : c0
      · exfalso
        have hzeroJ : ∀ j ∈ J, xorList ((cs.zip I).map fun p => p.1 && M p.2 j) = false := by
          intro j hj
          have hz := hzero j (List.Mem.tail _ hj)
          simp [hc0b] at hz
          exact hz
        have hall := hind cs hcslen hzeroJ
        rcases hnt with hfalse | ⟨c, hc, hct⟩
        · simp [hc0b] at hfalse
        · have := hall c hc; simp [hct] at this
      · rfl
    have hcs_eq : cs = coeff u := by
      let diff := List.zipWith xor cs (coeff u)
      have hdiff_len : diff.length = I.length := by simp [diff, hcslen, hcoeff_len u]
      have hdiff_zero : ∀ j ∈ J, xorList ((diff.zip I).map fun p => p.1 && M p.2 j) = false := by
        intro j hj
        have hz := hzero j (List.Mem.tail _ hj)
        simp only [hc0, Bool.true_and] at hz
        have hcsJ : xorList ((cs.zip I).map fun p => p.1 && M p.2 j) = M u j := by
          cases hx : xorList ((cs.zip I).map fun p => p.1 && M p.2 j) <;>
            cases hm : M u j <;> simp [hx, hm] at hz ⊢
        rw [xorList_zip_xor_aux (fun x => M x j) I cs (coeff u) hcslen (hcoeff_len u),
            hcsJ, hcoeff_J u j hj, xor_self_b]
      have hall := hind diff hdiff_len hdiff_zero
      exact eq_of_zipWith_xor_all_false cs (coeff u) (by rw [hcslen, hcoeff_len u]) hall
    have hzv := hzero v (List.Mem.head _)
    simp only [hc0, Bool.true_and, hcs_eq] at hzv
    cases hm : M u v <;> cases hx : xorList (((coeff u).zip I).map fun p => p.1 && M p.2 v) <;>
      simp [hm, hx] at hzv ⊢
  let d : Fin n → Bool := fun u =>
    if u ∈ I ∨ u ∈ J then false
    else xor (M u u) (xorList (((coeff u).zip I).map fun p => p.1 && M p.2 u))
  refine ⟨d, ?_⟩
  let A := addDiag M d
  let B : List (Fin n → Bool) := I.map A ++ J.map A ++ I.map stdBasis
  refine ⟨B, ?_, ?_⟩
  · simp only [B, List.length_append, List.length_map, hsq]
    omega
  · intro u
    by_cases huI : u ∈ I
    · exact inSpan_append_left (inSpan_append_left (inSpan_mem (List.mem_map_of_mem huI)))
    · by_cases huJ : u ∈ J
      · exact inSpan_append_left (inSpan_append_right (inSpan_mem (List.mem_map_of_mem huJ)))
      · let linI : Fin n → Bool := linComb ((coeff u).zip (I.map A))
        have hlinI_span : inSpan B linI := by
          apply inSpan_append_left
          apply inSpan_append_left
          exact ⟨coeff u, by simp [hcoeff_len u], rfl⟩
        have hagree : ∀ v : Fin n, v ∉ I → A u v = linI v := by
          intro v hvI
          dsimp only [linI]
          rw [linComb_map_eval A v I (coeff u) (hcoeff_len u)]
          have hAxM : ((coeff u).zip I).map (fun p => p.1 && A p.2 v) =
                      ((coeff u).zip I).map (fun p => p.1 && M p.2 v) := by
            apply List.map_congr_left
            intro p hp
            have hxI : p.2 ∈ I := (List.of_mem_zip hp).2
            have hne : p.2 ≠ v := fun heq => hvI (heq ▸ hxI)
            simp [A, addDiag, hne]
          rw [hAxM]
          by_cases hvJ : v ∈ J
          · have hne : u ≠ v := fun heq => huJ (heq ▸ hvJ)
            simp only [A, addDiag, hne, ite_false]
            exact (hcoeff_J u v hvJ).symm
          · by_cases huv : u = v
            · subst huv
              have hnotIJ : ¬ (u ∈ I ∨ u ∈ J) := fun h => h.elim huI huJ
              simp only [A, addDiag, ite_true, d, hnotIJ, ite_false]
              cases M u u <;>
                cases xorList (((coeff u).zip I).map fun p => p.1 && M p.2 u) <;> rfl
            · simp only [A, addDiag, huv, ite_false]
              exact hschur u v huv huI huJ hvI hvJ
        let rem := vecXor (A u) linI
        have hrem_span : inSpan (I.map stdBasis) rem := by
          refine ⟨I.map rem, by simp, ?_⟩
          funext v
          rw [linComb_eval]
          have hcalc : ∀ (L : List (Fin n)), L.Nodup →
              xorList (((L.map rem).zip (L.map stdBasis)).map fun p => p.1 && p.2 v) =
              if v ∈ L then rem v else false := by
            intro L hnd
            induction L with
            | nil => simp [xorList]
            | cons x xs ih =>
              rw [List.nodup_cons] at hnd
              simp only [List.map_cons, List.zip_cons_cons, xorList, ih hnd.2]
              by_cases hxv : x = v
              · subst hxv
                have hnot : x ∉ xs := hnd.1
                simp [stdBasis, hnot]
              · have hne : decide (x = v) = false := by simp [hxv]
                simp [stdBasis, hne, List.mem_cons, Ne.symm hxv]
          rw [hcalc I hIn]
          by_cases hvI : v ∈ I
          · simp [hvI]
          · simp only [hvI, ite_false, rem, vecXor, hagree v hvI, xor_self_b]
        have hAu : A u = vecXor linI rem := by
          funext v
          simp only [rem, vecXor]
          cases A u v <;> cases linI v <;> rfl
        change inSpan B (A u)
        rw [hAu]
        exact inSpan_xor hlinI_span (inSpan_append_right hrem_span)

end MO338730Formal

#print axioms MO338730Formal.offDiagRankLe_implies_diag_rankLe
