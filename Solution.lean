module
public import Defs

@[expose] public section

open Filter Topology BigOperators

namespace FlattenGame

/-- Exact shift bijection: partitions of `n` into `k` parts with smallest part `≥ m`
have cardinality `p_{≤ k}(n - k * m)` (and `0` if `k * m > n`). -/
theorem card_partsEq_minPart_ge (n k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    ((partsEq n k).filter (fun l => m ≤ minPart l)).card =
      if k * m ≤ n then (partsLe (n - k * m) k).card else 0 := by
  split_ifs with hkm
  · symm
    refine Finset.card_bij (fun l _ => addMToAll k m l) ?_ ?_ ?_
    · intro l hl
      rw [mem_partsLe_iff] at hl
      rw [Finset.mem_filter, mem_partsEq_iff]
      refine ⟨⟨addMToAll_isPart hm hl.1 hl.2.2, ?_, addMToAll_length k m hl.2.2⟩,
        addMToAll_minPart_ge hk hl.2.2⟩
      rw [addMToAll_sum k m hl.2.2, hl.2.1]; omega
    · intro l1 hl1 l2 hl2 heq
      rw [mem_partsLe_iff] at hl1 hl2
      have h1 := subMFromAll_addMToAll (m := m) hl1.1 hl1.2.2
      have h2 := subMFromAll_addMToAll (m := m) hl2.1 hl2.2.2
      rw [← h1, ← h2, heq]
    · intro l hl
      rw [Finset.mem_filter, mem_partsEq_iff] at hl
      refine ⟨subMFromAll m l, ?_, addMToAll_subMFromAll hl.1.1 hl.1.2.2 hl.2⟩
      rw [mem_partsLe_iff]
      refine ⟨subMFromAll_isPart hl.1.1, ?_, (subMFromAll_length_le l).trans_eq hl.1.2.2⟩
      rw [subMFromAll_sum hl.1.1 hl.1.2.2 hl.2, hl.1.2.1]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro l hl hmin
    rw [mem_partsEq_iff] at hl
    have hsum := len_mul_minPart_le_sum hl.1
    rw [hl.2.1, hl.2.2] at hsum
    have : k * m ≤ n := le_trans (Nat.mul_le_mul_left k hmin) hsum
    omega

/-- In particular, `|P(n, k) \ P(n, k - 1)| = p_{≤ k}(n - k)` for `1 ≤ k ≤ n`. -/
lemma card_partsEq_eq_partsLe (n k : ℕ) (hk : 1 ≤ k) :
    (partsEq n k).card = if k ≤ n then (partsLe (n - k) k).card else 0 := by
  have h := card_partsEq_minPart_ge n k 1 hk (by omega)
  have hf : (partsEq n k).filter (fun l => 1 ≤ minPart l) = partsEq n k := by
    apply Finset.filter_true_of_mem
    intro l hl
    rw [mem_partsEq_iff] at hl
    exact minPart_pos hl.1 (by intro he; simp [he] at hl; omega)
  simpa [hf] using h

/-! ### 5. Exact P-Position Counts (Hida Section 4, Q1a & Q1b) -/

/-- For `n ≥ 1`, `k ≥ 1`, and `l ∈ partsEq n k`, `IsPPos l` holds iff `⌊c_k * n⌋ + 1 ≤ minPart l`. -/
lemma isPPos_iff_floor_le {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) {l : List ℕ} (hl : l ∈ partsEq n k) :
    IsPPos l ↔ Nat.floor (cThresh k * (n : ℝ)) + 1 ≤ minPart l := by
  rw [mem_partsEq_iff] at hl
  have hne : l ≠ [] := by intro h; simp [h] at hl; omega
  rw [flatten_isPPos_iff hl.1 hne, hl.2.1, hl.2.2]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [lt_div_iff₀ hn_pos]
  have hnn : 0 ≤ cThresh k * (n : ℝ) := mul_nonneg (le_of_lt (cThresh_pos k hk)) (le_of_lt hn_pos)
  constructor
  · intro hlt
    have hfl : Nat.floor (cThresh k * (n : ℝ)) < minPart l :=
      (Nat.floor_lt hnn).mpr hlt
    omega
  · intro hle
    have hlt : Nat.floor (cThresh k * (n : ℝ)) < minPart l := by omega
    exact (Nat.floor_lt hnn).mp hlt

/-- Theorem (Exact count of P-positions in `P(n, k) \ P(n, k - 1)`):
For all `n ≥ 1` and `k ≥ 1`,
`#((partsEq n k).filter IsPPos) = p_{≤ k}(n - k * (⌊c_k * n⌋ + 1))` (or `0` if negative). -/
theorem card_ppos_partsEq (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ((partsEq n k).filter (fun l => @decide (IsPPos l) (Classical.propDecidable _))).card =
      if k * (Nat.floor (cThresh k * (n : ℝ)) + 1) ≤ n
      then (partsLe (n - k * (Nat.floor (cThresh k * (n : ℝ)) + 1)) k).card
      else 0 := by
  have heq : (partsEq n k).filter (fun l => @decide (IsPPos l) (Classical.propDecidable _)) =
      (partsEq n k).filter (fun l => Nat.floor (cThresh k * (n : ℝ)) + 1 ≤ minPart l) := by
    apply Finset.filter_congr
    intro l hl
    simp only [decide_eq_true_eq]
    exact isPPos_iff_floor_le hn hk hl
  rw [heq]
  exact card_partsEq_minPart_ge n k (Nat.floor (cThresh k * (n : ℝ)) + 1) hk (by omega)

/-- Decomposition of `partsLe n k` into disjoint `partsEq n j` for `1 ≤ j ≤ k` (when `n ≥ 1`). -/
lemma partsLe_eq_biUnion_partsEq (n k : ℕ) (hn : 1 ≤ n) :
    partsLe n k = (Finset.Icc 1 k).biUnion (partsEq n) := by
  ext l
  simp only [mem_partsLe_iff, Finset.mem_biUnion, Finset.mem_Icc, mem_partsEq_iff]
  constructor
  · rintro ⟨hp, hs, hl⟩
    have hpos : 1 ≤ l.length := by
      cases l with
      | nil => simp at hs; omega
      | cons _ _ => simp
    exact ⟨l.length, ⟨hpos, hl⟩, hp, hs, rfl⟩
  · rintro ⟨j, ⟨_, hjk⟩, hp, hs, rfl⟩
    exact ⟨hp, hs, hjk⟩

lemma pairwiseDisjoint_partsEq (n : ℕ) :
    Set.PairwiseDisjoint (↑(Finset.Icc 1 n) : Set ℕ) (partsEq n) := by
  intro i _ j _ hij
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro l h1 h2
  rw [mem_partsEq_iff] at h1 h2
  exact hij (h1.2.2.symm.trans h2.2.2)

/-- Theorem (Exact count of P-positions in `P(n, k)`): -/
theorem card_ppos_partsLe (n k : ℕ) (hn : 1 ≤ n) :
    ((partsLe n k).filter (fun l => @decide (IsPPos l) (Classical.propDecidable _))).card =
      ∑ j ∈ Finset.Icc 1 k,
        if j * (Nat.floor (cThresh j * (n : ℝ)) + 1) ≤ n
        then (partsLe (n - j * (Nat.floor (cThresh j * (n : ℝ)) + 1)) j).card
        else 0 := by
  have hfilt : (partsLe n k).filter (fun l => @decide (IsPPos l) (Classical.propDecidable _)) =
      (Finset.Icc 1 k).biUnion (fun j => (partsEq n j).filter (fun l => @decide (IsPPos l) (Classical.propDecidable _))) := by
    rw [partsLe_eq_biUnion_partsEq n k hn]
    ext l; simp only [Finset.mem_filter, Finset.mem_biUnion]; tauto
  rw [hfilt]
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    exact card_ppos_partsEq n j hn hj.1
  · intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro l h1 h2
    rw [Finset.mem_filter, mem_partsEq_iff] at h1 h2
    exact hij (h1.1.2.2.symm.trans h2.1.2.2)

/-- Theorem (Exact count of P-positions in `P(n)`, all partitions of `n`): -/
theorem card_ppos_partsAll (n : ℕ) (hn : 1 ≤ n) :
    ((partsAll n).filter (fun l => @decide (IsPPos l) (Classical.propDecidable _))).card =
      ∑ j ∈ Finset.Icc 1 n,
        if j * (Nat.floor (cThresh j * (n : ℝ)) + 1) ≤ n
        then (partsLe (n - j * (Nat.floor (cThresh j * (n : ℝ)) + 1)) j).card
        else 0 :=
  card_ppos_partsLe n n hn

/-! ### 6. Elementary Two-Sided Binomial Sandwich and Asymptotic of `p_{≤ k}(m)` -/

/-- Weak compositions of `m` into `k` nonnegative parts: `Fin k → ℕ` summing to `m`. -/
def weakComps (k m : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset (fun _ : Fin k => Finset.range (m + 1))).filter (fun f => ∑ i, f i = m)

lemma mem_weakComps_iff (k m : ℕ) (f : Fin k → ℕ) :
    f ∈ weakComps k m ↔ ∑ i, f i = m := by
  unfold weakComps
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · exact And.right
  · intro h
    refine ⟨fun i => ?_, h⟩
    rw [Finset.mem_range]
    have hle : f i ≤ ∑ j, f j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega

/-- Stars-and-bars cardinality: `|weakComps k m| = choose (m + k - 1) (k - 1)` for `k ≥ 1`. -/
lemma card_weakComps (k m : ℕ) (hk : 1 ≤ k) :
    (weakComps k m).card = Nat.choose (m + k - 1) (k - 1) := by
  cases k with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel]
    induction k generalizing m with
    | zero =>
      -- `Fin 1 → ℕ` summing to `m` has cardinality `1`
      have h1 : weakComps 1 m = {fun _ => m} := by
        ext f
        rw [mem_weakComps_iff, Finset.mem_singleton]
        constructor
        · intro h; ext i; fin_cases i; simpa using h
        · rintro rfl; simp
      rw [h1, Finset.card_singleton, Nat.choose_zero_right]
    | succ k ih =>
      -- Partition `weakComps (k + 2) m` by the last coordinate `a = f (Fin.last (k + 1)) ∈ {0, ..., m}`
      have hpart : (weakComps (k + 2) m).card =
          ∑ a ∈ Finset.range (m + 1), (weakComps (k + 1) (m - a)).card := by
        have hbi : weakComps (k + 2) m = (Finset.range (m + 1)).biUnion
            (fun a => (weakComps (k + 1) (m - a)).image (fun g => Fin.snoc g a)) := by
          ext f
          simp only [mem_weakComps_iff, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
          constructor
          · intro hsum
            have ha_le : f (Fin.last (k + 1)) ≤ m := by
              have := Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (Fin.last (k + 1)))
              omega
            refine ⟨f (Fin.last (k + 1)), by omega, Fin.init f, ?_, Fin.snoc_init_self f⟩
            have hsn := Fin.sum_univ_castSucc f
            rw [hsum] at hsn
            unfold Fin.init; omega
          · rintro ⟨a, ha, g, hg, rfl⟩
            rw [Fin.sum_univ_castSucc]
            simp only [Fin.snoc_castSucc, Fin.snoc_last]
            omega
        rw [hbi, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.card_image_of_injective]
          intro g1 g2 heq
          ext i
          have := congrFun heq i.castSucc
          simpa using this
        · intro a _ b _ hab
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro f h1 h2
          rw [Finset.mem_image] at h1 h2
          rcases h1 with ⟨g1, _, rfl⟩
          rcases h2 with ⟨g2, _, heq⟩
          have := congrFun heq (Fin.last (k + 1))
          simp at this
          exact hab this.symm
      rw [hpart]
      have hsum_eq : ∑ a ∈ Finset.range (m + 1), (weakComps (k + 1) (m - a)).card =
          ∑ r ∈ Finset.range (m + 1), Nat.choose (r + k) k := by
        have h1 : ∑ a ∈ Finset.range (m + 1), (weakComps (k + 1) (m - a)).card =
            ∑ a ∈ Finset.range (m + 1), Nat.choose ((m - a) + k) k :=
          Finset.sum_congr rfl fun a _ => by simpa [Nat.add_sub_cancel] using ih (m - a)
        rw [h1, ← Finset.sum_range_reflect (fun r => Nat.choose (r + k) k) (m + 1)]
        refine Finset.sum_congr rfl fun a _ => ?_
        rfl
      rw [hsum_eq]
      clear hpart hsum_eq ih
      have hgoal : ∑ r ∈ Finset.range (m + 1), Nat.choose (r + k) k = Nat.choose (m + k + 1) (k + 1) := by
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_range_succ, ihm]
          have h1 : m + 1 + k = m + k + 1 := by omega
          rw [h1, Nat.choose_succ_succ (m + k + 1) k]
          ring
      simpa [show m + (k + 1 + 1) - 1 = m + k + 1 by omega] using hgoal

/-- Pad a partition `l ∈ partsLe m k` with zeros to a `Fin k → ℕ` tuple (weakly decreasing). -/
def padToFin (k : ℕ) (l : List ℕ) : Fin k → ℕ :=
  fun i => l.getD i.1 0

/-- Sort a `Fin k → ℕ` tuple in descending order and drop zeros to get a partition in `partsLe m k`. -/
def sortToPart {k : ℕ} (f : Fin k → ℕ) : List ℕ :=
  ((List.ofFn f).mergeSort (· ≥ ·)).filter (· > 0)

lemma sortToPart_mem_partsLe {k m : ℕ} {f : Fin k → ℕ} (hf : f ∈ weakComps k m) :
    sortToPart f ∈ partsLe m k := by
  rw [mem_partsLe_iff]
  unfold sortToPart
  have hsort : ((List.ofFn f).mergeSort (· ≥ ·)).Pairwise (· ≥ ·) :=
    (List.pairwise_mergeSort (le := fun a b => decide (a ≥ b))
      (fun a b c h1 h2 => by simp at h1 h2 ⊢; omega)
      (fun a b => by simp; omega)
      (List.ofFn f)).imp (fun h => by simpa using h)
  refine ⟨⟨hsort.filter _, fun x hx => by rw [List.mem_filter] at hx; simpa using hx.2⟩, ?_, ?_⟩
  · have hperm : List.Perm ((List.ofFn f).mergeSort (· ≥ ·)) (List.ofFn f) := List.mergeSort_perm _ _
    have hsum_drop : ∀ (t : List ℕ), (t.filter (· > 0)).sum = t.sum := by
      intro t
      induction t with
      | nil => simp
      | cons a r ih =>
        by_cases ha : 0 < a
        · simp [ha, ih]
        · have : a = 0 := by omega
          subst this; simp [ih]
    rw [hsum_drop, hperm.sum_eq, List.sum_ofFn]
    exact (mem_weakComps_iff k m f).mp hf
  · exact le_trans (List.length_filter_le _ _) (by simp)

lemma sortToPart_perm_exists {k m : ℕ} {f : Fin k → ℕ} (hf : f ∈ weakComps k m) :
    ∃ σ : Equiv.Perm (Fin k), f = padToFin k (sortToPart f) ∘ σ := by
  set l := sortToPart f
  have hl : l ∈ partsLe m k := sortToPart_mem_partsLe hf
  rw [mem_partsLe_iff] at hl
  have hperm1 : List.Perm (List.ofFn f) ((List.ofFn f).mergeSort (· ≥ ·)) := (List.mergeSort_perm _ _).symm
  -- The sorted list is `l ++ List.replicate (k - l.length) 0 = List.ofFn (padToFin k l)`!
  have hsorted_eq : (List.ofFn f).mergeSort (· ≥ ·) = List.ofFn (padToFin k l) := by
    have hsort : ((List.ofFn f).mergeSort (· ≥ ·)).Pairwise (· ≥ ·) :=
      (List.pairwise_mergeSort (le := fun a b => decide (a ≥ b))
        (fun a b c h1 h2 => by simp at h1 h2 ⊢; omega)
        (fun a b => by simp; omega)
        (List.ofFn f)).imp (fun h => by simpa using h)
    have hlen : ((List.ofFn f).mergeSort (· ≥ ·)).length = k := by simp
    have hsplit : ∀ (t : List ℕ), t.Pairwise (· ≥ ·) →
        t = t.filter (· > 0) ++ List.replicate (t.length - (t.filter (· > 0)).length) 0 := by
      intro t
      induction t with
      | nil => intros; simp
      | cons a r ih =>
        intro hs
        have hp := List.pairwise_cons.mp hs
        by_cases ha : 0 < a
        · have hf_cons : (a :: r).filter (· > 0) = a :: r.filter (· > 0) := by simp [ha]
          rw [hf_cons]
          simp only [List.length_cons, Nat.add_sub_add_right, List.cons_append]
          congr 1; exact ih hp.2
        · have ha0 : a = 0 := by omega
          subst ha0
          have hall0 : ∀ x ∈ (0 :: r), x = 0 := by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · rfl
            · have := hp.1 x hx'; omega
          have hf0 : (0 :: r).filter (· > 0) = [] := by
            rw [List.filter_eq_nil_iff]; intro x hx; simp [hall0 x hx]
          rw [hf0, List.length_nil, Nat.sub_zero, List.nil_append]
          exact List.eq_replicate_iff.mpr ⟨rfl, hall0⟩
    have h1 := hsplit _ hsort
    rw [hlen] at h1
    change (List.ofFn f).mergeSort (· ≥ ·) = l ++ List.replicate (k - l.length) 0 at h1
    rw [h1]
    apply List.ext_getElem (by simp [Nat.add_sub_of_le hl.2.2])
    intro i hi1 hi2
    rw [List.getElem_ofFn]
    unfold padToFin
    by_cases hil : i < l.length
    · rw [List.getElem_append_left hil, list_getD_eq_getElem hil]
    · rw [List.getElem_append_right (by omega), List.getElem_replicate]
      simp [List.getD, hil]
  rw [hsorted_eq] at hperm1
  -- Build `σ : Equiv.Perm (Fin k)` via fiber cardinalities from `hperm1.count_eq`!
  set g : Fin k → ℕ := padToFin k l
  have hcount_eq : ∀ a : ℕ, Fintype.card {i : Fin k // f i = a} = Fintype.card {j : Fin k // g j = a} := by
    intro a
    have h1 : ∀ h : Fin k → ℕ, (List.ofFn h).count a = Fintype.card {i : Fin k // h i = a} := by
      intro h
      rw [List.count_eq_length_filter, Fintype.card_subtype]
      have hfin : ((List.ofFn h).filter (· == a)).length =
          (Finset.univ.filter (fun i : Fin k => h i = a)).card := by
        have hlen_f : ((List.ofFn h).filter (· == a)).length =
            ((List.finRange k).filter (fun i => h i == a)).length := by
          rw [List.ofFn_eq_map, List.filter_map, List.length_map]
          rfl
        rw [hlen_f]
        have hnodup : ((List.finRange k).filter (fun i => h i == a)).Nodup :=
          (List.nodup_finRange k).filter _
        rw [← List.toFinset_card_of_nodup hnodup]
        congr 1; ext i; simp
      exact hfin
    rw [← h1 f, ← h1 g]
    exact hperm1.count_eq a
  let e : ∀ a : ℕ, {i : Fin k // f i = a} ≃ {j : Fin k // g j = a} :=
    fun a => Fintype.equivOfCardEq (hcount_eq a)
  let σ : Equiv.Perm (Fin k) :=
    (Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv g))
  refine ⟨σ, ?_⟩
  ext i
  change f i = g (σ i)
  have hmem : g (σ i) = f i := (e (f i) ⟨i, rfl⟩).2
  exact hmem.symm

/-- Theorem (Elementary Erdős–Lehner Two-Sided Binomial Sandwich):
For every `k ≥ 1` and `m ≥ 0`,
`choose (m + k - 1) (k - 1) ≤ k! * p_{≤ k}(m) ≤ choose (m + k*(k+1)/2 - 1) (k - 1)`. -/
theorem partsLe_card_bounds (k m : ℕ) (hk : 1 ≤ k) :
    Nat.choose (m + k - 1) (k - 1) ≤ k.factorial * (partsLe m k).card ∧
    k.factorial * (partsLe m k).card ≤ Nat.choose (m + k * (k + 1) / 2 - 1) (k - 1) := by
  constructor
  · -- Lower bound: `weakComps k m` is covered by the image of `(partsLe m k) ×ˢ Perm (Fin k)`!
    rw [← card_weakComps k m hk]
    have hsub : weakComps k m ⊆
        ((partsLe m k) ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin k)))).image
          (fun p => padToFin k p.1 ∘ p.2) := by
      intro f hf
      rw [Finset.mem_image]
      obtain ⟨σ, hσ⟩ := sortToPart_perm_exists hf
      exact ⟨(sortToPart f, σ), Finset.mem_product.mpr ⟨sortToPart_mem_partsLe hf, Finset.mem_univ _⟩, hσ.symm⟩
    calc (weakComps k m).card
        ≤ (((partsLe m k) ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin k)))).image
            (fun p => padToFin k p.1 ∘ p.2)).card := Finset.card_le_card hsub
      _ ≤ ((partsLe m k) ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin k)))).card := Finset.card_image_le
      _ = (partsLe m k).card * Fintype.card (Equiv.Perm (Fin k)) := Finset.card_product _ _
      _ = k.factorial * (partsLe m k).card := by rw [Fintype.card_perm, Fintype.card_fin, mul_comm]
  · -- Upper bound: staircase shift `(l, σ) ↦ (fun i => padToFin k l (σ i) + (k - 1 - (σ i).1))`
    -- is INJECTIVE into `weakComps k (m + k*(k-1)/2)`!
    set shift : ℕ := k * (k - 1) / 2
    have hshift_eq : m + shift + k - 1 = m + k * (k + 1) / 2 - 1 := by
      have h1 : k * (k - 1) / 2 + k = k * (k + 1) / 2 := by
        cases k with
        | zero => omega
        | succ r =>
          have h2 : (r + 1) * (r + 2) = (r + 1) * r + 2 * (r + 1) := by ring
          simp only [Nat.add_sub_cancel]
          rw [h2, Nat.add_mul_div_left _ _ (by omega)]
      have hge1 : 1 ≤ k * (k + 1) / 2 := by
        cases k with
        | zero => omega
        | succ r =>
          have : 2 ≤ (r + 1) * (r + 2) := by nlinarith
          exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      omega
    rw [← hshift_eq, ← card_weakComps k (m + shift) hk]
    have hsum_stair : ∑ i : Fin k, (k - 1 - i.1) = shift := by
      have h1 : ∑ i : Fin k, (k - 1 - i.1) = ∑ i : Fin k, i.1 := by
        refine Fintype.sum_equiv (Equiv.ofBijective (fun i : Fin k => (⟨k - 1 - i.1, by omega⟩ : Fin k))
          ⟨fun a b h => Fin.ext (by simp at h; omega),
           fun b => ⟨⟨k - 1 - b.1, by omega⟩, Fin.ext (by simp; omega)⟩⟩) _ _ (fun i => rfl)
      rw [h1, Fin.sum_univ_eq_sum_range (fun x => x) k]
      have h2 : 2 * ∑ x ∈ Finset.range k, x = k * (k - 1) := by
        rw [mul_comm]; exact Finset.sum_range_id_mul_two k
      dsimp [shift]; omega
    let Φ : List ℕ × Equiv.Perm (Fin k) → (Fin k → ℕ) :=
      fun p i => padToFin k p.1 (p.2 i) + (k - 1 - (p.2 i).1)
    have hcard_prod : k.factorial * (partsLe m k).card =
        ((partsLe m k) ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin k)))).card := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, mul_comm]
    rw [hcard_prod]
    refine Finset.card_le_card_of_injOn Φ ?_ ?_
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_product] at hp
      have hl := (mem_partsLe_iff m k p.1).mp hp.1
      rw [Finset.mem_coe, mem_weakComps_iff]
      dsimp [Φ]
      rw [Finset.sum_add_distrib]
      have h1 : ∑ i : Fin k, padToFin k p.1 (p.2 i) = ∑ i : Fin k, padToFin k p.1 i :=
        Equiv.sum_comp p.2 (padToFin k p.1)
      have h2 : ∑ i : Fin k, (k - 1 - (p.2 i).1) = ∑ i : Fin k, (k - 1 - i.1) :=
        Equiv.sum_comp p.2 (fun i : Fin k => k - 1 - i.1)
      rw [h1, h2, hsum_stair]
      have hpad_sum : ∑ i : Fin k, padToFin k p.1 i = p.1.sum := by
        rw [← List.sum_ofFn]
        have hof : List.ofFn (padToFin k p.1) = p.1 ++ List.replicate (k - p.1.length) 0 := by
          apply List.ext_getElem (by simp [Nat.add_sub_of_le hl.2.2])
          intro i hi1 _
          rw [List.getElem_ofFn]; unfold padToFin
          by_cases hil : i < p.1.length
          · rw [List.getElem_append_left hil, list_getD_eq_getElem hil]
          · rw [List.getElem_append_right (by omega), List.getElem_replicate]; simp [List.getD, hil]
        rw [hof, List.sum_append, List.sum_replicate, smul_eq_mul, mul_zero, add_zero]
      rw [hpad_sum, hl.2.1]
    · intro p1 hp1 p2 hp2 heq
      rw [Finset.mem_coe, Finset.mem_product] at hp1 hp2
      have hl1 := (mem_partsLe_iff m k p1.1).mp hp1.1
      have hl2 := (mem_partsLe_iff m k p2.1).mp hp2.1
      -- For any partition `l`, `g(j) = padToFin k l j + (k - 1 - j)` is STRICTLY DECREASING in `j`!
      have hstrict : ∀ (l : List ℕ), isPart l →
          StrictAnti (fun j : Fin k => padToFin k l j + (k - 1 - j.1)) := by
        intro l hpl a b hab
        have hanti : padToFin k l b ≤ padToFin k l a := by
          unfold padToFin
          by_cases hb : b.1 < l.length
          · have ha : a.1 < l.length := lt_trans hab hb
            rw [list_getD_eq_getElem ha, list_getD_eq_getElem hb]
            exact List.pairwise_iff_getElem.mp hpl.1 a.1 b.1 ha hb hab
          · simp [List.getD, hb]
        have hsub : k - 1 - b.1 < k - 1 - a.1 := by
          have hab' : a.1 < b.1 := hab
          have hb' : b.1 < k := b.2
          omega
        exact Nat.add_lt_add_of_le_of_lt hanti hsub
      have hs1 := hstrict p1.1 hl1.1
      have hs2 := hstrict p2.1 hl2.1
      -- First prove `p1.2 = p2.2`: both `p1.2` and `p2.2` sort the SAME tuple `Φ p1 = Φ p2` in strictly decreasing order!
      have hperm_eq : p1.2 = p2.2 := by
        -- For every `i`, `#{j | Φ p1 j > Φ p1 i} = (p1.2 i).1`!
        have hrank : ∀ (p : List ℕ × Equiv.Perm (Fin k)), isPart p.1 →
            ∀ i : Fin k, (Finset.univ.filter (fun j : Fin k => Φ p i < Φ p j)).card = (p.2 i).1 := by
          intro p hpl i
          have hst := hstrict p.1 hpl
          have hf : Finset.univ.filter (fun j : Fin k => Φ p i < Φ p j) =
              Finset.univ.filter (fun j : Fin k => p.2 j < p.2 i) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Φ]
            exact hst.lt_iff_gt
          rw [hf]
          have hcard : (Finset.univ.filter (fun j : Fin k => p.2 j < p.2 i)).card =
              (Finset.univ.filter (fun u : Fin k => u < p.2 i)).card := by
            refine Finset.card_bij (fun j _ => p.2 j) ?_ ?_ ?_
            · intro j hj; simpa using hj
            · intro j1 _ j2 _ h; exact p.2.injective h
            · intro u hu; exact ⟨p.2.symm u, by simpa using hu, by simp⟩
          rw [hcard]
          have hfin : (Finset.univ.filter (fun u : Fin k => u < p.2 i)).card =
              (Finset.range (p.2 i).1).card := by
            refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
            · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
              rw [Finset.mem_range]; exact hu
            · intro u1 _ u2 _ h; exact Fin.ext h
            · intro x hx; rw [Finset.mem_range] at hx
              exact ⟨⟨x, lt_trans hx (p.2 i).2⟩, by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                exact hx, rfl⟩
          rw [hfin, Finset.card_range]
        ext i
        rw [← hrank p1 hl1.1 i, ← hrank p2 hl2.1 i, heq]
      -- Now with `p1.2 = p2.2`, `Φ p1 = Φ p2` immediately gives `padToFin k p1.1 = padToFin k p2.1`, hence `p1.1 = p2.1`!
      have hpad_eq : padToFin k p1.1 = padToFin k p2.1 := by
        ext j
        have h := congrFun heq (p1.2.symm j)
        dsimp [Φ] at h
        rw [hperm_eq] at h
        simp only [Equiv.apply_symm_apply] at h
        omega
      have hl_eq : p1.1 = p2.1 := by
        have h1 : (List.ofFn (padToFin k p1.1)).filter (· > 0) = p1.1 := by
          have hof : List.ofFn (padToFin k p1.1) = p1.1 ++ List.replicate (k - p1.1.length) 0 := by
            apply List.ext_getElem (by simp [Nat.add_sub_of_le hl1.2.2])
            intro i hi1 _
            rw [List.getElem_ofFn]; unfold padToFin
            by_cases hil : i < p1.1.length
            · rw [List.getElem_append_left hil, list_getD_eq_getElem hil]
            · rw [List.getElem_append_right (by omega), List.getElem_replicate]; simp [List.getD, hil]
          rw [hof, List.filter_append]
          have ha : p1.1.filter (· > 0) = p1.1 := List.filter_eq_self.mpr (fun x hx => by simpa using hl1.1.2 x hx)
          have hb : (List.replicate (k - p1.1.length) 0).filter (· > 0) = [] := by
            rw [List.filter_eq_nil_iff]; intro x hx; rw [List.mem_replicate] at hx; simp [hx.2]
          rw [ha, hb, List.append_nil]
        have h2 : (List.ofFn (padToFin k p2.1)).filter (· > 0) = p2.1 := by
          have hof : List.ofFn (padToFin k p2.1) = p2.1 ++ List.replicate (k - p2.1.length) 0 := by
            apply List.ext_getElem (by simp [Nat.add_sub_of_le hl2.2.2])
            intro i hi1 _
            rw [List.getElem_ofFn]; unfold padToFin
            by_cases hil : i < p2.1.length
            · rw [List.getElem_append_left hil, list_getD_eq_getElem hil]
            · rw [List.getElem_append_right (by omega), List.getElem_replicate]; simp [List.getD, hil]
          rw [hof, List.filter_append]
          have ha : p2.1.filter (· > 0) = p2.1 := List.filter_eq_self.mpr (fun x hx => by simpa using hl2.1.2 x hx)
          have hb : (List.replicate (k - p2.1.length) 0).filter (· > 0) = [] := by
            rw [List.filter_eq_nil_iff]; intro x hx; rw [List.mem_replicate] at hx; simp [hx.2]
          rw [ha, hb, List.append_nil]
        rw [← h1, ← h2, hpad_eq]
      exact Prod.ext hl_eq hperm_eq

/-- Asymptotic of shifted binomial coefficients: `choose (m + C) r / (m^r / r!) → 1` as `m → ∞`. -/
lemma choose_shift_asymptotic (r C : ℕ) :
    Tendsto (fun m : ℕ => ((Nat.choose (m + C) r : ℝ) * (r.factorial : ℝ)) / ((m : ℝ) ^ r))
      atTop (𝓝 1) := by
  have hdesc : ∀ m : ℕ, (Nat.choose (m + C) r : ℝ) * (r.factorial : ℝ) =
      ∏ i ∈ Finset.range r, ((m + C : ℕ) - (i : ℝ)) := by
    intro m
    have hnat : Nat.choose (m + C) r * r.factorial = (m + C).descFactorial r := by
      rw [mul_comm]; exact (Nat.descFactorial_eq_factorial_mul_choose (m + C) r).symm
    have hcast : ((Nat.choose (m + C) r : ℝ) * (r.factorial : ℝ)) = ((m + C).descFactorial r : ℝ) := by
      exact_mod_cast hnat
    rw [hcast]
    clear hnat hcast
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.descFactorial_succ, Finset.prod_range_succ, Nat.cast_mul, ih]
      by_cases hr : r ≤ m + C
      · push_cast [Nat.cast_sub hr]; ring
      · have h0 : (m + C).descFactorial r = 0 := by
          -- Wait: if `r > m + C`, then `descFactorial (m + C) (r + 1) = 0`,
          -- while `∏ i ∈ range (r + 1), (m + C - i)` has factor `i = m + C` which is `0`!
          have hmem : m + C ∈ Finset.range (r + 1) := Finset.mem_range.mpr (by omega)
          have hzero : ∏ i ∈ Finset.range (r + 1), ((m + C : ℕ) - (i : ℝ)) = 0 :=
            Finset.prod_eq_zero hmem (by simp)
          have hdesc0 : (m + C).descFactorial (r + 1) = 0 :=
            Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
          -- Just handle `m ≥ r` in the `EventuallyEq`!
          exact Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
        have hmem : m + C ∈ Finset.range r := Finset.mem_range.mpr (by omega)
        have hzero : ∏ i ∈ Finset.range r, ((m + C : ℕ) - (i : ℝ)) = 0 :=
          Finset.prod_eq_zero hmem (by simp)
        rw [hzero]; simp
  have hev : (fun m : ℕ => ((Nat.choose (m + C) r : ℝ) * (r.factorial : ℝ)) / ((m : ℝ) ^ r)) =ᶠ[atTop]
      (fun m : ℕ => ∏ i ∈ Finset.range r, (1 + ((C : ℝ) - (i : ℝ)) / (m : ℝ))) := by
    filter_upwards [eventually_ge_atTop (max r 1)] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    rw [hdesc m]
    have hpow : ((m : ℝ) ^ r) = ∏ _i ∈ Finset.range r, (m : ℝ) := by simp
    rw [hpow, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    push_cast
    field_simp [ne_of_gt hm_pos]
    ring
  rw [tendsto_congr' hev]
  have hprod : Tendsto (fun m : ℕ => ∏ i ∈ Finset.range r, (1 + ((C : ℝ) - (i : ℝ)) / (m : ℝ)))
      atTop (𝓝 (∏ _i ∈ Finset.range r, (1 : ℝ))) := by
    refine tendsto_finsetProd _ fun i _ => ?_
    have h0 : Tendsto (fun m : ℕ => ((C : ℝ) - (i : ℝ)) / (m : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.add h0
  simpa using hprod

/-- Theorem (Exact Asymptotic of `p_{≤ k}(m)`):
For every `k ≥ 1`, `p_{≤ k}(m) / (m^{k-1} / (k! (k-1)!)) → 1` as `m → ∞`. -/
theorem partsLe_asymptotic (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun m : ℕ => ((partsLe m k).card : ℝ) * (k.factorial : ℝ) * ((k - 1).factorial : ℝ) / ((m : ℝ) ^ (k - 1)))
      atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (choose_shift_asymptotic (k - 1) (k - 1))
    (choose_shift_asymptotic (k - 1) (k * (k + 1) / 2 - 1)) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hbd := (partsLe_card_bounds k m hk).1
    have hbd_r : (Nat.choose (m + (k - 1)) (k - 1) : ℝ) ≤ (k.factorial : ℝ) * ((partsLe m k).card : ℝ) := by
      have : m + k - 1 = m + (k - 1) := by omega
      rw [← this]; exact_mod_cast hbd
    have hden : (0 : ℝ) < (m : ℝ) ^ (k - 1) := by positivity
    apply div_le_div_of_nonneg_right _ (le_of_lt hden)
    have hf : (0 : ℝ) ≤ ((k - 1).factorial : ℝ) := by positivity
    nlinarith
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hbd := (partsLe_card_bounds k m hk).2
    have hbd_r : (k.factorial : ℝ) * ((partsLe m k).card : ℝ) ≤
        (Nat.choose (m + (k * (k + 1) / 2 - 1)) (k - 1) : ℝ) := by
      have htri : 1 ≤ k * (k + 1) / 2 := by
        cases k with
        | zero => omega
        | succ r =>
          have : 2 ≤ (r + 1) * (r + 2) := by nlinarith
          exact Nat.le_div_iff_mul_le (by omega) |>.mpr (by omega)
      have : m + k * (k + 1) / 2 - 1 = m + (k * (k + 1) / 2 - 1) := by omega
      rw [← this]; exact_mod_cast hbd
    have hden : (0 : ℝ) < (m : ℝ) ^ (k - 1) := by positivity
    apply div_le_div_of_nonneg_right _ (le_of_lt hden)
    have hf : (0 : ℝ) ≤ ((k - 1).factorial : ℝ) := by positivity
    nlinarith

/-! ### 7. Exact P-Position Probability Limits for Fixed `k` and as `k → ∞` (Hida Section 4, Q1d & Q1e) -/

/-- Helper: `m(n) = n - k * (⌊c_k * n⌋ + 1)` satisfies `m(n) / n → c_{k+1}` as `n → ∞`. -/
lemma shifted_arg_div_tendsto (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ => ((n - k * (Nat.floor (cThresh k * (n : ℝ)) + 1) : ℕ) : ℝ) / (n : ℝ))
      atTop (𝓝 (cThresh (k + 1))) := by
  have hck1_pos : 0 < cThresh (k + 1) := cThresh_pos (k + 1) (by omega)
  have hrec := cThresh_rec k hk
  -- For `n` large enough, `k * (⌊c_k * n⌋ + 1) ≤ n`, and `n - k * (c_k * n + 1) ≤ m(n) ≤ n - k * c_k * n`!
  have hev_le : ∀ᶠ n : ℕ in atTop, k * (Nat.floor (cThresh k * (n : ℝ)) + 1) ≤ n := by
    -- Since `1 - k * c_k = c_{k+1} > 0`, for `n > k / c_{k+1}` we have `k * (c_k * n + 1) < n`!
    obtain ⟨N, hN⟩ := exists_nat_gt ((k : ℝ) / cThresh (k + 1))
    filter_upwards [eventually_ge_atTop (max N 1)] with n hn
    have hlt_r : (k : ℝ) * (cThresh k * (n : ℝ) + 1) < (n : ℝ) := by
      have h1 : (k : ℝ) < cThresh (k + 1) * (n : ℝ) := by
        have := (div_lt_iff₀ hck1_pos).mp hN
        have hn_r : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hn
        nlinarith
      nlinarith
    have hfl : (Nat.floor (cThresh k * (n : ℝ)) : ℝ) ≤ cThresh k * (n : ℝ) :=
      Nat.floor_le (mul_nonneg (le_of_lt (cThresh_pos k hk)) (Nat.cast_nonneg n))
    have hmul : ((k * (Nat.floor (cThresh k * (n : ℝ)) + 1) : ℕ) : ℝ) < (n : ℝ) := by
      push_cast; nlinarith
    exact le_of_lt (by exact_mod_cast hmul)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun n : ℕ => cThresh (k + 1) - (k : ℝ) / (n : ℝ))
    (h := fun _ : ℕ => cThresh (k + 1))
    (by
      have h0 : Tendsto (fun n : ℕ => (k : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using tendsto_const_nhds.sub h0)
    tendsto_const_nhds ?_ ?_
  · filter_upwards [hev_le, eventually_ge_atTop 1] with n hle hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    rw [Nat.cast_sub hle]
    have hfl : (Nat.floor (cThresh k * (n : ℝ)) : ℝ) ≤ cThresh k * (n : ℝ) :=
      Nat.floor_le (mul_nonneg (le_of_lt (cThresh_pos k hk)) (Nat.cast_nonneg n))
    rw [le_div_iff₀ hn_pos]
    have hcast : ((k * (Nat.floor (cThresh k * (n : ℝ)) + 1) : ℕ) : ℝ) =
        (k : ℝ) * ((Nat.floor (cThresh k * (n : ℝ)) : ℝ) + 1) := by push_cast; ring
    rw [hcast]
    have hdiv_mul : (cThresh (k + 1) - (k : ℝ) / (n : ℝ)) * (n : ℝ) =
        cThresh (k + 1) * (n : ℝ) - (k : ℝ) := by field_simp [ne_of_gt hn_pos]
    rw [hdiv_mul]
    nlinarith
  · filter_upwards [hev_le, eventually_ge_atTop 1] with n hle hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    rw [Nat.cast_sub hle, div_le_iff₀ hn_pos]
    have hfl : cThresh k * (n : ℝ) < (Nat.floor (cThresh k * (n : ℝ)) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hcast : ((k * (Nat.floor (cThresh k * (n : ℝ)) + 1) : ℕ) : ℝ) =
        (k : ℝ) * ((Nat.floor (cThresh k * (n : ℝ)) : ℝ) + 1) := by push_cast; ring
    rw [hcast]
    nlinarith

/-- Theorem (Exact P-position probability limit for `P(n, k) \ P(n, k - 1)`, Hida Section 4 Q1d):
For every `k ≥ 1`, the probability that a random partition of `n` into exactly `k` parts
is a P-position converges to `(1 - k c_k)^{k-1} = c_{k+1}^{k-1}` as `n → ∞`. -/
theorem prob_partsEq_tendsto (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ =>
      (((partsEq n k).filter (fun l => @decide (IsPPos l) (Classical.propDecidable _))).card : ℝ) /
      ((partsEq n k).card : ℝ)) atTop (𝓝 ((cThresh (k + 1)) ^ (k - 1))) := by
  let m : ℕ → ℕ := fun n => n - k * (Nat.floor (cThresh k * (n : ℝ)) + 1)
  have hm_div : Tendsto (fun n => (m n : ℝ) / (n : ℝ)) atTop (𝓝 (cThresh (k + 1))) :=
    shifted_arg_div_tendsto k hk
  have hm_top : Tendsto m atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    have hpos : 0 < cThresh (k + 1) / 2 := half_pos (cThresh_pos (k + 1) (by omega))
    have hev : ∀ᶠ n : ℕ in atTop, cThresh (k + 1) / 2 < (m n : ℝ) / (n : ℝ) :=
      hm_div.eventually (Ioi_mem_nhds (by linarith [cThresh_pos (k + 1) (by omega)]))
    obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp hev
    obtain ⟨N2, hN2⟩ := exists_nat_gt ((b : ℝ) / (cThresh (k + 1) / 2))
    refine ⟨max (max N1 N2) 1, fun n hn => ?_⟩
    have hn1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hn2 : N2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlt1 := (lt_div_iff₀ hn_pos).mp (hN1 n hn1)
    have hlt2 := (div_lt_iff₀ hpos).mp hN2
    have hn2_r : (N2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hmb : (b : ℝ) < (m n : ℝ) := by nlinarith
    exact le_of_lt (by exact_mod_cast hmb)
  have hnk_top : Tendsto (fun n : ℕ => n - k) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b + k, fun n hn => by omega⟩
  have hasymp := partsLe_asymptotic k hk
  have hnum_a := hasymp.comp hm_top
  have hden_a := hasymp.comp hnk_top
  have hnk_div : Tendsto (fun n : ℕ => ((n - k : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have hev : (fun n : ℕ => ((n - k : ℕ) : ℝ) / (n : ℝ)) =ᶠ[atTop]
        (fun n : ℕ => 1 - (k : ℝ) / (n : ℝ)) := by
      filter_upwards [eventually_ge_atTop (max k 1)] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      rw [Nat.cast_sub (le_trans (le_max_left _ _) hn), sub_div, div_self (ne_of_gt hn_pos)]
    rw [tendsto_congr' hev]
    have h0 : Tendsto (fun n : ℕ => (k : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.sub h0
  have hratio_arg : Tendsto (fun n : ℕ => ((m n : ℝ) / ((n - k : ℕ) : ℝ)) ^ (k - 1))
      atTop (𝓝 ((cThresh (k + 1)) ^ (k - 1))) := by
    have h1 : Tendsto (fun n : ℕ => ((m n : ℝ) / (n : ℝ)) / (((n - k : ℕ) : ℝ) / (n : ℝ)))
        atTop (𝓝 (cThresh (k + 1) / 1)) := hnum_a |> fun _ => hm_div.div hnk_div one_ne_zero
    rw [div_one] at h1
    have h2 : (fun n : ℕ => ((m n : ℝ) / (n : ℝ)) / (((n - k : ℕ) : ℝ) / (n : ℝ))) =ᶠ[atTop]
        (fun n : ℕ => (m n : ℝ) / ((n - k : ℕ) : ℝ)) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      exact div_div_div_cancel_right₀ hn_ne _ _
    exact (h1.congr' h2).pow (k - 1)
  have hprod : Tendsto (fun n : ℕ =>
      (((partsLe (m n) k).card : ℝ) * (k.factorial : ℝ) * ((k - 1).factorial : ℝ) / ((m n : ℝ) ^ (k - 1))) /
      (((partsLe (n - k) k).card : ℝ) * (k.factorial : ℝ) * ((k - 1).factorial : ℝ) / (((n - k : ℕ) : ℝ) ^ (k - 1))) *
      (((m n : ℝ) / ((n - k : ℕ) : ℝ)) ^ (k - 1)))
      atTop (𝓝 (1 / 1 * (cThresh (k + 1)) ^ (k - 1))) :=
    (hnum_a.div hden_a one_ne_zero).mul hratio_arg
  simp only [div_one, one_mul] at hprod
  refine hprod.congr' ?_
  -- Show both expressions agree for all sufficiently large `n`!
  have hev_m : ∀ᶠ n : ℕ in atTop, 1 ≤ m n := hm_top.eventually (eventually_ge_atTop 1)
  filter_upwards [hev_m, eventually_ge_atTop (k + 1)] with n hm1 hnk1
  have hkm : k * (Nat.floor (cThresh k * (n : ℝ)) + 1) ≤ n := by
    dsimp [m] at hm1; omega
  rw [card_ppos_partsEq n k (by omega) hk, if_pos hkm, card_partsEq_eq_partsLe n k hk, if_pos (by omega)]
  have hm_ne : (m n : ℝ) ≠ 0 := by exact_mod_cast (by omega : m n ≠ 0)
  have hnk_ne : ((n - k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - k ≠ 0)
  have hfac1 : (k.factorial : ℝ) ≠ 0 := by positivity
  have hfac2 : ((k - 1).factorial : ℝ) ≠ 0 := by positivity
  have hden_ne : ((partsLe (n - k) k).card : ℝ) ≠ 0 := by
    have hbd := (partsLe_card_bounds k (n - k) hk).1
    have hch : 0 < Nat.choose (n - k + k - 1) (k - 1) := Nat.choose_pos (by omega)
    have hpos : 0 < (partsLe (n - k) k).card := by
      by_contra h0; push Not at h0; rw [Nat.le_zero.mp h0, mul_zero] at hbd; omega
    exact_mod_cast hpos.ne'
  rw [div_pow]
  field_simp [hm_ne, hnk_ne, hfac1, hfac2, hden_ne]
  ring

/-- Theorem (Exact P-position probability limit for `P(n, k)`, Hida Section 4 Q1d):
For every `k ≥ 1`, the probability that a random partition of `n` into at most `k` parts
is a P-position ALSO converges to `(1 - k c_k)^{k-1} = c_{k+1}^{k-1}` as `n → ∞`. -/
theorem prob_partsLe_tendsto (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ =>
      (((partsLe n k).filter (fun l => @decide (IsPPos l) (Classical.propDecidable _))).card : ℝ) /
      ((partsLe n k).card : ℝ)) atTop (𝓝 ((cThresh (k + 1)) ^ (k - 1))) := by
  cases k with
  | zero => omega
  | succ k' =>
    cases k' with
    | zero =>
      -- `k = 1`: `partsLe n 1 = partsEq n 1` for all `n ≥ 1`!
      have hev : (fun n : ℕ =>
          (((partsLe n 1).filter (fun l => @decide (IsPPos l) (Classical.propDecidable _))).card : ℝ) /
          ((partsLe n 1).card : ℝ)) =ᶠ[atTop]
        (fun n : ℕ =>
          (((partsEq n 1).filter (fun l => @decide (IsPPos l) (Classical.propDecidable _))).card : ℝ) /
          ((partsEq n 1).card : ℝ)) := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have heq : partsLe n 1 = partsEq n 1 := by
          rw [partsLe_eq_biUnion_partsEq n 1 hn]; simp
        rw [heq]
      exact (prob_partsEq_tendsto 1 (by omega)).congr' hev.symm
    | succ r =>
      -- `k = r + 2 ≥ 2`: `partsLe n (r + 2) = partsLe n (r + 1) ∪ partsEq n (r + 2)` (disjoint),
      -- and `|partsLe n (r + 1)| / |partsEq n (r + 2)| → 0` (since degree `r` vs degree `r + 1`)!
      set k := r + 2
      have hk2 : 2 ≤ k := by omega
      have hdisj : ∀ n : ℕ, Disjoint (partsLe n (r + 1)) (partsEq n k) := by
        intro n; rw [Finset.disjoint_left]; intro l h1 h2
        rw [mem_partsLe_iff] at h1; rw [mem_partsEq_iff] at h2; omega
      have hunion : ∀ n : ℕ, partsLe n k = partsLe n (r + 1) ∪ partsEq n k := by
        intro n; ext l; rw [Finset.mem_union, mem_partsLe_iff, mem_partsLe_iff, mem_partsEq_iff]
        constructor
        · rintro ⟨hp, hs, hl⟩
          by_cases h : l.length ≤ r + 1
          · exact Or.inl ⟨hp, hs, h⟩
          · exact Or.inr ⟨hp, hs, by omega⟩
        · rintro (⟨hp, hs, hl⟩ | ⟨hp, hs, hl⟩)
          · exact ⟨hp, hs, by omega⟩
          · exact ⟨hp, hs, by omega⟩
      -- Show `|partsLe n (r + 1)| / |partsEq n k| → 0`!
      have hsmall : Tendsto (fun n : ℕ => ((partsLe n (r + 1)).card : ℝ) / ((partsEq n k).card : ℝ))
          atTop (𝓝 0) := by
        have h1 := partsLe_asymptotic (r + 1) (by omega)
        have hsub_top : Tendsto (fun n : ℕ => n - k) atTop atTop :=
          Filter.tendsto_atTop_atTop.mpr fun b => ⟨b + k, fun n hn => by omega⟩
        have h2 := (partsLe_asymptotic k (by omega)).comp hsub_top
        have hnk_div : Tendsto (fun n : ℕ => ((n - k : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
          have hev : (fun n : ℕ => ((n - k : ℕ) : ℝ) / (n : ℝ)) =ᶠ[atTop]
              (fun n : ℕ => 1 - (k : ℝ) / (n : ℝ)) := by
            filter_upwards [eventually_ge_atTop (max k 1)] with n hn
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
            rw [Nat.cast_sub (le_trans (le_max_left _ _) hn), sub_div, div_self (ne_of_gt hn_pos)]
          rw [tendsto_congr' hev]
          have h0 : Tendsto (fun n : ℕ => (k : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
          simpa using tendsto_const_nhds.sub h0
        have hinv : Tendsto (fun n : ℕ => (k.factorial : ℝ) * ((k - 1).factorial : ℝ) /
            (((r + 1).factorial : ℝ) * (r.factorial : ℝ)) / (n : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        have hprod : Tendsto (fun n : ℕ =>
            (((partsLe n (r + 1)).card : ℝ) * ((r + 1).factorial : ℝ) * (r.factorial : ℝ) / ((n : ℝ) ^ r)) /
            (((partsLe (n - k) k).card : ℝ) * (k.factorial : ℝ) * ((k - 1).factorial : ℝ) / (((n - k : ℕ) : ℝ) ^ (r + 1))) *
            (((n : ℝ) / ((n - k : ℕ) : ℝ)) ^ (r + 1)) *
            ((k.factorial : ℝ) * ((k - 1).factorial : ℝ) / (((r + 1).factorial : ℝ) * (r.factorial : ℝ)) / (n : ℝ)))
            atTop (𝓝 (1 / 1 * (1 / 1) ^ (r + 1) * 0)) := by
          have hinv_nk : Tendsto (fun n : ℕ => ((n : ℝ) / ((n - k : ℕ) : ℝ)) ^ (r + 1))
              atTop (𝓝 ((1 / 1 : ℝ) ^ (r + 1))) := by
            have hinv1 : Tendsto (fun n : ℕ => (1 : ℝ) / (((n - k : ℕ) : ℝ) / (n : ℝ))) atTop (𝓝 (1 / 1)) :=
              tendsto_const_nhds.div hnk_div one_ne_zero
            exact (hinv1.congr' (by
              filter_upwards [eventually_ge_atTop (k + 1)] with n hn
              have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
              have hnk_ne : ((n - k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - k ≠ 0)
              field_simp [hn_ne, hnk_ne])).pow (r + 1)
          have h2' : Tendsto (fun n : ℕ => ((partsLe (n - k) k).card : ℝ) * (k.factorial : ℝ) *
              ((k - 1).factorial : ℝ) / (((n - k : ℕ) : ℝ) ^ (r + 1))) atTop (𝓝 1) :=
            h2.congr (fun n => by simp [show k - 1 = r + 1 by omega])
          exact ((h1.div h2' one_ne_zero).mul hinv_nk).mul hinv
        simp only [div_one, one_pow, mul_one, mul_zero] at hprod
        refine hprod.congr' ?_
        filter_upwards [eventually_ge_atTop (k + 1)] with n hn
        rw [card_partsEq_eq_partsLe n k (by omega), if_pos (by omega)]
        have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
        have hnk_ne : ((n - k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - k ≠ 0)
        have h1ne : ((r + 1).factorial : ℝ) ≠ 0 := by positivity
        have h2ne : (r.factorial : ℝ) ≠ 0 := by positivity
        have h3ne : (k.factorial : ℝ) ≠ 0 := by positivity
        have h4ne : ((k - 1).factorial : ℝ) ≠ 0 := by positivity
        have hksub : k - 1 = r + 1 := by omega
        rw [hksub, div_pow, pow_succ (n : ℝ) r]
        field_simp [hn_ne, hnk_ne, h1ne, h2ne, h3ne, h4ne]
      -- Squeeze `prob_partsLe` between `prob_partsEq / (1 + ε)` and `(prob_partsEq + ε) / (1 + ε)`!
      let P : List ℕ → Bool := fun l => @decide (IsPPos l) (Classical.propDecidable _)
      have hEq_lim : Tendsto (fun n : ℕ =>
          (((partsEq n k).filter (fun l => P l = true)).card : ℝ) / ((partsEq n k).card : ℝ))
          atTop (𝓝 ((cThresh (k + 1)) ^ (k - 1))) := prob_partsEq_tendsto k (by omega)
      have hdiv_lim1 : Tendsto (fun n : ℕ =>
          (((partsEq n k).filter (fun l => P l = true)).card : ℝ) / ((partsEq n k).card : ℝ) /
          (1 + ((partsLe n (r + 1)).card : ℝ) / ((partsEq n k).card : ℝ)))
          atTop (𝓝 ((cThresh (k + 1)) ^ (k - 1))) := by
        have hd : Tendsto (fun n : ℕ => (1 : ℝ) + ((partsLe n (r + 1)).card : ℝ) / ((partsEq n k).card : ℝ))
            atTop (𝓝 (1 + 0)) := tendsto_const_nhds.add hsmall
        have h := hEq_lim.div hd (by norm_num)
        simp only [add_zero, div_one] at h
        exact h.congr (fun _ => rfl)
      have hdiv_lim2 : Tendsto (fun n : ℕ =>
          ((((partsEq n k).filter (fun l => P l = true)).card : ℝ) / ((partsEq n k).card : ℝ) +
          ((partsLe n (r + 1)).card : ℝ) / ((partsEq n k).card : ℝ)) /
          (1 + ((partsLe n (r + 1)).card : ℝ) / ((partsEq n k).card : ℝ)))
          atTop (𝓝 ((cThresh (k + 1)) ^ (k - 1))) := by
        have hd : Tendsto (fun n : ℕ => (1 : ℝ) + ((partsLe n (r + 1)).card : ℝ) / ((partsEq n k).card : ℝ))
            atTop (𝓝 (1 + 0)) := tendsto_const_nhds.add hsmall
        have h := (hEq_lim.add hsmall).div hd (by norm_num)
        simp only [add_zero, div_one] at h
        exact h.congr (fun _ => rfl)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hdiv_lim1 hdiv_lim2 ?_ ?_
      · filter_upwards [eventually_ge_atTop (k + 1)] with n hn
        have hcard_u : ((partsLe n k).card : ℝ) = ((partsLe n (r + 1)).card : ℝ) + ((partsEq n k).card : ℝ) := by
          rw [hunion n, Finset.card_union_of_disjoint (hdisj n)]; push_cast; rfl
        have hcard_f : (((partsLe n k).filter (fun l => P l)).card : ℝ) =
            (((partsLe n (r + 1)).filter (fun l => P l)).card : ℝ) +
            (((partsEq n k).filter (fun l => P l)).card : ℝ) := by
          rw [hunion n, Finset.filter_union, Finset.card_union_of_disjoint
            ((hdisj n).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
          push_cast; rfl
        have hEq_pos : (0 : ℝ) < ((partsEq n k).card : ℝ) := by
          rw [card_partsEq_eq_partsLe n k (by omega), if_pos (by omega)]
          have hbd := (partsLe_card_bounds k (n - k) (by omega)).1
          have hch : 0 < Nat.choose (n - k + k - 1) (k - 1) := Nat.choose_pos (by omega)
          have : 0 < (partsLe (n - k) k).card := by
            by_contra h0; push Not at h0; rw [Nat.le_zero.mp h0, mul_zero] at hbd; omega
          exact_mod_cast this
        rw [hcard_u, hcard_f]
        have hden_eq : 1 + ((partsLe n (r + 1)).card : ℝ) / ((partsEq n k).card : ℝ) =
            (((partsLe n (r + 1)).card : ℝ) + ((partsEq n k).card : ℝ)) / ((partsEq n k).card : ℝ) := by
          field_simp [ne_of_gt hEq_pos]; ring
        rw [hden_eq, div_div_div_cancel_right₀ (ne_of_gt hEq_pos)]
        apply div_le_div_of_nonneg_right _ (by positivity)
        linarith [Nat.cast_nonneg (α := ℝ) ((partsLe n (r + 1)).filter (fun l => P l)).card]
      · filter_upwards [eventually_ge_atTop (k + 1)] with n hn
        have hcard_u : ((partsLe n k).card : ℝ) = ((partsLe n (r + 1)).card : ℝ) + ((partsEq n k).card : ℝ) := by
          rw [hunion n, Finset.card_union_of_disjoint (hdisj n)]; push_cast; rfl
        have hcard_f : (((partsLe n k).filter (fun l => P l)).card : ℝ) =
            (((partsLe n (r + 1)).filter (fun l => P l)).card : ℝ) +
            (((partsEq n k).filter (fun l => P l)).card : ℝ) := by
          rw [hunion n, Finset.filter_union, Finset.card_union_of_disjoint
            ((hdisj n).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
          push_cast; rfl
        have hEq_pos : (0 : ℝ) < ((partsEq n k).card : ℝ) := by
          rw [card_partsEq_eq_partsLe n k (by omega), if_pos (by omega)]
          have hbd := (partsLe_card_bounds k (n - k) (by omega)).1
          have hch : 0 < Nat.choose (n - k + k - 1) (k - 1) := Nat.choose_pos (by omega)
          have : 0 < (partsLe (n - k) k).card := by
            by_contra h0; push Not at h0; rw [Nat.le_zero.mp h0, mul_zero] at hbd; omega
          exact_mod_cast this
        rw [hcard_u, hcard_f]
        have hden_eq : 1 + ((partsLe n (r + 1)).card : ℝ) / ((partsEq n k).card : ℝ) =
            (((partsLe n (r + 1)).card : ℝ) + ((partsEq n k).card : ℝ)) / ((partsEq n k).card : ℝ) := by
          field_simp [ne_of_gt hEq_pos]; ring
        have hnum_eq : (((partsEq n k).filter (fun l => P l)).card : ℝ) / ((partsEq n k).card : ℝ) +
            ((partsLe n (r + 1)).card : ℝ) / ((partsEq n k).card : ℝ) =
            ((((partsEq n k).filter (fun l => P l)).card : ℝ) + ((partsLe n (r + 1)).card : ℝ)) /
            ((partsEq n k).card : ℝ) := by ring
        rw [hden_eq, hnum_eq, div_div_div_cancel_right₀ (ne_of_gt hEq_pos)]
        apply div_le_div_of_nonneg_right _ (by positivity)
        have hle : (((partsLe n (r + 1)).filter (fun l => P l)).card : ℝ) ≤ ((partsLe n (r + 1)).card : ℝ) := by
          exact_mod_cast Finset.card_filter_le _ _
        linarith

/-- Theorem (Sharp super-exponential bounds on `L_k = c_{k+1}^{k-1}`, Hida Section 4 Q1e): -/
theorem limit_k_bounds (k : ℕ) (hk : 2 ≤ k) :
    (1 / ((k : ℝ) + 2)) ^ (k - 1) < (cThresh (k + 1)) ^ (k - 1) ∧
    (cThresh (k + 1)) ^ (k - 1) < (1 / ((k : ℝ) + 1)) ^ (k - 1) := by
  have hbd := cThresh_bounds (k + 1) (by omega)
  have hcast1 : (((k + 1 : ℕ) : ℝ) + 1) = (k : ℝ) + 2 := by push_cast; ring
  have hcast2 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  rw [hcast1, hcast2] at hbd
  have hpow_ne : k - 1 ≠ 0 := by omega
  exact ⟨pow_lt_pow_left₀ hbd.1 (by positivity) hpow_ne,
    pow_lt_pow_left₀ hbd.2 (le_of_lt (cThresh_pos (k + 1) (by omega))) hpow_ne⟩

/-- Theorem (`lim_{k → ∞} L_k = 0`, Hida Section 4 Q1e): -/
theorem limit_k_tendsto_zero :
    Tendsto (fun k : ℕ => (cThresh (k + 1)) ^ (k - 1)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun _ => (0 : ℝ))
    (h := fun k : ℕ => 1 / ((k : ℝ) + 1))
    tendsto_const_nhds
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)) ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with k hk
    exact le_of_lt (pow_pos (cThresh_pos (k + 1) (by omega)) _)
  · filter_upwards [eventually_ge_atTop 2] with k hk
    have hlt := (limit_k_bounds k hk).2
    have hle1 : 1 / ((k : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have hpow_le : (1 / ((k : ℝ) + 1)) ^ (k - 1) ≤ (1 / ((k : ℝ) + 1)) ^ 1 :=
      pow_le_pow_of_le_one (by positivity) hle1 (by omega)
    simpa using le_trans (le_of_lt hlt) hpow_le

/-! ### 8. Global P-Position Density Over All Partitions `P(n)` (Hida Section 4, Q1c) -/

/-- Monotonicity of `p(m) = (partsAll m).card`: `m1 ≤ m2 → p(m1) ≤ p(m2)`. -/
lemma partsAll_card_mono {m1 m2 : ℕ} (h : m1 ≤ m2) :
    (partsAll m1).card ≤ (partsAll m2).card := by
  refine Finset.card_le_card_of_injOn (fun l => l ++ List.replicate (m2 - m1) 1) ?_ ?_
  · intro l hl
    rw [Finset.mem_coe, mem_partsAll_iff] at hl ⊢
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [List.pairwise_append]
      refine ⟨hl.1.1, List.pairwise_replicate.mpr (Or.inr le_rfl), ?_⟩
      intro a ha b hb
      rw [List.mem_replicate] at hb
      rw [hb.2]; exact hl.1.2 a ha
    · intro x hx
      rw [List.mem_append, List.mem_replicate] at hx
      rcases hx with hx' | ⟨_, rfl⟩
      · exact hl.1.2 x hx'
      · omega
    · rw [List.sum_append, List.sum_replicate, smul_eq_mul, mul_one, hl.2]; omega
  · intro l1 _ l2 _ heq
    exact List.append_cancel_right heq

/-- Elementary triple-injection lower bound: for all `n ≥ 30`,
`choose (n / 15) 2 * p(n / 5) ≤ p(n)`. -/
theorem partsAll_card_ge_triples (n : ℕ) (hn : 30 ≤ n) :
    Nat.choose (n / 15) 2 * (partsAll (n / 5)).card ≤ (partsAll n).card := by
  set M := n / 5
  set R := n / 15
  -- Pairs `(i, j)` with `1 ≤ i < j ≤ R`, cardinality `choose R 2`!
  let pairs : Finset (ℕ × ℕ) :=
    ((Finset.Icc 1 R) ×ˢ (Finset.Icc 1 R)).filter (fun p => p.1 < p.2)
  have hpairs_card : pairs.card = Nat.choose R 2 := by
    have hbij : pairs.card = ((Finset.Icc 1 R).powersetCard 2).card := by
      refine Finset.card_bij (fun p _ => ({p.1, p.2} : Finset ℕ)) ?_ ?_ ?_
      · intro p hp
        simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
        rw [Finset.mem_powersetCard]
        refine ⟨fun x hx => ?_, Finset.card_pair (ne_of_lt hp.2)⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [Finset.mem_Icc] <;> omega
      · intro p1 hp1 p2 hp2 heq
        simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp1 hp2
        have h1 : p1.1 ∈ ({p2.1, p2.2} : Finset ℕ) := heq ▸ Finset.mem_insert_self _ _
        have h2 : p1.2 ∈ ({p2.1, p2.2} : Finset ℕ) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have h3 : p2.1 ∈ ({p1.1, p1.2} : Finset ℕ) := heq.symm ▸ Finset.mem_insert_self _ _
        have h4 : p2.2 ∈ ({p1.1, p1.2} : Finset ℕ) := heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3 h4
        ext <;> omega
      · intro s hs
        rw [Finset.mem_powersetCard] at hs
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs.2
        have ha : a ∈ Finset.Icc 1 R := hs.1 (Finset.mem_insert_self _ _)
        have hb : b ∈ Finset.Icc 1 R := hs.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · exact ⟨(a, b), by simp [pairs, ha, hb, hlt], rfl⟩
        · exact ⟨(b, a), by simp [pairs, ha, hb, hgt], Finset.pair_comm b a⟩
    rw [hbij, Finset.card_powersetCard, Nat.card_Icc]; simp
  rw [← hpairs_card, ← Finset.card_product]
  -- Map `((i, j), μ)` to `[n - 3*M - i - j, M + j, M + i] ++ μ`!
  let Ψ : (ℕ × ℕ) × List ℕ → List ℕ :=
    fun x => [n - 3 * M - x.1.1 - x.1.2, M + x.1.2, M + x.1.1] ++ x.2
  refine Finset.card_le_card_of_injOn Ψ ?_ ?_
  · intro x hx
    rw [Finset.mem_coe, Finset.mem_product] at hx
    obtain ⟨hp, hμ⟩ := hx
    simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    rw [mem_partsAll_iff] at hμ
    rw [Finset.mem_coe, mem_partsAll_iff]
    have hM3 : 3 * R ≤ M := by dsimp [M, R]; omega
    have h4M : 4 * M + M ≤ n := by dsimp [M]; omega
    set i := x.1.1; set j := x.1.2
    have hbc : M + j < n - 3 * M - i - j := by omega
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [List.pairwise_append]
      refine ⟨?_, hμ.1.1, ?_⟩
      · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
          List.Pairwise.nil, and_true, forall_eq_or_imp, forall_eq]
        have hij : x.1.1 < x.1.2 := hp.2
        dsimp [i, j] at hbc
        exact ⟨⟨le_of_lt hbc, le_trans (Nat.add_le_add_left (le_of_lt hij) M) (le_of_lt hbc)⟩, Nat.add_le_add_left (le_of_lt hij) M, fun _ h => h.elim⟩
      · intro a ha b hb
        have hb_le : b ≤ M := by
          have := List.single_le_sum (fun z _ => Nat.zero_le z) b hb
          omega
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl <;> omega
    · intro a ha
      rw [List.mem_append] at ha
      rcases ha with ha' | ha'
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha'
        rcases ha' with rfl | rfl | rfl <;> omega
      · exact hμ.1.2 a ha'
    · simp only [Ψ, List.sum_append, List.sum_cons, List.sum_nil, add_zero, hμ.2]
      omega
  · intro x1 _ x2 _ heq
    dsimp [Ψ] at heq
    simp only [List.cons.injEq] at heq
    obtain ⟨_, h2, h1, hμ⟩ := heq
    have hi : x1.1.1 = x2.1.1 := by omega
    have hj : x1.1.2 = x2.1.2 := by omega
    exact Prod.ext (Prod.ext hi hj) hμ

/-- Theorem (Global P-position density in `P(n)` converges to `0`, Hida Section 4 Q1c):
The probability that a uniformly random partition of `n` is a P-position converges to `0` as `n → ∞`. -/
theorem prob_partsAll_tendsto_zero :
    Tendsto (fun n : ℕ =>
      (((partsAll n).filter (fun l => @decide (IsPPos l) (Classical.propDecidable _))).card : ℝ) /
      ((partsAll n).card : ℝ)) atTop (𝓝 0) := by
  -- For `n ≥ 30`:
  -- (a) `j = 1, 2, 3` contribute at most `1 + (n + 1) + (n + 1)^2` P-positions, while `p(n) ≥ p_{≤ 4}(n) ≥ choose(n+3, 3)/24`.
  -- (b) Each `j ∈ [4, n]` has `n - j * (⌊c_j * n⌋ + 1) ≤ n / 5`, so contributes at most `p(n / 5)`,
  --     giving total `≤ n * p(n / 5)`, while `p(n) ≥ choose(n / 15, 2) * p(n / 5)`!
  have hbound : ∀ n ≥ 30,
      (((partsAll n).filter (fun l => @decide (IsPPos l) (Classical.propDecidable _))).card : ℝ) /
      ((partsAll n).card : ℝ) ≤
      ((1 + (n + 1) + (n + 1) ^ 2 : ℕ) : ℝ) / ((Nat.choose (n + 3) 3 : ℝ) / 24) +
      (n : ℝ) / (Nat.choose (n / 15) 2 : ℝ) := by
    intro n hn
    rw [card_ppos_partsAll n (by omega)]
    -- Split sum over `Icc 1 n` into `Icc 1 3` and `Icc 4 n`
    have hsplit : Finset.Icc 1 n = Finset.Icc 1 3 ∪ Finset.Icc 4 n := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 3) (Finset.Icc 4 n) := by
      rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj, Nat.cast_add, add_div]
    -- Bound part 1: `j = 1, 2, 3`
    have hpart1_num :
        (∑ j ∈ Finset.Icc 1 3,
          if j * (Nat.floor (cThresh j * (n : ℝ)) + 1) ≤ n
          then (partsLe (n - j * (Nat.floor (cThresh j * (n : ℝ)) + 1)) j).card
          else 0) ≤ 1 + (n + 1) + (n + 1) ^ 2 := by
      have h123 : Finset.Icc 1 3 = {1, 2, 3} := by decide
      rw [h123]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
        Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
      have hle1 : ∀ m ≤ n, (partsLe m 1).card ≤ 1 := by
        intro m _
        have hbd := (partsLe_card_bounds 1 m (by omega)).2
        simpa using hbd
      have hle2 : ∀ m ≤ n, (partsLe m 2).card ≤ n + 1 := by
        intro m hm
        have hbd := (partsLe_card_bounds 2 m (by omega)).2
        have h2 : 2 * (partsLe m 2).card ≤ m + 2 := by simpa using hbd
        omega
      have hle3 : ∀ m ≤ n, (partsLe m 3).card ≤ (n + 1) ^ 2 := by
        intro m hm
        have hbd := (partsLe_card_bounds 3 m (by omega)).2
        have h3 : 6 * (partsLe m 3).card ≤ Nat.choose (m + 5) 2 := by
          have hf3 : Nat.factorial 3 = 6 := by decide
          simpa [hf3] using hbd
        have hc2 : Nat.choose (m + 5) 2 = (m + 5) * (m + 4) / 2 := Nat.choose_two_right (m + 5)
        rw [hc2] at h3
        have hdiv : (m + 5) * (m + 4) / 2 ≤ (m + 5) * (m + 4) := Nat.div_le_self _ _
        nlinarith
      have t1 : (if 1 * (Nat.floor (cThresh 1 * (n : ℝ)) + 1) ≤ n
          then (partsLe (n - 1 * (Nat.floor (cThresh 1 * (n : ℝ)) + 1)) 1).card else 0) ≤ 1 := by
        split_ifs <;> [exact hle1 _ (by omega); omega]
      have t2 : (if 2 * (Nat.floor (cThresh 2 * (n : ℝ)) + 1) ≤ n
          then (partsLe (n - 2 * (Nat.floor (cThresh 2 * (n : ℝ)) + 1)) 2).card else 0) ≤ n + 1 := by
        split_ifs <;> [exact hle2 _ (by omega); omega]
      have t3 : (if 3 * (Nat.floor (cThresh 3 * (n : ℝ)) + 1) ≤ n
          then (partsLe (n - 3 * (Nat.floor (cThresh 3 * (n : ℝ)) + 1)) 3).card else 0) ≤ (n + 1) ^ 2 := by
        split_ifs <;> [exact hle3 _ (by omega); omega]
      omega
    -- Bound part 1 denominator: `p(n) ≥ p_{≤ 4}(n) ≥ choose (n + 3) 3 / 24`
    have hpart1_den : (Nat.choose (n + 3) 3 : ℝ) / 24 ≤ ((partsAll n).card : ℝ) := by
      have hsub : partsLe n 4 ⊆ partsAll n := by
        intro l hl; rw [mem_partsLe_iff] at hl; rw [mem_partsAll_iff]; exact ⟨hl.1, hl.2.1⟩
      have hle : (partsLe n 4).card ≤ (partsAll n).card := Finset.card_le_card hsub
      have hbd := (partsLe_card_bounds 4 n (by omega)).1
      have hbd_r : (Nat.choose (n + 3) 3 : ℝ) ≤ 24 * ((partsLe n 4).card : ℝ) := by
        have : Nat.factorial 4 = 24 := by decide
        rw [this] at hbd; exact_mod_cast hbd
      have hle_r : ((partsLe n 4).card : ℝ) ≤ ((partsAll n).card : ℝ) := by exact_mod_cast hle
      linarith
    -- Bound part 2: for `j ≥ 4`, `n - j * (⌊c_j * n⌋ + 1) ≤ n / 5`!
    have hpart2_num :
        (∑ j ∈ Finset.Icc 4 n,
          if j * (Nat.floor (cThresh j * (n : ℝ)) + 1) ≤ n
          then (partsLe (n - j * (Nat.floor (cThresh j * (n : ℝ)) + 1)) j).card
          else 0) ≤ n * (partsAll (n / 5)).card := by
      have hterm : ∀ j ∈ Finset.Icc 4 n,
          (if j * (Nat.floor (cThresh j * (n : ℝ)) + 1) ≤ n
          then (partsLe (n - j * (Nat.floor (cThresh j * (n : ℝ)) + 1)) j).card
          else 0) ≤ (partsAll (n / 5)).card := by
        intro j hj
        rw [Finset.mem_Icc] at hj
        split_ifs with hle
        · set m := n - j * (Nat.floor (cThresh j * (n : ℝ)) + 1)
          have hm_le : m ≤ n / 5 := by
            have hcj := (cThresh_bounds j (by omega)).1
            have hfl : cThresh j * (n : ℝ) < (Nat.floor (cThresh j * (n : ℝ)) : ℝ) + 1 :=
              Nat.lt_floor_add_one _
            have h1 : (n : ℝ) / ((j : ℝ) + 1) < (Nat.floor (cThresh j * (n : ℝ)) : ℝ) + 1 := by
              have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
              have := mul_lt_mul_of_pos_right hcj hn_pos
              rw [one_div_mul_eq_div] at this
              linarith
            have hmul : (j : ℝ) * ((n : ℝ) / ((j : ℝ) + 1)) < (j : ℝ) * ((Nat.floor (cThresh j * (n : ℝ)) : ℝ) + 1) :=
              mul_lt_mul_of_pos_left h1 (by exact_mod_cast (by omega : 0 < j))
            have hm_r : (m : ℝ) < (n : ℝ) / ((j : ℝ) + 1) := by
              have : (m : ℝ) = (n : ℝ) - (j : ℝ) * ((Nat.floor (cThresh j * (n : ℝ)) : ℝ) + 1) := by
                dsimp [m]; rw [Nat.cast_sub hle]; push_cast; ring
              have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
              have heq : (n : ℝ) - (j : ℝ) * ((n : ℝ) / ((j : ℝ) + 1)) = (n : ℝ) / ((j : ℝ) + 1) := by
                field_simp [ne_of_gt hj1]; ring
              linarith
            have h5 : (n : ℝ) / ((j : ℝ) + 1) ≤ (n : ℝ) / 5 := by
              apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
              have : (4 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
              linarith
            have hm5 : (5 : ℝ) * (m : ℝ) < (n : ℝ) := by linarith
            have hm5_nat : 5 * m < n := by exact_mod_cast hm5
            omega
          have hsub : partsLe m j ⊆ partsAll m := by
            intro l hl; rw [mem_partsLe_iff] at hl; rw [mem_partsAll_iff]; exact ⟨hl.1, hl.2.1⟩
          exact le_trans (Finset.card_le_card hsub) (partsAll_card_mono hm_le)
        · exact Nat.zero_le _
      calc (∑ j ∈ Finset.Icc 4 n, _)
          ≤ ∑ _j ∈ Finset.Icc 4 n, (partsAll (n / 5)).card := Finset.sum_le_sum hterm
        _ = (Finset.Icc 4 n).card * (partsAll (n / 5)).card := by simp
        _ ≤ n * (partsAll (n / 5)).card := by
            apply Nat.mul_le_mul_right
            rw [Nat.card_Icc]; omega
    have hch4_pos : (0 : ℝ) < (Nat.choose (n + 3) 3 : ℝ) / 24 := by
      have : 0 < Nat.choose (n + 3) 3 := Nat.choose_pos (by omega)
      positivity
    have hch15_pos : (0 : ℝ) < (Nat.choose (n / 15) 2 : ℝ) := by
      have : 0 < Nat.choose (n / 15) 2 := Nat.choose_pos (by omega)
      positivity
    have hp5_pos : (0 : ℝ) < ((partsAll (n / 5)).card : ℝ) := by
      have : List.replicate (n / 5) 1 ∈ partsAll (n / 5) := by
        rw [mem_partsAll_iff]
        exact ⟨isPart_replicate (by omega), by simp⟩
      exact_mod_cast Finset.card_pos.mpr ⟨_, this⟩
    have htri := partsAll_card_ge_triples n hn
    have htri_r : (Nat.choose (n / 15) 2 : ℝ) * ((partsAll (n / 5)).card : ℝ) ≤ ((partsAll n).card : ℝ) := by
      exact_mod_cast htri
    have hp_pos : (0 : ℝ) < ((partsAll n).card : ℝ) := lt_of_lt_of_le hch4_pos hpart1_den
    apply add_le_add
    · calc _ ≤ ((1 + (n + 1) + (n + 1) ^ 2 : ℕ) : ℝ) / ((partsAll n).card : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast hpart1_num) (le_of_lt hp_pos)
        _ ≤ ((1 + (n + 1) + (n + 1) ^ 2 : ℕ) : ℝ) / ((Nat.choose (n + 3) 3 : ℝ) / 24) :=
              div_le_div_of_nonneg_left (by positivity) hch4_pos hpart1_den
    · calc _ ≤ ((n : ℝ) * ((partsAll (n / 5)).card : ℝ)) / ((partsAll n).card : ℝ) := by
              have hcast : ((n * (partsAll (n / 5)).card : ℕ) : ℝ) = (n : ℝ) * ((partsAll (n / 5)).card : ℝ) := by
                push_cast; ring
              rw [← hcast]
              exact div_le_div_of_nonneg_right (by exact_mod_cast hpart2_num) (le_of_lt hp_pos)
        _ ≤ ((n : ℝ) * ((partsAll (n / 5)).card : ℝ)) / ((Nat.choose (n / 15) 2 : ℝ) * ((partsAll (n / 5)).card : ℝ)) :=
              div_le_div_of_nonneg_left (by positivity) (mul_pos hch15_pos hp5_pos) htri_r
        _ = (n : ℝ) / (Nat.choose (n / 15) 2 : ℝ) := mul_div_mul_right _ _ (ne_of_gt hp5_pos)
  -- Both upper-bound terms tend to `0` as `n → ∞`!
  have hterm1 : Tendsto (fun n : ℕ =>
      ((1 + (n + 1) + (n + 1) ^ 2 : ℕ) : ℝ) / ((Nat.choose (n + 3) 3 : ℝ) / 24)) atTop (𝓝 0) := by
    have hch := choose_shift_asymptotic 3 3
    have hpoly : Tendsto (fun n : ℕ => ((1 + (n + 1) + (n + 1) ^ 2 : ℕ) : ℝ) * 144 / ((n : ℝ) ^ 3))
        atTop (𝓝 0) := by
      have hev : (fun n : ℕ => ((1 + (n + 1) + (n + 1) ^ 2 : ℕ) : ℝ) * 144 / ((n : ℝ) ^ 3)) =ᶠ[atTop]
          (fun n : ℕ => 144 * (1 / (n : ℝ) + 3 / ((n : ℝ) ^ 2) + 3 / ((n : ℝ) ^ 3))) := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
        push_cast; field_simp [hn_ne]; ring
      rw [tendsto_congr' hev]
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have h2 : Tendsto (fun n : ℕ => (3 : ℝ) / ((n : ℝ) ^ 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by omega : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
      have h3 : Tendsto (fun n : ℕ => (3 : ℝ) / ((n : ℝ) ^ 3)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by omega : 3 ≠ 0)).comp tendsto_natCast_atTop_atTop)
      simpa using tendsto_const_nhds.mul ((h1.add h2).add h3)
    have hdiv := hpoly.div hch one_ne_zero
    rw [zero_div] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hch_ne : (Nat.choose (n + 3) 3 : ℝ) ≠ 0 := by
      have : 0 < Nat.choose (n + 3) 3 := Nat.choose_pos (by omega)
      exact_mod_cast this.ne'
    have hf3 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
    change (((1 + (n + 1) + (n + 1) ^ 2 : ℕ) : ℝ) * 144 / ((n : ℝ) ^ 3)) /
        ((Nat.choose (n + 3) 3 : ℝ) * ((3 : ℕ).factorial : ℝ) / ((n : ℝ) ^ 3)) = _
    rw [hf3]
    field_simp [hn_ne, hch_ne]; ring
  have hterm2 : Tendsto (fun n : ℕ => (n : ℝ) / (Nat.choose (n / 15) 2 : ℝ)) atTop (𝓝 0) := by
    -- For `n ≥ 45`, `choose (n / 15) 2 ≥ (n / 15 - 1)^2 / 2 ≥ n^2 / 900`, so `n / choose (n / 15) 2 ≤ 900 / n → 0`!
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun _ => (0 : ℝ))
      (h := fun n : ℕ => (1800 : ℝ) / (n : ℝ))
      tendsto_const_nhds
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop) ?_ ?_
    · filter_upwards [eventually_ge_atTop 30] with n _
      positivity
    · filter_upwards [eventually_ge_atTop 45] with n hn
      have hch_eq : Nat.choose (n / 15) 2 = (n / 15) * (n / 15 - 1) / 2 := Nat.choose_two_right _
      have hch_pos : (0 : ℝ) < (Nat.choose (n / 15) 2 : ℝ) := by
        have : 0 < Nat.choose (n / 15) 2 := Nat.choose_pos (by omega)
        positivity
      rw [div_le_div_iff₀ hch_pos (by positivity)]
      have hnat : n * n ≤ 1800 * Nat.choose (n / 15) 2 := by
        rw [hch_eq]
        set q := n / 15
        have hq : 3 ≤ q := by dsimp [q]; omega
        have hn_le : n ≤ 15 * q + 14 := by dsimp [q]; omega
        have hq2 : q * (q - 1) / 2 * 2 = q * (q - 1) := by
          have : Even (q * (q - 1)) := Nat.even_mul_pred_self q
          obtain ⟨t, ht⟩ := this
          omega
        have hq_succ : (q - 1) + 1 = q := by omega
        nlinarith
      exact_mod_cast hnat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun _ => (0 : ℝ))
    (h := fun n : ℕ =>
      ((1 + (n + 1) + (n + 1) ^ 2 : ℕ) : ℝ) / ((Nat.choose (n + 3) 3 : ℝ) / 24) +
      (n : ℝ) / (Nat.choose (n / 15) 2 : ℝ))
    tendsto_const_nhds
    (by simpa using hterm1.add hterm2) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n _
    positivity
  · filter_upwards [eventually_ge_atTop 30] with n hn
    exact hbound n hn

end FlattenGame
