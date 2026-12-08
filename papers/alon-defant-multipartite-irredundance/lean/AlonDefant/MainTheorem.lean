import AlonDefant.GraphProduct

/-!
# Main Theorems: Resolution of Alon–Defant Conjecture 1.2, Strict Replacement, and Deletion Robustness

Assembles the complete, unconditional Lean 4 proofs of:
1. `alon_defant_conjecture_1_2` (Theorem 1, part 1): For every finite direct product `G` of complete
   multipartite graphs (arbitrary unequal part sizes), every irredundant set `S` has size at most
   that of some independent set `I` (hence `IR(G) = Γ(G) = α(G)`).
2. `strict_replacement` (Theorem 1, part 2): When `G` has at least 3 factors each with at least 3
   parts, every non-independent irredundant set `S` is strictly smaller than some independent set `I`.
3. `vertex_deletion_robustness` (Section 7): When `G` has at least 3 factors each with at least 3
   parts, `IR = α` survives arbitrary deletion of at most `2^((d+1)/2) - 2` vertices.
-/

namespace AlonDefant

/-! ### Generic Finite Product Enumeration -/

def productEnum : (d : Nat) → (A : Fin d → Type) → ((i : Fin d) → List (A i)) → List ((i : Fin d) → A i)
  | 0, _, _ => [fun i => Fin.elim0 i]
  | d + 1, A, lists =>
    (lists ⟨0, Nat.zero_lt_succ d⟩).flatMap (fun a0 =>
      (productEnum d (fun i => A ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
                     (fun i => lists ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)).map (fun rest =>
        fun i =>
          match i with
          | ⟨0, _⟩ => a0
          | ⟨k + 1, hk⟩ => rest ⟨k, Nat.lt_of_succ_lt_succ hk⟩))

private theorem flatMap_map_length {α β γ : Type} (L : List α) (M : List β) (f : α → β → γ) :
    (L.flatMap (fun a => M.map (fun b => f a b))).length = L.length * M.length := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem productEnum_length : (d : Nat) → (A : Fin d → Type) → (lists : (i : Fin d) → List (A i)) →
    (productEnum d A lists).length = wordProdNat (fun i => (lists i).length)
  | 0, _, _ => by simp [productEnum, wordProdNat, List.finRange]
  | d + 1, A, lists => by
    unfold productEnum wordProdNat
    rw [List.finRange_succ, List.foldr_cons, List.foldr_map]
    rw [flatMap_map_length]
    congr 1
    exact productEnum_length d _ _

theorem mem_productEnum : (d : Nat) → (A : Fin d → Type) → (lists : (i : Fin d) → List (A i)) →
    (f : (i : Fin d) → A i) →
    (f ∈ productEnum d A lists ↔ ∀ i : Fin d, f i ∈ lists i)
  | 0, _, _, f => by
    simp only [productEnum, List.mem_singleton]
    constructor
    · intro _ i; exact Fin.elim0 i
    · intro _; funext i; exact Fin.elim0 i
  | d + 1, A, lists, f => by
    simp only [productEnum, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨a0, ha0, rest, hrest, rfl⟩ i
      cases i with
      | mk v hv =>
        cases v with
        | zero => exact ha0
        | succ k => exact (mem_productEnum d _ _ rest).mp hrest ⟨k, Nat.lt_of_succ_lt_succ hv⟩
    · intro hall
      refine ⟨f ⟨0, Nat.zero_lt_succ d⟩, hall ⟨0, Nat.zero_lt_succ d⟩,
        fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, ?_, ?_⟩
      · exact (mem_productEnum d _ _ _).mpr (fun i => hall ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      · funext i
        cases i with
        | mk v hv =>
          cases v with
          | zero => rfl
          | succ k => rfl

theorem productEnum_nodup : (d : Nat) → (A : Fin d → Type) → (lists : (i : Fin d) → List (A i)) →
    (∀ i, (lists i).Nodup) → (productEnum d A lists).Nodup
  | 0, _, _, _ => by simp [productEnum]
  | d + 1, A, lists, hnd => by
    unfold productEnum
    have hrest_nd := productEnum_nodup d
      (fun i => A ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      (fun i => lists ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      (fun i => hnd ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    let R := productEnum d (fun i => A ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
                           (fun i => lists ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    let combine (a0 : A ⟨0, Nat.zero_lt_succ d⟩) (rest : (i : Fin d) → A ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) :
        (i : Fin (d + 1)) → A i :=
      fun i => match i with
        | ⟨0, _⟩ => a0
        | ⟨k + 1, hk⟩ => rest ⟨k, Nat.lt_of_succ_lt_succ hk⟩
    have hcomb_inj : ∀ a0 b0 r1 r2, combine a0 r1 = combine b0 r2 → a0 = b0 ∧ r1 = r2 := by
      intro a0 b0 r1 r2 heq
      have h0 : a0 = b0 := congrFun heq ⟨0, Nat.zero_lt_succ d⟩
      have hr : r1 = r2 := by
        funext i
        exact congrFun heq ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
      exact ⟨h0, hr⟩
    have hmap_nd : ∀ a0, (R.map (combine a0)).Nodup := by
      intro a0
      have haux : ∀ (M : List ((i : Fin d) → A ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)), M.Nodup → (M.map (combine a0)).Nodup := by
        intro M hM
        induction M with
        | nil => exact List.nodup_nil
        | cons r rs ih =>
          have ⟨hr, hrs⟩ := List.nodup_cons.mp hM
          rw [List.map_cons, List.nodup_cons]
          exact ⟨fun hm => by obtain ⟨r', hr', heq⟩ := List.mem_map.mp hm; exact hr ((hcomb_inj a0 a0 r' r heq).2 ▸ hr'), ih hrs⟩
      exact haux R hrest_nd
    have hflat_nd : ∀ (L : List (A ⟨0, Nat.zero_lt_succ d⟩)), L.Nodup →
        (L.flatMap (fun a0 => R.map (combine a0))).Nodup := by
      intro L hL
      induction L with
      | nil => exact List.nodup_nil
      | cons a0 as ih =>
        have ⟨ha0, has⟩ := List.nodup_cons.mp hL
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨hmap_nd a0, ih has, ?_⟩
        intro x hx y hy hxy
        subst hxy
        obtain ⟨r1, _, rfl⟩ := List.mem_map.mp hx
        obtain ⟨b0, hb0, hy'⟩ := List.mem_flatMap.mp hy
        obtain ⟨r2, _, heq⟩ := List.mem_map.mp hy'
        have hab := (hcomb_inj b0 a0 r2 r1 heq).1
        exact ha0 (hab ▸ hb0)
    exact hflat_nd (lists ⟨0, Nat.zero_lt_succ d⟩) (hnd ⟨0, Nat.zero_lt_succ d⟩)

/-! ### Cell, Mask, Downset, and Slab Vertex Enumerations -/

abbrev FactorVertex (G : MultipartiteProduct) (i : Fin G.d) :=
  (a : Fin (G.t i)) × Fin (G.w i a)

def partVertices (G : MultipartiteProduct) (i : Fin G.d) (a : Fin (G.t i)) : List (FactorVertex G i) :=
  (List.finRange (G.w i a)).map (fun o => ⟨a, o⟩)

theorem partVertices_length (G : MultipartiteProduct) (i : Fin G.d) (a : Fin (G.t i)) :
    (partVertices G i a).length = G.w i a := by simp [partVertices]

theorem partVertices_nodup (G : MultipartiteProduct) (i : Fin G.d) (a : Fin (G.t i)) :
    (partVertices G i a).Nodup := by
  unfold partVertices
  have haux : ∀ (L : List (Fin (G.w i a))), L.Nodup → (L.map (fun o => (⟨a, o⟩ : FactorVertex G i))).Nodup := by
    intro L hL; induction L with
    | nil => exact List.nodup_nil
    | cons x xs ih =>
      have ⟨hx, hxs⟩ := List.nodup_cons.mp hL
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hxs⟩
      intro hm; obtain ⟨y, hy, hye⟩ := List.mem_map.mp hm
      have : y = x := by cases hye; rfl
      exact hx (this ▸ hy)
  exact haux _ (List.nodup_finRange _)

theorem mem_partVertices (G : MultipartiteProduct) (i : Fin G.d) (a : Fin (G.t i)) (x : FactorVertex G i) :
    x ∈ partVertices G i a ↔ x.1 = a := by
  simp only [partVertices, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨o, rfl⟩; rfl
  · intro h; cases x with | mk b o => dsimp at h; subst h; exact ⟨o, rfl⟩

def allFactorVertices (G : MultipartiteProduct) (i : Fin G.d) : List (FactorVertex G i) :=
  (List.finRange (G.t i)).flatMap (partVertices G i)

theorem allFactorVertices_nodup (G : MultipartiteProduct) (i : Fin G.d) :
    (allFactorVertices G i).Nodup := by
  unfold allFactorVertices
  have haux : ∀ (L : List (Fin (G.t i))), L.Nodup → (L.flatMap (partVertices G i)).Nodup := by
    intro L hL; induction L with
    | nil => exact List.nodup_nil
    | cons a as ih =>
      have ⟨ha, has⟩ := List.nodup_cons.mp hL
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨partVertices_nodup G i a, ih has, ?_⟩
      intro x hx y hy hxy; subst hxy
      obtain ⟨b, hb, hxb⟩ := List.mem_flatMap.mp hy
      have h1 := (mem_partVertices G i a x).mp hx
      have h2 := (mem_partVertices G i b x).mp hxb
      exact ha ((h1.symm.trans h2) ▸ hb)
  exact haux _ (List.nodup_finRange _)

theorem mem_allFactorVertices (G : MultipartiteProduct) (i : Fin G.d) (x : FactorVertex G i) :
    x ∈ allFactorVertices G i := by
  simp only [allFactorVertices, List.mem_flatMap]
  exact ⟨x.1, List.mem_finRange x.1, (mem_partVertices G i x.1 x).mpr rfl⟩

theorem allFactorVertices_length (G : MultipartiteProduct) (i : Fin G.d) :
    (allFactorVertices G i).length = (List.finRange (G.t i)).foldr (fun a acc => G.w i a + acc) 0 := by
  unfold allFactorVertices
  have haux : ∀ (L : List (Fin (G.t i))),
      (L.flatMap (partVertices G i)).length = L.foldr (fun a acc => G.w i a + acc) 0 := by
    intro L; induction L with
    | nil => rfl
    | cons a as ih => simp [List.flatMap_cons, List.length_append, partVertices_length, ih]
  exact haux _

def nonzeroFactorVertices (G : MultipartiteProduct) (i : Fin G.d) : List (FactorVertex G i) :=
  ((List.finRange (G.t i)).filter (fun a => decide (0 < a.val))).flatMap (partVertices G i)

theorem nonzeroFactorVertices_nodup (G : MultipartiteProduct) (i : Fin G.d) :
    (nonzeroFactorVertices G i).Nodup := by
  unfold nonzeroFactorVertices
  have hnd := nodup_filter (fun a : Fin (G.t i) => decide (0 < a.val)) _ (List.nodup_finRange _)
  have haux : ∀ (L : List (Fin (G.t i))), L.Nodup → (L.flatMap (partVertices G i)).Nodup := by
    intro L hL; induction L with
    | nil => exact List.nodup_nil
    | cons a as ih =>
      have ⟨ha, has⟩ := List.nodup_cons.mp hL
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨partVertices_nodup G i a, ih has, ?_⟩
      intro x hx y hy hxy; subst hxy
      obtain ⟨b, hb, hxb⟩ := List.mem_flatMap.mp hy
      have h1 := (mem_partVertices G i a x).mp hx
      have h2 := (mem_partVertices G i b x).mp hxb
      exact ha ((h1.symm.trans h2) ▸ hb)
  exact haux _ hnd

theorem mem_nonzeroFactorVertices (G : MultipartiteProduct) (i : Fin G.d) (x : FactorVertex G i) :
    x ∈ nonzeroFactorVertices G i ↔ 0 < x.1.val := by
  simp only [nonzeroFactorVertices, List.mem_flatMap, List.mem_filter, List.mem_finRange,
    true_and, decide_eq_true_eq, mem_partVertices]
  constructor
  · rintro ⟨a, ha, hxa⟩; exact hxa ▸ ha
  · intro h; exact ⟨x.1, h, rfl⟩

theorem nonzeroFactorVertices_length (G : MultipartiteProduct) (i : Fin G.d) :
    (nonzeroFactorVertices G i).length = nonzeroWeightSum (G.t i) (padW G i) := by
  unfold nonzeroFactorVertices nonzeroWeightSum
  have haux : ∀ (L : List (Fin (G.t i))),
      (L.flatMap (partVertices G i)).length = L.foldr (fun a acc => padW G i a.val + acc) 0 := by
    intro L; induction L with
    | nil => rfl
    | cons a as ih =>
      simp only [List.flatMap_cons, List.length_append, partVertices_length, List.foldr_cons, ih]
      simp [padW, a.isLt]
  rw [haux]
  -- Match ((List.finRange n).filter (0 < ·)).map Fin.val = (List.range n).tail
  have hval_eq : ∀ n, ((List.finRange n).filter (fun a : Fin n => decide (0 < a.val))).map Fin.val =
      (List.range n).tail := by
    intro n
    cases n with
    | zero => rfl
    | succ k =>
      rw [List.finRange_succ, List.filter_cons]
      simp only [Fin.val_zero, Nat.lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [List.range_succ_eq_map, List.tail_cons]
      have hfilt : ((List.finRange k).map Fin.succ).filter (fun a : Fin (k + 1) => decide (0 < a.val)) =
          (List.finRange k).map Fin.succ := by
        rw [List.filter_eq_self]
        intro a ha
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
        simp
      rw [hfilt, List.map_map]
      have hfin_range : ∀ m, (List.finRange m).map Fin.val = List.range m := by
        intro m; induction m with
        | zero => rfl
        | succ m' ih =>
          rw [List.finRange_succ, List.map_cons, List.map_map, List.range_succ_eq_map]
          congr 1
          have : (Fin.val ∘ Fin.succ : Fin m' → Nat) = Nat.succ ∘ Fin.val := funext (fun _ => rfl)
          rw [this, ← List.map_map, ih]
      have hcomp : (Fin.val ∘ Fin.succ : Fin k → Nat) = Nat.succ ∘ Fin.val := funext (fun _ => rfl)
      rw [hcomp, ← List.map_map, hfin_range k]
  have hfold_map : ∀ (L : List (Fin (G.t i))),
      L.foldr (fun a acc => padW G i a.val + acc) 0 =
      (L.map Fin.val).foldr (fun a acc => padW G i a + acc) 0 := by
    intro L; induction L with
    | nil => rfl
    | cons a as ih => simp [ih]
  rw [hfold_map, hval_eq (G.t i)]

/-- Cell vertices for a part-word `x`. -/
def cellVertices (G : MultipartiteProduct) (x : Word G.d) : List (Vertex G) :=
  productEnum G.d (FactorVertex G) (fun i =>
    if h : x i < G.t i then partVertices G i ⟨x i, h⟩ else [])

theorem cellVertices_nodup (G : MultipartiteProduct) (x : Word G.d) : (cellVertices G x).Nodup := by
  apply productEnum_nodup
  intro i
  by_cases h : x i < G.t i
  · simp [h, partVertices_nodup]
  · simp [h]

theorem cellVertices_length (G : MultipartiteProduct) (x : Word G.d) :
    (cellVertices G x).length = cellWeight (padW G) x := by
  unfold cellVertices cellWeight
  rw [productEnum_length]
  congr 1; funext i
  by_cases h : x i < G.t i
  · simp [h, partVertices_length, padW]
  · simp [h, padW]

theorem mem_cellVertices (G : MultipartiteProduct) (x : Word G.d) (v : Vertex G) :
    v ∈ cellVertices G x ↔ wordOfVertex G v = x := by
  unfold cellVertices
  rw [mem_productEnum]
  constructor
  · intro hall
    funext i
    have hi := hall i
    by_cases h : x i < G.t i
    · simp only [h, ↓reduceDIte, mem_partVertices] at hi
      exact congrArg Fin.val hi
    · simp [h] at hi
  · intro heq i
    have hlt : x i < G.t i := by rw [← heq]; exact (v i).1.isLt
    simp only [hlt, ↓reduceDIte, mem_partVertices]
    apply Fin.ext
    exact congrFun heq i

/-- Mask vertices for a mask `m : Fin (2 ^ G.d)` (requires `∀ i, 0 < G.t i`). -/
def maskVertices (G : MultipartiteProduct) (ht : ∀ i, 0 < G.t i) (m : Fin (2 ^ G.d)) : List (Vertex G) :=
  productEnum G.d (FactorVertex G) (fun i =>
    if maskBit m i then nonzeroFactorVertices G i else partVertices G i ⟨0, ht i⟩)

theorem maskVertices_nodup (G : MultipartiteProduct) (ht : ∀ i, 0 < G.t i) (m : Fin (2 ^ G.d)) :
    (maskVertices G ht m).Nodup := by
  apply productEnum_nodup
  intro i
  cases maskBit m i <;> simp [partVertices_nodup, nonzeroFactorVertices_nodup]

theorem maskVertices_length (G : MultipartiteProduct) (ht : ∀ i, 0 < G.t i) (m : Fin (2 ^ G.d)) :
    (maskVertices G ht m).length = maskWeight G.t (padW G) m := by
  unfold maskVertices maskWeight
  rw [productEnum_length]
  congr 1; funext i
  cases maskBit m i
  · simp [partVertices_length, padW, ht i]
  · simp [nonzeroFactorVertices_length]

theorem mem_maskVertices (G : MultipartiteProduct) (ht : ∀ i, 0 < G.t i) (m : Fin (2 ^ G.d)) (v : Vertex G) :
    v ∈ maskVertices G ht m ↔ supportMask (wordOfVertex G v) = m := by
  unfold maskVertices
  rw [mem_productEnum]
  constructor
  · intro hall
    rw [← mkMask_maskBit G.d m]
    unfold supportMask
    congr 1; funext i
    have hi := hall i
    cases hb : maskBit m i
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, mem_partVertices] at hi
      have h0 : (v i).1.val = 0 := congrArg Fin.val hi
      simp [wordOfVertex, h0]
    · simp only [hb, ↓reduceIte, mem_nonzeroFactorVertices] at hi
      simp [wordOfVertex, hi]
  · intro heq i
    have hbit : maskBit m i = decide (0 < (v i).1.val) := by
      rw [← heq, maskBit_supportMask]; rfl
    cases hb : maskBit m i
    · simp only [Bool.false_eq_true, ↓reduceIte, mem_partVertices]
      rw [hb] at hbit
      have h0 : (v i).1.val = 0 := by
        have := decide_eq_false_iff_not.mp hbit.symm; omega
      exact Fin.ext h0
    · simp only [↓reduceIte, mem_nonzeroFactorVertices]
      rw [hb] at hbit
      exact decide_eq_true_eq.mp hbit.symm

/-- Slab vertices: fixing coordinate `i0` to part `a0`. -/
def slabVertices (G : MultipartiteProduct) (i0 : Fin G.d) (a0 : Fin (G.t i0)) : List (Vertex G) :=
  productEnum G.d (FactorVertex G) (fun i =>
    if h : i = i0 then partVertices G i (h.symm ▸ a0) else allFactorVertices G i)

theorem slabVertices_nodup (G : MultipartiteProduct) (i0 : Fin G.d) (a0 : Fin (G.t i0)) :
    (slabVertices G i0 a0).Nodup := by
  apply productEnum_nodup
  intro i
  by_cases h : i = i0
  · simp [h, partVertices_nodup]
  · simp [h, allFactorVertices_nodup]

theorem slabVertices_indep (G : MultipartiteProduct) (i0 : Fin G.d) (a0 : Fin (G.t i0)) :
    IsIndependent G (slabVertices G i0 a0) := by
  refine ⟨slabVertices_nodup G i0 a0, ?_⟩
  intro u hu v hv hadj
  have hu0 := (mem_productEnum _ _ _ u).mp hu i0
  have hv0 := (mem_productEnum _ _ _ v).mp hv i0
  simp only [↓reduceDIte, mem_partVertices] at hu0 hv0
  exact hadj.2 i0 (hu0.trans hv0.symm)

theorem slabVertices_disjoint (G : MultipartiteProduct) (i0 : Fin G.d) {a b : Fin (G.t i0)} (hab : a ≠ b)
    (v : Vertex G) (ha : v ∈ slabVertices G i0 a) (hb : v ∈ slabVertices G i0 b) : False := by
  have h1 := (mem_productEnum _ _ _ v).mp ha i0
  have h2 := (mem_productEnum _ _ _ v).mp hb i0
  simp only [↓reduceDIte, mem_partVertices] at h1 h2
  exact hab (h1.symm.trans h2)

theorem slabVertices_length_ge_three_pow (G : MultipartiteProduct) (ht : ∀ i, 3 ≤ G.t i)
    (i0 : Fin G.d) (a0 : Fin (G.t i0)) :
    3 ^ (G.d - 1) ≤ (slabVertices G i0 a0).length := by
  unfold slabVertices
  rw [productEnum_length]
  unfold wordProdNat
  have hfac_ge3 : ∀ i : Fin G.d, 3 ≤ (allFactorVertices G i).length := by
    intro i
    rw [allFactorVertices_length]
    have hge : ∀ (L : List (Fin (G.t i))), L.length ≤ L.foldr (fun a acc => G.w i a + acc) 0 := by
      intro L; induction L with
      | nil => exact Nat.le_refl 0
      | cons a as ih =>
        simp only [List.length_cons, List.foldr_cons]
        have := G.w_pos i a; omega
    have h := hge (List.finRange (G.t i))
    simp only [List.length_finRange] at h
    have := ht i; omega
  have haux : ∀ (L : List (Fin G.d)), L.Nodup →
      3 ^ (if i0 ∈ L then L.length - 1 else L.length) ≤
      L.foldr (fun i acc => (if h : i = i0 then partVertices G i (h.symm ▸ a0) else allFactorVertices G i).length * acc) 1 := by
    intro L hL
    induction L with
    | nil => simp
    | cons i is ih =>
      have ⟨hi, his⟩ := List.nodup_cons.mp hL
      have hrec := ih his
      simp only [List.foldr_cons, List.mem_cons, List.length_cons]
      by_cases hii0 : i = i0
      · subst hii0
        simp only [↓reduceDIte, partVertices_length, true_or, ↓reduceIte, Nat.add_sub_cancel, hi] at hrec ⊢
        have hw1 := G.w_pos i a0
        calc 3 ^ is.length = 1 * 3 ^ is.length := (Nat.one_mul _).symm
          _ ≤ G.w i a0 * _ := Nat.mul_le_mul hw1 hrec
      · simp only [hii0, Ne.symm hii0, ↓reduceDIte, false_or]
        by_cases hm : i0 ∈ is
        · simp only [hm, ↓reduceIte] at hrec ⊢
          have his_pos : 1 ≤ is.length := by
            cases is with
            | nil => simp at hm
            | cons _ _ => simp
          have hexp : is.length + 1 - 1 = (is.length - 1) + 1 := by omega
          rw [hexp, Nat.pow_succ, Nat.mul_comm _ 3]
          exact Nat.mul_le_mul (hfac_ge3 i) hrec
        · simp only [hm, ↓reduceIte] at hrec ⊢
          rw [Nat.pow_succ, Nat.mul_comm _ 3]
          exact Nat.mul_le_mul (hfac_ge3 i) hrec
  have h := haux (List.finRange G.d) (List.nodup_finRange G.d)
  simpa [List.mem_finRange] using h

/-! ### Downset Vertex Set and Independence -/

def downsetVertices (G : MultipartiteProduct) (ht : ∀ i, 0 < G.t i)
    (D : List (Fin (2 ^ G.d))) : List (Vertex G) :=
  D.flatMap (maskVertices G ht)

theorem downsetVertices_nodup (G : MultipartiteProduct) (ht : ∀ i, 0 < G.t i)
    {D : List (Fin (2 ^ G.d))} (hnd : D.Nodup) : (downsetVertices G ht D).Nodup := by
  unfold downsetVertices
  induction D with
  | nil => exact List.nodup_nil
  | cons m ms ih =>
    have ⟨hm, hms⟩ := List.nodup_cons.mp hnd
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨maskVertices_nodup G ht m, ih hms, ?_⟩
    intro u hu v hv huv; subst huv
    obtain ⟨m', hm', hum'⟩ := List.mem_flatMap.mp hv
    have h1 := (mem_maskVertices G ht m u).mp hu
    have h2 := (mem_maskVertices G ht m' u).mp hum'
    exact hm ((h1.symm.trans h2) ▸ hm')

theorem downsetVertices_length (G : MultipartiteProduct) (ht : ∀ i, 0 < G.t i)
    (D : List (Fin (2 ^ G.d))) :
    (downsetVertices G ht D).length = D.foldr (fun m acc => maskWeight G.t (padW G) m + acc) 0 := by
  unfold downsetVertices
  induction D with
  | nil => rfl
  | cons m ms ih =>
    simp [List.flatMap_cons, List.length_append, maskVertices_length, ih]

theorem downsetVertices_indep (G : MultipartiteProduct) (ht : ∀ i, 0 < G.t i)
    {D : List (Fin (2 ^ G.d))} (hnd : D.Nodup) (hdown : IsDownset D) (hcf : ComplFree D) :
    IsIndependent G (downsetVertices G ht D) := by
  refine ⟨downsetVertices_nodup G ht hnd, ?_⟩
  intro u hu v hv hadj
  obtain ⟨mu, hmu, hum⟩ := List.mem_flatMap.mp hu
  obtain ⟨mv, hmv, hvm⟩ := List.mem_flatMap.mp hv
  have hsu := (mem_maskVertices G ht mu u).mp hum
  have hsv := (mem_maskVertices G ht mv v).mp hvm
  -- Since u and v differ in every coordinate, complMask mu ⊆ mv!
  have hsub : maskSub (complMask mu) mv := by
    intro i hi
    rw [maskBit_complMask] at hi
    have hmu_false : maskBit mu i = false := by cases h : maskBit mu i <;> simp [h] at hi ⊢
    have hu0 : (u i).1.val = 0 := by
      rw [← hsu, maskBit_supportMask] at hmu_false
      have := decide_eq_false_iff_not.mp hmu_false
      simp [wordOfVertex] at this; omega
    have hvne : (v i).1.val ≠ 0 := fun hv0 => hadj.2 i (Fin.ext (hu0.trans hv0.symm))
    rw [← hsv, maskBit_supportMask]
    have hvpos : 0 < (v i).1.val := by omega
    simp [wordOfVertex, hvpos]
  exact hcf mu hmu (hdown mv hmv (complMask mu) hsub)

/-! ### Core Sorted Case (`IsSorted G`, `2 ≤ G.d`, `∀ i, 3 ≤ G.t i`) -/

private def dedup {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: as => if a ∈ as then dedup as else a :: dedup as

private theorem mem_dedup {α : Type} [DecidableEq α] {x : α} :
    ∀ {L : List α}, x ∈ dedup L ↔ x ∈ L
  | [] => by simp [dedup]
  | a :: as => by
    unfold dedup
    by_cases ha : a ∈ as
    · simp only [ha, ↓reduceIte, mem_dedup, List.mem_cons]
      exact ⟨Or.inr, fun h => h.elim (fun hxa => hxa ▸ ha) id⟩
    · simp only [ha, ↓reduceIte, List.mem_cons, mem_dedup]

private theorem dedup_nodup {α : Type} [DecidableEq α] :
    ∀ (L : List α), (dedup L).Nodup
  | [] => List.nodup_nil
  | a :: as => by
    unfold dedup
    by_cases ha : a ∈ as
    · simp only [ha, ↓reduceIte]; exact dedup_nodup as
    · simp only [ha, ↓reduceIte, List.nodup_cons]
      exact ⟨fun h => ha (mem_dedup.mp h), dedup_nodup as⟩

private theorem flatMap_length_sum {α β : Type} (f : α → List β) :
    (L : List α) → (L.flatMap f).length = L.foldr (fun a acc => (f a).length + acc) 0
  | [] => rfl
  | a :: as => by simp [List.flatMap_cons, List.length_append, flatMap_length_sum f as]

private theorem flatMap_cellVertices_nodup (G : MultipartiteProduct) {F : List (Word G.d)} (hnd : F.Nodup) :
    (F.flatMap (cellVertices G)).Nodup := by
  induction F with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    have ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨cellVertices_nodup G x, ih hxs, ?_⟩
    intro u hu v hv huv; subst huv
    obtain ⟨y, hy, huy⟩ := List.mem_flatMap.mp hv
    have h1 := (mem_cellVertices G x u).mp hu
    have h2 := (mem_cellVertices G y u).mp huy
    exact hx ((h1.symm.trans h2) ▸ hy)

/-- Main quantitative theorem for sorted products with `d ≥ 2` and all `t i ≥ 3`:
    - If `S` is independent, `S` itself works.
    - If `S` is non-independent and `L ≠ ∅`, produces an independent `I` with
      `S.length + (2 ^ ((G.d + 1) / 2) - 2) ≤ I.length`.
    - If `L = ∅`, produces `S.length ≤ 2 ^ G.d`, AND if `G.d = 2` and all parts have size 1
      with `t 0 = t 1 = 3`, `S.length ≤ 3`. -/
private theorem sorted_main_mixed_bound {G : MultipartiteProduct}
    (hsort : IsSorted G) (hd2 : 2 ≤ G.d) (ht3 : ∀ i, 3 ≤ G.t i)
    {S : List (Vertex G)} (hS : IsIrredundant G S)
    (hL_nonempty : ∃ u ∈ S, ∀ v ∈ S, ¬ adj G u v)
    (hU_nonempty : ∃ u ∈ S, ∃ v ∈ S, adj G u v) :
    ∃ I : List (Vertex G), IsIndependent G I ∧
      S.length + (2 ^ ((G.d + 1) / 2) - 2) ≤ I.length := by
  have hd1 : 1 ≤ G.d := by omega
  have ht0 : ∀ i, 0 < G.t i := fun i => by have := ht3 i; omega
  let isIso : Vertex G → Bool := fun u => S.all (fun v => decide (¬ adj G u v))
  let L := S.filter isIso
  let U := S.filter (fun u => !isIso u)
  have hLU_len : L.length + U.length = S.length := by
    have haux : ∀ (p : Vertex G → Bool) (M : List (Vertex G)),
        (M.filter p).length + (M.filter (fun x => !p x)).length = M.length := by
      intro p M; induction M with
      | nil => rfl
      | cons a as ih =>
        cases hpa : p a <;> simp [hpa] <;> omega
    exact haux isIso S
  have hL_nd : L.Nodup := nodup_filter _ _ hS.1
  have hU_nd : U.Nodup := nodup_filter _ _ hS.1
  have hL_ne : L ≠ [] := by
    obtain ⟨u, huS, huIso⟩ := hL_nonempty
    intro hnil
    have huL : u ∈ L := List.mem_filter.mpr ⟨huS, List.all_eq_true.mpr (fun v hv => decide_eq_true (huIso v hv))⟩
    rw [hnil] at huL; simp at huL
  have hU_pos : 1 ≤ U.length := by
    obtain ⟨u, huS, v, hvS, huv⟩ := hU_nonempty
    have huU : u ∈ U := by
      apply List.mem_filter.mpr
      refine ⟨huS, ?_⟩
      cases h : isIso u
      · rfl
      · exact False.elim (decide_eq_true_eq.mp (List.all_eq_true.mp h v hvS) huv)
    cases hU : U with
    | nil => rw [hU] at huU; simp at huU
    | cons _ _ => simp
  -- Deduplicated words of L
  let F := dedup (L.map (wordOfVertex G))
  have hF_nd : F.Nodup := dedup_nodup _
  have hF_mem : ∀ x, x ∈ F ↔ x ∈ L.map (wordOfVertex G) := fun _ => mem_dedup
  have hF_ne : F ≠ [] := by
    obtain ⟨u, huL⟩ := List.exists_mem_of_ne_nil L hL_ne
    intro hnil
    have : wordOfVertex G u ∈ F := (hF_mem _).mpr (List.mem_map.mpr ⟨u, huL, rfl⟩)
    rw [hnil] at this; simp at this
  have hL_agree : ∀ u ∈ L, ∀ v ∈ L, ∃ i : Fin G.d, wordOfVertex G u i = wordOfVertex G v i := by
    intro u hu v hv
    have huM := List.mem_filter.mp hu
    have hvM := List.mem_filter.mp hv
    have hna : ¬ adj G u v := decide_eq_true_eq.mp (List.all_eq_true.mp huM.2 v hvM.1)
    by_cases huv : u = v
    · subst huv; exact ⟨⟨0, hd1⟩, rfl⟩
    · apply Classical.byContradiction
      intro hnone
      apply hna
      refine ⟨huv, fun i heq => hnone ⟨i, congrArg Fin.val heq⟩⟩
  have hF_int : Intersecting F := by
    intro x hx y hy
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ((hF_mem x).mp hx)
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ((hF_mem y).mp hy)
    exact hL_agree u hu v hv
  -- Weight of F ≥ L.length
  have hL_le_Fwt : L.length ≤ familyWeight (padW G) F := by
    have hsub : ∀ v ∈ L, v ∈ F.flatMap (cellVertices G) := fun v hv =>
      List.mem_flatMap.mpr ⟨wordOfVertex G v, (hF_mem _).mpr (List.mem_map.mpr ⟨v, hv, rfl⟩),
        (mem_cellVertices G _ v).mpr rfl⟩
    have hle := nodup_length_le_of_sub L (F.flatMap (cellVertices G)) hL_nd hsub
    rw [flatMap_length_sum] at hle
    have hfold : F.foldr (fun x acc => (cellVertices G x).length + acc) 0 = familyWeight (padW G) F := by
      unfold familyWeight
      congr 1; funext x acc; rw [cellVertices_length]
    rwa [hfold] at hle
  -- Choose private neighbor for each u ∈ U
  let priv : Vertex G → Vertex G := fun u =>
    if h : u ∈ S then Classical.choose (hS.2 u h) else u
  have hpriv : ∀ u ∈ S, IsPrivateNeighbor G S u (priv u) := fun u hu => by
    simp only [priv, hu, ↓reduceDIte]; exact Classical.choose_spec (hS.2 u hu)
  have hU_adj_priv : ∀ u ∈ U, adj G u (priv u) := by
    intro u hu
    have huM := List.mem_filter.mp hu
    have huS : u ∈ S := huM.1
    have hnotIso : isIso u = false := by cases h : isIso u <;> simp [h] at huM ⊢
    have hex : ∃ v ∈ S, adj G u v := by
      apply Classical.byContradiction
      intro hnone
      have ht : isIso u = true := List.all_eq_true.mpr (fun v hv => decide_eq_true (fun h => hnone ⟨v, hv, h⟩))
      rw [ht] at hnotIso; simp at hnotIso
    obtain ⟨v, hvS, huv⟩ := hex
    have hp := hpriv u huS
    have hpne : priv u ≠ u := by
      intro heq
      have hna := (hp.2 v hvS huv.1.symm).2
      rw [heq] at hna
      exact hna (adj_symm huv)
    rcases hp.1 with h | h
    · exact False.elim (hpne h)
    · exact h
  let U_words := U.map (wordOfVertex G)
  let P_words := (U.map priv).map (wordOfVertex G)
  have hrank_bound : U.length + 2 * rank (F.map (wordVec G.d)) ≤ 2 ^ G.d := by
    have hb := orthogonality_quotient_bound F U_words P_words
      (by simp [U_words, P_words])
      hF_int
      (by
        intro x hx u hu
        obtain ⟨vl, hvl, rfl⟩ := List.mem_map.mp ((hF_mem x).mp hx)
        obtain ⟨vu, hvu, rfl⟩ := List.mem_map.mp hu
        have hvlM := List.mem_filter.mp hvl
        have hvuM := List.mem_filter.mp hvu
        have hna : ¬ adj G vl vu := decide_eq_true_eq.mp (List.all_eq_true.mp hvlM.2 vu hvuM.1)
        by_cases heq : vl = vu
        · subst heq; exact ⟨⟨0, hd1⟩, rfl⟩
        · apply Classical.byContradiction
          intro hnone; apply hna
          exact ⟨heq, fun i h => hnone ⟨i, congrArg Fin.val h⟩⟩)
      (by
        intro x hx p hp
        obtain ⟨vl, hvl, rfl⟩ := List.mem_map.mp ((hF_mem x).mp hx)
        obtain ⟨vp, hvp, rfl⟩ := List.mem_map.mp hp
        obtain ⟨vu, hvu, rfl⟩ := List.mem_map.mp hvp
        have hvlM := List.mem_filter.mp hvl
        have hvuM := List.mem_filter.mp hvu
        have hne : vl ≠ vu := by
          intro heq; subst heq
          have h1 := hvlM.2; have h2 := hvuM.2; rw [h1] at h2; simp at h2
        have hna := ((hpriv vu hvuM.1).2 vl hvlM.1 hne).2
        have hpne := ((hpriv vu hvuM.1).2 vl hvlM.1 hne).1
        apply Classical.byContradiction
        intro hnone; apply hna
        exact ⟨hpne.symm, fun i h => hnone ⟨i, congrArg Fin.val h⟩⟩)
      (by
        intro k j
        have hkU : k.val < U.length := by have := k.isLt; simp only [U_words, List.length_map] at this; exact this
        have hjU : j.val < U.length := by have := j.isLt; simp only [P_words, List.length_map] at this; exact this
        have hUk : U_words[k.val] = wordOfVertex G U[k.val] := by simp [U_words]
        have hPj : P_words[j.val] = wordOfVertex G (priv U[j.val]) := by simp [P_words]
        rw [hUk, hPj]
        constructor
        · intro hall
          apply Classical.byContradiction
          intro hkj
          have hne_u : U[k.val] ≠ U[j.val] := by
            intro heq
            have haux : ∀ (M : List (Vertex G)), M.Nodup → (a b : Nat) → (ha : a < M.length) → (hb : b < M.length) →
                M[a] = M[b] → a = b := by
              intro M; induction M with
              | nil => intro _ _ _ ha _ _; simp at ha
              | cons x xs ih =>
                intro hM a b ha hb h
                have ⟨hx, hxs⟩ := List.nodup_cons.mp hM
                cases a with
                | zero => cases b with
                  | zero => rfl
                  | succ b' => simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h; exact False.elim (hx (h ▸ List.getElem_mem _))
                | succ a' => cases b with
                  | zero => simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h; exact False.elim (hx (h.symm ▸ List.getElem_mem _))
                  | succ b' => simp only [List.getElem_cons_succ] at h; exact congrArg Nat.succ (ih hxs a' b' (Nat.lt_of_succ_lt_succ ha) (Nat.lt_of_succ_lt_succ hb) h)
            exact hkj (haux U hU_nd k.val j.val hkU hjU heq)
          have hUjS : U[j.val] ∈ S := (List.mem_filter.mp (List.getElem_mem hjU)).1
          have hUkS : U[k.val] ∈ S := (List.mem_filter.mp (List.getElem_mem hkU)).1
          have hna := ((hpriv U[j.val] hUjS).2 U[k.val] hUkS hne_u).2
          have hpne := ((hpriv U[j.val] hUjS).2 U[k.val] hUkS hne_u).1
          apply hna
          exact ⟨hpne.symm, fun i h => hall i (congrArg Fin.val h)⟩
        · intro heq i
          have hkj : U[k.val] = U[j.val] := by congr 1
          rw [hkj]
          have hadj := hU_adj_priv U[j.val] (List.getElem_mem hjU)
          exact fun h => hadj.2 i (Fin.ext h))
    simpa [U_words] using hb
  -- Full compression on F
  obtain ⟨F', hF'_nd, hF'_int, hF'_down, hF'_len, hF'_wt, hF'_rk, hF'_max⟩ :=
    exists_compressed_downset hsort hF_nd hF_int
  have hF'_ne : F' ≠ [] := by
    intro hnil; rw [hnil] at hF'_len; exact hF_ne (List.eq_nil_of_length_eq_zero hF'_len.symm)
  let D := supportDownset F'
  have hD_nd : D.Nodup := supportDownset_nodup F'
  have hD_down : IsDownset D := fun m hm k hkm => supportDownset_downclosed hF'_down hm hkm
  have hD_cf : ComplFree D := fun m hm => supportDownset_compl_free hF'_int hm
  have hD_rk : D.length ≤ rank (F.map (wordVec G.d)) :=
    Nat.le_trans (supportDownset_length_le_rank F') hF'_rk
  have hD_zero : (⟨0, Nat.two_pow_pos G.d⟩ : Fin (2 ^ G.d)) ∈ D := by
    obtain ⟨x0, hx0⟩ := List.exists_mem_of_ne_nil F' hF'_ne
    rw [mem_supportDownset_iff]
    apply coordDownset_le hF'_down hx0
    intro i; simp [maskWord, maskBit]
  -- F' weight ≤ ∑_{m ∈ D} maskWeight m
  have hF'_le_Dwt : familyWeight (padW G) F' ≤ D.foldr (fun m acc => maskWeight G.t (padW G) m + acc) 0 := by
    have hsub : ∀ v ∈ F'.flatMap (cellVertices G), v ∈ downsetVertices G ht0 D := by
      intro v hv
      obtain ⟨x, hxF', hvx⟩ := List.mem_flatMap.mp hv
      have hwx : wordOfVertex G v = x := (mem_cellVertices G x v).mp hvx
      exact List.mem_flatMap.mpr ⟨supportMask x, supportMask_mem_supportDownset hF'_down hxF',
        (mem_maskVertices G ht0 _ v).mpr (by rw [hwx])⟩
    have hle := nodup_length_le_of_sub _ _ (flatMap_cellVertices_nodup G hF'_nd) hsub
    rw [flatMap_length_sum, downsetVertices_length] at hle
    have hfold : F'.foldr (fun x acc => (cellVertices G x).length + acc) 0 = familyWeight (padW G) F' := by
      unfold familyWeight; congr 1; funext x acc; rw [cellVertices_length]
    rwa [hfold] at hle
  -- Since U.length ≥ 1 and U.length + 2 * D.length ≤ 2^d = 2 * 2^(d-1), we have D.length < 2^(d-1)!
  have hpow : 2 ^ G.d = 2 * 2 ^ (G.d - 1) := by
    have : G.d = (G.d - 1) + 1 := by omega
    conv => lhs; rw [this]
    exact pow_two_succ (G.d - 1)
  have hD_lt : D.length < 2 ^ (G.d - 1) := by omega
  obtain ⟨D', mh, hD'_nd, hD'_down, hD'_cf, hD_sub_D', hD'_len, hmh_in, hmh_not, hmh_pop⟩ :=
    exists_complete_downset_with_heavy hd1 hD_nd hD_down hD_cf hD_zero hD_lt
  let I := downsetVertices G ht0 D'
  have hI_ind : IsIndependent G I := downsetVertices_indep G ht0 hD'_nd hD'_down hD'_cf
  -- Lower bound I.length by splitting D' into D and D' \ D (with mh ∈ D' \ D)
  let Dnew := D'.filter (fun m => decide (m ∉ D))
  have hsplit_sum : D'.foldr (fun m acc => maskWeight G.t (padW G) m + acc) 0 =
      (D'.filter (fun m => decide (m ∈ D))).foldr (fun m acc => maskWeight G.t (padW G) m + acc) 0 +
      Dnew.foldr (fun m acc => maskWeight G.t (padW G) m + acc) 0 := by
    have haux : ∀ (p : Fin (2 ^ G.d) → Bool) (f : Fin (2 ^ G.d) → Nat) (M : List (Fin (2 ^ G.d))),
        M.foldr (fun m acc => f m + acc) 0 =
        (M.filter p).foldr (fun m acc => f m + acc) 0 +
        (M.filter (fun m => !p m)).foldr (fun m acc => f m + acc) 0 := by
      intro p f M; induction M with
      | nil => rfl
      | cons a as ih =>
        cases hpa : p a <;> simp [hpa, ih] <;> omega
    have h := haux (fun m => decide (m ∈ D)) (maskWeight G.t (padW G)) D'
    have heq_f : D'.filter (fun m => !decide (m ∈ D)) = Dnew := by
      apply List.filter_congr; intro m _; by_cases hm : m ∈ D <;> simp [hm]
    rwa [heq_f] at h
  have hD_filt_eq : (D'.filter (fun m => decide (m ∈ D))).foldr (fun m acc => maskWeight G.t (padW G) m + acc) 0 =
      D.foldr (fun m acc => maskWeight G.t (padW G) m + acc) 0 := by
    have haux : ∀ (f : Fin (2 ^ G.d) → Nat) (A B : List (Fin (2 ^ G.d))),
        A.Nodup → B.Nodup → (∀ x, x ∈ A ↔ x ∈ B) →
        A.foldr (fun m acc => f m + acc) 0 = B.foldr (fun m acc => f m + acc) 0 := by
      intro f A
      induction A with
      | nil =>
        intro B _ _ hiff
        have hnil : B = [] := by
          cases B with | nil => rfl | cons b _ => exact False.elim (by simpa using (hiff b).mpr (List.mem_cons_self ..))
        rw [hnil]
      | cons a as ih =>
        intro B hAnd hBnd hiff
        have ⟨ha, has⟩ := List.nodup_cons.mp hAnd
        have haB : a ∈ B := (hiff a).mp (List.mem_cons_self ..)
        have hpull : ∀ (M : List (Fin (2 ^ G.d))), a ∈ M → M.Nodup →
            M.foldr (fun m acc => f m + acc) 0 = f a + (M.erase a).foldr (fun m acc => f m + acc) 0 := by
          intro M haM hMnd; induction M with
          | nil => simp at haM
          | cons b bs ihM =>
            have ⟨hb, hbs⟩ := List.nodup_cons.mp hMnd
            by_cases hba : b = a
            · subst hba; simp [List.erase_cons_head]
            · have hbeq : (b == a) = false := beq_false_of_ne hba
              have ha_bs : a ∈ bs := by rcases List.mem_cons.mp haM with rfl | h; exact False.elim (hba rfl); exact h
              simp only [List.foldr_cons, List.erase_cons_tail (a := a) (b := b) (by simp [hbeq])]
              rw [ihM ha_bs hbs]; omega
        have hBnd_e : (B.erase a).Nodup := by
          clear ih hAnd hiff haB hpull
          induction B with
          | nil => exact List.nodup_nil
          | cons b bs ihB =>
            have ⟨hb, hbs⟩ := List.nodup_cons.mp hBnd
            by_cases hba : b = a
            · subst hba; simp [List.erase_cons_head, hbs]
            · have hbeq : (b == a) = false := beq_false_of_ne hba
              simp only [List.erase_cons_tail (a := a) (b := b) (by simp [hbeq]), List.nodup_cons]
              exact ⟨fun hm => hb (List.mem_of_mem_erase hm), ihB hbs⟩
        have hiff_e : ∀ x, x ∈ as ↔ x ∈ B.erase a := by
          intro x; constructor
          · intro hx
            have hxa : x ≠ a := fun h => ha (h ▸ hx)
            have hxB : x ∈ B := (hiff x).mp (List.mem_cons_of_mem a hx)
            clear ih hAnd hBnd hiff haB hpull hBnd_e
            induction B with
            | nil => simp at hxB
            | cons b bs ihB =>
              by_cases hba : b = a
              · subst hba; simp only [List.erase_cons_head]
                rcases List.mem_cons.mp hxB with rfl | h; exact False.elim (hxa rfl); exact h
              · have hbeq : (b == a) = false := beq_false_of_ne hba
                simp only [List.erase_cons_tail (a := a) (b := b) (by simp [hbeq])]
                rcases List.mem_cons.mp hxB with rfl | h; exact List.mem_cons_self ..; exact List.mem_cons_of_mem b (ihB h)
          · intro hxe
            have hxa : x ≠ a := by
              intro h; subst h
              clear ih hAnd hiff haB hpull hBnd_e
              induction B with
              | nil => simp at hxe
              | cons b bs ihB =>
                have ⟨hb, hbs⟩ := List.nodup_cons.mp hBnd
                by_cases hbx : b = x
                · subst hbx; simp [List.erase_cons_head] at hxe; exact hb hxe
                · have hbeq : (b == x) = false := beq_false_of_ne hbx
                  simp only [List.erase_cons_tail (a := x) (b := b) (by simp [hbeq]), List.mem_cons] at hxe
                  rcases hxe with rfl | h; exact hbx rfl; exact ihB hbs h
            have hxB := List.mem_of_mem_erase hxe
            rcases List.mem_cons.mp ((hiff x).mpr hxB) with rfl | h
            · exact False.elim (hxa rfl)
            · exact h
        rw [hpull B haB hBnd, List.foldr_cons, ih (B.erase a) has hBnd_e hiff_e]
    apply haux (maskWeight G.t (padW G)) _ D (nodup_filter _ _ hD'_nd) hD_nd
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun hx => ⟨hD_sub_D' x hx, hx⟩⟩
  have hDnew_len : Dnew.length = 2 ^ (G.d - 1) - D.length := by
    have hsplit_len : (D'.filter (fun m => decide (m ∈ D))).length + Dnew.length = D'.length := by
      have haux : ∀ (p : Fin (2 ^ G.d) → Bool) (M : List (Fin (2 ^ G.d))),
          (M.filter p).length + (M.filter (fun m => !p m)).length = M.length := by
        intro p M; induction M with
        | nil => rfl
        | cons a as ih => cases hpa : p a <;> simp [hpa] <;> omega
      have h := haux (fun m => decide (m ∈ D)) D'
      have heq_f : D'.filter (fun m => !decide (m ∈ D)) = Dnew := by
        apply List.filter_congr; intro m _; by_cases hm : m ∈ D <;> simp [hm]
      rwa [heq_f] at h
    have hlen_D : (D'.filter (fun m => decide (m ∈ D))).length = D.length := by
      have h1 := nodup_length_le_of_sub _ D (nodup_filter _ _ hD'_nd) (fun x hx => decide_eq_true_eq.mp (List.mem_filter.mp hx).2)
      have h2 := nodup_length_le_of_sub D _ hD_nd (fun x hx => List.mem_filter.mpr ⟨hD_sub_D' x hx, decide_eq_true hx⟩)
      omega
    omega
  -- Every m ∈ Dnew has maskWeight ≥ 2, and mh ∈ Dnew has maskWeight ≥ 2^((G.d+1)/2)
  have hpadW_pos : ∀ i a, a < G.t i → 1 ≤ padW G i a := fun i a ha => by
    simp only [padW, ha, ↓reduceDIte]; exact G.w_pos i ⟨a, ha⟩
  have hDnew_wt : 2 * (Dnew.length - 1) + 2 ^ ((G.d + 1) / 2) ≤
      Dnew.foldr (fun m acc => maskWeight G.t (padW G) m + acc) 0 := by
    have hmh_new : mh ∈ Dnew := List.mem_filter.mpr ⟨hmh_in, decide_eq_true hmh_not⟩
    have hmh_wt : 2 ^ ((G.d + 1) / 2) ≤ maskWeight G.t (padW G) mh := by
      calc 2 ^ ((G.d + 1) / 2) ≤ 2 ^ maskPopcount mh := Nat.pow_le_pow_right (by decide) hmh_pop
        _ ≤ maskWeight G.t (padW G) mh := maskWeight_ge_two_pow ht3 hpadW_pos mh
    have hall_ge2 : ∀ m ∈ Dnew, 2 ≤ maskWeight G.t (padW G) m := by
      intro m hm
      have hm_notD : m ∉ D := decide_eq_true_eq.mp (List.mem_filter.mp hm).2
      have hm_ne0 : m.val ≠ 0 := by
        intro h0
        have : m = ⟨0, Nat.two_pow_pos G.d⟩ := Fin.ext h0
        exact hm_notD (this ▸ hD_zero)
      have hpop1 : 1 ≤ maskPopcount m := by
        have hnz : maskPopcount m ≠ 0 := fun h => hm_ne0 ((maskPopcount_zero_iff m).mp h)
        omega
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ maskPopcount m := Nat.pow_le_pow_right (by decide) hpop1
        _ ≤ maskWeight G.t (padW G) m := maskWeight_ge_two_pow ht3 hpadW_pos m
    have hsum_with_heavy : ∀ (M : List (Fin (2 ^ G.d))), mh ∈ M →
        (∀ m ∈ M, 2 ≤ maskWeight G.t (padW G) m) →
        2 * (M.length - 1) + 2 ^ ((G.d + 1) / 2) ≤ M.foldr (fun m acc => maskWeight G.t (padW G) m + acc) 0 := by
      intro M hM hall
      induction M with
      | nil => simp at hM
      | cons a as ih =>
        simp only [List.foldr_cons, List.length_cons]
        rcases List.mem_cons.mp hM with rfl | hmas
        · have hrest : 2 * as.length ≤ as.foldr (fun m acc => maskWeight G.t (padW G) m + acc) 0 := by
            clear hmh_wt hM ih
            induction as with
            | nil => simp
            | cons b bs ihb =>
              simp only [List.length_cons, List.foldr_cons]
              have h1 := hall b (List.mem_cons_of_mem mh (List.mem_cons_self ..))
              have h2 := ihb (fun m hm => hall m (by rcases List.mem_cons.mp hm with rfl | h; exact List.mem_cons_self ..; exact List.mem_cons_of_mem mh (List.mem_cons_of_mem b h)))
              omega
          omega
        · have h1 := hall a (List.mem_cons_self ..)
          have h2 := ih hmas (fun m hm => hall m (List.mem_cons_of_mem a hm))
          have has_pos : 1 ≤ as.length := by cases as with | nil => simp at hmas | cons _ _ => simp
          omega
    exact hsum_with_heavy Dnew hmh_new hall_ge2
  have hpow_ge2 : 2 ≤ 2 ^ ((G.d + 1) / 2) := by
    have hexp : 1 ≤ (G.d + 1) / 2 := by omega
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ ((G.d + 1) / 2) := Nat.pow_le_pow_right (by decide) hexp
  refine ⟨I, hI_ind, ?_⟩
  rw [downsetVertices_length, hsplit_sum, hD_filt_eq]
  have hL_le_Dwt : L.length ≤ D.foldr (fun m acc => maskWeight G.t (padW G) m + acc) 0 :=
    Nat.le_trans hL_le_Fwt (Nat.le_trans hF'_wt hF'_le_Dwt)
  omega

/-- Pure-social bound (`L = ∅`): `S.length ≤ 2 ^ G.d`. -/
private theorem pure_social_rank_bound {G : MultipartiteProduct}
    {S : List (Vertex G)} (hS : IsIrredundant G S)
    (hnoL : ∀ u ∈ S, ∃ v ∈ S, adj G u v) :
    S.length ≤ 2 ^ G.d := by
  let priv : Vertex G → Vertex G := fun u =>
    if h : u ∈ S then Classical.choose (hS.2 u h) else u
  have hpriv : ∀ u ∈ S, IsPrivateNeighbor G S u (priv u) := fun u hu => by
    simp only [priv, hu, ↓reduceDIte]; exact Classical.choose_spec (hS.2 u hu)
  have hadj_priv : ∀ u ∈ S, adj G u (priv u) := by
    intro u hu
    obtain ⟨v, hvS, huv⟩ := hnoL u hu
    have hp := hpriv u hu
    have hpne : priv u ≠ u := by
      intro heq
      have hna := (hp.2 v hvS huv.1.symm).2
      rw [heq] at hna
      exact hna (adj_symm huv)
    rcases hp.1 with h | h
    · exact False.elim (hpne h)
    · exact h
  let U_words := S.map (wordOfVertex G)
  let P_words := (S.map priv).map (wordOfVertex G)
  have hb := orthogonality_quotient_bound [] U_words P_words
    (by simp [U_words, P_words])
    (fun _ h => by simp at h)
    (fun _ h => by simp at h)
    (fun _ h => by simp at h)
    (by
      intro k j
      have hkS : k.val < S.length := by have := k.isLt; simp only [U_words, List.length_map] at this; exact this
      have hjS : j.val < S.length := by have := j.isLt; simp only [P_words, List.length_map] at this; exact this
      have hUk : U_words[k.val] = wordOfVertex G S[k.val] := by simp [U_words]
      have hPj : P_words[j.val] = wordOfVertex G (priv S[j.val]) := by simp [P_words]
      rw [hUk, hPj]
      constructor
      · intro hall
        apply Classical.byContradiction
        intro hkj
        have hne_s : S[k.val] ≠ S[j.val] := by
          intro heq
          have haux : ∀ (M : List (Vertex G)), M.Nodup → (a b : Nat) → (ha : a < M.length) → (hb : b < M.length) →
              M[a] = M[b] → a = b := by
            intro M; induction M with
            | nil => intro _ _ _ ha _ _; simp at ha
            | cons x xs ih =>
              intro hM a b ha hb h
              have ⟨hx, hxs⟩ := List.nodup_cons.mp hM
              cases a with
              | zero => cases b with
                | zero => rfl
                | succ b' => simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h; exact False.elim (hx (h ▸ List.getElem_mem _))
              | succ a' => cases b with
                | zero => simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h; exact False.elim (hx (h.symm ▸ List.getElem_mem _))
                | succ b' => simp only [List.getElem_cons_succ] at h; exact congrArg Nat.succ (ih hxs a' b' (Nat.lt_of_succ_lt_succ ha) (Nat.lt_of_succ_lt_succ hb) h)
          exact hkj (haux S hS.1 k.val j.val hkS hjS heq)
        have hna := ((hpriv S[j.val] (List.getElem_mem hjS)).2 S[k.val] (List.getElem_mem hkS) hne_s).2
        have hpne := ((hpriv S[j.val] (List.getElem_mem hjS)).2 S[k.val] (List.getElem_mem hkS) hne_s).1
        apply hna
        exact ⟨hpne.symm, fun i h => hall i (congrArg Fin.val h)⟩
      · intro heq i
        have hkj : S[k.val] = S[j.val] := by congr 1
        rw [hkj]
        have hadj := hadj_priv S[j.val] (List.getElem_mem hjS)
        exact fun h => hadj.2 i (Fin.ext h))
  simp only [U_words, List.length_map] at hb
  omega

/-! ### Helper to transport independent/irredundant sets across graph isomorphisms -/

private theorem transport_irredundant {G G' : MultipartiteProduct}
    (φ : Vertex G → Vertex G') (ψ : Vertex G' → Vertex G)
    (hψφ : ∀ v, ψ (φ v) = v) (_hφψ : ∀ v', φ (ψ v') = v')
    (hadj : ∀ u v, adj G u v ↔ adj G' (φ u) (φ v))
    {S : List (Vertex G)} (hS : IsIrredundant G S) :
    IsIrredundant G' (S.map φ) := by
  have hφ_inj : ∀ u v, φ u = φ v → u = v := fun u v h => by
    have := congrArg ψ h; rwa [hψφ, hψφ] at this
  have hnd : (S.map φ).Nodup := by
    have haux : ∀ (L : List (Vertex G)), L.Nodup → (L.map φ).Nodup := by
      intro L hL; induction L with
      | nil => exact List.nodup_nil
      | cons a as ih =>
        have ⟨ha, has⟩ := List.nodup_cons.mp hL
        rw [List.map_cons, List.nodup_cons]
        exact ⟨fun hm => by obtain ⟨b, hb, hbe⟩ := List.mem_map.mp hm; exact ha (hφ_inj b a hbe ▸ hb), ih has⟩
    exact haux S hS.1
  refine ⟨hnd, ?_⟩
  intro u' hu'
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hu'
  obtain ⟨p, hp⟩ := hS.2 u hu
  refine ⟨φ p, ?_, ?_⟩
  · rcases hp.1 with rfl | h
    · exact Or.inl rfl
    · exact Or.inr ((hadj u p).mp h)
  · intro v' hv' hvne
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hv'
    have hvu : v ≠ u := fun h => hvne (congrArg φ h)
    have ⟨hpv, hna⟩ := hp.2 v hv hvu
    exact ⟨fun h => hpv (hφ_inj p v h), fun h => hna ((hadj v p).mpr h)⟩

private theorem transport_independent {G G' : MultipartiteProduct}
    (φ : Vertex G → Vertex G') (ψ : Vertex G' → Vertex G)
    (_hψφ : ∀ v, ψ (φ v) = v) (hφψ : ∀ v', φ (ψ v') = v')
    (hadj : ∀ u v, adj G u v ↔ adj G' (φ u) (φ v))
    {I' : List (Vertex G')} (hI' : IsIndependent G' I') :
    IsIndependent G (I'.map ψ) := by
  have hψ_inj : ∀ u' v', ψ u' = ψ v' → u' = v' := fun u' v' h => by
    have := congrArg φ h; rwa [hφψ, hφψ] at this
  have hnd : (I'.map ψ).Nodup := by
    have haux : ∀ (L : List (Vertex G')), L.Nodup → (L.map ψ).Nodup := by
      intro L hL; induction L with
      | nil => exact List.nodup_nil
      | cons a as ih =>
        have ⟨ha, has⟩ := List.nodup_cons.mp hL
        rw [List.map_cons, List.nodup_cons]
        exact ⟨fun hm => by obtain ⟨b, hb, hbe⟩ := List.mem_map.mp hm; exact ha (hψ_inj b a hbe ▸ hb), ih has⟩
    exact haux I' hI'.1
  refine ⟨hnd, ?_⟩
  intro u hu v hv hadj_uv
  obtain ⟨u', hu', rfl⟩ := List.mem_map.mp hu
  obtain ⟨v', hv', rfl⟩ := List.mem_map.mp hv
  have h' := (hadj (ψ u') (ψ v')).mp hadj_uv
  rw [hφψ u', hφψ v'] at h'
  exact hI'.2 u' hu' v' hv' h'

/-! ### Main Theorem 1: Alon–Defant Conjecture 1.2 (`IR(G) = Γ(G) = α(G)`) -/

/-- **Main Theorem 1 (Alon–Defant Conjecture 1.2 / Burcroff's Conjecture / Defant–Iyer)**:
    For every finite direct product `G` of complete multipartite graphs (with arbitrary unequal
    positive part sizes) and every irredundant set `S` of `G`, there exists an independent set `I`
    of `G` with `|I| ≥ |S|`. Consequently `IR(G) = Γ(G) = α(G)`. -/
theorem alon_defant_conjecture_1_2 (G : MultipartiteProduct) (S : List (Vertex G))
    (hS : IsIrredundant G S) :
    ∃ I : List (Vertex G), IsIndependent G I ∧ S.length ≤ I.length := by
  -- Case 1: d = 0 (nullary product, no edges)
  by_cases hd0 : G.d = 0
  · refine ⟨S, indep_of_edgeless (fun u v hadj => ?_) hS, Nat.le_refl _⟩
    exact hadj.1 (funext (fun i => Fin.elim0 (hd0 ▸ i)))
  -- Case 2: some factor has 0 parts (empty graph)
  by_cases ht0 : ∃ i : Fin G.d, G.t i = 0
  · obtain ⟨i0, hi0⟩ := ht0
    refine ⟨S, indep_of_edgeless (fun u _ _ => Fin.elim0 (hi0 ▸ (u i0).1)) hS, Nat.le_refl _⟩
  -- Case 3: some factor has 1 part (edgeless graph)
  by_cases ht1 : ∃ i : Fin G.d, G.t i = 1
  · obtain ⟨i0, hi0⟩ := ht1
    refine ⟨S, indep_of_edgeless (fun u v hadj => ?_) hS, Nat.le_refl _⟩
    have h1 := (u i0).1.isLt
    have h2 := (v i0).1.isLt
    exact hadj.2 i0 (Fin.ext (by omega))
  -- Case 4: some factor has 2 parts (bipartite graph)
  by_cases ht2 : ∃ i : Fin G.d, G.t i = 2
  · obtain ⟨i0, hi0⟩ := ht2
    obtain ⟨I, hI, hlen⟩ := bipartite_case i0 hi0 hS
    exact ⟨I, hI, by omega⟩
  -- Case 5: d = 1 (single complete multipartite graph)
  by_cases hd1 : G.d = 1
  · exact single_factor_case hd1 hS
  -- Main case: d ≥ 2 and all t i ≥ 3
  have hd_ge2 : 2 ≤ G.d := by omega
  have ht_ge3 : ∀ i : Fin G.d, 3 ≤ G.t i := by
    intro i
    have hne0 : G.t i ≠ 0 := fun h => ht0 ⟨i, h⟩
    have hne1 : G.t i ≠ 1 := fun h => ht1 ⟨i, h⟩
    have hne2 : G.t i ≠ 2 := fun h => ht2 ⟨i, h⟩
    omega
  -- Sort part sizes via graph isomorphism
  obtain ⟨G', hd_eq, ht_eq, hsort, φ, ψ, hψφ, hφψ, hadj_iso⟩ := exists_sorted_iso G
  have hS' : IsIrredundant G' (S.map φ) := transport_irredundant φ ψ hψφ hφψ hadj_iso hS
  have hd'_ge2 : 2 ≤ G'.d := by omega
  have ht'_ge3 : ∀ i : Fin G'.d, 3 ≤ G'.t i := fun i => by
    have h := ht_eq ⟨i.val, hd_eq ▸ i.isLt⟩
    have h3 := ht_ge3 ⟨i.val, hd_eq ▸ i.isLt⟩
    simpa using (h.symm ▸ h3)
  -- Obtain independent set I' in G' with |I'| ≥ |S.map φ| = |S|
  suffices hsuff : ∃ I' : List (Vertex G'), IsIndependent G' I' ∧ (S.map φ).length ≤ I'.length by
    obtain ⟨I', hI', hlen'⟩ := hsuff
    refine ⟨I'.map ψ, transport_independent φ ψ hψφ hφψ hadj_iso hI', ?_⟩
    simpa using hlen'
  let S' := S.map φ
  by_cases hU : ∃ u ∈ S', ∃ v ∈ S', adj G' u v
  · by_cases hL : ∃ u ∈ S', ∀ v ∈ S', ¬ adj G' u v
    · obtain ⟨I', hI', hlen⟩ := sorted_main_mixed_bound hsort hd'_ge2 ht'_ge3 hS' hL hU
      exact ⟨I', hI', by omega⟩
    · -- Pure social case: L = ∅, so |S'| ≤ 2^d
      have hnoL : ∀ u ∈ S', ∃ v ∈ S', adj G' u v := by
        intro u hu
        apply Classical.byContradiction
        intro hnone
        exact hL ⟨u, hu, fun v hv hadj => hnone ⟨v, hv, hadj⟩⟩
      have hrank := pure_social_rank_bound hS' hnoL
      by_cases hd3 : 3 ≤ G'.d
      · let i0 : Fin G'.d := ⟨0, by omega⟩
        let a0 : Fin (G'.t i0) := ⟨0, by have := ht'_ge3 i0; omega⟩
        refine ⟨slabVertices G' i0 a0, slabVertices_indep G' i0 a0, ?_⟩
        have h1 := slabVertices_length_ge_three_pow G' ht'_ge3 i0 a0
        have h2 := two_pow_lt_three_pow G'.d hd3
        omega
      · -- d = 2
        have hd2_eq : G'.d = 2 := by omega
        let i0 : Fin G'.d := ⟨0, by omega⟩
        let i1 : Fin G'.d := ⟨1, by omega⟩
        have hS'_le4 : S'.length ≤ 4 := by rw [hd2_eq] at hrank; omega
        by_cases hbig0 : 4 ≤ (allFactorVertices G' i0).length
        · let a1 : Fin (G'.t i1) := ⟨0, by have := ht'_ge3 i1; omega⟩
          refine ⟨slabVertices G' i1 a1, slabVertices_indep G' i1 a1, ?_⟩
          have hslab : (allFactorVertices G' i0).length ≤ (slabVertices G' i1 a1).length := by
            unfold slabVertices
            rw [productEnum_length]
            unfold wordProdNat
            have hfin2 : List.finRange G'.d = [i0, i1] := by
              have hlen : (List.finRange G'.d).length = 2 := by simp [hd2_eq]
              have h0 : (List.finRange G'.d)[0]'(by omega) = i0 := Fin.ext (by simp [i0])
              have h1 : (List.finRange G'.d)[1]'(by omega) = i1 := Fin.ext (by simp [i1])
              cases hL2 : List.finRange G'.d with
              | nil => simp [hL2] at hlen
              | cons x xs =>
                cases xs with
                | nil => simp [hL2] at hlen
                | cons y ys =>
                  cases ys with
                  | nil =>
                    simp only [hL2, List.getElem_cons_zero] at h0
                    simp only [hL2, List.getElem_cons_succ, List.getElem_cons_zero] at h1
                    rw [h0, h1]
                  | cons _ _ => simp [hL2] at hlen
            rw [hfin2]
            have hne01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
            simp only [List.foldr_cons, List.foldr_nil, hne01, ↓reduceDIte, partVertices_length, Nat.mul_one]
            have hw1 := G'.w_pos i1 a1
            calc (allFactorVertices G' i0).length = (allFactorVertices G' i0).length * 1 := (Nat.mul_one _).symm
              _ ≤ (allFactorVertices G' i0).length * G'.w i1 a1 := Nat.mul_le_mul_left _ hw1
          have hS'eq : S'.length = (S.map φ).length := rfl
          omega
        · by_cases hbig1 : 4 ≤ (allFactorVertices G' i1).length
          · let a0 : Fin (G'.t i0) := ⟨0, by have := ht'_ge3 i0; omega⟩
            refine ⟨slabVertices G' i0 a0, slabVertices_indep G' i0 a0, ?_⟩
            have hslab : (allFactorVertices G' i1).length ≤ (slabVertices G' i0 a0).length := by
              unfold slabVertices
              rw [productEnum_length]
              unfold wordProdNat
              have hfin2 : List.finRange G'.d = [i0, i1] := by
                have hlen : (List.finRange G'.d).length = 2 := by simp [hd2_eq]
                have h0 : (List.finRange G'.d)[0]'(by omega) = i0 := Fin.ext (by simp [i0])
                have h1 : (List.finRange G'.d)[1]'(by omega) = i1 := Fin.ext (by simp [i1])
                cases hL2 : List.finRange G'.d with
                | nil => simp [hL2] at hlen
                | cons x xs =>
                  cases xs with
                  | nil => simp [hL2] at hlen
                  | cons y ys =>
                    cases ys with
                    | nil =>
                      simp only [hL2, List.getElem_cons_zero] at h0
                      simp only [hL2, List.getElem_cons_succ, List.getElem_cons_zero] at h1
                      rw [h0, h1]
                    | cons _ _ => simp [hL2] at hlen
              rw [hfin2]
              have hne10 : i1 ≠ i0 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
              simp only [List.foldr_cons, List.foldr_nil, ↓reduceDIte, hne10, partVertices_length, Nat.mul_one]
              have hw0 := G'.w_pos i0 a0
              calc (allFactorVertices G' i1).length = 1 * (allFactorVertices G' i1).length := (Nat.one_mul _).symm
                _ ≤ G'.w i0 a0 * (allFactorVertices G' i1).length := Nat.mul_le_mul_right _ hw0
            have hS'eq : S'.length = (S.map φ).length := rfl
            omega
          · -- Both factors have total size ≤ 3 and ≥ 3 parts, so G' = K_3 × K_3!
            have hfac_eq3 : ∀ i : Fin G'.d, (allFactorVertices G' i).length ≤ 3 →
                G'.t i = 3 ∧ ∀ a : Fin (G'.t i), G'.w i a = 1 := by
              intro i hle3
              rw [allFactorVertices_length] at hle3
              have hge_len : ∀ (L : List (Fin (G'.t i))), L.length ≤ L.foldr (fun a acc => G'.w i a + acc) 0 := by
                intro L; induction L with
                | nil => exact Nat.le_refl 0
                | cons a as ih => simp only [List.length_cons, List.foldr_cons]; have := G'.w_pos i a; omega
              have h1 := hge_len (List.finRange (G'.t i))
              simp only [List.length_finRange] at h1
              have h3 := ht'_ge3 i
              have hti3 : G'.t i = 3 := by omega
              refine ⟨hti3, ?_⟩
              intro a
              have hge_a : G'.w i a + (G'.t i - 1) ≤ (List.finRange (G'.t i)).foldr (fun b acc => G'.w i b + acc) 0 := by
                have haux : ∀ (L : List (Fin (G'.t i))), a ∈ L →
                    G'.w i a + (L.length - 1) ≤ L.foldr (fun b acc => G'.w i b + acc) 0 := by
                  intro L haL; induction L with
                  | nil => simp at haL
                  | cons b bs ih =>
                    simp only [List.foldr_cons, List.length_cons]
                    rcases List.mem_cons.mp haL with rfl | habs
                    · have := hge_len bs; omega
                    · have h1 := G'.w_pos i b
                      have h2 := ih habs
                      have hbs_pos : 1 ≤ bs.length := by cases bs with | nil => simp at habs | cons _ _ => simp
                      omega
                have h := haux (List.finRange (G'.t i)) (List.mem_finRange a)
                simpa using h
              have := G'.w_pos i a
              omega
            have ⟨ht0_3, hw0_1⟩ := hfac_eq3 i0 (by omega)
            have ⟨ht1_3, hw1_1⟩ := hfac_eq3 i1 (by omega)
            have hS'_le3 : S'.length ≤ 3 := k3_x_k3_no_4_social hd2_eq ht0_3 ht1_3 hw0_1 hw1_1 hS' hnoL
            let a0 : Fin (G'.t i0) := ⟨0, by omega⟩
            refine ⟨slabVertices G' i0 a0, slabVertices_indep G' i0 a0, ?_⟩
            have h3 := slabVertices_length_ge_three_pow G' ht'_ge3 i0 a0
            rw [hd2_eq] at h3
            have hS'eq : S'.length = (S.map φ).length := rfl
            simp at h3; omega
  · -- S' is already independent!
    refine ⟨S', ⟨hS'.1, fun u hu v hv hadj => hU ⟨u, hu, v, hv, hadj⟩⟩, Nat.le_refl _⟩

/-! ### Main Theorem 2: Strict Replacement (`d ≥ 3`, all `t i ≥ 3`) -/

/-- **Main Theorem 2 (Strict Replacement, Theorem 1 part 2)**:
    If `G` has at least 3 factors and every factor has at least 3 parts, then every non-independent
    irredundant set `S` is strictly smaller than some independent set `I` of `G`. -/
theorem strict_replacement (G : MultipartiteProduct) (hd : 3 ≤ G.d) (ht : ∀ i, 3 ≤ G.t i)
    (S : List (Vertex G)) (hS : IsIrredundant G S) (hnot : ¬ IsIndependent G S) :
    ∃ I : List (Vertex G), IsIndependent G I ∧ S.length < I.length := by
  obtain ⟨G', hd_eq, ht_eq, hsort, φ, ψ, hψφ, hφψ, hadj_iso⟩ := exists_sorted_iso G
  have hS' : IsIrredundant G' (S.map φ) := transport_irredundant φ ψ hψφ hφψ hadj_iso hS
  have hd' : 3 ≤ G'.d := by omega
  have ht' : ∀ i : Fin G'.d, 3 ≤ G'.t i := fun i => by
    have h := ht_eq ⟨i.val, hd_eq ▸ i.isLt⟩
    have h3 := ht ⟨i.val, hd_eq ▸ i.isLt⟩
    simpa using (h.symm ▸ h3)
  let S' := S.map φ
  have hU : ∃ u ∈ S', ∃ v ∈ S', adj G' u v := by
    apply Classical.byContradiction
    intro hnone
    apply hnot
    refine ⟨hS.1, fun u hu v hv hadj => ?_⟩
    exact hnone ⟨φ u, List.mem_map.mpr ⟨u, hu, rfl⟩, φ v, List.mem_map.mpr ⟨v, hv, rfl⟩, (hadj_iso u v).mp hadj⟩
  suffices hsuff : ∃ I' : List (Vertex G'), IsIndependent G' I' ∧ S'.length < I'.length by
    obtain ⟨I', hI', hlt'⟩ := hsuff
    refine ⟨I'.map ψ, transport_independent φ ψ hψφ hφψ hadj_iso hI', ?_⟩
    simpa [S'] using hlt'
  by_cases hL : ∃ u ∈ S', ∀ v ∈ S', ¬ adj G' u v
  · obtain ⟨I', hI', hlen⟩ := sorted_main_mixed_bound hsort (by omega) ht' hS' hL hU
    have hboost : 4 ≤ 2 ^ ((G'.d + 1) / 2) := by
      have hexp : 2 ≤ (G'.d + 1) / 2 := by omega
      calc 4 = 2 ^ 2 := rfl
        _ ≤ 2 ^ ((G'.d + 1) / 2) := Nat.pow_le_pow_right (by decide) hexp
    have hS'eq : S'.length = (S.map φ).length := rfl
    exact ⟨I', hI', by omega⟩
  · have hnoL : ∀ u ∈ S', ∃ v ∈ S', adj G' u v := by
      intro u hu
      apply Classical.byContradiction
      intro hnone
      exact hL ⟨u, hu, fun v hv hadj => hnone ⟨v, hv, hadj⟩⟩
    have hrank := pure_social_rank_bound hS' hnoL
    let i0 : Fin G'.d := ⟨0, by omega⟩
    let a0 : Fin (G'.t i0) := ⟨0, by have := ht' i0; omega⟩
    refine ⟨slabVertices G' i0 a0, slabVertices_indep G' i0 a0, ?_⟩
    have h1 := slabVertices_length_ge_three_pow G' ht' i0 a0
    have h2 := two_pow_lt_three_pow G'.d hd'
    have hS'eq : S'.length = (S.map φ).length := rfl
    omega

/-! ### Main Theorem 3: Vertex-Deletion Robustness (Section 7) -/

/-- An irredundant set in the induced subgraph `G - Z` is also irredundant in `G`. -/
def IsIrredundantAfterDeletion (G : MultipartiteProduct) (Z S : List (Vertex G)) : Prop :=
  S.Nodup ∧ (∀ v ∈ S, v ∉ Z) ∧
  ∀ u ∈ S, ∃ p : Vertex G, p ∉ Z ∧ IsPrivateNeighbor G S u p

theorem isIrredundant_of_afterDeletion {G : MultipartiteProduct} {Z S : List (Vertex G)}
    (h : IsIrredundantAfterDeletion G Z S) : IsIrredundant G S :=
  ⟨h.1, fun u hu => by obtain ⟨p, _, hp⟩ := h.2.2 u hu; exact ⟨p, hp⟩⟩

/-- Helper: filtering out a list `Z` from a `Nodup` list `I` removes at most `Z.length` elements. -/
private theorem length_filter_not_mem_ge {α : Type} [DecidableEq α] (I Z : List α) (hInd : I.Nodup) :
    I.length - Z.length ≤ (I.filter (fun v => decide (v ∉ Z))).length := by
  have hsplit : (I.filter (fun v => decide (v ∈ Z))).length +
      (I.filter (fun v => decide (v ∉ Z))).length = I.length := by
    have haux : ∀ (p : α → Bool) (M : List α),
        (M.filter p).length + (M.filter (fun x => !p x)).length = M.length := by
      intro p M; induction M with
      | nil => rfl
      | cons a as ih => cases hpa : p a <;> simp [hpa] <;> omega
    have h := haux (fun v => decide (v ∈ Z)) I
    have heq : I.filter (fun v => !decide (v ∈ Z)) = I.filter (fun v => decide (v ∉ Z)) := by
      apply List.filter_congr; intro v _; by_cases hv : v ∈ Z <;> simp [hv]
    rwa [heq] at h
  have hleZ : (I.filter (fun v => decide (v ∈ Z))).length ≤ Z.length :=
    nodup_length_le_of_sub _ Z (nodup_filter _ _ hInd) (fun v hv => decide_eq_true_eq.mp (List.mem_filter.mp hv).2)
  omega

/-- **Main Theorem 3 (Robustness to Vertex Deletions, Section 7)**:
    If `G` has `d ≥ 3` factors each with at least 3 parts, then `IR = α` survives arbitrary
    deletion of any set `Z` of at most `2 ^ ((d + 1) / 2) - 2` vertices. -/
theorem vertex_deletion_robustness (G : MultipartiteProduct) (hd : 3 ≤ G.d) (ht : ∀ i, 3 ≤ G.t i)
    (Z S : List (Vertex G)) (hZ : Z.length ≤ 2 ^ ((G.d + 1) / 2) - 2)
    (hS : IsIrredundantAfterDeletion G Z S) :
    ∃ I : List (Vertex G), IsIndependent G I ∧ (∀ v ∈ I, v ∉ Z) ∧ S.length ≤ I.length := by
  by_cases hind : IsIndependent G S
  · exact ⟨S, hind, hS.2.1, Nat.le_refl _⟩
  obtain ⟨G', hd_eq, ht_eq, hsort, φ, ψ, hψφ, hφψ, hadj_iso⟩ := exists_sorted_iso G
  have hS' : IsIrredundant G' (S.map φ) :=
    transport_irredundant φ ψ hψφ hφψ hadj_iso (isIrredundant_of_afterDeletion hS)
  have hd' : 3 ≤ G'.d := by omega
  have ht' : ∀ i : Fin G'.d, 3 ≤ G'.t i := fun i => by
    have h := ht_eq ⟨i.val, hd_eq ▸ i.isLt⟩
    have h3 := ht ⟨i.val, hd_eq ▸ i.isLt⟩
    simpa using (h.symm ▸ h3)
  let S' := S.map φ
  let Z' := Z.map φ
  have hZ' : Z'.length ≤ 2 ^ ((G'.d + 1) / 2) - 2 := by
    simp only [Z', List.length_map, hd_eq]; exact hZ
  have hU : ∃ u ∈ S', ∃ v ∈ S', adj G' u v := by
    apply Classical.byContradiction
    intro hnone
    apply hind
    refine ⟨hS.1, fun u hu v hv hadj => ?_⟩
    exact hnone ⟨φ u, List.mem_map.mpr ⟨u, hu, rfl⟩, φ v, List.mem_map.mpr ⟨v, hv, rfl⟩, (hadj_iso u v).mp hadj⟩
  suffices hsuff : ∃ I' : List (Vertex G'), IsIndependent G' I' ∧ (∀ v ∈ I', v ∉ Z') ∧ S'.length ≤ I'.length by
    obtain ⟨I', hI', hI'Z, hlen'⟩ := hsuff
    refine ⟨I'.map ψ, transport_independent φ ψ hψφ hφψ hadj_iso hI', ?_, by simpa [S'] using hlen'⟩
    intro v hv hvZ
    obtain ⟨v', hv', rfl⟩ := List.mem_map.mp hv
    exact hI'Z v' hv' (by rw [← hφψ v']; exact List.mem_map.mpr ⟨ψ v', hvZ, rfl⟩)
  by_cases hL : ∃ u ∈ S', ∀ v ∈ S', ¬ adj G' u v
  · obtain ⟨I0, hI0, hlen0⟩ := sorted_main_mixed_bound hsort (by omega) ht' hS' hL hU
    let I' := I0.filter (fun v => decide (v ∉ Z'))
    refine ⟨I', ⟨nodup_filter _ _ hI0.1, fun u hu v hv => hI0.2 u (List.mem_filter.mp hu).1 v (List.mem_filter.mp hv).1⟩,
      fun v hv => decide_eq_true_eq.mp (List.mem_filter.mp hv).2, ?_⟩
    have hdrop := length_filter_not_mem_ge I0 Z' hI0.1
    have hI'eq : I'.length = (I0.filter (fun v => decide (v ∉ Z'))).length := rfl
    have hS'eq : S'.length = (S.map φ).length := rfl
    have hZ'eq : Z'.length = (Z.map φ).length := rfl
    have hZmap : (Z.map φ).length = Z.length := List.length_map _
    omega
  · -- Pure social case: |S'| ≤ 2^d, and at least one of 3 disjoint slabs in factor 0 retains > 2^d vertices!
    have hnoL : ∀ u ∈ S', ∃ v ∈ S', adj G' u v := by
      intro u hu
      apply Classical.byContradiction
      intro hnone
      exact hL ⟨u, hu, fun v hv hadj => hnone ⟨v, hv, hadj⟩⟩
    have hrank := pure_social_rank_bound hS' hnoL
    let i0 : Fin G'.d := ⟨0, by omega⟩
    let a0 : Fin (G'.t i0) := ⟨0, by have := ht' i0; omega⟩
    let a1 : Fin (G'.t i0) := ⟨1, by have := ht' i0; omega⟩
    let a2 : Fin (G'.t i0) := ⟨2, by have := ht' i0; omega⟩
    let sl0 := slabVertices G' i0 a0
    let sl1 := slabVertices G' i0 a1
    let sl2 := slabVertices G' i0 a2
    let I0 := sl0.filter (fun v => decide (v ∉ Z'))
    let I1 := sl1.filter (fun v => decide (v ∉ Z'))
    let I2 := sl2.filter (fun v => decide (v ∉ Z'))
    -- The three intersections with Z' are disjoint, so their sizes sum to ≤ Z'.length!
    let Z0 := sl0.filter (fun v => decide (v ∈ Z'))
    let Z1 := sl1.filter (fun v => decide (v ∈ Z'))
    let Z2 := sl2.filter (fun v => decide (v ∈ Z'))
    have hZ012_nd : (Z0 ++ Z1 ++ Z2).Nodup := by
      have h0nd := nodup_filter (fun v => decide (v ∈ Z')) sl0 (slabVertices_nodup G' i0 a0)
      have h1nd := nodup_filter (fun v => decide (v ∈ Z')) sl1 (slabVertices_nodup G' i0 a1)
      have h2nd := nodup_filter (fun v => decide (v ∈ Z')) sl2 (slabVertices_nodup G' i0 a2)
      have h01 : (Z0 ++ Z1).Nodup := by
        rw [List.nodup_append]
        refine ⟨h0nd, h1nd, fun u hu v hv huv => ?_⟩
        subst huv
        exact slabVertices_disjoint G' i0 (by intro h; have := congrArg Fin.val h; simp [a0, a1] at this)
          u (List.mem_filter.mp hu).1 (List.mem_filter.mp hv).1
      rw [List.nodup_append]
      refine ⟨h01, h2nd, fun u hu v hv huv => ?_⟩
      subst huv
      rcases List.mem_append.mp hu with hu0 | hu1
      · exact slabVertices_disjoint G' i0 (by intro h; have := congrArg Fin.val h; simp [a0, a2] at this)
          u (List.mem_filter.mp hu0).1 (List.mem_filter.mp hv).1
      · exact slabVertices_disjoint G' i0 (by intro h; have := congrArg Fin.val h; simp [a1, a2] at this)
          u (List.mem_filter.mp hu1).1 (List.mem_filter.mp hv).1
    have hZsum : Z0.length + Z1.length + Z2.length ≤ Z'.length := by
      have hle := nodup_length_le_of_sub (Z0 ++ Z1 ++ Z2) Z' hZ012_nd (fun v hv => by
        rcases List.mem_append.mp hv with hv01 | hv2
        · rcases List.mem_append.mp hv01 with hv0 | hv1
          · exact decide_eq_true_eq.mp (List.mem_filter.mp hv0).2
          · exact decide_eq_true_eq.mp (List.mem_filter.mp hv1).2
        · exact decide_eq_true_eq.mp (List.mem_filter.mp hv2).2)
      simp only [List.length_append] at hle; exact hle
    have hsplit_sl : ∀ (sl : List (Vertex G')),
        (sl.filter (fun v => decide (v ∈ Z'))).length + (sl.filter (fun v => decide (v ∉ Z'))).length = sl.length := by
      intro sl
      have haux : ∀ (p : Vertex G' → Bool) (M : List (Vertex G')),
          (M.filter p).length + (M.filter (fun x => !p x)).length = M.length := by
        intro p M; induction M with
        | nil => rfl
        | cons a as ih => cases hpa : p a <;> simp [hpa] <;> omega
      have h := haux (fun v => decide (v ∈ Z')) sl
      have heq : sl.filter (fun v => !decide (v ∈ Z')) = sl.filter (fun v => decide (v ∉ Z')) := by
        apply List.filter_congr; intro v _; by_cases hv : v ∈ Z' <;> simp [hv]
      rwa [heq] at h
    have hI0_sum := hsplit_sl sl0
    have hI1_sum := hsplit_sl sl1
    have hI2_sum := hsplit_sl sl2
    have hsl0_ge := slabVertices_length_ge_three_pow G' ht' i0 a0
    have hsl1_ge := slabVertices_length_ge_three_pow G' ht' i0 a1
    have hsl2_ge := slabVertices_length_ge_three_pow G' ht' i0 a2
    -- Arithmetic: 3 * 3^(d-1) - (2^((d+1)/2) - 2) ≥ 3 * 2^d for all d ≥ 3!
    have harith : 3 * 2 ^ G'.d + (2 ^ ((G'.d + 1) / 2) - 2) ≤ 3 * 3 ^ (G'.d - 1) := by
      by_cases hd3 : G'.d = 3
      · rw [hd3]; decide
      · have hd4 : 4 ≤ G'.d := by omega
        have hle_exp : 2 ^ ((G'.d + 1) / 2) ≤ 2 ^ G'.d :=
          Nat.pow_le_pow_right (by decide) (by omega)
        have haux : ∀ k, 4 ≤ k → 4 * 2 ^ k ≤ 3 * 3 ^ (k - 1) + 2 := by
          intro k
          induction k with
          | zero => intro h; omega
          | succ k ih =>
            intro hk
            by_cases hk4 : k + 1 = 4
            · rw [hk4]; decide
            · have hk_ge4 : 4 ≤ k := by omega
              have hrec := ih hk_ge4
              have h1 : 2 ^ (k + 1) = 2 * 2 ^ k := pow_two_succ k
              have h2 : 3 ^ k = 3 * 3 ^ (k - 1) := by
                have : k = (k - 1) + 1 := by omega
                conv => lhs; rw [this, Nat.pow_succ, Nat.mul_comm]
              have hsub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
              rw [hsub, h1, h2]
              omega
        have h4 := haux G'.d hd4
        omega
    -- Therefore max(I0.length, I1.length, I2.length) ≥ 2^d ≥ S'.length!
    by_cases h0 : S'.length ≤ I0.length
    · exact ⟨I0, ⟨nodup_filter _ _ (slabVertices_nodup G' i0 a0),
        fun u hu v hv => (slabVertices_indep G' i0 a0).2 u (List.mem_filter.mp hu).1 v (List.mem_filter.mp hv).1⟩,
        fun v hv => decide_eq_true_eq.mp (List.mem_filter.mp hv).2, h0⟩
    · by_cases h1 : S'.length ≤ I1.length
      · exact ⟨I1, ⟨nodup_filter _ _ (slabVertices_nodup G' i0 a1),
          fun u hu v hv => (slabVertices_indep G' i0 a1).2 u (List.mem_filter.mp hu).1 v (List.mem_filter.mp hv).1⟩,
          fun v hv => decide_eq_true_eq.mp (List.mem_filter.mp hv).2, h1⟩
      · refine ⟨I2, ⟨nodup_filter _ _ (slabVertices_nodup G' i0 a2),
          fun u hu v hv => (slabVertices_indep G' i0 a2).2 u (List.mem_filter.mp hu).1 v (List.mem_filter.mp hv).1⟩,
          fun v hv => decide_eq_true_eq.mp (List.mem_filter.mp hv).2, ?_⟩
        have hS'eq : S'.length = (S.map φ).length := rfl
        have hZ'eq : Z'.length = (Z.map φ).length := rfl
        have hZmap : (Z.map φ).length = Z.length := List.length_map _
        dsimp only [I0, I1, I2, Z0, Z1, Z2, sl0, sl1, sl2] at h0 h1 hZsum hI0_sum hI1_sum hI2_sum hsl0_ge hsl1_ge hsl2_ge ⊢
        omega

end AlonDefant
