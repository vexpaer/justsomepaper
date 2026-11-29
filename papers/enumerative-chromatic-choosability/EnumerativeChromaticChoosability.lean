import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic

/-!
# Affirmative Resolution of Question 9 of Allred–Mudrock (EJC 33(4), 2026) on Enumerative Chromatic Choosability

This file formalizes an affirmative resolution for all `k ≥ 2` of Question 9 from:
Sarah Allred and Jeffrey A. Mudrock,
*Enumerative Chromatic Choosability*, Electronic Journal of Combinatorics 33(4) (2026), #P4.6
(`https://www.combinatorics.org/ojs/index.php/eljc/article/view/v33i4p6`, arXiv:2505.05662).

## Main Results
1. **Complete multipartite choosability** (self-contained, via Hall's Marriage Theorem and Kierstead's reduction):
   - `choosable_K_two_star`: `K_{2, ..., 2}` (`k` parts of size `2`) is `k`-choosable for all `k ≥ 1`.
   - `choosable_K_three_two_star`: `K_{3, 2, ..., 2}` (`1` part of size `3` and `k - 1` parts of size `2`) is `k`-choosable for all `k ≥ 2`.
   - `choosable_K_three_three_two_star`: `G_k = K_{3, 3, 2, ..., 2}` (`2` parts of size `3` and `k - 2` parts of size `2`) is `k`-choosable for all `k ≥ 3` (Gravier–Maffray 1998).
2. **Exact coloring counts for `G_k = K_{3, 3, 2, ..., 2}` (`k ≥ 3`)**:
   - `chromaticNumber_G_k`: `χ(G_k) = k`.
   - `chromPoly_G_k`: `P(G_k, k) = k!`.
   - `listColorCount_G_k_L_k`: for an explicit `(k + 1)`-color `k`-assignment `L_k`,
     `P(G_k, L_k) = k! - 2 * (k - 2)! < k!`.
   - `not_weaklyECC_G_k`: `G_k` is not weakly enumeratively chromatic-choosable.
3. **Base case `k = 2`**: `Θ(2, 2, 4)` (Thomassen 2009 / Allred–Mudrock 2026) is chromatic-choosable
   with `χ = 2`, `P(Θ(2, 2, 4), 2) = 2`, and `P(Θ(2, 2, 4), L) = 1 < 2`.
4. **Full resolution of Question 9** (`question9_all_k`):
   For every `k ≥ 2`, there exists a finite simple graph `G` on `Fin n` that is chromatic-choosable
   with `χ(G) = k` and not weakly enumeratively chromatic-choosable.
-/

open BigOperators Finset

namespace EnumerativeChromaticChoosability

/-! ### 1. Core Definitions: List Coloring, Chromatic Polynomial, and Enumerative Choosability -/

/-- A function `f : V → ℕ` is a proper coloring of `G` if adjacent vertices receive distinct colors. -/
def IsProperColoring {V : Type*} (G : SimpleGraph V) (f : V → ℕ) : Prop :=
  ∀ u v, G.Adj u v → f u ≠ f v

/-- `f` is a proper `L`-coloring of `G`. -/
def IsListColoring {V : Type*} (G : SimpleGraph V) (L : V → Finset ℕ) (f : V → ℕ) : Prop :=
  (∀ v, f v ∈ L v) ∧ IsProperColoring G f

/-- `G` is `L`-colorable if there exists a proper `L`-coloring of `G`. -/
def IsListColorable {V : Type*} (G : SimpleGraph V) (L : V → Finset ℕ) : Prop :=
  ∃ f, IsListColoring G L f

/-- `G` is `k`-choosable if `G` is `L`-colorable for every list assignment `L` with `|L(v)| ≥ k`. -/
def IsChoosable {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ L : V → Finset ℕ, (∀ v, k ≤ (L v).card) → IsListColorable G L

/-- `G` is `m`-colorable if `G` admits a proper coloring with colors in `{0, ..., m - 1}`. -/
def IsMColorable {V : Type*} (G : SimpleGraph V) (m : ℕ) : Prop :=
  IsListColorable G (fun _ => Finset.range m)

/-- `G` has chromatic number `k` (`χ(G) = k`). -/
def IsChromaticNumber {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  IsMColorable G k ∧ ∀ m < k, ¬ IsMColorable G m

/-- `G` is chromatic-choosable with chromatic number `k` (`χ(G) = χ_ℓ(G) = k`). -/
def IsChromaticChoosable {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  IsChromaticNumber G k ∧ IsChoosable G k

open Classical in
/-- `P(G, L)`: the number of proper `L`-colorings of a finite graph `G`. -/
noncomputable def listColorCount {V : Type*} [Fintype V] (G : SimpleGraph V) (L : V → Finset ℕ) : ℕ :=
  ((Fintype.piFinset L).filter (fun f => IsProperColoring G f)).card

/-- `P(G, m)`: the chromatic polynomial of `G` evaluated at `m ∈ ℕ`. -/
noncomputable def chromPoly {V : Type*} [Fintype V] (G : SimpleGraph V) (m : ℕ) : ℕ :=
  listColorCount G (fun _ => Finset.range m)

/-- `G` is weakly enumeratively chromatic-choosable (with `χ(G) = k`) if `P(G, k) ≤ P(G, L)`
for every `k`-assignment `L` (equivalently `P_ℓ(G, k) = P(G, k)`). -/
def IsWeaklyECC {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  IsChromaticNumber G k ∧ ∀ L : V → Finset ℕ, (∀ v, (L v).card = k) →
    chromPoly G k ≤ listColorCount G L

/-- Transport a graph along a vertex equivalence `e : V ≃ W`. -/
def mapGraph {V W : Type*} (G : SimpleGraph V) (e : V ≃ W) : SimpleGraph W where
  Adj u v := G.Adj (e.symm u) (e.symm v)
  symm := ⟨fun _ _ h => G.symm.symm _ _ h⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h⟩

lemma isListColorable_mapGraph {V W : Type*} (G : SimpleGraph V) (e : V ≃ W)
    (L : W → Finset ℕ) :
    IsListColorable (mapGraph G e) L ↔ IsListColorable G (L ∘ e) := by
  constructor
  · rintro ⟨f, hfL, hfP⟩
    refine ⟨f ∘ e, fun v => hfL (e v), fun u v huv => ?_⟩
    exact hfP (e u) (e v) (by simpa [mapGraph] using huv)
  · rintro ⟨f, hfL, hfP⟩
    refine ⟨f ∘ e.symm, fun w => by simpa using hfL (e.symm w), fun u v huv => ?_⟩
    exact hfP (e.symm u) (e.symm v) huv

lemma isChromaticChoosable_mapGraph {V W : Type*} (G : SimpleGraph V) (e : V ≃ W) {k : ℕ}
    (h : IsChromaticChoosable G k) : IsChromaticChoosable (mapGraph G e) k := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · unfold IsMColorable; rw [isListColorable_mapGraph]; exact h.1.1
  · intro m hm; unfold IsMColorable; rw [isListColorable_mapGraph]; exact h.1.2 m hm
  · intro L hL
    rw [isListColorable_mapGraph]
    exact h.2 (L ∘ e) (fun v => hL (e v))

lemma listColorCount_mapGraph {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (e : V ≃ W) (L : W → Finset ℕ) :
    listColorCount (mapGraph G e) L = listColorCount G (L ∘ e) := by
  classical
  unfold listColorCount
  refine Finset.card_bij (fun f _ => f ∘ e) ?_ ?_ ?_
  · intro f hf
    simp only [Finset.mem_filter, Fintype.mem_piFinset] at hf ⊢
    exact ⟨fun v => hf.1 (e v), fun u v huv => hf.2 (e u) (e v) (by simpa [mapGraph] using huv)⟩
  · intro f1 _ f2 _ heq
    funext w
    have := congrFun heq (e.symm w)
    simpa using this
  · intro g hg
    simp only [Finset.mem_filter, Fintype.mem_piFinset] at hg
    refine ⟨g ∘ e.symm, ?_, by funext v; simp⟩
    simp only [Finset.mem_filter, Fintype.mem_piFinset]
    exact ⟨fun w => by simpa using hg.1 (e.symm w), fun u v huv => hg.2 (e.symm u) (e.symm v) huv⟩

lemma not_isWeaklyECC_mapGraph {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (e : V ≃ W) {k : ℕ}
    (h : ¬ IsWeaklyECC G k) (hchi : IsChromaticNumber G k) :
    ¬ IsWeaklyECC (mapGraph G e) k := by
  intro hW
  apply h
  refine ⟨hchi, fun L hL => ?_⟩
  have hL' : ∀ w, ((L ∘ e.symm) w).card = k := fun w => hL (e.symm w)
  have hle := hW.2 (L ∘ e.symm) hL'
  unfold chromPoly at hle ⊢
  rw [listColorCount_mapGraph, listColorCount_mapGraph] at hle
  have hcomp : (L ∘ e.symm) ∘ e = L := by funext v; simp
  rwa [hcomp] at hle

/-! ### 2. Complete Multipartite Graphs, Hall's SDR, and Kierstead's Reduction -/

/-- The complete multipartite graph determined by a partition function `part : V → ι`:
two vertices are adjacent iff they lie in distinct parts. -/
def completeMultipartite {V ι : Type*} (part : V → ι) : SimpleGraph V where
  Adj u v := part u ≠ part v
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

/-- Any injective function `f : V → ℕ` with `f v ∈ L v` is a proper `L`-coloring of any graph `G`. -/
lemma isListColorable_of_injective {V : Type*} (G : SimpleGraph V) (L : V → Finset ℕ)
    (f : V → ℕ) (hfL : ∀ v, f v ∈ L v) (hinj : Function.Injective f) :
    IsListColorable G L :=
  ⟨f, hfL, fun _ _ huv heq => G.ne_of_adj huv (hinj heq)⟩

/-- Hall's Marriage Theorem wrapper: if `|S| ≤ |⋃_{v ∈ S} L(v)|` for all `S`, then an SDR exists. -/
lemma exists_sdr_of_hall {V : Type*} [Fintype V] (L : V → Finset ℕ)
    (hhall : ∀ S : Finset V, S.card ≤ (S.biUnion L).card) :
    ∃ f : V → ℕ, Function.Injective f ∧ ∀ v, f v ∈ L v :=
  (Finset.all_card_le_biUnion_card_iff_existsInjective' L).mp hhall

/-- Double-counting Hall criterion: if every color in `S.biUnion L` appears in at most `M` lists of `S`,
then `∑_{v ∈ S} |L(v)| ≤ M * |S.biUnion L|`. -/
lemma sum_card_le_mul_biUnion_card {V : Type*} [DecidableEq V] (S : Finset V) (L : V → Finset ℕ)
    (M : ℕ) (hmult : ∀ c ∈ S.biUnion L, (S.filter (fun v => c ∈ L v)).card ≤ M) :
    ∑ v ∈ S, (L v).card ≤ M * (S.biUnion L).card := by
  have hswap : ∑ v ∈ S, (L v).card = ∑ c ∈ S.biUnion L, (S.filter (fun v => c ∈ L v)).card := by
    calc ∑ v ∈ S, (L v).card
        = ∑ v ∈ S, ∑ c ∈ S.biUnion L, if c ∈ L v then 1 else 0 := by
          refine Finset.sum_congr rfl fun v hv => ?_
          rw [Finset.sum_boole, Nat.cast_id]
          congr 1
          ext c; simp only [Finset.mem_filter, Finset.mem_biUnion]
          exact ⟨fun h => ⟨⟨v, hv, h⟩, h⟩, fun h => h.2⟩
      _ = ∑ c ∈ S.biUnion L, ∑ v ∈ S, if c ∈ L v then 1 else 0 := Finset.sum_comm
      _ = ∑ c ∈ S.biUnion L, (S.filter (fun v => c ∈ L v)).card := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_boole, Nat.cast_id]
  rw [hswap]
  calc ∑ c ∈ S.biUnion L, (S.filter (fun v => c ∈ L v)).card
      ≤ ∑ _c ∈ S.biUnion L, M := Finset.sum_le_sum hmult
    _ = (S.biUnion L).card * M := by simp
    _ = M * (S.biUnion L).card := mul_comm _ _

/-- **Kierstead's Hall Reduction Lemma (2000)**:
For any finite graph `G` and list assignment `L`, if `G` is `L`-colorable whenever
`|⋃_{v ∈ V} L(v)| < |V|` AND every proper induced subgraph `G[S]` (`S ⊂ univ`) is `L`-colorable,
then `G` is `L`-colorable. -/
lemma kierstead_hall_reduction {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (L : V → Finset ℕ)
    (hfull : (Finset.univ.biUnion L).card < Fintype.card V → IsListColorable G L)
    (hprop : ∀ S : Finset V, S.Nonempty → S ⊂ Finset.univ →
      (S.biUnion L).card < S.card →
      ∃ f : ↥S → ℕ, (∀ v : ↥S, f v ∈ L v.1) ∧ ∀ u v : ↥S, G.Adj u.1 v.1 → f u ≠ f v) :
    IsListColorable G L := by
  by_cases hhall : ∀ S : Finset V, S.card ≤ (S.biUnion L).card
  · obtain ⟨f, hinj, hfL⟩ := exists_sdr_of_hall L hhall
    exact isListColorable_of_injective G L f hfL hinj
  · push Not at hhall
    -- Choose `S` minimizing the integer surplus `(S.biUnion L).card - S.card`.
    let surplus : Finset V → ℤ := fun S => ((S.biUnion L).card : ℤ) - (S.card : ℤ)
    have hne : (Finset.univ : Finset (Finset V)).Nonempty := ⟨∅, Finset.mem_univ _⟩
    obtain ⟨S, _, hSmin⟩ := Finset.exists_min_image Finset.univ surplus hne
    rcases hhall with ⟨S0, hS0⟩
    have hSneg : surplus S < 0 := by
      have h1 := hSmin S0 (Finset.mem_univ S0)
      dsimp [surplus] at h1 ⊢
      omega
    have hSlt : (S.biUnion L).card < S.card := by dsimp [surplus] at hSneg; omega
    have hSne : S.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; rintro rfl; simp at hSlt
    by_cases hSuniv : S = Finset.univ
    · subst hSuniv
      exact hfull (by simpa using hSlt)
    · have hSssub : S ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr hSuniv
      obtain ⟨fS, hfSL, hfSP⟩ := hprop S hSne hSssub hSlt
      -- Color `Sᶜ` with an SDR using ONLY colors outside `S.biUnion L`!
      let U := S.biUnion L
      let Lc : ↥(Sᶜ : Finset V) → Finset ℕ := fun v => L v.1 \ U
      have hhall_c : ∀ T : Finset ↥(Sᶜ : Finset V), T.card ≤ (T.biUnion Lc).card := by
        intro T
        let T' : Finset V := T.image Subtype.val
        have hT'card : T'.card = T.card := Finset.card_image_of_injective T Subtype.val_injective
        have hdisjST : Disjoint S T' := by
          rw [Finset.disjoint_left]
          intro x hxS hxT
          rcases Finset.mem_image.mp hxT with ⟨⟨y, hy⟩, _, rfl⟩
          exact (Finset.mem_compl.mp hy) hxS
        have hbiU : (S ∪ T').biUnion L = U ∪ T.biUnion Lc := by
          ext c
          simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_image, U, Lc, T', Finset.mem_sdiff]
          constructor
          · rintro ⟨x, hxS | ⟨⟨y, hy⟩, hyT, rfl⟩, hcx⟩
            · exact Or.inl ⟨x, hxS, hcx⟩
            · by_cases hcU : c ∈ S.biUnion L
              · exact Or.inl (by simpa [Finset.mem_biUnion] using hcU)
              · exact Or.inr ⟨⟨y, hy⟩, hyT, hcx, by simpa [Finset.mem_biUnion] using hcU⟩
          · rintro (⟨x, hxS, hcx⟩ | ⟨⟨y, hy⟩, hyT, hcx, _⟩)
            · exact ⟨x, Or.inl hxS, hcx⟩
            · exact ⟨y, Or.inr ⟨⟨y, hy⟩, hyT, rfl⟩, hcx⟩
        have hdisjU : Disjoint U (T.biUnion Lc) := by
          rw [Finset.disjoint_left]
          intro c hcU hcT
          rcases Finset.mem_biUnion.mp hcT with ⟨_, _, hc⟩
          exact (Finset.mem_sdiff.mp hc).2 hcU
        have hmin := hSmin (S ∪ T') (Finset.mem_univ _)
        dsimp [surplus] at hmin
        rw [hbiU, Finset.card_union_of_disjoint hdisjU, Finset.card_union_of_disjoint hdisjST, hT'card] at hmin
        dsimp [U] at hmin; omega
      obtain ⟨fC, hfCinj, hfCL⟩ := exists_sdr_of_hall Lc hhall_c
      refine ⟨fun v => if hv : v ∈ S then fS ⟨v, hv⟩ else fC ⟨v, Finset.mem_compl.mpr hv⟩, ?_, ?_⟩
      · intro v
        by_cases hv : v ∈ S
        · simp only [dif_pos hv]; exact hfSL ⟨v, hv⟩
        · simp only [dif_neg hv]
          exact (Finset.mem_sdiff.mp (hfCL ⟨v, Finset.mem_compl.mpr hv⟩)).1
      · intro u v huv heq
        by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
        · simp only [dif_pos hu, dif_pos hv] at heq
          exact hfSP ⟨u, hu⟩ ⟨v, hv⟩ huv heq
        · simp only [dif_pos hu, dif_neg hv] at heq
          have h1 : fS ⟨u, hu⟩ ∈ U := Finset.mem_biUnion.mpr ⟨u, hu, hfSL ⟨u, hu⟩⟩
          have h2 : fC ⟨v, Finset.mem_compl.mpr hv⟩ ∉ U :=
            (Finset.mem_sdiff.mp (hfCL ⟨v, Finset.mem_compl.mpr hv⟩)).2
          exact h2 (heq ▸ h1)
        · simp only [dif_neg hu, dif_pos hv] at heq
          have h1 : fS ⟨v, hv⟩ ∈ U := Finset.mem_biUnion.mpr ⟨v, hv, hfSL ⟨v, hv⟩⟩
          have h2 : fC ⟨u, Finset.mem_compl.mpr hu⟩ ∉ U :=
            (Finset.mem_sdiff.mp (hfCL ⟨u, Finset.mem_compl.mpr hu⟩)).2
          exact h2 (heq.symm ▸ h1)
        · simp only [dif_neg hu, dif_neg hv] at heq
          have hfin := hfCinj heq
          exact G.ne_of_adj huv (congrArg Subtype.val hfin)

/-- **Erdős–Rubin–Taylor (1979)**: `K_{2, ..., 2}` (`k` parts of size `2`) is `k`-choosable
for all `k : ℕ`. -/
theorem choosable_K_two_star (k : ℕ) :
    IsChoosable (completeMultipartite (Prod.fst : Fin k × Fin 2 → Fin k)) k := by
  induction k with
  | zero =>
    intro L _
    exact ⟨fun v => Fin.elim0 v.1, fun v => Fin.elim0 v.1, fun u => Fin.elim0 u.1⟩
  | succ k ih =>
    intro L hL
    -- Check if any part `i : Fin (k + 1)` has a common color `c ∈ L (i, 0) ∩ L (i, 1)`.
    by_cases hcom : ∃ i : Fin (k + 1), ∃ c : ℕ, c ∈ L (i, 0) ∧ c ∈ L (i, 1)
    · obtain ⟨i0, c0, hc0, hc1⟩ := hcom
      -- Color `(i0, 0)` and `(i0, 1)` with `c0`, and reduce to `k` parts via `i0.succAbove`!
      let L' : Fin k × Fin 2 → Finset ℕ := fun p => (L (i0.succAbove p.1, p.2)).erase c0
      have hL' : ∀ p, k ≤ (L' p).card := by
        intro p
        have h1 := hL (i0.succAbove p.1, p.2)
        have h3 := Finset.pred_card_le_card_erase (s := L (i0.succAbove p.1, p.2)) (a := c0)
        dsimp [L']; omega
      obtain ⟨f', hf'L, hf'P⟩ := ih L' hL'
      -- Map any `i ≠ i0` back to `Fin k` using `Fin.predAbove` / `Fin.exists_succAbove_eq`.
      let toPrev : ∀ i : Fin (k + 1), i ≠ i0 → Fin k := fun i hi =>
        Classical.choose (Fin.exists_succAbove_eq hi)
      have htoPrev : ∀ (i : Fin (k + 1)) (hi : i ≠ i0), i0.succAbove (toPrev i hi) = i :=
        fun i hi => Classical.choose_spec (Fin.exists_succAbove_eq hi)
      refine ⟨fun p => if h : p.1 = i0 then c0 else f' (toPrev p.1 h, p.2), ?_, ?_⟩
      · intro p
        by_cases h : p.1 = i0
        · simp only [dif_pos h]
          rcases p with ⟨i, j⟩; dsimp at h; subst h
          fin_cases j
          · exact hc0
          · exact hc1
        · simp only [dif_neg h]
          have hm := hf'L (toPrev p.1 h, p.2)
          simp only [L', Finset.mem_erase, htoPrev p.1 h] at hm
          exact hm.2
      · intro u v huv heq
        dsimp [completeMultipartite] at huv
        by_cases hu : u.1 = i0 <;> by_cases hv : v.1 = i0
        · exact huv (hu.trans hv.symm)
        · simp only [dif_pos hu, dif_neg hv] at heq
          have hm := hf'L (toPrev v.1 hv, v.2)
          simp only [L', Finset.mem_erase] at hm
          exact hm.1 heq.symm
        · simp only [dif_neg hu, dif_pos hv] at heq
          have hm := hf'L (toPrev u.1 hu, u.2)
          simp only [L', Finset.mem_erase] at hm
          exact hm.1 heq
        · simp only [dif_neg hu, dif_neg hv] at heq
          have hne : toPrev u.1 hu ≠ toPrev v.1 hv := by
            intro h; apply huv
            rw [← htoPrev u.1 hu, ← htoPrev v.1 hv, h]
          exact hf'P (toPrev u.1 hu, u.2) (toPrev v.1 hv, v.2) hne heq
    · -- No part has a common color: every color has multiplicity `≤ k + 1`, so Hall's Theorem gives an SDR!
      push Not at hcom
      have hhall : ∀ S : Finset (Fin (k + 1) × Fin 2), S.card ≤ (S.biUnion L).card := by
        intro S
        have hmult : ∀ c ∈ S.biUnion L, (S.filter (fun p => c ∈ L p)).card ≤ k + 1 := by
          intro c _
          have hinj : Set.InjOn Prod.fst (S.filter (fun p => c ∈ L p) : Set (Fin (k + 1) × Fin 2)) := by
            intro p1 hp1 p2 hp2 hfst
            simp only [Finset.mem_coe, Finset.mem_filter] at hp1 hp2
            rcases p1 with ⟨i1, j1⟩; rcases p2 with ⟨i2, j2⟩
            dsimp at hfst; subst hfst
            congr 1
            fin_cases j1 <;> fin_cases j2
            · rfl
            · exact absurd hp2.2 (hcom i1 c hp1.2)
            · exact absurd hp1.2 (hcom i1 c hp2.2)
            · rfl
          calc (S.filter (fun p => c ∈ L p)).card
              = ((S.filter (fun p => c ∈ L p)).image Prod.fst).card :=
                (Finset.card_image_of_injOn hinj).symm
            _ ≤ (Finset.univ : Finset (Fin (k + 1))).card := Finset.card_le_univ _
            _ = k + 1 := by simp
        have h1 := sum_card_le_mul_biUnion_card S L (k + 1) hmult
        have h2 : (k + 1) * S.card ≤ ∑ p ∈ S, (L p).card := by
          calc (k + 1) * S.card = ∑ _p ∈ S, (k + 1) := by simp [mul_comm]
            _ ≤ ∑ p ∈ S, (L p).card := Finset.sum_le_sum fun p _ => hL p
        nlinarith
      obtain ⟨f, hinj, hfL⟩ := exists_sdr_of_hall L hhall
      exact isListColorable_of_injective _ L f hfL hinj

/-- Base case `K_{3, 2}`: every list assignment with `|L(v)| ≥ 2` admits a proper coloring. -/
lemma choosable_K_three_two :
    IsChoosable (completeMultipartite (fun v : Fin 3 ⊕ Fin 2 =>
      match v with | Sum.inl _ => (0 : Fin 2) | Sum.inr _ => 1)) 2 := by
  intro L hL
  by_cases hcom : ∃ c, c ∈ L (Sum.inr 0) ∧ c ∈ L (Sum.inr 1)
  · obtain ⟨c, hc0, hc1⟩ := hcom
    have hex : ∀ i : Fin 3, ∃ d ∈ L (Sum.inl i), d ≠ c := by
      intro i
      have hcard : 1 ≤ ((L (Sum.inl i)).erase c).card := by
        have h1 := hL (Sum.inl i)
        have h2 := Finset.pred_card_le_card_erase (s := L (Sum.inl i)) (a := c)
        omega
      obtain ⟨d, hd⟩ := Finset.card_pos.mp hcard
      exact ⟨d, (Finset.mem_erase.mp hd).2, (Finset.mem_erase.mp hd).1⟩
    refine ⟨fun v => match v with
      | Sum.inl i => Classical.choose (hex i)
      | Sum.inr _ => c, ?_, ?_⟩
    · rintro (i | j)
      · exact (Classical.choose_spec (hex i)).1
      · fin_cases j <;> assumption
    · rintro (i1 | j1) (i2 | j2) huv heq
      · exact huv rfl
      · exact (Classical.choose_spec (hex i1)).2 heq
      · exact (Classical.choose_spec (hex i2)).2 heq.symm
      · exact huv rfl
  · -- `L(inr 0)` and `L(inr 1)` are disjoint, each of size `≥ 2`: `|L(inr 0) × L(inr 1)| ≥ 4 > 3`,
    -- so by pigeonhole some pair `(a, b)` leaves a color for all 3 vertices on the left!
    push Not at hcom
    let P := L (Sum.inr 0) ×ˢ L (Sum.inr 1)
    have hPcard : 4 ≤ P.card := by
      rw [Finset.card_product]
      have h0 := hL (Sum.inr 0); have h1 := hL (Sum.inr 1)
      nlinarith
    -- A pair `(a, b) ∈ P` is bad for `i : Fin 3` iff `L (inl i) ⊆ {a, b}`.
    -- Each `i : Fin 3` kills at most ONE pair `(a, b) ∈ P` (since `L(inr 0) ∩ L(inr 1) = ∅`)!
    have hbad_le1 : ∀ i : Fin 3, (P.filter (fun p => L (Sum.inl i) ⊆ {p.1, p.2})).card ≤ 1 := by
      intro i
      rw [Finset.card_le_one]
      rintro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2
      simp only [P, Finset.mem_filter, Finset.mem_product] at h1 h2
      have hne1 : a1 ≠ b1 := fun h => hcom a1 h1.1.1 (h ▸ h1.1.2)
      have hsub1 : L (Sum.inl i) = {a1, b1} :=
        Finset.eq_of_subset_of_card_le h1.2 (by rw [Finset.card_pair hne1]; exact hL (Sum.inl i))
      have ha1 : a1 ∈ ({a2, b2} : Finset ℕ) := h2.2 (by rw [hsub1]; simp)
      have hb1 : b1 ∈ ({a2, b2} : Finset ℕ) := h2.2 (by rw [hsub1]; simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha1 hb1
      have ha : a1 = a2 := by
        rcases ha1 with rfl | rfl
        · rfl
        · exact absurd h2.1.2 (hcom a1 h1.1.1)
      have hb : b1 = b2 := by
        rcases hb1 with rfl | rfl
        · exact absurd h1.1.2 (hcom b1 h2.1.1)
        · rfl
      exact Prod.ext ha hb
    let Bad := (Finset.univ : Finset (Fin 3)).biUnion (fun i => P.filter (fun p => L (Sum.inl i) ⊆ {p.1, p.2}))
    have hBad_card : Bad.card ≤ 3 := by
      calc Bad.card ≤ ∑ i : Fin 3, (P.filter (fun p => L (Sum.inl i) ⊆ {p.1, p.2})).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _i : Fin 3, 1 := Finset.sum_le_sum fun i _ => hbad_le1 i
        _ = 3 := by simp
    have hgood_ne : (P \ Bad).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff]
      have hsub : Bad ∩ P = Bad := Finset.inter_eq_left.mpr (by
        intro p hp; rcases Finset.mem_biUnion.mp hp with ⟨_, _, h⟩; exact (Finset.mem_filter.mp h).1)
      rw [hsub]; omega
    obtain ⟨⟨a, b⟩, hab⟩ := hgood_ne
    rw [Finset.mem_sdiff] at hab
    have habP := Finset.mem_product.mp hab.1
    have hex : ∀ i : Fin 3, ∃ d ∈ L (Sum.inl i), d ≠ a ∧ d ≠ b := by
      intro i
      have hnot : ¬ L (Sum.inl i) ⊆ {a, b} := by
        intro hsub
        exact hab.2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hab.1, hsub⟩⟩)
      obtain ⟨d, hdL, hdnot⟩ := Finset.not_subset.mp hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hdnot
      exact ⟨d, hdL, hdnot.1, hdnot.2⟩
    refine ⟨fun v => match v with
      | Sum.inl i => Classical.choose (hex i)
      | Sum.inr j => if j = 0 then a else b, ?_, ?_⟩
    · rintro (i | j)
      · exact (Classical.choose_spec (hex i)).1
      · fin_cases j
        · simpa using habP.1
        · simpa using habP.2
    · rintro (i1 | j1) (i2 | j2) huv heq
      · exact huv rfl
      · fin_cases j2
        · exact (Classical.choose_spec (hex i1)).2.1 heq
        · exact (Classical.choose_spec (hex i1)).2.2 heq
      · fin_cases j1
        · exact (Classical.choose_spec (hex i2)).2.1 heq.symm
        · exact (Classical.choose_spec (hex i2)).2.2 heq.symm
      · exact huv rfl

/-- `K_{3, 2, ..., 2}` (`1` part of size `3` and `m` parts of size `2`) is `(m + 1)`-choosable
for all `m ≥ 1`. -/
theorem choosable_K_three_two_star (m : ℕ) (hm : 1 ≤ m) :
    IsChoosable (completeMultipartite (fun v : Fin 3 ⊕ (Fin m × Fin 2) =>
      match v with | Sum.inl _ => (none : Option (Fin m)) | Sum.inr p => some p.1)) (m + 1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    classical
    by_cases hm0 : m = 0
    · subst hm0
      -- Equivalent to `K_{3, 2}`!
      let e : Fin 3 ⊕ Fin 2 ≃ Fin 3 ⊕ (Fin (0 + 1) × Fin 2) :=
        Equiv.sumCongr (Equiv.refl _)
          { toFun := fun j => (0, j)
            invFun := fun p => p.2
            left_inv := fun _ => rfl
            right_inv := fun ⟨i, j⟩ => by fin_cases i; rfl }
      intro L hL
      obtain ⟨f, hfL, hfP⟩ := choosable_K_three_two (L ∘ e) (fun v => hL (e v))
      refine ⟨f ∘ e.symm, fun v => by simpa using hfL (e.symm v), ?_⟩
      intro u v huv
      apply hfP (e.symm u) (e.symm v)
      rcases u with i1 | ⟨a1, j1⟩ <;> rcases v with i2 | ⟨a2, j2⟩
      · exact absurd rfl huv
      · simp [completeMultipartite, e]
      · simp [completeMultipartite, e]
      · fin_cases a1; fin_cases a2; exact absurd rfl huv
    · have hm1 : 1 ≤ m := by omega
      intro L hL
      -- Reduction 1: If the 3-part has a 3-common color `c`, color it with `c` and reduce to `K_{2*(m+1)}`!
      by_cases hcom3 : ∃ c, c ∈ L (Sum.inl 0) ∧ c ∈ L (Sum.inl 1) ∧ c ∈ L (Sum.inl 2)
      · obtain ⟨c, hc0, hc1, hc2⟩ := hcom3
        let L' : Fin (m + 1) × Fin 2 → Finset ℕ := fun p => (L (Sum.inr p)).erase c
        have hL' : ∀ p, m + 1 ≤ (L' p).card := by
          intro p
          have h1 := hL (Sum.inr p)
          have h2 := Finset.pred_card_le_card_erase (s := L (Sum.inr p)) (a := c)
          dsimp [L']; omega
        obtain ⟨f', hf'L, hf'P⟩ := choosable_K_two_star (m + 1) L' hL'
        refine ⟨fun v => match v with | Sum.inl _ => c | Sum.inr p => f' p, ?_, ?_⟩
        · rintro (i | p)
          · fin_cases i <;> assumption
          · exact (Finset.mem_erase.mp (hf'L p)).2
        · rintro (i1 | p1) (i2 | p2) huv heq
          · exact huv rfl
          · exact (Finset.mem_erase.mp (hf'L p2)).1 heq.symm
          · exact (Finset.mem_erase.mp (hf'L p1)).1 heq
          · exact hf'P p1 p2 (fun h => huv (congrArg some h)) heq
      -- Reduction 2: If any 2-part has a 2-common color `c`, color it with `c` and reduce by IH!
      · by_cases hcom2 : ∃ i : Fin (m + 1), ∃ c, c ∈ L (Sum.inr (i, 0)) ∧ c ∈ L (Sum.inr (i, 1))
        · obtain ⟨i0, c, hc0, hc1⟩ := hcom2
          let L' : Fin 3 ⊕ (Fin m × Fin 2) → Finset ℕ := fun v => match v with
            | Sum.inl j => (L (Sum.inl j)).erase c
            | Sum.inr p => (L (Sum.inr (i0.succAbove p.1, p.2))).erase c
          have hL' : ∀ v, m + 1 ≤ (L' v).card := by
            rintro (j | p)
            · have h1 := hL (Sum.inl j)
              have h2 := Finset.pred_card_le_card_erase (s := L (Sum.inl j)) (a := c)
              dsimp [L']; omega
            · have h1 := hL (Sum.inr (i0.succAbove p.1, p.2))
              have h2 := Finset.pred_card_le_card_erase (s := L (Sum.inr (i0.succAbove p.1, p.2))) (a := c)
              dsimp [L']; omega
          obtain ⟨f', hf'L, hf'P⟩ := ih hm1 L' hL'
          let toPrev : ∀ i : Fin (m + 1), i ≠ i0 → Fin m := fun i hi =>
            Classical.choose (Fin.exists_succAbove_eq hi)
          have htoPrev : ∀ (i : Fin (m + 1)) (hi : i ≠ i0), i0.succAbove (toPrev i hi) = i :=
            fun i hi => Classical.choose_spec (Fin.exists_succAbove_eq hi)
          refine ⟨fun v => match v with
            | Sum.inl j => f' (Sum.inl j)
            | Sum.inr p => if h : p.1 = i0 then c else f' (Sum.inr (toPrev p.1 h, p.2)), ?_, ?_⟩
          · rintro (j | ⟨i, b⟩)
            · exact (Finset.mem_erase.mp (hf'L (Sum.inl j))).2
            · by_cases h : i = i0
              · simp only [dif_pos h]; subst h; fin_cases b <;> assumption
              · simp only [dif_neg h]
                have hm := hf'L (Sum.inr (toPrev i h, b))
                simp only [L', Finset.mem_erase, htoPrev i h] at hm
                exact hm.2
          · rintro (j1 | ⟨i1, b1⟩) (j2 | ⟨i2, b2⟩) huv heq
            · exact huv rfl
            · by_cases h2 : i2 = i0
              · simp only [dif_pos h2] at heq
                exact (Finset.mem_erase.mp (hf'L (Sum.inl j1))).1 heq
              · simp only [dif_neg h2] at heq
                exact hf'P (Sum.inl j1) (Sum.inr (toPrev i2 h2, b2)) (by simp [completeMultipartite]) heq
            · by_cases h1 : i1 = i0
              · simp only [dif_pos h1] at heq
                exact (Finset.mem_erase.mp (hf'L (Sum.inl j2))).1 heq.symm
              · simp only [dif_neg h1] at heq
                exact hf'P (Sum.inr (toPrev i1 h1, b1)) (Sum.inl j2) (by simp [completeMultipartite]) heq
            · dsimp [completeMultipartite] at huv
              by_cases h1 : i1 = i0 <;> by_cases h2 : i2 = i0
              · exact huv (congrArg some (h1.trans h2.symm))
              · simp only [dif_pos h1, dif_neg h2] at heq
                exact (Finset.mem_erase.mp (hf'L (Sum.inr (toPrev i2 h2, b2)))).1 heq.symm
              · simp only [dif_neg h1, dif_pos h2] at heq
                exact (Finset.mem_erase.mp (hf'L (Sum.inr (toPrev i1 h1, b1)))).1 heq
              · simp only [dif_neg h1, dif_neg h2] at heq
                have hne : toPrev i1 h1 ≠ toPrev i2 h2 := by
                  intro h; apply huv; congr 1
                  rw [← htoPrev i1 h1, ← htoPrev i2 h2, h]
                exact hf'P (Sum.inr (toPrev i1 h1, b1)) (Sum.inr (toPrev i2 h2, b2))
                  (by simp [completeMultipartite, hne]) heq
        -- Reduction 3: No 3-common in `X`, no 2-common in any `Z_i`.
        · push Not at hcom3 hcom2
          by_cases hcomX2 : ∃ j1 j2 : Fin 3, j1 ≠ j2 ∧ ∃ c, c ∈ L (Sum.inl j1) ∧ c ∈ L (Sum.inl j2)
          · -- Color `{j1, j2}` with `c` and find an SDR on the remaining `2(m + 1) + 1` vertices!
            obtain ⟨j1, j2, hj12, c, hc1, hc2⟩ := hcomX2
            -- Unique third index `j3 ∈ Fin 3 \ {j1, j2}`!
            have hj3_ex : ∃ j3 : Fin 3, j3 ≠ j1 ∧ j3 ≠ j2 := by
              fin_cases j1 <;> fin_cases j2 <;> simp_all
              · exact ⟨2, by decide, by decide⟩
              · exact ⟨1, by decide, by decide⟩
              · exact ⟨2, by decide, by decide⟩
              · exact ⟨0, by decide, by decide⟩
              · exact ⟨1, by decide, by decide⟩
              · exact ⟨0, by decide, by decide⟩
            obtain ⟨j3, hj31, hj32⟩ := hj3_ex
            have hc3_not : c ∉ L (Sum.inl j3) := by
              intro hc3
              have h0 : c ∈ L (Sum.inl 0) := by
                fin_cases j1 <;> fin_cases j2 <;> fin_cases j3 <;> simp_all
              have h1 : c ∈ L (Sum.inl 1) := by
                fin_cases j1 <;> fin_cases j2 <;> fin_cases j3 <;> simp_all
              have h2 : c ∈ L (Sum.inl 2) := by
                fin_cases j1 <;> fin_cases j2 <;> fin_cases j3 <;> simp_all
              exact hcom3 c h0 h1 h2
            -- Remaining vertex type `Unit ⊕ (Fin (m + 1) × Fin 2)`!
            let L' : Unit ⊕ (Fin (m + 1) × Fin 2) → Finset ℕ := fun v => match v with
              | Sum.inl () => L (Sum.inl j3)
              | Sum.inr p => (L (Sum.inr p)).erase c
            have hhall : ∀ S : Finset (Unit ⊕ (Fin (m + 1) × Fin 2)), S.card ≤ (S.biUnion L').card := by
              intro S
              by_cases hS0 : S.card = 0
              · omega
              · by_cases hSsmall : S.card ≤ m + 1
                · obtain ⟨v, hv⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hS0)
                  have hv_card : m + 1 ≤ (L' v).card := by
                    rcases v with ⟨⟩ | p
                    · have := hL (Sum.inl j3); dsimp [L']; omega
                    · have h1 := hL (Sum.inr p)
                      have h2 := Finset.pred_card_le_card_erase (s := L (Sum.inr p)) (a := c)
                      dsimp [L']; omega
                  calc S.card ≤ m + 1 := hSsmall
                    _ ≤ (L' v).card := hv_card
                    _ ≤ (S.biUnion L').card := Finset.card_le_card (Finset.subset_biUnion_of_mem L' hv)
                · -- `S.card ≥ m + 2`: every color has multiplicity `≤ m + 2`, and at most `m + 1` vertices lost `c`!
                  have hmult : ∀ d ∈ S.biUnion L', (S.filter (fun v => d ∈ L' v)).card ≤ m + 2 := by
                    intro d _
                    let toPart : Unit ⊕ (Fin (m + 1) × Fin 2) → Option (Fin (m + 1)) := fun v =>
                      match v with | Sum.inl () => none | Sum.inr p => some p.1
                    have hinj : Set.InjOn toPart (S.filter (fun v => d ∈ L' v) : Set _) := by
                      intro v1 hv1 v2 hv2 heq
                      simp only [Finset.mem_coe, Finset.mem_filter] at hv1 hv2
                      rcases v1 with ⟨⟩ | ⟨i1, b1⟩ <;> rcases v2 with ⟨⟩ | ⟨i2, b2⟩
                      · rfl
                      · simp [toPart] at heq
                      · simp [toPart] at heq
                      · simp only [toPart, Option.some.injEq] at heq; subst heq
                        congr 1; congr 1
                        have hd1 : d ∈ L (Sum.inr (i1, b1)) := (Finset.mem_erase.mp hv1.2).2
                        have hd2 : d ∈ L (Sum.inr (i1, b2)) := (Finset.mem_erase.mp hv2.2).2
                        fin_cases b1 <;> fin_cases b2
                        · rfl
                        · exact absurd hd2 (hcom2 i1 d hd1)
                        · exact absurd hd1 (hcom2 i1 d hd2)
                        · rfl
                    calc (S.filter (fun v => d ∈ L' v)).card
                        = ((S.filter (fun v => d ∈ L' v)).image toPart).card :=
                          (Finset.card_image_of_injOn hinj).symm
                      _ ≤ (Finset.univ : Finset (Option (Fin (m + 1)))).card := Finset.card_le_univ _
                      _ = m + 2 := by simp
                  have h1 := sum_card_le_mul_biUnion_card S L' (m + 2) hmult
                  -- At most `m + 1` vertices in `S` have `(L' v).card < m + 2` (those `Sum.inr p` with `c ∈ L (Sum.inr p)`)!
                  let Lost := S.filter (fun v => match v with | Sum.inl () => False | Sum.inr p => c ∈ L (Sum.inr p))
                  have hLost_card : Lost.card ≤ m + 1 := by
                    let toIdx : Unit ⊕ (Fin (m + 1) × Fin 2) → Fin (m + 1) := fun v =>
                      match v with | Sum.inl () => 0 | Sum.inr p => p.1
                    have hinj : Set.InjOn toIdx (Lost : Set _) := by
                      intro v1 hv1 v2 hv2 heq
                      simp only [Finset.mem_coe, Lost, Finset.mem_filter] at hv1 hv2
                      rcases v1 with ⟨⟩ | ⟨i1, b1⟩ <;> rcases v2 with ⟨⟩ | ⟨i2, b2⟩
                      · exact False.elim hv1.2
                      · exact False.elim hv1.2
                      · exact False.elim hv2.2
                      · dsimp [toIdx] at heq; subst heq
                        congr 1; congr 1
                        fin_cases b1 <;> fin_cases b2
                        · rfl
                        · exact absurd hv2.2 (hcom2 i1 c hv1.2)
                        · exact absurd hv1.2 (hcom2 i1 c hv2.2)
                        · rfl
                    calc Lost.card = (Lost.image toIdx).card := (Finset.card_image_of_injOn hinj).symm
                      _ ≤ (Finset.univ : Finset (Fin (m + 1))).card := Finset.card_le_univ _
                      _ = m + 1 := by simp
                  have hsum_lb : (m + 2) * S.card ≤ ∑ v ∈ S, (L' v).card + Lost.card := by
                    have hsplit : ∑ v ∈ S, (L' v).card =
                        ∑ v ∈ Lost, (L' v).card + ∑ v ∈ S \ Lost, (L' v).card := by
                      rw [← Finset.sum_union Finset.disjoint_sdiff,
                        Finset.union_sdiff_of_subset (Finset.filter_subset _ S)]
                    rw [hsplit]
                    have hL1 : (m + 1) * Lost.card ≤ ∑ v ∈ Lost, (L' v).card := by
                      calc (m + 1) * Lost.card = ∑ _v ∈ Lost, (m + 1) := by simp [mul_comm]
                        _ ≤ ∑ v ∈ Lost, (L' v).card := Finset.sum_le_sum fun v hv => by
                          rcases v with ⟨⟩ | p
                          · exact False.elim (Finset.mem_filter.mp hv).2
                          · have := hL (Sum.inr p)
                            have := Finset.pred_card_le_card_erase (s := L (Sum.inr p)) (a := c)
                            dsimp [L']; omega
                    have hL2 : (m + 2) * (S \ Lost).card ≤ ∑ v ∈ S \ Lost, (L' v).card := by
                      calc (m + 2) * (S \ Lost).card = ∑ _v ∈ S \ Lost, (m + 2) := by simp [mul_comm]
                        _ ≤ ∑ v ∈ S \ Lost, (L' v).card := Finset.sum_le_sum fun v hv => by
                          have hnot := (Finset.mem_sdiff.mp hv).2
                          rcases v with ⟨⟩ | p
                          · exact hL (Sum.inl j3)
                          · have hcnot : c ∉ L (Sum.inr p) := fun h =>
                              hnot (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hv).1, h⟩)
                            dsimp [L']; rw [Finset.erase_eq_of_notMem hcnot]; exact hL (Sum.inr p)
                    have hsdiff : (S \ Lost).card = S.card - Lost.card :=
                      Finset.card_sdiff_of_subset (Finset.filter_subset _ S)
                    have hle : Lost.card ≤ S.card := Finset.card_le_card (Finset.filter_subset _ S)
                    have hmul : (m + 2) * S.card = (m + 2) * Lost.card + (m + 2) * (S \ Lost).card := by
                      rw [hsdiff, ← mul_add, Nat.add_sub_of_le hle]
                    nlinarith
                  nlinarith
            obtain ⟨f', hf'inj, hf'L⟩ := exists_sdr_of_hall L' hhall
            refine ⟨fun v => match v with
              | Sum.inl j => if j = j3 then f' (Sum.inl ()) else c
              | Sum.inr p => f' (Sum.inr p), ?_, ?_⟩
            · rintro (j | p)
              · by_cases h : j = j3
                · simp only [if_pos h]; subst h; exact hf'L (Sum.inl ())
                · simp only [if_neg h]
                  have hcases : j = j1 ∨ j = j2 := by
                    fin_cases j <;> fin_cases j1 <;> fin_cases j2 <;> fin_cases j3 <;> simp_all
                  rcases hcases with rfl | rfl <;> assumption
              · exact (Finset.mem_erase.mp (hf'L (Sum.inr p))).2
            · rintro (i1 | p1) (i2 | p2) huv heq
              · exact huv rfl
              · by_cases h1 : i1 = j3
                · simp only [if_pos h1] at heq
                  have := hf'inj heq; simp at this
                · simp only [if_neg h1] at heq
                  exact (Finset.mem_erase.mp (hf'L (Sum.inr p2))).1 heq.symm
              · by_cases h2 : i2 = j3
                · simp only [if_pos h2] at heq
                  have := hf'inj heq; simp at this
                · simp only [if_neg h2] at heq
                  exact (Finset.mem_erase.mp (hf'L (Sum.inr p1))).1 heq
              · have := hf'inj heq
                simp only [Sum.inr.injEq] at this
                exact huv (congrArg (fun p : Fin (m + 1) × Fin 2 => some p.1) this)
          · -- No 2-common color in `X` either: every color has multiplicity `≤ m + 2`, Hall gives SDR!
            push Not at hcomX2
            have hhall : ∀ S : Finset (Fin 3 ⊕ (Fin (m + 1) × Fin 2)), S.card ≤ (S.biUnion L).card := by
              intro S
              have hmult : ∀ d ∈ S.biUnion L, (S.filter (fun v => d ∈ L v)).card ≤ m + 2 := by
                intro d _
                let toPart : Fin 3 ⊕ (Fin (m + 1) × Fin 2) → Option (Fin (m + 1)) := fun v =>
                  match v with | Sum.inl _ => none | Sum.inr p => some p.1
                have hinj : Set.InjOn toPart (S.filter (fun v => d ∈ L v) : Set _) := by
                  intro v1 hv1 v2 hv2 heq
                  simp only [Finset.mem_coe, Finset.mem_filter] at hv1 hv2
                  rcases v1 with j1 | ⟨i1, b1⟩ <;> rcases v2 with j2 | ⟨i2, b2⟩
                  · by_contra hne
                    exact hcomX2 j1 j2 (fun h => hne (congrArg Sum.inl h)) d hv1.2 hv2.2
                  · simp [toPart] at heq
                  · simp [toPart] at heq
                  · simp only [toPart, Option.some.injEq] at heq; subst heq
                    congr 1; congr 1
                    fin_cases b1 <;> fin_cases b2
                    · rfl
                    · exact absurd hv2.2 (hcom2 i1 d hv1.2)
                    · exact absurd hv1.2 (hcom2 i1 d hv2.2)
                    · rfl
                calc (S.filter (fun v => d ∈ L v)).card
                    = ((S.filter (fun v => d ∈ L v)).image toPart).card :=
                      (Finset.card_image_of_injOn hinj).symm
                  _ ≤ (Finset.univ : Finset (Option (Fin (m + 1)))).card := Finset.card_le_univ _
                  _ = m + 2 := by simp
              have h1 := sum_card_le_mul_biUnion_card S L (m + 2) hmult
              have h2 : (m + 2) * S.card ≤ ∑ v ∈ S, (L v).card := by
                calc (m + 2) * S.card = ∑ _v ∈ S, (m + 2) := by simp [mul_comm]
                  _ ≤ ∑ v ∈ S, (L v).card := Finset.sum_le_sum fun v _ => hL v
              nlinarith
            obtain ⟨f, hinj, hfL⟩ := exists_sdr_of_hall L hhall
            exact isListColorable_of_injective _ L f hfL hinj

/-- `K_{3, 3}` with list sizes `(2, 2, 3)` on each side is always colorable. -/
private lemma fin3_mem_triple {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (x : Fin 3) : x = a ∨ x = b ∨ x = c := by
  have hcard : ({a, b, c} : Finset (Fin 3)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hbc]
    · simp [hab, hac]
  have huniv : ({a, b, c} : Finset (Fin 3)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa using hcard)
  have hx : x ∈ ({a, b, c} : Finset (Fin 3)) := by rw [huniv]; exact Finset.mem_univ x
  simpa using hx

private lemma fin3_exists_third {a b : Fin 3} (hab : a ≠ b) :
    ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by
  have hlt : ({a, b} : Finset (Fin 3)).card < (Finset.univ : Finset (Fin 3)).card := by
    rw [Finset.card_pair hab]; simp
  obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  exact ⟨c, hc.1, hc.2⟩

lemma choosable_K_three_three_223 (L : Fin 3 ⊕ Fin 3 → Finset ℕ)
    (hL2 : ∀ v, 2 ≤ (L v).card)
    (hX3 : ∃ i : Fin 3, 3 ≤ (L (Sum.inl i)).card)
    (hY3 : ∃ j : Fin 3, 3 ≤ (L (Sum.inr j)).card) :
    IsListColorable (completeMultipartite (fun v : Fin 3 ⊕ Fin 3 =>
      match v with | Sum.inl _ => (0 : Fin 2) | Sum.inr _ => 1)) L := by
  classical
  -- Helper: if `X` can be colored with `≤ 2` colors `a, b` such that no `Y` vertex has `L(Y j) ⊆ {a, b}`,
  -- then `L` is colorable!
  have hcolor_from_X : ∀ (fX : Fin 3 → ℕ), (∀ i, fX i ∈ L (Sum.inl i)) →
      (∀ j : Fin 3, ∃ d ∈ L (Sum.inr j), ∀ i, d ≠ fX i) →
      IsListColorable (completeMultipartite (fun v : Fin 3 ⊕ Fin 3 =>
        match v with | Sum.inl _ => (0 : Fin 2) | Sum.inr _ => 1)) L := by
    intro fX hfX hYext
    refine ⟨fun v => match v with
      | Sum.inl i => fX i
      | Sum.inr j => Classical.choose (hYext j), ?_, ?_⟩
    · rintro (i | j)
      · exact hfX i
      · exact (Classical.choose_spec (hYext j)).1
    · rintro (i1 | j1) (i2 | j2) huv heq
      · exact huv rfl
      · exact (Classical.choose_spec (hYext j2)).2 i1 heq.symm
      · exact (Classical.choose_spec (hYext j1)).2 i2 heq
      · exact huv rfl
  -- Symmetric helper from `Y`:
  have hcolor_from_Y : ∀ (fY : Fin 3 → ℕ), (∀ j, fY j ∈ L (Sum.inr j)) →
      (∀ i : Fin 3, ∃ d ∈ L (Sum.inl i), ∀ j, d ≠ fY j) →
      IsListColorable (completeMultipartite (fun v : Fin 3 ⊕ Fin 3 =>
        match v with | Sum.inl _ => (0 : Fin 2) | Sum.inr _ => 1)) L := by
    intro fY hfY hXext
    refine ⟨fun v => match v with
      | Sum.inl i => Classical.choose (hXext i)
      | Sum.inr j => fY j, ?_, ?_⟩
    · rintro (i | j)
      · exact (Classical.choose_spec (hXext i)).1
      · exact hfY j
    · rintro (i1 | j1) (i2 | j2) huv heq
      · exact huv rfl
      · exact (Classical.choose_spec (hXext i1)).2 j2 heq
      · exact (Classical.choose_spec (hXext i2)).2 j1 heq.symm
      · exact huv rfl
  -- Case 1: `X` has a 3-common color `c` -> color `X` with `c`, every `Y` has `≥ 1` color left!
  by_cases hXcom3 : ∃ c, ∀ i : Fin 3, c ∈ L (Sum.inl i)
  · obtain ⟨c, hc⟩ := hXcom3
    apply hcolor_from_X (fun _ => c) hc
    intro j
    have hpos : 1 ≤ ((L (Sum.inr j)).erase c).card := by
      have := hL2 (Sum.inr j); have := Finset.pred_card_le_card_erase (s := L (Sum.inr j)) (a := c); omega
    obtain ⟨d, hd⟩ := Finset.card_pos.mp hpos
    exact ⟨d, (Finset.mem_erase.mp hd).2, fun _ => (Finset.mem_erase.mp hd).1⟩
  -- Case 2: `Y` has a 3-common color `c` -> symmetric!
  · by_cases hYcom3 : ∃ c, ∀ j : Fin 3, c ∈ L (Sum.inr j)
    · obtain ⟨c, hc⟩ := hYcom3
      apply hcolor_from_Y (fun _ => c) hc
      intro i
      have hpos : 1 ≤ ((L (Sum.inl i)).erase c).card := by
        have := hL2 (Sum.inl i); have := Finset.pred_card_le_card_erase (s := L (Sum.inl i)) (a := c); omega
      obtain ⟨d, hd⟩ := Finset.card_pos.mp hpos
      exact ⟨d, (Finset.mem_erase.mp hd).2, fun _ => (Finset.mem_erase.mp hd).1⟩
    · obtain ⟨i3, hi3⟩ := hX3
      obtain ⟨j3, hj3⟩ := hY3
      -- Helper: given a 2-common color `c` on `{i1, i2}` in `X` and `i_rem` the third vertex,
      -- if `3 ≤ |L(X i_rem)|`, then since `Y` has at most 2 vertices of size 2 (all `j ≠ j3`),
      -- at most 2 choices of `d ∈ L(X i_rem)` can kill some `Y j`, so a 3rd choice works!
      have htwo_on_X_size3 : ∀ (i1 i2 ir : Fin 3), i1 ≠ i2 → ir ≠ i1 → ir ≠ i2 →
          ∀ c, c ∈ L (Sum.inl i1) → c ∈ L (Sum.inl i2) → 3 ≤ (L (Sum.inl ir)).card →
          IsListColorable (completeMultipartite (fun v : Fin 3 ⊕ Fin 3 =>
            match v with | Sum.inl _ => (0 : Fin 2) | Sum.inr _ => 1)) L := by
        intro i1 i2 ir h12 hr1 hr2 c hc1 hc2 hcard3
        -- For each `j ≠ j3`, at most ONE `d ∈ L(X ir)` satisfies `L(Y j) ⊆ {c, d}` (if `c ∈ L(Y j)` and `|L(Y j)| = 2`)!
        let BadY := (Finset.univ.erase j3).biUnion (fun j =>
          (L (Sum.inl ir)).filter (fun d => L (Sum.inr j) ⊆ {c, d}))
        have hbad_le1 : ∀ j ∈ Finset.univ.erase j3,
            ((L (Sum.inl ir)).filter (fun d => L (Sum.inr j) ⊆ {c, d})).card ≤ 1 := by
          intro j _
          rw [Finset.card_le_one]
          intro d1 hd1 d2 hd2
          simp only [Finset.mem_filter] at hd1 hd2
          by_contra hne
          have hsub : L (Sum.inr j) ⊆ {c} := by
            intro x hx
            have h1 := hd1.2 hx; have h2 := hd2.2 hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 ⊢
            rcases h1 with rfl | rfl
            · rfl
            · rcases h2 with rfl | h2'
              · rfl
              · exact absurd h2' hne
          have hle := Finset.card_le_card hsub
          have h2 := hL2 (Sum.inr j)
          simp at hle; omega
        have hBad_card : BadY.card ≤ 2 := by
          calc BadY.card ≤ ∑ j ∈ Finset.univ.erase j3,
                ((L (Sum.inl ir)).filter (fun d => L (Sum.inr j) ⊆ {c, d})).card := Finset.card_biUnion_le
            _ ≤ ∑ _j ∈ Finset.univ.erase j3, 1 := Finset.sum_le_sum hbad_le1
            _ = 2 := by simp
        have hgood_ne : (L (Sum.inl ir) \ BadY).Nonempty := by
          rw [← Finset.card_pos, Finset.card_sdiff]
          have hsub : BadY ∩ L (Sum.inl ir) = BadY := Finset.inter_eq_left.mpr (by
            intro d hd; rcases Finset.mem_biUnion.mp hd with ⟨_, _, h⟩; exact (Finset.mem_filter.mp h).1)
          rw [hsub]; omega
        obtain ⟨d, hd⟩ := hgood_ne
        rw [Finset.mem_sdiff] at hd
        apply hcolor_from_X (fun i => if i = ir then d else c)
        · intro i; by_cases h : i = ir
          · subst h; simpa using hd.1
          · simp only [if_neg h]
            have hcases : i = i1 ∨ i = i2 := by
              rcases fin3_mem_triple h12 hr1.symm hr2.symm i with rfl | rfl | rfl
              · left; rfl
              · right; rfl
              · exact absurd rfl h
            rcases hcases with rfl | rfl <;> assumption
        · intro j
          by_cases hj : j = j3
          · rw [hj]
            have hpos : 1 ≤ ((L (Sum.inr j3)) \ {c, d}).card := by
              have hcard_pair : ({c, d} : Finset ℕ).card ≤ 2 := Finset.card_le_two
              have := Finset.card_sdiff_add_card_inter (L (Sum.inr j3)) {c, d}
              have hle : (L (Sum.inr j3) ∩ {c, d}).card ≤ ({c, d} : Finset ℕ).card :=
                Finset.card_le_card Finset.inter_subset_right
              omega
            obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
            rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at he
            exact ⟨e, he.1, fun i => by split_ifs <;> [exact he.2.2; exact he.2.1]⟩
          · have hnot : ¬ L (Sum.inr j) ⊆ {c, d} := by
              intro hsub
              exact hd.2 (Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩,
                Finset.mem_filter.mpr ⟨hd.1, hsub⟩⟩)
            obtain ⟨e, heL, henot⟩ := Finset.not_subset.mp hnot
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at henot
            exact ⟨e, heL, fun i => by split_ifs <;> [exact henot.2; exact henot.1]⟩
      -- Case 3: The two non-`i3` vertices of `X` share a color `c` -> done by `htwo_on_X_size3`!
      have hex_pair_X : ∃ i1 i2 : Fin 3, i1 ≠ i2 ∧ i3 ≠ i1 ∧ i3 ≠ i2 := by
        fin_cases i3
        · exact ⟨1, 2, by decide, by decide, by decide⟩
        · exact ⟨0, 2, by decide, by decide, by decide⟩
        · exact ⟨0, 1, by decide, by decide, by decide⟩
      obtain ⟨i1, i2, hi12, hi31, hi32⟩ := hex_pair_X
      by_cases h12 : ∃ c, c ∈ L (Sum.inl i1) ∧ c ∈ L (Sum.inl i2)
      · obtain ⟨c, hc1, hc2⟩ := h12
        exact htwo_on_X_size3 i1 i2 i3 hi12 hi31 hi32 c hc1 hc2 hi3
      -- Case 4: `L(X i1)` and `L(X i2)` are disjoint!
      · push Not at h12
        -- Subcase 4a: `L(X i3)` intersects `L(X i1)` or `L(X i2)` in some color `c`!
        by_cases h3_hit : ∃ i_hit i_other : Fin 3, ({i_hit, i_other} : Finset (Fin 3)) = {i1, i2} ∧
            i_hit ≠ i_other ∧ ∃ c, c ∈ L (Sum.inl i3) ∧ c ∈ L (Sum.inl i_hit)
        · obtain ⟨ihit, ioth, hpair_eq, hne_ho, c, hc3, hchit⟩ := h3_hit
          have hc_not_oth : c ∉ L (Sum.inl ioth) := by
            have h1 : ihit ∈ ({i1, i2} : Finset (Fin 3)) := by rw [← hpair_eq]; simp
            have h2 : ioth ∈ ({i1, i2} : Finset (Fin 3)) := by rw [← hpair_eq]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
            rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
            · exact absurd rfl hne_ho
            · exact h12 c hchit
            · intro h; exact h12 c h hchit
            · exact absurd rfl hne_ho
          -- Try coloring `ihit, i3 ← c` and `ioth ← d` for some `d ∈ L(X ioth)` (≥ 2 choices!).
          by_cases hok : ∃ d ∈ L (Sum.inl ioth), ∀ j ∈ Finset.univ.erase j3, ¬ L (Sum.inr j) ⊆ {c, d}
          · obtain ⟨d, hdL, hdj⟩ := hok
            apply hcolor_from_X (fun i => if i = ioth then d else c)
            · intro i; by_cases h : i = ioth
              · subst h; simpa using hdL
              · simp only [if_neg h]
                have hcases : i = i3 ∨ i = ihit := by
                  have : i ∈ ({i1, i2, i3} : Finset (Fin 3)) := by
                    rcases fin3_mem_triple hi12 hi31.symm hi32.symm i with rfl | rfl | rfl <;> simp
                  have : i = i3 ∨ i ∈ ({ihit, ioth} : Finset (Fin 3)) := by
                    rw [hpair_eq]; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; tauto
                  rcases this with rfl | hm
                  · left; rfl
                  · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                    rcases hm with rfl | rfl
                    · right; rfl
                    · exact absurd rfl h
                rcases hcases with rfl | rfl <;> assumption
            · intro j
              by_cases hj : j = j3
              · rw [hj]
                have hpos : 1 ≤ ((L (Sum.inr j3)) \ {c, d}).card := by
                  have hcard_pair : ({c, d} : Finset ℕ).card ≤ 2 := Finset.card_le_two
                  have := Finset.card_sdiff_add_card_inter (L (Sum.inr j3)) {c, d}
                  have hle : (L (Sum.inr j3) ∩ {c, d}).card ≤ ({c, d} : Finset ℕ).card :=
                    Finset.card_le_card Finset.inter_subset_right
                  omega
                obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
                rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at he
                exact ⟨e, he.1, fun i => by split_ifs <;> [exact he.2.2; exact he.2.1]⟩
              · obtain ⟨e, heL, henot⟩ := Finset.not_subset.mp (hdj j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩))
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at henot
                exact ⟨e, heL, fun i => by split_ifs <;> [exact henot.2; exact henot.1]⟩
          · -- Every `d ∈ L(X ioth)` (≥ 2 distinct choices!) kills some `j ≠ j3`!
            -- Since there are only 2 indices `j1, j2 ≠ j3`, BOTH `L(Y j1)` and `L(Y j2)` contain `c`!
            push Not at hok
            have hex_pair_Y : ∃ j1 j2 : Fin 3, j1 ≠ j2 ∧ j3 ≠ j1 ∧ j3 ≠ j2 := by
              fin_cases j3
              · exact ⟨1, 2, by decide, by decide, by decide⟩
              · exact ⟨0, 2, by decide, by decide, by decide⟩
              · exact ⟨0, 1, by decide, by decide, by decide⟩
            obtain ⟨j1, j2, hj12, hj31, hj32⟩ := hex_pair_Y
            -- Pick two distinct `d1 ≠ d2` in `L(X ioth)`!
            obtain ⟨d1, hd1, d2, hd2, hd12⟩ := (Finset.one_lt_card (s := L (Sum.inl ioth))).mp (by have := hL2 (Sum.inl ioth); omega)
            obtain ⟨ja, hja_mem, hja_sub⟩ := hok d1 hd1
            obtain ⟨jb, hjb_mem, hjb_sub⟩ := hok d2 hd2
            have hja_ne_jb : ja ≠ jb := by
              rintro rfl
              have hsub : L (Sum.inr ja) ⊆ {c} := by
                intro x hx; have h1 := hja_sub hx; have h2 := hjb_sub hx
                simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 ⊢
                rcases h1 with rfl | rfl
                · rfl
                · rcases h2 with rfl | h2'
                  · rfl
                  · exact absurd h2' hd12
              have hle := Finset.card_le_card hsub; have h2 := hL2 (Sum.inr ja); simp at hle; omega
            have hc_ja : c ∈ L (Sum.inr ja) := by
              by_contra hnot
              have hsub : L (Sum.inr ja) ⊆ {d1} := by
                intro x hx; have h1 := hja_sub hx
                simp only [Finset.mem_insert, Finset.mem_singleton] at h1 ⊢
                rcases h1 with rfl | rfl
                · exact absurd hx hnot
                · rfl
              have hle := Finset.card_le_card hsub; have h2 := hL2 (Sum.inr ja); simp at hle; omega
            have hc_jb : c ∈ L (Sum.inr jb) := by
              by_contra hnot
              have hsub : L (Sum.inr jb) ⊆ {d2} := by
                intro x hx; have h1 := hjb_sub hx
                simp only [Finset.mem_insert, Finset.mem_singleton] at h1 ⊢
                rcases h1 with rfl | rfl
                · exact absurd hx hnot
                · rfl
              have hle := Finset.card_le_card hsub; have h2 := hL2 (Sum.inr jb); simp at hle; omega
            -- Now `ja, jb` share `c`, and `j3 ≠ ja, jb` has size `≥ 3`!
            -- Color `Y` with `ja, jb ← c` and `j3 ← e` avoiding killing `ihit` (which only has `≥ 1` color left besides `c`!)!
            -- Wait: `c ∉ L(X ioth)`, so `L(X ioth) \ {c, e}` has size `≥ 1` for ANY `e`!
            -- `|L(X i3)| ≥ 3`, so `L(X i3) \ {c, e}` has size `≥ 1` for ANY `e`!
            -- Only `ihit` can be killed, by at most ONE `e` (if `L(X ihit) = {c, e}`)!
            -- Since `|L(Y j3)| ≥ 3`, pick `e ∈ L(Y j3)` with `¬ L(X ihit) ⊆ {c, e}`!
            have he_ex : ∃ e ∈ L (Sum.inr j3), ¬ L (Sum.inl ihit) ⊆ {c, e} := by
              let BadX := (L (Sum.inr j3)).filter (fun e => L (Sum.inl ihit) ⊆ {c, e})
              have hBadX_le1 : BadX.card ≤ 1 := by
                rw [Finset.card_le_one]
                intro e1 he1 e2 he2
                simp only [BadX, Finset.mem_filter] at he1 he2
                by_contra hne
                have hsub : L (Sum.inl ihit) ⊆ {c} := by
                  intro x hx; have h1 := he1.2 hx; have h2 := he2.2 hx
                  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 ⊢
                  rcases h1 with rfl | rfl
                  · rfl
                  · rcases h2 with rfl | h2'
                    · rfl
                    · exact absurd h2' hne
                have hle := Finset.card_le_card hsub; have h2 := hL2 (Sum.inl ihit); simp at hle; omega
              have hne : (L (Sum.inr j3) \ BadX).Nonempty := by
                rw [← Finset.card_pos, Finset.card_sdiff]
                have hsub : BadX ∩ L (Sum.inr j3) = BadX :=
                  Finset.inter_eq_left.mpr (Finset.filter_subset _ _)
                rw [hsub]; omega
              obtain ⟨e, he⟩ := hne
              rw [Finset.mem_sdiff] at he
              exact ⟨e, he.1, fun hsub => he.2 (Finset.mem_filter.mpr ⟨he.1, hsub⟩)⟩
            obtain ⟨e, heL, he_not_hit⟩ := he_ex
            apply hcolor_from_Y (fun j => if j = j3 then e else c)
            · intro j; by_cases h : j = j3
              · subst h; simpa using heL
              · simp only [if_neg h]
                have hcases : j = ja ∨ j = jb := by
                  have hja_ne : ja ≠ j3 := (Finset.mem_erase.mp hja_mem).1
                  have hjb_ne : jb ≠ j3 := (Finset.mem_erase.mp hjb_mem).1
                  rcases fin3_mem_triple hja_ne_jb hja_ne hjb_ne j with rfl | rfl | rfl
                  · left; rfl
                  · right; rfl
                  · exact absurd rfl h
                rcases hcases with rfl | rfl <;> assumption
            · intro i
              by_cases hi : i = i3
              · rw [hi]
                have hpos : 1 ≤ ((L (Sum.inl i3)) \ {c, e}).card := by
                  have hcard_pair : ({c, e} : Finset ℕ).card ≤ 2 := Finset.card_le_two
                  have := Finset.card_sdiff_add_card_inter (L (Sum.inl i3)) {c, e}
                  have hle : (L (Sum.inl i3) ∩ {c, e}).card ≤ ({c, e} : Finset ℕ).card :=
                    Finset.card_le_card Finset.inter_subset_right
                  omega
                obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
                rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
                exact ⟨x, hx.1, fun j => by split_ifs <;> [exact hx.2.2; exact hx.2.1]⟩
              · by_cases hi' : i = ihit
                · subst hi'
                  obtain ⟨x, hxL, hxnot⟩ := Finset.not_subset.mp he_not_hit
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxnot
                  exact ⟨x, hxL, fun j => by split_ifs <;> [exact hxnot.2; exact hxnot.1]⟩
                · -- `i = ioth`: `c ∉ L(X ioth)`, so `L(X ioth).erase e` has size `≥ 1`!
                  have hi_eq : i = ioth := by
                    have : i ∈ ({i1, i2, i3} : Finset (Fin 3)) := by
                      rcases fin3_mem_triple hi12 hi31.symm hi32.symm i with rfl | rfl | rfl <;> simp
                    have : i = i3 ∨ i ∈ ({ihit, ioth} : Finset (Fin 3)) := by
                      rw [hpair_eq]; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; tauto
                    rcases this with rfl | hm
                    · exact absurd rfl hi
                    · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                      rcases hm with rfl | rfl
                      · exact absurd rfl hi'
                      · rfl
                  rw [hi_eq]
                  have hpos : 1 ≤ ((L (Sum.inl ioth)).erase e).card := by
                    have := hL2 (Sum.inl ioth)
                    have := Finset.pred_card_le_card_erase (s := L (Sum.inl ioth)) (a := e)
                    omega
                  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
                  rw [Finset.mem_erase] at hx
                  exact ⟨x, hx.2, fun j => by
                    split_ifs
                    · exact hx.1
                    · intro h; exact hc_not_oth (h ▸ hx.2)⟩
        -- Subcase 4b: ALL THREE lists of `X` are pairwise disjoint!
        -- Then every color appears at most ONCE in `X`!
        · push Not at h3_hit
          have hXdisj : ∀ a b : Fin 3, a ≠ b → ∀ c, c ∈ L (Sum.inl a) → c ∉ L (Sum.inl b) := by
            intro a b hab c hca hcb
            by_cases ha3 : a = i3
            · subst ha3
              have hb_in : b ∈ ({i1, i2} : Finset (Fin 3)) := by
                rcases fin3_mem_triple hi12 hi31.symm hi32.symm b with rfl | rfl | rfl
                · simp
                · simp
                · exact absurd rfl hab
              simp only [Finset.mem_insert, Finset.mem_singleton] at hb_in
              rcases hb_in with hb | hb
              · rw [hb] at hcb; exact h3_hit i1 i2 rfl hi12 c hca hcb
              · rw [hb] at hcb; exact h3_hit i2 i1 (Finset.pair_comm i2 i1) hi12.symm c hca hcb
            · by_cases hb3 : b = i3
              · subst hb3
                have ha_in : a ∈ ({i1, i2} : Finset (Fin 3)) := by
                  rcases fin3_mem_triple hi12 hi31.symm hi32.symm a with rfl | rfl | rfl
                  · simp
                  · simp
                  · exact absurd rfl hab
                simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in
                rcases ha_in with ha | ha
                · rw [ha] at hca; exact h3_hit i1 i2 rfl hi12 c hcb hca
                · rw [ha] at hca; exact h3_hit i2 i1 (Finset.pair_comm i2 i1) hi12.symm c hcb hca
              · have ha_in : a ∈ ({i1, i2} : Finset (Fin 3)) := by
                  rcases fin3_mem_triple hi12 hi31.symm hi32.symm a with rfl | rfl | rfl
                  · simp
                  · simp
                  · exact absurd rfl ha3
                have hb_in : b ∈ ({i1, i2} : Finset (Fin 3)) := by
                  rcases fin3_mem_triple hi12 hi31.symm hi32.symm b with rfl | rfl | rfl
                  · simp
                  · simp
                  · exact absurd rfl hb3
                simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in hb_in
                rcases ha_in with rfl | rfl <;> rcases hb_in with rfl | rfl
                · exact hab rfl
                · exact h12 c hca hcb
                · exact h12 c hcb hca
                · exact hab rfl
          -- Now check if `Y` has ANY 2-common color `c`!
          by_cases hYcom2 : ∃ ja jb : Fin 3, ja ≠ jb ∧ ∃ c, c ∈ L (Sum.inr ja) ∧ c ∈ L (Sum.inr jb)
          · -- Color `ja, jb ← c` and `jc ← d` (where `jc` is the 3rd vertex of `Y`):
            -- Since `X`'s lists are pairwise disjoint, `c` hits AT MOST ONE vertex `i_hit` of `X`!
            -- Wait: if `c` hits `i3`, then `L(X i3)` still has `≥ 2` colors left, and `i1, i2` have `≥ 2` colors left!
            -- So ANY `d ∈ L(Y jc)` leaves `≥ 1` color for ALL THREE vertices of `X`!
            -- If `c` hits `i_hit ≠ i3` (size `≥ 2`), at most ONE `d` kills `i_hit` (if `L(X ihit) = {c, d}`),
            -- and `i_oth` (`c ∉ L(X i_oth)`) and `i3` (`≥ 3`) are NEVER killed!
            -- Since `|L(Y jc)| ≥ 2`, a 2nd choice of `d` works!
            obtain ⟨ja, jb, hjab, c, hca, hcb⟩ := hYcom2
            have hjc_ex : ∃ jc : Fin 3, jc ≠ ja ∧ jc ≠ jb := fin3_exists_third hjab
            obtain ⟨jc, hjca, hjcb⟩ := hjc_ex
            -- At most ONE `d ∈ L(Y jc)` can satisfy `∃ i : Fin 3, L(X i) ⊆ {c, d}`!
            let Bad := (L (Sum.inr jc)).filter (fun d => ∃ i : Fin 3, L (Sum.inl i) ⊆ {c, d})
            have hBad_le1 : Bad.card ≤ 1 := by
              rw [Finset.card_le_one]
              intro d1 hd1 d2 hd2
              simp only [Bad, Finset.mem_filter] at hd1 hd2
              rcases hd1.2 with ⟨ia, hia⟩
              rcases hd2.2 with ⟨ib, hib⟩
              have hc_ia : c ∈ L (Sum.inl ia) := by
                by_contra hnot
                have hsub : L (Sum.inl ia) ⊆ {d1} := by
                  intro x hx; have h := hia hx
                  simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
                  rcases h with rfl | rfl
                  · exact absurd hx hnot
                  · rfl
                have hle := Finset.card_le_card hsub; have h2 := hL2 (Sum.inl ia); simp at hle; omega
              have hc_ib : c ∈ L (Sum.inl ib) := by
                by_contra hnot
                have hsub : L (Sum.inl ib) ⊆ {d2} := by
                  intro x hx; have h := hib hx
                  simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
                  rcases h with rfl | rfl
                  · exact absurd hx hnot
                  · rfl
                have hle := Finset.card_le_card hsub; have h2 := hL2 (Sum.inl ib); simp at hle; omega
              have hiab : ia = ib := by
                by_contra hne; exact hXdisj ia ib hne c hc_ia hc_ib
              subst hiab
              by_contra hne
              have hsub : L (Sum.inl ia) ⊆ {c} := by
                intro x hx; have h1 := hia hx; have h2 := hib hx
                simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 ⊢
                rcases h1 with rfl | rfl
                · rfl
                · rcases h2 with rfl | h2'
                  · rfl
                  · exact absurd h2' hne
              have hle := Finset.card_le_card hsub; have h2 := hL2 (Sum.inl ia); simp at hle; omega
            have hgood_ne : (L (Sum.inr jc) \ Bad).Nonempty := by
              rw [← Finset.card_pos, Finset.card_sdiff]
              have hsub : Bad ∩ L (Sum.inr jc) = Bad :=
                Finset.inter_eq_left.mpr (Finset.filter_subset _ _)
              have h2 := hL2 (Sum.inr jc)
              rw [hsub]; omega
            obtain ⟨d, hd⟩ := hgood_ne
            rw [Finset.mem_sdiff] at hd
            apply hcolor_from_Y (fun j => if j = jc then d else c)
            · intro j; by_cases h : j = jc
              · subst h; simpa using hd.1
              · simp only [if_neg h]
                have hcases : j = ja ∨ j = jb := by
                  rcases fin3_mem_triple hjab hjca.symm hjcb.symm j with rfl | rfl | rfl
                  · left; rfl
                  · right; rfl
                  · exact absurd rfl h
                rcases hcases with rfl | rfl <;> assumption
            · intro i
              have hnot : ¬ L (Sum.inl i) ⊆ {c, d} := fun hsub =>
                hd.2 (Finset.mem_filter.mpr ⟨hd.1, i, hsub⟩)
              obtain ⟨x, hxL, hxnot⟩ := Finset.not_subset.mp hnot
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxnot
              exact ⟨x, hxL, fun j => by split_ifs <;> [exact hxnot.2; exact hxnot.1]⟩
          · -- BOTH `X` and `Y` have pairwise disjoint lists! Every color has multiplicity `≤ 2`, Hall gives SDR!
            push Not at hYcom2
            have hhall : ∀ S : Finset (Fin 3 ⊕ Fin 3), S.card ≤ (S.biUnion L).card := by
              intro S
              have hmult : ∀ c ∈ S.biUnion L, (S.filter (fun v => c ∈ L v)).card ≤ 2 := by
                intro c _
                let toSide : Fin 3 ⊕ Fin 3 → Fin 2 := fun v => match v with | Sum.inl _ => 0 | Sum.inr _ => 1
                have hinj : Set.InjOn toSide (S.filter (fun v => c ∈ L v) : Set _) := by
                  intro v1 hv1 v2 hv2 heq
                  simp only [Finset.mem_coe, Finset.mem_filter] at hv1 hv2
                  rcases v1 with a1 | b1 <;> rcases v2 with a2 | b2
                  · by_contra hne
                    exact hXdisj a1 a2 (fun h => hne (congrArg Sum.inl h)) c hv1.2 hv2.2
                  · simp [toSide] at heq
                  · simp [toSide] at heq
                  · by_contra hne
                    exact hYcom2 b1 b2 (fun h => hne (congrArg Sum.inr h)) c hv1.2 hv2.2
                calc (S.filter (fun v => c ∈ L v)).card
                    = ((S.filter (fun v => c ∈ L v)).image toSide).card :=
                      (Finset.card_image_of_injOn hinj).symm
                  _ ≤ (Finset.univ : Finset (Fin 2)).card := Finset.card_le_univ _
                  _ = 2 := by simp
              have h1 := sum_card_le_mul_biUnion_card S L 2 hmult
              have h2 : 2 * S.card ≤ ∑ v ∈ S, (L v).card := by
                calc 2 * S.card = ∑ _v ∈ S, 2 := by simp [mul_comm]
                  _ ≤ ∑ v ∈ S, (L v).card := Finset.sum_le_sum fun v _ => hL2 v
              nlinarith
            obtain ⟨f, hinj, hfL⟩ := exists_sdr_of_hall L hhall
            exact isListColorable_of_injective _ L f hfL hinj

/-! ## Part 4: Choosability of `K_{3, 3, 2, ..., 2}` (`k ≥ 3`)

We prove directly (without external black boxes) that `G_m = K_{3, 3, 2, ..., 2}` (with `m ≥ 1`
parts of size `2`, so `k = m + 2 ≥ 3` parts and `2m + 6` vertices) is `(m + 2)`-choosable.
-/

/-- Vertex type of `K_{3, 3, 2, ..., 2}` with `m` parts of size `2` (`2m + 6` vertices). -/
abbrev V332 (m : ℕ) := Fin 3 ⊕ Fin 3 ⊕ (Fin m × Fin 2)

/-- Part assignment for `K_{3, 3, 2, ..., 2}` (`m + 2` parts). -/
def part332 (m : ℕ) : V332 m → Fin 2 ⊕ Fin m
  | Sum.inl _ => Sum.inl 0
  | Sum.inr (Sum.inl _) => Sum.inl 1
  | Sum.inr (Sum.inr p) => Sum.inr p.1

/-- The complete `(m + 2)`-partite graph `K_{3, 3, 2, ..., 2}`. -/
abbrev G332 (m : ℕ) : SimpleGraph (V332 m) := completeMultipartite (part332 m)

/-- Helper: shrinking every list of size `≥ k` to exact size `k`. -/
private lemma shrink_lists {V : Type*} (L : V → Finset ℕ) (k : ℕ)
    (hL : ∀ v, k ≤ (L v).card) :
    ∃ L' : V → Finset ℕ, (∀ v, L' v ⊆ L v) ∧ (∀ v, (L' v).card = k) := by
  have hex : ∀ v, ∃ s ⊆ L v, s.card = k := fun v => Finset.exists_subset_card_eq (hL v)
  exact ⟨fun v => Classical.choose (hex v),
    fun v => (Classical.choose_spec (hex v)).1,
    fun v => (Classical.choose_spec (hex v)).2⟩

/-- Helper: if `L' v ⊆ L v` for all `v`, then `L'`-colorability implies `L`-colorability. -/
private lemma isListColorable_mono {V : Type*} {G : SimpleGraph V}
    {L' L : V → Finset ℕ} (hsub : ∀ v, L' v ⊆ L v) (h : IsListColorable G L') :
    IsListColorable G L := by
  obtain ⟨f, hfL, hfP⟩ := h
  exact ⟨f, fun v => hsub v (hfL v), hfP⟩

/-- Helper: if `s` has cardinality `3` and `a ∈ s`, `b ∈ s`, `a ≠ b`, then there exists a unique
third element `c ∈ s` with `c ≠ a` and `c ≠ b`. -/
private lemma exists_third_of_card_three {α : Type*} [DecidableEq α] {s : Finset α}
    (hs : s.card = 3) {a b : α} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) :
    ∃ c ∈ s, c ≠ a ∧ c ≠ b := by
  have hsub : ({a, b} : Finset α) ⊆ s := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hlt : ({a, b} : Finset α).card < s.card := by rw [Finset.card_pair hab, hs]; omega
  obtain ⟨c, hcs, hcnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hcnot
  exact ⟨c, hcs, hcnot.1, hcnot.2⟩

/-- Helper: if `s` has cardinality `2` and `a ∈ s`, then there exists `b ∈ s` with `b ≠ a`. -/
private lemma exists_other_of_card_two {α : Type*} [DecidableEq α] {s : Finset α}
    (hs : s.card = 2) {a : α} (ha : a ∈ s) :
    ∃ b ∈ s, b ≠ a := by
  have hpos : 0 < (s.erase a).card := by rw [Finset.card_erase_of_mem ha, hs]; omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos
  exact ⟨b, (Finset.mem_erase.mp hb).2, (Finset.mem_erase.mp hb).1⟩

/-- Helper: if `s \ {a} = t \ {b}` with `a ∈ s`, `b ∈ t`, `s.card = t.card`, `a ≠ b`,
then `a ∉ s.erase a` etc. Specifically, if `s.erase c1 = s.erase c2` with `c1 ∈ s, c2 ∈ s`,
then `c1 = c2`. -/
private lemma eq_of_erase_eq {α : Type*} [DecidableEq α] {s : Finset α} {a b : α}
    (ha : a ∈ s) (_hb : b ∈ s) (h : s.erase a = s.erase b) : a = b := by
  by_contra hne
  have hmem : a ∈ s.erase b := Finset.mem_erase.mpr ⟨hne, ha⟩
  rw [← h] at hmem
  exact (Finset.mem_erase.mp hmem).1 rfl

/-- Helper: if `L : Fin 3 → Finset ℕ` has `|L i| = k` for all `i`, no 3-common color,
and `|⋃ i, L i| ≤ N`, then the set of 2-common colors `C` has cardinality `≥ 3k - N`. -/
private lemma card_two_common_ge (L : Fin 3 → Finset ℕ) (k N : ℕ)
    (hk : ∀ i, (L i).card = k)
    (hno3 : ∀ c, ¬ ∀ i : Fin 3, c ∈ L i)
    (hU : ((Finset.univ : Finset (Fin 3)).biUnion L).card ≤ N) :
    3 * k ≤ N + (((Finset.univ : Finset (Fin 3)).biUnion L).filter
      (fun c => 2 ≤ (Finset.univ.filter (fun i : Fin 3 => c ∈ L i)).card)).card := by
  classical
  let U := (Finset.univ : Finset (Fin 3)).biUnion L
  let C := U.filter (fun c => 2 ≤ (Finset.univ.filter (fun i : Fin 3 => c ∈ L i)).card)
  have hsum_eq : ∑ i : Fin 3, (L i).card =
      ∑ c ∈ U, (Finset.univ.filter (fun i : Fin 3 => c ∈ L i)).card := by
    calc ∑ i : Fin 3, (L i).card
        = ∑ i : Fin 3, ∑ c ∈ U, if c ∈ L i then 1 else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.card_filter]
          congr 1; ext c; simp only [Finset.mem_filter]
          exact ⟨fun hc => ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hc⟩, hc⟩, And.right⟩
      _ = ∑ c ∈ U, ∑ i : Fin 3, if c ∈ L i then 1 else 0 := Finset.sum_comm
      _ = ∑ c ∈ U, (Finset.univ.filter (fun i : Fin 3 => c ∈ L i)).card := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [← Finset.card_filter]
  have hsum_lhs : ∑ i : Fin 3, (L i).card = 3 * k := by simp [hk]
  have hmult_le : ∀ c ∈ U, (Finset.univ.filter (fun i : Fin 3 => c ∈ L i)).card ≤
      1 + if c ∈ C then 1 else 0 := by
    intro c hc
    have hle2 : (Finset.univ.filter (fun i : Fin 3 => c ∈ L i)).card ≤ 2 := by
      by_contra hgt
      have hge3 : (Finset.univ.filter (fun i : Fin 3 => c ∈ L i)).card = 3 := by
        have hle3 : (Finset.univ.filter (fun i : Fin 3 => c ∈ L i)).card ≤ 3 := by
          simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin 3 => c ∈ L i))
        omega
      have huniv : Finset.univ.filter (fun i : Fin 3 => c ∈ L i) = Finset.univ :=
        Finset.eq_univ_of_card _ (by simpa using hge3)
      exact hno3 c fun i => by
        have : i ∈ Finset.univ.filter (fun i : Fin 3 => c ∈ L i) := by
          rw [huniv]; exact Finset.mem_univ i
        exact (Finset.mem_filter.mp this).2
    split_ifs with hC
    · omega
    · simp only [C, Finset.mem_filter, hc, true_and, not_le] at hC
      omega
  have hbound : ∑ c ∈ U, (Finset.univ.filter (fun i : Fin 3 => c ∈ L i)).card ≤ U.card + C.card := by
    calc ∑ c ∈ U, (Finset.univ.filter (fun i : Fin 3 => c ∈ L i)).card
        ≤ ∑ c ∈ U, (1 + if c ∈ C then 1 else 0) := Finset.sum_le_sum hmult_le
      _ = U.card + (U.filter (· ∈ C)).card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
              Finset.sum_boole, Nat.cast_id]
      _ = U.card + C.card := by
          congr 1; congr 1; ext c; simp [C]
  rw [hsum_lhs] at hsum_eq
  dsimp only [U, C] at hsum_eq hbound
  omega

/-- Helper: if `c` is 2-common but not 3-common in `L : Fin 3 → Finset ℕ`, then there is a unique
vertex `i_ex : Fin 3` with `c ∉ L i_ex`, and `c ∈ L j` for all `j ≠ i_ex`. -/
private lemma exists_unique_missing_of_two_common (L : Fin 3 → Finset ℕ) (c : ℕ)
    (hge2 : 2 ≤ (Finset.univ.filter (fun i : Fin 3 => c ∈ L i)).card)
    (hno3 : ¬ ∀ i : Fin 3, c ∈ L i) :
    ∃ i_ex : Fin 3, c ∉ L i_ex ∧ ∀ j : Fin 3, j ≠ i_ex → c ∈ L j := by
  classical
  push Not at hno3
  obtain ⟨i_ex, hi_ex⟩ := hno3
  refine ⟨i_ex, hi_ex, fun j hj => ?_⟩
  have hsub : Finset.univ.filter (fun i : Fin 3 => c ∈ L i) ⊆ Finset.univ.erase i_ex := by
    intro i hi
    rw [Finset.mem_filter] at hi
    exact Finset.mem_erase.mpr ⟨fun h => hi_ex (h ▸ hi.2), Finset.mem_univ _⟩
  have hcard_eq : (Finset.univ.filter (fun i : Fin 3 => c ∈ L i)).card =
      (Finset.univ.erase i_ex).card := by
    have hle := Finset.card_le_card hsub
    have h2 : (Finset.univ.erase i_ex).card = 2 := by simp
    omega
  have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
  have hj_mem : j ∈ Finset.univ.filter (fun i : Fin 3 => c ∈ L i) := by
    rw [heq]; exact Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩
  exact (Finset.mem_filter.mp hj_mem).2

/-- Helper: `K_{3, 3, 2, ..., 2}` (`m ≥ 1` parts of size `2`) is `(m + 2)`-choosable. -/
theorem choosable_K_three_three_two_star (m : ℕ) (hm : 1 ≤ m) :
    IsChoosable (G332 m) (m + 2) := by
  induction m with
  | zero => omega
  | succ m' ih =>
    classical
    intro L₀ hL₀
    obtain ⟨L, hLsub, hLcard⟩ := shrink_lists L₀ (m' + 3) hL₀
    apply isListColorable_mono hLsub
    -- Apply Kierstead's Hall reduction!
    apply kierstead_hall_reduction (G332 (m' + 1)) L
    · -- Part B: Full graph with `|⋃ v, L v| < |V332 (m' + 1)| = 2m' + 8`, i.e., `≤ 2m' + 7`!
      intro hU_lt
      have hcardV : Fintype.card (V332 (m' + 1)) = 2 * m' + 8 := by
        simp [V332]; omega
      have hU_le : (Finset.univ.biUnion L).card ≤ 2 * m' + 7 := by omega
      -- Reduction 1: 3-common color in `X` -> reduce to `K_{3, 2*(m'+1)}`!
      by_cases hX3 : ∃ c, ∀ i : Fin 3, c ∈ L (Sum.inl i)
      · obtain ⟨c, hc⟩ := hX3
        let L' : Fin 3 ⊕ (Fin (m' + 1) × Fin 2) → Finset ℕ := fun w => match w with
          | Sum.inl j => (L (Sum.inr (Sum.inl j))).erase c
          | Sum.inr p => (L (Sum.inr (Sum.inr p))).erase c
        have hL' : ∀ w, m' + 2 ≤ (L' w).card := by
          rintro (j | p)
          · have := hLcard (Sum.inr (Sum.inl j))
            have := Finset.pred_card_le_card_erase (s := L (Sum.inr (Sum.inl j))) (a := c)
            dsimp [L']; omega
          · have := hLcard (Sum.inr (Sum.inr p))
            have := Finset.pred_card_le_card_erase (s := L (Sum.inr (Sum.inr p))) (a := c)
            dsimp [L']; omega
        obtain ⟨f, hfL, hfP⟩ := choosable_K_three_two_star (m' + 1) (by omega) L' hL'
        refine ⟨fun v => match v with
          | Sum.inl _ => c
          | Sum.inr (Sum.inl j) => f (Sum.inl j)
          | Sum.inr (Sum.inr p) => f (Sum.inr p), ?_, ?_⟩
        · rintro (i | (j | p))
          · exact hc i
          · exact (Finset.mem_erase.mp (hfL (Sum.inl j))).2
          · exact (Finset.mem_erase.mp (hfL (Sum.inr p))).2
        · rintro (i1 | (j1 | p1)) (i2 | (j2 | p2)) huv
          · exact absurd rfl huv
          · exact Ne.symm (Finset.mem_erase.mp (hfL (Sum.inl j2))).1
          · exact Ne.symm (Finset.mem_erase.mp (hfL (Sum.inr p2))).1
          · exact (Finset.mem_erase.mp (hfL (Sum.inl j1))).1
          · exact absurd rfl huv
          · exact hfP (Sum.inl j1) (Sum.inr p2) (by simp [completeMultipartite])
          · exact (Finset.mem_erase.mp (hfL (Sum.inr p1))).1
          · exact hfP (Sum.inr p1) (Sum.inl j2) (by simp [completeMultipartite])
          · have hpne : p1.1 ≠ p2.1 := fun h => huv (by simp [part332, h])
            exact hfP (Sum.inr p1) (Sum.inr p2) (by simp [completeMultipartite, hpne])
      -- Reduction 2: 3-common color in `Y` -> symmetric!
      · by_cases hY3 : ∃ c, ∀ j : Fin 3, c ∈ L (Sum.inr (Sum.inl j))
        · obtain ⟨c, hc⟩ := hY3
          let L' : Fin 3 ⊕ (Fin (m' + 1) × Fin 2) → Finset ℕ := fun w => match w with
            | Sum.inl i => (L (Sum.inl i)).erase c
            | Sum.inr p => (L (Sum.inr (Sum.inr p))).erase c
          have hL' : ∀ w, m' + 2 ≤ (L' w).card := by
            rintro (i | p)
            · have := hLcard (Sum.inl i)
              have := Finset.pred_card_le_card_erase (s := L (Sum.inl i)) (a := c)
              dsimp [L']; omega
            · have := hLcard (Sum.inr (Sum.inr p))
              have := Finset.pred_card_le_card_erase (s := L (Sum.inr (Sum.inr p))) (a := c)
              dsimp [L']; omega
          obtain ⟨f, hfL, hfP⟩ := choosable_K_three_two_star (m' + 1) (by omega) L' hL'
          refine ⟨fun v => match v with
            | Sum.inl i => f (Sum.inl i)
            | Sum.inr (Sum.inl _) => c
            | Sum.inr (Sum.inr p) => f (Sum.inr p), ?_, ?_⟩
          · rintro (i | (j | p))
            · exact (Finset.mem_erase.mp (hfL (Sum.inl i))).2
            · exact hc j
            · exact (Finset.mem_erase.mp (hfL (Sum.inr p))).2
          · rintro (i1 | (j1 | p1)) (i2 | (j2 | p2)) huv
            · exact absurd rfl huv
            · exact (Finset.mem_erase.mp (hfL (Sum.inl i1))).1
            · exact hfP (Sum.inl i1) (Sum.inr p2) (by simp [completeMultipartite])
            · exact Ne.symm (Finset.mem_erase.mp (hfL (Sum.inl i2))).1
            · exact absurd rfl huv
            · exact Ne.symm (Finset.mem_erase.mp (hfL (Sum.inr p2))).1
            · exact hfP (Sum.inr p1) (Sum.inl i2) (by simp [completeMultipartite])
            · exact (Finset.mem_erase.mp (hfL (Sum.inr p1))).1
            · have hpne : p1.1 ≠ p2.1 := fun h => huv (by simp [part332, h])
              exact hfP (Sum.inr p1) (Sum.inr p2) (by simp [completeMultipartite, hpne])
        -- Reduction 3: 2-common color in some `Z p0` -> reduce to IH (`m' ≥ 1`) or `choosable_K_three_three_223` (`m' = 0`)!
        · by_cases hZ2 : ∃ p0 : Fin (m' + 1), ∃ c,
              c ∈ L (Sum.inr (Sum.inr (p0, 0))) ∧ c ∈ L (Sum.inr (Sum.inr (p0, 1)))
          · obtain ⟨p0, c, hc0, hc1⟩ := hZ2
            by_cases hm'0 : m' = 0
            · subst hm'0
              push Not at hX3 hY3
              obtain ⟨i3, hi3⟩ := hX3 c
              obtain ⟨j3, hj3⟩ := hY3 c
              let L' : Fin 3 ⊕ Fin 3 → Finset ℕ := fun w => match w with
                | Sum.inl i => (L (Sum.inl i)).erase c
                | Sum.inr j => (L (Sum.inr (Sum.inl j))).erase c
              have hL'2 : ∀ w, 2 ≤ (L' w).card := by
                rintro (i | j)
                · have := hLcard (Sum.inl i)
                  have := Finset.pred_card_le_card_erase (s := L (Sum.inl i)) (a := c)
                  dsimp [L']; omega
                · have := hLcard (Sum.inr (Sum.inl j))
                  have := Finset.pred_card_le_card_erase (s := L (Sum.inr (Sum.inl j))) (a := c)
                  dsimp [L']; omega
              obtain ⟨f, hfL, hfP⟩ := choosable_K_three_three_223 L' hL'2
                ⟨i3, by dsimp [L']; rw [Finset.erase_eq_of_notMem hi3, hLcard]⟩
                ⟨j3, by dsimp [L']; rw [Finset.erase_eq_of_notMem hj3, hLcard]⟩
              refine ⟨fun v => match v with
                | Sum.inl i => f (Sum.inl i)
                | Sum.inr (Sum.inl j) => f (Sum.inr j)
                | Sum.inr (Sum.inr _) => c, ?_, ?_⟩
              · rintro (i | (j | ⟨p, b⟩))
                · exact (Finset.mem_erase.mp (hfL (Sum.inl i))).2
                · exact (Finset.mem_erase.mp (hfL (Sum.inr j))).2
                · fin_cases p; fin_cases p0; fin_cases b <;> assumption
              · rintro (i1 | (j1 | ⟨p1, b1⟩)) (i2 | (j2 | ⟨p2, b2⟩)) huv
                · exact absurd rfl huv
                · exact hfP (Sum.inl i1) (Sum.inr j2) (by simp [completeMultipartite])
                · exact (Finset.mem_erase.mp (hfL (Sum.inl i1))).1
                · exact hfP (Sum.inr j1) (Sum.inl i2) (by simp [completeMultipartite])
                · exact absurd rfl huv
                · exact (Finset.mem_erase.mp (hfL (Sum.inr j1))).1
                · exact Ne.symm (Finset.mem_erase.mp (hfL (Sum.inl i2))).1
                · exact Ne.symm (Finset.mem_erase.mp (hfL (Sum.inr j2))).1
                · fin_cases p1; fin_cases p2; exact absurd rfl huv
            · have hm'1 : 1 ≤ m' := by omega
              let L' : V332 m' → Finset ℕ := fun v => match v with
                | Sum.inl i => (L (Sum.inl i)).erase c
                | Sum.inr (Sum.inl j) => (L (Sum.inr (Sum.inl j))).erase c
                | Sum.inr (Sum.inr (p, b)) => (L (Sum.inr (Sum.inr (p0.succAbove p, b)))).erase c
              have hL' : ∀ v, m' + 2 ≤ (L' v).card := by
                rintro (i | (j | ⟨p, b⟩))
                · have := hLcard (Sum.inl i)
                  have := Finset.pred_card_le_card_erase (s := L (Sum.inl i)) (a := c)
                  dsimp [L']; omega
                · have := hLcard (Sum.inr (Sum.inl j))
                  have := Finset.pred_card_le_card_erase (s := L (Sum.inr (Sum.inl j))) (a := c)
                  dsimp [L']; omega
                · have := hLcard (Sum.inr (Sum.inr (p0.succAbove p, b)))
                  have := Finset.pred_card_le_card_erase (s := L (Sum.inr (Sum.inr (p0.succAbove p, b)))) (a := c)
                  dsimp [L']; omega
              obtain ⟨f, hfL, hfP⟩ := ih hm'1 L' hL'
              let toPrev : ∀ p : Fin (m' + 1), p ≠ p0 → Fin m' := fun p hp =>
                Classical.choose (Fin.exists_succAbove_eq hp)
              have htoPrev : ∀ (p : Fin (m' + 1)) (hp : p ≠ p0), p0.succAbove (toPrev p hp) = p :=
                fun p hp => Classical.choose_spec (Fin.exists_succAbove_eq hp)
              refine ⟨fun v => match v with
                | Sum.inl i => f (Sum.inl i)
                | Sum.inr (Sum.inl j) => f (Sum.inr (Sum.inl j))
                | Sum.inr (Sum.inr (p, b)) =>
                    if h : p = p0 then c
                    else f (Sum.inr (Sum.inr (toPrev p h, b))), ?_, ?_⟩
              · rintro (i | (j | ⟨p, b⟩))
                · exact (Finset.mem_erase.mp (hfL (Sum.inl i))).2
                · exact (Finset.mem_erase.mp (hfL (Sum.inr (Sum.inl j)))).2
                · dsimp only; split_ifs with hp
                  · subst hp; fin_cases b <;> assumption
                  · have hmem := (Finset.mem_erase.mp (hfL (Sum.inr (Sum.inr (toPrev p hp, b))))).2
                    rwa [htoPrev p hp] at hmem
              · rintro (i1 | (j1 | ⟨p1, b1⟩)) (i2 | (j2 | ⟨p2, b2⟩)) huv
                · exact absurd rfl huv
                · exact hfP (Sum.inl i1) (Sum.inr (Sum.inl j2)) (by simp [G332, completeMultipartite, part332])
                · dsimp only; split_ifs with hp2
                  · exact (Finset.mem_erase.mp (hfL (Sum.inl i1))).1
                  · exact hfP (Sum.inl i1) (Sum.inr (Sum.inr (toPrev p2 hp2, b2)))
                      (by simp [G332, completeMultipartite, part332])
                · exact hfP (Sum.inr (Sum.inl j1)) (Sum.inl i2) (by simp [G332, completeMultipartite, part332])
                · exact absurd rfl huv
                · dsimp only; split_ifs with hp2
                  · exact (Finset.mem_erase.mp (hfL (Sum.inr (Sum.inl j1)))).1
                  · exact hfP (Sum.inr (Sum.inl j1)) (Sum.inr (Sum.inr (toPrev p2 hp2, b2)))
                      (by simp [G332, completeMultipartite, part332])
                · dsimp only; split_ifs with hp1
                  · exact Ne.symm (Finset.mem_erase.mp (hfL (Sum.inl i2))).1
                  · exact hfP (Sum.inr (Sum.inr (toPrev p1 hp1, b1))) (Sum.inl i2)
                      (by simp [G332, completeMultipartite, part332])
                · dsimp only; split_ifs with hp1
                  · exact Ne.symm (Finset.mem_erase.mp (hfL (Sum.inr (Sum.inl j2)))).1
                  · exact hfP (Sum.inr (Sum.inr (toPrev p1 hp1, b1))) (Sum.inr (Sum.inl j2))
                      (by simp [G332, completeMultipartite, part332])
                · have hpne : p1 ≠ p2 := fun h => huv (by simp [part332, h])
                  dsimp only; by_cases hp1 : p1 = p0 <;> by_cases hp2 : p2 = p0 <;> simp only [hp1, hp2, ↓reduceDIte]
                  · exact absurd (hp1.trans hp2.symm) hpne
                  · exact Ne.symm (Finset.mem_erase.mp (hfL (Sum.inr (Sum.inr (toPrev p2 hp2, b2))))).1
                  · exact (Finset.mem_erase.mp (hfL (Sum.inr (Sum.inr (toPrev p1 hp1, b1))))).1
                  · apply hfP (Sum.inr (Sum.inr (toPrev p1 hp1, b1)))
                      (Sum.inr (Sum.inr (toPrev p2 hp2, b2)))
                    simp only [G332, completeMultipartite, part332, ne_eq, Sum.inr.injEq]
                    intro heq
                    have h1 := congrArg p0.succAbove heq
                    rw [htoPrev p1 hp1, htoPrev p2 hp2] at h1
                    exact hpne h1
          -- Main Case (Pair-Hall Miracle): No 3-common color in `X` or `Y`, no 2-common color in any `Z p`!
          · push Not at hX3 hY3 hZ2
            let LX : Fin 3 → Finset ℕ := fun i => L (Sum.inl i)
            let LY : Fin 3 → Finset ℕ := fun j => L (Sum.inr (Sum.inl j))
            let UX := (Finset.univ : Finset (Fin 3)).biUnion LX
            let UY := (Finset.univ : Finset (Fin 3)).biUnion LY
            let CX := UX.filter (fun c => 2 ≤ (Finset.univ.filter (fun i : Fin 3 => c ∈ LX i)).card)
            let CY := UY.filter (fun c => 2 ≤ (Finset.univ.filter (fun j : Fin 3 => c ∈ LY j)).card)
            have hUX_le : UX.card ≤ 2 * m' + 7 := le_trans (Finset.card_le_card (by
              intro c hc; rcases Finset.mem_biUnion.mp hc with ⟨i, _, hi⟩
              exact Finset.mem_biUnion.mpr ⟨Sum.inl i, Finset.mem_univ _, hi⟩)) hU_le
            have hUY_le : UY.card ≤ 2 * m' + 7 := le_trans (Finset.card_le_card (by
              intro c hc; rcases Finset.mem_biUnion.mp hc with ⟨j, _, hj⟩
              exact Finset.mem_biUnion.mpr ⟨Sum.inr (Sum.inl j), Finset.mem_univ _, hj⟩)) hU_le
            have hCX_ge : m' + 2 ≤ CX.card := by
              have h := card_two_common_ge LX (m' + 3) (2 * m' + 7)
                (fun i => hLcard (Sum.inl i)) (fun c h => by obtain ⟨i, hi⟩ := hX3 c; exact hi (h i)) hUX_le
              dsimp only [CX, UX]; omega
            have hCY_ge : m' + 2 ≤ CY.card := by
              have h := card_two_common_ge LY (m' + 3) (2 * m' + 7)
                (fun j => hLcard (Sum.inr (Sum.inl j))) (fun c h => by obtain ⟨j, hj⟩ := hY3 c; exact hj (h j)) hUY_le
              dsimp only [CY, UY]; omega
            -- Unique excluded vertices `x_ex` on `CX` and `y_ex` on `CY`:
            have hx_spec : ∀ c ∈ CX, ∃ ix : Fin 3, c ∉ LX ix ∧ ∀ i, i ≠ ix → c ∈ LX i := fun c hc =>
              exists_unique_missing_of_two_common LX c (Finset.mem_filter.mp hc).2
                (fun h => by obtain ⟨i, hi⟩ := hX3 c; exact hi (h i))
            have hy_spec : ∀ c ∈ CY, ∃ jy : Fin 3, c ∉ LY jy ∧ ∀ j, j ≠ jy → c ∈ LY j := fun c hc =>
              exists_unique_missing_of_two_common LY c (Finset.mem_filter.mp hc).2
                (fun h => by obtain ⟨j, hj⟩ := hY3 c; exact hj (h j))
            -- **Pair-Hall Test**: for any `c1 ∈ CX`, `c2 ∈ CY` with `c1 ≠ c2`, either `G332 (m'+1)` is
            -- `L`-colorable, OR the Pair-Hall Failure structural identities hold!
            let PairFails (c1 c2 : ℕ) (ix jy : Fin 3) : Prop :=
              c2 ∈ LX ix ∧ c1 ∈ LY jy ∧ (LX ix).erase c2 = (LY jy).erase c1 ∧
              ∀ p : Fin (m' + 1), ∃ b : Fin 2,
                L (Sum.inr (Sum.inr (p, b))) ⊆ LX ix ∪ {c1}
            by_cases hpair_win : ∃ c1 ∈ CX, ∃ c2 ∈ CY, c1 ≠ c2 ∧
                ∀ ix jy, (c1 ∉ LX ix ∧ ∀ i, i ≠ ix → c1 ∈ LX i) →
                  (c2 ∉ LY jy ∧ ∀ j, j ≠ jy → c2 ∈ LY j) → ¬ PairFails c1 c2 ix jy
            · -- Some pair `(c1, c2)` passes Hall's condition -> construct the coloring!
              obtain ⟨c1, hc1, c2, hc2, hc12, hnot_fail⟩ := hpair_win
              obtain ⟨ix, hix_not, hix_all⟩ := hx_spec c1 hc1
              obtain ⟨jy, hjy_not, hjy_all⟩ := hy_spec c2 hc2
              have hnf := hnot_fail ix jy ⟨hix_not, hix_all⟩ ⟨hjy_not, hjy_all⟩
              -- Reduced list assignment on `V' := Fin 2 ⊕ (Fin (m'+1) × Fin 2)`:
              let emb : Fin 2 ⊕ (Fin (m' + 1) × Fin 2) → V332 (m' + 1) := fun w =>
                match w with
                | Sum.inl 0 => Sum.inl ix
                | Sum.inl 1 => Sum.inr (Sum.inl jy)
                | Sum.inr p => Sum.inr (Sum.inr p)
              let L' : Fin 2 ⊕ (Fin (m' + 1) × Fin 2) → Finset ℕ := fun w =>
                (L (emb w)) \ {c1, c2}
              have hhall : ∀ S : Finset (Fin 2 ⊕ (Fin (m' + 1) × Fin 2)),
                  S.card ≤ (S.biUnion L').card := by
                intro S
                by_contra hlt
                push Not at hlt
                -- Step 1: No `p : Fin (m'+1)` can have BOTH `(p, 0) ∈ S` and `(p, 1) ∈ S`!
                have hno_both : ∀ p : Fin (m' + 1), ¬ (Sum.inr (p, 0) ∈ S ∧ Sum.inr (p, 1) ∈ S) := by
                  intro p ⟨hp0, hp1⟩
                  have hdisj : Disjoint (L (Sum.inr (Sum.inr (p, 0)))) (L (Sum.inr (Sum.inr (p, 1)))) :=
                    Finset.disjoint_left.mpr fun c hc0 hc1 => hZ2 p c hc0 hc1
                  have hcard_un : (L (Sum.inr (Sum.inr (p, 0))) ∪ L (Sum.inr (Sum.inr (p, 1)))).card =
                      2 * m' + 6 := by
                    rw [Finset.card_union_of_disjoint hdisj, hLcard, hLcard]; omega
                  have hcard_un' : 2 * m' + 4 ≤ (L' (Sum.inr (p, 0)) ∪ L' (Sum.inr (p, 1))).card := by
                    have heq : L' (Sum.inr (p, 0)) ∪ L' (Sum.inr (p, 1)) =
                        (L (Sum.inr (Sum.inr (p, 0))) ∪ L (Sum.inr (Sum.inr (p, 1)))) \ {c1, c2} := by
                      ext x; simp only [L', emb, Finset.mem_union, Finset.mem_sdiff]
                      exact ⟨fun h => h.elim (fun h0 => ⟨Or.inl h0.1, h0.2⟩) (fun h1 => ⟨Or.inr h1.1, h1.2⟩),
                        fun ⟨h01, hn⟩ => h01.elim (fun h0 => Or.inl ⟨h0, hn⟩) (fun h1 => Or.inr ⟨h1, hn⟩)⟩
                    rw [heq]
                    have h1 := Finset.card_sdiff_add_card_inter
                      (L (Sum.inr (Sum.inr (p, 0))) ∪ L (Sum.inr (Sum.inr (p, 1)))) {c1, c2}
                    have h2 : ((L (Sum.inr (Sum.inr (p, 0))) ∪ L (Sum.inr (Sum.inr (p, 1)))) ∩ {c1, c2}).card ≤
                        ({c1, c2} : Finset ℕ).card := Finset.card_le_card Finset.inter_subset_right
                    have h3 : ({c1, c2} : Finset ℕ).card ≤ 2 := Finset.card_le_two
                    omega
                  have hsub_bi : L' (Sum.inr (p, 0)) ∪ L' (Sum.inr (p, 1)) ⊆ S.biUnion L' := by
                    intro x hx
                    rcases Finset.mem_union.mp hx with h0 | h1
                    · exact Finset.mem_biUnion.mpr ⟨Sum.inr (p, 0), hp0, h0⟩
                    · exact Finset.mem_biUnion.mpr ⟨Sum.inr (p, 1), hp1, h1⟩
                  have hS_le : S.card ≤ 2 * m' + 4 := by
                    have := Finset.card_le_univ S; simp at this; omega
                  have hle := Finset.card_le_card hsub_bi
                  omega
                -- Step 2: Therefore `|S ∩ Z| ≤ m' + 1` and `|S| ≤ m' + 3`!
                let SZ := S.filter (fun w => w.isRight)
                let SX := S.filter (fun w => w.isLeft)
                have hS_split : S.card = SX.card + SZ.card := by
                  rw [← Finset.card_union_of_disjoint]
                  · congr 1; ext w; rcases w with a | b <;> simp [SX, SZ]
                  · rw [Finset.disjoint_left]; intro w hw1 hw2
                    simp only [SX, SZ, Finset.mem_filter] at hw1 hw2
                    rcases w with a | b <;> simp at hw1 hw2
                have hSZ_le : SZ.card ≤ m' + 1 := by
                  let proj : Fin 2 ⊕ (Fin (m' + 1) × Fin 2) → Fin (m' + 1) := fun w =>
                    match w with | Sum.inl _ => 0 | Sum.inr p => p.1
                  have hinj : Set.InjOn proj (SZ : Set _) := by
                    intro w1 hw1 w2 hw2 heq
                    simp only [Finset.mem_coe, SZ, Finset.mem_filter] at hw1 hw2
                    rcases w1 with a1 | ⟨p1, b1⟩
                    · simp at hw1
                    · rcases w2 with a2 | ⟨p2, b2⟩
                      · simp at hw2
                      · dsimp only [proj] at heq; subst heq
                        by_contra hne
                        have hb : b1 ≠ b2 := fun h => hne (by subst h; rfl)
                        fin_cases b1 <;> fin_cases b2
                        · exact hb rfl
                        · exact hno_both p1 ⟨hw1.1, hw2.1⟩
                        · exact hno_both p1 ⟨hw2.1, hw1.1⟩
                        · exact hb rfl
                  calc SZ.card = (SZ.image proj).card := (Finset.card_image_of_injOn hinj).symm
                    _ ≤ (Finset.univ : Finset (Fin (m' + 1))).card := Finset.card_le_univ _
                    _ = m' + 1 := by simp
                have hSX_le : SX.card ≤ 2 := by
                  have hsub : SX ⊆ {Sum.inl 0, Sum.inl 1} := by
                    intro w hw; simp only [SX, Finset.mem_filter] at hw
                    rcases w with a | b
                    · fin_cases a <;> simp
                    · simp at hw
                  exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
                have hS_le : S.card ≤ m' + 3 := by omega
                -- Step 3: Every `w ∈ V'` has `|L' w| ≥ m' + 1`, and `inl 0`, `inl 1` have `|L'| ≥ m' + 2`!
                have hL'_ge : ∀ w, m' + 1 ≤ (L' w).card := by
                  intro w
                  have h1 := Finset.card_sdiff_add_card_inter (L (emb w)) {c1, c2}
                  have h2 : (L (emb w) ∩ {c1, c2}).card ≤ ({c1, c2} : Finset ℕ).card :=
                    Finset.card_le_card Finset.inter_subset_right
                  have h3 : ({c1, c2} : Finset ℕ).card ≤ 2 := Finset.card_le_two
                  have h4 := hLcard (emb w)
                  dsimp [L']; omega
                have hL'0_eq : L' (Sum.inl 0) = (LX ix).erase c2 := by
                  ext x; simp only [L', emb, LX, Finset.mem_sdiff, Finset.mem_insert,
                    Finset.mem_singleton, Finset.mem_erase, not_or]
                  constructor
                  · rintro ⟨hx, _, h2⟩; exact ⟨h2, hx⟩
                  · rintro ⟨h2, hx⟩; exact ⟨hx, fun h => hix_not (h ▸ hx), h2⟩
                have hL'1_eq : L' (Sum.inl 1) = (LY jy).erase c1 := by
                  ext x; simp only [L', emb, LY, Finset.mem_sdiff, Finset.mem_insert,
                    Finset.mem_singleton, Finset.mem_erase, not_or]
                  constructor
                  · rintro ⟨hx, h1, _⟩; exact ⟨h1, hx⟩
                  · rintro ⟨h1, hx⟩; exact ⟨hx, h1, fun h => hjy_not (h ▸ hx)⟩
                have hL'0_ge : m' + 2 ≤ (L' (Sum.inl 0)).card := by
                  rw [hL'0_eq]
                  have := hLcard (Sum.inl ix)
                  have := Finset.pred_card_le_card_erase (s := LX ix) (a := c2)
                  dsimp [LX] at *; omega
                have hL'1_ge : m' + 2 ≤ (L' (Sum.inl 1)).card := by
                  rw [hL'1_eq]
                  have := hLcard (Sum.inr (Sum.inl jy))
                  have := Finset.pred_card_le_card_erase (s := LY jy) (a := c1)
                  dsimp [LY] at *; omega
                -- Step 4: Since `S` is nonempty (`|S| > |U| ≥ 0`), `|U| ≥ m' + 1`, so `|S| ≥ m' + 2`.
                -- Thus `SX` is nonempty, so `|U| ≥ m' + 2`, forcing `|S| = m' + 3` and `|U| = m' + 2`!
                have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
                obtain ⟨w0, hw0⟩ := hS_ne
                have hU_ge1 : m' + 1 ≤ (S.biUnion L').card :=
                  le_trans (hL'_ge w0) (Finset.card_le_card (Finset.subset_biUnion_of_mem L' hw0))
                have hSX_pos : 0 < SX.card := by omega
                obtain ⟨wx, hwx⟩ := Finset.card_pos.mp hSX_pos
                have hwxS : wx ∈ S := (Finset.mem_filter.mp hwx).1
                have hU_ge2 : m' + 2 ≤ (S.biUnion L').card := by
                  rcases wx with a | b
                  · fin_cases a
                    · exact le_trans hL'0_ge (Finset.card_le_card (Finset.subset_biUnion_of_mem L' hwxS))
                    · exact le_trans hL'1_ge (Finset.card_le_card (Finset.subset_biUnion_of_mem L' hwxS))
                  · simp [SX] at hwx
                have hS_eq : S.card = m' + 3 := by omega
                have hU_eq : (S.biUnion L').card = m' + 2 := by omega
                have hSX_eq : SX.card = 2 := by omega
                have hSZ_eq : SZ.card = m' + 1 := by omega
                -- Hence `Sum.inl 0 ∈ S` AND `Sum.inl 1 ∈ S`!
                have hSX_univ : SX = {Sum.inl 0, Sum.inl 1} := by
                  apply Finset.eq_of_subset_of_card_le
                  · intro w hw; simp only [SX, Finset.mem_filter] at hw
                    rcases w with a | b
                    · fin_cases a <;> simp
                    · simp at hw
                  · rw [Finset.card_pair (by simp), hSX_eq]
                have h0_mem : Sum.inl 0 ∈ S := by
                  have : Sum.inl 0 ∈ SX := by rw [hSX_univ]; simp
                  exact (Finset.mem_filter.mp this).1
                have h1_mem : Sum.inl 1 ∈ S := by
                  have : Sum.inl 1 ∈ SX := by rw [hSX_univ]; simp
                  exact (Finset.mem_filter.mp this).1
                -- Therefore `L' (inl 0) = S.biUnion L' = L' (inl 1)`!
                have h0_eq_U : L' (Sum.inl 0) = S.biUnion L' :=
                  Finset.eq_of_subset_of_card_le (Finset.subset_biUnion_of_mem L' h0_mem) (by omega)
                have h1_eq_U : L' (Sum.inl 1) = S.biUnion L' :=
                  Finset.eq_of_subset_of_card_le (Finset.subset_biUnion_of_mem L' h1_mem) (by omega)
                have hc2_mem : c2 ∈ LX ix := by
                  by_contra hnot
                  have hcard0 : (L' (Sum.inl 0)).card = m' + 3 := by
                    rw [hL'0_eq, Finset.erase_eq_of_notMem hnot]; exact hLcard (Sum.inl ix)
                  rw [h0_eq_U, hU_eq] at hcard0; omega
                have hc1_mem : c1 ∈ LY jy := by
                  by_contra hnot
                  have hcard1 : (L' (Sum.inl 1)).card = m' + 3 := by
                    rw [hL'1_eq, Finset.erase_eq_of_notMem hnot]; exact hLcard (Sum.inr (Sum.inl jy))
                  rw [h1_eq_U, hU_eq] at hcard1; omega
                have herase_eq : (LX ix).erase c2 = (LY jy).erase c1 := by
                  rw [← hL'0_eq, ← hL'1_eq, h0_eq_U, h1_eq_U]
                -- And every `p : Fin (m'+1)` has some `b : Fin 2` with `Sum.inr (p, b) ∈ S`!
                have hZ_cov : ∀ p : Fin (m' + 1), ∃ b : Fin 2,
                    L (Sum.inr (Sum.inr (p, b))) ⊆ LX ix ∪ {c1} := by
                  let proj : Fin 2 ⊕ (Fin (m' + 1) × Fin 2) → Fin (m' + 1) := fun w =>
                    match w with | Sum.inl _ => 0 | Sum.inr p => p.1
                  have hinj : Set.InjOn proj (SZ : Set _) := by
                    intro w1 hw1 w2 hw2 heq
                    simp only [Finset.mem_coe, SZ, Finset.mem_filter] at hw1 hw2
                    rcases w1 with a1 | ⟨p1, b1⟩
                    · simp at hw1
                    · rcases w2 with a2 | ⟨p2, b2⟩
                      · simp at hw2
                      · dsimp only [proj] at heq; subst heq
                        by_contra hne
                        have hb : b1 ≠ b2 := fun h => hne (by subst h; rfl)
                        fin_cases b1 <;> fin_cases b2
                        · exact hb rfl
                        · exact hno_both p1 ⟨hw1.1, hw2.1⟩
                        · exact hno_both p1 ⟨hw2.1, hw1.1⟩
                        · exact hb rfl
                  have himg : SZ.image proj = Finset.univ :=
                    Finset.eq_univ_of_card _ (by rw [Finset.card_image_of_injOn hinj, hSZ_eq]; simp)
                  intro p
                  have hp : p ∈ SZ.image proj := by rw [himg]; exact Finset.mem_univ p
                  rcases Finset.mem_image.mp hp with ⟨w, hw, hwp⟩
                  simp only [SZ, Finset.mem_filter] at hw
                  rcases w with a | ⟨p', b⟩
                  · simp at hw
                  · dsimp only [proj] at hwp; subst hwp
                    refine ⟨b, fun x hx => ?_⟩
                    by_cases hx1 : x = c1
                    · subst hx1; simp
                    · by_cases hx2 : x = c2
                      · subst hx2; exact Finset.mem_union_left _ hc2_mem
                      · have hxU : x ∈ S.biUnion L' :=
                          Finset.mem_biUnion.mpr ⟨Sum.inr (p', b), hw.1,
                            Finset.mem_sdiff.mpr ⟨hx, by simp [hx1, hx2]⟩⟩
                        rw [← h0_eq_U, hL'0_eq] at hxU
                        exact Finset.mem_union_left _ (Finset.mem_erase.mp hxU).2
                exact hnf ⟨hc2_mem, hc1_mem, herase_eq, hZ_cov⟩
              -- Hall holds -> get SDR `f'` on `V'` and assemble proper coloring of `G332 (m' + 1)`!
              obtain ⟨f', hf'_inj, hf'_L⟩ := exists_sdr_of_hall L' hhall
              refine ⟨fun v => match v with
                | Sum.inl i => if i = ix then f' (Sum.inl 0) else c1
                | Sum.inr (Sum.inl j) => if j = jy then f' (Sum.inl 1) else c2
                | Sum.inr (Sum.inr p) => f' (Sum.inr p), ?_, ?_⟩
              · rintro (i | (j | p))
                · dsimp only; split_ifs with hi
                  · subst hi; exact (Finset.mem_sdiff.mp (hf'_L (Sum.inl 0))).1
                  · exact hix_all i hi
                · dsimp only; split_ifs with hj
                  · subst hj; exact (Finset.mem_sdiff.mp (hf'_L (Sum.inl 1))).1
                  · exact hjy_all j hj
                · exact (Finset.mem_sdiff.mp (hf'_L (Sum.inr p))).1
              · have hf'_ne1 : ∀ w, f' w ≠ c1 := fun w h =>
                  (Finset.mem_sdiff.mp (hf'_L w)).2 (by simp [h])
                have hf'_ne2 : ∀ w, f' w ≠ c2 := fun w h =>
                  (Finset.mem_sdiff.mp (hf'_L w)).2 (by simp [h])
                rintro (i1 | (j1 | p1)) (i2 | (j2 | p2)) huv
                · exact absurd rfl huv
                · dsimp only; split_ifs
                  · exact fun h => absurd (hf'_inj h) (by simp)
                  · exact hf'_ne2 (Sum.inl 0)
                  · exact Ne.symm (hf'_ne1 (Sum.inl 1))
                  · exact hc12
                · dsimp only; split_ifs
                  · exact fun h => absurd (hf'_inj h) (by simp)
                  · exact Ne.symm (hf'_ne1 (Sum.inr p2))
                · dsimp only; split_ifs
                  · exact fun h => absurd (hf'_inj h) (by simp)
                  · exact hf'_ne1 (Sum.inl 1)
                  · exact Ne.symm (hf'_ne2 (Sum.inl 0))
                  · exact hc12.symm
                · exact absurd rfl huv
                · dsimp only; split_ifs
                  · exact fun h => absurd (hf'_inj h) (by simp)
                  · exact Ne.symm (hf'_ne2 (Sum.inr p2))
                · dsimp only; split_ifs
                  · exact fun h => absurd (hf'_inj h) (by simp)
                  · exact hf'_ne1 (Sum.inr p1)
                · dsimp only; split_ifs
                  · exact fun h => absurd (hf'_inj h) (by simp)
                  · exact hf'_ne2 (Sum.inr p1)
                · have hpne : p1 ≠ p2 := fun h => huv (by simp [part332, h])
                  exact fun h => hpne (Sum.inr.inj (hf'_inj h))
            · -- EVERY pair `(c1, c2) ∈ CX × CY` with `c1 ≠ c2` fails!
              push Not at hpair_win
              -- Extract clean functions `x_ex` on `CX` and `y_ex` on `CY`:
              have hfail_all : ∀ c1 ∈ CX, ∀ c2 ∈ CY, c1 ≠ c2 →
                  ∀ ix jy, (c1 ∉ LX ix ∧ ∀ i, i ≠ ix → c1 ∈ LX i) →
                    (c2 ∉ LY jy ∧ ∀ j, j ≠ jy → c2 ∈ LY j) → PairFails c1 c2 ix jy := by
                intro c1 hc1 c2 hc2 hne ix jy hix hjy
                obtain ⟨ix', jy', hix', hjy', hf⟩ := hpair_win c1 hc1 c2 hc2 hne
                have heq_x : ix = ix' := by
                  by_contra h; exact hix'.1 (hix.2 ix' (Ne.symm h))
                have heq_y : jy = jy' := by
                  by_contra h; exact hjy'.1 (hjy.2 jy' (Ne.symm h))
                subst heq_x; subst heq_y; exact hf
              -- Key claim 1: For every `c1 ∈ CX`, `|CY.erase c1| ≤ 2`!
              have hCY_erase_le2 : ∀ c1 ∈ CX, (CY.erase c1).card ≤ 2 := by
                intro c1 hc1
                obtain ⟨ix, hix_not, hix_all⟩ := hx_spec c1 hc1
                let y_of : ℕ → Fin 3 := fun c2 =>
                  if h : c2 ∈ CY then Classical.choose (hy_spec c2 h) else 0
                have hinj : Set.InjOn y_of ((CY.erase c1) : Set ℕ) := by
                  intro c2 hc2 c2' hc2' heq
                  simp only [Finset.mem_coe, Finset.mem_erase] at hc2 hc2'
                  dsimp only [y_of] at heq
                  rw [dif_pos hc2.2, dif_pos hc2'.2] at heq
                  have h1 := hfail_all c1 hc1 c2 hc2.2 hc2.1.symm ix _ ⟨hix_not, hix_all⟩
                    (Classical.choose_spec (hy_spec c2 hc2.2))
                  have h2 := hfail_all c1 hc1 c2' hc2'.2 hc2'.1.symm ix _ ⟨hix_not, hix_all⟩
                    (Classical.choose_spec (hy_spec c2' hc2'.2))
                  have herase : (LX ix).erase c2 = (LX ix).erase c2' := by
                    rw [h1.2.2.1, heq, ← h2.2.2.1]
                  exact eq_of_erase_eq h1.1 h2.1 herase
                -- Moreover `y_of` maps `CY.erase c1` into `{j : Fin 3 | c1 ∈ LY j}`, which has size `≤ 2`!
                have himg_sub : (CY.erase c1).image y_of ⊆ Finset.univ.filter (fun j : Fin 3 => c1 ∈ LY j) := by
                  intro j hj
                  rcases Finset.mem_image.mp hj with ⟨c2, hc2, rfl⟩
                  rw [Finset.mem_erase] at hc2
                  have h1 := hfail_all c1 hc1 c2 hc2.2 hc2.1.symm ix _ ⟨hix_not, hix_all⟩
                    (Classical.choose_spec (hy_spec c2 hc2.2))
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, y_of, dif_pos hc2.2]
                  exact h1.2.1
                have hfilt_le2 : (Finset.univ.filter (fun j : Fin 3 => c1 ∈ LY j)).card ≤ 2 := by
                  obtain ⟨j0, hj0⟩ := hY3 c1
                  have hsub : Finset.univ.filter (fun j : Fin 3 => c1 ∈ LY j) ⊆ Finset.univ.erase j0 := by
                    intro j hj; rw [Finset.mem_filter] at hj
                    exact Finset.mem_erase.mpr ⟨fun h => hj0 (h ▸ hj.2), Finset.mem_univ _⟩
                  exact le_trans (Finset.card_le_card hsub) (by simp)
                calc (CY.erase c1).card = ((CY.erase c1).image y_of).card :=
                      (Finset.card_image_of_injOn hinj).symm
                  _ ≤ (Finset.univ.filter (fun j : Fin 3 => c1 ∈ LY j)).card :=
                      Finset.card_le_card himg_sub
                  _ ≤ 2 := hfilt_le2
              -- Case 1: `3 ≤ CY.card` -> contradiction via 3-common color in `Y`!
              by_cases hCY3 : 3 ≤ CY.card
              · exfalso
                -- Then `CY.card = 3` and `CX ⊆ CY`!
                have hCX_sub_CY : CX ⊆ CY := by
                  intro c1 hc1
                  by_contra hnot
                  have h1 := hCY_erase_le2 c1 hc1
                  rw [Finset.erase_eq_of_notMem hnot] at h1; omega
                have hCY_eq3 : CY.card = 3 := by
                  obtain ⟨c1, hc1⟩ := Finset.card_pos.mp (by omega : 0 < CX.card)
                  have h1 := hCY_erase_le2 c1 hc1
                  rw [Finset.card_erase_of_mem (hCX_sub_CY hc1)] at h1; omega
                -- Pick `a ≠ b` in `CX` (since `|CX| ≥ m' + 2 ≥ 2`) and third element `c ∈ CY`:
                obtain ⟨a, haX, b, hbX, hab⟩ := (Finset.one_lt_card (s := CX)).mp (by omega)
                obtain ⟨c, hcY, hca, hcb⟩ := exists_third_of_card_three hCY_eq3
                  (hCX_sub_CY haX) (hCX_sub_CY hbX) hab
                obtain ⟨ixa, hixa_not, hixa_all⟩ := hx_spec a haX
                obtain ⟨ixb, hixb_not, hixb_all⟩ := hx_spec b hbX
                obtain ⟨jya, hjya_not, hjya_all⟩ := hy_spec a (hCX_sub_CY haX)
                obtain ⟨jyb, hjyb_not, hjyb_all⟩ := hy_spec b (hCX_sub_CY hbX)
                obtain ⟨jyc, hjyc_not, hjyc_all⟩ := hy_spec c hcY
                have h_ab := hfail_all a haX b (hCX_sub_CY hbX) hab ixa jyb ⟨hixa_not, hixa_all⟩ ⟨hjyb_not, hjyb_all⟩
                have h_ac := hfail_all a haX c hcY hca.symm ixa jyc ⟨hixa_not, hixa_all⟩ ⟨hjyc_not, hjyc_all⟩
                have h_ba := hfail_all b hbX a (hCX_sub_CY haX) hab.symm ixb jya ⟨hixb_not, hixb_all⟩ ⟨hjya_not, hjya_all⟩
                have h_bc := hfail_all b hbX c hcY hcb.symm ixb jyc ⟨hixb_not, hixb_all⟩ ⟨hjyc_not, hjyc_all⟩
                -- `jya, jyb, jyc` are pairwise distinct!
                have hjab : jya ≠ jyb := fun h => hjya_not (h ▸ h_ab.2.1)
                have hjac : jya ≠ jyc := fun h => hjya_not (h ▸ h_ac.2.1)
                have hjbc : jyb ≠ jyc := fun h => by
                  have : (LX ixa).erase b = (LX ixa).erase c := by rw [h_ab.2.2.1, h, ← h_ac.2.2.1]
                  exact hcb (eq_of_erase_eq h_ab.1 h_ac.1 this).symm
                -- Pick `d ∈ LX ixa \ {b, c}` (nonempty since `|LX ixa| = m' + 3 ≥ 3 > 2`)!
                have hd_ne : (LX ixa \ {b, c}).Nonempty := by
                  rw [← Finset.card_pos]
                  have h1 := Finset.card_sdiff_add_card_inter (LX ixa) {b, c}
                  have h2 : (LX ixa ∩ {b, c}).card ≤ ({b, c} : Finset ℕ).card :=
                    Finset.card_le_card Finset.inter_subset_right
                  have h3 : ({b, c} : Finset ℕ).card ≤ 2 := Finset.card_le_two
                  have h4 := hLcard (Sum.inl ixa)
                  dsimp [LX] at *; omega
                obtain ⟨d, hd⟩ := hd_ne
                rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hd
                have hda : d ≠ a := fun h => hixa_not (h ▸ hd.1)
                have hd_jyb : d ∈ LY jyb := by
                  have : d ∈ (LX ixa).erase b := Finset.mem_erase.mpr ⟨hd.2.1, hd.1⟩
                  rw [h_ab.2.2.1] at this; exact (Finset.mem_erase.mp this).2
                have hd_jyc : d ∈ LY jyc := by
                  have : d ∈ (LX ixa).erase c := Finset.mem_erase.mpr ⟨hd.2.2, hd.1⟩
                  rw [h_ac.2.2.1] at this; exact (Finset.mem_erase.mp this).2
                have hd_ixb : d ∈ LX ixb := by
                  have : d ∈ (LY jyc).erase b := Finset.mem_erase.mpr ⟨hd.2.1, hd_jyc⟩
                  rw [← h_bc.2.2.1] at this; exact (Finset.mem_erase.mp this).2
                have hd_jya : d ∈ LY jya := by
                  have : d ∈ (LX ixb).erase a := Finset.mem_erase.mpr ⟨hda, hd_ixb⟩
                  rw [h_ba.2.2.1] at this; exact (Finset.mem_erase.mp this).2
                -- Now `d` is in ALL THREE `LY jya, LY jyb, LY jyc` -> 3-common in `Y`, contradiction!
                obtain ⟨j0, hj0⟩ := hY3 d
                rcases fin3_mem_triple hjab hjac hjbc j0 with rfl | rfl | rfl
                · exact hj0 hd_jya
                · exact hj0 hd_jyb
                · exact hj0 hd_jyc
              -- Case 2: `CY.card = 2` -> forces `m' = 0` (`k = 3`), `CX = CY = {a, b}`, explicit 8-vertex coloring!
              · have hCY_eq2 : CY.card = 2 := by omega
                have hm'0 : m' = 0 := by omega
                subst hm'0
                -- First show `CX ⊆ CY`: if `a ∈ CX \ CY`, then `a` is in `LY (y_ex b) ∩ LY (y_ex c)` -> `a ∈ CY`!
                have hCX_sub_CY : CX ⊆ CY := by
                  intro a haX
                  by_contra haY
                  obtain ⟨b, hbY, c, hcY, hbc⟩ := (Finset.one_lt_card (s := CY)).mp (by omega)
                  have hab : a ≠ b := fun h => haY (h ▸ hbY)
                  have hac : a ≠ c := fun h => haY (h ▸ hcY)
                  obtain ⟨ixa, hixa_not, hixa_all⟩ := hx_spec a haX
                  obtain ⟨jyb, hjyb_not, hjyb_all⟩ := hy_spec b hbY
                  obtain ⟨jyc, hjyc_not, hjyc_all⟩ := hy_spec c hcY
                  have h_ab := hfail_all a haX b hbY hab ixa jyb ⟨hixa_not, hixa_all⟩ ⟨hjyb_not, hjyb_all⟩
                  have h_ac := hfail_all a haX c hcY hac ixa jyc ⟨hixa_not, hixa_all⟩ ⟨hjyc_not, hjyc_all⟩
                  have hjbc : jyb ≠ jyc := fun h => by
                    have : (LX ixa).erase b = (LX ixa).erase c := by rw [h_ab.2.2.1, h, ← h_ac.2.2.1]
                    exact hbc (eq_of_erase_eq h_ab.1 h_ac.1 this)
                  have ha_in_UY : a ∈ UY := Finset.mem_biUnion.mpr ⟨jyb, Finset.mem_univ _, h_ab.2.1⟩
                  have ha_mult : 2 ≤ (Finset.univ.filter (fun j : Fin 3 => a ∈ LY j)).card := by
                    have hsub : ({jyb, jyc} : Finset (Fin 3)) ⊆ Finset.univ.filter (fun j : Fin 3 => a ∈ LY j) := by
                      intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
                      rcases hj with rfl | rfl
                      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_ab.2.1⟩
                      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_ac.2.1⟩
                    have hle := Finset.card_le_card hsub
                    rw [Finset.card_pair hjbc] at hle; exact hle
                  exact haY (Finset.mem_filter.mpr ⟨ha_in_UY, ha_mult⟩)
                have hCX_eq_CY : CX = CY := Finset.eq_of_subset_of_card_le hCX_sub_CY (by omega)
                obtain ⟨a, haY, b, hbY, hab⟩ := (Finset.one_lt_card (s := CY)).mp (by omega)
                have hCY_pair : CY = {a, b} := Finset.eq_of_subset_of_card_le (by
                  intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton]
                  by_contra hnot; push Not at hnot

                  have : ({a, b, x} : Finset ℕ) ⊆ CY := by
                    intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
                    rcases hy with rfl | rfl | rfl <;> assumption
                  have h3 := Finset.card_le_card this
                  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] at h3
                  · omega
                  · simp [hnot.2.symm]
                  · simp [hab, hnot.1.symm]) (by rw [Finset.card_pair hab, hCY_eq2])
                have hCX_pair : CX = {a, b} := hCX_eq_CY.trans hCY_pair
                have haX : a ∈ CX := by rw [hCX_pair]; simp
                have hbX : b ∈ CX := by rw [hCX_pair]; simp
                obtain ⟨ixa, hixa_not, hixa_all⟩ := hx_spec a haX
                obtain ⟨ixb, hixb_not, hixb_all⟩ := hx_spec b hbX
                obtain ⟨jya, hjya_not, hjya_all⟩ := hy_spec a haY
                obtain ⟨jyb, hjyb_not, hjyb_all⟩ := hy_spec b hbY
                have h_ab := hfail_all a haX b hbY hab ixa jyb ⟨hixa_not, hixa_all⟩ ⟨hjyb_not, hjyb_all⟩
                have h_ba := hfail_all b hbX a haY hab.symm ixb jya ⟨hixb_not, hixb_all⟩ ⟨hjya_not, hjya_all⟩
                have hix_ne : ixa ≠ ixb := fun h => hixa_not (h ▸ h_ba.1)
                have hjy_ne : jya ≠ jyb := fun h => hjya_not (h ▸ h_ab.2.1)
                obtain ⟨ix3, hix3a, hix3b⟩ := fin3_exists_third hix_ne
                obtain ⟨jy3, hjy3a, hjy3b⟩ := fin3_exists_third hjy_ne
                -- Extract `f ∈ LX ix3 \ {a, b}`:
                have ha_ix3 : a ∈ LX ix3 := hixa_all ix3 hix3a
                have hb_ix3 : b ∈ LX ix3 := hixb_all ix3 hix3b
                obtain ⟨f, hf_ix3, hfa, hfb⟩ := exists_third_of_card_three
                  (hLcard (Sum.inl ix3)) ha_ix3 hb_ix3 hab
                -- Extract `D = (LX ixa).erase b` (size 2) and `E = (LX ixb).erase a` (size 2):
                let D := (LX ixa).erase b
                let E := (LX ixb).erase a
                have hD_card : D.card = 2 := by
                  dsimp only [D]; rw [Finset.card_erase_of_mem h_ab.1, hLcard]
                have hE_card : E.card = 2 := by
                  dsimp only [E]; rw [Finset.card_erase_of_mem h_ba.1, hLcard]
                -- From `h_ab.2.2.2 0` and `h_ba.2.2.2 0`, pick `b1, b2 : Fin 2` for `Z (0, b1)` and `Z (0, b2)`:
                obtain ⟨b1, hb1_sub⟩ := h_ab.2.2.2 0
                obtain ⟨b2, hb2_sub⟩ := h_ba.2.2.2 0
                -- `D` and `E` are disjoint from `{a, b, f}` and from each other!
                have hD_no_a : a ∉ D := fun h => hixa_not (Finset.mem_erase.mp h).2
                have hD_no_b : b ∉ D := fun h => (Finset.mem_erase.mp h).1 rfl
                have hE_no_a : a ∉ E := fun h => (Finset.mem_erase.mp h).1 rfl
                have hE_no_b : b ∉ E := fun h => hixb_not (Finset.mem_erase.mp h).2
                have hDE_disj : ∀ x, x ∈ D → x ∉ E := by
                  intro x hxD hxE
                  have hx_in_UX : x ∈ UX := Finset.mem_biUnion.mpr ⟨ixa, Finset.mem_univ _, (Finset.mem_erase.mp hxD).2⟩
                  have hx_mult : 2 ≤ (Finset.univ.filter (fun i : Fin 3 => x ∈ LX i)).card := by
                    have hsub : ({ixa, ixb} : Finset (Fin 3)) ⊆ Finset.univ.filter (fun i : Fin 3 => x ∈ LX i) := by
                      intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
                      rcases hi with rfl | rfl
                      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_erase.mp hxD).2⟩
                      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_erase.mp hxE).2⟩
                    have hle := Finset.card_le_card hsub; rw [Finset.card_pair hix_ne] at hle; exact hle
                  have hxCX : x ∈ CX := Finset.mem_filter.mpr ⟨hx_in_UX, hx_mult⟩
                  rw [hCX_pair] at hxCX; simp only [Finset.mem_insert, Finset.mem_singleton] at hxCX
                  rcases hxCX with rfl | rfl
                  · exact hD_no_a hxD
                  · exact hD_no_b hxD
                have hf_no_D : f ∉ D := by
                  intro hfD
                  have hf_in_UX : f ∈ UX := Finset.mem_biUnion.mpr ⟨ix3, Finset.mem_univ _, hf_ix3⟩
                  have hf_mult : 2 ≤ (Finset.univ.filter (fun i : Fin 3 => f ∈ LX i)).card := by
                    have hsub : ({ixa, ix3} : Finset (Fin 3)) ⊆ Finset.univ.filter (fun i : Fin 3 => f ∈ LX i) := by
                      intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
                      rcases hi with rfl | rfl
                      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_erase.mp hfD).2⟩
                      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_ix3⟩
                    have hle := Finset.card_le_card hsub; rw [Finset.card_pair hix3a.symm] at hle; exact hle
                  have hfCX : f ∈ CX := Finset.mem_filter.mpr ⟨hf_in_UX, hf_mult⟩
                  rw [hCX_pair] at hfCX; simp only [Finset.mem_insert, Finset.mem_singleton] at hfCX
                  rcases hfCX with rfl | rfl <;> contradiction
                have hf_no_E : f ∉ E := by
                  intro hfE
                  have hf_in_UX : f ∈ UX := Finset.mem_biUnion.mpr ⟨ix3, Finset.mem_univ _, hf_ix3⟩
                  have hf_mult : 2 ≤ (Finset.univ.filter (fun i : Fin 3 => f ∈ LX i)).card := by
                    have hsub : ({ixb, ix3} : Finset (Fin 3)) ⊆ Finset.univ.filter (fun i : Fin 3 => f ∈ LX i) := by
                      intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
                      rcases hi with rfl | rfl
                      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_erase.mp hfE).2⟩
                      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_ix3⟩
                    have hle := Finset.card_le_card hsub; rw [Finset.card_pair hix3b.symm] at hle; exact hle
                  have hfCX : f ∈ CX := Finset.mem_filter.mpr ⟨hf_in_UX, hf_mult⟩
                  rw [hCX_pair] at hfCX; simp only [Finset.mem_insert, Finset.mem_singleton] at hfCX
                  rcases hfCX with rfl | rfl <;> contradiction
                -- `b1 ≠ b2`:
                have hb12 : b1 ≠ b2 := by
                  rintro rfl
                  have hsub : L (Sum.inr (Sum.inr (0, b1))) ⊆ {a, b} := by
                    intro x hx
                    have h1 := hb1_sub hx; have h2 := hb2_sub hx
                    simp only [Finset.mem_union, Finset.mem_singleton] at h1 h2
                    simp only [Finset.mem_insert, Finset.mem_singleton]
                    by_cases hxa : x = a
                    · left; exact hxa
                    · by_cases hxb : x = b
                      · right; exact hxb
                      · exfalso
                        have hxD : x ∈ D := Finset.mem_erase.mpr ⟨hxb, h1.resolve_right hxa⟩
                        have hxE : x ∈ E := Finset.mem_erase.mpr ⟨hxa, h2.resolve_right hxb⟩
                        exact hDE_disj x hxD hxE
                  have hle := Finset.card_le_card hsub
                  have h2 : ({a, b} : Finset ℕ).card ≤ 2 := Finset.card_le_two
                  rw [hLcard] at hle; omega
                -- Pick `d2 ∈ L(Z(0, b1)) ∩ D` and `d1 ∈ D \ {d2}`:
                have hd2_ex : ∃ d2 ∈ L (Sum.inr (Sum.inr (0, b1))), d2 ∈ D := by
                  have hne : (L (Sum.inr (Sum.inr (0, b1))) \ {a, b}).Nonempty := by
                    rw [← Finset.card_pos]
                    have h1 := Finset.card_sdiff_add_card_inter (L (Sum.inr (Sum.inr (0, b1)))) {a, b}
                    have h2 : (L (Sum.inr (Sum.inr (0, b1))) ∩ {a, b}).card ≤ ({a, b} : Finset ℕ).card :=
                      Finset.card_le_card Finset.inter_subset_right
                    have h3 : ({a, b} : Finset ℕ).card ≤ 2 := Finset.card_le_two
                    rw [hLcard] at h1; omega
                  obtain ⟨d2, hd2⟩ := hne
                  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hd2
                  have hsub1 := hb1_sub hd2.1
                  simp only [Finset.mem_union, Finset.mem_singleton] at hsub1
                  exact ⟨d2, hd2.1, Finset.mem_erase.mpr ⟨hd2.2.2, hsub1.resolve_right hd2.2.1⟩⟩
                obtain ⟨d2, hd2_Z, hd2_D⟩ := hd2_ex
                obtain ⟨d1, hd1_D, hd12⟩ := exists_other_of_card_two hD_card hd2_D
                -- Pick `e2 ∈ L(Z(0, b2)) ∩ E` and `e1 ∈ E \ {e2}`:
                have he2_ex : ∃ e2 ∈ L (Sum.inr (Sum.inr (0, b2))), e2 ∈ E := by
                  have hne : (L (Sum.inr (Sum.inr (0, b2))) \ {a, b}).Nonempty := by
                    rw [← Finset.card_pos]
                    have h1 := Finset.card_sdiff_add_card_inter (L (Sum.inr (Sum.inr (0, b2)))) {a, b}
                    have h2 : (L (Sum.inr (Sum.inr (0, b2))) ∩ {a, b}).card ≤ ({a, b} : Finset ℕ).card :=
                      Finset.card_le_card Finset.inter_subset_right
                    have h3 : ({a, b} : Finset ℕ).card ≤ 2 := Finset.card_le_two
                    rw [hLcard] at h1; omega
                  obtain ⟨e2, he2⟩ := hne
                  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at he2
                  have hsub2 := hb2_sub he2.1
                  simp only [Finset.mem_union, Finset.mem_singleton] at hsub2
                  exact ⟨e2, he2.1, Finset.mem_erase.mpr ⟨he2.2.1, hsub2.resolve_right he2.2.2⟩⟩
                obtain ⟨e2, he2_Z, he2_E⟩ := he2_ex
                obtain ⟨e1, he1_E, he12⟩ := exists_other_of_card_two hE_card he2_E
                -- Explicit 8-vertex coloring!
                -- `X`: `ixa ↦ d1`, `ixb ↦ e1`, `ix3 ↦ f`
                -- `Y`: `jya ↦ b`, `jyb ↦ a`, `jy3 ↦ a`
                -- `Z`: `(0, b1) ↦ d2`, `(0, b2) ↦ e2`
                refine ⟨fun v => match v with
                  | Sum.inl i => if i = ixa then d1 else if i = ixb then e1 else f
                  | Sum.inr (Sum.inl j) => if j = jya then b else a
                  | Sum.inr (Sum.inr (_, bt)) => if bt = b1 then d2 else e2, ?_, ?_⟩
                · rintro (i | (j | ⟨p, bt⟩))
                  · dsimp only; split_ifs with hi1 hi2
                    · subst hi1; exact (Finset.mem_erase.mp hd1_D).2
                    · subst hi2; exact (Finset.mem_erase.mp he1_E).2
                    · have hi3 : i = ix3 := by
                        rcases fin3_mem_triple hix_ne hix3a.symm hix3b.symm i with rfl | rfl | rfl
                        · exact absurd rfl hi1
                        · exact absurd rfl hi2
                        · rfl
                      subst hi3; exact hf_ix3
                  · dsimp only; split_ifs with hj1
                    · rw [hj1]; exact hjyb_all jya hjy_ne
                    · exact hjya_all j hj1
                  · fin_cases p; dsimp only; split_ifs with hbt
                    · subst hbt; exact hd2_Z
                    · have hbt2 : bt = b2 := Fin.ext (by omega)
                      subst hbt2; exact he2_Z
                · -- Distinctness of `{d1, e1, f}`, `{a, b}`, `{d2, e2}`:
                  have hd1_ne_a : d1 ≠ a := fun h => hD_no_a (h ▸ hd1_D)
                  have hd1_ne_b : d1 ≠ b := fun h => hD_no_b (h ▸ hd1_D)
                  have he1_ne_a : e1 ≠ a := fun h => hE_no_a (h ▸ he1_E)
                  have he1_ne_b : e1 ≠ b := fun h => hE_no_b (h ▸ he1_E)
                  have hd2_ne_a : d2 ≠ a := fun h => hD_no_a (h ▸ hd2_D)
                  have hd2_ne_b : d2 ≠ b := fun h => hD_no_b (h ▸ hd2_D)
                  have he2_ne_a : e2 ≠ a := fun h => hE_no_a (h ▸ he2_E)
                  have he2_ne_b : e2 ≠ b := fun h => hE_no_b (h ▸ he2_E)
                  have hd1_ne_e2 : d1 ≠ e2 := fun h => hDE_disj d1 hd1_D (h ▸ he2_E)
                  have he1_ne_d2 : e1 ≠ d2 := fun h => hDE_disj d2 hd2_D (h ▸ he1_E)
                  have hf_ne_d2 : f ≠ d2 := fun h => hf_no_D (h ▸ hd2_D)
                  have hf_ne_e2 : f ≠ e2 := fun h => hf_no_E (h ▸ he2_E)
                  rintro (i1 | (j1 | ⟨p1, bt1⟩)) (i2 | (j2 | ⟨p2, bt2⟩)) huv
                  · exact absurd rfl huv
                  · dsimp only; split_ifs <;> assumption
                  · dsimp only; split_ifs <;> assumption
                  · dsimp only; split_ifs <;> exact Ne.symm (by assumption)
                  · exact absurd rfl huv
                  · dsimp only; split_ifs <;> exact Ne.symm (by assumption)
                  · dsimp only; split_ifs <;> exact Ne.symm (by assumption)
                  · dsimp only; split_ifs <;> assumption
                  · fin_cases p1; fin_cases p2; exact absurd rfl huv

    · -- Part A: Every proper induced subgraph `S ⊂ Finset.univ` is `L`-colorable!
      intro S _hS_ne hS_ssub _hS_lt
      have hne_compl : (Finset.univ \ S).Nonempty := by
        rw [Finset.sdiff_nonempty]; intro h; exact hS_ssub.2 h
      obtain ⟨v_miss, hv_miss⟩ := hne_compl
      rw [Finset.mem_sdiff] at hv_miss
      have hv_notS : v_miss ∉ S := hv_miss.2
      -- Helper to finish from any coloring of `V332 (m'+1) \ {v_miss}`:
      rcases v_miss with i0 | (j0 | ⟨p0, b0⟩)
      · -- Case A1: Missing `X i0` -> remaining vertices embed in `K_{3, 2*(m'+2)}`!
        obtain ⟨i1, i2, hi12, hi01, hi02⟩ : ∃ i1 i2 : Fin 3, i1 ≠ i2 ∧ i0 ≠ i1 ∧ i0 ≠ i2 := by
          fin_cases i0
          · exact ⟨1, 2, by decide, by decide, by decide⟩
          · exact ⟨0, 2, by decide, by decide, by decide⟩
          · exact ⟨0, 1, by decide, by decide, by decide⟩
        -- Map `Fin 3 ⊕ (Fin (m'+2) × Fin 2) → V332 (m'+1)`:
        -- `inl j ↦ Y j`, `inr (0, 0) ↦ X i1`, `inr (0, 1) ↦ X i2`, `inr (p.succ, b) ↦ Z (p, b)`
        let emb : Fin 3 ⊕ (Fin (m' + 2) × Fin 2) → V332 (m' + 1) := fun w =>
          match w with
          | Sum.inl j => Sum.inr (Sum.inl j)
          | Sum.inr (q, b) =>
              Fin.cases (Sum.inl (if b = 0 then i1 else i2))
                (fun p => Sum.inr (Sum.inr (p, b))) q
        obtain ⟨f, hfL, hfP⟩ := choosable_K_three_two_star (m' + 2) (by omega)
          (L ∘ emb) (fun w => by simp [hLcard])
        -- Pull back `f` to `S`:
        let g : {v // v ∈ S} → ℕ := fun ⟨v, hv⟩ =>
          match v with
          | Sum.inl i => if i = i1 then f (Sum.inr (0, 0)) else f (Sum.inr (0, 1))
          | Sum.inr (Sum.inl j) => f (Sum.inl j)
          | Sum.inr (Sum.inr (p, b)) => f (Sum.inr (p.succ, b))
        refine ⟨g, ?_, ?_⟩
        · rintro ⟨v, hv⟩
          rcases v with i | (j | ⟨p, b⟩)
          · dsimp only [g]
            split_ifs with h1
            · subst h1; simpa [emb] using hfL (Sum.inr (0, 0))
            · have hi2 : i = i2 := by
                rcases fin3_mem_triple hi12 hi01.symm hi02.symm i with rfl | rfl | rfl
                · exact absurd rfl h1
                · rfl
                · exact absurd hv hv_notS
              subst hi2; simpa [emb] using hfL (Sum.inr (0, 1))
          · simpa [g, emb] using hfL (Sum.inl j)
          · simpa [g, emb] using hfL (Sum.inr (p.succ, b))
        · rintro ⟨u, hu⟩ ⟨v, hv⟩ huv
          rcases u with i1' | (j1 | ⟨p1, b1⟩) <;> rcases v with i2' | (j2 | ⟨p2, b2⟩)
          · exact absurd rfl huv
          · dsimp only [g]; split_ifs
            · exact hfP (Sum.inr (0, 0)) (Sum.inl j2) (by simp [completeMultipartite])
            · exact hfP (Sum.inr (0, 1)) (Sum.inl j2) (by simp [completeMultipartite])
          · dsimp only [g]; split_ifs
            · exact hfP (Sum.inr (0, 0)) (Sum.inr (p2.succ, b2))
                (by simp [completeMultipartite, Ne.symm (Fin.succ_ne_zero _)])
            · exact hfP (Sum.inr (0, 1)) (Sum.inr (p2.succ, b2))
                (by simp [completeMultipartite, Ne.symm (Fin.succ_ne_zero _)])
          · dsimp only [g]; split_ifs
            · exact hfP (Sum.inl j1) (Sum.inr (0, 0)) (by simp [completeMultipartite])
            · exact hfP (Sum.inl j1) (Sum.inr (0, 1)) (by simp [completeMultipartite])
          · exact absurd rfl huv
          · exact hfP (Sum.inl j1) (Sum.inr (p2.succ, b2)) (by simp [completeMultipartite])
          · dsimp only [g]; split_ifs
            · exact hfP (Sum.inr (p1.succ, b1)) (Sum.inr (0, 0))
                (by simp [completeMultipartite])
            · exact hfP (Sum.inr (p1.succ, b1)) (Sum.inr (0, 1))
                (by simp [completeMultipartite])
          · exact hfP (Sum.inr (p1.succ, b1)) (Sum.inl j2) (by simp [completeMultipartite])
          · have hpne : p1 ≠ p2 := fun h => huv (by simp [part332, h])
            exact hfP (Sum.inr (p1.succ, b1)) (Sum.inr (p2.succ, b2))
              (by simp [completeMultipartite, hpne])
      · -- Case A2: Missing `Y j0` -> symmetric, embed in `K_{3, 2*(m'+2)}`!
        obtain ⟨j1, j2, hj12, hj01, hj02⟩ : ∃ j1 j2 : Fin 3, j1 ≠ j2 ∧ j0 ≠ j1 ∧ j0 ≠ j2 := by
          fin_cases j0
          · exact ⟨1, 2, by decide, by decide, by decide⟩
          · exact ⟨0, 2, by decide, by decide, by decide⟩
          · exact ⟨0, 1, by decide, by decide, by decide⟩
        let emb : Fin 3 ⊕ (Fin (m' + 2) × Fin 2) → V332 (m' + 1) := fun w =>
          match w with
          | Sum.inl i => Sum.inl i
          | Sum.inr (q, b) =>
              Fin.cases (Sum.inr (Sum.inl (if b = 0 then j1 else j2)))
                (fun p => Sum.inr (Sum.inr (p, b))) q
        obtain ⟨f, hfL, hfP⟩ := choosable_K_three_two_star (m' + 2) (by omega)
          (L ∘ emb) (fun w => by simp [hLcard])
        let g : {v // v ∈ S} → ℕ := fun ⟨v, hv⟩ =>
          match v with
          | Sum.inl i => f (Sum.inl i)
          | Sum.inr (Sum.inl j) => if j = j1 then f (Sum.inr (0, 0)) else f (Sum.inr (0, 1))
          | Sum.inr (Sum.inr (p, b)) => f (Sum.inr (p.succ, b))
        refine ⟨g, ?_, ?_⟩
        · rintro ⟨v, hv⟩
          rcases v with i | (j | ⟨p, b⟩)
          · simpa [g, emb] using hfL (Sum.inl i)
          · dsimp only [g]
            split_ifs with h1
            · subst h1; simpa [emb] using hfL (Sum.inr (0, 0))
            · have hj2 : j = j2 := by
                rcases fin3_mem_triple hj12 hj01.symm hj02.symm j with rfl | rfl | rfl
                · exact absurd rfl h1
                · rfl
                · exact absurd hv hv_notS
              subst hj2; simpa [emb] using hfL (Sum.inr (0, 1))
          · simpa [g, emb] using hfL (Sum.inr (p.succ, b))
        · rintro ⟨u, hu⟩ ⟨v, hv⟩ huv
          rcases u with i1 | (j1' | ⟨p1, b1⟩) <;> rcases v with i2 | (j2' | ⟨p2, b2⟩)
          · exact absurd rfl huv
          · dsimp only [g]; split_ifs
            · exact hfP (Sum.inl i1) (Sum.inr (0, 0)) (by simp [completeMultipartite])
            · exact hfP (Sum.inl i1) (Sum.inr (0, 1)) (by simp [completeMultipartite])
          · exact hfP (Sum.inl i1) (Sum.inr (p2.succ, b2)) (by simp [completeMultipartite])
          · dsimp only [g]; split_ifs
            · exact hfP (Sum.inr (0, 0)) (Sum.inl i2) (by simp [completeMultipartite])
            · exact hfP (Sum.inr (0, 1)) (Sum.inl i2) (by simp [completeMultipartite])
          · exact absurd rfl huv
          · dsimp only [g]; split_ifs
            · exact hfP (Sum.inr (0, 0)) (Sum.inr (p2.succ, b2))
                (by simp [completeMultipartite, Ne.symm (Fin.succ_ne_zero _)])
            · exact hfP (Sum.inr (0, 1)) (Sum.inr (p2.succ, b2))
                (by simp [completeMultipartite, Ne.symm (Fin.succ_ne_zero _)])
          · exact hfP (Sum.inr (p1.succ, b1)) (Sum.inl i2) (by simp [completeMultipartite])
          · dsimp only [g]; split_ifs
            · exact hfP (Sum.inr (p1.succ, b1)) (Sum.inr (0, 0))
                (by simp [completeMultipartite])
            · exact hfP (Sum.inr (p1.succ, b1)) (Sum.inr (0, 1))
                (by simp [completeMultipartite])
          · have hpne : p1 ≠ p2 := fun h => huv (by simp [part332, h])
            exact hfP (Sum.inr (p1.succ, b1)) (Sum.inr (p2.succ, b2))
              (by simp [completeMultipartite, hpne])
      · -- Case A3: Missing `Z (p0, b0)`!
        -- Pick ANY color `c` in the list of the remaining vertex `Z (p0, 1 - b0)`.
        have hpos : 0 < (L (Sum.inr (Sum.inr (p0, 1 - b0)))).card := by rw [hLcard]; omega
        obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
        by_cases hm'0 : m' = 0
        · -- `m' = 0` (`k = 3`, `m = 1`): check if `c` is 3-common in `X` or `Y`!
          subst hm'0
          by_cases hXc : ∀ i : Fin 3, c ∈ L (Sum.inl i)
          · -- Color `X ← c`, remaining `Y ∪ Z` is `K_{3, 2}` with lists of size `≥ 2`!
            let L' : Fin 3 ⊕ Fin 2 → Finset ℕ := fun w => match w with
              | Sum.inl j => (L (Sum.inr (Sum.inl j))).erase c
              | Sum.inr b => (L (Sum.inr (Sum.inr (0, b)))).erase c
            have hL' : ∀ w, 2 ≤ (L' w).card := by
              rintro (j | b)
              · have := hLcard (Sum.inr (Sum.inl j))
                have := Finset.pred_card_le_card_erase (s := L (Sum.inr (Sum.inl j))) (a := c)
                dsimp [L']; omega
              · have := hLcard (Sum.inr (Sum.inr (0, b)))
                have := Finset.pred_card_le_card_erase (s := L (Sum.inr (Sum.inr (0, b)))) (a := c)
                dsimp [L']; omega
            obtain ⟨f, hfL, hfP⟩ := choosable_K_three_two L' hL'
            refine ⟨fun ⟨v, _⟩ => match v with
              | Sum.inl _ => c
              | Sum.inr (Sum.inl j) => f (Sum.inl j)
              | Sum.inr (Sum.inr (_, b)) => f (Sum.inr b), ?_, ?_⟩
            · rintro ⟨i | (j | ⟨p, b⟩), _⟩
              · exact hXc i
              · exact (Finset.mem_erase.mp (hfL (Sum.inl j))).2
              · fin_cases p; exact (Finset.mem_erase.mp (hfL (Sum.inr b))).2
            · rintro ⟨u, _⟩ ⟨v, _⟩ huv
              rcases u with i1 | (j1 | ⟨p1, b1⟩) <;> rcases v with i2 | (j2 | ⟨p2, b2⟩)
              · exact absurd rfl huv
              · exact Ne.symm (Finset.mem_erase.mp (hfL (Sum.inl j2))).1
              · exact Ne.symm (Finset.mem_erase.mp (hfL (Sum.inr b2))).1
              · exact (Finset.mem_erase.mp (hfL (Sum.inl j1))).1
              · exact absurd rfl huv
              · exact hfP (Sum.inl j1) (Sum.inr b2) (by simp [completeMultipartite])
              · exact (Finset.mem_erase.mp (hfL (Sum.inr b1))).1
              · exact hfP (Sum.inr b1) (Sum.inl j2) (by simp [completeMultipartite])
              · fin_cases p1; fin_cases p2; exact absurd rfl huv
          · by_cases hYc : ∀ j : Fin 3, c ∈ L (Sum.inr (Sum.inl j))
            · -- Color `Y ← c`, remaining `X ∪ Z` is `K_{3, 2}` with lists of size `≥ 2`!
              let L' : Fin 3 ⊕ Fin 2 → Finset ℕ := fun w => match w with
                | Sum.inl i => (L (Sum.inl i)).erase c
                | Sum.inr b => (L (Sum.inr (Sum.inr (0, b)))).erase c
              have hL' : ∀ w, 2 ≤ (L' w).card := by
                rintro (i | b)
                · have := hLcard (Sum.inl i)
                  have := Finset.pred_card_le_card_erase (s := L (Sum.inl i)) (a := c)
                  dsimp [L']; omega
                · have := hLcard (Sum.inr (Sum.inr (0, b)))
                  have := Finset.pred_card_le_card_erase (s := L (Sum.inr (Sum.inr (0, b)))) (a := c)
                  dsimp [L']; omega
              obtain ⟨f, hfL, hfP⟩ := choosable_K_three_two L' hL'
              refine ⟨fun ⟨v, _⟩ => match v with
                | Sum.inl i => f (Sum.inl i)
                | Sum.inr (Sum.inl _) => c
                | Sum.inr (Sum.inr (_, b)) => f (Sum.inr b), ?_, ?_⟩
              · rintro ⟨i | (j | ⟨p, b⟩), _⟩
                · exact (Finset.mem_erase.mp (hfL (Sum.inl i))).2
                · exact hYc j
                · fin_cases p; exact (Finset.mem_erase.mp (hfL (Sum.inr b))).2
              · rintro ⟨u, _⟩ ⟨v, _⟩ huv
                rcases u with i1 | (j1 | ⟨p1, b1⟩) <;> rcases v with i2 | (j2 | ⟨p2, b2⟩)
                · exact absurd rfl huv
                · exact (Finset.mem_erase.mp (hfL (Sum.inl i1))).1
                · exact hfP (Sum.inl i1) (Sum.inr b2) (by simp [completeMultipartite])
                · exact Ne.symm (Finset.mem_erase.mp (hfL (Sum.inl i2))).1
                · exact absurd rfl huv
                · exact Ne.symm (Finset.mem_erase.mp (hfL (Sum.inr b2))).1
                · exact hfP (Sum.inr b1) (Sum.inl i2) (by simp [completeMultipartite])
                · exact (Finset.mem_erase.mp (hfL (Sum.inr b1))).1
                · fin_cases p1; fin_cases p2; exact absurd rfl huv
            · -- Color `Z (p0, 1 - b0) ← c`, erase `c` from `X ∪ Y`, apply `choosable_K_three_three_223`!
              push Not at hXc hYc
              obtain ⟨i3, hi3⟩ := hXc
              obtain ⟨j3, hj3⟩ := hYc
              let L' : Fin 3 ⊕ Fin 3 → Finset ℕ := fun w => match w with
                | Sum.inl i => (L (Sum.inl i)).erase c
                | Sum.inr j => (L (Sum.inr (Sum.inl j))).erase c
              have hL'2 : ∀ w, 2 ≤ (L' w).card := by
                rintro (i | j)
                · have := hLcard (Sum.inl i)
                  have := Finset.pred_card_le_card_erase (s := L (Sum.inl i)) (a := c)
                  dsimp [L']; omega
                · have := hLcard (Sum.inr (Sum.inl j))
                  have := Finset.pred_card_le_card_erase (s := L (Sum.inr (Sum.inl j))) (a := c)
                  dsimp [L']; omega
              have hX3 : ∃ i, 3 ≤ (L' (Sum.inl i)).card :=
                ⟨i3, by dsimp [L']; rw [Finset.erase_eq_of_notMem hi3, hLcard]⟩
              have hY3 : ∃ j, 3 ≤ (L' (Sum.inr j)).card :=
                ⟨j3, by dsimp [L']; rw [Finset.erase_eq_of_notMem hj3, hLcard]⟩
              obtain ⟨f, hfL, hfP⟩ := choosable_K_three_three_223 L' hL'2 hX3 hY3
              refine ⟨fun ⟨v, _⟩ => match v with
                | Sum.inl i => f (Sum.inl i)
                | Sum.inr (Sum.inl j) => f (Sum.inr j)
                | Sum.inr (Sum.inr _) => c, ?_, ?_⟩
              · rintro ⟨i | (j | ⟨p, b⟩), hv⟩
                · exact (Finset.mem_erase.mp (hfL (Sum.inl i))).2
                · exact (Finset.mem_erase.mp (hfL (Sum.inr j))).2
                · fin_cases p; fin_cases p0
                  have hb : b = 1 - b0 := by
                    fin_cases b <;> fin_cases b0
                    · exact absurd hv hv_notS
                    · rfl
                    · rfl
                    · exact absurd hv hv_notS
                  subst hb; exact hc
              · rintro ⟨u, _⟩ ⟨v, _⟩ huv
                rcases u with i1 | (j1 | ⟨p1, b1⟩) <;> rcases v with i2 | (j2 | ⟨p2, b2⟩)
                · exact absurd rfl huv
                · exact hfP (Sum.inl i1) (Sum.inr j2) (by simp [completeMultipartite])
                · exact (Finset.mem_erase.mp (hfL (Sum.inl i1))).1
                · exact hfP (Sum.inr j1) (Sum.inl i2) (by simp [completeMultipartite])
                · exact absurd rfl huv
                · exact (Finset.mem_erase.mp (hfL (Sum.inr j1))).1
                · exact Ne.symm (Finset.mem_erase.mp (hfL (Sum.inl i2))).1
                · exact Ne.symm (Finset.mem_erase.mp (hfL (Sum.inr j2))).1
                · fin_cases p1; fin_cases p2; exact absurd rfl huv
        · -- `m' ≥ 1`: Color `Z (p0, 1 - b0) ← c`, erase `c` from all other parts, apply IH!
          have hm'1 : 1 ≤ m' := by omega
          let L' : V332 m' → Finset ℕ := fun v => match v with
            | Sum.inl i => (L (Sum.inl i)).erase c
            | Sum.inr (Sum.inl j) => (L (Sum.inr (Sum.inl j))).erase c
            | Sum.inr (Sum.inr (p, b)) => (L (Sum.inr (Sum.inr (p0.succAbove p, b)))).erase c
          have hL' : ∀ v, m' + 2 ≤ (L' v).card := by
            rintro (i | (j | ⟨p, b⟩))
            · have := hLcard (Sum.inl i)
              have := Finset.pred_card_le_card_erase (s := L (Sum.inl i)) (a := c)
              dsimp [L']; omega
            · have := hLcard (Sum.inr (Sum.inl j))
              have := Finset.pred_card_le_card_erase (s := L (Sum.inr (Sum.inl j))) (a := c)
              dsimp [L']; omega
            · have := hLcard (Sum.inr (Sum.inr (p0.succAbove p, b)))
              have := Finset.pred_card_le_card_erase (s := L (Sum.inr (Sum.inr (p0.succAbove p, b)))) (a := c)
              dsimp [L']; omega
          obtain ⟨f, hfL, hfP⟩ := ih hm'1 L' hL'
          let toPrev : ∀ p : Fin (m' + 1), p ≠ p0 → Fin m' := fun p hp =>
            Classical.choose (Fin.exists_succAbove_eq hp)
          have htoPrev : ∀ (p : Fin (m' + 1)) (hp : p ≠ p0), p0.succAbove (toPrev p hp) = p :=
            fun p hp => Classical.choose_spec (Fin.exists_succAbove_eq hp)
          refine ⟨fun ⟨v, _⟩ => match v with
            | Sum.inl i => f (Sum.inl i)
            | Sum.inr (Sum.inl j) => f (Sum.inr (Sum.inl j))
            | Sum.inr (Sum.inr (p, b)) =>
                if h : p = p0 then c
                else f (Sum.inr (Sum.inr (toPrev p h, b))), ?_, ?_⟩
          · rintro ⟨i | (j | ⟨p, b⟩), hv⟩
            · exact (Finset.mem_erase.mp (hfL (Sum.inl i))).2
            · exact (Finset.mem_erase.mp (hfL (Sum.inr (Sum.inl j)))).2
            · dsimp only
              split_ifs with hp
              · subst hp
                have hb : b = 1 - b0 := by
                  fin_cases b <;> fin_cases b0
                  · exact absurd hv hv_notS
                  · rfl
                  · rfl
                  · exact absurd hv hv_notS
                subst hb; exact hc
              · have hmem := (Finset.mem_erase.mp (hfL (Sum.inr (Sum.inr (toPrev p hp, b))))).2
                rwa [htoPrev p hp] at hmem
          · rintro ⟨u, _⟩ ⟨v, _⟩ huv
            rcases u with i1 | (j1 | ⟨p1, b1⟩) <;> rcases v with i2 | (j2 | ⟨p2, b2⟩)
            · exact absurd rfl huv
            · exact hfP (Sum.inl i1) (Sum.inr (Sum.inl j2)) (by simp [G332, completeMultipartite, part332])
            · dsimp only; split_ifs with hp2
              · exact (Finset.mem_erase.mp (hfL (Sum.inl i1))).1
              · exact hfP (Sum.inl i1) (Sum.inr (Sum.inr (toPrev p2 hp2, b2)))
                  (by simp [G332, completeMultipartite, part332])
            · exact hfP (Sum.inr (Sum.inl j1)) (Sum.inl i2) (by simp [G332, completeMultipartite, part332])
            · exact absurd rfl huv
            · dsimp only; split_ifs with hp2
              · exact (Finset.mem_erase.mp (hfL (Sum.inr (Sum.inl j1)))).1
              · exact hfP (Sum.inr (Sum.inl j1)) (Sum.inr (Sum.inr (toPrev p2 hp2, b2)))
                  (by simp [G332, completeMultipartite, part332])
            · dsimp only; split_ifs with hp1
              · exact Ne.symm (Finset.mem_erase.mp (hfL (Sum.inl i2))).1
              · exact hfP (Sum.inr (Sum.inr (toPrev p1 hp1, b1))) (Sum.inl i2)
                  (by simp [G332, completeMultipartite, part332])
            · dsimp only; split_ifs with hp1
              · exact Ne.symm (Finset.mem_erase.mp (hfL (Sum.inr (Sum.inl j2)))).1
              · exact hfP (Sum.inr (Sum.inr (toPrev p1 hp1, b1))) (Sum.inr (Sum.inl j2))
                  (by simp [G332, completeMultipartite, part332])
            · have hpne : p1 ≠ p2 := fun h => huv (by simp [part332, h])
              dsimp only; by_cases hp1 : p1 = p0 <;> by_cases hp2 : p2 = p0 <;> simp only [hp1, hp2, ↓reduceDIte]
              · exact absurd (hp1.trans hp2.symm) hpne
              · exact Ne.symm (Finset.mem_erase.mp (hfL (Sum.inr (Sum.inr (toPrev p2 hp2, b2))))).1
              · exact (Finset.mem_erase.mp (hfL (Sum.inr (Sum.inr (toPrev p1 hp1, b1))))).1
              · apply hfP (Sum.inr (Sum.inr (toPrev p1 hp1, b1)))
                  (Sum.inr (Sum.inr (toPrev p2 hp2, b2)))
                simp only [G332, completeMultipartite, part332, ne_eq, Sum.inr.injEq]
                intro heq
                have h1 := congrArg p0.succAbove heq
                rw [htoPrev p1 hp1, htoPrev p2 hp2] at h1
                exact hpne h1

/-! ## Part 5: Chromatic Number, Chromatic Polynomial, and List-Coloring Deficit for `G332 m`

For `m ≥ 1` (so `k = m + 2 ≥ 3`), we prove:
1. `χ(G332 m) = m + 2`, hence `G332 m` is chromatic-choosable.
2. `P(G332 m, m + 2) = (m + 2)!`.
3. Under the explicit `(m + 2)`-assignment `L332 m` using `m + 3` colors,
   `P(G332 m, L332 m) = (m + 2)! - 2 * m! < (m + 2)!`,
   so `G332 m` is not weakly enumeratively chromatic-choosable.
-/

open Classical in
private noncomputable abbrev listColorings {V : Type*} [Fintype V] (G : SimpleGraph V)
    (L : V → Finset ℕ) : Finset (V → ℕ) :=
  (Fintype.piFinset L).filter (fun f => IsProperColoring G f)

open Classical in
private lemma mem_listColorings {V : Type*} [Fintype V] {G : SimpleGraph V}
    {L : V → Finset ℕ} {f : V → ℕ} :
    f ∈ listColorings G L ↔ (∀ v, f v ∈ L v) ∧ IsProperColoring G f := by
  simp [listColorings, Fintype.mem_piFinset]

private lemma eq_of_card_eq_one {α : Type*} {s : Finset α} (hs : s.card = 1)
    {a b : α} (ha : a ∈ s) (hb : b ∈ s) : a = b := by
  have h : s.card ≤ 1 := le_of_eq hs
  rw [Finset.card_le_one] at h
  exact h a ha b hb

/-- Canonical numbering of the `m + 2` parts of `G332 m` as `Fin (m + 2)`. -/
def partIdx332 (m : ℕ) : Fin 2 ⊕ Fin m ≃ Fin (m + 2) where
  toFun
    | Sum.inl 0 => ⟨0, by omega⟩
    | Sum.inl 1 => ⟨1, by omega⟩
    | Sum.inr p => ⟨p.val + 2, by omega⟩
  invFun x :=
    if h0 : x.val = 0 then Sum.inl 0
    else if h1 : x.val = 1 then Sum.inl 1
    else Sum.inr ⟨x.val - 2, by omega⟩
  left_inv q := by
    rcases q with i | p
    · fin_cases i <;> simp
    · simp
  right_inv x := by
    ext
    by_cases h0 : x.val = 0
    · simp [h0]
    · by_cases h1 : x.val = 1
      · simp [h1]
      · simp [h0, h1]; omega

/-- A representative vertex in each part of `G332 m` (forming a clique of size `m + 2`). -/
def rep332 (m : ℕ) : Fin 2 ⊕ Fin m → V332 m
  | Sum.inl 0 => Sum.inl 0
  | Sum.inl 1 => Sum.inr (Sum.inl 0)
  | Sum.inr p => Sum.inr (Sum.inr (p, 0))

lemma part332_rep332 (m : ℕ) (q : Fin 2 ⊕ Fin m) : part332 m (rep332 m q) = q := by
  rcases q with i | p
  · fin_cases i <;> rfl
  · rfl

/-- `χ(G332 m) = m + 2` for all `m ≥ 1`. -/
theorem chromaticNumber_G332 (m : ℕ) : IsChromaticNumber (G332 m) (m + 2) := by
  refine ⟨?_, ?_⟩
  · refine ⟨fun v => (partIdx332 m (part332 m v)).val, ?_, ?_⟩
    · intro v; exact Finset.mem_range.mpr (partIdx332 m (part332 m v)).isLt
    · intro u v huv heq
      apply huv
      exact (partIdx332 m).injective (Fin.ext heq)
  · intro c hclt ⟨f, hfR, hfP⟩
    have hinj : Function.Injective (fun q : Fin 2 ⊕ Fin m => f (rep332 m q)) := by
      intro q1 q2 heq
      by_contra hne
      apply hfP (rep332 m q1) (rep332 m q2) _ heq
      simp only [G332, completeMultipartite, part332_rep332]
      exact hne
    have hsub : Finset.univ.image (fun q : Fin 2 ⊕ Fin m => f (rep332 m q)) ⊆ Finset.range c := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨q, _, rfl⟩
      exact hfR (rep332 m q)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at hle
    simp at hle; omega

/-- `G332 m` is chromatic-choosable with chromatic number `m + 2` for all `m ≥ 1`. -/
theorem chromaticChoosable_G332 (m : ℕ) (hm : 1 ≤ m) :
    IsChromaticChoosable (G332 m) (m + 2) :=
  ⟨chromaticNumber_G332 m, choosable_K_three_three_two_star m hm⟩

/-- The color set used by a coloring `f` on part `q` of `G332 m`. -/
def partColors332 (m : ℕ) (f : V332 m → ℕ) (q : Fin 2 ⊕ Fin m) : Finset ℕ :=
  (Finset.univ.filter (fun v : V332 m => part332 m v = q)).image f

lemma partColors332_nonempty (m : ℕ) (f : V332 m → ℕ) (q : Fin 2 ⊕ Fin m) :
    (partColors332 m f q).Nonempty :=
  ⟨f (rep332 m q), Finset.mem_image.mpr
    ⟨rep332 m q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, part332_rep332 m q⟩, rfl⟩⟩

lemma partColors332_disjoint (m : ℕ) {f : V332 m → ℕ} (hfP : IsProperColoring (G332 m) f)
    {q1 q2 : Fin 2 ⊕ Fin m} (hq : q1 ≠ q2) :
    Disjoint (partColors332 m f q1) (partColors332 m f q2) := by
  rw [Finset.disjoint_left]
  intro c hc1 hc2
  rcases Finset.mem_image.mp hc1 with ⟨v1, hv1, rfl⟩
  rcases Finset.mem_image.mp hc2 with ⟨v2, hv2, heq⟩
  rw [Finset.mem_filter] at hv1 hv2
  exact hfP v1 v2 (by simp [G332, completeMultipartite, hv1.2, hv2.2, hq]) heq.symm

lemma sum_card_partColors332_le (m : ℕ) {f : V332 m → ℕ} (hfP : IsProperColoring (G332 m) f)
    {U : Finset ℕ} (hfU : ∀ v, f v ∈ U) :
    ∑ q : Fin 2 ⊕ Fin m, (partColors332 m f q).card ≤ U.card := by
  classical
  have hpw : ((Finset.univ : Finset (Fin 2 ⊕ Fin m)) : Set _).PairwiseDisjoint (partColors332 m f) := by
    intro q1 _ q2 _ hne; exact partColors332_disjoint m hfP hne
  rw [← Finset.card_biUnion hpw]
  apply Finset.card_le_card
  intro c hc
  rcases Finset.mem_biUnion.mp hc with ⟨q, _, hcq⟩
  rcases Finset.mem_image.mp hcq with ⟨v, _, rfl⟩
  exact hfU v

/-- `P(G332 m, m + 2) = (m + 2)!`: every proper `(m + 2)`-coloring of `G332 m` is constant on each
part and bijects the `m + 2` parts onto `Finset.range (m + 2)`. -/
theorem chromPoly_G332 (m : ℕ) : chromPoly (G332 m) (m + 2) = (m + 2).factorial := by
  classical
  unfold chromPoly listColorCount
  -- Biject `listColorings (G332 m) (fun _ => Finset.range (m + 2))` with `Equiv.Perm (Fin (m + 2))`!
  let toCol : Equiv.Perm (Fin (m + 2)) → (V332 m → ℕ) := fun σ v =>
    (σ (partIdx332 m (part332 m v))).val
  have htoCol_mem : ∀ σ : Equiv.Perm (Fin (m + 2)),
      toCol σ ∈ listColorings (G332 m) (fun _ => Finset.range (m + 2)) := by
    intro σ
    rw [mem_listColorings]
    refine ⟨fun v => Finset.mem_range.mpr (σ (partIdx332 m (part332 m v))).isLt, ?_⟩
    intro u v huv heq
    exact huv ((partIdx332 m).injective (σ.injective (Fin.ext heq)))
  have htoCol_inj : Function.Injective toCol := by
    intro σ1 σ2 heq
    ext x
    have h1 := congrFun heq (rep332 m ((partIdx332 m).symm x))
    dsimp only [toCol] at h1
    rw [part332_rep332, Equiv.apply_symm_apply] at h1
    exact h1
  have htoCol_surj : ∀ f ∈ listColorings (G332 m) (fun _ => Finset.range (m + 2)),
      ∃ σ : Equiv.Perm (Fin (m + 2)), toCol σ = f := by
    intro f hf
    rw [mem_listColorings] at hf
    obtain ⟨hfR, hfP⟩ := hf
    have hsum := sum_card_partColors332_le m hfP hfR
    rw [Finset.card_range] at hsum
    have hge1 : ∀ q : Fin 2 ⊕ Fin m, 1 ≤ (partColors332 m f q).card := fun q =>
      Finset.card_pos.mpr (partColors332_nonempty m f q)
    have hcard1 : ∀ q : Fin 2 ⊕ Fin m, (partColors332 m f q).card = 1 := by
      intro q
      have h1 := hge1 q
      have hrest : (m + 1) ≤ ∑ q' ∈ Finset.univ.erase q, (partColors332 m f q').card := by
        calc m + 1 = ∑ _q' ∈ Finset.univ.erase q, 1 := by simp; omega
          _ ≤ ∑ q' ∈ Finset.univ.erase q, (partColors332 m f q').card :=
              Finset.sum_le_sum fun q' _ => hge1 q'
      have hadd := Finset.add_sum_erase Finset.univ (fun q' => (partColors332 m f q').card) (Finset.mem_univ q)
      omega
    -- Therefore `f` is constant on each part!
    have hconst : ∀ v : V332 m, f v = f (rep332 m (part332 m v)) := by
      intro v
      have h1 : f v ∈ partColors332 m f (part332 m v) :=
        Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
      have h2 : f (rep332 m (part332 m v)) ∈ partColors332 m f (part332 m v) :=
        Finset.mem_image.mpr ⟨rep332 m (part332 m v),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, part332_rep332 m _⟩, rfl⟩
      exact eq_of_card_eq_one (hcard1 (part332 m v)) h1 h2
    let g : Fin (m + 2) → Fin (m + 2) := fun x =>
      ⟨f (rep332 m ((partIdx332 m).symm x)), Finset.mem_range.mp (hfR _)⟩
    have hg_inj : Function.Injective g := by
      intro x1 x2 heq
      by_contra hne
      have hq : (partIdx332 m).symm x1 ≠ (partIdx332 m).symm x2 := fun h => hne ((partIdx332 m).symm.injective h)
      apply hfP (rep332 m ((partIdx332 m).symm x1)) (rep332 m ((partIdx332 m).symm x2))
      · simp [G332, completeMultipartite, part332_rep332, hq]
      · exact congrArg Fin.val heq
    let σ : Equiv.Perm (Fin (m + 2)) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
    refine ⟨σ, ?_⟩
    funext v
    simp only [toCol, σ, Equiv.ofBijective_apply, g, Equiv.symm_apply_apply]
    exact (hconst v).symm
  have heq_set : listColorings (G332 m) (fun _ => Finset.range (m + 2)) =
      Finset.univ.image toCol := by
    ext f
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨htoCol_surj f, fun ⟨σ, hσ⟩ => hσ ▸ htoCol_mem σ⟩
  change (listColorings (G332 m) (fun _ => Finset.range (m + 2))).card = (m + 2).factorial
  rw [heq_set, Finset.card_image_of_injective _ htoCol_inj, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin]

/-- Explicit `(m + 2)`-assignment `L332 m` on `G332 m` using `m + 3` colors `{0, 1, ..., m + 2}`:
- Part `X` (`Fin 3`): vertex `i` misses color `i`.
- Part `Y` (`Fin 3`): vertex `j` misses color `j`.
- Parts `Z_p` (`Fin 2`): vertex `(p, b)` misses color `b`. -/
def L332 (m : ℕ) : V332 m → Finset ℕ
  | Sum.inl i => (Finset.range (m + 3)).erase i.val
  | Sum.inr (Sum.inl j) => (Finset.range (m + 3)).erase j.val
  | Sum.inr (Sum.inr (_, b)) => (Finset.range (m + 3)).erase b.val

lemma L332_card (m : ℕ) (v : V332 m) : (L332 m v).card = m + 2 := by
  rcases v with i | (j | ⟨_, b⟩)
  · simp only [L332]
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]; omega
  · simp only [L332]
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]; omega
  · simp only [L332]
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]; omega

lemma L332_subset_range (m : ℕ) (v : V332 m) : L332 m v ⊆ Finset.range (m + 3) := by
  rcases v with i | (j | ⟨_, b⟩) <;> exact Finset.erase_subset _ _

/-- Helper: number of permutations `σ : Equiv.Perm (Fin (n + 1))` with `σ 0 ≠ 0` is `n * n!`. -/
private lemma card_perm_zero_ne_zero (n : ℕ) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + 1)) => σ 0 ≠ 0)).card = n * n.factorial := by
  classical
  have hcompl : (Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + 1)) => σ 0 = 0)).card = n.factorial := by
    let e : Equiv.Perm (Fin n) ≃ {σ : Equiv.Perm (Fin (n + 1)) // σ 0 = 0} :=
      { toFun := fun τ =>
          ⟨{ toFun := Fin.cases 0 (fun i => (τ i).succ)
             invFun := Fin.cases 0 (fun i => (τ.symm i).succ)
             left_inv := fun x => Fin.cases (by simp) (fun i => by simp) x
             right_inv := fun x => Fin.cases (by simp) (fun i => by simp) x }, rfl⟩
        invFun := fun ⟨σ, hσ⟩ =>
          { toFun := fun i => (σ i.succ).pred (by intro h; exact Fin.succ_ne_zero i (σ.injective (h.trans hσ.symm)))
            invFun := fun i => (σ.symm i.succ).pred (by
              intro h
              have h0 : σ.symm 0 = 0 := σ.symm_apply_eq.mpr hσ.symm
              exact Fin.succ_ne_zero i (σ.symm.injective (h.trans h0.symm)))
            left_inv := fun i => by simp
            right_inv := fun i => by simp }
        left_inv := fun τ => by ext i; simp
        right_inv := fun ⟨σ, hσ⟩ => by
          ext x
          refine Fin.cases ?_ (fun i => ?_) x
          · simp [hσ]
          · simp }
    rw [← Fintype.card_subtype, ← Fintype.card_congr e, Fintype.card_perm, Fintype.card_fin]
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Equiv.Perm (Fin (n + 1))))) (p := fun σ => σ 0 = 0)
  rw [hcompl, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, Nat.factorial_succ] at hsum
  have hring : (n + 1) * n.factorial = n.factorial + n * n.factorial := by ring
  change (Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + 1)) => ¬ σ 0 = 0)).card = n * n.factorial
  omega

/-- Helper: for `n ≥ 1`, number of permutations `σ : Equiv.Perm (Fin (n + 1))` with
`σ 0 ≠ 0` AND `σ 1 ≠ 0` is `(n - 1) * n!`. -/
private lemma card_perm_zero_one_ne_zero (n : ℕ) (hn : 1 ≤ n) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + 1)) =>
      σ 0 ≠ 0 ∧ σ ⟨1, by omega⟩ ≠ 0)).card = (n - 1) * n.factorial := by
  classical
  let s0 := Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + 1)) => σ 0 = 0)
  let s1 := Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + 1)) => σ ⟨1, by omega⟩ = 0)
  have hdisj : Disjoint s0 s1 := by
    rw [Finset.disjoint_left]; intro σ h0 h1
    rw [Finset.mem_filter] at h0 h1
    have h01 : (0 : Fin (n + 1)) = ⟨1, by omega⟩ := σ.injective (h0.2.trans h1.2.symm)
    have : (0 : ℕ) = 1 := congrArg Fin.val h01
    omega
  have hs0 : s0.card = n.factorial := by
    have h1 : (Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + 1)) => ¬ σ 0 = 0)).card = n * n.factorial :=
      card_perm_zero_ne_zero n
    have h2 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Equiv.Perm (Fin (n + 1))))) (p := fun σ => σ 0 = 0)
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, Nat.factorial_succ] at h2
    have hring : (n + 1) * n.factorial = n.factorial + n * n.factorial := by ring
    dsimp only [s0]; omega
  have hs1 : s1.card = n.factorial := by
    let swap01 : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 ⟨1, by omega⟩
    let φ : Equiv.Perm (Fin (n + 1)) → Equiv.Perm (Fin (n + 1)) := fun σ => σ * swap01
    have hφ_inj : Function.Injective φ := fun σ1 σ2 h => mul_right_cancel h
    have himg : s1 = s0.image φ := by
      ext σ; simp only [s0, s1, φ, swap01, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h1; refine ⟨σ * Equiv.swap 0 ⟨1, by omega⟩, ?_, by simp [mul_assoc]⟩
        simp [Equiv.Perm.mul_apply, h1]
      · rintro ⟨τ, h0, rfl⟩; simp [Equiv.Perm.mul_apply, h0]
    rw [himg, Finset.card_image_of_injective _ hφ_inj, hs0]
  have hcompl : Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + 1)) => σ 0 ≠ 0 ∧ σ ⟨1, by omega⟩ ≠ 0) =
      Finset.univ \ (s0 ∪ s1) := by
    ext σ; simp [s0, s1, not_or]
  rw [hcompl, Finset.card_sdiff, Finset.inter_univ, Finset.card_union_of_disjoint hdisj,
      hs0, hs1, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, Nat.factorial_succ]
  have hsub : (n + 1) * n.factorial - (n.factorial + n.factorial) = (n - 1) * n.factorial := by
    cases n with
    | zero => omega
    | succ k => simp [Nat.add_mul]; ring_nf; omega
  exact hsub

/-- Exact list-coloring count of `G332 m` under `L332 m`:
`P(G332 m, L332 m) = (m + 2)! - 2 * m!` for all `m ≥ 1`. -/
theorem listColorCount_G332_L332 (m : ℕ) (hm : 1 ≤ m) :
    listColorCount (G332 m) (L332 m) = (m + 2).factorial - 2 * m.factorial := by
  classical
  unfold listColorCount
  -- Define the 3 disjoint subsets of `listColorings (G332 m) (L332 m)` according to which part gets `{0, 1}`:
  -- `S_X`: `X` gets `{0, 1}` -> `2 * (m * m!)`
  -- `S_Y`: `Y` gets `{0, 1}` -> `2 * (m * m!)`
  -- `S_Z p0`: `Z_{p0}` gets `{0, 1}` -> `(m - 1) * m!` for each `p0 : Fin m`
  let LC := listColorings (G332 m) (L332 m)
  let SX := LC.filter (fun f => 2 ≤ (partColors332 m f (Sum.inl 0)).card)
  let SY := LC.filter (fun f => 2 ≤ (partColors332 m f (Sum.inl 1)).card)
  let SZ (p0 : Fin m) := LC.filter (fun f => 2 ≤ (partColors332 m f (Sum.inr p0)).card)
  -- Structural lemma for any `f ∈ LC`:
  -- Exactly one part `q0` has `partColors332 m f q0 = {0, 1}`, and all `q ≠ q0` are monochromatic
  -- with pairwise distinct colors in `{2, ..., m + 2}`!
  have hstruct : ∀ f ∈ LC, ∃! q0 : Fin 2 ⊕ Fin m,
      2 ≤ (partColors332 m f q0).card := by
    intro f hf
    rw [mem_listColorings] at hf
    obtain ⟨hfL, hfP⟩ := hf
    have hfR : ∀ v, f v ∈ Finset.range (m + 3) := fun v => L332_subset_range m v (hfL v)
    have hsum := sum_card_partColors332_le m hfP hfR
    rw [Finset.card_range] at hsum
    have hge1 : ∀ q : Fin 2 ⊕ Fin m, 1 ≤ (partColors332 m f q).card := fun q =>
      Finset.card_pos.mpr (partColors332_nonempty m f q)
    -- No part can be monochromatic with color `0` or `1`!
    have hno_mono01 : ∀ q : Fin 2 ⊕ Fin m, (partColors332 m f q).card = 1 →
        0 ∉ partColors332 m f q ∧ 1 ∉ partColors332 m f q := by
      intro q hcard1
      constructor
      · intro h0
        -- Every part has a vertex missing `0`!
        let v0 : V332 m := match q with
          | Sum.inl 0 => Sum.inl 0
          | Sum.inl 1 => Sum.inr (Sum.inl 0)
          | Sum.inr p => Sum.inr (Sum.inr (p, 0))
        have hv0_part : part332 m v0 = q := by
          rcases q with i | p
          · fin_cases i <;> rfl
          · rfl
        have hv0_mem : f v0 ∈ partColors332 m f q :=
          Finset.mem_image.mpr ⟨v0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0_part⟩, rfl⟩
        have heq0 : f v0 = 0 := eq_of_card_eq_one hcard1 hv0_mem h0
        have hnot0 : 0 ∉ L332 m v0 := by
          rcases q with i | p
          · fin_cases i <;> simp [v0, L332]
          · simp [v0, L332]
        exact hnot0 (heq0 ▸ hfL v0)
      · intro h1
        let v1 : V332 m := match q with
          | Sum.inl 0 => Sum.inl 1
          | Sum.inl 1 => Sum.inr (Sum.inl 1)
          | Sum.inr p => Sum.inr (Sum.inr (p, 1))
        have hv1_part : part332 m v1 = q := by
          rcases q with i | p
          · fin_cases i <;> rfl
          · rfl
        have hv1_mem : f v1 ∈ partColors332 m f q :=
          Finset.mem_image.mpr ⟨v1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1_part⟩, rfl⟩
        have heq1 : f v1 = 1 := eq_of_card_eq_one hcard1 hv1_mem h1
        have hnot1 : 1 ∉ L332 m v1 := by
          rcases q with i | p
          · fin_cases i <;> simp [v1, L332]
          · simp [v1, L332]
        exact hnot1 (heq1 ▸ hfL v1)
    -- At least one part has `≥ 2` colors (otherwise all `m + 2` parts fit in `{2, ..., m + 2}` of size `m + 1`)!
    have hex : ∃ q0 : Fin 2 ⊕ Fin m, 2 ≤ (partColors332 m f q0).card := by
      by_contra hnot; push Not at hnot
      have hpw : ((Finset.univ : Finset (Fin 2 ⊕ Fin m)) : Set _).PairwiseDisjoint (partColors332 m f) :=
        fun q1 _ q2 _ hne => partColors332_disjoint m hfP hne
      have hsub : (Finset.univ.biUnion (partColors332 m f)) ⊆ (Finset.range (m + 3)) \ {0, 1} := by
        intro c hc
        rcases Finset.mem_biUnion.mp hc with ⟨q, _, hcq⟩
        have hq1 : (partColors332 m f q).card = 1 := by have := hge1 q; have := hnot q; omega
        have hno := hno_mono01 q hq1
        rcases Finset.mem_image.mp hcq with ⟨v, _, rfl⟩
        exact Finset.mem_sdiff.mpr ⟨hfR v, by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => hno.1 (h ▸ hcq), fun h => hno.2 (h ▸ hcq)⟩⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_biUnion hpw] at hle
      have hge : m + 2 ≤ ∑ q : Fin 2 ⊕ Fin m, (partColors332 m f q).card := by
        calc m + 2 = ∑ _q : Fin 2 ⊕ Fin m, 1 := by simp; omega
          _ ≤ ∑ q : Fin 2 ⊕ Fin m, (partColors332 m f q).card := Finset.sum_le_sum fun q _ => hge1 q
      have hsdiff : ((Finset.range (m + 3)) \ {0, 1}).card = m + 1 := by
        have h1 := Finset.card_sdiff_add_card_inter (Finset.range (m + 3)) {0, 1}
        have hint : Finset.range (m + 3) ∩ {0, 1} = {0, 1} := Finset.inter_eq_right.mpr (by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega))
        rw [hint, Finset.card_pair (by decide), Finset.card_range] at h1; omega
      omega
    obtain ⟨q0, hq0⟩ := hex
    refine ⟨q0, hq0, fun q1 hq1 => ?_⟩
    by_contra hne
    have hrest : m ≤ ∑ q ∈ (Finset.univ.erase q0).erase q1, (partColors332 m f q).card := by
      calc m = ∑ _q ∈ (Finset.univ.erase q0).erase q1, 1 := by
            rw [Finset.sum_const, smul_eq_mul, mul_one,
                Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩),
                Finset.card_erase_of_mem (Finset.mem_univ _)]
            simp
        _ ≤ ∑ q ∈ (Finset.univ.erase q0).erase q1, (partColors332 m f q).card :=
            Finset.sum_le_sum fun q _ => hge1 q
    have hadd1 := Finset.add_sum_erase Finset.univ (fun q => (partColors332 m f q).card) (Finset.mem_univ q0)
    have hadd2 := Finset.add_sum_erase (Finset.univ.erase q0) (fun q => (partColors332 m f q).card)
      (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
    omega
  -- Helper: given `f ∈ LC` and `2 ≤ |(partColors332 m f q0)|`, EVERY `q ≠ q0` is monochromatic
  -- with color in `{2, ..., m + 2}`, and `partColors332 m f q0 = {0, 1}`!
  have hdetail : ∀ f ∈ LC, ∀ q0 : Fin 2 ⊕ Fin m, 2 ≤ (partColors332 m f q0).card →
      partColors332 m f q0 = {0, 1} ∧
      ∀ q ≠ q0, (partColors332 m f q).card = 1 ∧
        2 ≤ f (rep332 m q) ∧ f (rep332 m q) < m + 3 := by
    intro f hf q0 hq0
    have hfLC : f ∈ LC := hf
    rw [mem_listColorings] at hf
    obtain ⟨hfL, hfP⟩ := hf
    have hfR : ∀ v, f v ∈ Finset.range (m + 3) := fun v => L332_subset_range m v (hfL v)
    have hsum := sum_card_partColors332_le m hfP hfR
    rw [Finset.card_range] at hsum
    have hge1 : ∀ q : Fin 2 ⊕ Fin m, 1 ≤ (partColors332 m f q).card := fun q =>
      Finset.card_pos.mpr (partColors332_nonempty m f q)
    have hq0_card : (partColors332 m f q0).card = 2 := by
      have hrest : m + 1 ≤ ∑ q ∈ Finset.univ.erase q0, (partColors332 m f q).card := by
        calc m + 1 = ∑ _q ∈ Finset.univ.erase q0, 1 := by simp; omega
          _ ≤ ∑ q ∈ Finset.univ.erase q0, (partColors332 m f q).card :=
              Finset.sum_le_sum fun q _ => hge1 q
      have hadd := Finset.add_sum_erase Finset.univ (fun q => (partColors332 m f q).card) (Finset.mem_univ q0)
      omega
    have hother_card : ∀ q ≠ q0, (partColors332 m f q).card = 1 := by
      intro q hne
      have := hstruct f hfLC
      obtain ⟨q', _, huniq⟩ := this
      have hq' : q0 = q' := huniq q0 hq0
      have hnot2 : ¬ 2 ≤ (partColors332 m f q).card := fun h => hne ((huniq q h).trans hq'.symm)
      have := hge1 q; omega
    have hother_ge2 : ∀ q ≠ q0, 2 ≤ f (rep332 m q) ∧ f (rep332 m q) < m + 3 := by
      intro q hne
      have hlt : f (rep332 m q) < m + 3 := Finset.mem_range.mp (hfR _)
      have hcard1 := hother_card q hne
      have hne0 : f (rep332 m q) ≠ 0 := by
        intro h0
        have hnot0 : 0 ∉ L332 m (rep332 m q) := by
          rcases q with i | p
          · fin_cases i <;> simp [rep332, L332]
          · simp [rep332, L332]
        exact hnot0 (h0 ▸ hfL (rep332 m q))
      have hne1 : f (rep332 m q) ≠ 1 := by
        intro h1
        let v1 : V332 m := match q with
          | Sum.inl 0 => Sum.inl 1
          | Sum.inl 1 => Sum.inr (Sum.inl 1)
          | Sum.inr p => Sum.inr (Sum.inr (p, 1))
        have hv1_part : part332 m v1 = q := by
          rcases q with i | p
          · fin_cases i <;> rfl
          · rfl
        have hv1_mem : f v1 ∈ partColors332 m f q :=
          Finset.mem_image.mpr ⟨v1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1_part⟩, rfl⟩
        have hrep_mem : f (rep332 m q) ∈ partColors332 m f q :=
          Finset.mem_image.mpr ⟨rep332 m q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, part332_rep332 m q⟩, rfl⟩
        have heq1 : f v1 = 1 := (eq_of_card_eq_one hcard1 hv1_mem hrep_mem).trans h1
        have hnot1 : 1 ∉ L332 m v1 := by
          rcases q with i | p
          · fin_cases i <;> simp [v1, L332]
          · simp [v1, L332]
        exact hnot1 (heq1 ▸ hfL v1)
      exact ⟨by omega, hlt⟩
    -- All `q ≠ q0` biject onto `{2, ..., m + 2}`, so `partColors332 m f q0` is disjoint from `{2, ..., m + 2}`,
    -- hence `⊆ {0, 1}`, and since its card is 2, it equals `{0, 1}`!
    have himg_other : (Finset.univ.erase q0).image (fun q => f (rep332 m q)) =
        (Finset.range (m + 3)) \ {0, 1} := by
      apply Finset.eq_of_subset_of_card_le
      · intro c hc
        rcases Finset.mem_image.mp hc with ⟨q, hq, rfl⟩
        have hne : q ≠ q0 := (Finset.mem_erase.mp hq).1
        have ⟨h2, hlt⟩ := hother_ge2 q hne
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hlt, by simp; omega⟩
      · have hinj : Set.InjOn (fun q => f (rep332 m q)) ((Finset.univ.erase q0) : Set _) := by
          intro q1 _ q2 _ heq
          by_contra hne
          exact hfP (rep332 m q1) (rep332 m q2) (by simp [G332, completeMultipartite, part332_rep332, hne]) heq
        rw [Finset.card_image_of_injOn hinj]
        have h1 : (Finset.univ.erase q0).card = m + 1 := by simp; omega
        have h2 : ((Finset.range (m + 3)) \ {0, 1}).card = m + 1 := by
          have hs := Finset.card_sdiff_add_card_inter (Finset.range (m + 3)) {0, 1}
          have hint : Finset.range (m + 3) ∩ {0, 1} = {0, 1} := Finset.inter_eq_right.mpr (by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega))
          rw [hint, Finset.card_pair (by decide), Finset.card_range] at hs; omega
        omega
    have hq0_eq : partColors332 m f q0 = {0, 1} := by
      apply Finset.eq_of_subset_of_card_le
      · intro c hc
        have hcR : c ∈ Finset.range (m + 3) := by
          rcases Finset.mem_image.mp hc with ⟨v, _, rfl⟩; exact hfR v
        by_contra hnot
        have hc_sdiff : c ∈ (Finset.range (m + 3)) \ {0, 1} := Finset.mem_sdiff.mpr ⟨hcR, hnot⟩
        rw [← himg_other] at hc_sdiff
        rcases Finset.mem_image.mp hc_sdiff with ⟨q, hq, rfl⟩
        have hne : q ≠ q0 := (Finset.mem_erase.mp hq).1
        have hrep_mem : f (rep332 m q) ∈ partColors332 m f q :=
          Finset.mem_image.mpr ⟨rep332 m q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, part332_rep332 m q⟩, rfl⟩
        exact Finset.disjoint_left.mp (partColors332_disjoint m hfP hne) hrep_mem hc
      · rw [Finset.card_pair (by decide), hq0_card]
    exact ⟨hq0_eq, fun q hne => ⟨hother_card q hne, hother_ge2 q hne⟩⟩
  -- Now partition `LC` into `SX ∪ SY ∪ ⋃ p0, SZ p0`!
  have hLC_card : LC.card = SX.card + SY.card + ∑ p0 : Fin m, (SZ p0).card := by
    let partSet : Fin 2 ⊕ Fin m → Finset (V332 m → ℕ) := fun q =>
      LC.filter (fun f => 2 ≤ (partColors332 m f q).card)
    have hpw : ((Finset.univ : Finset (Fin 2 ⊕ Fin m)) : Set _).PairwiseDisjoint partSet := by
      intro q1 _ q2 _ hne
      change Disjoint (partSet q1) (partSet q2)
      rw [Finset.disjoint_left]; intro f hf1 hf2
      simp only [partSet, Finset.mem_filter] at hf1 hf2
      obtain ⟨q', _, huniq⟩ := hstruct f hf1.1
      exact hne ((huniq q1 hf1.2).trans (huniq q2 hf2.2).symm)
    have hunion : LC = Finset.univ.biUnion partSet := by
      ext f; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, partSet, Finset.mem_filter]
      exact ⟨fun hf => by obtain ⟨q0, hq0, _⟩ := hstruct f hf; exact ⟨q0, hf, hq0⟩,
        fun ⟨_, hf, _⟩ => hf⟩
    rw [hunion, Finset.card_biUnion hpw, Fintype.sum_sum_type, Fin.sum_univ_two]
  -- Count `SX.card = 2 * (m * m!)`:
  let permX := Finset.univ.filter (fun σ : Equiv.Perm (Fin (m + 1)) => σ 0 ≠ 0)
  have hSX_card : SX.card = 2 * (m * m.factorial) := by
    let φ : Bool × Equiv.Perm (Fin (m + 1)) → (V332 m → ℕ) := fun ⟨b, σ⟩ v =>
      match v with
      | Sum.inl 0 => 1
      | Sum.inl 1 => 0
      | Sum.inl 2 => if b then 1 else 0
      | Sum.inr (Sum.inl _) => (σ 0).val + 2
      | Sum.inr (Sum.inr (p, _)) => (σ p.succ).val + 2
    have hφ_inj : Set.InjOn φ (((Finset.univ : Finset Bool) ×ˢ permX) : Set _) := by
      rintro ⟨b1, σ1⟩ _ ⟨b2, σ2⟩ _ heq
      have hb : b1 = b2 := by
        have h := congrFun heq (Sum.inl 2)
        dsimp only [φ] at h
        cases b1 <;> cases b2 <;> simp_all
      have hσ : σ1 = σ2 := by
        ext x
        refine Fin.cases ?_ (fun p => ?_) x
        · have h := congrFun heq (Sum.inr (Sum.inl 0)); dsimp only [φ] at h; omega
        · have h := congrFun heq (Sum.inr (Sum.inr (p, 0))); dsimp only [φ] at h; omega
      exact Prod.ext hb hσ
    have hSX_eq : SX = ((Finset.univ : Finset Bool) ×ˢ permX).image φ := by
      ext f
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and, permX,
        Finset.mem_filter, SX]
      constructor
      · intro hf
        obtain ⟨h01, hoth⟩ := hdetail f hf.1 (Sum.inl 0) hf.2
        have hfL : ∀ v, f v ∈ L332 m v := (mem_listColorings.mp hf.1).1
        have hfP : IsProperColoring (G332 m) f := (mem_listColorings.mp hf.1).2
        have hXmem : ∀ i : Fin 3, f (Sum.inl i) ∈ ({0, 1} : Finset ℕ) := fun i =>
          h01 ▸ Finset.mem_image.mpr ⟨Sum.inl i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
        have hX0 : f (Sum.inl 0) = 1 := by
          have h := hXmem 0; simp only [Finset.mem_insert, Finset.mem_singleton] at h
          exact h.resolve_left (fun h0 => by have := hfL (Sum.inl 0); simp [L332, h0] at this)
        have hX1 : f (Sum.inl 1) = 0 := by
          have h := hXmem 1; simp only [Finset.mem_insert, Finset.mem_singleton] at h
          exact h.resolve_right (fun h1 => by have := hfL (Sum.inl 1); simp [L332, h1] at this)
        have hX2 : f (Sum.inl 2) = 0 ∨ f (Sum.inl 2) = 1 := by
          simpa using hXmem 2
        let b : Bool := decide (f (Sum.inl 2) = 1)
        -- Build `σ : Equiv.Perm (Fin (m + 1))` from `f` on `Y` and `Z_0..Z_{m-1}`:
        let toQ : Fin (m + 1) → Fin 2 ⊕ Fin m := Fin.cases (Sum.inl 1) (fun p => Sum.inr p)
        have htoQ_ne : ∀ x, toQ x ≠ Sum.inl 0 := fun x => Fin.cases (by simp [toQ]) (fun _ => by simp [toQ]) x
        let g : Fin (m + 1) → Fin (m + 1) := fun x =>
          ⟨f (rep332 m (toQ x)) - 2, by have := (hoth (toQ x) (htoQ_ne x)).2; omega⟩
        have hg_inj : Function.Injective g := by
          intro x1 x2 heq
          by_contra hne
          have hqne : toQ x1 ≠ toQ x2 := by
            revert hne
            refine Fin.cases ?_ (fun p1 => ?_) x1 <;> refine Fin.cases ?_ (fun p2 => ?_) x2
            · intro h; exact absurd rfl h
            · intro _; simp [toQ]
            · intro _; simp [toQ]
            · intro h heq; exact h (congrArg Fin.succ (Sum.inr.inj heq))
          have h1 := (hoth (toQ x1) (htoQ_ne x1)).2.1
          have h2 := (hoth (toQ x2) (htoQ_ne x2)).2.1
          have hfeq : f (rep332 m (toQ x1)) = f (rep332 m (toQ x2)) := by
            have := congrArg Fin.val heq; dsimp only [g] at this; omega
          exact hfP (rep332 m (toQ x1)) (rep332 m (toQ x2))
            (by simp [G332, completeMultipartite, part332_rep332, hqne]) hfeq
        let σ : Equiv.Perm (Fin (m + 1)) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
        have hσ0 : σ 0 ≠ 0 := by
          intro h0
          have hval : (σ 0).val = 0 := congrArg Fin.val h0
          simp only [σ, Equiv.ofBijective_apply, g, toQ, Fin.cases_zero] at hval
          have hYge2 := (hoth (Sum.inl 1) (by simp)).2.1
          have hYeq2 : f (Sum.inr (Sum.inl 0)) = 2 := by dsimp [rep332] at hval hYge2; omega
          have hYcard1 := (hoth (Sum.inl 1) (by simp)).1
          have hY2_mem : f (Sum.inr (Sum.inl 2)) ∈ partColors332 m f (Sum.inl 1) :=
            Finset.mem_image.mpr ⟨Sum.inr (Sum.inl 2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
          have hY0_mem : f (Sum.inr (Sum.inl 0)) ∈ partColors332 m f (Sum.inl 1) :=
            Finset.mem_image.mpr ⟨Sum.inr (Sum.inl 0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
          have hY2eq : f (Sum.inr (Sum.inl 2)) = 2 :=
            (eq_of_card_eq_one hYcard1 hY2_mem hY0_mem).trans hYeq2
          have := hfL (Sum.inr (Sum.inl 2)); simp [L332, hY2eq] at this
        refine ⟨(b, σ), hσ0, ?_⟩
        funext v
        rcases v with i | (j | ⟨p, bt⟩)
        · fin_cases i
          · exact hX0.symm
          · exact hX1.symm
          · dsimp only [φ, b]; rcases hX2 with h | h <;> simp [h]
        · simp only [φ, σ, Equiv.ofBijective_apply, g, toQ, Fin.cases_zero]
          have hYge2 := (hoth (Sum.inl 1) (by simp)).2.1
          have hYcard1 := (hoth (Sum.inl 1) (by simp)).1
          have hYj : f (Sum.inr (Sum.inl j)) = f (rep332 m (Sum.inl 1)) :=
            eq_of_card_eq_one hYcard1
              (Finset.mem_image.mpr ⟨Sum.inr (Sum.inl j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
              (Finset.mem_image.mpr ⟨rep332 m (Sum.inl 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
          rw [hYj]; omega
        · simp only [φ, σ, Equiv.ofBijective_apply, g, toQ, Fin.cases_succ]
          have hZge2 := (hoth (Sum.inr p) (by simp)).2.1
          have hZcard1 := (hoth (Sum.inr p) (by simp)).1
          have hZp : f (Sum.inr (Sum.inr (p, bt))) = f (rep332 m (Sum.inr p)) :=
            eq_of_card_eq_one hZcard1
              (Finset.mem_image.mpr ⟨Sum.inr (Sum.inr (p, bt)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
              (Finset.mem_image.mpr ⟨rep332 m (Sum.inr p), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
          rw [hZp]; omega
      · rintro ⟨⟨b, σ⟩, hσ0, rfl⟩
        refine ⟨mem_listColorings.mpr ⟨?_, ?_⟩, ?_⟩
        · rintro (i | (j | ⟨p, bt⟩))
          · fin_cases i
            · simp [φ, L332]
            · simp [φ, L332]
            · dsimp only [φ, L332]; split_ifs <;> simp
          · dsimp only [φ, L332]
            rw [Finset.mem_erase, Finset.mem_range]
            have hne0 : (σ 0).val ≠ 0 := fun h => hσ0 (Fin.ext h)
            refine ⟨?_, by omega⟩
            fin_cases j <;> omega
          · dsimp only [φ, L332]
            rw [Finset.mem_erase, Finset.mem_range]
            exact ⟨by omega, by omega⟩
        · rintro (i1 | (j1 | ⟨p1, b1⟩)) (i2 | (j2 | ⟨p2, b2⟩)) huv
          · exact absurd rfl huv
          · fin_cases i1 <;> simp only [φ] <;> (try split_ifs) <;> omega
          · fin_cases i1 <;> simp only [φ] <;> (try split_ifs) <;> omega
          · fin_cases i2 <;> simp only [φ] <;> (try split_ifs) <;> omega
          · exact absurd rfl huv
          · dsimp only [φ]; intro heq
            have : σ 0 = σ p2.succ := Fin.ext (by omega)
            exact Fin.succ_ne_zero p2 (σ.injective this).symm
          · fin_cases i2 <;> simp only [φ] <;> (try split_ifs) <;> omega
          · dsimp only [φ]; intro heq
            have : σ p1.succ = σ 0 := Fin.ext (by omega)
            exact Fin.succ_ne_zero p1 (σ.injective this)
          · have hpne : p1 ≠ p2 := fun h => huv (by simp [part332, h])
            dsimp only [φ]; intro heq
            exact hpne (Fin.succ_inj.mp (σ.injective (Fin.ext (by omega))))
        · have hsub : ({0, 1} : Finset ℕ) ⊆ partColors332 m (φ (b, σ)) (Sum.inl 0) := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact Finset.mem_image.mpr ⟨Sum.inl 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
            · exact Finset.mem_image.mpr ⟨Sum.inl 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
          exact le_trans (by rw [Finset.card_pair (by decide)]) (Finset.card_le_card hsub)
    rw [hSX_eq, Finset.card_image_of_injOn (by simpa [Finset.coe_product] using hφ_inj), Finset.card_product,
        Finset.card_univ, Fintype.card_bool, card_perm_zero_ne_zero m]
  -- Count `SY.card = 2 * (m * m!)` by swapping `X` and `Y`!
  have hSY_card : SY.card = 2 * (m * m.factorial) := by
    let swapXY : V332 m → V332 m := fun v => match v with
      | Sum.inl i => Sum.inr (Sum.inl i)
      | Sum.inr (Sum.inl j) => Sum.inl j
      | Sum.inr (Sum.inr p) => Sum.inr (Sum.inr p)
    have hswap_invol : ∀ v, swapXY (swapXY v) = v := by rintro (i | (j | p)) <;> rfl
    have hswap_L : ∀ v, L332 m (swapXY v) = L332 m v := by rintro (i | (j | p)) <;> rfl
    have hswap_part : ∀ v, part332 m (swapXY v) = match part332 m v with
      | Sum.inl 0 => Sum.inl 1 | Sum.inl 1 => Sum.inl 0 | Sum.inr p => Sum.inr p := by
      rintro (i | (j | p)) <;> rfl
    let act : (V332 m → ℕ) → (V332 m → ℕ) := fun f => f ∘ swapXY
    have hact_inj : Function.Injective act := fun f1 f2 h => by
      funext v; have := congrFun h (swapXY v); dsimp [act] at this; rwa [hswap_invol] at this
    have hSY_eq : SY = SX.image act := by
      ext f; simp only [Finset.mem_image]
      constructor
      · intro hf
        refine ⟨act f, ?_, by funext v; simp [act, hswap_invol]⟩
        simp only [SX, SY, Finset.mem_filter] at hf ⊢
        refine ⟨mem_listColorings.mpr ⟨?_, ?_⟩, ?_⟩
        · intro v; rw [← hswap_L v]; exact (mem_listColorings.mp hf.1).1 (swapXY v)
        · intro u v huv; apply (mem_listColorings.mp hf.1).2 (swapXY u) (swapXY v)
          simp only [G332, completeMultipartite, hswap_part]
          rcases u with i1 | (j1 | p1) <;> rcases v with i2 | (j2 | p2) <;>
            simp [G332, completeMultipartite, part332] at huv ⊢; exact huv
        · have heq : partColors332 m (act f) (Sum.inl 0) = partColors332 m f (Sum.inl 1) := by
            ext c; simp only [partColors332, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨v, hv, rfl⟩; refine ⟨swapXY v, ?_, rfl⟩
              rw [hswap_part, hv]
            · rintro ⟨v, hv, rfl⟩; refine ⟨swapXY v, ?_, by simp [act, hswap_invol]⟩
              rw [hswap_part, hv]
          rw [heq]; exact hf.2
      · rintro ⟨g, hg, rfl⟩
        simp only [SX, SY, Finset.mem_filter] at hg ⊢
        refine ⟨mem_listColorings.mpr ⟨?_, ?_⟩, ?_⟩
        · intro v; rw [← hswap_L v]; exact (mem_listColorings.mp hg.1).1 (swapXY v)
        · intro u v huv; apply (mem_listColorings.mp hg.1).2 (swapXY u) (swapXY v)
          simp only [G332, completeMultipartite, hswap_part]
          rcases u with i1 | (j1 | p1) <;> rcases v with i2 | (j2 | p2) <;>
            simp [G332, completeMultipartite, part332] at huv ⊢; exact huv
        · have heq : partColors332 m (act g) (Sum.inl 1) = partColors332 m g (Sum.inl 0) := by
            ext c; simp only [partColors332, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨v, hv, rfl⟩; refine ⟨swapXY v, ?_, rfl⟩
              rw [hswap_part, hv]
            · rintro ⟨v, hv, rfl⟩; refine ⟨swapXY v, ?_, by simp [act, hswap_invol]⟩
              rw [hswap_part, hv]
          rw [heq]; exact hg.2
    rw [hSY_eq, Finset.card_image_of_injective _ hact_inj, hSX_card]
  -- Count `(SZ p0).card = (m - 1) * m!` for each `p0 : Fin m`:
  have hSZ_card : ∀ p0 : Fin m, (SZ p0).card = (m - 1) * m.factorial := by
    intro p0
    let permZ := Finset.univ.filter (fun σ : Equiv.Perm (Fin (m + 1)) =>
      σ 0 ≠ 0 ∧ σ ⟨1, by omega⟩ ≠ 0)
    -- Map `Fin (m + 1)` to the `m + 1` parts other than `Sum.inr p0`:
    -- `0 ↦ X`, `1 ↦ Y`, `k + 2 ↦ Z (p0.succAbove k)` (via `Fin m ≃ Fin (m - 1 + 1)`!)
    obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    subst hm'
    let toQ : Fin (m' + 2) → Fin 2 ⊕ Fin (m' + 1) := fun x =>
      if h0 : x.val = 0 then Sum.inl 0
      else if h1 : x.val = 1 then Sum.inl 1
      else Sum.inr (p0.succAbove ⟨x.val - 2, by omega⟩)
    let toPrev : ∀ p : Fin (m' + 1), p ≠ p0 → Fin m' := fun p hp =>
      Classical.choose (Fin.exists_succAbove_eq hp)
    have htoPrev : ∀ (p : Fin (m' + 1)) (hp : p ≠ p0), p0.succAbove (toPrev p hp) = p :=
      fun p hp => Classical.choose_spec (Fin.exists_succAbove_eq hp)
    have htoQ_ne : ∀ x, toQ x ≠ Sum.inr p0 := by
      intro x; dsimp only [toQ]; split_ifs
      · simp
      · simp
      · intro h; exact Fin.succAbove_ne p0 _ (Sum.inr.inj h)
    have htoQ_inj : Function.Injective toQ := by
      intro x1 x2 heq
      dsimp only [toQ] at heq
      split_ifs at heq with h10 h20 h21 h11 h20' h21' h20'' h21''
      all_goals first
        | (ext; omega)
        | (simp at heq; try (ext; omega))
    let φ : Equiv.Perm (Fin (m' + 2)) → (V332 (m' + 1) → ℕ) := fun σ v =>
      match v with
      | Sum.inl _ => (σ 0).val + 2
      | Sum.inr (Sum.inl _) => (σ ⟨1, by omega⟩).val + 2
      | Sum.inr (Sum.inr (p, bt)) =>
          if hp : p = p0 then if bt = 0 then 1 else 0
          else (σ ⟨(toPrev p hp).val + 2, by omega⟩).val + 2
    have hφ_inj : Set.InjOn φ (permZ : Set _) := by
      intro σ1 _ σ2 _ heq
      ext x
      by_cases h0 : x.val = 0
      · have hx : x = 0 := Fin.ext h0; subst hx
        have h := congrFun heq (Sum.inl 0); dsimp only [φ] at h; omega
      · by_cases h1 : x.val = 1
        · have hx : x = ⟨1, by omega⟩ := Fin.ext h1; rw [hx]
          have h := congrFun heq (Sum.inr (Sum.inl 0)); dsimp only [φ] at h; omega
        · let k : Fin m' := ⟨x.val - 2, by omega⟩
          have h := congrFun heq (Sum.inr (Sum.inr (p0.succAbove k, 0)))
          dsimp only [φ] at h
          rw [dif_neg (Fin.succAbove_ne p0 k), dif_neg (Fin.succAbove_ne p0 k)] at h
          have hk : toPrev (p0.succAbove k) (Fin.succAbove_ne p0 k) = k :=
            p0.succAbove_right_injective (htoPrev (p0.succAbove k) (Fin.succAbove_ne p0 k))
          have hx : (⟨(toPrev (p0.succAbove k) (Fin.succAbove_ne p0 k)).val + 2, by omega⟩ : Fin (m' + 2)) = x := by
            ext; dsimp; rw [hk]; dsimp [k]; omega
          rw [hx] at h; omega
    have hSZ_eq : SZ p0 = permZ.image φ := by
      ext f
      simp only [Finset.mem_image, permZ, Finset.mem_filter, Finset.mem_univ, true_and, SZ]
      constructor
      · intro hf
        obtain ⟨h01, hoth⟩ := hdetail f hf.1 (Sum.inr p0) hf.2
        have hfL : ∀ v, f v ∈ L332 (m' + 1) v := (mem_listColorings.mp hf.1).1
        have hfP : IsProperColoring (G332 (m' + 1)) f := (mem_listColorings.mp hf.1).2
        have hZmem : ∀ bt : Fin 2, f (Sum.inr (Sum.inr (p0, bt))) ∈ ({0, 1} : Finset ℕ) := fun bt =>
          h01 ▸ Finset.mem_image.mpr ⟨Sum.inr (Sum.inr (p0, bt)),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
        have hZ0 : f (Sum.inr (Sum.inr (p0, 0))) = 1 := by
          have h := hZmem 0; simp only [Finset.mem_insert, Finset.mem_singleton] at h
          exact h.resolve_left (fun h0 => by have := hfL (Sum.inr (Sum.inr (p0, 0))); simp [L332, h0] at this)
        have hZ1 : f (Sum.inr (Sum.inr (p0, 1))) = 0 := by
          have h := hZmem 1; simp only [Finset.mem_insert, Finset.mem_singleton] at h
          exact h.resolve_right (fun h1 => by have := hfL (Sum.inr (Sum.inr (p0, 1))); simp [L332, h1] at this)
        let g : Fin (m' + 2) → Fin (m' + 2) := fun x =>
          ⟨f (rep332 (m' + 1) (toQ x)) - 2, by have := (hoth (toQ x) (htoQ_ne x)).2; omega⟩
        have hg_inj : Function.Injective g := by
          intro x1 x2 heq
          by_contra hne
          have hqne : toQ x1 ≠ toQ x2 := fun h => hne (htoQ_inj h)
          have h1 := (hoth (toQ x1) (htoQ_ne x1)).2.1
          have h2 := (hoth (toQ x2) (htoQ_ne x2)).2.1
          have hfeq : f (rep332 (m' + 1) (toQ x1)) = f (rep332 (m' + 1) (toQ x2)) := by
            have := congrArg Fin.val heq; dsimp only [g] at this; omega
          exact hfP (rep332 (m' + 1) (toQ x1)) (rep332 (m' + 1) (toQ x2))
            (by simp [G332, completeMultipartite, part332_rep332, hqne]) hfeq
        let σ : Equiv.Perm (Fin (m' + 2)) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
        have hσ0 : σ 0 ≠ 0 := by
          intro h0
          have hval : (σ 0).val = 0 := congrArg Fin.val h0
          simp only [σ, Equiv.ofBijective_apply, g, toQ] at hval
          have hXge2 := (hoth (Sum.inl 0) (by simp)).2.1
          have hXeq2 : f (Sum.inl 0) = 2 := by simp [rep332] at hval hXge2; omega
          have hXcard1 := (hoth (Sum.inl 0) (by simp)).1
          have hX2eq : f (Sum.inl 2) = 2 :=
            (eq_of_card_eq_one hXcard1
              (Finset.mem_image.mpr ⟨Sum.inl 2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
              (Finset.mem_image.mpr ⟨Sum.inl 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)).trans hXeq2
          have := hfL (Sum.inl 2); simp [L332, hX2eq] at this
        have hσ1 : σ ⟨1, by omega⟩ ≠ 0 := by
          intro h0
          have hval : (σ ⟨1, by omega⟩).val = 0 := congrArg Fin.val h0
          simp only [σ, Equiv.ofBijective_apply, g, toQ] at hval
          have hYge2 := (hoth (Sum.inl 1) (by simp)).2.1
          have hYeq2 : f (Sum.inr (Sum.inl 0)) = 2 := by simp [rep332] at hval hYge2; omega
          have hYcard1 := (hoth (Sum.inl 1) (by simp)).1
          have hY2eq : f (Sum.inr (Sum.inl 2)) = 2 :=
            (eq_of_card_eq_one hYcard1
              (Finset.mem_image.mpr ⟨Sum.inr (Sum.inl 2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
              (Finset.mem_image.mpr ⟨Sum.inr (Sum.inl 0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)).trans hYeq2
          have := hfL (Sum.inr (Sum.inl 2)); simp [L332, hY2eq] at this
        refine ⟨σ, ⟨hσ0, hσ1⟩, ?_⟩
        funext v
        rcases v with i | (j | ⟨p, bt⟩)
        · simp only [φ, σ, Equiv.ofBijective_apply, g]
          have hXge2 := (hoth (Sum.inl 0) (by simp)).2.1
          have hXcard1 := (hoth (Sum.inl 0) (by simp)).1
          have hXi : f (Sum.inl i) = f (rep332 (m' + 1) (Sum.inl 0)) :=
            eq_of_card_eq_one hXcard1
              (Finset.mem_image.mpr ⟨Sum.inl i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
              (Finset.mem_image.mpr ⟨rep332 (m' + 1) (Sum.inl 0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
          have h0 : toQ 0 = Sum.inl 0 := by simp [toQ]
          rw [h0, hXi]; omega
        · simp only [φ, σ, Equiv.ofBijective_apply, g]
          have hYge2 := (hoth (Sum.inl 1) (by simp)).2.1
          have hYcard1 := (hoth (Sum.inl 1) (by simp)).1
          have hYj : f (Sum.inr (Sum.inl j)) = f (rep332 (m' + 1) (Sum.inl 1)) :=
            eq_of_card_eq_one hYcard1
              (Finset.mem_image.mpr ⟨Sum.inr (Sum.inl j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
              (Finset.mem_image.mpr ⟨rep332 (m' + 1) (Sum.inl 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
          have h1 : toQ ⟨1, by omega⟩ = Sum.inl 1 := by simp [toQ]
          rw [h1, hYj]; omega
        · dsimp only [φ]
          split_ifs with hp hbt
          · subst hp; subst hbt; exact hZ0.symm
          · subst hp; have : bt = 1 := Fin.ext (by omega); subst this; exact hZ1.symm
          · simp only [σ, Equiv.ofBijective_apply, g]
            have hq_eq : toQ ⟨(toPrev p hp).val + 2, by omega⟩ = Sum.inr p := by
              simp [toQ, htoPrev p hp]
            rw [hq_eq]
            have hZge2 := (hoth (Sum.inr p) (fun h => hp (Sum.inr.inj h))).2.1
            have hZcard1 := (hoth (Sum.inr p) (fun h => hp (Sum.inr.inj h))).1
            have hZp : f (Sum.inr (Sum.inr (p, bt))) = f (rep332 (m' + 1) (Sum.inr p)) :=
              eq_of_card_eq_one hZcard1
                (Finset.mem_image.mpr ⟨Sum.inr (Sum.inr (p, bt)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
                (Finset.mem_image.mpr ⟨rep332 (m' + 1) (Sum.inr p), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
            rw [hZp]; omega
      · rintro ⟨σ, ⟨hσ0, hσ1⟩, rfl⟩
        refine ⟨mem_listColorings.mpr ⟨?_, ?_⟩, ?_⟩
        · rintro (i | (j | ⟨p, bt⟩))
          · dsimp only [φ, L332]; rw [Finset.mem_erase, Finset.mem_range]
            have hne0 : (σ 0).val ≠ 0 := fun h => hσ0 (Fin.ext h)
            exact ⟨by fin_cases i <;> omega, by omega⟩
          · dsimp only [φ, L332]; rw [Finset.mem_erase, Finset.mem_range]
            have hne0 : (σ ⟨1, by omega⟩).val ≠ 0 := fun h => hσ1 (Fin.ext h)
            exact ⟨by fin_cases j <;> omega, by omega⟩
          · dsimp only [φ, L332]; split_ifs with hp hbt
            · subst hbt; simp
            · have : bt = 1 := Fin.ext (by omega); subst this; simp
            · rw [Finset.mem_erase, Finset.mem_range]; exact ⟨by omega, by omega⟩
        · rintro (i1 | (j1 | ⟨p1, b1⟩)) (i2 | (j2 | ⟨p2, b2⟩)) huv
          · exact absurd rfl huv
          · dsimp only [φ]; intro heq
            have : (0 : Fin (m' + 2)) = ⟨1, by omega⟩ := σ.injective (Fin.ext (by omega))
            have : (0 : ℕ) = 1 := congrArg Fin.val this; omega
          · dsimp only [φ]; split_ifs with hp2 hbt2
            · omega
            · omega
            · intro heq
              have : (0 : Fin (m' + 2)) = ⟨(toPrev p2 hp2).val + 2, by omega⟩ := σ.injective (Fin.ext (by omega))
              have : (0 : ℕ) = (toPrev p2 hp2).val + 2 := congrArg Fin.val this; omega
          · dsimp only [φ]; intro heq
            have : (⟨1, by omega⟩ : Fin (m' + 2)) = 0 := σ.injective (Fin.ext (by omega))
            have : (1 : ℕ) = 0 := congrArg Fin.val this; omega
          · exact absurd rfl huv
          · dsimp only [φ]; split_ifs with hp2 hbt2
            · omega
            · omega
            · intro heq
              have : (⟨1, by omega⟩ : Fin (m' + 2)) = ⟨(toPrev p2 hp2).val + 2, by omega⟩ := σ.injective (Fin.ext (by omega))
              have : (1 : ℕ) = (toPrev p2 hp2).val + 2 := congrArg Fin.val this; omega
          · dsimp only [φ]; split_ifs with hp1 hbt1
            · omega
            · omega
            · intro heq
              have : (⟨(toPrev p1 hp1).val + 2, by omega⟩ : Fin (m' + 2)) = 0 := σ.injective (Fin.ext (by omega))
              have : (toPrev p1 hp1).val + 2 = 0 := congrArg Fin.val this; omega
          · dsimp only [φ]; split_ifs with hp1 hbt1
            · omega
            · omega
            · intro heq
              have : (⟨(toPrev p1 hp1).val + 2, by omega⟩ : Fin (m' + 2)) = ⟨1, by omega⟩ := σ.injective (Fin.ext (by omega))
              have : (toPrev p1 hp1).val + 2 = 1 := congrArg Fin.val this; omega
          · have hpne : p1 ≠ p2 := fun h => huv (by simp [part332, h])
            dsimp only [φ]
            by_cases hp1 : p1 = p0 <;> by_cases hp2 : p2 = p0 <;> simp only [hp1, hp2, ↓reduceDIte]
            · exact absurd (hp1.trans hp2.symm) hpne
            · split_ifs <;> omega
            · split_ifs <;> omega
            · intro heq
              have hfin : (⟨(toPrev p1 hp1).val + 2, by omega⟩ : Fin (m' + 2)) =
                  ⟨(toPrev p2 hp2).val + 2, by omega⟩ := σ.injective (Fin.ext (by omega))
              have hval : toPrev p1 hp1 = toPrev p2 hp2 := Fin.ext (by have := congrArg Fin.val hfin; dsimp at this; omega)
              have h1 := congrArg p0.succAbove hval
              rw [htoPrev p1 hp1, htoPrev p2 hp2] at h1
              exact hpne h1
        · have hsub : ({0, 1} : Finset ℕ) ⊆ partColors332 (m' + 1) (φ σ) (Sum.inr p0) := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact Finset.mem_image.mpr ⟨Sum.inr (Sum.inr (p0, 1)),
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, by simp [φ]⟩
            · exact Finset.mem_image.mpr ⟨Sum.inr (Sum.inr (p0, 0)),
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, by simp [φ]⟩
          exact le_trans (by rw [Finset.card_pair (by decide)]) (Finset.card_le_card hsub)
    rw [hSZ_eq, Finset.card_image_of_injOn hφ_inj, card_perm_zero_one_ne_zero (m' + 1) (by omega)]
  -- Sum the 3 pieces: `2*m*m! + 2*m*m! + m*(m-1)*m! = (m+2)! - 2*m!`!
  change LC.card = (m + 2).factorial - 2 * m.factorial
  rw [hLC_card, hSX_card, hSY_card]
  simp only [hSZ_card, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hfact : (m + 2).factorial = (m + 2) * (m + 1) * m.factorial := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; ring
  rw [hfact]
  cases m with
  | zero => omega
  | succ k =>
    have hsub1 : k + 1 - 1 = k := by omega
    rw [hsub1]
    have hEq : (k + 1 + 2) * (k + 1 + 1) * (k + 1).factorial =
        2 * ((k + 1) * (k + 1).factorial) + 2 * ((k + 1) * (k + 1).factorial) +
        (k + 1) * (k * (k + 1).factorial) + 2 * (k + 1).factorial := by ring
    omega

/-- `G332 m` is NOT weakly enumeratively chromatic-choosable for any `m ≥ 1`. -/
theorem not_isWeaklyECC_G332 (m : ℕ) (hm : 1 ≤ m) :
    ¬ IsWeaklyECC (G332 m) (m + 2) := by
  intro hwecc
  have hle := hwecc.2 (L332 m) (L332_card m)
  rw [chromPoly_G332 m, listColorCount_G332_L332 m hm] at hle
  have hpos : 0 < m.factorial := Nat.factorial_pos m
  have hfact : (m + 2).factorial = (m + 2) * (m + 1) * m.factorial := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; ring
  have h2lt : 2 * m.factorial < (m + 2).factorial := by
    rw [hfact]; exact Nat.mul_lt_mul_of_pos_right (by nlinarith) hpos
  omega

/-! ## Part 6: Base Case `k = 2` (`Θ(2, 2, 4)`)

Following Thomassen (2009) and Allred–Mudrock (2026, Lemma 13), `Θ(2, 2, 4)` (7 vertices, 8 edges)
is chromatic-choosable with `χ = 2`, `P(Θ(2, 2, 4), 2) = 2`, and admits a 2-assignment `L_theta224`
with `P(Θ(2, 2, 4), L_theta224) = 1 < 2`.
-/

/-- Adjacency predicate for `Θ(2, 2, 4)` on `Fin 7` (endpoints `0, 2`; length-2 paths `0-1-2` and
`0-3-2`; length-4 path `0-4-5-6-2`). -/
def theta224Adj (u v : Fin 7) : Bool :=
  (u == 0 && (v == 1 || v == 3 || v == 4)) ||
  (u == 1 && (v == 0 || v == 2)) ||
  (u == 2 && (v == 1 || v == 3 || v == 6)) ||
  (u == 3 && (v == 0 || v == 2)) ||
  (u == 4 && (v == 0 || v == 5)) ||
  (u == 5 && (v == 4 || v == 6)) ||
  (u == 6 && (v == 5 || v == 2))

/-- The theta graph `Θ(2, 2, 4)` as a `SimpleGraph (Fin 7)`. -/
def theta224 : SimpleGraph (Fin 7) where
  Adj u v := theta224Adj u v = true
  symm := ⟨fun u v h => by fin_cases u <;> fin_cases v <;> simp_all [theta224Adj]⟩
  loopless := ⟨fun u => by fin_cases u <;> decide⟩

/-- `χ(Θ(2, 2, 4)) = 2`. -/
theorem chromaticNumber_theta224 : IsChromaticNumber theta224 2 := by
  refine ⟨?_, ?_⟩
  · refine ⟨fun v => if v == 0 || v == 2 || v == 5 then 0 else 1, ?_, ?_⟩
    · intro v; fin_cases v <;> decide
    · intro u v huv; fin_cases u <;> fin_cases v <;> simp_all [theta224, theta224Adj]
  · intro m hm ⟨f, hfR, hfP⟩
    have h01 : theta224.Adj 0 1 := by simp [theta224, theta224Adj]
    have h0 := Finset.mem_range.mp (hfR 0)
    have h1 := Finset.mem_range.mp (hfR 1)
    have hne := hfP 0 1 h01
    omega

/-- Self-contained proof that `Θ(2, 2, 4)` is 2-choosable. -/
theorem choosable_theta224 : IsChoosable theta224 2 := by
  classical
  intro L hL
  -- Helper: if `(c0, c2) ∈ L 0 × L 2` avoids killing `1, 3` and extends to path `4-5-6`, we win!
  have hwin : ∀ c0 ∈ L 0, ∀ c2 ∈ L 2,
      ¬ L 1 ⊆ {c0, c2} → ¬ L 3 ⊆ {c0, c2} →
      (∃ a ∈ L 4, a ≠ c0 ∧ ∃ b ∈ L 6, b ≠ c2 ∧ ∃ d ∈ L 5, d ≠ a ∧ d ≠ b) →
      IsListColorable theta224 L := by
    intro c0 hc0 c2 hc2 h1 h3 ⟨a, haL, ha0, b, hbL, hb2, d, hdL, hda, hdb⟩
    obtain ⟨c1, hc1L, hc1n⟩ := Finset.not_subset.mp h1
    obtain ⟨c3, hc3L, hc3n⟩ := Finset.not_subset.mp h3
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc1n hc3n
    let f : Fin 7 → ℕ := ![c0, c1, c2, c3, a, d, b]
    refine ⟨f, ?_, ?_⟩
    · intro v; fin_cases v <;> simpa [f]
    · intro u v huv
      fin_cases u <;> fin_cases v <;> simp [theta224, theta224Adj] at huv
      all_goals simp only [f]
      · exact Ne.symm hc1n.1
      · exact Ne.symm hc3n.1
      · exact ha0.symm
      · exact hc1n.1
      · exact hc1n.2
      · exact Ne.symm hc1n.2
      · exact Ne.symm hc3n.2
      · exact hb2.symm
      · exact hc3n.1
      · exact hc3n.2
      · exact ha0
      · exact hda.symm
      · exact hda
      · exact hdb
      · exact hb2
      · exact hdb.symm
  -- Helper: if `(c0, c2)` fails to extend to path `4-5-6`, then `L 4 = {c0, a}`, `L 6 = {c2, b}`,
  -- `L 5 = {a, b}` with `a ≠ b`, `c0 ≠ a`, `c2 ≠ b`!
  have hpath_fail : ∀ c0 c2,
      ¬ (∃ a ∈ L 4, a ≠ c0 ∧ ∃ b ∈ L 6, b ≠ c2 ∧ ∃ d ∈ L 5, d ≠ a ∧ d ≠ b) →
      ∃ a b : ℕ, a ≠ b ∧ c0 ≠ a ∧ c2 ≠ b ∧
        L 4 = {c0, a} ∧ L 6 = {c2, b} ∧ L 5 = {a, b} := by
    intro c0 c2 hfail
    have h4pos : 0 < ((L 4).erase c0).card := by
      have := hL 4; have := Finset.pred_card_le_card_erase (s := L 4) (a := c0); omega
    have h6pos : 0 < ((L 6).erase c2).card := by
      have := hL 6; have := Finset.pred_card_le_card_erase (s := L 6) (a := c2); omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp h4pos
    obtain ⟨b, hb⟩ := Finset.card_pos.mp h6pos
    rw [Finset.mem_erase] at ha hb
    have h5sub : ∀ a' ∈ (L 4).erase c0, ∀ b' ∈ (L 6).erase c2, L 5 ⊆ {a', b'} := by
      intro a' ha' b' hb' d hd
      rw [Finset.mem_erase] at ha' hb'
      by_contra hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact hfail ⟨a', ha'.2, ha'.1, b', hb'.2, hb'.1, d, hd, hnot.1, hnot.2⟩
    have h5ab : L 5 ⊆ {a, b} := h5sub a (Finset.mem_erase.mpr ha) b (Finset.mem_erase.mpr hb)
    have hab : a ≠ b := by
      rintro rfl
      have hle := Finset.card_le_card h5ab; have := hL 5; simp at hle; omega
    have h5eq : L 5 = {a, b} :=
      Finset.eq_of_subset_of_card_le h5ab (by rw [Finset.card_pair hab]; exact hL 5)
    have h4erase : (L 4).erase c0 = {a} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨Finset.mem_erase.mpr ha, fun a' ha' => ?_⟩
      by_contra hne
      have h5a' : L 5 ⊆ {a', b} := h5sub a' ha' b (Finset.mem_erase.mpr hb)
      have ha_in : a ∈ ({a', b} : Finset ℕ) := h5a' (by rw [h5eq]; simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in
      rcases ha_in with rfl | rfl
      · exact hne rfl
      · exact hab rfl
    have hc0_in4 : c0 ∈ L 4 := by
      by_contra hnot
      rw [Finset.erase_eq_of_notMem hnot] at h4erase
      have := hL 4; rw [h4erase] at this; simp at this
    have h4eq : L 4 = {c0, a} := by
      rw [← Finset.insert_erase hc0_in4, h4erase]
    have h6erase : (L 6).erase c2 = {b} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨Finset.mem_erase.mpr hb, fun b' hb' => ?_⟩
      by_contra hne
      have h5b' : L 5 ⊆ {a, b'} := h5sub a (Finset.mem_erase.mpr ha) b' hb'
      have hb_in : b ∈ ({a, b'} : Finset ℕ) := h5b' (by rw [h5eq]; simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb_in
      rcases hb_in with rfl | rfl
      · exact hab rfl
      · exact hne rfl
    have hc2_in6 : c2 ∈ L 6 := by
      by_contra hnot
      rw [Finset.erase_eq_of_notMem hnot] at h6erase
      have := hL 6; rw [h6erase] at this; simp at this
    have h6eq : L 6 = {c2, b} := by
      rw [← Finset.insert_erase hc2_in6, h6erase]
    exact ⟨a, b, hab, ha.1.symm, hb.1.symm, h4eq, h6eq, h5eq⟩
  -- Case split: do `L 0` and `L 2` share a color?
  by_cases hshare : ∃ c, c ∈ L 0 ∧ c ∈ L 2
  · obtain ⟨c, hc0, hc2⟩ := hshare
    by_cases hcc : ∃ a ∈ L 4, a ≠ c ∧ ∃ b ∈ L 6, b ≠ c ∧ ∃ d ∈ L 5, d ≠ a ∧ d ≠ b
    · exact hwin c hc0 c hc2
        (fun hsub => by have h1 := Finset.card_le_card hsub; rw [Finset.pair_eq_singleton] at h1; simp at h1; have := hL 1; omega)
        (fun hsub => by have h1 := Finset.card_le_card hsub; rw [Finset.pair_eq_singleton] at h1; simp at h1; have := hL 3; omega)
        hcc
    · obtain ⟨a, b, hab, hca, hcb, h4eq, h6eq, h5eq⟩ := hpath_fail c c hcc
      have hx_pos : 0 < ((L 0).erase c).card := by
        have := hL 0; have := Finset.pred_card_le_card_erase (s := L 0) (a := c); omega
      have hy_pos : 0 < ((L 2).erase c).card := by
        have := hL 2; have := Finset.pred_card_le_card_erase (s := L 2) (a := c); omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hx_pos
      obtain ⟨y, hy⟩ := Finset.card_pos.mp hy_pos
      rw [Finset.mem_erase] at hx hy
      -- All three pairs `(x, c)`, `(c, y)`, `(x, y)` extend to `4-5-6`!
      have hxc_456 : ∃ a' ∈ L 4, a' ≠ x ∧ ∃ b' ∈ L 6, b' ≠ c ∧ ∃ d ∈ L 5, d ≠ a' ∧ d ≠ b' :=
        ⟨c, by rw [h4eq]; simp, hx.1.symm, b, by rw [h6eq]; simp, hcb.symm,
          a, by rw [h5eq]; simp, hca.symm, hab⟩
      have hcy_456 : ∃ a' ∈ L 4, a' ≠ c ∧ ∃ b' ∈ L 6, b' ≠ y ∧ ∃ d ∈ L 5, d ≠ a' ∧ d ≠ b' :=
        ⟨a, by rw [h4eq]; simp, hca.symm, c, by rw [h6eq]; simp, hy.1.symm,
          b, by rw [h5eq]; simp, hab.symm, hcb.symm⟩
      have hxy_456 : ∃ a' ∈ L 4, a' ≠ x ∧ ∃ b' ∈ L 6, b' ≠ y ∧ ∃ d ∈ L 5, d ≠ a' ∧ d ≠ b' :=
        ⟨c, by rw [h4eq]; simp, hx.1.symm, c, by rw [h6eq]; simp, hy.1.symm,
          a, by rw [h5eq]; simp, hca.symm, hca.symm⟩
      by_cases hxy : x = y
      · subst hxy
        exact hwin x hx.2 x hy.2
          (fun hsub => by have h1 := Finset.card_le_card hsub; rw [Finset.pair_eq_singleton] at h1; simp at h1; have := hL 1; omega)
          (fun hsub => by have h1 := Finset.card_le_card hsub; rw [Finset.pair_eq_singleton] at h1; simp at h1; have := hL 3; omega)
          hxy_456
      · -- At least one of `{x, c}`, `{c, y}`, `{x, y}` does not contain `L 1` or `L 3`!
        by_cases h1 : ¬ L 1 ⊆ {x, c} ∧ ¬ L 3 ⊆ {x, c}
        · exact hwin x hx.2 c hc2 h1.1 h1.2 hxc_456
        · by_cases h2 : ¬ L 1 ⊆ {c, y} ∧ ¬ L 3 ⊆ {c, y}
          · exact hwin c hc0 y hy.2 h2.1 h2.2 hcy_456
          · by_cases h3 : ¬ L 1 ⊆ {x, y} ∧ ¬ L 3 ⊆ {x, y}
            · exact hwin x hx.2 y hy.2 h3.1 h3.2 hxy_456
            · exfalso
              have heq_of_sub : ∀ (v : Fin 7) (p q : ℕ), p ≠ q → L v ⊆ {p, q} → L v = {p, q} :=
                fun v p q hpq hsub => Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hpq]; exact hL v)
              push Not at h1 h2 h3
              have h1' : L 1 = {x, c} ∨ L 3 = {x, c} := by
                by_cases ha : L 1 ⊆ {x, c}
                · left; exact heq_of_sub 1 x c hx.1 ha
                · right; exact heq_of_sub 3 x c hx.1 (h1 ha)
              have h2' : L 1 = {c, y} ∨ L 3 = {c, y} := by
                by_cases ha : L 1 ⊆ {c, y}
                · left; exact heq_of_sub 1 c y hy.1.symm ha
                · right; exact heq_of_sub 3 c y hy.1.symm (h2 ha)
              have h3' : L 1 = {x, y} ∨ L 3 = {x, y} := by
                by_cases ha : L 1 ⊆ {x, y}
                · left; exact heq_of_sub 1 x y hxy ha
                · right; exact heq_of_sub 3 x y hxy (h3 ha)
              have hne12 : ({x, c} : Finset ℕ) ≠ {c, y} := fun h => by
                have : x ∈ ({c, y} : Finset ℕ) := h ▸ by simp
                simp at this; rcases this with rfl | rfl; exact hx.1 rfl; exact hxy rfl
              have hne13 : ({x, c} : Finset ℕ) ≠ {x, y} := fun h => by
                have : c ∈ ({x, y} : Finset ℕ) := h ▸ by simp
                simp at this; rcases this with rfl | rfl; exact hx.1 rfl; exact hy.1 rfl
              have hne23 : ({c, y} : Finset ℕ) ≠ {x, y} := fun h => by
                have : c ∈ ({x, y} : Finset ℕ) := h ▸ by simp
                simp at this; rcases this with rfl | rfl; exact hx.1 rfl; exact hy.1 rfl
              rcases h1' with h1' | h1' <;> rcases h2' with h2' | h2' <;> rcases h3' with h3' | h3'
              · exact hne12 (h1'.symm.trans h2')
              · exact hne12 (h1'.symm.trans h2')
              · exact hne13 (h1'.symm.trans h3')
              · exact hne23 (h2'.symm.trans h3')
              · exact hne23 (h2'.symm.trans h3')
              · exact hne13 (h1'.symm.trans h3')
              · exact hne12 (h1'.symm.trans h2')
              · exact hne12 (h1'.symm.trans h2')
  · -- `L 0` and `L 2` are disjoint!
    push Not at hshare
    obtain ⟨x1, hx1, x2, hx2, hx12⟩ := (Finset.one_lt_card (s := L 0)).mp (by have := hL 0; omega)
    obtain ⟨y1, hy1, y2, hy2, hy12⟩ := (Finset.one_lt_card (s := L 2)).mp (by have := hL 2; omega)
    let P : Finset (ℕ × ℕ) := ({x1, x2} : Finset ℕ) ×ˢ ({y1, y2} : Finset ℕ)
    have hP_card : P.card = 4 := by
      rw [Finset.card_product, Finset.card_pair hx12, Finset.card_pair hy12]
    have hP_mem : ∀ p ∈ P, p.1 ∈ L 0 ∧ p.2 ∈ L 2 := by
      intro p hp; rw [Finset.mem_product] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      exact ⟨by rcases hp.1 with rfl | rfl <;> assumption,
        by rcases hp.2 with rfl | rfl <;> assumption⟩
    have hpair_inj : Set.InjOn (fun p : ℕ × ℕ => ({p.1, p.2} : Finset ℕ)) (P : Set _) := by
      intro p1 hp1 p2 hp2 heq
      dsimp only at heq
      have h1 := hP_mem p1 hp1; have h2 := hP_mem p2 hp2
      have h1in : p1.1 ∈ ({p2.1, p2.2} : Finset ℕ) := heq ▸ by simp
      have h2in : p1.2 ∈ ({p2.1, p2.2} : Finset ℕ) := heq ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1in h2in
      have hp1eq : p1.1 = p2.1 := h1in.resolve_right (fun h => hshare p1.1 h1.1 (h ▸ h2.2))
      have hp2eq : p1.2 = p2.2 := h2in.resolve_left (fun h => hshare p2.1 h2.1 (h ▸ h1.2))
      exact Prod.ext hp1eq hp2eq
    -- At most 1 pair kills `L 1`, at most 1 kills `L 3`, and at most 1 fails on `4-5-6`!
    let B1 := P.filter (fun p => L 1 ⊆ {p.1, p.2})
    let B3 := P.filter (fun p => L 3 ⊆ {p.1, p.2})
    let B5 := P.filter (fun p => ¬ ∃ a ∈ L 4, a ≠ p.1 ∧ ∃ b ∈ L 6, b ≠ p.2 ∧ ∃ d ∈ L 5, d ≠ a ∧ d ≠ b)
    have hB1_le1 : B1.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro p1 hp1 p2 hp2
      simp only [B1, Finset.mem_filter] at hp1 hp2
      have hne1 : p1.1 ≠ p1.2 := fun h => hshare p1.1 (hP_mem p1 hp1.1).1 (h ▸ (hP_mem p1 hp1.1).2)
      have hne2 : p2.1 ≠ p2.2 := fun h => hshare p2.1 (hP_mem p2 hp2.1).1 (h ▸ (hP_mem p2 hp2.1).2)
      have heq1 : L 1 = {p1.1, p1.2} := Finset.eq_of_subset_of_card_le hp1.2 (by rw [Finset.card_pair hne1]; exact hL 1)
      have heq2 : L 1 = {p2.1, p2.2} := Finset.eq_of_subset_of_card_le hp2.2 (by rw [Finset.card_pair hne2]; exact hL 1)
      exact hpair_inj hp1.1 hp2.1 (heq1.symm.trans heq2)
    have hB3_le1 : B3.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro p1 hp1 p2 hp2
      simp only [B3, Finset.mem_filter] at hp1 hp2
      have hne1 : p1.1 ≠ p1.2 := fun h => hshare p1.1 (hP_mem p1 hp1.1).1 (h ▸ (hP_mem p1 hp1.1).2)
      have hne2 : p2.1 ≠ p2.2 := fun h => hshare p2.1 (hP_mem p2 hp2.1).1 (h ▸ (hP_mem p2 hp2.1).2)
      have heq1 : L 3 = {p1.1, p1.2} := Finset.eq_of_subset_of_card_le hp1.2 (by rw [Finset.card_pair hne1]; exact hL 3)
      have heq2 : L 3 = {p2.1, p2.2} := Finset.eq_of_subset_of_card_le hp2.2 (by rw [Finset.card_pair hne2]; exact hL 3)
      exact hpair_inj hp1.1 hp2.1 (heq1.symm.trans heq2)
    have hB5_le1 : B5.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro p1 hp1 p2 hp2
      simp only [B5, Finset.mem_filter] at hp1 hp2
      obtain ⟨a1, b1, hab1, hu1, hv1, h4_1, h6_1, h5_1⟩ := hpath_fail p1.1 p1.2 hp1.2
      obtain ⟨a2, b2, hab2, hu2, hv2, h4_2, h6_2, h5_2⟩ := hpath_fail p2.1 p2.2 hp2.2
      have h4eq : ({p1.1, a1} : Finset ℕ) = {p2.1, a2} := h4_1.symm.trans h4_2
      have h6eq : ({p1.2, b1} : Finset ℕ) = {p2.2, b2} := h6_1.symm.trans h6_2
      have h5eq : ({a1, b1} : Finset ℕ) = {a2, b2} := h5_1.symm.trans h5_2
      have hpair_eq_cases : ∀ {r1 s1 r2 s2 : ℕ}, r1 ≠ s1 → r2 ≠ s2 →
          ({r1, s1} : Finset ℕ) = {r2, s2} → (r1 = r2 ∧ s1 = s2) ∨ (r1 = s2 ∧ s1 = r2) := by
        intro r1 s1 r2 s2 h1 h2 h
        have hr1 : r1 ∈ ({r2, s2} : Finset ℕ) := h ▸ by simp
        have hs1 : s1 ∈ ({r2, s2} : Finset ℕ) := h ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr1 hs1
        rcases hr1 with rfl | rfl <;> rcases hs1 with rfl | rfl
        · exact absurd rfl h1
        · left; exact ⟨rfl, rfl⟩
        · right; exact ⟨rfl, rfl⟩
        · exact absurd rfl h1
      rcases hpair_eq_cases hu1 hu2 h4eq with ⟨hp1eq, haeq⟩ | ⟨hp1a2, ha1p2⟩ <;>
      rcases hpair_eq_cases hv1 hv2 h6eq with ⟨hp2eq, hbeq⟩ | ⟨hp2b2, hb1p2⟩
      · exact Prod.ext hp1eq hp2eq
      · -- `a1 = a2`, `b1 = p2.2`, `b2 = p1.2`, so `{a1, p2.2} = {a1, p1.2}` -> `p1.2 = p2.2`!
        subst haeq; subst hp2b2; subst hb1p2
        have hb : p2.2 ∈ ({a1, p1.2} : Finset ℕ) := h5eq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with h | h
        · exact absurd h.symm hab1
        · exact Prod.ext hp1eq h.symm
      · -- `b1 = b2`, `a1 = p2.1`, `a2 = p1.1`, so `{p2.1, b1} = {p1.1, b1}` -> `p1.1 = p2.1`!
        subst hbeq; subst hp1a2; subst ha1p2
        have ha : p2.1 ∈ ({p1.1, b1} : Finset ℕ) := h5eq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with h | h
        · exact Prod.ext h.symm hp2eq
        · exact absurd h hab1
      · -- `a1 = p2.1`, `a2 = p1.1`, `b1 = p2.2`, `b2 = p1.2`, so `{p2.1, p2.2} = {p1.1, p1.2}`!
        subst hp1a2; subst ha1p2; subst hp2b2; subst hb1p2
        exact hpair_inj hp1.1 hp2.1 h5eq.symm
    have hgood_ne : (P \ (B1 ∪ B3 ∪ B5)).Nonempty := by
      rw [← Finset.card_pos]
      have hsub : B1 ∪ B3 ∪ B5 ⊆ P := by
        intro p hp
        simp only [Finset.mem_union, B1, B3, B5, Finset.mem_filter] at hp
        rcases hp with (h | h) | h <;> exact h.1
      have hcard_un : (B1 ∪ B3 ∪ B5).card ≤ 3 := by
        calc (B1 ∪ B3 ∪ B5).card ≤ (B1 ∪ B3).card + B5.card := Finset.card_union_le _ _
          _ ≤ B1.card + B3.card + B5.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
          _ ≤ 3 := by omega
      have h1 := Finset.card_sdiff_add_card_inter P (B1 ∪ B3 ∪ B5)
      rw [Finset.inter_eq_right.mpr hsub, hP_card] at h1
      omega
    obtain ⟨p, hp⟩ := hgood_ne
    rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_union, not_or, not_or] at hp
    have hpL := hP_mem p hp.1
    have hnot1 : ¬ L 1 ⊆ {p.1, p.2} := fun h => hp.2.1.1 (Finset.mem_filter.mpr ⟨hp.1, h⟩)
    have hnot3 : ¬ L 3 ⊆ {p.1, p.2} := fun h => hp.2.1.2 (Finset.mem_filter.mpr ⟨hp.1, h⟩)
    have hok5 : ∃ a ∈ L 4, a ≠ p.1 ∧ ∃ b ∈ L 6, b ≠ p.2 ∧ ∃ d ∈ L 5, d ≠ a ∧ d ≠ b := by
      by_contra h; exact hp.2.2 (Finset.mem_filter.mpr ⟨hp.1, h⟩)
    exact hwin p.1 hpL.1 p.2 hpL.2 hnot1 hnot3 hok5

/-- `Θ(2, 2, 4)` is chromatic-choosable with chromatic number `2`. -/
theorem chromaticChoosable_theta224 : IsChromaticChoosable theta224 2 :=
  ⟨chromaticNumber_theta224, choosable_theta224⟩

/-- `P(Θ(2, 2, 4), 2) = 2`. -/
theorem chromPoly_theta224 : chromPoly theta224 2 = 2 := by
  classical
  unfold chromPoly listColorCount
  change (listColorings theta224 (fun _ => Finset.range 2)).card = 2
  let f0 : Fin 7 → ℕ := ![0, 1, 0, 1, 1, 0, 1]
  let f1 : Fin 7 → ℕ := ![1, 0, 1, 0, 0, 1, 0]
  have hne : f0 ≠ f1 := fun h => by have := congrFun h 0; simp [f0, f1] at this
  have heq : listColorings theta224 (fun _ => Finset.range 2) = {f0, f1} := by
    ext f
    simp only [mem_listColorings, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hfR, hfP⟩
      have hlt : ∀ v : Fin 7, f v < 2 := fun v => Finset.mem_range.mp (hfR v)
      have h01 := hfP 0 1 (by simp [theta224, theta224Adj])
      have h03 := hfP 0 3 (by simp [theta224, theta224Adj])
      have h04 := hfP 0 4 (by simp [theta224, theta224Adj])
      have h12 := hfP 1 2 (by simp [theta224, theta224Adj])
      have h45 := hfP 4 5 (by simp [theta224, theta224Adj])
      have h56 := hfP 5 6 (by simp [theta224, theta224Adj])
      have h0 := hlt 0; have h1 := hlt 1; have h2 := hlt 2; have h3 := hlt 3
      have h4 := hlt 4; have h5 := hlt 5; have h6 := hlt 6
      by_cases hf0 : f 0 = 0
      · left; funext v; fin_cases v <;> simp [f0] <;> omega
      · right; funext v; fin_cases v <;> simp [f1] <;> omega
    · rintro (rfl | rfl)
      · exact ⟨fun v => by fin_cases v <;> decide,
          fun u v huv => by fin_cases u <;> fin_cases v <;> simp_all [theta224, theta224Adj, f0]⟩
      · exact ⟨fun v => by fin_cases v <;> decide,
          fun u v huv => by fin_cases u <;> fin_cases v <;> simp_all [theta224, theta224Adj, f1]⟩
  rw [heq, Finset.card_pair hne]

/-- Thomassen's 2-assignment `L_theta224` on `Θ(2, 2, 4)` (shifted to colors `{0, 1, 2}`):
`0 ↦ {0, 2}, 1 ↦ {0, 1}, 2 ↦ {0, 1}, 3 ↦ {1, 2}, 4 ↦ {0, 2}, 5 ↦ {1, 2}, 6 ↦ {0, 1}`. -/
def L_theta224 : Fin 7 → Finset ℕ
  | 0 => {0, 2}
  | 1 => {0, 1}
  | 2 => {0, 1}
  | 3 => {1, 2}
  | 4 => {0, 2}
  | 5 => {1, 2}
  | 6 => {0, 1}

lemma L_theta224_card (v : Fin 7) : (L_theta224 v).card = 2 := by
  fin_cases v <;> decide

/-- `P(Θ(2, 2, 4), L_theta224) = 1`. -/
theorem listColorCount_theta224_L : listColorCount theta224 L_theta224 = 1 := by
  classical
  unfold listColorCount
  change (listColorings theta224 L_theta224).card = 1
  let fu : Fin 7 → ℕ := ![2, 1, 0, 1, 0, 2, 1]
  have heq : listColorings theta224 L_theta224 = {fu} := by
    ext f
    simp only [mem_listColorings, Finset.mem_singleton]
    constructor
    · rintro ⟨hfL, hfP⟩
      have h0 : f 0 = 0 ∨ f 0 = 2 := by simpa [L_theta224] using hfL 0
      have h1 : f 1 = 0 ∨ f 1 = 1 := by simpa [L_theta224] using hfL 1
      have h2 : f 2 = 0 ∨ f 2 = 1 := by simpa [L_theta224] using hfL 2
      have h3 : f 3 = 1 ∨ f 3 = 2 := by simpa [L_theta224] using hfL 3
      have h4 : f 4 = 0 ∨ f 4 = 2 := by simpa [L_theta224] using hfL 4
      have h5 : f 5 = 1 ∨ f 5 = 2 := by simpa [L_theta224] using hfL 5
      have h6 : f 6 = 0 ∨ f 6 = 1 := by simpa [L_theta224] using hfL 6
      have e01 := hfP 0 1 (by simp [theta224, theta224Adj])
      have e12 := hfP 1 2 (by simp [theta224, theta224Adj])
      have e03 := hfP 0 3 (by simp [theta224, theta224Adj])
      have e32 := hfP 3 2 (by simp [theta224, theta224Adj])
      have e04 := hfP 0 4 (by simp [theta224, theta224Adj])
      have e45 := hfP 4 5 (by simp [theta224, theta224Adj])
      have e56 := hfP 5 6 (by simp [theta224, theta224Adj])
      have e62 := hfP 6 2 (by simp [theta224, theta224Adj])
      funext v; fin_cases v <;> simp [fu] <;> omega
    · rintro rfl
      exact ⟨fun v => by fin_cases v <;> decide,
        fun u v huv => by fin_cases u <;> fin_cases v <;> simp_all [theta224, theta224Adj, fu]⟩
  rw [heq, Finset.card_singleton]

/-- `Θ(2, 2, 4)` is NOT weakly enumeratively chromatic-choosable. -/
theorem not_isWeaklyECC_theta224 : ¬ IsWeaklyECC theta224 2 := by
  intro hwecc
  have hle := hwecc.2 L_theta224 L_theta224_card
  rw [chromPoly_theta224, listColorCount_theta224_L] at hle
  omega

/-! ## Part 7: Affirmative Resolution of Allred–Mudrock (2026) Question 9 for All `k ≥ 2` -/

/-- **Main Theorem (Affirmative Resolution of Question 9 of Allred–Mudrock, EJC 33(4) 2026 #P4.6).**
For every integer `k ≥ 2`, there exists a finite simple graph `G` on `Fin n` such that `G` is
chromatic-choosable with `χ(G) = χ_ℓ(G) = k`, yet `G` is not weakly enumeratively
chromatic-choosable (`P_ℓ(G, k) < P(G, k)`). -/
theorem question9_all_k (k : ℕ) (hk : 2 ≤ k) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      IsChromaticChoosable G k ∧ ¬ IsWeaklyECC G k := by
  by_cases hk2 : k = 2
  · subst hk2
    exact ⟨7, theta224, chromaticChoosable_theta224, not_isWeaklyECC_theta224⟩
  · have hk3 : 3 ≤ k := by omega
    let m : ℕ := k - 2
    have hm1 : 1 ≤ m := by omega
    have hkm : m + 2 = k := by omega
    have hcard : Fintype.card (V332 m) = 2 * m + 6 := by simp [V332]; omega
    let e : V332 m ≃ Fin (2 * m + 6) := Fintype.equivFinOfCardEq hcard
    refine ⟨2 * m + 6, mapGraph (G332 m) e, ?_, ?_⟩
    · rw [← hkm]
      exact isChromaticChoosable_mapGraph (G332 m) e (chromaticChoosable_G332 m hm1)
    · rw [← hkm]
      exact not_isWeaklyECC_mapGraph (G332 m) e (not_isWeaklyECC_G332 m hm1) (chromaticNumber_G332 m)

end EnumerativeChromaticChoosability
