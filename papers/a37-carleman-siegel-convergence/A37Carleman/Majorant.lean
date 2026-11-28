import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Majorant Functional Inversion and Propagator Series Bounds for A37

This file formalizes the scalar majorant sequence `a_m` that dominates the inverse
Carleman block operators `Φ_m` and `W_{a, b}` without introducing any factorial or
binomial growth.

Main results:
- `compositions`: finite list of compositions of `b` into `a` positive integers.
- `majorantCoeff`: scalar majorant `a_1 = 1`, `a_m = ∑_{r=2}^m R^(r-1) ∑_{c ∈ comp(m, r)} ∏ a_{c_i}`.
- `majorant_partialSum_le`: `∑_{m=1}^M a_m (6R)^(-m) ≤ 1 / (4R)`.
- `majorantCoeff_le`: `a_m ≤ (3/2) * (6R)^(m-1)`.
- `majorantBlock_le`: `∑_{c ∈ comp(b, a)} ∏ a_{c_i} ≤ (3/2)^a * (6R)^(b-a)`.
- `carleman_propagator_sum_le`: `∑_{j=1}^k R^(j-1) * (3/2)^j * (6R)^(k-j) ≤ 2 * (6R)^(k-1)`.
-/

namespace A37Carleman

open scoped BigOperators

/-- Compositions of `total` into `parts` positive integers (each entry `≥ 1`, sum `= total`). -/
def compositions : ℕ → ℕ → List (List ℕ)
  | 0, 0 => [[]]
  | 0, _ + 1 => []
  | _ + 1, 0 => []
  | total, 1 => if total ≥ 1 then [[total]] else []
  | total, parts + 2 =>
    (List.range total).flatMap fun i =>
      let first := i + 1
      if first < total then
        (compositions (total - first) (parts + 1)).map (first :: ·)
      else []

lemma mem_compositions_length {total parts : ℕ} {c : List ℕ}
    (hc : c ∈ compositions total parts) : c.length = parts := by
  induction parts generalizing total c with
  | zero =>
    cases total with
    | zero => simp [compositions] at hc; subst hc; rfl
    | succ _ => simp [compositions] at hc
  | succ p ih =>
    cases p with
    | zero =>
      cases total with
      | zero => simp [compositions] at hc
      | succ t =>
        simp [compositions] at hc
        subst hc; rfl
    | succ p' =>
      cases total with
      | zero => simp [compositions] at hc
      | succ t =>
        simp only [compositions, List.mem_flatMap, List.mem_range] at hc
        rcases hc with ⟨i, _, hif⟩
        split_ifs at hif with hlt
        · simp only [List.mem_map] at hif
          rcases hif with ⟨rest, hrest, rfl⟩
          simp [ih hrest]
        · simp at hif

lemma mem_compositions_sum {total parts : ℕ} {c : List ℕ}
    (hc : c ∈ compositions total parts) : c.sum = total := by
  induction parts generalizing total c with
  | zero =>
    cases total with
    | zero => simp [compositions] at hc; subst hc; rfl
    | succ _ => simp [compositions] at hc
  | succ p ih =>
    cases p with
    | zero =>
      cases total with
      | zero => simp [compositions] at hc
      | succ t =>
        simp [compositions] at hc
        subst hc; simp
    | succ p' =>
      cases total with
      | zero => simp [compositions] at hc
      | succ t =>
        simp only [compositions, List.mem_flatMap, List.mem_range] at hc
        rcases hc with ⟨i, _, hif⟩
        split_ifs at hif with hlt
        · simp only [List.mem_map] at hif
          rcases hif with ⟨rest, hrest, rfl⟩
          have hs := ih hrest
          simp only [List.sum_cons]
          omega
        · simp at hif

lemma mem_compositions_pos {total parts : ℕ} {c : List ℕ}
    (hc : c ∈ compositions total parts) : ∀ x ∈ c, 1 ≤ x := by
  induction parts generalizing total c with
  | zero =>
    cases total with
    | zero => simp [compositions] at hc; subst hc; simp
    | succ _ => simp [compositions] at hc
  | succ p ih =>
    cases p with
    | zero =>
      cases total with
      | zero => simp [compositions] at hc
      | succ t =>
        simp [compositions] at hc
        subst hc
        intro x hx; simp at hx; omega
    | succ p' =>
      cases total with
      | zero => simp [compositions] at hc
      | succ t =>
        simp only [compositions, List.mem_flatMap, List.mem_range] at hc
        rcases hc with ⟨i, _, hif⟩
        split_ifs at hif with hlt
        · simp only [List.mem_map] at hif
          rcases hif with ⟨rest, hrest, rfl⟩
          intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hmem
          · omega
          · exact ih hrest x hmem
        · simp at hif

private lemma length_le_sum_of_pos (L : List ℕ) (hL : ∀ y ∈ L, 1 ≤ y) : L.length ≤ L.sum := by
  induction L with
  | nil => simp
  | cons a as ih =>
    have ha := hL a (by simp)
    have has := ih (fun y hy => hL y (by simp [hy]))
    simp only [List.length_cons, List.sum_cons]; omega

lemma mem_compositions_lt_of_ge_two {total parts : ℕ} {c : List ℕ}
    (hparts : 2 ≤ parts) (hc : c ∈ compositions total parts) : ∀ x ∈ c, x < total := by
  intro x hx
  have hsum := mem_compositions_sum hc
  have hpos := mem_compositions_pos hc
  have hlen := mem_compositions_length hc
  have haux : ∀ L : List ℕ, (∀ y ∈ L, 1 ≤ y) → ∀ y ∈ L, y + (L.length - 1) ≤ L.sum := by
    intro L hL
    induction L with
    | nil => intro y hy; simp at hy
    | cons a as ihL =>
      intro y hy
      simp only [List.mem_cons] at hy
      have has_sum := length_le_sum_of_pos as (fun z hz => hL z (by simp [hz]))
      rcases hy with rfl | hmem
      · simp only [List.length_cons, List.sum_cons]; omega
      · have h1 := ihL (fun z hz => hL z (by simp [hz])) y hmem
        have ha := hL a (by simp)
        have has_len : 1 ≤ as.length := List.length_pos_of_mem hmem
        simp only [List.length_cons, List.sum_cons]; omega
  have := haux c hpos x hx
  omega

/-- Product of `f` over a list of natural numbers. -/
def listProd (f : ℕ → ℝ) (c : List ℕ) : ℝ :=
  (c.map f).prod

lemma listProd_nonneg {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (c : List ℕ) : 0 ≤ listProd f c := by
  induction c with
  | nil => simp [listProd]
  | cons a as ih =>
    simp only [listProd, List.map_cons, List.prod_cons]
    exact mul_nonneg (hf a) ih

/-- Sum of `listProd f c` over all compositions of `b` into `a` positive parts. -/
def compProdSum (f : ℕ → ℝ) (b a : ℕ) : ℝ :=
  ((compositions b a).map (listProd f)).sum

lemma compProdSum_nonneg {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (b a : ℕ) : 0 ≤ compProdSum f b a := by
  unfold compProdSum
  apply List.sum_nonneg
  intro x hx
  rw [List.mem_map] at hx
  rcases hx with ⟨c, _, rfl⟩
  exact listProd_nonneg hf c

private lemma list_sum_flatMap {α : Type*} (L : List α) (g : α → List ℝ) :
    (L.flatMap g).sum = (L.map (fun a => (g a).sum)).sum := by
  induction L with
  | nil => simp
  | cons a as ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- Scalar majorant sequence `a_m(R)`:
`a_0 = 0`, `a_1 = 1`, `a_m = ∑_{r=2}^m R^(r-1) * ∑_{c ∈ comp(m, r)} ∏_{x ∈ c} a_x`. -/
def majorantCoeff (R : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | m + 2 =>
    ∑ r ∈ Finset.Icc 2 (m + 2),
      R ^ (r - 1) *
        ((compositions (m + 2) r).map fun c =>
          (c.map fun x => if _h : x < m + 2 then majorantCoeff R x else 0).prod).sum

lemma majorantCoeff_eq (R : ℝ) (m : ℕ) (hm : 2 ≤ m) :
    majorantCoeff R m = ∑ r ∈ Finset.Icc 2 m, R ^ (r - 1) * compProdSum (majorantCoeff R) m r := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  unfold majorantCoeff compProdSum
  apply Finset.sum_congr rfl
  intro r hr
  simp only [Finset.mem_Icc] at hr
  congr 1
  congr 1
  apply List.map_congr_left
  intro c hc
  unfold listProd
  congr 1
  apply List.map_congr_left
  intro x hx
  have hlt := mem_compositions_lt_of_ge_two hr.1 hc x hx
  simp [hlt]

lemma majorantCoeff_nonneg {R : ℝ} (hR : 0 ≤ R) : ∀ m, 0 ≤ majorantCoeff R m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => simp [majorantCoeff]
    | 1 => simp [majorantCoeff]
    | k + 2 =>
      rw [majorantCoeff_eq R (k + 2) (by omega)]
      apply Finset.sum_nonneg
      intro r hr
      simp only [Finset.mem_Icc] at hr
      apply mul_nonneg (pow_nonneg hR _)
      unfold compProdSum
      apply List.sum_nonneg
      intro y hy
      rw [List.mem_map] at hy
      rcases hy with ⟨c, hc, rfl⟩
      unfold listProd
      apply List.prod_nonneg
      intro z hz
      rw [List.mem_map] at hz
      rcases hz with ⟨x, hx, rfl⟩
      exact ih x (mem_compositions_lt_of_ge_two hr.1 hc x hx)

/-- Key algebraic inequality: for any `f ≥ 0`, `ρ ≥ 0`, and `M`,
`∑_{b=1}^M (compProdSum f b a) * ρ^b ≤ (∑_{m=1}^B f m * ρ^m)^a`
whenever every part of every composition of `b ≤ M` into `a` parts is `≤ B`. -/
lemma sum_compProdSum_mul_pow_le {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∀ a M B : ℕ, 1 ≤ a → (∀ b ≤ M, ∀ c ∈ compositions b a, ∀ x ∈ c, x ≤ B) →
      ∑ b ∈ Finset.Icc 1 M, compProdSum f b a * ρ ^ b ≤
        (∑ m ∈ Finset.Icc 1 B, f m * ρ ^ m) ^ a := by
  intro a
  induction a with
  | zero => intro _ _ ha; omega
  | succ a' ih =>
    intro M B _ hB
    cases a' with
    | zero =>
      rw [pow_one]
      have hterm : ∀ b ∈ Finset.Icc 1 M, compProdSum f b 1 * ρ ^ b = f b * ρ ^ b := by
        intro b hb
        simp only [Finset.mem_Icc] at hb
        cases b with
        | zero => omega
        | succ b' => simp [compProdSum, compositions, listProd]
      rw [Finset.sum_congr rfl hterm]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro b hb
        simp only [Finset.mem_Icc] at hb ⊢
        refine ⟨hb.1, ?_⟩
        have hmem : [b] ∈ compositions b 1 := by
          cases b with
          | zero => omega
          | succ b' => simp [compositions]
        exact hB b hb.2 [b] hmem b (by simp)
      · intro m _ _; exact mul_nonneg (hf m) (pow_nonneg hρ _)
    | succ a'' =>
      have hexpand : ∀ b ∈ Finset.Icc 1 M,
          compProdSum f b (a'' + 2) * ρ ^ b =
            ∑ x ∈ Finset.Icc 1 (b - 1),
              (f x * ρ ^ x) * (compProdSum f (b - x) (a'' + 1) * ρ ^ (b - x)) := by
        intro b hb
        simp only [Finset.mem_Icc] at hb
        cases b with
        | zero => omega
        | succ b' =>
          unfold compProdSum
          simp only [compositions, List.map_flatMap, list_sum_flatMap]
          have hrange : ∀ n (g : ℕ → ℝ), ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i := by
            intro n g
            induction n with
            | zero => simp
            | succ n ih =>
              rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]
              simp
          rw [hrange]
          have hterm_i : ∀ i ∈ Finset.range (b' + 1),
              (List.map (listProd f)
                (if i + 1 < b' + 1 then
                  List.map (List.cons (i + 1)) (compositions (b' + 1 - (i + 1)) (a'' + 1))
                else [])).sum * ρ ^ (b' + 1) =
              if i + 1 < b' + 1 then
                (f (i + 1) * ρ ^ (i + 1)) *
                  (compProdSum f (b' + 1 - (i + 1)) (a'' + 1) * ρ ^ (b' + 1 - (i + 1)))
              else 0 := by
            intro i _
            split_ifs with hlt
            · rw [List.map_map]
              have hprod : (List.map (listProd f ∘ List.cons (i + 1))
                  (compositions (b' + 1 - (i + 1)) (a'' + 1))).sum =
                  f (i + 1) * compProdSum f (b' + 1 - (i + 1)) (a'' + 1) := by
                unfold compProdSum
                have hmul : ∀ (L : List (List ℕ)),
                    (L.map (listProd f ∘ List.cons (i + 1))).sum =
                      f (i + 1) * (L.map (listProd f)).sum := by
                  intro L
                  induction L with
                  | nil => simp
                  | cons c cs ihc =>
                    simp only [List.map_cons, Function.comp_apply, listProd, List.prod_cons,
                               List.sum_cons, ihc]
                    ring
                exact hmul _
              rw [hprod]
              have hpow : ρ ^ (b' + 1) = ρ ^ (i + 1) * ρ ^ (b' + 1 - (i + 1)) := by
                rw [← pow_add]; congr 1; omega
              rw [hpow]; ring
            · simp
          rw [Finset.sum_mul, Finset.sum_congr rfl hterm_i]
          rw [Finset.sum_range_succ]
          simp only [lt_self_iff_false, ↓reduceIte, add_zero]
          have hcond : ∀ i ∈ Finset.range b',
              (if i + 1 < b' + 1 then
                (f (i + 1) * ρ ^ (i + 1)) *
                  (compProdSum f (b' + 1 - (i + 1)) (a'' + 1) * ρ ^ (b' + 1 - (i + 1)))
              else 0) =
              (f (i + 1) * ρ ^ (i + 1)) *
                (compProdSum f (b' + 1 - (i + 1)) (a'' + 1) * ρ ^ (b' + 1 - (i + 1))) := by
            intro i hi
            rw [Finset.mem_range] at hi
            simp [hi]
          rw [Finset.sum_congr rfl hcond]
          symm
          apply Finset.sum_nbij (fun x => x - 1)
          · intro x hx
            simp only [Finset.mem_Icc, Finset.mem_range] at hx ⊢; omega
          · intro x1 hx1 x2 hx2 heq
            simp only [Finset.mem_coe, Finset.mem_Icc] at hx1 hx2; dsimp at heq; omega
          · intro i hi
            simp only [Finset.mem_coe, Finset.mem_range] at hi
            exact ⟨i + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by simp⟩
          · intro x hx
            simp only [Finset.mem_Icc] at hx
            have hx1 : x - 1 + 1 = x := by omega
            rw [hx1]; rfl
      rw [Finset.sum_congr rfl hexpand]
      have hswap : ∑ b ∈ Finset.Icc 1 M, ∑ x ∈ Finset.Icc 1 (b - 1),
          (f x * ρ ^ x) * (compProdSum f (b - x) (a'' + 1) * ρ ^ (b - x)) ≤
          (∑ x ∈ Finset.Icc 1 B, f x * ρ ^ x) *
          (∑ y ∈ Finset.Icc 1 (M - 1), compProdSum f y (a'' + 1) * ρ ^ y) := by
        rw [Finset.sum_mul]
        have hstep1 : ∑ b ∈ Finset.Icc 1 M, ∑ x ∈ Finset.Icc 1 (b - 1),
            (f x * ρ ^ x) * (compProdSum f (b - x) (a'' + 1) * ρ ^ (b - x)) =
            ∑ p ∈ (Finset.Icc 1 M).sigma (fun b => Finset.Icc 1 (b - 1)),
              (f p.2 * ρ ^ p.2) * (compProdSum f (p.1 - p.2) (a'' + 1) * ρ ^ (p.1 - p.2)) := by
          rw [Finset.sum_sigma]
        rw [hstep1]
        have hstep2 : ∑ x ∈ Finset.Icc 1 B,
            (f x * ρ ^ x) * (∑ y ∈ Finset.Icc 1 (M - 1), compProdSum f y (a'' + 1) * ρ ^ y) =
            ∑ q ∈ (Finset.Icc 1 B) ×ˢ (Finset.Icc 1 (M - 1)),
              (f q.1 * ρ ^ q.1) * (compProdSum f q.2 (a'' + 1) * ρ ^ q.2) := by
          rw [Finset.sum_product]
          congr 1; ext x; rw [Finset.mul_sum]
        rw [hstep2]
        let S0 := ((Finset.Icc 1 M).sigma (fun b => Finset.Icc 1 (b - 1))).filter
          (fun p => compositions (p.1 - p.2) (a'' + 1) ≠ [])
        have hfilt : ∑ p ∈ (Finset.Icc 1 M).sigma (fun b => Finset.Icc 1 (b - 1)),
            (f p.2 * ρ ^ p.2) * (compProdSum f (p.1 - p.2) (a'' + 1) * ρ ^ (p.1 - p.2)) =
            ∑ p ∈ S0, (f p.2 * ρ ^ p.2) * (compProdSum f (p.1 - p.2) (a'' + 1) * ρ ^ (p.1 - p.2)) := by
          symm
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro p hp hnot
          simp only [Finset.mem_filter, not_and, not_not] at hnot
          have hempty := hnot hp
          simp [compProdSum, hempty]
        rw [hfilt]
        let φ : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun p => (p.2, p.1 - p.2)
        have hinj : Set.InjOn φ S0 := by
          intro p1 hp1 p2 hp2 heq
          rcases p1 with ⟨b1, x1⟩; rcases p2 with ⟨b2, x2⟩
          simp only [S0, Finset.mem_coe, Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc] at hp1 hp2
          simp only [φ, Prod.mk.injEq] at heq
          rcases heq with ⟨hx, hsub⟩
          have hb : b1 = b2 := by omega
          subst hb; subst hx; rfl
        have hsub_img : S0.image φ ⊆ (Finset.Icc 1 B) ×ˢ (Finset.Icc 1 (M - 1)) := by
          intro q hq
          rw [Finset.mem_image] at hq
          rcases hq with ⟨p, hp, rfl⟩
          simp only [S0, Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc] at hp
          simp only [φ, Finset.mem_product, Finset.mem_Icc]
          rcases List.exists_mem_of_ne_nil _ hp.2 with ⟨rest, hrest⟩
          have hmem : p.2 :: rest ∈ compositions p.1 (a'' + 2) := by
            cases hb : p.1 with
            | zero => omega
            | succ b' =>
              simp only [compositions, List.mem_flatMap, List.mem_range]
              refine ⟨p.2 - 1, by omega, ?_⟩
              have h1 : p.2 - 1 + 1 = p.2 := by omega
              rw [h1]
              split_ifs with hlt
              · rw [List.mem_map]
                exact ⟨rest, by simpa [hb] using hrest, rfl⟩
              · omega
          have hxB := hB p.1 hp.1.1.2 (p.2 :: rest) hmem p.2 (by simp)
          exact ⟨⟨hp.1.2.1, hxB⟩, ⟨by omega, by omega⟩⟩
        have himg_sum : ∑ p ∈ S0, (f p.2 * ρ ^ p.2) * (compProdSum f (p.1 - p.2) (a'' + 1) * ρ ^ (p.1 - p.2)) =
            ∑ q ∈ S0.image φ, (f q.1 * ρ ^ q.1) * (compProdSum f q.2 (a'' + 1) * ρ ^ q.2) := by
          rw [Finset.sum_image hinj]
        rw [himg_sum]
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub_img
        intro q _ _
        exact mul_nonneg (mul_nonneg (hf q.1) (pow_nonneg hρ _))
          (mul_nonneg (compProdSum_nonneg hf _ _) (pow_nonneg hρ _))
      have hB_sub : ∀ y ≤ M - 1, ∀ rest ∈ compositions y (a'' + 1), ∀ z ∈ rest, z ≤ B := by
        intro y hy rest hrest z hz
        have hypos : 1 ≤ y := by
          have hsum := mem_compositions_sum hrest
          have hlen := mem_compositions_length hrest
          have hpos := mem_compositions_pos hrest
          rcases List.exists_mem_of_ne_nil rest (by intro h; simp [h] at hlen) with ⟨w, hw⟩
          have := hpos w hw
          have hle_sum : w ≤ rest.sum := List.le_sum_of_mem hw
          omega
        have hmem : 1 :: rest ∈ compositions (y + 1) (a'' + 2) := by
          simp only [compositions, List.mem_flatMap, List.mem_range]
          refine ⟨0, by omega, ?_⟩
          split_ifs with hlt
          · rw [List.mem_map]
            exact ⟨rest, by simpa using hrest, rfl⟩
          · omega
        exact hB (y + 1) (by omega) (1 :: rest) hmem z (by simp [hz])
      have hih := ih (M - 1) B (by omega) hB_sub
      have hnn1 : 0 ≤ ∑ x ∈ Finset.Icc 1 B, f x * ρ ^ x :=
        Finset.sum_nonneg (fun m _ => mul_nonneg (hf m) (pow_nonneg hρ _))
      calc ∑ b ∈ Finset.Icc 1 M, ∑ x ∈ Finset.Icc 1 (b - 1),
            (f x * ρ ^ x) * (compProdSum f (b - x) (a'' + 1) * ρ ^ (b - x))
          ≤ (∑ x ∈ Finset.Icc 1 B, f x * ρ ^ x) *
            (∑ y ∈ Finset.Icc 1 (M - 1), compProdSum f y (a'' + 1) * ρ ^ y) := hswap
        _ ≤ (∑ x ∈ Finset.Icc 1 B, f x * ρ ^ x) *
            (∑ m ∈ Finset.Icc 1 B, f m * ρ ^ m) ^ (a'' + 1) :=
          mul_le_mul_of_nonneg_left hih hnn1
        _ = (∑ m ∈ Finset.Icc 1 B, f m * ρ ^ m) ^ (a'' + 2) := by
          rw [pow_succ', pow_succ']; ring

/-- **Theorem 2a (Finite partial-sum bound for the majorant)**:
For `R > 0`, `ρ = 1 / (6 * R)`, and every `M`,
`∑_{m=1}^M a_m(R) * ρ^m ≤ 1 / (4 * R)`. -/
theorem majorant_partialSum_le {R : ℝ} (hR : 0 < R) (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, majorantCoeff R m * (1 / (6 * R)) ^ m ≤ 1 / (4 * R) := by
  set ρ : ℝ := 1 / (6 * R)
  have hρ : 0 < ρ := by positivity
  induction M with
  | zero =>
    simp only [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty]
    positivity
  | succ M ih =>
    cases M with
    | zero =>
      simp only [Nat.zero_add, Finset.Icc_self, Finset.sum_singleton, majorantCoeff, one_mul, pow_one, ρ]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    | succ M' =>
      have hsplit : ∑ m ∈ Finset.Icc 1 (M' + 2), majorantCoeff R m * ρ ^ m =
          ρ + ∑ m ∈ Finset.Icc 2 (M' + 2), majorantCoeff R m * ρ ^ m := by
        have h1mem : (1 : ℕ) ∈ Finset.Icc 1 (M' + 2) := by simp
        rw [← Finset.add_sum_erase _ _ h1mem]
        have h1val : majorantCoeff R 1 * ρ ^ 1 = ρ := by simp [majorantCoeff]
        have herase : (Finset.Icc 1 (M' + 2)).erase 1 = Finset.Icc 2 (M' + 2) := by
          ext m; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
        rw [h1val, herase]
      rw [hsplit]
      have hexp : ∑ m ∈ Finset.Icc 2 (M' + 2), majorantCoeff R m * ρ ^ m =
          ∑ m ∈ Finset.Icc 2 (M' + 2),
            ∑ r ∈ Finset.Icc 2 (M' + 2),
              if r ≤ m then R ^ (r - 1) * (compProdSum (majorantCoeff R) m r * ρ ^ m) else 0 := by
        apply Finset.sum_congr rfl
        intro m hm
        simp only [Finset.mem_Icc] at hm
        rw [majorantCoeff_eq R m hm.1, Finset.sum_mul, ← Finset.sum_filter]
        apply Finset.sum_congr
        · ext r; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
        · intro r _; ring
      rw [hexp, Finset.sum_comm]
      have hswap_bound :
          ∑ r ∈ Finset.Icc 2 (M' + 2),
            ∑ m ∈ Finset.Icc 2 (M' + 2),
              (if r ≤ m then R ^ (r - 1) * (compProdSum (majorantCoeff R) m r * ρ ^ m) else 0) ≤
          ∑ r ∈ Finset.Icc 2 (M' + 2),
            R ^ (r - 1) * (∑ m ∈ Finset.Icc 1 (M' + 1), majorantCoeff R m * ρ ^ m) ^ r := by
        apply Finset.sum_le_sum
        intro r hr
        simp only [Finset.mem_Icc] at hr
        have hinner :
            ∑ m ∈ Finset.Icc 2 (M' + 2),
              (if r ≤ m then R ^ (r - 1) * (compProdSum (majorantCoeff R) m r * ρ ^ m) else 0) ≤
            R ^ (r - 1) *
              ∑ m ∈ Finset.Icc 1 (M' + 2), compProdSum (majorantCoeff R) m r * ρ ^ m := by
          rw [Finset.mul_sum]
          have hsub : Finset.Icc 2 (M' + 2) ⊆ Finset.Icc 1 (M' + 2) := by
            intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
          calc ∑ m ∈ Finset.Icc 2 (M' + 2),
                (if r ≤ m then R ^ (r - 1) * (compProdSum (majorantCoeff R) m r * ρ ^ m) else 0)
              ≤ ∑ m ∈ Finset.Icc 2 (M' + 2),
                R ^ (r - 1) * (compProdSum (majorantCoeff R) m r * ρ ^ m) := by
                apply Finset.sum_le_sum
                intro m _
                split_ifs
                · exact le_rfl
                · exact mul_nonneg (pow_nonneg hR.le _)
                    (mul_nonneg (compProdSum_nonneg (majorantCoeff_nonneg hR.le) _ _) (pow_nonneg hρ.le _))
            _ ≤ ∑ m ∈ Finset.Icc 1 (M' + 2),
                R ^ (r - 1) * (compProdSum (majorantCoeff R) m r * ρ ^ m) := by
                apply Finset.sum_le_sum_of_subset_of_nonneg hsub
                intro m _ _
                exact mul_nonneg (pow_nonneg hR.le _)
                  (mul_nonneg (compProdSum_nonneg (majorantCoeff_nonneg hR.le) _ _) (pow_nonneg hρ.le _))
        have hparts_le : ∀ b ≤ M' + 2, ∀ c ∈ compositions b r, ∀ x ∈ c, x ≤ M' + 1 := by
          intro b hb c hc x hx
          have hlt := mem_compositions_lt_of_ge_two hr.1 hc x hx
          omega
        have hcomp := sum_compProdSum_mul_pow_le (majorantCoeff_nonneg hR.le) hρ.le
          r (M' + 2) (M' + 1) (by omega) hparts_le
        exact le_trans hinner (mul_le_mul_of_nonneg_left hcomp (pow_nonneg hR.le _))
      set S := ∑ m ∈ Finset.Icc 1 (M' + 1), majorantCoeff R m * ρ ^ m
      have hS_nn : 0 ≤ S := Finset.sum_nonneg
        (fun m _ => mul_nonneg (majorantCoeff_nonneg hR.le m) (pow_nonneg hρ.le _))
      have hgeom :
          ∑ r ∈ Finset.Icc 2 (M' + 2), R ^ (r - 1) * S ^ r ≤
          ∑ r ∈ Finset.Icc 2 (M' + 2), (1 / R) * (1 / 4 : ℝ) ^ r := by
        apply Finset.sum_le_sum
        intro r hr
        simp only [Finset.mem_Icc] at hr
        have hpow : S ^ r ≤ (1 / (4 * R)) ^ r := pow_le_pow_left₀ hS_nn ih r
        have h1 : R ^ (r - 1) * S ^ r ≤ R ^ (r - 1) * (1 / (4 * R)) ^ r :=
          mul_le_mul_of_nonneg_left hpow (pow_nonneg hR.le _)
        have heq : R ^ (r - 1) * (1 / (4 * R)) ^ r = (1 / R) * (1 / 4 : ℝ) ^ r := by
          have hr1 : r = (r - 1) + 1 := by omega
          have h14 : (1 / (4 * R)) ^ r = (1 / 4 : ℝ) ^ r * (1 / R) ^ r := by
            rw [← mul_pow]; congr 1; ring
          rw [h14]
          have hRpow : R ^ (r - 1) * (1 / R) ^ r = 1 / R := by
            have h1 : (1 / R) ^ r = (1 / R) ^ (r - 1) * (1 / R) := by
              conv_lhs => rw [hr1, pow_succ]
            rw [h1, ← mul_assoc, ← mul_pow, mul_one_div_cancel hR.ne', one_pow, one_mul]
          calc R ^ (r - 1) * ((1 / 4 : ℝ) ^ r * (1 / R) ^ r)
              = (R ^ (r - 1) * (1 / R) ^ r) * (1 / 4 : ℝ) ^ r := by ring
            _ = (1 / R) * (1 / 4 : ℝ) ^ r := by rw [hRpow]
        linarith
      have hgeom_sum : ∑ r ∈ Finset.Icc 2 (M' + 2), (1 / 4 : ℝ) ^ r ≤ 1 / 12 := by
        have hreindex : ∑ r ∈ Finset.Icc 2 (M' + 2), (1 / 4 : ℝ) ^ r =
            (1 / 16 : ℝ) * ∑ j ∈ Finset.range (M' + 1), (1 / 4 : ℝ) ^ j := by
          rw [Finset.mul_sum]
          symm
          apply Finset.sum_nbij (fun j => j + 2)
          · intro j hj; simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢; omega
          · intro j1 _ j2 _ h; dsimp at h; omega
          · intro r hr; simp only [Finset.mem_coe, Finset.mem_Icc] at hr
            exact ⟨r - 2, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp; omega⟩
          · intro j _
            rw [pow_add]; norm_num; ring
        rw [hreindex, geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
        have hpos : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ (M' + 1) := by positivity
        have hval : (1 / 16 : ℝ) * (((1 / 4 : ℝ) ^ (M' + 1) - 1) / (1 / 4 - 1)) =
            1 / 12 - (1 / 12) * (1 / 4 : ℝ) ^ (M' + 1) := by ring
        linarith
      have hfinal : ∑ r ∈ Finset.Icc 2 (M' + 2), (1 / R) * (1 / 4 : ℝ) ^ r ≤ 1 / (12 * R) := by
        rw [← Finset.mul_sum]
        have := mul_le_mul_of_nonneg_left hgeom_sum (by positivity : (0 : ℝ) ≤ 1 / R)
        have heq : (1 / R) * (1 / 12 : ℝ) = 1 / (12 * R) := by ring
        linarith
      have harith : ρ + 1 / (12 * R) = 1 / (4 * R) := by
        simp only [ρ]; field_simp [hR.ne']; norm_num
      linarith

/-- **Theorem 2b (Majorant block bound without binomial factors)**:
For `R > 0`, `1 ≤ a ≤ b`,
`∑_{c ∈ comp(b, a)} ∏ a_{c_i}(R) ≤ (3 / 2)^a * (6 * R)^(b - a)`. -/
theorem majorantBlock_le {R : ℝ} (hR : 0 < R) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    compProdSum (majorantCoeff R) b a ≤ (3 / 2 : ℝ) ^ a * (6 * R) ^ (b - a) := by
  set ρ : ℝ := 1 / (6 * R)
  have hρ : 0 < ρ := by positivity
  have hterm_le : compProdSum (majorantCoeff R) b a * ρ ^ b ≤
      ∑ m ∈ Finset.Icc 1 b, compProdSum (majorantCoeff R) m a * ρ ^ m :=
    Finset.single_le_sum
      (f := fun m => compProdSum (majorantCoeff R) m a * ρ ^ m)
      (fun m _ => mul_nonneg (compProdSum_nonneg (majorantCoeff_nonneg hR.le) m a) (pow_nonneg hρ.le _))
      (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have hparts_le : ∀ m ≤ b, ∀ c ∈ compositions m a, ∀ x ∈ c, x ≤ b := by
    intro m hm c hc x hx
    have hsum := mem_compositions_sum hc
    have hle := List.le_sum_of_mem hx
    omega
  have hcomp := sum_compProdSum_mul_pow_le (majorantCoeff_nonneg hR.le) hρ.le a b b ha hparts_le
  have hS := majorant_partialSum_le hR b
  have hS_nn : 0 ≤ ∑ m ∈ Finset.Icc 1 b, majorantCoeff R m * ρ ^ m :=
    Finset.sum_nonneg (fun m _ => mul_nonneg (majorantCoeff_nonneg hR.le m) (pow_nonneg hρ.le _))
  have hpow : (∑ m ∈ Finset.Icc 1 b, majorantCoeff R m * ρ ^ m) ^ a ≤ (1 / (4 * R)) ^ a :=
    pow_le_pow_left₀ hS_nn hS a
  have hcomb : compProdSum (majorantCoeff R) b a * ρ ^ b ≤ (1 / (4 * R)) ^ a :=
    le_trans hterm_le (le_trans hcomp hpow)
  have hρb_pos : 0 < ρ ^ b := pow_pos hρ b
  have hdiv : compProdSum (majorantCoeff R) b a ≤ (1 / (4 * R)) ^ a / ρ ^ b :=
    (le_div_iff₀ hρb_pos).mpr hcomb
  have heq : (1 / (4 * R)) ^ a / ρ ^ b = (3 / 2 : ℝ) ^ a * (6 * R) ^ (b - a) := by
    simp only [ρ, one_div, inv_pow, div_inv_eq_mul]
    have hb : b = a + (b - a) := by omega
    conv_lhs => rw [hb, pow_add]
    rw [← mul_assoc, ← inv_pow, ← mul_pow]
    congr 1
    congr 1
    field_simp [hR.ne']
    norm_num
  rwa [heq] at hdiv

/-- **Corollary (Single majorant coefficient bound)**:
For `R > 0` and `m ≥ 1`, `a_m(R) ≤ (3 / 2) * (6 * R)^(m - 1)`. -/
theorem majorantCoeff_le {R : ℝ} (hR : 0 < R) {m : ℕ} (hm : 1 ≤ m) :
    majorantCoeff R m ≤ (3 / 2 : ℝ) * (6 * R) ^ (m - 1) := by
  have h := majorantBlock_le hR (a := 1) (b := m) le_rfl hm
  have heq : compProdSum (majorantCoeff R) m 1 = majorantCoeff R m := by
    cases m with
    | zero => omega
    | succ m' => simp [compProdSum, compositions, listProd]
  simpa [heq] using h

/-- **Lemma (Carleman propagator geometric series bound)**:
For `R ≥ 0` and `k ≥ 1`,
`∑_{j=1}^k R^(j-1) * (3/2)^j * (6R)^(k-j) ≤ 2 * (6R)^(k-1)`. -/
theorem carleman_propagator_sum_le {R : ℝ} (hR : 0 ≤ R) {k : ℕ} (hk : 1 ≤ k) :
    ∑ j ∈ Finset.Icc 1 k, R ^ (j - 1) * (3 / 2 : ℝ) ^ j * (6 * R) ^ (k - j) ≤
      2 * (6 * R) ^ (k - 1) := by
  have hterm : ∀ j ∈ Finset.Icc 1 k,
      R ^ (j - 1) * (3 / 2 : ℝ) ^ j * (6 * R) ^ (k - j) =
        (3 / 2 : ℝ) * (6 * R) ^ (k - 1) * (1 / 4 : ℝ) ^ (j - 1) := by
    intro j hj
    simp only [Finset.mem_Icc] at hj
    have hpow_k : (6 * R) ^ (k - 1) = (6 * R) ^ (j - 1) * (6 * R) ^ (k - j) := by
      rw [← pow_add]; congr 1; omega
    have hpow_j : (3 / 2 : ℝ) ^ j = (3 / 2 : ℝ) * (3 / 2 : ℝ) ^ (j - 1) := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ']
    rw [hpow_k, hpow_j]
    have hmerge : (6 * R) ^ (j - 1) * (1 / 4 : ℝ) ^ (j - 1) = R ^ (j - 1) * (3 / 2 : ℝ) ^ (j - 1) := by
      rw [← mul_pow, ← mul_pow]
      congr 1; ring
    calc R ^ (j - 1) * ((3 / 2 : ℝ) * (3 / 2 : ℝ) ^ (j - 1)) * (6 * R) ^ (k - j)
        = (3 / 2 : ℝ) * (R ^ (j - 1) * (3 / 2 : ℝ) ^ (j - 1)) * (6 * R) ^ (k - j) := by ring
      _ = (3 / 2 : ℝ) * ((6 * R) ^ (j - 1) * (1 / 4 : ℝ) ^ (j - 1)) * (6 * R) ^ (k - j) := by
          rw [hmerge]
      _ = (3 / 2 : ℝ) * ((6 * R) ^ (j - 1) * (6 * R) ^ (k - j)) * (1 / 4 : ℝ) ^ (j - 1) := by ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hsum_le : ∑ j ∈ Finset.Icc 1 k, (1 / 4 : ℝ) ^ (j - 1) ≤ 4 / 3 := by
    have hreindex : ∑ j ∈ Finset.Icc 1 k, (1 / 4 : ℝ) ^ (j - 1) =
        ∑ i ∈ Finset.range k, (1 / 4 : ℝ) ^ i := by
      apply Finset.sum_nbij (fun j => j - 1)
      · intro j hj; simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
      · intro j1 hj1 j2 hj2 h
        have h1 := Finset.mem_Icc.mp hj1
        have h2 := Finset.mem_Icc.mp hj2
        dsimp at h; omega
      · intro i hi; simp only [Finset.mem_coe, Finset.mem_range] at hi
        exact ⟨i + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by simp⟩
      · intro j _; rfl
    rw [hreindex, geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
    have hpos : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ k := by positivity
    have hval : ((1 / 4 : ℝ) ^ k - 1) / (1 / 4 - 1) = 4 / 3 - (4 / 3) * (1 / 4 : ℝ) ^ k := by ring
    linarith
  have hnn : 0 ≤ (3 / 2 : ℝ) * (6 * R) ^ (k - 1) := by positivity
  calc (3 / 2 : ℝ) * (6 * R) ^ (k - 1) * ∑ j ∈ Finset.Icc 1 k, (1 / 4 : ℝ) ^ (j - 1)
      ≤ (3 / 2 : ℝ) * (6 * R) ^ (k - 1) * (4 / 3 : ℝ) := mul_le_mul_of_nonneg_left hsum_le hnn
    _ = 2 * (6 * R) ^ (k - 1) := by ring

end A37Carleman
