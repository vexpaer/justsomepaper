import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic

/-!
# Resolution of Question 12 of Das–Djaljapayan–Lin–Yu (EJC 33(4), 2026) on Maximal Hyperplane Covers

This file formalizes an affirmative resolution of Question 12 from:
Shagnik Das, Valjakas Djaljapayan, Yen-chi Roger Lin, and Wei-Hsuan Yu,
*Stability for Hyperplane Covers*, Electronic Journal of Combinatorics 33(4) (2026), #P4.37.

## Main Results
1. **Clifton–Huang permutation decomposition** (`weight_eq_one_sub_bad_red`, `weight_le_one`):
   For any affine hyperplane `h = {x : ∑ c_i x_i = 1}` in `ℝ^n`,
   `weight c = 1 - (|B| + |R|) / n! ≤ 1`.
2. **Weight-1 characterization** (`weight_eq_one_of_int_le_one_sum_ge_one`):
   If all `c_i ∈ ℤ`, `c_i ≤ 1`, and `∑ c_i ≥ 1`, then `weight c = 1`.
3. **Maximality structural lemmas** (`maximal_every_coord_used`, `maximal_ge_three_nonint`):
   Every maximal hyperplane uses every coordinate; if `c_i ≤ 1` for all `i` and some `c_i ∉ ℤ`,
   then at least 3 coordinates are non-integral.
4. **Universal stability for `≥ 3` non-integral coordinates** (`weight_le_of_ge_three_nonint`):
   If `n ≥ 3`, `c_i ≤ 1` for all `i`, and `|{i : c_i ∉ ℤ}| ≥ 3`, then
   `weight c ≤ 1 - 3 / (2 * n) ≤ 1 - 1 / (n - 1)` (even without maximality).
5. **Stability for integer hyperplanes with `∑ c_i ≤ 0`** (`weight_le_of_int_sum_le_zero`):
   If `n ≥ 3`, `c` is maximal, `c_i ∈ ℤ_{≤ 1}`, and `∑ c_i ≤ 0`, then `weight c ≤ 1 - 1 / (n - 1)`.
6. **Stability when some `c_i > 1`** (`weight_le_of_exists_gt_one`):
   If `n ≥ 3`, `c` is maximal, `weight c < 1`, and `∃ i, 1 < c i`, then `weight c ≤ 1 - 1 / (n - 1)`.
7. **Full resolution of Question 12** (`question12_maximal_hyperplane_stability`):
   For every `n ≥ 2` and every maximal hyperplane `c : Fin n → ℝ`,
   `weight c = 1 ∨ weight c ≤ 1 - 1 / ((n : ℝ) - 1)`.
-/

open BigOperators Finset

namespace HyperplaneCoverStability

/-! ### 1. Core Definitions: Covered Subsets, Weights, and Maximality -/

/-- A nonempty subset `S ⊆ Fin n` is covered by `h = {x : ∑ c_i x_i = 1}` iff `∑_{i ∈ S} c_i = 1`. -/
def covered {n : ℕ} (c : Fin n → ℝ) (S : Finset (Fin n)) : Prop :=
  S.Nonempty ∧ ∑ i ∈ S, c i = 1

/-- The LYM weight of a point of Hamming weight `k` in `Q_n`: `1 / (k * choose n k)`. -/
noncomputable def pointWeight (n k : ℕ) : ℝ :=
  1 / ((k : ℝ) * (Nat.choose n k : ℝ))

open Classical in
/-- The total weight `w(h) = ∑_{S covered by h} 1 / (|S| * choose n |S|)`. -/
noncomputable def weight {n : ℕ} (c : Fin n → ℝ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => covered c S),
    pointWeight n S.card

/-- `h = {x : ∑ c_i x_i = 1}` intersects `Q_n` maximally if no hyperplane avoiding the origin
strictly contains `h ∩ Q_n`. -/
def IsMaximal {n : ℕ} (c : Fin n → ℝ) : Prop :=
  ∀ c' : Fin n → ℝ, (∀ S, covered c S → covered c' S) → (∀ S, covered c' S → covered c S)

/-- Fact M1: In any maximal hyperplane, every coordinate `i : Fin n` belongs to at least one covered set. -/
lemma maximal_every_coord_used {n : ℕ} {c : Fin n → ℝ} (hmax : IsMaximal c) (i : Fin n) :
    ∃ S : Finset (Fin n), covered c S ∧ i ∈ S := by
  by_contra hnone
  push Not at hnone
  let c' : Fin n → ℝ := Function.update c i 1
  have hsub : ∀ S, covered c S → covered c' S := by
    intro S hS
    refine ⟨hS.1, ?_⟩
    have hi : i ∉ S := hnone S hS
    calc ∑ j ∈ S, c' j = ∑ j ∈ S, c j := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hne : j ≠ i := fun h => hi (h ▸ hj)
          simp [c', hne]
      _ = 1 := hS.2
  have hcov_i : covered c' {i} := ⟨Finset.singleton_nonempty i, by simp [c']⟩
  have hci : covered c {i} := hmax c' hsub {i} hcov_i
  exact hnone {i} hci (Finset.mem_singleton_self i)

/-- Fact M2: If `h` is maximal and contained in a weight-1 hyperplane `h'`, then `w(h) = 1`. -/
lemma maximal_not_sub_weight_one {n : ℕ} {c c' : Fin n → ℝ} (hmax : IsMaximal c)
    (hsub : ∀ S, covered c S → covered c' S) (hw' : weight c' = 1) : weight c = 1 := by
  classical
  have heq : ∀ S, covered c S ↔ covered c' S := fun S => ⟨hsub S, hmax c' hsub S⟩
  have hfilt : (Finset.univ : Finset (Finset (Fin n))).filter (fun S => covered c S) =
      (Finset.univ : Finset (Finset (Fin n))).filter (fun S => covered c' S) := by
    ext S; simp [heq S]
  unfold weight
  rw [hfilt]
  exact hw'

/-- Coordinate relabeling invariance of `weight`. -/
lemma weight_comp_perm {n : ℕ} (c : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    weight (c ∘ σ) = weight c := by
  classical
  unfold weight
  refine Finset.sum_bij (fun S _ => S.image σ) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    refine ⟨hS.1.image σ, ?_⟩
    rw [Finset.sum_image (fun a _ b _ h => σ.injective h)]
    exact hS.2
  · intro S1 _ S2 _ h
    ext x
    have hmem : σ x ∈ S1.image σ ↔ σ x ∈ S2.image σ := by rw [h]
    simpa [σ.injective.eq_iff] using hmem
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    refine ⟨T.image σ.symm, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hT.1.image σ.symm, ?_⟩
      rw [Finset.sum_image (fun a _ b _ h => σ.symm.injective h)]
      simpa [Function.comp] using hT.2
    · ext x; simp
  · intro S _
    rw [Finset.card_image_of_injective S σ.injective]

/-! ### 2. Clifton–Huang Permutation Decomposition (`S_n = G ⊔ B ⊔ R`) -/

/-- Partial sum of the first `k` entries of `π` under `c`. -/
def prefSum {n : ℕ} (c : Fin n → ℝ) (π : Equiv.Perm (Fin n)) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k), c (π i)

lemma prefSum_zero {n : ℕ} (c : Fin n → ℝ) (π : Equiv.Perm (Fin n)) :
    prefSum c π 0 = 0 := by
  simp [prefSum]

lemma prefSum_succ {n : ℕ} (c : Fin n → ℝ) (π : Equiv.Perm (Fin n)) {k : ℕ} (hk : k < n) :
    prefSum c π (k + 1) = prefSum c π k + c (π ⟨k, hk⟩) := by
  unfold prefSum
  have hset : Finset.univ.filter (fun i : Fin n => i.1 < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter (fun i : Fin n => i.1 < k)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hset, Finset.sum_insert]
  · ring
  · simp

lemma prefSum_full {n : ℕ} (c : Fin n → ℝ) (π : Equiv.Perm (Fin n)) :
    prefSum c π n = ∑ i : Fin n, c i := by
  unfold prefSum
  have hset : Finset.univ.filter (fun i : Fin n => i.1 < n) = Finset.univ := by
    ext i; simp
  rw [hset]
  exact Equiv.sum_comp π c

/-- The prefix set `{π(0), ..., π(t - 1)}` of size `t ≤ n`. -/
def prefSet {n : ℕ} (π : Equiv.Perm (Fin n)) (t : ℕ) : Finset (Fin n) :=
  (Finset.univ.filter (fun i : Fin n => i.1 < t)).image π

lemma prefSet_card {n : ℕ} (π : Equiv.Perm (Fin n)) {t : ℕ} (ht : t ≤ n) :
    (prefSet π t).card = t := by
  unfold prefSet
  rw [Finset.card_image_of_injective _ π.injective]
  have hbij : (Finset.univ.filter (fun i : Fin n => i.1 < t)).card = (Finset.range t).card := by
    refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [Finset.mem_range]; exact hi
    · intro i _ j _ h; exact Fin.ext h
    · intro k hk; rw [Finset.mem_range] at hk
      exact ⟨⟨k, lt_of_lt_of_le hk ht⟩, by simp [hk], rfl⟩
  rw [hbij, Finset.card_range]

lemma sum_prefSet {n : ℕ} (c : Fin n → ℝ) (π : Equiv.Perm (Fin n)) (t : ℕ) :
    ∑ x ∈ prefSet π t, c x = prefSum c π t := by
  unfold prefSet prefSum
  rw [Finset.sum_image (fun a _ b _ h => π.injective h)]

/-- `π` yields a subset of size `t` (`1 ≤ t ≤ n`) if the first `t - 1` nonempty partial sums
are strictly less than `1` and the `t`-th partial sum equals `1`. -/
def yieldsAt {n : ℕ} (c : Fin n → ℝ) (π : Equiv.Perm (Fin n)) (t : ℕ) : Prop :=
  1 ≤ t ∧ t ≤ n ∧ (∀ j, 1 ≤ j → j < t → prefSum c π j < 1) ∧ prefSum c π t = 1

lemma yieldsAt_unique {n : ℕ} {c : Fin n → ℝ} {π : Equiv.Perm (Fin n)} {t1 t2 : ℕ}
    (h1 : yieldsAt c π t1) (h2 : yieldsAt c π t2) : t1 = t2 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [h2.2.2.1 t1 h1.1 hlt, h1.2.2.2]
  · linarith [h1.2.2.1 t2 h2.1 hgt, h2.2.2.2]

lemma yieldsAt_covered {n : ℕ} {c : Fin n → ℝ} {π : Equiv.Perm (Fin n)} {t : ℕ}
    (h : yieldsAt c π t) : covered c (prefSet π t) := by
  refine ⟨?_, ?_⟩
  · rw [← Finset.card_pos, prefSet_card π h.2.1]
    have h1 := h.1
    omega
  · rw [sum_prefSet, h.2.2.2]

/-- Cyclic rotation of the first `t` positions (`0..t-1`) by `s` steps, fixing `t..n-1`. -/
def rotPerm (n t s : ℕ) (htn : t ≤ n) : Equiv.Perm (Fin n) :=
  if ht : t = 0 then Equiv.refl _
  else
    { toFun := fun i =>
        if hi : i.1 < t then ⟨(i.1 + s) % t, lt_of_lt_of_le (Nat.mod_lt _ (Nat.pos_of_ne_zero ht)) htn⟩
        else i
      invFun := fun i =>
        if hi : i.1 < t then ⟨(i.1 + (t - s % t)) % t, lt_of_lt_of_le (Nat.mod_lt _ (Nat.pos_of_ne_zero ht)) htn⟩
        else i
      left_inv := fun i => by
        by_cases hi : i.1 < t
        · have hm : (i.1 + s) % t < t := Nat.mod_lt _ (Nat.pos_of_ne_zero ht)
          simp only [hi, ↓reduceDIte, hm]
          ext; dsimp
          rw [Nat.mod_add_mod]
          have hs_lt : s % t < t := Nat.mod_lt _ (Nat.pos_of_ne_zero ht)
          have hdiv : t * (s / t) + s % t = s := Nat.div_add_mod s t
          have hmul : (s / t + 1) * t = t * (s / t) + t := by ring
          have h2 : i.1 + s + (t - s % t) = i.1 + (s / t + 1) * t := by omega
          rw [h2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
        · simp [hi]
      right_inv := fun i => by
        by_cases hi : i.1 < t
        · have hm : (i.1 + (t - s % t)) % t < t := Nat.mod_lt _ (Nat.pos_of_ne_zero ht)
          simp only [hi, ↓reduceDIte, hm]
          ext; dsimp
          rw [Nat.mod_add_mod]
          have hs_lt : s % t < t := Nat.mod_lt _ (Nat.pos_of_ne_zero ht)
          have hdiv : t * (s / t) + s % t = s := Nat.div_add_mod s t
          have hmul : (s / t + 1) * t = t * (s / t) + t := by ring
          have h2 : i.1 + (t - s % t) + s = i.1 + (s / t + 1) * t := by omega
          rw [h2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
        · simp [hi] }

/-- Rotate the prefix `0..t-1` of `π` by `s` steps: `(prefixRot π t s htn) i = π ((i + s) % t)` for `i < t`. -/
def prefixRot {n : ℕ} (π : Equiv.Perm (Fin n)) (t s : ℕ) (htn : t ≤ n) : Equiv.Perm (Fin n) :=
  (rotPerm n t s htn).trans π

lemma rotPerm_lt {n t s : ℕ} (htn : t ≤ n) (ht0 : 0 < t) {i : Fin n} (hi : i.1 < t) :
    (rotPerm n t s htn i).1 = (i.1 + s) % t := by
  unfold rotPerm
  have hne : t ≠ 0 := by omega
  simp [hne, hi]

lemma rotPerm_ge {n t s : ℕ} (htn : t ≤ n) {i : Fin n} (hi : t ≤ i.1) :
    rotPerm n t s htn i = i := by
  unfold rotPerm
  by_cases ht : t = 0
  · simp [ht]
  · have hnot : ¬ i.1 < t := by omega
    simp [ht, hnot]

lemma rotPerm_zero (n t : ℕ) (htn : t ≤ n) : rotPerm n t 0 htn = Equiv.refl (Fin n) := by
  ext i
  by_cases ht0 : t = 0
  · simp [rotPerm, ht0]
  · by_cases hi : i.1 < t
    · rw [rotPerm_lt htn (Nat.pos_of_ne_zero ht0) hi]; simp [Nat.mod_eq_of_lt hi]
    · rw [rotPerm_ge htn (by omega)]; rfl

lemma rotPerm_add (n t s1 s2 : ℕ) (htn : t ≤ n) :
    (rotPerm n t s1 htn).trans (rotPerm n t s2 htn) = rotPerm n t (s1 + s2) htn := by
  ext i
  by_cases ht0 : t = 0
  · simp [rotPerm, ht0]
  · have htp : 0 < t := Nat.pos_of_ne_zero ht0
    by_cases hi : i.1 < t
    · simp only [Equiv.trans_apply]
      have h1 := rotPerm_lt (s := s1) htn htp hi
      have h1lt : (rotPerm n t s1 htn i).1 < t := by rw [h1]; exact Nat.mod_lt _ htp
      rw [rotPerm_lt htn htp h1lt, h1, rotPerm_lt htn htp hi, Nat.mod_add_mod, add_assoc]
    · simp only [Equiv.trans_apply]
      have hge : t ≤ i.1 := by omega
      rw [rotPerm_ge htn hge, rotPerm_ge htn hge, rotPerm_ge htn hge]

lemma rotPerm_mod (n t s : ℕ) (htn : t ≤ n) (ht0 : 0 < t) :
    rotPerm n t (s % t) htn = rotPerm n t s htn := by
  ext i
  by_cases hi : i.1 < t
  · rw [rotPerm_lt htn ht0 hi, rotPerm_lt htn ht0 hi, Nat.add_mod_mod]
  · rw [rotPerm_ge htn (by omega), rotPerm_ge htn (by omega)]

lemma prefixRot_zero {n : ℕ} (π : Equiv.Perm (Fin n)) {t : ℕ} (htn : t ≤ n) :
    prefixRot π t 0 htn = π := by
  unfold prefixRot; rw [rotPerm_zero n t htn, Equiv.refl_trans]

lemma prefixRot_prefixRot {n : ℕ} (π : Equiv.Perm (Fin n)) {t : ℕ} (htn : t ≤ n) (s1 s2 : ℕ) :
    prefixRot (prefixRot π t s1 htn) t s2 htn = prefixRot π t (s2 + s1) htn := by
  unfold prefixRot
  rw [← Equiv.trans_assoc, rotPerm_add n t s2 s1 htn]

lemma prefixRot_mod {n : ℕ} (π : Equiv.Perm (Fin n)) {t : ℕ} (htn : t ≤ n) (ht0 : 0 < t) (s : ℕ) :
    prefixRot π t (s % t) htn = prefixRot π t s htn := by
  unfold prefixRot; rw [rotPerm_mod n t s htn ht0]

lemma prefixRot_apply_zero {n : ℕ} (π : Equiv.Perm (Fin n)) {t s : ℕ} (htn : t ≤ n) (hs : s < t) :
    prefixRot π t s htn ⟨0, by omega⟩ = π ⟨s, by omega⟩ := by
  unfold prefixRot
  simp only [Equiv.trans_apply]
  congr 1; ext
  rw [rotPerm_lt htn (by omega) (show (⟨0, by omega⟩ : Fin n).1 < t by dsimp; omega)]
  simp [Nat.mod_eq_of_lt hs]

lemma prefixRot_apply_lt {n : ℕ} (π : Equiv.Perm (Fin n)) {t s m : ℕ}
    (htn : t ≤ n) (hm : m < t) :
    prefixRot π t s htn ⟨m, lt_of_lt_of_le hm htn⟩ =
      π ⟨(m + s) % t, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) htn⟩ := by
  unfold prefixRot; simp only [Equiv.trans_apply]
  congr 1; ext
  exact rotPerm_lt htn (by omega) (show (⟨m, lt_of_lt_of_le hm htn⟩ : Fin n).1 < t by dsimp; omega)

lemma prefixRot_prefSet {n : ℕ} (π : Equiv.Perm (Fin n)) {t : ℕ} (htn : t ≤ n) (s : ℕ) :
    prefSet (prefixRot π t s htn) t = prefSet π t := by
  by_cases ht0 : t = 0
  · subst ht0; simp [prefSet]
  · have htp : 0 < t := Nat.pos_of_ne_zero ht0
    ext x
    simp only [prefSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, prefixRot,
      Equiv.trans_apply]
    constructor
    · rintro ⟨i, hi, rfl⟩
      refine ⟨rotPerm n t s htn i, ?_, rfl⟩
      rw [rotPerm_lt htn htp hi]; exact Nat.mod_lt _ htp
    · rintro ⟨j, hj, rfl⟩
      refine ⟨(rotPerm n t s htn).symm j, ?_, by simp⟩
      by_contra hge; push Not at hge
      have hfix := rotPerm_ge (n := n) (t := t) (s := s) htn hge
      have heq : j = (rotPerm n t s htn).symm j := by
        simpa [hfix] using (Equiv.apply_symm_apply (rotPerm n t s htn) j).symm
      omega

lemma prefSum_prefixRot {n : ℕ} (c : Fin n → ℝ) (π : Equiv.Perm (Fin n)) {t s : ℕ}
    (htn : t ≤ n) (hs : s < t) :
    ∀ m ≤ t, prefSum c (prefixRot π t s htn) m =
      if s + m ≤ t then prefSum c π (s + m) - prefSum c π s
      else (prefSum c π t - prefSum c π s) + prefSum c π (s + m - t) := by
  intro m hm
  induction m with
  | zero => simp [prefSum_zero, le_of_lt hs]
  | succ m ih =>
    have hm_lt : m < n := by omega
    rw [prefSum_succ c (prefixRot π t s htn) hm_lt, ih (by omega)]
    rw [prefixRot_apply_lt π htn (by omega : m < t)]
    by_cases h1 : s + m < t
    · have h2 : s + (m + 1) ≤ t := by omega
      have h3 : s + m ≤ t := by omega
      have hfin : (⟨(m + s) % t, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) htn⟩ : Fin n) =
          ⟨s + m, by omega⟩ := Fin.ext (by dsimp; rw [add_comm, Nat.mod_eq_of_lt h1])
      rw [if_pos h3, if_pos h2, hfin, show s + (m + 1) = (s + m) + 1 by omega,
        prefSum_succ c π (by omega)]
      ring
    · by_cases h2 : s + m = t
      · have h3 : ¬ s + (m + 1) ≤ t := by omega
        have hfin : (⟨(m + s) % t, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) htn⟩ : Fin n) =
            ⟨0, by omega⟩ := Fin.ext (by dsimp; rw [add_comm, h2, Nat.mod_self])
        rw [if_pos (le_of_eq h2), if_neg h3, h2, hfin]
        have hsub : s + (m + 1) - t = 1 := by omega
        rw [hsub, prefSum_succ c π (by omega), prefSum_zero]
        ring
      · have h3 : ¬ s + (m + 1) ≤ t := by omega
        have h4 : ¬ s + m ≤ t := by omega
        have hlt : s + m - t < t := by omega
        have hfin : (⟨(m + s) % t, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) htn⟩ : Fin n) =
            ⟨s + m - t, by omega⟩ := Fin.ext (by
          dsimp
          have : m + s = (s + m - t) + t := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hlt])
        rw [if_neg h4, if_neg h3, hfin]
        have hsub : s + (m + 1) - t = (s + m - t) + 1 := by omega
        rw [hsub, prefSum_succ c π (by omega)]
        ring

/-- Key Clifton–Huang Smallest-Maximizer Lemma:
If `s0 < t` is the smallest index maximizing `prefSum c π s` over `s < t`, and `prefSum c π t = 1`,
then `prefixRot π t s0 htn` yields at `t`. -/
lemma smallest_max_yieldsAt {n : ℕ} {c : Fin n → ℝ} {π : Equiv.Perm (Fin n)} {t s0 : ℕ}
    (ht1 : 1 ≤ t) (htn : t ≤ n) (hs0 : s0 < t) (hsum : prefSum c π t = 1)
    (hmax : ∀ s < t, prefSum c π s ≤ prefSum c π s0)
    (hfirst : ∀ s < s0, prefSum c π s < prefSum c π s0) :
    yieldsAt c (prefixRot π t s0 htn) t := by
  refine ⟨ht1, htn, ?_, ?_⟩
  · intro j hj1 hjt
    rw [prefSum_prefixRot c π htn hs0 j (by omega)]
    split_ifs with hle
    · by_cases hlt : s0 + j < t
      · linarith [hmax (s0 + j) hlt]
      · have heq : s0 + j = t := by omega
        rw [heq, hsum]
        have h0 := hfirst 0 (by omega)
        rw [prefSum_zero] at h0
        linarith
    · have hlt : s0 + j - t < s0 := by omega
      linarith [hfirst (s0 + j - t) hlt, hsum]
  · rw [← sum_prefSet, prefixRot_prefSet π htn s0, sum_prefSet, hsum]

/-- Existence of a smallest maximizer of a real-valued function on `0..t-1` (`t ≥ 1`). -/
lemma exists_smallest_max (f : ℕ → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    ∃ s0 < t, (∀ s < t, f s ≤ f s0) ∧ (∀ s < s0, f s < f s0) := by
  classical
  have hne : (Finset.range t).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  obtain ⟨m, hm, hm_max⟩ := Finset.exists_max_image (Finset.range t) f hne
  let S := (Finset.range t).filter (fun s => f s = f m)
  have hSne : S.Nonempty := ⟨m, by simp [S, hm]⟩
  let s0 := S.min' hSne
  have hs0_mem : s0 ∈ S := Finset.min'_mem S hSne
  simp only [S, Finset.mem_filter, Finset.mem_range] at hs0_mem
  refine ⟨s0, hs0_mem.1, ?_, ?_⟩
  · intro s hs
    have hle := hm_max s (Finset.mem_range.mpr hs)
    linarith [hs0_mem.2]
  · intro s hs
    have hst : s < t := by omega
    have hle := hm_max s (Finset.mem_range.mpr hst)
    rcases lt_or_eq_of_le hle with hlt | heq
    · linarith [hs0_mem.2]
    · have hmem : s ∈ S := by simp [S, hst, heq]
      have hmin := Finset.min'_le S s hmem
      omega

/-- Clifton–Huang Cyclic Existence Lemma:
Every permutation whose `t`-prefix sums to `1` has a cyclic rotation yielding at `t`. -/
lemma exists_rot_yieldsAt {n : ℕ} {c : Fin n → ℝ} {π : Equiv.Perm (Fin n)} {t : ℕ}
    (ht1 : 1 ≤ t) (htn : t ≤ n) (hsum : prefSum c π t = 1) :
    ∃ s < t, yieldsAt c (prefixRot π t s htn) t := by
  obtain ⟨s0, hs0, hmax, hfirst⟩ := exists_smallest_max (prefSum c π) ht1
  exact ⟨s0, hs0, smallest_max_yieldsAt ht1 htn hs0 hsum hmax hfirst⟩

/-- `π` is **good** at `t` if `π` yields at `t` and has the largest starting coordinate
among all valid cyclic rotations of its `t`-prefix. -/
def IsGoodAt {n : ℕ} (c : Fin n → ℝ) (π : Equiv.Perm (Fin n)) (t : ℕ) : Prop :=
  yieldsAt c π t ∧ ∀ s (hs : s < t) (htn : t ≤ n), yieldsAt c (prefixRot π t s htn) t →
    π ⟨s, lt_of_lt_of_le hs htn⟩ ≤ π ⟨0, lt_of_lt_of_le (lt_of_le_of_lt (Nat.zero_le s) hs) htn⟩

def Yields {n : ℕ} (c : Fin n → ℝ) (π : Equiv.Perm (Fin n)) : Prop :=
  ∃ t, yieldsAt c π t

def IsGood {n : ℕ} (c : Fin n → ℝ) (π : Equiv.Perm (Fin n)) : Prop :=
  ∃ t, IsGoodAt c π t

def IsBad {n : ℕ} (c : Fin n → ℝ) (π : Equiv.Perm (Fin n)) : Prop :=
  ¬ Yields c π

def IsRedundant {n : ℕ} (c : Fin n → ℝ) (π : Equiv.Perm (Fin n)) : Prop :=
  Yields c π ∧ ¬ IsGood c π

lemma isGoodAt_unique_rot {n : ℕ} {c : Fin n → ℝ} {π : Equiv.Perm (Fin n)} {t : ℕ}
    (ht1 : 1 ≤ t) (htn : t ≤ n) (hsum : prefSum c π t = 1) :
    ∃! s, s < t ∧ IsGoodAt c (prefixRot π t s htn) t := by
  classical
  obtain ⟨s_ex, hs_ex_lt, hs_ex_y⟩ := exists_rot_yieldsAt ht1 htn hsum
  let V' : Finset (Fin t) := Finset.univ.filter (fun s : Fin t => yieldsAt c (prefixRot π t s.1 htn) t)
  have hV'ne : V'.Nonempty := ⟨⟨s_ex, hs_ex_lt⟩, by simp [V', hs_ex_y]⟩
  obtain ⟨s1, hs1V', hs1_max⟩ := Finset.exists_max_image V'
    (fun s : Fin t => π ⟨s.1, lt_of_lt_of_le s.2 htn⟩) hV'ne
  simp only [V', Finset.mem_filter, Finset.mem_univ, true_and] at hs1V'
  refine ⟨s1.1, ⟨s1.2, hs1V', ?_⟩, ?_⟩
  · intro r hr _ hy
    rw [prefixRot_prefixRot π htn s1.1 r, ← prefixRot_mod π htn (by omega)] at hy
    have hrmod : (r + s1.1) % t < t := Nat.mod_lt _ (by omega)
    have hmem : (⟨(r + s1.1) % t, hrmod⟩ : Fin t) ∈ V' := by simp [V', hy]
    have hle := hs1_max ⟨(r + s1.1) % t, hrmod⟩ hmem
    have hval1 : prefixRot π t s1.1 htn ⟨r, lt_of_lt_of_le hr htn⟩ =
        π ⟨(r + s1.1) % t, lt_of_lt_of_le hrmod htn⟩ := prefixRot_apply_lt π htn hr
    have hval0 : prefixRot π t s1.1 htn ⟨0, by omega⟩ = π ⟨s1.1, lt_of_lt_of_le s1.2 htn⟩ :=
      prefixRot_apply_zero π htn s1.2
    rw [hval1, hval0]
    exact hle
  · rintro s ⟨hs, hy, hbest⟩
    have hmem : (⟨s, hs⟩ : Fin t) ∈ V' := by simp [V', hy]
    have hle1 : π ⟨s, lt_of_lt_of_le hs htn⟩ ≤ π ⟨s1.1, lt_of_lt_of_le s1.2 htn⟩ :=
      hs1_max ⟨s, hs⟩ hmem
    let r := (t + s1.1 - s) % t
    have hr : r < t := Nat.mod_lt _ (by omega)
    have hadd : (r + s) % t = s1.1 := by
      have h1 : (r + s) % t = (t + s1.1 - s + s) % t := by rw [Nat.mod_add_mod]
      rw [h1]
      have h2 : t + s1.1 - s + s = s1.1 + t := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt s1.2]
    have hy' : yieldsAt c (prefixRot (prefixRot π t s htn) t r htn) t := by
      rw [prefixRot_prefixRot π htn s r, ← prefixRot_mod π htn (by omega), hadd]
      exact hs1V'
    have hle2 := hbest r hr htn hy'
    have hval1 : prefixRot π t s htn ⟨r, lt_of_lt_of_le hr htn⟩ =
        π ⟨s1.1, lt_of_lt_of_le s1.2 htn⟩ := by
      rw [prefixRot_apply_lt π htn hr]; congr 1; exact Fin.ext hadd
    have hval0 : prefixRot π t s htn ⟨0, by omega⟩ = π ⟨s, lt_of_lt_of_le hs htn⟩ :=
      prefixRot_apply_zero π htn hs
    rw [hval1, hval0] at hle2
    have heq : π ⟨s, lt_of_lt_of_le hs htn⟩ = π ⟨s1.1, lt_of_lt_of_le s1.2 htn⟩ :=
      le_antisymm hle1 hle2
    have hfin := π.injective heq
    exact congrArg Fin.val hfin

/-- Number of permutations of `Fin n` whose prefix of length `t` equals a given `t`-subset `S`. -/
lemma card_perm_prefSet_eq {n : ℕ} (S : Finset (Fin n)) :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => prefSet π S.card = S)).card =
      S.card.factorial * (n - S.card).factorial := by
  classical
  let t := S.card
  have htn : t ≤ n := by
    calc t = S.card := rfl
      _ ≤ Finset.univ.card := Finset.card_le_univ S
      _ = n := by simp
  let L : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.1 < t)
  have hLcard : L.card = t := by
    have h := prefSet_card (Equiv.refl (Fin n)) htn
    simpa [prefSet, L] using h
  let A := Finset.univ.filter (fun π : Equiv.Perm (Fin n) => prefSet π t = S)
  have hcardA : A.card = Fintype.card {π : Equiv.Perm (Fin n) // prefSet π t = S} := by
    rw [Fintype.card_subtype]
  rw [hcardA]
  have e : {π : Equiv.Perm (Fin n) // prefSet π t = S} ≃
      (↥L ≃ ↥S) × (↥(Lᶜ : Finset (Fin n)) ≃ ↥(Sᶜ : Finset (Fin n))) :=
    { toFun := fun ⟨π, hπ⟩ =>
        ( { toFun := fun ⟨i, hi⟩ => ⟨π i, by rw [← hπ]; exact Finset.mem_image_of_mem π hi⟩
            invFun := fun ⟨y, hy⟩ => ⟨π.symm y, by
              rw [← hπ] at hy
              rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
              have hiL : i ∈ L := hi
              simpa using hiL⟩
            left_inv := fun ⟨i, _⟩ => by ext; simp
            right_inv := fun ⟨y, _⟩ => by ext; simp },
          { toFun := fun ⟨i, hi⟩ => ⟨π i, by
              simp only [Finset.mem_compl] at hi ⊢
              rw [← hπ]
              intro hmem
              rcases Finset.mem_image.mp hmem with ⟨j, hj, heq⟩
              exact hi (π.injective heq ▸ hj)⟩
            invFun := fun ⟨y, hy⟩ => ⟨π.symm y, by
              simp only [Finset.mem_compl] at hy ⊢
              intro hmem
              have hmem' : y ∈ prefSet π t := by
                have := Finset.mem_image_of_mem π hmem
                simpa [prefSet, L] using this
              rw [hπ] at hmem'
              exact hy hmem'⟩
            left_inv := fun ⟨i, _⟩ => by ext; simp
            right_inv := fun ⟨y, _⟩ => by ext; simp } )
      invFun := fun ⟨f, g⟩ =>
        ⟨ { toFun := fun i =>
              if hi : i ∈ L then (f ⟨i, hi⟩).1 else (g ⟨i, Finset.mem_compl.mpr hi⟩).1
            invFun := fun y =>
              if hy : y ∈ S then (f.symm ⟨y, hy⟩).1 else (g.symm ⟨y, Finset.mem_compl.mpr hy⟩).1
            left_inv := fun i => by
              by_cases hi : i ∈ L
              · have hmem : (f ⟨i, hi⟩).1 ∈ S := (f ⟨i, hi⟩).2
                simp [hi, hmem]
              · have hmem : (g ⟨i, Finset.mem_compl.mpr hi⟩).1 ∉ S :=
                  Finset.mem_compl.mp (g ⟨i, Finset.mem_compl.mpr hi⟩).2
                simp [hi, hmem]
            right_inv := fun y => by
              by_cases hy : y ∈ S
              · have hmem : (f.symm ⟨y, hy⟩).1 ∈ L := (f.symm ⟨y, hy⟩).2
                simp [hy, hmem]
              · have hmem : (g.symm ⟨y, Finset.mem_compl.mpr hy⟩).1 ∉ L :=
                  Finset.mem_compl.mp (g.symm ⟨y, Finset.mem_compl.mpr hy⟩).2
                simp [hy, hmem] },
          by
            ext y
            simp only [prefSet, Finset.mem_image]
            constructor
            · rintro ⟨i, hi, rfl⟩
              have hiL : i ∈ L := hi
              dsimp; rw [dif_pos hiL]
              exact (f ⟨i, hiL⟩).2
            · intro hy
              refine ⟨(f.symm ⟨y, hy⟩).1, (f.symm ⟨y, hy⟩).2, ?_⟩
              have hmem : (f.symm ⟨y, hy⟩).1 ∈ L := (f.symm ⟨y, hy⟩).2
              dsimp; rw [dif_pos hmem]; simp ⟩
      left_inv := fun ⟨π, hπ⟩ => by
        ext i; dsimp
        by_cases hi : i ∈ L <;> simp [hi]
      right_inv := fun ⟨f, g⟩ => by
        refine Prod.ext ?_ ?_
        · ext x; dsimp; rw [dif_pos x.2]
        · ext x; dsimp; rw [dif_neg (Finset.mem_compl.mp x.2)] }
  rw [Fintype.card_congr e, Fintype.card_prod]
  have h1 : Fintype.card (↥L ≃ ↥S) = t.factorial := by
    have eL : ↥L ≃ Fin t := Fintype.equivFinOfCardEq (by simp [hLcard])
    have eS : ↥S ≃ Fin t := Fintype.equivFinOfCardEq (by simp [t])
    have e1 : (↥L ≃ ↥S) ≃ Equiv.Perm (Fin t) :=
      { toFun := fun f => (eL.symm.trans f).trans eS
        invFun := fun p => (eL.trans p).trans eS.symm
        left_inv := fun f => by ext x; simp
        right_inv := fun p => by ext x; simp }
    rw [Fintype.card_congr e1, Fintype.card_perm, Fintype.card_fin]
  have h2 : Fintype.card (↥(Lᶜ : Finset (Fin n)) ≃ ↥(Sᶜ : Finset (Fin n))) = (n - t).factorial := by
    have eLc : ↥(Lᶜ : Finset (Fin n)) ≃ Fin (n - t) :=
      Fintype.equivFinOfCardEq (by simp [hLcard])
    have eSc : ↥(Sᶜ : Finset (Fin n)) ≃ Fin (n - t) :=
      Fintype.equivFinOfCardEq (by simp [t])
    have e2 : (↥(Lᶜ : Finset (Fin n)) ≃ ↥(Sᶜ : Finset (Fin n))) ≃ Equiv.Perm (Fin (n - t)) :=
      { toFun := fun g => (eLc.symm.trans g).trans eSc
        invFun := fun p => (eLc.trans p).trans eSc.symm
        left_inv := fun g => by ext x; simp
        right_inv := fun p => by ext x; simp }
    rw [Fintype.card_congr e2, Fintype.card_perm, Fintype.card_fin]
  rw [h1, h2]

/-- Exact count of permutations starting at a fixed element `x : Fin n`: `(n - 1)!`. -/
lemma card_perm_zero_eq {n : ℕ} (hn : 1 ≤ n) (x : Fin n) :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π ⟨0, by omega⟩ = x)).card =
      (n - 1).factorial := by
  have heq : Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π ⟨0, by omega⟩ = x) =
      Finset.univ.filter (fun π : Equiv.Perm (Fin n) => prefSet π ({x} : Finset (Fin n)).card = {x}) := by
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_singleton]
    have hpref : prefSet π 1 = {π ⟨0, by omega⟩} := by
      ext y
      simp only [prefSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨i, hi, rfl⟩
        congr 1; exact Fin.ext (by dsimp; omega)
      · rintro rfl
        exact ⟨⟨0, by omega⟩, by simp, rfl⟩
    rw [hpref, Finset.singleton_inj]
  rw [heq, card_perm_prefSet_eq {x}]
  simp

open Classical in
/-- Exact count of good permutations yielding a fixed covered subset `S`: `(|S| - 1)! * (n - |S|)!`. -/
lemma card_goodAt_prefSet_eq {n : ℕ} (c : Fin n → ℝ) {S : Finset (Fin n)} (hS : covered c S) :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
      IsGoodAt c π S.card ∧ prefSet π S.card = S)).card =
      (S.card - 1).factorial * (n - S.card).factorial := by
  let t := S.card
  have ht1 : 1 ≤ t := Finset.card_pos.mpr hS.1
  have htn : t ≤ n := by
    calc t = S.card := rfl
      _ ≤ Finset.univ.card := Finset.card_le_univ S
      _ = n := by simp
  let A := Finset.univ.filter (fun π : Equiv.Perm (Fin n) => prefSet π t = S)
  let G := Finset.univ.filter (fun π : Equiv.Perm (Fin n) => IsGoodAt c π t ∧ prefSet π t = S)
  have hA_sum : ∀ π ∈ A, prefSum c π t = 1 := by
    intro π hπ
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hπ
    rw [← sum_prefSet, hπ, hS.2]
  let toGood : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) := fun π =>
    if h : prefSum c π t = 1 then
      prefixRot π t (Classical.choose (isGoodAt_unique_rot ht1 htn h).exists) htn
    else π
  have hmaps : ∀ π ∈ A, toGood π ∈ G := by
    intro π hπ
    have hsum := hA_sum π hπ
    have hspec := Classical.choose_spec (isGoodAt_unique_rot ht1 htn hsum).exists
    simp only [A, G, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    simp only [toGood, hsum, ↓reduceDIte]
    exact ⟨hspec.2, by rw [prefixRot_prefSet, hπ]⟩
  have hfiber : ∀ ρ ∈ G, (A.filter (fun π => toGood π = ρ)).card = t := by
    intro ρ hρ
    simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hρ
    have hfib_eq : A.filter (fun π => toGood π = ρ) =
        (Finset.range t).image (fun s => prefixRot ρ t s htn) := by
      ext π
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range, A, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hπS, hto⟩
        have hsum : prefSum c π t = 1 := by rw [← sum_prefSet, hπS, hS.2]
        simp only [toGood, hsum, ↓reduceDIte] at hto
        let s := Classical.choose (isGoodAt_unique_rot ht1 htn hsum).exists
        have hs : s < t := (Classical.choose_spec (isGoodAt_unique_rot ht1 htn hsum).exists).1
        refine ⟨(t - s) % t, Nat.mod_lt _ (by omega), ?_⟩
        rw [← hto, prefixRot_prefixRot π htn s ((t - s) % t), ← prefixRot_mod π htn (by omega)]
        have hzero : ((t - s) % t + s) % t = 0 := by
          rw [Nat.mod_add_mod, show t - s + s = t by omega, Nat.mod_self]
        rw [hzero, prefixRot_zero]
      · rintro ⟨s, hs, rfl⟩
        have hπS : prefSet (prefixRot ρ t s htn) t = S := by rw [prefixRot_prefSet, hρ.2]
        have hsum : prefSum c (prefixRot ρ t s htn) t = 1 := by rw [← sum_prefSet, hπS, hS.2]
        refine ⟨hπS, ?_⟩
        simp only [toGood, hsum, ↓reduceDIte]
        have huniq := isGoodAt_unique_rot ht1 htn hsum
        let r := (t - s) % t
        have hr : r < t := Nat.mod_lt _ (by omega)
        have hrot_eq : prefixRot (prefixRot ρ t s htn) t r htn = ρ := by
          rw [prefixRot_prefixRot ρ htn s r, ← prefixRot_mod ρ htn (by omega)]
          have hzero : (r + s) % t = 0 := by
            rw [Nat.mod_add_mod, show t - s + s = t by omega, Nat.mod_self]
          rw [hzero, prefixRot_zero]
        have hgood_r : r < t ∧ IsGoodAt c (prefixRot (prefixRot ρ t s htn) t r htn) t :=
          ⟨hr, hrot_eq.symm ▸ hρ.1⟩
        have hchoose_eq : Classical.choose huniq.exists = r :=
          huniq.unique (Classical.choose_spec huniq.exists) hgood_r
        rw [hchoose_eq, hrot_eq]
    rw [hfib_eq, Finset.card_image_of_injOn, Finset.card_range]
    intro s1 hs1 s2 hs2 heq
    rw [Finset.mem_coe, Finset.mem_range] at hs1 hs2
    have h0 := congrArg (fun p : Equiv.Perm (Fin n) => p ⟨0, by omega⟩) heq
    rw [prefixRot_apply_zero ρ htn hs1, prefixRot_apply_zero ρ htn hs2] at h0
    exact congrArg Fin.val (ρ.injective h0)
  have hmul : A.card = t * G.card := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    calc ∑ ρ ∈ G, (A.filter (fun π => toGood π = ρ)).card
        = ∑ _ρ ∈ G, t := Finset.sum_congr rfl hfiber
      _ = G.card * t := by simp
      _ = t * G.card := mul_comm _ _
  have hAcard : A.card = t.factorial * (n - t).factorial := card_perm_prefSet_eq S
  have hfact : t.factorial = t * (t - 1).factorial := by
    cases hk : t with
    | zero => omega
    | succ k => simp [Nat.factorial_succ]
  have hpos : 0 < t := by omega
  have hGeq : t * G.card = t * ((t - 1).factorial * (n - t).factorial) := by
    calc t * G.card = A.card := hmul.symm
      _ = t.factorial * (n - t).factorial := hAcard
      _ = t * (t - 1).factorial * (n - t).factorial := by rw [hfact]
      _ = t * ((t - 1).factorial * (n - t).factorial) := by ring
  exact Nat.eq_of_mul_eq_mul_left hpos hGeq

open Classical in
/-- Clifton–Huang Permutation Decomposition:
`weight c = 1 - (|B| + |R|) / n!`. -/
theorem weight_eq_one_sub_bad_red {n : ℕ} (c : Fin n → ℝ) :
    weight c = 1 -
      (((Finset.univ.filter (fun π : Equiv.Perm (Fin n) => IsBad c π)).card : ℝ) +
       ((Finset.univ.filter (fun π : Equiv.Perm (Fin n) => IsRedundant c π)).card : ℝ)) /
      (n.factorial : ℝ) := by
  let G := Finset.univ.filter (fun π : Equiv.Perm (Fin n) => IsGood c π)
  let B := Finset.univ.filter (fun π : Equiv.Perm (Fin n) => IsBad c π)
  let R := Finset.univ.filter (fun π : Equiv.Perm (Fin n) => IsRedundant c π)
  have hpart : G.card + B.card + R.card = n.factorial := by
    have hdisj1 : Disjoint G B := by
      rw [Finset.disjoint_filter]
      intro π _ ⟨t, ht, _⟩ hB
      exact hB ⟨t, ht⟩
    have hdisj2 : Disjoint (G ∪ B) R := by
      rw [Finset.disjoint_left]
      intro π hGB hR
      simp only [Finset.mem_union, G, B, R, Finset.mem_filter, Finset.mem_univ, true_and] at hGB hR
      rcases hGB with hG | hB
      · exact hR.2 hG
      · exact hB hR.1
    have hunion : G ∪ B ∪ R = Finset.univ := by
      ext π
      simp only [Finset.mem_union, G, B, R, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      by_cases hY : Yields c π
      · by_cases hG : IsGood c π
        · exact Or.inl (Or.inl hG)
        · exact Or.inr ⟨hY, hG⟩
      · exact Or.inl (Or.inr hY)
    have hcard := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
      Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hcard
    exact hcard
  let Cov := (Finset.univ : Finset (Finset (Fin n))).filter (fun S => covered c S)
  let toSet : Equiv.Perm (Fin n) → Finset (Fin n) := fun π =>
    if h : IsGood c π then prefSet π (Classical.choose h) else ∅
  have hmaps : ∀ π ∈ G, toSet π ∈ Cov := by
    intro π hπ
    simp only [G, Cov, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    simp only [toSet, dif_pos hπ]
    exact yieldsAt_covered (Classical.choose_spec hπ).1
  have hGcard : (G.card : ℝ) / (n.factorial : ℝ) = weight c := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    unfold weight
    rw [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun S hS => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    have hfib : (G.filter (fun π => toSet π = S)).card =
        (S.card - 1).factorial * (n - S.card).factorial := by
      have heq : G.filter (fun π => toSet π = S) =
          Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
            IsGoodAt c π S.card ∧ prefSet π S.card = S) := by
        ext π
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, G]
        constructor
        · rintro ⟨hG, hto⟩
          simp only [toSet, dif_pos hG] at hto
          have hspec := Classical.choose_spec hG
          have hcard : S.card = Classical.choose hG := by
            rw [← hto, prefSet_card π hspec.1.2.1]
          rw [hcard]
          exact ⟨hspec, hto⟩
        · rintro ⟨hgood, hpref⟩
          have hG : IsGood c π := ⟨S.card, hgood⟩
          refine ⟨hG, ?_⟩
          simp only [toSet, dif_pos hG]
          have hspec := Classical.choose_spec hG
          have hteq : Classical.choose hG = S.card := yieldsAt_unique hspec.1 hgood.1
          rw [hteq, hpref]
      rw [heq, card_goodAt_prefSet_eq c hS]
    rw [hfib]
    unfold pointWeight
    have ht1 : 1 ≤ S.card := Finset.card_pos.mpr hS.1
    have htn : S.card ≤ n := by
      calc S.card ≤ Finset.univ.card := Finset.card_le_univ S
        _ = n := by simp
    have hchoose := Nat.choose_mul_factorial_mul_factorial htn
    have hfact_s : S.card * (S.card - 1).factorial = S.card.factorial := by
      cases hk : S.card with
      | zero => omega
      | succ k => simp [Nat.factorial_succ]
    have hn_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hch_pos : 0 < Nat.choose n S.card := Nat.choose_pos htn
    have hden_pos : (0 : ℝ) < (S.card : ℝ) * (Nat.choose n S.card : ℝ) := by
      have h1 : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (by omega)
      have h2 : (0 : ℝ) < (Nat.choose n S.card : ℝ) := Nat.cast_pos.mpr hch_pos
      exact mul_pos h1 h2
    rw [div_eq_div_iff (ne_of_gt hn_pos) (ne_of_gt hden_pos)]
    have hnat : ((S.card - 1).factorial * (n - S.card).factorial) * (S.card * Nat.choose n S.card) =
        n.factorial := by
      calc ((S.card - 1).factorial * (n - S.card).factorial) * (S.card * Nat.choose n S.card)
          = Nat.choose n S.card * (S.card * (S.card - 1).factorial) * (n - S.card).factorial := by ring
        _ = Nat.choose n S.card * S.card.factorial * (n - S.card).factorial := by rw [hfact_s]
        _ = n.factorial := hchoose
    have hreal : (((S.card - 1).factorial : ℝ) * ((n - S.card).factorial : ℝ)) *
        ((S.card : ℝ) * (Nat.choose n S.card : ℝ)) = (n.factorial : ℝ) := by
      exact_mod_cast hnat
    push_cast
    linarith
  rw [← hGcard]
  have hn_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hpartR : (G.card : ℝ) + (B.card : ℝ) + (R.card : ℝ) = (n.factorial : ℝ) := by
    exact_mod_cast hpart
  field_simp [ne_of_gt hn_pos]
  linarith

/-- Clifton–Huang Upper Bound: `weight c ≤ 1` for every hyperplane `c`. -/
theorem weight_le_one {n : ℕ} (c : Fin n → ℝ) : weight c ≤ 1 := by
  classical
  rw [weight_eq_one_sub_bad_red]
  have hnonneg : (0 : ℝ) ≤
      (((Finset.univ.filter (fun π : Equiv.Perm (Fin n) => IsBad c π)).card : ℝ) +
       ((Finset.univ.filter (fun π : Equiv.Perm (Fin n) => IsRedundant c π)).card : ℝ)) /
      (n.factorial : ℝ) := by positivity
  linarith

/-- Key Helper (Claim 7): If `π` yields at `t` and is NOT turnable (no `1 ≤ s < t` yields at `t`),
then every proper nonempty prefix sum `prefSum c π s` (`1 ≤ s < t`) is `≤ 0`. -/
lemma not_turnable_imp_prefSum_le_zero {n : ℕ} {c : Fin n → ℝ} {π : Equiv.Perm (Fin n)} {t : ℕ}
    (hy : yieldsAt c π t)
    (hnot : ∀ s, 1 ≤ s → s < t → ¬ yieldsAt c (prefixRot π t s hy.2.1) t) :
    ∀ s, 1 ≤ s → s < t → prefSum c π s ≤ 0 := by
  intro s hs1 hst
  by_contra hpos
  push Not at hpos
  obtain ⟨s0, hs0_lt, hmax, hfirst⟩ := exists_smallest_max (prefSum c π) hy.1
  have hs0_pos : 1 ≤ s0 := by
    by_contra h0
    have hs0_eq : s0 = 0 := by omega
    have hle := hmax s hst
    rw [hs0_eq, prefSum_zero] at hle
    linarith
  have hy0 := smallest_max_yieldsAt hy.1 hy.2.1 hs0_lt hy.2.2.2 hmax hfirst
  exact hnot s0 hs0_pos hs0_lt hy0

/-! ### 3. Weight-1 Characterization (Das–Djaljapayan–Lin–Yu Theorem 3, Sufficiency) -/

/-- Discrete intermediate value theorem for integer-valued sequences with upward steps `≤ 1`. -/
lemma discrete_ivt {f : ℕ → ℤ} {a b : ℕ} (hab : a ≤ b) (hstep : ∀ k, a ≤ k → k < b → f (k + 1) ≤ f k + 1)
    {v : ℤ} (hfa : f a ≤ v) (hfb : v ≤ f b) :
    ∃ k, a ≤ k ∧ k ≤ b ∧ f k = v := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    exact ⟨0, le_rfl, le_rfl, le_antisymm hfa hfb⟩
  | succ b ih =>
    by_cases heq : a = b + 1
    · subst heq; exact ⟨b + 1, le_rfl, le_rfl, le_antisymm hfa hfb⟩
    · have hab' : a ≤ b := by omega
      by_cases hle : v ≤ f b
      · obtain ⟨k, h1, h2, h3⟩ := ih hab' (fun k hk1 hk2 => hstep k hk1 (by omega)) hle
        exact ⟨k, h1, by omega, h3⟩
      · have hlt : f b < v := by omega
        have hs := hstep b hab' (by omega)
        exact ⟨b + 1, by omega, le_rfl, by omega⟩

/-- Every hyperplane with `c_i ∈ ℤ`, `c_i ≤ 1`, and `∑ c_i ≥ 1` has `weight c = 1`. -/
theorem weight_eq_one_of_int_le_one_sum_ge_one {n : ℕ} {c : Fin n → ℝ}
    (hint : ∀ i, ∃ z : ℤ, c i = z) (hle : ∀ i, c i ≤ 1) (hsum : 1 ≤ ∑ i, c i) :
    weight c = 1 := by
  classical
  let z : Fin n → ℤ := fun i => Classical.choose (hint i)
  have hz : ∀ i, c i = (z i : ℝ) := fun i => Classical.choose_spec (hint i)
  have hz_le : ∀ i, z i ≤ 1 := fun i => by
    have h := hle i; rw [hz i] at h; exact_mod_cast h
  have hz_sum : 1 ≤ ∑ i, z i := by
    have h : (1 : ℝ) ≤ ∑ i, (z i : ℝ) := by simpa [hz] using hsum
    exact_mod_cast h
  have hpref_int : ∀ (π : Equiv.Perm (Fin n)) (k : ℕ),
      prefSum c π k = ((∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k), z (π i) : ℤ) : ℝ) := by
    intro π k; unfold prefSum; push_cast; exact Finset.sum_congr rfl fun i _ => hz (π i)
  have hB : ∀ π : Equiv.Perm (Fin n), Yields c π := by
    intro π
    let f : ℕ → ℤ := fun k => ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k), z (π i)
    have hf0 : f 0 = 0 := by simp [f]
    have hfn : 1 ≤ f n := by
      have hset : Finset.univ.filter (fun i : Fin n => i.1 < n) = Finset.univ := by ext i; simp
      simp only [f, hset, Equiv.sum_comp π z]
      exact hz_sum
    have hstep : ∀ k, 0 ≤ k → k < n → f (k + 1) ≤ f k + 1 := by
      intro k _ hk
      have hset : Finset.univ.filter (fun i : Fin n => i.1 < k + 1) =
          insert ⟨k, hk⟩ (Finset.univ.filter (fun i : Fin n => i.1 < k)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnotin : (⟨k, hk⟩ : Fin n) ∉ Finset.univ.filter (fun i : Fin n => i.1 < k) := by simp
      have hsucc : f (k + 1) = f k + z (π ⟨k, hk⟩) := by
        dsimp [f]
        rw [hset, Finset.sum_insert hnotin]
        ring
      linarith [hz_le (π ⟨k, hk⟩)]
    obtain ⟨t0, _, ht0n, ht0eq⟩ := discrete_ivt (Nat.zero_le n) hstep (by omega : f 0 ≤ 1) hfn
    let T := (Finset.range (n + 1)).filter (fun k => f k = 1)
    have hTne : T.Nonempty := ⟨t0, by simp [T, Nat.lt_succ_of_le ht0n, ht0eq]⟩
    let t := T.min' hTne
    have ht_mem : t ∈ T := Finset.min'_mem T hTne
    simp only [T, Finset.mem_filter, Finset.mem_range] at ht_mem
    have ht1 : 1 ≤ t := by
      by_contra h0
      have ht0 : t = 0 := by omega
      rw [ht0, hf0] at ht_mem; omega
    refine ⟨t, ht1, by omega, ?_, ?_⟩
    · intro j hj1 hjt
      rw [hpref_int]
      have hne1 : f j ≠ 1 := by
        intro hfj
        have hmem : j ∈ T := by simp [T, show j < n + 1 by omega, hfj]
        have := Finset.min'_le T j hmem
        omega
      have hle0 : f j ≤ 0 := by
        by_contra hge1
        have hge2 : 1 ≤ f j := by omega
        obtain ⟨k, _, hkj, hkeq⟩ := discrete_ivt (Nat.zero_le j)
          (fun k hk1 hk2 => hstep k hk1 (by omega)) (by omega : f 0 ≤ 1) hge2
        have hmem : k ∈ T := by simp [T, show k < n + 1 by omega, hkeq]
        have := Finset.min'_le T k hmem
        omega
      exact_mod_cast (by omega : f j < 1)
    · rw [hpref_int]
      change ((f t : ℤ) : ℝ) = 1
      rw [ht_mem.2]; norm_num
  have hR : ∀ π : Equiv.Perm (Fin n), ¬ IsRedundant c π := by
    intro π ⟨⟨t, hy⟩, hnotG⟩
    apply hnotG
    refine ⟨t, hy, ?_⟩
    intro s hs htn hy_s
    by_cases hs0 : s = 0
    · subst hs0; exact le_rfl
    · exfalso
      have hlt1 := hy_s.2.2.1 (t - s) (by omega) (by omega)
      rw [prefSum_prefixRot c π htn hs (t - s) (by omega)] at hlt1
      have hle_ts : s + (t - s) ≤ t := by omega
      rw [if_pos hle_ts, show s + (t - s) = t by omega, hy.2.2.2] at hlt1
      have hpos : 0 < prefSum c π s := by linarith
      have hlt_s := hy.2.2.1 s (by omega) hs
      rw [hpref_int] at hpos hlt_s
      have hposZ : (0 : ℤ) < ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < s), z (π i) := by
        exact_mod_cast hpos
      have hltZ : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < s), z (π i) < 1 := by
        exact_mod_cast hlt_s
      omega
  rw [weight_eq_one_sub_bad_red]
  have hB0 : (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => IsBad c π)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro π _; simp [IsBad, hB π]
  have hR0 : (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => IsRedundant c π)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro π _; simp [hR π]
  rw [hB0, hR0]
  norm_num

/-! ### 4. Case 2: Non-Integral Maximal Hyperplanes Have `≥ 3` Non-Integral Coordinates -/

open Classical in
/-- If `c` is maximal and has at least one non-integral coordinate, then `c` has at least `3`
non-integral coordinates. -/
theorem maximal_ge_three_nonint {n : ℕ} {c : Fin n → ℝ} (hmax : IsMaximal c)
    (hnonint : ∃ i, ¬ ∃ z : ℤ, c i = z) :
    3 ≤ (Finset.univ.filter (fun i : Fin n => ¬ ∃ z : ℤ, c i = z)).card := by
  let F := Finset.univ.filter (fun i : Fin n => ¬ ∃ z : ℤ, c i = z)
  change 3 ≤ F.card
  have hFne : F.Nonempty := by
    rcases hnonint with ⟨i, hi⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hFpos : 1 ≤ F.card := Finset.card_pos.mpr hFne
  by_contra hlt3
  have hcases : F.card = 1 ∨ F.card = 2 := by omega
  rcases hcases with h1 | h2
  · obtain ⟨u, hFu⟩ := Finset.card_eq_one.mp h1
    have huF : u ∈ F := by rw [hFu]; exact Finset.mem_singleton_self u
    have hu_notint : ¬ ∃ z : ℤ, c u = z := (Finset.mem_filter.mp huF).2
    obtain ⟨S, hScov, huS⟩ := maximal_every_coord_used hmax u
    have hrest_int : ∀ j ∈ S.erase u, ∃ z : ℤ, c j = z := by
      intro j hj
      have hjne : j ≠ u := (Finset.mem_erase.mp hj).1
      have hjnotF : j ∉ F := by rw [hFu]; simp [hjne]
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hjnotF
      exact hjnotF
    have hsum_int : ∃ Z : ℤ, ∑ j ∈ S.erase u, c j = Z := by
      refine ⟨∑ j ∈ S.erase u, if h : ∃ z : ℤ, c j = z then Classical.choose h else 0, ?_⟩
      push_cast
      refine Finset.sum_congr rfl fun j hj => ?_
      have h := hrest_int j hj
      simp only [h, ↓reduceDIte]
      exact Classical.choose_spec h
    rcases hsum_int with ⟨Z, hZ⟩
    have hsplit := Finset.add_sum_erase S c huS
    rw [hScov.2, hZ] at hsplit
    exact hu_notint ⟨1 - Z, by push_cast; linarith⟩
  · obtain ⟨u, v, huv, hFuv⟩ := Finset.card_eq_two.mp h2
    have huF : u ∈ F := by rw [hFuv]; simp
    have hvF : v ∈ F := by rw [hFuv]; simp
    have hu_notint : ¬ ∃ z : ℤ, c u = z := (Finset.mem_filter.mp huF).2
    have hv_notint : ¬ ∃ z : ℤ, c v = z := (Finset.mem_filter.mp hvF).2
    have hsum_int_of_disj : ∀ T : Finset (Fin n), u ∉ T → v ∉ T → ∃ Z : ℤ, ∑ j ∈ T, c j = Z := by
      intro T huT hvT
      refine ⟨∑ j ∈ T, if h : ∃ z : ℤ, c j = z then Classical.choose h else 0, ?_⟩
      push_cast
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjnotF : j ∉ F := by
        rw [hFuv]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => huT (h ▸ hj), fun h => hvT (h ▸ hj)⟩
      have h : ∃ z : ℤ, c j = z := by
        simpa [F] using hjnotF
      simp only [h, ↓reduceDIte]
      exact Classical.choose_spec h
    have hboth : ∀ S, covered c S → (u ∈ S ↔ v ∈ S) := by
      intro S hScov
      constructor
      · intro huS
        by_contra hvS
        obtain ⟨Z, hZ⟩ := hsum_int_of_disj (S.erase u) (by simp) (by simp [hvS])
        have hsplit := Finset.add_sum_erase S c huS
        rw [hScov.2, hZ] at hsplit
        exact hu_notint ⟨1 - Z, by push_cast; linarith⟩
      · intro hvS
        by_contra huS
        obtain ⟨Z, hZ⟩ := hsum_int_of_disj (S.erase v) (by simp [huS]) (by simp)
        have hsplit := Finset.add_sum_erase S c hvS
        rw [hScov.2, hZ] at hsplit
        exact hv_notint ⟨1 - Z, by push_cast; linarith⟩
    let c' : Fin n → ℝ := Function.update (Function.update c u 1) v (c u + c v - 1)
    have hsub : ∀ S, covered c S → covered c' S := by
      intro S hScov
      refine ⟨hScov.1, ?_⟩
      by_cases huS : u ∈ S
      · have hvS : v ∈ S := (hboth S hScov).mp huS
        have hvS' : v ∈ S.erase u := Finset.mem_erase.mpr ⟨huv.symm, hvS⟩
        have hsum1 : ∑ j ∈ S, c' j = c' u + (c' v + ∑ j ∈ (S.erase u).erase v, c' j) := by
          rw [← Finset.add_sum_erase S c' huS, ← Finset.add_sum_erase (S.erase u) c' hvS']
        have hsum2 : ∑ j ∈ S, c j = c u + (c v + ∑ j ∈ (S.erase u).erase v, c j) := by
          rw [← Finset.add_sum_erase S c huS, ← Finset.add_sum_erase (S.erase u) c hvS']
        have hrest : ∑ j ∈ (S.erase u).erase v, c' j = ∑ j ∈ (S.erase u).erase v, c j := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjv : j ≠ v := (Finset.mem_erase.mp hj).1
          have hju : j ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          simp [c', hjv, hju]
        have hcu' : c' u = 1 := by simp [c', huv]
        have hcv' : c' v = c u + c v - 1 := by simp [c']
        rw [hsum1, hcu', hcv', hrest]
        linarith [hsum2, hScov.2]
      · have hvS : v ∉ S := fun h => huS ((hboth S hScov).mpr h)
        calc ∑ j ∈ S, c' j = ∑ j ∈ S, c j := by
              refine Finset.sum_congr rfl fun j hj => ?_
              have hju : j ≠ u := fun h => huS (h ▸ hj)
              have hjv : j ≠ v := fun h => hvS (h ▸ hj)
              simp [c', hjv, hju]
          _ = 1 := hScov.2
    have hcov_u : covered c' {u} := ⟨Finset.singleton_nonempty u, by simp [c', huv]⟩
    have hcu : covered c {u} := hmax c' hsub {u} hcov_u
    have hcu1 : c u = 1 := by simpa [covered] using hcu.2
    exact hu_notint ⟨1, by simpa using hcu1⟩

/-! ### 5. Case 3: Universal Stability for `≥ 3` Non-Integral Coordinates -/

/-- A subset of `Fin m` with no two adjacent elements has size at most `(m + 1) / 2`. -/
lemma card_no_adj {m : ℕ} (A : Finset (Fin m))
    (hnoadj : ∀ i (hi : i + 1 < m), ¬ (⟨i, by omega⟩ ∈ A ∧ ⟨i + 1, hi⟩ ∈ A)) :
    2 * A.card ≤ m + 1 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => simp [Finset.eq_empty_of_isEmpty A]
    | 1 =>
      have hle : A.card ≤ 1 := by
        calc A.card ≤ (Finset.univ : Finset (Fin 1)).card := Finset.card_le_univ A
          _ = 1 := by simp
      omega
    | k + 2 =>
      let A_lo : Finset (Fin k) := Finset.univ.filter (fun x : Fin k => ⟨x.1, by omega⟩ ∈ A)
      let A_hi : Finset (Fin (k + 2)) := A.filter (fun x => k ≤ x.1)
      have hcard_lo : A_lo.card = (A.filter (fun x => x.1 < k)).card := by
        refine Finset.card_bij (fun x _ => (⟨x.1, by omega⟩ : Fin (k + 2))) ?_ ?_ ?_
        · intro x hx
          simp only [A_lo, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          exact Finset.mem_filter.mpr ⟨hx, x.2⟩
        · intro x _ y _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro y hy
          simp only [Finset.mem_filter] at hy
          exact ⟨⟨y.1, hy.2⟩, by simp [A_lo, hy.1], Fin.ext rfl⟩
      have hsplit : A.card = A_lo.card + A_hi.card := by
        rw [hcard_lo]
        have hdisj : Disjoint (A.filter (fun x => x.1 < k)) A_hi := by
          rw [Finset.disjoint_filter]; intro x _ h1 h2; omega
        have hunion : A.filter (fun x => x.1 < k) ∪ A_hi = A := by
          ext x; simp only [Finset.mem_union, Finset.mem_filter, A_hi]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro h; by_cases hx : x.1 < k
            · exact Or.inl ⟨h, hx⟩
            · exact Or.inr ⟨h, by omega⟩
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      have hlo : 2 * A_lo.card ≤ k + 1 := by
        apply ih k (by omega) A_lo
        intro i hi ⟨h1, h2⟩
        simp only [A_lo, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hnoadj i (by omega) ⟨h1, h2⟩
      have hhi : A_hi.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro x hx y hy
        simp only [A_hi, Finset.mem_filter] at hx hy
        by_contra hne
        have hcases : (x.1 = k ∧ y.1 = k + 1) ∨ (x.1 = k + 1 ∧ y.1 = k) := by
          have : x.1 ≠ y.1 := fun h => hne (Fin.ext h)
          omega
        rcases hcases with ⟨hxk, hyk⟩ | ⟨hxk, hyk⟩
        · have hx1 : x = ⟨k, by omega⟩ := Fin.ext hxk
          have hy1 : y = ⟨k + 1, by omega⟩ := Fin.ext hyk
          exact hnoadj k (by omega) ⟨hx1 ▸ hx.1, hy1 ▸ hy.1⟩
        · have hy1 : y = ⟨k, by omega⟩ := Fin.ext hyk
          have hx1 : x = ⟨k + 1, by omega⟩ := Fin.ext hxk
          exact hnoadj k (by omega) ⟨hy1 ▸ hy.1, hx1 ▸ hx.1⟩
      omega

/-- Helper: sum of a finite family of integers in `ℝ` is an integer. -/
lemma sum_int_of_forall_int {α : Type*} (S : Finset α) (f : α → ℝ)
    (h : ∀ x ∈ S, ∃ z : ℤ, f x = z) : ∃ Z : ℤ, ∑ x ∈ S, f x = Z := by
  classical
  refine ⟨∑ x ∈ S, if hx : ∃ z : ℤ, f x = z then Classical.choose hx else 0, ?_⟩
  push_cast
  refine Finset.sum_congr rfl fun x hx => ?_
  have h1 := h x hx
  simp only [dif_pos h1]
  exact Classical.choose_spec h1

/-- Helper: adding a non-integer and an integer gives a non-integer. -/
lemma not_int_add_int {x y : ℝ} (hx : ¬ ∃ z : ℤ, x = z) (hy : ∃ z : ℤ, y = z) :
    ¬ ∃ z : ℤ, x + y = z := by
  rintro ⟨z, hz⟩
  rcases hy with ⟨w, rfl⟩
  exact hx ⟨z - w, by push_cast; linarith⟩

/-- Helper: difference of partial sums `prefSum c π b - prefSum c π a` for `a ≤ b ≤ n`. -/
lemma prefSum_sub_eq_sum {n : ℕ} (c : Fin n → ℝ) (π : Equiv.Perm (Fin n)) {a b : ℕ} (hab : a ≤ b) :
    prefSum c π b - prefSum c π a =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => a ≤ i.1 ∧ i.1 < b), c (π i) := by
  unfold prefSum
  have hdisj : Disjoint (Finset.univ.filter (fun i : Fin n => i.1 < a))
      (Finset.univ.filter (fun i : Fin n => a ≤ i.1 ∧ i.1 < b)) := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
  have hunion : Finset.univ.filter (fun i : Fin n => i.1 < a) ∪
      Finset.univ.filter (fun i : Fin n => a ≤ i.1 ∧ i.1 < b) =
      Finset.univ.filter (fun i : Fin n => i.1 < b) := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [← hunion, Finset.sum_union hdisj]
  ring

/-- Universal stability when the first `r ≥ 3` coordinates are precisely the non-integral ones. -/
lemma weight_le_of_ge_three_nonint_prefix {n r : ℕ} {c : Fin n → ℝ}
    (hn : 3 ≤ n) (hr : 3 ≤ r) (hrn : r ≤ n)
    (hF : ∀ i : Fin n, (¬ ∃ z : ℤ, c i = z) ↔ i.1 < r) :
    weight c ≤ 1 - 3 / (2 * (n : ℝ)) := by
  classical
  let S_F := Finset.univ.filter (fun π : Equiv.Perm (Fin n) => (π ⟨0, by omega⟩).1 < r)
  let B_F := S_F.filter (fun π => IsBad c π)
  let R_F := S_F.filter (fun π => IsRedundant c π)
  let Turnable : Equiv.Perm (Fin n) → Prop := fun π =>
    ∃ t, ∃ (hG : IsGoodAt c π t), ∃ s, 1 ≤ s ∧ s < t ∧ yieldsAt c (prefixRot π t s hG.1.2.1) t
  let NonTurnable : Equiv.Perm (Fin n) → Prop := fun π =>
    IsGood c π ∧ ¬ Turnable π
  let G_turn := S_F.filter Turnable
  let G_non := S_F.filter NonTurnable
  -- Step 1: Partition `S_F = B_F ⊔ R_F ⊔ G_turn ⊔ G_non`.
  have hSF_card : S_F.card = r * (n - 1).factorial := by
    let Ffin : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => x.1 < r)
    have hFfin_card : Ffin.card = r := by
      have h := prefSet_card (Equiv.refl (Fin n)) hrn
      simpa [prefSet, Ffin] using h
    have hmaps : ∀ π ∈ S_F, π ⟨0, by omega⟩ ∈ Ffin := by
      intro π hπ; simp only [S_F, Ffin, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢; exact hπ
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfib : ∀ x ∈ Ffin, (S_F.filter (fun π => π ⟨0, by omega⟩ = x)).card = (n - 1).factorial := by
      intro x hx
      simp only [Ffin, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have heq : S_F.filter (fun π => π ⟨0, by omega⟩ = x) =
          Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π ⟨0, by omega⟩ = x) := by
        ext π; simp only [S_F, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ hx, h⟩⟩
      rw [heq, card_perm_zero_eq (by omega) x]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, hFfin_card]
  have hSF_part : S_F.card = B_F.card + R_F.card + G_turn.card + G_non.card := by
    have h1 : Disjoint B_F R_F := by
      rw [Finset.disjoint_filter]; intro π _ hB hR; exact hB hR.1
    have h2 : Disjoint (B_F ∪ R_F) G_turn := by
      rw [Finset.disjoint_left]; intro π hBR hT
      simp only [Finset.mem_union, B_F, R_F, G_turn, Finset.mem_filter] at hBR hT
      rcases hT.2 with ⟨t, hG, _⟩
      rcases hBR with hB | hR
      · exact hB.2 ⟨t, hG.1⟩
      · exact hR.2.2 ⟨t, hG⟩
    have h3 : Disjoint (B_F ∪ R_F ∪ G_turn) G_non := by
      rw [Finset.disjoint_left]; intro π h12 hN
      simp only [Finset.mem_union, B_F, R_F, G_turn, G_non, Finset.mem_filter] at h12 hN
      rcases h12 with (hB | hR) | hT
      · rcases hN.2.1 with ⟨t, hG⟩; exact hB.2 ⟨t, hG.1⟩
      · exact hR.2.2 hN.2.1
      · exact hN.2.2 hT.2
    have hunion : B_F ∪ R_F ∪ G_turn ∪ G_non = S_F := by
      ext π
      simp only [Finset.mem_union, B_F, R_F, G_turn, G_non, Finset.mem_filter]
      constructor
      · rintro (((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro hS
        by_cases hY : Yields c π
        · by_cases hG : IsGood c π
          · by_cases hT : Turnable π
            · exact Or.inl (Or.inr ⟨hS, hT⟩)
            · exact Or.inr ⟨hS, hG, hT⟩
          · exact Or.inl (Or.inl (Or.inr ⟨hS, hY, hG⟩))
        · exact Or.inl (Or.inl (Or.inl ⟨hS, hY⟩))
    have hcard := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint h3, Finset.card_union_of_disjoint h2,
      Finset.card_union_of_disjoint h1] at hcard
    exact hcard.symm
  -- Step 2: Injection `G_turn ↪ R_F`, so `G_turn.card ≤ R_F.card`.
  have hturn_le : G_turn.card ≤ R_F.card := by
    let f : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) := fun π =>
      if h : Turnable π then
        let t := Classical.choose h
        let hG := Classical.choose (Classical.choose_spec h)
        let s := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
        prefixRot π t s hG.1.2.1
      else π
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro π hπ
      simp only [Finset.mem_coe, G_turn, R_F, Finset.mem_filter] at hπ ⊢
      rcases hπ with ⟨hπS, hT⟩
      simp only [f, dif_pos hT]
      let t := Classical.choose hT
      let hG := Classical.choose (Classical.choose_spec hT)
      let hs_spec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hT))
      let s := Classical.choose (Classical.choose_spec (Classical.choose_spec hT))
      have hs1 : 1 ≤ s := hs_spec.1
      have hst : s < t := hs_spec.2.1
      have hy_rot : yieldsAt c (prefixRot π t s hG.1.2.1) t := hs_spec.2.2
      refine ⟨?_, ⟨t, hy_rot⟩, ?_⟩
      · -- `(prefixRot π t s hG.1.2.1 ⟨0, _⟩).1 < r`
        simp only [S_F, Finset.mem_filter, Finset.mem_univ, true_and] at hπS ⊢
        rw [prefixRot_apply_zero π hG.1.2.1 hst]
        have hle := hG.2 s hst hG.1.2.1 hy_rot
        exact lt_of_le_of_lt hle hπS
      · -- `¬ IsGood c (prefixRot π t s hG.1.2.1)`
        rintro ⟨t', hG'⟩
        have hteq : t' = t := yieldsAt_unique hG'.1 hy_rot
        subst hteq
        have huniq := isGoodAt_unique_rot hG.1.1 hG.1.2.1 hG.1.2.2.2
        have h0 : 0 < t ∧ IsGoodAt c (prefixRot π t 0 hG.1.2.1) t := by
          rw [prefixRot_zero]; exact ⟨by omega, hG⟩
        have hs0 : s = 0 := huniq.unique ⟨hst, hG'⟩ h0
        omega
    · intro π1 hπ1 π2 hπ2 heq
      simp only [Finset.mem_coe, G_turn, Finset.mem_filter] at hπ1 hπ2
      simp only [f, dif_pos hπ1.2, dif_pos hπ2.2] at heq
      let t1 := Classical.choose hπ1.2
      let hG1 := Classical.choose (Classical.choose_spec hπ1.2)
      let s1 := Classical.choose (Classical.choose_spec (Classical.choose_spec hπ1.2))
      let hs1 := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hπ1.2))
      let t2 := Classical.choose hπ2.2
      let hG2 := Classical.choose (Classical.choose_spec hπ2.2)
      let s2 := Classical.choose (Classical.choose_spec (Classical.choose_spec hπ2.2))
      let hs2 := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hπ2.2))
      have hy1 : yieldsAt c (prefixRot π1 t1 s1 hG1.1.2.1) t1 := hs1.2.2
      have hy2 : yieldsAt c (prefixRot π2 t2 s2 hG2.1.2.1) t2 := hs2.2.2
      have hteq : t1 = t2 := yieldsAt_unique hy1 (heq ▸ hy2)
      let ρ := prefixRot π1 t1 s1 hG1.1.2.1
      have hρ_sum : prefSum c ρ t1 = 1 := hy1.2.2.2
      have huniq := isGoodAt_unique_rot hG1.1.1 hG1.1.2.1 hρ_sum
      let r1 := (t1 - s1) % t1
      have hr1 : r1 < t1 := Nat.mod_lt _ (by omega)
      have hrot1 : prefixRot ρ t1 r1 hG1.1.2.1 = π1 := by
        dsimp [ρ]; rw [prefixRot_prefixRot π1 hG1.1.2.1 s1 r1, ← prefixRot_mod π1 hG1.1.2.1 (by omega)]
        have hz : (r1 + s1) % t1 = 0 := by
          rw [Nat.mod_add_mod, show t1 - s1 + s1 = t1 by omega, Nat.mod_self]
        rw [hz, prefixRot_zero]
      let r2 := (t1 - s2) % t1
      have hr2 : r2 < t1 := Nat.mod_lt _ (by omega)
      have hrot2 : prefixRot ρ t1 r2 hG1.1.2.1 = π2 := by
        have hcongr : ∀ {a b : ℕ} (hab : a = b) (ha : a ≤ n) (hb : b ≤ n),
            prefixRot π2 a s2 ha = prefixRot π2 b s2 hb := fun hab _ _ => by subst hab; rfl
        have hρ2 : ρ = prefixRot π2 t1 s2 hG1.1.2.1 := by
          dsimp [ρ]; rw [heq]; exact hcongr hteq.symm hG2.1.2.1 hG1.1.2.1
        rw [hρ2, prefixRot_prefixRot π2 hG1.1.2.1 s2 r2, ← prefixRot_mod π2 hG1.1.2.1 (by omega)]
        have hz : (r2 + s2) % t1 = 0 := by
          have hs2lt : s2 < t1 := hteq ▸ hs2.2.1
          rw [Nat.mod_add_mod, show t1 - s2 + s2 = t1 by omega, Nat.mod_self]
        rw [hz, prefixRot_zero]
      have hG2' : IsGoodAt c π2 t1 := by rwa [hteq]
      have hreq : r1 = r2 := huniq.unique ⟨hr1, hrot1.symm ▸ hG1⟩ ⟨hr2, hrot2.symm ▸ hG2'⟩
      rw [← hrot1, hreq, hrot2]
  -- Step 3: Fiberwise cyclic counting over `C0 = {π0 | π0 0 = 0}` (`|C0| = (n - 1)!`).
  let C0 := Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π ⟨0, by omega⟩ = ⟨0, by omega⟩)
  have hC0_card : C0.card = (n - 1).factorial := card_perm_zero_eq (by omega) ⟨0, by omega⟩
  let toC0 : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) := fun π =>
    prefixRot π n (π.symm ⟨0, by omega⟩).1 le_rfl
  have hmapsC0 : ∀ π ∈ S_F, toC0 π ∈ C0 := by
    intro π _
    simp only [C0, Finset.mem_filter, Finset.mem_univ, true_and, toC0]
    rw [prefixRot_apply_zero π le_rfl (π.symm ⟨0, by omega⟩).2]
    simp
  have hper_cycle : ∀ π0 ∈ C0,
      3 + (G_non.filter (fun π => toC0 π = π0)).card ≤
        (S_F.filter (fun π => toC0 π = π0)).card + (B_F.filter (fun π => toC0 π = π0)).card := by
    intro π0 hπ0
    simp only [C0, Finset.mem_filter, Finset.mem_univ, true_and] at hπ0
    -- Enumerate the `r` positions `p : Fin n` where `(π0 p).1 < r` in increasing order.
    let P : Finset (Fin n) := Finset.univ.filter (fun p : Fin n => (π0 p).1 < r)
    have hPcard : P.card = r := by
      have hbij : P.card = (Finset.univ.filter (fun x : Fin n => x.1 < r)).card := by
        refine Finset.card_bij (fun p _ => π0 p) ?_ ?_ ?_
        · intro p hp; simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
        · intro p1 _ p2 _ h; exact π0.injective h
        · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          exact ⟨π0.symm x, by simp [P, hx], by simp⟩
      rw [hbij]
      have h := prefSet_card (Equiv.refl (Fin n)) hrn
      simpa [prefSet] using h
    let posEmb : Fin r ↪o Fin n := P.orderEmbOfFin hPcard
    let pos : Fin r → ℕ := fun m => (posEmb m).1
    have hpos_lt : ∀ m : Fin r, pos m < n := fun m => (posEmb m).2
    have hpos_mem : ∀ m : Fin r, (π0 (posEmb m)).1 < r := fun m => by
      have hm := P.orderEmbOfFin_mem hPcard m
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      exact hm
    have hpos_strict : ∀ m1 m2 : Fin r, m1 < m2 → pos m1 < pos m2 := fun m1 m2 h => posEmb.strictMono h
    have hpos_zero : pos ⟨0, by omega⟩ = 0 := by
      have h0P : (⟨0, by omega⟩ : Fin n) ∈ P := by simp [P, hπ0]; omega
      have hle : posEmb ⟨0, by omega⟩ ≤ ⟨0, by omega⟩ := by
        have hmem : (⟨0, by omega⟩ : Fin n) ∈ Set.range posEmb := by
          rw [Finset.range_orderEmbOfFin]; exact h0P
        obtain ⟨k, hk⟩ := hmem
        have hk0 : (⟨0, by omega⟩ : Fin r) ≤ k := Nat.zero_le k.1
        have hmono := posEmb.monotone hk0
        rw [hk] at hmono
        exact hmono
      exact Nat.eq_zero_of_le_zero hle
    -- The `r` unfoldings `π_m` starting at `pos m` biject with `S_F.filter (toC0 · = π0)`!
    let rotOf : Fin r → Equiv.Perm (Fin n) := fun m => prefixRot π0 n (pos m) le_rfl
    have hrotOf_mem : ∀ m : Fin r, rotOf m ∈ S_F.filter (fun π => toC0 π = π0) := by
      intro m
      simp only [S_F, Finset.mem_filter, Finset.mem_univ, true_and, rotOf, toC0]
      constructor
      · rw [prefixRot_apply_zero π0 le_rfl (hpos_lt m)]; exact hpos_mem m
      · have hsymm : ((prefixRot π0 n (pos m) le_rfl).symm ⟨0, by omega⟩).1 = (n - pos m) % n := by
          have hpos_lt' := hpos_lt m
          have happ : prefixRot π0 n (pos m) le_rfl ⟨(n - pos m) % n, Nat.mod_lt _ (by omega)⟩ =
              ⟨0, by omega⟩ := by
            rw [prefixRot_apply_lt π0 le_rfl (Nat.mod_lt _ (by omega))]
            have hmod : ((n - pos m) % n + pos m) % n = 0 := by
              rw [Nat.mod_add_mod, show n - pos m + pos m = n by omega, Nat.mod_self]
            have hfin : (⟨((n - pos m) % n + pos m) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
                ⟨0, by omega⟩ := Fin.ext hmod
            rw [hfin, hπ0]
          have heq := (prefixRot π0 n (pos m) le_rfl).symm_apply_eq.mpr happ.symm
          exact congrArg Fin.val heq
        rw [hsymm, prefixRot_prefixRot π0 le_rfl (pos m) ((n - pos m) % n),
          ← prefixRot_mod π0 le_rfl (by omega)]
        have hpos_lt' := hpos_lt m
        have hzero : ((n - pos m) % n + pos m) % n = 0 := by
          rw [Nat.mod_add_mod, show n - pos m + pos m = n by omega, Nat.mod_self]
        rw [hzero, prefixRot_zero]
    have hrotOf_inj : Function.Injective rotOf := by
      intro m1 m2 heq
      have h0 := congrArg (fun p : Equiv.Perm (Fin n) => p ⟨0, by omega⟩) heq
      dsimp [rotOf] at h0
      rw [prefixRot_apply_zero π0 le_rfl (hpos_lt m1), prefixRot_apply_zero π0 le_rfl (hpos_lt m2)] at h0
      exact posEmb.injective (π0.injective h0)
    have hSF_fib : S_F.filter (fun π => toC0 π = π0) = Finset.univ.image rotOf := by
      ext π
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hπS, hto⟩
        simp only [S_F, Finset.mem_filter, Finset.mem_univ, true_and] at hπS
        let q := (n - (π.symm ⟨0, by omega⟩).1) % n
        have hq : q < n := Nat.mod_lt _ (by omega)
        have hπ_eq : π = prefixRot π0 n q le_rfl := by
          rw [← hto]; dsimp [toC0]
          rw [prefixRot_prefixRot π le_rfl _ q, ← prefixRot_mod π le_rfl (by omega)]
          have hlt := (π.symm ⟨0, by omega⟩).2
          have hzero : (q + (π.symm ⟨0, by omega⟩).1) % n = 0 := by
            rw [Nat.mod_add_mod, show n - (π.symm ⟨0, by omega⟩).1 + (π.symm ⟨0, by omega⟩).1 = n by omega,
              Nat.mod_self]
          rw [hzero, prefixRot_zero]
        have hqP : (⟨q, hq⟩ : Fin n) ∈ P := by
          simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
          have h0 : π ⟨0, by omega⟩ = π0 ⟨q, hq⟩ := by
            rw [hπ_eq, prefixRot_apply_zero π0 le_rfl hq]
          rw [← h0]; exact hπS
        have hmem : (⟨q, hq⟩ : Fin n) ∈ Set.range posEmb := by
          rw [Finset.range_orderEmbOfFin]; exact hqP
        obtain ⟨m, hm⟩ := hmem
        refine ⟨m, ?_⟩
        dsimp [rotOf, pos]
        have hmq : (posEmb m).1 = q := congrArg Fin.val hm
        rw [hmq, hπ_eq]
      · rintro ⟨m, rfl⟩
        exact Finset.mem_filter.mp (hrotOf_mem m)
    -- Define interval length `len m` from `pos m` to the next `pos` cyclically.
    let len : Fin r → ℕ := fun m =>
      if h : m.1 + 1 < r then pos ⟨m.1 + 1, h⟩ - pos m else n - pos m
    have hlen_pos : ∀ m : Fin r, 1 ≤ len m := by
      intro m; dsimp [len]; split_ifs with h
      · have := hpos_strict m ⟨m.1 + 1, h⟩ (by simp [Fin.lt_def])
        omega
      · have := hpos_lt m; omega
    have hlen_le : ∀ m : Fin r, len m ≤ n := by
      intro m; dsimp [len]; split_ifs with h
      · have := hpos_lt ⟨m.1 + 1, h⟩; omega
      · omega
    -- Every position `1 ≤ j < len m` in `rotOf m` is an integer!
    have hint_inside : ∀ (m : Fin r) (j : ℕ), 1 ≤ j → (hjlen : j < len m) →
        ∃ z : ℤ, c (rotOf m ⟨j, lt_of_lt_of_le hjlen (hlen_le m)⟩) = z := by
      intro m j hj1 hjlen
      have hpos_m := hpos_lt m
      have hlt_n : pos m + j < n := by
        dsimp [len] at hjlen; split_ifs at hjlen with h
        · have := hpos_lt ⟨m.1 + 1, h⟩; omega
        · omega
      have hval : rotOf m ⟨j, lt_of_lt_of_le hjlen (hlen_le m)⟩ = π0 ⟨pos m + j, hlt_n⟩ := by
        dsimp [rotOf]
        rw [prefixRot_apply_lt π0 le_rfl (lt_of_lt_of_le hjlen (hlen_le m))]
        congr 1; exact Fin.ext (by dsimp; rw [add_comm, Nat.mod_eq_of_lt hlt_n])
      rw [hval]
      by_contra hnotint
      have hmemP : (⟨pos m + j, hlt_n⟩ : Fin n) ∈ P := by
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hF _).mp hnotint
      have hmem : (⟨pos m + j, hlt_n⟩ : Fin n) ∈ Set.range posEmb := by
        rw [Finset.range_orderEmbOfFin]; exact hmemP
      obtain ⟨k, hk⟩ := hmem
      have hpos_k : pos k = pos m + j := congrArg Fin.val hk
      have hmk : m < k := by
        by_contra hle; push Not at hle
        have := posEmb.monotone hle
        have : pos k ≤ pos m := this
        omega
      dsimp [len] at hjlen; split_ifs at hjlen with h
      · have hk_ge : (⟨m.1 + 1, h⟩ : Fin r) ≤ k := by
          rw [Fin.le_def]; dsimp; have : m.1 < k.1 := hmk; omega
        have := posEmb.monotone hk_ge
        have : pos ⟨m.1 + 1, h⟩ ≤ pos k := this
        omega
      · have : k.1 < r := k.2; have : m.1 < k.1 := hmk; omega
    -- Every partial sum `prefSum c (rotOf m) j` for `1 ≤ j ≤ len m` is NON-INTEGRAL!
    have hpref_nonint : ∀ (m : Fin r) (j : ℕ), 1 ≤ j → j ≤ len m →
        ¬ ∃ z : ℤ, prefSum c (rotOf m) j = z := by
      intro m j hj1 hjlen
      have h0 : ¬ ∃ z : ℤ, c (rotOf m ⟨0, by omega⟩) = z := by
        rw [hF]; dsimp [rotOf]
        rw [prefixRot_apply_zero π0 le_rfl (hpos_lt m)]; exact hpos_mem m
      have hsplit : prefSum c (rotOf m) j =
          c (rotOf m ⟨0, by omega⟩) + (prefSum c (rotOf m) j - prefSum c (rotOf m) 1) := by
        rw [prefSum_succ c (rotOf m) (by omega), prefSum_zero]; ring
      rw [hsplit]
      apply not_int_add_int h0
      rw [prefSum_sub_eq_sum c (rotOf m) hj1]
      apply sum_int_of_forall_int
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact hint_inside m i.1 hi.1 (by omega)
    -- Define `crosses m`: interval `I_m` has a partial sum `≥ 1`.
    let crosses : Fin r → Prop := fun m => ∃ j, 1 ≤ j ∧ j ≤ len m ∧ 1 ≤ prefSum c (rotOf m) j
    -- Lemma A: `crosses m → IsBad c (rotOf m)`.
    have hcross_bad : ∀ m : Fin r, crosses m → IsBad c (rotOf m) := by
      rintro m ⟨j, hj1, hjlen, hjge⟩ ⟨t, hy⟩
      have hjne1 : prefSum c (rotOf m) j ≠ 1 := by
        intro h1; exact hpref_nonint m j hj1 hjlen ⟨1, by simpa using h1⟩
      have hjgt1 : 1 < prefSum c (rotOf m) j := lt_of_le_of_ne hjge (Ne.symm hjne1)
      have htj : t < j := by
        by_contra hle; push Not at hle
        rcases lt_or_eq_of_le hle with hlt | rfl
        · linarith [hy.2.2.1 j hj1 hlt]
        · linarith [hy.2.2.2]
      exact hpref_nonint m t hy.1 (by omega) ⟨1, by simpa using hy.2.2.2⟩
    -- Define cyclic distance `dist a m = (pos m + n - pos a) % n` from `pos a` to `pos m`.
    let dist : Fin r → Fin r → ℕ := fun a m => (pos m + n - pos a) % n
    have hdist_lt : ∀ a m : Fin r, dist a m < n := fun a m => Nat.mod_lt _ (by omega)
    have hdist_eq : ∀ a m : Fin r,
        dist a m = if pos a ≤ pos m then pos m - pos a else n - pos a + pos m := by
      intro a m
      have ha := hpos_lt a; have hm := hpos_lt m
      dsimp [dist]; split_ifs with h
      · have h1 : pos m + n - pos a = (pos m - pos a) + n := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · have h1 : pos m + n - pos a = n - pos a + pos m := by omega
        rw [h1, Nat.mod_eq_of_lt (by omega)]
    -- Any `1 ≤ t ≤ n` falls into a unique interval `I_m` starting from `a`:
    -- `dist a m < t ≤ dist a m + len m`.
    have hexists_interval : ∀ (a : Fin r) (t : ℕ), 1 ≤ t → t ≤ n →
        ∃ m : Fin r, dist a m < t ∧ t ≤ dist a m + len m := by
      intro a t ht1 htn
      -- Let `q = (pos a + t - 1) % n`, find the largest `pos m ≤ q` in `P`!
      let q := (pos a + t - 1) % n
      have hq_lt : q < n := Nat.mod_lt _ (by omega)
      let Mset := Finset.univ.filter (fun m : Fin r => pos m ≤ q)
      have hMne : Mset.Nonempty := ⟨⟨0, by omega⟩, by simp [Mset, hpos_zero]⟩
      let m := Mset.max' hMne
      have hm_mem : m ∈ Mset := Finset.max'_mem Mset hMne
      simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and] at hm_mem
      -- Show `q < pos m + len m`!
      have hq_upper : q < pos m + len m := by
        dsimp [len]; split_ifs with h
        · by_contra hge; push Not at hge
          have hmem' : (⟨m.1 + 1, h⟩ : Fin r) ∈ Mset := by
            simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and]
            have := hpos_strict m ⟨m.1 + 1, h⟩ (by simp [Fin.lt_def])
            omega
          have hle := Finset.le_max' Mset ⟨m.1 + 1, h⟩ hmem'
          rw [Fin.le_def] at hle; dsimp at hle; omega
        · omega
      -- Now relate `q - pos m` to `t - 1 - dist a m`!
      refine ⟨m, ?_, ?_⟩
      · -- `dist a m < t` and `t ≤ dist a m + len m`
        rw [hdist_eq a m]
        have ha := hpos_lt a; have hm := hpos_lt m
        by_cases hwrap : pos a + t - 1 < n
        · have hqeq : q = pos a + t - 1 := Nat.mod_eq_of_lt hwrap
          split_ifs with ham
          · omega
          · -- Impossible: `pos m > pos a` would contradict `pos m ≤ q = pos a + t - 1`? No, `pos m < pos a`!
            -- Wait: if `pos m < pos a`, then `a ∈ Mset` since `pos a ≤ pos a + t - 1 = q`, contradicting `m = max' Mset`!
            have haM : a ∈ Mset := by simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and]; omega
            have hle := Finset.le_max' Mset a haM
            have : pos a ≤ pos m := posEmb.monotone hle
            omega
        · have hqeq : q = pos a + t - 1 - n := by
            have h1 : pos a + t - 1 = (pos a + t - 1 - n) + n := by omega
            dsimp [q]; conv_lhs => rw [h1]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          split_ifs with ham
          · omega
          · omega
      · rw [hdist_eq a m]
        have ha := hpos_lt a; have hm := hpos_lt m
        by_cases hwrap : pos a + t - 1 < n
        · have hqeq : q = pos a + t - 1 := Nat.mod_eq_of_lt hwrap
          split_ifs with ham
          · omega
          · have haM : a ∈ Mset := by simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and]; omega
            have hle := Finset.le_max' Mset a haM
            have : pos a ≤ pos m := posEmb.monotone hle
            omega
        · have hqeq : q = pos a + t - 1 - n := by
            have h1 : pos a + t - 1 = (pos a + t - 1 - n) + n := by omega
            dsimp [q]; conv_lhs => rw [h1]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          split_ifs with ham
          · -- Wait: `pos a ≤ pos m ≤ q = pos a + t - 1 - n < pos a` is impossible!
            omega
          · omega
    -- Key relation: `prefSum c (rotOf a) (dist a m + j) = prefSum c (rotOf a) (dist a m) + prefSum c (rotOf m) j`
    -- for `dist a m + j ≤ n`!
    have hpref_shift : ∀ (a m : Fin r) (j : ℕ), dist a m + j ≤ n →
        prefSum c (rotOf a) (dist a m + j) = prefSum c (rotOf a) (dist a m) + prefSum c (rotOf m) j := by
      intro a m j hle
      have hrot_eq : prefixRot (rotOf a) n (dist a m) le_rfl = rotOf m := by
        dsimp [rotOf]
        rw [prefixRot_prefixRot π0 le_rfl (pos a) (dist a m), ← prefixRot_mod π0 le_rfl (by omega)]
        have ha := hpos_lt a; have hm := hpos_lt m
        have hmod : (dist a m + pos a) % n = pos m := by
          dsimp [dist]
          rw [Nat.mod_add_mod, show pos m + n - pos a + pos a = pos m + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hm]
        rw [hmod]
      have hps := prefSum_prefixRot c (rotOf a) le_rfl (hdist_lt a m) j (by omega)
      rw [hrot_eq, if_pos hle] at hps
      linarith
    -- Lemma B: If `rotOf a ∈ G_non` (yielding at `t`), its ending interval `m` satisfies `crosses m` and `m ≠ a`.
    have hGnon_cross : ∀ (a : Fin r), NonTurnable (rotOf a) →
        ∀ t, yieldsAt c (rotOf a) t →
        ∃ m : Fin r, m ≠ a ∧ dist a m < t ∧ t ≤ dist a m + len m ∧ crosses m := by
      intro a hNT t hy
      obtain ⟨m, hlt, hle⟩ := hexists_interval a t hy.1 hy.2.1
      have hma : m ≠ a := by
        rintro rfl
        have hda : dist m m = 0 := by rw [hdist_eq]; simp
        rw [hda] at hle
        exact hpref_nonint m t hy.1 (by omega) ⟨1, by simpa using hy.2.2.2⟩
      have hd_pos : 1 ≤ dist a m := by
        rw [hdist_eq]
        have ha := hpos_lt a; have hm := hpos_lt m
        have hne : pos a ≠ pos m := fun h => hma (posEmb.injective (Fin.ext h)).symm
        split_ifs <;> omega
      have hle0 : prefSum c (rotOf a) (dist a m) ≤ 0 := by
        apply not_turnable_imp_prefSum_le_zero hy _ (dist a m) hd_pos hlt
        intro s hs1 hst hys
        apply hNT.2
        rcases hNT.1 with ⟨t', hG'⟩
        have hteq : t' = t := yieldsAt_unique hG'.1 hy
        subst hteq
        exact ⟨t', hG', s, hs1, hst, hys⟩
      have htn := hy.2.1
      have hsh := hpref_shift a m (t - dist a m) (by omega)
      rw [show dist a m + (t - dist a m) = t by omega, hy.2.2.2] at hsh
      refine ⟨m, hma, hlt, hle, t - dist a m, by omega, by omega, by linarith⟩
    -- Lemma C (Non-adjacency when `k = 1`):
    let nextFin : Fin r → Fin r := fun a => ⟨(a.1 + 1) % r, Nat.mod_lt _ (by omega)⟩
    have hdist_next : ∀ a : Fin r, dist a (nextFin a) = len a := by
      intro a
      rw [hdist_eq]; dsimp [nextFin, len]
      by_cases h : a.1 + 1 < r
      · have hmod : (a.1 + 1) % r = a.1 + 1 := Nat.mod_eq_of_lt h
        have hlt := hpos_strict a ⟨a.1 + 1, h⟩ (by simp [Fin.lt_def])
        have hfin : (⟨(a.1 + 1) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = ⟨a.1 + 1, h⟩ := Fin.ext hmod
        simp only [hfin, dif_pos h, if_pos (le_of_lt hlt)]
      · have heq : a.1 + 1 = r := by omega
        have hmod : (a.1 + 1) % r = 0 := by rw [heq, Nat.mod_self]
        have hfin : (⟨(a.1 + 1) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = ⟨0, by omega⟩ := Fin.ext hmod
        simp only [hfin, dif_neg h, hpos_zero]
        have ha := hpos_lt a
        have hpos_a_pos : 0 < pos a := by
          have : (⟨0, by omega⟩ : Fin r) < a := by rw [Fin.lt_def]; dsimp; omega
          have := hpos_strict ⟨0, by omega⟩ a this
          rw [hpos_zero] at this; exact this
        rw [if_neg (by omega)]; omega
    have hdist_add_next : ∀ (a m : Fin r), a ≠ m → nextFin a ≠ m →
        dist a m = len a + dist (nextFin a) m := by
      intro a m ham hbm
      have ha := hpos_lt a; have hm := hpos_lt m
      rw [hdist_eq a m, hdist_eq (nextFin a) m]
      dsimp [nextFin, len]
      by_cases h : a.1 + 1 < r
      · have hmod : (a.1 + 1) % r = a.1 + 1 := Nat.mod_eq_of_lt h
        have hfin : (⟨(a.1 + 1) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = ⟨a.1 + 1, h⟩ := Fin.ext hmod
        simp only [hfin, dif_pos h]
        have h1 : pos a < pos ⟨a.1 + 1, h⟩ := hpos_strict a ⟨a.1 + 1, h⟩ (by simp [Fin.lt_def])
        have hne1 : a.1 ≠ m.1 := fun heq => ham (Fin.ext heq)
        have hne2 : a.1 + 1 ≠ m.1 := fun heq => hbm (Fin.ext (by dsimp [nextFin]; rw [hmod, heq]))
        by_cases hlt : a.1 < m.1
        · have hge : (⟨a.1 + 1, h⟩ : Fin r) < m := by rw [Fin.lt_def]; dsimp; omega
          have h2 : pos ⟨a.1 + 1, h⟩ < pos m := hpos_strict _ m hge
          rw [if_pos (by omega), if_pos (by omega)]; omega
        · have h2 : pos m < pos a := hpos_strict m a (by rw [Fin.lt_def]; omega)
          have h3 : pos m < pos ⟨a.1 + 1, h⟩ := lt_trans h2 h1
          have hlt_b : pos ⟨a.1 + 1, h⟩ < n := hpos_lt ⟨a.1 + 1, h⟩
          rw [if_neg (by omega), if_neg (by omega)]; omega
      · have heq : a.1 + 1 = r := by omega
        have hmod : (a.1 + 1) % r = 0 := by rw [heq, Nat.mod_self]
        have hfin : (⟨(a.1 + 1) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = ⟨0, by omega⟩ := Fin.ext hmod
        simp only [hfin, dif_neg h, hpos_zero]
        have hm0 : 0 < m.1 := by
          by_contra h0; apply hbm; exact Fin.ext (by dsimp [nextFin]; rw [hmod]; omega)
        have hma : m < a := by rw [Fin.lt_def]; have := m.2; have := a.2; omega
        have h2 : pos m < pos a := hpos_strict m a hma
        rw [if_neg (by omega), if_pos (Nat.zero_le _)]; omega
    have hno_adj_Gnon : ∀ (m0 : Fin r), (∀ m, crosses m → m = m0) →
        ∀ a : Fin r, a ≠ m0 → nextFin a ≠ m0 →
        ¬ (NonTurnable (rotOf a) ∧ NonTurnable (rotOf (nextFin a))) := by
      intro m0 huniq_m a ham hbm ⟨hNTa, hNTb⟩
      rcases hNTa.1 with ⟨ta, hGa⟩
      rcases hNTb.1 with ⟨tb, hGb⟩
      obtain ⟨ma, _, hlt_a, hle_a, hcr_a⟩ := hGnon_cross a hNTa ta hGa.1
      obtain ⟨mb, _, hlt_b, hle_b, hcr_b⟩ := hGnon_cross (nextFin a) hNTb tb hGb.1
      have hma_eq : ma = m0 := huniq_m ma hcr_a
      have hmb_eq : mb = m0 := huniq_m mb hcr_b
      rw [hma_eq] at hlt_a hle_a; rw [hmb_eq] at hlt_b hle_b
      let b := nextFin a
      have hlt_b' : dist b m0 < tb := hlt_b
      have hle_b' : tb ≤ dist b m0 + len m0 := hle_b
      have hta_n : ta ≤ n := hGa.1.2.1
      have htb_n : tb ≤ n := hGb.1.2.1
      have hd_eq : dist a m0 = len a + dist b m0 := hdist_add_next a m0 ham hbm
      have hlen_lt_ta : len a < ta := by omega
      have hP_le0 : prefSum c (rotOf a) (len a) ≤ 0 := by
        apply not_turnable_imp_prefSum_le_zero hGa.1 _ (len a) (hlen_pos a) hlen_lt_ta
        intro s hs1 hst hys
        exact hNTa.2 ⟨ta, hGa, s, hs1, hst, hys⟩
      have hP_nonint : ¬ ∃ z : ℤ, prefSum c (rotOf a) (len a) = z :=
        hpref_nonint a (len a) (hlen_pos a) le_rfl
      have hP_neg : prefSum c (rotOf a) (len a) < 0 :=
        lt_of_le_of_ne hP_le0 (fun h0 => hP_nonint ⟨0, by simpa using h0⟩)
      -- Compare `va = ta - dist a m0` and `vb = tb - dist b m0`!
      let va := ta - dist a m0
      let vb := tb - dist b m0
      have hva1 : 1 ≤ va := by omega
      have hvb1 : 1 ≤ vb := by omega
      have hva_len : va ≤ len m0 := by omega
      have hvb_len : vb ≤ len m0 := by omega
      have hsh_ab : ∀ j, len a + j ≤ n →
          prefSum c (rotOf a) (len a + j) = prefSum c (rotOf a) (len a) + prefSum c (rotOf b) j := by
        intro j hj
        have := hpref_shift a b j (by rw [hdist_next]; exact hj)
        rwa [hdist_next] at this
      rcases lt_trichotomy va vb with hlt | heq | hgt
      · -- `va < vb`: then `ta - len a < tb` and `prefSum c (rotOf b) (ta - len a) = 1 - P > 1`!
        have hpos_j : 1 ≤ ta - len a := by omega
        have hlt_tb : ta - len a < tb := by omega
        have h1 := hsh_ab (ta - len a) (by omega)
        rw [show len a + (ta - len a) = ta by omega, hGa.1.2.2.2] at h1
        linarith [hGb.1.2.2.1 (ta - len a) hpos_j hlt_tb]
      · -- `va = vb`: then `ta = len a + tb`, so `1 = P + 1`, contradicting `P < 0`!
        have hta_eq : ta = len a + tb := by omega
        have h1 := hsh_ab tb (by omega)
        rw [← hta_eq, hGa.1.2.2.2, hGb.1.2.2.2] at h1
        linarith
      · -- `vb < va`: then `ta = len a + tb + (va - vb)`, and `∑_{u = vb}^{va - 1} c (rotOf m0 u) = -P ∈ ℤ`!
        have h1 := hpref_shift a m0 va (by omega)
        have h2 := hpref_shift b m0 vb (by omega)
        have h3 := hsh_ab (dist b m0) (by omega)
        rw [← hd_eq] at h3
        rw [show dist a m0 + va = ta by omega, hGa.1.2.2.2] at h1
        rw [show dist b m0 + vb = tb by omega, hGb.1.2.2.2] at h2
        have hdiff : prefSum c (rotOf m0) va - prefSum c (rotOf m0) vb = -prefSum c (rotOf a) (len a) := by
          linarith
        rw [prefSum_sub_eq_sum c (rotOf m0) (le_of_lt hgt)] at hdiff
        obtain ⟨Z, hZ⟩ := sum_int_of_forall_int
          (Finset.univ.filter (fun i : Fin n => vb ≤ i.1 ∧ i.1 < va))
          (fun i => c (rotOf m0 i)) (by
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact hint_inside m0 i.1 (by omega) (by omega))
        exact hP_nonint ⟨-Z, by push_cast; linarith⟩
    -- Now count on `Fin r`!
    let Kset := Finset.univ.filter (fun m : Fin r => crosses m)
    let Bset := Finset.univ.filter (fun m : Fin r => IsBad c (rotOf m))
    let Nset := Finset.univ.filter (fun m : Fin r => NonTurnable (rotOf m))
    have hSF_fib_card : (S_F.filter (fun π => toC0 π = π0)).card = r := by
      rw [hSF_fib, Finset.card_image_of_injective _ hrotOf_inj, Finset.card_univ, Fintype.card_fin]
    have hBF_fib_card : (B_F.filter (fun π => toC0 π = π0)).card = Bset.card := by
      have heq : B_F.filter (fun π => toC0 π = π0) = Bset.image rotOf := by
        ext π; simp only [B_F, Bset, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨hπS, hB⟩, hto⟩
          have hmem : π ∈ S_F.filter (fun π => toC0 π = π0) := Finset.mem_filter.mpr ⟨hπS, hto⟩
          rw [hSF_fib] at hmem
          rcases Finset.mem_image.mp hmem with ⟨m, _, rfl⟩
          exact ⟨m, hB, rfl⟩
        · rintro ⟨m, hB, rfl⟩
          have hmem := Finset.mem_filter.mp (hrotOf_mem m)
          exact ⟨⟨hmem.1, hB⟩, hmem.2⟩
      rw [heq, Finset.card_image_of_injective _ hrotOf_inj]
    have hGN_fib_card : (G_non.filter (fun π => toC0 π = π0)).card = Nset.card := by
      have heq : G_non.filter (fun π => toC0 π = π0) = Nset.image rotOf := by
        ext π; simp only [G_non, Nset, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨hπS, hN⟩, hto⟩
          have hmem : π ∈ S_F.filter (fun π => toC0 π = π0) := Finset.mem_filter.mpr ⟨hπS, hto⟩
          rw [hSF_fib] at hmem
          rcases Finset.mem_image.mp hmem with ⟨m, _, rfl⟩
          exact ⟨m, hN, rfl⟩
        · rintro ⟨m, hN, rfl⟩
          have hmem := Finset.mem_filter.mp (hrotOf_mem m)
          exact ⟨⟨hmem.1, hN⟩, hmem.2⟩
      rw [heq, Finset.card_image_of_injective _ hrotOf_inj]
    rw [hSF_fib_card, hBF_fib_card, hGN_fib_card]
    have hK_le_B : Kset.card ≤ Bset.card := by
      refine Finset.card_le_card fun m hm => ?_
      simp only [Kset, Bset, Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
      exact hcross_bad m hm
    have hBN_disj : Disjoint Bset Nset := by
      rw [Finset.disjoint_filter]; intro m _ hB ⟨⟨t, hG⟩, _⟩; exact hB ⟨t, hG.1⟩
    have hBN_sum : Bset.card + Nset.card ≤ r := by
      calc Bset.card + Nset.card = (Bset ∪ Nset).card := (Finset.card_union_of_disjoint hBN_disj).symm
        _ ≤ Finset.univ.card := Finset.card_le_univ _
        _ = r := by simp
    by_cases hk0 : Kset.card = 0
    · have hN0 : Nset.card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro a _ hNT
        rcases hNT.1 with ⟨t, hG⟩
        obtain ⟨m, _, _, _, hcr⟩ := hGnon_cross a hNT t hG.1
        have hmK : m ∈ Kset := by simp [Kset, hcr]
        have := Finset.card_pos.mpr ⟨m, hmK⟩
        omega
      omega
    · by_cases hk1 : Kset.card = 1
      · obtain ⟨m0, hm0⟩ := Finset.card_eq_one.mp hk1
        have huniq_m : ∀ m, crosses m → m = m0 := by
          intro m hcr
          have hmK : m ∈ Kset := by simp [Kset, hcr]
          rw [hm0] at hmK; exact Finset.mem_singleton.mp hmK
        have hm0_cr : crosses m0 := by
          have : m0 ∈ Kset := by rw [hm0]; exact Finset.mem_singleton_self m0
          exact (Finset.mem_filter.mp this).2
        have hm0_notN : m0 ∉ Nset := by
          intro hm0N
          have hm0B : m0 ∈ Bset := by simp [Bset, hcross_bad m0 hm0_cr]
          exact Finset.disjoint_left.mp hBN_disj hm0B hm0N
        -- Map `Nset` into `Fin (r - 1)` by `i ↦ (m0 + 1 + i) % r`.
        let shift : Fin (r - 1) → Fin r := fun i =>
          ⟨(m0.1 + 1 + i.1) % r, Nat.mod_lt _ (by omega)⟩
        let A : Finset (Fin (r - 1)) := Finset.univ.filter (fun i => shift i ∈ Nset)
        have hAcard : Nset.card = A.card := by
          refine (Finset.card_bij (fun i _ => shift i) ?_ ?_ ?_).symm
          · intro i hi; exact (Finset.mem_filter.mp hi).2
          · intro i _ j _ h
            have hval := congrArg Fin.val h
            dsimp [shift] at hval
            have hi := i.2; have hj := j.2
            have hm0' := m0.2
            -- `(m0 + 1 + i) % r = (m0 + 1 + j) % r` with `i, j < r - 1` implies `i = j`!
            have hdiff : i.1 = j.1 := by
              by_cases h1 : m0.1 + 1 + i.1 < r <;> by_cases h2 : m0.1 + 1 + j.1 < r
              · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval; omega
              · have h2' : (m0.1 + 1 + j.1) % r = m0.1 + 1 + j.1 - r := by
                  have h1' : m0.1 + 1 + j.1 = (m0.1 + 1 + j.1 - r) + r := by omega
                  conv_lhs => rw [h1']
                  rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                rw [Nat.mod_eq_of_lt h1, h2'] at hval; omega
              · have h1' : (m0.1 + 1 + i.1) % r = m0.1 + 1 + i.1 - r := by
                  have h1eq : m0.1 + 1 + i.1 = (m0.1 + 1 + i.1 - r) + r := by omega
                  conv_lhs => rw [h1eq]
                  rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                rw [h1', Nat.mod_eq_of_lt h2] at hval; omega
              · have h1' : (m0.1 + 1 + i.1) % r = m0.1 + 1 + i.1 - r := by
                  have h1eq : m0.1 + 1 + i.1 = (m0.1 + 1 + i.1 - r) + r := by omega
                  conv_lhs => rw [h1eq]
                  rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                have h2' : (m0.1 + 1 + j.1) % r = m0.1 + 1 + j.1 - r := by
                  have h1' : m0.1 + 1 + j.1 = (m0.1 + 1 + j.1 - r) + r := by omega
                  conv_lhs => rw [h1']
                  rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                rw [h1', h2'] at hval; omega
            exact Fin.ext hdiff
          · intro a ha
            have ham0 : a ≠ m0 := fun h => hm0_notN (h ▸ ha)
            let idx := (a.1 + r - m0.1 - 1) % r
            have hidx_lt : idx < r - 1 := by
              have ha' := a.2; have hm0' := m0.2
              have hne : a.1 ≠ m0.1 := fun h => ham0 (Fin.ext h)
              by_cases hlt : m0.1 < a.1
              · have : a.1 + r - m0.1 - 1 = (a.1 - m0.1 - 1) + r := by omega
                dsimp [idx]; rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
              · have : a.1 + r - m0.1 - 1 < r - 1 := by omega
                dsimp [idx]; rw [Nat.mod_eq_of_lt (by omega)]; omega
            have hsh_eq : shift ⟨idx, hidx_lt⟩ = a := by
              ext; dsimp [shift, idx]
              have ha' := a.2; have hm0' := m0.2
              have hne : a.1 ≠ m0.1 := fun h => ham0 (Fin.ext h)
              rw [Nat.add_mod_mod]
              have hsum : m0.1 + 1 + (a.1 + r - m0.1 - 1) = a.1 + r := by omega
              rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt ha']
            exact ⟨⟨idx, hidx_lt⟩, by simp [A, hsh_eq, ha], hsh_eq⟩
        have hAnoadj : ∀ i (hi : i + 1 < r - 1), ¬ (⟨i, by omega⟩ ∈ A ∧ ⟨i + 1, hi⟩ ∈ A) := by
          intro i hi hpair
          rcases hpair with ⟨h1, h2⟩
          simp only [A, Nset, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          let a := shift ⟨i, by omega⟩
          have hnext : nextFin a = shift ⟨i + 1, hi⟩ := by
            apply Fin.ext; dsimp [nextFin, a, shift]
            rw [Nat.mod_add_mod]; exact congrArg (· % r) (by omega)
          have ham0 : a ≠ m0 := fun h => hm0_notN (h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
          have hbm0 : nextFin a ≠ m0 := fun h => hm0_notN ((hnext.symm.trans h) ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
          exact hno_adj_Gnon m0 huniq_m a ham0 hbm0 ⟨h1, hnext.symm ▸ h2⟩
        have hAbound : 2 * A.card ≤ (r - 1) + 1 := card_no_adj A hAnoadj
        omega
      · -- `Kset.card ≥ 2`!
        omega
  -- Step 4: Sum `hper_cycle` over `C0`!
  have hsum_SF : ∑ π0 ∈ C0, (S_F.filter (fun π => toC0 π = π0)).card = S_F.card :=
    (Finset.card_eq_sum_card_fiberwise hmapsC0).symm
  have hsum_BF : ∑ π0 ∈ C0, (B_F.filter (fun π => toC0 π = π0)).card = B_F.card :=
    (Finset.card_eq_sum_card_fiberwise (fun π hπ => hmapsC0 π (Finset.mem_filter.mp hπ).1)).symm
  have hsum_GN : ∑ π0 ∈ C0, (G_non.filter (fun π => toC0 π = π0)).card = G_non.card :=
    (Finset.card_eq_sum_card_fiberwise (fun π hπ => hmapsC0 π (Finset.mem_filter.mp hπ).1)).symm
  have htotal : 3 * (n - 1).factorial + G_non.card ≤ S_F.card + B_F.card := by
    have hle := Finset.sum_le_sum hper_cycle
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
      hC0_card, hsum_GN, hsum_SF, hsum_BF] at hle
    linarith
  -- Step 5: Combine with `hSF_part` and `hturn_le` to get `3 * (n - 1)! ≤ 2 * (|B| + |R|)`!
  have hB_sub : B_F.card ≤ (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => IsBad c π)).card :=
    Finset.card_le_card (fun π hπ => by
      simp only [B_F, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢; exact hπ.2)
  have hR_sub : R_F.card ≤ (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => IsRedundant c π)).card :=
    Finset.card_le_card (fun π hπ => by
      simp only [R_F, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢; exact hπ.2)
  have hBR_nat : 3 * (n - 1).factorial ≤
      2 * ((Finset.univ.filter (fun π : Equiv.Perm (Fin n) => IsBad c π)).card +
           (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => IsRedundant c π)).card) := by
    omega
  rw [weight_eq_one_sub_bad_red]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hfact_pos : (0 : ℝ) < ((n - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hfact_n : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
    have hnat : n.factorial = n * (n - 1).factorial := by
      cases n with
      | zero => omega
      | succ k => simp [Nat.factorial_succ]
    exact_mod_cast hnat
  have hBR_real : (3 : ℝ) * ((n - 1).factorial : ℝ) ≤
      2 * (((Finset.univ.filter (fun π : Equiv.Perm (Fin n) => IsBad c π)).card : ℝ) +
           ((Finset.univ.filter (fun π : Equiv.Perm (Fin n) => IsRedundant c π)).card : ℝ)) := by
    exact_mod_cast hBR_nat
  have hdiv : 3 / (2 * (n : ℝ)) ≤
      (((Finset.univ.filter (fun π : Equiv.Perm (Fin n) => IsBad c π)).card : ℝ) +
       ((Finset.univ.filter (fun π : Equiv.Perm (Fin n) => IsRedundant c π)).card : ℝ)) /
      (n.factorial : ℝ) := by
    rw [hfact_n, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

open Classical in
/-- Universal Stability for `≥ 3` Non-Integral Coordinates (even without maximality or `c_i ≤ 1`):
If `n ≥ 3` and at least `3` coordinates of `c` are non-integral, then
`weight c ≤ 1 - 3 / (2 * n)` (which is `≤ 1 - 1 / (n - 1)` for all `n ≥ 3`). -/
theorem weight_le_of_ge_three_nonint {n : ℕ} {c : Fin n → ℝ} (hn : 3 ≤ n)
    (hF3 : 3 ≤ (Finset.univ.filter (fun i : Fin n => ¬ ∃ z : ℤ, c i = z)).card) :
    weight c ≤ 1 - 3 / (2 * (n : ℝ)) := by
  let F := Finset.univ.filter (fun i : Fin n => ¬ ∃ z : ℤ, c i = z)
  let r := F.card
  have hr : 3 ≤ r := hF3
  have hrn : r ≤ n := by
    calc r = F.card := rfl
      _ ≤ Finset.univ.card := Finset.card_le_univ F
      _ = n := by simp
  let L : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.1 < r)
  have hLcard : L.card = r := by
    have h := prefSet_card (Equiv.refl (Fin n)) hrn
    simpa [prefSet, L] using h
  -- Construct a coordinate permutation `σ` mapping `L` bijectively to `F`.
  have eLF : ↥L ≃ ↥F := Fintype.equivOfCardEq (by simp [hLcard, r])
  have eLcFc : ↥(Lᶜ : Finset (Fin n)) ≃ ↥(Fᶜ : Finset (Fin n)) :=
    Fintype.equivOfCardEq (by simp [hLcard, r])
  let σ : Equiv.Perm (Fin n) :=
    { toFun := fun i => if hi : i ∈ L then (eLF ⟨i, hi⟩).1 else (eLcFc ⟨i, Finset.mem_compl.mpr hi⟩).1
      invFun := fun j => if hj : j ∈ F then (eLF.symm ⟨j, hj⟩).1 else (eLcFc.symm ⟨j, Finset.mem_compl.mpr hj⟩).1
      left_inv := fun i => by
        by_cases hi : i ∈ L
        · have hm : (eLF ⟨i, hi⟩).1 ∈ F := (eLF ⟨i, hi⟩).2
          simp [hi, hm]
        · have hm : (eLcFc ⟨i, Finset.mem_compl.mpr hi⟩).1 ∉ F :=
            Finset.mem_compl.mp (eLcFc ⟨i, Finset.mem_compl.mpr hi⟩).2
          simp [hi, hm]
      right_inv := fun j => by
        by_cases hj : j ∈ F
        · have hm : (eLF.symm ⟨j, hj⟩).1 ∈ L := (eLF.symm ⟨j, hj⟩).2
          simp [hj, hm]
        · have hm : (eLcFc.symm ⟨j, Finset.mem_compl.mpr hj⟩).1 ∉ L :=
            Finset.mem_compl.mp (eLcFc.symm ⟨j, Finset.mem_compl.mpr hj⟩).2
          simp [hj, hm] }
  rw [← weight_comp_perm c σ]
  apply weight_le_of_ge_three_nonint_prefix hn hr hrn
  intro i
  change (¬ ∃ z : ℤ, c (σ i) = z) ↔ i.1 < r
  by_cases hi : i ∈ L
  · have hm : σ i ∈ F := by dsimp [σ]; rw [dif_pos hi]; exact (eLF ⟨i, hi⟩).2
    have hi' : i.1 < r := (Finset.mem_filter.mp hi).2
    exact ⟨fun _ => hi', fun _ => (Finset.mem_filter.mp hm).2⟩
  · have hm : σ i ∉ F := by
      dsimp [σ]; rw [dif_neg hi]; exact Finset.mem_compl.mp (eLcFc ⟨i, Finset.mem_compl.mpr hi⟩).2
    have hi' : ¬ i.1 < r := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hnot : ¬ (¬ ∃ z : ℤ, c (σ i) = z) := fun h => hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    exact ⟨fun h => absurd h hnot, fun h => absurd h hi'⟩

/-! ### 6. Shared Gap-Insertion Permutation & Case 4 (`c_i ∈ ℤ_{≤ 1}`, `∑ c_i ≤ 0`) -/

/-- Permutation of `Fin n` that inserts the last element (`n - 1`) at position `r < n`,
shifting positions `r, ..., n - 2` right by 1. -/
def moveLastTo (n r : ℕ) (hr : r < n) : Equiv.Perm (Fin n) :=
  { toFun := fun i =>
      if h1 : i.1 < r then i
      else if h2 : i.1 = r then ⟨n - 1, by omega⟩
      else ⟨i.1 - 1, by omega⟩
    invFun := fun j =>
      if h1 : j.1 < r then j
      else if h2 : j.1 = n - 1 then ⟨r, hr⟩
      else ⟨j.1 + 1, by omega⟩
    left_inv := fun i => by
      by_cases h1 : i.1 < r
      · simp [h1]
      · by_cases h2 : i.1 = r
        · dsimp; rw [if_neg h1, if_pos h2]
          have hnr : ¬ n - 1 < r := by omega
          rw [if_neg hnr, dif_pos rfl]
          exact Fin.ext h2.symm
        · dsimp; rw [if_neg h1, if_neg h2]
          have hlt : ¬ i.1 - 1 < r := by omega
          have hne : i.1 - 1 ≠ n - 1 := by omega
          rw [if_neg hlt, dif_neg hne]
          exact Fin.ext (by dsimp; omega)
    right_inv := fun j => by
      by_cases h1 : j.1 < r
      · simp [h1]
      · by_cases h2 : j.1 = n - 1
        · dsimp; rw [if_neg h1, dif_pos h2]
          have hnr : ¬ r < r := by omega
          rw [if_neg hnr, if_pos rfl]
          exact Fin.ext h2.symm
        · dsimp; rw [if_neg h1, dif_neg h2]
          have hlt : ¬ j.1 + 1 < r := by omega
          have hne : j.1 + 1 ≠ r := by omega
          rw [if_neg hlt, if_neg hne]
          exact Fin.ext (by simp) }

/-- Insert `w(n - 1)` at position `r` (`r < n`): `insLast w r = (moveLastTo n r hr).trans w`. -/
def insLast {n : ℕ} (w : Equiv.Perm (Fin n)) (r : ℕ) (hr : r < n) : Equiv.Perm (Fin n) :=
  (moveLastTo n r hr).trans w

lemma insLast_apply_lt {n : ℕ} (w : Equiv.Perm (Fin n)) {r : ℕ} (hr : r < n) {i : Fin n} (hi : i.1 < r) :
    insLast w r hr i = w i := by
  unfold insLast moveLastTo; simp [hi]

lemma insLast_apply_eq {n : ℕ} (w : Equiv.Perm (Fin n)) {r : ℕ} (hr : r < n) :
    insLast w r hr ⟨r, hr⟩ = w ⟨n - 1, by omega⟩ := by
  unfold insLast moveLastTo
  simp

lemma insLast_apply_gt {n : ℕ} (w : Equiv.Perm (Fin n)) {r : ℕ} (hr : r < n) {i : Fin n} (hi : r < i.1) :
    insLast w r hr i = w ⟨i.1 - 1, by omega⟩ := by
  unfold insLast moveLastTo
  have h1 : ¬ i.1 < r := by omega
  have h2 : i.1 ≠ r := by omega
  simp [h1, h2]

/-- Partial sums of `insLast w r hr`:
- For `k ≤ r`: equals `prefSum c w k`.
- For `r < k ≤ n`: equals `prefSum c w (k - 1) + c (w ⟨n - 1, _⟩)`. -/
lemma prefSum_insLast {n : ℕ} (c : Fin n → ℝ) (w : Equiv.Perm (Fin n)) {r : ℕ} (hr : r < n) :
    ∀ k ≤ n, prefSum c (insLast w r hr) k =
      if k ≤ r then prefSum c w k else prefSum c w (k - 1) + c (w ⟨n - 1, by omega⟩) := by
  intro k hk
  induction k with
  | zero => simp [prefSum_zero]
  | succ k ih =>
    have hkn : k < n := by omega
    rw [prefSum_succ c (insLast w r hr) hkn, ih (by omega)]
    by_cases h1 : k < r
    · have h2 : k + 1 ≤ r := by omega
      have h3 : k ≤ r := by omega
      rw [if_pos h3, if_pos h2, insLast_apply_lt w hr (show (⟨k, hkn⟩ : Fin n).1 < r by dsimp; omega),
        prefSum_succ c w hkn]
    · by_cases h2 : k = r
      · subst h2
        have h3 : ¬ k + 1 ≤ k := by omega
        rw [if_pos le_rfl, if_neg h3, insLast_apply_eq w hr]
        simp
      · have h3 : ¬ k ≤ r := by omega
        have h4 : ¬ k + 1 ≤ r := by omega
        rw [if_neg h3, if_neg h4, insLast_apply_gt w hr (show r < (⟨k, hkn⟩ : Fin n).1 by dsimp; omega)]
        have hsub : k + 1 - 1 = (k - 1) + 1 := by omega
        rw [hsub, prefSum_succ c w (by omega)]
        ring

/-- Recover `w` from `insLast w r hr` when `w ⟨n - 1, _⟩ = v`! -/
lemma insLast_recover {n : ℕ} {w1 w2 : Equiv.Perm (Fin n)} {r1 r2 : ℕ} (hr1 : r1 < n) (hr2 : r2 < n)
    (hv : w1 ⟨n - 1, by omega⟩ = w2 ⟨n - 1, by omega⟩)
    (heq : insLast w1 r1 hr1 = insLast w2 r2 hr2) : w1 = w2 := by
  have hr_eq : r1 = r2 := by
    have h1 := insLast_apply_eq w1 hr1
    have h2 := insLast_apply_eq w2 hr2
    rw [heq, hv, ← h2] at h1
    exact congrArg Fin.val ((insLast w2 r2 hr2).injective h1)
  subst hr_eq
  unfold insLast at heq
  apply Equiv.ext; intro i
  have h := congrArg (fun p : Equiv.Perm (Fin n) => p ((moveLastTo n r1 hr1).symm i)) heq
  simpa using h

/-- Exact count of permutations `w` with `w 0 = u` and `w (n - 1) = v` (`u ≠ v`, `n ≥ 2`): `(n - 2)!`. -/
lemma card_perm_first_last {n : ℕ} (hn : 2 ≤ n) {u v : Fin n} (huv : u ≠ v) :
    (Finset.univ.filter (fun w : Equiv.Perm (Fin n) =>
      w ⟨0, by omega⟩ = u ∧ w ⟨n - 1, by omega⟩ = v)).card = (n - 2).factorial := by
  classical
  -- Map `w` to `insLast w 1 (by omega)`, which bijects with `{π | prefSet π 2 = {u, v} ∧ π 0 = u}`!
  let A := Finset.univ.filter (fun w : Equiv.Perm (Fin n) =>
    w ⟨0, by omega⟩ = u ∧ w ⟨n - 1, by omega⟩ = v)
  let B := Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
    π ⟨0, by omega⟩ = u ∧ π ⟨1, by omega⟩ = v)
  have hAB : A.card = B.card := by
    refine Finset.card_bij (fun w _ => insLast w 1 (by omega)) ?_ ?_ ?_
    · intro w hw
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact ⟨by rw [insLast_apply_lt w (by omega) (by dsimp; omega)]; exact hw.1,
             by rw [insLast_apply_eq w (by omega)]; exact hw.2⟩
    · intro w1 hw1 w2 hw2 heq
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
      exact insLast_recover (by omega) (by omega) (hw1.2.trans hw2.2.symm) heq
    · intro π hπ
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hπ
      let w := (moveLastTo n 1 (by omega)).symm.trans π
      refine ⟨w, ?_, ?_⟩
      · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        have h0 : (moveLastTo n 1 (by omega)).symm ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
          unfold moveLastTo; simp
        have hlast : (moveLastTo n 1 (by omega)).symm ⟨n - 1, by omega⟩ = ⟨1, by omega⟩ := by
          unfold moveLastTo; dsimp
          have h1 : ¬ n - 1 < 1 := by omega
          rw [if_neg h1, dif_pos rfl]
        exact ⟨by dsimp [w]; rw [h0, hπ.1], by dsimp [w]; rw [hlast, hπ.2]⟩
      · unfold insLast; dsimp [w]; rw [← Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.refl_trans]
  -- Also `2 * B.card = card {π | prefSet π 2 = {u, v}} = 2! * (n - 2)!`!
  let P2 := Finset.univ.filter (fun π : Equiv.Perm (Fin n) => prefSet π ({u, v} : Finset (Fin n)).card = {u, v})
  let B' := Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
    π ⟨0, by omega⟩ = v ∧ π ⟨1, by omega⟩ = u)
  have hP2_card : P2.card = 2 * (n - 2).factorial := by
    have hc : ({u, v} : Finset (Fin n)).card = 2 := Finset.card_pair huv
    have h := card_perm_prefSet_eq ({u, v} : Finset (Fin n))
    rw [hc] at h
    simpa [P2, hc] using h
  have hP2_eq : P2 = B ∪ B' := by
    have hc : ({u, v} : Finset (Fin n)).card = 2 := Finset.card_pair huv
    ext π
    simp only [P2, B, B', Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, hc]
    have hpref : prefSet π 2 = {π ⟨0, by omega⟩, π ⟨1, by omega⟩} := by
      ext y
      simp only [prefSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨i, hi, rfl⟩
        have hcases : i.1 = 0 ∨ i.1 = 1 := by omega
        rcases hcases with h0 | h1
        · exact Or.inl (congrArg π (Fin.ext h0))
        · exact Or.inr (congrArg π (Fin.ext h1))
      · rintro (rfl | rfl)
        · exact ⟨⟨0, by omega⟩, by dsimp; omega, rfl⟩
        · exact ⟨⟨1, by omega⟩, by dsimp; omega, rfl⟩
    rw [hpref]
    constructor
    · intro heq
      have h0 : π ⟨0, by omega⟩ ∈ ({u, v} : Finset (Fin n)) := by rw [← heq]; simp
      have h1 : π ⟨1, by omega⟩ ∈ ({u, v} : Finset (Fin n)) := by rw [← heq]; simp
      have hne : π ⟨0, by omega⟩ ≠ π ⟨1, by omega⟩ := fun h => by
        have := congrArg Fin.val (π.injective h); dsimp at this; omega
      simp only [Finset.mem_insert, Finset.mem_singleton] at h0 h1
      rcases h0 with h0u | h0v <;> rcases h1 with h1u | h1v
      · exact absurd (h0u.trans h1u.symm) hne
      · exact Or.inl ⟨h0u, h1v⟩
      · exact Or.inr ⟨h0v, h1u⟩
      · exact absurd (h0v.trans h1v.symm) hne
    · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
      · rw [h0, h1]
      · rw [h0, h1, Finset.pair_comm]
  have hdisj : Disjoint B B' := by
    rw [Finset.disjoint_filter]; intro π _ h1 h2; exact huv (h1.1.symm.trans h2.1)
  have hBB' : B.card = B'.card := by
    refine Finset.card_bij (fun π _ => prefixRot π 2 1 (by omega)) ?_ ?_ ?_
    · intro π hπ
      simp only [B, B', Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      exact ⟨by rw [prefixRot_apply_zero π (by omega) (by omega)]; exact hπ.2,
             by rw [prefixRot_apply_lt π (by omega) (by omega)]; simpa using hπ.1⟩
    · intro π1 _ π2 _ heq
      have h := congrArg (fun p => prefixRot p 2 1 (by omega)) heq
      rw [prefixRot_prefixRot π1 (by omega) 1 1, prefixRot_prefixRot π2 (by omega) 1 1,
        ← prefixRot_mod π1 (by omega) (by omega), ← prefixRot_mod π2 (by omega) (by omega)] at h
      simpa [prefixRot_zero] using h
    · intro π hπ
      simp only [B', Finset.mem_filter, Finset.mem_univ, true_and] at hπ
      refine ⟨prefixRot π 2 1 (by omega), ?_, ?_⟩
      · simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by rw [prefixRot_apply_zero π (by omega) (by omega)]; exact hπ.2,
               by rw [prefixRot_apply_lt π (by omega) (by omega)]; simpa using hπ.1⟩
      · rw [prefixRot_prefixRot π (by omega) 1 1, ← prefixRot_mod π (by omega) (by omega)]
        simp [prefixRot_zero]
  rw [hP2_eq, Finset.card_union_of_disjoint hdisj, ← hBB'] at hP2_card
  change A.card = (n - 2).factorial
  omega

/-- Helper: if `∑ c_i ≤ 0` and `s0 < n` maximizes `prefSum c π s` over `s < n`,
then `prefixRot π n s0 le_rfl` is BAD! -/
lemma max_prefSum_isBad_of_sum_le_zero {n : ℕ} {c : Fin n → ℝ} {π : Equiv.Perm (Fin n)} {s0 : ℕ}
    (hsum : ∑ i, c i ≤ 0) (hs0 : s0 < n)
    (hmax : ∀ s < n, prefSum c π s ≤ prefSum c π s0) :
    IsBad c (prefixRot π n s0 le_rfl) := by
  rintro ⟨t, hy⟩
  have h1 := hy.2.2.2
  rw [prefSum_prefixRot c π le_rfl hs0 t hy.2.1] at h1
  split_ifs at h1 with hle
  · by_cases hlt : s0 + t < n
    · linarith [hmax (s0 + t) hlt]
    · have heq : s0 + t = n := by omega
      rw [heq, prefSum_full] at h1
      have h0 := hmax 0 (by omega)
      rw [prefSum_zero] at h0
      linarith
  · have ht_le := hy.2.1
    have hlt : s0 + t - n < n := by omega
    rw [prefSum_full] at h1
    linarith [hmax (s0 + t - n) hlt]

/-- Case 4: Stability for maximal integer hyperplanes with `c_i ≤ 1` and `∑ c_i ≤ 0`. -/
theorem weight_le_of_int_sum_le_zero {n : ℕ} {c : Fin n → ℝ} (hn : 3 ≤ n)
    (hmax : IsMaximal c) (hint : ∀ i, ∃ z : ℤ, c i = z) (hle : ∀ i, c i ≤ 1)
    (hsum : ∑ i, c i ≤ 0) :
    weight c ≤ 1 - 1 / ((n : ℝ) - 1) := by
  classical
  let z : Fin n → ℤ := fun i => Classical.choose (hint i)
  have hz : ∀ i, c i = (z i : ℝ) := fun i => Classical.choose_spec (hint i)
  have hz_le : ∀ i, z i ≤ 1 := fun i => by
    have h := hle i; rw [hz i] at h; exact_mod_cast h
  have hz_sum : ∑ i, z i ≤ 0 := by
    have h : (∑ i, (z i : ℝ)) ≤ 0 := by simpa [hz] using hsum
    exact_mod_cast h
  -- Step 1: Show there exist TWO distinct negative coordinates `u ≠ v` (`z u ≤ -1`, `z v ≤ -1`).
  have hneg2 : ∃ u v : Fin n, u ≠ v ∧ z u ≤ -1 ∧ z v ≤ -1 := by
    let Neg := Finset.univ.filter (fun i : Fin n => z i ≤ -1)
    by_contra hlt2
    have hcard_le1 : Neg.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro u hu v hv
      by_contra huv
      simp only [Neg, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      exact hlt2 ⟨u, v, huv, hu, hv⟩
    -- Either `Neg = ∅` or `Neg = {v}`!
    by_cases h0 : Neg.card = 0
    · -- No negative coordinates; since `∑ z ≤ 0`, ALL `z i = 0`, contradicting Fact M1!
      have hnonneg : ∀ i, 0 ≤ z i := by
        intro i; by_contra hlt
        have hi : i ∈ Neg := by simp [Neg]; omega
        have := Finset.card_pos.mpr ⟨i, hi⟩; omega
      have hall0 : ∀ i, z i = 0 := by
        intro i
        have hle0 : z i ≤ ∑ j, z j := Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ i)
        have hge0 := hnonneg i
        omega
      obtain ⟨S, hScov, _⟩ := maximal_every_coord_used hmax ⟨0, by omega⟩
      have hS0 : ∑ i ∈ S, c i = 0 := by
        calc ∑ i ∈ S, c i = ∑ i ∈ S, (0 : ℝ) := Finset.sum_congr rfl fun i _ => by rw [hz i, hall0 i]; simp
          _ = 0 := by simp
      linarith [hScov.2]
    · -- `Neg.card = 1`, say `Neg = {v}`!
      have h1 : Neg.card = 1 := by omega
      obtain ⟨v, hNv⟩ := Finset.card_eq_one.mp h1
      obtain ⟨S, hScov, hvS⟩ := maximal_every_coord_used hmax v
      -- For every `i ≠ v`, `z i ≥ 0`, so `∑_{i ∈ S} z i ≤ ∑_{i : Fin n} z i ≤ 0`, contradicting `= 1`!
      have hother_nonneg : ∀ i, i ≠ v → 0 ≤ z i := by
        intro i hiv
        by_contra hlt
        have hi : i ∈ Neg := by simp [Neg]; omega
        rw [hNv, Finset.mem_singleton] at hi
        exact hiv hi
      have hSsum_le : ∑ i ∈ S, z i ≤ ∑ i : Fin n, z i := by
        have hsplit1 := Finset.add_sum_erase S z hvS
        have hsplit2 := Finset.add_sum_erase (Finset.univ : Finset (Fin n)) z (Finset.mem_univ v)
        have hsub : S.erase v ⊆ Finset.univ.erase v := Finset.erase_subset_erase v (Finset.subset_univ S)
        have hle_rest : ∑ i ∈ S.erase v, z i ≤ ∑ i ∈ Finset.univ.erase v, z i :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ => hother_nonneg i (Finset.mem_erase.mp hi).1)
        linarith
      have hS1 : (∑ i ∈ S, (z i : ℝ)) = 1 := by simpa [hz] using hScov.2
      have hS1Z : ∑ i ∈ S, z i = 1 := by exact_mod_cast hS1
      omega
  obtain ⟨u, v, huv, hzu, hzv⟩ := hneg2
  -- Step 2: Partition all permutations by their unique cyclic rotation starting at `u` (`C_u`, size `(n - 1)!`).
  let C_u := Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π ⟨0, by omega⟩ = u)
  have hCu_card : C_u.card = (n - 1).factorial := card_perm_zero_eq (by omega) u
  let toCu : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) := fun π =>
    prefixRot π n (π.symm u).1 le_rfl
  let B := Finset.univ.filter (fun π : Equiv.Perm (Fin n) => IsBad c π)
  have hmapsCu : ∀ π ∈ B, toCu π ∈ C_u := by
    intro π _
    simp only [C_u, Finset.mem_filter, Finset.mem_univ, true_and, toCu]
    rw [prefixRot_apply_zero π le_rfl (π.symm u).2]; simp
  -- For any `π0 ∈ C_u`, `s < n` with `IsBad c (prefixRot π0 n s le_rfl)` injects into `B.filter (toCu · = π0)`!
  have hrot_in_fib : ∀ π0 ∈ C_u, ∀ s < n, IsBad c (prefixRot π0 n s le_rfl) →
      prefixRot π0 n s le_rfl ∈ B.filter (fun π => toCu π = π0) := by
    intro π0 hπ0 s hs hB
    simp only [C_u, B, Finset.mem_filter, Finset.mem_univ, true_and, toCu] at hπ0 ⊢
    refine ⟨hB, ?_⟩
    have hsymm : ((prefixRot π0 n s le_rfl).symm u).1 = (n - s) % n := by
      have happ : prefixRot π0 n s le_rfl ⟨(n - s) % n, Nat.mod_lt _ (by omega)⟩ = u := by
        rw [prefixRot_apply_lt π0 le_rfl (Nat.mod_lt _ (by omega))]
        have hmod : ((n - s) % n + s) % n = 0 := by
          rw [Nat.mod_add_mod, show n - s + s = n by omega, Nat.mod_self]
        have hfin : (⟨((n - s) % n + s) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨0, by omega⟩ :=
          Fin.ext hmod
        rw [hfin, hπ0]
      exact congrArg Fin.val ((prefixRot π0 n s le_rfl).symm_apply_eq.mpr happ.symm)
    rw [hsymm, prefixRot_prefixRot π0 le_rfl s ((n - s) % n), ← prefixRot_mod π0 le_rfl (by omega)]
    have hzero : ((n - s) % n + s) % n = 0 := by
      rw [Nat.mod_add_mod, show n - s + s = n by omega, Nat.mod_self]
    rw [hzero, prefixRot_zero]
  -- Every `π0 ∈ C_u` has at least `1` bad rotation!
  have hge1 : ∀ π0 ∈ C_u, 1 ≤ (B.filter (fun π => toCu π = π0)).card := by
    intro π0 hπ0
    obtain ⟨s0, hs0, hmax_s0, _⟩ := exists_smallest_max (prefSum c π0) (by omega : 1 ≤ n)
    have hB0 := max_prefSum_isBad_of_sum_le_zero hsum hs0 hmax_s0
    exact Finset.card_pos.mpr ⟨prefixRot π0 n s0 le_rfl, hrot_in_fib π0 hπ0 s0 hs0 hB0⟩
  -- Step 3: For each `w ∈ W = {w | w 0 = u ∧ w (n - 1) = v}` (`|W| = (n - 2)!`), find `r ≤ n - 2`
  -- such that `insLast w (r + 1) (by omega) ∈ C_u` has `≥ 2` bad rotations!
  let W := Finset.univ.filter (fun w : Equiv.Perm (Fin n) =>
    w ⟨0, by omega⟩ = u ∧ w ⟨n - 1, by omega⟩ = v)
  have hW_card : W.card = (n - 2).factorial := card_perm_first_last (by omega) huv
  have hexists_r : ∀ w ∈ W, ∃ r, ∃ (hr : r ≤ n - 2),
      2 ≤ (B.filter (fun π => toCu π = insLast w (r + 1) (by omega))).card := by
    intro w hw
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    -- Integer prefix sums `P k = ∑_{i < k + 1} z (w i)` for `k = 0..n-2` (so `P 0 = z u ≤ -1`).
    let P : ℕ → ℤ := fun k => ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k + 1), z (w i)
    have hP_real : ∀ k, prefSum c w (k + 1) = (P k : ℝ) := by
      intro k; unfold prefSum; dsimp [P]; push_cast; exact Finset.sum_congr rfl fun i _ => hz (w i)
    have hP0 : P 0 = z u := by
      have hset : Finset.univ.filter (fun i : Fin n => i.1 < 1) = {⟨0, by omega⟩} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        omega
      dsimp [P]; rw [hset, Finset.sum_singleton, hw.1]
    have hP_step : ∀ k < n - 2, P (k + 1) ≤ P k + 1 := by
      intro k hk
      have hset : Finset.univ.filter (fun i : Fin n => i.1 < k + 1 + 1) =
          insert ⟨k + 1, by omega⟩ (Finset.univ.filter (fun i : Fin n => i.1 < k + 1)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnotin : (⟨k + 1, by omega⟩ : Fin n) ∉ Finset.univ.filter (fun i : Fin n => i.1 < k + 1) := by
        simp
      have hsucc : P (k + 1) = P k + z (w ⟨k + 1, by omega⟩) := by
        dsimp [P]; rw [hset, Finset.sum_insert hnotin]; ring
      linarith [hz_le (w ⟨k + 1, by omega⟩)]
    have hP_end : P (n - 2) ≤ -z v := by
      have h1 : prefSum c w n = prefSum c w (n - 1) + c (w ⟨n - 1, by omega⟩) := by
        have := prefSum_succ c w (by omega : n - 1 < n)
        rwa [show n - 1 + 1 = n by omega] at this
      rw [prefSum_full, hw.2, hz v, show n - 1 = (n - 2) + 1 by omega, hP_real (n - 2)] at h1
      have hle' : (P (n - 2) : ℝ) + (z v : ℝ) ≤ 0 := by linarith
      have hleZ : P (n - 2) + z v ≤ 0 := by exact_mod_cast hle'
      omega
    -- Let `M = max_{k ≤ n - 2} P k`, attained at `jstar ≤ n - 2`.
    have hne : (Finset.range (n - 1)).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
    obtain ⟨jstar, hjstar_mem, hjstar_max⟩ := Finset.exists_max_image (Finset.range (n - 1)) P hne
    rw [Finset.mem_range] at hjstar_mem
    let M := P jstar
    have hM_ge : ∀ k ≤ n - 2, P k ≤ M := fun k hk => hjstar_max k (Finset.mem_range.mpr (by omega))
    -- Helper: if `π0 = insLast w (r + 1) (by omega)` has two distinct `s1 ≠ s2 < n` that are BOTH bad,
    -- then `(B.filter (toCu · = π0)).card ≥ 2`!
    have htwo : ∀ (r : ℕ) (hr : r ≤ n - 2) (s1 s2 : ℕ), s1 < n → s2 < n → s1 ≠ s2 →
        IsBad c (prefixRot (insLast w (r + 1) (by omega)) n s1 le_rfl) →
        IsBad c (prefixRot (insLast w (r + 1) (by omega)) n s2 le_rfl) →
        2 ≤ (B.filter (fun π => toCu π = insLast w (r + 1) (by omega))).card := by
      intro r hr s1 s2 hs1 hs2 hne12 hB1 hB2
      let π0 := insLast w (r + 1) (by omega)
      have hπ0_Cu : π0 ∈ C_u := by
        simp only [C_u, Finset.mem_filter, Finset.mem_univ, true_and, π0]
        rw [insLast_apply_lt w (by omega) (by dsimp; omega)]; exact hw.1
      have hm1 := hrot_in_fib π0 hπ0_Cu s1 hs1 hB1
      have hm2 := hrot_in_fib π0 hπ0_Cu s2 hs2 hB2
      have hrot_ne : prefixRot π0 n s1 le_rfl ≠ prefixRot π0 n s2 le_rfl := by
        intro heq
        have h0 := congrArg (fun p : Equiv.Perm (Fin n) => p ⟨0, by omega⟩) heq
        rw [prefixRot_apply_zero π0 le_rfl hs1, prefixRot_apply_zero π0 le_rfl hs2] at h0
        exact hne12 (congrArg Fin.val (π0.injective h0))
      have hpair : ({prefixRot π0 n s1 le_rfl, prefixRot π0 n s2 le_rfl} : Finset _) ⊆
          B.filter (fun π => toCu π = π0) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      calc 2 = ({prefixRot π0 n s1 le_rfl, prefixRot π0 n s2 le_rfl} : Finset _).card :=
            (Finset.card_pair hrot_ne).symm
        _ ≤ (B.filter (fun π => toCu π = π0)).card := Finset.card_le_card hpair
    -- Now split into our 3 clean cases on `M`!
    have hPn2_eq : ∑ i, c i = (P (n - 2) : ℝ) + (z v : ℝ) := by
      have h1 := prefSum_succ c w (by omega : n - 1 < n)
      rw [show n - 1 + 1 = n by omega, prefSum_full, hw.2, hz v] at h1
      rw [h1, show n - 1 = (n - 2) + 1 by omega, hP_real (n - 2)]
    by_cases hM_neg : M < 0
    · -- Case 4a: `M < 0`. Insert `v` at `r = jstar`; BOTH `s = 0` (`u`) and `s = jstar + 1` (`v`) are BAD!
      refine ⟨jstar, by omega, htwo jstar (by omega) 0 (jstar + 1) (by omega) (by omega) (by omega) ?_ ?_⟩
      · -- `s = 0` is a global maximizer of `prefSum c π0` (value `0`, all other `s ≥ 1` are `< 0`)!
        apply max_prefSum_isBad_of_sum_le_zero hsum (by omega)
        intro s hs
        rw [prefSum_zero, prefSum_insLast c w (by omega) s (by omega)]
        by_cases hs0 : s = 0
        · subst hs0; simp [prefSum_zero]
        · split_ifs with hle_s
          · have : prefSum c w s = (P (s - 1) : ℝ) := by
              rw [← hP_real (s - 1), show s - 1 + 1 = s by omega]
            rw [this]
            have hleM := hM_ge (s - 1) (by omega)
            exact_mod_cast (by omega : P (s - 1) ≤ 0)
          · have : prefSum c w (s - 1) = (P (s - 2) : ℝ) := by
              rw [← hP_real (s - 2), show s - 2 + 1 = s - 1 by omega]
            rw [this, hw.2, hz v]
            have hleM := hM_ge (s - 2) (by omega)
            exact_mod_cast (by omega : P (s - 2) + z v ≤ 0)
      · -- `s = jstar + 1` (`v`): every partial sum is `< 1`!
        let π0 := insLast w (jstar + 1) (by omega)
        rintro ⟨t, hy⟩
        have h1 := hy.2.2.2
        rw [prefSum_prefixRot c π0 le_rfl (by omega : jstar + 1 < n) t hy.2.1] at h1
        have hps_j : prefSum c π0 (jstar + 1) = (M : ℝ) := by
          dsimp [π0]; rw [prefSum_insLast c w (by omega) (jstar + 1) (by omega), if_pos le_rfl, hP_real jstar]
        have ht1 := hy.1; have htn := hy.2.1
        split_ifs at h1 with hle_t
        · by_cases hlt_n : jstar + 1 + t < n
          · have hps_t : prefSum c π0 (jstar + 1 + t) = (P (jstar + t - 1) : ℝ) + (z v : ℝ) := by
              dsimp [π0]
              rw [prefSum_insLast c w (by omega) (jstar + 1 + t) (by omega), if_neg (by omega),
                show jstar + 1 + t - 1 = (jstar + t - 1) + 1 by omega, hP_real, hw.2, hz v]
            rw [hps_t, hps_j] at h1
            have hleM := hM_ge (jstar + t - 1) (by omega)
            have hleR : (P (jstar + t - 1) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hleM
            have hzvR : (z v : ℝ) ≤ -1 := by exact_mod_cast hzv
            linarith
          · have heq_n : jstar + 1 + t = n := by omega
            rw [heq_n, prefSum_full, hps_j] at h1
            have hleM : (P (n - 2) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge (n - 2) (by omega)
            have hzvR : (z v : ℝ) ≤ -1 := by exact_mod_cast hzv
            linarith
        · rw [prefSum_full, hps_j] at h1
          have hleM : (P (n - 2) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge (n - 2) (by omega)
          have hzvR : (z v : ℝ) ≤ -1 := by exact_mod_cast hzv
          have hrem_le0 : prefSum c π0 (jstar + 1 + t - n) ≤ 0 := by
            dsimp [π0]
            rw [prefSum_insLast c w (by omega) (jstar + 1 + t - n) (by omega), if_pos (by omega)]
            by_cases h0 : jstar + 1 + t - n = 0
            · rw [h0, prefSum_zero]
            · rw [show jstar + 1 + t - n = (jstar + t - n) + 1 by omega, hP_real]
              have := hM_ge (jstar + t - n) (by omega)
              exact_mod_cast (by omega : P (jstar + t - n) ≤ 0)
          linarith
    · by_cases hM_mid : M ≤ -z v
      · -- Case 4b: `0 ≤ M ≤ -z v`. Pick `r ≤ jstar` with `P r = 0` (by `discrete_ivt`)!
        -- Global max of `prefSum c (insLast w (r + 1))` is `0`, achieved at BOTH `s = 0` and `s = r + 1`!
        obtain ⟨r0, _, hr0_le, hr0_eq⟩ := discrete_ivt (Nat.zero_le jstar)
          (fun k _ hk => hP_step k (by omega)) (by omega : P 0 ≤ 0) (by omega : 0 ≤ P jstar)
        -- Take the FIRST `r ≤ n - 2` with `P r = 0` so all `k < r` have `P k < 0`!
        let Zset := (Finset.range (n - 1)).filter (fun k => P k = 0)
        have hZne : Zset.Nonempty := ⟨r0, by simp [Zset, show r0 < n - 1 by omega, hr0_eq]⟩
        let r := Zset.min' hZne
        have hr_mem : r ∈ Zset := Finset.min'_mem Zset hZne
        simp only [Zset, Finset.mem_filter, Finset.mem_range] at hr_mem
        have hlt_r_neg : ∀ k < r, P k < 0 := by
          intro k hk
          by_contra hge0; push Not at hge0
          obtain ⟨k0, _, hk0_le, hk0_eq⟩ := discrete_ivt (Nat.zero_le k)
            (fun j _ hj => hP_step j (by omega)) (by omega : P 0 ≤ 0) hge0
          have hk0_mem : k0 ∈ Zset := by simp [Zset, show k0 < n - 1 by omega, hk0_eq]
          have := Finset.min'_le Zset k0 hk0_mem
          omega
        let π0 := insLast w (r + 1) (by omega)
        have hall_le0 : ∀ s < n, prefSum c π0 s ≤ 0 := by
          intro s hs
          dsimp [π0]; rw [prefSum_insLast c w (by omega) s (by omega)]
          by_cases hs0 : s = 0
          · subst hs0; simp [prefSum_zero]
          · split_ifs with hle_s
            · rw [show s = (s - 1) + 1 by omega, hP_real]
              by_cases hsr : s - 1 = r
              · rw [hsr, hr_mem.2]; simp
              · exact_mod_cast (le_of_lt (hlt_r_neg (s - 1) (by omega)))
            · rw [show s - 1 = (s - 2) + 1 by omega, hP_real, hw.2, hz v]
              have hleM := hM_ge (s - 2) (by omega)
              exact_mod_cast (by omega : P (s - 2) + z v ≤ 0)
        have hps_0 : prefSum c π0 0 = 0 := prefSum_zero c π0
        have hps_r1 : prefSum c π0 (r + 1) = 0 := by
          dsimp [π0]; rw [prefSum_insLast c w (by omega) (r + 1) (by omega), if_pos le_rfl,
            hP_real r, hr_mem.2]; simp
        refine ⟨r, by omega, htwo r (by omega) 0 (r + 1) (by omega) (by omega) (by omega) ?_ ?_⟩
        · exact max_prefSum_isBad_of_sum_le_zero hsum (by omega) (fun s hs => by rw [hps_0]; exact hall_le0 s hs)
        · exact max_prefSum_isBad_of_sum_le_zero hsum (by omega) (fun s hs => by rw [hps_r1]; exact hall_le0 s hs)
      · -- Case 4c: `M > -z v`. Note `jstar < n - 2` (since `P (n - 2) ≤ -z v < M`), and `M + z v > 0 > P 0`!
        -- Pick the FIRST `r < jstar` with `P r = M + z v`!
        -- Global max of `prefSum c (insLast w (r + 1))` is `M + z v`, achieved at BOTH `r + 1` and `jstar + 2`!
        have hjstar_lt : jstar < n - 2 := by
          by_contra hge
          have heq : jstar = n - 2 := by omega
          have : M = P (n - 2) := by dsimp [M]; rw [heq]
          omega
        obtain ⟨r0, _, hr0_le, hr0_eq⟩ := discrete_ivt (Nat.zero_le jstar)
          (fun k _ hk => hP_step k (by omega)) (by omega : P 0 ≤ M + z v) (by omega : M + z v ≤ P jstar)
        let Zset := (Finset.range (n - 1)).filter (fun k => P k = M + z v)
        have hZne : Zset.Nonempty := ⟨r0, by simp [Zset, show r0 < n - 1 by omega, hr0_eq]⟩
        let r := Zset.min' hZne
        have hr_mem : r ∈ Zset := Finset.min'_mem Zset hZne
        simp only [Zset, Finset.mem_filter, Finset.mem_range] at hr_mem
        have hr_le_r0 : r ≤ r0 := Finset.min'_le Zset r0 (by simp [Zset, show r0 < n - 1 by omega, hr0_eq])
        have hr_lt_jstar : r < jstar := by
          have hne : r ≠ jstar := by
            intro h; have h1 : P r = M := by dsimp [M]; rw [h]
            omega
          omega
        have hlt_r_lt : ∀ k < r, P k < M + z v := by
          intro k hk
          by_contra hge; push Not at hge
          obtain ⟨k0, _, hk0_le, hk0_eq⟩ := discrete_ivt (Nat.zero_le k)
            (fun j _ hj => hP_step j (by omega)) (by omega : P 0 ≤ M + z v) hge
          have hk0_mem : k0 ∈ Zset := by simp [Zset, show k0 < n - 1 by omega, hk0_eq]
          have := Finset.min'_le Zset k0 hk0_mem
          omega
        let π0 := insLast w (r + 1) (by omega)
        have hall_le : ∀ s < n, prefSum c π0 s ≤ ((M + z v : ℤ) : ℝ) := by
          intro s hs
          dsimp [π0]; rw [prefSum_insLast c w (by omega) s (by omega)]
          by_cases hs0 : s = 0
          · subst hs0; rw [if_pos (Nat.zero_le _), prefSum_zero]
            exact_mod_cast (by omega : (0 : ℤ) ≤ M + z v)
          · split_ifs with hle_s
            · rw [show s = (s - 1) + 1 by omega, hP_real]
              by_cases hsr : s - 1 = r
              · rw [hsr, hr_mem.2]
              · exact_mod_cast (le_of_lt (hlt_r_lt (s - 1) (by omega)))
            · rw [show s - 1 = (s - 2) + 1 by omega, hP_real, hw.2, hz v]
              have hleM := hM_ge (s - 2) (by omega)
              exact_mod_cast (by omega : P (s - 2) + z v ≤ M + z v)
        have hps_r1 : prefSum c π0 (r + 1) = ((M + z v : ℤ) : ℝ) := by
          dsimp [π0]; rw [prefSum_insLast c w (by omega) (r + 1) (by omega), if_pos le_rfl,
            hP_real r, hr_mem.2]
        have hps_j2 : prefSum c π0 (jstar + 2) = ((M + z v : ℤ) : ℝ) := by
          dsimp [π0]; rw [prefSum_insLast c w (by omega) (jstar + 2) (by omega), if_neg (by omega),
            show jstar + 2 - 1 = jstar + 1 by omega, hP_real jstar, hw.2, hz v]
          push_cast; ring
        refine ⟨r, by omega, htwo r (by omega) (r + 1) (jstar + 2) (by omega) (by omega) (by omega) ?_ ?_⟩
        · exact max_prefSum_isBad_of_sum_le_zero hsum (by omega) (fun s hs => by rw [hps_r1]; exact hall_le s hs)
        · exact max_prefSum_isBad_of_sum_le_zero hsum (by omega) (fun s hs => by rw [hps_j2]; exact hall_le s hs)
  -- Step 4: Map `W ↪ C_u` injectively to the subset `C_u2 ⊆ C_u` of cycles with `≥ 2` bad rotations!
  let Φ : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) := fun w =>
    if h : w ∈ W then insLast w (Classical.choose (hexists_r w h) + 1) (by
      have hle : Classical.choose (hexists_r w h) ≤ n - 2 := Classical.choose (Classical.choose_spec (hexists_r w h)); omega)
    else w
  let C_u2 := W.image Φ
  have hCu2_sub : C_u2 ⊆ C_u := by
    intro π0 hπ0
    rcases Finset.mem_image.mp hπ0 with ⟨w, hw, rfl⟩
    simp only [Φ, dif_pos hw, C_u, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [insLast_apply_lt w _ (by dsimp; omega)]
    exact (Finset.mem_filter.mp hw).2.1
  have hCu2_card : C_u2.card = (n - 2).factorial := by
    rw [← hW_card]
    refine Finset.card_image_of_injOn ?_
    intro w1 hw1 w2 hw2 heq
    rw [Finset.mem_coe] at hw1 hw2
    simp only [Φ, dif_pos hw1, dif_pos hw2] at heq
    have hv1 : w1 ⟨n - 1, by omega⟩ = v := (Finset.mem_filter.mp hw1).2.2
    have hv2 : w2 ⟨n - 1, by omega⟩ = v := (Finset.mem_filter.mp hw2).2.2
    exact insLast_recover _ _ (hv1.trans hv2.symm) heq
  have hge2 : ∀ π0 ∈ C_u2, 2 ≤ (B.filter (fun π => toCu π = π0)).card := by
    intro π0 hπ0
    rcases Finset.mem_image.mp hπ0 with ⟨w, hw, rfl⟩
    simp only [Φ, dif_pos hw]
    exact Classical.choose_spec (Classical.choose_spec (hexists_r w hw))
  -- Step 5: Sum fiber sizes over `C_u = C_u2 ⊔ (C_u \ C_u2)` to get `|B| ≥ (n - 1)! + (n - 2)!`!
  have hB_ge : (n - 1).factorial + (n - 2).factorial ≤ B.card := by
    rw [Finset.card_eq_sum_card_fiberwise hmapsCu]
    have hsplit : ∑ π0 ∈ C_u, (B.filter (fun π => toCu π = π0)).card =
        ∑ π0 ∈ C_u2, (B.filter (fun π => toCu π = π0)).card +
        ∑ π0 ∈ C_u \ C_u2, (B.filter (fun π => toCu π = π0)).card := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hCu2_sub]
    rw [hsplit]
    have h1 : 2 * C_u2.card ≤ ∑ π0 ∈ C_u2, (B.filter (fun π => toCu π = π0)).card := by
      calc 2 * C_u2.card = ∑ _π0 ∈ C_u2, 2 := by simp [mul_comm]
        _ ≤ ∑ π0 ∈ C_u2, (B.filter (fun π => toCu π = π0)).card := Finset.sum_le_sum hge2
    have h2 : (C_u \ C_u2).card ≤ ∑ π0 ∈ C_u \ C_u2, (B.filter (fun π => toCu π = π0)).card := by
      calc (C_u \ C_u2).card = ∑ _π0 ∈ C_u \ C_u2, 1 := by simp
        _ ≤ ∑ π0 ∈ C_u \ C_u2, (B.filter (fun π => toCu π = π0)).card :=
          Finset.sum_le_sum (fun π0 hπ0 => hge1 π0 (Finset.mem_sdiff.mp hπ0).1)
    have hsdiff : (C_u \ C_u2).card = C_u.card - C_u2.card := Finset.card_sdiff_of_subset hCu2_sub
    have hle_sub : C_u2.card ≤ C_u.card := Finset.card_le_card hCu2_sub
    omega
  -- Conclude `weight c ≤ 1 - 1 / (n - 1)`!
  rw [weight_eq_one_sub_bad_red]
  have hn_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hfact_eq : n.factorial = n * (n - 1) * (n - 2).factorial := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    simp [Nat.factorial_succ]; ring
  have hsum_fact : (n - 1).factorial + (n - 2).factorial = n * (n - 2).factorial := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    simp [Nat.factorial_succ]; ring
  have hB_ge' : n * (n - 2).factorial ≤ B.card := by
    change (n - 1).factorial + (n - 2).factorial ≤ B.card at hB_ge; omega
  have hB_real : ((n : ℝ) * ((n - 2).factorial : ℝ)) ≤ (B.card : ℝ) := by exact_mod_cast hB_ge'
  have hfact_real : (n.factorial : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n - 2).factorial : ℝ) := by
    have h1 : (n.factorial : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2).factorial : ℝ) := by
      exact_mod_cast hfact_eq
    have h2 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
    rw [h1, h2]
  have hR_nonneg : (0 : ℝ) ≤ ((Finset.univ.filter (fun π : Equiv.Perm (Fin n) => IsRedundant c π)).card : ℝ) :=
    Nat.cast_nonneg _
  have hdiv : 1 / ((n : ℝ) - 1) ≤
      ((B.card : ℝ) + ((Finset.univ.filter (fun π : Equiv.Perm (Fin n) => IsRedundant c π)).card : ℝ)) /
      (n.factorial : ℝ) := by
    have hfact_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    rw [div_le_div_iff₀ hn_pos hfact_pos, hfact_real]
    have hn_r : (0 : ℝ) < (n : ℝ) := by positivity
    nlinarith
  linarith

/-! ### 7. Case 1: Maximal Hyperplanes with Some Coordinate `c_u > 1` -/

open Classical in
/-- Shared arithmetic reduction: if `|B| ≥ (n - 1)! + (n - 2)!` (`n ≥ 3`), then `weight c ≤ 1 - 1 / (n - 1)`. -/
lemma weight_le_of_bad_card {n : ℕ} (hn : 3 ≤ n) (c : Fin n → ℝ)
    (hB_ge : (n - 1).factorial + (n - 2).factorial ≤
      (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => IsBad c π)).card) :
    weight c ≤ 1 - 1 / ((n : ℝ) - 1) := by
  let B := Finset.univ.filter (fun π : Equiv.Perm (Fin n) => IsBad c π)
  rw [weight_eq_one_sub_bad_red]
  have hn_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hfact_eq : n.factorial = n * (n - 1) * (n - 2).factorial := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    simp [Nat.factorial_succ]; ring
  have hsum_fact : (n - 1).factorial + (n - 2).factorial = n * (n - 2).factorial := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    simp [Nat.factorial_succ]; ring
  have hB_ge' : n * (n - 2).factorial ≤ B.card := by
    change (n - 1).factorial + (n - 2).factorial ≤ B.card at hB_ge; omega
  have hB_real : ((n : ℝ) * ((n - 2).factorial : ℝ)) ≤ (B.card : ℝ) := by exact_mod_cast hB_ge'
  have hfact_real : (n.factorial : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n - 2).factorial : ℝ) := by
    have h1 : (n.factorial : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2).factorial : ℝ) := by
      exact_mod_cast hfact_eq
    have h2 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
    rw [h1, h2]
  have hR_nonneg : (0 : ℝ) ≤ ((Finset.univ.filter (fun π : Equiv.Perm (Fin n) => IsRedundant c π)).card : ℝ) :=
    Nat.cast_nonneg _
  have hdiv : 1 / ((n : ℝ) - 1) ≤
      ((B.card : ℝ) + ((Finset.univ.filter (fun π : Equiv.Perm (Fin n) => IsRedundant c π)).card : ℝ)) /
      (n.factorial : ℝ) := by
    have hfact_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    rw [div_le_div_iff₀ hn_pos hfact_pos, hfact_real]
    have hn_r : (0 : ℝ) < (n : ℝ) := by positivity
    nlinarith
  linarith

/-- Helper: if `π` starts at `u` with `c u > 1`, then `π` is BAD. -/
lemma isBad_of_start_gt_one {n : ℕ} {c : Fin n → ℝ} {π : Equiv.Perm (Fin n)} (hn : 1 ≤ n)
    (hgt : 1 < c (π ⟨0, by omega⟩)) : IsBad c π := by
  rintro ⟨t, hy⟩
  by_cases ht1 : t = 1
  · subst ht1
    have h1 := hy.2.2.2
    rw [prefSum_succ c π (by omega), prefSum_zero] at h1
    linarith
  · have hlt := hy.2.2.1 1 le_rfl (by have := hy.1; omega)
    rw [prefSum_succ c π (by omega), prefSum_zero] at hlt
    linarith

/-- Helper: if `w` ends at `u` (`c u > 1`), starts at `j` with `c j ≤ 1 - c u`, every non-`u` coordinate
is either `= 1` or `≤ 1 - c u`, and some `k ≤ n - 2` satisfies `1 - c u < prefSum c w (k + 1)`,
then inserting `u` right after the FIRST such `k` yields a BAD permutation starting at `w 0`! -/
lemma exists_insLast_bad_of_prefix_gt {n : ℕ} {c : Fin n → ℝ} (hn : 3 ≤ n) {u : Fin n}
    (hcu : 1 < c u) (hdich : ∀ x : Fin n, x ≠ u → c x = 1 ∨ c x ≤ 1 - c u)
    {w : Equiv.Perm (Fin n)} (hw_last : w ⟨n - 1, by omega⟩ = u)
    (hw_first : c (w ⟨0, by omega⟩) ≤ 1 - c u)
    (hex : ∃ k ≤ n - 2, 1 - c u < prefSum c w (k + 1)) :
    ∃ r, ∃ (hr : r < n - 1), IsBad c (insLast w (r + 1) (by omega)) := by
  classical
  let K := (Finset.range (n - 1)).filter (fun k => 1 - c u < prefSum c w (k + 1))
  obtain ⟨k0, hk0_le, hk0_gt⟩ := hex
  have hKne : K.Nonempty := ⟨k0, by simp [K, show k0 < n - 1 by omega, hk0_gt]⟩
  let r := K.min' hKne
  have hr_mem : r ∈ K := Finset.min'_mem K hKne
  simp only [K, Finset.mem_filter, Finset.mem_range] at hr_mem
  have hr_pos : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    rw [hr0, prefSum_succ c w (by omega), prefSum_zero] at hr_mem
    linarith
  have hlt_r : ∀ k < r, prefSum c w (k + 1) ≤ 1 - c u := by
    intro k hk
    by_contra hgt; push Not at hgt
    have hmem : k ∈ K := by simp [K, show k < n - 1 by omega, hgt]
    have := Finset.min'_le K k hmem
    omega
  have hprev : prefSum c w r ≤ 1 - c u := by
    have := hlt_r (r - 1) (by omega)
    rwa [show r - 1 + 1 = r by omega] at this
  have hwr_ne_u : w ⟨r, by omega⟩ ≠ u := by
    intro h; have h' : w ⟨r, by omega⟩ = w ⟨n - 1, by omega⟩ := h.trans hw_last.symm
    have := congrArg Fin.val (w.injective h'); dsimp at this; omega
  have hcwr_eq1 : c (w ⟨r, by omega⟩) = 1 := by
    rcases hdich (w ⟨r, by omega⟩) hwr_ne_u with h1 | hle
    · exact h1
    · exfalso
      rw [prefSum_succ c w (by omega)] at hr_mem
      linarith
  have hpr_lt1 : prefSum c w (r + 1) < 1 := by
    rw [prefSum_succ c w (by omega), hcwr_eq1]
    linarith
  refine ⟨r, hr_mem.1, ?_⟩
  rintro ⟨t, hy⟩
  have hps_r2 : 1 < prefSum c (insLast w (r + 1) (by omega)) (r + 2) := by
    rw [prefSum_insLast c w (by omega) (r + 2) (by omega), if_neg (by omega),
      show r + 2 - 1 = r + 1 by omega, hw_last]
    linarith [hr_mem.2]
  have ht_lt : t < r + 2 := by
    by_contra hge; push Not at hge
    rcases lt_or_eq_of_le hge with hlt | rfl
    · linarith [hy.2.2.1 (r + 2) (by omega) hlt]
    · linarith [hy.2.2.2]
  have hps_t_lt1 : prefSum c (insLast w (r + 1) (by omega)) t < 1 := by
    rw [prefSum_insLast c w (by omega) t hy.2.1, if_pos (by omega)]
    by_cases htr : t = r + 1
    · rw [htr]; exact hpr_lt1
    · have ht1 := hy.1
      have hle := hlt_r (t - 1) (by omega)
      rw [show t - 1 + 1 = t by omega] at hle
      linarith
  linarith [hy.2.2.2]

/-- Case 1: Stability for maximal hyperplanes with some coordinate `c_u > 1` (`weight c < 1`). -/
theorem weight_le_of_exists_gt_one {n : ℕ} {c : Fin n → ℝ} (hn : 3 ≤ n)
    (hmax : IsMaximal c) (hw : weight c < 1) (hgt : ∃ u : Fin n, 1 < c u) :
    weight c ≤ 1 - 1 / ((n : ℝ) - 1) := by
  classical
  obtain ⟨u, hcu⟩ := hgt
  let B := Finset.univ.filter (fun π : Equiv.Perm (Fin n) => IsBad c π)
  let B_u := Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π ⟨0, by omega⟩ = u)
  have hBu_sub : B_u ⊆ B := by
    intro π hπ
    simp only [B_u, B, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    exact isBad_of_start_gt_one (by omega) (hπ.symm ▸ hcu)
  have hBu_card : B_u.card = (n - 1).factorial := card_perm_zero_eq (by omega) u
  -- Helper: if there is a finset `E ⊆ B` disjoint from `B_u` with `(n - 2)! ≤ E.card`, we win!
  have hwin : ∀ E : Finset (Equiv.Perm (Fin n)),
      (∀ π ∈ E, IsBad c π ∧ π ⟨0, by omega⟩ ≠ u) → (n - 2).factorial ≤ E.card →
      weight c ≤ 1 - 1 / ((n : ℝ) - 1) := by
    intro E hE hEcard
    apply weight_le_of_bad_card hn c
    have hdisj : Disjoint B_u E := by
      rw [Finset.disjoint_left]
      intro π h1 h2
      exact (hE π h2).2 (Finset.mem_filter.mp h1).2
    have hunion_sub : B_u ∪ E ⊆ B := by
      intro π hπ
      rcases Finset.mem_union.mp hπ with h1 | h2
      · exact hBu_sub h1
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hE π h2).1⟩
    calc (n - 1).factorial + (n - 2).factorial
        ≤ B_u.card + E.card := by omega
      _ = (B_u ∪ E).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ B.card := Finset.card_le_card hunion_sub
  -- Subcase 1a: `∃ j ≠ u` violating the dichotomy `c j = 1 ∨ c j ≤ 1 - c u`.
  by_cases h1a : ∃ j : Fin n, j ≠ u ∧ ¬ (c j = 1 ∨ c j ≤ 1 - c u)
  · obtain ⟨j, hju, hnot⟩ := h1a
    by_cases hcj_gt : 1 < c j
    · -- All `(n - 1)! ≥ (n - 2)!` permutations starting at `j` are BAD!
      let E := Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π ⟨0, by omega⟩ = j)
      apply hwin E
      · intro π hπ
        simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hπ
        exact ⟨isBad_of_start_gt_one (by omega) (hπ.symm ▸ hcj_gt), hπ.symm ▸ hju⟩
      · rw [card_perm_zero_eq (by omega) j]
        exact Nat.factorial_le (by omega)
    · -- `c j < 1` and `1 < c j + c u`: all `(n - 2)!` permutations with `π 0 = j, π 1 = u` are BAD!
      have hcj_lt1 : c j < 1 := by
        push Not at hnot hcj_gt; exact lt_of_le_of_ne hcj_gt hnot.1
      have hsum_gt1 : 1 < c j + c u := by
        push Not at hnot; linarith [hnot.2]
      let W := Finset.univ.filter (fun w : Equiv.Perm (Fin n) =>
        w ⟨0, by omega⟩ = j ∧ w ⟨n - 1, by omega⟩ = u)
      let E := W.image (fun w => insLast w 1 (by omega))
      apply hwin E
      · intro π hπ
        rcases Finset.mem_image.mp hπ with ⟨w, hw, rfl⟩
        simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        have h0 : insLast w 1 (by omega) ⟨0, by omega⟩ = j := by
          rw [insLast_apply_lt w (by omega) (by dsimp; omega)]; exact hw.1
        have h1 : insLast w 1 (by omega) ⟨1, by omega⟩ = u := by
          rw [insLast_apply_eq w (by omega)]; exact hw.2
        refine ⟨?_, h0.symm ▸ hju⟩
        rintro ⟨t, hy⟩
        have hps1 : prefSum c (insLast w 1 (by omega)) 1 = c j := by
          rw [prefSum_succ c _ (by omega), prefSum_zero, h0]; ring
        have hps2 : prefSum c (insLast w 1 (by omega)) 2 = c j + c u := by
          rw [prefSum_succ c _ (by omega), hps1, h1]
        have ht1 := hy.1
        by_cases hte1 : t = 1
        · have hy2 := hy.2.2.2; rw [hte1, hps1] at hy2; linarith
        · by_cases hte2 : t = 2
          · have hy2 := hy.2.2.2; rw [hte2, hps2] at hy2; linarith
          · linarith [hy.2.2.1 2 (by omega) (by omega), hps2]
      · have hcard : E.card = W.card := by
          refine Finset.card_image_of_injOn fun w1 hw1 w2 hw2 heq => ?_
          rw [Finset.mem_coe] at hw1 hw2
          simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
          exact insLast_recover _ _ (hw1.2.trans hw2.2.symm) heq
        rw [hcard, card_perm_first_last (by omega) hju]
  · -- Dichotomy holds: every `x ≠ u` has `c x = 1 ∨ c x ≤ 1 - c u`.
    have hdich : ∀ x : Fin n, x ≠ u → c x = 1 ∨ c x ≤ 1 - c u := by
      intro x hx; by_contra h; exact h1a ⟨x, hx, h⟩
    -- By Fact M1, there exists at least one negative coordinate `j ≠ u` (`c j ≤ 1 - c u`).
    have hex_neg : ∃ j : Fin n, j ≠ u ∧ c j ≤ 1 - c u := by
      obtain ⟨S, hScov, huS⟩ := maximal_every_coord_used hmax u
      by_contra hnone
      push Not at hnone
      have hall1 : ∀ x ∈ S.erase u, c x = 1 := by
        intro x hx
        have hxu : x ≠ u := (Finset.mem_erase.mp hx).1
        rcases hdich x hxu with h1 | hle
        · exact h1
        · linarith [hnone x hxu]
      have hsum_ge : 1 < ∑ x ∈ S, c x := by
        rw [← Finset.add_sum_erase S c huS]
        have hnonneg : 0 ≤ ∑ x ∈ S.erase u, c x := Finset.sum_nonneg fun x hx => by rw [hall1 x hx]; norm_num
        linarith
      linarith [hScov.2]
    obtain ⟨j, hju, hcj⟩ := hex_neg
    -- Subcase 1b: `∑ i, c i ≠ 1`.
    by_cases hsum1 : ∑ i, c i = 1
    · -- Subcase 1c vs 1d: is there a SECOND negative coordinate `j' ≠ u, j`?
      by_cases hneg2 : ∃ j' : Fin n, j' ≠ u ∧ j' ≠ j ∧ c j' ≤ 1 - c u
      · -- Subcase 1d: Two negatives `j ≠ j'` and `∑ c = 1`!
        obtain ⟨j', hj'u, hj'j, hcj'⟩ := hneg2
        let W := Finset.univ.filter (fun w : Equiv.Perm (Fin n) =>
          w ⟨0, by omega⟩ = j ∧ w ⟨n - 1, by omega⟩ = u)
        have hex_ins : ∀ w ∈ W, ∃ π : Equiv.Perm (Fin n),
            IsBad c π ∧ π ⟨0, by omega⟩ ≠ u ∧
            (∃ (r : ℕ) (hr : r < n - 1),
              (π = insLast w (r + 1) (by omega)) ∨
              (π = insLast (prefixRot w (n - 1) (w.symm j').1 (by omega)) (r + 1) (by omega))) := by
          intro w hw
          simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hw
          let p := (w.symm j').1
          have hp_lt : p < n - 1 := by
            have hlt := (w.symm j').2
            have hne : p ≠ n - 1 := by
              intro heq
              have hfin : w.symm j' = ⟨n - 1, by omega⟩ := Fin.ext heq
              have := congrArg w hfin; simp [hw.2] at this; exact hj'u this
            omega
          have hp_pos : 1 ≤ p := by
            by_contra h0
            have hp0 : p = 0 := by omega
            have hfin : w.symm j' = ⟨0, by omega⟩ := Fin.ext hp0
            have := congrArg w hfin; simp [hw.1] at this; exact hj'j this
          have hps_n1 : prefSum c w (n - 1) = 1 - c u := by
            have h1 := prefSum_succ c w (by omega : n - 1 < n)
            rw [show n - 1 + 1 = n by omega, prefSum_full, hsum1, hw.2] at h1
            linarith
          -- Split `1 - c u = S1 + S2` where `S1 = prefSum c w p`, `S2 = prefSum c w (n - 1) - S1`.
          by_cases hS1 : 1 - c u < prefSum c w p
          · obtain ⟨r, hr, hBr⟩ := exists_insLast_bad_of_prefix_gt hn hcu hdich hw.2
              (by rw [hw.1]; exact hcj) ⟨p - 1, by omega, by rwa [show p - 1 + 1 = p by omega]⟩
            refine ⟨insLast w (r + 1) (by omega), hBr, ?_, r, hr, Or.inl rfl⟩
            rw [insLast_apply_lt w (by omega) (by dsimp; omega), hw.1]; exact hju
          · have hS2 : 1 - c u < prefSum c w (n - 1) - prefSum c w p := by linarith
            let w' := prefixRot w (n - 1) p (by omega)
            have hw'_first : w' ⟨0, by omega⟩ = j' := by
              dsimp [w']; rw [prefixRot_apply_zero w (by omega) hp_lt]
              have hfin : (⟨p, by omega⟩ : Fin n) = w.symm j' := Fin.ext rfl
              rw [hfin]; simp
            have hw'_last : w' ⟨n - 1, by omega⟩ = u := by
              dsimp [w', prefixRot]
              rw [rotPerm_ge (by omega) (le_refl (n - 1))]; exact hw.2
            have hps_w' : prefSum c w' (n - 1 - p) = prefSum c w (n - 1) - prefSum c w p := by
              dsimp [w']
              rw [prefSum_prefixRot c w (by omega) hp_lt (n - 1 - p) (by omega),
                if_pos (by omega), show p + (n - 1 - p) = n - 1 by omega]
            obtain ⟨r, hr, hBr⟩ := exists_insLast_bad_of_prefix_gt hn hcu hdich hw'_last
              (by rw [hw'_first]; exact hcj')
              ⟨n - 2 - p, by omega, by rw [show n - 2 - p + 1 = n - 1 - p by omega, hps_w']; exact hS2⟩
            refine ⟨insLast w' (r + 1) (by omega), hBr, ?_, r, hr, Or.inr rfl⟩
            rw [insLast_apply_lt w' (by omega) (by dsimp; omega), hw'_first]; exact hj'u
        let Φ : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) := fun w =>
          if h : w ∈ W then Classical.choose (hex_ins w h) else w
        let E := W.image Φ
        apply hwin E
        · intro π hπ
          rcases Finset.mem_image.mp hπ with ⟨w, hw, rfl⟩
          simp only [Φ, dif_pos hw]
          have hspec := Classical.choose_spec (hex_ins w hw)
          exact ⟨hspec.1, hspec.2.1⟩
        · rw [← card_perm_first_last (by omega) hju]
          change W.card ≤ E.card
          have heq : E.card = W.card := by
            refine Finset.card_image_of_injOn fun w1 hw1 w2 hw2 heq => ?_
            rw [Finset.mem_coe] at hw1 hw2
            simp only [Φ, dif_pos hw1, dif_pos hw2] at heq
            have hs1 := (Classical.choose_spec (hex_ins w1 hw1)).2.2
            have hs2 := (Classical.choose_spec (hex_ins w2 hw2)).2.2
            rcases hs1 with ⟨r1, hr1, hcase1⟩
            rcases hs2 with ⟨r2, hr2, hcase2⟩
            -- Both `π1` and `π2` are `insLast w_i' (r_i + 1)` with `w_i' (n - 1) = u`!
            have hrecover_rot : ∀ (w : Equiv.Perm (Fin n)), w ∈ W →
                ∀ (s : ℕ) (hs : s < n - 1),
                prefixRot (prefixRot w (n - 1) s (by omega)) (n - 1)
                  ((prefixRot w (n - 1) s (by omega)).symm j).1 (by omega) = w := by
              intro w hw s hs
              simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hw
              have hsymm : ((prefixRot w (n - 1) s (by omega)).symm j).1 = (n - 1 - s) % (n - 1) := by
                have happ : prefixRot w (n - 1) s (by omega)
                    ⟨(n - 1 - s) % (n - 1), lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩ = j := by
                  rw [prefixRot_apply_lt w (by omega) (Nat.mod_lt _ (by omega))]
                  have hmod : ((n - 1 - s) % (n - 1) + s) % (n - 1) = 0 := by
                    rw [Nat.mod_add_mod, show n - 1 - s + s = n - 1 by omega, Nat.mod_self]
                  have hfin : (⟨((n - 1 - s) % (n - 1) + s) % (n - 1),
                      lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩ : Fin n) = ⟨0, by omega⟩ :=
                    Fin.ext hmod
                  rw [hfin, hw.1]
                exact congrArg Fin.val ((prefixRot w (n - 1) s (by omega)).symm_apply_eq.mpr happ.symm)
              rw [hsymm, prefixRot_prefixRot w (by omega) s ((n - 1 - s) % (n - 1)),
                ← prefixRot_mod w (by omega) (by omega)]
              have hzero : ((n - 1 - s) % (n - 1) + s) % (n - 1) = 0 := by
                rw [Nat.mod_add_mod, show n - 1 - s + s = n - 1 by omega, Nat.mod_self]
              rw [hzero, prefixRot_zero]
            have hw1_u : w1 ⟨n - 1, by omega⟩ = u := (Finset.mem_filter.mp hw1).2.2
            have hw2_u : w2 ⟨n - 1, by omega⟩ = u := (Finset.mem_filter.mp hw2).2.2
            have hrot_u : ∀ w : Equiv.Perm (Fin n), w ⟨n - 1, by omega⟩ = u →
                ∀ s, prefixRot w (n - 1) s (by omega) ⟨n - 1, by omega⟩ = u := by
              intro w hwu s; unfold prefixRot; simp only [Equiv.trans_apply]
              rw [rotPerm_ge (by omega) (le_refl (n - 1))]; exact hwu
            rcases hcase1 with h1 | h1 <;> rcases hcase2 with h2 | h2
            · rw [h1, h2] at heq
              exact insLast_recover _ _ (hw1_u.trans hw2_u.symm) heq
            · rw [h1, h2] at heq
              have hweq := insLast_recover _ _ (hw1_u.trans (hrot_u w2 hw2_u _).symm) heq
              have hp2_lt : (w2.symm j').1 < n - 1 := by
                have hlt := (w2.symm j').2
                have hne : (w2.symm j').1 ≠ n - 1 := by
                  intro h; have := congrArg w2 (Fin.ext h : w2.symm j' = ⟨n - 1, by omega⟩)
                  simp [hw2_u] at this; exact hj'u this
                omega
              have hrec2 := hrecover_rot w2 hw2 (w2.symm j').1 hp2_lt
              rw [← hweq] at hrec2
              have hrec1 := hrecover_rot w1 hw1 0 (by omega)
              rw [prefixRot_zero] at hrec1
              exact hrec1.symm.trans hrec2
            · rw [h1, h2] at heq
              have hweq := insLast_recover _ _ ((hrot_u w1 hw1_u _).trans hw2_u.symm) heq
              have hp1_lt : (w1.symm j').1 < n - 1 := by
                have hlt := (w1.symm j').2
                have hne : (w1.symm j').1 ≠ n - 1 := by
                  intro h; have := congrArg w1 (Fin.ext h : w1.symm j' = ⟨n - 1, by omega⟩)
                  simp [hw1_u] at this; exact hj'u this
                omega
              have hrec1 := hrecover_rot w1 hw1 (w1.symm j').1 hp1_lt
              rw [hweq] at hrec1
              have hrec2 := hrecover_rot w2 hw2 0 (by omega)
              rw [prefixRot_zero] at hrec2
              exact hrec1.symm.trans hrec2
            · rw [h1, h2] at heq
              have hweq := insLast_recover _ _ ((hrot_u w1 hw1_u _).trans (hrot_u w2 hw2_u _).symm) heq
              have hp1_lt : (w1.symm j').1 < n - 1 := by
                have hlt := (w1.symm j').2
                have hne : (w1.symm j').1 ≠ n - 1 := by
                  intro h; have := congrArg w1 (Fin.ext h : w1.symm j' = ⟨n - 1, by omega⟩)
                  simp [hw1_u] at this; exact hj'u this
                omega
              have hp2_lt : (w2.symm j').1 < n - 1 := by
                have hlt := (w2.symm j').2
                have hne : (w2.symm j').1 ≠ n - 1 := by
                  intro h; have := congrArg w2 (Fin.ext h : w2.symm j' = ⟨n - 1, by omega⟩)
                  simp [hw2_u] at this; exact hj'u this
                omega
              have hrec1 := hrecover_rot w1 hw1 (w1.symm j').1 hp1_lt
              have hrec2 := hrecover_rot w2 hw2 (w2.symm j').1 hp2_lt
              rw [hweq] at hrec1
              exact hrec1.symm.trans hrec2
          omega
      · -- Subcase 1c: `∑ c = 1` and UNIQUE negative `j`! Contradicts Fact M2 (`weight c < 1`)!
        exfalso
        push Not at hneg2
        have hall1 : ∀ k : Fin n, k ≠ u → k ≠ j → c k = 1 := by
          intro k hku hkj
          rcases hdich k hku with h1 | hle
          · exact h1
          · linarith [hneg2 k hku hkj]
        have hsum_uj : c u + c j = 1 - ((n - 2 : ℕ) : ℝ) := by
          have h1 : ∑ k : Fin n, c k = c u + (c j + ∑ k ∈ (Finset.univ.erase u).erase j, c k) := by
            rw [← Finset.add_sum_erase Finset.univ c (Finset.mem_univ u),
              ← Finset.add_sum_erase (Finset.univ.erase u) c (Finset.mem_erase.mpr ⟨hju, Finset.mem_univ j⟩)]
          have hrest : ∑ k ∈ (Finset.univ.erase u).erase j, c k = ((n - 2 : ℕ) : ℝ) := by
            have hcongr : ∑ k ∈ (Finset.univ.erase u).erase j, c k =
                ∑ _k ∈ (Finset.univ.erase u).erase j, (1 : ℝ) := by
              refine Finset.sum_congr rfl fun k hk => ?_
              exact hall1 k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1
            rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
            have hcard : ((Finset.univ.erase u).erase j).card = n - 2 := by
              rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hju, Finset.mem_univ j⟩),
                Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
              omega
            rw [hcard]
          linarith
        let c' : Fin n → ℝ := Function.update (Function.update c u 0) j (1 - ((n - 2 : ℕ) : ℝ))
        have hc'_u : c' u = 0 := by simp [c', hju.symm]
        have hc'_j : c' j = 1 - ((n - 2 : ℕ) : ℝ) := by simp [c']
        have hc'_other : ∀ k : Fin n, k ≠ u → k ≠ j → c' k = 1 := by
          intro k hku hkj; simp [c', hku, hkj, hall1 k hku hkj]
        have hw' : weight c' = 1 := by
          apply weight_eq_one_of_int_le_one_sum_ge_one
          · intro k
            by_cases hku : k = u
            · subst hku; exact ⟨0, by simp [hc'_u]⟩
            · by_cases hkj : k = j
              · subst hkj; exact ⟨1 - ((n - 2 : ℕ) : ℤ), by rw [hc'_j]; push_cast; ring⟩
              · exact ⟨1, by simp [hc'_other k hku hkj]⟩
          · intro k
            by_cases hku : k = u
            · subst hku; rw [hc'_u]; norm_num
            · by_cases hkj : k = j
              · subst hkj; rw [hc'_j]; have : (0 : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := Nat.cast_nonneg _; linarith
              · rw [hc'_other k hku hkj]
          · have h1 : ∑ k : Fin n, c' k = c' u + (c' j + ∑ k ∈ (Finset.univ.erase u).erase j, c' k) := by
              rw [← Finset.add_sum_erase Finset.univ c' (Finset.mem_univ u),
                ← Finset.add_sum_erase (Finset.univ.erase u) c' (Finset.mem_erase.mpr ⟨hju, Finset.mem_univ j⟩)]
            have hrest : ∑ k ∈ (Finset.univ.erase u).erase j, c' k = ((n - 2 : ℕ) : ℝ) := by
              have hcongr : ∑ k ∈ (Finset.univ.erase u).erase j, c' k =
                  ∑ _k ∈ (Finset.univ.erase u).erase j, (1 : ℝ) := by
                refine Finset.sum_congr rfl fun k hk => ?_
                exact hc'_other k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1
              rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
              have hcard : ((Finset.univ.erase u).erase j).card = n - 2 := by
                rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hju, Finset.mem_univ j⟩),
                  Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
                omega
              rw [hcard]
            linarith
        have hsub : ∀ S, covered c S → covered c' S := by
          intro S hScov
          refine ⟨hScov.1, ?_⟩
          by_cases huS : u ∈ S
          · by_cases hjS : j ∈ S
            · have hjS' : j ∈ S.erase u := Finset.mem_erase.mpr ⟨hju, hjS⟩
              have h1 : ∑ k ∈ S, c' k = c' u + (c' j + ∑ k ∈ (S.erase u).erase j, c' k) := by
                rw [← Finset.add_sum_erase S c' huS, ← Finset.add_sum_erase (S.erase u) c' hjS']
              have h2 : ∑ k ∈ S, c k = c u + (c j + ∑ k ∈ (S.erase u).erase j, c k) := by
                rw [← Finset.add_sum_erase S c huS, ← Finset.add_sum_erase (S.erase u) c hjS']
              have hrest : ∑ k ∈ (S.erase u).erase j, c' k = ∑ k ∈ (S.erase u).erase j, c k := by
                refine Finset.sum_congr rfl fun k hk => ?_
                have hkj := (Finset.mem_erase.mp hk).1
                have hku := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
                rw [hc'_other k hku hkj, hall1 k hku hkj]
              linarith [hScov.2]
            · -- `u ∈ S, j ∉ S`: impossible since `∑_{k ∈ S} c k ≥ c u > 1`!
              exfalso
              have hge : c u ≤ ∑ k ∈ S, c k := by
                rw [← Finset.add_sum_erase S c huS]
                have hnn : 0 ≤ ∑ k ∈ S.erase u, c k := Finset.sum_nonneg fun k hk => by
                  have hku := (Finset.mem_erase.mp hk).1
                  have hkj : k ≠ j := fun h => hjS (h ▸ (Finset.mem_erase.mp hk).2)
                  rw [hall1 k hku hkj]; norm_num
                linarith
              linarith [hScov.2]
          · by_cases hjS : j ∈ S
            · -- `u ∉ S, j ∈ S`: impossible since `∑_{k ∈ S} c k ≤ c j + (n - 2) = 1 - c u < 0`!
              exfalso
              have hle : ∑ k ∈ S, c k ≤ c j + ((n - 2 : ℕ) : ℝ) := by
                rw [← Finset.add_sum_erase S c hjS]
                have hcongr : ∑ k ∈ S.erase j, c k = ((S.erase j).card : ℝ) := by
                  calc ∑ k ∈ S.erase j, c k = ∑ _k ∈ S.erase j, (1 : ℝ) := by
                        refine Finset.sum_congr rfl fun k hk => ?_
                        have hkj := (Finset.mem_erase.mp hk).1
                        have hku : k ≠ u := fun h => huS (h ▸ (Finset.mem_erase.mp hk).2)
                        exact hall1 k hku hkj
                    _ = ((S.erase j).card : ℝ) := by simp
                have hsub_card : (S.erase j).card ≤ n - 2 := by
                  have hsub2 : S.erase j ⊆ (Finset.univ.erase u).erase j := by
                    intro k hk
                    have hkj := (Finset.mem_erase.mp hk).1
                    have hku : k ≠ u := fun h => huS (h ▸ (Finset.mem_erase.mp hk).2)
                    exact Finset.mem_erase.mpr ⟨hkj, Finset.mem_erase.mpr ⟨hku, Finset.mem_univ k⟩⟩
                  calc (S.erase j).card ≤ ((Finset.univ.erase u).erase j).card := Finset.card_le_card hsub2
                    _ = n - 2 := by
                      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hju, Finset.mem_univ j⟩),
                        Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
                      omega
                have hsub_R : ((S.erase j).card : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := by exact_mod_cast hsub_card
                linarith
              linarith [hScov.2]
            · -- `u ∉ S, j ∉ S`: `c'` agrees with `c` on `S`!
              calc ∑ k ∈ S, c' k = ∑ k ∈ S, c k := by
                    refine Finset.sum_congr rfl fun k hk => ?_
                    have hku : k ≠ u := fun h => huS (h ▸ hk)
                    have hkj : k ≠ j := fun h => hjS (h ▸ hk)
                    rw [hc'_other k hku hkj, hall1 k hku hkj]
                _ = 1 := hScov.2
        linarith [maximal_not_sub_weight_one hmax hsub hw']
    · -- Subcase 1b: `∑ i, c i ≠ 1`!
      let W := Finset.univ.filter (fun w : Equiv.Perm (Fin n) =>
        w ⟨0, by omega⟩ = j ∧ w ⟨n - 1, by omega⟩ = u)
      have hex_ins : ∀ w ∈ W, ∃ r, ∃ (hr : r < n),
          IsBad c (insLast w r hr) ∧ insLast w r hr ⟨0, by omega⟩ ≠ u := by
        intro w hw
        simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        by_cases hex : ∃ k ≤ n - 2, 1 - c u < prefSum c w (k + 1)
        · obtain ⟨r, hr, hBr⟩ := exists_insLast_bad_of_prefix_gt hn hcu hdich hw.2
            (by rw [hw.1]; exact hcj) hex
          refine ⟨r + 1, by omega, hBr, ?_⟩
          rw [insLast_apply_lt w (by omega) (by dsimp; omega), hw.1]; exact hju
        · push Not at hex
          have hsum_lt1 : ∑ i, c i < 1 := by
            have h1 := prefSum_succ c w (by omega : n - 1 < n)
            rw [show n - 1 + 1 = n by omega, prefSum_full, hw.2] at h1
            have hle := hex (n - 2) le_rfl
            rw [show n - 2 + 1 = n - 1 by omega] at hle
            have hle1 : ∑ i, c i ≤ 1 := by linarith
            exact lt_of_le_of_ne hle1 hsum1
          refine ⟨n - 1, by omega, ?_, ?_⟩
          · rintro ⟨t, hy⟩
            have hps_eq : prefSum c (insLast w (n - 1) (by omega)) t = prefSum c w t := by
              rw [prefSum_insLast c w (by omega) t hy.2.1]
              by_cases hle : t ≤ n - 1
              · rw [if_pos hle]
              · have htn : t = n := by have := hy.2.1; omega
                rw [if_neg hle, htn]
                have h1 := prefSum_succ c w (by omega : n - 1 < n)
                rw [show n - 1 + 1 = n by omega] at h1
                linarith
            have hy2 := hy.2.2.2; rw [hps_eq] at hy2
            by_cases htn : t = n
            · rw [htn, prefSum_full] at hy2; linarith
            · have ht1 := hy.1; have htle := hy.2.1
              have hle := hex (t - 1) (by omega)
              rw [show t - 1 + 1 = t by omega] at hle
              linarith
          · rw [insLast_apply_lt w (by omega) (by dsimp; omega), hw.1]; exact hju
      let Φ : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) := fun w =>
        if h : w ∈ W then
          insLast w (Classical.choose (hex_ins w h)) (Classical.choose (Classical.choose_spec (hex_ins w h)))
        else w
      let E := W.image Φ
      apply hwin E
      · intro π hπ
        rcases Finset.mem_image.mp hπ with ⟨w, hw, rfl⟩
        simp only [Φ, dif_pos hw]
        exact Classical.choose_spec (Classical.choose_spec (hex_ins w hw))
      · rw [← card_perm_first_last (by omega) hju]
        change W.card ≤ E.card
        have heq : E.card = W.card := by
          refine Finset.card_image_of_injOn fun w1 hw1 w2 hw2 heq => ?_
          rw [Finset.mem_coe] at hw1 hw2
          simp only [Φ, dif_pos hw1, dif_pos hw2] at heq
          have hu1 : w1 ⟨n - 1, by omega⟩ = u := (Finset.mem_filter.mp hw1).2.2
          have hu2 : w2 ⟨n - 1, by omega⟩ = u := (Finset.mem_filter.mp hw2).2.2
          exact insLast_recover _ _ (hu1.trans hu2.symm) heq
        omega

/-! ### 8. Full Resolution of Question 12 for All `n ≥ 2` -/

/-- Base case `n = 2`: every maximal hyperplane in `Q_2` has `weight c = 1`. -/
lemma maximal_weight_one_dim2 {c : Fin 2 → ℝ} (hmax : IsMaximal c) : weight c = 1 := by
  classical
  have h10 : weight (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0) = 1 := by
    apply weight_eq_one_of_int_le_one_sum_ge_one
    · intro i; fin_cases i
      · exact ⟨1, by simp⟩
      · exact ⟨0, by simp⟩
    · intro i; fin_cases i <;> norm_num
    · simp
  have h01 : weight (fun i : Fin 2 => if i = 1 then (1 : ℝ) else 0) = 1 := by
    apply weight_eq_one_of_int_le_one_sum_ge_one
    · intro i; fin_cases i
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
    · intro i; fin_cases i <;> norm_num
    · simp
  have h11 : weight (fun _ : Fin 2 => (1 : ℝ)) = 1 := by
    apply weight_eq_one_of_int_le_one_sum_ge_one
    · intro _; exact ⟨1, by simp⟩
    · intro _; norm_num
    · simp
  -- Every nonempty subset of `Fin 2` is `{0}`, `{1}`, or `{0, 1}`!
  have hsub2 : ∀ S : Finset (Fin 2), S.Nonempty → S = {0} ∨ S = {1} ∨ S = {0, 1} := by
    intro S hS
    by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
    · right; right; ext x; fin_cases x <;> simp [h0, h1]
    · left; ext x; fin_cases x <;> simp [h0, h1]
    · right; left; ext x; fin_cases x <;> simp [h0, h1]
    · exfalso; rcases hS with ⟨x, hx⟩; fin_cases x <;> contradiction
  by_cases hc0 : c 0 = 1
  · by_cases hc1 : c 1 = 1
    · apply maximal_not_sub_weight_one hmax _ h11
      intro S hS; refine ⟨hS.1, ?_⟩
      rcases hsub2 S hS.1 with rfl | rfl | rfl
      · simp
      · simp
      · exfalso; have h2 := hS.2; simp [hc0, hc1] at h2
    · apply maximal_not_sub_weight_one hmax _ h10
      intro S hS; refine ⟨hS.1, ?_⟩
      rcases hsub2 S hS.1 with rfl | rfl | rfl
      · simp
      · exfalso; have h2 := hS.2; simp at h2; exact hc1 h2
      · simp
  · by_cases hc1 : c 1 = 1
    · apply maximal_not_sub_weight_one hmax _ h01
      intro S hS; refine ⟨hS.1, ?_⟩
      rcases hsub2 S hS.1 with rfl | rfl | rfl
      · exfalso; have h2 := hS.2; simp at h2; exact hc0 h2
      · simp
      · simp
    · -- Neither `{0}` nor `{1}` is covered, so every covered set is `{0, 1}` (subset of `h10`)!
      apply maximal_not_sub_weight_one hmax _ h10
      intro S hS; refine ⟨hS.1, ?_⟩
      rcases hsub2 S hS.1 with rfl | rfl | rfl
      · exfalso; have h2 := hS.2; simp at h2; exact hc0 h2
      · exfalso; have h2 := hS.2; simp at h2; exact hc1 h2
      · simp

/-- **Main Theorem (Affirmative Resolution of Question 12 of Das–Djaljapayan–Lin–Yu, EJC 33(4) 2026)**:
For every `n ≥ 2` and every affine hyperplane `h = {x ∈ ℝ^n : ∑ c_i x_i = 1}` intersecting
`Q_n = {0, 1}^n` maximally, either `weight c = 1` or `weight c ≤ 1 - 1 / (n - 1)`. -/
theorem question12_maximal_hyperplane_stability {n : ℕ} (hn : 2 ≤ n) {c : Fin n → ℝ}
    (hmax : IsMaximal c) :
    weight c = 1 ∨ weight c ≤ 1 - 1 / ((n : ℝ) - 1) := by
  classical
  by_cases hn2 : n = 2
  · subst hn2; exact Or.inl (maximal_weight_one_dim2 hmax)
  · have hn3 : 3 ≤ n := by omega
    rcases eq_or_lt_of_le (weight_le_one c) with heq | hlt
    · exact Or.inl heq
    · right
      by_cases hgt : ∃ u : Fin n, 1 < c u
      · exact weight_le_of_exists_gt_one hn3 hmax hlt hgt
      · push Not at hgt
        by_cases hnonint : ∃ i : Fin n, ¬ ∃ z : ℤ, c i = z
        · have hF3 := maximal_ge_three_nonint hmax hnonint
          have h32 := weight_le_of_ge_three_nonint hn3 hF3
          have hcmp : 1 / ((n : ℝ) - 1) ≤ 3 / (2 * (n : ℝ)) := by
            have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
            rw [div_le_div_iff₀ (by linarith) (by linarith)]
            linarith
          linarith
        · push Not at hnonint
          -- All `c i` are integers `≤ 1`!
          by_cases hsum : 1 ≤ ∑ i : Fin n, c i
          · exfalso
            linarith [weight_eq_one_of_int_le_one_sum_ge_one hnonint hgt hsum]
          · -- Since `∑ c i` is an integer `< 1`, `∑ c i ≤ 0`!
            obtain ⟨Z, hZ⟩ := sum_int_of_forall_int Finset.univ c (fun i _ => hnonint i)
            have hZ_lt : Z < 1 := by
              have h1 : (Z : ℝ) < 1 := by rw [← hZ]; linarith
              exact_mod_cast h1
            have hsum0 : ∑ i : Fin n, c i ≤ 0 := by
              rw [hZ]; exact_mod_cast (by omega : Z ≤ 0)
            exact weight_le_of_int_sum_le_zero hn3 hmax hnonint hgt hsum0

end HyperplaneCoverStability
