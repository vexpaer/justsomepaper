/-
  Disproof of Conjecture 1 (and its general-r strengthening) from:
    Ali Ghalavand, Ali Reza Ashrafi, and Darko Dimitrov,
    "On the irregularity of graphs based on the arithmetic-geometric mean inequality",
    Mathematical Inequalities & Applications 26 (2023), no. 1, 151-160.
    DOI: 10.7153/mia-2023-26-12
    PDF: https://files.ele-math.com/articles/mia-26-12.pdf


  Main results formalized at the SimpleGraph level (zero sorry):
    1. `pineapple_connected`: P(n, k) is a connected simple graph on Fin n.
    2. `pineapple_IAG` & `star_IAG`: exact closed-form formulas for I_AG^r(P(n, k)) and I_AG^r(S_n).
    3. `disproof_conjecture1_n15` & `disproof_conjecture1_n15_sparse`: explicit 15-vertex
       counterexamples P(15, 8) (35 edges) and P(15, 7) (29 edges).
    4. `disproof_conjecture1_all_ge_15`: complete disproof of Conjecture 1 for every n >= 15.
    5. `disproof_general_r`: complete disproof for every shift parameter r >= 0.
    6. `superexponential_residual_separation`: for all r >= 0 and n >= 12,
       (1 - I_AG^r(P(n, n/2))) / (1 - I_AG^r(S_n)) < (12 * (r + 2) / sqrt n) ^ n.
-/


import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic


open scoped BigOperators
open SimpleGraph Finset


namespace IAGIrregularityDisproof


/-! ### 1. Definition of I_AG^r(G), the pineapple graph P(n, k), and the star graph S_n -/


/-- The arithmetic-geometric mean irregularity measure I_AG^r(G) from Ghalavand-Ashrafi-Dimitrov (2023),
    defined directly from the vertex degrees of a finite simple graph on `Fin n`.
    Note that `∑ v, G.degree v = 2m` by the handshaking lemma. -/
noncomputable def IAG {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (r : ℝ) : ℝ :=
  1 - ((n : ℝ) ^ n * ∏ v : Fin n, ((G.degree v : ℝ) + r)) /
      ((∑ v : Fin n, (G.degree v : ℝ)) + r * (n : ℝ)) ^ n


/-- The pineapple graph `P(n, k)` on `Fin n`: vertices `< k` form a clique,
    and all vertices `≥ k` are pendant leaves adjacent solely to vertex `0`. -/
def pineapple (n k : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ (u.val = 0 ∨ v.val = 0 ∨ (u.val < k ∧ v.val < k))
  -- Symmetry and irreflexivity are discharged by SimpleGraph's default aesop_graph fields.


instance instDecidableRelPineapple (n k : ℕ) : DecidableRel (pineapple n k).Adj := by
  intro u v
  unfold pineapple
  dsimp only
  infer_instance


/-- The star graph `S_n` on `Fin n` centered at vertex `0`. -/
def starGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ (u.val = 0 ∨ v.val = 0)
  -- Symmetry and irreflexivity are discharged by SimpleGraph's default aesop_graph fields.


instance instDecidableRelStarGraph (n : ℕ) : DecidableRel (starGraph n).Adj := by
  intro u v
  unfold starGraph
  dsimp only
  infer_instance


/-- The star graph `S_n` coincides with `P(n, 2)`. -/
lemma starGraph_eq_pineapple_two (n : ℕ) : starGraph n = pineapple n 2 := by
  ext u v
  simp only [starGraph, pineapple]
  constructor
  · rintro ⟨hne, h⟩
    exact ⟨hne, by tauto⟩
  · rintro ⟨hne, h | h | ⟨hu, hv⟩⟩
    · exact ⟨hne, Or.inl h⟩
    · exact ⟨hne, Or.inr h⟩
    · refine ⟨hne, ?_⟩
      have hne' : u.val ≠ v.val := fun heq => hne (Fin.ext heq)
      omega


/-- Every pineapple graph `P(n, k)` with `n ≥ 1` is connected (every vertex is adjacent to `0`). -/
theorem pineapple_connected (n k : ℕ) (hn : 1 ≤ n) : (pineapple n k).Connected := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨fun u v => ?_⟩
  let z : Fin n := ⟨0, hn⟩
  have hu : (pineapple n k).Reachable u z := by
    by_cases h : u = z
    · rw [h]
    · exact SimpleGraph.Adj.reachable ⟨h, Or.inr (Or.inl rfl)⟩
  have hv : (pineapple n k).Reachable z v := by
    by_cases h : z = v
    · rw [h]
    · exact SimpleGraph.Adj.reachable ⟨h, Or.inl rfl⟩
  exact hu.trans hv


/-! ### 2. Exact degree calculations for `P(n, k)` -/


lemma card_filter_lt (n k : ℕ) (hkn : k ≤ n) :
    (Finset.univ.filter (fun u : Fin n => u.val < k)).card = k := by
  have hEq :
      Finset.univ.filter (fun u : Fin n => u.val < k) =
        Finset.univ.image (Fin.castLE hkn) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hu
      exact ⟨⟨u.val, hu⟩, rfl⟩
    · rintro ⟨w, rfl⟩
      exact w.isLt
  rw [hEq, Finset.card_image_of_injective _ (Fin.castLE_injective hkn),
      Finset.card_univ, Fintype.card_fin]


lemma pineapple_degree_zero (n k : ℕ) (hn : 1 ≤ n) :
    (pineapple n k).degree ⟨0, hn⟩ = n - 1 := by
  let z : Fin n := ⟨0, hn⟩
  have hnb : (pineapple n k).neighborFinset z = Finset.univ.erase z := by
    rw [SimpleGraph.neighborFinset_eq_filter]
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_erase, true_and]
    simp [pineapple, z, ne_comm]
  rw [SimpleGraph.degree, hnb, Finset.card_erase_of_mem (Finset.mem_univ z),
      Finset.card_univ, Fintype.card_fin]


lemma pineapple_degree_clique (n k : ℕ) (hkn : k ≤ n) (v : Fin n)
    (hv0 : 0 < v.val) (hvk : v.val < k) :
    (pineapple n k).degree v = k - 1 := by
  have hnb :
      (pineapple n k).neighborFinset v =
        (Finset.univ.filter (fun u : Fin n => u.val < k)).erase v := by
    rw [SimpleGraph.neighborFinset_eq_filter]
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    change ((pineapple n k).Adj v u) ↔ (u ≠ v ∧ u.val < k)
    simp only [pineapple]
    constructor
    · rintro ⟨hne, h | h | ⟨_, hu⟩⟩
      · have hvzero : v.val = 0 := h
        omega
      · exact ⟨hne.symm, by omega⟩
      · exact ⟨hne.symm, hu⟩
    · rintro ⟨hne, hu⟩
      exact ⟨hne.symm, Or.inr (Or.inr ⟨hvk, hu⟩)⟩
  have hvmem : v ∈ Finset.univ.filter (fun u : Fin n => u.val < k) := by
    simp [hvk]
  rw [SimpleGraph.degree, hnb, Finset.card_erase_of_mem hvmem, card_filter_lt n k hkn]


lemma pineapple_degree_pendant (n k : ℕ) (hn : 1 ≤ n) (v : Fin n) (hvk : k ≤ v.val)
    (hk : 1 ≤ k) :
    (pineapple n k).degree v = 1 := by
  let z : Fin n := ⟨0, hn⟩
  have hnb : (pineapple n k).neighborFinset v = {z} := by
    rw [SimpleGraph.neighborFinset_eq_filter]
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    change ((pineapple n k).Adj v u) ↔ u = z
    simp only [pineapple]
    constructor
    · rintro ⟨hne, h | h | ⟨hvlt, _⟩⟩
      · omega
      · have hu0 : u.val = 0 := h
        exact Fin.ext (by simpa [z] using hu0)
      · omega
    · intro hu
      subst u
      have hvz : v ≠ z := by
        intro h
        have hv := congrArg Fin.val h
        simp [z] at hv
        omega
      exact ⟨hvz, Or.inr (Or.inl rfl)⟩
  rw [SimpleGraph.degree, hnb, Finset.card_singleton]


lemma card_filter_mid (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    (Finset.univ.filter (fun v : Fin n => 0 < v.val ∧ v.val < k)).card = k - 1 := by
  let z : Fin n := ⟨0, lt_of_lt_of_le (by omega) hkn⟩
  have hz : z.val = 0 := rfl
  have hEq :
      Finset.univ.filter (fun v : Fin n => 0 < v.val ∧ v.val < k) =
        (Finset.univ.filter (fun v : Fin n => v.val < k)).erase z := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun heq => by have hv := congrArg Fin.val heq; omega, h2⟩
    · rintro ⟨hne, h2⟩
      refine ⟨?_, h2⟩
      by_contra h0
      apply hne
      apply Fin.ext
      omega
  have hzmem : z ∈ Finset.univ.filter (fun v : Fin n => v.val < k) := by
    simpa [z] using (show (0 : ℕ) < k by omega)
  rw [hEq, Finset.card_erase_of_mem hzmem, card_filter_lt n k hkn]


lemma card_filter_ge (n k : ℕ) (hkn : k ≤ n) :
    (Finset.univ.filter (fun v : Fin n => k ≤ v.val)).card = n - k := by
  have hcompl :
      Finset.univ.filter (fun v : Fin n => k ≤ v.val) =
        Finset.univ \ Finset.univ.filter (fun v : Fin n => v.val < k) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    omega
  rw [hcompl, Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
      Finset.card_univ, Fintype.card_fin, card_filter_lt n k hkn]


lemma univ_partition_three (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    (Finset.univ : Finset (Fin n)) =
      ({⟨0, lt_of_lt_of_le (by omega) hkn⟩} ∪
        Finset.univ.filter (fun v : Fin n => 0 < v.val ∧ v.val < k)) ∪
        Finset.univ.filter (fun v : Fin n => k ≤ v.val) := by
  ext v
  simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
    true_and, true_iff]
  by_cases h0 : v.val = 0
  · exact Or.inl (Or.inl (Fin.ext h0))
  · by_cases hlt : v.val < k
    · exact Or.inl (Or.inr ⟨by omega, hlt⟩)
    · exact Or.inr (by omega)


lemma pineapple_degree_sum (n k : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) :
    ∑ v : Fin n, ((pineapple n k).degree v : ℝ) =
      2 * (n : ℝ) + (k : ℝ) ^ 2 - 3 * (k : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have hk1 : 1 ≤ k := by omega
  let z : Fin n := ⟨0, hn1⟩
  let S0 : Finset (Fin n) := {z}
  let S1 : Finset (Fin n) := Finset.univ.filter (fun v : Fin n => 0 < v.val ∧ v.val < k)
  let S2 : Finset (Fin n) := Finset.univ.filter (fun v : Fin n => k ≤ v.val)
  have hdisj01 : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro v hv0 hv1
    simp only [S0, S1, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and] at hv0 hv1
    subst hv0
    exact Nat.lt_irrefl 0 hv1.1
  have hdisj012 : Disjoint (S0 ∪ S1) S2 := by
    rw [Finset.disjoint_left]
    intro v hv01 hv2
    simp only [S0, S1, S2, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
      Finset.mem_univ, true_and] at hv01 hv2
    rcases hv01 with rfl | ⟨_, hlt⟩
    · simp only [z] at hv2; omega
    · omega
  rw [univ_partition_three n k hk1 hkn]
  change ∑ v ∈ (S0 ∪ S1) ∪ S2, ((pineapple n k).degree v : ℝ) = _
  rw [Finset.sum_union hdisj012, Finset.sum_union hdisj01]
  have hS0 : ∑ v ∈ S0, ((pineapple n k).degree v : ℝ) = (n : ℝ) - 1 := by
    simp only [S0, Finset.sum_singleton, z, pineapple_degree_zero n k hn1]
    rw [Nat.cast_sub hn1, Nat.cast_one]
  have hS1 : ∑ v ∈ S1, ((pineapple n k).degree v : ℝ) = ((k : ℝ) - 1) ^ 2 := by
    have hcongr : ∀ v ∈ S1, ((pineapple n k).degree v : ℝ) = (k : ℝ) - 1 := by
      intro v hv
      simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rw [pineapple_degree_clique n k hkn v hv.1 hv.2, Nat.cast_sub hk1, Nat.cast_one]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul,
        card_filter_mid n k hk1 hkn, Nat.cast_sub hk1, Nat.cast_one]
    ring
  have hS2 : ∑ v ∈ S2, ((pineapple n k).degree v : ℝ) = (n : ℝ) - (k : ℝ) := by
    have hcongr : ∀ v ∈ S2, ((pineapple n k).degree v : ℝ) = 1 := by
      intro v hv
      simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rw [pineapple_degree_pendant n k hn1 v hv hk1, Nat.cast_one]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul,
        card_filter_ge n k hkn, Nat.cast_sub hkn, mul_one]
  rw [hS0, hS1, hS2]
  ring


lemma pineapple_degree_prod (n k : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) (r : ℝ) :
    ∏ v : Fin n, (((pineapple n k).degree v : ℝ) + r) =
      ((n : ℝ) - 1 + r) * ((k : ℝ) - 1 + r) ^ (k - 1) * (1 + r) ^ (n - k) := by
  have hn1 : 1 ≤ n := by omega
  have hk1 : 1 ≤ k := by omega
  let z : Fin n := ⟨0, hn1⟩
  let S0 : Finset (Fin n) := {z}
  let S1 : Finset (Fin n) := Finset.univ.filter (fun v : Fin n => 0 < v.val ∧ v.val < k)
  let S2 : Finset (Fin n) := Finset.univ.filter (fun v : Fin n => k ≤ v.val)
  have hdisj01 : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro v hv0 hv1
    simp only [S0, S1, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and] at hv0 hv1
    subst hv0
    exact Nat.lt_irrefl 0 hv1.1
  have hdisj012 : Disjoint (S0 ∪ S1) S2 := by
    rw [Finset.disjoint_left]
    intro v hv01 hv2
    simp only [S0, S1, S2, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
      Finset.mem_univ, true_and] at hv01 hv2
    rcases hv01 with rfl | ⟨_, hlt⟩
    · simp only [z] at hv2; omega
    · omega
  rw [univ_partition_three n k hk1 hkn]
  change ∏ v ∈ (S0 ∪ S1) ∪ S2, (((pineapple n k).degree v : ℝ) + r) = _
  rw [Finset.prod_union hdisj012, Finset.prod_union hdisj01]
  have hS0 : ∏ v ∈ S0, (((pineapple n k).degree v : ℝ) + r) = (n : ℝ) - 1 + r := by
    simp only [S0, Finset.prod_singleton, z, pineapple_degree_zero n k hn1]
    rw [Nat.cast_sub hn1, Nat.cast_one]
  have hS1 : ∏ v ∈ S1, (((pineapple n k).degree v : ℝ) + r) = ((k : ℝ) - 1 + r) ^ (k - 1) := by
    have hcongr : ∀ v ∈ S1, (((pineapple n k).degree v : ℝ) + r) = (k : ℝ) - 1 + r := by
      intro v hv
      simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rw [pineapple_degree_clique n k hkn v hv.1 hv.2, Nat.cast_sub hk1, Nat.cast_one]
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const, card_filter_mid n k hk1 hkn]
  have hS2 : ∏ v ∈ S2, (((pineapple n k).degree v : ℝ) + r) = (1 + r) ^ (n - k) := by
    have hcongr : ∀ v ∈ S2, (((pineapple n k).degree v : ℝ) + r) = 1 + r := by
      intro v hv
      simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rw [pineapple_degree_pendant n k hn1 v hv hk1, Nat.cast_one]
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const, card_filter_ge n k hkn]
  rw [hS0, hS1, hS2]


/-- Closed-form formula for `I_AG^r(P(n, k))`. -/
theorem pineapple_IAG (n k : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) (r : ℝ) :
    IAG (pineapple n k) r =
      1 - ((n : ℝ) ^ n * (((n : ℝ) - 1 + r) * ((k : ℝ) - 1 + r) ^ (k - 1) * (1 + r) ^ (n - k))) /
          ((r + 2) * (n : ℝ) + (k : ℝ) ^ 2 - 3 * (k : ℝ)) ^ n := by
  unfold IAG
  rw [pineapple_degree_sum n k hk hkn, pineapple_degree_prod n k hk hkn r]
  congr 2
  ring


/-- Closed-form formula for `I_AG^r(S_n)`. -/
theorem star_IAG (n : ℕ) (hn : 2 ≤ n) (r : ℝ) :
    IAG (starGraph n) r =
      1 - ((n : ℝ) ^ n * (((n : ℝ) - 1 + r) * (1 + r) ^ (n - 1))) /
          ((r + 2) * (n : ℝ) - 2) ^ n := by
  have hEq : IAG (starGraph n) r = IAG (pineapple n 2) r := by
    unfold IAG
    congr 1
    · congr 1
      · congr 1
        · apply Finset.prod_congr rfl
          intro v _
          have hd : (starGraph n).degree v = (pineapple n 2).degree v := by
            simp [SimpleGraph.degree, SimpleGraph.neighborFinset, starGraph_eq_pineapple_two]
          rw [hd]
      · congr 1
        congr 1
        apply Finset.sum_congr rfl
        intro v _
        have hd : (starGraph n).degree v = (pineapple n 2).degree v := by
          simp [SimpleGraph.degree, SimpleGraph.neighborFinset, starGraph_eq_pineapple_two]
        rw [hd]
  rw [hEq, pineapple_IAG n 2 (le_refl 2) hn r]
  have hexp : 1 + (n - 2) = n - 1 := by omega
  have hmul : ((2 : ℝ) - 1 + r) ^ (2 - 1) * (1 + r) ^ (n - 2) = (1 + r) ^ (n - 1) := by
    have : ((2 : ℝ) - 1 + r) = 1 + r := by ring
    rw [this, show 2 - 1 = 1 by rfl, ← pow_add, hexp]
  have hden : (r + 2) * (n : ℝ) + (2 : ℝ) ^ 2 - 3 * (2 : ℝ) = (r + 2) * (n : ℝ) - 2 := by ring
  have hnum : ((n : ℝ) - 1 + r) * ((2 : ℝ) - 1 + r) ^ (2 - 1) * (1 + r) ^ (n - 2) =
      ((n : ℝ) - 1 + r) * (1 + r) ^ (n - 1) := by
    calc
      _ = ((n : ℝ) - 1 + r) * (((2 : ℝ) - 1 + r) ^ (2 - 1) * (1 + r) ^ (n - 2)) := by ring
      _ = ((n : ℝ) - 1 + r) * (1 + r) ^ (n - 1) := by rw [hmul]
  have hnum' : ((n : ℝ) - 1 + r) * ((↑(2 : ℕ) : ℝ) - 1 + r) ^ (2 - 1) * (1 + r) ^ (n - 2) =
      ((n : ℝ) - 1 + r) * (1 + r) ^ (n - 1) := by
    simpa only [Nat.cast_ofNat] using hnum
  have hden' : (r + 2) * (n : ℝ) + (↑(2 : ℕ) : ℝ) ^ 2 - 3 * (↑(2 : ℕ) : ℝ) =
      (r + 2) * (n : ℝ) - 2 := by
    simpa only [Nat.cast_ofNat] using hden
  rw [hnum', hden']


/-- Exact algebraic criterion for `I_AG^r(S_n) < I_AG^r(P(n, k))`. -/
lemma star_lt_pineapple_of_ineq (n k : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) (r : ℝ) (hr : 0 ≤ r)
    (hineq : ((k : ℝ) - 1 + r) ^ (k - 1) * ((r + 2) * (n : ℝ) - 2) ^ n <
      (1 + r) ^ (k - 1) * ((r + 2) * (n : ℝ) + (k : ℝ) ^ 2 - 3 * (k : ℝ)) ^ n) :
    IAG (starGraph n) r < IAG (pineapple n k) r := by
  have hn2 : 2 ≤ n := le_trans hk hkn
  rw [star_IAG n hn2 r, pineapple_IAG n k hk hkn r]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hnr_pos : (0 : ℝ) < (n : ℝ) - 1 + r := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith
  have h1r_pos : (0 : ℝ) < 1 + r := by linarith
  have hdenS_pos : (0 : ℝ) < (r + 2) * (n : ℝ) - 2 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    nlinarith
  have hdenP_pos : (0 : ℝ) < (r + 2) * (n : ℝ) + (k : ℝ) ^ 2 - 3 * (k : ℝ) := by
    have hdiff : (k : ℝ) ^ 2 - 3 * (k : ℝ) + 2 = ((k : ℝ) - 1) * ((k : ℝ) - 2) := by ring
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hnn : 0 ≤ ((k : ℝ) - 1) * ((k : ℝ) - 2) := by nlinarith
    linarith
  have hpowS_pos : (0 : ℝ) < ((r + 2) * (n : ℝ) - 2) ^ n := pow_pos hdenS_pos n
  have hpowP_pos : (0 : ℝ) < ((r + 2) * (n : ℝ) + (k : ℝ) ^ 2 - 3 * (k : ℝ)) ^ n :=
    pow_pos hdenP_pos n
  have hexp : (k - 1) + (n - k) = n - 1 := by omega
  have hsplit : (1 + r) ^ (n - 1) = (1 + r) ^ (k - 1) * (1 + r) ^ (n - k) := by
    rw [← pow_add, hexp]
  have hfac_pos : (0 : ℝ) < (n : ℝ) ^ n * (((n : ℝ) - 1 + r) * (1 + r) ^ (n - k)) := by
    positivity
  have hcross :
      ((n : ℝ) ^ n * (((n : ℝ) - 1 + r) * ((k : ℝ) - 1 + r) ^ (k - 1) * (1 + r) ^ (n - k))) *
          ((r + 2) * (n : ℝ) - 2) ^ n <
      ((n : ℝ) ^ n * (((n : ℝ) - 1 + r) * (1 + r) ^ (n - 1))) *
          ((r + 2) * (n : ℝ) + (k : ℝ) ^ 2 - 3 * (k : ℝ)) ^ n := by
    rw [hsplit]
    have h1 := mul_lt_mul_of_pos_left hineq hfac_pos
    linarith
  have hdiv :
      ((n : ℝ) ^ n * (((n : ℝ) - 1 + r) * ((k : ℝ) - 1 + r) ^ (k - 1) * (1 + r) ^ (n - k))) /
          ((r + 2) * (n : ℝ) + (k : ℝ) ^ 2 - 3 * (k : ℝ)) ^ n <
      ((n : ℝ) ^ n * (((n : ℝ) - 1 + r) * (1 + r) ^ (n - 1))) /
          ((r + 2) * (n : ℝ) - 2) ^ n := by
    exact (div_lt_div_iff₀ hpowP_pos hpowS_pos).2 hcross
  linarith


/-! ### 3. Elementary Bernoulli monotonicity lemma -/


lemma bernoulli_ge {x : ℝ} (hx : -1 ≤ x) : ∀ m : ℕ, 1 + (m : ℝ) * x ≤ (1 + x) ^ m
  | 0 => by simp
  | m + 1 => by
      have ih := bernoulli_ge hx m
      have h1x : 0 ≤ 1 + x := by linarith
      have hmul : (1 + (m : ℝ) * x) * (1 + x) ≤ (1 + x) ^ m * (1 + x) :=
        mul_le_mul_of_nonneg_right ih h1x
      have hsq : 0 ≤ (m : ℝ) * x ^ 2 := by positivity
      calc
        1 + ((m + 1 : ℕ) : ℝ) * x = 1 + ((m : ℝ) + 1) * x := by push_cast; ring
        _ ≤ (1 + (m : ℝ) * x) * (1 + x) := by nlinarith
        _ ≤ (1 + x) ^ m * (1 + x) := hmul
        _ = (1 + x) ^ (m + 1) := by rw [pow_succ]


lemma one_add_div_pow_step {c : ℝ} (hc : 0 < c) {m : ℕ} (hm : 1 ≤ m) :
    (1 + c / (m : ℝ)) ^ m < (1 + c / ((m + 1 : ℕ) : ℝ)) ^ (m + 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have hmc_pos : (0 : ℝ) < (m : ℝ) + c := by linarith
  let x : ℝ := -c / (((m : ℝ) + 1) * ((m : ℝ) + c))
  have hx_ge : -1 ≤ x := by
    have hden_pos : 0 < ((m : ℝ) + 1) * ((m : ℝ) + c) := mul_pos hm1_pos hmc_pos
    rw [le_div_iff₀ hden_pos]
    nlinarith
  have hbase_pos : 0 < 1 + c / (m : ℝ) := by positivity
  have hratio : 1 + x = (1 + c / ((m : ℝ) + 1)) / (1 + c / (m : ℝ)) := by
    dsimp only [x]
    field_simp
    ring
  have hbern : 1 + (m : ℝ) * x ≤ (1 + x) ^ m := bernoulli_ge hx_ge m
  have hstep1 :
      (1 + c / ((m : ℝ) + 1)) * (1 + (m : ℝ) * x) > 1 := by
    have hden_pos : 0 < ((m : ℝ) + 1) ^ 2 * ((m : ℝ) + c) := by positivity
    have hid :
        (1 + c / ((m : ℝ) + 1)) * (1 + (m : ℝ) * x) - 1 =
          c ^ 2 / (((m : ℝ) + 1) ^ 2 * ((m : ℝ) + c)) := by
      dsimp only [x]
      field_simp
      ring
    have hc2_pos : 0 < c ^ 2 / (((m : ℝ) + 1) ^ 2 * ((m : ℝ) + c)) := by positivity
    linarith
  have h1c_pos : 0 < 1 + c / ((m : ℝ) + 1) := by positivity
  have hstep2 :
      1 < (1 + c / ((m : ℝ) + 1)) * (1 + x) ^ m := by
    have := mul_le_mul_of_nonneg_left hbern h1c_pos.le
    linarith
  rw [hratio, div_pow] at hstep2
  have hpow_pos : 0 < (1 + c / (m : ℝ)) ^ m := pow_pos hbase_pos m
  have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  rw [hcast, pow_succ']
  have hmul : (1 + c / (m : ℝ)) ^ m <
      (1 + c / ((m : ℝ) + 1)) * (1 + c / ((m : ℝ) + 1)) ^ m := by
    have h := (lt_div_iff₀ hpow_pos).1 (by
      calc (1 : ℝ) < (1 + c / ((m : ℝ) + 1)) *
            ((1 + c / ((m : ℝ) + 1)) ^ m / (1 + c / (m : ℝ)) ^ m) := hstep2
        _ = ((1 + c / ((m : ℝ) + 1)) * (1 + c / ((m : ℝ) + 1)) ^ m) /
            (1 + c / (m : ℝ)) ^ m := by ring)
    linarith
  exact hmul


lemma one_add_div_pow_le_of_le {c : ℝ} (hc : 0 < c) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (1 + c / (m : ℝ)) ^ m ≤ (1 + c / (n : ℝ)) ^ n := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_refl _
  | succ k hmk ih =>
      exact le_trans ih (one_add_div_pow_step hc (le_trans hm hmk)).le


/-! ### 4. Theorem 1: Complete disproof of Conjecture 1 (r = 0) for all n ≥ 15 -/


/-- Explicit 15-vertex, 35-edge counterexample `P(15, 8)` to Conjecture 1. -/
theorem disproof_conjecture1_n15 :
    IAG (starGraph 15) 0 < IAG (pineapple 15 8) 0 := by
  apply star_lt_pineapple_of_ineq 15 8 (by omega) (by omega) 0 (le_refl 0)
  norm_num


/-- Explicit sparser 15-vertex, 29-edge counterexample `P(15, 7)` to Conjecture 1. -/
theorem disproof_conjecture1_n15_sparse :
    IAG (starGraph 15) 0 < IAG (pineapple 15 7) 0 := by
  apply star_lt_pineapple_of_ineq 15 7 (by omega) (by omega) 0 (le_refl 0)
  norm_num


/-- Complete disproof of Conjecture 1 of Ghalavand-Ashrafi-Dimitrov (2023) for every `n ≥ 15`. -/
theorem disproof_conjecture1_all_ge_15 (n : ℕ) (hn : 15 ≤ n) :
    ∃ G : SimpleGraph (Fin n), ∃ (_ : DecidableRel G.Adj),
      G.Connected ∧ IAG (starGraph n) 0 < IAG G 0 := by
  refine ⟨pineapple n 8, instDecidableRelPineapple n 8, pineapple_connected n 8 (by omega), ?_⟩
  apply star_lt_pineapple_of_ineq n 8 (by omega) (by omega) 0 (le_refl 0)
  have hclean :
      ((8 : ℝ) - 1 + 0) ^ (8 - 1) * ((0 + 2) * (n : ℝ) - 2) ^ n <
        (1 + 0) ^ (8 - 1) * ((0 + 2) * (n : ℝ) + (8 : ℝ) ^ 2 - 3 * (8 : ℝ)) ^ n ↔
      (7 : ℝ) ^ 7 * (2 * ((n : ℝ) - 1)) ^ n < (2 * ((n : ℝ) + 20)) ^ n := by
    have h1 : (8 : ℝ) - 1 + 0 = 7 := by ring
    have h2 : (1 + (0 : ℝ)) ^ (8 - 1) = 1 := by norm_num
    have h3 : (0 + 2) * (n : ℝ) - 2 = 2 * ((n : ℝ) - 1) := by ring
    have h4 : (0 + 2) * (n : ℝ) + (8 : ℝ) ^ 2 - 3 * (8 : ℝ) = 2 * ((n : ℝ) + 20) := by ring
    rw [h1, h2, h3, h4, one_mul]
  have hclean' : ((↑(8 : ℕ) : ℝ) - 1 + 0) ^ (8 - 1) * ((0 + 2) * (n : ℝ) - 2) ^ n <
      (1 + 0) ^ (8 - 1) * ((0 + 2) * (n : ℝ) + (↑(8 : ℕ) : ℝ) ^ 2 - 3 * (↑(8 : ℕ) : ℝ)) ^ n ↔
      (7 : ℝ) ^ 7 * (2 * ((n : ℝ) - 1)) ^ n < (2 * ((n : ℝ) + 20)) ^ n := by
    simpa only [Nat.cast_ofNat] using hclean
  rw [hclean']
  by_cases h15 : n = 15
  · subst h15; norm_num
  by_cases h16 : n = 16
  · subst h16; norm_num
  by_cases h17 : n = 17
  · subst h17; norm_num
  have hn18 : 18 ≤ n := by omega
  let m : ℕ := n - 1
  have hm17 : 17 ≤ m := by omega
  have hn_eq : (n : ℝ) = (m : ℝ) + 1 := by
    have : n = m + 1 := by omega
    exact_mod_cast this
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have h17_lt : (7 : ℝ) ^ 7 < (1 + (21 : ℝ) / (17 : ℝ)) ^ 17 := by norm_num
  have hmono : (1 + (21 : ℝ) / (17 : ℝ)) ^ 17 ≤ (1 + (21 : ℝ) / (m : ℝ)) ^ m :=
    one_add_div_pow_le_of_le (by norm_num) (by norm_num) hm17
  have hbase_gt : (1 : ℝ) < 1 + (21 : ℝ) / (m : ℝ) := by
    have : (0 : ℝ) < 21 / (m : ℝ) := by positivity
    linarith
  have hpow_gt : (1 + (21 : ℝ) / (m : ℝ)) ^ m < (1 + (21 : ℝ) / (m : ℝ)) ^ (m + 1) := by
    rw [pow_succ]
    have hp : 0 < (1 + (21 : ℝ) / (m : ℝ)) ^ m := by positivity
    nlinarith
  have hlt : (7 : ℝ) ^ 7 < (1 + (21 : ℝ) / (m : ℝ)) ^ n := by
    have : n = m + 1 := by omega
    rw [this]
    linarith
  have hrew : 1 + (21 : ℝ) / (m : ℝ) = (2 * ((n : ℝ) + 20)) / (2 * ((n : ℝ) - 1)) := by
    rw [hn_eq]
    field_simp [ne_of_gt hm_pos]
    ring
  rw [hrew, div_pow] at hlt
  have hden_pos : (0 : ℝ) < (2 * ((n : ℝ) - 1)) ^ n := by
    have : (0 : ℝ) < 2 * ((n : ℝ) - 1) := by rw [hn_eq]; linarith
    exact pow_pos this n
  exact (lt_div_iff₀ hden_pos).1 hlt


/-! ### 5. Theorem 2: Complete disproof for every shift parameter r ≥ 0 -/


lemma two_pow_sub_one_ge (t : ℕ) : (t + 2) * (t + 5) ≤ 2 ^ (t + 4) - 1 := by
  induction t with
  | zero => norm_num
  | succ t ih =>
      have hpos : 1 ≤ 2 ^ (t + 4) := Nat.one_le_pow _ _ (by norm_num)
      have hpow : 2 ^ (t + 1 + 4) = 2 * 2 ^ (t + 4) := by
        rw [show t + 1 + 4 = (t + 4) + 1 by omega, pow_succ']
      have hpoly : (t + 3) * (t + 6) + 1 ≤ 2 * ((t + 2) * (t + 5)) := by
        nlinarith [Nat.zero_le t]
      have hd : (t + 1 + 2) * (t + 1 + 5) = (t + 3) * (t + 6) := by ring
      omega


/-- Complete disproof of the general-`r` star conjecture for every `r ≥ 0`. -/
theorem disproof_general_r (r : ℝ) (hr : 0 ≤ r) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ G : SimpleGraph (Fin n), ∃ (_ : DecidableRel G.Adj),
        G.Connected ∧ IAG (starGraph n) r < IAG G r := by
  let t : ℕ := Nat.ceil r
  let j : ℕ := t + 4
  let k : ℕ := 2 ^ j + 1
  let c : ℝ := ((2 ^ j : ℕ) * (2 ^ j - 1 : ℕ) : ℝ) / (r + 2)
  let M : ℕ := Nat.floor c
  have hrt : r ≤ (t : ℝ) := Nat.le_ceil r
  have hr2_pos : (0 : ℝ) < r + 2 := by linarith
  have ht2_pos : (0 : ℝ) < (t : ℝ) + 2 := by positivity
  have h2j_ge : 16 ≤ 2 ^ j := by
    have : 4 ≤ j := by omega
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) this
  have hbound_nat : (t + 2) * (j + 1) ≤ 2 ^ j - 1 := by
    have := two_pow_sub_one_ge t
    simpa [j] using this
  have hbound_real : ((t : ℝ) + 2) * ((j : ℝ) + 1) ≤ ((2 ^ j - 1 : ℕ) : ℝ) := by
    exact_mod_cast hbound_nat
  have hc_ge : ((j * 2 ^ j + 2 ^ j : ℕ) : ℝ) ≤ c := by
    dsimp only [c]
    rw [le_div_iff₀ hr2_pos]
    have hle : r + 2 ≤ (t : ℝ) + 2 := by linarith
    have hmul1 : ((j : ℝ) + 1) * (r + 2) ≤ ((2 ^ j - 1 : ℕ) : ℝ) := by
      have hj1 : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
      calc ((j : ℝ) + 1) * (r + 2) ≤ ((j : ℝ) + 1) * ((t : ℝ) + 2) :=
              mul_le_mul_of_nonneg_left hle hj1
        _ = ((t : ℝ) + 2) * ((j : ℝ) + 1) := by ring
        _ ≤ ((2 ^ j - 1 : ℕ) : ℝ) := hbound_real
    have h2j_nn : (0 : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by positivity
    have hmul2 := mul_le_mul_of_nonneg_left hmul1 h2j_nn
    convert hmul2 using 1 <;> push_cast <;> ring
  have hc_nn : 0 ≤ c := by
    have : (0 : ℝ) ≤ ((j * 2 ^ j + 2 ^ j : ℕ) : ℝ) := by positivity
    linarith
  have hM_ge_nat : j * 2 ^ j + 2 ^ j ≤ M :=
    Nat.le_floor hc_ge
  have hM_gt : j * 2 ^ j < M := by omega
  have hM_ge_k : k ≤ M := by
    have : 4 ≤ j := by omega
    dsimp only [k]
    nlinarith
  have hM_pos : 1 ≤ M := by omega
  refine ⟨M, fun n hn => ?_⟩
  have hkn : k ≤ n := le_trans hM_ge_k hn
  have hk2 : 2 ≤ k := by omega
  refine ⟨pineapple n k, instDecidableRelPineapple n k, pineapple_connected n k (by omega), ?_⟩
  apply star_lt_pineapple_of_ineq n k hk2 hkn r hr
  have h1r_pos : (0 : ℝ) < 1 + r := by linarith
  have hfrac_le : ((k : ℝ) - 1 + r) / (1 + r) ≤ (k : ℝ) - 1 := by
    rw [div_le_iff₀ h1r_pos]
    have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    nlinarith
  have hk1_eq : k - 1 = 2 ^ j := by omega
  have hk1_real : (k : ℝ) - 1 = (2 : ℝ) ^ j := by
    dsimp only [k]
    push_cast
    ring
  have hpow_le1 :
      (((k : ℝ) - 1 + r) / (1 + r)) ^ (k - 1) ≤ (2 : ℝ) ^ (j * 2 ^ j) := by
    have hnn : 0 ≤ ((k : ℝ) - 1 + r) / (1 + r) := by
      apply div_nonneg
      · have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        linarith
      · linarith
    calc
      (((k : ℝ) - 1 + r) / (1 + r)) ^ (k - 1)
          ≤ ((k : ℝ) - 1) ^ (k - 1) := pow_le_pow_left₀ hnn hfrac_le (k - 1)
      _ = ((2 : ℝ) ^ j) ^ (2 ^ j) := by rw [hk1_real, hk1_eq]
      _ = (2 : ℝ) ^ (j * 2 ^ j) := by rw [← pow_mul]
  have htwo_lt : (2 : ℝ) ^ (j * 2 ^ j) < (2 : ℝ) ^ M :=
    pow_lt_pow_right₀ (by norm_num) hM_gt
  have hM_real_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have htwo_eq : (2 : ℝ) ^ M = (1 + (M : ℝ) / (M : ℝ)) ^ M := by
    rw [div_self hM_real_pos.ne']
    norm_num
  have hmono : (1 + (M : ℝ) / (M : ℝ)) ^ M ≤ (1 + (M : ℝ) / (n : ℝ)) ^ n :=
    one_add_div_pow_le_of_le hM_real_pos hM_pos hn
  have hMc : (M : ℝ) ≤ c := Nat.floor_le hc_nn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hcn : (1 + (M : ℝ) / (n : ℝ)) ^ n ≤ (1 + c / (n : ℝ)) ^ n := by
    apply pow_le_pow_left₀ (by positivity)
    have := div_le_div_of_nonneg_right hMc hn_pos.le
    linarith
  have hden_pos : (0 : ℝ) < (r + 2) * (n : ℝ) - 2 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
    nlinarith
  have hnum_pos : (0 : ℝ) < ((k : ℝ) - 1) * ((k : ℝ) - 2) := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 3 ≤ k by omega)
    nlinarith
  have hc_eq : c / (n : ℝ) = (((k : ℝ) - 1) * ((k : ℝ) - 2)) / ((r + 2) * (n : ℝ)) := by
    dsimp only [c]
    have hcast1 : ((2 ^ j : ℕ) : ℝ) = (k : ℝ) - 1 := by
      dsimp only [k]; push_cast; ring
    have hcast2 : ((2 ^ j - 1 : ℕ) : ℝ) = (k : ℝ) - 2 := by
      have h1 : 1 ≤ 2 ^ j := by omega
      rw [Nat.cast_sub h1, Nat.cast_one]
      dsimp only [k]; push_cast; ring
    rw [hcast1, hcast2, div_div]
  have hstrict_base :
      1 + c / (n : ℝ) < 1 + (((k : ℝ) - 1) * ((k : ℝ) - 2)) / ((r + 2) * (n : ℝ) - 2) := by
    rw [hc_eq]
    have hlt_den : (r + 2) * (n : ℝ) - 2 < (r + 2) * (n : ℝ) := by linarith
    have := div_lt_div_of_pos_left hnum_pos hden_pos hlt_den
    linarith
  have hstrict_pow :
      (1 + c / (n : ℝ)) ^ n <
        (1 + (((k : ℝ) - 1) * ((k : ℝ) - 2)) / ((r + 2) * (n : ℝ) - 2)) ^ n := by
    exact pow_lt_pow_left₀ hstrict_base (by positivity) (by omega)
  have hfinal_div :
      (((k : ℝ) - 1 + r) / (1 + r)) ^ (k - 1) <
        (((r + 2) * (n : ℝ) + (k : ℝ) ^ 2 - 3 * (k : ℝ)) / ((r + 2) * (n : ℝ) - 2)) ^ n := by
    have hrew :
        1 + (((k : ℝ) - 1) * ((k : ℝ) - 2)) / ((r + 2) * (n : ℝ) - 2) =
          ((r + 2) * (n : ℝ) + (k : ℝ) ^ 2 - 3 * (k : ℝ)) / ((r + 2) * (n : ℝ) - 2) := by
      field_simp
      ring
    rw [← hrew]
    linarith
  rw [div_pow, div_pow] at hfinal_div
  have h1r_pow_pos : (0 : ℝ) < (1 + r) ^ (k - 1) := pow_pos h1r_pos (k - 1)
  have hden_pow_pos : (0 : ℝ) < ((r + 2) * (n : ℝ) - 2) ^ n := pow_pos hden_pos n
  have hfinal' := (div_lt_div_iff₀ h1r_pow_pos hden_pow_pos).1 hfinal_div
  nlinarith [hfinal']


/-! ### 6. Theorem 3: Super-exponential residual separation -/


/-- Super-exponential separation between `P(n, ⌊n/2⌋)` and `S_n` for all `r ≥ 0` and `n ≥ 12`. -/
theorem superexponential_residual_separation (r : ℝ) (hr : 0 ≤ r) (n : ℕ) (hn : 12 ≤ n) :
    (1 - IAG (pineapple n (n / 2)) r) / (1 - IAG (starGraph n) r) <
      (12 * (r + 2) / Real.sqrt (n : ℝ)) ^ n := by
  let k : ℕ := n / 2
  have hk6 : 6 ≤ k := by omega
  have hk2 : 2 ≤ k := by omega
  have hkn : k ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  rw [pineapple_IAG n k hk2 hkn r, star_IAG n hn2 r]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hnr_pos : (0 : ℝ) < (n : ℝ) - 1 + r := by
    have : (12 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have h1r_pos : (0 : ℝ) < 1 + r := by linarith
  have hdenS_pos : (0 : ℝ) < (r + 2) * (n : ℝ) - 2 := by
    have : (12 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hkk3_gt : (n : ℝ) ^ 2 / 12 < (k : ℝ) * ((k : ℝ) - 3) := by
    have h2k_ge : (n : ℝ) - 1 ≤ 2 * (k : ℝ) := by
      have : n - 1 ≤ 2 * k := by omega
      have hcast : ((n - 1 : ℕ) : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by exact_mod_cast this
      rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at hcast
      exact hcast
    have hn12 : (12 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hprod : ((n : ℝ) - 1) * ((n : ℝ) - 7) ≤ (2 * (k : ℝ)) * (2 * (k : ℝ) - 6) := by
      nlinarith
    nlinarith
  have hdenP_gt : (n : ℝ) ^ 2 / 12 < (r + 2) * (n : ℝ) + (k : ℝ) ^ 2 - 3 * (k : ℝ) := by
    have : (0 : ℝ) < (r + 2) * (n : ℝ) := by positivity
    nlinarith
  have hdenP_pos : (0 : ℝ) < (r + 2) * (n : ℝ) + (k : ℝ) ^ 2 - 3 * (k : ℝ) := by
    have : (0 : ℝ) < (n : ℝ) ^ 2 / 12 := by positivity
    linarith
  have hexp : (k - 1) + (n - k) = n - 1 := by omega
  have hsplit : (1 + r) ^ (n - 1) = (1 + r) ^ (k - 1) * (1 + r) ^ (n - k) := by
    rw [← pow_add, hexp]
  have hratio_eq :
      (1 - (1 - ((n : ℝ) ^ n * (((n : ℝ) - 1 + r) * ((k : ℝ) - 1 + r) ^ (k - 1) * (1 + r) ^ (n - k))) /
          ((r + 2) * (n : ℝ) + (k : ℝ) ^ 2 - 3 * (k : ℝ)) ^ n)) /
      (1 - (1 - ((n : ℝ) ^ n * (((n : ℝ) - 1 + r) * (1 + r) ^ (n - 1))) /
          ((r + 2) * (n : ℝ) - 2) ^ n)) =
      (((k : ℝ) - 1 + r) / (1 + r)) ^ (k - 1) *
        (((r + 2) * (n : ℝ) - 2) / ((r + 2) * (n : ℝ) + (k : ℝ) ^ 2 - 3 * (k : ℝ))) ^ n := by
    rw [sub_sub_cancel, sub_sub_cancel, hsplit, div_pow, div_pow]
    have hA : (n : ℝ) ^ n ≠ 0 := by positivity
    have hB : (n : ℝ) - 1 + r ≠ 0 := hnr_pos.ne'
    have hC : (1 + r) ^ (k - 1) ≠ 0 := (pow_pos h1r_pos (k - 1)).ne'
    have hD : (1 + r) ^ (n - k) ≠ 0 := (pow_pos h1r_pos (n - k)).ne'
    have hE : ((r + 2) * (n : ℝ) - 2) ^ n ≠ 0 := (pow_pos hdenS_pos n).ne'
    have hF : ((r + 2) * (n : ℝ) + (k : ℝ) ^ 2 - 3 * (k : ℝ)) ^ n ≠ 0 := (pow_pos hdenP_pos n).ne'
    field_simp
  rw [hratio_eq]
  have hbase_lt :
      ((r + 2) * (n : ℝ) - 2) / ((r + 2) * (n : ℝ) + (k : ℝ) ^ 2 - 3 * (k : ℝ)) <
        12 * (r + 2) / (n : ℝ) := by
    rw [div_lt_div_iff₀ hdenP_pos hn_pos]
    have h1 : ((r + 2) * (n : ℝ) - 2) * (n : ℝ) < (r + 2) * (n : ℝ) ^ 2 := by nlinarith
    have h2 : (r + 2) * (n : ℝ) ^ 2 < 12 * (r + 2) * ((r + 2) * (n : ℝ) + (k : ℝ) ^ 2 - 3 * (k : ℝ)) := by
      have : (0 : ℝ) < r + 2 := by linarith
      nlinarith
    linarith
  have hpow_lt :
      (((r + 2) * (n : ℝ) - 2) / ((r + 2) * (n : ℝ) + (k : ℝ) ^ 2 - 3 * (k : ℝ))) ^ n <
        (12 * (r + 2) / (n : ℝ)) ^ n :=
    pow_lt_pow_left₀ hbase_lt (by positivity) (by omega)
  have hfrac_le : ((k : ℝ) - 1 + r) / (1 + r) ≤ (n : ℝ) := by
    rw [div_le_iff₀ h1r_pos]
    have hkn_real : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hnr : 0 ≤ ((n : ℝ) - 1) * r := mul_nonneg (sub_nonneg.mpr hn1) hr
    nlinarith [hnr, hkn_real]
  have h2k_le : 2 * (k - 1) ≤ n := by omega
  have hfrac_nonneg : 0 ≤ ((k : ℝ) - 1 + r) / (1 + r) := by
    apply div_nonneg
    · have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      linarith
    · linarith
  have hsq_le :
      ((((k : ℝ) - 1 + r) / (1 + r)) ^ (k - 1)) ^ 2 ≤ (n : ℝ) ^ n := by
    rw [← pow_mul, mul_comm (k - 1) 2]
    have hnn : 0 ≤ ((k : ℝ) - 1 + r) / (1 + r) := hfrac_nonneg
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    calc
      (((k : ℝ) - 1 + r) / (1 + r)) ^ (2 * (k - 1))
          ≤ (n : ℝ) ^ (2 * (k - 1)) := pow_le_pow_left₀ hnn hfrac_le _
      _ ≤ (n : ℝ) ^ n := pow_le_pow_right₀ hn1 h2k_le
  have hsqrt_le :
      (((k : ℝ) - 1 + r) / (1 + r)) ^ (k - 1) ≤ (Real.sqrt (n : ℝ)) ^ n := by
    have hLHS_nn : 0 ≤ (((k : ℝ) - 1 + r) / (1 + r)) ^ (k - 1) := by
      exact pow_nonneg hfrac_nonneg (k - 1)
    have hRHS_nn : 0 ≤ (Real.sqrt (n : ℝ)) ^ n := by positivity
    have hRHS_sq : ((Real.sqrt (n : ℝ)) ^ n) ^ 2 = (n : ℝ) ^ n := by
      rw [← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt hn_pos.le]
    nlinarith [hsq_le, hRHS_sq]
  have hLHS_pos : 0 < (((k : ℝ) - 1 + r) / (1 + r)) ^ (k - 1) := by
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    apply pow_pos
    apply div_pos <;> linarith
  have hRHS_base_pos : 0 < (12 * (r + 2) / (n : ℝ)) ^ n := by positivity
  calc
    (((k : ℝ) - 1 + r) / (1 + r)) ^ (k - 1) *
        (((r + 2) * (n : ℝ) - 2) / ((r + 2) * (n : ℝ) + (k : ℝ) ^ 2 - 3 * (k : ℝ))) ^ n
        < (((k : ℝ) - 1 + r) / (1 + r)) ^ (k - 1) * (12 * (r + 2) / (n : ℝ)) ^ n :=
          mul_lt_mul_of_pos_left hpow_lt hLHS_pos
    _ ≤ (Real.sqrt (n : ℝ)) ^ n * (12 * (r + 2) / (n : ℝ)) ^ n :=
          mul_le_mul_of_nonneg_right hsqrt_le hRHS_base_pos.le
    _ = (12 * (r + 2) / Real.sqrt (n : ℝ)) ^ n := by
          rw [← mul_pow]
          congr 1
          have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
            Real.mul_self_sqrt hn_pos.le
          have hsne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn_pos).ne'
          field_simp [hsne]
          linarith


end IAGIrregularityDisproof


#print axioms IAGIrregularityDisproof.disproof_conjecture1_n15
#print axioms IAGIrregularityDisproof.disproof_conjecture1_n15_sparse
#print axioms IAGIrregularityDisproof.disproof_conjecture1_all_ge_15
#print axioms IAGIrregularityDisproof.disproof_general_r
#print axioms IAGIrregularityDisproof.superexponential_residual_separation
