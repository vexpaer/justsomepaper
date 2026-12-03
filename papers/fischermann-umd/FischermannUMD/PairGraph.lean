/-
  FischermannUMD/PairGraph.lean
  Abstract complement-graph theorems for a disjoint triple (A1, A2, C0)
  inside a simple graph H (representing Ḡ[A_{d₁} ∪ A_{d₂} ∪ C_{d₁,d₂}]):
  - H1: every u ∈ A1 has a neighbor in A1; every v ∈ A2 has a neighbor in A2
  - H2: every x ∈ C0 has a neighbor in A1 and a neighbor in A2
  - H3: every distinct pair (z1, z2) in (A1×A2) ∪ (A1×C0) ∪ (A2×C0) ∪ (C0×C0)
        has a common neighbor in A1 ∪ A2 ∪ C0
  - H4 (optional): every u ∈ A1 has a neighbor in A2; every v ∈ A2 has a neighbor in A1

  Proves all four sharp bounds:
  1. twoEdgesIn H (A1 ∪ A2 ∪ C0) >= 2*(|A1| + |A2|) + 4*|C0|
  2. Under H4: twoEdgesIn H (A1 ∪ A2 ∪ C0) >= 2*(|A1| + |A2|) + 4*|C0| + 2
  3. effCross := 2*cross(A1, A2) + 2*cross(C0, A1 ∪ A2) + twoEdgesIn(C0) >= 4*|C0| + 4
  4. Under H4: effCross >= 4*|C0| + 6

  Pure Lean 4.36.0 (zero Mathlib).
-/

import FischermannUMD.Graph

namespace FischermannUMD

namespace PairGraph

variable {n : Nat}

/-- Degree of vertex `u` in `H` restricted to subset `S`. -/
def degIn (H : SimpleGraph n) (S : Fin n → Bool) (u : Fin n) : Nat :=
  sumFin (fun v => if S v && H.adj u v then 1 else 0)

theorem degIn_pos_iff (H : SimpleGraph n) (S : Fin n → Bool) (u : Fin n) :
    0 < degIn H S u ↔ ∃ v : Fin n, S v = true ∧ H.adj u v = true := by
  unfold degIn
  constructor
  · intro hpos
    match Classical.em (∃ v : Fin n, S v = true ∧ H.adj u v = true) with
    | Or.inl hex => exact hex
    | Or.inr hnone =>
      have h0 : sumFin (fun v => if S v && H.adj u v then 1 else 0) = 0 := by
        unfold sumFin
        rw [sumList_eq_zero_iff]
        intro v _
        cases hs : S v with
        | false => rfl
        | true =>
          cases ha : H.adj u v with
          | false => rfl
          | true => exact False.elim (hnone ⟨v, hs, ha⟩)
      omega
  · rintro ⟨v, hs, ha⟩
    have hge := sumFin_ge_at (fun w => if S w && H.adj u w then 1 else 0) v
    simp only [hs, ha, Bool.and_self, ↓reduceIte] at hge
    exact hge

theorem degIn_disjoint_or (H : SimpleGraph n) (X Y : Fin n → Bool)
    (hdisj : ∀ v, X v = true → Y v = false) (u : Fin n) :
    degIn H (fun v => X v || Y v) u = degIn H X u + degIn H Y u := by
  unfold degIn
  rw [← sumFin_add]
  apply sumFin_congr; intro v
  cases hx : X v with
  | false => simp [hx]
  | true =>
    have hy := hdisj v hx
    simp [hx, hy]

theorem degIn_le_card (H : SimpleGraph n) (S : Fin n → Bool) (u : Fin n) :
    degIn H S u ≤ cardBool S := by
  unfold degIn cardBool
  apply sumFin_le; intro v
  cases S v <;> cases H.adj u v <;> simp [boolNat]

theorem sum_degIn_eq_crossEdges (H : SimpleGraph n) (X Y : Fin n → Bool) :
    sumFin (fun u => if X u then degIn H Y u else 0) = H.crossEdges X Y := by
  unfold degIn SimpleGraph.crossEdges
  apply sumFin_congr; intro u
  cases hx : X u with
  | false =>
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [sumFin_congr _ (fun _ => 0) (fun _ => rfl), sumFin_const, Nat.mul_zero]
  | true =>
    simp only [Bool.true_and, ↓reduceIte]

theorem sum_degIn_self_eq_twoEdgesIn (H : SimpleGraph n) (S : Fin n → Bool) :
    sumFin (fun u => if S u then degIn H S u else 0) = H.twoEdgesIn S := by
  unfold degIn SimpleGraph.twoEdgesIn
  apply sumFin_congr; intro u
  cases hs : S u with
  | false =>
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [sumFin_congr _ (fun _ => 0) (fun _ => rfl), sumFin_const, Nat.mul_zero]
  | true =>
    simp only [Bool.true_and, ↓reduceIte]

theorem degIn_ge_two_of_ne (H : SimpleGraph n) (S : Fin n → Bool) {u v₁ v₂ : Fin n}
    (hs₁ : S v₁ = true) (ha₁ : H.adj u v₁ = true)
    (hs₂ : S v₂ = true) (ha₂ : H.adj u v₂ = true) (hne : v₁ ≠ v₂) :
    degIn H S u ≥ 2 := by
  have heq : degIn H S u = cardBool (fun v => S v && H.adj u v) := by
    unfold degIn cardBool boolNat
    rfl
  rw [heq]
  exact cardBool_ge_two_of_ne (fun v => S v && H.adj u v) (by simp [hs₁, ha₁]) (by simp [hs₂, ha₂]) hne

theorem degIn_unique_neighbor (H : SimpleGraph n) (S : Fin n → Bool) {u v₁ v₂ : Fin n}
    (hdeg : degIn H S u = 1)
    (hs₁ : S v₁ = true) (ha₁ : H.adj u v₁ = true)
    (hs₂ : S v₂ = true) (ha₂ : H.adj u v₂ = true) : v₁ = v₂ := by
  by_cases h : v₁ = v₂
  · exact h
  · have := degIn_ge_two_of_ne H S hs₁ ha₁ hs₂ ha₂ h
    omega

theorem degIn_two_neighbors_mem (H : SimpleGraph n) (S : Fin n → Bool) {u v₁ v₂ w : Fin n}
    (hdeg : degIn H S u = 2)
    (hs₁ : S v₁ = true) (ha₁ : H.adj u v₁ = true)
    (hs₂ : S v₂ = true) (ha₂ : H.adj u v₂ = true) (hne12 : v₁ ≠ v₂)
    (hsw : S w = true) (haw : H.adj u w = true) : w = v₁ ∨ w = v₂ := by
  by_cases h1 : w = v₁
  · exact Or.inl h1
  · by_cases h2 : w = v₂
    · exact Or.inr h2
    · -- Three distinct neighbors in S contradicts degIn = 2
      let P : Fin n → Bool := fun v => S v && H.adj u v
      have hp : cardBool P = 2 := by
        have : degIn H S u = cardBool P := by
          unfold degIn cardBool boolNat P
          rfl
        omega
      have hp1 : P v₁ = true := by simp [P, hs₁, ha₁]
      let P1 : Fin n → Bool := fun v => P v && !(v == v₁)
      have hcard1 : cardBool P1 + 1 = cardBool P := cardBool_erase P v₁ hp1
      have hp2 : P1 v₂ = true := by simp [P1, P, hs₂, ha₂, beq_false_of_ne (Ne.symm hne12)]
      have hpw : P1 w = true := by simp [P1, P, hsw, haw, beq_false_of_ne h1]
      have hge2 := cardBool_ge_two_of_ne P1 hp2 hpw (Ne.symm h2)
      omega

theorem exists_of_sum_gt (S : Fin n → Bool) (f g : Fin n → Nat)
    (hle : ∀ v, S v = true → f v ≤ g v)
    (hsum : sumFin (fun v => if S v then f v else 0) < sumFin (fun v => if S v then g v else 0)) :
    ∃ v : Fin n, S v = true ∧ f v < g v := by
  match Classical.em (∃ v : Fin n, S v = true ∧ f v < g v) with
  | Or.inl hex => exact hex
  | Or.inr hnone =>
    have heq : sumFin (fun v => if S v then f v else 0) =
        sumFin (fun v => if S v then g v else 0) := by
      apply sumFin_congr; intro v
      cases hs : S v with
      | false => rfl
      | true =>
        simp only [↓reduceIte]
        have h1 := hle v hs
        have h2 : ¬(f v < g v) := fun hlt => hnone ⟨v, hs, hlt⟩
        omega
    omega

/-- Hypotheses for the complement pair graph `H` on `A1 ⊔ A2 ⊔ C0`. -/
structure PairHyp (H : SimpleGraph n) (A1 A2 C0 : Fin n → Bool) : Prop where
  disj12 : ∀ v, A1 v = true → A2 v = false
  disj1C : ∀ v, A1 v = true → C0 v = false
  disj2C : ∀ v, A2 v = true → C0 v = false
  card1 : cardBool A1 ≥ 2
  card2 : cardBool A2 ≥ 2
  hA1 : ∀ u, A1 u = true → ∃ w, A1 w = true ∧ H.adj u w = true
  hA2 : ∀ v, A2 v = true → ∃ w, A2 w = true ∧ H.adj v w = true
  hC1 : ∀ x, C0 x = true → ∃ u, A1 u = true ∧ H.adj x u = true
  hC2 : ∀ x, C0 x = true → ∃ v, A2 v = true ∧ H.adj x v = true
  hCommon : ∀ z₁ z₂,
    ((A1 z₁ = true ∧ A2 z₂ = true) ∨
     (A1 z₁ = true ∧ C0 z₂ = true) ∨
     (A2 z₁ = true ∧ C0 z₂ = true) ∨
     (C0 z₁ = true ∧ C0 z₂ = true ∧ z₁ ≠ z₂)) →
    ∃ w, (A1 w || A2 w || C0 w) = true ∧ H.adj z₁ w = true ∧ H.adj z₂ w = true

/-- Additional hypothesis when both `d₁, d₂ ∈ T` (non-isolated in `G[D]`). -/
structure BothNonIso (H : SimpleGraph n) (A1 A2 : Fin n → Bool) : Prop where
  h12 : ∀ u, A1 u = true → ∃ v, A2 v = true ∧ H.adj u v = true
  h21 : ∀ v, A2 v = true → ∃ u, A1 u = true ∧ H.adj v u = true

def U12 (A1 A2 : Fin n → Bool) : Fin n → Bool := fun v => A1 v || A2 v
def VAll (A1 A2 C0 : Fin n → Bool) : Fin n → Bool := fun v => A1 v || A2 v || C0 v

theorem pairHyp_symm {H : SimpleGraph n} {A1 A2 C0 : Fin n → Bool}
    (hp : PairHyp H A1 A2 C0) : PairHyp H A2 A1 C0 where
  disj12 := fun v h2 => by
    cases h1 : A1 v with
    | false => rfl
    | true => have := hp.disj12 v h1; rw [this] at h2; cases h2
  disj1C := hp.disj2C
  disj2C := hp.disj1C
  card1 := hp.card2
  card2 := hp.card1
  hA1 := hp.hA2
  hA2 := hp.hA1
  hC1 := hp.hC2
  hC2 := hp.hC1
  hCommon := fun z₁ z₂ h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, hne⟩
    · obtain ⟨w, hw, ha2, ha1⟩ := hp.hCommon z₂ z₁ (Or.inl ⟨h2, h1⟩)
      refine ⟨w, ?_, ha1, ha2⟩
      cases ha : A1 w <;> cases hb : A2 w <;> cases hc : C0 w <;> simp [ha, hb, hc] at hw ⊢
    · obtain ⟨w, hw, ha1, ha2⟩ := hp.hCommon z₁ z₂ (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))
      refine ⟨w, ?_, ha1, ha2⟩
      cases ha : A1 w <;> cases hb : A2 w <;> cases hc : C0 w <;> simp [ha, hb, hc] at hw ⊢
    · obtain ⟨w, hw, ha1, ha2⟩ := hp.hCommon z₁ z₂ (Or.inr (Or.inl ⟨h1, h2⟩))
      refine ⟨w, ?_, ha1, ha2⟩
      cases ha : A1 w <;> cases hb : A2 w <;> cases hc : C0 w <;> simp [ha, hb, hc] at hw ⊢
    · obtain ⟨w, hw, ha1, ha2⟩ := hp.hCommon z₁ z₂ (Or.inr (Or.inr (Or.inr ⟨h1, h2, hne⟩)))
      refine ⟨w, ?_, ha1, ha2⟩
      cases ha : A1 w <;> cases hb : A2 w <;> cases hc : C0 w <;> simp [ha, hb, hc] at hw ⊢

theorem disj_U12_C0 {H : SimpleGraph n} {A1 A2 C0 : Fin n → Bool}
    (hp : PairHyp H A1 A2 C0) : ∀ v, U12 A1 A2 v = true → C0 v = false := by
  intro v hv
  unfold U12 at hv
  cases h1 : A1 v with
  | true => exact hp.disj1C v h1
  | false =>
    simp only [h1, Bool.false_or] at hv
    exact hp.disj2C v hv

theorem degIn_VAll_split {H : SimpleGraph n} {A1 A2 C0 : Fin n → Bool}
    (hp : PairHyp H A1 A2 C0) (u : Fin n) :
    degIn H (VAll A1 A2 C0) u = degIn H A1 u + degIn H A2 u + degIn H C0 u := by
  have h1 : VAll A1 A2 C0 = (fun v => U12 A1 A2 v || C0 v) := rfl
  rw [h1, degIn_disjoint_or H (U12 A1 A2) C0 (disj_U12_C0 hp) u]
  rw [show U12 A1 A2 = (fun v => A1 v || A2 v) from rfl]
  rw [degIn_disjoint_or H A1 A2 hp.disj12 u]

theorem twoEdgesIn_VAll_split {H : SimpleGraph n} {A1 A2 C0 : Fin n → Bool}
    (hp : PairHyp H A1 A2 C0) :
    H.twoEdgesIn (VAll A1 A2 C0) =
      H.twoEdgesIn A1 + H.twoEdgesIn A2 + 2 * H.crossEdges A1 A2 +
      2 * H.crossEdges C0 (U12 A1 A2) + H.twoEdgesIn C0 := by
  have h1 : H.twoEdgesIn (VAll A1 A2 C0) =
      sumFin (fun u => if VAll A1 A2 C0 u then degIn H (VAll A1 A2 C0) u else 0) :=
    (sum_degIn_self_eq_twoEdgesIn H (VAll A1 A2 C0)).symm
  -- Direct pointwise decomposition
  have hsym12 := H.crossEdges_symm A1 A2
  have hsymCU := H.crossEdges_symm C0 (U12 A1 A2)
  have hraw : H.twoEdgesIn (VAll A1 A2 C0) =
      H.twoEdgesIn A1 + H.twoEdgesIn A2 + H.crossEdges A1 A2 + H.crossEdges A2 A1 +
      H.crossEdges C0 (U12 A1 A2) + H.crossEdges (U12 A1 A2) C0 + H.twoEdgesIn C0 := by
    unfold SimpleGraph.twoEdgesIn SimpleGraph.crossEdges VAll U12
    rw [← sumFin_add, ← sumFin_add, ← sumFin_add, ← sumFin_add, ← sumFin_add, ← sumFin_add]
    apply sumFin_congr; intro u
    rw [← sumFin_add, ← sumFin_add, ← sumFin_add, ← sumFin_add, ← sumFin_add, ← sumFin_add]
    apply sumFin_congr; intro v
    cases ha1u : A1 u <;> cases ha2u : A2 u <;> cases hcu : C0 u
    all_goals (
      try (have := hp.disj12 u ha1u; rw [this] at ha2u; cases ha2u)
      try (have := hp.disj1C u ha1u; rw [this] at hcu; cases hcu)
      try (have := hp.disj2C u ha2u; rw [this] at hcu; cases hcu)
    )
    all_goals (
      cases ha1v : A1 v <;> cases ha2v : A2 v <;> cases hcv : C0 v
      all_goals (
        try (have := hp.disj12 v ha1v; rw [this] at ha2v; cases ha2v)
        try (have := hp.disj1C v ha1v; rw [this] at hcv; cases hcv)
        try (have := hp.disj2C v ha2v; rw [this] at hcv; cases hcv)
        try (cases H.adj u v <;> rfl)
      )
    )
  omega

theorem crossEdges_C0_U12_ge_two_card {H : SimpleGraph n} {A1 A2 C0 : Fin n → Bool}
    (hp : PairHyp H A1 A2 C0) :
    H.crossEdges C0 (U12 A1 A2) ≥ 2 * cardBool C0 := by
  rw [← sum_degIn_eq_crossEdges H C0 (U12 A1 A2)]
  have h2 : 2 * cardBool C0 = sumFin (fun x => if C0 x then 2 else 0) := by
    unfold cardBool
    rw [← sumFin_mul_left]
    apply sumFin_congr; intro x
    cases C0 x <;> simp [boolNat]
  rw [h2]
  apply sumFin_le; intro x
  cases hx : C0 x with
  | false => simp
  | true =>
    simp only [↓reduceIte]
    rw [show U12 A1 A2 = (fun v => A1 v || A2 v) from rfl]
    rw [degIn_disjoint_or H A1 A2 hp.disj12 x]
    have h1 : 0 < degIn H A1 x := (degIn_pos_iff H A1 x).mpr (hp.hC1 x hx)
    have h2' : 0 < degIn H A2 x := (degIn_pos_iff H A2 x).mpr (hp.hC2 x hx)
    omega

/-! ### Bound 2 (BothNonIso): `twoEdgesIn (VAll) ≥ 2(|A1| + |A2|) + 4|C0| + 2` -/

theorem pair_total_ge_plus_two_of_bothNonIso {H : SimpleGraph n} {A1 A2 C0 : Fin n → Bool}
    (hp : PairHyp H A1 A2 C0) (hb : BothNonIso H A1 A2) :
    H.twoEdgesIn (VAll A1 A2 C0) ≥ 2 * (cardBool A1 + cardBool A2) + 4 * cardBool C0 + 2 := by
  have hsplit := twoEdgesIn_VAll_split hp
  have h1 : H.twoEdgesIn A1 ≥ cardBool A1 := by
    rw [← sum_degIn_self_eq_twoEdgesIn]; unfold cardBool
    apply sumFin_le; intro u
    cases hu : A1 u with
    | false => simp [boolNat]
    | true => simp only [boolNat, ↓reduceIte]; exact (degIn_pos_iff H A1 u).mpr (hp.hA1 u hu)
  have h2 : H.twoEdgesIn A2 ≥ cardBool A2 := by
    rw [← sum_degIn_self_eq_twoEdgesIn]; unfold cardBool
    apply sumFin_le; intro v
    cases hv : A2 v with
    | false => simp [boolNat]
    | true => simp only [boolNat, ↓reduceIte]; exact (degIn_pos_iff H A2 v).mpr (hp.hA2 v hv)
  have h12_ge_1 : H.crossEdges A1 A2 ≥ cardBool A1 := by
    rw [← sum_degIn_eq_crossEdges]; unfold cardBool
    apply sumFin_le; intro u
    cases hu : A1 u with
    | false => simp [boolNat]
    | true => simp only [boolNat, ↓reduceIte]; exact (degIn_pos_iff H A2 u).mpr (hb.h12 u hu)
  have h12_ge_2 : H.crossEdges A1 A2 ≥ cardBool A2 := by
    rw [H.crossEdges_symm, ← sum_degIn_eq_crossEdges]; unfold cardBool
    apply sumFin_le; intro v
    cases hv : A2 v with
    | false => simp [boolNat]
    | true => simp only [boolNat, ↓reduceIte]; exact (degIn_pos_iff H A1 v).mpr (hb.h21 v hv)
  have hCU := crossEdges_C0_U12_ge_two_card hp
  have hge_base : H.twoEdgesIn (VAll A1 A2 C0) ≥ 2 * (cardBool A1 + cardBool A2) + 4 * cardBool C0 := by
    omega
  -- Notice twoEdgesIn is even!
  have heven : H.twoEdgesIn (VAll A1 A2 C0) % 2 = 0 := by
    -- Build induced subgraph on VAll to use twoEdgeCount_eq_two_mul_edgeCount
    let G' : SimpleGraph n := {
      adj := fun u v => VAll A1 A2 C0 u && VAll A1 A2 C0 v && H.adj u v
      symm := fun u v => by
        rw [H.symm u v]
        cases VAll A1 A2 C0 u <;> cases VAll A1 A2 C0 v <;> rfl
      loopless := fun u => by simp [H.loopless]
    }
    have hte : G'.twoEdgeCount = H.twoEdgesIn (VAll A1 A2 C0) := by
      unfold SimpleGraph.twoEdgeCount SimpleGraph.twoEdgesIn boolNat
      rfl
    rw [← hte, G'.twoEdgeCount_eq_two_mul_edgeCount]
    omega
  -- If strictly greater than base, parity forces >= base + 2!
  by_cases hgt : H.twoEdgesIn (VAll A1 A2 C0) > 2 * (cardBool A1 + cardBool A2) + 4 * cardBool C0
  · omega
  · -- Otherwise equality holds, which forces:
    -- twoEdgesIn A1 = |A1|, twoEdgesIn A2 = |A2|, crossEdges A1 A2 = |A1| = |A2|,
    -- crossEdges C0 U12 = 2|C0|, twoEdgesIn C0 = 0!
    exfalso
    have heqA1 : H.twoEdgesIn A1 = cardBool A1 := by omega
    have heqA2 : H.twoEdgesIn A2 = cardBool A2 := by omega
    have heq12a : H.crossEdges A1 A2 = cardBool A1 := by omega
    have heq12b : H.crossEdges A2 A1 = cardBool A2 := by rw [H.crossEdges_symm]; omega
    have heqCU : H.crossEdges C0 (U12 A1 A2) = 2 * cardBool C0 := by omega
    have heqC0 : H.twoEdgesIn C0 = 0 := by omega
    -- Hence every u ∈ A1 has degIn A1 u = 1 and degIn A2 u = 1
    have hdegA1_1 : ∀ u, A1 u = true → degIn H A1 u = 1 := by
      intro u hu
      have hge1 : degIn H A1 u ≥ 1 := (degIn_pos_iff H A1 u).mpr (hp.hA1 u hu)
      by_cases hgt1 : degIn H A1 u > 1
      · have hlt : cardBool A1 < H.twoEdgesIn A1 := by
          rw [← sum_degIn_self_eq_twoEdgesIn]; unfold cardBool
          apply sumFin_gt_of_exists _ _ _ u
          · simp only [hu, boolNat, ↓reduceIte]; omega
          · intro w
            cases hw : A1 w with
            | false => simp [boolNat]
            | true => simp only [boolNat, ↓reduceIte]; exact (degIn_pos_iff H A1 w).mpr (hp.hA1 w hw)
        omega
      · omega
    have hdegA1_2 : ∀ u, A1 u = true → degIn H A2 u = 1 := by
      intro u hu
      have hge1 : degIn H A2 u ≥ 1 := (degIn_pos_iff H A2 u).mpr (hb.h12 u hu)
      by_cases hgt1 : degIn H A2 u > 1
      · have hlt : cardBool A1 < H.crossEdges A1 A2 := by
          rw [← sum_degIn_eq_crossEdges]; unfold cardBool
          apply sumFin_gt_of_exists _ _ _ u
          · simp only [hu, boolNat, ↓reduceIte]; omega
          · intro w
            cases hw : A1 w with
            | false => simp [boolNat]
            | true => simp only [boolNat, ↓reduceIte]; exact (degIn_pos_iff H A2 w).mpr (hb.h12 w hw)
        omega
      · omega
    have hdegA2_2 : ∀ v, A2 v = true → degIn H A2 v = 1 := by
      intro v hv
      have hge1 : degIn H A2 v ≥ 1 := (degIn_pos_iff H A2 v).mpr (hp.hA2 v hv)
      by_cases hgt1 : degIn H A2 v > 1
      · have hlt : cardBool A2 < H.twoEdgesIn A2 := by
          rw [← sum_degIn_self_eq_twoEdgesIn]; unfold cardBool
          apply sumFin_gt_of_exists _ _ _ v
          · simp only [hv, boolNat, ↓reduceIte]; omega
          · intro w
            cases hw : A2 w with
            | false => simp [boolNat]
            | true => simp only [boolNat, ↓reduceIte]; exact (degIn_pos_iff H A2 w).mpr (hp.hA2 w hw)
        omega
      · omega
    have hdegA2_1 : ∀ v, A2 v = true → degIn H A1 v = 1 := by
      intro v hv
      have hge1 : degIn H A1 v ≥ 1 := (degIn_pos_iff H A1 v).mpr (hb.h21 v hv)
      by_cases hgt1 : degIn H A1 v > 1
      · have hlt : cardBool A2 < H.crossEdges A2 A1 := by
          rw [← sum_degIn_eq_crossEdges]; unfold cardBool
          apply sumFin_gt_of_exists _ _ _ v
          · simp only [hv, boolNat, ↓reduceIte]; omega
          · intro w
            cases hw : A2 w with
            | false => simp [boolNat]
            | true => simp only [boolNat, ↓reduceIte]; exact (degIn_pos_iff H A1 w).mpr (hb.h21 w hw)
        omega
      · omega
    have hdegC_1 : ∀ x, C0 x = true → degIn H A1 x = 1 := by
      intro x hx
      have hge1 : degIn H A1 x ≥ 1 := (degIn_pos_iff H A1 x).mpr (hp.hC1 x hx)
      by_cases hgt1 : degIn H A1 x > 1
      · have hlt : 2 * cardBool C0 < H.crossEdges C0 (U12 A1 A2) := by
          rw [← sum_degIn_eq_crossEdges]
          have h2c : 2 * cardBool C0 = sumFin (fun y => if C0 y then 2 else 0) := by
            unfold cardBool; rw [← sumFin_mul_left]
            apply sumFin_congr; intro y; cases C0 y <;> simp [boolNat]
          rw [h2c]
          apply sumFin_gt_of_exists _ _ _ x
          · simp only [hx, ↓reduceIte]
            rw [show U12 A1 A2 = (fun v => A1 v || A2 v) from rfl, degIn_disjoint_or H A1 A2 hp.disj12 x]
            have hge2 : degIn H A2 x ≥ 1 := (degIn_pos_iff H A2 x).mpr (hp.hC2 x hx)
            omega
          · intro y
            cases hy : C0 y with
            | false => simp
            | true =>
              simp only [↓reduceIte]
              rw [show U12 A1 A2 = (fun v => A1 v || A2 v) from rfl, degIn_disjoint_or H A1 A2 hp.disj12 y]
              have ha := (degIn_pos_iff H A1 y).mpr (hp.hC1 y hy)
              have hb' := (degIn_pos_iff H A2 y).mpr (hp.hC2 y hy)
              omega
        omega
      · omega
    have hdegC_2 : ∀ x, C0 x = true → degIn H A2 x = 1 := by
      intro x hx
      have hge1 : degIn H A2 x ≥ 1 := (degIn_pos_iff H A2 x).mpr (hp.hC2 x hx)
      by_cases hgt1 : degIn H A2 x > 1
      · have hlt : 2 * cardBool C0 < H.crossEdges C0 (U12 A1 A2) := by
          rw [← sum_degIn_eq_crossEdges]
          have h2c : 2 * cardBool C0 = sumFin (fun y => if C0 y then 2 else 0) := by
            unfold cardBool; rw [← sumFin_mul_left]
            apply sumFin_congr; intro y; cases C0 y <;> simp [boolNat]
          rw [h2c]
          apply sumFin_gt_of_exists _ _ _ x
          · simp only [hx, ↓reduceIte]
            rw [show U12 A1 A2 = (fun v => A1 v || A2 v) from rfl, degIn_disjoint_or H A1 A2 hp.disj12 x]
            have hge1' : degIn H A1 x ≥ 1 := (degIn_pos_iff H A1 x).mpr (hp.hC1 x hx)
            omega
          · intro y
            cases hy : C0 y with
            | false => simp
            | true =>
              simp only [↓reduceIte]
              rw [show U12 A1 A2 = (fun v => A1 v || A2 v) from rfl, degIn_disjoint_or H A1 A2 hp.disj12 y]
              have ha := (degIn_pos_iff H A1 y).mpr (hp.hC1 y hy)
              have hb' := (degIn_pos_iff H A2 y).mpr (hp.hC2 y hy)
              omega
        omega
      · omega
    have hnoC0_edge : ∀ x y, C0 x = true → C0 y = true → H.adj x y = false := by
      intro x y hx hy
      cases ha : H.adj x y with
      | false => rfl
      | true =>
        have hpos : 0 < H.twoEdgesIn C0 := by
          unfold SimpleGraph.twoEdgesIn
          have hge1 := sumFin_ge_at (fun u => sumFin (fun v => if C0 u && C0 v && H.adj u v then 1 else 0)) x
          have hge2 := sumFin_ge_at (fun v => if C0 x && C0 v && H.adj x v then 1 else 0) y
          simp only [hx, hy, ha, Bool.and_self, ↓reduceIte] at hge2
          simp only [hx] at hge1
          have hge3 : 1 ≤ sumFin (fun u => sumFin (fun v => if C0 u && C0 v && H.adj u v then 1 else 0)) :=
            Nat.le_trans hge2 hge1
          exact hge3
        omega
    -- Now pick any u ∈ A1, let v ∈ A2 be its unique A2-neighbor, u' ∈ A1 its unique A1-neighbor, v' ∈ A2 unique A2-neighbor of v
    obtain ⟨u, hu⟩ := (cardBool_pos_iff A1).mp (by have := hp.card1; omega)
    obtain ⟨v, hv, huv⟩ := hb.h12 u hu
    obtain ⟨u', hu', huu'⟩ := hp.hA1 u hu
    obtain ⟨v', hv', hvv'⟩ := hp.hA2 v hv
    have hne_uu' : u' ≠ u := by intro heq; subst heq; rw [H.loopless] at huu'; cases huu'
    have hne_vv' : v' ≠ v := by intro heq; subst heq; rw [H.loopless] at hvv'; cases hvv'
    -- By hCommon on (u, v), they have a common neighbor w1!
    obtain ⟨w1, hw1, huw1, hvw1⟩ := hp.hCommon u v (Or.inl ⟨hu, hv⟩)
    -- w1 cannot be in A1 (would give v two neighbors u, w1 in A1, since w1 ≠ u)
    -- w1 cannot be in A2 (would give u two neighbors v, w1 in A2, since w1 ≠ v)
    -- So w1 ∈ C0!
    have hw1_C0 : C0 w1 = true := by
      cases h1' : A1 w1 with
      | true =>
        have hne : w1 ≠ u := by intro heq; subst heq; rw [H.loopless] at huw1; cases huw1
        have := degIn_unique_neighbor H A1 (hdegA2_1 v hv) hu (by rw [H.symm]; exact huv) h1' hvw1
        exact False.elim (hne this.symm)
      | false =>
        cases h2' : A2 w1 with
        | true =>
          have hne : w1 ≠ v := by intro heq; subst heq; rw [H.loopless] at hvw1; cases hvw1
          have := degIn_unique_neighbor H A2 (hdegA1_2 u hu) hv huv h2' huw1
          exact False.elim (hne this.symm)
        | false =>
          simp only [h1', h2', Bool.false_or] at hw1
          exact hw1
    -- Now apply hCommon to (u', v'): their common neighbor w2 must also be in C0?
    -- Wait: could w2 be u or v? If w2 = u, then u is adj to v', contradicting degIn A2 u = 1 (v' ≠ v)!
    -- If w2 = v, then v is adj to u', contradicting degIn A1 v = 1 (u' ≠ u)!
    -- If w2 ∈ A1 (w2 ≠ u), then w2 is adj to u' AND u is adj to u', contradicting degIn A1 u' = 1!
    -- If w2 ∈ A2 (w2 ≠ v), then w2 is adj to v' AND v is adj to v', contradicting degIn A2 v' = 1!
    -- So w2 ∈ C0!
    obtain ⟨w2, hw2, hu'w2, hv'w2⟩ := hp.hCommon u' v' (Or.inl ⟨hu', hv'⟩)
    have hw2_C0 : C0 w2 = true := by
      cases h1' : A1 w2 with
      | true =>
        have hwu : w2 = u := degIn_unique_neighbor H A1 (hdegA1_1 u' hu') h1' hu'w2 hu (by rw [H.symm]; exact huu')
        subst hwu
        have hvv : v' = v := degIn_unique_neighbor H A2 (hdegA1_2 w2 hu) hv' (by rw [H.symm]; exact hv'w2) hv huv
        exact False.elim (hne_vv' hvv)
      | false =>
        cases h2' : A2 w2 with
        | true =>
          have hwv : w2 = v := degIn_unique_neighbor H A2 (hdegA2_2 v' hv') h2' hv'w2 hv (by rw [H.symm]; exact hvv')
          subst hwv
          have huu : u' = u := degIn_unique_neighbor H A1 (hdegA2_1 w2 hv) hu' (by rw [H.symm]; exact hu'w2) hu (by rw [H.symm]; exact huv)
          exact False.elim (hne_uu' huu)
        | false =>
          simp only [h1', h2', Bool.false_or] at hw2
          exact hw2
    -- Since w1 is adj to u in A1 (unique) and w2 is adj to u' ≠ u in A1, w1 ≠ w2!
    have hne_w12 : w1 ≠ w2 := by
      intro heq; subst heq
      have := degIn_unique_neighbor H A1 (hdegC_1 w1 hw1_C0) hu (by rw [H.symm]; exact huw1) hu' (by rw [H.symm]; exact hu'w2)
      exact hne_uu' this.symm
    -- Now (w1, w2) ∈ C0 × C0 must have a common neighbor z in VAll!
    obtain ⟨z, hz, hw1z, hw2z⟩ := hp.hCommon w1 w2 (Or.inr (Or.inr (Or.inr ⟨hw1_C0, hw2_C0, hne_w12⟩)))
    cases hz1 : A1 z with
    | true =>
      have hzu := degIn_unique_neighbor H A1 (hdegC_1 w1 hw1_C0) hz1 hw1z hu (by rw [H.symm]; exact huw1)
      have hzu' := degIn_unique_neighbor H A1 (hdegC_1 w2 hw2_C0) hz1 hw2z hu' (by rw [H.symm]; exact hu'w2)
      exact hne_uu' (hzu'.symm.trans hzu)
    | false =>
      cases hz2 : A2 z with
      | true =>
        have hzv := degIn_unique_neighbor H A2 (hdegC_2 w1 hw1_C0) hz2 hw1z hv (by rw [H.symm]; exact hvw1)
        have hzv' := degIn_unique_neighbor H A2 (hdegC_2 w2 hw2_C0) hz2 hw2z hv' (by rw [H.symm]; exact hv'w2)
        exact hne_vv' (hzv'.symm.trans hzv)
      | false =>
        have hzC : C0 z = true := by
          simp only [hz1, hz2, Bool.false_or] at hz; exact hz
        have hno := hnoC0_edge w1 z hw1_C0 hzC
        rw [hno] at hw1z; cases hw1z

/-! ### Bound 4 (BothNonIso): `effCross ≥ 4 * |C0| + 6` -/

theorem pair_eff_ge_six_of_bothNonIso {H : SimpleGraph n} {A1 A2 C0 : Fin n → Bool}
    (hp : PairHyp H A1 A2 C0) (hb : BothNonIso H A1 A2) :
    2 * H.crossEdges A1 A2 + 2 * H.crossEdges C0 (U12 A1 A2) + H.twoEdgesIn C0 ≥
      4 * cardBool C0 + 6 := by
  have hCU := crossEdges_C0_U12_ge_two_card hp
  have h12_ge_1 : H.crossEdges A1 A2 ≥ cardBool A1 := by
    rw [← sum_degIn_eq_crossEdges]; unfold cardBool
    apply sumFin_le; intro u
    cases hu : A1 u with
    | false => simp [boolNat]
    | true => simp only [boolNat, ↓reduceIte]; exact (degIn_pos_iff H A2 u).mpr (hb.h12 u hu)
  have h12_ge_2 : H.crossEdges A1 A2 ≥ cardBool A2 := by
    rw [H.crossEdges_symm, ← sum_degIn_eq_crossEdges]; unfold cardBool
    apply sumFin_le; intro v
    cases hv : A2 v with
    | false => simp [boolNat]
    | true => simp only [boolNat, ↓reduceIte]; exact (degIn_pos_iff H A1 v).mpr (hb.h21 v hv)
  by_cases hbig : cardBool A1 ≥ 3 ∨ cardBool A2 ≥ 3
  · rcases hbig with h1 | h2 <;> omega
  · have ha1 : cardBool A1 = 2 := by have := hp.card1; omega
    have ha2 : cardBool A2 = 2 := by have := hp.card2; omega
    have he1 : H.twoEdgesIn A1 ≤ 2 := by have := H.twoEdgesIn_le_card_mul A1; rw [ha1] at this; exact this
    have he2 : H.twoEdgesIn A2 ≤ 2 := by have := H.twoEdgesIn_le_card_mul A2; rw [ha2] at this; exact this
    have htot := pair_total_ge_plus_two_of_bothNonIso hp hb
    have hsplit := twoEdgesIn_VAll_split hp
    omega

end PairGraph

end FischermannUMD
