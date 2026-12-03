/-
  FischermannUMD/PairGraphGeneral.lean
  Unconditional pair bounds (without BothNonIso):
  1. `pair_total_ge_two_sum`:
     twoEdgesIn H (VAll A1 A2 C0) >= 2 * (|A1| + |A2|) + 4 * |C0|
  2. `pair_eff_ge_four`:
     2 * crossEdges A1 A2 + 2 * crossEdges C0 (U12 A1 A2) + twoEdgesIn C0 >= 4 * |C0| + 4

  Pure Lean 4.36.0 (zero Mathlib).
-/

import FischermannUMD.PairGraph

namespace FischermannUMD

namespace PairGraph

variable {n : Nat}

/-- Parity helper: `twoEdgesIn H S` is always even. -/
theorem twoEdgesIn_even (H : SimpleGraph n) (S : Fin n → Bool) :
    H.twoEdgesIn S % 2 = 0 := by
  let G' : SimpleGraph n := {
    adj := fun u v => S u && S v && H.adj u v
    symm := fun u v => by rw [H.symm u v]; cases S u <;> cases S v <;> rfl
    loopless := fun u => by simp [H.loopless]
  }
  have hte : G'.twoEdgeCount = H.twoEdgesIn S := by
    unfold SimpleGraph.twoEdgeCount SimpleGraph.twoEdgesIn boolNat; rfl
  rw [← hte, G'.twoEdgeCount_eq_two_mul_edgeCount]
  omega

/-- Helper: partition sum over `S` into `P` and `S \ P` where `P ⊆ S`. -/
theorem sum_split_subset (S P : Fin n → Bool) (f : Fin n → Nat)
    (hsub : ∀ v, P v = true → S v = true) :
    sumFin (fun v => if S v then f v else 0) =
    sumFin (fun v => if P v then f v else 0) +
    sumFin (fun v => if S v && !P v then f v else 0) := by
  rw [← sumFin_add]
  apply sumFin_congr; intro v
  cases hp : P v with
  | false => cases S v <;> simp
  | true => simp [hsub v hp]

theorem card_split_subset (S P : Fin n → Bool)
    (hsub : ∀ v, P v = true → S v = true) :
    cardBool S = cardBool P + cardBool (fun v => S v && !P v) := by
  have h := sum_split_subset S P (fun _ => 1) hsub
  unfold cardBool boolNat
  exact h

theorem sum_ge_const_mul_card (S : Fin n → Bool) (f : Fin n → Nat) (c : Nat)
    (h : ∀ v, S v = true → f v ≥ c) :
    sumFin (fun v => if S v then f v else 0) ≥ c * cardBool S := by
  have h1 : c * cardBool S = sumFin (fun v => if S v then c else 0) := by
    unfold cardBool
    rw [← sumFin_mul_left]
    apply sumFin_congr; intro v
    cases S v <;> simp [boolNat]
  rw [h1]
  apply sumFin_le; intro v
  cases hs : S v with
  | false => simp
  | true => simp only [↓reduceIte]; exact h v hs

/-! ### Case 1: Some vertex in `A1` has degree 1 in `VAll` -/

private theorem pair_total_case1_left {H : SimpleGraph n} {A1 A2 C0 : Fin n → Bool}
    (hp : PairHyp H A1 A2 C0)
    (hS1_ne : ∃ u : Fin n, A1 u = true ∧ degIn H (VAll A1 A2 C0) u = 1) :
    H.twoEdgesIn (VAll A1 A2 C0) ≥ 2 * (cardBool A1 + cardBool A2) + 4 * cardBool C0 := by
  let V := VAll A1 A2 C0
  let S1 : Fin n → Bool := fun u => A1 u && (degIn H V u == 1)
  let Y : Fin n → Bool := fun y => A1 y && (List.finRange n).any (fun u => S1 u && H.adj u y)
  -- Every u ∈ S1 has a unique neighbor y ∈ A1, and y is adjacent to all of A2 ∪ C0!
  have hS1_sub : ∀ u, S1 u = true → A1 u = true := by
    intro u hu; simp only [S1, Bool.and_eq_true] at hu; exact hu.1
  have hY_sub : ∀ y, Y y = true → A1 y = true := by
    intro y hy; simp only [Y, Bool.and_eq_true] at hy; exact hy.1
  have hY_adj_all : ∀ y, Y y = true → ∀ z, (A2 z || C0 z) = true → H.adj y z = true := by
    intro y hy z hz
    simp only [Y, Bool.and_eq_true, List.any_eq_true] at hy
    obtain ⟨hyA1, u, _, huS1, huy⟩ := hy
    simp only [S1, Bool.and_eq_true, beq_iff_eq] at huS1
    obtain ⟨huA1, hudeg⟩ := huS1
    have hV_y : V y = true := by simp [V, VAll, hyA1]
    have hcomm : ∃ w, V w = true ∧ H.adj u w = true ∧ H.adj z w = true := by
      cases hz2 : A2 z with
      | true => exact hp.hCommon u z (Or.inl ⟨huA1, hz2⟩)
      | false =>
        simp only [hz2, Bool.false_or] at hz
        exact hp.hCommon u z (Or.inr (Or.inl ⟨huA1, hz⟩))
    obtain ⟨w, hwV, huw, hzw⟩ := hcomm
    have hwy : w = y := degIn_unique_neighbor H V hudeg hwV huw hV_y huy
    subst hwy
    rw [H.symm]; exact hzw
  have hY_disj_S1 : ∀ y, Y y = true → S1 y = false := by
    intro y hy
    cases hs : S1 y with
    | false => rfl
    | true =>
      simp only [S1, Bool.and_eq_true, beq_iff_eq] at hs
      -- y is adjacent to all of A2 (card >= 2), so degIn H V y >= 2!
      obtain ⟨v1, hv1⟩ := (cardBool_pos_iff A2).mp (by have := hp.card2; omega)
      obtain ⟨v2, hv2, hne⟩ := exists_ne_of_cardBool_ge_two A2 hp.card2 v1
      have hge2 := degIn_ge_two_of_ne H V
        (by simp [V, VAll, hv1]) (hY_adj_all y hy v1 (by simp [hv1]))
        (by simp [V, VAll, hv2]) (hY_adj_all y hy v2 (by simp [hv2])) hne.symm
      omega
  have hr_pos : cardBool Y ≥ 1 := by
    obtain ⟨u0, hu0A1, hu0deg⟩ := hS1_ne
    obtain ⟨y0, hy0A1, huy0⟩ := hp.hA1 u0 hu0A1
    have hS1_u0 : S1 u0 = true := by simp [S1, V, hu0A1, hu0deg]
    have hY_y0 : Y y0 = true := by
      simp only [Y, Bool.and_eq_true, List.any_eq_true]
      exact ⟨hy0A1, u0, mem_finRange u0, by simp [hS1_u0, huy0]⟩
    exact (cardBool_pos_iff Y).mpr ⟨y0, hY_y0⟩
  -- Degree sum split: V = A1 ⊔ A2 ⊔ C0
  rw [← sum_degIn_self_eq_twoEdgesIn H V]
  have hsumV : sumFin (fun z => if V z then degIn H V z else 0) =
      sumFin (fun z => if A1 z then degIn H V z else 0) +
      sumFin (fun z => if A2 z then degIn H V z else 0) +
      sumFin (fun z => if C0 z then degIn H V z else 0) := by
    have h1 := sum_split_subset V (U12 A1 A2) (degIn H V) (fun z hz => by simp [V, VAll, U12] at hz ⊢; exact Or.inl hz)
    have hV_not_U : ∀ z, (V z && !U12 A1 A2 z) = C0 z := by
      intro z; unfold V VAll U12
      cases ha : A1 z <;> cases hb : A2 z <;> cases hc : C0 z
      all_goals (
        try (have := hp.disj1C z ha; rw [this] at hc; cases hc)
        try (have := hp.disj2C z hb; rw [this] at hc; cases hc)
        try rfl
      )
    rw [h1]
    rw [sumFin_congr (fun z => if V z && !U12 A1 A2 z then degIn H V z else 0)
        (fun z => if C0 z then degIn H V z else 0) (fun z => by rw [hV_not_U z])]
    have h2 := sum_split_subset (U12 A1 A2) A1 (degIn H V) (fun z hz => by simp [U12, hz])
    have hU_not_1 : ∀ z, (U12 A1 A2 z && !A1 z) = A2 z := by
      intro z; unfold U12
      cases ha : A1 z <;> cases hb : A2 z
      · rfl
      · rfl
      · rfl
      · have := hp.disj12 z ha; rw [this] at hb; cases hb
    rw [h2]
    rw [sumFin_congr (fun z => if U12 A1 A2 z && !A1 z then degIn H V z else 0)
        (fun z => if A2 z then degIn H V z else 0) (fun z => by rw [hU_not_1 z])]
  rw [hsumV]
  -- 1. Bound sum over A1 = S1 + Y + (A1 \ (S1 ∪ Y))
  let S1Y : Fin n → Bool := fun u => S1 u || Y u
  have hS1Y_sub : ∀ u, S1Y u = true → A1 u = true := by
    intro u hu; unfold S1Y at hu
    cases h1 : S1 u with
    | true => exact hS1_sub u h1
    | false => simp only [h1, Bool.false_or] at hu; exact hY_sub u hu
  have hA1_split := sum_split_subset A1 S1Y (degIn H V) hS1Y_sub
  have hS1Y_split := sum_split_subset S1Y S1 (degIn H V) (fun u hu => by simp [S1Y, hu])
  have hS1Y_not_S1 : ∀ u, (S1Y u && !S1 u) = Y u := by
    intro u; unfold S1Y
    cases hy : Y u with
    | false => cases S1 u <;> rfl
    | true => simp [hY_disj_S1 u hy]
  rw [sumFin_congr (fun u => if S1Y u && !S1 u then degIn H V u else 0)
      (fun u => if Y u then degIn H V u else 0) (fun u => by rw [hS1Y_not_S1 u])] at hS1Y_split
  -- Sum over S1 = cardBool S1
  have hsum_S1 : sumFin (fun u => if S1 u then degIn H V u else 0) = cardBool S1 := by
    unfold cardBool
    apply sumFin_congr; intro u
    cases hs : S1 u with
    | false => simp [boolNat]
    | true =>
      have hdeg : degIn H V u = 1 := by simp only [S1, Bool.and_eq_true, beq_iff_eq] at hs; exact hs.2
      simp [boolNat, hdeg]
  -- Sum over Y: each y ∈ Y has degIn H V y ≥ |A2| + |C0| + degIn H S1 y
  have hsum_Y : sumFin (fun y => if Y y then degIn H V y else 0) ≥
      cardBool Y * (cardBool A2 + cardBool C0) + cardBool S1 := by
    have hY_ge : ∀ y, Y y = true → degIn H V y ≥ (cardBool A2 + cardBool C0) + degIn H S1 y := by
      intro y hy
      rw [degIn_VAll_split hp y]
      have hA2_eq : degIn H A2 y = cardBool A2 := by
        unfold degIn cardBool
        apply sumFin_congr; intro v
        cases hv : A2 v with
        | false => simp [boolNat]
        | true => simp [boolNat, hY_adj_all y hy v (by simp [hv])]
      have hC0_eq : degIn H C0 y = cardBool C0 := by
        unfold degIn cardBool
        apply sumFin_congr; intro x
        cases hx : C0 x with
        | false => simp [boolNat]
        | true => simp [boolNat, hY_adj_all y hy x (by simp [hx])]
      have hS1_le : degIn H S1 y ≤ degIn H A1 y := by
        unfold degIn
        apply sumFin_le; intro u
        cases hu : S1 u with
        | false => simp
        | true => simp [hS1_sub u hu]
      omega
    have hsum1 : sumFin (fun y => if Y y then (cardBool A2 + cardBool C0) + degIn H S1 y else 0) ≤
        sumFin (fun y => if Y y then degIn H V y else 0) := by
      apply sumFin_le; intro y
      cases hy : Y y with
      | false => simp
      | true => simp only [↓reduceIte]; exact hY_ge y hy
    have hsum2 : sumFin (fun y => if Y y then (cardBool A2 + cardBool C0) + degIn H S1 y else 0) =
        cardBool Y * (cardBool A2 + cardBool C0) + H.crossEdges Y S1 := by
      rw [← sum_degIn_eq_crossEdges H Y S1]
      have hconst : cardBool Y * (cardBool A2 + cardBool C0) =
          sumFin (fun y => if Y y then cardBool A2 + cardBool C0 else 0) := by
        unfold cardBool
        rw [Nat.mul_comm, ← sumFin_mul_left]
        apply sumFin_congr; intro y
        cases Y y <;> simp [boolNat]
      rw [hconst, ← sumFin_add]
      apply sumFin_congr; intro y
      cases Y y <;> simp
    have hYS1 : H.crossEdges Y S1 ≥ cardBool S1 := by
      rw [H.crossEdges_symm, ← sum_degIn_eq_crossEdges H S1 Y]
      unfold cardBool
      apply sumFin_le; intro u
      cases hu : S1 u with
      | false => simp [boolNat]
      | true =>
        simp only [boolNat, ↓reduceIte]
        have huA1 := hS1_sub u hu
        obtain ⟨y, hyA1, huy⟩ := hp.hA1 u huA1
        have hyY : Y y = true := by
          simp only [Y, Bool.and_eq_true, List.any_eq_true]
          exact ⟨hyA1, u, mem_finRange u, by simp [hu, huy]⟩
        exact (degIn_pos_iff H Y u).mpr ⟨y, hyY, huy⟩
    omega
  -- Sum over A1 \ (S1 ∪ Y): every vertex has degIn H V ≥ 2
  have hsum_rem : sumFin (fun u => if A1 u && !S1Y u then degIn H V u else 0) ≥
      2 * cardBool (fun u => A1 u && !S1Y u) := by
    apply sum_ge_const_mul_card
    intro u hu
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hu
    have hge1 : degIn H V u ≥ 1 := by
      obtain ⟨w, hwA1, huw⟩ := hp.hA1 u hu.1
      exact (degIn_pos_iff H V u).mpr ⟨w, by simp [V, VAll, hwA1], huw⟩
    have hne1 : degIn H V u ≠ 1 := by
      intro heq
      have hS1u : S1 u = true := by simp [S1, hu.1, heq]
      have hS1Yu : S1Y u = true := by simp [S1Y, hS1u]
      rw [hS1Yu] at hu; cases hu.2
    omega
  have hcardA1_split : cardBool A1 = cardBool S1 + cardBool Y + cardBool (fun u => A1 u && !S1Y u) := by
    have h1 := card_split_subset A1 S1Y hS1Y_sub
    have h2 : cardBool S1Y = cardBool S1 + cardBool Y :=
      cardBool_disjoint_or S1 Y (fun u hu => by
        cases hy : Y u with
        | false => rfl
        | true => have := hY_disj_S1 u hy; rw [this] at hu; cases hu)
    omega
  -- 2. Bound sum over A2: each v ∈ A2 has degIn A1 v ≥ |Y|, degIn A2 v ≥ 1, plus sum degIn C0 v ≥ |C0|
  have hsum_A2 : sumFin (fun v => if A2 v then degIn H V v else 0) ≥
      (cardBool Y + 1) * cardBool A2 + cardBool C0 := by
    have hA2_split : sumFin (fun v => if A2 v then degIn H V v else 0) =
        sumFin (fun v => if A2 v then degIn H A1 v + degIn H A2 v else 0) + H.crossEdges A2 C0 := by
      rw [← sum_degIn_eq_crossEdges H A2 C0, ← sumFin_add]
      apply sumFin_congr; intro v
      cases hv : A2 v with
      | false => simp
      | true => simp only [↓reduceIte]; exact degIn_VAll_split hp v
    rw [hA2_split]
    have h12 : sumFin (fun v => if A2 v then degIn H A1 v + degIn H A2 v else 0) ≥
        (cardBool Y + 1) * cardBool A2 := by
      apply sum_ge_const_mul_card
      intro v hv
      have hY_le : cardBool Y ≤ degIn H A1 v := by
        unfold cardBool degIn
        apply sumFin_le; intro y
        cases hy : Y y with
        | false => simp [boolNat]
        | true =>
          have hvy : H.adj v y = true := by rw [H.symm]; exact hY_adj_all y hy v (by simp [hv])
          simp [boolNat, hY_sub y hy, hvy]
      have hA2_ge : degIn H A2 v ≥ 1 := (degIn_pos_iff H A2 v).mpr (hp.hA2 v hv)
      omega
    have h2C : H.crossEdges A2 C0 ≥ cardBool C0 := by
      rw [H.crossEdges_symm, ← sum_degIn_eq_crossEdges H C0 A2]; unfold cardBool
      apply sumFin_le; intro x
      cases hx : C0 x with
      | false => simp [boolNat]
      | true => simp only [boolNat, ↓reduceIte]; exact (degIn_pos_iff H A2 x).mpr (hp.hC2 x hx)
    omega
  -- 3. Bound sum over C0: each x ∈ C0 has degIn A1 x ≥ |Y| and degIn A2 x ≥ 1
  have hsum_C0 : sumFin (fun x => if C0 x then degIn H V x else 0) ≥
      (cardBool Y + 1) * cardBool C0 := by
    apply sum_ge_const_mul_card
    intro x hx
    rw [degIn_VAll_split hp x]
    have hY_le : cardBool Y ≤ degIn H A1 x := by
      unfold cardBool degIn
      apply sumFin_le; intro y
      cases hy : Y y with
      | false => simp [boolNat]
      | true =>
        have hxy : H.adj x y = true := by rw [H.symm]; exact hY_adj_all y hy x (by simp [hx])
        simp [boolNat, hY_sub y hy, hxy]
    have hA2_ge : degIn H A2 x ≥ 1 := (degIn_pos_iff H A2 x).mpr (hp.hC2 x hx)
    omega
  -- Combine all bounds!
  have ha2 := hp.card2
  -- Key nonlinear arithmetic: (2r - 1) * a2 >= 2 * (2r - 1) and 2r * c >= 2c
  have hmul1 : (cardBool Y - 1) * cardBool A2 ≥ (cardBool Y - 1) * 2 := Nat.mul_le_mul_left _ ha2
  have hmul2 : cardBool Y * cardBool A2 ≥ cardBool Y * 2 := Nat.mul_le_mul_left _ ha2
  have hmul3 : cardBool Y * cardBool C0 ≥ 1 * cardBool C0 := Nat.mul_le_mul_right _ hr_pos
  -- Expand: (Y + 1) * A2 = Y * A2 + A2, (Y + 1) * C0 = Y * C0 + C0, Y * (A2 + C0) = Y * A2 + Y * C0
  rw [Nat.add_mul, Nat.one_mul] at hsum_A2 hsum_C0
  rw [Nat.mul_add] at hsum_Y
  have hY_mul_A2 : cardBool Y * cardBool A2 = (cardBool Y - 1) * cardBool A2 + cardBool A2 := by
    have hY1 : cardBool Y = (cardBool Y - 1) + 1 := by omega
    calc cardBool Y * cardBool A2 = ((cardBool Y - 1) + 1) * cardBool A2 := by rw [← hY1]
      _ = (cardBool Y - 1) * cardBool A2 + cardBool A2 := by rw [Nat.add_mul, Nat.one_mul]
  omega

/-! ### Case 2: All `z ∈ A1 ∪ A2` have `deg ≥ 2`, and some `x ∈ C0` has `deg = 2` -/

private theorem pair_total_case2_left {H : SimpleGraph n} {A1 A2 C0 : Fin n → Bool}
    (hp : PairHyp H A1 A2 C0)
    (hge2_A1 : ∀ u, A1 u = true → degIn H (VAll A1 A2 C0) u ≥ 2)
    (ha_all : ∃ a : Fin n, A1 a = true ∧
      ∀ x : Fin n, C0 x = true → degIn H (VAll A1 A2 C0) x = 2 → H.adj x a = true)
    (hC2_ne : ∃ x : Fin n, C0 x = true ∧ degIn H (VAll A1 A2 C0) x = 2) :
    H.twoEdgesIn (VAll A1 A2 C0) ≥ 2 * (cardBool A1 + cardBool A2) + 4 * cardBool C0 := by
  let V := VAll A1 A2 C0
  obtain ⟨a, haA1, haC2⟩ := ha_all
  obtain ⟨x0, hx0C, hx0deg⟩ := hC2_ne
  obtain ⟨b, hbA2, hx0b⟩ := hp.hC2 x0 hx0C
  have hx0a : H.adj x0 a = true := haC2 x0 hx0C hx0deg
  have hne_ab : a ≠ b := by
    intro heq; subst heq; have := hp.disj12 a haA1; rw [this] at hbA2; cases hbA2
  have hVa : V a = true := by simp [V, VAll, haA1]
  have hVb : V b = true := by simp [V, VAll, hbA2]
  have hVx0 : V x0 = true := by simp [V, VAll, hx0C]
  -- Every neighbor of x0 in V is either a or b!
  have hx0_neigh : ∀ w, V w = true → H.adj x0 w = true → w = a ∨ w = b :=
    fun w hwV hw => degIn_two_neighbors_mem H V hx0deg hVa hx0a hVb hx0b hne_ab hwV hw
  -- By hCommon on (a, x0), a and b must be adjacent in H!
  have hab : H.adj a b = true := by
    obtain ⟨w, hwV, haw, hx0w⟩ := hp.hCommon a x0 (Or.inr (Or.inl ⟨haA1, hx0C⟩))
    rcases hx0_neigh w hwV hx0w with rfl | rfl
    · rw [H.loopless] at haw; cases haw
    · exact haw
  -- Every z ∈ V \ {a, b, x0} is adjacent to a or b!
  have hall_ab : ∀ z, V z = true → z ≠ a → z ≠ b → z ≠ x0 → H.adj a z = true ∨ H.adj b z = true := by
    intro z hzV hza hzb hzx0
    have hcomm : ∃ w, V w = true ∧ H.adj z w = true ∧ H.adj x0 w = true := by
      cases h1 : A1 z with
      | true => exact hp.hCommon z x0 (Or.inr (Or.inl ⟨h1, hx0C⟩))
      | false =>
        cases h2 : A2 z with
        | true => exact hp.hCommon z x0 (Or.inr (Or.inr (Or.inl ⟨h2, hx0C⟩)))
        | false =>
          have h3 : C0 z = true := by simp only [V, VAll, h1, h2, Bool.false_or] at hzV; exact hzV
          exact hp.hCommon z x0 (Or.inr (Or.inr (Or.inr ⟨h3, hx0C, hzx0⟩)))
    obtain ⟨w, hwV, hzw, hx0w⟩ := hcomm
    rcases hx0_neigh w hwV hx0w with rfl | rfl
    · left; rw [H.symm]; exact hzw
    · right; rw [H.symm]; exact hzw
  -- Define C2 and M2 = {x ∈ C2 : H.adj b x}
  let C2 : Fin n → Bool := fun x => C0 x && (degIn H V x == 2)
  let M2 : Fin n → Bool := fun x => C2 x && H.adj b x
  have hC2_sub : ∀ x, C2 x = true → C0 x = true := fun x hx => (Bool.and_eq_true _ _ |>.mp hx).1
  have hM2_sub : ∀ x, M2 x = true → C2 x = true := fun x hx => (Bool.and_eq_true _ _ |>.mp hx).1
  -- Bound degIn H V a + degIn H V b >= cardBool V + cardBool M2
  have hdeg_ab : degIn H V a + degIn H V b ≥ cardBool V + cardBool M2 := by
    unfold degIn cardBool
    rw [← sumFin_add, ← sumFin_add]
    apply sumFin_le; intro z
    cases hzV : V z with
    | false =>
      have hzM : M2 z = false := by
        cases hm : M2 z with
        | false => rfl
        | true =>
          have hc := hC2_sub z (hM2_sub z hm)
          have : V z = true := by simp [V, VAll, hc]
          rw [this] at hzV; cases hzV
      simp [boolNat, hzM]
    | true =>
      by_cases hza : z = a
      · subst hza
        have hzM : M2 z = false := by
          cases hm : M2 z with
          | false => rfl
          | true =>
            have hc := hC2_sub z (hM2_sub z hm)
            have := hp.disj1C z haA1; rw [this] at hc; cases hc
        have hba : H.adj b z = true := by rw [H.symm]; exact hab
        simp [boolNat, hzM, hba]
      · by_cases hzb : z = b
        · subst hzb
          have hzM : M2 z = false := by
            cases hm : M2 z with
            | false => rfl
            | true =>
              have hc := hC2_sub z (hM2_sub z hm)
              have := hp.disj2C z hbA2; rw [this] at hc; cases hc
          simp [boolNat, hzM, hab]
        · by_cases hzx0 : z = x0
          · subst hzx0
            have hax : H.adj a z = true := by rw [H.symm]; exact hx0a
            have hbx : H.adj b z = true := by rw [H.symm]; exact hx0b
            cases M2 z <;> simp [boolNat, hax, hbx]
          · cases hmz : M2 z with
            | true =>
              have hC2z := hM2_sub z hmz
              have hC0z := hC2_sub z hC2z
              have hdegz : degIn H V z = 2 := by
                simp only [C2, Bool.and_eq_true, beq_iff_eq] at hC2z; exact hC2z.2
              have haz : H.adj a z = true := by rw [H.symm]; exact haC2 z hC0z hdegz
              have hbz : H.adj b z = true := (Bool.and_eq_true _ _ |>.mp hmz).2
              simp [boolNat, haz, hbz]
            | false =>
              rcases hall_ab z hzV hza hzb hzx0 with haz | hbz
              · cases H.adj b z <;> simp [boolNat, haz]
              · cases H.adj a z <;> simp [boolNat, hbz]
  -- Now bound sum of degrees over V = {a, b} + (A1\{a}) + (A2\{b}) + C2 + (C0\C2)
  rw [← sum_degIn_self_eq_twoEdgesIn H V]
  have hsumV : sumFin (fun z => if V z then degIn H V z else 0) =
      sumFin (fun z => if A1 z then degIn H V z else 0) +
      sumFin (fun z => if A2 z then degIn H V z else 0) +
      sumFin (fun z => if C0 z then degIn H V z else 0) := by
    have h1 := sum_split_subset V (U12 A1 A2) (degIn H V) (fun z hz => by simp [V, VAll, U12] at hz ⊢; exact Or.inl hz)
    have hV_not_U : ∀ z, (V z && !U12 A1 A2 z) = C0 z := by
      intro z; unfold V VAll U12
      cases ha : A1 z <;> cases hb : A2 z <;> cases hc : C0 z
      all_goals (
        try (have := hp.disj1C z ha; rw [this] at hc; cases hc)
        try (have := hp.disj2C z hb; rw [this] at hc; cases hc)
        try rfl
      )
    rw [h1, sumFin_congr (fun z => if V z && !U12 A1 A2 z then degIn H V z else 0) (fun z => if C0 z then degIn H V z else 0) (fun z => by rw [hV_not_U z])]
    have h2 := sum_split_subset (U12 A1 A2) A1 (degIn H V) (fun z hz => by simp [U12, hz])
    have hU_not_1 : ∀ z, (U12 A1 A2 z && !A1 z) = A2 z := by
      intro z; unfold U12
      cases ha : A1 z <;> cases hb : A2 z
      · rfl
      · rfl
      · rfl
      · have := hp.disj12 z ha; rw [this] at hb; cases hb
    rw [h2, sumFin_congr (fun z => if U12 A1 A2 z && !A1 z then degIn H V z else 0) (fun z => if A2 z then degIn H V z else 0) (fun z => by rw [hU_not_1 z])]
  -- Split A1 into {a} and A1 \ {a}
  have hsumA1 : sumFin (fun z => if A1 z then degIn H V z else 0) =
      degIn H V a + sumFin (fun z => if A1 z && !(z == a) then degIn H V z else 0) := by
    have h := sum_split_subset A1 (fun z => z == a) (degIn H V) (fun z hz => by
      have : z = a := eq_of_beq hz; subst this; exact haA1)
    rw [h]
    congr 1
    have hcongr : ∀ z, (if (z == a) then degIn H V z else 0) = (if (z == a) then degIn H V a else 0) := by
      intro z; by_cases hz : z = a
      · subst hz; simp
      · simp [beq_false_of_ne hz]
    rw [sumFin_congr _ _ hcongr, sumFin_single a (degIn H V a)]
  -- Split A2 into {b} and A2 \ {b}
  have hsumA2 : sumFin (fun z => if A2 z then degIn H V z else 0) =
      degIn H V b + sumFin (fun z => if A2 z && !(z == b) then degIn H V z else 0) := by
    have h := sum_split_subset A2 (fun z => z == b) (degIn H V) (fun z hz => by
      have : z = b := eq_of_beq hz; subst this; exact hbA2)
    rw [h]
    congr 1
    have hcongr : ∀ z, (if (z == b) then degIn H V z else 0) = (if (z == b) then degIn H V b else 0) := by
      intro z; by_cases hz : z = b
      · subst hz; simp
      · simp [beq_false_of_ne hz]
    rw [sumFin_congr _ _ hcongr, sumFin_single b (degIn H V b)]
  -- Bound A1 \ {a} >= 2 * (|A1| - 1)
  have hA1_rem : sumFin (fun z => if A1 z && !(z == a) then degIn H V z else 0) ≥
      2 * (cardBool A1 - 1) := by
    have her := cardBool_erase A1 a haA1
    have hge := sum_ge_const_mul_card (fun z => A1 z && !(z == a)) (degIn H V) 2
      (fun z hz => hge2_A1 z (Bool.and_eq_true _ _ |>.mp hz).1)
    omega
  -- Bound A2 \ {b} >= (|A2| - 1) + |C2 \ M2|
  let A2' : Fin n → Bool := fun z => A2 z && !(z == b)
  let C2' : Fin n → Bool := fun x => C2 x && !M2 x
  have hA2_rem : sumFin (fun z => if A2' z then degIn H V z else 0) ≥
      (cardBool A2 - 1) + cardBool C2' := by
    have hge1 : sumFin (fun z => if A2' z then degIn H V z else 0) ≥
        sumFin (fun z => if A2' z then degIn H A2 z + degIn H C2' z else 0) := by
      apply sumFin_le; intro z
      cases hz : A2' z with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        rw [degIn_VAll_split hp z]
        have hle : degIn H C2' z ≤ degIn H C0 z := by
          unfold degIn; apply sumFin_le; intro x
          cases hx : C2' x with
          | false => simp
          | true =>
            have hC0x := hC2_sub x (Bool.and_eq_true _ _ |>.mp hx).1
            simp [hC0x]
        omega
    have hsplit2 : sumFin (fun z => if A2' z then degIn H A2 z + degIn H C2' z else 0) =
        sumFin (fun z => if A2' z then degIn H A2 z else 0) + H.crossEdges A2' C2' := by
      rw [← sum_degIn_eq_crossEdges H A2' C2', ← sumFin_add]
      apply sumFin_congr; intro z; cases A2' z <;> simp
    have hA2_ge : sumFin (fun z => if A2' z then degIn H A2 z else 0) ≥ cardBool A2 - 1 := by
      have her := cardBool_erase A2 b hbA2
      have hge := sum_ge_const_mul_card A2' (degIn H A2) 1
        (fun z hz => (degIn_pos_iff H A2 z).mpr (hp.hA2 z (Bool.and_eq_true _ _ |>.mp hz).1))
      have hcardA2' : cardBool A2' = cardBool (fun z => A2 z && !(z == b)) := rfl
      omega
    have hcross : H.crossEdges A2' C2' ≥ cardBool C2' := by
      rw [H.crossEdges_symm, ← sum_degIn_eq_crossEdges H C2' A2']; unfold cardBool
      apply sumFin_le; intro x
      cases hx : C2' x with
      | false => simp [boolNat]
      | true =>
        simp only [boolNat, ↓reduceIte]
        have hC2x : C2 x = true := (Bool.and_eq_true _ _ |>.mp hx).1
        have hnotM : M2 x = false := by
          have := (Bool.and_eq_true _ _ |>.mp hx).2; simpa using this
        have hnotbx : H.adj b x = false := by
          cases h : H.adj b x with
          | false => rfl
          | true => have : M2 x = true := by simp [M2, hC2x, h]
                    rw [this] at hnotM; cases hnotM
        obtain ⟨v, hvA2, hxv⟩ := hp.hC2 x (hC2_sub x hC2x)
        have hvb : v ≠ b := by
          intro heq; subst heq; rw [H.symm] at hxv; rw [hnotbx] at hxv; cases hxv
        exact (degIn_pos_iff H A2' x).mpr ⟨v, by simp [A2', hvA2, beq_false_of_ne hvb], hxv⟩
    omega
  -- Bound C0 = C2 + (C0 \ C2): C2 has deg >= 2, C0 \ C2 has deg >= 3
  have hsumC0 : sumFin (fun x => if C0 x then degIn H V x else 0) ≥
      2 * cardBool C2 + 3 * (cardBool C0 - cardBool C2) := by
    rw [sum_split_subset C0 C2 (degIn H V) hC2_sub]
    have h1 := sum_ge_const_mul_card C2 (degIn H V) 2 (fun x hx => by
      simp only [C2, Bool.and_eq_true, beq_iff_eq] at hx; omega)
    have h2 := sum_ge_const_mul_card (fun x => C0 x && !C2 x) (degIn H V) 3 (fun x hx => by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hx
      have hge2 : degIn H V x ≥ 2 := by
        rw [degIn_VAll_split hp x]
        have h1' := (degIn_pos_iff H A1 x).mpr (hp.hC1 x hx.1)
        have h2' := (degIn_pos_iff H A2 x).mpr (hp.hC2 x hx.1)
        omega
      have hne2 : degIn H V x ≠ 2 := by
        intro heq
        have : C2 x = true := by simp [C2, hx.1, heq]
        rw [this] at hx; cases hx.2
      omega)
    have hcardC := card_split_subset C0 C2 hC2_sub
    omega
  -- Card identities
  have hcardV : cardBool V = cardBool A1 + cardBool A2 + cardBool C0 := by
    have h1 : cardBool V = cardBool (U12 A1 A2) + cardBool C0 :=
      cardBool_disjoint_or (U12 A1 A2) C0 (disj_U12_C0 hp)
    have h2 : cardBool (U12 A1 A2) = cardBool A1 + cardBool A2 :=
      cardBool_disjoint_or A1 A2 hp.disj12
    omega
  have hcardC2 : cardBool C2 = cardBool M2 + cardBool C2' :=
    card_split_subset C2 M2 hM2_sub
  have ha1 := hp.card1
  have ha2 := hp.card2
  have heven := twoEdgesIn_even H V
  -- Combine: twoEdgesIn >= 2*(|A1|+|A2|) + 4*|C0| - 1, and evenness forces >= 2*(|A1|+|A2|) + 4*|C0|!
  have htot : H.twoEdgesIn V ≥ 2 * (cardBool A1 + cardBool A2) + 4 * cardBool C0 - 1 := by
    rw [← sum_degIn_self_eq_twoEdgesIn H V, hsumV, hsumA1, hsumA2]
    change sumFin (fun z => if A2 z && !(z == b) then degIn H V z else 0) ≥ (cardBool A2 - 1) + cardBool C2' at hA2_rem
    omega
  rw [sum_degIn_self_eq_twoEdgesIn H V]
  omega

/-- Common neighbor lemma for `C2` (Fraboni–Shank Lemma 6). -/
private theorem exists_common_neighbor_C2 {H : SimpleGraph n} {A1 A2 C0 : Fin n → Bool}
    (hp : PairHyp H A1 A2 C0)
    (hC2_ne : ∃ x : Fin n, C0 x = true ∧ degIn H (VAll A1 A2 C0) x = 2) :
    (∃ a : Fin n, A1 a = true ∧
      ∀ x : Fin n, C0 x = true → degIn H (VAll A1 A2 C0) x = 2 → H.adj x a = true) ∨
    (∃ b : Fin n, A2 b = true ∧
      ∀ x : Fin n, C0 x = true → degIn H (VAll A1 A2 C0) x = 2 → H.adj x b = true) := by
  let V := VAll A1 A2 C0
  obtain ⟨x1, hx1C, hx1deg⟩ := hC2_ne
  obtain ⟨a1, ha1, hx1a1⟩ := hp.hC1 x1 hx1C
  obtain ⟨b1, hb1, hx1b1⟩ := hp.hC2 x1 hx1C
  have hne_ab1 : a1 ≠ b1 := fun heq => by
    subst heq; have := hp.disj12 a1 ha1; rw [this] at hb1; cases hb1
  have hx1_only : ∀ w, V w = true → H.adj x1 w = true → w = a1 ∨ w = b1 :=
    fun w hwV hw => degIn_two_neighbors_mem H V hx1deg
      (by simp [V, VAll, ha1]) hx1a1 (by simp [V, VAll, hb1]) hx1b1 hne_ab1 hwV hw
  -- Check if b1 is adjacent to all x ∈ C2
  match Classical.em (∀ x : Fin n, C0 x = true → degIn H V x = 2 → H.adj x b1 = true) with
  | Or.inl hall_b1 => exact Or.inr ⟨b1, hb1, hall_b1⟩
  | Or.inr hnot_b1 =>
    -- There exists x2 ∈ C2 not adjacent to b1!
    have hex2 : ∃ x2 : Fin n, C0 x2 = true ∧ degIn H V x2 = 2 ∧ H.adj x2 b1 = false := by
      match Classical.em (∃ x2 : Fin n, C0 x2 = true ∧ degIn H V x2 = 2 ∧ H.adj x2 b1 = false) with
      | Or.inl h => exact h
      | Or.inr hno =>
        exfalso; apply hnot_b1; intro x hxC hxdeg
        cases h : H.adj x b1 with
        | true => rfl
        | false => exact False.elim (hno ⟨x, hxC, hxdeg, h⟩)
    obtain ⟨x2, hx2C, hx2deg, hx2nb1⟩ := hex2
    have hne12 : x1 ≠ x2 := fun heq => by subst heq; rw [hx1b1] at hx2nb1; cases hx2nb1
    -- Common neighbor of (x1, x2) must be a1!
    have hx2a1 : H.adj x2 a1 = true := by
      obtain ⟨w, hwV, h1w, h2w⟩ := hp.hCommon x1 x2 (Or.inr (Or.inr (Or.inr ⟨hx1C, hx2C, hne12⟩)))
      rcases hx1_only w hwV h1w with rfl | rfl
      · exact h2w
      · rw [hx2nb1] at h2w; cases h2w
    obtain ⟨b2, hb2, hx2b2⟩ := hp.hC2 x2 hx2C
    have hne_ab2 : a1 ≠ b2 := fun heq => by
      subst heq; have := hp.disj12 a1 ha1; rw [this] at hb2; cases hb2
    have hx2_only : ∀ w, V w = true → H.adj x2 w = true → w = a1 ∨ w = b2 :=
      fun w hwV hw => degIn_two_neighbors_mem H V hx2deg
        (by simp [V, VAll, ha1]) hx2a1 (by simp [V, VAll, hb2]) hx2b2 hne_ab2 hwV hw
    have hne_b12 : b1 ≠ b2 := fun heq => by subst heq; rw [hx2b2] at hx2nb1; cases hx2nb1
    -- Now a1 is adjacent to EVERY x ∈ C2!
    left
    refine ⟨a1, ha1, fun x hxC hxdeg => ?_⟩
    by_cases hx1eq : x = x1
    · subst hx1eq; exact hx1a1
    · by_cases hx2eq : x = x2
      · subst hx2eq; exact hx2a1
      · -- Check if x is adj to b1; if not, common neighbor with x1 must be a1; else common neighbor with x2 must be a1!
        cases hxb1 : H.adj x b1 with
        | false =>
          obtain ⟨w, hwV, h1w, hxw⟩ := hp.hCommon x1 x (Or.inr (Or.inr (Or.inr ⟨hx1C, hxC, Ne.symm hx1eq⟩)))
          rcases hx1_only w hwV h1w with rfl | rfl
          · exact hxw
          · rw [hxb1] at hxw; cases hxw
        | true =>
          -- x has deg 2 and is adj to b1 ∈ A2, plus some a' ∈ A1, so x CANNOT be adj to b2 ≠ b1!
          obtain ⟨a', ha', hxa'⟩ := hp.hC1 x hxC
          have hne_a'b1 : a' ≠ b1 := fun heq => by
            subst heq; have := hp.disj12 a' ha'; rw [this] at hb1; cases hb1
          have hxnb2 : H.adj x b2 = false := by
            cases h : H.adj x b2 with
            | false => rfl
            | true =>
              rcases degIn_two_neighbors_mem H V hxdeg (by simp [V, VAll, ha']) hxa'
                (by simp [V, VAll, hb1]) hxb1 hne_a'b1 (by simp [V, VAll, hb2]) h with h1 | h2
              · subst h1; have := hp.disj12 b2 ha'; rw [this] at hb2; cases hb2
              · exact False.elim (hne_b12 h2.symm)
          obtain ⟨w, hwV, h2w, hxw⟩ := hp.hCommon x2 x (Or.inr (Or.inr (Or.inr ⟨hx2C, hxC, Ne.symm hx2eq⟩)))
          rcases hx2_only w hwV h2w with rfl | rfl
          · exact hxw
          · rw [hxnb2] at hxw; cases hxw

/-! ### Case 3: All `z ∈ A1 ∪ A2` have `deg ≥ 2`, all `x ∈ C0` have `deg ≥ 3`, some `x0 ∈ C0` has `deg = 3` -/

private theorem deg_three_neighbors {H : SimpleGraph n} (V : Fin n → Bool) (x0 : Fin n)
    (hdeg : degIn H V x0 = 3) :
    ∃ w1 w2 w3 : Fin n,
      V w1 = true ∧ V w2 = true ∧ V w3 = true ∧
      H.adj x0 w1 = true ∧ H.adj x0 w2 = true ∧ H.adj x0 w3 = true ∧
      w1 ≠ w2 ∧ w1 ≠ w3 ∧ w2 ≠ w3 ∧
      ∀ z : Fin n, V z = true → H.adj x0 z = true → z = w1 ∨ z = w2 ∨ z = w3 := by
  let P : Fin n → Bool := fun z => V z && H.adj x0 z
  have hcardP : cardBool P = 3 := by
    have : degIn H V x0 = cardBool P := by unfold degIn cardBool boolNat P; rfl
    omega
  obtain ⟨w1, hw1⟩ := (cardBool_pos_iff P).mp (by omega)
  let P1 : Fin n → Bool := fun z => P z && !(z == w1)
  have hcardP1 : cardBool P1 = 2 := by have h := cardBool_erase P w1 hw1; change cardBool P1 + 1 = cardBool P at h; omega
  obtain ⟨w2, hw2⟩ := (cardBool_pos_iff P1).mp (by omega)
  let P2 : Fin n → Bool := fun z => P1 z && !(z == w2)
  have hcardP2 : cardBool P2 = 1 := by have h := cardBool_erase P1 w2 hw2; change cardBool P2 + 1 = cardBool P1 at h; omega
  obtain ⟨w3, hw3⟩ := (cardBool_pos_iff P2).mp (by omega)
  simp only [P, Bool.and_eq_true] at hw1
  simp only [P1, P, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hw2
  simp only [P2, P1, P, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hw3
  refine ⟨w1, w2, w3, hw1.1, hw2.1.1, hw3.1.1.1, hw1.2, hw2.1.2, hw3.1.1.2,
    Ne.symm hw2.2, Ne.symm hw3.1.2, Ne.symm hw3.2, ?_⟩
  intro z hzV hxz
  by_cases h1 : z = w1
  · exact Or.inl h1
  · by_cases h2 : z = w2
    · exact Or.inr (Or.inl h2)
    · by_cases h3 : z = w3
      · exact Or.inr (Or.inr h3)
      · have hzP2 : P2 z = true := by
          simp [P2, P1, P, hzV, hxz, beq_false_of_ne h1, beq_false_of_ne h2]
        have hw3P2 : P2 w3 = true := by
          simp [P2, P1, P, hw3.1.1.1, hw3.1.1.2, beq_false_of_ne hw3.1.2, beq_false_of_ne hw3.2]
        have := cardBool_ge_two_of_ne P2 hzP2 hw3P2 h3
        omega

private theorem pair_total_case3 {H : SimpleGraph n} {A1 A2 C0 : Fin n → Bool}
    (hp : PairHyp H A1 A2 C0)
    (hge2_A1 : ∀ u, A1 u = true → degIn H (VAll A1 A2 C0) u ≥ 2)
    (hge2_A2 : ∀ v, A2 v = true → degIn H (VAll A1 A2 C0) v ≥ 2)
    (hge3_C0 : ∀ x, C0 x = true → degIn H (VAll A1 A2 C0) x ≥ 3)
    (hC3_ne : ∃ x : Fin n, C0 x = true ∧ degIn H (VAll A1 A2 C0) x = 3) :
    H.twoEdgesIn (VAll A1 A2 C0) ≥ 2 * (cardBool A1 + cardBool A2) + 4 * cardBool C0 := by
  let V := VAll A1 A2 C0
  obtain ⟨x0, hx0C, hx0deg⟩ := hC3_ne
  obtain ⟨w1, w2, w3, hVw1, hVw2, hVw3, hx1, hx2, hx3, hne12, hne13, hne23, hx0_only⟩ :=
    deg_three_neighbors V x0 hx0deg
  have hne_x1 : x0 ≠ w1 := fun heq => by subst heq; rw [H.loopless] at hx1; cases hx1
  have hne_x2 : x0 ≠ w2 := fun heq => by subst heq; rw [H.loopless] at hx2; cases hx2
  have hne_x3 : x0 ≠ w3 := fun heq => by subst heq; rw [H.loopless] at hx3; cases hx3
  -- Every z ∈ V \ {x0} has a common neighbor with x0 in V, hence is adjacent to w1, w2, or w3!
  have hall_w : ∀ z, V z = true → z ≠ x0 →
      H.adj w1 z = true ∨ H.adj w2 z = true ∨ H.adj w3 z = true := by
    intro z hzV hzx0
    have hcomm : ∃ w, V w = true ∧ H.adj z w = true ∧ H.adj x0 w = true := by
      cases h1 : A1 z with
      | true => exact hp.hCommon z x0 (Or.inr (Or.inl ⟨h1, hx0C⟩))
      | false =>
        cases h2 : A2 z with
        | true => exact hp.hCommon z x0 (Or.inr (Or.inr (Or.inl ⟨h2, hx0C⟩)))
        | false =>
          have h3 : C0 z = true := by simp only [V, VAll, h1, h2, Bool.false_or] at hzV; exact hzV
          exact hp.hCommon z x0 (Or.inr (Or.inr (Or.inr ⟨h3, hx0C, hzx0⟩)))
    obtain ⟨w, hwV, hzw, hx0w⟩ := hcomm
    rcases hx0_only w hwV hx0w with rfl | rfl | rfl
    · left; rw [H.symm]; exact hzw
    · right; left; rw [H.symm]; exact hzw
    · right; right; rw [H.symm]; exact hzw
  -- Inside {w1, w2, w3}, each w_i is adjacent to at least one other w_j, so their internal degree sum is >= 4!
  have hw1_in : (if H.adj w1 w2 then 1 else 0) + (if H.adj w1 w3 then 1 else 0) ≥ 1 := by
    rcases hall_w w1 hVw1 (Ne.symm hne_x1) with h | h | h
    · rw [H.loopless] at h; cases h
    · rw [H.symm] at h; simp [h]
    · rw [H.symm] at h; simp [h]
  have hw2_in : (if H.adj w2 w1 then 1 else 0) + (if H.adj w2 w3 then 1 else 0) ≥ 1 := by
    rcases hall_w w2 hVw2 (Ne.symm hne_x2) with h | h | h
    · rw [H.symm] at h; simp [h]
    · rw [H.loopless] at h; cases h
    · rw [H.symm] at h; simp [h]
  have hw3_in : (if H.adj w3 w1 then 1 else 0) + (if H.adj w3 w2 then 1 else 0) ≥ 1 := by
    rcases hall_w w3 hVw3 (Ne.symm hne_x3) with h | h | h
    · rw [H.symm] at h; simp [h]
    · rw [H.symm] at h; simp [h]
    · rw [H.loopless] at h; cases h
  -- Note: sum of internal degrees on 3 vertices is even and >= 3, hence >= 4!
  have hw_in_sum :
      ((if H.adj w1 w2 then 1 else 0) + (if H.adj w1 w3 then 1 else 0)) +
      ((if H.adj w2 w1 then 1 else 0) + (if H.adj w2 w3 then 1 else 0)) +
      ((if H.adj w3 w1 then 1 else 0) + (if H.adj w3 w2 then 1 else 0)) ≥ 4 := by
    rw [H.symm w2 w1, H.symm w3 w1, H.symm w3 w2] at *
    cases h12 : H.adj w1 w2 <;> cases h13 : H.adj w1 w3 <;> cases h23 : H.adj w2 w3 <;> simp [h12, h13, h23] at hw1_in hw2_in hw3_in ⊢
  -- Hence deg_V(w1) + deg_V(w2) + deg_V(w3) >= cardBool V + 3!
  have hdeg_w : degIn H V w1 + degIn H V w2 + degIn H V w3 ≥ cardBool V + 3 := by
    let W : Fin n → Bool := fun z => (z == w1) || (z == w2) || (z == w3)
    have hcardV : cardBool V = cardBool (fun z => V z && !W z && !(z == x0)) + 4 := by
      -- x0, w1, w2, w3 are 4 distinct elements of V
      have hVx0 : V x0 = true := by simp [V, VAll, hx0C]
      have h1 := cardBool_erase V x0 hVx0
      let V1 := fun z => V z && !(z == x0)
      have hV1w1 : V1 w1 = true := by simp [V1, hVw1, beq_false_of_ne (Ne.symm hne_x1)]
      have h2 := cardBool_erase V1 w1 hV1w1
      let V2 := fun z => V1 z && !(z == w1)
      have hV2w2 : V2 w2 = true := by simp [V2, V1, hVw2, beq_false_of_ne (Ne.symm hne_x2), beq_false_of_ne (Ne.symm hne12)]
      have h3 := cardBool_erase V2 w2 hV2w2
      let V3 := fun z => V2 z && !(z == w2)
      have hV3w3 : V3 w3 = true := by
        simp [V3, V2, V1, hVw3, beq_false_of_ne (Ne.symm hne_x3), beq_false_of_ne (Ne.symm hne13), beq_false_of_ne (Ne.symm hne23)]
      have h4 := cardBool_erase V3 w3 hV3w3
      have heq : (fun z => V3 z && !(z == w3)) = (fun z => V z && !W z && !(z == x0)) := by
        funext z; simp only [V3, V2, V1, W]
        cases V z <;> cases (z == x0) <;> cases (z == w1) <;> cases (z == w2) <;> cases (z == w3) <;> rfl
      rw [heq] at h4
      change cardBool V1 + 1 = cardBool V at h1
      change cardBool V2 + 1 = cardBool V1 at h2
      change cardBool V3 + 1 = cardBool V2 at h3
      omega
    -- Sum (adj w1 z + adj w2 z + adj w3 z) over z ∈ V
    have hsum_w : degIn H V w1 + degIn H V w2 + degIn H V w3 =
        sumFin (fun z => if V z then
          (if H.adj w1 z then 1 else 0) + (if H.adj w2 z then 1 else 0) + (if H.adj w3 z then 1 else 0)
        else 0) := by
      unfold degIn
      rw [← sumFin_add, ← sumFin_add]
      apply sumFin_congr; intro z
      cases V z <;> simp
    rw [hsum_w]
    -- Compare pointwise against: 1 on V \ (W ∪ {x0}), 3 on x0, internal deg on w1,w2,w3!
    let f : Fin n → Nat := fun z =>
      if z == x0 then 3
      else if z == w1 then (if H.adj w2 w1 then 1 else 0) + (if H.adj w3 w1 then 1 else 0)
      else if z == w2 then (if H.adj w1 w2 then 1 else 0) + (if H.adj w3 w2 then 1 else 0)
      else if z == w3 then (if H.adj w1 w3 then 1 else 0) + (if H.adj w2 w3 then 1 else 0)
      else if V z then 1 else 0
    have hle : sumFin f ≤ sumFin (fun z => if V z then
          (if H.adj w1 z then 1 else 0) + (if H.adj w2 z then 1 else 0) + (if H.adj w3 z then 1 else 0)
        else 0) := by
      apply sumFin_le; intro z
      by_cases hzx0 : z = x0
      · subst hzx0
        have hVx0 : V z = true := by simp [V, VAll, hx0C]
        have h1 : H.adj w1 z = true := by rw [H.symm]; exact hx1
        have h2 : H.adj w2 z = true := by rw [H.symm]; exact hx2
        have h3 : H.adj w3 z = true := by rw [H.symm]; exact hx3
        simp [f, hVx0, h1, h2, h3]
      · by_cases hzw1 : z = w1
        · subst hzw1
          simp [f, hVw1, hzx0, H.loopless]
        · by_cases hzw2 : z = w2
          · subst hzw2
            simp [f, hVw2, hzx0, hzw1, H.loopless]
          · by_cases hzw3 : z = w3
            · subst hzw3
              simp [f, hVw3, hzx0, hzw1, hzw2, H.loopless]
            · simp only [f, beq_false_of_ne hzx0, beq_false_of_ne hzw1, beq_false_of_ne hzw2, beq_false_of_ne hzw3,
                Bool.false_eq_true, ↓reduceIte]
              cases hzV : V z with
              | false => simp
              | true =>
                simp only [↓reduceIte]
                rcases hall_w z hzV hzx0 with h1 | h2 | h3
                · simp [h1]; omega
                · simp [h2]; omega
                · simp [h3]
    have hsum_f : sumFin f = cardBool (fun z => V z && !W z && !(z == x0)) + 3 +
        ((if H.adj w2 w1 then 1 else 0) + (if H.adj w3 w1 then 1 else 0)) +
        ((if H.adj w1 w2 then 1 else 0) + (if H.adj w3 w2 then 1 else 0)) +
        ((if H.adj w1 w3 then 1 else 0) + (if H.adj w2 w3 then 1 else 0)) := by
      have hf_eq : ∀ z, f z =
          boolNat (V z && !W z && !(z == x0)) +
          (if z == x0 then 3 else 0) +
          (if z == w1 then (if H.adj w2 w1 then 1 else 0) + (if H.adj w3 w1 then 1 else 0) else 0) +
          (if z == w2 then (if H.adj w1 w2 then 1 else 0) + (if H.adj w3 w2 then 1 else 0) else 0) +
          (if z == w3 then (if H.adj w1 w3 then 1 else 0) + (if H.adj w2 w3 then 1 else 0) else 0) := by
        intro z
        by_cases hzx0 : z = x0
        · subst hzx0; simp [f, boolNat, beq_false_of_ne hne_x1, beq_false_of_ne hne_x2, beq_false_of_ne hne_x3]
        · by_cases hzw1 : z = w1
          · subst hzw1; simp [f, W, boolNat, hzx0, hne12, hne13]
          · by_cases hzw2 : z = w2
            · subst hzw2; simp [f, W, boolNat, hzx0, hzw1, hne23]
            · by_cases hzw3 : z = w3
              · subst hzw3; simp [f, W, boolNat, hzx0, hzw1, hzw2]
              · simp only [f, W, boolNat, beq_false_of_ne hzx0, beq_false_of_ne hzw1, beq_false_of_ne hzw2, beq_false_of_ne hzw3,
                  Bool.false_or, Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      rw [sumFin_congr f _ hf_eq, sumFin_add, sumFin_add, sumFin_add, sumFin_add,
          sumFin_single x0 _, sumFin_single w1 _, sumFin_single w2 _, sumFin_single w3 _]
      rfl
    omega
  -- Now bound sum of degrees over V \ {w1, w2, w3}:
  -- Every vertex in A1 ∪ A2 has deg >= 2; every vertex in C3 has deg >= 3; every vertex in C0 \ C3 has deg >= 4!
  let W : Fin n → Bool := fun z => (z == w1) || (z == w2) || (z == w3)
  have hW_sub : ∀ z, W z = true → V z = true := by
    intro z hz; simp only [W, Bool.or_eq_true, beq_iff_eq] at hz
    rcases hz with (rfl | rfl) | rfl
    · exact hVw1
    · exact hVw2
    · exact hVw3
  let C3 : Fin n → Bool := fun x => C0 x && (degIn H V x == 3)
  let C4 : Fin n → Bool := fun x => C0 x && !C3 x
  -- Since x0 ∈ C0 has >= 1 neighbor in A1 and >= 1 in A2, at most 1 of {w1, w2, w3} is in C0!
  have hW_C0_le_one : cardBool (fun z => C0 z && W z) ≤ 1 := by
    obtain ⟨u1, hu1A1, hx0u1⟩ := hp.hC1 x0 hx0C
    obtain ⟨v1, hv1A2, hx0v1⟩ := hp.hC2 x0 hx0C
    have hu1W : W u1 = true := by
      rcases hx0_only u1 (by simp [V, VAll, hu1A1]) hx0u1 with rfl | rfl | rfl <;> simp [W]
    have hv1W : W v1 = true := by
      rcases hx0_only v1 (by simp [V, VAll, hv1A2]) hx0v1 with rfl | rfl | rfl <;> simp [W]
    have hne_uv : u1 ≠ v1 := fun heq => by
      subst heq; have := hp.disj12 u1 hu1A1; rw [this] at hv1A2; cases hv1A2
    have hcardW : cardBool W = 3 := by
      have h1 : W = (fun z => ((z == w1) || (z == w2)) || (z == w3)) := rfl
      rw [h1, cardBool_insert _ w3 (by simp [beq_false_of_ne (Ne.symm hne13), beq_false_of_ne (Ne.symm hne23)])]
      rw [cardBool_insert _ w2 (by simp [beq_false_of_ne (Ne.symm hne12)])]
      unfold cardBool boolNat; rw [sumFin_single w1 1]
    have hnotC : cardBool (fun z => !C0 z && W z) ≥ 2 :=
      cardBool_ge_two_of_ne (fun z => !C0 z && W z)
        (by simp [hp.disj1C u1 hu1A1, hu1W]) (by simp [hp.disj2C v1 hv1A2, hv1W]) hne_uv
    have hsplitW : cardBool W = cardBool (fun z => C0 z && W z) + cardBool (fun z => !C0 z && W z) := by
      rw [← cardBool_disjoint_or]
      · apply cardBool_eq_of_iff; intro z; cases C0 z <;> cases W z <;> rfl
      · intro z hz; simp only [Bool.and_eq_true] at hz; simp [hz.1]
    omega
  -- Sum over V = sum over W + sum over (V \ W)
  rw [← sum_degIn_self_eq_twoEdgesIn H V, sum_split_subset V W (degIn H V) hW_sub]
  have hsumW : sumFin (fun z => if W z then degIn H V z else 0) =
      degIn H V w1 + degIn H V w2 + degIn H V w3 := by
    have hcongr : ∀ z, (if W z then degIn H V z else 0) =
        (if z == w1 then degIn H V w1 else 0) +
        (if z == w2 then degIn H V w2 else 0) +
        (if z == w3 then degIn H V w3 else 0) := by
      intro z
      by_cases h1 : z = w1
      · subst h1; simp [W, beq_false_of_ne hne12, beq_false_of_ne hne13]
      · by_cases h2 : z = w2
        · subst h2; simp [W, beq_false_of_ne h1, beq_false_of_ne hne23]
        · by_cases h3 : z = w3
          · subst h3; simp [W, beq_false_of_ne h1, beq_false_of_ne h2]
          · simp [W, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3]
    rw [sumFin_congr _ _ hcongr, sumFin_add, sumFin_add,
        sumFin_single w1 _, sumFin_single w2 _, sumFin_single w3 _]
  -- Lower bound each vertex in V \ W:
  -- 2 on U12 \ W, 3 on C3 \ W, 4 on C4 \ W
  have hsum_rem : sumFin (fun z => if V z && !W z then degIn H V z else 0) ≥
      2 * cardBool (fun z => U12 A1 A2 z && !W z) +
      3 * cardBool (fun z => C3 z && !W z) +
      4 * cardBool (fun z => C4 z && !W z) := by
    have hpt : ∀ z, (if V z && !W z then degIn H V z else 0) ≥
        (if U12 A1 A2 z && !W z then 2 else 0) +
        (if C3 z && !W z then 3 else 0) +
        (if C4 z && !W z then 4 else 0) := by
      intro z
      cases hw : W z with
      | true => simp
      | false =>
        simp only [Bool.not_false, Bool.and_true]
        cases h1 : A1 z with
        | true =>
          have hc := hp.disj1C z h1
          have h2 := hp.disj12 z h1
          have hVz : V z = true := by simp [V, VAll, h1]
          have hUz : U12 A1 A2 z = true := by simp [U12, h1]
          have hC3z : C3 z = false := by simp [C3, hc]
          have hC4z : C4 z = false := by simp [C4, hc]
          simp only [hVz, hUz, hC3z, hC4z, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          exact hge2_A1 z h1
        | false =>
          cases h2 : A2 z with
          | true =>
            have hc := hp.disj2C z h2
            have hVz : V z = true := by simp [V, VAll, h2]
            have hUz : U12 A1 A2 z = true := by simp [U12, h2]
            have hC3z : C3 z = false := by simp [C3, hc]
            have hC4z : C4 z = false := by simp [C4, hc]
            simp only [hVz, hUz, hC3z, hC4z, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            exact hge2_A2 z h2
          | false =>
            have hUz : U12 A1 A2 z = false := by simp [U12, h1, h2]
            cases hc : C0 z with
            | false =>
              have hVz : V z = false := by simp [V, VAll, h1, h2, hc]
              have hC3z : C3 z = false := by simp [C3, hc]
              have hC4z : C4 z = false := by simp [C4, hc]
              simp [hVz, hUz, hC3z, hC4z]
            | true =>
              have hVz : V z = true := by simp [V, VAll, hc]
              cases hc3 : C3 z with
              | true =>
                have hC4z : C4 z = false := by simp [C4, hc3]
                simp only [hVz, hUz, hC4z, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero]
                exact hge3_C0 z hc
              | false =>
                have hC4z : C4 z = true := by simp [C4, hc, hc3]
                simp only [hVz, hUz, hC4z, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
                have hge3 : degIn H V z ≥ 3 := hge3_C0 z hc
                have hne3 : degIn H V z ≠ 3 := fun heq => by
                  have : C3 z = true := by simp [C3, hc, heq]
                  rw [this] at hc3; cases hc3
                omega
    have hsum_le := sumFin_le _ _ hpt
    rw [sumFin_add, sumFin_add] at hsum_le
    have hc1 : sumFin (fun z => if U12 A1 A2 z && !W z then 2 else 0) =
        2 * cardBool (fun z => U12 A1 A2 z && !W z) := by
      unfold cardBool; rw [← sumFin_mul_left]; apply sumFin_congr; intro z
      cases h : (U12 A1 A2 z && !W z) <;> simp [boolNat, h]
    have hc2 : sumFin (fun z => if C3 z && !W z then 3 else 0) =
        3 * cardBool (fun z => C3 z && !W z) := by
      unfold cardBool; rw [← sumFin_mul_left]; apply sumFin_congr; intro z
      cases h : (C3 z && !W z) <;> simp [boolNat, h]
    have hc3 : sumFin (fun z => if C4 z && !W z then 4 else 0) =
        4 * cardBool (fun z => C4 z && !W z) := by
      unfold cardBool; rw [← sumFin_mul_left]; apply sumFin_congr; intro z
      cases h : (C4 z && !W z) <;> simp [boolNat, h]
    omega
  -- Cardinality relations:
  have hcardV : cardBool V = cardBool A1 + cardBool A2 + cardBool C0 := by
    have h1 : cardBool V = cardBool (U12 A1 A2) + cardBool C0 := cardBool_disjoint_or (U12 A1 A2) C0 (disj_U12_C0 hp)
    have h2 : cardBool (U12 A1 A2) = cardBool A1 + cardBool A2 := cardBool_disjoint_or A1 A2 hp.disj12
    omega
  have hcardW : cardBool W = 3 := by
    have h1 : W = (fun z => ((z == w1) || (z == w2)) || (z == w3)) := rfl
    rw [h1, cardBool_insert _ w3 (by simp [beq_false_of_ne (Ne.symm hne13), beq_false_of_ne (Ne.symm hne23)])]
    rw [cardBool_insert _ w2 (by simp [beq_false_of_ne (Ne.symm hne12)])]
    unfold cardBool boolNat; rw [sumFin_single w1 1]
  have hU_split : cardBool (U12 A1 A2) =
      cardBool (fun z => U12 A1 A2 z && W z) + cardBool (fun z => U12 A1 A2 z && !W z) := by
    rw [← cardBool_disjoint_or]
    · apply cardBool_eq_of_iff; intro z; cases U12 A1 A2 z <;> cases W z <;> rfl
    · intro z hz; simp only [Bool.and_eq_true] at hz; simp [hz.2]
  have hC0_split : cardBool C0 =
      cardBool (fun z => C0 z && W z) + cardBool (fun z => C3 z && !W z) + cardBool (fun z => C4 z && !W z) := by
    have h1 : cardBool C0 = cardBool (fun z => C0 z && W z) + cardBool (fun z => C0 z && !W z) := by
      rw [← cardBool_disjoint_or]
      · apply cardBool_eq_of_iff; intro z; cases C0 z <;> cases W z <;> rfl
      · intro z hz; simp only [Bool.and_eq_true] at hz; simp [hz.2]
    have h2 : cardBool (fun z => C0 z && !W z) =
        cardBool (fun z => C3 z && !W z) + cardBool (fun z => C4 z && !W z) := by
      rw [← cardBool_disjoint_or]
      · apply cardBool_eq_of_iff; intro z; simp only [C3, C4]
        cases C0 z <;> cases (degIn H V z == 3) <;> cases W z <;> rfl
      · intro z hz; simp only [C3, C4, Bool.and_eq_true] at hz ⊢; simp [hz.1]
    omega
  have hW_split : cardBool W =
      cardBool (fun z => U12 A1 A2 z && W z) + cardBool (fun z => C0 z && W z) := by
    rw [← cardBool_disjoint_or]
    · apply cardBool_eq_of_iff; intro z
      cases hw : W z with
      | false => simp [Bool.and_false]
      | true =>
        have hVz := hW_sub z hw
        simp only [V, VAll] at hVz
        simp only [U12, Bool.and_true]
        cases h1 : A1 z <;> cases h2 : A2 z <;> cases h3 : C0 z <;> simp [h1, h2, h3] at hVz ⊢
    · intro z hz; simp only [Bool.and_eq_true] at hz
      have := disj_U12_C0 hp z hz.1; simp [this]
  have hcardU12 : cardBool (U12 A1 A2) = cardBool A1 + cardBool A2 :=
    cardBool_disjoint_or A1 A2 hp.disj12
  have ha1 := hp.card1
  have ha2 := hp.card2
  -- Notice: if |C3 \ W| <= |C0| - |C0 ∩ W| (always true!), and we ALSO know:
  -- If |C0 ∩ W| = 0, then U12 ∩ W = 3, so sum >= (a1+a2+c+3) + 2(a1+a2-3) + 3|C3| + 4(c-|C3|)
  --   = 2(a1+a2) + 4c + (a1+a2 - 3 + c - |C3|) >= 2(a1+a2) + 4c + 1!
  -- If |C0 ∩ W| = 1, then U12 ∩ W = 2, so sum >= (a1+a2+c+3) + 2(a1+a2-2) + 3|C3\W| + 4|C4\W|
  --   and |C3\W| + |C4\W| = c - 1, so 3|C3\W| + 4|C4\W| >= 3(c - 1) = 3c - 3!
  --   Total >= (a1+a2+c+3) + 2(a1+a2) - 4 + 3c - 3 = 3(a1+a2) + 4c - 4 = 2(a1+a2) + 4c + (a1+a2 - 4) >= 2(a1+a2) + 4c!!
  -- WAIT A SECOND!! We don't even need C3 vs C4! Just 3*(|C3\W| + |C4\W|) ALREADY gives >= 2(a1+a2) + 4c!!
  omega

/-! ### Main Theorem P3 (Unconditional): `twoEdgesIn (VAll) ≥ 2(|A1| + |A2|) + 4|C0|` -/

theorem pair_total_ge_two_sum {H : SimpleGraph n} {A1 A2 C0 : Fin n → Bool}
    (hp : PairHyp H A1 A2 C0) :
    H.twoEdgesIn (VAll A1 A2 C0) ≥ 2 * (cardBool A1 + cardBool A2) + 4 * cardBool C0 := by
  let V := VAll A1 A2 C0
  -- Case 1a: some u ∈ A1 has deg_V(u) = 1
  match Classical.em (∃ u : Fin n, A1 u = true ∧ degIn H V u = 1) with
  | Or.inl h1 => exact pair_total_case1_left hp h1
  | Or.inr hno1 =>
    have hge2_A1 : ∀ u, A1 u = true → degIn H V u ≥ 2 := by
      intro u hu
      have hge1 : degIn H V u ≥ 1 := by
        obtain ⟨w, hwA1, huw⟩ := hp.hA1 u hu
        exact (degIn_pos_iff H V u).mpr ⟨w, by simp [V, VAll, hwA1], huw⟩
      have hne1 : degIn H V u ≠ 1 := fun heq => hno1 ⟨u, hu, heq⟩
      omega
    -- Case 1b: some v ∈ A2 has deg_V(v) = 1 (by symmetry!)
    match Classical.em (∃ v : Fin n, A2 v = true ∧ degIn H V v = 1) with
    | Or.inl h2 =>
      have hsym := pairHyp_symm hp
      have hVeq : VAll A2 A1 C0 = V := by
        funext z; unfold V VAll; cases A1 z <;> cases A2 z <;> cases C0 z <;> rfl
      have h2' : ∃ v : Fin n, A2 v = true ∧ degIn H (VAll A2 A1 C0) v = 1 := by rw [hVeq]; exact h2
      have hres := pair_total_case1_left hsym h2'
      rw [hVeq] at hres
      change H.twoEdgesIn V ≥ 2 * (cardBool A1 + cardBool A2) + 4 * cardBool C0
      omega
    | Or.inr hno2 =>
      have hge2_A2 : ∀ v, A2 v = true → degIn H V v ≥ 2 := by
        intro v hv
        have hge1 : degIn H V v ≥ 1 := by
          obtain ⟨w, hwA2, hvw⟩ := hp.hA2 v hv
          exact (degIn_pos_iff H V v).mpr ⟨w, by simp [V, VAll, hwA2], hvw⟩
        have hne1 : degIn H V v ≠ 1 := fun heq => hno2 ⟨v, hv, heq⟩
        omega
      -- Case 2: some x ∈ C0 has deg_V(x) = 2
      match Classical.em (∃ x : Fin n, C0 x = true ∧ degIn H V x = 2) with
      | Or.inl hC2 =>
        rcases exists_common_neighbor_C2 hp hC2 with ha_all | hb_all
        · exact pair_total_case2_left hp hge2_A1 ha_all hC2
        · have hsym := pairHyp_symm hp
          have hVeq : VAll A2 A1 C0 = V := by
            funext z; unfold V VAll; cases A1 z <;> cases A2 z <;> cases C0 z <;> rfl
          have hge2_A2' : ∀ v, A2 v = true → degIn H (VAll A2 A1 C0) v ≥ 2 := by rw [hVeq]; exact hge2_A2
          have hb_all' : ∃ b : Fin n, A2 b = true ∧
              ∀ x : Fin n, C0 x = true → degIn H (VAll A2 A1 C0) x = 2 → H.adj x b = true := by
            rw [hVeq]; exact hb_all
          have hC2' : ∃ x : Fin n, C0 x = true ∧ degIn H (VAll A2 A1 C0) x = 2 := by rw [hVeq]; exact hC2
          have hres := pair_total_case2_left hsym hge2_A2' hb_all' hC2'
          rw [hVeq] at hres
          change H.twoEdgesIn V ≥ 2 * (cardBool A1 + cardBool A2) + 4 * cardBool C0
          omega
      | Or.inr hnoC2 =>
        have hge3_C0 : ∀ x, C0 x = true → degIn H V x ≥ 3 := by
          intro x hx
          have hge2 : degIn H V x ≥ 2 := by
            rw [degIn_VAll_split hp x]
            have h1 := (degIn_pos_iff H A1 x).mpr (hp.hC1 x hx)
            have h2 := (degIn_pos_iff H A2 x).mpr (hp.hC2 x hx)
            omega
          have hne2 : degIn H V x ≠ 2 := fun heq => hnoC2 ⟨x, hx, heq⟩
          omega
        -- Case 3: some x ∈ C0 has deg_V(x) = 3
        match Classical.em (∃ x : Fin n, C0 x = true ∧ degIn H V x = 3) with
        | Or.inl hC3 => exact pair_total_case3 hp hge2_A1 hge2_A2 hge3_C0 hC3
        | Or.inr hnoC3 =>
          -- Case 4: all x ∈ C0 have deg_V(x) >= 4!
          rw [← sum_degIn_self_eq_twoEdgesIn H V]
          have hpt : ∀ z, (if V z then degIn H V z else 0) ≥
              (if A1 z then 2 else 0) + (if A2 z then 2 else 0) + (if C0 z then 4 else 0) := by
            intro z
            cases h1 : A1 z with
            | true =>
              have h2 := hp.disj12 z h1
              have hc := hp.disj1C z h1
              have hVz : V z = true := by simp [V, VAll, h1]
              simp only [hVz, h2, hc, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
              exact hge2_A1 z h1
            | false =>
              cases h2 : A2 z with
              | true =>
                have hc := hp.disj2C z h2
                have hVz : V z = true := by simp [V, VAll, h2]
                simp only [hVz, hc, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero]
                exact hge2_A2 z h2
              | false =>
                cases hc : C0 z with
                | false =>
                  have hVz : V z = false := by simp [V, VAll, h1, h2, hc]
                  simp [hVz]
                | true =>
                  have hVz : V z = true := by simp [V, VAll, hc]
                  simp only [hVz, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
                  have hge3 := hge3_C0 z hc
                  have hne3 : degIn H V z ≠ 3 := fun heq => hnoC3 ⟨z, hc, heq⟩
                  omega
          have hsum_le := sumFin_le _ _ hpt
          rw [sumFin_add, sumFin_add] at hsum_le
          have hc1 : sumFin (fun z => if A1 z then 2 else 0) = 2 * cardBool A1 := by
            unfold cardBool; rw [← sumFin_mul_left]; apply sumFin_congr; intro z; cases A1 z <;> simp [boolNat]
          have hc2 : sumFin (fun z => if A2 z then 2 else 0) = 2 * cardBool A2 := by
            unfold cardBool; rw [← sumFin_mul_left]; apply sumFin_congr; intro z; cases A2 z <;> simp [boolNat]
          have hc3 : sumFin (fun z => if C0 z then 4 else 0) = 4 * cardBool C0 := by
            unfold cardBool; rw [← sumFin_mul_left]; apply sumFin_congr; intro z; cases C0 z <;> simp [boolNat]
          omega

/-! ### Main Theorem P1 (Unconditional): `effCross ≥ 4 * |C0| + 4` -/

theorem pair_eff_ge_four {H : SimpleGraph n} {A1 A2 C0 : Fin n → Bool}
    (hp : PairHyp H A1 A2 C0) :
    2 * H.crossEdges A1 A2 + 2 * H.crossEdges C0 (U12 A1 A2) + H.twoEdgesIn C0 ≥
      4 * cardBool C0 + 4 := by
  let V := VAll A1 A2 C0
  have hCU := crossEdges_C0_U12_ge_two_card hp
  have hevenC0 := twoEdgesIn_even H C0
  by_cases h12 : H.crossEdges A1 A2 ≥ 2
  · omega
  · by_cases h12_1 : H.crossEdges A1 A2 = 1
    · -- crossEdges A1 A2 = 1: unique edge (u0, v0) between A1 and A2
      by_cases hmore : 2 * H.crossEdges C0 (U12 A1 A2) + H.twoEdgesIn C0 ≥ 4 * cardBool C0 + 2
      · omega
      · exfalso
        have heqCU : H.crossEdges C0 (U12 A1 A2) = 2 * cardBool C0 := by omega
        have heqC0 : H.twoEdgesIn C0 = 0 := by omega
        -- Find the unique edge (u0, v0) between A1 and A2
        have hex0 : ∃ u0 : Fin n, A1 u0 = true ∧ 0 < degIn H A2 u0 := by
          have hpos : 0 < H.crossEdges A1 A2 := by omega
          rw [← sum_degIn_eq_crossEdges H A1 A2] at hpos
          have h0 : sumFin (fun u => if A1 u then 0 else 0) = 0 := by
            rw [sumFin_congr _ (fun _ => 0) (fun u => by cases A1 u <;> rfl), sumFin_const, Nat.mul_zero]
          have hpos' : sumFin (fun u => if A1 u then 0 else 0) < sumFin (fun u => if A1 u then degIn H A2 u else 0) := by omega
          exact exists_of_sum_gt A1 (fun _ => 0) (degIn H A2) (fun _ _ => Nat.zero_le _) hpos'
        obtain ⟨u0, hu0A1, hu0pos⟩ := hex0
        obtain ⟨v0, hv0A2, hu0v0⟩ := (degIn_pos_iff H A2 u0).mp hu0pos
        -- Any edge between A1 and A2 must be (u0, v0)!
        have huniq_e : ∀ u v, A1 u = true → A2 v = true → H.adj u v = true → u = u0 ∧ v = v0 := by
          intro u v hu hv huv
          by_cases h : u = u0 ∧ v = v0
          · exact h
          · -- Two distinct pairs in A1 × A2 with adj = true gives crossEdges >= 2!
            have hge2 : H.crossEdges A1 A2 ≥ 2 := by
              by_cases hu_eq : u = u0
              · subst hu_eq
                have hne_v : v ≠ v0 := fun heq => h ⟨rfl, heq⟩
                have hdeg2 := degIn_ge_two_of_ne H A2 hv huv hv0A2 hu0v0 hne_v
                rw [← sum_degIn_eq_crossEdges H A1 A2]
                have hge := sumFin_ge_at (fun x => if A1 x then degIn H A2 x else 0) u
                simp only [hu, ↓reduceIte] at hge
                omega
              · rw [← sum_degIn_eq_crossEdges H A1 A2]
                have h1 : 1 ≤ degIn H A2 u := (degIn_pos_iff H A2 u).mpr ⟨v, hv, huv⟩
                have h2 : 1 ≤ degIn H A2 u0 := (degIn_pos_iff H A2 u0).mpr ⟨v0, hv0A2, hu0v0⟩
                have hsplit := sum_split_subset A1 (fun x => x == u) (degIn H A2)
                  (fun x hx => by have := eq_of_beq hx; subst this; exact hu)
                rw [hsplit]
                have hleft : sumFin (fun x => if x == u then degIn H A2 x else 0) = degIn H A2 u := by
                  have hcongr : ∀ x, (if x == u then degIn H A2 x else 0) = (if x == u then degIn H A2 u else 0) := by
                    intro x; by_cases hx : x = u
                    · subst hx; simp
                    · simp [beq_false_of_ne hx]
                  rw [sumFin_congr _ _ hcongr, sumFin_single u _]
                have hright := sumFin_ge_at (fun x => if A1 x && !(x == u) then degIn H A2 x else 0) u0
                simp only [hu0A1, beq_false_of_ne (Ne.symm hu_eq), Bool.not_false, Bool.and_self, ↓reduceIte] at hright
                omega
            omega
        -- Every x ∈ C0 has degIn A1 x = 1, degIn A2 x = 1, and no edges in C0!
        have hdegC_1 : ∀ x, C0 x = true → degIn H A1 x = 1 := by
          intro x hx
          have hge1 := (degIn_pos_iff H A1 x).mpr (hp.hC1 x hx)
          by_cases hgt1 : degIn H A1 x > 1
          · have hlt : 2 * cardBool C0 < H.crossEdges C0 (U12 A1 A2) := by
              rw [← sum_degIn_eq_crossEdges]
              have h2c : 2 * cardBool C0 = sumFin (fun y => if C0 y then 2 else 0) := by
                unfold cardBool; rw [← sumFin_mul_left]; apply sumFin_congr; intro y; cases C0 y <;> simp [boolNat]
              rw [h2c]
              apply sumFin_gt_of_exists _ _ _ x
              · simp only [hx, ↓reduceIte]
                rw [show U12 A1 A2 = (fun v => A1 v || A2 v) from rfl, degIn_disjoint_or H A1 A2 hp.disj12 x]
                have := (degIn_pos_iff H A2 x).mpr (hp.hC2 x hx); omega
              · intro y; cases hy : C0 y with
                | false => simp
                | true =>
                  simp only [↓reduceIte]
                  rw [show U12 A1 A2 = (fun v => A1 v || A2 v) from rfl, degIn_disjoint_or H A1 A2 hp.disj12 y]
                  have := (degIn_pos_iff H A1 y).mpr (hp.hC1 y hy)
                  have := (degIn_pos_iff H A2 y).mpr (hp.hC2 y hy); omega
            omega
          · omega
        have hdegC_2 : ∀ x, C0 x = true → degIn H A2 x = 1 := by
          intro x hx
          have hge1 := (degIn_pos_iff H A2 x).mpr (hp.hC2 x hx)
          by_cases hgt1 : degIn H A2 x > 1
          · have hlt : 2 * cardBool C0 < H.crossEdges C0 (U12 A1 A2) := by
              rw [← sum_degIn_eq_crossEdges]
              have h2c : 2 * cardBool C0 = sumFin (fun y => if C0 y then 2 else 0) := by
                unfold cardBool; rw [← sumFin_mul_left]; apply sumFin_congr; intro y; cases C0 y <;> simp [boolNat]
              rw [h2c]
              apply sumFin_gt_of_exists _ _ _ x
              · simp only [hx, ↓reduceIte]
                rw [show U12 A1 A2 = (fun v => A1 v || A2 v) from rfl, degIn_disjoint_or H A1 A2 hp.disj12 x]
                have := (degIn_pos_iff H A1 x).mpr (hp.hC1 x hx); omega
              · intro y; cases hy : C0 y with
                | false => simp
                | true =>
                  simp only [↓reduceIte]
                  rw [show U12 A1 A2 = (fun v => A1 v || A2 v) from rfl, degIn_disjoint_or H A1 A2 hp.disj12 y]
                  have := (degIn_pos_iff H A1 y).mpr (hp.hC1 y hy)
                  have := (degIn_pos_iff H A2 y).mpr (hp.hC2 y hy); omega
            omega
          · omega
        have hnoC0 : ∀ x y, C0 x = true → C0 y = true → H.adj x y = false := by
          intro x y hx hy
          cases ha : H.adj x y with
          | false => rfl
          | true =>
            have hge1 := sumFin_ge_at (fun u => sumFin (fun v => if C0 u && C0 v && H.adj u v then 1 else 0)) x
            simp only [hx] at hge1
            have hge2 := sumFin_ge_at (fun v => if true && C0 v && H.adj x v then 1 else 0) y
            simp only [hy, ha, Bool.and_self, ↓reduceIte] at hge2
            have : 1 ≤ H.twoEdgesIn C0 := Nat.le_trans hge2 hge1
            omega
        -- Common neighbor w1 of (u0, v0) must be in C0!
        obtain ⟨w1, hw1V, hu0w1, hv0w1⟩ := hp.hCommon u0 v0 (Or.inl ⟨hu0A1, hv0A2⟩)
        have hw1C : C0 w1 = true := by
          cases h1 : A1 w1 with
          | true =>
            have hne : w1 ≠ u0 := fun heq => by subst heq; rw [H.loopless] at hu0w1; cases hu0w1
            have := (huniq_e w1 v0 h1 hv0A2 (by rw [H.symm]; exact hv0w1)).1
            exact False.elim (hne this)
          | false =>
            cases h2 : A2 w1 with
            | true =>
              have hne : w1 ≠ v0 := fun heq => by subst heq; rw [H.loopless] at hv0w1; cases hv0w1
              have := (huniq_e u0 w1 hu0A1 h2 hu0w1).2
              exact False.elim (hne this)
            | false => simp only [h1, h2, Bool.false_or] at hw1V; exact hw1V
        -- Pick u1 ∈ A1 \ {u0} and v1 ∈ A2 \ {v0}; their common neighbor w2 must be in C0!
        obtain ⟨u1, hu1A1, hne_u⟩ := exists_ne_of_cardBool_ge_two A1 hp.card1 u0
        obtain ⟨v1, hv1A2, hne_v⟩ := exists_ne_of_cardBool_ge_two A2 hp.card2 v0
        obtain ⟨w2, hw2V, hu1w2, hv1w2⟩ := hp.hCommon u1 v1 (Or.inl ⟨hu1A1, hv1A2⟩)
        have hw2C : C0 w2 = true := by
          cases h1 : A1 w2 with
          | true =>
            have := (huniq_e w2 v1 h1 hv1A2 (by rw [H.symm]; exact hv1w2)).2
            exact False.elim (hne_v this)
          | false =>
            cases h2 : A2 w2 with
            | true =>
              have := (huniq_e u1 w2 hu1A1 h2 hu1w2).1
              exact False.elim (hne_u this)
            | false => simp only [h1, h2, Bool.false_or] at hw2V; exact hw2V
        have hne_w : w1 ≠ w2 := fun heq => by
          subst heq
          have := degIn_unique_neighbor H A1 (hdegC_1 w1 hw1C) hu0A1 (by rw [H.symm]; exact hu0w1)
            hu1A1 (by rw [H.symm]; exact hu1w2)
          exact hne_u this.symm
        obtain ⟨z, hzV, hw1z, hw2z⟩ := hp.hCommon w1 w2 (Or.inr (Or.inr (Or.inr ⟨hw1C, hw2C, hne_w⟩)))
        cases hz1 : A1 z with
        | true =>
          have h1 := degIn_unique_neighbor H A1 (hdegC_1 w1 hw1C) hz1 hw1z hu0A1 (by rw [H.symm]; exact hu0w1)
          have h2 := degIn_unique_neighbor H A1 (hdegC_1 w2 hw2C) hz1 hw2z hu1A1 (by rw [H.symm]; exact hu1w2)
          exact hne_u (h2.symm.trans h1)
        | false =>
          cases hz2 : A2 z with
          | true =>
            have h1 := degIn_unique_neighbor H A2 (hdegC_2 w1 hw1C) hz2 hw1z hv0A2 (by rw [H.symm]; exact hv0w1)
            have h2 := degIn_unique_neighbor H A2 (hdegC_2 w2 hw2C) hz2 hw2z hv1A2 (by rw [H.symm]; exact hv1w2)
            exact hne_v (h2.symm.trans h1)
          | false =>
            simp only [hz1, hz2, Bool.false_or] at hzV
            have := hnoC0 w1 z hw1C hzV; rw [this] at hw1z; cases hw1z
    · -- crossEdges A1 A2 = 0!
      have h12_0 : H.crossEdges A1 A2 = 0 := by omega
      have hno12 : ∀ u v, A1 u = true → A2 v = true → H.adj u v = false := by
        intro u v hu hv
        cases ha : H.adj u v with
        | false => rfl
        | true =>
          have hge1 := sumFin_ge_at (fun x => sumFin (fun y => if A1 x && A2 y && H.adj x y then 1 else 0)) u
          simp only [hu] at hge1
          have hge2 := sumFin_ge_at (fun y => if true && A2 y && H.adj u y then 1 else 0) v
          simp only [hv, ha, Bool.and_self, ↓reduceIte] at hge2
          have : 1 ≤ H.crossEdges A1 A2 := Nat.le_trans hge2 hge1
          omega
      -- Every x ∈ C0 must have degIn H V x >= 3! (Because if degIn H V x = 2, N(x)={u, v}, then (u, x) has no common neighbor!)
      have hdegC_ge3 : ∀ x, C0 x = true → degIn H V x ≥ 3 := by
        intro x hx
        have hge2 : degIn H V x ≥ 2 := by
          rw [degIn_VAll_split hp x]
          have := (degIn_pos_iff H A1 x).mpr (hp.hC1 x hx)
          have := (degIn_pos_iff H A2 x).mpr (hp.hC2 x hx)
          omega
        by_cases h2 : degIn H V x = 2
        · exfalso
          obtain ⟨u, huA1, hxu⟩ := hp.hC1 x hx
          obtain ⟨v, hvA2, hxv⟩ := hp.hC2 x hx
          have hne_uv : u ≠ v := fun heq => by
            subst heq; have := hp.disj12 u huA1; rw [this] at hvA2; cases hvA2
          obtain ⟨w, hwV, huw, hxw⟩ := hp.hCommon u x (Or.inr (Or.inl ⟨huA1, hx⟩))
          rcases degIn_two_neighbors_mem H V h2 (by simp [V, VAll, huA1]) hxu
            (by simp [V, VAll, hvA2]) hxv hne_uv hwV hxw with rfl | rfl
          · rw [H.loopless] at huw; cases huw
          · have := hno12 u w huA1 hvA2; rw [this] at huw; cases huw
        · omega
      -- Also C0 must be non-empty (any (u, v) ∈ A1 × A2 needs a common neighbor in C0!)
      have hC0_pos : cardBool C0 ≥ 1 := by
        obtain ⟨u, hu⟩ := (cardBool_pos_iff A1).mp (by have := hp.card1; omega)
        obtain ⟨v, hv⟩ := (cardBool_pos_iff A2).mp (by have := hp.card2; omega)
        obtain ⟨w, hwV, huw, hvw⟩ := hp.hCommon u v (Or.inl ⟨hu, hv⟩)
        have hwC : C0 w = true := by
          cases h1 : A1 w with
          | true => have := hno12 w v h1 hv; rw [H.symm] at hvw; rw [this] at hvw; cases hvw
          | false =>
            cases h2 : A2 w with
            | true => have := hno12 u w hu h2; rw [this] at huw; cases huw
            | false => simp only [h1, h2, Bool.false_or] at hwV; exact hwV
        exact (cardBool_pos_iff C0).mpr ⟨w, hwC⟩
      -- Sum of degIn H V x over x ∈ C0 is crossEdges C0 (U12 A1 A2) + twoEdgesIn C0 >= 3 * cardBool C0!
      have hsumC : H.crossEdges C0 (U12 A1 A2) + H.twoEdgesIn C0 ≥ 3 * cardBool C0 := by
        rw [← sum_degIn_eq_crossEdges H C0 (U12 A1 A2), ← sum_degIn_self_eq_twoEdgesIn H C0, ← sumFin_add]
        have hcongr : sumFin (fun x => (if C0 x then degIn H (U12 A1 A2) x else 0) +
            (if C0 x then degIn H C0 x else 0)) =
            sumFin (fun x => if C0 x then degIn H V x else 0) := by
          apply sumFin_congr; intro x
          cases hx : C0 x with
          | false => simp
          | true =>
            simp only [↓reduceIte]
            have h1 : V = (fun z => U12 A1 A2 z || C0 z) := rfl
            rw [h1, degIn_disjoint_or H (U12 A1 A2) C0 (disj_U12_C0 hp) x]
        rw [hcongr]
        exact sum_ge_const_mul_card C0 (degIn H V) 3 hdegC_ge3
      -- Now split on twoEdgesIn C0:
      by_cases hC0_e4 : H.twoEdgesIn C0 ≥ 4
      · omega
      · by_cases hC0_e2 : H.twoEdgesIn C0 = 2
        · -- Exactly 1 edge inside C0! If crossEdges C0 U12 >= 2|C0| + 1, we get 2*(2|C0|+1) + 2 = 4|C0|+4!
          by_cases hCU_plus : H.crossEdges C0 (U12 A1 A2) ≥ 2 * cardBool C0 + 1
          · omega
          · -- Otherwise crossEdges C0 U12 = 2|C0|, so from hsumC: 2|C0| + 2 >= 3|C0| => |C0| <= 2!
            -- Since twoEdgesIn C0 = 2, |C0| >= 2, so |C0| = 2!
            exfalso
            have hcardC2 : cardBool C0 = 2 := by
              have hle2 : cardBool C0 ≤ 2 := by omega
              have hge2 : cardBool C0 ≥ 2 := by
                have := H.twoEdgesIn_le_card_mul C0
                by_cases h1 : cardBool C0 ≤ 1
                · have : cardBool C0 * (cardBool C0 - 1) = 0 := by
                    cases h : cardBool C0 with
                    | zero => simp
                    | succ k =>
                      have hk : k = 0 := by omega
                      subst hk; simp
                  omega
                · omega
              omega
            -- Let C0 = {x1, x2}, each with degIn A1 = 1 and degIn A2 = 1, and H.adj x1 x2 = true.
            -- Since (x1, x2) needs a common neighbor in V, they share an A1-neighbor or an A2-neighbor!
            -- Either way, at most 1 vertex in A1 (or A2) is adjacent to C0 — wait: at most 1 vertex in A1
            -- if they share A1-neighbor, so the OTHER vertex in A1 has NO neighbor in C0, contradicting hCommon!
            obtain ⟨x1, hx1⟩ := (cardBool_pos_iff C0).mp (by omega)
            obtain ⟨x2, hx2, hne12⟩ := exists_ne_of_cardBool_ge_two C0 (by omega) x1
            have hC0_only : ∀ x, C0 x = true → x = x1 ∨ x = x2 := by
              intro x hx
              by_cases h1 : x = x1
              · exact Or.inl h1
              · by_cases h2 : x = x2
                · exact Or.inr h2
                · have her := cardBool_erase C0 x1 hx1
                  let C' := fun y => C0 y && !(y == x1)
                  have hge2 := cardBool_ge_two_of_ne C'
                    (by simp [C', hx2, beq_false_of_ne hne12]) (by simp [C', hx, beq_false_of_ne h1]) (Ne.symm h2)
                  change cardBool C' + 1 = cardBool C0 at her
                  omega
            have heqCU : H.crossEdges C0 (U12 A1 A2) = 2 * cardBool C0 := by omega
            have hdegC_1 : ∀ x, C0 x = true → degIn H A1 x = 1 := by
              intro x hx
              have hge1 := (degIn_pos_iff H A1 x).mpr (hp.hC1 x hx)
              by_cases hgt1 : degIn H A1 x > 1
              · have hlt : 2 * cardBool C0 < H.crossEdges C0 (U12 A1 A2) := by
                  rw [← sum_degIn_eq_crossEdges]
                  have h2c : 2 * cardBool C0 = sumFin (fun y => if C0 y then 2 else 0) := by
                    unfold cardBool; rw [← sumFin_mul_left]; apply sumFin_congr; intro y; cases C0 y <;> simp [boolNat]
                  rw [h2c]
                  apply sumFin_gt_of_exists _ _ _ x
                  · simp only [hx, ↓reduceIte]
                    rw [show U12 A1 A2 = (fun v => A1 v || A2 v) from rfl, degIn_disjoint_or H A1 A2 hp.disj12 x]
                    have := (degIn_pos_iff H A2 x).mpr (hp.hC2 x hx); omega
                  · intro y; cases hy : C0 y with
                    | false => simp
                    | true =>
                      simp only [↓reduceIte]
                      rw [show U12 A1 A2 = (fun v => A1 v || A2 v) from rfl, degIn_disjoint_or H A1 A2 hp.disj12 y]
                      have := (degIn_pos_iff H A1 y).mpr (hp.hC1 y hy)
                      have := (degIn_pos_iff H A2 y).mpr (hp.hC2 y hy); omega
                omega
              · omega
            have hdegC_2 : ∀ x, C0 x = true → degIn H A2 x = 1 := by
              intro x hx
              have hge1 := (degIn_pos_iff H A2 x).mpr (hp.hC2 x hx)
              by_cases hgt1 : degIn H A2 x > 1
              · have hlt : 2 * cardBool C0 < H.crossEdges C0 (U12 A1 A2) := by
                  rw [← sum_degIn_eq_crossEdges]
                  have h2c : 2 * cardBool C0 = sumFin (fun y => if C0 y then 2 else 0) := by
                    unfold cardBool; rw [← sumFin_mul_left]; apply sumFin_congr; intro y; cases C0 y <;> simp [boolNat]
                  rw [h2c]
                  apply sumFin_gt_of_exists _ _ _ x
                  · simp only [hx, ↓reduceIte]
                    rw [show U12 A1 A2 = (fun v => A1 v || A2 v) from rfl, degIn_disjoint_or H A1 A2 hp.disj12 x]
                    have := (degIn_pos_iff H A1 x).mpr (hp.hC1 x hx); omega
                  · intro y; cases hy : C0 y with
                    | false => simp
                    | true =>
                      simp only [↓reduceIte]
                      rw [show U12 A1 A2 = (fun v => A1 v || A2 v) from rfl, degIn_disjoint_or H A1 A2 hp.disj12 y]
                      have := (degIn_pos_iff H A1 y).mpr (hp.hC1 y hy)
                      have := (degIn_pos_iff H A2 y).mpr (hp.hC2 y hy); omega
                omega
              · omega
            -- Common neighbor z of (x1, x2) in V cannot be in C0 = {x1, x2}!
            obtain ⟨z, hzV, hx1z, hx2z⟩ := hp.hCommon x1 x2 (Or.inr (Or.inr (Or.inr ⟨hx1, hx2, Ne.symm hne12⟩)))
            cases hz1 : A1 z with
            | true =>
              -- Both x1 and x2 have z as their UNIQUE neighbor in A1!
              -- Pick u' ∈ A1 \ {z} and any v' ∈ A2: (u', v') has no common neighbor!
              obtain ⟨u', hu', hne_u'⟩ := exists_ne_of_cardBool_ge_two A1 hp.card1 z
              obtain ⟨v', hv'⟩ := (cardBool_pos_iff A2).mp (by have := hp.card2; omega)
              obtain ⟨w, hwV, hu'w, hv'w⟩ := hp.hCommon u' v' (Or.inl ⟨hu', hv'⟩)
              have hwC : C0 w = true := by
                cases h1 : A1 w with
                | true => have := hno12 w v' h1 hv'; rw [H.symm] at hv'w; rw [this] at hv'w; cases hv'w
                | false =>
                  cases h2 : A2 w with
                  | true => have := hno12 u' w hu' h2; rw [this] at hu'w; cases hu'w
                  | false => simp only [h1, h2, Bool.false_or] at hwV; exact hwV
              rcases hC0_only w hwC with rfl | rfl
              · have := degIn_unique_neighbor H A1 (hdegC_1 w hx1) hu' (by rw [H.symm]; exact hu'w) hz1 hx1z
                exact hne_u' this
              · have := degIn_unique_neighbor H A1 (hdegC_1 w hx2) hu' (by rw [H.symm]; exact hu'w) hz1 hx2z
                exact hne_u' this
            | false =>
              cases hz2 : A2 z with
              | true =>
                obtain ⟨v', hv', hne_v'⟩ := exists_ne_of_cardBool_ge_two A2 hp.card2 z
                obtain ⟨u', hu'⟩ := (cardBool_pos_iff A1).mp (by have := hp.card1; omega)
                obtain ⟨w, hwV, hu'w, hv'w⟩ := hp.hCommon u' v' (Or.inl ⟨hu', hv'⟩)
                have hwC : C0 w = true := by
                  cases h1 : A1 w with
                  | true => have := hno12 w v' h1 hv'; rw [H.symm] at hv'w; rw [this] at hv'w; cases hv'w
                  | false =>
                    cases h2 : A2 w with
                    | true => have := hno12 u' w hu' h2; rw [this] at hu'w; cases hu'w
                    | false => simp only [h1, h2, Bool.false_or] at hwV; exact hwV
                rcases hC0_only w hwC with rfl | rfl
                · have := degIn_unique_neighbor H A2 (hdegC_2 w hx1) hv' (by rw [H.symm]; exact hv'w) hz2 hx1z
                  exact hne_v' this
                · have := degIn_unique_neighbor H A2 (hdegC_2 w hx2) hv' (by rw [H.symm]; exact hv'w) hz2 hx2z
                  exact hne_v' this
              | false =>
                simp only [hz1, hz2, Bool.false_or] at hzV
                rcases hC0_only z hzV with rfl | rfl
                · rw [H.loopless] at hx1z; cases hx1z
                · rw [H.loopless] at hx2z; cases hx2z
        · -- twoEdgesIn C0 = 0!
          have heqC0 : H.twoEdgesIn C0 = 0 := by omega
          by_cases hC0_ge2 : cardBool C0 ≥ 2
          · -- crossEdges C0 U12 >= 3 * cardBool C0 => 2 * crossEdges >= 6 * cardBool C0 >= 4 * cardBool C0 + 4!
            omega
          · -- cardBool C0 = 1: the unique x ∈ C0 must be adjacent to ALL of A1 ∪ A2 (size >= 4)!
            have hC0_1 : cardBool C0 = 1 := by omega
            obtain ⟨x0, hx0⟩ := (cardBool_pos_iff C0).mp (by omega)
            have hC0_only : ∀ x, C0 x = true → x = x0 := by
              intro x hx
              by_cases h : x = x0
              · exact h
              · have := cardBool_ge_two_of_ne C0 hx hx0 h; omega
            have hx0_all_A1 : ∀ u, A1 u = true → H.adj x0 u = true := by
              intro u hu
              obtain ⟨v, hv⟩ := (cardBool_pos_iff A2).mp (by have := hp.card2; omega)
              obtain ⟨w, hwV, huw, hvw⟩ := hp.hCommon u v (Or.inl ⟨hu, hv⟩)
              have hwC : C0 w = true := by
                cases h1 : A1 w with
                | true => have := hno12 w v h1 hv; rw [H.symm] at hvw; rw [this] at hvw; cases hvw
                | false =>
                  cases h2 : A2 w with
                  | true => have := hno12 u w hu h2; rw [this] at huw; cases huw
                  | false => simp only [h1, h2, Bool.false_or] at hwV; exact hwV
              rw [hC0_only w hwC] at huw
              rw [H.symm]; exact huw
            have hx0_all_A2 : ∀ v, A2 v = true → H.adj x0 v = true := by
              intro v hv
              obtain ⟨u, hu⟩ := (cardBool_pos_iff A1).mp (by have := hp.card1; omega)
              obtain ⟨w, hwV, huw, hvw⟩ := hp.hCommon u v (Or.inl ⟨hu, hv⟩)
              have hwC : C0 w = true := by
                cases h1 : A1 w with
                | true => have := hno12 w v h1 hv; rw [H.symm] at hvw; rw [this] at hvw; cases hvw
                | false =>
                  cases h2 : A2 w with
                  | true => have := hno12 u w hu h2; rw [this] at huw; cases huw
                  | false => simp only [h1, h2, Bool.false_or] at hwV; exact hwV
              rw [hC0_only w hwC] at hvw
              rw [H.symm]; exact hvw
            have hCU_ge4 : H.crossEdges C0 (U12 A1 A2) ≥ 4 := by
              rw [← sum_degIn_eq_crossEdges H C0 (U12 A1 A2)]
              have hge := sumFin_ge_at (fun x => if C0 x then degIn H (U12 A1 A2) x else 0) x0
              simp only [hx0, ↓reduceIte] at hge
              have hsplit_x0 : degIn H (U12 A1 A2) x0 = degIn H A1 x0 + degIn H A2 x0 := degIn_disjoint_or H A1 A2 hp.disj12 x0
              have h1 : degIn H A1 x0 = cardBool A1 := by
                unfold degIn cardBool; apply sumFin_congr; intro u
                cases hu : A1 u with
                | false => simp [boolNat]
                | true => simp [boolNat, hx0_all_A1 u hu]
              have h2 : degIn H A2 x0 = cardBool A2 := by
                unfold degIn cardBool; apply sumFin_congr; intro v
                cases hv : A2 v with
                | false => simp [boolNat]
                | true => simp [boolNat, hx0_all_A2 v hv]
              have ha1 := hp.card1
              have ha2 := hp.card2
              omega
            omega

end PairGraph

end FischermannUMD
