/-
  FischermannUMD/PrivateNeighbors.lean
  External private neighborhoods A_d, shared vertices C, non-isolated vertices T in G[D],
  Lemma 1 (|A_d| >= 2, hence n >= 3*gamma), Lemma 2 (single-vertex non-edge lemma),
  and all edge/non-edge accounting consequences between D, A, and C.
  Pure Lean 4.36.0 (zero Mathlib).
-/

import FischermannUMD.Graph

namespace FischermannUMD

namespace SimpleGraph

variable {n : Nat}

/-- Whether vertex `v` has a neighbor in `D \ {d}`. -/
def hasOtherNeighborInD (G : SimpleGraph n) (D : Fin n → Bool) (d v : Fin n) : Bool :=
  (List.finRange n).any (fun d' => D d' && !(d' == d) && G.adj d' v)

/-- External private neighborhood `A_d = {v ∈ V \ D : N_G(v) ∩ D = {d}}`. -/
def privNeigh (G : SimpleGraph n) (D : Fin n → Bool) (d v : Fin n) : Bool :=
  !D v && G.adj d v && !G.hasOtherNeighborInD D d v

/-- Union `A = ⋃_{d ∈ D} A_d`. -/
def inPriv (G : SimpleGraph n) (D : Fin n → Bool) (v : Fin n) : Bool :=
  (List.finRange n).any (fun d => D d && G.privNeigh D d v)

/-- Shared vertices `C = (V \ D) \ A`. -/
def sharedSet (G : SimpleGraph n) (D : Fin n → Bool) (v : Fin n) : Bool :=
  !D v && !G.inPriv D v

/-- Set `T ⊆ D` of vertices that are non-isolated in `G[D]`. -/
def nonIsoInD (G : SimpleGraph n) (D : Fin n → Bool) (d : Fin n) : Bool :=
  D d && (List.finRange n).any (fun d' => D d' && G.adj d' d)

theorem hasOtherNeighborInD_iff (G : SimpleGraph n) (D : Fin n → Bool) (d v : Fin n) :
    G.hasOtherNeighborInD D d v = true ↔
    ∃ d' : Fin n, D d' = true ∧ d' ≠ d ∧ G.adj d' v = true := by
  unfold hasOtherNeighborInD
  rw [List.any_eq_true]
  constructor
  · rintro ⟨d', _, h⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at h
    exact ⟨d', h.1.1, h.1.2, h.2⟩
  · rintro ⟨d', hd', hne, hadj⟩
    exact ⟨d', mem_finRange d', by simp [hd', beq_false_of_ne hne, hadj]⟩

theorem privNeigh_iff (G : SimpleGraph n) (D : Fin n → Bool) (d v : Fin n) :
    G.privNeigh D d v = true ↔
    D v = false ∧ G.adj d v = true ∧ ∀ d' : Fin n, D d' = true → d' ≠ d → G.adj d' v = false := by
  unfold privNeigh
  simp only [Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨⟨hDv, hadj⟩, hno⟩
    refine ⟨hDv, hadj, fun d' hd' hne => ?_⟩
    cases h : G.adj d' v with
    | false => rfl
    | true =>
      have h1 : G.hasOtherNeighborInD D d v = true :=
        (G.hasOtherNeighborInD_iff D d v).mpr ⟨d', hd', hne, h⟩
      rw [h1] at hno
      cases hno
  · rintro ⟨hDv, hadj, hall⟩
    refine ⟨⟨hDv, hadj⟩, ?_⟩
    cases h : G.hasOtherNeighborInD D d v with
    | false => rfl
    | true =>
      obtain ⟨d', hd', hne, ha⟩ := (G.hasOtherNeighborInD_iff D d v).mp h
      have hf := hall d' hd' hne
      rw [hf] at ha
      cases ha

theorem inPriv_iff (G : SimpleGraph n) (D : Fin n → Bool) (v : Fin n) :
    G.inPriv D v = true ↔ ∃ d : Fin n, D d = true ∧ G.privNeigh D d v = true := by
  unfold inPriv
  rw [List.any_eq_true]
  constructor
  · rintro ⟨d, _, h⟩
    simp only [Bool.and_eq_true] at h
    exact ⟨d, h.1, h.2⟩
  · rintro ⟨d, hd, hp⟩
    exact ⟨d, mem_finRange d, by simp [hd, hp]⟩

theorem nonIsoInD_iff (G : SimpleGraph n) (D : Fin n → Bool) (d : Fin n) :
    G.nonIsoInD D d = true ↔ D d = true ∧ ∃ d' : Fin n, D d' = true ∧ G.adj d' d = true := by
  unfold nonIsoInD
  simp only [Bool.and_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨hd, d', _, h⟩
    exact ⟨hd, d', h.1, h.2⟩
  · rintro ⟨hd, d', hd', ha⟩
    exact ⟨hd, d', mem_finRange d', hd', ha⟩

theorem privNeigh_disjoint (G : SimpleGraph n) (D : Fin n → Bool)
    {d₁ d₂ : Fin n} (_hd₁ : D d₁ = true) (hd₂ : D d₂ = true) (hne : d₁ ≠ d₂) (v : Fin n) :
    G.privNeigh D d₁ v = true → G.privNeigh D d₂ v = false := by
  intro hp1
  have ⟨_, _, hall1⟩ := (G.privNeigh_iff D d₁ v).mp hp1
  cases hp2 : G.privNeigh D d₂ v with
  | false => rfl
  | true =>
    have ⟨_, ha2, _⟩ := (G.privNeigh_iff D d₂ v).mp hp2
    have hf := hall1 d₂ hd₂ (Ne.symm hne)
    rw [hf] at ha2
    cases ha2

theorem privNeigh_unique_owner (G : SimpleGraph n) (D : Fin n → Bool)
    {d₁ d₂ : Fin n} (hd₁ : D d₁ = true) (hd₂ : D d₂ = true) {v : Fin n}
    (hp₁ : G.privNeigh D d₁ v = true) (hp₂ : G.privNeigh D d₂ v = true) : d₁ = d₂ := by
  by_cases h : d₁ = d₂
  · exact h
  · have hf := G.privNeigh_disjoint D hd₁ hd₂ h v hp₁
    rw [hf] at hp₂
    cases hp₂

theorem inPriv_imp_not_D (G : SimpleGraph n) (D : Fin n → Bool) (v : Fin n)
    (h : G.inPriv D v = true) : D v = false := by
  obtain ⟨d, _, hp⟩ := (G.inPriv_iff D v).mp h
  exact ((G.privNeigh_iff D d v).mp hp).1

theorem not_D_eq_inPriv_or_shared (G : SimpleGraph n) (D : Fin n → Bool) (v : Fin n) :
    (!D v) = (G.inPriv D v || G.sharedSet D v) := by
  unfold sharedSet
  cases hdv : D v with
  | true =>
    have hip : G.inPriv D v = false := by
      cases h : G.inPriv D v with
      | false => rfl
      | true => have := G.inPriv_imp_not_D D v h; rw [this] at hdv; cases hdv
    simp [hip]
  | false =>
    cases G.inPriv D v <;> rfl

theorem inPriv_disjoint_shared (G : SimpleGraph n) (D : Fin n → Bool) (v : Fin n) :
    G.inPriv D v = true → G.sharedSet D v = false := by
  intro h
  unfold sharedSet
  simp [h]

theorem sum_privNeigh_indicator (G : SimpleGraph n) (D : Fin n → Bool) (v : Fin n) :
    sumFin (fun d => if D d && G.privNeigh D d v then 1 else 0) = boolNat (G.inPriv D v) := by
  cases hip : G.inPriv D v with
  | false =>
    simp only [boolNat, Bool.false_eq_true, ↓reduceIte]
    unfold sumFin
    rw [sumList_eq_zero_iff]
    intro d _
    cases hd : D d with
    | false => rfl
    | true =>
      cases hp : G.privNeigh D d v with
      | false => rfl
      | true =>
        have h1 : G.inPriv D v = true := (G.inPriv_iff D v).mpr ⟨d, hd, hp⟩
        rw [h1] at hip
        cases hip
  | true =>
    simp only [boolNat, ↓reduceIte]
    obtain ⟨d₀, hd₀, hp₀⟩ := (G.inPriv_iff D v).mp hip
    have hcongr : ∀ d : Fin n,
        (if D d && G.privNeigh D d v then 1 else 0) = (if d == d₀ then 1 else 0) := by
      intro d
      by_cases heq : d = d₀
      · subst heq; simp [hd₀, hp₀]
      · have hbeq : (d == d₀) = false := beq_false_of_ne heq
        cases hd : D d with
        | false => simp [hbeq]
        | true =>
          have hdisj := G.privNeigh_disjoint D hd₀ hd (Ne.symm heq) v hp₀
          simp [hdisj, hbeq]
    rw [sumFin_congr _ _ hcongr]
    exact sumFin_single d₀ 1

theorem cardBool_inPriv_eq_sum (G : SimpleGraph n) (D : Fin n → Bool) :
    cardBool (G.inPriv D) =
    sumFin (fun d => if D d then cardBool (G.privNeigh D d) else 0) := by
  unfold cardBool
  have h1 : sumFin (fun v => boolNat (G.inPriv D v)) =
      sumFin (fun v => sumFin (fun d => if D d && G.privNeigh D d v then 1 else 0)) := by
    apply sumFin_congr; intro v
    exact (G.sum_privNeigh_indicator D v).symm
  rw [h1, sumFin_comm]
  apply sumFin_congr; intro d
  cases hd : D d with
  | false =>
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [sumFin_congr _ (fun _ => 0) (fun _ => rfl), sumFin_const, Nat.mul_zero]
  | true =>
    simp only [Bool.true_and, ↓reduceIte]
    apply sumFin_congr; intro v
    cases G.privNeigh D d v <;> rfl

/-! ### Helper: Replacing `d ∈ D` with `u ∈ V \ D` -/

/-- The set `(D \ {d}) ∪ {u}`. -/
def replaceOne (D : Fin n → Bool) (d u : Fin n) : Fin n → Bool :=
  fun v => (D v && !(v == d)) || (v == u)

theorem cardBool_replaceOne (D : Fin n → Bool) {d u : Fin n}
    (hd : D d = true) (hu : D u = false) :
    cardBool (replaceOne D d u) = cardBool D := by
  unfold replaceOne
  have hu' : (D u && !(u == d)) = false := by simp [hu]
  rw [cardBool_insert (fun v => D v && !(v == d)) u hu']
  exact cardBool_erase D d hd

theorem replaceOne_ne (D : Fin n → Bool) {d u : Fin n} (hu : D u = false) :
    replaceOne D d u ≠ D := by
  intro heq
  have h1 : replaceOne D d u u = D u := congrFun heq u
  unfold replaceOne at h1
  simp [hu] at h1

/-- Removing `d` from `D` leaves `D \ {d}` of strictly smaller cardinality. -/
def eraseOne (D : Fin n → Bool) (d : Fin n) : Fin n → Bool :=
  fun v => D v && !(v == d)

theorem cardBool_eraseOne_lt (D : Fin n → Bool) {d : Fin n} (hd : D d = true) :
    cardBool (eraseOne D d) < cardBool D := by
  have := cardBool_erase D d hd
  unfold eraseOne
  omega

/-- Every vertex `v ∈ (D \ {d}) ∪ (U \ A_d)` is dominated by `D \ {d}`. -/
theorem eraseOne_dominates_outside_priv (G : SimpleGraph n) (D : Fin n → Bool)
    (hdom : G.isDominatingSet D) (d v : Fin n)
    (hvne : v ≠ d) (hvnotA : G.privNeigh D d v = false) :
    eraseOne D d v = true ∨ ∃ d' : Fin n, eraseOne D d d' = true ∧ G.adj d' v = true := by
  cases hdv : D v with
  | true =>
    left
    unfold eraseOne
    simp [hdv, beq_false_of_ne hvne]
  | false =>
    right
    rcases hdom v with hDv | ⟨d', hd', hadj⟩
    · rw [hdv] at hDv; cases hDv
    · by_cases heq : d' = d
      · subst heq
        -- v has D v = false, G.adj d' v = true, and privNeigh D d' v = false,
        -- so v must have another neighbor in D \ {d'}!
        have hother : G.hasOtherNeighborInD D d' v = true := by
          unfold privNeigh at hvnotA
          simp only [hdv, Bool.not_false, hadj, Bool.true_and, Bool.not_eq_false'] at hvnotA
          exact hvnotA
        obtain ⟨d'', hd'', hne'', hadj''⟩ := (G.hasOtherNeighborInD_iff D d' v).mp hother
        exact ⟨d'', by unfold eraseOne; simp [hd'', beq_false_of_ne hne''], hadj''⟩
      · exact ⟨d', by unfold eraseOne; simp [hd', beq_false_of_ne heq], hadj⟩

/-! ### Lemma 1: Every `d ∈ D` has at least two external private neighbors -/

theorem card_privNeigh_ge_two (G : SimpleGraph n) (D : Fin n → Bool)
    (hiso : G.noIsolated) (humd : G.isUniqueMinDomSet D)
    {d : Fin n} (hd : D d = true) :
    cardBool (G.privNeigh D d) ≥ 2 := by
  have hdom := humd.1
  by_cases hge2 : cardBool (G.privNeigh D d) ≥ 2
  · exact hge2
  · -- Either card = 0 or card = 1
    by_cases hpos : 0 < cardBool (G.privNeigh D d)
    · -- card = 1: let u be the unique element of A_d
      obtain ⟨u, hu⟩ := (cardBool_pos_iff (G.privNeigh D d)).mp hpos
      have ⟨hDu, hadj_du, _⟩ := (G.privNeigh_iff D d u).mp hu
      have huniq : ∀ v : Fin n, G.privNeigh D d v = true → v = u := by
        intro v hv
        by_cases hvu : v = u
        · exact hvu
        · have := cardBool_ge_two_of_ne (G.privNeigh D d) hv hu hvu
          omega
      -- D' = (D \ {d}) ∪ {u} is a dominating set of size |D|, distinct from D!
      have hdom' : G.isDominatingSet (replaceOne D d u) := by
        intro v
        by_cases hvu : v = u
        · left; subst hvu; unfold replaceOne; simp
        · by_cases hvd : v = d
          · right; subst hvd
            refine ⟨u, by unfold replaceOne; simp, ?_⟩
            rw [G.symm]; exact hadj_du
          · have hvnotA : G.privNeigh D d v = false := by
              cases hp : G.privNeigh D d v with
              | false => rfl
              | true => exact False.elim (hvu (huniq v hp))
            rcases G.eraseOne_dominates_outside_priv D hdom d v hvd hvnotA with h1 | ⟨d', hd', ha'⟩
            · left; unfold replaceOne; unfold eraseOne at h1; simp [h1]
            · right; exact ⟨d', by unfold replaceOne; unfold eraseOne at hd'; simp [hd'], ha'⟩
      have hcard' := cardBool_replaceOne D hd hDu
      have heq := (humd.2 (replaceOne D d u) hdom').2 hcard'
      exact False.elim (replaceOne_ne D hDu heq)
    · -- card = 0: A_d = ∅
      have hAempty : ∀ v : Fin n, G.privNeigh D d v = false := by
        intro v
        cases hp : G.privNeigh D d v with
        | false => rfl
        | true =>
          have : 0 < cardBool (G.privNeigh D d) := (cardBool_pos_iff _).mpr ⟨v, hp⟩
          omega
      cases hni : G.nonIsoInD D d with
      | true =>
        -- d has a neighbor in D \ {d}, so D \ {d} dominates G!
        obtain ⟨_, d', hd', hadj'⟩ := (G.nonIsoInD_iff D d).mp hni
        have hne' : d' ≠ d := by
          intro heq; subst heq; rw [G.loopless] at hadj'; cases hadj'
        have hdom' : G.isDominatingSet (eraseOne D d) := by
          intro v
          by_cases hvd : v = d
          · right; subst hvd
            exact ⟨d', by unfold eraseOne; simp [hd', beq_false_of_ne hne'], hadj'⟩
          · exact G.eraseOne_dominates_outside_priv D hdom d v hvd (hAempty v)
        exact False.elim ((humd.2 (eraseOne D d) hdom').1 (cardBool_eraseOne_lt D hd))
      | false =>
        -- d has no neighbor in D, so by noIsolated, d has a neighbor u ∈ V \ D!
        obtain ⟨u, hadj_ud⟩ := hiso d
        have hDu : D u = false := by
          cases h : D u with
          | false => rfl
          | true =>
            have h1 : G.nonIsoInD D d = true := (G.nonIsoInD_iff D d).mpr ⟨hd, u, h, hadj_ud⟩
            rw [h1] at hni; cases hni
        have hdom' : G.isDominatingSet (replaceOne D d u) := by
          intro v
          by_cases hvu : v = u
          · left; subst hvu; unfold replaceOne; simp
          · by_cases hvd : v = d
            · right; subst hvd
              exact ⟨u, by unfold replaceOne; simp, hadj_ud⟩
            · rcases G.eraseOne_dominates_outside_priv D hdom d v hvd (hAempty v) with h1 | ⟨d', hd', ha'⟩
              · left; unfold replaceOne; unfold eraseOne at h1; simp [h1]
              · right; exact ⟨d', by unfold replaceOne; unfold eraseOne at hd'; simp [hd'], ha'⟩
        have hcard' := cardBool_replaceOne D hd hDu
        have heq := (humd.2 (replaceOne D d u) hdom').2 hcard'
        exact False.elim (replaceOne_ne D hDu heq)

theorem order_ge_three_gamma (G : SimpleGraph n) (D : Fin n → Bool)
    (hiso : G.noIsolated) (humd : G.isUniqueMinDomSet D) :
    n ≥ 3 * cardBool D := by
  have hA : cardBool (G.inPriv D) ≥ 2 * cardBool D := by
    rw [G.cardBool_inPriv_eq_sum]
    have hle : sumFin (fun d => 2 * boolNat (D d)) ≤
        sumFin (fun d => if D d then cardBool (G.privNeigh D d) else 0) := by
      apply sumFin_le; intro d
      cases hd : D d with
      | false => simp [boolNat]
      | true =>
        simp only [boolNat, ↓reduceIte, Nat.mul_one]
        exact G.card_privNeigh_ge_two D hiso humd hd
    rw [sumFin_mul_left] at hle
    exact hle
  have hdisj : ∀ v, D v = true → G.inPriv D v = false := by
    intro v hdv
    cases h : G.inPriv D v with
    | false => rfl
    | true =>
      have := G.inPriv_imp_not_D D v h
      rw [this] at hdv; cases hdv
  have hle_n := cardBool_le_n (fun v => D v || G.inPriv D v)
  rw [cardBool_disjoint_or D (G.inPriv D) hdisj] at hle_n
  omega

/-! ### Lemma 2: Single-Vertex Non-Edge Lemma -/

theorem single_vertex_nonedge (G : SimpleGraph n) (D : Fin n → Bool)
    (humd : G.isUniqueMinDomSet D)
    {u d : Fin n} (hDu : D u = false) (hd : D d = true)
    (hcond : G.adj d u = true ∨ G.nonIsoInD D d = true) :
    ∃ w : Fin n, G.privNeigh D d w = true ∧ w ≠ u ∧ G.adj u w = false := by
  match Classical.em (∃ w : Fin n, G.privNeigh D d w = true ∧ w ≠ u ∧ G.adj u w = false) with
  | Or.inl hex => exact hex
  | Or.inr hnone =>
    -- Every w ∈ A_d \ {u} is adjacent to u, so (D \ {d}) ∪ {u} dominates G!
    have hdom' : G.isDominatingSet (replaceOne D d u) := by
      intro v
      by_cases hvu : v = u
      · left; subst hvu; unfold replaceOne; simp
      · by_cases hvd : v = d
        · subst hvd
          right
          rcases hcond with hadj_du | hni
          · refine ⟨u, by unfold replaceOne; simp, ?_⟩
            rw [G.symm]; exact hadj_du
          · obtain ⟨_, d', hd', hadj'⟩ := (G.nonIsoInD_iff D v).mp hni
            have hne' : d' ≠ v := by
              intro heq; subst heq; rw [G.loopless] at hadj'; cases hadj'
            exact ⟨d', by unfold replaceOne; simp [hd', beq_false_of_ne hne'], hadj'⟩
        · cases hp : G.privNeigh D d v with
          | true =>
            right
            have hadj_uv : G.adj u v = true := by
              cases ha : G.adj u v with
              | true => rfl
              | false => exact False.elim (hnone ⟨v, hp, hvu, ha⟩)
            exact ⟨u, by unfold replaceOne; simp, hadj_uv⟩
          | false =>
            rcases G.eraseOne_dominates_outside_priv D humd.1 d v hvd hp with h1 | ⟨d', hd', ha'⟩
            · left; unfold replaceOne; unfold eraseOne at h1; simp [h1]
            · right; exact ⟨d', by unfold replaceOne; unfold eraseOne at hd'; simp [hd'], ha'⟩
    have hcard' := cardBool_replaceOne D hd hDu
    have heq := (humd.2 (replaceOne D d u) hdom').2 hcard'
    exact False.elim (replaceOne_ne D hDu heq)

/-! ### Consequences of Lemma 2 -/

/-- Every `u ∈ C` has at least `|N_G(u) ∩ D|` non-neighbors in `A`, so `|Ē(C, A)| ≥ |E(D, C)|`. -/
theorem crossNonEdges_C_A_ge_crossEdges_D_C (G : SimpleGraph n) (D : Fin n → Bool)
    (humd : G.isUniqueMinDomSet D) :
    G.crossNonEdges (G.sharedSet D) (G.inPriv D) ≥ G.crossEdges D (G.sharedSet D) := by
  rw [G.crossEdges_symm D (G.sharedSet D)]
  unfold crossNonEdges crossEdges
  apply sumFin_le; intro u
  cases hcu : G.sharedSet D u with
  | false =>
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact Nat.le_refl _
  | true =>
    have hDu : D u = false := by
      unfold sharedSet at hcu
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcu
      exact hcu.1
    -- Split sum over w ∈ A as sum over d ∈ D of sum over w ∈ A_d
    have hsplit : sumFin (fun w => if true && G.inPriv D w && !(u == w) && !G.adj u w then 1 else 0) =
        sumFin (fun d => sumFin (fun w => if D d && G.privNeigh D d w && !(u == w) && !G.adj u w then 1 else 0)) := by
      rw [sumFin_comm]
      apply sumFin_congr; intro w
      simp only [Bool.true_and]
      cases hne : !(u == w) <;> cases hna : !G.adj u w
      · simp
        rw [sumFin_congr _ (fun _ => 0) (fun _ => rfl), sumFin_const, Nat.mul_zero]
      · simp
        rw [sumFin_congr _ (fun _ => 0) (fun _ => rfl), sumFin_const, Nat.mul_zero]
      · simp
        rw [sumFin_congr _ (fun _ => 0) (fun _ => rfl), sumFin_const, Nat.mul_zero]
      · simp only [Bool.and_true]
        have hind := G.sum_privNeigh_indicator D w
        unfold boolNat at hind
        exact hind.symm
    rw [hsplit]
    apply sumFin_le; intro d
    simp only [Bool.true_and]
    cases hd : D d with
    | false => simp
    | true =>
      cases hadj : G.adj u d with
      | false => simp
      | true =>
        simp only [Bool.true_and, ↓reduceIte]
        have hadj_du : G.adj d u = true := by rw [G.symm]; exact hadj
        obtain ⟨w, hpw, hne, hna⟩ := G.single_vertex_nonedge D humd hDu hd (Or.inl hadj_du)
        have hge := sumFin_ge_at
          (fun w => if true && G.privNeigh D d w && !(u == w) && !G.adj u w then 1 else 0) w
        simp only [hpw, Bool.true_and, beq_false_of_ne (Ne.symm hne), Bool.not_false, hna,
          ↓reduceIte] at hge
        exact hge

/-- Every vertex in `A` has exactly one neighbor in `D`, so `|E(D, A)| = |A|`. -/
theorem crossEdges_D_A_eq_card_A (G : SimpleGraph n) (D : Fin n → Bool) :
    G.crossEdges D (G.inPriv D) = cardBool (G.inPriv D) := by
  unfold crossEdges cardBool
  rw [sumFin_comm]
  apply sumFin_congr; intro v
  cases hip : G.inPriv D v with
  | false =>
    simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, boolNat]
    rw [sumFin_congr _ (fun _ => 0) (fun _ => rfl), sumFin_const, Nat.mul_zero]
  | true =>
    simp only [Bool.and_true, boolNat, ↓reduceIte]
    obtain ⟨d₀, hd₀, hp₀⟩ := (G.inPriv_iff D v).mp hip
    have ⟨_, ha₀, hall₀⟩ := (G.privNeigh_iff D d₀ v).mp hp₀
    have hcongr : ∀ d : Fin n, (if D d && G.adj d v then 1 else 0) = (if d == d₀ then 1 else 0) := by
      intro d
      by_cases heq : d = d₀
      · subst heq; simp [hd₀, ha₀]
      · have hbeq : (d == d₀) = false := beq_false_of_ne heq
        cases hd : D d with
        | false => simp [hbeq]
        | true =>
          have hf := hall₀ d hd heq
          simp [hf, hbeq]
    rw [sumFin_congr _ _ hcongr]
    exact sumFin_single d₀ 1

/-- Inside each `A_d`, every vertex has at least one non-neighbor in `A_d`, so `2 e_d ≥ a_d`. -/
theorem twoNonEdgesIn_priv_ge_card (G : SimpleGraph n) (D : Fin n → Bool)
    (humd : G.isUniqueMinDomSet D) {d : Fin n} (hd : D d = true) :
    G.twoNonEdgesIn (G.privNeigh D d) ≥ cardBool (G.privNeigh D d) := by
  unfold twoNonEdgesIn cardBool
  apply sumFin_le; intro u
  cases hpu : G.privNeigh D d u with
  | false => simp [boolNat]
  | true =>
    simp only [boolNat, ↓reduceIte]
    have ⟨hDu, hadj_du, _⟩ := (G.privNeigh_iff D d u).mp hpu
    obtain ⟨w, hpw, hne, hna⟩ := G.single_vertex_nonedge D humd hDu hd (Or.inl hadj_du)
    have hge := sumFin_ge_at
      (fun v => if G.privNeigh D d u && G.privNeigh D d v && !(u == v) && !G.adj u v then 1 else 0) w
    simp only [hpu, hpw, beq_false_of_ne (Ne.symm hne), Bool.not_false, hna,
      Bool.and_self, ↓reduceIte] at hge
    exact hge

/-- If `d' ∈ T` (non-isolated in `G[D]`), then `e_{d, d'} ≥ a_d`. -/
theorem crossNonEdges_priv_ge_card_of_nonIso (G : SimpleGraph n) (D : Fin n → Bool)
    (humd : G.isUniqueMinDomSet D) {d d' : Fin n}
    (hd' : D d' = true) (hni' : G.nonIsoInD D d' = true) :
    G.crossNonEdges (G.privNeigh D d) (G.privNeigh D d') ≥ cardBool (G.privNeigh D d) := by
  unfold crossNonEdges cardBool
  apply sumFin_le; intro u
  cases hpu : G.privNeigh D d u with
  | false => simp [boolNat]
  | true =>
    simp only [boolNat, ↓reduceIte]
    have ⟨hDu, _, _⟩ := (G.privNeigh_iff D d u).mp hpu
    obtain ⟨w, hpw, hne, hna⟩ := G.single_vertex_nonedge D humd hDu hd' (Or.inr hni')
    have hge := sumFin_ge_at
      (fun v => if G.privNeigh D d u && G.privNeigh D d' v && !(u == v) && !G.adj u v then 1 else 0) w
    simp only [hpu, hpw, beq_false_of_ne (Ne.symm hne), Bool.not_false, hna,
      Bool.and_self, ↓reduceIte] at hge
    exact hge

/-- Edges inside `D` all lie inside `T = nonIsoInD G D`. -/
theorem twoEdgesIn_D_eq_twoEdgesIn_nonIso (G : SimpleGraph n) (D : Fin n → Bool) :
    G.twoEdgesIn D = G.twoEdgesIn (G.nonIsoInD D) := by
  unfold twoEdgesIn
  apply sumFin_congr; intro u
  apply sumFin_congr; intro v
  cases hdu : D u with
  | false =>
    have hnu : G.nonIsoInD D u = false := by unfold nonIsoInD; simp [hdu]
    simp [hnu]
  | true =>
    cases hdv : D v with
    | false =>
      have hnv : G.nonIsoInD D v = false := by unfold nonIsoInD; simp [hdv]
      simp [hnv]
    | true =>
      cases hadj : G.adj u v with
      | false => simp
      | true =>
        have hnu : G.nonIsoInD D u = true :=
          (G.nonIsoInD_iff D u).mpr ⟨hdu, v, hdv, by rw [G.symm]; exact hadj⟩
        have hnv : G.nonIsoInD D v = true :=
          (G.nonIsoInD_iff D v).mpr ⟨hdv, u, hdu, hadj⟩
        simp [hnu, hnv]

end SimpleGraph

end FischermannUMD
