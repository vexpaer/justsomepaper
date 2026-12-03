import FischermannUMD.Graph
import FischermannUMD.PrivateNeighbors
import FischermannUMD.PairGraph
import FischermannUMD.PairGraphGeneral
import FischermannUMD.PairBounds

namespace FischermannUMD

open SimpleGraph PairGraph

/-!
# Main Upper Bound Theorem (Fischermann–Rautenbach–Volkmann 2003 Conjecture)

For every finite simple graph `G` of order `n` without isolated vertices having a
unique minimum dominating set `D` of cardinality `γ = cardBool D ≥ 2`,
  `2 * G.edgeCount ≤ (n - γ) * (n - γ - 1) - 2 * γ * (γ - 2)`,
and equivalently
  `G.edgeCount ≤ (n - γ) * (n - γ - 1) / 2 - γ * (γ - 2)`.
-/

section MainTheorem

variable {n : Nat}

/-- Vertices in `sharedSet G D` that belong to `pairShared G D d₁ d₂` for some distinct `d₁, d₂ ∈ D`. -/
def sharedDegTwo (G : SimpleGraph n) (D : Fin n → Bool) (x : Fin n) : Bool :=
  (List.finRange n).any fun d₁ =>
    D d₁ && (List.finRange n).any fun d₂ =>
      D d₂ && (d₁ != d₂) && pairShared G D d₁ d₂ x

/-- Vertices in `sharedSet G D` with at least 3 neighbors in `D`. -/
def sharedDegGeThree (G : SimpleGraph n) (D : Fin n → Bool) (x : Fin n) : Bool :=
  sharedSet G D x && !sharedDegTwo G D x

theorem sharedDegTwo_iff (G : SimpleGraph n) (D : Fin n → Bool) (x : Fin n) :
    sharedDegTwo G D x = true ↔
      ∃ d₁ d₂ : Fin n, D d₁ = true ∧ D d₂ = true ∧ d₁ ≠ d₂ ∧ pairShared G D d₁ d₂ x = true := by
  unfold sharedDegTwo
  constructor
  · intro h
    obtain ⟨d₁, _, h1⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true] at h1
    obtain ⟨d₂, _, h2⟩ := List.any_eq_true.mp h1.2
    simp only [Bool.and_eq_true, bne_iff_ne] at h2
    exact ⟨d₁, d₂, h1.1, h2.1.1, h2.1.2, h2.2⟩
  · rintro ⟨d₁, d₂, hd₁, hd₂, hne, hx⟩
    apply List.any_eq_true.mpr
    refine ⟨d₁, mem_finRange d₁, ?_⟩
    simp only [Bool.and_eq_true]
    refine ⟨hd₁, List.any_eq_true.mpr ⟨d₂, mem_finRange d₂, ?_⟩⟩
    simp [hd₂, bne_iff_ne.mpr hne, hx]

theorem sharedDegTwo_imp_sharedSet (G : SimpleGraph n) (D : Fin n → Bool) (x : Fin n)
    (h : sharedDegTwo G D x = true) : sharedSet G D x = true := by
  obtain ⟨d₁, d₂, _, _, _, hx⟩ := (sharedDegTwo_iff G D x).mp h
  exact pairShared_imp_sharedSet G D d₁ d₂ x hx

/-- For any `x`, the sum of indicator `pairShared G D d₁ d₂ x` over ordered distinct pairs
`d₁, d₂ ∈ D` is `2` if `sharedDegTwo G D x = true` and `0` otherwise. -/
theorem sum_pairShared_indicator (G : SimpleGraph n) (D : Fin n → Bool) (x : Fin n) :
    sumFin (fun d₁ => if D d₁ then
      sumFin (fun d₂ => if D d₂ && (d₁ != d₂) then boolNat (pairShared G D d₁ d₂ x) else 0)
    else 0) = if sharedDegTwo G D x then 2 else 0 := by
  cases h : sharedDegTwo G D x with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hzero : ∀ d₁, (if D d₁ then
        sumFin (fun d₂ => if D d₂ && (d₁ != d₂) then boolNat (pairShared G D d₁ d₂ x) else 0)
      else 0) = 0 := by
      intro d₁
      cases hd₁ : D d₁ with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        have hzero2 : ∀ d₂, (if D d₂ && (d₁ != d₂) then boolNat (pairShared G D d₁ d₂ x) else 0) = 0 := by
          intro d₂
          cases hd₂ : D d₂ with
          | false => simp
          | true =>
            by_cases hne : d₁ = d₂
            · subst hne; simp
            · simp only [bne_iff_ne.mpr hne, Bool.and_self, ↓reduceIte]
              cases hp : pairShared G D d₁ d₂ x with
              | false => rfl
              | true =>
                have : sharedDegTwo G D x = true :=
                  (sharedDegTwo_iff G D x).mpr ⟨d₁, d₂, hd₁, hd₂, hne, hp⟩
                rw [this] at h; cases h
        rw [sumFin_congr _ (fun _ => 0) hzero2, sumFin_const, Nat.mul_zero]
    rw [sumFin_congr _ (fun _ => 0) hzero, sumFin_const, Nat.mul_zero]
  | true =>
    simp only [↓reduceIte]
    obtain ⟨a, b, ha, hb, hne, hab⟩ := (sharedDegTwo_iff G D x).mp h
    have hba : pairShared G D b a x = true := by rw [pairShared_symm]; exact hab
    -- For d₁ = a, inner sum is 1 (only d₂ = b); for d₁ = b, inner sum is 1 (only d₂ = a); else 0!
    have hinner : ∀ d₁, (if D d₁ then
        sumFin (fun d₂ => if D d₂ && (d₁ != d₂) then boolNat (pairShared G D d₁ d₂ x) else 0)
      else 0) = (if d₁ == a then 1 else 0) + (if d₁ == b then 1 else 0) := by
      intro d₁
      by_cases h1a : d₁ = a
      · subst h1a
        simp only [ha, ↓reduceIte, beq_self_eq_true, beq_false_of_ne hne, Bool.false_eq_true, Nat.add_zero]
        have heq2 : ∀ d₂, (if D d₂ && (d₁ != d₂) then boolNat (pairShared G D d₁ d₂ x) else 0) =
            (if d₂ == b then 1 else 0) := by
          intro d₂
          by_cases h2b : d₂ = b
          · subst h2b; simp [hb, bne_iff_ne.mpr hne, hab, boolNat]
          · simp only [beq_false_of_ne h2b, Bool.false_eq_true, ↓reduceIte]
            cases hd₂ : D d₂ with
            | false => simp
            | true =>
              by_cases h12 : d₁ = d₂
              · subst h12; simp
              · simp only [bne_iff_ne.mpr h12, Bool.and_self, ↓reduceIte]
                cases hp : pairShared G D d₁ d₂ x with
                | false => rfl
                | true =>
                  rcases pairShared_unique_pair G D ha hb hne ha hd₂ h12 hab hp with ⟨_, rfl⟩ | ⟨hcontra, _⟩
                  · exact absurd rfl h2b
                  · exact absurd hcontra h12
        rw [sumFin_congr _ _ heq2, sumFin_single b 1]
      · by_cases h1b : d₁ = b
        · subst h1b
          simp only [hb, ↓reduceIte, beq_false_of_ne h1a, Bool.false_eq_true, beq_self_eq_true, Nat.zero_add]
          have heq2 : ∀ d₂, (if D d₂ && (d₁ != d₂) then boolNat (pairShared G D d₁ d₂ x) else 0) =
              (if d₂ == a then 1 else 0) := by
            intro d₂
            by_cases h2a : d₂ = a
            · subst h2a; simp [ha, bne_iff_ne.mpr (Ne.symm hne), hba, boolNat]
            · simp only [beq_false_of_ne h2a, Bool.false_eq_true, ↓reduceIte]
              cases hd₂ : D d₂ with
              | false => simp
              | true =>
                by_cases h12 : d₁ = d₂
                · subst h12; simp
                · simp only [bne_iff_ne.mpr h12, Bool.and_self, ↓reduceIte]
                  cases hp : pairShared G D d₁ d₂ x with
                  | false => rfl
                  | true =>
                    rcases pairShared_unique_pair G D ha hb hne hb hd₂ h12 hab hp with ⟨hcontra, _⟩ | ⟨h2a', _⟩
                    · exact absurd hcontra hne
                    · exact absurd h2a'.symm h2a
          rw [sumFin_congr _ _ heq2, sumFin_single a 1]
        · simp only [beq_false_of_ne h1a, beq_false_of_ne h1b, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          cases hd₁ : D d₁ with
          | false => simp
          | true =>
            simp only [↓reduceIte]
            have hzero2 : ∀ d₂, (if D d₂ && (d₁ != d₂) then boolNat (pairShared G D d₁ d₂ x) else 0) = 0 := by
              intro d₂
              cases hd₂ : D d₂ with
              | false => simp
              | true =>
                by_cases h12 : d₁ = d₂
                · subst h12; simp
                · simp only [bne_iff_ne.mpr h12, Bool.and_self, ↓reduceIte]
                  cases hp : pairShared G D d₁ d₂ x with
                  | false => rfl
                  | true =>
                    rcases pairShared_unique_pair G D ha hb hne hd₁ hd₂ h12 hab hp with ⟨hcontra, _⟩ | ⟨_, hcontra⟩
                    · exact absurd hcontra.symm h1a
                    · exact absurd hcontra.symm h1b
            rw [sumFin_congr _ (fun _ => 0) hzero2, sumFin_const, Nat.mul_zero]
    rw [sumFin_congr _ _ hinner, sumFin_add, sumFin_single a 1, sumFin_single b 1]

/-- Weighted sum over `sharedDegTwo` equals half the ordered-pair sum over `pairShared`. -/
theorem sum_pairShared_weight (G : SimpleGraph n) (D : Fin n → Bool) (f : Fin n → Nat) :
    sumFin (fun d₁ => if D d₁ then
      sumFin (fun d₂ => if D d₂ && (d₁ != d₂) then
        sumFin (fun x => if pairShared G D d₁ d₂ x then f x else 0)
      else 0)
    else 0) = 2 * sumFin (fun x => if sharedDegTwo G D x then f x else 0) := by
  -- Swap sum over x to the outside!
  have h1 : sumFin (fun d₁ => if D d₁ then
        sumFin (fun d₂ => if D d₂ && (d₁ != d₂) then
          sumFin (fun x => if pairShared G D d₁ d₂ x then f x else 0)
        else 0)
      else 0) =
      sumFin (fun x =>
        sumFin (fun d₁ => if D d₁ then
          sumFin (fun d₂ => if D d₂ && (d₁ != d₂) then
            if pairShared G D d₁ d₂ x then f x else 0
          else 0)
        else 0)) := by
    have hstep1 : ∀ d₁, (if D d₁ then
          sumFin (fun d₂ => if D d₂ && (d₁ != d₂) then
            sumFin (fun x => if pairShared G D d₁ d₂ x then f x else 0)
          else 0)
        else 0) =
        sumFin (fun x => if D d₁ then
          sumFin (fun d₂ => if D d₂ && (d₁ != d₂) then
            if pairShared G D d₁ d₂ x then f x else 0
          else 0)
        else 0) := by
      intro d₁
      cases D d₁ with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [sumFin_const, Nat.mul_zero]
      | true =>
        simp only [↓reduceIte]
        have hstep2 : ∀ d₂, (if D d₂ && (d₁ != d₂) then
              sumFin (fun x => if pairShared G D d₁ d₂ x then f x else 0)
            else 0) =
            sumFin (fun x => if D d₂ && (d₁ != d₂) then
              if pairShared G D d₁ d₂ x then f x else 0
            else 0) := by
          intro d₂
          cases D d₂ && (d₁ != d₂) with
          | false => simp only [Bool.false_eq_true, ↓reduceIte]; rw [sumFin_const, Nat.mul_zero]
          | true => simp only [↓reduceIte]
        rw [sumFin_congr _ _ hstep2, sumFin_comm]
    rw [sumFin_congr _ _ hstep1, sumFin_comm]
  rw [h1, ← sumFin_mul_left]
  apply sumFin_congr; intro x
  have hfactor : sumFin (fun d₁ => if D d₁ then
        sumFin (fun d₂ => if D d₂ && (d₁ != d₂) then
          if pairShared G D d₁ d₂ x then f x else 0
        else 0)
      else 0) =
      f x * sumFin (fun d₁ => if D d₁ then
        sumFin (fun d₂ => if D d₂ && (d₁ != d₂) then boolNat (pairShared G D d₁ d₂ x) else 0)
      else 0) := by
    rw [← sumFin_mul_left]
    apply sumFin_congr; intro d₁
    cases D d₁ with
    | false => simp
    | true =>
      simp only [↓reduceIte]
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro d₂
      cases D d₂ && (d₁ != d₂) with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        cases pairShared G D d₁ d₂ x <;> simp [boolNat]
  rw [hfactor, sum_pairShared_indicator G D x]
  cases sharedDegTwo G D x <;> simp [Nat.mul_comm]

/-- `twoNonEdgesIn (inPriv G D)` splits into diagonal `twoNonEdgesIn (privNeigh d)` plus
off-diagonal `crossNonEdges (privNeigh d₁) (privNeigh d₂)`. -/
theorem twoNonEdgesIn_inPriv_split (G : SimpleGraph n) (D : Fin n → Bool) :
    G.twoNonEdgesIn (inPriv G D) =
      sumFin (fun d => if D d then G.twoNonEdgesIn (privNeigh G D d) else 0) +
      sumFin (fun d₁ => if D d₁ then
        sumFin (fun d₂ => if D d₂ && (d₁ != d₂) then
          G.crossNonEdges (privNeigh G D d₁) (privNeigh G D d₂)
        else 0)
      else 0) := by
  -- First rewrite RHS as double sum over all d₁, d₂ ∈ D of crossNonEdges-style terms
  have hcombine :
      sumFin (fun d => if D d then G.twoNonEdgesIn (privNeigh G D d) else 0) +
      sumFin (fun d₁ => if D d₁ then
        sumFin (fun d₂ => if D d₂ && (d₁ != d₂) then
          G.crossNonEdges (privNeigh G D d₁) (privNeigh G D d₂)
        else 0)
      else 0) =
      sumFin (fun d₁ => if D d₁ then
        sumFin (fun d₂ => if D d₂ then
          sumFin (fun u => sumFin (fun v =>
            if privNeigh G D d₁ u && privNeigh G D d₂ v && (u != v) && !G.adj u v then 1 else 0))
        else 0)
      else 0) := by
    rw [← sumFin_add]
    apply sumFin_congr; intro d₁
    cases hd₁ : D d₁ with
    | false => simp
    | true =>
      simp only [↓reduceIte]
      have hsplit := sum_split_subset D (fun d₂ => d₂ == d₁)
        (fun d₂ => sumFin (fun u => sumFin (fun v =>
          if privNeigh G D d₁ u && privNeigh G D d₂ v && (u != v) && !G.adj u v then 1 else 0)))
        (fun d₂ hd₂ => by have := eq_of_beq hd₂; subst this; exact hd₁)
      rw [hsplit]
      congr 1
      · have hcongr : ∀ d₂,
            (if d₂ == d₁ then sumFin (fun u => sumFin (fun v =>
              if privNeigh G D d₁ u && privNeigh G D d₂ v && (u != v) && !G.adj u v then 1 else 0))
            else 0) =
            (if d₂ == d₁ then G.twoNonEdgesIn (privNeigh G D d₁) else 0) := by
          intro d₂
          by_cases h : d₂ = d₁
          · subst h; simp only [beq_self_eq_true, ↓reduceIte]; rfl
          · simp [beq_false_of_ne h]
        rw [sumFin_congr _ _ hcongr, sumFin_single d₁ _]
      · apply sumFin_congr; intro d₂
        have hcond : (D d₂ && (d₁ != d₂)) = (D d₂ && !(d₂ == d₁)) := by
          by_cases h : d₂ = d₁
          · subst h; simp
          · simp [bne_iff_ne.mpr (Ne.symm h), beq_false_of_ne h]
        rw [hcond]
        cases hc : (D d₂ && !(d₂ == d₁)) with
        | false => simp
        | true =>
          simp only [↓reduceIte]
          have hd₂ : D d₂ = true := (Bool.and_eq_true _ _ |>.mp hc).1
          have hne : d₁ ≠ d₂ := by
            intro heq; subst heq; simp at hc
          unfold SimpleGraph.crossNonEdges
          apply sumFin_congr; intro u
          apply sumFin_congr; intro v
          cases hu : privNeigh G D d₁ u with
          | false => simp
          | true =>
            cases hv : privNeigh G D d₂ v with
            | false => simp
            | true =>
              have hne_uv : u ≠ v := by
                intro heq; subst heq
                have := privNeigh_disjoint G D hd₁ hd₂ hne u hu
                rw [this] at hv; cases hv
              simp [bne_iff_ne.mpr hne_uv, hne_uv]
  rw [hcombine]
  -- Swap sums over (u, v) to the outside!
  unfold SimpleGraph.twoNonEdgesIn
  -- First swap d₂ and u, then d₁ and u, etc., using sumFin_comm
  have hswap1 : ∀ d₁,
      (if D d₁ then
        sumFin (fun d₂ => if D d₂ then
          sumFin (fun u => sumFin (fun v =>
            if privNeigh G D d₁ u && privNeigh G D d₂ v && (u != v) && !G.adj u v then 1 else 0))
        else 0)
      else 0) =
      sumFin (fun u => sumFin (fun v =>
        if D d₁ then
          sumFin (fun d₂ => if D d₂ then
            if privNeigh G D d₁ u && privNeigh G D d₂ v && (u != v) && !G.adj u v then 1 else 0
          else 0)
        else 0)) := by
    intro d₁
    cases D d₁ with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h0 : ∀ (_ : Fin n), sumFin (fun (_ : Fin n) => 0) = 0 := fun _ => by rw [sumFin_const, Nat.mul_zero]
      rw [sumFin_congr _ (fun _ => 0) h0, sumFin_const, Nat.mul_zero]
    | true =>
      simp only [↓reduceIte]
      have ha : ∀ d₂, (if D d₂ then
            sumFin (fun u => sumFin (fun v =>
              if privNeigh G D d₁ u && privNeigh G D d₂ v && (u != v) && !G.adj u v then 1 else 0))
          else 0) =
          sumFin (fun u => sumFin (fun v =>
            if D d₂ then
              if privNeigh G D d₁ u && privNeigh G D d₂ v && (u != v) && !G.adj u v then 1 else 0
            else 0)) := by
        intro d₂
        cases D d₂ with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have h0 : ∀ (_ : Fin n), sumFin (fun (_ : Fin n) => 0) = 0 := fun _ => by rw [sumFin_const, Nat.mul_zero]
          rw [sumFin_congr _ (fun _ => 0) h0, sumFin_const, Nat.mul_zero]
        | true => simp only [↓reduceIte]
      rw [sumFin_congr _ _ ha, sumFin_comm]
      apply sumFin_congr; intro u
      rw [sumFin_comm]
  rw [sumFin_congr _ _ hswap1]
  rw [sumFin_comm (fun (d₁ : Fin n) (u : Fin n) => sumFin (fun (v : Fin n) =>
    if D d₁ then sumFin (fun d₂ => if D d₂ then
      if privNeigh G D d₁ u && privNeigh G D d₂ v && (u != v) && !G.adj u v then 1 else 0
    else 0) else 0))]
  apply sumFin_congr; intro u
  rw [sumFin_comm (fun (d₁ : Fin n) (v : Fin n) =>
    if D d₁ then sumFin (fun d₂ => if D d₂ then
      if privNeigh G D d₁ u && privNeigh G D d₂ v && (u != v) && !G.adj u v then 1 else 0
    else 0) else 0)]
  apply sumFin_congr; intro v
  cases hne : (u != v) with
  | false =>
    have hzero : ∀ d₁, (if D d₁ then
        sumFin (fun d₂ => if D d₂ then
          if privNeigh G D d₁ u && privNeigh G D d₂ v && false && !G.adj u v then 1 else 0
        else 0)
      else 0) = 0 := by
      intro d₁; cases D d₁ with
      | false => simp
      | true =>
        simp only [↓reduceIte, Bool.and_false, Bool.false_and, Bool.false_eq_true]
        rw [sumFin_congr _ (fun _ => 0) (fun d₂ => by cases D d₂ <;> rfl), sumFin_const, Nat.mul_zero]
    rw [sumFin_congr _ (fun _ => 0) hzero, sumFin_const, Nat.mul_zero]
    have hbeq : (u == v) = true := by unfold bne at hne; cases h : (u == v) <;> simp_all
    simp [hbeq]
  | true =>
    cases hadj : G.adj u v with
    | true =>
      have hzero : ∀ d₁, (if D d₁ then
          sumFin (fun d₂ => if D d₂ then
            if privNeigh G D d₁ u && privNeigh G D d₂ v && true && !true then 1 else 0
          else 0)
        else 0) = 0 := by
        intro d₁; cases D d₁ with
        | false => simp
        | true =>
          simp only [↓reduceIte, Bool.not_true, Bool.and_false, Bool.false_eq_true]
          rw [sumFin_congr _ (fun _ => 0) (fun d₂ => by cases D d₂ <;> rfl), sumFin_const, Nat.mul_zero]
      rw [sumFin_congr _ (fun _ => 0) hzero, sumFin_const, Nat.mul_zero]
      simp
    | false =>
      have hfactor :
          sumFin (fun d₁ => if D d₁ then
            sumFin (fun d₂ => if D d₂ then
              if privNeigh G D d₁ u && privNeigh G D d₂ v && true && !false then 1 else 0
            else 0)
          else 0) =
          sumFin (fun d₁ => if D d₁ && privNeigh G D d₁ u then 1 else 0) *
          sumFin (fun d₂ => if D d₂ && privNeigh G D d₂ v then 1 else 0) := by
        rw [Nat.mul_comm, ← sumFin_mul_left]
        apply sumFin_congr; intro d₁
        cases D d₁ with
        | false => simp
        | true =>
          simp only [↓reduceIte, Bool.true_and, Nat.mul_comm]
          rw [← sumFin_mul_left]
          apply sumFin_congr; intro d₂
          cases D d₂ with
          | false => simp
          | true =>
            simp only [↓reduceIte, Bool.true_and, Bool.not_false, Bool.and_true]
            cases privNeigh G D d₁ u <;> cases privNeigh G D d₂ v <;> simp
      rw [hfactor, sum_privNeigh_indicator G D u, sum_privNeigh_indicator G D v]
      have hbeq : (u == v) = false := by unfold bne at hne; cases h : (u == v) <;> simp_all
      simp only [hbeq, Bool.not_false, Bool.and_true]
      cases inPriv G D u <;> cases inPriv G D v <;> simp [boolNat]

/-- Lower bound on `2 * twoNonEdgesIn (sharedSet G D)` by ordered-pair sum of `twoNonEdgesIn (pairShared)`. -/
theorem two_mul_twoNonEdgesIn_shared_ge (G : SimpleGraph n) (D : Fin n → Bool) :
    2 * G.twoNonEdgesIn (sharedSet G D) ≥
      sumFin (fun d₁ => if D d₁ then
        sumFin (fun d₂ => if D d₂ && (d₁ != d₂) then
          G.twoNonEdgesIn (pairShared G D d₁ d₂)
        else 0)
      else 0) := by
  -- For each x, deg_nonedge_in(pairShared d₁ d₂, x) ≤ deg_nonedge_in(sharedSet, x)!
  have hle : sumFin (fun d₁ => if D d₁ then
        sumFin (fun d₂ => if D d₂ && (d₁ != d₂) then
          G.twoNonEdgesIn (pairShared G D d₁ d₂)
        else 0)
      else 0) ≤
      sumFin (fun d₁ => if D d₁ then
        sumFin (fun d₂ => if D d₂ && (d₁ != d₂) then
          sumFin (fun x => if pairShared G D d₁ d₂ x then
            sumFin (fun y => if sharedSet G D y && (x != y) && !G.adj x y then 1 else 0)
          else 0)
        else 0)
      else 0) := by
    apply sumFin_le; intro d₁
    cases D d₁ with
    | false => simp
    | true =>
      simp only [↓reduceIte]
      apply sumFin_le; intro d₂
      cases D d₂ && (d₁ != d₂) with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        unfold SimpleGraph.twoNonEdgesIn
        apply sumFin_le; intro x
        cases hx : pairShared G D d₁ d₂ x with
        | false =>
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          rw [sumFin_const, Nat.mul_zero]; exact Nat.zero_le _
        | true =>
          simp only [Bool.true_and, ↓reduceIte]
          apply sumFin_le; intro y
          cases hy : pairShared G D d₁ d₂ y with
          | false => simp
          | true =>
            have hsh := pairShared_imp_sharedSet G D d₁ d₂ y hy
            simp [hsh]
  rw [sum_pairShared_weight G D (fun x => sumFin (fun y => if sharedSet G D y && (x != y) && !G.adj x y then 1 else 0))] at hle
  have hle2 : sumFin (fun x => if sharedDegTwo G D x then
        sumFin (fun y => if sharedSet G D y && (x != y) && !G.adj x y then 1 else 0)
      else 0) ≤ G.twoNonEdgesIn (sharedSet G D) := by
    unfold SimpleGraph.twoNonEdgesIn
    apply sumFin_le; intro x
    cases hx : sharedDegTwo G D x with
    | false => simp
    | true =>
      have hsh := sharedDegTwo_imp_sharedSet G D x hx
      simp only [hsh, Bool.true_and, ↓reduceIte]
      exact Nat.le_refl _
  omega

/-- Lower bound on `2 * crossNonEdges (sharedDegTwo) (inPriv)` by ordered-pair sum. -/
theorem two_mul_crossNonEdges_sharedDegTwo_ge (G : SimpleGraph n) (D : Fin n → Bool) :
    2 * G.crossNonEdges (sharedDegTwo G D) (inPriv G D) ≥
      sumFin (fun d₁ => if D d₁ then
        sumFin (fun d₂ => if D d₂ && (d₁ != d₂) then
          G.crossNonEdges (pairShared G D d₁ d₂) (U12 (privNeigh G D d₁) (privNeigh G D d₂))
        else 0)
      else 0) := by
  have hle : sumFin (fun d₁ => if D d₁ then
        sumFin (fun d₂ => if D d₂ && (d₁ != d₂) then
          G.crossNonEdges (pairShared G D d₁ d₂) (U12 (privNeigh G D d₁) (privNeigh G D d₂))
        else 0)
      else 0) ≤
      sumFin (fun d₁ => if D d₁ then
        sumFin (fun d₂ => if D d₂ && (d₁ != d₂) then
          sumFin (fun x => if pairShared G D d₁ d₂ x then
            sumFin (fun y => if inPriv G D y && (x != y) && !G.adj x y then 1 else 0)
          else 0)
        else 0)
      else 0) := by
    apply sumFin_le; intro d₁
    cases hd₁ : D d₁ with
    | false => simp
    | true =>
      simp only [↓reduceIte]
      apply sumFin_le; intro d₂
      cases hc : (D d₂ && (d₁ != d₂)) with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        have hd₂ : D d₂ = true := (Bool.and_eq_true _ _ |>.mp hc).1
        unfold SimpleGraph.crossNonEdges
        apply sumFin_le; intro x
        cases hx : pairShared G D d₁ d₂ x with
        | false =>
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          rw [sumFin_const, Nat.mul_zero]; exact Nat.zero_le _
        | true =>
          simp only [Bool.true_and, ↓reduceIte]
          apply sumFin_le; intro y
          cases hy : U12 (privNeigh G D d₁) (privNeigh G D d₂) y with
          | false => simp
          | true =>
            have hin : inPriv G D y = true := by
              unfold U12 at hy
              cases h1 : privNeigh G D d₁ y with
              | true => exact (inPriv_iff G D y).mpr ⟨d₁, hd₁, h1⟩
              | false =>
                simp only [h1, Bool.false_or] at hy
                exact (inPriv_iff G D y).mpr ⟨d₂, hd₂, hy⟩
            have hne_xy : x ≠ y := by
              intro heq; subst heq
              have hsh := pairShared_imp_sharedSet G D d₁ d₂ x hx
              have := inPriv_disjoint_shared G D x hin
              rw [this] at hsh; cases hsh
            simp [hin, bne_iff_ne.mpr hne_xy, hne_xy]
  rw [sum_pairShared_weight G D (fun x => sumFin (fun y => if inPriv G D y && (x != y) && !G.adj x y then 1 else 0))] at hle
  have heq : sumFin (fun x => if sharedDegTwo G D x then
        sumFin (fun y => if inPriv G D y && (x != y) && !G.adj x y then 1 else 0)
      else 0) = G.crossNonEdges (sharedDegTwo G D) (inPriv G D) := by
    unfold SimpleGraph.crossNonEdges
    apply sumFin_congr; intro x
    cases hx : sharedDegTwo G D x with
    | false => simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]; rw [sumFin_const, Nat.mul_zero]
    | true =>
      simp only [Bool.true_and, ↓reduceIte]
      apply sumFin_congr; intro y
      cases hy : inPriv G D y with
      | false => simp
      | true =>
        have hne : x ≠ y := by
          intro heq; subst heq
          have hsh := sharedDegTwo_imp_sharedSet G D x hx
          have := inPriv_disjoint_shared G D x hy
          rw [this] at hsh; cases hsh
        simp [bne_iff_ne.mpr hne, hne]
  rw [heq] at hle
  exact hle

/-- Every `x ∈ sharedDegGeThree` contributes at least `deg_D(x)` non-edges to `inPriv`. -/
theorem crossNonEdges_sharedGeThree_ge (G : SimpleGraph n) (D : Fin n → Bool)
    (humd : G.isUniqueMinDomSet D) :
    G.crossNonEdges (sharedDegGeThree G D) (inPriv G D) ≥
      G.crossEdges D (sharedDegGeThree G D) := by
  rw [G.crossEdges_symm]
  unfold SimpleGraph.crossNonEdges SimpleGraph.crossEdges
  apply sumFin_le; intro x
  cases hx : sharedDegGeThree G D x with
  | false =>
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact Nat.le_refl _
  | true =>
    have hsh : sharedSet G D x = true := (Bool.and_eq_true _ _ |>.mp hx).1
    have hnotD : D x = false := by
      unfold sharedSet at hsh; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hsh; exact hsh.1
    -- For each d ∈ D with G.adj x d = true, there is a non-neighbor in privNeigh G D d!
    have h1 : sumFin (fun d => if D d then
          sumFin (fun u => if privNeigh G D d u && !G.adj x u then 1 else 0)
        else 0) ≥
        sumFin (fun d => if sharedDegGeThree G D x && D d && G.adj x d then 1 else 0) := by
      apply sumFin_le; intro d
      cases hd : D d with
      | false => simp
      | true =>
        cases hadj : G.adj x d with
        | false => simp
        | true =>
          simp only [hx, Bool.and_self, ↓reduceIte]
          have hdx : G.adj d x = true := by rw [G.symm]; exact hadj
          obtain ⟨w, hw, _, hnotadj⟩ := single_vertex_nonedge G D humd hnotD hd (Or.inl hdx)
          have hge := sumFin_ge_at (fun u => if privNeigh G D d u && !G.adj x u then 1 else 0) w
          simp only [hw, hnotadj, Bool.not_false, Bool.and_self, ↓reduceIte] at hge
          exact hge
    have h2 : sumFin (fun d => if D d then
          sumFin (fun u => if privNeigh G D d u && !G.adj x u then 1 else 0)
        else 0) =
        sumFin (fun u => if sharedDegGeThree G D x && inPriv G D u && !G.adj x u then 1 else 0) := by
      have hswap : ∀ d, (if D d then
            sumFin (fun u => if privNeigh G D d u && !G.adj x u then 1 else 0)
          else 0) =
          sumFin (fun u => if D d then
            if privNeigh G D d u && !G.adj x u then 1 else 0
          else 0) := by
        intro d; cases D d with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; rw [sumFin_const, Nat.mul_zero]
        | true => simp only [↓reduceIte]
      rw [sumFin_congr _ _ hswap, sumFin_comm]
      apply sumFin_congr; intro u
      cases hadj : G.adj x u with
      | true =>
        simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        have h0 : ∀ d, (if D d then 0 else 0) = 0 := fun d => by cases D d <;> rfl
        rw [sumFin_congr _ (fun _ => 0) h0, sumFin_const, Nat.mul_zero]
      | false =>
        simp only [hx, Bool.true_and, Bool.not_false, Bool.and_true]
        have heq : sumFin (fun d => if D d then if privNeigh G D d u then 1 else 0 else 0) =
            sumFin (fun d => if D d && privNeigh G D d u then 1 else 0) := by
          apply sumFin_congr; intro d; cases D d <;> cases privNeigh G D d u <;> rfl
        rw [heq, sum_privNeigh_indicator G D u]; rfl
    have h3 : sumFin (fun u => if sharedDegGeThree G D x && inPriv G D u && !G.adj x u then 1 else 0) =
        sumFin (fun v => if true && inPriv G D v && !(x == v) && !G.adj x v then 1 else 0) := by
      apply sumFin_congr; intro v
      cases hv : inPriv G D v with
      | false => simp
      | true =>
        have hne : x ≠ v := by
          intro heq; subst heq; have := inPriv_disjoint_shared G D x hv; rw [this] at hsh; cases hsh
        simp [hx, beq_false_of_ne hne]
    have h4 : sumFin (fun d => if sharedDegGeThree G D x && D d && G.adj x d then 1 else 0) =
        sumFin (fun v => if true && D v && G.adj x v then 1 else 0) := by
      apply sumFin_congr; intro v; simp [hx]
    omega

/-- Every `x ∈ sharedDegTwo` has exact degree 2 in `D`. -/
theorem crossEdges_D_sharedDegTwo (G : SimpleGraph n) (D : Fin n → Bool) :
    G.crossEdges D (sharedDegTwo G D) = 2 * cardBool (sharedDegTwo G D) := by
  rw [G.crossEdges_symm]
  unfold SimpleGraph.crossEdges cardBool
  rw [← sumFin_mul_left]
  apply sumFin_congr; intro x
  cases hx : sharedDegTwo G D x with
  | false =>
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, boolNat, Nat.mul_zero]
    rw [sumFin_const, Nat.mul_zero]
  | true =>
    simp only [Bool.true_and, boolNat, ↓reduceIte, Nat.mul_one]
    obtain ⟨d₁, d₂, hd₁, hd₂, hne, hp⟩ := (sharedDegTwo_iff G D x).mp hx
    have ⟨_, ha1, ha2, hall⟩ := (pairShared_iff G D hd₁ hd₂ hne x).mp hp
    have heq : ∀ d, (if D d && G.adj x d then 1 else 0) =
        (if d == d₁ then 1 else 0) + (if d == d₂ then 1 else 0) := by
      intro d
      by_cases h1 : d = d₁
      · subst h1
        have hxd : G.adj x d = true := by rw [G.symm]; exact ha1
        simp [hd₁, hxd, beq_false_of_ne hne]
      · by_cases h2 : d = d₂
        · subst h2
          have hxd : G.adj x d = true := by rw [G.symm]; exact ha2
          simp [hd₂, hxd, beq_false_of_ne h1]
        · simp only [beq_false_of_ne h1, beq_false_of_ne h2, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          cases hd : D d with
          | false => simp
          | true =>
            cases hxd : G.adj x d with
            | false => simp
            | true =>
              have hdx : G.adj d x = true := by rw [G.symm]; exact hxd
              rcases hall d hd hdx with rfl | rfl
              · exact absurd rfl h1
              · exact absurd rfl h2
    rw [sumFin_congr _ _ heq, sumFin_add, sumFin_single d₁ 1, sumFin_single d₂ 1]

/-- Split `crossNonEdges (sharedSet) (inPriv)` and `crossEdges D (sharedSet)` along `sharedDegTwo ⊔ sharedDegGeThree`. -/
theorem sharedSet_partition_cross (G : SimpleGraph n) (D : Fin n → Bool) :
    G.crossNonEdges (sharedSet G D) (inPriv G D) =
      G.crossNonEdges (sharedDegTwo G D) (inPriv G D) +
      G.crossNonEdges (sharedDegGeThree G D) (inPriv G D) ∧
    G.crossEdges D (sharedSet G D) =
      G.crossEdges D (sharedDegTwo G D) +
      G.crossEdges D (sharedDegGeThree G D) := by
  have hsplit : ∀ x, sharedSet G D x = (sharedDegTwo G D x || sharedDegGeThree G D x) := by
    intro x; unfold sharedDegGeThree
    cases h2 : sharedDegTwo G D x with
    | true => simp [sharedDegTwo_imp_sharedSet G D x h2]
    | false => simp
  have hdisj : ∀ x, sharedDegTwo G D x = true → sharedDegGeThree G D x = false := by
    intro x h2; simp [sharedDegGeThree, h2]
  constructor
  · unfold SimpleGraph.crossNonEdges
    rw [← sumFin_add]
    apply sumFin_congr; intro x
    rw [← sumFin_add]
    apply sumFin_congr; intro y
    rw [hsplit x]
    cases h2 : sharedDegTwo G D x with
    | true => simp [hdisj x h2]
    | false => simp
  · rw [G.crossEdges_symm D (sharedSet G D), G.crossEdges_symm D (sharedDegTwo G D),
        G.crossEdges_symm D (sharedDegGeThree G D)]
    unfold SimpleGraph.crossEdges
    rw [← sumFin_add]
    apply sumFin_congr; intro x
    rw [← sumFin_add]
    apply sumFin_congr; intro y
    rw [hsplit x]
    cases h2 : sharedDegTwo G D x with
    | true => simp [hdisj x h2]
    | false => simp

/-- Helper: sum of `f d₁` over ordered distinct pairs `(d₁, d₂)` in `D` equals `(γ - 1) * ∑_{d ∈ D} f d`. -/
theorem sum_ordered_pairs_left (D : Fin n → Bool) (f : Fin n → Nat) :
    sumFin (fun d₁ => if D d₁ then
      sumFin (fun d₂ => if D d₂ && (d₁ != d₂) then f d₁ else 0)
    else 0) = (cardBool D - 1) * sumFin (fun d => if D d then f d else 0) := by
  rw [← sumFin_mul_left]
  apply sumFin_congr; intro d₁
  cases hd₁ : D d₁ with
  | false => simp
  | true =>
    simp only [↓reduceIte]
    have hinner : sumFin (fun d₂ => if D d₂ && (d₁ != d₂) then f d₁ else 0) =
        f d₁ * cardBool (fun d₂ => D d₂ && !(d₂ == d₁)) := by
      unfold cardBool
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro d₂
      have hcond : (D d₂ && (d₁ != d₂)) = (D d₂ && !(d₂ == d₁)) := by
        by_cases h : d₂ = d₁
        · subst h; simp
        · simp [bne_iff_ne.mpr (Ne.symm h), beq_false_of_ne h]
      rw [hcond]
      cases h : (D d₂ && !(d₂ == d₁)) <;> simp [boolNat, h]
    have her := cardBool_erase D d₁ hd₁
    rw [hinner]
    have : cardBool (fun d₂ => D d₂ && !(d₂ == d₁)) = cardBool D - 1 := by omega
    rw [this, Nat.mul_comm]

/-- Helper: sum of `f d₂` over ordered distinct pairs `(d₁, d₂)` in `D` equals `(γ - 1) * ∑_{d ∈ D} f d`. -/
theorem sum_ordered_pairs_right (D : Fin n → Bool) (f : Fin n → Nat) :
    sumFin (fun d₁ => if D d₁ then
      sumFin (fun d₂ => if D d₂ && (d₁ != d₂) then f d₂ else 0)
    else 0) = (cardBool D - 1) * sumFin (fun d => if D d then f d else 0) := by
  -- Swap d₁ and d₂!
  have hswap : sumFin (fun d₁ => if D d₁ then
        sumFin (fun d₂ => if D d₂ && (d₁ != d₂) then f d₂ else 0)
      else 0) =
      sumFin (fun d₂ => if D d₂ then
        sumFin (fun d₁ => if D d₁ && (d₂ != d₁) then f d₂ else 0)
      else 0) := by
    have h1 : ∀ d₁, (if D d₁ then sumFin (fun d₂ => if D d₂ && (d₁ != d₂) then f d₂ else 0) else 0) =
        sumFin (fun d₂ => if D d₁ && D d₂ && (d₁ != d₂) then f d₂ else 0) := by
      intro d₁; cases D d₁ with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]; rw [sumFin_const, Nat.mul_zero]
      | true => simp only [↓reduceIte, Bool.true_and]
    have h2 : ∀ d₂, (if D d₂ then sumFin (fun d₁ => if D d₁ && (d₂ != d₁) then f d₂ else 0) else 0) =
        sumFin (fun d₁ => if D d₁ && D d₂ && (d₁ != d₂) then f d₂ else 0) := by
      intro d₂; cases D d₂ with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.false_and]
        rw [sumFin_const, Nat.mul_zero]
      | true =>
        simp only [↓reduceIte, Bool.and_true]
        apply sumFin_congr; intro d₁
        have hne : (d₂ != d₁) = (d₁ != d₂) := by
          by_cases h : d₁ = d₂
          · subst h; simp
          · simp [bne_iff_ne.mpr h, bne_iff_ne.mpr (Ne.symm h)]
        rw [hne]
    rw [sumFin_congr _ _ h1, sumFin_comm]
    apply sumFin_congr; intro d₂; exact (h2 d₂).symm
  rw [hswap]
  exact sum_ordered_pairs_left D f

/-- Helper: number of ordered distinct pairs in `S` is `cardBool S * (cardBool S - 1)`. -/
theorem sum_ordered_pairs_const (S : Fin n → Bool) (c : Nat) :
    sumFin (fun d₁ => if S d₁ then
      sumFin (fun d₂ => if S d₂ && (d₁ != d₂) then c else 0)
    else 0) = c * (cardBool S * (cardBool S - 1)) := by
  have h := sum_ordered_pairs_left S (fun _ => c)
  have hc : sumFin (fun d => if S d then c else 0) = c * cardBool S := by
    unfold cardBool; rw [← sumFin_mul_left]; apply sumFin_congr; intro d
    cases S d <;> simp [boolNat]
  rw [h, hc]
  have : (cardBool S - 1) * (c * cardBool S) = c * (cardBool S * (cardBool S - 1)) := by
    rw [Nat.mul_left_comm, Nat.mul_comm (cardBool S - 1) (cardBool S)]
  exact this

/-- Key master inequality on `2 * twoNonEdgesIn (!D)`:
  `2 * twoNonEdgesIn (!D) ≥ 2 * twoEdgesIn D + 4 * cardBool (inPriv) + 4 * crossEdges D (sharedSet) + 4 * γ * (γ - 2)`. -/
theorem two_mul_twoNonEdgesIn_compl_ge (G : SimpleGraph n) (D : Fin n → Bool)
    (hnoIso : G.noIsolated) (humd : G.isUniqueMinDomSet D)
    (hγ : cardBool D ≥ 2) :
    2 * G.twoNonEdgesIn (fun v => !D v) ≥
      2 * G.twoEdgesIn D + 4 * cardBool (inPriv G D) +
      4 * G.crossEdges D (sharedSet G D) + 4 * cardBool D * (cardBool D - 2) := by
  -- Step 1: Decompose twoNonEdgesIn (!D) along inPriv ⊔ sharedSet
  have hU_eq : (fun v => !D v) = (fun v => inPriv G D v || sharedSet G D v) := by
    funext v; exact not_D_eq_inPriv_or_shared G D v
  have hU_part : G.twoNonEdgesIn (fun v => !D v) =
      G.twoNonEdgesIn (inPriv G D) + G.twoNonEdgesIn (sharedSet G D) +
      2 * G.crossNonEdges (sharedSet G D) (inPriv G D) := by
    rw [hU_eq, G.twoNonEdgesIn_partition (inPriv G D) (sharedSet G D) (inPriv_disjoint_shared G D),
        G.crossNonEdges_symm (inPriv G D) (sharedSet G D)]
    omega
  -- Step 2: Introduce the key sums S_A, P, and sumC2
  let S_A := sumFin (fun d => if D d then G.twoNonEdgesIn (privNeigh G D d) else 0)
  let P := sumFin (fun d₁ => if D d₁ then
      sumFin (fun d₂ => if D d₂ && (d₁ != d₂) then pairEffRaw G D d₁ d₂ else 0)
    else 0)
  let sumC2 := sumFin (fun d₁ => if D d₁ then
      sumFin (fun d₂ => if D d₂ && (d₁ != d₂) then cardBool (pairShared G D d₁ d₂) else 0)
    else 0)
  have hsumC2_eq : sumC2 = 2 * cardBool (sharedDegTwo G D) := by
    have h := sum_pairShared_weight G D (fun _ => 1)
    have h1 : ∀ d₁ d₂, sumFin (fun x => if pairShared G D d₁ d₂ x then 1 else 0) =
        cardBool (pairShared G D d₁ d₂) := fun d₁ d₂ => by
      unfold cardBool; apply sumFin_congr; intro x; cases pairShared G D d₁ d₂ x <;> rfl
    have h2 : sumFin (fun x => if sharedDegTwo G D x then 1 else 0) =
        cardBool (sharedDegTwo G D) := by
      unfold cardBool; apply sumFin_congr; intro x; cases sharedDegTwo G D x <;> rfl
    rw [h2] at h
    have hL : sumC2 = sumFin (fun d₁ => if D d₁ then
        sumFin (fun d₂ => if D d₂ && (d₁ != d₂) then
          sumFin (fun x => if pairShared G D d₁ d₂ x then 1 else 0)
        else 0)
      else 0) := by
      apply sumFin_congr; intro d₁; cases D d₁ with
      | false => rfl
      | true =>
        simp only [↓reduceIte]
        apply sumFin_congr; intro d₂; cases D d₂ && (d₁ != d₂) with
        | false => rfl
        | true => simp only [↓reduceIte]; exact (h1 d₁ d₂).symm
    rw [hL, h]
  -- Step 3: Lower-bound 2 * twoNonEdgesIn (!D) in terms of 2 * S_A + P + 4 * crossEdges D sharedDegGeThree
  have hP_split : P =
      2 * sumFin (fun d₁ => if D d₁ then
            sumFin (fun d₂ => if D d₂ && (d₁ != d₂) then
              G.crossNonEdges (privNeigh G D d₁) (privNeigh G D d₂)
            else 0)
          else 0) +
      2 * sumFin (fun d₁ => if D d₁ then
            sumFin (fun d₂ => if D d₂ && (d₁ != d₂) then
              G.crossNonEdges (pairShared G D d₁ d₂) (U12 (privNeigh G D d₁) (privNeigh G D d₂))
            else 0)
          else 0) +
      sumFin (fun d₁ => if D d₁ then
            sumFin (fun d₂ => if D d₂ && (d₁ != d₂) then
              G.twoNonEdgesIn (pairShared G D d₁ d₂)
            else 0)
          else 0) := by
    change sumFin (fun d₁ => if D d₁ then
        sumFin (fun d₂ => if D d₂ && (d₁ != d₂) then
          2 * G.crossNonEdges (privNeigh G D d₁) (privNeigh G D d₂) +
          2 * G.crossNonEdges (pairShared G D d₁ d₂) (U12 (privNeigh G D d₁) (privNeigh G D d₂)) +
          G.twoNonEdgesIn (pairShared G D d₁ d₂)
        else 0)
      else 0) = _
    rw [← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_add, ← sumFin_add]
    apply sumFin_congr; intro d₁
    cases D d₁ with
    | false => simp
    | true =>
      simp only [↓reduceIte]
      rw [← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_add, ← sumFin_add]
      apply sumFin_congr; intro d₂
      cases D d₂ && (d₁ != d₂) <;> simp
  have hpriv_split := twoNonEdgesIn_inPriv_split G D
  have hsh_non := two_mul_twoNonEdgesIn_shared_ge G D
  have hsh2_cross := two_mul_crossNonEdges_sharedDegTwo_ge G D
  have hsh3_cross := crossNonEdges_sharedGeThree_ge G D humd
  have ⟨hcross_part, hDC_part⟩ := sharedSet_partition_cross G D
  have hDC2 := crossEdges_D_sharedDegTwo G D
  have hmaster_reduce :
      2 * S_A + P ≥ 2 * G.twoEdgesIn D + 4 * cardBool (inPriv G D) +
        4 * sumC2 + 4 * cardBool D * (cardBool D - 2) →
      2 * G.twoNonEdgesIn (fun v => !D v) ≥
        2 * G.twoEdgesIn D + 4 * cardBool (inPriv G D) +
        4 * G.crossEdges D (sharedSet G D) + 4 * cardBool D * (cardBool D - 2) := by
    intro hmain
    have hSA_eq : sumFin (fun d => if D d then G.twoNonEdgesIn (privNeigh G D d) else 0) = S_A := rfl
    rw [hSA_eq] at hpriv_split
    omega
  apply hmaster_reduce
  -- Step 4: Split into γ = 2 and γ ≥ 3!
  by_cases hγ2 : cardBool D = 2
  · -- Case γ = 2: D = {d₁, d₂}
    obtain ⟨d₁, hd₁⟩ := (cardBool_pos_iff D).mp (by omega)
    obtain ⟨d₂, hd₂, hne⟩ := exists_ne_of_cardBool_ge_two D hγ d₁
    have hD_only : ∀ d, D d = true → d = d₁ ∨ d = d₂ := by
      intro d hd
      by_cases h1 : d = d₁
      · exact Or.inl h1
      · by_cases h2 : d = d₂
        · exact Or.inr h2
        · have her := cardBool_erase D d₁ hd₁
          have hge2 := cardBool_ge_two_of_ne (fun v => D v && !(v == d₁))
            (by simp [hd₂, beq_false_of_ne hne]) (by simp [hd, beq_false_of_ne h1]) (Ne.symm h2)
          omega
    -- Evaluate S_A, P, sumC2, cardBool (inPriv), twoEdgesIn D on {d₁, d₂}!
    have hsumD_pair : ∀ f : Fin n → Nat,
        sumFin (fun d => if D d then f d else 0) = f d₁ + f d₂ := by
      intro f
      have heq : ∀ d, (if D d then f d else 0) = (if d == d₁ then f d₁ else 0) + (if d == d₂ then f d₂ else 0) := by
        intro d
        by_cases h1 : d = d₁
        · subst h1; simp [hd₁, beq_false_of_ne (Ne.symm hne)]
        · by_cases h2 : d = d₂
          · subst h2; simp [hd₂, beq_false_of_ne h1]
          · have hDf : D d = false := by
              cases h : D d with
              | false => rfl
              | true => rcases hD_only d h with rfl | rfl <;> contradiction
            simp [hDf, beq_false_of_ne h1, beq_false_of_ne h2]
      rw [sumFin_congr _ _ heq, sumFin_add, sumFin_single d₁ _, sumFin_single d₂ _]
    have hsumPair_pair : ∀ g : Fin n → Fin n → Nat,
        sumFin (fun a => if D a then
          sumFin (fun b => if D b && (a != b) then g a b else 0)
        else 0) = g d₁ d₂ + g d₂ d₁ := by
      intro g
      rw [hsumD_pair]
      congr 1
      · have heq : ∀ b, (if D b && (d₁ != b) then g d₁ b else 0) = (if b == d₂ then g d₁ d₂ else 0) := by
          intro b
          by_cases h2 : b = d₂
          · subst h2; simp [hd₂, bne_iff_ne.mpr (Ne.symm hne)]
          · simp only [beq_false_of_ne h2, Bool.false_eq_true, ↓reduceIte]
            cases hb : D b with
            | false => simp
            | true =>
              rcases hD_only b hb with rfl | rfl
              · simp
              · exact absurd rfl h2
        rw [sumFin_congr _ _ heq, sumFin_single d₂ _]
      · have heq : ∀ b, (if D b && (d₂ != b) then g d₂ b else 0) = (if b == d₁ then g d₂ d₁ else 0) := by
          intro b
          by_cases h1 : b = d₁
          · subst h1; simp [hd₁, bne_iff_ne.mpr hne]
          · simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte]
            cases hb : D b with
            | false => simp
            | true =>
              rcases hD_only b hb with rfl | rfl
              · exact absurd rfl h1
              · simp
        rw [sumFin_congr _ _ heq, sumFin_single d₁ _]
    have hSA_val : S_A = G.twoNonEdgesIn (privNeigh G D d₁) + G.twoNonEdgesIn (privNeigh G D d₂) :=
      hsumD_pair (fun d => G.twoNonEdgesIn (privNeigh G D d))
    have hA_val : cardBool (inPriv G D) = cardBool (privNeigh G D d₁) + cardBool (privNeigh G D d₂) := by
      rw [cardBool_inPriv_eq_sum G D]
      exact hsumD_pair (fun d => cardBool (privNeigh G D d))
    have hP_val : P = pairEffRaw G D d₁ d₂ + pairEffRaw G D d₂ d₁ :=
      hsumPair_pair (fun a b => pairEffRaw G D a b)
    have hC2_val : sumC2 = cardBool (pairShared G D d₁ d₂) + cardBool (pairShared G D d₂ d₁) :=
      hsumPair_pair (fun a b => cardBool (pairShared G D a b))
    have htwoD_val : G.twoEdgesIn D = (if G.adj d₁ d₂ then 2 else 0) := by
      have h1 : G.twoEdgesIn D = sumFin (fun a => if D a then
          sumFin (fun b => if D b && (a != b) then (if G.adj a b then 1 else 0) else 0)
        else 0) := by
        unfold SimpleGraph.twoEdgesIn
        apply sumFin_congr; intro a
        cases ha : D a with
        | false => simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]; rw [sumFin_const, Nat.mul_zero]
        | true =>
          simp only [Bool.true_and, ↓reduceIte]
          apply sumFin_congr; intro b
          cases hb : D b with
          | false => simp
          | true =>
            by_cases hab : a = b
            · subst hab; simp [G.loopless]
            · simp [bne_iff_ne.mpr hab]
      rw [h1, hsumPair_pair]
      rw [G.symm d₂ d₁]
      cases G.adj d₁ d₂ <;> simp
    have h0 : cardBool D - 2 = 0 := by omega
    rw [h0, Nat.mul_zero, Nat.add_zero, hSA_val, hA_val, hP_val, hC2_val, htwoD_val]
    cases hadj : G.adj d₁ d₂ with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.zero_add]
      have hb1 := pairTotal_ge_two_sum G D hnoIso humd hd₁ hd₂ (Ne.symm hne)
      have hb2 := pairTotal_ge_two_sum G D hnoIso humd hd₂ hd₁ hne
      omega
    | true =>
      simp only [↓reduceIte]
      have ht₁ : nonIsoInD G D d₁ = true := (nonIsoInD_iff G D d₁).mpr ⟨hd₁, d₂, hd₂, by rw [G.symm]; exact hadj⟩
      have ht₂ : nonIsoInD G D d₂ = true := (nonIsoInD_iff G D d₂).mpr ⟨hd₂, d₁, hd₁, hadj⟩
      have hb1 := pairTotal_ge_plus_two_of_nonIso G D hnoIso humd hd₁ hd₂ (Ne.symm hne) ht₁ ht₂
      have hb2 := pairTotal_ge_plus_two_of_nonIso G D hnoIso humd hd₂ hd₁ hne ht₂ ht₁
      omega
  · -- Case γ ≥ 3: clean ordered-pair summation!
    have hγ3 : cardBool D ≥ 3 := by omega
    let T := nonIsoInD G D
    -- Step 4a: Pairwise inequality for every ordered distinct pair (d₁, d₂) in D:
    --   2 * pairEffRaw(d₁, d₂) + e(d₁) + e(d₂) ≥ 8*|C_{d₁,d₂}| + 2*a(d₁) + 2*a(d₂) + 4 + 4*1_{T d₁ && T d₂}
    have hpair_ineq :
        sumFin (fun d₁ => if D d₁ then
          sumFin (fun d₂ => if D d₂ && (d₁ != d₂) then
            2 * pairEffRaw G D d₁ d₂ + G.twoNonEdgesIn (privNeigh G D d₁) + G.twoNonEdgesIn (privNeigh G D d₂)
          else 0)
        else 0) ≥
        sumFin (fun d₁ => if D d₁ then
          sumFin (fun d₂ => if D d₂ && (d₁ != d₂) then
            8 * cardBool (pairShared G D d₁ d₂) +
            2 * cardBool (privNeigh G D d₁) + 2 * cardBool (privNeigh G D d₂) +
            4 + (if T d₁ && T d₂ then 4 else 0)
          else 0)
        else 0) := by
      apply sumFin_le; intro d₁
      cases hd₁ : D d₁ with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        apply sumFin_le; intro d₂
        cases hc : (D d₂ && (d₁ != d₂)) with
        | false => simp
        | true =>
          simp only [↓reduceIte]
          have hd₂ : D d₂ = true := (Bool.and_eq_true _ _ |>.mp hc).1
          have hne : d₁ ≠ d₂ := bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp hc).2
          cases hT : (T d₁ && T d₂) with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            have h1 := pairEffRaw_ge_four G D hnoIso humd hd₁ hd₂ hne
            have h2 := pairTotal_ge_two_sum G D hnoIso humd hd₁ hd₂ hne
            omega
          | true =>
            simp only [↓reduceIte]
            have ht₁ : nonIsoInD G D d₁ = true := (Bool.and_eq_true _ _ |>.mp hT).1
            have ht₂ : nonIsoInD G D d₂ = true := (Bool.and_eq_true _ _ |>.mp hT).2
            have h1 := pairEffRaw_ge_six_of_nonIso G D hnoIso humd hd₁ hd₂ hne ht₁ ht₂
            have h2 := pairTotal_ge_plus_two_of_nonIso G D hnoIso humd hd₁ hd₂ hne ht₁ ht₂
            omega
    -- Step 4b: Also P ≥ 4 * sumC2 + 4 * γ * (γ - 1) + 2 * t * (t - 1) (so Q ≥ 0!)
    have hP_ge_base :
        P ≥ 4 * sumC2 + 4 * (cardBool D * (cardBool D - 1)) + 2 * (cardBool T * (cardBool T - 1)) := by
      have hpt :
          sumFin (fun d₁ => if D d₁ then
            sumFin (fun d₂ => if D d₂ && (d₁ != d₂) then pairEffRaw G D d₁ d₂ else 0)
          else 0) ≥
          sumFin (fun d₁ => if D d₁ then
            sumFin (fun d₂ => if D d₂ && (d₁ != d₂) then
              4 * cardBool (pairShared G D d₁ d₂) + 4 + (if T d₁ && T d₂ then 2 else 0)
            else 0)
          else 0) := by
        apply sumFin_le; intro d₁
        cases hd₁ : D d₁ with
        | false => simp
        | true =>
          simp only [↓reduceIte]
          apply sumFin_le; intro d₂
          cases hc : (D d₂ && (d₁ != d₂)) with
          | false => simp
          | true =>
            simp only [↓reduceIte]
            have hd₂ : D d₂ = true := (Bool.and_eq_true _ _ |>.mp hc).1
            have hne : d₁ ≠ d₂ := bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp hc).2
            cases hT : (T d₁ && T d₂) with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
              exact pairEffRaw_ge_four G D hnoIso humd hd₁ hd₂ hne
            | true =>
              simp only [↓reduceIte]
              have ht₁ : nonIsoInD G D d₁ = true := (Bool.and_eq_true _ _ |>.mp hT).1
              have ht₂ : nonIsoInD G D d₂ = true := (Bool.and_eq_true _ _ |>.mp hT).2
              exact pairEffRaw_ge_six_of_nonIso G D hnoIso humd hd₁ hd₂ hne ht₁ ht₂
      -- Evaluate the three pieces on RHS
      have hT_sub : ∀ d, T d = true → D d = true := fun d ht => ((nonIsoInD_iff G D d).mp ht).1
      have hT_sum : sumFin (fun d₁ => if D d₁ then
            sumFin (fun d₂ => if D d₂ && (d₁ != d₂) then (if T d₁ && T d₂ then 2 else 0) else 0)
          else 0) = 2 * (cardBool T * (cardBool T - 1)) := by
        rw [← sum_ordered_pairs_const T 2]
        apply sumFin_congr; intro d₁
        cases ht₁ : T d₁ with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
          cases D d₁ with
          | false => rfl
          | true =>
            simp only [↓reduceIte]
            have h0 : ∀ d₂, (if D d₂ && (d₁ != d₂) then 0 else 0) = 0 := fun d₂ => by cases D d₂ && (d₁ != d₂) <;> rfl
            rw [sumFin_congr _ (fun _ => 0) h0, sumFin_const, Nat.mul_zero]
        | true =>
          simp only [hT_sub d₁ ht₁, Bool.true_and, ↓reduceIte]
          apply sumFin_congr; intro d₂
          cases ht₂ : T d₂ with
          | false => simp
          | true => simp [hT_sub d₂ ht₂]
      have hRHS_eq :
          sumFin (fun d₁ => if D d₁ then
            sumFin (fun d₂ => if D d₂ && (d₁ != d₂) then
              4 * cardBool (pairShared G D d₁ d₂) + 4 + (if T d₁ && T d₂ then 2 else 0)
            else 0)
          else 0) =
          4 * sumC2 + 4 * (cardBool D * (cardBool D - 1)) + 2 * (cardBool T * (cardBool T - 1)) := by
        rw [← hT_sum, ← sum_ordered_pairs_const D 4]
        have h4C2 : 4 * sumC2 = sumFin (fun d₁ => if D d₁ then
            sumFin (fun d₂ => if D d₂ && (d₁ != d₂) then 4 * cardBool (pairShared G D d₁ d₂) else 0)
          else 0) := by
          change 4 * sumFin (fun d₁ => if D d₁ then
              sumFin (fun d₂ => if D d₂ && (d₁ != d₂) then cardBool (pairShared G D d₁ d₂) else 0)
            else 0) = _
          rw [← sumFin_mul_left]; apply sumFin_congr; intro d₁
          cases D d₁ with
          | false => simp
          | true =>
            simp only [↓reduceIte]; rw [← sumFin_mul_left]; apply sumFin_congr; intro d₂
            cases D d₂ && (d₁ != d₂) <;> simp
        rw [h4C2, ← sumFin_add, ← sumFin_add]
        apply sumFin_congr; intro d₁
        cases D d₁ with
        | false => simp
        | true =>
          simp only [↓reduceIte, ← sumFin_add]
          apply sumFin_congr; intro d₂
          cases D d₂ && (d₁ != d₂) <;> simp
      change sumFin (fun d₁ => if D d₁ then
          sumFin (fun d₂ => if D d₂ && (d₁ != d₂) then pairEffRaw G D d₁ d₂ else 0)
        else 0) ≥ _
      rw [← hRHS_eq]; exact hpt
    -- Step 4c: Evaluate LHS and RHS of hpair_ineq!
    have hT_sub : ∀ d, T d = true → D d = true := fun d ht => ((nonIsoInD_iff G D d).mp ht).1
    have hLHS_eq :
        sumFin (fun d₁ => if D d₁ then
          sumFin (fun d₂ => if D d₂ && (d₁ != d₂) then
            2 * pairEffRaw G D d₁ d₂ + G.twoNonEdgesIn (privNeigh G D d₁) + G.twoNonEdgesIn (privNeigh G D d₂)
          else 0)
        else 0) = 2 * P + 2 * ((cardBool D - 1) * S_A) := by
      have hL1 : 2 * P = sumFin (fun d₁ => if D d₁ then
          sumFin (fun d₂ => if D d₂ && (d₁ != d₂) then 2 * pairEffRaw G D d₁ d₂ else 0)
        else 0) := by
        change 2 * sumFin (fun d₁ => if D d₁ then
            sumFin (fun d₂ => if D d₂ && (d₁ != d₂) then pairEffRaw G D d₁ d₂ else 0)
          else 0) = _
        rw [← sumFin_mul_left]; apply sumFin_congr; intro d₁
        cases D d₁ with
        | false => simp
        | true =>
          simp only [↓reduceIte]; rw [← sumFin_mul_left]; apply sumFin_congr; intro d₂
          cases D d₂ && (d₁ != d₂) <;> simp
      have hL2 := sum_ordered_pairs_left D (fun d => G.twoNonEdgesIn (privNeigh G D d))
      have hL3 := sum_ordered_pairs_right D (fun d => G.twoNonEdgesIn (privNeigh G D d))
      have hsplit : sumFin (fun d₁ => if D d₁ then sumFin (fun d₂ => if D d₂ && (d₁ != d₂) then
            2 * pairEffRaw G D d₁ d₂ + G.twoNonEdgesIn (privNeigh G D d₁) + G.twoNonEdgesIn (privNeigh G D d₂)
          else 0) else 0) =
        sumFin (fun d₁ => if D d₁ then sumFin (fun d₂ => if D d₂ && (d₁ != d₂) then 2 * pairEffRaw G D d₁ d₂ else 0) else 0) +
        sumFin (fun d₁ => if D d₁ then sumFin (fun d₂ => if D d₂ && (d₁ != d₂) then G.twoNonEdgesIn (privNeigh G D d₁) else 0) else 0) +
        sumFin (fun d₁ => if D d₁ then sumFin (fun d₂ => if D d₂ && (d₁ != d₂) then G.twoNonEdgesIn (privNeigh G D d₂) else 0) else 0) := by
        rw [← sumFin_add, ← sumFin_add]
        apply sumFin_congr; intro d₁; cases D d₁ with
        | false => simp
        | true => simp only [↓reduceIte, ← sumFin_add]; apply sumFin_congr; intro d₂; cases D d₂ && (d₁ != d₂) <;> simp
      rw [hsplit, ← hL1, hL2, hL3]
      change 2 * P + (cardBool D - 1) * S_A + (cardBool D - 1) * S_A = 2 * P + 2 * ((cardBool D - 1) * S_A)
      omega
    have hRHS_eq :
        sumFin (fun d₁ => if D d₁ then
          sumFin (fun d₂ => if D d₂ && (d₁ != d₂) then
            8 * cardBool (pairShared G D d₁ d₂) +
            2 * cardBool (privNeigh G D d₁) + 2 * cardBool (privNeigh G D d₂) +
            4 + (if T d₁ && T d₂ then 4 else 0)
          else 0)
        else 0) =
        8 * sumC2 + 4 * ((cardBool D - 1) * cardBool (inPriv G D)) +
        4 * (cardBool D * (cardBool D - 1)) + 4 * (cardBool T * (cardBool T - 1)) := by
      have hR1 : 8 * sumC2 = sumFin (fun d₁ => if D d₁ then
          sumFin (fun d₂ => if D d₂ && (d₁ != d₂) then 8 * cardBool (pairShared G D d₁ d₂) else 0)
        else 0) := by
        change 8 * sumFin (fun d₁ => if D d₁ then
            sumFin (fun d₂ => if D d₂ && (d₁ != d₂) then cardBool (pairShared G D d₁ d₂) else 0)
          else 0) = _
        rw [← sumFin_mul_left]; apply sumFin_congr; intro d₁
        cases D d₁ with
        | false => simp
        | true =>
          simp only [↓reduceIte]; rw [← sumFin_mul_left]; apply sumFin_congr; intro d₂
          cases D d₂ && (d₁ != d₂) <;> simp
      have hR2 : sumFin (fun d₁ => if D d₁ then
            sumFin (fun d₂ => if D d₂ && (d₁ != d₂) then 2 * cardBool (privNeigh G D d₁) else 0)
          else 0) = 2 * ((cardBool D - 1) * cardBool (inPriv G D)) := by
        rw [sum_ordered_pairs_left D (fun d => 2 * cardBool (privNeigh G D d))]
        have : sumFin (fun d => if D d then 2 * cardBool (privNeigh G D d) else 0) =
            2 * cardBool (inPriv G D) := by
          rw [cardBool_inPriv_eq_sum G D, ← sumFin_mul_left]
          apply sumFin_congr; intro d; cases D d <;> simp
        rw [this, Nat.mul_left_comm]
      have hR3 : sumFin (fun d₁ => if D d₁ then
            sumFin (fun d₂ => if D d₂ && (d₁ != d₂) then 2 * cardBool (privNeigh G D d₂) else 0)
          else 0) = 2 * ((cardBool D - 1) * cardBool (inPriv G D)) := by
        rw [sum_ordered_pairs_right D (fun d => 2 * cardBool (privNeigh G D d))]
        have : sumFin (fun d => if D d then 2 * cardBool (privNeigh G D d) else 0) =
            2 * cardBool (inPriv G D) := by
          rw [cardBool_inPriv_eq_sum G D, ← sumFin_mul_left]
          apply sumFin_congr; intro d; cases D d <;> simp
        rw [this, Nat.mul_left_comm]
      have hR4 := sum_ordered_pairs_const D 4
      have hR5 : sumFin (fun d₁ => if D d₁ then
            sumFin (fun d₂ => if D d₂ && (d₁ != d₂) then (if T d₁ && T d₂ then 4 else 0) else 0)
          else 0) = 4 * (cardBool T * (cardBool T - 1)) := by
        rw [← sum_ordered_pairs_const T 4]
        apply sumFin_congr; intro d₁
        cases ht₁ : T d₁ with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
          cases D d₁ with
          | false => rfl
          | true =>
            simp only [↓reduceIte]
            have h0 : ∀ d₂, (if D d₂ && (d₁ != d₂) then 0 else 0) = 0 := fun d₂ => by cases D d₂ && (d₁ != d₂) <;> rfl
            rw [sumFin_congr _ (fun _ => 0) h0, sumFin_const, Nat.mul_zero]
        | true =>
          simp only [hT_sub d₁ ht₁, Bool.true_and, ↓reduceIte]
          apply sumFin_congr; intro d₂
          cases ht₂ : T d₂ with
          | false => simp
          | true => simp [hT_sub d₂ ht₂]
      have hsplit : sumFin (fun d₁ => if D d₁ then sumFin (fun d₂ => if D d₂ && (d₁ != d₂) then
            8 * cardBool (pairShared G D d₁ d₂) +
            2 * cardBool (privNeigh G D d₁) + 2 * cardBool (privNeigh G D d₂) +
            4 + (if T d₁ && T d₂ then 4 else 0)
          else 0) else 0) =
        sumFin (fun d₁ => if D d₁ then sumFin (fun d₂ => if D d₂ && (d₁ != d₂) then 8 * cardBool (pairShared G D d₁ d₂) else 0) else 0) +
        sumFin (fun d₁ => if D d₁ then sumFin (fun d₂ => if D d₂ && (d₁ != d₂) then 2 * cardBool (privNeigh G D d₁) else 0) else 0) +
        sumFin (fun d₁ => if D d₁ then sumFin (fun d₂ => if D d₂ && (d₁ != d₂) then 2 * cardBool (privNeigh G D d₂) else 0) else 0) +
        sumFin (fun d₁ => if D d₁ then sumFin (fun d₂ => if D d₂ && (d₁ != d₂) then 4 else 0) else 0) +
        sumFin (fun d₁ => if D d₁ then sumFin (fun d₂ => if D d₂ && (d₁ != d₂) then (if T d₁ && T d₂ then 4 else 0) else 0) else 0) := by
        rw [← sumFin_add, ← sumFin_add, ← sumFin_add, ← sumFin_add]
        apply sumFin_congr; intro d₁; cases D d₁ with
        | false => simp
        | true => simp only [↓reduceIte, ← sumFin_add]; apply sumFin_congr; intro d₂; cases D d₂ && (d₁ != d₂) <;> simp
      rw [hsplit, ← hR1, hR2, hR3, hR4, hR5]
      omega
    rw [hLHS_eq, hRHS_eq] at hpair_ineq
    -- Step 4d: Algebraic finale!
    -- Let Q = P - (4*sumC2 + 4*γ*(γ-1) + 2*t*(t-1)) ≥ 0.
    let Q := P - (4 * sumC2 + 4 * (cardBool D * (cardBool D - 1)) + 2 * (cardBool T * (cardBool T - 1)))
    have hPQ : P = Q + (4 * sumC2 + 4 * (cardBool D * (cardBool D - 1)) + 2 * (cardBool T * (cardBool T - 1))) := by
      omega
    -- hpair_ineq says: 2*Q + 2*(γ-1)*S_A + 4*γ*(γ-1) ≥ 4*(γ-1)*|A|!
    have hQ_ineq : 2 * Q + (cardBool D - 1) * (2 * S_A + 4 * cardBool D) ≥
        (cardBool D - 1) * (4 * cardBool (inPriv G D)) := by
      rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc]
      have h1 : (cardBool D - 1) * 2 = 2 * (cardBool D - 1) := Nat.mul_comm _ _
      have h2 : (cardBool D - 1) * 4 * cardBool D = 4 * (cardBool D * (cardBool D - 1)) := by
        rw [Nat.mul_comm (cardBool D - 1) 4, Nat.mul_assoc, Nat.mul_comm (cardBool D - 1) (cardBool D)]
      have h3 : (cardBool D - 1) * 4 = 4 * (cardBool D - 1) := Nat.mul_comm _ _
      rw [h1, h2, h3, Nat.mul_assoc 2, Nat.mul_assoc 4]
      omega
    have hQ_final : Q + 2 * S_A + 4 * cardBool D ≥ 4 * cardBool (inPriv G D) := by
      by_cases hcase : 4 * cardBool (inPriv G D) ≤ 2 * S_A + 4 * cardBool D
      · omega
      · let X := 4 * cardBool (inPriv G D) - (2 * S_A + 4 * cardBool D)
        have hX_def : 4 * cardBool (inPriv G D) = (2 * S_A + 4 * cardBool D) + X := by omega
        have hQ_ineq' : 2 * Q + (cardBool D - 1) * (2 * S_A + 4 * cardBool D) ≥
            (cardBool D - 1) * (2 * S_A + 4 * cardBool D) + (cardBool D - 1) * X := by
          rw [← Nat.mul_add, ← hX_def]; exact hQ_ineq
        have h2Q : 2 * Q ≥ (cardBool D - 1) * X := by omega
        have hge2 : cardBool D - 1 ≥ 2 := by omega
        have hmul : (cardBool D - 1) * X ≥ 2 * X := Nat.mul_le_mul_right X hge2
        omega
    -- Bound twoEdgesIn D ≤ t * (t - 1) and connect γ*(γ-1) - γ = γ*(γ-2)!
    have htwoD_le : G.twoEdgesIn D ≤ cardBool T * (cardBool T - 1) := by
      rw [twoEdgesIn_D_eq_twoEdgesIn_nonIso G D]
      exact G.twoEdgesIn_le_card_mul T
    have hγ_id : cardBool D * (cardBool D - 1) = cardBool D * (cardBool D - 2) + cardBool D := by
      have h1 : cardBool D - 1 = (cardBool D - 2) + 1 := by omega
      rw [h1, Nat.mul_add, Nat.mul_one]
    have h4γ_id : 4 * cardBool D * (cardBool D - 2) = 4 * (cardBool D * (cardBool D - 2)) :=
      Nat.mul_assoc 4 _ _
    omega

/-- **Main Theorem (Upper Bound)**:
For every simple graph `G` of order `n` without isolated vertices having a unique minimum
dominating set `D` of size `γ = cardBool D ≥ 2`,
  `2 * G.edgeCount ≤ (n - γ) * (n - γ - 1) - 2 * γ * (γ - 2)`. -/
theorem fischermann_two_edge_upper_bound (G : SimpleGraph n) (D : Fin n → Bool)
    (hnoIso : G.noIsolated) (humd : G.isUniqueMinDomSet D)
    (hγ : cardBool D ≥ 2) :
    2 * G.edgeCount + 2 * cardBool D * (cardBool D - 2) ≤
      (n - cardBool D) * (n - cardBool D - 1) := by
  have hpart := G.twoEdgeCount_partition D
  have htwo := G.twoEdgeCount_eq_two_mul_edgeCount
  have hcompl := G.twoEdgesIn_add_twoNonEdgesIn (fun v => !D v)
  have hcard_compl : cardBool (fun v => !D v) = n - cardBool D := by
    have := cardBool_compl D; omega
  rw [hcard_compl] at hcompl
  -- Split crossEdges D (!D) = crossEdges D (inPriv) + crossEdges D (sharedSet)
  have hcross_U : G.crossEdges D (fun v => !D v) =
      cardBool (inPriv G D) + G.crossEdges D (sharedSet G D) := by
    rw [← crossEdges_D_A_eq_card_A G D]
    unfold SimpleGraph.crossEdges
    rw [← sumFin_add]
    apply sumFin_congr; intro d
    rw [← sumFin_add]
    apply sumFin_congr; intro v
    simp only [not_D_eq_inPriv_or_shared G D v]
    cases hp : inPriv G D v with
    | true => simp [inPriv_disjoint_shared G D v hp]
    | false => simp
  have hmaster := two_mul_twoNonEdgesIn_compl_ge G D hnoIso humd hγ
  have h4eq : 4 * cardBool D * (cardBool D - 2) = 2 * (2 * cardBool D * (cardBool D - 2)) := by
    rw [show 4 * cardBool D = 2 * (2 * cardBool D) by omega, Nat.mul_assoc]
  omega

/-- **Main Theorem (Edge Count Form)**:
`G.edgeCount ≤ (n - γ) * (n - γ - 1) / 2 - γ * (γ - 2)`. -/
theorem fischermann_upper_bound (G : SimpleGraph n) (D : Fin n → Bool)
    (hnoIso : G.noIsolated) (humd : G.isUniqueMinDomSet D)
    (hγ : cardBool D ≥ 2) :
    G.edgeCount ≤ (n - cardBool D) * (n - cardBool D - 1) / 2 - cardBool D * (cardBool D - 2) := by
  have h2 := fischermann_two_edge_upper_bound G D hnoIso humd hγ
  -- Note: (n - γ) * (n - γ - 1) is always even, so 2 * ((n - γ) * (n - γ - 1) / 2) = (n - γ) * (n - γ - 1)!
  have heven : ∀ m : Nat, m * (m - 1) % 2 = 0 := by
    intro m
    cases m with
    | zero => simp
    | succ k =>
      have hk : k = 2 * (k / 2) + k % 2 := (Nat.div_add_mod k 2).symm
      cases hmod : k % 2 with
      | zero =>
        have hk0 : k = 2 * (k / 2) := by omega
        have : (k + 1) * k = 2 * ((k + 1) * (k / 2)) := by
          calc (k + 1) * k = (k + 1) * (2 * (k / 2)) := by rw [← hk0]
            _ = 2 * ((k + 1) * (k / 2)) := by rw [Nat.mul_left_comm]
        simp only [Nat.add_sub_cancel]; omega
      | succ r =>
        have hk1 : k = 2 * (k / 2) + 1 := by omega
        have : (k + 1) * k = 2 * ((k / 2 + 1) * k) := by
          rw [show k + 1 = 2 * (k / 2 + 1) by omega, Nat.mul_assoc]
        simp only [Nat.add_sub_cancel]; omega
  have hm := heven (n - cardBool D)
  have h2eq : 2 * cardBool D * (cardBool D - 2) = 2 * (cardBool D * (cardBool D - 2)) := Nat.mul_assoc 2 _ _
  omega

end MainTheorem

end FischermannUMD
