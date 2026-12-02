/-
  VinceConnectedPartitions/Main.lean
  Complete proof of Andrew Vince (2017), Conjecture 3
  ("Counting connected sets and connected partitions of a graph",
   Australas. J. Combin. 67(2), 2017, 281–293, p. 292).

  Main theorems proved:
  1. `star_partition_bound`: For any subset R ⊆ V(G),
       ∏_{v ∉ R} (|N_G(v) ∩ R| + 1) ≤ P(G).
  2. `degree_product_lower_bound`: For every simple graph G of order n ≥ 1,
       ∏_{v ∈ V(G)} (d_G(v) + 1) ≤ P(G)^4.
  3. `min_degree_lower_bound`: If δ(G) ≥ d, then (d + 1)^n ≤ P(G)^4.
  4. `vince_conjecture_3`: Every dense family of graphs (unbounded minimum degree)
       has super-exponential connected-partition growth (lim inf P(G)^(1/n) = ∞).

  Pure Lean 4.36.0, zero external dependencies.
-/
import VinceConnectedPartitions.Basic

namespace VinceConnectedPartitions

/-! ### Helper lemma: `List.finRange` vs `List.range` for `natProd` -/

private theorem map_val_finRange (m : Nat) : (List.finRange m).map Fin.val = List.range m := by
  apply List.ext_getElem <;> simp

private theorem natProd_finRange_eq_range (m : Nat) (g : Fin m → Nat) :
    natProd ((List.finRange m).map g) =
    natProd ((List.range m).map (fun i => if hi : i < m then g ⟨i, hi⟩ else 1)) := by
  rw [← map_val_finRange m, List.map_map]
  apply natProd_map_eq
  intro j _
  simp [j.isLt]

/-! ### Complete enumeration of all `2^n` vertex subsets `R : Fin n → Bool` -/

def allSubsets (n : Nat) : List (Fin n → Bool) :=
  enumFuncsAux (fun _ => [false, true]) (fun _ => false) n (Nat.le_refl n)

theorem allSubsets_nodup (n : Nat) : (allSubsets n).Nodup :=
  enumFuncsAux_nodup _ (fun _ => by simp) _ n (Nat.le_refl n)

theorem allSubsets_mem (n : Nat) (R : Fin n → Bool) : R ∈ allSubsets n := by
  unfold allSubsets
  rw [enumFuncsAux_mem]
  refine ⟨fun i _ => ?_, fun i hi => absurd hi (Nat.not_le_of_lt i.isLt)⟩
  cases R i <;> simp

theorem allSubsets_length (n : Nat) : (allSubsets n).length = 2 ^ n := by
  unfold allSubsets
  rw [enumFuncsAux_length]
  have hconst : (List.range n).map (fun i => if hi : i < n then ([false, true] : List Bool).length else 1) =
      (List.range n).map (fun _ => 2) := by
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    simp [hi]
  rw [hconst, natProd_map_const, List.length_range]

/-! ### Star-partition injection for a fixed subset `R : Fin n → Bool` -/

def starChoices {n : Nat} (G : SimpleGraph n) (R : Fin n → Bool) (v : Fin n) : List (Fin n) :=
  if R v then [v] else v :: (List.finRange n).filter (fun u => G.adj v u && R u)

theorem starChoices_nodup {n : Nat} (G : SimpleGraph n) (R : Fin n → Bool) (v : Fin n) :
    (starChoices G R v).Nodup := by
  unfold starChoices
  by_cases hv : R v
  · simp [hv]
  · simp only [hv, Bool.false_eq_true, ↓reduceIte, List.nodup_cons]
    refine ⟨?_, (List.nodup_finRange n).filter _⟩
    rw [List.mem_filter]
    intro ⟨_, hcond⟩
    simp [G.loopless] at hcond

theorem starChoices_length {n : Nat} (G : SimpleGraph n) (R : Fin n → Bool) (v : Fin n) :
    (starChoices G R v).length = if R v then 1 else G.degInR R v + 1 := by
  unfold starChoices SimpleGraph.degInR
  by_cases hv : R v <;> simp [hv]

theorem mem_starChoices {n : Nat} (G : SimpleGraph n) (R : Fin n → Bool) (v w : Fin n) :
    w ∈ starChoices G R v ↔
      (R v = true ∧ w = v) ∨ (R v = false ∧ (w = v ∨ (G.adj v w = true ∧ R w = true))) := by
  unfold starChoices
  by_cases hv : R v
  · simp [hv]
  · simp [hv, List.mem_finRange]

def allStarFuncs {n : Nat} (G : SimpleGraph n) (R : Fin n → Bool) : List (Fin n → Fin n) :=
  enumFuncsAux (starChoices G R) id n (Nat.le_refl n)

theorem allStarFuncs_nodup {n : Nat} (G : SimpleGraph n) (R : Fin n → Bool) :
    (allStarFuncs G R).Nodup :=
  enumFuncsAux_nodup _ (starChoices_nodup G R) _ n (Nat.le_refl n)

theorem allStarFuncs_length {n : Nat} (G : SimpleGraph n) (R : Fin n → Bool) :
    (allStarFuncs G R).length =
    natProd ((List.finRange n).map (fun v => if R v then 1 else G.degInR R v + 1)) := by
  unfold allStarFuncs
  rw [enumFuncsAux_length, natProd_finRange_eq_range]
  apply natProd_map_eq
  intro i _
  by_cases hi : i < n
  · simp [hi, starChoices_length]
  · simp [hi]

theorem mem_allStarFuncs {n : Nat} (G : SimpleGraph n) (R : Fin n → Bool) (φ : Fin n → Fin n) :
    φ ∈ allStarFuncs G R ↔ ∀ v : Fin n, φ v ∈ starChoices G R v := by
  unfold allStarFuncs
  rw [enumFuncsAux_mem]
  exact ⟨fun ⟨h1, _⟩ v => h1 v v.isLt, fun h => ⟨fun v _ => h v, fun v hv => absurd hv (Nat.not_le_of_lt v.isLt)⟩⟩

/-- Minimum element of a list of `Fin n`, with fallback `d`. -/
def minFin {n : Nat} : List (Fin n) → Fin n → Fin n
  | [], d => d
  | x :: xs, d =>
    let m := minFin xs d
    if x.val ≤ m.val then x else m

private theorem minFin_mem {n : Nat} (l : List (Fin n)) (d : Fin n) :
    minFin l d = d ∨ minFin l d ∈ l := by
  induction l with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    simp only [minFin]
    split
    · exact Or.inr (by simp)
    · rcases ih with h | h
      · exact Or.inl h
      · exact Or.inr (by simp [h])

private theorem minFin_le_default {n : Nat} (l : List (Fin n)) (d : Fin n) :
    (minFin l d).val ≤ d.val := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [minFin]
    split <;> omega

private theorem minFin_le_mem {n : Nat} (l : List (Fin n)) (d : Fin n) {x : Fin n} (hx : x ∈ l) :
    (minFin l d).val ≤ x.val := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    simp only [minFin]
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hys
    · split <;> omega
    · have := ih hys
      split <;> omega

/-- Canonical minimum-vertex representative of `v`'s star block under `φ`. -/
def repOf {n : Nat} (φ : Fin n → Fin n) (v : Fin n) : Fin n :=
  minFin ((List.finRange n).filter (fun w => decide (φ w = φ v))) v

private theorem φ_repOf {n : Nat} (φ : Fin n → Fin n) (v : Fin n) :
    φ (repOf φ v) = φ v := by
  unfold repOf
  rcases minFin_mem ((List.finRange n).filter (fun w => decide (φ w = φ v))) v with h | h
  · rw [h]
  · rw [List.mem_filter] at h
    exact of_decide_eq_true h.2

private theorem repOf_le {n : Nat} (φ : Fin n → Fin n) (v : Fin n) :
    (repOf φ v).val ≤ v.val :=
  minFin_le_default _ v

private theorem repOf_le_of_eq {n : Nat} (φ : Fin n → Fin n) {u v : Fin n} (h : φ u = φ v) :
    (repOf φ v).val ≤ u.val := by
  unfold repOf
  apply minFin_le_mem
  rw [List.mem_filter]
  exact ⟨List.mem_finRange u, decide_eq_true h⟩

private theorem repOf_eq_iff {n : Nat} (φ : Fin n → Fin n) (u v : Fin n) :
    repOf φ u = repOf φ v ↔ φ u = φ v := by
  constructor
  · intro h
    have h1 := φ_repOf φ u
    have h2 := φ_repOf φ v
    rw [h] at h1
    exact h1.symm.trans h2
  · intro h
    have hle1 : (repOf φ u).val ≤ (repOf φ v).val := by
      have hφ : φ (repOf φ v) = φ u := (φ_repOf φ v).trans h.symm
      exact repOf_le_of_eq φ hφ
    have hle2 : (repOf φ v).val ≤ (repOf φ u).val := by
      have hφ : φ (repOf φ u) = φ v := (φ_repOf φ u).trans h
      exact repOf_le_of_eq φ hφ
    exact Fin.ext (Nat.le_antisymm hle1 hle2)

private theorem starFunc_idemp {n : Nat} {G : SimpleGraph n} {R : Fin n → Bool}
    {φ : Fin n → Fin n} (hφ : ∀ v, φ v ∈ starChoices G R v) (v : Fin n) :
    φ (φ v) = φ v := by
  have hv := (mem_starChoices G R v (φ v)).mp (hφ v)
  rcases hv with ⟨_, heq⟩ | ⟨_, heq | ⟨_, hR⟩⟩
  · rw [heq]; exact heq
  · rw [heq]; exact heq
  · have h2 := (mem_starChoices G R (φ v) (φ (φ v))).mp (hφ (φ v))
    rcases h2 with ⟨_, heq⟩ | ⟨hfalse, _⟩
    · exact heq
    · rw [hR] at hfalse; cases hfalse

private theorem repOf_isConnectedPartition {n : Nat} {G : SimpleGraph n} {R : Fin n → Bool}
    {φ : Fin n → Fin n} (hφ : ∀ v, φ v ∈ starChoices G R v) :
    IsConnectedPartition G (repOf φ) := by
  refine ⟨?_, repOf_le φ, ?_⟩
  · intro v
    exact (repOf_eq_iff φ (repOf φ v) v).mpr (φ_repOf φ v)
  · intro u v huv
    have hφuv : φ u = φ v := (repOf_eq_iff φ u v).mp huv
    let c := φ u
    have hrep_c : repOf φ c = repOf φ u := (repOf_eq_iff φ c u).mpr (starFunc_idemp hφ u)
    -- u reaches c in ≤ 1 step
    have hu_to_c : ReachableInBlock G (repOf φ) (repOf φ u) u c := by
      have hu := (mem_starChoices G R u c).mp (hφ u)
      rcases hu with ⟨_, heq⟩ | ⟨_, heq | ⟨hadj, _⟩⟩
      · rw [← heq]; exact ReachableInBlock.refl rfl
      · rw [← heq]; exact ReachableInBlock.refl rfl
      · exact ReachableInBlock.step (ReachableInBlock.refl rfl) hadj hrep_c
    -- c reaches v in ≤ 1 step
    have hv := (mem_starChoices G R v c).mp (by show φ u ∈ starChoices G R v; rw [hφuv]; exact hφ v)
    rcases hv with ⟨_, heq⟩ | ⟨_, heq | ⟨hadj, _⟩⟩
    · rw [← heq]; exact hu_to_c
    · rw [← heq]; exact hu_to_c
    · exact ReachableInBlock.step hu_to_c ((G.symm v c).symm.trans hadj) huv.symm

private theorem repOf_injOn {n : Nat} {G : SimpleGraph n} {R : Fin n → Bool}
    {φ1 φ2 : Fin n → Fin n}
    (h1 : ∀ v, φ1 v ∈ starChoices G R v)
    (h2 : ∀ v, φ2 v ∈ starChoices G R v)
    (heq : repOf φ1 = repOf φ2) : φ1 = φ2 := by
  funext v
  have hv1 := (mem_starChoices G R v (φ1 v)).mp (h1 v)
  have hv2 := (mem_starChoices G R v (φ2 v)).mp (h2 v)
  rcases hv1 with ⟨hRv, hφ1v⟩ | ⟨hRv, hφ1v | ⟨_, hRu⟩⟩
  · rcases hv2 with ⟨_, hφ2v⟩ | ⟨hRv', _⟩
    · exact hφ1v.trans hφ2v.symm
    · rw [hRv] at hRv'; cases hRv'
  · -- φ1 v = v; show φ2 v = v
    rcases hv2 with ⟨hRv', _⟩ | ⟨_, hφ2v | ⟨_, hRu2⟩⟩
    · rw [hRv] at hRv'; cases hRv'
    · exact hφ1v.trans hφ2v.symm
    · -- Contradiction: u = φ2 v ∈ R implies repOf φ2 u = repOf φ2 v, hence repOf φ1 u = repOf φ1 v
      let u := φ2 v
      have hφ2u : φ2 u = u := by
        have := (mem_starChoices G R u (φ2 u)).mp (h2 u)
        rcases this with ⟨_, h⟩ | ⟨hfalse, _⟩
        · exact h
        · rw [hRu2] at hfalse; cases hfalse
      have hrep2 : repOf φ2 u = repOf φ2 v := (repOf_eq_iff φ2 u v).mpr hφ2u
      have hrep1 : repOf φ1 u = repOf φ1 v := by rw [heq]; exact hrep2
      have hφ1eq : φ1 u = φ1 v := (repOf_eq_iff φ1 u v).mp hrep1
      have hφ1u : φ1 u = u := by
        have := (mem_starChoices G R u (φ1 u)).mp (h1 u)
        rcases this with ⟨_, h⟩ | ⟨hfalse, _⟩
        · exact h
        · rw [hRu2] at hfalse; cases hfalse
      have huv : u = v := hφ1u.symm.trans (hφ1eq.trans hφ1v)
      change R u = true at hRu2; rw [huv, hRv] at hRu2
      cases hRu2
  · -- φ1 v = u ∈ R
    let u := φ1 v
    have hφ1u : φ1 u = u := by
      have := (mem_starChoices G R u (φ1 u)).mp (h1 u)
      rcases this with ⟨_, h⟩ | ⟨hfalse, _⟩
      · exact h
      · rw [hRu] at hfalse; cases hfalse
    have hrep1 : repOf φ1 u = repOf φ1 v := (repOf_eq_iff φ1 u v).mpr hφ1u
    have hrep2 : repOf φ2 u = repOf φ2 v := by rw [← heq]; exact hrep1
    have hφ2eq : φ2 u = φ2 v := (repOf_eq_iff φ2 u v).mp hrep2
    have hφ2u : φ2 u = u := by
      have := (mem_starChoices G R u (φ2 u)).mp (h2 u)
      rcases this with ⟨_, h⟩ | ⟨hfalse, _⟩
      · exact h
      · rw [hRu] at hfalse; cases hfalse
    exact hφ2u.symm.trans hφ2eq

/-- **Star-Partition Lower Bound**: For any finite simple graph `G` of order `n ≥ 1`
    and any vertex subset `R : Fin n → Bool`,
    `∏_{v ∉ R} (|N_G(v) ∩ R| + 1) ≤ P(G)`. -/
theorem star_partition_bound {n : Nat} (hn : 1 ≤ n) (G : SimpleGraph n) (R : Fin n → Bool) :
    natProd ((List.finRange n).map (fun v => if R v then 1 else G.degInR R v + 1)) ≤
    connPartCount hn G := by
  rw [← allStarFuncs_length G R]
  exact card_le_connPartCount_of_inj hn G (allStarFuncs G R) (allStarFuncs_nodup G R) repOf
    (fun φ1 h1 φ2 h2 => repOf_injOn ((mem_allStarFuncs G R φ1).mp h1) ((mem_allStarFuncs G R φ2).mp h2))
    (fun φ h => repOf_isConnectedPartition ((mem_allStarFuncs G R φ).mp h))

/-! ### Subset involutions `flipOther` and `flipSelf` -/

/-- Flips membership of every vertex other than `v`, leaving `R v` unchanged. -/
def flipOther {n : Nat} (v : Fin n) (R : Fin n → Bool) : Fin n → Bool :=
  fun u => if u = v then R u else !(R u)

/-- Flips membership of `v` only, leaving all other vertices unchanged. -/
def flipSelf {n : Nat} (v : Fin n) (R : Fin n → Bool) : Fin n → Bool :=
  fun u => if u = v then !(R u) else R u

private theorem flipOther_invol {n : Nat} (v : Fin n) (R : Fin n → Bool) :
    flipOther v (flipOther v R) = R := by
  funext u
  unfold flipOther
  by_cases h : u = v <;> simp [h]

private theorem flipSelf_invol {n : Nat} (v : Fin n) (R : Fin n → Bool) :
    flipSelf v (flipSelf v R) = R := by
  funext u
  unfold flipSelf
  by_cases h : u = v <;> simp [h]

private theorem degInR_add_flipOther {n : Nat} (G : SimpleGraph n) (v : Fin n) (R : Fin n → Bool) :
    G.degInR R v + G.degInR (flipOther v R) v = G.deg v := by
  unfold SimpleGraph.degInR SimpleGraph.deg
  have hgen : ∀ l : List (Fin n),
      (l.filter (fun u => G.adj v u && R u)).length +
      (l.filter (fun u => G.adj v u && flipOther v R u)).length =
      (l.filter (fun u => G.adj v u)).length := by
    intro l
    induction l with
    | nil => simp
    | cons u us ih =>
      by_cases hadj : G.adj v u = true
      · have huv : u ≠ v := by
          intro h; subst h; rw [G.loopless] at hadj; cases hadj
        have hfl : flipOther v R u = !(R u) := by simp [flipOther, huv]
        cases hRu : R u <;> simp [hadj, hfl, hRu] <;> omega
      · have hadjf : G.adj v u = false := Bool.eq_false_iff.mpr hadj
        simp [hadjf, ih]
  exact hgen (List.finRange n)

private theorem count_not_in_R {n : Nat} (hn : 1 ≤ n) (v : Fin n) :
    ((allSubsets n).filter (fun R => !(R v))).length = 2 ^ (n - 1) := by
  let L0 := (allSubsets n).filter (fun R => !(R v))
  let L1 := (allSubsets n).filter (fun R => R v)
  have hsum : L1.length + L0.length = (allSubsets n).length := by
    have hlen : ∀ l : List (Fin n → Bool),
        (l.filter (fun R => R v)).length + (l.filter (fun R => !(R v))).length = l.length := by
      intro l
      induction l with
      | nil => simp
      | cons x xs ih => cases hx : x v <;> simp [hx] <;> omega
    exact hlen (allSubsets n)
  have hle1 : L0.length ≤ L1.length := by
    have hnd : (L0.map (flipSelf v)).Nodup := by
      apply nodup_map_of_injOn ((allSubsets_nodup n).filter _)
      intro R1 _ R2 _ heq
      have := congrArg (flipSelf v) heq
      rwa [flipSelf_invol, flipSelf_invol] at this
    have hsub : ∀ R ∈ L0.map (flipSelf v), R ∈ L1 := by
      intro R hR
      rw [List.mem_map] at hR
      rcases hR with ⟨R0, hR0, rfl⟩
      rw [List.mem_filter] at hR0 ⊢
      refine ⟨allSubsets_mem n _, ?_⟩
      simp only [flipSelf, ↓reduceIte]
      exact hR0.2
    have := length_le_of_nodup_subset hnd hsub
    simpa using this
  have hle2 : L1.length ≤ L0.length := by
    have hnd : (L1.map (flipSelf v)).Nodup := by
      apply nodup_map_of_injOn ((allSubsets_nodup n).filter _)
      intro R1 _ R2 _ heq
      have := congrArg (flipSelf v) heq
      rwa [flipSelf_invol, flipSelf_invol] at this
    have hsub : ∀ R ∈ L1.map (flipSelf v), R ∈ L0 := by
      intro R hR
      rw [List.mem_map] at hR
      rcases hR with ⟨R1, hR1, rfl⟩
      rw [List.mem_filter] at hR1 ⊢
      refine ⟨allSubsets_mem n _, ?_⟩
      simp only [flipSelf, ↓reduceIte, Bool.not_not]
      exact hR1.2
    have := length_le_of_nodup_subset hnd hsub
    simpa using this
  rw [allSubsets_length] at hsum
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ m => simp [Nat.pow_succ, Nat.mul_comm]
  rw [hpow] at hsum
  change L0.length = 2 ^ (n - 1)
  omega

/-- **Main Theorem 1 (Universal Degree-Product Lower Bound):**
    For every finite simple graph `G` of order `n ≥ 1`,
    `∏_{v ∈ V(G)} (d_G(v) + 1) ≤ P(G)^4`. -/
theorem degree_product_lower_bound {n : Nat} (hn : 1 ≤ n) (G : SimpleGraph n) :
    natProd ((List.finRange n).map (fun v => G.deg v + 1)) ≤ (connPartCount hn G) ^ 4 := by
  let h : (Fin n → Bool) → Fin n → Nat := fun R v => if R v then 1 else G.degInR R v + 1
  -- Step 1: For every R ∈ allSubsets n, ∏_v h R v ≤ P(G), so ∏_R ∏_v h R v ≤ P(G)^(2^n).
  have hstep1 : natProd ((allSubsets n).map (fun R => natProd ((List.finRange n).map (h R)))) ≤
      (connPartCount hn G) ^ (2 ^ n) := by
    rw [← allSubsets_length n, ← natProd_map_const (allSubsets n) (connPartCount hn G)]
    exact natProd_map_le (allSubsets n) _ _ (fun R _ => star_partition_bound hn G R)
  -- Step 2: Swap products and square: (∏_v ∏_R h R v)^2 ≤ P(G)^(2^(n+1)).
  rw [natProd_swap] at hstep1
  -- Step 3: For each fixed v, (∏_R h R v)^2 ≥ (G.deg v + 1)^(2^(n-1)).
  have hvert : ∀ v : Fin n,
      (G.deg v + 1) ^ (2 ^ (n - 1)) ≤
      (natProd ((allSubsets n).map (fun R => h R v))) ^ 2 := by
    intro v
    have hflip_eq : natProd ((allSubsets n).map (fun R => h (flipOther v R) v)) =
        natProd ((allSubsets n).map (fun R => h R v)) := by
      have hmap : ((allSubsets n).map (flipOther v)).map (fun R => h R v) =
          (allSubsets n).map (fun R => h (flipOther v R) v) := by
        rw [List.map_map]; rfl
      rw [← hmap]
      apply natProd_map_bijection
      · apply nodup_map_of_injOn (allSubsets_nodup n)
        intro R1 _ R2 _ heq
        have := congrArg (flipOther v) heq
        rwa [flipOther_invol, flipOther_invol] at this
      · exact allSubsets_nodup n
      · intro R
        constructor
        · intro _; exact allSubsets_mem n R
        · intro _
          rw [List.mem_map]
          exact ⟨flipOther v R, allSubsets_mem n _, flipOther_invol v R⟩
    have hsq : (natProd ((allSubsets n).map (fun R => h R v))) ^ 2 =
        natProd ((allSubsets n).map (fun R => h R v * h (flipOther v R) v)) := by
      rw [Nat.pow_two, natProd_map_mul, hflip_eq]
    rw [hsq]
    -- Split by R v = true vs R v = false
    rw [← natProd_filter_mul_not (allSubsets n) (fun R => R v)]
    have hpos1 : 1 ≤ natProd (((allSubsets n).filter (fun R => R v)).map
        (fun R => h R v * h (flipOther v R) v)) := by
      have h1 : (1 : Nat) = natProd (((allSubsets n).filter (fun R => R v)).map (fun _ => 1)) := by
        rw [natProd_map_const, Nat.one_pow]
      rw [h1]
      apply natProd_map_le
      intro R hR
      rw [List.mem_filter] at hR
      simp [h, flipOther, hR.2]
    have hge0 : (G.deg v + 1) ^ (2 ^ (n - 1)) ≤
        natProd (((allSubsets n).filter (fun R => !(R v))).map
          (fun R => h R v * h (flipOther v R) v)) := by
      rw [← count_not_in_R hn v, ← natProd_map_const _ (G.deg v + 1)]
      apply natProd_map_le
      intro R hR
      rw [List.mem_filter] at hR
      have hRv : R v = false := by cases hrv : R v <;> simp_all
      have hfl_v : flipOther v R v = false := by simp [flipOther, hRv]
      simp only [h, hRv, hfl_v, Bool.false_eq_true, ↓reduceIte]
      have hdeg := degInR_add_flipOther G v R
      have hmul : (G.degInR R v + 1) * (G.degInR (flipOther v R) v + 1) =
          G.degInR R v * G.degInR (flipOther v R) v + (G.degInR R v + G.degInR (flipOther v R) v) + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        omega
      omega
    calc (G.deg v + 1) ^ (2 ^ (n - 1))
        = 1 * (G.deg v + 1) ^ (2 ^ (n - 1)) := (Nat.one_mul _).symm
      _ ≤ natProd (((allSubsets n).filter (fun R => R v)).map (fun R => h R v * h (flipOther v R) v)) *
          natProd (((allSubsets n).filter (fun R => !(R v))).map (fun R => h R v * h (flipOther v R) v)) :=
          Nat.mul_le_mul hpos1 hge0
  -- Step 4: Multiply hvert over all v ∈ Fin n
  have hprod_pow : ∀ (l : List (Fin n)) (f : Fin n → Nat) (e : Nat),
      natProd (l.map (fun v => (f v) ^ e)) = (natProd (l.map f)) ^ e := by
    intro l f e
    induction l with
    | nil => simp [Nat.one_pow]
    | cons x xs ih =>
      simp only [List.map_cons, natProd_cons, ih, Nat.mul_pow]
  have hL : (natProd ((List.finRange n).map (fun v => G.deg v + 1))) ^ (2 ^ (n - 1)) ≤
      ((connPartCount hn G) ^ 4) ^ (2 ^ (n - 1)) := by
    calc (natProd ((List.finRange n).map (fun v => G.deg v + 1))) ^ (2 ^ (n - 1))
        = natProd ((List.finRange n).map (fun v => (G.deg v + 1) ^ (2 ^ (n - 1)))) :=
          (hprod_pow _ _ _).symm
      _ ≤ natProd ((List.finRange n).map (fun v => (natProd ((allSubsets n).map (fun R => h R v))) ^ 2)) :=
          natProd_map_le _ _ _ (fun v _ => hvert v)
      _ = (natProd ((List.finRange n).map (fun v => natProd ((allSubsets n).map (fun R => h R v))))) ^ 2 :=
          hprod_pow _ _ 2
      _ ≤ ((connPartCount hn G) ^ (2 ^ n)) ^ 2 := Nat.pow_le_pow_left hstep1 2
      _ = (connPartCount hn G) ^ (2 ^ n * 2) := (Nat.pow_mul _ _ _).symm
      _ = (connPartCount hn G) ^ (4 * 2 ^ (n - 1)) := by
          congr 1
          cases n with
          | zero => omega
          | succ m => simp [Nat.pow_succ]; omega
      _ = ((connPartCount hn G) ^ 4) ^ (2 ^ (n - 1)) := Nat.pow_mul _ 4 _
  -- Step 5: Cancel positive exponent 2^(n - 1) ≥ 1
  have hexp_pos : 0 < 2 ^ (n - 1) := Nat.pow_pos (by omega)
  exact (Nat.pow_le_pow_iff_left (Nat.ne_of_gt hexp_pos)).mp hL

/-- **Main Theorem 2 (Minimum-Degree Lower Bound):**
    For every finite simple graph `G` of order `n ≥ 1` with minimum degree at least `d`,
    `(d + 1)^n ≤ P(G)^4`. -/
theorem min_degree_lower_bound {n : Nat} (hn : 1 ≤ n) (G : SimpleGraph n) {d : Nat}
    (hd : G.HasMinDeg d) :
    (d + 1) ^ n ≤ (connPartCount hn G) ^ 4 := by
  have h1 : (d + 1) ^ n = natProd ((List.finRange n).map (fun _ => d + 1)) := by
    rw [natProd_map_const, List.length_finRange]
  rw [h1]
  exact Nat.le_trans
    (natProd_map_le (List.finRange n) (fun _ => d + 1) (fun v => G.deg v + 1)
      (fun v _ => Nat.add_le_add_right (hd v) 1))
    (degree_product_lower_bound hn G)

/-- A family of nonempty finite simple graphs. -/
structure GraphFamily where
  order : Nat → Nat
  order_pos : ∀ i : Nat, 1 ≤ order i
  graph : ∀ i : Nat, SimpleGraph (order i)

/-- A family of graphs is **dense** (Vince 2017, Section 4, p. 291) if for every `c : Nat`,
    all but finitely many graphs in the family have minimum degree strictly greater than `c`. -/
def GraphFamily.IsDense (F : GraphFamily) : Prop :=
  ∀ c : Nat, ∃ N : Nat, ∀ i : Nat, N ≤ i → (F.graph i).HasMinDeg (c + 1)

/-- A family of graphs has **super-exponential connected-partition growth**
    (Vince 2017, Section 3–4, `lim inf P(G_i)^(1/n_i) = ∞`) if for every integer `M : Nat`,
    `M^{n_i} ≤ P(G_i)` for all sufficiently large `i`. -/
def GraphFamily.HasSuperExponentialGrowth (F : GraphFamily) : Prop :=
  ∀ M : Nat, ∃ N : Nat, ∀ i : Nat, N ≤ i →
    M ^ (F.order i) ≤ connPartCount (F.order_pos i) (F.graph i)

/-- **Main Theorem 3 (Complete Proof of Andrew Vince 2017, Conjecture 3):**
    Every dense family of graphs has super-exponential growth with respect to the
    connected partition number `P(G)`. -/
theorem vince_conjecture_3 (F : GraphFamily) (hdense : F.IsDense) :
    F.HasSuperExponentialGrowth := by
  intro M
  rcases hdense (M ^ 4) with ⟨N, hN⟩
  refine ⟨N, fun i hi => ?_⟩
  have hmin : (F.graph i).HasMinDeg (M ^ 4 + 1) := hN i hi
  have hbound := min_degree_lower_bound (F.order_pos i) (F.graph i) hmin
  have hpow : (M ^ (F.order i)) ^ 4 ≤ (connPartCount (F.order_pos i) (F.graph i)) ^ 4 := by
    calc (M ^ (F.order i)) ^ 4
        = (M ^ 4) ^ (F.order i) := by rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
      _ ≤ (M ^ 4 + 1 + 1) ^ (F.order i) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (connPartCount (F.order_pos i) (F.graph i)) ^ 4 := hbound
  exact (Nat.pow_le_pow_iff_left (by omega : 4 ≠ 0)).mp hpow

end VinceConnectedPartitions
