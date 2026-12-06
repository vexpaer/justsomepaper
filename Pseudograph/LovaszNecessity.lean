module
/-
  Pseudograph/LovaszNecessity.lean

  Lovász's parity (g, f)-factor condition for finite pseudographs (allowing loops
  and parallel edges), its direct necessity proof, and the 2-component vertex-removal
  lemma `oddCompCount_remove_one` for Tutte barriers.
-/

public import Pseudograph.Tutte

@[expose] public section

open Classical

namespace Pseudograph

/-! ## Pseudograph Components in `G - (S ∪ T)` and Lovász's Condition -/

/-- Reachability in `G - (S ∪ T)` for a pseudograph `G`. -/
inductive PReachable {V E : Nat} (G : Pseudograph V E) (S T : Fin V → Bool) :
    Fin V → Fin V → Prop
  | refl {x : Fin V} : S x = false → T x = false → PReachable G S T x x
  | step {x y z : Fin V} : S x = false → T x = false →
      (∃ e : Fin E, (G.u e = x ∧ G.v e = y) ∨ (G.v e = x ∧ G.u e = y)) →
      PReachable G S T y z → PReachable G S T x z

theorem PReachable.not_S_left {V E : Nat} {G : Pseudograph V E} {S T : Fin V → Bool} {x y : Fin V}
    (h : PReachable G S T x y) : S x = false := by
  cases h with | refl hs _ => exact hs | step hs _ _ _ => exact hs

theorem PReachable.not_T_left {V E : Nat} {G : Pseudograph V E} {S T : Fin V → Bool} {x y : Fin V}
    (h : PReachable G S T x y) : T x = false := by
  cases h with | refl _ ht => exact ht | step _ ht _ _ => exact ht

theorem PReachable.not_S_right {V E : Nat} {G : Pseudograph V E} {S T : Fin V → Bool} {x y : Fin V}
    (h : PReachable G S T x y) : S y = false := by
  induction h with | refl hs _ => exact hs | step _ _ _ _ ih => exact ih

theorem PReachable.not_T_right {V E : Nat} {G : Pseudograph V E} {S T : Fin V → Bool} {x y : Fin V}
    (h : PReachable G S T x y) : T y = false := by
  induction h with | refl _ ht => exact ht | step _ _ _ _ ih => exact ih

theorem PReachable.trans {V E : Nat} {G : Pseudograph V E} {S T : Fin V → Bool} {x y z : Fin V}
    (h1 : PReachable G S T x y) (h2 : PReachable G S T y z) : PReachable G S T x z := by
  induction h1 with
  | refl _ _ => exact h2
  | step hs ht he _ ih => exact PReachable.step hs ht he (ih h2)

theorem PReachable.symm {V E : Nat} {G : Pseudograph V E} {S T : Fin V → Bool} {x y : Fin V}
    (h : PReachable G S T x y) : PReachable G S T y x := by
  induction h with
  | refl hs ht => exact PReachable.refl hs ht
  | @step a b c hs ht he hyz ih =>
    have he' : ∃ e : Fin E, (G.u e = b ∧ G.v e = a) ∨ (G.v e = b ∧ G.u e = a) := by
      rcases he with ⟨e, h1 | h2⟩
      · exact ⟨e, Or.inr ⟨h1.2, h1.1⟩⟩
      · exact ⟨e, Or.inl ⟨h2.2, h2.1⟩⟩
    exact ih.trans (PReachable.step hyz.not_S_left hyz.not_T_left he' (PReachable.refl hs ht))

theorem PReachable.edge {V E : Nat} {G : Pseudograph V E} {S T : Fin V → Bool} {x y : Fin V}
    (hsx : S x = false) (htx : T x = false) (hsy : S y = false) (hty : T y = false)
    (he : ∃ e : Fin E, (G.u e = x ∧ G.v e = y) ∨ (G.v e = x ∧ G.u e = y)) :
    PReachable G S T x y :=
  PReachable.step hsx htx he (PReachable.refl hsy hty)

/-- Canonical representative of a connected component of `G - (S ∪ T)`. -/
def isPRep {V E : Nat} (G : Pseudograph V E) (S T : Fin V → Bool) (r : Fin V) : Prop :=
  S r = false ∧ T r = false ∧ ∀ y : Fin V, y.val < r.val → ¬ PReachable G S T r y

theorem exists_prep {V E : Nat} (G : Pseudograph V E) (S T : Fin V → Bool) {x : Fin V}
    (hs : S x = false) (ht : T x = false) :
    ∃ r : Fin V, isPRep G S T r ∧ PReachable G S T r x := by
  suffices ∀ k, (∃ r : Fin V, r.val = k ∧ PReachable G S T x r) →
      ∃ r : Fin V, isPRep G S T r ∧ PReachable G S T r x by
    exact this x.val ⟨x, rfl, PReachable.refl hs ht⟩
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rintro ⟨r, rfl, hxr⟩
    by_cases hmin : ∀ y : Fin V, y.val < r.val → ¬ PReachable G S T r y
    · exact ⟨r, ⟨hxr.not_S_right, hxr.not_T_right, hmin⟩, hxr.symm⟩
    · have hex : ∃ y : Fin V, y.val < r.val ∧ PReachable G S T r y := by
        apply Classical.byContradiction; intro hno; apply hmin; intro y hy hry
        exact hno ⟨y, hy, hry⟩
      rcases hex with ⟨y, hylt, hry⟩
      exact ih y.val hylt ⟨y, rfl, hxr.trans hry⟩

theorem prep_unique {V E : Nat} {G : Pseudograph V E} {S T : Fin V → Bool} {r1 r2 x : Fin V}
    (h1 : isPRep G S T r1) (h2 : isPRep G S T r2)
    (hr1 : PReachable G S T r1 x) (hr2 : PReachable G S T r2 x) : r1 = r2 := by
  have h12 : PReachable G S T r1 r2 := hr1.trans hr2.symm
  apply Fin.ext
  by_cases hlt : r1.val < r2.val
  · exact absurd h12.symm (h2.2.2 r1 hlt)
  · by_cases hgt : r2.val < r1.val
    · exact absurd h12 (h1.2.2 r2 hgt)
    · omega

/-- Number of edges between component of `r` in `G - (S ∪ T)` and `T`. -/
noncomputable def eCT {V E : Nat} (G : Pseudograph V E) (S T : Fin V → Bool) (r : Fin V) : Nat :=
  countFin (fun e : Fin E =>
    decide ((PReachable G S T r (G.u e) ∧ T (G.v e) = true) ∨
            (PReachable G S T r (G.v e) ∧ T (G.u e) = true)))

/-- Sum of `f(v)` over all vertices `v` in the component of `r` in `G - (S ∪ T)`. -/
noncomputable def sumFComp {V E : Nat} (G : Pseudograph V E) (f : Fin V → Nat)
    (S T : Fin V → Bool) (r : Fin V) : Nat :=
  sumFin (fun v : Fin V => if decide (PReachable G S T r v) then f v else 0)

/-- An odd component `C` of `G - (S ∪ T)` with respect to `f`:
    `∑_{v ∈ C} f(v) + e_G(C, T) ≡ 1 (mod 2)`. -/
noncomputable def isOddPComp {V E : Nat} (G : Pseudograph V E) (f : Fin V → Nat)
    (S T : Fin V → Bool) (r : Fin V) : Prop :=
  isPRep G S T r ∧ (sumFComp G f S T r + eCT G S T r) % 2 = 1

/-- Number `q_G(S, T)` of `f`-odd components of `G - (S ∪ T)`. -/
noncomputable def qCount {V E : Nat} (G : Pseudograph V E) (f : Fin V → Nat)
    (S T : Fin V → Bool) : Nat :=
  countFin (fun r : Fin V => decide (isOddPComp G f S T r))

/-- Degree of vertex `t` in `G - S` (counting loops at `t` twice when `t ∉ S`). -/
def degGS {V E : Nat} (G : Pseudograph V E) (S : Fin V → Bool) (t : Fin V) : Nat :=
  sumFin (fun e : Fin E =>
    if S (G.u e) = false ∧ S (G.v e) = false then G.edgeContrib t e else 0)

/-- Lovász's parity `(g, f)`-factor condition on a pseudograph `G` (subtraction-free):
    for all disjoint `S, T ⊆ V(G)`,
    `q_G(S, T) + ∑_{t ∈ T} g(t) ≤ ∑_{s ∈ S} f(s) + ∑_{t ∈ T} deg_{G-S}(t)`. -/
def LovaszCondition {V E : Nat} (G : Pseudograph V E) (g f : Fin V → Nat) : Prop :=
  ∀ S T : Fin V → Bool, (∀ v : Fin V, ¬ (S v = true ∧ T v = true)) →
    qCount G f S T + sumFin (fun t => if T t then g t else 0) ≤
    sumFin (fun s => if S s then f s else 0) + sumFin (fun t => if T t then degGS G S t else 0)

/-! ## Direct Necessity Proof of Lovász's Condition for Pseudographs -/

private theorem sumFin_eq_zero_p {N : Nat} (f : Fin N → Nat) (h : ∀ x, f x = 0) :
    sumFin f = 0 := by
  unfold sumFin
  have aux : ∀ (l : List (Fin N)), (l.map f).sum = 0 := by
    intro l; induction l with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, h x, ih, Nat.zero_add]
  exact aux (List.finRange N)

private theorem sumFin_single_p {N : Nat} (a : Fin N) (c : Nat) :
    sumFin (fun x : Fin N => if a = x then c else 0) = c := by
  unfold sumFin
  have aux : ∀ (l : List (Fin N)), l.Nodup → a ∈ l →
      (l.map (fun x => if a = x then c else 0)).sum = c := by
    intro l hnd hmem
    induction l with
    | nil => cases hmem
    | cons b bs ih =>
      have hnd_c := List.nodup_cons.mp hnd
      by_cases hab : a = b
      · subst hab
        simp only [List.map_cons, List.sum_cons, ↓reduceIte]
        have hz : ∀ (l' : List (Fin N)), a ∉ l' → (l'.map (fun x => if a = x then c else 0)).sum = 0 := by
          intro l' hnm; induction l' with
          | nil => rfl
          | cons z zs ih' =>
            have hne : a ≠ z := fun h => hnm (by simp [h])
            simp only [List.map_cons, List.sum_cons, ite_eq_right hne, ih' (fun h => hnm (by simp [h])), Nat.zero_add]
        rw [hz bs hnd_c.1]; omega
      · have hmem_bs : a ∈ bs := by
          cases hmem with | head => exact absurd rfl hab | tail _ h => exact h
        simp only [List.map_cons, List.sum_cons, ite_eq_right hab, Nat.zero_add]
        exact ih hnd_c.2 hmem_bs
  exact aux (List.finRange N) (List.nodup_finRange N) (List.mem_finRange a)

/-- Necessity of Lovász's condition for any parity `(g, f)`-factor of a pseudograph `G`. -/
theorem hasParityFactor_implies_lovasz {V E : Nat} {G : Pseudograph V E} {g f : Fin V → Nat}
    {H : Fin E → Bool} (hpf : IsParityFactor G g f H) :
    LovaszCondition G g f := by
  intro S T hdisj
  -- For each edge `e : Fin E`, define its contribution to `∑_{s∈S} degH(s) + ∑_{t∈T} (degGS(t) - degH(t))`
  -- Instead of subtracting, compare directly:
  -- `∑_{t∈T} degH(t) + qCount ≤ ∑_{s∈S} degH(s) + ∑_{t∈T} degGS(t)`!
  have hS_le : sumFin (fun s => if S s then G.degH H s else 0) ≤
      sumFin (fun s => if S s then f s else 0) := by
    apply sumFin_le; intro s; cases S s
    · simp
    · simp only [↓reduceIte]; exact (hpf s).2.1
  have hT_le : sumFin (fun t => if T t then g t else 0) ≤
      sumFin (fun t => if T t then G.degH H t else 0) := by
    apply sumFin_le; intro t; cases T t
    · simp
    · simp only [↓reduceIte]; exact (hpf t).1
  -- For each odd component `r`, at least one edge `e` crosses `(C, S)` in `H` or `(C, T)` in `¬H`!
  let crossEdge : Fin V → Fin E → Bool := fun r e =>
    decide ((H e = true ∧ ((PReachable G S T r (G.u e) ∧ S (G.v e) = true) ∨
                           (PReachable G S T r (G.v e) ∧ S (G.u e) = true))) ∨
            (H e = false ∧ ((PReachable G S T r (G.u e) ∧ T (G.v e) = true) ∨
                            (PReachable G S T r (G.v e) ∧ T (G.u e) = true))))
  have hodd_cross : ∀ r : Fin V, isOddPComp G f S T r → 1 ≤ countFin (crossEdge r) := by
    intro r ⟨hr_rep, hr_odd⟩
    -- Compute `(∑_{v ∈ C} degH(v) + eCT(r)) % 2`:
    -- First, `∑_{v ∈ C} degH(v) % 2 = sumFComp G f S T r % 2` since `degH(v) % 2 = f(v) % 2`.
    have hmod_deg : sumFin (fun v => if decide (PReachable G S T r v) then G.degH H v else 0) % 2 =
        sumFComp G f S T r % 2 := by
      unfold sumFComp
      apply sumFin_mod2; intro v
      by_cases hv : PReachable G S T r v
      · simp only [decide_eq_true hv, ↓reduceIte]; exact (hpf v).2.2
      · simp [decide_eq_false hv]
    -- Second, swap `∑_{v ∈ C} degH(v)` into a sum over `e : Fin E`!
    have hswap : sumFin (fun v => if decide (PReachable G S T r v) then G.degH H v else 0) =
        sumFin (fun e : Fin E => if H e then
          (if decide (PReachable G S T r (G.u e)) then 1 else 0) +
          (if decide (PReachable G S T r (G.v e)) then 1 else 0) else 0) := by
      have h1 : sumFin (fun v => if decide (PReachable G S T r v) then G.degH H v else 0) =
          sumFin (fun v => sumFin (fun e => if decide (PReachable G S T r v) then
            (if H e then G.edgeContrib v e else 0) else 0)) := by
        apply sumFin_eq; intro v
        by_cases hv : PReachable G S T r v
        · simp [decide_eq_true hv, Pseudograph.degH]
        · simp only [decide_eq_false hv, Bool.false_eq_true, ↓reduceIte]
          exact (sumFin_eq_zero_p _ (fun _ => rfl)).symm
      rw [h1, sumFin_swap]
      apply sumFin_eq; intro e
      cases he : H e
      · exact sumFin_eq_zero_p _ (fun v => by by_cases hv : PReachable G S T r v <;> simp [hv])
      · simp only [↓reduceIte, Pseudograph.edgeContrib]
        have hsplit : sumFin (fun v => if decide (PReachable G S T r v) then
            (if G.u e = v then 1 else 0) + (if G.v e = v then 1 else 0) else 0) =
            sumFin (fun v => if G.u e = v then (if decide (PReachable G S T r (G.u e)) then 1 else 0) else 0) +
            sumFin (fun v => if G.v e = v then (if decide (PReachable G S T r (G.v e)) then 1 else 0) else 0) := by
          rw [← sumFin_add]; apply sumFin_eq; intro v
          by_cases hu : G.u e = v <;> by_cases hv : G.v e = v <;> by_cases hr : PReachable G S T r v <;>
            simp_all
        rw [hsplit, sumFin_single_p, sumFin_single_p]
    -- Now compare `(∑_e contrib(e) + eCT(r)) % 2` with `countFin (crossEdge r) % 2`!
    have hmod_cross : (sumFin (fun v => if decide (PReachable G S T r v) then G.degH H v else 0) +
        eCT G S T r) % 2 = countFin (crossEdge r) % 2 := by
      rw [hswap, eCT, countFin_eq_sumFin, countFin_eq_sumFin, ← sumFin_add]
      apply sumFin_mod2; intro e
      -- Case split on whether `G.u e` and `G.v e` are in `C`, `S`, `T`, or another component of `G - (S ∪ T)`
      -- Key fact: if `G.u e ∈ C` and `G.v e ∉ S ∪ T`, then `G.v e ∈ C`!
      have hconn_uv : PReachable G S T r (G.u e) → S (G.v e) = false → T (G.v e) = false →
          PReachable G S T r (G.v e) := fun hru hs ht =>
        hru.trans (PReachable.edge hru.not_S_right hru.not_T_right hs ht ⟨e, Or.inl ⟨rfl, rfl⟩⟩)
      have hconn_vu : PReachable G S T r (G.v e) → S (G.u e) = false → T (G.u e) = false →
          PReachable G S T r (G.u e) := fun hrv hs ht =>
        hrv.trans (PReachable.edge hrv.not_S_right hrv.not_T_right hs ht ⟨e, Or.inr ⟨rfl, rfl⟩⟩)
      by_cases hru : PReachable G S T r (G.u e) <;> by_cases hrv : PReachable G S T r (G.v e)
      · -- Both endpoints in `C`: neither in `S` nor `T`!
        have hTu := hru.not_T_right; have hTv := hrv.not_T_right
        have hSu := hru.not_S_right; have hSv := hrv.not_S_right
        cases H e <;> simp [crossEdge, hru, hrv, hTu, hTv, hSu, hSv]
      · -- `u ∈ C`, `v ∉ C`: so `S v = true` or `T v = true` (mutually exclusive by `hdisj`)!
        have hTu := hru.not_T_right; have hSu := hru.not_S_right
        cases hSv : S (G.v e) <;> cases hTv : T (G.v e)
        · exact absurd (hconn_uv hru hSv hTv) hrv
        · cases hHe : H e <;> simp [crossEdge, hHe, hru, hrv, hTu, hSu, hSv, hTv]
        · cases hHe : H e <;> simp [crossEdge, hHe, hru, hrv, hTu, hSu, hSv, hTv]
        · exact absurd ⟨hSv, hTv⟩ (hdisj (G.v e))
      · -- `u ∉ C`, `v ∈ C`: symmetric!
        have hTv := hrv.not_T_right; have hSv := hrv.not_S_right
        cases hSu : S (G.u e) <;> cases hTu : T (G.u e)
        · exact absurd (hconn_vu hrv hSu hTu) hru
        · cases hHe : H e <;> simp [crossEdge, hHe, hru, hrv, hTv, hSv, hSu, hTu]
        · cases hHe : H e <;> simp [crossEdge, hHe, hru, hrv, hTv, hSv, hSu, hTu]
        · exact absurd ⟨hSu, hTu⟩ (hdisj (G.u e))
      · -- Neither endpoint in `C`
        cases H e <;> simp [crossEdge, hru, hrv]
    omega
  -- Now sum `countFin (crossEdge r)` over all odd reps `r`:
  -- `qCount ≤ ∑_{r oddRep} countFin (crossEdge r) = ∑_e (number of odd reps r with crossEdge r e = true)`
  have hq_le : qCount G f S T ≤
      sumFin (fun e : Fin E => countFin (fun r : Fin V =>
        decide (isOddPComp G f S T r ∧ crossEdge r e = true))) := by
    have h1 : qCount G f S T ≤
        sumFin (fun r : Fin V => if decide (isOddPComp G f S T r) then countFin (crossEdge r) else 0) := by
      rw [qCount, countFin_eq_sumFin]
      apply sumFin_le; intro r
      by_cases hr : isOddPComp G f S T r
      · simp only [decide_eq_true hr, ↓reduceIte]; exact hodd_cross r hr
      · simp [decide_eq_false hr]
    refine Nat.le_trans h1 ?_
    have h2 : sumFin (fun r : Fin V => if decide (isOddPComp G f S T r) then countFin (crossEdge r) else 0) =
        sumFin (fun r : Fin V => sumFin (fun e : Fin E =>
          if decide (isOddPComp G f S T r ∧ crossEdge r e = true) then 1 else 0)) := by
      apply sumFin_eq; intro r
      by_cases hr : isOddPComp G f S T r
      · simp only [decide_eq_true hr, ↓reduceIte, countFin_eq_sumFin]
        apply sumFin_eq; intro e; cases crossEdge r e <;> simp [hr]
      · simp only [decide_eq_false hr, Bool.false_eq_true, ↓reduceIte]
        exact (sumFin_eq_zero_p _ (fun e => by simp [hr])).symm
    rw [h2, sumFin_swap]
    apply sumFin_le; intro e
    rw [countFin_eq_sumFin]; exact Nat.le_refl _
  -- Bound each edge `e`'s contribution to `∑_e (count of odd reps crossing e) + ∑_{t∈T} degH(t)`
  -- by `∑_{s∈S} degH(s) + ∑_{t∈T} degGS(t)` edge-by-edge!
  -- Rewrite `∑_{t∈T} degH(t)`, `∑_{s∈S} degH(s)`, `∑_{t∈T} degGS(t)` as sums over `e : Fin E`:
  have hsum_degH : ∀ (A : Fin V → Bool),
      sumFin (fun x => if A x then G.degH H x else 0) =
      sumFin (fun e : Fin E => if H e then (if A (G.u e) then 1 else 0) + (if A (G.v e) then 1 else 0) else 0) := by
    intro A
    have h1 : sumFin (fun x => if A x then G.degH H x else 0) =
        sumFin (fun x => sumFin (fun e => if A x then (if H e then G.edgeContrib x e else 0) else 0)) := by
      apply sumFin_eq; intro x; cases A x
      · exact (sumFin_eq_zero_p _ (fun _ => rfl)).symm
      · simp [Pseudograph.degH]
    rw [h1, sumFin_swap]
    apply sumFin_eq; intro e; cases H e
    · exact sumFin_eq_zero_p _ (fun x => by cases A x <;> simp)
    · simp only [↓reduceIte, Pseudograph.edgeContrib]
      have hsp : sumFin (fun x => if A x then (if G.u e = x then 1 else 0) + (if G.v e = x then 1 else 0) else 0) =
          sumFin (fun x => if G.u e = x then (if A (G.u e) then 1 else 0) else 0) +
          sumFin (fun x => if G.v e = x then (if A (G.v e) then 1 else 0) else 0) := by
        rw [← sumFin_add]; apply sumFin_eq; intro x
        by_cases hu : G.u e = x <;> by_cases hv : G.v e = x <;> cases hA : A x <;> simp_all
      rw [hsp, sumFin_single_p, sumFin_single_p]
  have hsum_degGS :
      sumFin (fun t => if T t then degGS G S t else 0) =
      sumFin (fun e : Fin E => if S (G.u e) = false ∧ S (G.v e) = false then
        (if T (G.u e) then 1 else 0) + (if T (G.v e) then 1 else 0) else 0) := by
    have h1 : sumFin (fun t => if T t then degGS G S t else 0) =
        sumFin (fun t => sumFin (fun e => if T t then
          (if S (G.u e) = false ∧ S (G.v e) = false then G.edgeContrib t e else 0) else 0)) := by
      apply sumFin_eq; intro t; cases T t
      · exact (sumFin_eq_zero_p _ (fun _ => rfl)).symm
      · simp [degGS]
    rw [h1, sumFin_swap]
    apply sumFin_eq; intro e
    by_cases hnoS : S (G.u e) = false ∧ S (G.v e) = false
    · simp only [ite_eq_left hnoS, Pseudograph.edgeContrib]
      have hsp : sumFin (fun t => if T t then (if G.u e = t then 1 else 0) + (if G.v e = t then 1 else 0) else 0) =
          sumFin (fun t => if G.u e = t then (if T (G.u e) then 1 else 0) else 0) +
          sumFin (fun t => if G.v e = t then (if T (G.v e) then 1 else 0) else 0) := by
        rw [← sumFin_add]; apply sumFin_eq; intro t
        by_cases hu : G.u e = t <;> by_cases hv : G.v e = t <;> cases hT : T t <;> simp_all
      rw [hsp, sumFin_single_p, sumFin_single_p]
    · simp only [ite_eq_right hnoS]
      exact sumFin_eq_zero_p _ (fun t => by cases T t <;> simp)
  -- For every edge `e`, at most 1 odd rep `r` can have `crossEdge r e = true`!
  have hedge_bound : ∀ e : Fin E,
      countFin (fun r : Fin V => decide (isOddPComp G f S T r ∧ crossEdge r e = true)) +
      (if H e then (if T (G.u e) then 1 else 0) + (if T (G.v e) then 1 else 0) else 0) ≤
      (if H e then (if S (G.u e) then 1 else 0) + (if S (G.v e) then 1 else 0) else 0) +
      (if S (G.u e) = false ∧ S (G.v e) = false then
        (if T (G.u e) then 1 else 0) + (if T (G.v e) then 1 else 0) else 0) := by
    intro e
    -- Helper: if `countFin p ≤ 1` when all `r` satisfying `p` are equal to a unique `r0`
    have hcnt_le_one : ∀ (p : Fin V → Bool), (∀ r1 r2, p r1 = true → p r2 = true → r1 = r2) →
        countFin p ≤ 1 := by
      intro p huniq
      by_cases hex : ∃ r0, p r0 = true
      · rcases hex with ⟨r0, hr0⟩
        have hle : countFin p ≤ countFin (fun r => decide (r = r0)) :=
          countFin_le_of_imp p _ (fun r hr => decide_eq_true (huniq r r0 hr hr0))
        have h1 : countFin (fun r => decide (r = r0)) = 1 := by
          rw [countFin_eq_sumFin]
          have heq : sumFin (fun r : Fin V => if decide (r = r0) then 1 else 0) =
              sumFin (fun r : Fin V => if r0 = r then 1 else 0) := by
            apply sumFin_eq; intro r; by_cases h : r0 = r
            · subst h; simp
            · have h' : r ≠ r0 := fun h1 => h h1.symm; simp [h, h']
          rw [heq, sumFin_single_p]
        omega
      · have h0 : countFin p = 0 := by
          rw [countFin_eq_sumFin]
          exact sumFin_eq_zero_p _ (fun r => by
            cases hr : p r
            · rfl
            · exact absurd ⟨r, hr⟩ hex)
        omega
    -- Helper: `countFin ≤ 1` whenever `crossEdge r e = true` pins `r` to a unique endpoint
    have huniq_u : (∀ r, crossEdge r e = true → PReachable G S T r (G.u e)) →
        countFin (fun r : Fin V => decide (isOddPComp G f S T r ∧ crossEdge r e = true)) ≤ 1 := by
      intro hu; apply hcnt_le_one; intro r1 r2 hr1 hr2
      have ⟨h1, hc1⟩ := of_decide_eq_true hr1; have ⟨h2, hc2⟩ := of_decide_eq_true hr2
      exact prep_unique h1.1 h2.1 (hu r1 hc1) (hu r2 hc2)
    have huniq_v : (∀ r, crossEdge r e = true → PReachable G S T r (G.v e)) →
        countFin (fun r : Fin V => decide (isOddPComp G f S T r ∧ crossEdge r e = true)) ≤ 1 := by
      intro hv; apply hcnt_le_one; intro r1 r2 hr1 hr2
      have ⟨h1, hc1⟩ := of_decide_eq_true hr1; have ⟨h2, hc2⟩ := of_decide_eq_true hr2
      exact prep_unique h1.1 h2.1 (hv r1 hc1) (hv r2 hc2)
    have hzero : (∀ r, crossEdge r e = false) →
        countFin (fun r : Fin V => decide (isOddPComp G f S T r ∧ crossEdge r e = true)) = 0 := by
      intro hz; rw [countFin_eq_sumFin]
      exact sumFin_eq_zero_p _ (fun r => by simp [hz r])
    have hdisj_u := hdisj (G.u e)
    have hdisj_v := hdisj (G.v e)
    cases hHe : H e <;> cases hSu : S (G.u e) <;> cases hTu : T (G.u e) <;>
        cases hSv : S (G.v e) <;> cases hTv : T (G.v e)
    all_goals try (exfalso; exact hdisj_u ⟨hSu, hTu⟩)
    all_goals try (exfalso; exact hdisj_v ⟨hSv, hTv⟩)
    all_goals simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Nat.add_zero, Nat.zero_add, and_self, and_false, and_true]
    all_goals (
      try (
        have hz : ∀ r, crossEdge r e = false := by
          intro r; simp only [crossEdge, hHe, hSu, hTu, hSv, hTv, decide_eq_false_iff_not]
          rintro (⟨h, (⟨p, hc⟩ | ⟨p, hc⟩)⟩ | ⟨h, (⟨p, hc⟩ | ⟨p, hc⟩)⟩)
          all_goals first
            | contradiction
            | (have hp := p.not_S_right; rw [hSu] at hp; exact Bool.noConfusion hp)
            | (have hp := p.not_S_right; rw [hSv] at hp; exact Bool.noConfusion hp)
            | (have hp := p.not_T_right; rw [hTu] at hp; exact Bool.noConfusion hp)
            | (have hp := p.not_T_right; rw [hTv] at hp; exact Bool.noConfusion hp)
        rw [hzero hz]; omega
      )
      try (
        have hu : ∀ r, crossEdge r e = true → PReachable G S T r (G.u e) := by
          intro r hce; simp only [crossEdge, hHe, hSu, hTu, hSv, hTv, decide_eq_true_eq] at hce
          rcases hce with ⟨h, (⟨p, hc⟩ | ⟨p, hc⟩)⟩ | ⟨h, (⟨p, hc⟩ | ⟨p, hc⟩)⟩
          all_goals first
            | exact p | contradiction
            | (have hp := p.not_S_right; rw [hSu] at hp; exact Bool.noConfusion hp)
            | (have hp := p.not_S_right; rw [hSv] at hp; exact Bool.noConfusion hp)
            | (have hp := p.not_T_right; rw [hTu] at hp; exact Bool.noConfusion hp)
            | (have hp := p.not_T_right; rw [hTv] at hp; exact Bool.noConfusion hp)
        have h1 := huniq_u hu; omega
      )
      try (
        have hv : ∀ r, crossEdge r e = true → PReachable G S T r (G.v e) := by
          intro r hce; simp only [crossEdge, hHe, hSu, hTu, hSv, hTv, decide_eq_true_eq] at hce
          rcases hce with ⟨h, (⟨p, hc⟩ | ⟨p, hc⟩)⟩ | ⟨h, (⟨p, hc⟩ | ⟨p, hc⟩)⟩
          all_goals first
            | exact p | contradiction
            | (have hp := p.not_S_right; rw [hSu] at hp; exact Bool.noConfusion hp)
            | (have hp := p.not_S_right; rw [hSv] at hp; exact Bool.noConfusion hp)
            | (have hp := p.not_T_right; rw [hTu] at hp; exact Bool.noConfusion hp)
            | (have hp := p.not_T_right; rw [hTv] at hp; exact Bool.noConfusion hp)
        have h1 := huniq_v hv; omega
      )
    )
  have hsum_all := sumFin_le _ _ hedge_bound
  rw [sumFin_add, sumFin_add] at hsum_all
  rw [← hsum_degH T, ← hsum_degH S, ← hsum_degGS] at hsum_all
  omega

/-! ## The 2-Component Vertex-Removal Lemma for Tutte Barriers -/

/-- If `z` has `U z = true` and all neighbors of `z` in `G - U` lie in at most 2
    connected components of `G - U`, then removing `z` from `U` decreases `oddCompCount`
    by at most `1`: `oddCompCount G U ≤ oddCompCount G (U \ {z}) + 1`. -/
theorem oddCompCount_remove_one {N : Nat} (G : SimpleGraph N) (U : Fin N → Bool)
    (z : Fin N) (hz : U z = true)
    (h2comp : ∃ c1 c2 : Fin N, ∀ w : Fin N, U w = false → G.adj z w = true →
      Reachable G U c1 w ∨ Reachable G U c2 w) :
    oddCompCount G U ≤ oddCompCount G (fun x => if x = z then false else U x) + 1 := by
  let U' : Fin N → Bool := fun x => if x = z then false else U x
  have hU'_z : U' z = false := by simp [U']
  have hU'_of_false : ∀ x, U x = false → U' x = false := by
    intro x hx; by_cases hxz : x = z
    · subst hxz; rw [hz] at hx; cases hx
    · simp [U', hxz, hx]
  have hreach_mono : ∀ x y, Reachable G U x y → Reachable G U' x y := by
    intro x y h
    induction h with
    | refl hx => exact Reachable.refl (hU'_of_false _ hx)
    | step hx hadj _ ih => exact Reachable.step (hU'_of_false _ hx) hadj ih
  -- Key characterization of `Reachable G U' x y`:
  -- Either `Reachable G U x y` (path avoids `z`), or `Reachable G U' x z ∧ Reachable G U' z y`!
  have hreach_split : ∀ x y, Reachable G U' x y →
      Reachable G U x y ∨ (Reachable G U' x z ∧ Reachable G U' z y) := by
    intro x y h
    induction h with
    | @refl a ha =>
      by_cases haz : a = z
      · subst haz; exact Or.inr ⟨Reachable.refl hU'_z, Reachable.refl hU'_z⟩
      · have haU : U a = false := by simp only [U', ite_eq_right haz] at ha; exact ha
        exact Or.inl (Reachable.refl haU)
    | @step a b c ha hab hbc ih =>
      by_cases haz : a = z
      · subst haz; exact Or.inr ⟨Reachable.refl hU'_z, Reachable.step hU'_z hab hbc⟩
      · have haU : U a = false := by simp only [U', ite_eq_right haz] at ha; exact ha
        rcases ih with hUbc | ⟨hbz, hzc⟩
        · exact Or.inl (Reachable.step haU hab hUbc)
        · exact Or.inr ⟨Reachable.step ha hab hbz, hzc⟩
  -- For any `x` with `U x = false` and `¬ Reachable G U' z x`, its component in `G - U'` equals its component in `G - U`!
  have hcomp_eq : ∀ x, U x = false → ¬ Reachable G U' z x →
      (∀ y, Reachable G U' x y ↔ Reachable G U x y) := by
    intro x hx hnz y
    constructor
    · intro hxy
      rcases hreach_split x y hxy with h | ⟨hxz, _⟩
      · exact h
      · exact absurd hxz.symm hnz
    · exact hreach_mono x y
  -- Every `x` with `U x = false` and `Reachable G U' x z` satisfies `Reachable G U c1 x ∨ Reachable G U c2 x`!
  rcases h2comp with ⟨c1, c2, h2c⟩
  have hhit_z : ∀ x, Reachable G U' x z → U x = false →
      Reachable G U c1 x ∨ Reachable G U c2 x := by
    have haux : ∀ x y, Reachable G U' x y → y = z → U x = false →
        Reachable G U c1 x ∨ Reachable G U c2 x := by
      intro x y hxy
      induction hxy with
      | @refl a _ => intro hay ha; subst hay; rw [hz] at ha; cases ha
      | @step a b c ha hab hbc ih =>
        intro hcz haU
        by_cases hbz : b = z
        · subst hbz
          exact h2c a haU (by rw [G.symm]; exact hab)
        · have hbU' := hbc.not_U_left
          have hbU : U b = false := by simp only [U', ite_eq_right hbz] at hbU'; exact hbU'
          have hba : Reachable G U b a := Reachable.edge hbU haU (by rw [G.symm]; exact hab)
          rcases ih hcz hbU with hc1 | hc2
          · exact Or.inl (hc1.trans hba)
          · exact Or.inr (hc2.trans hba)
    intro x hxz hx; exact haux x z hxz rfl hx
  -- Partition `oddCompCount G U` into those NOT reachable from `z` in `G - U'` and those reachable from `z`:
  let stay : Fin N → Bool := fun r => decide (isOddRep G U r ∧ ¬ Reachable G U' z r)
  let hit : Fin N → Bool := fun r => decide (isOddRep G U r ∧ Reachable G U' z r)
  have hsplit_o : oddCompCount G U = countFin stay + countFin hit := by
    unfold oddCompCount
    rw [countFin_eq_sumFin, countFin_eq_sumFin, countFin_eq_sumFin, ← sumFin_add]
    apply sumFin_eq; intro r
    by_cases h1 : isOddRep G U r <;> by_cases h2 : Reachable G U' z r <;> simp [stay, hit, h1, h2]
  -- Every `r` with `stay r = true` is also an odd rep of `G - U'` (and `¬ Reachable G U' z r`)!
  have hstay_sub : ∀ r, stay r = true → isOddRep G U' r ∧ ¬ Reachable G U' z r := by
    intro r hr
    have ⟨⟨hr_rep, hr_odd⟩, hnz⟩ := of_decide_eq_true hr
    have hceq := hcomp_eq r hr_rep.1 hnz
    refine ⟨⟨⟨hU'_of_false r hr_rep.1, fun y hy hry => hr_rep.2 y hy ((hceq y).mp hry)⟩, ?_⟩, hnz⟩
    have hcs : compSize G U' r = compSize G U r := by
      unfold compSize; rw [countFin_eq_sumFin, countFin_eq_sumFin]
      apply sumFin_eq; intro y; by_cases h : Reachable G U r y
      · simp [h, (hceq y).mpr h]
      · have h' : ¬ Reachable G U' r y := fun h1 => h ((hceq y).mp h1)
        simp [h, h']
    rw [hcs]; exact hr_odd
  -- Count `hit`: every `r` with `hit r = true` is either the unique rep of `c1` or the unique rep of `c2`!
  have hhit_le2 : countFin hit ≤ 2 := by
    -- If `hit r1` and `hit r2` and `hit r3`, two of them are equal!
    -- Even simpler: compare with `decide (r = r1 ∨ r = r2)` where `r1, r2` are the reps (if any) of `c1, c2`!
    by_cases hex1 : ∃ r1, hit r1 = true ∧ Reachable G U c1 r1
    · rcases hex1 with ⟨r1, hr1, hc1r1⟩
      by_cases hex2 : ∃ r2, hit r2 = true ∧ Reachable G U c2 r2
      · rcases hex2 with ⟨r2, hr2, hc2r2⟩
        have hle : countFin hit ≤ countFin (fun r => decide (r = r1 ∨ r = r2)) := by
          apply countFin_le_of_imp; intro r hr
          have ⟨⟨hrep, _⟩, hzr⟩ := of_decide_eq_true hr
          simp only [decide_eq_true_eq]
          rcases hhit_z r hzr.symm hrep.1 with hc1 | hc2
          · left; exact rep_unique hrep (of_decide_eq_true hr1).1.1 hc1.symm hc1r1.symm
          · right; exact rep_unique hrep (of_decide_eq_true hr2).1.1 hc2.symm hc2r2.symm
        have h2 : countFin (fun r : Fin N => decide (r = r1 ∨ r = r2)) ≤
            countFin (fun r => decide (r = r1)) + countFin (fun r => decide (r = r2)) := by
          rw [countFin_eq_sumFin, countFin_eq_sumFin, countFin_eq_sumFin, ← sumFin_add]
          apply sumFin_le; intro r
          by_cases h1 : r = r1 <;> by_cases h2 : r = r2 <;> simp [h1, h2]
        have hs1 : countFin (fun r : Fin N => decide (r = r1)) = 1 := by
          rw [countFin_eq_sumFin]
          have : sumFin (fun r : Fin N => if decide (r = r1) then 1 else 0) =
              sumFin (fun r : Fin N => if r1 = r then 1 else 0) := by
            apply sumFin_eq; intro r; by_cases h : r1 = r
            · subst h; simp
            · have h' : r ≠ r1 := fun h1 => h h1.symm; simp [h, h']
          rw [this, sumFin_single_p]
        have hs2 : countFin (fun r : Fin N => decide (r = r2)) = 1 := by
          rw [countFin_eq_sumFin]
          have : sumFin (fun r : Fin N => if decide (r = r2) then 1 else 0) =
              sumFin (fun r : Fin N => if r2 = r then 1 else 0) := by
            apply sumFin_eq; intro r; by_cases h : r2 = r
            · subst h; simp
            · have h' : r ≠ r2 := fun h1 => h h1.symm; simp [h, h']
          rw [this, sumFin_single_p]
        omega
      · have hle : countFin hit ≤ countFin (fun r => decide (r = r1)) := by
          apply countFin_le_of_imp; intro r hr
          have ⟨⟨hrep, _⟩, hzr⟩ := of_decide_eq_true hr
          rcases hhit_z r hzr.symm hrep.1 with hc1 | hc2
          · exact decide_eq_true (rep_unique hrep (of_decide_eq_true hr1).1.1 hc1.symm hc1r1.symm)
          · exact absurd ⟨r, hr, hc2⟩ hex2
        have hs1 : countFin (fun r : Fin N => decide (r = r1)) = 1 := by
          rw [countFin_eq_sumFin]
          have : sumFin (fun r : Fin N => if decide (r = r1) then 1 else 0) =
              sumFin (fun r : Fin N => if r1 = r then 1 else 0) := by
            apply sumFin_eq; intro r; by_cases h : r1 = r
            · subst h; simp
            · have h' : r ≠ r1 := fun h1 => h h1.symm; simp [h, h']
          rw [this, sumFin_single_p]
        omega
    · by_cases hex2 : ∃ r2, hit r2 = true ∧ Reachable G U c2 r2
      · rcases hex2 with ⟨r2, hr2, hc2r2⟩
        have hle : countFin hit ≤ countFin (fun r => decide (r = r2)) := by
          apply countFin_le_of_imp; intro r hr
          have ⟨⟨hrep, _⟩, hzr⟩ := of_decide_eq_true hr
          rcases hhit_z r hzr.symm hrep.1 with hc1 | hc2
          · exact absurd ⟨r, hr, hc1⟩ hex1
          · exact decide_eq_true (rep_unique hrep (of_decide_eq_true hr2).1.1 hc2.symm hc2r2.symm)
        have hs2 : countFin (fun r : Fin N => decide (r = r2)) = 1 := by
          rw [countFin_eq_sumFin]
          have : sumFin (fun r : Fin N => if decide (r = r2) then 1 else 0) =
              sumFin (fun r : Fin N => if r2 = r then 1 else 0) := by
            apply sumFin_eq; intro r; by_cases h : r2 = r
            · subst h; simp
            · have h' : r ≠ r2 := fun h1 => h h1.symm; simp [h, h']
          rw [this, sumFin_single_p]
        omega
      · have h0 : countFin hit = 0 := by
          rw [countFin_eq_sumFin]
          exact sumFin_eq_zero_p _ (fun r => by
            cases hr : hit r
            · rfl
            · have ⟨⟨hrep, _⟩, hzr⟩ := of_decide_eq_true hr
              rcases hhit_z r hzr.symm hrep.1 with hc1 | hc2
              · exact absurd ⟨r, hr, hc1⟩ hex1
              · exact absurd ⟨r, hr, hc2⟩ hex2)
        omega
  -- Now compare `countFin stay` with `oddCompCount G U'`:
  have hstay_le : countFin stay ≤ oddCompCount G U' := by
    unfold oddCompCount
    exact countFin_le_of_imp stay _ (fun r hr => decide_eq_true (hstay_sub r hr).1)
  change oddCompCount G U ≤ oddCompCount G U' + 1
  by_cases hhit2 : countFin hit ≤ 1
  · omega
  · -- `countFin hit = 2`: then `z`'s component in `G - U'` is ALSO an odd component!
    -- Why? By `oddCompCount_add_countFin_mod2`:
    -- `(oddCompCount G U + countFin U) % 2 = N % 2 = (oddCompCount G U' + countFin U') % 2`,
    -- and `countFin U = countFin U' + 1`!
    -- Therefore `oddCompCount G U % 2 ≠ oddCompCount G U' % 2`!
    -- WAIT A SECOND!! THAT'S A 3-LINE PARITY KILLER!!
    -- Since `oddCompCount G U = countFin stay + 2` and `countFin stay ≤ oddCompCount G U'`:
    -- If `oddCompCount G U' = countFin stay`, then `oddCompCount G U ≡ oddCompCount G U' (mod 2)`, CONTRADICTION!!
    -- Therefore `countFin stay + 1 ≤ oddCompCount G U'`, so `oddCompCount G U ≤ oddCompCount G U' + 1`!!
    have hpar1 := oddCompCount_add_countFin_mod2 G U
    have hpar2 := oddCompCount_add_countFin_mod2 G U'
    have hU_eq : countFin U = countFin U' + 1 := by
      rw [countFin_eq_sumFin, countFin_eq_sumFin]
      have h1 : sumFin (fun x : Fin N => if U x then 1 else 0) =
          sumFin (fun x : Fin N => (if U' x then 1 else 0) + (if z = x then 1 else 0)) := by
        apply sumFin_eq; intro x
        by_cases hxz : z = x
        · subst hxz; simp [U', hz]
        · have hne : x ≠ z := fun h => hxz h.symm
          cases hUx : U x <;> simp [U', hne, hUx, hxz]
      rw [h1, sumFin_add, sumFin_single_p]
    omega

end Pseudograph
