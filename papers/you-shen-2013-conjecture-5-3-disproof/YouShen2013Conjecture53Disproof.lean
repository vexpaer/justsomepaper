import Mathlib

/-!
# Kernel-checked counterexample to You--Shen Conjecture 5.3

Walks are represented by finite vertex sequences together with a proof
that every consecutive pair is an arc.  Signings are Boolean functions
on the actual arcs (Bool encodes the two signs).  The finite graph D₃
below has three vertices, one loop at each vertex, and the directed
3-cycle.  Its exact parameters are exp₂(D₃) = 3 and b(D₃) = 4.
-/

namespace YouShen2013

/-- A length-k vertex sequence with fixed endpoints. -/
abbrev Walk {n : ℕ} (_D : Fin n → Fin n → Bool) (_u _v : Fin n) (k : ℕ) :=
  Fin (k + 1) → Fin n

/-- The sequence is a valid walk in D from u to v. -/
def Walk.IsValid {n : ℕ} (D : Fin n → Fin n → Bool) (u v : Fin n)
    (k : ℕ) (w : Walk D u v k) : Prop :=
  w 0 = u ∧ w (Fin.last k) = v ∧
    ∀ i : Fin k, D (w i.castSucc) (w i.succ) = true

instance instDecidableWalkIsValid {n : ℕ} (D : Fin n → Fin n → Bool)
    (u v : Fin n) (k : ℕ) (w : Walk D u v k) :
    Decidable (Walk.IsValid D u v k w) := by
  unfold Walk.IsValid
  infer_instance

/-- The subtype of arcs of a digraph. -/
abbrev Arc {n : ℕ} (D : Fin n → Fin n → Bool) :=
  {e : Fin n × Fin n // D e.1 e.2 = true}

/-- The finite set of arcs can be enumerated. -/
instance instFintypeArc {n : ℕ} (D : Fin n → Fin n → Bool) :
    Fintype (Arc D) := by
  unfold Arc
  infer_instance

/-- A signing assigns one of the two signs to every arc. -/
abbrev Signing {n : ℕ} (D : Fin n → Fin n → Bool) := Arc D → Bool

/-- The finite space of signings can be enumerated. -/
instance instFintypeSigning {n : ℕ} (D : Fin n → Fin n → Bool) :
    Fintype (Signing D) := by
  unfold Signing
  infer_instance

/-- Every Boolean arc assignment encodes a valid ±1 signing. -/
def IsValidSigning {n : ℕ} {D : Fin n → Fin n → Bool}
    (_s : Signing D) : Prop := True

/-- The subtype of valid length-k walks from u to v. -/
abbrev ValidWalk {n : ℕ} (D : Fin n → Fin n → Bool)
    (u v : Fin n) (k : ℕ) :=
  {w : Walk D u v k // Walk.IsValid D u v k w}

/-- Valid walks form a finite type, so finite graph assertions are decidable. -/
instance instFintypeValidWalk {n : ℕ} (D : Fin n → Fin n → Bool)
    (u v : Fin n) (k : ℕ) : Fintype (ValidWalk D u v k) := by
  unfold ValidWalk
  infer_instance

/-- The arc multiset of a valid walk, counting repeated arcs with multiplicity. -/
def ValidWalk.edgeMultiset {n : ℕ} {D : Fin n → Fin n → Bool}
    {u v : Fin n} {k : ℕ} (w : ValidWalk D u v k) : Multiset (Arc D) :=
  (Finset.univ : Finset (Fin k)).val.map fun i =>
    (⟨(w.val i.castSucc, w.val i.succ), w.property.2.2 i⟩ : Arc D)

/-- The sign of a valid walk: the product of its traversed arc signs. -/
def ValidWalk.sign {n : ℕ} {D : Fin n → Fin n → Bool}
    {u v : Fin n} {k : ℕ} (s : Signing D) (w : ValidWalk D u v k) : ℤ :=
  ∏ i : Fin k,
    (if s (⟨(w.val i.castSucc, w.val i.succ), w.property.2.2 i⟩ : Arc D)
      then (1 : ℤ) else -1)

lemma ValidWalk.sign_eq_multiset_prod {n : ℕ} {D : Fin n → Fin n → Bool}
    {u v : Fin n} {k : ℕ} (s : Signing D) (w : ValidWalk D u v k) :
    w.sign s =
      ((w.edgeMultiset).map fun a => if s a then (1 : ℤ) else -1).prod := by
  unfold ValidWalk.sign ValidWalk.edgeMultiset
  rw [Multiset.map_map, Finset.prod_eq_multiset_prod]
  rfl

lemma ValidWalk.edgeMultiset_ne_of_sign_ne {n : ℕ} {D : Fin n → Fin n → Bool}
    {u v : Fin n} {k : ℕ} {s : Signing D}
    {w₁ w₂ : ValidWalk D u v k}
    (h : w₁.sign s ≠ w₂.sign s) :
    w₁.edgeMultiset ≠ w₂.edgeMultiset := by
  intro heq
  apply h
  rw [ValidWalk.sign_eq_multiset_prod, ValidWalk.sign_eq_multiset_prod, heq]

/-- A digraph is primitive if some positive length connects every ordered pair. -/
def IsPrimitive {n : ℕ} (D : Fin n → Fin n → Bool) : Prop :=
  ∃ k : ℕ, 0 < k ∧
    ∀ u v : Fin n, ∃ _w : ValidWalk D u v k, True

/-- Every ordered pair has two valid walks with different arc multisets. -/
def HasEssDiffWalks {n : ℕ} (D : Fin n → Fin n → Bool) (k : ℕ) : Prop :=
  ∀ u v : Fin n,
    ∃ w₁ w₂ : ValidWalk D u v k,
      w₁.edgeMultiset ≠ w₂.edgeMultiset

/-- Every ordered pair has two valid same-length walks with different signs. -/
def HasSSSDWalks {n : ℕ} (D : Fin n → Fin n → Bool)
    (s : Signing D) (k : ℕ) : Prop :=
  ∀ u v : Fin n,
    ∃ w₁ w₂ : ValidWalk D u v k,
      w₁.sign s ≠ w₂.sign s

instance instDecidableIsValidSigning {n : ℕ} {D : Fin n → Fin n → Bool}
    (s : Signing D) : Decidable (IsValidSigning s) := by
  unfold IsValidSigning
  infer_instance

instance instDecidableHasEssDiffWalks {n : ℕ} (D : Fin n → Fin n → Bool) (k : ℕ) :
    Decidable (HasEssDiffWalks D k) := by
  unfold HasEssDiffWalks
  infer_instance

instance instDecidableHasSSSDWalks {n : ℕ} (D : Fin n → Fin n → Bool)
    (s : Signing D) (k : ℕ) : Decidable (HasSSSDWalks D s k) := by
  unfold HasSSSDWalks
  infer_instance

instance instDecidableExistsSigningSSSD {n : ℕ} (D : Fin n → Fin n → Bool) (k : ℕ) :
    Decidable (∃ s : Signing D, IsValidSigning s ∧ HasSSSDWalks D s k) := by
  apply Fintype.decidableExistsFintype

/-- The least length at which every pair has essentially different walks. -/
noncomputable def exp2 {n : ℕ} (D : Fin n → Fin n → Bool) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ HasEssDiffWalks D k}

/-- The minimum SSSD base over all signings of the digraph. -/
noncomputable def baseDigraph {n : ℕ} (D : Fin n → Fin n → Bool) : ℕ :=
  sInf {k : ℕ | 0 < k ∧
    ∃ s : Signing D, IsValidSigning s ∧ HasSSSDWalks D s k}

/-- You--Shen Conjecture 5.3: exp₂(D) = b(D) for every primitive digraph. -/
def YouShenConjecture53 : Prop :=
  ∀ (n : ℕ) (D : Fin n → Fin n → Bool),
    IsPrimitive D → exp2 D = baseDigraph D

/-- Proposition 5.2 of You and Shen: exp₂(D) ≤ b(D). -/
theorem proposition_5_2 {n : ℕ} (D : Fin n → Fin n → Bool)
    (hne : {k : ℕ | 0 < k ∧
      ∃ s : Signing D, IsValidSigning s ∧ HasSSSDWalks D s k}.Nonempty) :
    exp2 D ≤ baseDigraph D := by
  apply le_csInf hne
  intro k hk
  rcases hk with ⟨hkpos, s, hs, hsssd⟩
  apply Nat.sInf_le
  refine ⟨hkpos, fun u v => ?_⟩
  rcases hsssd u v with ⟨w₁, w₂, hneq⟩
  exact ⟨w₁, w₂, ValidWalk.edgeMultiset_ne_of_sign_ne hneq⟩

/-- The directed n-cycle with one loop at every vertex. -/
def Dn (n : ℕ) (u v : Fin n) : Bool :=
  decide (v = u ∨ v.val = (u.val + 1) % n)

/-- The alternating signing used for the three-vertex counterexample. -/
def alternatingSigningD3 : Signing (Dn 3) :=
  fun e =>
    if e.val.1 = e.val.2 then decide (e.val.1.val % 2 = 0)
    else decide (e.val.1.val ≠ 2)

/-- D₃ is primitive: every ordered pair is joined by a walk of length two. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem isPrimitive_D3 : IsPrimitive (Dn 3) := by
  refine ⟨2, by decide, ?_⟩
  decide

/-- At length three, every pair in D₃ has essentially different walks. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem hasEssDiff_D3_3 : HasEssDiffWalks (Dn 3) 3 := by
  decide

/-- Length one is too short for essentially different walks on every pair. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem noEssDiff_D3_1 : ¬ HasEssDiffWalks (Dn 3) 1 := by
  decide

/-- Length two is too short for essentially different walks on every pair. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem noEssDiff_D3_2 : ¬ HasEssDiffWalks (Dn 3) 2 := by
  decide

/-- Exact computation of exp₂(D₃). -/
theorem exp2_D3 : exp2 (Dn 3) = 3 := by
  unfold exp2
  apply le_antisymm
  · exact Nat.sInf_le ⟨by decide, hasEssDiff_D3_3⟩
  · have hmem : 3 ∈ {k : ℕ | 0 < k ∧ HasEssDiffWalks (Dn 3) k} :=
      ⟨by decide, hasEssDiff_D3_3⟩
    apply le_csInf ⟨3, hmem⟩
    intro k hk
    rcases hk with ⟨hkpos, hess⟩
    by_contra hnot
    have hklt : k < 3 := Nat.lt_of_not_ge hnot
    by_cases hk1 : k = 1
    · subst k
      exact False.elim (noEssDiff_D3_1 hess)
    · by_cases hk2 : k = 2
      · subst k
        exact False.elim (noEssDiff_D3_2 hess)
      · have hk0 : k = 0 := by omega
        subst k
        omega

/-- No signing of D₃ gives SSSD walks for every pair at length three. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem noSSSD_D3_3 :
    ¬ ∃ s : Signing (Dn 3),
      IsValidSigning s ∧ HasSSSDWalks (Dn 3) s 3 := by
  decide

/-- The alternating signing gives SSSD walks for every pair at length four. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem hasSSSD_D3_4 :
    ∃ s : Signing (Dn 3),
      IsValidSigning s ∧ HasSSSDWalks (Dn 3) s 4 := by
  refine ⟨alternatingSigningD3, trivial, ?_⟩
  decide

/-- Exact computation of the minimum SSSD base b(D₃). -/
theorem baseDigraph_D3 : baseDigraph (Dn 3) = 4 := by
  unfold baseDigraph
  have hmem : 4 ∈ {k : ℕ | 0 < k ∧
      ∃ s : Signing (Dn 3), IsValidSigning s ∧ HasSSSDWalks (Dn 3) s k} := by
    exact ⟨by decide, hasSSSD_D3_4⟩
  apply le_antisymm
  · exact Nat.sInf_le hmem
  · apply le_csInf ⟨4, hmem⟩
    intro k hk
    rcases hk with ⟨hkpos, s, hs, hsssd⟩
    have hess : HasEssDiffWalks (Dn 3) k := by
      intro u v
      rcases hsssd u v with ⟨w₁, w₂, hneq⟩
      exact ⟨w₁, w₂, ValidWalk.edgeMultiset_ne_of_sign_ne hneq⟩
    have hmin : exp2 (Dn 3) ≤ k := Nat.sInf_le ⟨hkpos, hess⟩
    rw [exp2_D3] at hmin
    by_contra hnot
    have hkEq : k = 3 := by omega
    subst k
    exact noSSSD_D3_3 ⟨s, hs, hsssd⟩

/-- The explicit three-vertex counterexample. -/
theorem D3_counterexample :
    IsPrimitive (Dn 3) ∧
      exp2 (Dn 3) = 3 ∧
      baseDigraph (Dn 3) = 4 ∧
      exp2 (Dn 3) < baseDigraph (Dn 3) := by
  refine ⟨isPrimitive_D3, exp2_D3, baseDigraph_D3, ?_⟩
  rw [exp2_D3, baseDigraph_D3]
  omega

/-- Main theorem: You--Shen Conjecture 5.3 is false. -/
theorem disproof_YouShenConjecture53 : ¬ YouShenConjecture53 := by
  intro hconj
  rcases D3_counterexample with ⟨hprim, hexp, hbase, hlt⟩
  have heq := hconj 3 (Dn 3) hprim
  omega

end YouShen2013
