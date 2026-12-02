/-
  WellIndumatchedGirth11/C11.lean

  Formalization of the 11-cycle `C11` and proofs that `C11` is connected,
  has girth 11, and is well-indumatched (every maximal induced matching has size 3).

  Pure Lean 4.36.0 (zero Mathlib, zero sorry, zero native_decide).
-/

import WellIndumatchedGirth11.Girth11Structure

namespace WellIndumatchedGirth11
namespace SimpleGraph

/-- The 11-cycle graph `C₁₁` on vertex set `Fin 11`. -/
def C11 : SimpleGraph 11 where
  adj i j := decide ((j.val + 11 - i.val) % 11 = 1 ∨ (i.val + 11 - j.val) % 11 = 1)
  symm i j := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact Or.comm
  loopless i := by
    simp only [decide_eq_false_iff_not]
    omega

theorem C11_adj_iff (i j : Fin 11) : C11.adj i j = true ↔ cycAdj i j := by
  simp [C11, cycAdj]

/-- `C11` is connected. -/
theorem C11_connected : Connected C11 := by
  have h0 : ∀ k : Nat, (hk : k < 11) → Reachable C11 ⟨0, by omega⟩ ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _; exact Reachable.refl _
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hadj : C11.adj ⟨k, by omega⟩ ⟨k + 1, hk⟩ = true := by
        rw [C11_adj_iff]; left; change (k + 1 + 11 - k) % 11 = 1; omega
      exact hprev.trans (Reachable.step hadj (Reachable.refl _))
  intro u v
  exact (h0 u.val u.isLt).symm.trans (h0 v.val v.isLt)

/-- `C11` has girth 11. -/
theorem C11_hasGirth11 : HasGirth11 C11 := by
  refine ⟨⟨id, fun _ _ h => h, fun i => ?_⟩, ?_⟩
  · rw [C11_adj_iff]; left; dsimp; omega
  · intro k hk hlt ⟨v, hinj, hadj⟩
    have hstep : ∀ i : Fin k,
        (v ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩).val = ((v i).val + 1) % 11 ∨
        (v ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩).val = ((v i).val + 10) % 11 := by
      intro i
      have h := (C11_adj_iff _ _).mp (hadj i)
      rcases h with h1 | h2
      · left; omega
      · right; omega
    have hconst : ∀ s : Nat, (s = 1 ∨ s = 10) →
        (v ⟨1, by omega⟩).val = ((v ⟨0, by omega⟩).val + s) % 11 →
        ∀ t : Nat, (ht : t < k) → (v ⟨t, ht⟩).val = ((v ⟨0, by omega⟩).val + t * s) % 11 := by
      intro s hs h1
      suffices ∀ m t : Nat, t ≤ m → (ht : t < k) →
          (v ⟨t, ht⟩).val = ((v ⟨0, by omega⟩).val + t * s) % 11 by
        intro t ht; exact this t t (Nat.le_refl _) ht
      intro m
      induction m with
      | zero =>
        intro t hle ht
        have : t = 0 := by omega
        subst this; simp; omega
      | succ m ih =>
        intro t hle ht
        by_cases htm : t ≤ m
        · exact ih t htm ht
        · have ht_eq : t = m + 1 := by omega
          subst ht_eq
          cases m with
          | zero => simpa using h1
          | succ r =>
            have hr1 := ih (r + 1) (Nat.le_refl _) (by omega)
            have hr0 := ih r (by omega) (by omega)
            have hst := hstep ⟨r + 1, by omega⟩
            have hmod : (r + 1 + 1) % k = r + 2 := Nat.mod_eq_of_lt ht
            have hfin : (⟨(r + 1 + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨r + 2, ht⟩ :=
              Fin.ext hmod
            rw [hfin] at hst
            have hne : v ⟨r + 2, ht⟩ ≠ v ⟨r, by omega⟩ := by
              intro heq
              have := hinj _ _ heq
              have hval := congrArg Fin.val this
              simp at hval
            have hne_val : (v ⟨r + 2, ht⟩).val ≠ (v ⟨r, by omega⟩).val :=
              fun heq => hne (Fin.ext heq)
            rcases hs with rfl | rfl
            · rcases hst with hf | hb
              · rw [hf, hr1]; omega
              · exfalso; apply hne_val; rw [hb, hr1, hr0]; omega
            · rcases hst with hf | hb
              · exfalso; apply hne_val; rw [hf, hr1, hr0]; omega
              · rw [hb, hr1]; omega
    have h01 := hstep ⟨0, by omega⟩
    have hmod0 : (0 + 1) % k = 1 := Nat.mod_eq_of_lt (by omega)
    have hfin0 : (⟨(0 + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨1, by omega⟩ := Fin.ext hmod0
    rw [hfin0] at h01
    rcases h01 with hfwd | hbwd
    · have hall := hconst 1 (Or.inl rfl) hfwd
      have hlast := hall (k - 1) (by omega)
      have hclose := hstep ⟨k - 1, by omega⟩
      have hmodk : (k - 1 + 1) % k = 0 := by
        have : k - 1 + 1 = k := by omega
        rw [this, Nat.mod_self]
      have hfink : (⟨(k - 1 + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨0, by omega⟩ :=
        Fin.ext hmodk
      rw [hfink, hlast] at hclose
      rcases hclose with hf | hb
      · omega
      · have hkm2 := hall (k - 2) (by omega)
        have hne : v ⟨0, by omega⟩ ≠ v ⟨k - 2, by omega⟩ := by
          intro heq
          have := congrArg Fin.val (hinj _ _ heq)
          simp at this
          omega
        apply hne; apply Fin.ext; rw [hb, hkm2]; omega
    · have hall := hconst 10 (Or.inr rfl) hbwd
      have hlast := hall (k - 1) (by omega)
      have hclose := hstep ⟨k - 1, by omega⟩
      have hmodk : (k - 1 + 1) % k = 0 := by
        have : k - 1 + 1 = k := by omega
        rw [this, Nat.mod_self]
      have hfink : (⟨(k - 1 + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨0, by omega⟩ :=
        Fin.ext hmodk
      rw [hfink, hlast] at hclose
      rcases hclose with hf | hb
      · have hkm2 := hall (k - 2) (by omega)
        have hne : v ⟨0, by omega⟩ ≠ v ⟨k - 2, by omega⟩ := by
          intro heq
          have := congrArg Fin.val (hinj _ _ heq)
          simp at this
          omega
        apply hne; apply Fin.ext; rw [hf, hkm2]; omega
      · omega

/-- Canonical start vertex of an edge `(a, b)` in `C11` so that the edge is `{s, s+1}`. -/
private def edgeStart (e : Fin 11 × Fin 11) : Fin 11 :=
  if (e.2.val + 11 - e.1.val) % 11 = 1 then e.1 else e.2

private theorem edgeStart_spec {e : Fin 11 × Fin 11} (h : C11.adj e.1 e.2 = true) :
    (e.1 = edgeStart e ∧ e.2 = cycAdd (edgeStart e) 1) ∨
    (e.2 = edgeStart e ∧ e.1 = cycAdd (edgeStart e) 1) := by
  have hc := (C11_adj_iff e.1 e.2).mp h
  unfold edgeStart cycAdd
  by_cases h1 : (e.2.val + 11 - e.1.val) % 11 = 1
  · simp only [h1, ↓reduceIte]
    left
    refine ⟨trivial, Fin.ext ?_⟩
    dsimp; omega
  · simp only [h1, ↓reduceIte]
    right
    rcases hc with h1' | h2
    · exact False.elim (h1 h1')
    · refine ⟨trivial, Fin.ext ?_⟩
      dsimp; omega

/-- Finite helper: non-adjacent disjoint edges `{s₁, s₁+1}` and `{s₂, s₂+1}` on `C11`
    have disjoint triples `[s₁, s₁+1, s₁+2]` and `[s₂, s₂+1, s₂+2]`. -/
private theorem disjoint_triples_of_nonadj :
    ∀ s₁ s₂ : Fin 11,
      s₁ ≠ s₂ → s₁ ≠ cycAdd s₂ 1 → cycAdd s₁ 1 ≠ s₂ → cycAdd s₁ 1 ≠ cycAdd s₂ 1 →
      C11.adj s₁ s₂ = false → C11.adj s₁ (cycAdd s₂ 1) = false →
      C11.adj (cycAdd s₁ 1) s₂ = false → C11.adj (cycAdd s₁ 1) (cycAdd s₂ 1) = false →
      ∀ x : Fin 11,
        x ∈ [s₁, cycAdd s₁ 1, cycAdd s₁ 2] →
        x ∉ [s₂, cycAdd s₂ 1, cycAdd s₂ 2] := by
  decide

/-- Every induced matching of `C11` has size at most 3. -/
theorem C11_im_length_le_3 {M : List (Fin 11 × Fin 11)} (hM : IsInducedMatching C11 M) :
    M.length ≤ 3 := by
  let triple : Fin 11 × Fin 11 → List (Fin 11) := fun e =>
    let s := edgeStart e
    [s, cycAdd s 1, cycAdd s 2]
  have htriple_len : ∀ L : List (Fin 11 × Fin 11), (L.flatMap triple).length = 3 * L.length := by
    intro L
    induction L with
    | nil => simp
    | cons e rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, ih]
      change 3 + 3 * rest.length = 3 * (rest.length + 1)
      omega
  have hnd : ∀ L : List (Fin 11 × Fin 11), IsInducedMatching C11 L → (L.flatMap triple).Nodup := by
    intro L
    induction L with
    | nil => intro _; exact List.nodup_nil
    | cons e rest ih =>
      intro hL
      rw [isInducedMatching_cons] at hL
      rcases hL with ⟨he, hrest, hna, hnb⟩
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨?_, ih hrest, ?_⟩
      · dsimp [triple, cycAdd]
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, and_true]
        refine ⟨⟨?_, ?_⟩, ?_, fun h => h⟩
        · intro h; have := congrArg Fin.val h; dsimp at this; omega
        · intro h; have := congrArg Fin.val h; dsimp at this; omega
        · intro h; have := congrArg Fin.val h; dsimp at this; omega
      · intro x hx y hy hxy
        subst hxy
        rcases List.mem_flatMap.mp hy with ⟨e', he', hx'⟩
        have hdisj : EdgeDisjointNonAdj C11 e e' := by
          rw [not_inClosedNhd_iff] at hna hnb
          rcases hna e' he' with ⟨a1, a2, a3, a4⟩
          rcases hnb e' he' with ⟨b1, b2, b3, b4⟩
          exact ⟨a1, a2, b1, b2, a3, a4, b3, b4⟩
        have hs := edgeStart_spec he
        have hs' := edgeStart_spec (hrest.1 e' he')
        have hpair : ∀ u v : Fin 11,
            (u = e.1 ∨ u = e.2) → (v = e'.1 ∨ v = e'.2) →
            u ≠ v ∧ C11.adj u v = false := by
          intro u v hu hv
          rcases hdisj with ⟨n1, n2, n3, n4, f1, f2, f3, f4⟩
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · exact ⟨n1, f1⟩
          · exact ⟨n2, f2⟩
          · exact ⟨n3, f3⟩
          · exact ⟨n4, f4⟩
        have hm10 : edgeStart e = e.1 ∨ edgeStart e = e.2 := by
          rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩; exact Or.inl h1.symm; exact Or.inr h1.symm
        have hm11 : cycAdd (edgeStart e) 1 = e.1 ∨ cycAdd (edgeStart e) 1 = e.2 := by
          rcases hs with ⟨_, h2⟩ | ⟨_, h2⟩; exact Or.inr h2.symm; exact Or.inl h2.symm
        have hm20 : edgeStart e' = e'.1 ∨ edgeStart e' = e'.2 := by
          rcases hs' with ⟨h1, _⟩ | ⟨h1, _⟩; exact Or.inl h1.symm; exact Or.inr h1.symm
        have hm21 : cycAdd (edgeStart e') 1 = e'.1 ∨ cycAdd (edgeStart e') 1 = e'.2 := by
          rcases hs' with ⟨_, h2⟩ | ⟨_, h2⟩; exact Or.inr h2.symm; exact Or.inl h2.symm
        have p00 := hpair _ _ hm10 hm20
        have p01 := hpair _ _ hm10 hm21
        have p10 := hpair _ _ hm11 hm20
        have p11 := hpair _ _ hm11 hm21
        exact disjoint_triples_of_nonadj (edgeStart e) (edgeStart e')
          p00.1 p01.1 p10.1 p11.1 p00.2 p01.2 p10.2 p11.2 x hx hx'
  have hle := nodup_fin_length_le (hnd M hM)
  rw [htriple_len M] at hle
  omega

/-- Finite helper: any two edges on `C11` leave an uncovered edge. -/
private def covByStart (s x : Fin 11) : Bool :=
  let d := (x.val + 11 - s.val) % 11
  decide (d = 10 ∨ d = 0 ∨ d = 1 ∨ d = 2)

private theorem two_edges_leave_uncovered_edge :
    ∀ s₁ s₂ : Fin 11,
      ∃ a : Fin 11, covByStart s₁ a = false ∧ covByStart s₂ a = false ∧
        covByStart s₁ (cycAdd a 1) = false ∧ covByStart s₂ (cycAdd a 1) = false := by
  decide

private theorem inClosedNhd_single_imp_covByStart {e : Fin 11 × Fin 11}
    (he : C11.adj e.1 e.2 = true) {x : Fin 11}
    (hcov : x = e.1 ∨ x = e.2 ∨ C11.adj x e.1 = true ∨ C11.adj x e.2 = true) :
    covByStart (edgeStart e) x = true := by
  have hs := edgeStart_spec he
  simp only [covByStart, decide_eq_true_eq]
  rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases hcov with rfl | rfl | ha | hb
  · rw [h1]; omega
  · rw [h2]; dsimp [cycAdd]; omega
  · rw [h1, C11_adj_iff] at ha; dsimp [cycAdj] at ha; omega
  · rw [h2, C11_adj_iff] at hb; dsimp [cycAdj, cycAdd] at hb; omega
  · rw [h2]; dsimp [cycAdd]; omega
  · rw [h1]; omega
  · rw [h2, C11_adj_iff] at ha; dsimp [cycAdj, cycAdd] at ha; omega
  · rw [h1, C11_adj_iff] at hb; dsimp [cycAdj] at hb; omega

/-- Every maximal induced matching of `C11` has size exactly 3. -/
theorem C11_maximal_im_length {M : List (Fin 11 × Fin 11)} (hmax : IsMaximalIM C11 M) :
    M.length = 3 := by
  have hle := C11_im_length_le_3 hmax.1
  have hge : 3 ≤ M.length := by
    apply Classical.byContradiction
    intro hlt
    match M with
    | [] =>
      have hadj : C11.adj ⟨0, by omega⟩ ⟨1, by omega⟩ = true := by decide
      rcases hmax.2 ⟨0, by omega⟩ ⟨1, by omega⟩ hadj with ⟨e, he, _⟩ | ⟨e, he, _⟩ <;> cases he
    | [e₁] =>
      rcases two_edges_leave_uncovered_edge (edgeStart e₁) (edgeStart e₁) with ⟨a, ha1, _, hb1, _⟩
      have hadj : C11.adj a (cycAdd a 1) = true := by
        rw [C11_adj_iff]; left; dsimp [cycAdd]; omega
      rcases hmax.2 a (cycAdd a 1) hadj with ⟨e, he, hcov⟩ | ⟨e, he, hcov⟩
      · rw [List.mem_singleton.mp he] at hcov
        have := inClosedNhd_single_imp_covByStart (hmax.1.1 e₁ (List.mem_cons_self ..)) hcov
        rw [ha1] at this; cases this
      · rw [List.mem_singleton.mp he] at hcov
        have := inClosedNhd_single_imp_covByStart (hmax.1.1 e₁ (List.mem_cons_self ..)) hcov
        rw [hb1] at this; cases this
    | [e₁, e₂] =>
      rcases two_edges_leave_uncovered_edge (edgeStart e₁) (edgeStart e₂) with ⟨a, ha1, ha2, hb1, hb2⟩
      have hadj : C11.adj a (cycAdd a 1) = true := by
        rw [C11_adj_iff]; left; dsimp [cycAdd]; omega
      have he₁ := hmax.1.1 e₁ (List.mem_cons_self ..)
      have he₂ := hmax.1.1 e₂ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      rcases hmax.2 a (cycAdd a 1) hadj with ⟨e, he, hcov⟩ | ⟨e, he, hcov⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · have := inClosedNhd_single_imp_covByStart he₁ hcov; rw [ha1] at this; cases this
        · have := inClosedNhd_single_imp_covByStart he₂ hcov; rw [ha2] at this; cases this
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · have := inClosedNhd_single_imp_covByStart he₁ hcov; rw [hb1] at this; cases this
        · have := inClosedNhd_single_imp_covByStart he₂ hcov; rw [hb2] at this; cases this
    | _ :: _ :: _ :: _ =>
      simp only [List.length_cons] at hlt
      omega
  omega

/-- `C11` is well-indumatched. -/
theorem C11_wellIndumatched : WellIndumatched C11 := by
  intro M₁ M₂ h₁ h₂
  rw [C11_maximal_im_length h₁, C11_maximal_im_length h₂]

end SimpleGraph
end WellIndumatchedGirth11
