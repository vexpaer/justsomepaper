module
public import Pseudograph.Shared
public import Pseudograph.Lovasz
public section

namespace Pseudograph

theorem lovasz_parity_factor_iff {V E : Nat} (G : Pseudograph V E) (g f : Fin V → Nat)
    (hgf : ∀ v, g v ≤ f v ∧ f v ≤ G.degG v ∧ g v % 2 = f v % 2) :
    (∃ H : Fin E → Bool, IsParityFactor G g f H) ↔ LovaszCondition G g f := by
  constructor
  · rintro ⟨H, hH⟩
    exact hasParityFactor_implies_lovasz hH
  · intro hL
    have htutte := lovasz_implies_tutte_gadget G g f hgf hL
    have h1f := (tutte_one_factor_iff (gadgetGraph G g f)).mpr htutte
    exact hasOneFactor_gadget_implies_hasParityFactor G g f (fun v => ⟨(hgf v).1, (hgf v).2.2⟩) h1f

open Classical




theorem sumFin_mod2_of_even {N : Nat} (h : Fin N → Nat) (heven : ∀ i, h i % 2 = 0) :
    sumFin h % 2 = 0 := by
  unfold sumFin
  have haux : ∀ l : List (Fin N), (l.map h).sum % 2 = 0 := by
    intro l; induction l with
    | nil => rfl
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      have ha := heven a
      omega
  exact haux _

theorem sumFin_mod2_congr {N : Nat} (h1 h2 : Fin N → Nat) (heq : ∀ i, h1 i % 2 = h2 i % 2) :
    sumFin h1 % 2 = sumFin h2 % 2 := by
  unfold sumFin
  have haux : ∀ l : List (Fin N), (l.map h1).sum % 2 = (l.map h2).sum % 2 := by
    intro l; induction l with
    | nil => rfl
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      have ha := heq a
      omega
  exact haux _

theorem qCount_eq_qOddCut_of_even {V E : Nat} (G : Pseudograph V E) (f : Fin V → Nat)
    (heven : ∀ v, f v % 2 = 0) (S T : Fin V → Bool) :
    qCount G f S T = qOddCut G S T := by
  unfold qCount qOddCut
  rw [countFin_eq_sumFin, countFin_eq_sumFin]
  apply sumFin_eq; intro r
  have hsum_even : sumFComp G f S T r % 2 = 0 := by
    unfold sumFComp
    apply sumFin_mod2_of_even
    intro w; by_cases h : PReachable G S T r w
    · simp only [decide_eq_true h, ↓reduceIte]; exact heven w
    · simp [h]
  have hiff : isOddPComp G f S T r ↔ (isPRep G S T r ∧ eCT G S T r % 2 = 1) := by
    unfold isOddPComp; constructor
    · rintro ⟨hr, hmod⟩; exact ⟨hr, by omega⟩
    · rintro ⟨hr, hmod⟩; exact ⟨hr, by omega⟩
  have hb : decide (isOddPComp G f S T r) = decide (isPRep G S T r ∧ eCT G S T r % 2 = 1) :=
    Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; exact hiff)
  rw [hb]

theorem qCount_eq_qOddOrderCut_of_odd {V E : Nat} (G : Pseudograph V E) (f : Fin V → Nat)
    (hodd : ∀ v, f v % 2 = 1) (S T : Fin V → Bool) :
    qCount G f S T = qOddOrderCut G S T := by
  unfold qCount qOddOrderCut
  rw [countFin_eq_sumFin, countFin_eq_sumFin]
  apply sumFin_eq; intro r
  have hsum_mod : sumFComp G f S T r % 2 = pCompSize G S T r % 2 := by
    unfold sumFComp pCompSize
    rw [countFin_eq_sumFin]
    apply sumFin_mod2_congr
    intro w; by_cases h : PReachable G S T r w
    · simp only [decide_eq_true h, ↓reduceIte]; exact hodd w
    · simp [h]
  have hiff : isOddPComp G f S T r ↔ (isPRep G S T r ∧ (pCompSize G S T r + eCT G S T r) % 2 = 1) := by
    unfold isOddPComp; constructor
    · rintro ⟨hr, hmod⟩; exact ⟨hr, by omega⟩
    · rintro ⟨hr, hmod⟩; exact ⟨hr, by omega⟩
  have hb : decide (isOddPComp G f S T r) = decide (isPRep G S T r ∧ (pCompSize G S T r + eCT G S T r) % 2 = 1) :=
    Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; exact hiff)
  rw [hb]

theorem properEvenFactor_min_deg {V E : Nat} {G : Pseudograph V E} {H : Fin E → Bool}
    (hH : IsProperEvenFactor G H) : ∀ v : Fin V, 3 ≤ G.degG v :=
  ((isProperEvenFactor_iff_parity G H).mp hH).1

theorem czap_problem_5_1_iff {V E : Nat} (G : Pseudograph V E) :
    (∃ H : Fin E → Bool, IsProperEvenFactor G H) ↔
    (∀ v : Fin V, 3 ≤ G.degG v) ∧
    ∀ (S T : Fin V → Bool), (∀ v, ¬ (S v = true ∧ T v = true)) →
      sumFin (fun v => if T v then 2 else 0) + qOddCut G S T ≤
      sumFin (fun v => if S v then 2 * ((G.degG v - 1) / 2) else 0) +
      sumFin (fun v => if T v then degGS G S v else 0) := by
  let g : Fin V → Nat := fun _ => 2
  let f : Fin V → Nat := fun v => 2 * ((G.degG v - 1) / 2)
  have hf_even : ∀ v, f v % 2 = 0 := fun v => by simp only [f]; omega
  constructor
  · rintro ⟨H, hH⟩
    have ⟨hmin, hpar⟩ := (isProperEvenFactor_iff_parity G H).mp hH
    refine ⟨hmin, fun S T hdisj => ?_⟩
    have hL := hasParityFactor_implies_lovasz hpar S T hdisj
    rw [qCount_eq_qOddCut_of_even G f hf_even S T] at hL
    omega
  · rintro ⟨hmin, hcond⟩
    have hgf : ∀ v, g v ≤ f v ∧ f v ≤ G.degG v ∧ g v % 2 = f v % 2 := by
      intro v; have hv := hmin v; simp only [g, f]; omega
    have hL : LovaszCondition G g f := by
      intro S T hdisj
      rw [qCount_eq_qOddCut_of_even G f hf_even S T]
      have hc := hcond S T hdisj
      dsimp only [g, f]; omega
    rcases (lovasz_parity_factor_iff G g f hgf).mpr hL with ⟨H, hH⟩
    exact ⟨H, (isProperEvenFactor_iff_parity G H).mpr ⟨hmin, hH⟩⟩

theorem properOddFactor_min_deg {V E : Nat} {G : Pseudograph V E} {H : Fin E → Bool}
    (hH : IsProperOddFactor G H) : ∀ v : Fin V, 2 ≤ G.degG v :=
  ((isProperOddFactor_iff_parity G H).mp hH).1

theorem czap_problem_5_2_iff {V E : Nat} (G : Pseudograph V E) :
    (∃ H : Fin E → Bool, IsProperOddFactor G H) ↔
    (∀ v : Fin V, 2 ≤ G.degG v) ∧
    ∀ (S T : Fin V → Bool), (∀ v, ¬ (S v = true ∧ T v = true)) →
      sumFin (fun v => if T v then 1 else 0) + qOddOrderCut G S T ≤
      sumFin (fun v => if S v then 2 * (G.degG v / 2) - 1 else 0) +
      sumFin (fun v => if T v then degGS G S v else 0) := by
  let g : Fin V → Nat := fun _ => 1
  let f : Fin V → Nat := fun v => 2 * (G.degG v / 2) - 1
  constructor
  · rintro ⟨H, hH⟩
    have ⟨hmin, hpar⟩ := (isProperOddFactor_iff_parity G H).mp hH
    have hf_odd : ∀ v, f v % 2 = 1 := fun v => by have := hmin v; simp only [f]; omega
    refine ⟨hmin, fun S T hdisj => ?_⟩
    have hL := hasParityFactor_implies_lovasz hpar S T hdisj
    rw [qCount_eq_qOddOrderCut_of_odd G f hf_odd S T] at hL
    omega
  · rintro ⟨hmin, hcond⟩
    have hf_odd : ∀ v, f v % 2 = 1 := fun v => by have := hmin v; simp only [f]; omega
    have hgf : ∀ v, g v ≤ f v ∧ f v ≤ G.degG v ∧ g v % 2 = f v % 2 := by
      intro v; have hv := hmin v; simp only [g, f]; omega
    have hL : LovaszCondition G g f := by
      intro S T hdisj
      rw [qCount_eq_qOddOrderCut_of_odd G f hf_odd S T]
      have hc := hcond S T hdisj
      dsimp only [g, f]; omega
    rcases (lovasz_parity_factor_iff G g f hgf).mpr hL with ⟨H, hH⟩
    exact ⟨H, (isProperOddFactor_iff_parity G H).mpr ⟨hmin, hH⟩⟩

def k34Graph : Pseudograph 7 12 where
  u e := ⟨e.val / 4, by omega⟩
  v e := ⟨3 + e.val % 4, by omega⟩

theorem czap_theorem_1_4_k34 :
    (∀ v : Fin 7, 3 ≤ k34Graph.degG v) ∧ ¬ (∃ H : Fin 12 → Bool, IsProperEvenFactor k34Graph H) := by
  constructor
  · decide
  · intro hex
    have hcond := ((czap_problem_5_1_iff k34Graph).mp hex).2
    let S : Fin 7 → Bool := fun v => decide (v.val < 3)
    let T : Fin 7 → Bool := fun v => decide (3 ≤ v.val)
    have hdisj : ∀ v : Fin 7, ¬ (S v = true ∧ T v = true) := by decide
    have hineq := hcond S T hdisj
    have hT2 : sumFin (fun v : Fin 7 => if T v then 2 else 0) = 8 := by decide
    have hSf : sumFin (fun v : Fin 7 => if S v then 2 * ((k34Graph.degG v - 1) / 2) else 0) = 6 := by decide
    have hTdeg : sumFin (fun v : Fin 7 => if T v then degGS k34Graph S v else 0) = 0 := by decide
    omega

def mkPseudograph (V : Nat) (edges : List (Nat × Nat))
    (hvalid : ∀ p ∈ edges, p.1 < V ∧ p.2 < V) : Pseudograph V edges.length where
  u e := ⟨(edges[e.val]).1, (hvalid _ (List.getElem_mem e.isLt)).1⟩
  v e := ⟨(edges[e.val]).2, (hvalid _ (List.getElem_mem e.isLt)).2⟩

def fig11Edges : List (Nat × Nat) :=
  [ (0, 1), (0, 6), (0, 11),
    (1, 2), (1, 3), (2, 3), (2, 4), (3, 5), (4, 5), (4, 5),
    (6, 7), (6, 8), (7, 8), (7, 9), (8, 10), (9, 10), (9, 10),
    (11, 12), (11, 13), (12, 13), (12, 14), (13, 15), (14, 15), (14, 15) ]

def fig11Graph : Pseudograph 16 24 :=
  mkPseudograph 16 fig11Edges (by decide)

private theorem fig11_edge_block_fwd :
    ∀ (b : Fin 3) (a c : Fin 16) (e : Fin 24),
      fig11Graph.u e = a → fig11Graph.v e = c → c.val ≠ 0 →
      1 + 5 * b.val ≤ a.val → a.val ≤ 5 + 5 * b.val →
      1 + 5 * b.val ≤ c.val ∧ c.val ≤ 5 + 5 * b.val := by decide

private theorem fig11_edge_block_bwd :
    ∀ (b : Fin 3) (a c : Fin 16) (e : Fin 24),
      fig11Graph.v e = a → fig11Graph.u e = c → c.val ≠ 0 →
      1 + 5 * b.val ≤ a.val → a.val ≤ 5 + 5 * b.val →
      1 + 5 * b.val ≤ c.val ∧ c.val ≤ 5 + 5 * b.val := by decide

private theorem fig11_bridge_ends :
    ∀ (b : Fin 3) (e : Fin 24), e.val = b.val →
      (fig11Graph.v e).val = 1 + 5 * b.val ∧ (fig11Graph.u e).val = 0 := by decide

private theorem fig11_block_edges :
    ∀ (b : Fin 3),
      (fig11Graph.u ⟨3 + 7 * b.val, by omega⟩).val = 1 + 5 * b.val ∧
      (fig11Graph.v ⟨3 + 7 * b.val, by omega⟩).val = 2 + 5 * b.val ∧
      (fig11Graph.u ⟨4 + 7 * b.val, by omega⟩).val = 1 + 5 * b.val ∧
      (fig11Graph.v ⟨4 + 7 * b.val, by omega⟩).val = 3 + 5 * b.val ∧
      (fig11Graph.u ⟨6 + 7 * b.val, by omega⟩).val = 2 + 5 * b.val ∧
      (fig11Graph.v ⟨6 + 7 * b.val, by omega⟩).val = 4 + 5 * b.val ∧
      (fig11Graph.u ⟨7 + 7 * b.val, by omega⟩).val = 3 + 5 * b.val ∧
      (fig11Graph.v ⟨7 + 7 * b.val, by omega⟩).val = 5 + 5 * b.val := by decide

theorem czap_figure_1_1_no_proper_factors :
    (∀ v : Fin 16, fig11Graph.degG v = 3) ∧
    ¬ (∃ H : Fin 24 → Bool, IsProperEvenFactor fig11Graph H) ∧
    ¬ (∃ H : Fin 24 → Bool, IsProperOddFactor fig11Graph H) := by
  have hdeg : ∀ v : Fin 16, fig11Graph.degG v = 3 := by decide
  let S0 : Fin 16 → Bool := fun _ => false
  let T0 : Fin 16 → Bool := fun v => decide (v.val = 0)
  have hT0_ne : ∀ x : Fin 16, T0 x = false → x.val ≠ 0 := by
    intro x h hx; simp only [T0, hx, decide_true] at h; cases h
  have hno_cross : ∀ (b1 b2 : Fin 3) (x y : Fin 16), b1 ≠ b2 →
      1 + 5 * b1.val ≤ x.val → x.val ≤ 5 + 5 * b1.val →
      1 + 5 * b2.val ≤ y.val → y.val ≤ 5 + 5 * b2.val →
      ¬ PReachable fig11Graph S0 T0 x y := by
    intro b1 b2 x y hne hx1 hx2 hy1 hy2 hpr
    have hstay : ∀ a b, PReachable fig11Graph S0 T0 a b →
        (1 + 5 * b1.val ≤ a.val ∧ a.val ≤ 5 + 5 * b1.val) →
        (1 + 5 * b1.val ≤ b.val ∧ b.val ≤ 5 + 5 * b1.val) := by
      intro a b h
      induction h with
      | refl _ _ => intro ha; exact ha
      | @step a c d _ _ hinc hcd ih =>
        intro ha; apply ih
        have hc0 := hT0_ne c hcd.not_T_left
        rcases hinc with ⟨e, ⟨hau, hcv⟩ | ⟨hav, hcu⟩⟩
        · exact fig11_edge_block_fwd b1 a c e hau hcv hc0 ha.1 ha.2
        · exact fig11_edge_block_bwd b1 a c e hav hcu hc0 ha.1 ha.2
    have hy := hstay x y hpr ⟨hx1, hx2⟩
    have hne_val : b1.val ≠ b2.val := fun h => hne (Fin.ext h)
    omega
  have hrep1 : isPRep fig11Graph S0 T0 (1 : Fin 16) := by
    refine ⟨rfl, rfl, fun y hlt hy => ?_⟩
    have hy0 : y.val = 0 := by change y.val < 1 at hlt; omega
    exact hT0_ne y hy.not_T_right hy0
  have hrep6 : isPRep fig11Graph S0 T0 (6 : Fin 16) := by
    refine ⟨rfl, rfl, fun y hlt hy => ?_⟩
    have hlt6 : y.val < 6 := hlt
    by_cases hy0 : y.val = 0
    · exact hT0_ne y hy.not_T_right hy0
    · exact hno_cross (1 : Fin 3) (0 : Fin 3) (6 : Fin 16) y (by decide)
        (by decide) (by decide) (by change 1 ≤ y.val; omega) (by change y.val ≤ 5; omega) hy
  have hrep11 : isPRep fig11Graph S0 T0 (11 : Fin 16) := by
    refine ⟨rfl, rfl, fun y hlt hy => ?_⟩
    have hlt11 : y.val < 11 := hlt
    by_cases hy0 : y.val = 0
    · exact hT0_ne y hy.not_T_right hy0
    · by_cases hy5 : y.val ≤ 5
      · exact hno_cross (2 : Fin 3) (0 : Fin 3) (11 : Fin 16) y (by decide)
          (by decide) (by decide) (by change 1 ≤ y.val; omega) (by change y.val ≤ 5; omega) hy
      · exact hno_cross (2 : Fin 3) (1 : Fin 3) (11 : Fin 16) y (by decide)
          (by decide) (by decide) (by change 6 ≤ y.val; omega) (by change y.val ≤ 10; omega) hy
  have hect_block : ∀ (b : Fin 3),
      eCT fig11Graph S0 T0 ⟨1 + 5 * b.val, by omega⟩ = 1 := by
    intro b
    unfold eCT
    have hsingle : countFin (fun e : Fin 24 =>
        decide ((PReachable fig11Graph S0 T0 ⟨1 + 5 * b.val, by omega⟩ (fig11Graph.u e) ∧ T0 (fig11Graph.v e) = true) ∨
                (PReachable fig11Graph S0 T0 ⟨1 + 5 * b.val, by omega⟩ (fig11Graph.v e) ∧ T0 (fig11Graph.u e) = true))) =
        countFin (fun e : Fin 24 => decide (e.val = b.val)) := by
      rw [countFin_eq_sumFin, countFin_eq_sumFin]; apply sumFin_eq; intro e
      have hiff : ((PReachable fig11Graph S0 T0 ⟨1 + 5 * b.val, by omega⟩ (fig11Graph.u e) ∧ T0 (fig11Graph.v e) = true) ∨
                   (PReachable fig11Graph S0 T0 ⟨1 + 5 * b.val, by omega⟩ (fig11Graph.v e) ∧ T0 (fig11Graph.u e) = true)) ↔
                  e.val = b.val := by
        constructor
        · rintro (⟨_, hTv⟩ | ⟨hpr, hTu⟩)
          · exfalso; have hno : ∀ e : Fin 24, T0 (fig11Graph.v e) = false := by decide
            rw [hno e] at hTv; cases hTv
          · have he3 : e.val < 3 ∧ (fig11Graph.v e).val = 1 + 5 * e.val := by
              have : ∀ e : Fin 24, T0 (fig11Graph.u e) = true → e.val < 3 ∧ (fig11Graph.v e).val = 1 + 5 * e.val := by decide
              exact this e hTu
            by_cases heq : e.val = b.val
            · exact heq
            · exfalso
              exact hno_cross b ⟨e.val, he3.1⟩ ⟨1 + 5 * b.val, by omega⟩ (fig11Graph.v e)
                (fun h => heq (congrArg Fin.val h).symm)
                (by dsimp only; omega) (by dsimp only; omega)
                (by dsimp only; omega) (by dsimp only; omega) hpr
        · intro heq
          right
          have ⟨hv_eq, hu_eq⟩ := fig11_bridge_ends b e heq
          have hveq : fig11Graph.v e = ⟨1 + 5 * b.val, by omega⟩ := Fin.ext hv_eq
          rw [hveq]
          exact ⟨PReachable.refl rfl (by simp [T0]), decide_eq_true hu_eq⟩
      have hb' : decide ((PReachable fig11Graph S0 T0 ⟨1 + 5 * b.val, by omega⟩ (fig11Graph.u e) ∧ T0 (fig11Graph.v e) = true) ∨
                         (PReachable fig11Graph S0 T0 ⟨1 + 5 * b.val, by omega⟩ (fig11Graph.v e) ∧ T0 (fig11Graph.u e) = true)) =
                 decide (e.val = b.val) :=
        Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; exact hiff)
      rw [hb']
    rw [hsingle]
    have h1 : ∀ (b : Fin 3), countFin (fun e : Fin 24 => decide (e.val = b.val)) = 1 := by decide
    exact h1 b
  -- Part 1: No proper even factor (via `S = S0, T = T0`, where `2|T| + qOddCut ≥ 2 + 3 = 5 > 3`)
  have hno_even : ¬ (∃ H : Fin 24 → Bool, IsProperEvenFactor fig11Graph H) := by
    intro hex
    have hcond := ((czap_problem_5_1_iff fig11Graph).mp hex).2
    have hineq := hcond S0 T0 (fun v ⟨hS, _⟩ => by cases hS)
    have hT2 : sumFin (fun v : Fin 16 => if T0 v then 2 else 0) = 2 := by decide
    have hSf : sumFin (fun v : Fin 16 => if S0 v then 2 * ((fig11Graph.degG v - 1) / 2) else 0) = 0 := by decide
    have hTdeg : sumFin (fun v : Fin 16 => if T0 v then degGS fig11Graph S0 v else 0) = 3 := by decide
    have hq3 : 3 ≤ qOddCut fig11Graph S0 T0 := by
      unfold qOddCut
      have hsub : countFin (fun r : Fin 16 => decide (r.val = 1 ∨ r.val = 6 ∨ r.val = 11)) ≤
          countFin (fun r : Fin 16 => decide (isPRep fig11Graph S0 T0 r ∧ eCT fig11Graph S0 T0 r % 2 = 1)) := by
        apply countFin_le_of_imp; intro r hr
        rcases of_decide_eq_true hr with h1 | h6 | h11
        · have heq : r = (1 : Fin 16) := Fin.ext h1; rw [heq]
          exact decide_eq_true ⟨hrep1, by have h := hect_block (0 : Fin 3); change eCT fig11Graph S0 T0 (1 : Fin 16) = 1 at h; omega⟩
        · have heq : r = (6 : Fin 16) := Fin.ext h6; rw [heq]
          exact decide_eq_true ⟨hrep6, by have h := hect_block (1 : Fin 3); change eCT fig11Graph S0 T0 (6 : Fin 16) = 1 at h; omega⟩
        · have heq : r = (11 : Fin 16) := Fin.ext h11; rw [heq]
          exact decide_eq_true ⟨hrep11, by have h := hect_block (2 : Fin 3); change eCT fig11Graph S0 T0 (11 : Fin 16) = 1 at h; omega⟩
      have h3 : countFin (fun r : Fin 16 => decide (r.val = 1 ∨ r.val = 6 ∨ r.val = 11)) = 3 := by decide
      omega
    omega
  -- Part 2: No proper odd factor (via `S = T0, T = S0`, where `0 + qOddOrderCut ≥ 3 > 1 + 0`)
  have hno_odd : ¬ (∃ H : Fin 24 → Bool, IsProperOddFactor fig11Graph H) := by
    intro hex
    have hcond := ((czap_problem_5_2_iff fig11Graph).mp hex).2
    have hineq := hcond T0 S0 (fun v ⟨_, hT⟩ => by cases hT)
    have hT1 : sumFin (fun v : Fin 16 => if S0 v then 1 else 0) = 0 := by decide
    have hSf : sumFin (fun v : Fin 16 => if T0 v then 2 * (fig11Graph.degG v / 2) - 1 else 0) = 1 := by decide
    have hTdeg : sumFin (fun v : Fin 16 => if S0 v then degGS fig11Graph T0 v else 0) = 0 := by decide
    have hpr_swap : ∀ a b, PReachable fig11Graph T0 S0 a b ↔ PReachable fig11Graph S0 T0 a b := by
      intro a b; constructor
      · intro h; induction h with
        | refl h1 h2 => exact PReachable.refl h2 h1
        | step h1 h2 hinc _ ih => exact PReachable.step h2 h1 hinc ih
      · intro h; induction h with
        | refl h1 h2 => exact PReachable.refl h2 h1
        | step h1 h2 hinc _ ih => exact PReachable.step h2 h1 hinc ih
    have hrep_swap : ∀ r, isPRep fig11Graph S0 T0 r → isPRep fig11Graph T0 S0 r := by
      intro r ⟨h1, h2, h3⟩; exact ⟨h2, h1, fun y hlt hr => h3 y hlt ((hpr_swap r y).mp hr)⟩
    have hect0 : ∀ r, eCT fig11Graph T0 S0 r = 0 := by
      intro r; unfold eCT; rw [countFin_eq_sumFin]; apply sumFin_zero_of; intro e
      have hno : ¬ ((PReachable fig11Graph T0 S0 r (fig11Graph.u e) ∧ S0 (fig11Graph.v e) = true) ∨
                    (PReachable fig11Graph T0 S0 r (fig11Graph.v e) ∧ S0 (fig11Graph.u e) = true)) := by
        rintro (⟨_, h⟩ | ⟨_, h⟩) <;> cases h
      rw [decide_eq_false hno]; rfl
    have hsize5 : ∀ (b : Fin 3),
        pCompSize fig11Graph T0 S0 ⟨1 + 5 * b.val, by omega⟩ = 5 := by
      intro b
      unfold pCompSize
      have ⟨hu3, hv3, hu4, hv4, hu6, hv6, hu7, hv7⟩ := fig11_block_edges b
      have hstep : ∀ (x y : Fin 16) (e : Fin 24),
          T0 x = false → T0 y = false →
          fig11Graph.u e = x → fig11Graph.v e = y → PReachable fig11Graph S0 T0 x y :=
        fun x y e h2 h4 hu hv => PReachable.step rfl h2 ⟨e, Or.inl ⟨hu, hv⟩⟩ (PReachable.refl rfl h4)
      have h0 : PReachable fig11Graph S0 T0 ⟨1 + 5 * b.val, by omega⟩ ⟨1 + 5 * b.val, by omega⟩ :=
        PReachable.refl rfl (by simp [T0])
      have h01 : PReachable fig11Graph S0 T0 ⟨1 + 5 * b.val, by omega⟩ ⟨2 + 5 * b.val, by omega⟩ :=
        hstep _ _ ⟨3 + 7 * b.val, by omega⟩ (by simp [T0]) (by simp [T0]) (Fin.ext hu3) (Fin.ext hv3)
      have h02 : PReachable fig11Graph S0 T0 ⟨1 + 5 * b.val, by omega⟩ ⟨3 + 5 * b.val, by omega⟩ :=
        hstep _ _ ⟨4 + 7 * b.val, by omega⟩ (by simp [T0]) (by simp [T0]) (Fin.ext hu4) (Fin.ext hv4)
      have h13 : PReachable fig11Graph S0 T0 ⟨2 + 5 * b.val, by omega⟩ ⟨4 + 5 * b.val, by omega⟩ :=
        hstep _ _ ⟨6 + 7 * b.val, by omega⟩ (by simp [T0]) (by simp [T0]) (Fin.ext hu6) (Fin.ext hv6)
      have h24 : PReachable fig11Graph S0 T0 ⟨3 + 5 * b.val, by omega⟩ ⟨5 + 5 * b.val, by omega⟩ :=
        hstep _ _ ⟨7 + 7 * b.val, by omega⟩ (by simp [T0]) (by simp [T0]) (Fin.ext hu7) (Fin.ext hv7)
      have hcnt : countFin (fun w : Fin 16 => decide (PReachable fig11Graph T0 S0 ⟨1 + 5 * b.val, by omega⟩ w)) =
          countFin (fun w : Fin 16 => decide (1 + 5 * b.val ≤ w.val ∧ w.val ≤ 5 + 5 * b.val)) := by
        rw [countFin_eq_sumFin, countFin_eq_sumFin]; apply sumFin_eq; intro w
        have hiff : PReachable fig11Graph T0 S0 ⟨1 + 5 * b.val, by omega⟩ w ↔
            (1 + 5 * b.val ≤ w.val ∧ w.val ≤ 5 + 5 * b.val) := by
          rw [hpr_swap]; constructor
          · intro hpr
            by_cases hw0 : w.val = 0
            · exact absurd hw0 (hT0_ne w hpr.not_T_right)
            · apply Classical.byContradiction; intro hnot
              let bw : Fin 3 := ⟨(w.val - 1) / 5, by omega⟩
              have hne : b ≠ bw := fun h => hnot (by have hv := congrArg Fin.val h; dsimp only [bw] at hv; omega)
              exact hno_cross b bw ⟨1 + 5 * b.val, by omega⟩ w hne
                (by dsimp only; omega) (by dsimp only; omega)
                (by dsimp only [bw]; omega) (by dsimp only [bw]; omega) hpr
          · rintro ⟨h1, h2⟩
            have hcases : w.val = 1 + 5 * b.val ∨ w.val = 2 + 5 * b.val ∨ w.val = 3 + 5 * b.val ∨
                          w.val = 4 + 5 * b.val ∨ w.val = 5 + 5 * b.val := by omega
            rcases hcases with hw | hw | hw | hw | hw
            · have heq : w = ⟨1 + 5 * b.val, by omega⟩ := Fin.ext hw; rw [heq]; exact h0
            · have heq : w = ⟨2 + 5 * b.val, by omega⟩ := Fin.ext hw; rw [heq]; exact h01
            · have heq : w = ⟨3 + 5 * b.val, by omega⟩ := Fin.ext hw; rw [heq]; exact h02
            · have heq : w = ⟨4 + 5 * b.val, by omega⟩ := Fin.ext hw; rw [heq]; exact h01.trans h13
            · have heq : w = ⟨5 + 5 * b.val, by omega⟩ := Fin.ext hw; rw [heq]; exact h02.trans h24
        have hb' : decide (PReachable fig11Graph T0 S0 ⟨1 + 5 * b.val, by omega⟩ w) =
            decide (1 + 5 * b.val ≤ w.val ∧ w.val ≤ 5 + 5 * b.val) :=
          Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; exact hiff)
        rw [hb']
      rw [hcnt]
      have h5 : ∀ (b : Fin 3), countFin (fun w : Fin 16 => decide (1 + 5 * b.val ≤ w.val ∧ w.val ≤ 5 + 5 * b.val)) = 5 := by
        decide
      exact h5 b
    have hq3 : 3 ≤ qOddOrderCut fig11Graph T0 S0 := by
      unfold qOddOrderCut
      have hsub : countFin (fun r : Fin 16 => decide (r.val = 1 ∨ r.val = 6 ∨ r.val = 11)) ≤
          countFin (fun r : Fin 16 => decide (isPRep fig11Graph T0 S0 r ∧ (pCompSize fig11Graph T0 S0 r + eCT fig11Graph T0 S0 r) % 2 = 1)) := by
        apply countFin_le_of_imp; intro r hr
        rcases of_decide_eq_true hr with h1 | h6 | h11
        · have heq : r = (1 : Fin 16) := Fin.ext h1; rw [heq]
          exact decide_eq_true ⟨hrep_swap _ hrep1, by have h := hsize5 (0 : Fin 3); change pCompSize fig11Graph T0 S0 (1 : Fin 16) = 5 at h; have := hect0 (1 : Fin 16); omega⟩
        · have heq : r = (6 : Fin 16) := Fin.ext h6; rw [heq]
          exact decide_eq_true ⟨hrep_swap _ hrep6, by have h := hsize5 (1 : Fin 3); change pCompSize fig11Graph T0 S0 (6 : Fin 16) = 5 at h; have := hect0 (6 : Fin 16); omega⟩
        · have heq : r = (11 : Fin 16) := Fin.ext h11; rw [heq]
          exact decide_eq_true ⟨hrep_swap _ hrep11, by have h := hsize5 (2 : Fin 3); change pCompSize fig11Graph T0 S0 (11 : Fin 16) = 5 at h; have := hect0 (11 : Fin 16); omega⟩
      have h3 : countFin (fun r : Fin 16 => decide (r.val = 1 ∨ r.val = 6 ∨ r.val = 11)) = 3 := by decide
      omega
    omega
  exact ⟨hdeg, hno_even, hno_odd⟩

def twoLoopGraph : Pseudograph 1 2 where
  u _ := ⟨0, by omega⟩
  v _ := ⟨0, by omega⟩

theorem twoLoop_even_yes_odd_no :
    (∃ H : Fin 2 → Bool, IsProperEvenFactor twoLoopGraph H) ∧
    ¬ (∃ H : Fin 2 → Bool, IsProperOddFactor twoLoopGraph H) := by
  constructor
  · refine ⟨fun e => decide (e.val = 0), ⟨fun v => ?_, fun v => ?_⟩⟩
    · have hv : v = (0 : Fin 1) := Fin.ext (by omega); rw [hv]; decide
    · have hv : v = (0 : Fin 1) := Fin.ext (by omega); rw [hv]; decide
  · rintro ⟨H, hH⟩
    have hodd := hH.1 (0 : Fin 1)
    have heven : twoLoopGraph.degH H (0 : Fin 1) % 2 = 0 := by
      unfold Pseudograph.degH Pseudograph.edgeContrib
      apply sumFin_mod2_of_even
      intro e; cases H e <;> simp [twoLoopGraph]
    omega
end Pseudograph
