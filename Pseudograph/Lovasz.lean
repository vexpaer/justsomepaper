module
/-
  Pseudograph/Lovasz.lean

  Complete proof of Lovász's Parity (g, f)-Factor Theorem for arbitrary finite
  pseudographs (allowing loops and parallel edges) via reduction to Tutte's
  1-Factor Theorem (`Pseudograph.Tutte`) and barrier normalization
  (`Pseudograph.LovaszNecessity`). Pure Lean 4.36.0 (zero Mathlib).
-/

public import Pseudograph.LovaszNecessity

@[expose] public section

open Classical

namespace Pseudograph

/-! ## Prefix Offsets and Vertex Encoding for the Gadget Graph `G*` -/

/-- Prefix sum of `f` over vertices `0, 1, ..., k - 1`. -/
def prefSum {V : Nat} (f : Fin V → Nat) (k : Nat) : Nat :=
  (((List.finRange V).take k).map f).sum

theorem prefSum_zero {V : Nat} (f : Fin V → Nat) : prefSum f 0 = 0 := by
  simp [prefSum]

theorem prefSum_full {V : Nat} (f : Fin V → Nat) : prefSum f V = sumFin f := by
  simp [prefSum, sumFin, List.take_of_length_le (Nat.le_of_eq List.length_finRange)]

theorem prefSum_succ {V : Nat} (f : Fin V → Nat) (v : Fin V) :
    prefSum f (v.val + 1) = prefSum f v.val + f v := by
  unfold prefSum
  have hlen : v.val < (List.finRange V).length := by rw [List.length_finRange]; exact v.isLt
  have htake : (List.finRange V).take (v.val + 1) = (List.finRange V).take v.val ++ [(List.finRange V)[v.val]] :=
    List.take_succ_eq_append_getElem hlen
  have hget : (List.finRange V)[v.val] = v := by simp
  rw [htake, hget, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]

theorem prefSum_mono {V : Nat} (f : Fin V → Nat) {a b : Nat} (h : a ≤ b) (hb : b ≤ V) :
    prefSum f a ≤ prefSum f b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; exact Nat.le_refl _
  | succ b ih =>
    by_cases hab : a ≤ b
    · have h1 := ih hab (by omega)
      have h2 := prefSum_succ f ⟨b, by omega⟩
      dsimp only at h2; omega
    · have ha : a = b + 1 := by omega
      subst ha; exact Nat.le_refl _

/-- Total vertex count of the simple-graph gadget `G*`: `2 * E + ∑_v f(v)`. -/
def gadN {V : Nat} (E : Nat) (f : Fin V → Nat) : Nat :=
  2 * E + sumFin f

/-- Half-edge vertex `(e, side)` in `G*`. -/
def halfVert {V E : Nat} (f : Fin V → Nat) (e : Fin E) (side : Bool) : Fin (gadN E f) :=
  ⟨2 * e.val + (if side then 1 else 0), by
    unfold gadN; cases side <;> (simp; try omega)⟩

/-- Gadget vertex `(v, j)` (`j < f v`) in `K(v) = A(v) ⊔ B(v)` inside `G*`. -/
def gadVert {V E : Nat} (f : Fin V → Nat) (v : Fin V) (j : Nat) (hj : j < f v) : Fin (gadN E f) :=
  ⟨2 * E + prefSum f v.val + j, by
    have h1 := prefSum_succ f v
    have h2 := prefSum_mono f (show v.val + 1 ≤ V from v.isLt) (Nat.le_refl V)
    rw [prefSum_full] at h2
    unfold gadN; omega⟩

/-- Endpoint of half-edge `(e, side)` in `G`. -/
def halfEnd {V E : Nat} (G : Pseudograph V E) (e : Fin E) (side : Bool) : Fin V :=
  if side then G.v e else G.u e

theorem halfVert_inj {V E : Nat} {f : Fin V → Nat} {e1 e2 : Fin E} {s1 s2 : Bool}
    (h : halfVert f e1 s1 = halfVert f e2 s2) : e1 = e2 ∧ s1 = s2 := by
  have hv := congrArg Fin.val h
  simp only [halfVert] at hv
  cases s1 <;> cases s2 <;> simp at hv
  · exact ⟨Fin.ext (by omega), rfl⟩
  · omega
  · omega
  · exact ⟨Fin.ext (by omega), rfl⟩

theorem gadVert_inj {V E : Nat} {f : Fin V → Nat} {v1 v2 : Fin V} {j1 j2 : Nat}
    {hj1 : j1 < f v1} {hj2 : j2 < f v2}
    (h : @gadVert V E f v1 j1 hj1 = @gadVert V E f v2 j2 hj2) : v1 = v2 ∧ j1 = j2 := by
  have hv := congrArg Fin.val h
  simp only [gadVert] at hv
  by_cases hlt : v1.val < v2.val
  · have h1 := prefSum_succ f v1
    have h2 := prefSum_mono f (show v1.val + 1 ≤ v2.val from hlt) (Nat.le_of_lt v2.isLt)
    omega
  · by_cases hgt : v2.val < v1.val
    · have h1 := prefSum_succ f v2
      have h2 := prefSum_mono f (show v2.val + 1 ≤ v1.val from hgt) (Nat.le_of_lt v1.isLt)
      omega
    · have hveq : v1 = v2 := Fin.ext (by omega)
      subst hveq
      exact ⟨rfl, by omega⟩

theorem halfVert_ne_gadVert {V E : Nat} {f : Fin V → Nat} (e : Fin E) (s : Bool)
    (v : Fin V) (j : Nat) (hj : j < f v) :
    halfVert f e s ≠ gadVert f v j hj := by
  intro h
  have hv := congrArg Fin.val h
  simp only [halfVert, gadVert] at hv
  cases s <;> (simp at hv; omega)

/-- Every vertex of `Fin (gadN E f)` is uniquely either `halfVert e s` or `gadVert v j hj`. -/
theorem exists_decode {V E : Nat} (f : Fin V → Nat) (x : Fin (gadN E f)) :
    (∃ e : Fin E, ∃ s : Bool, x = halfVert f e s) ∨
    (∃ v : Fin V, ∃ j : Nat, ∃ hj : j < f v, x = gadVert f v j hj) := by
  by_cases hlt : x.val < 2 * E
  · left
    refine ⟨⟨x.val / 2, by omega⟩, decide (x.val % 2 = 1), Fin.ext ?_⟩
    simp only [halfVert]
    by_cases hmod : x.val % 2 = 1
    · simp [hmod]; omega
    · simp [hmod]; omega
  · right
    have hx_bound : x.val - 2 * E < prefSum f V := by
      have hxlt := x.isLt; unfold gadN at hxlt; rw [prefSum_full]; omega
    let k := x.val - 2 * E
    have hex_v : ∀ n : Nat, n ≤ V → k < prefSum f n →
        ∃ v : Fin V, v.val < n ∧ prefSum f v.val ≤ k ∧ k < prefSum f (v.val + 1) := by
      intro n
      induction n with
      | zero => intro _ hk0; rw [prefSum_zero] at hk0; omega
      | succ n ih =>
        intro hn hkn
        by_cases hlt' : k < prefSum f n
        · rcases ih (by omega) hlt' with ⟨v, hvn, h1, h2⟩
          exact ⟨v, by omega, h1, h2⟩
        · exact ⟨⟨n, by omega⟩, Nat.lt_succ_self n, by dsimp only; omega, by dsimp only; exact hkn⟩
    rcases hex_v V (Nat.le_refl V) hx_bound with ⟨v, _, h1, h2⟩
    have hsucc := prefSum_succ f v
    refine ⟨v, k - prefSum f v.val, by omega, Fin.ext ?_⟩
    simp only [gadVert]; omega

/-! ## Construction of the Simple-Graph Gadget `G*` -/

noncomputable def gadgetAdj {V E : Nat} (G : Pseudograph V E) (g f : Fin V → Nat)
    (x y : Fin (gadN E f)) : Bool :=
  decide (
    (∃ e : Fin E, ∃ s : Bool, x = halfVert f e s ∧ y = halfVert f e (!s)) ∨
    (∃ e : Fin E, ∃ s : Bool, ∃ v : Fin V, ∃ j : Nat, ∃ hj : j < f v,
      halfEnd G e s = v ∧
      ((x = halfVert f e s ∧ y = gadVert f v j hj) ∨
       (y = halfVert f e s ∧ x = gadVert f v j hj))) ∨
    (∃ v : Fin V, ∃ j1 j2 : Nat, ∃ hj1 : j1 < f v, ∃ hj2 : j2 < f v,
      j1 ≠ j2 ∧ g v ≤ j1 ∧ g v ≤ j2 ∧
      x = gadVert f v j1 hj1 ∧ y = gadVert f v j2 hj2))

noncomputable def gadgetGraph {V E : Nat} (G : Pseudograph V E) (g f : Fin V → Nat) :
    SimpleGraph (gadN E f) where
  adj := gadgetAdj G g f
  symm x y := by
    unfold gadgetAdj
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · rintro (⟨e, s, rfl, rfl⟩ | ⟨e, s, v, j, hj, hend, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ |
              ⟨v, j1, j2, hj1, hj2, hne, h1, h2, rfl, rfl⟩)
      · exact Or.inl ⟨e, !s, rfl, by cases s <;> rfl⟩
      · exact Or.inr (Or.inl ⟨e, s, v, j, hj, hend, Or.inr ⟨rfl, rfl⟩⟩)
      · exact Or.inr (Or.inl ⟨e, s, v, j, hj, hend, Or.inl ⟨rfl, rfl⟩⟩)
      · exact Or.inr (Or.inr ⟨v, j2, j1, hj2, hj1, hne.symm, h2, h1, rfl, rfl⟩)
    · rintro (⟨e, s, rfl, rfl⟩ | ⟨e, s, v, j, hj, hend, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ |
              ⟨v, j1, j2, hj1, hj2, hne, h1, h2, rfl, rfl⟩)
      · exact Or.inl ⟨e, !s, rfl, by cases s <;> rfl⟩
      · exact Or.inr (Or.inl ⟨e, s, v, j, hj, hend, Or.inr ⟨rfl, rfl⟩⟩)
      · exact Or.inr (Or.inl ⟨e, s, v, j, hj, hend, Or.inl ⟨rfl, rfl⟩⟩)
      · exact Or.inr (Or.inr ⟨v, j2, j1, hj2, hj1, hne.symm, h2, h1, rfl, rfl⟩)
  loopless x := by
    unfold gadgetAdj
    simp only [decide_eq_false_iff_not]
    rintro (⟨e, s, hx1, hx2⟩ | ⟨e, s, v, j, hj, _, (⟨hx1, hx2⟩ | ⟨hx1, hx2⟩)⟩ |
            ⟨v, j1, j2, hj1, hj2, hne, _, _, hx1, hx2⟩)
    · rw [hx1] at hx2
      have ⟨_, hs⟩ := halfVert_inj hx2
      cases s <;> cases hs
    · rw [hx1] at hx2; exact halfVert_ne_gadVert e s v j hj hx2
    · rw [hx1] at hx2; exact halfVert_ne_gadVert e s v j hj hx2
    · rw [hx1] at hx2; exact hne (gadVert_inj hx2).2

theorem gadgetAdj_half_partner {V E : Nat} (G : Pseudograph V E) (g f : Fin V → Nat)
    (e : Fin E) (s : Bool) :
    (gadgetGraph G g f).adj (halfVert f e s) (halfVert f e (!s)) = true := by
  simp only [gadgetGraph, gadgetAdj, decide_eq_true_eq]
  exact Or.inl ⟨e, s, rfl, rfl⟩

theorem gadgetAdj_half_gad {V E : Nat} (G : Pseudograph V E) (g f : Fin V → Nat)
    (e : Fin E) (s : Bool) (v : Fin V) (j : Nat) (hj : j < f v)
    (hend : halfEnd G e s = v) :
    (gadgetGraph G g f).adj (halfVert f e s) (gadVert f v j hj) = true := by
  simp only [gadgetGraph, gadgetAdj, decide_eq_true_eq]
  exact Or.inr (Or.inl ⟨e, s, v, j, hj, hend, Or.inl ⟨rfl, rfl⟩⟩)

theorem gadgetAdj_gad_gad {V E : Nat} (G : Pseudograph V E) (g f : Fin V → Nat)
    (v : Fin V) (j1 j2 : Nat) (hj1 : j1 < f v) (hj2 : j2 < f v)
    (hne : j1 ≠ j2) (h1 : g v ≤ j1) (h2 : g v ≤ j2) :
    (gadgetGraph G g f).adj (gadVert f v j1 hj1) (gadVert f v j2 hj2) = true := by
  simp only [gadgetGraph, gadgetAdj, decide_eq_true_eq]
  exact Or.inr (Or.inr ⟨v, j1, j2, hj1, hj2, hne, h1, h2, rfl, rfl⟩)

theorem gadgetAdj_half_cases {V E : Nat} {G : Pseudograph V E} {g f : Fin V → Nat}
    {e : Fin E} {s : Bool} {y : Fin (gadN E f)}
    (hadj : (gadgetGraph G g f).adj (halfVert f e s) y = true) :
    y = halfVert f e (!s) ∨
    ∃ j : Nat, ∃ hj : j < f (halfEnd G e s), y = gadVert f (halfEnd G e s) j hj := by
  simp only [gadgetGraph, gadgetAdj, decide_eq_true_eq] at hadj
  rcases hadj with ⟨e', s', h1, rfl⟩ | ⟨e', s', v, j, hj, hend, (⟨h1, rfl⟩ | ⟨_, h2⟩)⟩ |
                   ⟨v, j1, _, hj1, _, _, _, _, h1, _⟩
  · have ⟨he, hs⟩ := halfVert_inj h1; subst he; subst hs; exact Or.inl rfl
  · have ⟨he, hs⟩ := halfVert_inj h1; subst he; subst hs; subst hend
    exact Or.inr ⟨j, hj, rfl⟩
  · exact absurd h2 (halfVert_ne_gadVert e s v j hj)
  · exact absurd h1 (halfVert_ne_gadVert e s v j1 hj1)

theorem gadgetAdj_gad_cases {V E : Nat} {G : Pseudograph V E} {g f : Fin V → Nat}
    {v : Fin V} {j : Nat} {hj : j < f v} {y : Fin (gadN E f)}
    (hadj : (gadgetGraph G g f).adj (gadVert f v j hj) y = true) :
    (∃ e : Fin E, ∃ s : Bool, halfEnd G e s = v ∧ y = halfVert f e s) ∨
    (g v ≤ j ∧ ∃ j2 : Nat, ∃ hj2 : j2 < f v, j ≠ j2 ∧ g v ≤ j2 ∧ y = gadVert f v j2 hj2) := by
  simp only [gadgetGraph, gadgetAdj, decide_eq_true_eq] at hadj
  rcases hadj with ⟨e, s, h1, _⟩ | ⟨e, s, v', j', hj', hend, (⟨h1, _⟩ | ⟨rfl, h2⟩)⟩ |
                   ⟨v', j1, j2, hj1, hj2, hne, h1, h2, hg1, rfl⟩
  · exact absurd h1.symm (halfVert_ne_gadVert e s v j hj)
  · exact absurd h1.symm (halfVert_ne_gadVert e s v j hj)
  · have ⟨hv, _⟩ := gadVert_inj h2; subst hv
    exact Or.inl ⟨e, s, hend, rfl⟩
  · have ⟨hv, hj_eq⟩ := gadVert_inj hg1; subst hv; subst hj_eq
    exact Or.inr ⟨h1, j2, hj2, hne, h2, rfl⟩

/-! ## Reusable Counting Helpers -/

theorem sumFin_zero_of {N : Nat} (f : Fin N → Nat) (h : ∀ i, f i = 0) : sumFin f = 0 := by
  have h1 : sumFin f = sumFin (fun _ : Fin N => 0) := sumFin_eq f (fun _ => 0) h
  rw [h1]; unfold sumFin
  have hmap : ∀ l : List (Fin N), (l.map (fun _ => 0)).sum = 0 := by
    intro l; induction l with
    | nil => rfl
    | cons _ t ih => simp [ih]
  exact hmap _

theorem sumFin_single_val {N : Nat} (a : Fin N) (c : Nat) :
    sumFin (fun i : Fin N => if a = i then c else 0) = c := by
  unfold sumFin
  have hmem : a ∈ List.finRange N := List.mem_finRange a
  have hnd : (List.finRange N).Nodup := List.nodup_finRange N
  have haux : ∀ l : List (Fin N), l.Nodup → (l.map (fun i => if a = i then c else 0)).sum = if a ∈ l then c else 0 := by
    intro l; induction l with
    | nil => intro _; simp
    | cons x xs ih =>
      intro hnd'
      have ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hnd'
      simp only [List.map_cons, List.sum_cons, ih hxs_nd]
      by_cases hax : a = x
      · subst hax; simp [hx_not]
      · have hmem_cons : (a ∈ x :: xs) ↔ (a ∈ xs) := by simp [hax]
        simp [hax, hmem_cons]
  rw [haux _ hnd, ite_eq_left hmem]

theorem countFin_const_true (N : Nat) : countFin (fun _ : Fin N => true) = N := by
  rw [countFin_eq_sumFin]
  have h1 : sumFin (fun _ : Fin N => if true = true then 1 else 0) = sumFin (fun _ : Fin N => 1) := by
    apply sumFin_eq; intro _; rfl
  rw [h1]; unfold sumFin
  have hmap : ∀ l : List (Fin N), (l.map (fun _ => 1)).sum = l.length := by
    intro l; induction l with
    | nil => rfl
    | cons _ t ih => simp [ih]; omega
  rw [hmap, List.length_finRange]

theorem countFin_eq_of_bij4 {M N : Nat} (p : Fin M → Bool) (q : Fin N → Bool)
    (f : Fin M → Fin N) (g : Fin N → Fin M)
    (hf : ∀ a, p a = true → q (f a) = true)
    (hg : ∀ b, q b = true → p (g b) = true)
    (hgf : ∀ a, p a = true → g (f a) = a)
    (hfg : ∀ b, q b = true → f (g b) = b) :
    countFin p = countFin q :=
  countFin_eq_of_bij p q f g (fun a ha => ⟨hf a ha, hgf a ha⟩) (fun b hb => ⟨hg b hb, hfg b hb⟩)

/-- A set admitting a fixed-point-free involution has even cardinality. -/
theorem countFin_mod2_of_fpf_inv {N : Nat} (p : Fin N → Bool) (m : Fin N → Fin N)
    (hinv : ∀ x, p x = true → m (m x) = x)
    (hne : ∀ x, p x = true → m x ≠ x)
    (hpres : ∀ x, p x = true → p (m x) = true) :
    countFin p % 2 = 0 := by
  let pLo : Fin N → Bool := fun x => decide (p x = true ∧ x.val < (m x).val)
  let pHi : Fin N → Bool := fun x => decide (p x = true ∧ (m x).val < x.val)
  have hsp : countFin p = countFin pLo + countFin pHi := by
    rw [countFin_eq_sumFin, countFin_eq_sumFin, countFin_eq_sumFin, ← sumFin_add]
    apply sumFin_eq; intro x
    cases hpx : p x
    · simp [pLo, pHi, hpx]
    · have hne_x : x.val ≠ (m x).val := fun h => hne x hpx (Fin.ext h.symm)
      by_cases hlt : x.val < (m x).val
      · have hgt : ¬ (m x).val < x.val := by omega
        simp [pLo, pHi, hpx, hlt, hgt]
      · have hgt : (m x).val < x.val := by omega
        simp [pLo, pHi, hpx, hlt, hgt]
  have hbij : countFin pLo = countFin pHi := by
    apply countFin_eq_of_bij4 pLo pHi m m
    · intro x hx
      have ⟨hpx, hlt⟩ := of_decide_eq_true hx
      exact decide_eq_true ⟨hpres x hpx, by rw [hinv x hpx]; exact hlt⟩
    · intro x hx
      have ⟨hpx, hgt⟩ := of_decide_eq_true hx
      exact decide_eq_true ⟨hpres x hpx, by rw [hinv x hpx]; exact hgt⟩
    · intro x hx; exact hinv x (of_decide_eq_true hx).1
    · intro x hx; exact hinv x (of_decide_eq_true hx).1
  omega

/-- Counting gadget vertices `{gadVert f v j hj | lo ≤ j < hi}` equals `hi - lo`. -/
theorem countFin_gad_range {V E : Nat} (f : Fin V → Nat) (v : Fin V) (lo hi : Nat)
    (hlo : lo ≤ hi) (hhi : hi ≤ f v) :
    countFin (fun x : Fin (gadN E f) =>
      decide (∃ j, ∃ hj : j < f v, lo ≤ j ∧ j < hi ∧ x = gadVert f v j hj)) = hi - lo := by
  by_cases hd : hi - lo = 0
  · rw [hd, countFin_eq_sumFin]; apply sumFin_zero_of; intro x
    have h0 : ¬ ∃ j, ∃ hj : j < f v, lo ≤ j ∧ j < hi ∧ x = gadVert f v j hj := by
      rintro ⟨j, _, h1, h2, _⟩; omega
    simp only [decide_eq_false h0]; rfl
  · have hpos : 0 < hi - lo := Nat.pos_of_ne_zero hd
    rw [← countFin_const_true (hi - lo)]
    apply countFin_eq_of_bij4 _ (fun _ : Fin (hi - lo) => true)
      (fun x => if h : 2 * E + prefSum f v.val + lo ≤ x.val ∧ x.val < 2 * E + prefSum f v.val + hi
        then ⟨x.val - (2 * E + prefSum f v.val + lo), by omega⟩ else ⟨0, hpos⟩)
      (fun k => gadVert f v (lo + k.val) (by omega))
    · intro _ _; rfl
    · intro k _; exact decide_eq_true ⟨lo + k.val, by omega, by omega, by omega, rfl⟩
    · intro x hx
      rcases of_decide_eq_true hx with ⟨j, hj, h1, h2, rfl⟩
      have hb : 2 * E + prefSum f v.val + lo ≤ (@gadVert V E f v j hj).val ∧
          (@gadVert V E f v j hj).val < 2 * E + prefSum f v.val + hi := by simp only [gadVert]; omega
      simp only [dite_eq_left hb]
      apply Fin.ext; simp only [gadVert]; omega
    · intro k _
      have hb : 2 * E + prefSum f v.val + lo ≤ (@gadVert V E f v (lo + k.val) (by omega)).val ∧
          (@gadVert V E f v (lo + k.val) (by omega)).val < 2 * E + prefSum f v.val + hi := by
        simp only [gadVert]; omega
      simp only [dite_eq_left hb]
      apply Fin.ext; simp only [gadVert]; omega

/-- Counting half-edge vertices `{halfVert f e side | P e}` equals `∑_e [P e]`. -/
theorem countFin_half_side {V E : Nat} (f : Fin V → Nat) (side : Bool) (P : Fin E → Prop)
    [∀ e, Decidable (P e)]
    (q : Fin (gadN E f) → Bool) (hq : ∀ x, q x = true ↔ ∃ e : Fin E, P e ∧ x = halfVert f e side) :
    countFin q = sumFin (fun e : Fin E => if P e then 1 else 0) := by
  have hq_eq : countFin q = countFin (fun x : Fin (gadN E f) => decide (∃ e : Fin E, P e ∧ x = halfVert f e side)) := by
    rw [countFin_eq_sumFin, countFin_eq_sumFin]; apply sumFin_eq; intro x
    have hb : q x = decide (∃ e : Fin E, P e ∧ x = halfVert f e side) :=
      Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq]; exact hq x)
    rw [hb]
  rw [hq_eq]
  by_cases hE : E = 0
  · subst hE
    have hr : sumFin (fun e : Fin 0 => if P e then 1 else 0) = 0 :=
      sumFin_zero_of _ (fun e => Fin.elim0 e)
    have hl : countFin (fun x : Fin (gadN 0 f) => decide (∃ e : Fin 0, P e ∧ x = halfVert f e side)) = 0 := by
      rw [countFin_eq_sumFin]; apply sumFin_zero_of; intro x
      have : ¬ ∃ e : Fin 0, P e ∧ x = halfVert f e side := by rintro ⟨e, _⟩; exact Fin.elim0 e
      simp [this]
    omega
  · have hpos : 0 < E := Nat.pos_of_ne_zero hE
    have hsum : sumFin (fun e : Fin E => if P e then 1 else 0) =
        countFin (fun e : Fin E => decide (P e)) := by
      rw [countFin_eq_sumFin]; apply sumFin_eq; intro e
      by_cases h : P e <;> simp [h]
    rw [hsum]
    apply countFin_eq_of_bij4 _ _
      (fun x => if h : x.val < 2 * E then ⟨x.val / 2, by omega⟩ else ⟨0, hpos⟩)
      (fun e => halfVert f e side)
    · intro x hx
      rcases of_decide_eq_true hx with ⟨e, hP, rfl⟩
      have hlt : (halfVert f e side).val < 2 * E := by simp only [halfVert]; cases side <;> (simp; try omega)
      have hdiv : (⟨(halfVert f e side).val / 2, by omega⟩ : Fin E) = e := by
        apply Fin.ext; simp only [halfVert]; cases side <;> (simp; try omega)
      simp only [dite_eq_left hlt, hdiv]; exact decide_eq_true hP
    · intro e he; exact decide_eq_true ⟨e, of_decide_eq_true he, rfl⟩
    · intro x hx
      rcases of_decide_eq_true hx with ⟨e, _, rfl⟩
      have hlt : (halfVert f e side).val < 2 * E := by simp only [halfVert]; cases side <;> (simp; try omega)
      have hdiv : (⟨(halfVert f e side).val / 2, by omega⟩ : Fin E) = e := by
        apply Fin.ext; simp only [halfVert]; cases side <;> (simp; try omega)
      simp only [dite_eq_left hlt, hdiv]
    · intro e _
      have hlt : (halfVert f e side).val < 2 * E := by simp only [halfVert]; cases side <;> (simp; try omega)
      simp only [dite_eq_left hlt]; apply Fin.ext; simp only [halfVert]; cases side <;> (simp; try omega)

/-- Existence of a maximizer of a bounded `Nat`-valued function on a nonempty predicate. -/
theorem exists_max_nat {α : Type} (P : α → Prop) (val : α → Nat) (M : Nat)
    (hne : ∃ a, P a) (hbnd : ∀ a, P a → val a ≤ M) :
    ∃ a, P a ∧ ∀ b, P b → val b ≤ val a := by
  induction M with
  | zero =>
    rcases hne with ⟨a, ha⟩
    exact ⟨a, ha, fun b hb => by have := hbnd b hb; omega⟩
  | succ M ih =>
    by_cases hex : ∃ a, P a ∧ val a = M + 1
    · rcases hex with ⟨a, ha, hval⟩
      exact ⟨a, ha, fun b hb => by have := hbnd b hb; omega⟩
    · apply ih; intro b hb
      have hle := hbnd b hb
      have hne' : val b ≠ M + 1 := fun h => hex ⟨b, hb, h⟩
      omega

/-- Existence of a minimizer of a `Nat`-valued function on a nonempty predicate. -/
theorem exists_min_nat {α : Type} (P : α → Prop) (val : α → Nat)
    (hne : ∃ a, P a) :
    ∃ a, P a ∧ ∀ b, P b → val a ≤ val b := by
  suffices h : ∀ k : Nat, (∃ a, P a ∧ val a ≤ k) → ∃ a, P a ∧ ∀ b, P b → val a ≤ val b by
    rcases hne with ⟨a0, ha0⟩
    exact h (val a0) ⟨a0, ha0, Nat.le_refl _⟩
  intro k
  induction k with
  | zero =>
    rintro ⟨a, ha, h0⟩
    exact ⟨a, ha, fun _ _ => by omega⟩
  | succ k ih =>
    rintro ⟨a, ha, hle⟩
    by_cases hex : ∃ b, P b ∧ val b ≤ k
    · exact ih hex
    · refine ⟨a, ha, fun b hb => ?_⟩
      apply Classical.byContradiction; intro hlt
      exact hex ⟨b, hb, by omega⟩

/-! ## Extracting a Parity `(g, f)`-Factor from a 1-Factor of `G*` -/

theorem hasOneFactor_gadget_implies_hasParityFactor {V E : Nat}
    (G : Pseudograph V E) (g f : Fin V → Nat)
    (hgf : ∀ v, g v ≤ f v ∧ g v % 2 = f v % 2)
    (h1f : HasOneFactor (gadgetGraph G g f)) :
    ∃ H : Fin E → Bool, IsParityFactor G g f H := by
  rcases h1f with ⟨m, hm⟩
  let H : Fin E → Bool := fun e => decide (m (halfVert f e false) ≠ halfVert f e true)
  refine ⟨H, fun v => ?_⟩
  have hhalf_match : ∀ e s, H e = true ↔
      ∃ j : Nat, ∃ hj : j < f (halfEnd G e s), m (halfVert f e s) = gadVert f (halfEnd G e s) j hj := by
    intro e s
    have hcases := gadgetAdj_half_cases (hm (halfVert f e s)).2
    cases s
    · simp only [H, decide_eq_true_eq]
      constructor
      · intro hne
        rcases hcases with heq | hgad
        · exact absurd heq hne
        · exact hgad
      · rintro ⟨j, hj, heq⟩ hbad
        rw [hbad] at heq; exact halfVert_ne_gadVert e true _ j hj heq
    · simp only [H, decide_eq_true_eq]
      constructor
      · intro hne
        rcases hcases with heq | hgad
        · exfalso; apply hne
          have := congrArg m heq; rw [(hm _).1] at this; exact this.symm
        · exact hgad
      · rintro ⟨j, hj, heq⟩ hbad
        have := congrArg m hbad; rw [(hm _).1] at this
        rw [← this] at heq; exact halfVert_ne_gadVert e false _ j hj heq
  let isKv : Fin (gadN E f) → Bool := fun x => decide (∃ j, ∃ hj : j < f v, x = gadVert f v j hj)
  let isAv : Fin (gadN E f) → Bool := fun x => decide (∃ j, ∃ hj : j < f v, j < g v ∧ x = gadVert f v j hj)
  let isBv : Fin (gadN E f) → Bool := fun x => decide (∃ j, ∃ hj : j < f v, g v ≤ j ∧ x = gadVert f v j hj)
  let isMatchedHalf : Fin (gadN E f) → Bool := fun x =>
    decide (isKv x = true ∧ ∃ e s, halfEnd G e s = v ∧ m x = halfVert f e s)
  let isMatchedBv : Fin (gadN E f) → Bool := fun x =>
    decide (isBv x = true ∧ isBv (m x) = true)
  have hdeg_eq : G.degH H v = countFin isMatchedHalf := by
    let isIncH : Fin (gadN E f) → Bool := fun x =>
      decide (∃ e s, H e = true ∧ halfEnd G e s = v ∧ x = halfVert f e s)
    have hdeg_inc : G.degH H v = countFin isIncH := by
      unfold Pseudograph.degH Pseudograph.edgeContrib
      have h1 : sumFin (fun e : Fin E => if H e then (if G.u e = v then 1 else 0) + (if G.v e = v then 1 else 0) else 0) =
          sumFin (fun e : Fin E =>
            (if H e = true ∧ halfEnd G e false = v then 1 else 0) +
            (if H e = true ∧ halfEnd G e true = v then 1 else 0)) := by
        apply sumFin_eq; intro e; cases hHe : H e <;> simp [halfEnd]
      rw [h1, sumFin_add]
      let isIncF : Fin (gadN E f) → Bool := fun x =>
        decide (∃ e, (H e = true ∧ halfEnd G e false = v) ∧ x = halfVert f e false)
      let isIncT : Fin (gadN E f) → Bool := fun x =>
        decide (∃ e, (H e = true ∧ halfEnd G e true = v) ∧ x = halfVert f e true)
      have hsp : countFin isIncH = countFin isIncF + countFin isIncT := by
        rw [countFin_eq_sumFin, countFin_eq_sumFin, countFin_eq_sumFin, ← sumFin_add]
        apply sumFin_eq; intro x
        by_cases hf' : isIncF x = true <;> by_cases ht' : isIncT x = true
        · rcases of_decide_eq_true hf' with ⟨e1, _, hx1⟩
          rcases of_decide_eq_true ht' with ⟨e2, _, hx2⟩
          rw [hx1] at hx2; exact absurd (halfVert_inj hx2).2 (by decide)
        · have hh : isIncH x = true := by
            rcases of_decide_eq_true hf' with ⟨e1, ⟨h1, h2⟩, h3⟩
            exact decide_eq_true ⟨e1, false, h1, h2, h3⟩
          simp [hf', ht', hh]
        · have hh : isIncH x = true := by
            rcases of_decide_eq_true ht' with ⟨e1, ⟨h1, h2⟩, h3⟩
            exact decide_eq_true ⟨e1, true, h1, h2, h3⟩
          simp [hf', ht', hh]
        · have hh : isIncH x = false := by
            simp only [isIncH, decide_eq_false_iff_not]
            rintro ⟨e1, s1, h1, h2, h3⟩
            cases s1
            · exact hf' (decide_eq_true ⟨e1, ⟨h1, h2⟩, h3⟩)
            · exact ht' (decide_eq_true ⟨e1, ⟨h1, h2⟩, h3⟩)
          simp [hf', ht', hh]
      have hF : countFin isIncF = sumFin (fun e => if H e = true ∧ halfEnd G e false = v then 1 else 0) :=
        countFin_half_side f false _ isIncF (fun x => by simp [isIncF])
      have hT : countFin isIncT = sumFin (fun e => if H e = true ∧ halfEnd G e true = v then 1 else 0) :=
        countFin_half_side f true _ isIncT (fun x => by simp [isIncT])
      omega
    rw [hdeg_inc]
    apply countFin_eq_of_bij4 isIncH isMatchedHalf m m
    · intro x hx
      rcases of_decide_eq_true hx with ⟨e, s, hHe, hend, rfl⟩
      rcases (hhalf_match e s).mp hHe with ⟨j, hj, hmx⟩
      have hkv : isKv (m (halfVert f e s)) = true := by
        cases hend; exact decide_eq_true ⟨j, hj, hmx⟩
      exact decide_eq_true ⟨hkv, ⟨e, s, hend, (hm _).1⟩⟩
    · intro x hx
      have ⟨hkv, e, s, hend, hmx⟩ := of_decide_eq_true hx
      rcases of_decide_eq_true hkv with ⟨j, hj, rfl⟩
      have hHe : H e = true := by
        apply (hhalf_match e s).mpr
        have hm2 : m (halfVert f e s) = gadVert f v j hj := by rw [← hmx, (hm _).1]
        cases hend; exact ⟨j, hj, hm2⟩
      exact decide_eq_true ⟨e, s, hHe, hend, hmx⟩
    · intro x _; exact (hm x).1
    · intro x _; exact (hm x).1
  have hcnt_Kv : countFin isKv = f v := by
    have h1 := countFin_gad_range (E := E) f v 0 (f v) (Nat.zero_le _) (Nat.le_refl _)
    have heq : countFin isKv = countFin (fun x : Fin (gadN E f) =>
        decide (∃ j, ∃ hj : j < f v, 0 ≤ j ∧ j < f v ∧ x = gadVert f v j hj)) := by
      rw [countFin_eq_sumFin, countFin_eq_sumFin]; apply sumFin_eq; intro x
      have hiff : (∃ j, ∃ hj : j < f v, x = gadVert f v j hj) ↔
          (∃ j, ∃ hj : j < f v, 0 ≤ j ∧ j < f v ∧ x = gadVert f v j hj) :=
        ⟨fun ⟨j, hj, h⟩ => ⟨j, hj, Nat.zero_le j, hj, h⟩, fun ⟨j, hj, _, _, h⟩ => ⟨j, hj, h⟩⟩
      have hb : isKv x = decide (∃ j, ∃ hj : j < f v, 0 ≤ j ∧ j < f v ∧ x = gadVert f v j hj) :=
        Bool.eq_iff_iff.mpr (by simp only [isKv, decide_eq_true_eq]; exact hiff)
      rw [hb]
    omega
  have hcnt_Av : countFin isAv = g v := by
    have h1 := countFin_gad_range (E := E) f v 0 (g v) (Nat.zero_le _) (hgf v).1
    have heq : countFin isAv = countFin (fun x : Fin (gadN E f) =>
        decide (∃ j, ∃ hj : j < f v, 0 ≤ j ∧ j < g v ∧ x = gadVert f v j hj)) := by
      rw [countFin_eq_sumFin, countFin_eq_sumFin]; apply sumFin_eq; intro x
      have hiff : (∃ j, ∃ hj : j < f v, j < g v ∧ x = gadVert f v j hj) ↔
          (∃ j, ∃ hj : j < f v, 0 ≤ j ∧ j < g v ∧ x = gadVert f v j hj) :=
        ⟨fun ⟨j, hj, h1, h2⟩ => ⟨j, hj, Nat.zero_le j, h1, h2⟩, fun ⟨j, hj, _, h1, h2⟩ => ⟨j, hj, h1, h2⟩⟩
      have hb : isAv x = decide (∃ j, ∃ hj : j < f v, 0 ≤ j ∧ j < g v ∧ x = gadVert f v j hj) :=
        Bool.eq_iff_iff.mpr (by simp only [isAv, decide_eq_true_eq]; exact hiff)
      rw [hb]
    omega
  have hAv_sub : ∀ x, isAv x = true → isMatchedHalf x = true := by
    intro x hx
    rcases of_decide_eq_true hx with ⟨j, hj, hjg, rfl⟩
    rcases gadgetAdj_gad_cases (hm (gadVert f v j hj)).2 with ⟨e, s, hend, hmx⟩ | ⟨hge, _⟩
    · exact decide_eq_true ⟨decide_eq_true ⟨j, hj, rfl⟩, ⟨e, s, hend, hmx⟩⟩
    · omega
  have hMH_sub : ∀ x, isMatchedHalf x = true → isKv x = true := fun x hx => (of_decide_eq_true hx).1
  have hge_g : g v ≤ G.degH H v := by
    rw [hdeg_eq, ← hcnt_Av]; exact countFin_le_of_imp isAv isMatchedHalf hAv_sub
  have hle_f : G.degH H v ≤ f v := by
    rw [hdeg_eq, ← hcnt_Kv]; exact countFin_le_of_imp isMatchedHalf isKv hMH_sub
  have hpart : countFin isKv = countFin isMatchedHalf + countFin isMatchedBv := by
    rw [countFin_eq_sumFin, countFin_eq_sumFin, countFin_eq_sumFin, ← sumFin_add]
    apply sumFin_eq; intro x
    cases hkv : isKv x
    · have hmh : isMatchedHalf x = false := by
        cases h : isMatchedHalf x
        · rfl
        · rw [hMH_sub x h] at hkv; cases hkv
      have hmb : isMatchedBv x = false := by
        simp only [isMatchedBv, decide_eq_false_iff_not]
        rintro ⟨hbv, _⟩
        rcases of_decide_eq_true hbv with ⟨j, hj, _, rfl⟩
        have : isKv (gadVert f v j hj) = true := decide_eq_true ⟨j, hj, rfl⟩
        rw [this] at hkv; cases hkv
      simp [hmh, hmb]
    · rcases of_decide_eq_true hkv with ⟨j, hj, rfl⟩
      rcases gadgetAdj_gad_cases (hm (gadVert f v j hj)).2 with ⟨e, s, hend, hmx⟩ | ⟨hge, j2, hj2, _, hge2, hmx⟩
      · have hmh : isMatchedHalf (gadVert f v j hj) = true :=
          decide_eq_true ⟨decide_eq_true ⟨j, hj, rfl⟩, ⟨e, s, hend, hmx⟩⟩
        have hmb : isMatchedBv (gadVert f v j hj) = false := by
          simp only [isMatchedBv, decide_eq_false_iff_not]
          rintro ⟨_, hbv2⟩
          rcases of_decide_eq_true hbv2 with ⟨j', hj', _, hmx'⟩
          rw [hmx] at hmx'; exact halfVert_ne_gadVert e s v j' hj' hmx'
        simp [hmh, hmb]
      · have hmh : isMatchedHalf (gadVert f v j hj) = false := by
          simp only [isMatchedHalf, decide_eq_false_iff_not]
          rintro ⟨_, e, s, _, hmx'⟩
          rw [hmx] at hmx'; exact halfVert_ne_gadVert e s v j2 hj2 hmx'.symm
        have hmb : isMatchedBv (gadVert f v j hj) = true :=
          decide_eq_true ⟨decide_eq_true ⟨j, hj, hge, rfl⟩, decide_eq_true ⟨j2, hj2, hge2, hmx⟩⟩
        simp [hmh, hmb]
  have heven_Bv : countFin isMatchedBv % 2 = 0 := by
    apply countFin_mod2_of_fpf_inv isMatchedBv m
    · intro x _; exact (hm x).1
    · intro x _ heq
      have hadj := (hm x).2
      rw [heq, (gadgetGraph G g f).loopless x] at hadj; cases hadj
    · intro x hx
      have ⟨h1, h2⟩ := of_decide_eq_true hx
      exact decide_eq_true ⟨h2, by rw [(hm x).1]; exact h1⟩
  refine ⟨hge_g, hle_f, ?_⟩
  rw [hcnt_Kv, ← hdeg_eq] at hpart
  omega

/-! ## Modular Barrier Normalization and Sufficiency Proof -/

/-- Normalized barrier structure on `G*` extracted from a minimum-size max-surplus barrier `U`. -/
structure NormBarrier {V E : Nat} (G : Pseudograph V E) (g f : Fin V → Nat)
    (U : Fin (gadN E f) → Bool) (S T : Fin V → Bool) : Prop where
  disj : ∀ v, ¬ (S v = true ∧ T v = true)
  S_gad : ∀ v, S v = true → ∀ j (hj : j < f v), U (gadVert f v j hj) = true
  notS_gad : ∀ v, S v = false → ∀ j (hj : j < f v), U (gadVert f v j hj) = false
  notS_fpos : ∀ v, S v = false → 0 < f v
  T_half : ∀ v, T v = true → ∀ e s, halfEnd G e s = v → U (halfVert f e s) = true
  notT_half : ∀ v, T v = false → ∀ e s, halfEnd G e s = v → U (halfVert f e s) = false

/-- Number of edges between `S` and `T` in `G`. -/
def eSTCount {V E : Nat} (G : Pseudograph V E) (S T : Fin V → Bool) : Nat :=
  sumFin (fun e : Fin E =>
    (if S (G.u e) = true ∧ T (G.v e) = true then 1 else 0) +
    (if T (G.u e) = true ∧ S (G.v e) = true then 1 else 0))

/-- Any barrier `U` where no vertex `z ∈ U` touches ≤ 2 components of `G* - U` normalizes cleanly to `(S, T)`. -/
theorem normBarrier_of_no_2comp {V E : Nat} (G : Pseudograph V E) (g f : Fin V → Nat)
    (U : Fin (gadN E f) → Bool)
    (hno_2comp : ∀ z : Fin (gadN E f), U z = true →
      ¬ ∃ c1 c2 : Fin (gadN E f), ∀ w : Fin (gadN E f), U w = false → (gadgetGraph G g f).adj z w = true →
        Reachable (gadgetGraph G g f) U c1 w ∨ Reachable (gadgetGraph G g f) U c2 w) :
    ∃ S T : Fin V → Bool, NormBarrier G g f U S T := by
  let Gstar := gadgetGraph G g f
  have hclaimA : ∀ (v : Fin V) (j1 j2 : Nat) (hj1 : j1 < f v) (hj2 : j2 < f v),
      U (gadVert f v j1 hj1) = true → U (gadVert f v j2 hj2) = true := by
    intro v j1 j2 hj1 hj2 h1
    apply Classical.byContradiction; intro h2
    have h2f : U (gadVert f v j2 hj2) = false := by cases h : U (gadVert f v j2 hj2) <;> simp_all
    apply hno_2comp (gadVert f v j1 hj1) h1
    by_cases hex_h : ∃ e s, halfEnd G e s = v ∧ U (halfVert f e s) = false
    · rcases hex_h with ⟨e0, s0, hend0, hU0⟩
      refine ⟨halfVert f e0 s0, halfVert f e0 s0, fun w hUw hadj => Or.inl ?_⟩
      rcases gadgetAdj_gad_cases hadj with ⟨e, s, hend, rfl⟩ | ⟨_, j', hj', _, _, rfl⟩
      · have hstep1 := gadgetAdj_half_gad G g f e0 s0 v j2 hj2 hend0
        have hstep2 : Gstar.adj (gadVert f v j2 hj2) (halfVert f e s) = true := by
          rw [Gstar.symm]; exact gadgetAdj_half_gad G g f e s v j2 hj2 hend
        exact Reachable.step hU0 hstep1 (Reachable.step h2f hstep2 (Reachable.refl hUw))
      · exact Reachable.step hU0 (gadgetAdj_half_gad G g f e0 s0 v j' hj' hend0) (Reachable.refl hUw)
    · by_cases hex_b : ∃ jb, ∃ hjb : jb < f v, g v ≤ jb ∧ U (gadVert f v jb hjb) = false
      · rcases hex_b with ⟨jb, hjb, hgeb, hUb⟩
        refine ⟨gadVert f v jb hjb, gadVert f v jb hjb, fun w hUw hadj => Or.inl ?_⟩
        rcases gadgetAdj_gad_cases hadj with ⟨e, s, hend, rfl⟩ | ⟨_, j', hj', _, hge', rfl⟩
        · exact absurd ⟨e, s, hend, hUw⟩ hex_h
        · by_cases heq : jb = j'
          · subst heq; exact Reachable.refl hUb
          · exact Reachable.step hUb (gadgetAdj_gad_gad G g f v jb j' hjb hj' heq hgeb hge') (Reachable.refl hUw)
      · refine ⟨gadVert f v j1 hj1, gadVert f v j1 hj1, fun w hUw hadj => ?_⟩
        rcases gadgetAdj_gad_cases hadj with ⟨e, s, hend, rfl⟩ | ⟨_, j', hj', _, hge', rfl⟩
        · exact absurd ⟨e, s, hend, hUw⟩ hex_h
        · exact absurd ⟨j', hj', hge', hUw⟩ hex_b
  have hclaimB : ∀ (v : Fin V), (∀ j (hj : j < f v), U (gadVert f v j hj) = true) →
      ∀ e s, halfEnd G e s = v → U (halfVert f e s) = false := by
    intro v hall e s hend
    apply Classical.byContradiction; intro hne
    have hUt : U (halfVert f e s) = true := by cases h : U (halfVert f e s) <;> simp_all
    apply hno_2comp (halfVert f e s) hUt
    refine ⟨halfVert f e (!s), halfVert f e (!s), fun w hUw hadj => Or.inl ?_⟩
    rcases gadgetAdj_half_cases hadj with rfl | ⟨j, hj, rfl⟩
    · exact Reachable.refl hUw
    · cases hend; rw [hall j hj] at hUw; cases hUw
  have hclaimC : ∀ (v : Fin V), (∀ j (hj : j < f v), U (gadVert f v j hj) = false) →
      ∀ e1 s1 e2 s2, halfEnd G e1 s1 = v → halfEnd G e2 s2 = v →
        U (halfVert f e1 s1) = true → U (halfVert f e2 s2) = true := by
    intro v _ e1 s1 e2 s2 hend1 hend2 h1
    apply Classical.byContradiction; intro h2
    have h2f : U (halfVert f e2 s2) = false := by cases h : U (halfVert f e2 s2) <;> simp_all
    apply hno_2comp (halfVert f e1 s1) h1
    refine ⟨halfVert f e1 (!s1), halfVert f e2 s2, fun w hUw hadj => ?_⟩
    rcases gadgetAdj_half_cases hadj with rfl | ⟨j, hj, rfl⟩
    · exact Or.inl (Reachable.refl hUw)
    · cases hend1
      exact Or.inr (Reachable.step h2f (gadgetAdj_half_gad G g f e2 s2 _ j hj hend2) (Reachable.refl hUw))
  let S : Fin V → Bool := fun v => decide (∀ j, ∀ hj : j < f v, U (gadVert f v j hj) = true)
  let T : Fin V → Bool := fun v => decide (S v = false ∧ ∃ e s, halfEnd G e s = v ∧ U (halfVert f e s) = true)
  refine ⟨S, T, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v ⟨hSv, hTv⟩; have h1 := (of_decide_eq_true hTv).1; rw [hSv] at h1; cases h1
  · intro v hSv; exact of_decide_eq_true hSv
  · intro v hSv j hj
    apply Classical.byContradiction; intro hne
    have ht : U (gadVert f v j hj) = true := by cases h : U (gadVert f v j hj) <;> simp_all
    have hall : S v = true := decide_eq_true (fun j2 hj2 => hclaimA v j j2 hj hj2 ht)
    rw [hall] at hSv; cases hSv
  · intro v hSv
    apply Classical.byContradiction; intro h0
    have hf0 : f v = 0 := by omega
    have hall : S v = true := decide_eq_true (fun j hj => by omega)
    rw [hall] at hSv; cases hSv
  · intro v hTv e s hend
    have ⟨hSv, e1, s1, hend1, h1⟩ := of_decide_eq_true hTv
    have hnone : ∀ j (hj : j < f v), U (gadVert f v j hj) = false := by
      intro j hj; apply Classical.byContradiction; intro hne
      have ht : U (gadVert f v j hj) = true := by cases h : U (gadVert f v j hj) <;> simp_all
      have hall : S v = true := decide_eq_true (fun j2 hj2 => hclaimA v j j2 hj hj2 ht)
      rw [hall] at hSv; cases hSv
    exact hclaimC v hnone e1 s1 e s hend1 hend h1
  · intro v hTv e s hend
    cases hSv : S v
    · apply Classical.byContradiction; intro hne
      have ht : U (halfVert f e s) = true := by cases h : U (halfVert f e s) <;> simp_all
      have hTt : T v = true := decide_eq_true ⟨hSv, e, s, hend, ht⟩
      rw [hTt] at hTv; cases hTv
    · exact hclaimB v (of_decide_eq_true hSv) e s hend

/-- Exact size of a normalized barrier `U` in terms of `(S, T)`. -/
theorem normBarrier_countU {V E : Nat} (G : Pseudograph V E) (g f : Fin V → Nat)
    (U : Fin (gadN E f) → Bool) (S T : Fin V → Bool)
    (hb : NormBarrier G g f U S T) :
    countFin U =
      sumFin (fun v => if S v then f v else 0) +
      sumFin (fun v => if T v then degGS G S v else 0) +
      eSTCount G S T := by
  let Ugad : Fin (gadN E f) → Bool := fun x =>
    decide (∃ v j, ∃ hj : j < f v, S v = true ∧ x = gadVert f v j hj)
  let Uhalf : Fin (gadN E f) → Bool := fun x =>
    decide (∃ e s, T (halfEnd G e s) = true ∧ x = halfVert f e s)
  have hU_split : countFin U = countFin Ugad + countFin Uhalf := by
    rw [countFin_eq_sumFin, countFin_eq_sumFin, countFin_eq_sumFin, ← sumFin_add]
    apply sumFin_eq; intro x
    rcases exists_decode f x with ⟨e, s, rfl⟩ | ⟨v, j, hj, rfl⟩
    · have hg : Ugad (halfVert f e s) = false := by
        simp only [Ugad, decide_eq_false_iff_not]; rintro ⟨v, j, hj, _, h⟩
        exact halfVert_ne_gadVert e s v j hj h
      cases hT : T (halfEnd G e s)
      · have hu := hb.notT_half _ hT e s rfl
        have hh : Uhalf (halfVert f e s) = false := by
          simp only [Uhalf, decide_eq_false_iff_not]; rintro ⟨e', s', hT', h⟩
          have ⟨he, hs⟩ := halfVert_inj h; subst he; subst hs; rw [hT] at hT'; cases hT'
        simp [hg, hu, hh]
      · have hu := hb.T_half _ hT e s rfl
        have hh : Uhalf (halfVert f e s) = true := decide_eq_true ⟨e, s, hT, rfl⟩
        simp [hg, hu, hh]
    · have hh : Uhalf (gadVert f v j hj) = false := by
        simp only [Uhalf, decide_eq_false_iff_not]; rintro ⟨e, s, _, h⟩
        exact halfVert_ne_gadVert e s v j hj h.symm
      cases hS : S v
      · have hu := hb.notS_gad v hS j hj
        have hg : Ugad (gadVert f v j hj) = false := by
          simp only [Ugad, decide_eq_false_iff_not]; rintro ⟨v', j', hj', hS', h⟩
          have ⟨hv, _⟩ := gadVert_inj h; subst hv; rw [hS] at hS'; cases hS'
        simp [hh, hu, hg]
      · have hu := hb.S_gad v hS j hj
        have hg : Ugad (gadVert f v j hj) = true := decide_eq_true ⟨v, j, hj, hS, rfl⟩
        simp [hh, hu, hg]
  have hUgad_eq : countFin Ugad = sumFin (fun v => if S v then f v else 0) := by
    have h1 : countFin Ugad = sumFin (fun v : Fin V =>
        countFin (fun x : Fin (gadN E f) => decide (S v = true ∧ ∃ j, ∃ hj : j < f v, 0 ≤ j ∧ j < f v ∧ x = gadVert f v j hj))) := by
      rw [countFin_eq_sumFin]
      have h2 : sumFin (fun v : Fin V =>
          countFin (fun x : Fin (gadN E f) => decide (S v = true ∧ ∃ j, ∃ hj : j < f v, 0 ≤ j ∧ j < f v ∧ x = gadVert f v j hj))) =
          sumFin (fun v : Fin V => sumFin (fun x : Fin (gadN E f) =>
            if decide (S v = true ∧ ∃ j, ∃ hj : j < f v, 0 ≤ j ∧ j < f v ∧ x = gadVert f v j hj) then 1 else 0)) := by
        apply sumFin_eq; intro v; exact countFin_eq_sumFin _
      rw [h2, sumFin_swap]; apply sumFin_eq; intro x
      rcases exists_decode f x with ⟨e, s, rfl⟩ | ⟨v0, j0, hj0, rfl⟩
      · have h0 : Ugad (halfVert f e s) = false := by
          simp only [Ugad, decide_eq_false_iff_not]; rintro ⟨v, j, hj, _, h⟩
          exact halfVert_ne_gadVert e s v j hj h
        rw [h0]; simp only [Bool.false_eq_true, ↓reduceIte]
        symm; apply sumFin_zero_of; intro v
        have h0' : ¬ (S v = true ∧ ∃ j, ∃ hj : j < f v, 0 ≤ j ∧ j < f v ∧ halfVert f e s = gadVert f v j hj) := by
          rintro ⟨_, j, hj, _, _, h⟩; exact halfVert_ne_gadVert e s v j hj h
        simp only [decide_eq_false h0']; rfl
      · have hsingle : sumFin (fun v : Fin V =>
            if decide (S v = true ∧ ∃ j, ∃ hj : j < f v, 0 ≤ j ∧ j < f v ∧ @gadVert V E f v0 j0 hj0 = @gadVert V E f v j hj) then 1 else 0) =
            sumFin (fun v : Fin V => if v0 = v then (if S v0 then 1 else 0) else 0) := by
          apply sumFin_eq; intro v
          by_cases hv : v0 = v
          · subst hv; cases hS : S v0 <;> simp
            exact ⟨j0, hj0, rfl⟩
          · have : ¬ (S v = true ∧ ∃ j, ∃ hj : j < f v, 0 ≤ j ∧ j < f v ∧ @gadVert V E f v0 j0 hj0 = @gadVert V E f v j hj) := by
              rintro ⟨_, j, hj, _, _, h⟩; exact hv (gadVert_inj h).1
            rw [decide_eq_false this]; simp [hv]
        rw [hsingle, sumFin_single_val]
        cases hS : S v0
        · have h0 : Ugad (gadVert f v0 j0 hj0) = false := by
            simp only [Ugad, decide_eq_false_iff_not]; rintro ⟨v, j, hj, hSv, h⟩
            have hv := (gadVert_inj h).1; subst hv; rw [hS] at hSv; cases hSv
          simp [h0]
        · have h1' : Ugad (gadVert f v0 j0 hj0) = true := decide_eq_true ⟨v0, j0, hj0, hS, rfl⟩
          simp [h1']
    rw [h1]; apply sumFin_eq; intro v
    cases hSv : S v
    · simp only [Bool.false_eq_true, ↓reduceIte, false_and, decide_false]
      rw [countFin_eq_sumFin]; exact sumFin_zero_of _ (fun _ => rfl)
    · simp only [↓reduceIte, true_and]
      have hcnt := countFin_gad_range (E := E) f v 0 (f v) (Nat.zero_le _) (Nat.le_refl _)
      omega
  have hUhalf_eq : countFin Uhalf =
      sumFin (fun v => if T v then degGS G S v else 0) + eSTCount G S T := by
    have hUhalf_e : countFin Uhalf = sumFin (fun e : Fin E =>
        (if T (G.u e) = true then 1 else 0) + (if T (G.v e) = true then 1 else 0)) := by
      let UhalfF : Fin (gadN E f) → Bool := fun x =>
        decide (∃ e, T (G.u e) = true ∧ x = halfVert f e false)
      let UhalfT : Fin (gadN E f) → Bool := fun x =>
        decide (∃ e, T (G.v e) = true ∧ x = halfVert f e true)
      have hsp : countFin Uhalf = countFin UhalfF + countFin UhalfT := by
        rw [countFin_eq_sumFin, countFin_eq_sumFin, countFin_eq_sumFin, ← sumFin_add]
        apply sumFin_eq; intro x
        rcases exists_decode f x with ⟨e, s, rfl⟩ | ⟨v, j, hj, rfl⟩
        · cases s
          · have ht : UhalfT (halfVert f e false) = false := by
              simp only [UhalfT, decide_eq_false_iff_not]; rintro ⟨e', _, h⟩
              exact absurd (halfVert_inj h).2 (by decide)
            cases hTu : T (G.u e)
            · have hu : Uhalf (halfVert f e false) = false := by
                simp only [Uhalf, decide_eq_false_iff_not]; rintro ⟨e', s', hT', h⟩
                have ⟨he, hs⟩ := halfVert_inj h; subst he; subst hs; change T (G.u e) = true at hT'; rw [hTu] at hT'; cases hT'
              have hf' : UhalfF (halfVert f e false) = false := by
                simp only [UhalfF, decide_eq_false_iff_not]; rintro ⟨e', hT', h⟩
                have he := (halfVert_inj h).1; subst he; rw [hTu] at hT'; cases hT'
              simp [ht, hu, hf']
            · have hu : Uhalf (halfVert f e false) = true := decide_eq_true ⟨e, false, hTu, rfl⟩
              have hf' : UhalfF (halfVert f e false) = true := decide_eq_true ⟨e, hTu, rfl⟩
              simp [ht, hu, hf']
          · have hf' : UhalfF (halfVert f e true) = false := by
              simp only [UhalfF, decide_eq_false_iff_not]; rintro ⟨e', _, h⟩
              exact absurd (halfVert_inj h).2 (by decide)
            cases hTv : T (G.v e)
            · have hu : Uhalf (halfVert f e true) = false := by
                simp only [Uhalf, decide_eq_false_iff_not]; rintro ⟨e', s', hT', h⟩
                have ⟨he, hs⟩ := halfVert_inj h; subst he; subst hs; change T (G.v e) = true at hT'; rw [hTv] at hT'; cases hT'
              have ht : UhalfT (halfVert f e true) = false := by
                simp only [UhalfT, decide_eq_false_iff_not]; rintro ⟨e', hT', h⟩
                have he := (halfVert_inj h).1; subst he; rw [hTv] at hT'; cases hT'
              simp [hf', hu, ht]
            · have hu : Uhalf (halfVert f e true) = true := decide_eq_true ⟨e, true, hTv, rfl⟩
              have ht : UhalfT (halfVert f e true) = true := decide_eq_true ⟨e, hTv, rfl⟩
              simp [hf', hu, ht]
        · have hu : Uhalf (gadVert f v j hj) = false := by
            simp only [Uhalf, decide_eq_false_iff_not]; rintro ⟨e, s, _, h⟩
            exact halfVert_ne_gadVert e s v j hj h.symm
          have hf' : UhalfF (gadVert f v j hj) = false := by
            simp only [UhalfF, decide_eq_false_iff_not]; rintro ⟨e, _, h⟩
            exact halfVert_ne_gadVert e false v j hj h.symm
          have ht : UhalfT (gadVert f v j hj) = false := by
            simp only [UhalfT, decide_eq_false_iff_not]; rintro ⟨e, _, h⟩
            exact halfVert_ne_gadVert e true v j hj h.symm
          simp [hu, hf', ht]
      have hF : countFin UhalfF = sumFin (fun e => if T (G.u e) = true then 1 else 0) :=
        countFin_half_side f false _ UhalfF (fun x => by simp [UhalfF])
      have hT : countFin UhalfT = sumFin (fun e => if T (G.v e) = true then 1 else 0) :=
        countFin_half_side f true _ UhalfT (fun x => by simp [UhalfT])
      rw [hsp, sumFin_add, hF, hT]
    have hdegGS_e : sumFin (fun v => if T v then degGS G S v else 0) =
        sumFin (fun e : Fin E => if S (G.u e) = false ∧ S (G.v e) = false then
          (if T (G.u e) then 1 else 0) + (if T (G.v e) then 1 else 0) else 0) := by
      have h1 : sumFin (fun v => if T v then degGS G S v else 0) =
          sumFin (fun v => sumFin (fun e => if T v then
            (if S (G.u e) = false ∧ S (G.v e) = false then G.edgeContrib v e else 0) else 0)) := by
        apply sumFin_eq; intro v; cases T v
        · exact (sumFin_zero_of _ (fun _ => rfl)).symm
        · simp [degGS]
      rw [h1, sumFin_swap]; apply sumFin_eq; intro e
      by_cases hnoS : S (G.u e) = false ∧ S (G.v e) = false
      · simp only [ite_eq_left hnoS, Pseudograph.edgeContrib]
        have hsp : sumFin (fun v => if T v then (if G.u e = v then 1 else 0) + (if G.v e = v then 1 else 0) else 0) =
            sumFin (fun v => if G.u e = v then (if T (G.u e) then 1 else 0) else 0) +
            sumFin (fun v => if G.v e = v then (if T (G.v e) then 1 else 0) else 0) := by
          rw [← sumFin_add]; apply sumFin_eq; intro v
          by_cases hu : G.u e = v <;> by_cases hv : G.v e = v <;> cases hT : T v <;> simp_all
        rw [hsp, sumFin_single_val, sumFin_single_val]
      · simp only [ite_eq_right hnoS]
        exact sumFin_zero_of _ (fun v => by cases T v <;> simp)
    rw [hUhalf_e, hdegGS_e]; unfold eSTCount; rw [← sumFin_add]
    apply sumFin_eq; intro e
    have hdu := hb.disj (G.u e); have hdv := hb.disj (G.v e)
    cases hSu : S (G.u e) <;> cases hTu : T (G.u e) <;>
      cases hSv : S (G.v e) <;> cases hTv : T (G.v e) <;> simp_all
  rw [hU_split, hUgad_eq, hUhalf_eq]; omega

/-- Membership predicate for the `G* - U` component `C*` corresponding to a component `r` of `G - (S ∪ T)`. -/
noncomputable def inCompStar {V E : Nat} (G : Pseudograph V E) (f : Fin V → Nat)
    (S T : Fin V → Bool) (r : Fin V) (x : Fin (gadN E f)) : Bool :=
  decide (
    (∃ w j, ∃ hj : j < f w, PReachable G S T r w ∧ x = gadVert f w j hj) ∨
    (∃ e s, PReachable G S T r (halfEnd G e s) ∧ x = halfVert f e s) ∨
    (∃ e s, S (halfEnd G e s) = true ∧ PReachable G S T r (halfEnd G e (!s)) ∧ x = halfVert f e s))

/-- Exact reachability and parity of `C*` in `G* - U`. -/
theorem normBarrier_compStar {V E : Nat} (G : Pseudograph V E) (g f : Fin V → Nat)
    (hgf : ∀ v, g v ≤ f v ∧ f v ≤ G.degG v ∧ g v % 2 = f v % 2)
    (U : Fin (gadN E f) → Bool) (S T : Fin V → Bool)
    (hb : NormBarrier G g f U S T)
    (r : Fin V) (hSr : S r = false) (hTr : T r = false) :
    (∀ x, Reachable (gadgetGraph G g f) U (gadVert f r 0 (hb.notS_fpos r hSr)) x ↔
          inCompStar G f S T r x = true) ∧
    compSize (gadgetGraph G g f) U (gadVert f r 0 (hb.notS_fpos r hSr)) % 2 =
      (sumFComp G f S T r + eCT G S T r) % 2 := by
  let Gstar := gadgetGraph G g f
  have hR_deg : ∀ v, S v = false → T v = false → ∃ e s, halfEnd G e s = v := by
    intro v hSv _
    have hfpos := hb.notS_fpos v hSv
    have hdpos : 0 < G.degG v := by have := (hgf v).2.1; omega
    apply Classical.byContradiction; intro hnone
    have h0 : G.degG v = 0 := by
      unfold Pseudograph.degG Pseudograph.edgeContrib
      apply sumFin_zero_of; intro e
      have hu : G.u e ≠ v := fun h => hnone ⟨e, false, h⟩
      have hv : G.v e ≠ v := fun h => hnone ⟨e, true, h⟩
      simp [hu, hv]
    omega
  have hR_gad_reach : ∀ v (hSv : S v = false) (hTv : T v = false) (j1 j2 : Nat)
      (hj1 : j1 < f v) (hj2 : j2 < f v),
      Reachable Gstar U (gadVert f v j1 hj1) (gadVert f v j2 hj2) := by
    intro v hSv hTv j1 j2 hj1 hj2
    rcases hR_deg v hSv hTv with ⟨e0, s0, hend0⟩
    have h1 : Gstar.adj (gadVert f v j1 hj1) (halfVert f e0 s0) = true := by
      rw [Gstar.symm]; exact gadgetAdj_half_gad G g f e0 s0 v j1 hj1 hend0
    have h2 := gadgetAdj_half_gad G g f e0 s0 v j2 hj2 hend0
    exact Reachable.step (hb.notS_gad v hSv j1 hj1) h1
      (Reachable.step (hb.notT_half v hTv e0 s0 hend0) h2 (Reachable.refl (hb.notS_gad v hSv j2 hj2)))
  have hR_half_reach : ∀ v (hSv : S v = false) (hTv : T v = false) (e : Fin E) (s : Bool)
      (hend : halfEnd G e s = v) (j : Nat) (hj : j < f v),
      Reachable Gstar U (halfVert f e s) (gadVert f v j hj) := by
    intro v hSv hTv e s hend j hj
    exact Reachable.step (hb.notT_half v hTv e s hend)
      (gadgetAdj_half_gad G g f e s v j hj hend) (Reachable.refl (hb.notS_gad v hSv j hj))
  have hPR_to_reach : ∀ v w (hpr : PReachable G S T v w),
      Reachable Gstar U (gadVert f v 0 (hb.notS_fpos v hpr.not_S_left))
        (gadVert f w 0 (hb.notS_fpos w hpr.not_S_right)) := by
    intro v w hpr
    induction hpr with
    | refl hSv _ => exact Reachable.refl (hb.notS_gad _ hSv 0 _)
    | @step a b c hSa hTa hinc hbc ih =>
      have hSb := hbc.not_S_left; have hTb := hbc.not_T_left
      have hstep_ab : Reachable Gstar U (gadVert f a 0 (hb.notS_fpos a hSa))
          (gadVert f b 0 (hb.notS_fpos b hSb)) := by
        rcases hinc with ⟨e, ⟨hau, hbv⟩ | ⟨hav, hbu⟩⟩
        · have h1 := (hR_half_reach a hSa hTa e false hau 0 (hb.notS_fpos a hSa)).symm
          have h2 : Reachable Gstar U (halfVert f e false) (halfVert f e true) :=
            Reachable.step (hb.notT_half a hTa e false hau) (gadgetAdj_half_partner G g f e false)
              (Reachable.refl (hb.notT_half b hTb e true hbv))
          exact h1.trans (h2.trans (hR_half_reach b hSb hTb e true hbv 0 (hb.notS_fpos b hSb)))
        · have h1 := (hR_half_reach a hSa hTa e true hav 0 (hb.notS_fpos a hSa)).symm
          have h2 : Reachable Gstar U (halfVert f e true) (halfVert f e false) :=
            Reachable.step (hb.notT_half a hTa e true hav) (gadgetAdj_half_partner G g f e true)
              (Reachable.refl (hb.notT_half b hTb e false hbu))
          exact h1.trans (h2.trans (hR_half_reach b hSb hTb e false hbu 0 (hb.notS_fpos b hSb)))
      exact hstep_ab.trans ih
  have hinCompStar_closed : ∀ x y, inCompStar G f S T r x = true → U y = false → Gstar.adj x y = true →
      inCompStar G f S T r y = true := by
    intro x y hx hUy hadj
    rcases of_decide_eq_true hx with ⟨w, j, hj, hpr, rfl⟩ | ⟨e, s, hpr, rfl⟩ | ⟨e, s, hS, hpr, rfl⟩
    · rcases gadgetAdj_gad_cases hadj with ⟨e, s, hend, rfl⟩ | ⟨_, j2, hj2, _, _, rfl⟩
      · exact decide_eq_true (Or.inr (Or.inl ⟨e, s, hend.symm ▸ hpr, rfl⟩))
      · exact decide_eq_true (Or.inl ⟨w, j2, hj2, hpr, rfl⟩)
    · rcases gadgetAdj_half_cases hadj with rfl | ⟨j, hj, rfl⟩
      · cases hS' : S (halfEnd G e (!s))
        · cases hT' : T (halfEnd G e (!s))
          · have hstep : PReachable G S T (halfEnd G e s) (halfEnd G e (!s)) := by
              cases s
              · exact PReachable.step hpr.not_S_right hpr.not_T_right ⟨e, Or.inl ⟨rfl, rfl⟩⟩ (PReachable.refl hS' hT')
              · exact PReachable.step hpr.not_S_right hpr.not_T_right ⟨e, Or.inr ⟨rfl, rfl⟩⟩ (PReachable.refl hS' hT')
            exact decide_eq_true (Or.inr (Or.inl ⟨e, !s, hpr.trans hstep, rfl⟩))
          · rw [hb.T_half _ hT' e (!s) rfl] at hUy; cases hUy
        · exact decide_eq_true (Or.inr (Or.inr ⟨e, !s, hS', by cases s <;> exact hpr, rfl⟩))
      · exact decide_eq_true (Or.inl ⟨halfEnd G e s, j, hj, hpr, rfl⟩)
    · rcases gadgetAdj_half_cases hadj with rfl | ⟨j, hj, rfl⟩
      · exact decide_eq_true (Or.inr (Or.inl ⟨e, !s, hpr, rfl⟩))
      · rw [hb.S_gad _ hS j hj] at hUy; cases hUy
  have hinCompStar_iff : ∀ x, Reachable Gstar U (gadVert f r 0 (hb.notS_fpos r hSr)) x ↔
      inCompStar G f S T r x = true := by
    intro x; constructor
    · intro hreach
      have hstart : inCompStar G f S T r (gadVert f r 0 (hb.notS_fpos r hSr)) = true :=
        decide_eq_true (Or.inl ⟨r, 0, hb.notS_fpos r hSr, PReachable.refl hSr hTr, rfl⟩)
      have hwalk : ∀ a b, Reachable Gstar U a b → inCompStar G f S T r a = true → inCompStar G f S T r b = true := by
        intro a b h
        induction h with
        | refl _ => intro ha; exact ha
        | step _ hab hbc ih => intro ha; exact ih (hinCompStar_closed _ _ ha hbc.not_U_left hab)
      exact hwalk _ _ hreach hstart
    · intro hx
      rcases of_decide_eq_true hx with ⟨w, j, hj, hpr, rfl⟩ | ⟨e, s, hpr, rfl⟩ | ⟨e, s, hS, hpr, rfl⟩
      · exact (hPR_to_reach r w hpr).trans (hR_gad_reach w hpr.not_S_right hpr.not_T_right 0 j _ hj)
      · exact (hPR_to_reach r _ hpr).trans (hR_half_reach _ hpr.not_S_right hpr.not_T_right e s rfl 0 _).symm
      · have h1 := (hPR_to_reach r _ hpr).trans (hR_half_reach _ hpr.not_S_right hpr.not_T_right e (!s) rfl 0 _).symm
        have hTf : T (halfEnd G e s) = false := by
          cases hT : T (halfEnd G e s)
          · rfl
          · exact absurd ⟨hS, hT⟩ (hb.disj _)
        have h2 : Reachable Gstar U (halfVert f e (!s)) (halfVert f e s) :=
          Reachable.step (hb.notT_half _ hpr.not_T_right e (!s) rfl)
            (by rw [Gstar.symm]; exact gadgetAdj_half_partner G g f e s)
            (Reachable.refl (hb.notT_half _ hTf e s rfl))
        exact h1.trans h2
  refine ⟨hinCompStar_iff, ?_⟩
  have hcs_eq : compSize Gstar U (gadVert f r 0 (hb.notS_fpos r hSr)) = countFin (inCompStar G f S T r) := by
    unfold compSize; rw [countFin_eq_sumFin, countFin_eq_sumFin]
    apply sumFin_eq; intro x
    by_cases hx : inCompStar G f S T r x = true
    · simp [hx, (hinCompStar_iff x).mpr hx]
    · have hx' : inCompStar G f S T r x = false := by cases h : inCompStar G f S T r x <;> simp_all
      have hnr : ¬ Reachable Gstar U (gadVert f r 0 (hb.notS_fpos r hSr)) x := fun h =>
        hx ((hinCompStar_iff x).mp h)
      simp [hx', hnr]
  rw [hcs_eq]
  let pGad : Fin (gadN E f) → Bool := fun x =>
    decide (∃ w j, ∃ hj : j < f w, PReachable G S T r w ∧ x = gadVert f w j hj)
  let pCrossT : Fin (gadN E f) → Bool := fun x =>
    decide (∃ e s, PReachable G S T r (halfEnd G e s) ∧ T (halfEnd G e (!s)) = true ∧ x = halfVert f e s)
  let pPair : Fin (gadN E f) → Bool := fun x =>
    decide (inCompStar G f S T r x = true ∧ pGad x = false ∧ pCrossT x = false)
  have hsp3 : countFin (inCompStar G f S T r) = countFin pGad + countFin pCrossT + countFin pPair := by
    rw [countFin_eq_sumFin, countFin_eq_sumFin, countFin_eq_sumFin, countFin_eq_sumFin,
        ← sumFin_add, ← sumFin_add]
    apply sumFin_eq; intro x
    rcases exists_decode f x with ⟨e, s, rfl⟩ | ⟨w, j, hj, rfl⟩
    · have hg : pGad (halfVert f e s) = false := by
        simp only [pGad, decide_eq_false_iff_not]; rintro ⟨w, j, hj, _, h⟩
        exact halfVert_ne_gadVert e s w j hj h
      cases hi : inCompStar G f S T r (halfVert f e s)
      · have hc : pCrossT (halfVert f e s) = false := by
          simp only [pCrossT, decide_eq_false_iff_not]; rintro ⟨e', s', hpr', _, h⟩
          have ⟨he, hs⟩ := halfVert_inj h; subst he; subst hs
          have : inCompStar G f S T r (halfVert f e s) = true := decide_eq_true (Or.inr (Or.inl ⟨e, s, hpr', rfl⟩))
          rw [this] at hi; cases hi
        simp [hg, hi, hc, pPair]
      · cases hc : pCrossT (halfVert f e s) <;> simp [hg, hi, hc, pPair]
    · have hc : pCrossT (gadVert f w j hj) = false := by
        simp only [pCrossT, decide_eq_false_iff_not]; rintro ⟨e, s, _, _, h⟩
        exact halfVert_ne_gadVert e s w j hj h.symm
      cases hg : pGad (gadVert f w j hj)
      · have hi : inCompStar G f S T r (gadVert f w j hj) = false := by
          simp only [inCompStar, decide_eq_false_iff_not]
          rintro (⟨w', j', hj', hpr', h⟩ | ⟨e, s, _, h⟩ | ⟨e, s, _, _, h⟩)
          · have : pGad (gadVert f w j hj) = true := decide_eq_true ⟨w', j', hj', hpr', h⟩
            rw [this] at hg; cases hg
          · exact halfVert_ne_gadVert e s w j hj h.symm
          · exact halfVert_ne_gadVert e s w j hj h.symm
        simp [hc, hg, hi, pPair]
      · have hi : inCompStar G f S T r (gadVert f w j hj) = true := by
          rcases of_decide_eq_true hg with ⟨w', j', hj', hpr', h⟩
          exact decide_eq_true (Or.inl ⟨w', j', hj', hpr', h⟩)
        simp [hc, hg, hi, pPair]
  have hcnt_Gad : countFin pGad = sumFComp G f S T r := by
    unfold sumFComp
    have h1 : countFin pGad = sumFin (fun w : Fin V =>
        countFin (fun x : Fin (gadN E f) => decide (PReachable G S T r w ∧ ∃ j, ∃ hj : j < f w, 0 ≤ j ∧ j < f w ∧ x = gadVert f w j hj))) := by
      rw [countFin_eq_sumFin]
      have h2 : sumFin (fun w : Fin V =>
          countFin (fun x : Fin (gadN E f) => decide (PReachable G S T r w ∧ ∃ j, ∃ hj : j < f w, 0 ≤ j ∧ j < f w ∧ x = gadVert f w j hj))) =
          sumFin (fun w : Fin V => sumFin (fun x : Fin (gadN E f) =>
            if decide (PReachable G S T r w ∧ ∃ j, ∃ hj : j < f w, 0 ≤ j ∧ j < f w ∧ x = gadVert f w j hj) then 1 else 0)) := by
        apply sumFin_eq; intro w; exact countFin_eq_sumFin _
      rw [h2, sumFin_swap]; apply sumFin_eq; intro x
      rcases exists_decode f x with ⟨e, s, rfl⟩ | ⟨w0, j0, hj0, rfl⟩
      · have hg : pGad (halfVert f e s) = false := by
          simp only [pGad, decide_eq_false_iff_not]; rintro ⟨w, j, hj, _, h⟩
          exact halfVert_ne_gadVert e s w j hj h
        rw [hg]; simp only [Bool.false_eq_true, ↓reduceIte]
        symm; apply sumFin_zero_of; intro w
        have h0' : ¬ (PReachable G S T r w ∧ ∃ j, ∃ hj : j < f w, 0 ≤ j ∧ j < f w ∧ halfVert f e s = gadVert f w j hj) := by
          rintro ⟨_, j, hj, _, _, h⟩; exact halfVert_ne_gadVert e s w j hj h
        simp only [decide_eq_false h0']; rfl
      · have hsingle : sumFin (fun w : Fin V =>
            if decide (PReachable G S T r w ∧ ∃ j, ∃ hj : j < f w, 0 ≤ j ∧ j < f w ∧ @gadVert V E f w0 j0 hj0 = @gadVert V E f w j hj) then 1 else 0) =
            sumFin (fun w : Fin V => if w0 = w then (if decide (PReachable G S T r w0) then 1 else 0) else 0) := by
          apply sumFin_eq; intro w
          by_cases hw : w0 = w
          · subst hw; by_cases hpr : PReachable G S T r w0
            · simp [hpr]; exact ⟨j0, hj0, rfl⟩
            · simp [hpr]
          · have : ¬ (PReachable G S T r w ∧ ∃ j, ∃ hj : j < f w, 0 ≤ j ∧ j < f w ∧ @gadVert V E f w0 j0 hj0 = @gadVert V E f w j hj) := by
              rintro ⟨_, j, hj, _, _, h⟩; exact hw (gadVert_inj h).1
            rw [decide_eq_false this]; simp [hw]
        rw [hsingle, sumFin_single_val]
        by_cases hpr : PReachable G S T r w0
        · have hg : pGad (gadVert f w0 j0 hj0) = true := decide_eq_true ⟨w0, j0, hj0, hpr, rfl⟩
          simp [hpr, hg]
        · have hg : pGad (gadVert f w0 j0 hj0) = false := by
            simp only [pGad, decide_eq_false_iff_not]; rintro ⟨w, j, hj, hpr', h⟩
            have hw := (gadVert_inj h).1; subst hw; exact hpr hpr'
          simp [hpr, hg]
    rw [h1]; apply sumFin_eq; intro w
    by_cases hpr : PReachable G S T r w
    · rw [decide_eq_true hpr]; simp only [↓reduceIte]
      have hcnt := countFin_gad_range (E := E) f w 0 (f w) (Nat.zero_le _) (Nat.le_refl _)
      have hsimp : countFin (fun x : Fin (gadN E f) => decide (PReachable G S T r w ∧ ∃ j, ∃ hj : j < f w, 0 ≤ j ∧ j < f w ∧ x = gadVert f w j hj)) =
          countFin (fun x : Fin (gadN E f) => decide (∃ j, ∃ hj : j < f w, 0 ≤ j ∧ j < f w ∧ x = gadVert f w j hj)) := by
        rw [countFin_eq_sumFin, countFin_eq_sumFin]; apply sumFin_eq; intro x; simp [hpr]
      omega
    · rw [decide_eq_false hpr]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [countFin_eq_sumFin]; exact sumFin_zero_of _ (fun x => by simp [hpr])
  have hcnt_CrossT : countFin pCrossT = eCT G S T r := by
    unfold eCT
    let pCF : Fin (gadN E f) → Bool := fun x =>
      decide (∃ e, (PReachable G S T r (G.u e) ∧ T (G.v e) = true) ∧ x = halfVert f e false)
    let pCT : Fin (gadN E f) → Bool := fun x =>
      decide (∃ e, (PReachable G S T r (G.v e) ∧ T (G.u e) = true) ∧ x = halfVert f e true)
    have hsp : countFin pCrossT = countFin pCF + countFin pCT := by
      rw [countFin_eq_sumFin, countFin_eq_sumFin, countFin_eq_sumFin, ← sumFin_add]
      apply sumFin_eq; intro x
      rcases exists_decode f x with ⟨e, s, rfl⟩ | ⟨w, j, hj, rfl⟩
      · cases s
        · have ht : pCT (halfVert f e false) = false := by
            simp only [pCT, decide_eq_false_iff_not]; rintro ⟨e', _, h⟩
            exact absurd (halfVert_inj h).2 (by decide)
          by_cases h : PReachable G S T r (G.u e) ∧ T (G.v e) = true
          · have hc : pCrossT (halfVert f e false) = true := decide_eq_true ⟨e, false, h.1, h.2, rfl⟩
            have hf' : pCF (halfVert f e false) = true := decide_eq_true ⟨e, h, rfl⟩
            simp [ht, hc, hf']
          · have hc : pCrossT (halfVert f e false) = false := by
              simp only [pCrossT, decide_eq_false_iff_not]; rintro ⟨e', s', h1, h2, heq⟩
              have ⟨he, hs⟩ := halfVert_inj heq; subst he; subst hs; exact h ⟨h1, h2⟩
            have hf' : pCF (halfVert f e false) = false := by
              simp only [pCF, decide_eq_false_iff_not]; rintro ⟨e', h1, heq⟩
              have he := (halfVert_inj heq).1; subst he; exact h h1
            simp [ht, hc, hf']
        · have hf' : pCF (halfVert f e true) = false := by
            simp only [pCF, decide_eq_false_iff_not]; rintro ⟨e', _, h⟩
            exact absurd (halfVert_inj h).2 (by decide)
          by_cases h : PReachable G S T r (G.v e) ∧ T (G.u e) = true
          · have hc : pCrossT (halfVert f e true) = true := decide_eq_true ⟨e, true, h.1, h.2, rfl⟩
            have ht : pCT (halfVert f e true) = true := decide_eq_true ⟨e, h, rfl⟩
            simp [hf', hc, ht]
          · have hc : pCrossT (halfVert f e true) = false := by
              simp only [pCrossT, decide_eq_false_iff_not]; rintro ⟨e', s', h1, h2, heq⟩
              have ⟨he, hs⟩ := halfVert_inj heq; subst he; subst hs; exact h ⟨h1, h2⟩
            have ht : pCT (halfVert f e true) = false := by
              simp only [pCT, decide_eq_false_iff_not]; rintro ⟨e', h1, heq⟩
              have he := (halfVert_inj heq).1; subst he; exact h h1
            simp [hf', hc, ht]
      · have hc : pCrossT (gadVert f w j hj) = false := by
          simp only [pCrossT, decide_eq_false_iff_not]; rintro ⟨e, s, _, _, h⟩
          exact halfVert_ne_gadVert e s w j hj h.symm
        have hf' : pCF (gadVert f w j hj) = false := by
          simp only [pCF, decide_eq_false_iff_not]; rintro ⟨e, _, h⟩
          exact halfVert_ne_gadVert e false w j hj h.symm
        have ht : pCT (gadVert f w j hj) = false := by
          simp only [pCT, decide_eq_false_iff_not]; rintro ⟨e, _, h⟩
          exact halfVert_ne_gadVert e true w j hj h.symm
        simp [hc, hf', ht]
    have hsum_e : sumFin (fun e : Fin E =>
        if (PReachable G S T r (G.u e) ∧ T (G.v e) = true) ∨
           (PReachable G S T r (G.v e) ∧ T (G.u e) = true) then 1 else 0) =
        sumFin (fun e : Fin E => if PReachable G S T r (G.u e) ∧ T (G.v e) = true then 1 else 0) +
        sumFin (fun e : Fin E => if PReachable G S T r (G.v e) ∧ T (G.u e) = true then 1 else 0) := by
      rw [← sumFin_add]; apply sumFin_eq; intro e
      by_cases h1 : PReachable G S T r (G.u e) ∧ T (G.v e) = true
      · have h2 : ¬ (PReachable G S T r (G.v e) ∧ T (G.u e) = true) := by
          rintro ⟨hpr, _⟩; have hTf := hpr.not_T_right; rw [h1.2] at hTf; cases hTf
        simp [h1, h2]
      · by_cases h2 : PReachable G S T r (G.v e) ∧ T (G.u e) = true <;> simp [h1, h2]
    have hsum_dec : countFin (fun e : Fin E =>
        decide ((PReachable G S T r (G.u e) ∧ T (G.v e) = true) ∨
                (PReachable G S T r (G.v e) ∧ T (G.u e) = true))) =
        sumFin (fun e : Fin E =>
          if (PReachable G S T r (G.u e) ∧ T (G.v e) = true) ∨
             (PReachable G S T r (G.v e) ∧ T (G.u e) = true) then 1 else 0) := by
      rw [countFin_eq_sumFin]; apply sumFin_eq; intro e
      by_cases h : (PReachable G S T r (G.u e) ∧ T (G.v e) = true) ∨ (PReachable G S T r (G.v e) ∧ T (G.u e) = true) <;> simp [h]
    have hF : countFin pCF = sumFin (fun e => if PReachable G S T r (G.u e) ∧ T (G.v e) = true then 1 else 0) :=
      countFin_half_side f false _ pCF (fun x => by simp [pCF])
    have hT : countFin pCT = sumFin (fun e => if PReachable G S T r (G.v e) ∧ T (G.u e) = true then 1 else 0) :=
      countFin_half_side f true _ pCT (fun x => by simp [pCT])
    rw [hsp, hsum_dec, hsum_e, hF, hT]
  have heven_Pair : countFin pPair % 2 = 0 := by
    let swapHalf : Fin (gadN E f) → Fin (gadN E f) := fun x =>
      if h : x.val < 2 * E then
        if h2 : x.val % 2 = 0 then ⟨x.val + 1, by unfold gadN; omega⟩
        else ⟨x.val - 1, by have := x.isLt; omega⟩
      else x
    have hswap_half : ∀ (e : Fin E) (s : Bool), swapHalf (halfVert f e s) = halfVert f e (!s) := by
      intro e s
      have hlt : (halfVert f e s).val < 2 * E := by simp only [halfVert]; cases s <;> (simp; try omega)
      simp only [swapHalf, dite_eq_left hlt]
      cases s
      · have hmod : (halfVert f e false).val % 2 = 0 := by simp only [halfVert]; simp; try omega
        simp only [dite_eq_left hmod]; apply Fin.ext; simp only [halfVert]; simp
      · have hmod : (halfVert f e true).val % 2 ≠ 0 := by simp only [halfVert]; simp; try omega
        simp only [dite_eq_right hmod]; apply Fin.ext; simp only [halfVert]; simp
    have hpPair_half : ∀ x, pPair x = true →
        ∃ e s, x = halfVert f e s ∧
          ((PReachable G S T r (halfEnd G e s) ∧ T (halfEnd G e (!s)) = false) ∨
           (S (halfEnd G e s) = true ∧ PReachable G S T r (halfEnd G e (!s)))) := by
      intro x hx
      have ⟨hi, hg, hc⟩ := of_decide_eq_true hx
      rcases of_decide_eq_true hi with ⟨w, j, hj, hpr, rfl⟩ | ⟨e, s, hpr, rfl⟩ | ⟨e, s, hS, hpr, rfl⟩
      · have : pGad (gadVert f w j hj) = true := decide_eq_true ⟨w, j, hj, hpr, rfl⟩
        rw [this] at hg; cases hg
      · refine ⟨e, s, rfl, Or.inl ⟨hpr, ?_⟩⟩
        cases hT' : T (halfEnd G e (!s))
        · rfl
        · have : pCrossT (halfVert f e s) = true := decide_eq_true ⟨e, s, hpr, hT', rfl⟩
          rw [this] at hc; cases hc
      · exact ⟨e, s, rfl, Or.inr ⟨hS, hpr⟩⟩
    apply countFin_mod2_of_fpf_inv pPair swapHalf
    · intro x hx; rcases hpPair_half x hx with ⟨e, s, rfl, _⟩; rw [hswap_half, hswap_half]; cases s <;> rfl
    · intro x hx; rcases hpPair_half x hx with ⟨e, s, rfl, _⟩; rw [hswap_half]; intro h
      have hs := (halfVert_inj h).2; cases s <;> cases hs
    · intro x hx
      rcases hpPair_half x hx with ⟨e, s, rfl, hcase⟩
      rw [hswap_half]
      have hg : pGad (halfVert f e (!s)) = false := by
        simp only [pGad, decide_eq_false_iff_not]; rintro ⟨w, j, hj, _, h⟩
        exact halfVert_ne_gadVert e (!s) w j hj h
      rcases hcase with ⟨hpr, hTf⟩ | ⟨hS, hpr⟩
      · cases hS' : S (halfEnd G e (!s))
        · have hpr' : PReachable G S T r (halfEnd G e (!s)) := by
            have hstep : PReachable G S T (halfEnd G e s) (halfEnd G e (!s)) := by
              cases s
              · exact PReachable.step hpr.not_S_right hpr.not_T_right ⟨e, Or.inl ⟨rfl, rfl⟩⟩ (PReachable.refl hS' hTf)
              · exact PReachable.step hpr.not_S_right hpr.not_T_right ⟨e, Or.inr ⟨rfl, rfl⟩⟩ (PReachable.refl hS' hTf)
            exact hpr.trans hstep
          have hi : inCompStar G f S T r (halfVert f e (!s)) = true :=
            decide_eq_true (Or.inr (Or.inl ⟨e, !s, hpr', rfl⟩))
          have hc : pCrossT (halfVert f e (!s)) = false := by
            simp only [pCrossT, decide_eq_false_iff_not]; rintro ⟨e', s', _, hT'', heq⟩
            have ⟨he, hs⟩ := halfVert_inj heq; subst he; subst hs
            have hnn : (!(!s)) = s := by cases s <;> rfl
            rw [hnn, hpr.not_T_right] at hT''; cases hT''
          exact decide_eq_true ⟨hi, hg, hc⟩
        · have hi : inCompStar G f S T r (halfVert f e (!s)) = true :=
            decide_eq_true (Or.inr (Or.inr ⟨e, !s, hS', by cases s <;> exact hpr, rfl⟩))
          have hc : pCrossT (halfVert f e (!s)) = false := by
            simp only [pCrossT, decide_eq_false_iff_not]; rintro ⟨e', s', hpr', _, heq⟩
            have ⟨he, hs⟩ := halfVert_inj heq; subst he; subst hs
            have hSf := hpr'.not_S_right; rw [hS'] at hSf; cases hSf
          exact decide_eq_true ⟨hi, hg, hc⟩
      · have hi : inCompStar G f S T r (halfVert f e (!s)) = true :=
          decide_eq_true (Or.inr (Or.inl ⟨e, !s, hpr, rfl⟩))
        have hc : pCrossT (halfVert f e (!s)) = false := by
          simp only [pCrossT, decide_eq_false_iff_not]; rintro ⟨e', s', _, hT'', heq⟩
          have ⟨he, hs⟩ := halfVert_inj heq; subst he; subst hs
          have hnn : (!(!s)) = s := by cases s <;> rfl
          rw [hnn] at hT''; exact hb.disj _ ⟨hS, hT''⟩
        exact decide_eq_true ⟨hi, hg, hc⟩
  omega

/-- Upper bound on `oddCompCount (gadgetGraph G g f) U` for any normalized barrier `U`. -/
theorem normBarrier_oddComp_le {V E : Nat} (G : Pseudograph V E) (g f : Fin V → Nat)
    (hgf : ∀ v, g v ≤ f v ∧ f v ≤ G.degG v ∧ g v % 2 = f v % 2)
    (U : Fin (gadN E f) → Bool) (S T : Fin V → Bool)
    (hb : NormBarrier G g f U S T) :
    oddCompCount (gadgetGraph G g f) U ≤
      sumFin (fun t => if T t then g t else 0) + eSTCount G S T + qCount G f S T := by
  let Gstar := gadgetGraph G g f
  let oddType1 : Fin (gadN E f) → Bool := fun x =>
    decide (isOddRep Gstar U x ∧ ∃ t j, ∃ hj : j < f t, T t = true ∧ j < g t ∧ x = gadVert f t j hj)
  let oddType2 : Fin (gadN E f) → Bool := fun x =>
    decide (isOddRep Gstar U x ∧ ∃ e s, S (halfEnd G e s) = true ∧ T (halfEnd G e (!s)) = true ∧ x = halfVert f e s)
  let oddType3 : Fin (gadN E f) → Bool := fun x =>
    decide (isOddRep Gstar U x ∧ ∃ r, isOddPComp G f S T r ∧ inCompStar G f S T r x = true)
  -- Helper for Type 3 membership from a vertex `v ∈ R`
  have htype3_of_R : ∀ (x : Fin (gadN E f)), isOddRep Gstar U x →
      ∀ v, S v = false → T v = false →
      (∀ r, isPRep G S T r → PReachable G S T r v → inCompStar G f S T r x = true) →
      oddType3 x = true := by
    intro x hx v hSv hTv hmk
    have hne : ∃ w, PReachable G S T v w := ⟨v, PReachable.refl hSv hTv⟩
    rcases exists_min_nat (fun w => PReachable G S T v w) (fun w => w.val) hne with ⟨r, hpr, hmin⟩
    have hrep : isPRep G S T r := ⟨hpr.not_S_right, hpr.not_T_right, fun w hlt hrw => by
      have := hmin w (hpr.trans hrw); omega⟩
    have hin : inCompStar G f S T r x = true := hmk r hrep hpr.symm
    have ⟨hiff_r, hpar_r⟩ := normBarrier_compStar G g f hgf U S T hb r hrep.1 hrep.2.1
    have hreach := (hiff_r x).mpr hin
    have hcs_eq : compSize Gstar U (gadVert f r 0 (hb.notS_fpos r hrep.1)) = compSize Gstar U x := by
      unfold compSize; rw [countFin_eq_sumFin, countFin_eq_sumFin]
      apply sumFin_eq; intro y
      have hiff : Reachable Gstar U (gadVert f r 0 (hb.notS_fpos r hrep.1)) y ↔ Reachable Gstar U x y :=
        ⟨fun h => hreach.symm.trans h, fun h => hreach.trans h⟩
      by_cases h : Reachable Gstar U x y <;> simp [h, hiff]
    have hodd_r : isOddPComp G f S T r := ⟨hrep, by have h1 := hx.2; change compSize Gstar U _ % 2 = _ at hpar_r; omega⟩
    exact decide_eq_true ⟨hx, r, hodd_r, hin⟩
  have hodd_cover : ∀ x : Fin (gadN E f), isOddRep Gstar U x →
      oddType1 x = true ∨ oddType2 x = true ∨ oddType3 x = true := by
    intro x hx
    have hUx : U x = false := hx.1.1
    rcases exists_decode f x with ⟨e, s, rfl⟩ | ⟨v, j, hj, rfl⟩
    · cases hS : S (halfEnd G e s)
      · cases hT : T (halfEnd G e s)
        · exact Or.inr (Or.inr (htype3_of_R _ hx (halfEnd G e s) hS hT
            (fun r _ hpr => decide_eq_true (Or.inr (Or.inl ⟨e, s, hpr, rfl⟩)))))
        · rw [hb.T_half _ hT e s rfl] at hUx; cases hUx
      · cases hT' : T (halfEnd G e (!s))
        · cases hS' : S (halfEnd G e (!s))
          · exact Or.inr (Or.inr (htype3_of_R _ hx (halfEnd G e (!s)) hS' hT'
              (fun r _ hpr => decide_eq_true (Or.inr (Or.inr ⟨e, s, hS, hpr, rfl⟩)))))
          · exfalso
            have hTf' : T (halfEnd G e (!s)) = false := hT'
            have hcs2 : compSize Gstar U (halfVert f e s) = 2 := by
              unfold compSize
              have hiff : ∀ y, Reachable Gstar U (halfVert f e s) y ↔
                  y = halfVert f e s ∨ y = halfVert f e (!s) := by
                intro y; constructor
                · intro h
                  have hclosed : ∀ a b, Reachable Gstar U a b →
                      (a = halfVert f e s ∨ a = halfVert f e (!s)) →
                      (b = halfVert f e s ∨ b = halfVert f e (!s)) := by
                    intro a b hr
                    induction hr with
                    | refl _ => intro ha; exact ha
                    | step _ hab hbc ih =>
                      intro ha; apply ih
                      rcases ha with rfl | rfl
                      · rcases gadgetAdj_half_cases hab with rfl | ⟨j, hj, rfl⟩
                        · exact Or.inr rfl
                        · have hUb := hbc.not_U_left; rw [hb.S_gad _ hS j hj] at hUb; cases hUb
                      · rcases gadgetAdj_half_cases hab with rfl | ⟨j, hj, rfl⟩
                        · exact Or.inl (by cases s <;> rfl)
                        · have hUb := hbc.not_U_left; rw [hb.S_gad _ hS' j hj] at hUb; cases hUb
                  exact hclosed _ _ h (Or.inl rfl)
                · rintro (rfl | rfl)
                  · exact Reachable.refl hUx
                  · exact Reachable.step hUx (gadgetAdj_half_partner G g f e s)
                      (Reachable.refl (hb.notT_half _ hTf' e (!s) rfl))
              rw [countFin_eq_sumFin]
              have h1 : sumFin (fun y : Fin (gadN E f) => if decide (Reachable Gstar U (halfVert f e s) y) then 1 else 0) =
                  sumFin (fun y : Fin (gadN E f) =>
                    (if halfVert f e s = y then 1 else 0) + (if halfVert f e (!s) = y then 1 else 0)) := by
                apply sumFin_eq; intro y
                have hne : halfVert f e s ≠ halfVert f e (!s) := by
                  intro h; have hs := (halfVert_inj h).2; cases s <;> cases hs
                by_cases h1 : halfVert f e s = y
                · subst h1; simp [hne.symm, (hiff _).mpr (Or.inl rfl)]
                · by_cases h2 : halfVert f e (!s) = y
                  · subst h2; simp [h1, (hiff _).mpr (Or.inr rfl)]
                  · have hnr : ¬ Reachable Gstar U (halfVert f e s) y := by
                      intro hr; rcases (hiff y).mp hr with rfl | rfl
                      · exact h1 rfl
                      · exact h2 rfl
                    simp [h1, h2, hnr]
              rw [h1, sumFin_add, sumFin_single_val, sumFin_single_val]
            have := hx.2; omega
        · exact Or.inr (Or.inl (decide_eq_true ⟨hx, e, s, hS, hT', rfl⟩))
    · cases hS : S v
      · cases hT : T v
        · exact Or.inr (Or.inr (htype3_of_R _ hx v hS hT
            (fun r _ hpr => decide_eq_true (Or.inl ⟨v, j, hj, hpr, rfl⟩))))
        · by_cases hjg : j < g v
          · exact Or.inl (decide_eq_true ⟨hx, v, j, hj, hT, hjg, rfl⟩)
          · exfalso
            have hge : g v ≤ j := by omega
            have hiff : ∀ y, Reachable Gstar U (gadVert f v j hj) y ↔
                ∃ j2, ∃ hj2 : j2 < f v, g v ≤ j2 ∧ j2 < f v ∧ y = gadVert f v j2 hj2 := by
              intro y; constructor
              · intro hr
                have hclosed : ∀ a b, Reachable Gstar U a b →
                    (∃ ja, ∃ hja : ja < f v, g v ≤ ja ∧ a = gadVert f v ja hja) →
                    (∃ jb, ∃ hjb : jb < f v, g v ≤ jb ∧ b = gadVert f v jb hjb) := by
                  intro a b h
                  induction h with
                  | refl _ => intro ha; exact ha
                  | step _ hab hbc ih =>
                    rintro ⟨ja, hja, _, rfl⟩; apply ih
                    rcases gadgetAdj_gad_cases hab with ⟨e, s, hend, rfl⟩ | ⟨_, j2, hj2, _, hge2, rfl⟩
                    · have hUb := hbc.not_U_left; rw [hb.T_half v hT e s hend] at hUb; cases hUb
                    · exact ⟨j2, hj2, hge2, rfl⟩
                rcases hclosed _ _ hr ⟨j, hj, hge, rfl⟩ with ⟨j2, hj2, hge2, rfl⟩
                exact ⟨j2, hj2, hge2, hj2, rfl⟩
              · rintro ⟨j2, hj2, hge2, _, rfl⟩
                by_cases heq : j = j2
                · subst heq; exact Reachable.refl hUx
                · exact Reachable.step hUx (gadgetAdj_gad_gad G g f v j j2 hj hj2 heq hge hge2)
                    (Reachable.refl (hb.notS_gad v hS j2 hj2))
            have hcs_even : compSize Gstar U (gadVert f v j hj) = f v - g v := by
              unfold compSize
              have hcnt := countFin_gad_range (E := E) f v (g v) (f v) (hgf v).1 (Nat.le_refl _)
              have heq : countFin (fun y : Fin (gadN E f) => decide (Reachable Gstar U (gadVert f v j hj) y)) =
                  countFin (fun y : Fin (gadN E f) =>
                    decide (∃ j2, ∃ hj2 : j2 < f v, g v ≤ j2 ∧ j2 < f v ∧ y = gadVert f v j2 hj2)) := by
                rw [countFin_eq_sumFin, countFin_eq_sumFin]; apply sumFin_eq; intro y
                by_cases h : Reachable Gstar U (gadVert f v j hj) y
                · have h2 := (hiff y).mp h
                  rw [decide_eq_true h, decide_eq_true h2]
                · have h2 : ¬ ∃ j2, ∃ hj2 : j2 < f v, g v ≤ j2 ∧ j2 < f v ∧ y = gadVert f v j2 hj2 :=
                    fun h' => h ((hiff y).mpr h')
                  rw [decide_eq_false h, decide_eq_false h2]
              omega
            have := (hgf v).2.2; have := (hgf v).1; have := hx.2; omega
      · rw [hb.S_gad v hS j hj] at hUx; cases hUx
  have hodd_le_sum : oddCompCount Gstar U ≤ countFin oddType1 + countFin oddType2 + countFin oddType3 := by
    unfold oddCompCount
    rw [countFin_eq_sumFin, countFin_eq_sumFin, countFin_eq_sumFin, countFin_eq_sumFin,
        ← sumFin_add, ← sumFin_add]
    apply sumFin_le; intro x
    by_cases hx : isOddRep Gstar U x
    · simp only [decide_eq_true hx, ↓reduceIte]
      rcases hodd_cover x hx with h1 | h2 | h3
      · rw [h1]; simp; omega
      · rw [h2]; simp; omega
      · rw [h3]; simp
    · simp [hx]
  have hbound1 : countFin oddType1 ≤ sumFin (fun t => if T t then g t else 0) := by
    let pT1 : Fin (gadN E f) → Bool := fun x =>
      decide (∃ t j, ∃ hj : j < f t, T t = true ∧ j < g t ∧ x = gadVert f t j hj)
    have hle : countFin oddType1 ≤ countFin pT1 :=
      countFin_le_of_imp oddType1 pT1 (fun x hx => decide_eq_true (of_decide_eq_true hx).2)
    have heq : countFin pT1 = sumFin (fun t => if T t then g t else 0) := by
      have h1 : countFin pT1 = sumFin (fun t : Fin V =>
          countFin (fun x : Fin (gadN E f) => decide (T t = true ∧ ∃ j, ∃ hj : j < f t, 0 ≤ j ∧ j < g t ∧ x = gadVert f t j hj))) := by
        rw [countFin_eq_sumFin]
        have h2 : sumFin (fun t : Fin V =>
            countFin (fun x : Fin (gadN E f) => decide (T t = true ∧ ∃ j, ∃ hj : j < f t, 0 ≤ j ∧ j < g t ∧ x = gadVert f t j hj))) =
            sumFin (fun t : Fin V => sumFin (fun x : Fin (gadN E f) =>
              if decide (T t = true ∧ ∃ j, ∃ hj : j < f t, 0 ≤ j ∧ j < g t ∧ x = gadVert f t j hj) then 1 else 0)) := by
          apply sumFin_eq; intro t; exact countFin_eq_sumFin _
        rw [h2, sumFin_swap]; apply sumFin_eq; intro x
        rcases exists_decode f x with ⟨e, s, rfl⟩ | ⟨t0, j0, hj0, rfl⟩
        · have h0 : pT1 (halfVert f e s) = false := by
            simp only [pT1, decide_eq_false_iff_not]; rintro ⟨t, j, hj, _, _, h⟩
            exact halfVert_ne_gadVert e s t j hj h
          rw [h0]; simp only [Bool.false_eq_true, ↓reduceIte]
          symm; apply sumFin_zero_of; intro t
          have h0' : ¬ (T t = true ∧ ∃ j, ∃ hj : j < f t, 0 ≤ j ∧ j < g t ∧ halfVert f e s = gadVert f t j hj) := by
            rintro ⟨_, j, hj, _, _, h⟩; exact halfVert_ne_gadVert e s t j hj h
          simp only [decide_eq_false h0']; rfl
        · have hsingle : sumFin (fun t : Fin V =>
              if decide (T t = true ∧ ∃ j, ∃ hj : j < f t, 0 ≤ j ∧ j < g t ∧ @gadVert V E f t0 j0 hj0 = @gadVert V E f t j hj) then 1 else 0) =
              sumFin (fun t : Fin V => if t0 = t then (if decide (T t0 = true ∧ j0 < g t0) then 1 else 0) else 0) := by
            apply sumFin_eq; intro t
            by_cases ht : t0 = t
            · subst ht
              by_cases hcond : T t0 = true ∧ j0 < g t0
              · simp [hcond]; exact ⟨j0, hcond.2, hj0, rfl⟩
              · have : ¬ (T t0 = true ∧ ∃ j, ∃ hj : j < f t0, 0 ≤ j ∧ j < g t0 ∧ @gadVert V E f t0 j0 hj0 = @gadVert V E f t0 j hj) := by
                  rintro ⟨hTt, j, hj, _, hjg, heq'⟩
                  have hj_eq := (gadVert_inj heq').2; subst hj_eq; exact hcond ⟨hTt, hjg⟩
                rw [decide_eq_false this]; simp [hcond]
            · have : ¬ (T t = true ∧ ∃ j, ∃ hj : j < f t, 0 ≤ j ∧ j < g t ∧ @gadVert V E f t0 j0 hj0 = @gadVert V E f t j hj) := by
                rintro ⟨_, j, hj, _, _, heq'⟩; exact ht (gadVert_inj heq').1
              rw [decide_eq_false this]; simp [ht]
          rw [hsingle, sumFin_single_val]
          by_cases hcond : T t0 = true ∧ j0 < g t0
          · have h1' : pT1 (gadVert f t0 j0 hj0) = true := decide_eq_true ⟨t0, j0, hj0, hcond.1, hcond.2, rfl⟩
            simp [hcond, h1']
          · have h0 : pT1 (gadVert f t0 j0 hj0) = false := by
              simp only [pT1, decide_eq_false_iff_not]; rintro ⟨t, j, hj, hTt, hjg, heq'⟩
              have ⟨ht, hj_eq⟩ := gadVert_inj heq'; subst ht; subst hj_eq; exact hcond ⟨hTt, hjg⟩
            simp [hcond, h0]
      rw [h1]; apply sumFin_eq; intro t
      cases hTt : T t
      · simp only [Bool.false_eq_true, ↓reduceIte, false_and, decide_false]
        rw [countFin_eq_sumFin]; exact sumFin_zero_of _ (fun _ => rfl)
      · simp only [↓reduceIte, true_and]
        have hcnt := countFin_gad_range (E := E) f t 0 (g t) (Nat.zero_le _) (hgf t).1
        omega
    omega
  have hbound2 : countFin oddType2 ≤ eSTCount G S T := by
    let pT2 : Fin (gadN E f) → Bool := fun x =>
      decide (∃ e s, S (halfEnd G e s) = true ∧ T (halfEnd G e (!s)) = true ∧ x = halfVert f e s)
    have hle : countFin oddType2 ≤ countFin pT2 :=
      countFin_le_of_imp oddType2 pT2 (fun x hx => decide_eq_true (of_decide_eq_true hx).2)
    have heq : countFin pT2 = eSTCount G S T := by
      let p2F : Fin (gadN E f) → Bool := fun x =>
        decide (∃ e, (S (G.u e) = true ∧ T (G.v e) = true) ∧ x = halfVert f e false)
      let p2T : Fin (gadN E f) → Bool := fun x =>
        decide (∃ e, (T (G.u e) = true ∧ S (G.v e) = true) ∧ x = halfVert f e true)
      have hsp : countFin pT2 = countFin p2F + countFin p2T := by
        rw [countFin_eq_sumFin, countFin_eq_sumFin, countFin_eq_sumFin, ← sumFin_add]
        apply sumFin_eq; intro x
        rcases exists_decode f x with ⟨e, s, rfl⟩ | ⟨v, j, hj, rfl⟩
        · cases s
          · have ht : p2T (halfVert f e false) = false := by
              simp only [p2T, decide_eq_false_iff_not]; rintro ⟨e', _, h⟩
              exact absurd (halfVert_inj h).2 (by decide)
            by_cases h : S (G.u e) = true ∧ T (G.v e) = true
            · have hp : pT2 (halfVert f e false) = true := decide_eq_true ⟨e, false, h.1, h.2, rfl⟩
              have hf' : p2F (halfVert f e false) = true := decide_eq_true ⟨e, h, rfl⟩
              simp [ht, hp, hf']
            · have hp : pT2 (halfVert f e false) = false := by
                simp only [pT2, decide_eq_false_iff_not]; rintro ⟨e', s', h1, h2, heq'⟩
                have ⟨he, hs⟩ := halfVert_inj heq'; subst he; subst hs; exact h ⟨h1, h2⟩
              have hf' : p2F (halfVert f e false) = false := by
                simp only [p2F, decide_eq_false_iff_not]; rintro ⟨e', h1, heq'⟩
                have he := (halfVert_inj heq').1; subst he; exact h h1
              simp [ht, hp, hf']
          · have hf' : p2F (halfVert f e true) = false := by
              simp only [p2F, decide_eq_false_iff_not]; rintro ⟨e', _, h⟩
              exact absurd (halfVert_inj h).2 (by decide)
            by_cases h : T (G.u e) = true ∧ S (G.v e) = true
            · have hp : pT2 (halfVert f e true) = true := decide_eq_true ⟨e, true, h.2, h.1, rfl⟩
              have ht : p2T (halfVert f e true) = true := decide_eq_true ⟨e, h, rfl⟩
              simp [hf', hp, ht]
            · have hp : pT2 (halfVert f e true) = false := by
                simp only [pT2, decide_eq_false_iff_not]; rintro ⟨e', s', h1, h2, heq'⟩
                have ⟨he, hs⟩ := halfVert_inj heq'; subst he; subst hs; exact h ⟨h2, h1⟩
              have ht : p2T (halfVert f e true) = false := by
                simp only [p2T, decide_eq_false_iff_not]; rintro ⟨e', h1, heq'⟩
                have he := (halfVert_inj heq').1; subst he; exact h h1
              simp [hf', hp, ht]
        · have hp : pT2 (gadVert f v j hj) = false := by
            simp only [pT2, decide_eq_false_iff_not]; rintro ⟨e, s, _, _, h⟩
            exact halfVert_ne_gadVert e s v j hj h.symm
          have hf' : p2F (gadVert f v j hj) = false := by
            simp only [p2F, decide_eq_false_iff_not]; rintro ⟨e, _, h⟩
            exact halfVert_ne_gadVert e false v j hj h.symm
          have ht : p2T (gadVert f v j hj) = false := by
            simp only [p2T, decide_eq_false_iff_not]; rintro ⟨e, _, h⟩
            exact halfVert_ne_gadVert e true v j hj h.symm
          simp [hp, hf', ht]
      have hF : countFin p2F = sumFin (fun e => if S (G.u e) = true ∧ T (G.v e) = true then 1 else 0) :=
        countFin_half_side f false _ p2F (fun x => by simp [p2F])
      have hT : countFin p2T = sumFin (fun e => if T (G.u e) = true ∧ S (G.v e) = true then 1 else 0) :=
        countFin_half_side f true _ p2T (fun x => by simp [p2T])
      rw [hsp]; unfold eSTCount; rw [sumFin_add, hF, hT]
    omega
  have hbound3 : countFin oddType3 ≤ qCount G f S T := by
    by_cases hV : V = 0
    · subst hV
      have h0 : countFin oddType3 = 0 := by
        rw [countFin_eq_sumFin]; apply sumFin_zero_of; intro x
        have : oddType3 x = false := by
          simp only [oddType3, decide_eq_false_iff_not]; rintro ⟨_, r, _⟩; exact Fin.elim0 r
        simp [this]
      omega
    · have hVpos : 0 < V := Nat.pos_of_ne_zero hV
      unfold qCount
      apply countFin_le_of_inj oddType3 (fun r => decide (isOddPComp G f S T r))
        (fun x => if h : ∃ r, isOddPComp G f S T r ∧ inCompStar G f S T r x = true then choose h else ⟨0, hVpos⟩)
      · intro x hx
        have h : ∃ r, isOddPComp G f S T r ∧ inCompStar G f S T r x = true := (of_decide_eq_true hx).2
        simp only [dite_eq_left h]
        exact decide_eq_true (choose_spec h).1
      · intro x1 x2 hx1 hx2 heq
        have h1 : ∃ r, isOddPComp G f S T r ∧ inCompStar G f S T r x1 = true := (of_decide_eq_true hx1).2
        have h2 : ∃ r, isOddPComp G f S T r ∧ inCompStar G f S T r x2 = true := (of_decide_eq_true hx2).2
        simp only [dite_eq_left h1, dite_eq_left h2] at heq
        let r := choose h1
        have hr1 := choose_spec h1
        have hr2 := choose_spec h2
        rw [← heq] at hr2
        have hiff_r := (normBarrier_compStar G g f hgf U S T hb r hr1.1.1.1 hr1.1.1.2.1).1
        have hreach1 := (hiff_r x1).mpr hr1.2
        have hreach2 := (hiff_r x2).mpr hr2.2
        exact rep_unique (of_decide_eq_true hx1).1.1 (of_decide_eq_true hx2).1.1 hreach1.symm hreach2.symm
  change oddCompCount Gstar U ≤ _
  omega

/-- Sufficiency: Lovász's condition on `G` implies Tutte's condition on `G*`. -/
theorem lovasz_implies_tutte_gadget {V E : Nat} (G : Pseudograph V E) (g f : Fin V → Nat)
    (hgf : ∀ v, g v ≤ f v ∧ f v ≤ G.degG v ∧ g v % 2 = f v % 2)
    (hL : LovaszCondition G g f) :
    TutteCondition (gadgetGraph G g f) := by
  let Gstar := gadgetGraph G g f
  apply Classical.byContradiction; intro hnot
  have hex_bad : ∃ U : Fin (gadN E f) → Bool, countFin U < oddCompCount Gstar U := by
    apply Classical.byContradiction; intro hnone
    apply hnot; intro U
    apply Classical.byContradiction; intro hlt
    exact hnone ⟨U, by dsimp only [Gstar] at *; omega⟩
  let surplus : (Fin (gadN E f) → Bool) → Nat := fun U => oddCompCount Gstar U - countFin U
  have hsurp_bnd : ∀ U, surplus U ≤ gadN E f := by
    intro U
    have hle : oddCompCount Gstar U ≤ countFin (fun _ : Fin (gadN E f) => true) :=
      countFin_le_of_imp _ _ (fun _ _ => rfl)
    rw [countFin_const_true] at hle
    exact Nat.le_trans (Nat.sub_le _ _) hle
  rcases exists_max_nat (fun _ => True) surplus (gadN E f) ⟨fun _ => false, trivial⟩
      (fun U _ => hsurp_bnd U) with ⟨U0, _, hmax0⟩
  rcases exists_min_nat (fun U => surplus U = surplus U0) countFin ⟨U0, rfl⟩ with ⟨U, hU_max_eq, hU_min⟩
  have hU_bad : countFin U < oddCompCount Gstar U := by
    rcases hex_bad with ⟨Ub, hUb⟩
    have h1 := hmax0 Ub trivial
    have hpos : 0 < surplus Ub := by simp only [surplus]; omega
    have hposU : 0 < surplus U := by omega
    simp only [surplus] at hposU; omega
  have hno_2comp : ∀ z : Fin (gadN E f), U z = true →
      ¬ ∃ c1 c2 : Fin (gadN E f), ∀ w : Fin (gadN E f), U w = false → Gstar.adj z w = true →
        Reachable Gstar U c1 w ∨ Reachable Gstar U c2 w := by
    intro z hz h2c
    let U' : Fin (gadN E f) → Bool := fun x => if x = z then false else U x
    have hrem : oddCompCount Gstar U ≤ oddCompCount Gstar U' + 1 :=
      oddCompCount_remove_one Gstar U z hz h2c
    have hU_cnt : countFin U = countFin U' + 1 := by
      rw [countFin_eq_sumFin, countFin_eq_sumFin]
      have h1 : sumFin (fun x : Fin (gadN E f) => if U x then 1 else 0) =
          sumFin (fun x : Fin (gadN E f) => (if U' x then 1 else 0) + (if z = x then 1 else 0)) := by
        apply sumFin_eq; intro x
        by_cases hxz : z = x
        · subst hxz; simp [U', hz]
        · have hne : x ≠ z := fun h => hxz h.symm
          cases hUx : U x <;> simp [U', hne, hUx, hxz]
      rw [h1, sumFin_add, sumFin_single_val]
    have hsurp_le : surplus U' ≤ surplus U := by rw [hU_max_eq]; exact hmax0 U' trivial
    have hsurp_ge : surplus U ≤ surplus U' := by simp only [surplus]; omega
    have hsurp_eq : surplus U' = surplus U0 := by omega
    have hmin_le : countFin U ≤ countFin U' := hU_min U' hsurp_eq
    omega
  rcases normBarrier_of_no_2comp G g f U hno_2comp with ⟨S, T, hb⟩
  have hcntU := normBarrier_countU G g f U S T hb
  have hodd := normBarrier_oddComp_le G g f hgf U S T hb
  have hLov := hL S T hb.disj
  change oddCompCount Gstar U ≤ _ at hodd
  omega

/-! ## Lovász's Parity `(g, f)`-Factor Theorem for Arbitrary Finite Pseudographs -/

end Pseudograph
