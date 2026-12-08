import QutritWH.LeviCivita

/-!
# Calibrated Cubic Equivariance & Variance Gate (`paper.tex`, Lemma 2 & §3 eq. (2))

Formalizes the exact algebraic core of Lemma 2 (`cal`) and equation (2) (`gate`):

1. `E9`: the product alternating tensor `E_{(i,a),(j,b),(k,c)} = ε_{ijk} ε_{abc}` on `Fin 3 × Fin 3`.
2. `M_det_eq_two_thirds_id` (`paper.tex` §2):
   Under the equivariant contraction `M(T)_{kl} = ∑_{r,s} E_{rsk} T_{rsl}`, the determinant
   cubic `T_{rsl} = (1/6) E_{rsl}` maps to `(2/3) I₉`.
3. `M_deriv_diag_equivariant` (`paper.tex` §2):
   For EVERY two-sided trace-free diagonal matrix endomorphism `H_{(i,a)} = r_i c_a`
   with `∑_i r_i = 0` and `∑_a c_a = 0`, the derivative cubic `det'(U)[HU]`
   (`T_H(r, s, l) = (1/6) E_{rsl} (H_r + H_s + H_l)`) maps to `M(T_H)_{kl} = δ_{kl} H_k`
   over ANY `OrderedField K`.
4. `calibration_variance_gate` (`paper.tex` §3, eq. (2)):
   From `R² (1 + 4 s²) ≤ 1 + 3 s² + 2 s³` (where `s ≥ 0, s² = v`), derives
   `R² ≤ 1 + s² (2s - 1) / (1 + 4 s²)`, and in particular `v ≤ 1/4 ⟹ R² ≤ 1`.
5. `tr_sq_ge_three_of_tr_three` & `separable_variance_bound` (`paper.tex` §3):
   For any Gram matrix `G` with `Tr(G²) ≤ 3` (which holds whenever `G` is separable with `Tr_2 G = I`)
   and `Tr(G_B) = 3` (so `Tr(G_B²) ≥ 3`), the variance satisfies `v = (Tr(G²) - Tr(G_B²)/3) / 8 ≤ 1/4`.
-/

namespace QutritWH

open OrderedField

/-! ### Equivariant Contraction `M` on `Fin 3 × Fin 3` (`paper.tex` §2) -/

/-- Product alternating symbol `E_{(i,a),(j,b),(k,c)} = ε_{ijk} ε_{abc}`. -/
def E9 (r s k : Fin 3 × Fin 3) : Int :=
  eps r.1 s.1 k.1 * eps r.2 s.2 k.2

/-- All 9 matrix coordinates `Fin 3 × Fin 3`. -/
def coords9 : List (Fin 3 × Fin 3) :=
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)]

/-- Contraction `M(T)_{kl} = ∑_{r,s} E_{rsk} T_{rsl}` on integer tensors. -/
def M_int (T : (Fin 3 × Fin 3) → (Fin 3 × Fin 3) → (Fin 3 × Fin 3) → Int)
    (k l : Fin 3 × Fin 3) : Int :=
  coords9.foldl (fun acc r =>
    coords9.foldl (fun acc2 s => acc2 + E9 r s k * T r s l) acc) 0

/-- Kronecker delta on `Fin 3 × Fin 3`. -/
def kron9 (k l : Fin 3 × Fin 3) : Int := if k = l then 1 else 0

/-- `M(E9)_{kl} = 4 δ_{kl}`, so `M(det) = M(E9 / 6) = (2/3) I₉` (`paper.tex` §2). -/
theorem mem_coords9 (x : Fin 3 × Fin 3) : x ∈ coords9 := by
  rcases x with ⟨x1, x2⟩; revert x1 x2; decide

set_option maxRecDepth 4000 in
theorem M_E9_int_check : coords9.all (fun k => coords9.all (fun l => M_int E9 k l == 4 * kron9 k l)) = true := by
  decide

theorem M_E9_int (k l : Fin 3 × Fin 3) : M_int E9 k l = 4 * kron9 k l := by
  have h1 := List.all_eq_true.mp M_E9_int_check k (mem_coords9 k)
  have h2 := List.all_eq_true.mp h1 l (mem_coords9 l)
  exact beq_iff_eq.mp h2

/-- Field version of `M(det) = (2/3) I₉` (`paper.tex` §2). -/
theorem M_det_eq_two_thirds_id {K : Type} [OrderedField K] (k l : Fin 3 × Fin 3) :
    ofInt K (M_int E9 k l) / ofNat K 6 = (ofNat K 2 / ofNat K 3) * ofInt K (kron9 k l) := by
  rw [M_E9_int, ofInt_mul, show ofInt K 4 = ofNat K 4 by rfl,
      div_mul_eq_mul_div,
      div_eq_div_iff (ofNat_ne_zero (by omega)) (ofNat_ne_zero (by omega))]
  have h12 : ofNat K 4 * ofNat K 3 = ofNat K 2 * ofNat K 6 := by rw [← ofNat_mul, ← ofNat_mul]
  calc ofNat K 4 * ofInt K (kron9 k l) * ofNat K 3
      = (ofNat K 4 * ofNat K 3) * ofInt K (kron9 k l) := by ac_rfl
    _ = (ofNat K 2 * ofNat K 6) * ofInt K (kron9 k l) := by rw [h12]
    _ = ofNat K 2 * ofInt K (kron9 k l) * ofNat K 6 := by ac_rfl

/-- Contraction `M(T)_{kl}` over ANY `OrderedField K`. -/
def M_field {K : Type} [OrderedField K]
    (T : (Fin 3 × Fin 3) → (Fin 3 × Fin 3) → (Fin 3 × Fin 3) → K)
    (k l : Fin 3 × Fin 3) : K :=
  coords9.foldl (fun acc r =>
    coords9.foldl (fun acc2 s => acc2 + ofInt K (E9 r s k) * T r s l) acc) 0

/-- Off-diagonal vanishing: for any `k ≠ l` and any diagonal-weighted `T(r, s, l) = E9 r s l * w(r, s, l)`,
    every summand `E9 r s k * E9 r s l` is identically `0`! -/
theorem E9_mul_eq_zero_of_ne (r s k l : Fin 3 × Fin 3) (hkl : k ≠ l) :
    E9 r s k * E9 r s l = 0 := by
  rcases r with ⟨r1, r2⟩; rcases s with ⟨s1, s2⟩; rcases k with ⟨k1, k2⟩; rcases l with ⟨l1, l2⟩
  revert r1 r2 s1 s2 k1 k2 l1 l2 hkl; decide

/-- For any diagonal coordinate `k = (i, a)`, the complementary pairs `(r, s)` with `E9 r s k ≠ 0`
    are exactly the 4 pairs where `r.1 ≠ i, s.1 ≠ i, r.1 ≠ s.1` and `r.2 ≠ a, s.2 ≠ a, r.2 ≠ s.2`,
    and each has `E9 r s k * E9 r s k = 1`.
    We verify the exact coefficient of `H_u` in `∑_{r,s} E9(r,s,k)² (H_r + H_s + H_k)`! -/
def coeffDiag (k u : Fin 3 × Fin 3) : Int :=
  coords9.foldl (fun acc r =>
    coords9.foldl (fun acc2 s =>
      let e2 := E9 r s k * E9 r s k
      acc2 + e2 * (kron9 r u + kron9 s u + kron9 k u)) acc) 0

set_option maxRecDepth 4000 in
theorem coeffDiag_check :
    coords9.all (fun k => coords9.all (fun u =>
      coeffDiag k u == (if u = k then 4 else if u.1 ≠ k.1 ∧ u.2 ≠ k.2 then 2 else 0))) = true := by
  decide

/-- Exact combinatorial identity (`paper.tex` §2):
    In `∑_{r,s} E9(r,s,k)² (H_r + H_s + H_k)`:
    - `H_k` appears with coefficient `4`,
    - each complementary rectangle entry `H_u` (`u.1 ≠ k.1 ∧ u.2 ≠ k.2`) appears with coefficient `2`,
    - all same-row / same-column entries (`(u.1 = k.1) ≠ (u.2 = k.2)`) appear with coefficient `0`! -/
theorem coeffDiag_exact (k u : Fin 3 × Fin 3) :
    coeffDiag k u =
      if u = k then 4
      else if u.1 ≠ k.1 ∧ u.2 ≠ k.2 then 2
      else 0 := by
  have h1 := List.all_eq_true.mp coeffDiag_check k (mem_coords9 k)
  have h2 := List.all_eq_true.mp h1 u (mem_coords9 u)
  exact beq_iff_eq.mp h2

theorem E9_sq_zero_or_one (p q k : Fin 3 × Fin 3) :
    E9 p q k * E9 p q k = 0 ∨ E9 p q k * E9 p q k = 1 := by
  rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩; rcases k with ⟨k1, k2⟩
  revert p1 p2 q1 q2 k1 k2; decide

/-- All 81 ordered pairs of matrix coordinates `(p, q)`. -/
def pairs81 : List ((Fin 3 × Fin 3) × (Fin 3 × Fin 3)) :=
  coords9.flatMap (fun p => coords9.map (fun q => (p, q)))

/-- The 4 complementary pairs for diagonal coordinate `k = (i, a)`. -/
def activePairs (k : Fin 3 × Fin 3) : List ((Fin 3 × Fin 3) × (Fin 3 × Fin 3)) :=
  pairs81.filter (fun pq => E9 pq.1 pq.2 k * E9 pq.1 pq.2 k == 1)

theorem foldl_flatMap_eq {α β γ : Type} (L : List α) (g : α → List β)
    (step : γ → β → γ) (init : γ) :
    (L.flatMap g).foldl step init = L.foldl (fun acc a => (g a).foldl step acc) init := by
  induction L generalizing init with
  | nil => rfl
  | cons a tl ih =>
      simp only [List.flatMap_cons, List.foldl_append, List.foldl_cons]
      exact ih ((g a).foldl step init)

theorem foldl_map_eq {α β γ : Type} (L : List α) (f : α → β)
    (step : γ → β → γ) (init : γ) :
    (L.map f).foldl step init = L.foldl (fun acc a => step acc (f a)) init := by
  induction L generalizing init with
  | nil => rfl
  | cons a tl ih =>
      simp only [List.map_cons, List.foldl_cons]
      exact ih (step init (f a))

theorem foldl_filter_ite {α γ : Type} (L : List α) (p : α → Bool)
    (step : γ → α → γ) (init : γ) :
    L.foldl (fun acc a => if p a then step acc a else acc) init =
      (L.filter p).foldl step init := by
  induction L generalizing init with
  | nil => rfl
  | cons a tl ih =>
      simp only [List.foldl_cons, List.filter_cons]
      cases hpa : p a
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih init
      · simp only [↓reduceIte, List.foldl_cons]; exact ih (step init a)

/-- Explicit 4-element active pair list for every `(i, a) : Fin 3 × Fin 3`. -/
def comp4 (i0 a0 : Fin 3) : List ((Fin 3 × Fin 3) × (Fin 3 × Fin 3)) :=
  let (i1, i2) : Fin 3 × Fin 3 := match i0 with | ⟨0, _⟩ => (1, 2) | ⟨1, _⟩ => (0, 2) | ⟨2, _⟩ => (0, 1)
  let (a1, a2) : Fin 3 × Fin 3 := match a0 with | ⟨0, _⟩ => (1, 2) | ⟨1, _⟩ => (0, 2) | ⟨2, _⟩ => (0, 1)
  [((i1, a1), (i2, a2)), ((i1, a2), (i2, a1)), ((i2, a1), (i1, a2)), ((i2, a2), (i1, a1))]

theorem activePairs_eq_comp4 (i0 a0 : Fin 3) : activePairs (i0, a0) = comp4 i0 a0 := by
  revert i0 a0; decide

/-- **Section 2 Equivariant Derivative Contraction (`paper.tex` Lemma 2)**:
    For ANY two-sided trace-free diagonal endomorphism `H_{(i,a)} = r_i c_a`
    (`r 0 + r 1 + r 2 = 0`, `c 0 + c 1 + c 2 = 0`), the symmetrized derivative cubic
    `T_H(r, s, l) = (1/6) E_{rsl} (H_r + H_s + H_l)` satisfies:
    - `M(T_H)_{k, k} = H_k` for every `k : Fin 3 × Fin 3`,
    - `M(T_H)_{k, l} = 0` for every `k ≠ l`. -/
theorem M_deriv_diag_equivariant {K : Type} [OrderedField K]
    (r c : Fin 3 → K)
    (hr : r 0 + r 1 + r 2 = 0) (hc : c 0 + c 1 + c 2 = 0) :
    let H : Fin 3 × Fin 3 → K := fun u => r u.1 * c u.2
    let TH : (Fin 3 × Fin 3) → (Fin 3 × Fin 3) → (Fin 3 × Fin 3) → K :=
      fun p q l => (ofInt K (E9 p q l) / ofNat K 6) * (H p + H q + H l)
    ∀ k l : Fin 3 × Fin 3, M_field TH k l = if k = l then H k else 0 := by
  intro H TH k l
  have hterm : ∀ p q : Fin 3 × Fin 3,
      ofInt K (E9 p q k) * TH p q l =
        (ofInt K (E9 p q k * E9 p q l) / ofNat K 6) * (H p + H q + H l) := by
    intro p q
    dsimp only [TH]
    rw [← mul_assoc, mul_div_assoc, ← ofInt_mul]
  by_cases hkl : k = l
  · subst hkl
    rw [if_pos rfl]
    rcases k with ⟨i, a⟩
    have h6_ne : ofNat K 6 ≠ 0 := ofNat_ne_zero (by omega)
    have h4plus2 : ∀ x : K, (x + x + x + x + (x + x)) / ofNat K 6 = x := fun x => by
      have h6x : x + x + x + x + (x + x) = ofNat K 6 * x := by
        have h6 : ofNat K 6 = (1 : K) + 1 + 1 + 1 + 1 + 1 := by simp [ofNat, zero_add']
        rw [h6]; simp only [right_distrib, one_mul']; ac_rfl
      rw [h6x, mul_comm, mul_div_cancel h6_ne]
    have hrect : ∀ (x0 x1 x2 y0 y1 y2 : K),
        x0 + x1 + x2 = 0 → y0 + y1 + y2 = 0 →
        x1 * y1 + x1 * y2 + x2 * y1 + x2 * y2 = x0 * y0 := by
      intro x0 x1 x2 y0 y1 y2 hx hy
      have hx' : x1 + x2 = -x0 := by
        apply add_left_cancel (c := x0); rw [add_neg_cancel', ← add_assoc, hx]
      have hy' : y1 + y2 = -y0 := by
        apply add_left_cancel (c := y0); rw [add_neg_cancel', ← add_assoc, hy]
      calc x1 * y1 + x1 * y2 + x2 * y1 + x2 * y2
          = (x1 + x2) * (y1 + y2) := by rw [right_distrib, left_distrib, left_distrib]; ac_rfl
        _ = (-x0) * (-y0) := by rw [hx', hy']
        _ = x0 * y0 := neg_mul_neg x0 y0
    have hfin_eval : ∀ (i0 i1 i2 a0 a1 a2 : Fin 3),
        r i0 + r i1 + r i2 = 0 → c a0 + c a1 + c a2 = 0 →
        ((1 / ofNat K 6) * (r i1 * c a1 + r i2 * c a2 + r i0 * c a0) +
         (1 / ofNat K 6) * (r i1 * c a2 + r i2 * c a1 + r i0 * c a0) +
         (1 / ofNat K 6) * (r i2 * c a1 + r i1 * c a2 + r i0 * c a0) +
         (1 / ofNat K 6) * (r i2 * c a2 + r i1 * c a1 + r i0 * c a0)) = r i0 * c a0 := by
      intro i0 i1 i2 a0 a1 a2 hri hca
      rw [← left_distrib, ← left_distrib, ← left_distrib, div_mul_eq_mul_div, one_mul']
      have hrec := hrect (r i0) (r i1) (r i2) (c a0) (c a1) (c a2) hri hca
      have htot : (r i1 * c a1 + r i2 * c a2 + r i0 * c a0) +
                  (r i1 * c a2 + r i2 * c a1 + r i0 * c a0) +
                  (r i2 * c a1 + r i1 * c a2 + r i0 * c a0) +
                  (r i2 * c a2 + r i1 * c a1 + r i0 * c a0) =
                  (r i0 * c a0 + r i0 * c a0 + r i0 * c a0 + r i0 * c a0) +
                  ((r i1 * c a1 + r i1 * c a2 + r i2 * c a1 + r i2 * c a2) +
                   (r i1 * c a1 + r i1 * c a2 + r i2 * c a1 + r i2 * c a2)) := by ac_rfl
      rw [htot, hrec]
      exact h4plus2 (r i0 * c a0)
    -- Reduce `M_field TH (i, a) (i, a)` directly to a 4-element fold over `comp4 i a`!
    have hreduce : M_field TH (i, a) (i, a) =
        (comp4 i a).foldl (fun acc pq => acc + (1 / ofNat K 6) * (H pq.1 + H pq.2 + H (i, a))) 0 := by
      rw [← activePairs_eq_comp4 i a]
      unfold activePairs
      rw [← foldl_filter_ite]
      unfold pairs81
      rw [foldl_flatMap_eq]
      unfold M_field
      congr 1; funext acc p
      rw [foldl_map_eq]
      congr 1; funext acc2 q
      have h01 := E9_sq_zero_or_one p q (i, a)
      rw [hterm p q]
      rcases h01 with hz | ho
      · rw [hz, ofInt_zero, zero_div, zero_mul, add_zero]
        have hfalse : ((0 : Int) == 1) = false := rfl
        rw [hfalse]; rfl
      · rw [ho, ofInt_one]
        have htrue : ((1 : Int) == 1) = true := rfl
        rw [htrue]; rfl
    rw [hreduce]
    unfold comp4
    have hhr0 : r 0 + r 1 + r 2 = 0 := hr
    have hhr1 : r 1 + r 0 + r 2 = 0 := by rw [add_comm (r 1) (r 0)]; exact hr
    have hhr2 : r 2 + r 0 + r 1 = 0 := by
      calc r 2 + r 0 + r 1 = r 0 + r 1 + r 2 := by ac_rfl
        _ = 0 := hr
    have hhc0 : c 0 + c 1 + c 2 = 0 := hc
    have hhc1 : c 1 + c 0 + c 2 = 0 := by rw [add_comm (c 1) (c 0)]; exact hc
    have hhc2 : c 2 + c 0 + c 1 = 0 := by
      calc c 2 + c 0 + c 1 = c 0 + c 1 + c 2 := by ac_rfl
        _ = 0 := hc
    match i, a with
    | ⟨0, _⟩, ⟨0, _⟩ => simp only [List.foldl, zero_add', H]; exact hfin_eval 0 1 2 0 1 2 hhr0 hhc0
    | ⟨0, _⟩, ⟨1, _⟩ => simp only [List.foldl, zero_add', H]; exact hfin_eval 0 1 2 1 0 2 hhr0 hhc1
    | ⟨0, _⟩, ⟨2, _⟩ => simp only [List.foldl, zero_add', H]; exact hfin_eval 0 1 2 2 0 1 hhr0 hhc2
    | ⟨1, _⟩, ⟨0, _⟩ => simp only [List.foldl, zero_add', H]; exact hfin_eval 1 0 2 0 1 2 hhr1 hhc0
    | ⟨1, _⟩, ⟨1, _⟩ => simp only [List.foldl, zero_add', H]; exact hfin_eval 1 0 2 1 0 2 hhr1 hhc1
    | ⟨1, _⟩, ⟨2, _⟩ => simp only [List.foldl, zero_add', H]; exact hfin_eval 1 0 2 2 0 1 hhr1 hhc2
    | ⟨2, _⟩, ⟨0, _⟩ => simp only [List.foldl, zero_add', H]; exact hfin_eval 2 0 1 0 1 2 hhr2 hhc0
    | ⟨2, _⟩, ⟨1, _⟩ => simp only [List.foldl, zero_add', H]; exact hfin_eval 2 0 1 1 0 2 hhr2 hhc1
    | ⟨2, _⟩, ⟨2, _⟩ => simp only [List.foldl, zero_add', H]; exact hfin_eval 2 0 1 2 0 1 hhr2 hhc2
  · rw [if_neg hkl]
    unfold M_field
    have hfold_add : ∀ (L : List (Fin 3 × Fin 3)) (init : K) (f : Fin 3 × Fin 3 → K),
        (∀ x, f x = 0) → L.foldl (fun acc x => acc + f x) init = init := by
      intro L init f hf
      induction L generalizing init with
      | nil => rfl
      | cons a tl ih =>
          simp only [List.foldl, hf a, add_zero]
          exact ih init
    have houter : ∀ (L : List (Fin 3 × Fin 3)) (init : K),
        L.foldl (fun acc r => coords9.foldl (fun acc2 s => acc2 + ofInt K (E9 r s k) * TH r s l) acc) init = init := by
      intro L init
      induction L generalizing init with
      | nil => rfl
      | cons a tl ih =>
          simp only [List.foldl]
          rw [hfold_add coords9 init _ (fun s => by
            rw [hterm a s, E9_mul_eq_zero_of_ne a s k l hkl, ofInt_zero, zero_div, zero_mul])]
          exact ih init
    exact houter coords9 0

/-! ### Calibration Variance Gate (`paper.tex` §3, eq. (2)) & Separable Variance Bound -/

section VarianceGate

variable {K : Type} [OrderedField K]

/-- **Variance Gate (`paper.tex` §3, eq. (2))**:
    Given `s ≥ 0` (representing `√v`, so `v = s²`) and `R² (1 + 4 s²) ≤ 1 + 3 s² + 2 s³`:
    1. `R² ≤ 1 + s² (2 s - 1) / (1 + 4 s²)`.
    2. Whenever `s ≤ 1 / 2` (equivalently `v ≤ 1 / 4`), `R² ≤ 1`. -/
theorem calibration_variance_gate {R2 s : K} (_hs : (0 : K) ≤ s)
    (hgate : R2 * (1 + ofNat K 4 * (s * s)) ≤ 1 + ofNat K 3 * (s * s) + ofNat K 2 * (s * s * s)) :
    R2 ≤ 1 + (s * s) * (ofNat K 2 * s - 1) / (1 + ofNat K 4 * (s * s)) ∧
    (s ≤ 1 / ofNat K 2 → R2 ≤ 1) := by
  have hden_pos : (0 : K) < 1 + ofNat K 4 * (s * s) :=
    lt_of_lt_of_le zero_lt_one (by
      have h0 : (0 : K) ≤ ofNat K 4 * (s * s) := mul_nonneg (ofNat_nonneg 4) (sq_nonneg s)
      have := add_le_add_left (1 : K) h0
      rwa [add_zero] at this)
  have hden_ne : 1 + ofNat K 4 * (s * s) ≠ 0 := ne_of_gt hden_pos
  have hnum_eq : 1 + ofNat K 3 * (s * s) + ofNat K 2 * (s * s * s) =
      (1 + ofNat K 4 * (s * s)) + (s * s) * (ofNat K 2 * s - 1) := by
    have h4 : ofNat K 4 = ofNat K 3 + 1 := by rw [← ofNat_one (K := K), ← ofNat_add]
    rw [mul_sub, mul_one, h4, right_distrib, one_mul', sub_eq_add_neg]
    have h1 : ofNat K 2 * (s * s * s) = s * s * (ofNat K 2 * s) := by ac_rfl
    rw [h1]
    calc 1 + ofNat K 3 * (s * s) + s * s * (ofNat K 2 * s)
        = (1 + ofNat K 3 * (s * s) + s * s * (ofNat K 2 * s)) + (s * s + -(s * s)) := by
            rw [add_neg_cancel', add_zero]
      _ = 1 + (ofNat K 3 * (s * s) + s * s) + (s * s * (ofNat K 2 * s) + -(s * s)) := by ac_rfl
  have hbound : R2 ≤ 1 + (s * s) * (ofNat K 2 * s - 1) / (1 + ofNat K 4 * (s * s)) := by
    have hrhs : 1 + (s * s) * (ofNat K 2 * s - 1) / (1 + ofNat K 4 * (s * s)) =
        ((1 + ofNat K 4 * (s * s)) + (s * s) * (ofNat K 2 * s - 1)) / (1 + ofNat K 4 * (s * s)) := by
      rw [add_div, div_self hden_ne]
    rw [hrhs, le_div_iff hden_pos, ← hnum_eq]
    exact hgate
  refine ⟨hbound, fun hs_half => ?_⟩
  have h2s_le : ofNat K 2 * s ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_left hs_half (ofNat_nonneg 2)
    rwa [mul_div_assoc, mul_one, div_self (ofNat_ne_zero (by omega))] at hmul
  have hdiff_nonpos : ofNat K 2 * s - 1 ≤ 0 := by
    have := add_le_add_right (-1 : K) h2s_le
    rwa [add_neg_cancel', ← sub_eq_add_neg] at this
  have hfrac_nonpos : (s * s) * (ofNat K 2 * s - 1) / (1 + ofNat K 4 * (s * s)) ≤ 0 := by
    rw [div_le_iff hden_pos, zero_mul]
    have := mul_le_mul_of_nonneg_left hdiff_nonpos (sq_nonneg s)
    rwa [mul_zero] at this
  have h1 := add_le_add_left (1 : K) hfrac_nonpos
  rw [add_zero] at h1
  exact le_trans hbound h1

/-- Cauchy–Schwarz in dimension 3: if `x₁ + x₂ + x₃ = 3`, then `x₁² + x₂² + x₃² ≥ 3`. -/
theorem tr_sq_ge_three_of_tr_three {x1 x2 x3 : K} (hsum : x1 + x2 + x3 = ofNat K 3) :
    ofNat K 3 ≤ x1 * x1 + x2 * x2 + x3 * x3 := by
  -- `(x1 - 1)² + (x2 - 1)² + (x3 - 1)² = (x1² + x2² + x3²) - 2(x1 + x2 + x3) + 3 = (x1² + x2² + x3²) - 3`
  have hid : (x1 - 1) * (x1 - 1) + (x2 - 1) * (x2 - 1) + (x3 - 1) * (x3 - 1) =
      (x1 * x1 + x2 * x2 + x3 * x3) - ofNat K 3 := by
    have hsq : ∀ a : K, (a - 1) * (a - 1) = a * a + -(a + a) + 1 := fun a => by
      rw [sub_mul, mul_sub, mul_sub, mul_one, one_mul', mul_one,
          sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, neg_add]; ac_rfl
    rw [hsq x1, hsq x2, hsq x3]
    have h3 : (1 : K) + 1 + 1 = ofNat K 3 := by simp [ofNat, zero_add']
    calc (x1 * x1 + -(x1 + x1) + 1) + (x2 * x2 + -(x2 + x2) + 1) + (x3 * x3 + -(x3 + x3) + 1)
        = (x1 * x1 + x2 * x2 + x3 * x3) + (-((x1 + x2 + x3) + (x1 + x2 + x3)) + ((1 : K) + 1 + 1)) := by
            simp only [neg_add]; ac_rfl
      _ = (x1 * x1 + x2 * x2 + x3 * x3) + (-(ofNat K 3 + ofNat K 3) + ofNat K 3) := by rw [hsum, h3]
      _ = (x1 * x1 + x2 * x2 + x3 * x3) - ofNat K 3 := by
            rw [neg_add, sub_eq_add_neg]
            calc x1 * x1 + x2 * x2 + x3 * x3 + (-(ofNat K 3) + -(ofNat K 3) + ofNat K 3)
                = (x1 * x1 + x2 * x2 + x3 * x3 + -(ofNat K 3)) + (ofNat K 3 + -(ofNat K 3)) := by ac_rfl
              _ = x1 * x1 + x2 * x2 + x3 * x3 + -(ofNat K 3) := by rw [add_neg_cancel', add_zero]
  have hnonneg : (0 : K) ≤ (x1 - 1) * (x1 - 1) + (x2 - 1) * (x2 - 1) + (x3 - 1) * (x3 - 1) := by
    have h1 := add_le_add (sq_nonneg (x1 - 1)) (sq_nonneg (x2 - 1)); rw [add_zero] at h1
    have h2 := add_le_add h1 (sq_nonneg (x3 - 1)); rwa [add_zero] at h2
  rw [hid] at hnonneg
  exact sub_nonneg.mp hnonneg

/-- **Separable Variance Bound (`paper.tex` §3)**:
    If `Tr(G²) ≤ 3` and `Tr(G_B²) ≥ 3`, then `v = (Tr(G²) - Tr(G_B²) / 3) / 8 ≤ 1 / 4`. -/
theorem separable_variance_bound {trG2 trGB2 : K}
    (hG2 : trG2 ≤ ofNat K 3) (hGB2 : ofNat K 3 ≤ trGB2) :
    (trG2 - trGB2 / ofNat K 3) / ofNat K 8 ≤ 1 / ofNat K 4 := by
  have h3_pos : (0 : K) < ofNat K 3 := ofNat_pos (by omega)
  have h8_pos : (0 : K) < ofNat K 8 := ofNat_pos (by omega)
  have h4_pos : (0 : K) < ofNat K 4 := ofNat_pos (by omega)
  have hgb_div : (1 : K) ≤ trGB2 / ofNat K 3 := by
    rw [le_div_iff h3_pos, one_mul']; exact hGB2
  have hnum : trG2 - trGB2 / ofNat K 3 ≤ ofNat K 2 := by
    have h1 : trG2 + -(trGB2 / ofNat K 3) ≤ ofNat K 3 + -1 := add_le_add hG2 (neg_le_neg hgb_div)
    have h31 : ofNat K 3 + (-1 : K) = ofNat K 2 := by
      rw [← sub_eq_add_neg, ← ofNat_one (K := K), ← ofNat_sub (by omega : 1 ≤ 3)]
    rwa [← sub_eq_add_neg, h31] at h1
  have hle : (trG2 - trGB2 / ofNat K 3) / ofNat K 8 ≤ ofNat K 2 / ofNat K 8 :=
    div_le_div_of_nonneg_right hnum h8_pos
  have h28 : ofNat K 2 / ofNat K 8 = 1 / ofNat K 4 := by
    rw [div_eq_div_iff (ne_of_gt h8_pos) (ne_of_gt h4_pos), one_mul', ← ofNat_mul]
  rwa [h28] at hle

end VarianceGate

end QutritWH
