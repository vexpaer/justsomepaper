module

public import C1HopfFourSamples

@[expose] public section

namespace KiteDynamics
open Finset MvPolynomial
open scoped BigOperators

def c1HomogeneousWords (d : ℕ) : List C1Powers :=
  (c1PowerList (fun _ => d)).filter (fun e => decide (∑ j, e j = d))

private theorem c1_mem_homogeneous_words (e : C1Powers) (d : ℕ) :
    e ∈ c1HomogeneousWords d ↔ ∑ j, e j = d := by
  simp only [c1HomogeneousWords,List.mem_filter,decide_eq_true_eq]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  apply (C1JetTerm.list_mem_iff _ _).mpr
  intro i
  exact (single_le_sum (f := fun j => e j) (fun j _ => Nat.zero_le (e j)) (mem_univ i)).trans_eq h

private theorem c1_homogeneous_words_nodup (d : ℕ) : (c1HomogeneousWords d).Nodup := by
  have h : (c1PowerList (fun _ : Fin 4 => d)).Nodup :=
    (List.nodup_range.product (List.nodup_range.product
      (List.nodup_range.product List.nodup_range))).map
      (by
        intro a b h
        exact Prod.ext (congrFun h 0)
          (Prod.ext (congrFun h 1) (Prod.ext (congrFun h 2) (congrFun h 3))))
  exact h.filter _

theorem c1_homogeneous_monomial_sum {P : C1Poly} {d : ℕ} (hP : P.IsHomogeneous d) :
    P = ∑ u ∈ (c1HomogeneousWords d).toFinset,
      monomial (c1PowerFinsupp u) (P.coeff (c1PowerFinsupp u)) := by
  classical
  ext e
  let u : C1Powers := fun j => e j
  have hu : c1PowerFinsupp u = e := by ext j; rfl
  have hu' {a : C1Powers} (h : c1PowerFinsupp a = e) : a = u := by
    rw [←hu] at h
    exact Finsupp.equivFunOnFinite.symm.injective h
  rw [coeff_sum]
  by_cases hmem : u ∈ (c1HomogeneousWords d).toFinset
  · rw [sum_eq_single_of_mem u hmem]
    · simp [hu]
    · intro a _ ha
      rw [coeff_monomial,ite_eq_right (fun H => ha (hu' H))]
  · have hnot : e ∉ P.support := by
      intro he
      have hd := hP.degree_eq_sum_deg_support he
      change d = Finsupp.sum e (fun _ n => n) at hd
      rw [Finsupp.sum_fintype _ _ (by simp)] at hd
      exact hmem (List.mem_toFinset.mpr ((c1_mem_homogeneous_words u d).mpr hd.symm))
    rw [notMem_support_iff.mp hnot]
    symm
    apply Finset.sum_eq_zero
    intro a ha
    rw [coeff_monomial,ite_eq_right]
    intro H
    exact hmem (hu' H ▸ ha)

theorem c1_homogeneous_eval_sum {P : C1Poly} {d : ℕ} (hP : P.IsHomogeneous d)
    (z : C1Phase) :
    eval z P = ∑ u ∈ (c1HomogeneousWords d).toFinset,
      P.coeff (c1PowerFinsupp u) * ∏ j, z j ^ u j := by
  conv_lhs => rw [c1_homogeneous_monomial_sum hP]
  simp only [map_sum,eval_monomial]
  apply sum_congr rfl
  intro u _
  rw [Finsupp.prod_fintype _ _ (by simp)]
  rfl

theorem c1_eval_pderiv_monomial (z : C1Phase) (e : C1Powers) (a : ℝ) (j : Fin 4) :
    eval z (pderiv j (monomial (c1PowerFinsupp e) a)) =
      a * (e j : ℝ) * ∏ i, z i ^ (e i - if i = j then 1 else 0) := by
  rw [pderiv_monomial,eval_monomial,Finsupp.prod_fintype _ _ (by simp)]
  congr 1

  apply Finset.prod_congr rfl
  intro i _
  simp [Finsupp.tsub_apply,Finsupp.single_apply,eq_comm]


theorem c1_homogeneous_eval_pderiv_sum {P : C1Poly} {d : ℕ} (hP : P.IsHomogeneous d)
    (z : C1Phase) (j : Fin 4) :
    eval z (pderiv j P) = ∑ u ∈ (c1HomogeneousWords d).toFinset,
      P.coeff (c1PowerFinsupp u) * (u j : ℝ) *
        ∏ i, z i ^ (u i - if i = j then 1 else 0) := by
  conv_lhs => rw [c1_homogeneous_monomial_sum hP]
  simp only [map_sum,c1_eval_pderiv_monomial]


open C1Intervals

def c1BoxPoint (q : ℚ) : Option Box := some ((Box.point q).roundOut)

theorem c1_box_point_sound (q : ℚ) : C1BoxSound (c1BoxPoint q) (q : ℝ) := by
  intro r h
  have hr : (Box.point q).roundOut = r := Option.some.inj h
  subst r
  exact Box.roundOut_sound (Box.point_sound q)

def c1BoxPow (a : Option Box) : ℕ → Option Box
  | 0 => c1BoxPoint 1
  | n+1 => c1BoxMul (c1BoxPow a n) a

theorem c1_box_pow_sound {a : Option Box} {x : ℝ} (ha : C1BoxSound a x) (n : ℕ) :
    C1BoxSound (c1BoxPow a n) (x^n) := by
  induction n with
  | zero => simpa [c1BoxPow] using c1_box_point_sound 1
  | succ n ih => simpa only [c1BoxPow,pow_succ] using c1_box_mul_sound ih ha

def c1BoxProd (xs : List (Option Box)) : Option Box := xs.foldr c1BoxMul (c1BoxPoint 1)

theorem c1_box_prod_fin_sound {n : ℕ} (f : Fin n → Option Box) (g : Fin n → ℝ)
    (h : ∀ i, C1BoxSound (f i) (g i)) :
    C1BoxSound (c1BoxProd (List.ofFn f)) (∏ i, g i) := by
  have aux (xs : List (Fin n)) : C1BoxSound (c1BoxProd (xs.map f)) (xs.map g).prod := by
    induction xs with
    | nil =>
      change C1BoxSound (c1BoxPoint 1) 1
      simpa using c1_box_point_sound 1
    | cons i is ih =>
      change C1BoxSound (c1BoxMul (f i) (c1BoxProd (is.map f))) (g i * (is.map g).prod)
      exact c1_box_mul_sound (h i) ih
  simpa only [List.map_ofFn,Function.comp_id,List.prod_ofFn] using aux (List.ofFn id)

private theorem c1_homogeneous_sum_list (d : ℕ) (f : C1Powers → ℝ) :
    ((c1HomogeneousWords d).map f).sum = ∑ u ∈ (c1HomogeneousWords d).toFinset, f u := by
  rw [Finset.sum_list_map_count]
  apply sum_congr rfl
  intro u hu
  rw [List.count_eq_one_of_mem (c1_homogeneous_words_nodup d) (List.mem_toFinset.mp hu),one_nsmul]

def c1EvalMonomialBox (z : Fin 4 → Option Box) (e : C1Powers) : Option Box :=
  c1BoxProd (List.ofFn fun i => c1BoxPow (z i) (e i))

theorem c1_eval_monomial_box_sound {z : Fin 4 → Option Box} {v : C1Phase}
    (hv : ∀ i, C1BoxSound (z i) (v i)) (e : C1Powers) :
    C1BoxSound (c1EvalMonomialBox z e) (∏ i, v i ^ e i) :=
  c1_box_prod_fin_sound _ _ fun i => c1_box_pow_sound (hv i) (e i)

def c1EvalHomogeneousBox (d : ℕ) (coef : C1Powers → Option Box)
    (z : Fin 4 → Option Box) : Option Box :=
  c1BoxSum ((c1HomogeneousWords d).map fun e => c1BoxMul (coef e) (c1EvalMonomialBox z e))

theorem c1_eval_homogeneous_box_sound {P : C1Poly} {d : ℕ} (hP : P.IsHomogeneous d)
    {coef : C1Powers → Option Box} {z : Fin 4 → Option Box} {v : C1Phase}
    (hc : ∀ e ∈ c1HomogeneousWords d, C1BoxSound (coef e) (P.coeff (c1PowerFinsupp e)))
    (hv : ∀ i, C1BoxSound (z i) (v i)) :
    C1BoxSound (c1EvalHomogeneousBox d coef z) (eval v P) := by
  rw [c1_homogeneous_eval_sum hP,←c1_homogeneous_sum_list]
  exact c1_box_sum_map_sound _ _ _ (fun e he =>
    c1_box_mul_sound (hc e he) (c1_eval_monomial_box_sound hv e))

def c1EvalHomogeneousPDerivBox (d : ℕ) (coef : C1Powers → Option Box)
    (z : Fin 4 → Option Box) (j : Fin 4) : Option Box :=
  c1BoxSum ((c1HomogeneousWords d).map fun e =>
    c1BoxMul (c1BoxMul (coef e) (c1BoxPoint (e j)))
      (c1EvalMonomialBox z (fun i => e i - if i = j then 1 else 0)))

theorem c1_eval_homogeneous_pderiv_box_sound {P : C1Poly} {d : ℕ} (hP : P.IsHomogeneous d)
    {coef : C1Powers → Option Box} {z : Fin 4 → Option Box} {v : C1Phase}
    (hc : ∀ e ∈ c1HomogeneousWords d, C1BoxSound (coef e) (P.coeff (c1PowerFinsupp e)))
    (hv : ∀ i, C1BoxSound (z i) (v i)) (j : Fin 4) :
    C1BoxSound (c1EvalHomogeneousPDerivBox d coef z j) (eval v (pderiv j P)) := by
  rw [c1_homogeneous_eval_pderiv_sum hP,←c1_homogeneous_sum_list]
  apply c1_box_sum_map_sound
  intro e he
  apply c1_box_mul_sound
  · apply c1_box_mul_sound (hc e he)
    simpa using c1_box_point_sound (e j)
  · exact c1_eval_monomial_box_sound hv _

end KiteDynamics

