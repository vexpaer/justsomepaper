import QutritTraceNorm

open scoped BigOperators Matrix
namespace QutritWernerHolevo
set_option maxRecDepth 8192
set_option maxHeartbeats 0

/-- Weighted integer cross-slice contractions of the actual trace
coefficients. The factor 36 clears both Gram denominators. -/
def reCrossRaw (a b : Fin 8) : ℤ :=
  ∑ j : Fin 8,∑ k : Fin 8,
    (6/g j.val)*(6/g k.val)*hTraceReZ a j k*hTraceReZ b j k

def imCrossRaw (a b : Fin 8) : ℤ :=
  ∑ j : Fin 8,∑ k : Fin 8,
    (6/g j.val)*(6/g k.val)*hTraceImZ a j k*hTraceImZ b j k

/-- Sparse integer lookup tables for the real and imaginary trace tensors,
certified against `hTraceReZ` / `hTraceImZ` via `sumN` so off-diagonal
cross-slice certificates reduce in milliseconds instead of nested `Finset.sum`. -/
private def reTraceTable : ℕ → ℕ → ℕ → ℤ
  | 0, 0, 7 => 2
  | 0, 2, 4 => 1
  | 0, 3, 5 => 1
  | 0, 4, 2 => 1
  | 0, 5, 3 => 1
  | 0, 7, 0 => 2
  | 1, 1, 7 => 2
  | 1, 2, 5 => (-1)
  | 1, 3, 4 => 1
  | 1, 4, 3 => 1
  | 1, 5, 2 => (-1)
  | 1, 7, 1 => 2
  | 2, 0, 4 => 1
  | 2, 1, 5 => (-1)
  | 2, 2, 6 => 1
  | 2, 2, 7 => (-1)
  | 2, 4, 0 => 1
  | 2, 5, 1 => (-1)
  | 2, 6, 2 => 1
  | 2, 7, 2 => (-1)
  | 3, 0, 5 => 1
  | 3, 1, 4 => 1
  | 3, 3, 6 => 1
  | 3, 3, 7 => (-1)
  | 3, 4, 1 => 1
  | 3, 5, 0 => 1
  | 3, 6, 3 => 1
  | 3, 7, 3 => (-1)
  | 4, 0, 2 => 1
  | 4, 1, 3 => 1
  | 4, 2, 0 => 1
  | 4, 3, 1 => 1
  | 4, 4, 6 => (-1)
  | 4, 4, 7 => (-1)
  | 4, 6, 4 => (-1)
  | 4, 7, 4 => (-1)
  | 5, 0, 3 => 1
  | 5, 1, 2 => (-1)
  | 5, 2, 1 => (-1)
  | 5, 3, 0 => 1
  | 5, 5, 6 => (-1)
  | 5, 5, 7 => (-1)
  | 5, 6, 5 => (-1)
  | 5, 7, 5 => (-1)
  | 6, 2, 2 => 1
  | 6, 3, 3 => 1
  | 6, 4, 4 => (-1)
  | 6, 5, 5 => (-1)
  | 6, 6, 7 => 2
  | 6, 7, 6 => 2
  | 7, 0, 0 => 2
  | 7, 1, 1 => 2
  | 7, 2, 2 => (-1)
  | 7, 3, 3 => (-1)
  | 7, 4, 4 => (-1)
  | 7, 5, 5 => (-1)
  | 7, 6, 6 => 2
  | 7, 7, 7 => (-6)
  | _, _, _ => 0

private def imTraceTable : ℕ → ℕ → ℕ → ℤ
  | 0, 1, 6 => (-2)
  | 0, 2, 5 => (-1)
  | 0, 3, 4 => 1
  | 0, 4, 3 => (-1)
  | 0, 5, 2 => 1
  | 0, 6, 1 => 2
  | 1, 0, 6 => 2
  | 1, 2, 4 => (-1)
  | 1, 3, 5 => (-1)
  | 1, 4, 2 => 1
  | 1, 5, 3 => 1
  | 1, 6, 0 => (-2)
  | 2, 0, 5 => 1
  | 2, 1, 4 => 1
  | 2, 3, 6 => (-1)
  | 2, 3, 7 => (-3)
  | 2, 4, 1 => (-1)
  | 2, 5, 0 => (-1)
  | 2, 6, 3 => 1
  | 2, 7, 3 => 3
  | 3, 0, 4 => (-1)
  | 3, 1, 5 => 1
  | 3, 2, 6 => 1
  | 3, 2, 7 => 3
  | 3, 4, 0 => 1
  | 3, 5, 1 => (-1)
  | 3, 6, 2 => (-1)
  | 3, 7, 2 => (-3)
  | 4, 0, 3 => 1
  | 4, 1, 2 => (-1)
  | 4, 2, 1 => 1
  | 4, 3, 0 => (-1)
  | 4, 5, 6 => 1
  | 4, 5, 7 => (-3)
  | 4, 6, 5 => (-1)
  | 4, 7, 5 => 3
  | 5, 0, 2 => (-1)
  | 5, 1, 3 => (-1)
  | 5, 2, 0 => 1
  | 5, 3, 1 => 1
  | 5, 4, 6 => (-1)
  | 5, 4, 7 => 3
  | 5, 6, 4 => 1
  | 5, 7, 4 => (-3)
  | 6, 0, 1 => (-2)
  | 6, 1, 0 => 2
  | 6, 2, 3 => (-1)
  | 6, 3, 2 => 1
  | 6, 4, 5 => 1
  | 6, 5, 4 => (-1)
  | 7, 2, 3 => (-3)
  | 7, 3, 2 => 3
  | 7, 4, 5 => (-3)
  | 7, 5, 4 => 3
  | _, _, _ => 0

private def reTraceRaw (i j k : ℕ) : ℤ :=
  sumN 3 (fun a => sumN 3 (fun b => sumN 3 (fun c =>
    (br i a b*br j b c-bi i a b*bi j b c)*br k c a-
    (br i a b*bi j b c+bi i a b*br j b c)*bi k c a)))

private def imTraceRaw (i j k : ℕ) : ℤ :=
  sumN 3 (fun a => sumN 3 (fun b => sumN 3 (fun c =>
    (br i a b*br j b c-bi i a b*bi j b c)*bi k c a+
    (br i a b*bi j b c+bi i a b*br j b c)*br k c a)))

private def reTraceTableOk : Bool :=
  (List.range 8).all fun i =>
    (List.range 8).all fun j =>
      (List.range 8).all fun k =>
        decide (reTraceTable i j k = reTraceRaw i j k)

private def imTraceTableOk : Bool :=
  (List.range 8).all fun i =>
    (List.range 8).all fun j =>
      (List.range 8).all fun k =>
        decide (imTraceTable i j k = imTraceRaw i j k)

private theorem reTraceTableOk_eq_true : reTraceTableOk = true := by decide

private theorem imTraceTableOk_eq_true : imTraceTableOk = true := by decide

private theorem reTraceTable_eq_raw (i j k : Fin 8) :
    reTraceTable i.val j.val k.val=reTraceRaw i.val j.val k.val := by
  have h1 := List.all_eq_true.mp reTraceTableOk_eq_true i.val (List.mem_range.mpr i.isLt)
  have h2 := List.all_eq_true.mp h1 j.val (List.mem_range.mpr j.isLt)
  have h3 := List.all_eq_true.mp h2 k.val (List.mem_range.mpr k.isLt)
  exact of_decide_eq_true h3

private theorem imTraceTable_eq_raw (i j k : Fin 8) :
    imTraceTable i.val j.val k.val=imTraceRaw i.val j.val k.val := by
  have h1 := List.all_eq_true.mp imTraceTableOk_eq_true i.val (List.mem_range.mpr i.isLt)
  have h2 := List.all_eq_true.mp h1 j.val (List.mem_range.mpr j.isLt)
  have h3 := List.all_eq_true.mp h2 k.val (List.mem_range.mpr k.isLt)
  exact of_decide_eq_true h3

private theorem hTraceReZ_eq_table (i j k : Fin 8) :
    hTraceReZ i j k=reTraceTable i.val j.val k.val := by
  rw [reTraceTable_eq_raw]
  unfold reTraceRaw hTraceReZ
  simp_rw [sumN_eq_sum_fin]

private theorem hTraceImZ_eq_table (i j k : Fin 8) :
    hTraceImZ i j k=imTraceTable i.val j.val k.val := by
  rw [imTraceTable_eq_raw]
  unfold imTraceRaw hTraceImZ
  simp_rw [sumN_eq_sum_fin]

private def reCrossFast (a b : ℕ) : ℤ :=
  sumN 8 (fun j => sumN 8 (fun k =>
    (6/g j)*(6/g k)*reTraceTable a j k*reTraceTable b j k))

private def imCrossFast (a b : ℕ) : ℤ :=
  sumN 8 (fun j => sumN 8 (fun k =>
    (6/g j)*(6/g k)*imTraceTable a j k*imTraceTable b j k))

private theorem reCrossRaw_eq_fast (a b : Fin 8) :
    reCrossRaw a b=reCrossFast a.val b.val := by
  unfold reCrossRaw reCrossFast
  simp_rw [hTraceReZ_eq_table,sumN_eq_sum_fin]

private theorem imCrossRaw_eq_fast (a b : Fin 8) :
    imCrossRaw a b=imCrossFast a.val b.val := by
  unfold imCrossRaw imCrossFast
  simp_rw [hTraceImZ_eq_table,sumN_eq_sum_fin]

private def reCrossOffdiagOk : Bool :=
  (List.range 8).all fun a =>
    (List.range 8).all fun b =>
      if a = b then true else decide (reCrossFast a b = 0)

private def imCrossOffdiagOk : Bool :=
  (List.range 8).all fun a =>
    (List.range 8).all fun b =>
      if a = b then true else decide (imCrossFast a b = 0)

private theorem reCrossOffdiagOk_eq_true : reCrossOffdiagOk = true := by decide

private theorem imCrossOffdiagOk_eq_true : imCrossOffdiagOk = true := by decide

theorem reCrossRaw_offdiag (a b : Fin 8) (h : a≠b) :
    reCrossRaw a b=0 := by
  rw [reCrossRaw_eq_fast]
  have h1 := List.all_eq_true.mp reCrossOffdiagOk_eq_true a.val (List.mem_range.mpr a.isLt)
  have h2 := List.all_eq_true.mp h1 b.val (List.mem_range.mpr b.isLt)
  have hne : a.val ≠ b.val := fun heq => h (Fin.ext heq)
  simp only [hne, ↓reduceIte] at h2
  exact of_decide_eq_true h2

theorem imCrossRaw_offdiag (a b : Fin 8) (h : a≠b) :
    imCrossRaw a b=0 := by
  rw [imCrossRaw_eq_fast]
  have h1 := List.all_eq_true.mp imCrossOffdiagOk_eq_true a.val (List.mem_range.mpr a.isLt)
  have h2 := List.all_eq_true.mp h1 b.val (List.mem_range.mpr b.isLt)
  have hne : a.val ≠ b.val := fun heq => h (Fin.ext heq)
  simp only [hne, ↓reduceIte] at h2
  exact of_decide_eq_true h2

theorem cross_weight_real (j : Fin 8) :
    ((6/g j.val:ℤ):ℝ)=6/(g j.val:ℝ) := by
  fin_cases j <;> norm_num [g]

theorem normTraceRe_cross_first (a b : Fin 8) :
    (∑ j : Fin 8,∑ k : Fin 8,normTraceRe a j k*normTraceRe b j k)=
      if a=b then 5/6 else 0 := by
  by_cases h : a=b
  · subst b
    simpa [pow_two] using normTraceRe_slice a
  · simp only [h, ↓reduceIte]
    have hz := congrArg (fun z : ℤ => (z:ℝ)) (reCrossRaw_offdiag a b h)
    unfold reCrossRaw at hz
    push_cast at hz
    simp_rw [cross_weight_real] at hz
    have he : (∑ j : Fin 8,∑ k : Fin 8,normTraceRe a j k*normTraceRe b j k)=
      (normWeight a*normWeight b/36)*
        (∑ j : Fin 8,∑ k : Fin 8,
          (6/(g j.val:ℝ))*(6/(g k.val:ℝ))*(hTraceReZ a j k:ℝ)*(hTraceReZ b j k:ℝ)) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      rw [normTraceRe_eq,normTraceRe_eq]
      calc
        _ = normWeight a*normWeight b*normWeight j^2*normWeight k^2*
          (hTraceReZ a j k:ℝ)*(hTraceReZ b j k:ℝ) := by ring
        _ = _ := by
          simp only [normWeight_sq,div_eq_mul_inv]
          ring
    rw [he,hz,mul_zero]

theorem normTraceIm_cross_first (a b : Fin 8) :
    (∑ j : Fin 8,∑ k : Fin 8,normTraceIm a j k*normTraceIm b j k)=
      if a=b then 3/2 else 0 := by
  by_cases h : a=b
  · subst b
    simpa [pow_two] using normTraceIm_slice a
  · simp only [h, ↓reduceIte]
    have hz := congrArg (fun z : ℤ => (z:ℝ)) (imCrossRaw_offdiag a b h)
    unfold imCrossRaw at hz
    push_cast at hz
    simp_rw [cross_weight_real] at hz
    have he : (∑ j : Fin 8,∑ k : Fin 8,normTraceIm a j k*normTraceIm b j k)=
      (normWeight a*normWeight b/36)*
        (∑ j : Fin 8,∑ k : Fin 8,
          (6/(g j.val:ℝ))*(6/(g k.val:ℝ))*(hTraceImZ a j k:ℝ)*(hTraceImZ b j k:ℝ)) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      rw [normTraceIm_eq,normTraceIm_eq]
      calc
        _ = normWeight a*normWeight b*normWeight j^2*normWeight k^2*
          (hTraceImZ a j k:ℝ)*(hTraceImZ b j k:ℝ) := by ring
        _ = _ := by
          simp only [normWeight_sq,div_eq_mul_inv]
          ring
    rw [he,hz,mul_zero]

end QutritWernerHolevo
