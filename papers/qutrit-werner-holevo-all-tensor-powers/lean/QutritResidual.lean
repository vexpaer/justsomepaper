import QutritRowPolar
import QutritCubicSplit
import QutritParity

open scoped BigOperators Matrix
open MeasureTheory
namespace QutritWernerHolevo
set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem rowLinear_add (w v : Fin 3 → ℂ) (U : U3) (a : Fin 3) :
    rowLinear (w+v) U a=rowLinear w U a+rowLinear v U a := by
  simp only [rowLinear,Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem rowLinear_single (i a : Fin 3) (U : U3) :
    rowLinear (Pi.single i (1:ℂ)) U a=(U:U3Matrix) i a := by
  classical
  unfold rowLinear
  simp [Pi.single_apply,ite_mul]

noncomputable def symRowProd (U : U3) (a b c r s t : Fin 3) : ℂ :=
  (U:U3Matrix) r a*(U:U3Matrix) s b*(U:U3Matrix) t c+
  (U:U3Matrix) s a*(U:U3Matrix) r b*(U:U3Matrix) t c+
  (U:U3Matrix) r a*(U:U3Matrix) t b*(U:U3Matrix) s c+
  (U:U3Matrix) t a*(U:U3Matrix) r b*(U:U3Matrix) s c+
  (U:U3Matrix) s a*(U:U3Matrix) t b*(U:U3Matrix) r c+
  (U:U3Matrix) t a*(U:U3Matrix) s b*(U:U3Matrix) r c

/-- Polarization over arbitrary (including repeated) row indices. -/
theorem symRowProd_polarize (U : U3) (a b c r s t : Fin 3) :
    star (U:U3Matrix).det*symRowProd U a b c r s t =
      twistLinearCubic (Pi.single r 1+Pi.single s 1+Pi.single t 1) U a b c-
      twistLinearCubic (Pi.single r 1+Pi.single s 1) U a b c-
      twistLinearCubic (Pi.single r 1+Pi.single t 1) U a b c-
      twistLinearCubic (Pi.single s 1+Pi.single t 1) U a b c+
      twistLinearCubic (Pi.single r 1) U a b c+
      twistLinearCubic (Pi.single s 1) U a b c+
      twistLinearCubic (Pi.single t 1) U a b c := by
  simp only [twistLinearCubic,rowLinear_add,rowLinear_single,symRowProd]
  ring

theorem symRowProd_quadratic_integral (a b c r s t i j p q : Fin 3) :
    (∫ U, star (U:U3Matrix).det*symRowProd U a b c r s t*
      star ((U:U3Matrix) i p)*(U:U3Matrix) j q ∂u3Haar)=0 := by
  let f := fun (w : Fin 3 → ℂ) (U : U3) => twistLinearCubic w U a b c*
    star ((U:U3Matrix) i p)*(U:U3Matrix) j q
  have hint (w : Fin 3 → ℂ) : Integrable (f w) u3Haar :=
    (((twistLinearCubic_continuous w a b c).mul (u3_entry_continuous i p).star).mul
      (u3_entry_continuous j q)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  let x : Fin 3 → ℂ := Pi.single r 1
  let y : Fin 3 → ℂ := Pi.single s 1
  let z : Fin 3 → ℂ := Pi.single t 1
  have he : (fun U : U3 => star (U:U3Matrix).det*symRowProd U a b c r s t*
      star ((U:U3Matrix) i p)*(U:U3Matrix) j q) =
      f (x+y+z)-f (x+y)-f (x+z)-f (y+z)+f x+f y+f z := by
    funext U
    rw [symRowProd_polarize]
    simp only [f,x,y,z,Pi.sub_apply,Pi.add_apply]
    ring
  rw [he]
  have h1 := (hint (x+y+z)).sub (hint (x+y))
  have h2 := h1.sub (hint (x+z))
  have h3 := h2.sub (hint (y+z))
  have h4 := h3.add (hint x)
  have h5 := h4.add (hint y)
  rw [integral_add' h5 (hint z),integral_add' h4 (hint y),integral_add' h3 (hint x),
    integral_sub' h2 (hint (y+z)),integral_sub' h1 (hint (x+z)),
    integral_sub' (hint (x+y+z)) (hint (x+y))]
  simp only [f,twistLinearCubic_quadratic_integral]
  ring

/-- A generic symmetric coefficient tensor annihilates the antisymmetric
part of a row product. This is a finite summation identity. -/
theorem symmetric_weight_six {ι : Type*} [Fintype ι]
    (T F : ι → ι → ι → ℂ)
    (h12 : ∀ r s t, T r s t=T s r t)
    (h23 : ∀ r s t, T r s t=T r t s) :
    (∑ r,∑ s,∑ t,T r s t*(F r s t+F s r t+F r t s+
      F t r s+F s t r+F t s r)) =
      6*(∑ r,∑ s,∑ t,T r s t*F r s t) := by
  have swap12 (G : ι → ι → ι → ℂ) :
      (∑ r,∑ s,∑ t,T r s t*G s r t)=∑ r,∑ s,∑ t,T r s t*G r s t := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro t _
    rw [h12 s r t]
  have swap23 (G : ι → ι → ι → ℂ) :
      (∑ r,∑ s,∑ t,T r s t*G r t s)=∑ r,∑ s,∑ t,T r s t*G r s t := by
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro t _
    rw [h23 r t s]
  have h132 := swap23 F
  have h213 := swap12 F
  have h312 := swap12 (fun r s t => F t s r)
  have h231 := swap23 (fun r s t => F s r t)
  have h321 := swap12 (fun r s t => F r t s)
  have h321' := swap23 (fun r s t => F t r s)
  simp only [mul_add,Finset.sum_add_distrib]
  -- Express each permutation as a product of the two adjacent swaps.
  rw [h213,h132]
  have hp312 : (∑ r,∑ s,∑ t,T r s t*F t r s)=
      ∑ r,∑ s,∑ t,T r s t*F r s t := by
    calc
      _ = ∑ r,∑ s,∑ t,T r s t*F s r t :=
        swap23 (fun r s t => F s r t)
      _ = _ := h213
  have hp231 : (∑ r,∑ s,∑ t,T r s t*F s t r)=
      ∑ r,∑ s,∑ t,T r s t*F r s t := by
    calc
      _ = ∑ r,∑ s,∑ t,T r s t*F r t s :=
        swap12 (fun r s t => F r t s)
      _ = _ := h132
  have hp321 : (∑ r,∑ s,∑ t,T r s t*F t s r)=
      ∑ r,∑ s,∑ t,T r s t*F r s t := by
    calc
      _ = ∑ r,∑ s,∑ t,T r s t*F t r s :=
        swap12 (fun r s t => F t r s)
      _ = _ := hp312
  rw [hp312,hp231,hp321]
  ring

noncomputable def cubicEval (T : CubicCoeffs) (U : U3Matrix) : ℂ :=
  ∑ r : Coord,∑ s : Coord,∑ t : Coord,T r s t*U r.1 r.2*U s.1 s.2*U t.1 t.2

theorem cubic_kernel_row12 (T : CubicCoeffs) (hT : CubicSymmetric T)
    (hM : cubicContract T=0) (r s t a b c : Fin 3) :
    T (r,a) (s,b) (t,c)=T (s,a) (r,b) (t,c) := by
  rw [cubicContract_kernel_separate T hT hM (r,a) (s,b) (t,c),hT.1]

theorem cubic_kernel_row23 (T : CubicCoeffs) (hT : CubicSymmetric T)
    (hM : cubicContract T=0) (r s t a b c : Fin 3) :
    T (r,a) (s,b) (t,c)=T (r,a) (t,b) (s,c) := by
  rw [cubicContract_kernel_separate23 T hT hM (r,a) (s,b) (t,c),hT.2]

/-- For each fixed triple of columns, all separately symmetric cubic
coefficients are orthogonal to every matrix quadratic. -/
theorem cubic_kernel_columns_quadratic_integral (T : CubicCoeffs)
    (hT : CubicSymmetric T) (hM : cubicContract T=0)
    (a b c i j p q : Fin 3) :
    (∫ U, star (U:U3Matrix).det*
      (∑ r : Fin 3,∑ s : Fin 3,∑ t : Fin 3,
        T (r,a) (s,b) (t,c)*(U:U3Matrix) r a*(U:U3Matrix) s b*(U:U3Matrix) t c)*
      star ((U:U3Matrix) i p)*(U:U3Matrix) j q ∂u3Haar)=0 := by
  let f := fun U : U3 => star (U:U3Matrix).det*
      (∑ r : Fin 3,∑ s : Fin 3,∑ t : Fin 3,
        T (r,a) (s,b) (t,c)*(U:U3Matrix) r a*(U:U3Matrix) s b*(U:U3Matrix) t c)*
      star ((U:U3Matrix) i p)*(U:U3Matrix) j q
  let g := fun (r s t : Fin 3) (U : U3) => T (r,a) (s,b) (t,c)*
    (star (U:U3Matrix).det*symRowProd U a b c r s t*
      star ((U:U3Matrix) i p)*(U:U3Matrix) j q)
  have he : (fun U : U3 => 6*f U)=fun U => ∑ r : Fin 3,∑ s : Fin 3,∑ t : Fin 3,g r s t U := by
    funext U
    have h := symmetric_weight_six (fun r s t => T (r,a) (s,b) (t,c))
      (fun r s t => (U:U3Matrix) r a*(U:U3Matrix) s b*(U:U3Matrix) t c)
      (fun r s t => cubic_kernel_row12 T hT hM r s t a b c)
      (fun r s t => cubic_kernel_row23 T hT hM r s t a b c)
    let d := star (U:U3Matrix).det*star ((U:U3Matrix) i p)*(U:U3Matrix) j q
    have hsum : (∑ r : Fin 3,∑ s : Fin 3,∑ t : Fin 3,
      T (r,a) (s,b) (t,c)*symRowProd U a b c r s t)=
      6*(∑ r : Fin 3,∑ s : Fin 3,∑ t : Fin 3,
        T (r,a) (s,b) (t,c)*((U:U3Matrix) r a*(U:U3Matrix) s b*(U:U3Matrix) t c)) := h
    calc
      _ = d*(6*(∑ r : Fin 3,∑ s : Fin 3,∑ t : Fin 3,
        T (r,a) (s,b) (t,c)*((U:U3Matrix) r a*(U:U3Matrix) s b*(U:U3Matrix) t c))) := by
        change 6*f U=_
        have hf : (∑ r : Fin 3,∑ s : Fin 3,∑ t : Fin 3,
          T (r,a) (s,b) (t,c)*(U:U3Matrix) r a*(U:U3Matrix) s b*(U:U3Matrix) t c)=
          ∑ r : Fin 3,∑ s : Fin 3,∑ t : Fin 3,
          T (r,a) (s,b) (t,c)*((U:U3Matrix) r a*(U:U3Matrix) s b*(U:U3Matrix) t c) := by
            apply Finset.sum_congr rfl
            intro r _
            apply Finset.sum_congr rfl
            intro s _
            apply Finset.sum_congr rfl
            intro t _
            ring
        unfold f
        rw [hf]
        dsimp only [d]
        ring
      _ = d*(∑ r : Fin 3,∑ s : Fin 3,∑ t : Fin 3,
          T (r,a) (s,b) (t,c)*symRowProd U a b c r s t) := by rw [hsum]
      _ = _ := by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r _
        apply Finset.sum_congr rfl
        intro s _
        apply Finset.sum_congr rfl
        intro t _
        change d*(T (r,a) (s,b) (t,c)*symRowProd U a b c r s t)=g r s t U
        dsimp only [d,g]
        ring
  have hc (r s t : Fin 3) : Continuous (g r s t) := by
    have hp (r s t : Fin 3) : Continuous (fun U : U3 =>
      (U:U3Matrix) r a*(U:U3Matrix) s b*(U:U3Matrix) t c) :=
      ((u3_entry_continuous r a).mul (u3_entry_continuous s b)).mul (u3_entry_continuous t c)
    have hs : Continuous (fun U : U3 => symRowProd U a b c r s t) :=
      ((((hp r s t).add (hp s r t)).add (hp r t s)).add (hp t r s)).add (hp s t r) |>.add (hp t s r)
    exact continuous_const.mul (((u3_det_continuous.star.mul hs).mul
      (u3_entry_continuous i p).star).mul (u3_entry_continuous j q))
  have hi (r s t : Fin 3) : Integrable (g r s t) u3Haar :=
    (hc r s t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hzero : (∫ U, ∑ r : Fin 3,∑ s : Fin 3,∑ t : Fin 3,g r s t U ∂u3Haar)=0 := by
    rw [integral_finsetSum]
    · apply Finset.sum_eq_zero
      intro r _
      rw [integral_finsetSum]
      · apply Finset.sum_eq_zero
        intro s _
        rw [integral_finsetSum]
        · apply Finset.sum_eq_zero
          intro t _
          change (∫ U, T (r,a) (s,b) (t,c)*(star (U:U3Matrix).det*symRowProd U a b c r s t*star ((U:U3Matrix) i p)*(U:U3Matrix) j q) ∂u3Haar)=0
          rw [integral_const_mul]
          have h := symRowProd_quadratic_integral a b c r s t i j p q
          exact mul_eq_zero_of_right _ h
        · exact fun t _ => hi r s t
      · intro s _
        exact integrable_finsetSum _ (fun t _ => hi r s t)
    · intro r _
      exact integrable_finsetSum _ (fun s _ => integrable_finsetSum _ (fun t _ => hi r s t))
  rw [← he,integral_const_mul] at hzero
  change (∫ U, f U ∂u3Haar)=0
  exact (mul_eq_zero.mp hzero).resolve_left (by norm_num)

/-- The actual separately symmetric kernel of the epsilon contraction
is Haar-orthogonal to the full quadratic matrix coefficient space. -/
theorem cubic_kernel_quadratic_integral (T : CubicCoeffs)
    (hT : CubicSymmetric T) (hM : cubicContract T=0) (i j p q : Fin 3) :
    (∫ U, star (U:U3Matrix).det*cubicEval T U*
      star ((U:U3Matrix) i p)*(U:U3Matrix) j q ∂u3Haar)=0 := by
  let f := fun a b c : Fin 3 => fun U : U3 => star (U:U3Matrix).det*
      (∑ r : Fin 3,∑ s : Fin 3,∑ t : Fin 3,
        T (r,a) (s,b) (t,c)*(U:U3Matrix) r a*(U:U3Matrix) s b*(U:U3Matrix) t c)*
      star ((U:U3Matrix) i p)*(U:U3Matrix) j q
  have he : (fun U : U3 => star (U:U3Matrix).det*cubicEval T U*
      star ((U:U3Matrix) i p)*(U:U3Matrix) j q)=
      fun U => ∑ a : Fin 3,∑ b : Fin 3,∑ c : Fin 3,f a b c U := by
    funext U
    unfold cubicEval f
    simp only [Fintype.sum_prod_type]
    rw [sum_reorder_last]
    simp only [Finset.mul_sum,Finset.sum_mul]
  have hc (a b c : Fin 3) : Continuous (f a b c) := by
    unfold f
    apply Continuous.mul
    · apply Continuous.mul
      · apply Continuous.mul u3_det_continuous.star
        apply continuous_finsetSum
        intro r _
        apply continuous_finsetSum
        intro s _
        apply continuous_finsetSum
        intro t _
        exact (((continuous_const.mul (u3_entry_continuous r a)).mul
          (u3_entry_continuous s b)).mul (u3_entry_continuous t c))
      · exact (u3_entry_continuous i p).star
    · exact u3_entry_continuous j q
  have hi (a b c : Fin 3) : Integrable (f a b c) u3Haar :=
    (hc a b c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [he,integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro a _
    rw [integral_finsetSum]
    · apply Finset.sum_eq_zero
      intro b _
      rw [integral_finsetSum]
      · exact Finset.sum_eq_zero (fun c _ => cubic_kernel_columns_quadratic_integral T hT hM a b c i j p q)
      · exact fun c _ => hi a b c
    · intro b _
      exact integrable_finsetSum _ (fun c _ => hi a b c)
  · intro a _
    exact integrable_finsetSum _ (fun b _ => integrable_finsetSum _ (fun c _ => hi a b c))

end QutritWernerHolevo
