/-
  VLBMConjecture/TwoDimRigidity.lean
  Theorem 4: 2D Symmetrizer-Space Rigidity in D2Q3 and D2Q4.
  - D2Q3: Exact A1_D2Q3, A2_D2Q3 matrices and 1D symmetrizer P_D2Q3;
    simultaneous symmetrization for all (lam, a, b, g1, g2) and SPD on the equilateral triangle.
  - D2Q4: Exact A1_D2Q4, A2_D2Q4 matrices and 1D symmetrizer P_D2Q4;
    simultaneous symmetrization for all (lam, a, b, g1, g2) (including omega = 2)
    and exact Sylvester minors M1..M4 proving P_D2Q4.IsSPD <-> (4*a^2 < lam^2 /\ 4*b^2 < lam^2).
-/
import VLBMConjecture.D1Q3Counterexample
namespace VLBMConjecture
section TwoDimRigidity
variable {K : Type} [OrderedField K]
/-! ### Part A: D2Q3 -/
def A1_D2Q3 (lam a b g1 g2 : K) : Mat3 K where
  m00 := a
  m01 := g1
  m02 := fzero
  m10 := g1 *f (-f (a *f a) +f a *f lam /f intToF 2 +f lam *f lam /f intToF 2)
  m11 := g2 *f (-f a +f lam /f intToF 2)
  m12 := fzero
  m20 := b *f g1 *f (-f (intToF 2 *f a) -f lam) /f intToF 2
  m21 := -f (b *f g2)
  m22 := -f (g2 *f lam /f intToF 2)
def A2_D2Q3 (lam a b g1 g2 : K) : Mat3 K where
  m00 := b
  m01 := fzero
  m02 := g1
  m10 := -f (b *f g1 *f (intToF 2 *f a +f lam) /f intToF 2)
  m11 := fzero
  m12 := g2 *f (-f a -f lam /f intToF 2)
  m20 := g1 *f (-f (a *f lam /f intToF 2) -f b *f b +f lam *f lam /f intToF 2)
  m21 := -f (g2 *f lam /f intToF 2)
  m22 := -f (b *f g2)
def P_D2Q3 (lam a b : K) : Mat3 K where
  m00 := lam *f (intToF 2 *f a +f lam) *f (a *f a -f intToF 2 *f a *f lam -f intToF 3 *f (b *f b) +f lam *f lam)
  m01 := fzero
  m02 := fzero
  m10 := fzero
  m11 := -f (intToF 2 *f (a *f lam +f intToF 2 *f (b *f b) -f lam *f lam))
  m12 := intToF 2 *f b *f (intToF 2 *f a +f lam)
  m20 := fzero
  m21 := intToF 2 *f b *f (intToF 2 *f a +f lam)
  m22 := -f (intToF 2 *f (a -f lam) *f (intToF 2 *f a +f lam))
/-- P_D2Q3 is symmetric. -/
theorem p_d2q3_isSym (lam a b : K) : (P_D2Q3 lam a b).IsSym :=
  ⟨rfl, rfl, rfl⟩
/-- P_D2Q3 simultaneously symmetrizes A1_D2Q3 and A2_D2Q3 for ALL lam, a, b, g1, g2. -/
theorem p_d2q3_simultaneous_symmetrizer (lam a b g1 g2 : K) :
    ((P_D2Q3 lam a b).mul (A1_D2Q3 lam a b g1 g2)).IsSym ∧
    ((P_D2Q3 lam a b).mul (A2_D2Q3 lam a b g1 g2)).IsSym := by
  have h2_ne : (intToF 2 : K) ≠ fzero := pos_ne_zero_f (natToF_pos (by omega : 0 < 2))
  let h := finv (intToF 2 : K)
  have h2h : intToF 2 *f h = fone := mul_inv_cancel_f h2_ne
  let P := P_D2Q3 lam a b
  let A1 := A1_D2Q3 lam a b g1 g2
  let A2 := A2_D2Q3 lam a b g1 g2
  -- Strategy: multiply any equation by 2, use h2h : 2 * h = 1, then PolyNorm!
  have mul2_eq : ∀ x y : K, intToF 2 *f x = intToF 2 *f y → x = y :=
    fun _ _ hxy => mul_left_cancel_of_ne_zero h2_ne hxy
  -- Helper to clear 1/2 in A1 and A2:
  have ha1_10 : intToF 2 *f A1.m10 = g1 *f (-f (intToF 2 *f (a *f a)) +f a *f lam +f lam *f lam) := by
    show intToF 2 *f (g1 *f (-f (a *f a) +f a *f lam *f h +f lam *f lam *f h)) = _
    let env : Nat → K := fun | 0 => g1 | 1 => a | 2 => lam | 3 => h | _ => fzero
    have hid : intToF 2 *f (g1 *f (-f (a *f a) +f a *f lam *f h +f lam *f lam *f h)) =
        g1 *f (-f (intToF 2 *f (a *f a)) +f a *f lam *f (intToF 2 *f h) +f lam *f lam *f (intToF 2 *f h)) := by
      simpa [intToF_zero, mul_zero_f, zero_mul_f, add_zero_f, zero_add_f, evalExpr, env] using evalExpr_eq_of_norm_eq (env := env)
        (e1 := .mul (.const 2) (.mul (.var 0) (.add (.add (.neg (.mul (.var 1) (.var 1))) (.mul (.mul (.var 1) (.var 2)) (.var 3))) (.mul (.mul (.var 2) (.var 2)) (.var 3)))))
        (e2 := .mul (.var 0) (.add (.add (.neg (.mul (.const 2) (.mul (.var 1) (.var 1)))) (.mul (.mul (.var 1) (.var 2)) (.mul (.const 2) (.var 3)))) (.mul (.mul (.var 2) (.var 2)) (.mul (.const 2) (.var 3))))) rfl
    rw [hid, h2h, mul_one_f, mul_one_f]
  have ha1_11 : intToF 2 *f A1.m11 = g2 *f (-f (intToF 2 *f a) +f lam) := by
    show intToF 2 *f (g2 *f (-f a +f lam *f h)) = _
    let env : Nat → K := fun | 0 => g2 | 1 => a | 2 => lam | 3 => h | _ => fzero
    have hid : intToF 2 *f (g2 *f (-f a +f lam *f h)) =
        g2 *f (-f (intToF 2 *f a) +f lam *f (intToF 2 *f h)) := by
      simpa [intToF_zero, mul_zero_f, zero_mul_f, add_zero_f, zero_add_f, evalExpr, env] using evalExpr_eq_of_norm_eq (env := env)
        (e1 := .mul (.const 2) (.mul (.var 0) (.add (.neg (.var 1)) (.mul (.var 2) (.var 3)))))
        (e2 := .mul (.var 0) (.add (.neg (.mul (.const 2) (.var 1))) (.mul (.var 2) (.mul (.const 2) (.var 3))))) rfl
    rw [hid, h2h, mul_one_f]
  have ha1_20 : intToF 2 *f A1.m20 = b *f g1 *f (-f (intToF 2 *f a) -f lam) := by
    show intToF 2 *f (b *f g1 *f (-f (intToF 2 *f a) -f lam) *f h) = _
    rw [mul_comm_f (intToF 2), mul_assoc_f, mul_comm_f h (intToF 2), h2h, mul_one_f]
  have ha1_22 : intToF 2 *f A1.m22 = -f (g2 *f lam) := by
    show intToF 2 *f (-f (g2 *f lam *f h)) = _
    rw [mul_neg_f, mul_comm_f (intToF 2), mul_assoc_f, mul_comm_f h (intToF 2), h2h, mul_one_f]
  have ha2_10 : intToF 2 *f A2.m10 = -f (b *f g1 *f (intToF 2 *f a +f lam)) := by
    show intToF 2 *f (-f (b *f g1 *f (intToF 2 *f a +f lam) *f h)) = _
    rw [mul_neg_f, mul_comm_f (intToF 2), mul_assoc_f, mul_comm_f h (intToF 2), h2h, mul_one_f]
  have ha2_12 : intToF 2 *f A2.m12 = g2 *f (-f (intToF 2 *f a) -f lam) := by
    show intToF 2 *f (g2 *f (-f a -f lam *f h)) = _
    let env : Nat → K := fun | 0 => g2 | 1 => a | 2 => lam | 3 => h | _ => fzero
    have hid : intToF 2 *f (g2 *f (-f a -f lam *f h)) =
        g2 *f (-f (intToF 2 *f a) -f lam *f (intToF 2 *f h)) := by
      simpa [intToF_zero, mul_zero_f, zero_mul_f, add_zero_f, zero_add_f, evalExpr, env] using evalExpr_eq_of_norm_eq (env := env)
        (e1 := .mul (.const 2) (.mul (.var 0) (.sub (.neg (.var 1)) (.mul (.var 2) (.var 3)))))
        (e2 := .mul (.var 0) (.sub (.neg (.mul (.const 2) (.var 1))) (.mul (.var 2) (.mul (.const 2) (.var 3))))) rfl
    rw [hid, h2h, mul_one_f]
  have ha2_20 : intToF 2 *f A2.m20 = g1 *f (-f (a *f lam) -f intToF 2 *f (b *f b) +f lam *f lam) := by
    show intToF 2 *f (g1 *f (-f (a *f lam *f h) -f b *f b +f lam *f lam *f h)) = _
    let env : Nat → K := fun | 0 => g1 | 1 => a | 2 => b | 3 => lam | 4 => h | _ => fzero
    have hid : intToF 2 *f (g1 *f (-f (a *f lam *f h) -f b *f b +f lam *f lam *f h)) =
        g1 *f (-f (a *f lam *f (intToF 2 *f h)) -f intToF 2 *f (b *f b) +f lam *f lam *f (intToF 2 *f h)) := by
      simpa [intToF_zero, mul_zero_f, zero_mul_f, add_zero_f, zero_add_f, evalExpr, env] using evalExpr_eq_of_norm_eq (env := env)
        (e1 := .mul (.const 2) (.mul (.var 0) (.add (.sub (.neg (.mul (.mul (.var 1) (.var 3)) (.var 4))) (.mul (.var 2) (.var 2))) (.mul (.mul (.var 3) (.var 3)) (.var 4)))))
        (e2 := .mul (.var 0) (.add (.sub (.neg (.mul (.mul (.var 1) (.var 3)) (.mul (.const 2) (.var 4)))) (.mul (.const 2) (.mul (.var 2) (.var 2)))) (.mul (.mul (.var 3) (.var 3)) (.mul (.const 2) (.var 4))))) rfl
    rw [hid, h2h, mul_one_f, mul_one_f]
  have ha2_21 : intToF 2 *f A2.m21 = -f (g2 *f lam) := by
    show intToF 2 *f (-f (g2 *f lam *f h)) = _
    rw [mul_neg_f, mul_comm_f (intToF 2), mul_assoc_f, mul_comm_f h (intToF 2), h2h, mul_one_f]
  -- Helper to pull 2 inside a Mat3 product entry when P.m01=P.m02=P.m10=P.m20=0:
  have pull2 : ∀ p0 x0 p1 x1 p2 x2 : K,
      intToF 2 *f (p0 *f x0 +f p1 *f x1 +f p2 *f x2) =
      p0 *f (intToF 2 *f x0) +f p1 *f (intToF 2 *f x1) +f p2 *f (intToF 2 *f x2) := by
    intro p0 x0 p1 x1 p2 x2
    let env : Nat → K := fun | 0 => p0 | 1 => x0 | 2 => p1 | 3 => x1 | 4 => p2 | 5 => x2 | _ => fzero
    simpa [intToF_zero, mul_zero_f, zero_mul_f, add_zero_f, zero_add_f, evalExpr, env] using evalExpr_eq_of_norm_eq (env := env)
      (e1 := .mul (.const 2) (.add (.add (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3))) (.mul (.var 4) (.var 5))))
      (e2 := .add (.add (.mul (.var 0) (.mul (.const 2) (.var 1))) (.mul (.var 2) (.mul (.const 2) (.var 3)))) (.mul (.var 4) (.mul (.const 2) (.var 5)))) rfl
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · -- (P * A1).m01 = (P * A1).m10
    apply mul2_eq
    show intToF 2 *f (P.m00 *f A1.m01 +f P.m01 *f A1.m11 +f P.m02 *f A1.m21) =
         intToF 2 *f (P.m10 *f A1.m00 +f P.m11 *f A1.m10 +f P.m12 *f A1.m20)
    rw [pull2, pull2, ha1_10, ha1_20]
    let env : Nat → K := fun | 0 => lam | 1 => a | 2 => b | 3 => g1 | _ => fzero
    simpa [P, P_D2Q3, A1, A1_D2Q3, intToF_zero, mul_zero_f, zero_mul_f, add_zero_f, zero_add_f, evalExpr, env] using evalExpr_eq_of_norm_eq (env := env)
      (e1 := .add (.add (.mul (.mul (.mul (.var 0) (.add (.mul (.const 2) (.var 1)) (.var 0)))
                                    (.add (.sub (.sub (.mul (.var 1) (.var 1)) (.mul (.mul (.const 2) (.var 1)) (.var 0))) (.mul (.const 3) (.mul (.var 2) (.var 2)))) (.mul (.var 0) (.var 0))))
                              (.mul (.const 2) (.var 3)))
                        (.mul (.const 0) (.mul (.const 2) (.neg (.mul (.var 2) (.const 0))))))
                  (.mul (.const 0) (.mul (.const 2) (.const 0))))
      (e2 := .add (.add (.mul (.const 0) (.mul (.const 2) (.var 1)))
                        (.mul (.neg (.mul (.const 2) (.sub (.add (.mul (.var 1) (.var 0)) (.mul (.const 2) (.mul (.var 2) (.var 2)))) (.mul (.var 0) (.var 0)))))
                              (.mul (.var 3) (.add (.add (.neg (.mul (.const 2) (.mul (.var 1) (.var 1)))) (.mul (.var 1) (.var 0))) (.mul (.var 0) (.var 0))))))
                  (.mul (.mul (.mul (.const 2) (.var 2)) (.add (.mul (.const 2) (.var 1)) (.var 0)))
                        (.mul (.mul (.var 2) (.var 3)) (.sub (.neg (.mul (.const 2) (.var 1))) (.var 0))))) rfl
  · -- (P * A1).m02 = (P * A1).m20
    apply mul2_eq
    show intToF 2 *f (P.m00 *f A1.m02 +f P.m01 *f A1.m12 +f P.m02 *f A1.m22) =
         intToF 2 *f (P.m20 *f A1.m00 +f P.m21 *f A1.m10 +f P.m22 *f A1.m20)
    rw [pull2, pull2, ha1_10, ha1_20]
    let env : Nat → K := fun | 0 => lam | 1 => a | 2 => b | 3 => g1 | _ => fzero
    simpa [P, P_D2Q3, A1, A1_D2Q3, intToF_zero, mul_zero_f, zero_mul_f, add_zero_f, zero_add_f, evalExpr, env] using evalExpr_eq_of_norm_eq (env := env)
      (e1 := .const 0)
      (e2 := .add (.add (.mul (.const 0) (.mul (.const 2) (.var 1)))
                        (.mul (.mul (.mul (.const 2) (.var 2)) (.add (.mul (.const 2) (.var 1)) (.var 0)))
                              (.mul (.var 3) (.add (.add (.neg (.mul (.const 2) (.mul (.var 1) (.var 1)))) (.mul (.var 1) (.var 0))) (.mul (.var 0) (.var 0))))))
                  (.mul (.neg (.mul (.mul (.const 2) (.sub (.var 1) (.var 0))) (.add (.mul (.const 2) (.var 1)) (.var 0))))
                        (.mul (.mul (.var 2) (.var 3)) (.sub (.neg (.mul (.const 2) (.var 1))) (.var 0))))) rfl
  · -- (P * A1).m12 = (P * A1).m21
    apply mul2_eq
    show intToF 2 *f (P.m10 *f A1.m02 +f P.m11 *f A1.m12 +f P.m12 *f A1.m22) =
         intToF 2 *f (P.m20 *f A1.m01 +f P.m21 *f A1.m11 +f P.m22 *f A1.m21)
    rw [pull2, pull2, ha1_22, ha1_11]
    let env : Nat → K := fun | 0 => lam | 1 => a | 2 => b | 3 => g2 | _ => fzero
    simpa [P, P_D2Q3, A1, A1_D2Q3, intToF_zero, mul_zero_f, zero_mul_f, add_zero_f, zero_add_f, evalExpr, env] using evalExpr_eq_of_norm_eq (env := env)
      (e1 := .mul (.mul (.mul (.const 2) (.var 2)) (.add (.mul (.const 2) (.var 1)) (.var 0)))
                  (.neg (.mul (.var 3) (.var 0))))
      (e2 := .add (.mul (.mul (.mul (.const 2) (.var 2)) (.add (.mul (.const 2) (.var 1)) (.var 0)))
                        (.mul (.var 3) (.add (.neg (.mul (.const 2) (.var 1))) (.var 0))))
                  (.mul (.neg (.mul (.mul (.const 2) (.sub (.var 1) (.var 0))) (.add (.mul (.const 2) (.var 1)) (.var 0))))
                        (.mul (.const 2) (.neg (.mul (.var 2) (.var 3)))))) rfl
  · -- (P * A2).m01 = (P * A2).m10
    apply mul2_eq
    show intToF 2 *f (P.m00 *f A2.m01 +f P.m01 *f A2.m11 +f P.m02 *f A2.m21) =
         intToF 2 *f (P.m10 *f A2.m00 +f P.m11 *f A2.m10 +f P.m12 *f A2.m20)
    rw [pull2, pull2, ha2_10, ha2_20]
    let env : Nat → K := fun | 0 => lam | 1 => a | 2 => b | 3 => g1 | _ => fzero
    simpa [P, P_D2Q3, A2, A2_D2Q3, intToF_zero, mul_zero_f, zero_mul_f, add_zero_f, zero_add_f, evalExpr, env] using evalExpr_eq_of_norm_eq (env := env)
      (e1 := .const 0)
      (e2 := .add (.mul (.neg (.mul (.const 2) (.sub (.add (.mul (.var 1) (.var 0)) (.mul (.const 2) (.mul (.var 2) (.var 2)))) (.mul (.var 0) (.var 0)))))
                        (.neg (.mul (.mul (.var 2) (.var 3)) (.add (.mul (.const 2) (.var 1)) (.var 0)))))
                  (.mul (.mul (.mul (.const 2) (.var 2)) (.add (.mul (.const 2) (.var 1)) (.var 0)))
                        (.mul (.var 3) (.add (.sub (.neg (.mul (.var 1) (.var 0))) (.mul (.const 2) (.mul (.var 2) (.var 2)))) (.mul (.var 0) (.var 0)))))) rfl
  · -- (P * A2).m02 = (P * A2).m20
    apply mul2_eq
    show intToF 2 *f (P.m00 *f A2.m02 +f P.m01 *f A2.m12 +f P.m02 *f A2.m22) =
         intToF 2 *f (P.m20 *f A2.m00 +f P.m21 *f A2.m10 +f P.m22 *f A2.m20)
    rw [pull2, pull2, ha2_10, ha2_20]
    let env : Nat → K := fun | 0 => lam | 1 => a | 2 => b | 3 => g1 | _ => fzero
    simpa [P, P_D2Q3, A2, A2_D2Q3, intToF_zero, mul_zero_f, zero_mul_f, add_zero_f, zero_add_f, evalExpr, env] using evalExpr_eq_of_norm_eq (env := env)
      (e1 := .mul (.mul (.mul (.var 0) (.add (.mul (.const 2) (.var 1)) (.var 0)))
                        (.add (.sub (.sub (.mul (.var 1) (.var 1)) (.mul (.mul (.const 2) (.var 1)) (.var 0))) (.mul (.const 3) (.mul (.var 2) (.var 2)))) (.mul (.var 0) (.var 0))))
                  (.mul (.const 2) (.var 3)))
      (e2 := .add (.mul (.mul (.mul (.const 2) (.var 2)) (.add (.mul (.const 2) (.var 1)) (.var 0)))
                        (.neg (.mul (.mul (.var 2) (.var 3)) (.add (.mul (.const 2) (.var 1)) (.var 0)))))
                  (.mul (.neg (.mul (.mul (.const 2) (.sub (.var 1) (.var 0))) (.add (.mul (.const 2) (.var 1)) (.var 0))))
                        (.mul (.var 3) (.add (.sub (.neg (.mul (.var 1) (.var 0))) (.mul (.const 2) (.mul (.var 2) (.var 2)))) (.mul (.var 0) (.var 0)))))) rfl
  · -- (P * A2).m12 = (P * A2).m21
    apply mul2_eq
    show intToF 2 *f (P.m10 *f A2.m02 +f P.m11 *f A2.m12 +f P.m12 *f A2.m22) =
         intToF 2 *f (P.m20 *f A2.m01 +f P.m21 *f A2.m11 +f P.m22 *f A2.m21)
    rw [pull2, pull2, ha2_12, ha2_21]
    let env : Nat → K := fun | 0 => lam | 1 => a | 2 => b | 3 => g2 | _ => fzero
    simpa [P, P_D2Q3, A2, A2_D2Q3, intToF_zero, mul_zero_f, zero_mul_f, add_zero_f, zero_add_f, evalExpr, env] using evalExpr_eq_of_norm_eq (env := env)
      (e1 := .add (.mul (.neg (.mul (.const 2) (.sub (.add (.mul (.var 1) (.var 0)) (.mul (.const 2) (.mul (.var 2) (.var 2)))) (.mul (.var 0) (.var 0)))))
                        (.mul (.var 3) (.sub (.neg (.mul (.const 2) (.var 1))) (.var 0))))
                  (.mul (.mul (.mul (.const 2) (.var 2)) (.add (.mul (.const 2) (.var 1)) (.var 0)))
                        (.mul (.const 2) (.neg (.mul (.var 2) (.var 3))))))
      (e2 := .mul (.neg (.mul (.mul (.const 2) (.sub (.var 1) (.var 0))) (.add (.mul (.const 2) (.var 1)) (.var 0))))
                  (.neg (.mul (.var 3) (.var 0)))) rfl
/-- Exact Sylvester minors of P_D2Q3 and SPD on the equilateral triangle interior. -/
theorem p_d2q3_spd_on_triangle (lam a b : K)
    (hlam : fzero <f lam)
    (h1 : fzero <f intToF 2 *f a +f lam)
    (h2 : fzero <f (a -f lam) *f (a -f lam) -f intToF 3 *f (b *f b))
    (h3 : fzero <f lam -f a) :
    (P_D2Q3 lam a b).IsSPD := by
  let P := P_D2Q3 lam a b
  let tri := a *f a -f intToF 2 *f a *f lam -f intToF 3 *f (b *f b) +f lam *f lam
  have htri_eq : tri = (a -f lam) *f (a -f lam) -f intToF 3 *f (b *f b) := by
    let env : Nat → K := fun | 0 => a | 1 => b | 2 => lam | _ => fzero
    simpa [tri, intToF_zero, mul_zero_f, zero_mul_f, add_zero_f, zero_add_f, evalExpr, env] using evalExpr_eq_of_norm_eq (env := env)
      (e1 := .add (.sub (.sub (.mul (.var 0) (.var 0)) (.mul (.mul (.const 2) (.var 0)) (.var 2)))
                         (.mul (.const 3) (.mul (.var 1) (.var 1))))
                   (.mul (.var 2) (.var 2)))
      (e2 := .sub (.mul (.sub (.var 0) (.var 2)) (.sub (.var 0) (.var 2)))
                   (.mul (.const 3) (.mul (.var 1) (.var 1)))) rfl
  have htri_pos : fzero <f tri := by rw [htri_eq]; exact h2
  have hm1_pos : fzero <f P.minor1 :=
    mul_pos_f (mul_pos_f hlam h1) htri_pos
  have hmid_id : intToF 3 *f (lam *f lam -f a *f lam -f intToF 2 *f (b *f b)) =
      (lam -f a) *f (intToF 2 *f a +f lam) +f intToF 2 *f tri := by
    let env : Nat → K := fun | 0 => a | 1 => b | 2 => lam | _ => fzero
    simpa [tri, intToF_zero, mul_zero_f, zero_mul_f, add_zero_f, zero_add_f, evalExpr, env] using evalExpr_eq_of_norm_eq (env := env)
      (e1 := .mul (.const 3) (.sub (.sub (.mul (.var 2) (.var 2)) (.mul (.var 0) (.var 2))) (.mul (.const 2) (.mul (.var 1) (.var 1)))))
      (e2 := .add (.mul (.sub (.var 2) (.var 0)) (.add (.mul (.const 2) (.var 0)) (.var 2)))
                  (.mul (.const 2) (.add (.sub (.sub (.mul (.var 0) (.var 0)) (.mul (.mul (.const 2) (.var 0)) (.var 2))) (.mul (.const 3) (.mul (.var 1) (.var 1)))) (.mul (.var 2) (.var 2))))) rfl
  have h3_pos : (fzero : K) <f intToF 3 := natToF_pos (by omega : 0 < 3)
  have hmid_pos : fzero <f (lam *f lam -f a *f lam -f intToF 2 *f (b *f b)) := by
    have hrhs : fzero <f intToF 3 *f (lam *f lam -f a *f lam -f intToF 2 *f (b *f b)) := by
      rw [hmid_id]
      exact add_pos_f (mul_pos_f h3 h1) (mul_pos_f (natToF_pos (by omega : 0 < 2)) htri_pos)
    have hdiv := div_pos_f hrhs h3_pos
    rw [mul_div_cancel_left_f (pos_ne_zero_f h3_pos)] at hdiv
    exact hdiv
  have hm2_eq : P.minor2 =
      intToF 2 *f lam *f (intToF 2 *f a +f lam) *f tri *f (lam *f lam -f a *f lam -f intToF 2 *f (b *f b)) := by
    let env : Nat → K := fun | 0 => lam | 1 => a | 2 => b | _ => fzero
    simpa [Mat3.minor2, P, P_D2Q3, tri, intToF_zero, mul_zero_f, zero_mul_f, add_zero_f, zero_add_f, evalExpr, env] using evalExpr_eq_of_norm_eq (env := env)
      (e1 := .sub (.mul (.mul (.mul (.var 0) (.add (.mul (.const 2) (.var 1)) (.var 0)))
                              (.add (.sub (.sub (.mul (.var 1) (.var 1)) (.mul (.mul (.const 2) (.var 1)) (.var 0))) (.mul (.const 3) (.mul (.var 2) (.var 2)))) (.mul (.var 0) (.var 0))))
                        (.neg (.mul (.const 2) (.sub (.add (.mul (.var 1) (.var 0)) (.mul (.const 2) (.mul (.var 2) (.var 2)))) (.mul (.var 0) (.var 0))))))
                  (.mul (.const 0) (.const 0)))
      (e2 := .mul (.mul (.mul (.mul (.const 2) (.var 0)) (.add (.mul (.const 2) (.var 1)) (.var 0)))
                        (.add (.sub (.sub (.mul (.var 1) (.var 1)) (.mul (.mul (.const 2) (.var 1)) (.var 0))) (.mul (.const 3) (.mul (.var 2) (.var 2)))) (.mul (.var 0) (.var 0))))
                  (.sub (.sub (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 0))) (.mul (.const 2) (.mul (.var 2) (.var 2))))) rfl
  have hm2_pos : fzero <f P.minor2 := by
    rw [hm2_eq]
    exact mul_pos_f (mul_pos_f (mul_pos_f (mul_pos_f (natToF_pos (by omega : 0 < 2)) hlam) h1) htri_pos) hmid_pos
  have hdet_eq : P.det =
      intToF 4 *f (lam *f lam) *f ((intToF 2 *f a +f lam) *f (intToF 2 *f a +f lam)) *f (tri *f tri) := by
    let env : Nat → K := fun | 0 => lam | 1 => a | 2 => b | _ => fzero
    simpa [Mat3.det, P, P_D2Q3, tri, intToF_zero, mul_zero_f, zero_mul_f, add_zero_f, zero_add_f, evalExpr, env] using evalExpr_eq_of_norm_eq (env := env)
      (e1 := .add (.sub (.mul (.mul (.mul (.var 0) (.add (.mul (.const 2) (.var 1)) (.var 0)))
                                    (.add (.sub (.sub (.mul (.var 1) (.var 1)) (.mul (.mul (.const 2) (.var 1)) (.var 0))) (.mul (.const 3) (.mul (.var 2) (.var 2)))) (.mul (.var 0) (.var 0))))
                              (.sub (.mul (.neg (.mul (.const 2) (.sub (.add (.mul (.var 1) (.var 0)) (.mul (.const 2) (.mul (.var 2) (.var 2)))) (.mul (.var 0) (.var 0)))))
                                          (.neg (.mul (.mul (.const 2) (.sub (.var 1) (.var 0))) (.add (.mul (.const 2) (.var 1)) (.var 0)))))
                                    (.mul (.mul (.mul (.const 2) (.var 2)) (.add (.mul (.const 2) (.var 1)) (.var 0)))
                                          (.mul (.mul (.const 2) (.var 2)) (.add (.mul (.const 2) (.var 1)) (.var 0))))))
                        (.mul (.const 0)
                              (.sub (.mul (.const 0) (.neg (.mul (.mul (.const 2) (.sub (.var 1) (.var 0))) (.add (.mul (.const 2) (.var 1)) (.var 0)))))
                                    (.mul (.mul (.mul (.const 2) (.var 2)) (.add (.mul (.const 2) (.var 1)) (.var 0))) (.const 0)))))
                  (.mul (.const 0)
                        (.sub (.mul (.const 0) (.mul (.mul (.const 2) (.var 2)) (.add (.mul (.const 2) (.var 1)) (.var 0))))
                              (.mul (.neg (.mul (.const 2) (.sub (.add (.mul (.var 1) (.var 0)) (.mul (.const 2) (.mul (.var 2) (.var 2)))) (.mul (.var 0) (.var 0))))) (.const 0)))))
      (e2 := .mul (.mul (.mul (.const 4) (.mul (.var 0) (.var 0)))
                        (.mul (.add (.mul (.const 2) (.var 1)) (.var 0)) (.add (.mul (.const 2) (.var 1)) (.var 0))))
                  (.mul (.add (.sub (.sub (.mul (.var 1) (.var 1)) (.mul (.mul (.const 2) (.var 1)) (.var 0))) (.mul (.const 3) (.mul (.var 2) (.var 2)))) (.mul (.var 0) (.var 0)))
                        (.add (.sub (.sub (.mul (.var 1) (.var 1)) (.mul (.mul (.const 2) (.var 1)) (.var 0))) (.mul (.const 3) (.mul (.var 2) (.var 2)))) (.mul (.var 0) (.var 0))))) rfl
  have hdet_pos : fzero <f P.det := by
    rw [hdet_eq]
    exact mul_pos_f (mul_pos_f (mul_pos_f (natToF_pos (by omega : 0 < 4)) (mul_pos_f hlam hlam)) (mul_pos_f h1 h1)) (mul_pos_f htri_pos htri_pos)
  exact ⟨p_d2q3_isSym lam a b, hm1_pos, hm2_pos, hdet_pos⟩
/-! ### Part B: D2Q4 -/
def A1_D2Q4 (lam a b g1 g2 : K) : Mat4 K where
  m00 := a
  m01 := g1
  m02 := fzero
  m03 := fzero
  m10 := g1 *f (-f (a *f a) +f lam *f lam /f intToF 2)
  m11 := -f (a *f g2)
  m12 := fzero
  m13 := g2 *f (lam *f lam) /f intToF 2
  m20 := -f (a *f b *f g1)
  m21 := -f (b *f g2)
  m22 := fzero
  m23 := fzero
  m30 := a *f g1
  m31 := g2
  m32 := fzero
  m33 := fzero
def A2_D2Q4 (lam a b g1 g2 : K) : Mat4 K where
  m00 := b
  m01 := fzero
  m02 := g1
  m03 := fzero
  m10 := -f (a *f b *f g1)
  m11 := fzero
  m12 := -f (a *f g2)
  m13 := fzero
  m20 := g1 *f (-f (b *f b) +f lam *f lam /f intToF 2)
  m21 := fzero
  m22 := -f (b *f g2)
  m23 := -f (g2 *f (lam *f lam) /f intToF 2)
  m30 := -f (b *f g1)
  m31 := fzero
  m32 := -f g2
  m33 := fzero
def P_D2Q4 (lam a b : K) : Mat4 K where
  m00 := (lam *f lam -f intToF 4 *f (a *f a)) *f (lam *f lam -f intToF 4 *f (b *f b))
  m01 := fzero
  m02 := fzero
  m03 := fzero
  m10 := fzero
  m11 := intToF 2 *f (lam *f lam -f intToF 4 *f (b *f b))
  m12 := fzero
  m13 := -f (intToF 2 *f a *f (lam *f lam -f intToF 4 *f (b *f b)))
  m20 := fzero
  m21 := fzero
  m22 := intToF 2 *f (lam *f lam -f intToF 4 *f (a *f a))
  m23 := intToF 2 *f b *f (lam *f lam -f intToF 4 *f (a *f a))
  m30 := fzero
  m31 := -f (intToF 2 *f a *f (lam *f lam -f intToF 4 *f (b *f b)))
  m32 := intToF 2 *f b *f (lam *f lam -f intToF 4 *f (a *f a))
  m33 := lam *f lam *f (lam *f lam -f intToF 2 *f (a *f a) -f intToF 2 *f (b *f b))
theorem p_d2q4_isSym (lam a b : K) : (P_D2Q4 lam a b).IsSym :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
/-- P_D2Q4 simultaneously symmetrizes A1_D2Q4 and A2_D2Q4 for ALL lam, a, b, g1, g2
    (including the decoupled limit w = 2 where g1 = 0, g2 = 1). -/
theorem p_d2q4_simultaneous_symmetrizer (lam a b g1 g2 : K) :
    ((P_D2Q4 lam a b).mul (A1_D2Q4 lam a b g1 g2)).IsSym ∧
    ((P_D2Q4 lam a b).mul (A2_D2Q4 lam a b g1 g2)).IsSym := by
  have h2_ne : (intToF 2 : K) ≠ fzero := pos_ne_zero_f (natToF_pos (by omega : 0 < 2))
  let h := finv (intToF 2 : K)
  have h2h : intToF 2 *f h = fone := mul_inv_cancel_f h2_ne
  let P := P_D2Q4 lam a b
  let A1 := A1_D2Q4 lam a b g1 g2
  let A2 := A2_D2Q4 lam a b g1 g2
  have mul2_eq : ∀ x y : K, intToF 2 *f x = intToF 2 *f y → x = y :=
    fun _ _ hxy => mul_left_cancel_of_ne_zero h2_ne hxy
  have ha1_10 : intToF 2 *f A1.m10 = g1 *f (-f (intToF 2 *f (a *f a)) +f lam *f lam) := by
    show intToF 2 *f (g1 *f (-f (a *f a) +f lam *f lam *f h)) = _
    let env : Nat → K := fun | 0 => g1 | 1 => a | 2 => lam | 3 => h | _ => fzero
    have hid : intToF 2 *f (g1 *f (-f (a *f a) +f lam *f lam *f h)) =
        g1 *f (-f (intToF 2 *f (a *f a)) +f lam *f lam *f (intToF 2 *f h)) := by
      simpa [intToF_zero, mul_zero_f, zero_mul_f, add_zero_f, zero_add_f, evalExpr, env] using evalExpr_eq_of_norm_eq (env := env)
        (e1 := .mul (.const 2) (.mul (.var 0) (.add (.neg (.mul (.var 1) (.var 1))) (.mul (.mul (.var 2) (.var 2)) (.var 3)))))
        (e2 := .mul (.var 0) (.add (.neg (.mul (.const 2) (.mul (.var 1) (.var 1)))) (.mul (.mul (.var 2) (.var 2)) (.mul (.const 2) (.var 3))))) rfl
    rw [hid, h2h, mul_one_f]
  have ha1_13 : intToF 2 *f A1.m13 = g2 *f (lam *f lam) := by
    show intToF 2 *f (g2 *f (lam *f lam) *f h) = _
    rw [mul_comm_f (intToF 2), mul_assoc_f, mul_comm_f h (intToF 2), h2h, mul_one_f]
  have ha2_20 : intToF 2 *f A2.m20 = g1 *f (-f (intToF 2 *f (b *f b)) +f lam *f lam) := by
    show intToF 2 *f (g1 *f (-f (b *f b) +f lam *f lam *f h)) = _
    let env : Nat → K := fun | 0 => g1 | 1 => b | 2 => lam | 3 => h | _ => fzero
    have hid : intToF 2 *f (g1 *f (-f (b *f b) +f lam *f lam *f h)) =
        g1 *f (-f (intToF 2 *f (b *f b)) +f lam *f lam *f (intToF 2 *f h)) := by
      simpa [intToF_zero, mul_zero_f, zero_mul_f, add_zero_f, zero_add_f, evalExpr, env] using evalExpr_eq_of_norm_eq (env := env)
        (e1 := .mul (.const 2) (.mul (.var 0) (.add (.neg (.mul (.var 1) (.var 1))) (.mul (.mul (.var 2) (.var 2)) (.var 3)))))
        (e2 := .mul (.var 0) (.add (.neg (.mul (.const 2) (.mul (.var 1) (.var 1)))) (.mul (.mul (.var 2) (.var 2)) (.mul (.const 2) (.var 3))))) rfl
    rw [hid, h2h, mul_one_f]
  have ha2_23 : intToF 2 *f A2.m23 = -f (g2 *f (lam *f lam)) := by
    show intToF 2 *f (-f (g2 *f (lam *f lam) *f h)) = _
    rw [mul_neg_f, mul_comm_f (intToF 2), mul_assoc_f, mul_comm_f h (intToF 2), h2h, mul_one_f]
  have pull2 : ∀ p0 x0 p1 x1 p2 x2 p3 x3 : K,
      intToF 2 *f (p0 *f x0 +f p1 *f x1 +f p2 *f x2 +f p3 *f x3) =
      p0 *f (intToF 2 *f x0) +f p1 *f (intToF 2 *f x1) +f p2 *f (intToF 2 *f x2) +f p3 *f (intToF 2 *f x3) := by
    intro p0 x0 p1 x1 p2 x2 p3 x3
    let env : Nat → K := fun | 0 => p0 | 1 => x0 | 2 => p1 | 3 => x1 | 4 => p2 | 5 => x2 | 6 => p3 | 7 => x3 | _ => fzero
    simpa [intToF_zero, mul_zero_f, zero_mul_f, add_zero_f, zero_add_f, evalExpr, env] using evalExpr_eq_of_norm_eq (env := env)
      (e1 := .mul (.const 2) (.add (.add (.add (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3))) (.mul (.var 4) (.var 5))) (.mul (.var 6) (.var 7))))
      (e2 := .add (.add (.add (.mul (.var 0) (.mul (.const 2) (.var 1))) (.mul (.var 2) (.mul (.const 2) (.var 3)))) (.mul (.var 4) (.mul (.const 2) (.var 5)))) (.mul (.var 6) (.mul (.const 2) (.var 7)))) rfl
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · -- (P * A1).m01 = (P * A1).m10
    apply mul2_eq
    show intToF 2 *f (P.m00 *f A1.m01 +f P.m01 *f A1.m11 +f P.m02 *f A1.m21 +f P.m03 *f A1.m31) =
         intToF 2 *f (P.m10 *f A1.m00 +f P.m11 *f A1.m10 +f P.m12 *f A1.m20 +f P.m13 *f A1.m30)
    rw [pull2, pull2, ha1_10]
    let env : Nat → K := fun | 0 => lam | 1 => a | 2 => b | 3 => g1 | _ => fzero
    simpa [P, P_D2Q4, A1, A1_D2Q4, intToF_zero, mul_zero_f, zero_mul_f, add_zero_f, zero_add_f, evalExpr, env] using evalExpr_eq_of_norm_eq (env := env)
      (e1 := .mul (.mul (.sub (.mul (.var 0) (.var 0)) (.mul (.const 4) (.mul (.var 1) (.var 1))))
                        (.sub (.mul (.var 0) (.var 0)) (.mul (.const 4) (.mul (.var 2) (.var 2)))))
                  (.mul (.const 2) (.var 3)))
      (e2 := .add (.mul (.mul (.const 2) (.sub (.mul (.var 0) (.var 0)) (.mul (.const 4) (.mul (.var 2) (.var 2)))))
                        (.mul (.var 3) (.add (.neg (.mul (.const 2) (.mul (.var 1) (.var 1)))) (.mul (.var 0) (.var 0)))))
                  (.mul (.neg (.mul (.mul (.const 2) (.var 1)) (.sub (.mul (.var 0) (.var 0)) (.mul (.const 4) (.mul (.var 2) (.var 2))))))
                        (.mul (.const 2) (.mul (.var 1) (.var 3))))) rfl
  · -- (P * A1).m02 = (P * A1).m20
    show P.m00 *f A1.m02 +f P.m01 *f A1.m12 +f P.m02 *f A1.m22 +f P.m03 *f A1.m32 =
         P.m20 *f A1.m00 +f P.m21 *f A1.m10 +f P.m22 *f A1.m20 +f P.m23 *f A1.m30
    let env : Nat → K := fun | 0 => lam | 1 => a | 2 => b | 3 => g1 | _ => fzero
    simpa [P, P_D2Q4, A1, A1_D2Q4, intToF_zero, mul_zero_f, zero_mul_f, add_zero_f, zero_add_f, evalExpr, env] using evalExpr_eq_of_norm_eq (env := env)
      (e1 := .const 0)
      (e2 := .add (.mul (.mul (.const 2) (.sub (.mul (.var 0) (.var 0)) (.mul (.const 4) (.mul (.var 1) (.var 1)))))
                        (.neg (.mul (.mul (.var 1) (.var 2)) (.var 3))))
                  (.mul (.mul (.mul (.const 2) (.var 2)) (.sub (.mul (.var 0) (.var 0)) (.mul (.const 4) (.mul (.var 1) (.var 1)))))
                        (.mul (.var 1) (.var 3)))) rfl
  · -- (P * A1).m03 = (P * A1).m30
    apply mul2_eq
    show intToF 2 *f (P.m00 *f A1.m03 +f P.m01 *f A1.m13 +f P.m02 *f A1.m23 +f P.m03 *f A1.m33) =
         intToF 2 *f (P.m30 *f A1.m00 +f P.m31 *f A1.m10 +f P.m32 *f A1.m20 +f P.m33 *f A1.m30)
    rw [pull2, pull2, ha1_10]
    let env : Nat → K := fun | 0 => lam | 1 => a | 2 => b | 3 => g1 | _ => fzero
    simpa [P, P_D2Q4, A1, A1_D2Q4, intToF_zero, mul_zero_f, zero_mul_f, add_zero_f, zero_add_f, evalExpr, env] using evalExpr_eq_of_norm_eq (env := env)
      (e1 := .const 0)
      (e2 := .add (.add (.mul (.neg (.mul (.mul (.const 2) (.var 1)) (.sub (.mul (.var 0) (.var 0)) (.mul (.const 4) (.mul (.var 2) (.var 2))))))
                              (.mul (.var 3) (.add (.neg (.mul (.const 2) (.mul (.var 1) (.var 1)))) (.mul (.var 0) (.var 0)))))
                        (.mul (.mul (.mul (.const 2) (.var 2)) (.sub (.mul (.var 0) (.var 0)) (.mul (.const 4) (.mul (.var 1) (.var 1)))))
                              (.mul (.const 2) (.neg (.mul (.mul (.var 1) (.var 2)) (.var 3))))))
                  (.mul (.mul (.mul (.var 0) (.var 0)) (.sub (.sub (.mul (.var 0) (.var 0)) (.mul (.const 2) (.mul (.var 1) (.var 1)))) (.mul (.const 2) (.mul (.var 2) (.var 2)))))
                        (.mul (.const 2) (.mul (.var 1) (.var 3))))) rfl
  · -- (P * A1).m12 = (P * A1).m21
    show P.m10 *f A1.m02 +f P.m11 *f A1.m12 +f P.m12 *f A1.m22 +f P.m13 *f A1.m32 =
         P.m20 *f A1.m01 +f P.m21 *f A1.m11 +f P.m22 *f A1.m21 +f P.m23 *f A1.m31
    let env : Nat → K := fun | 0 => lam | 1 => a | 2 => b | 3 => g2 | _ => fzero
    simpa [P, P_D2Q4, A1, A1_D2Q4, intToF_zero, mul_zero_f, zero_mul_f, add_zero_f, zero_add_f, evalExpr, env] using evalExpr_eq_of_norm_eq (env := env)
      (e1 := .const 0)
      (e2 := .add (.mul (.mul (.const 2) (.sub (.mul (.var 0) (.var 0)) (.mul (.const 4) (.mul (.var 1) (.var 1)))))
                        (.neg (.mul (.var 2) (.var 3))))
                  (.mul (.mul (.mul (.const 2) (.var 2)) (.sub (.mul (.var 0) (.var 0)) (.mul (.const 4) (.mul (.var 1) (.var 1)))))
                        (.var 3))) rfl
  · -- (P * A1).m13 = (P * A1).m31
    apply mul2_eq
    show intToF 2 *f (P.m10 *f A1.m03 +f P.m11 *f A1.m13 +f P.m12 *f A1.m23 +f P.m13 *f A1.m33) =
         intToF 2 *f (P.m30 *f A1.m01 +f P.m31 *f A1.m11 +f P.m32 *f A1.m21 +f P.m33 *f A1.m31)
    rw [pull2, pull2, ha1_13]
    let env : Nat → K := fun | 0 => lam | 1 => a | 2 => b | 3 => g2 | _ => fzero
    simpa [P, P_D2Q4, A1, A1_D2Q4, intToF_zero, mul_zero_f, zero_mul_f, add_zero_f, zero_add_f, evalExpr, env] using evalExpr_eq_of_norm_eq (env := env)
      (e1 := .mul (.mul (.const 2) (.sub (.mul (.var 0) (.var 0)) (.mul (.const 4) (.mul (.var 2) (.var 2)))))
                  (.mul (.var 3) (.mul (.var 0) (.var 0))))
      (e2 := .add (.add (.mul (.neg (.mul (.mul (.const 2) (.var 1)) (.sub (.mul (.var 0) (.var 0)) (.mul (.const 4) (.mul (.var 2) (.var 2))))))
                              (.mul (.const 2) (.neg (.mul (.var 1) (.var 3)))))
                        (.mul (.mul (.mul (.const 2) (.var 2)) (.sub (.mul (.var 0) (.var 0)) (.mul (.const 4) (.mul (.var 1) (.var 1)))))
                              (.mul (.const 2) (.neg (.mul (.var 2) (.var 3))))))
                  (.mul (.mul (.mul (.var 0) (.var 0)) (.sub (.sub (.mul (.var 0) (.var 0)) (.mul (.const 2) (.mul (.var 1) (.var 1)))) (.mul (.const 2) (.mul (.var 2) (.var 2)))))
                        (.mul (.const 2) (.var 3)))) rfl
  · -- (P * A1).m23 = (P * A1).m32
    show P.m20 *f A1.m03 +f P.m21 *f A1.m13 +f P.m22 *f A1.m23 +f P.m23 *f A1.m33 =
         P.m30 *f A1.m02 +f P.m31 *f A1.m12 +f P.m32 *f A1.m22 +f P.m33 *f A1.m32
    simp [P, P_D2Q4, A1, A1_D2Q4, mul_zero_f, zero_mul_f, add_zero_f]
  · -- (P * A2).m01 = (P * A2).m10
    show P.m00 *f A2.m01 +f P.m01 *f A2.m11 +f P.m02 *f A2.m21 +f P.m03 *f A2.m31 =
         P.m10 *f A2.m00 +f P.m11 *f A2.m10 +f P.m12 *f A2.m20 +f P.m13 *f A2.m30
    let env : Nat → K := fun | 0 => lam | 1 => a | 2 => b | 3 => g1 | _ => fzero
    simpa [P, P_D2Q4, A2, A2_D2Q4, intToF_zero, mul_zero_f, zero_mul_f, add_zero_f, zero_add_f, evalExpr, env] using evalExpr_eq_of_norm_eq (env := env)
      (e1 := .const 0)
      (e2 := .add (.mul (.mul (.const 2) (.sub (.mul (.var 0) (.var 0)) (.mul (.const 4) (.mul (.var 2) (.var 2)))))
                        (.neg (.mul (.mul (.var 1) (.var 2)) (.var 3))))
                  (.mul (.neg (.mul (.mul (.const 2) (.var 1)) (.sub (.mul (.var 0) (.var 0)) (.mul (.const 4) (.mul (.var 2) (.var 2))))))
                        (.neg (.mul (.var 2) (.var 3))))) rfl
  · -- (P * A2).m02 = (P * A2).m20
    apply mul2_eq
    show intToF 2 *f (P.m00 *f A2.m02 +f P.m01 *f A2.m12 +f P.m02 *f A2.m22 +f P.m03 *f A2.m32) =
         intToF 2 *f (P.m20 *f A2.m00 +f P.m21 *f A2.m10 +f P.m22 *f A2.m20 +f P.m23 *f A2.m30)
    rw [pull2, pull2, ha2_20]
    let env : Nat → K := fun | 0 => lam | 1 => a | 2 => b | 3 => g1 | _ => fzero
    simpa [P, P_D2Q4, A2, A2_D2Q4, intToF_zero, mul_zero_f, zero_mul_f, add_zero_f, zero_add_f, evalExpr, env] using evalExpr_eq_of_norm_eq (env := env)
      (e1 := .mul (.mul (.sub (.mul (.var 0) (.var 0)) (.mul (.const 4) (.mul (.var 1) (.var 1))))
                        (.sub (.mul (.var 0) (.var 0)) (.mul (.const 4) (.mul (.var 2) (.var 2)))))
                  (.mul (.const 2) (.var 3)))
      (e2 := .add (.mul (.mul (.const 2) (.sub (.mul (.var 0) (.var 0)) (.mul (.const 4) (.mul (.var 1) (.var 1)))))
                        (.mul (.var 3) (.add (.neg (.mul (.const 2) (.mul (.var 2) (.var 2)))) (.mul (.var 0) (.var 0)))))
                  (.mul (.mul (.mul (.const 2) (.var 2)) (.sub (.mul (.var 0) (.var 0)) (.mul (.const 4) (.mul (.var 1) (.var 1)))))
                        (.mul (.const 2) (.neg (.mul (.var 2) (.var 3)))))) rfl
  · -- (P * A2).m03 = (P * A2).m30
    apply mul2_eq
    show intToF 2 *f (P.m00 *f A2.m03 +f P.m01 *f A2.m13 +f P.m02 *f A2.m23 +f P.m03 *f A2.m33) =
         intToF 2 *f (P.m30 *f A2.m00 +f P.m31 *f A2.m10 +f P.m32 *f A2.m20 +f P.m33 *f A2.m30)
    rw [pull2, pull2, ha2_20]
    let env : Nat → K := fun | 0 => lam | 1 => a | 2 => b | 3 => g1 | _ => fzero
    simpa [P, P_D2Q4, A2, A2_D2Q4, intToF_zero, mul_zero_f, zero_mul_f, add_zero_f, zero_add_f, evalExpr, env] using evalExpr_eq_of_norm_eq (env := env)
      (e1 := .const 0)
      (e2 := .add (.add (.mul (.neg (.mul (.mul (.const 2) (.var 1)) (.sub (.mul (.var 0) (.var 0)) (.mul (.const 4) (.mul (.var 2) (.var 2))))))
                              (.mul (.const 2) (.neg (.mul (.mul (.var 1) (.var 2)) (.var 3)))))
                        (.mul (.mul (.mul (.const 2) (.var 2)) (.sub (.mul (.var 0) (.var 0)) (.mul (.const 4) (.mul (.var 1) (.var 1)))))
                              (.mul (.var 3) (.add (.neg (.mul (.const 2) (.mul (.var 2) (.var 2)))) (.mul (.var 0) (.var 0))))))
                  (.mul (.mul (.mul (.var 0) (.var 0)) (.sub (.sub (.mul (.var 0) (.var 0)) (.mul (.const 2) (.mul (.var 1) (.var 1)))) (.mul (.const 2) (.mul (.var 2) (.var 2)))))
                        (.mul (.const 2) (.neg (.mul (.var 2) (.var 3)))))) rfl
  · -- (P * A2).m12 = (P * A2).m21
    show P.m10 *f A2.m02 +f P.m11 *f A2.m12 +f P.m12 *f A2.m22 +f P.m13 *f A2.m32 =
         P.m20 *f A2.m01 +f P.m21 *f A2.m11 +f P.m22 *f A2.m21 +f P.m23 *f A2.m31
    let env : Nat → K := fun | 0 => lam | 1 => a | 2 => b | 3 => g2 | _ => fzero
    simpa [P, P_D2Q4, A2, A2_D2Q4, intToF_zero, mul_zero_f, zero_mul_f, add_zero_f, zero_add_f, evalExpr, env] using evalExpr_eq_of_norm_eq (env := env)
      (e1 := .add (.mul (.mul (.const 2) (.sub (.mul (.var 0) (.var 0)) (.mul (.const 4) (.mul (.var 2) (.var 2)))))
                        (.neg (.mul (.var 1) (.var 3))))
                  (.mul (.neg (.mul (.mul (.const 2) (.var 1)) (.sub (.mul (.var 0) (.var 0)) (.mul (.const 4) (.mul (.var 2) (.var 2))))))
                        (.neg (.var 3))))
      (e2 := .const 0) rfl
  · -- (P * A2).m13 = (P * A2).m31
    show P.m10 *f A2.m03 +f P.m11 *f A2.m13 +f P.m12 *f A2.m23 +f P.m13 *f A2.m33 =
         P.m30 *f A2.m01 +f P.m31 *f A2.m11 +f P.m32 *f A2.m21 +f P.m33 *f A2.m31
    simp [P, P_D2Q4, A2, A2_D2Q4, mul_zero_f, zero_mul_f, add_zero_f]
  · -- (P * A2).m23 = (P * A2).m32
    apply mul2_eq
    show intToF 2 *f (P.m20 *f A2.m03 +f P.m21 *f A2.m13 +f P.m22 *f A2.m23 +f P.m23 *f A2.m33) =
         intToF 2 *f (P.m30 *f A2.m02 +f P.m31 *f A2.m12 +f P.m32 *f A2.m22 +f P.m33 *f A2.m32)
    rw [pull2, pull2, ha2_23]
    let env : Nat → K := fun | 0 => lam | 1 => a | 2 => b | 3 => g2 | _ => fzero
    simpa [P, P_D2Q4, A2, A2_D2Q4, intToF_zero, mul_zero_f, zero_mul_f, add_zero_f, zero_add_f, evalExpr, env] using evalExpr_eq_of_norm_eq (env := env)
      (e1 := .mul (.mul (.const 2) (.sub (.mul (.var 0) (.var 0)) (.mul (.const 4) (.mul (.var 1) (.var 1)))))
                  (.neg (.mul (.var 3) (.mul (.var 0) (.var 0)))))
      (e2 := .add (.add (.mul (.neg (.mul (.mul (.const 2) (.var 1)) (.sub (.mul (.var 0) (.var 0)) (.mul (.const 4) (.mul (.var 2) (.var 2))))))
                              (.mul (.const 2) (.neg (.mul (.var 1) (.var 3)))))
                        (.mul (.mul (.mul (.const 2) (.var 2)) (.sub (.mul (.var 0) (.var 0)) (.mul (.const 4) (.mul (.var 1) (.var 1)))))
                              (.mul (.const 2) (.neg (.mul (.var 2) (.var 3))))))
                  (.mul (.mul (.mul (.var 0) (.var 0)) (.sub (.sub (.mul (.var 0) (.var 0)) (.mul (.const 2) (.mul (.var 1) (.var 1)))) (.mul (.const 2) (.mul (.var 2) (.var 2)))))
                        (.mul (.const 2) (.neg (.var 3))))) rfl
/-- Exact Sylvester leading principal minors M1..M4 of P_D2Q4 and exact SPD equivalence:
    P_D2Q4.IsSPD <-> (4*a^2 < lam^2 /\ 4*b^2 < lam^2). -/
theorem p_d2q4_spd_iff (lam a b : K) :
    (P_D2Q4 lam a b).IsSPD ↔
    (intToF 4 *f (a *f a) <f lam *f lam ∧ intToF 4 *f (b *f b) <f lam *f lam) := by
  let P := P_D2Q4 lam a b
  let da := lam *f lam -f intToF 4 *f (a *f a)
  let db := lam *f lam -f intToF 4 *f (b *f b)
  have hm1 : P.minor1 = da *f db := rfl
  have hm2 : P.minor2 = intToF 2 *f da *f (db *f db) := by
    let env : Nat → K := fun | 0 => lam | 1 => a | 2 => b | _ => fzero
    simpa [Mat3.minor2, Mat4.minor2, P, P_D2Q4, da, db, intToF_zero, mul_zero_f, zero_mul_f, add_zero_f, zero_add_f, evalExpr, env] using evalExpr_eq_of_norm_eq (env := env)
      (e1 := .sub (.mul (.mul (.sub (.mul (.var 0) (.var 0)) (.mul (.const 4) (.mul (.var 1) (.var 1))))
                              (.sub (.mul (.var 0) (.var 0)) (.mul (.const 4) (.mul (.var 2) (.var 2)))))
                        (.mul (.const 2) (.sub (.mul (.var 0) (.var 0)) (.mul (.const 4) (.mul (.var 2) (.var 2))))))
                  (.mul (.const 0) (.const 0)))
      (e2 := .mul (.mul (.const 2) (.sub (.mul (.var 0) (.var 0)) (.mul (.const 4) (.mul (.var 1) (.var 1)))))
                  (.mul (.sub (.mul (.var 0) (.var 0)) (.mul (.const 4) (.mul (.var 2) (.var 2))))
                        (.sub (.mul (.var 0) (.var 0)) (.mul (.const 4) (.mul (.var 2) (.var 2)))))) rfl
  have hm3 : P.minor3 = intToF 4 *f (da *f da) *f (db *f db) := by
    let env : Nat → K := fun | 0 => lam | 1 => a | 2 => b | _ => fzero
    simpa [Mat4.minor3, Mat3.det, P, P_D2Q4, da, db, intToF_zero, mul_zero_f, zero_mul_f, add_zero_f, zero_add_f, evalExpr, env] using evalExpr_eq_of_norm_eq (env := env)
      (e1 := .add (.sub (.mul (.mul (.sub (.mul (.var 0) (.var 0)) (.mul (.const 4) (.mul (.var 1) (.var 1))))
                                    (.sub (.mul (.var 0) (.var 0)) (.mul (.const 4) (.mul (.var 2) (.var 2)))))
                              (.sub (.mul (.mul (.const 2) (.sub (.mul (.var 0) (.var 0)) (.mul (.const 4) (.mul (.var 2) (.var 2)))))
                                          (.mul (.const 2) (.sub (.mul (.var 0) (.var 0)) (.mul (.const 4) (.mul (.var 1) (.var 1))))))
                                    (.mul (.const 0) (.const 0))))
                        (.mul (.const 0) (.sub (.mul (.const 0) (.mul (.const 2) (.sub (.mul (.var 0) (.var 0)) (.mul (.const 4) (.mul (.var 1) (.var 1)))))) (.mul (.const 0) (.const 0)))))
                  (.mul (.const 0) (.sub (.mul (.const 0) (.const 0)) (.mul (.mul (.const 2) (.sub (.mul (.var 0) (.var 0)) (.mul (.const 4) (.mul (.var 2) (.var 2))))) (.const 0)))))
      (e2 := .mul (.mul (.const 4) (.mul (.sub (.mul (.var 0) (.var 0)) (.mul (.const 4) (.mul (.var 1) (.var 1))))
                                        (.sub (.mul (.var 0) (.var 0)) (.mul (.const 4) (.mul (.var 1) (.var 1))))))
                  (.mul (.sub (.mul (.var 0) (.var 0)) (.mul (.const 4) (.mul (.var 2) (.var 2))))
                        (.sub (.mul (.var 0) (.var 0)) (.mul (.const 4) (.mul (.var 2) (.var 2)))))) rfl
  have hm4 : P.det = intToF 4 *f (da *f da *f da) *f (db *f db *f db) := by
    let env : Nat → K := fun | 0 => lam | 1 => a | 2 => b | _ => fzero
    simp only [Mat4.det, Mat3.det, P, P_D2Q4, mul_zero_f, zero_mul_f, sub_eq_add_neg_f, neg_zero_f, add_zero_f, zero_add_f]
    let env : Nat → K := fun | 0 => lam | 1 => a | 2 => b | _ => fzero
    simpa [da, db, sub_eq_add_neg_f, evalExpr, env] using evalExpr_eq_of_norm_eq (env := env)
      (e1 := .mul (.mul (.sub (.mul (.var 0) (.var 0)) (.mul (.const 4) (.mul (.var 1) (.var 1))))
                        (.sub (.mul (.var 0) (.var 0)) (.mul (.const 4) (.mul (.var 2) (.var 2)))))
                  (.add (.mul (.mul (.const 2) (.sub (.mul (.var 0) (.var 0)) (.mul (.const 4) (.mul (.var 2) (.var 2)))))
                                    (.sub (.mul (.mul (.const 2) (.sub (.mul (.var 0) (.var 0)) (.mul (.const 4) (.mul (.var 1) (.var 1)))))
                                                (.mul (.mul (.var 0) (.var 0)) (.sub (.sub (.mul (.var 0) (.var 0)) (.mul (.const 2) (.mul (.var 1) (.var 1)))) (.mul (.const 2) (.mul (.var 2) (.var 2))))))
                                          (.mul (.mul (.mul (.const 2) (.var 2)) (.sub (.mul (.var 0) (.var 0)) (.mul (.const 4) (.mul (.var 1) (.var 1)))))
                                                (.mul (.mul (.const 2) (.var 2)) (.sub (.mul (.var 0) (.var 0)) (.mul (.const 4) (.mul (.var 1) (.var 1))))))))
                        (.mul (.neg (.mul (.mul (.const 2) (.var 1)) (.sub (.mul (.var 0) (.var 0)) (.mul (.const 4) (.mul (.var 2) (.var 2))))))
                              (.neg (.mul (.mul (.const 2) (.sub (.mul (.var 0) (.var 0)) (.mul (.const 4) (.mul (.var 1) (.var 1)))))
                                          (.neg (.mul (.mul (.const 2) (.var 1)) (.sub (.mul (.var 0) (.var 0)) (.mul (.const 4) (.mul (.var 2) (.var 2)))))))))))
      (e2 := .mul (.mul (.const 4)
                        (.mul (.mul (.sub (.mul (.var 0) (.var 0)) (.mul (.const 4) (.mul (.var 1) (.var 1))))
                                    (.sub (.mul (.var 0) (.var 0)) (.mul (.const 4) (.mul (.var 1) (.var 1)))))
                              (.sub (.mul (.var 0) (.var 0)) (.mul (.const 4) (.mul (.var 1) (.var 1))))))
                  (.mul (.mul (.sub (.mul (.var 0) (.var 0)) (.mul (.const 4) (.mul (.var 2) (.var 2))))
                              (.sub (.mul (.var 0) (.var 0)) (.mul (.const 4) (.mul (.var 2) (.var 2)))))
                        (.sub (.mul (.var 0) (.var 0)) (.mul (.const 4) (.mul (.var 2) (.var 2)))))) rfl
  constructor
  · intro ⟨_, hM1, hM2, _, _⟩
    rw [hm1] at hM1
    rw [hm2] at hM2
    have h2m1_pos : fzero <f intToF 2 *f (da *f db) :=
      mul_pos_f (natToF_pos (by omega : 0 < 2)) hM1
    have hdb_eq : intToF 2 *f da *f (db *f db) = (intToF 2 *f (da *f db)) *f db := by
      let env : Nat → K := fun | 0 => da | 1 => db | _ => fzero
      simpa [intToF_zero, mul_zero_f, zero_mul_f, add_zero_f, zero_add_f, evalExpr, env] using evalExpr_eq_of_norm_eq (env := env)
        (e1 := .mul (.mul (.const 2) (.var 0)) (.mul (.var 1) (.var 1)))
        (e2 := .mul (.mul (.const 2) (.mul (.var 0) (.var 1))) (.var 1)) rfl
    rw [hdb_eq] at hM2
    have hdb_div := div_pos_f hM2 h2m1_pos
    rw [mul_div_cancel_left_f (pos_ne_zero_f h2m1_pos)] at hdb_div
    have hda_div := div_pos_f hM1 hdb_div
    rw [mul_div_cancel_f da (pos_ne_zero_f hdb_div)] at hda_div
    exact ⟨lt_of_sub_pos_f hda_div, lt_of_sub_pos_f hdb_div⟩
  · intro ⟨ha, hb⟩
    have hda : fzero <f da := sub_pos_of_lt_f ha
    have hdb : fzero <f db := sub_pos_of_lt_f hb
    refine ⟨p_d2q4_isSym lam a b, ?_, ?_, ?_, ?_⟩
    · rw [hm1]; exact mul_pos_f hda hdb
    · rw [hm2]; exact mul_pos_f (mul_pos_f (natToF_pos (by omega : 0 < 2)) hda) (mul_pos_f hdb hdb)
    · rw [hm3]; exact mul_pos_f (mul_pos_f (natToF_pos (by omega : 0 < 4)) (mul_pos_f hda hda)) (mul_pos_f hdb hdb)
    · rw [hm4]; exact mul_pos_f (mul_pos_f (natToF_pos (by omega : 0 < 4)) (mul_pos_f (mul_pos_f hda hda) hda)) (mul_pos_f (mul_pos_f hdb hdb) hdb)
end TwoDimRigidity
end VLBMConjecture