/-
  VLBMConjecture/D1Q2Counterexample.lean
  Theorem 2: Unconditional refutation of the converse conjecture in D1Q2.
  - Exact discriminant of A_D1Q2(lam, v, w) is strictly positive for all v in R and w != 1, 2.
  - At w = 2, gamma1(2) = 0, gamma2(2) = 1, so A_D1Q2(lam, v, 2) = diag(v, -v).
  - Explicit integer SPD witness P_cex = [[37, 1], [1, 1]] at (lam, v, w) = (1, 2, 3/2).
-/
import VLBMConjecture.StrangSplitting
namespace VLBMConjecture
section D1Q2Counterexample
variable {K : Type} [OrderedField K]
/-- Exact D1Q2 equivalent system transport matrix (Guillon-Helie-Helluy Sec. 7.1):
    A = [[v, g1], [(lam^2 - v^2) * g1, -v * g2]]. -/
def A_D1Q2 (lam v w : K) : Mat2 K where
  m00 := v
  m01 := gamma1 w
  m10 := (lam *f lam -f v *f v) *f gamma1 w
  m11 := -f (v *f gamma2 w)
/-- Helper: 3*w^2 - 8*w + 8 = (3w - 4)^2 / 3 + 8/3 > 0 for all w in K. -/
theorem d1q2_omega_quad_pos (w : K) :
    fzero <f (intToF 3 *f (w *f w) -f intToF 8 *f w +f intToF 8) := by
  have h3 : (fzero : K) <f intToF 3 := natToF_pos (by omega : 0 < 3)
  have h8 : (fzero : K) <f intToF 8 := natToF_pos (by omega : 0 < 8)
  let t := intToF 3 *f w -f intToF 4
  have hid : intToF 3 *f (intToF 3 *f (w *f w) -f intToF 8 *f w +f intToF 8) =
      t *f t +f intToF 8 := by
    let env : Nat → K := fun | 0 => w | _ => fzero
    simpa [evalExpr, env] using evalExpr_eq_of_norm_eq (env := env)
      (e1 := .mul (.const 3) (.add (.sub (.mul (.const 3) (.mul (.var 0) (.var 0))) (.mul (.const 8) (.var 0))) (.const 8)))
      (e2 := .add (.mul (.sub (.mul (.const 3) (.var 0)) (.const 4)) (.sub (.mul (.const 3) (.var 0)) (.const 4))) (.const 8)) rfl
  have hrhs : fzero <f (t *f t +f intToF 8) := add_nonneg_pos_f (sq_nonneg_f t) h8
  rw [← hid] at hrhs
  have hdiv := div_pos_f hrhs h3
  have hne3 : (intToF 3 : K) ≠ fzero := pos_ne_zero_f h3
  have hsimp : (intToF 3 *f (intToF 3 *f (w *f w) -f intToF 8 *f w +f intToF 8)) /f intToF 3 =
      intToF 3 *f (w *f w) -f intToF 8 *f w +f intToF 8 :=
    mul_div_cancel_left_f hne3 _
  rw [hsimp] at hdiv
  exact hdiv
/-- Exact D1Q2 discriminant identity in cleared-denominator form (multiplying by 64*(w-1)^4 > 0):
    For any g1, g2 satisfying 8*(w-1)^2 * g1 = (w-2)^2*(w^2-2w+2) and 2*(w-1)^2 * g2 = (w-1)^4 + 1,
    64*(w-1)^4 * ((v - v*g2)^2 + 4*(v^2*g2 + (lam^2 - v^2)*g1^2))
      = 4*(w^2-2w+2)^2 * ((w-2)^4 * lam^2 + w^2 * (3w^2 - 8w + 8) * v^2). -/
theorem d1q2_disc_cleared (lam v w g1 g2 : K)
    (hg1 : intToF 8 *f ((w -f fone) *f (w -f fone)) *f g1 =
           (w -f intToF 2) *f (w -f intToF 2) *f (w *f w -f intToF 2 *f w +f intToF 2))
    (hg2 : intToF 2 *f ((w -f fone) *f (w -f fone)) *f g2 =
           ((w -f fone) *f (w -f fone)) *f ((w -f fone) *f (w -f fone)) +f fone) :
    let r2 := (w -f fone) *f (w -f fone)
    let D := intToF 64 *f (r2 *f r2)
    let disc := (v -f v *f g2) *f (v -f v *f g2) +f intToF 4 *f (v *f v *f g2 +f (lam *f lam -f v *f v) *f (g1 *f g1))
    D *f disc = intToF 4 *f ((w *f w -f intToF 2 *f w +f intToF 2) *f (w *f w -f intToF 2 *f w +f intToF 2)) *f
      (((w -f intToF 2) *f (w -f intToF 2) *f ((w -f intToF 2) *f (w -f intToF 2))) *f (lam *f lam) +f
        (w *f w) *f (intToF 3 *f (w *f w) -f intToF 8 *f w +f intToF 8) *f (v *f v)) := by
  intro r2 D disc
  let G1 := intToF 8 *f r2 *f g1
  let G2 := intToF 2 *f r2 *f g2
  have hdist : D *f disc =
      intToF 16 *f (v *f (intToF 2 *f r2) -f v *f G2) *f (v *f (intToF 2 *f r2) -f v *f G2) +f
      intToF 128 *f (r2 *f (v *f v *f G2)) +f
      intToF 4 *f ((lam *f lam -f v *f v) *f (G1 *f G1)) := by
    let env : Nat → K := fun | 0 => r2 | 1 => g1 | 2 => g2 | 3 => lam | 4 => v | _ => fzero
    simpa [evalExpr, env, D, disc, G1, G2] using evalExpr_eq_of_norm_eq (env := env)
      (e1 := .mul (.mul (.const 64) (.mul (.var 0) (.var 0)))
                  (.add (.mul (.sub (.var 4) (.mul (.var 4) (.var 2))) (.sub (.var 4) (.mul (.var 4) (.var 2))))
                        (.mul (.const 4) (.add (.mul (.mul (.var 4) (.var 4)) (.var 2))
                                               (.mul (.sub (.mul (.var 3) (.var 3)) (.mul (.var 4) (.var 4)))
                                                     (.mul (.var 1) (.var 1)))))))
      (e2 := .add (.add (.mul (.mul (.const 16) (.sub (.mul (.var 4) (.mul (.const 2) (.var 0)))
                                                      (.mul (.var 4) (.mul (.mul (.const 2) (.var 0)) (.var 2)))))
                              (.sub (.mul (.var 4) (.mul (.const 2) (.var 0)))
                                    (.mul (.var 4) (.mul (.mul (.const 2) (.var 0)) (.var 2)))))
                        (.mul (.const 128) (.mul (.var 0) (.mul (.mul (.var 4) (.var 4)) (.mul (.mul (.const 2) (.var 0)) (.var 2))))))
                  (.mul (.const 4) (.mul (.sub (.mul (.var 3) (.var 3)) (.mul (.var 4) (.var 4)))
                                         (.mul (.mul (.mul (.const 8) (.var 0)) (.var 1))
                                               (.mul (.mul (.const 8) (.var 0)) (.var 1)))))) rfl
  rw [hdist]
  change intToF 16 *f (v *f (intToF 2 *f r2) -f v *f G2) *f (v *f (intToF 2 *f r2) -f v *f G2) +f
      intToF 128 *f (r2 *f (v *f v *f G2)) +f
      intToF 4 *f ((lam *f lam -f v *f v) *f (G1 *f G1)) = _
  have hG1 : G1 = (w -f intToF 2) *f (w -f intToF 2) *f (w *f w -f intToF 2 *f w +f intToF 2) := hg1
  have hG2 : G2 = r2 *f r2 +f fone := hg2
  rw [hG1, hG2]
  let env : Nat → K := fun | 0 => w | 1 => lam | 2 => v | _ => fzero
  simpa [evalExpr, intToF_one, env, r2] using evalExpr_eq_of_norm_eq (env := env)
    (e1 := .add (.add (.mul (.mul (.const 16)
                                   (.sub (.mul (.var 2) (.mul (.const 2) (.mul (.sub (.var 0) (.const 1)) (.sub (.var 0) (.const 1)))))
                                         (.mul (.var 2) (.add (.mul (.mul (.sub (.var 0) (.const 1)) (.sub (.var 0) (.const 1)))
                                                                    (.mul (.sub (.var 0) (.const 1)) (.sub (.var 0) (.const 1))))
                                                              (.const 1)))))
                              (.sub (.mul (.var 2) (.mul (.const 2) (.mul (.sub (.var 0) (.const 1)) (.sub (.var 0) (.const 1)))))
                                    (.mul (.var 2) (.add (.mul (.mul (.sub (.var 0) (.const 1)) (.sub (.var 0) (.const 1)))
                                                               (.mul (.sub (.var 0) (.const 1)) (.sub (.var 0) (.const 1))))
                                                         (.const 1)))))
                        (.mul (.const 128)
                              (.mul (.mul (.sub (.var 0) (.const 1)) (.sub (.var 0) (.const 1)))
                                    (.mul (.mul (.var 2) (.var 2))
                                          (.add (.mul (.mul (.sub (.var 0) (.const 1)) (.sub (.var 0) (.const 1)))
                                                      (.mul (.sub (.var 0) (.const 1)) (.sub (.var 0) (.const 1))))
                                                (.const 1))))))
                  (.mul (.const 4)
                        (.mul (.sub (.mul (.var 1) (.var 1)) (.mul (.var 2) (.var 2)))
                              (.mul (.mul (.mul (.sub (.var 0) (.const 2)) (.sub (.var 0) (.const 2)))
                                          (.add (.sub (.mul (.var 0) (.var 0)) (.mul (.const 2) (.var 0))) (.const 2)))
                                    (.mul (.mul (.sub (.var 0) (.const 2)) (.sub (.var 0) (.const 2)))
                                          (.add (.sub (.mul (.var 0) (.var 0)) (.mul (.const 2) (.var 0))) (.const 2)))))))
    (e2 := .mul (.mul (.const 4)
                      (.mul (.add (.sub (.mul (.var 0) (.var 0)) (.mul (.const 2) (.var 0))) (.const 2))
                            (.add (.sub (.mul (.var 0) (.var 0)) (.mul (.const 2) (.var 0))) (.const 2))))
                (.add (.mul (.mul (.mul (.sub (.var 0) (.const 2)) (.sub (.var 0) (.const 2)))
                                  (.mul (.sub (.var 0) (.const 2)) (.sub (.var 0) (.const 2))))
                            (.mul (.var 1) (.var 1)))
                      (.mul (.mul (.mul (.var 0) (.var 0))
                                  (.add (.sub (.mul (.const 3) (.mul (.var 0) (.var 0))) (.mul (.const 8) (.var 0))) (.const 8)))
                            (.mul (.var 2) (.var 2))))) rfl
/-- Global positivity of the D1Q2 discriminant for all w != 1, 2, lam > 0, and ALL v in K. -/
theorem d1q2_disc_pos (lam v w : K) (hlam : fzero <f lam)
    (hm1 : (w -f fone) ≠ fzero) (hm2 : (w -f intToF 2) ≠ fzero) :
    fzero <f (A_D1Q2 lam v w).disc := by
  let r2 := (w -f fone) *f (w -f fone)
  have hr2_pos : fzero <f r2 := sq_pos_of_ne_zero hm1
  have hden8_pos : fzero <f intToF 8 *f r2 := mul_pos_f (natToF_pos (by omega : 0 < 8)) hr2_pos
  have hden2_pos : fzero <f intToF 2 *f r2 := mul_pos_f (natToF_pos (by omega : 0 < 2)) hr2_pos
  have hg1 : intToF 8 *f r2 *f gamma1 w =
      (w -f intToF 2) *f (w -f intToF 2) *f (w *f w -f intToF 2 *f w +f intToF 2) := by
    show intToF 8 *f r2 *f (_ *f finv (intToF 8 *f r2)) = _
    rw [mul_comm_f (intToF 8 *f r2), mul_assoc_f, inv_mul_cancel_f (pos_ne_zero_f hden8_pos), mul_one_f]
  have hg2 : intToF 2 *f r2 *f gamma2 w = r2 *f r2 +f fone := by
    show intToF 2 *f r2 *f (_ *f finv (intToF 2 *f r2)) = _
    rw [mul_comm_f (intToF 2 *f r2), mul_assoc_f, inv_mul_cancel_f (pos_ne_zero_f hden2_pos), mul_one_f]
  have hdisc_eq : (A_D1Q2 lam v w).disc =
      (v -f v *f gamma2 w) *f (v -f v *f gamma2 w) +f
      intToF 4 *f (v *f v *f gamma2 w +f (lam *f lam -f v *f v) *f (gamma1 w *f gamma1 w)) := by
    let env : Nat → K := fun | 0 => v | 1 => lam | 2 => gamma1 w | 3 => gamma2 w | _ => fzero
    have h4 : (natToF 4 : K) = intToF 4 := rfl
    rw [Mat2.disc, h4]
    simpa [A_D1Q2, Mat2.tr, Mat2.det, evalExpr, env] using
      evalExpr_eq_of_norm_eq (env := env)
        (e1 := .sub (.mul (.add (.var 0) (.neg (.mul (.var 0) (.var 3))))
                           (.add (.var 0) (.neg (.mul (.var 0) (.var 3)))))
                     (.mul (.const 4)
                           (.sub (.mul (.var 0) (.neg (.mul (.var 0) (.var 3))))
                                 (.mul (.var 2) (.mul (.sub (.mul (.var 1) (.var 1)) (.mul (.var 0) (.var 0))) (.var 2))))))
        (e2 := .add (.mul (.sub (.var 0) (.mul (.var 0) (.var 3))) (.sub (.var 0) (.mul (.var 0) (.var 3))))
                    (.mul (.const 4) (.add (.mul (.mul (.var 0) (.var 0)) (.var 3))
                                           (.mul (.sub (.mul (.var 1) (.var 1)) (.mul (.var 0) (.var 0)))
                                                 (.mul (.var 2) (.var 2)))))) rfl
  have hD_pos : fzero <f intToF 64 *f (r2 *f r2) :=
    mul_pos_f (natToF_pos (by omega : 0 < 64)) (mul_pos_f hr2_pos hr2_pos)
  have hcleared := d1q2_disc_cleared lam v w (gamma1 w) (gamma2 w) hg1 hg2
  -- Show RHS > 0:
  have hq : w *f w -f intToF 2 *f w +f intToF 2 = r2 +f fone := by
    let env : Nat → K := fun | 0 => w | _ => fzero
    simpa [evalExpr, intToF_one, env, r2] using evalExpr_eq_of_norm_eq (env := env)
      (e1 := .add (.sub (.mul (.var 0) (.var 0)) (.mul (.const 2) (.var 0))) (.const 2))
      (e2 := .add (.mul (.sub (.var 0) (.const 1)) (.sub (.var 0) (.const 1))) (.const 1)) rfl
  have hq_pos : fzero <f (w *f w -f intToF 2 *f w +f intToF 2) := by
    rw [hq]; exact add_pos_f hr2_pos zero_lt_one_f
  have hwm2_4 : fzero <f ((w -f intToF 2) *f (w -f intToF 2) *f ((w -f intToF 2) *f (w -f intToF 2))) :=
    mul_pos_f (sq_pos_of_ne_zero hm2) (sq_pos_of_ne_zero hm2)
  have hterm1 : fzero <f ((w -f intToF 2) *f (w -f intToF 2) *f ((w -f intToF 2) *f (w -f intToF 2))) *f (lam *f lam) :=
    mul_pos_f hwm2_4 (mul_pos_f hlam hlam)
  have hterm2 : fzero <=f (w *f w) *f (intToF 3 *f (w *f w) -f intToF 8 *f w +f intToF 8) *f (v *f v) :=
    mul_nonneg_f (mul_nonneg_f (sq_nonneg_f w) (Or.inl (d1q2_omega_quad_pos w))) (sq_nonneg_f v)
  have hrhs_pos : fzero <f intToF 4 *f ((w *f w -f intToF 2 *f w +f intToF 2) *f (w *f w -f intToF 2 *f w +f intToF 2)) *f
      (((w -f intToF 2) *f (w -f intToF 2) *f ((w -f intToF 2) *f (w -f intToF 2))) *f (lam *f lam) +f
        (w *f w) *f (intToF 3 *f (w *f w) -f intToF 8 *f w +f intToF 8) *f (v *f v)) :=
    mul_pos_f (mul_pos_f (natToF_pos (by omega : 0 < 4)) (mul_pos_f hq_pos hq_pos)) (add_pos_nonneg_f hterm1 hterm2)
  rw [← hcleared] at hrhs_pos
  have hdiv := div_pos_f hrhs_pos hD_pos
  have hneD := pos_ne_zero_f hD_pos
  have hcancel : (intToF 64 *f (r2 *f r2) *f
      ((v -f v *f gamma2 w) *f (v -f v *f gamma2 w) +f
        intToF 4 *f (v *f v *f gamma2 w +f (lam *f lam -f v *f v) *f (gamma1 w *f gamma1 w)))) /f
      (intToF 64 *f (r2 *f r2)) =
      (v -f v *f gamma2 w) *f (v -f v *f gamma2 w) +f
        intToF 4 *f (v *f v *f gamma2 w +f (lam *f lam -f v *f v) *f (gamma1 w *f gamma1 w)) :=
    mul_div_cancel_left_f hneD _
  rw [hcancel] at hdiv
  rw [hdisc_eq]
  exact hdiv
/-- At w = 2, gamma1(2) = 0 and gamma2(2) = 1, so A_D1Q2(lam, v, 2) is diagonal = diag(v, -v)
    and is symmetrized by I_2 for ALL v in K. -/
theorem d1q2_omega_two_decoupled (lam v : K) :
    let A := A_D1Q2 lam v (intToF 2)
    let I2 := Mat2.mk fone fzero fzero fone
    A.m01 = fzero ∧ A.m10 = fzero ∧ (I2.mul A).IsSym := by
  intro A I2
  have h2m2 : (intToF 2 : K) -f intToF 2 = fzero := sub_self_f (intToF 2)
  have hg1 : gamma1 (intToF 2 : K) = fzero := by
    show ((intToF 2 -f intToF 2) *f (intToF 2 -f intToF 2) *f _) /f _ = fzero
    rw [h2m2, zero_mul_f, zero_mul_f, zero_div_f (K := K)]
  have hm01 : A.m01 = fzero := hg1
  have hm10 : A.m10 = fzero := by
    show (lam *f lam -f v *f v) *f gamma1 (intToF 2) = fzero
    rw [hg1, mul_zero_f]
  refine ⟨hm01, hm10, ?_⟩
  show fone *f A.m01 +f fzero *f A.m11 = fzero *f A.m00 +f fone *f A.m10
  rw [hm01, hm10, mul_zero_f, zero_mul_f, zero_mul_f, add_zero_f]
/-- Explicit integer SPD witness for D1Q2 at (lam, v, w) = (1, 2, 3/2):
    P_cex = [[37, 1], [1, 1]] is SPD (37 > 0, det = 36 > 0) and P_cex * A_D1Q2(1, 2, 3/2) is symmetric! -/
theorem d1q2_explicit_integer_counterexample :
    let lam : K := fone
    let v : K := intToF 2
    let w : K := intToF 3 /f intToF 2
    let P : Mat2 K := Mat2.mk (intToF 37) fone fone fone
    P.IsSPD ∧ (P.mul (A_D1Q2 lam v w)).IsSym := by
  intro lam v w P
  have h2_pos : (fzero : K) <f intToF 2 := natToF_pos (by omega : 0 < 2)
  have h2_ne : (intToF 2 : K) ≠ fzero := pos_ne_zero_f h2_pos
  have h32_ne : (intToF 32 : K) ≠ fzero := pos_ne_zero_f (natToF_pos (by omega : 0 < 32))
  have h8_ne : (intToF 8 : K) ≠ fzero := pos_ne_zero_f (natToF_pos (by omega : 0 < 8))
  have h37_pos : (fzero : K) <f intToF 37 := natToF_pos (by omega : 0 < 37)
  have h36_pos : (fzero : K) <f intToF 36 := natToF_pos (by omega : 0 < 36)
  have hdet : P.det = intToF 36 := by
    show intToF 37 *f fone -f fone *f fone = intToF 36
    rw [mul_one_f, mul_one_f, ← intToF_one, intToF_sub]; rfl
  refine ⟨⟨rfl, h37_pos, by rw [hdet]; exact h36_pos⟩, ?_⟩
  have hw2 : intToF 2 *f w = intToF 3 := by
    show intToF 2 *f (intToF 3 *f finv (intToF 2)) = intToF 3
    rw [mul_comm_f (intToF 2), mul_assoc_f, inv_mul_cancel_f h2_ne, mul_one_f]
  have hwm1 : w -f fone ≠ fzero := by
    intro h0
    have h1 := congrArg (fun x => intToF 2 *f x) h0
    rw [mul_zero_f, sub_eq_add_neg_f, left_distrib_f, hw2, mul_neg_f, mul_one_f] at h1
    have h2' : (intToF 3 : K) -f intToF 2 = fone := by
      rw [intToF_sub]; exact intToF_one
    rw [← sub_eq_add_neg_f, h2'] at h1
    exact zero_ne_one_f h1.symm
  have hr2_pos : fzero <f (w -f fone) *f (w -f fone) := sq_pos_of_ne_zero hwm1
  have hden8 : intToF 8 *f ((w -f fone) *f (w -f fone)) ≠ fzero := pos_ne_zero_f (mul_pos_f (natToF_pos (by omega : 0 < 8)) hr2_pos)
  have hden2 : intToF 2 *f ((w -f fone) *f (w -f fone)) ≠ fzero := pos_ne_zero_f (mul_pos_f h2_pos hr2_pos)
  have hsub3 : (intToF 2 *f w -f intToF 2) = fone := by
    rw [hw2, intToF_sub]; exact intToF_one
  have hg1_val : gamma1 w = intToF 5 /f intToF 32 := by
    apply div_eq_div_of_mul_eq hden8 h32_ne
    have hsub1 : (intToF 2 *f w -f intToF 4) = intToF (-1) := by
      rw [hw2, intToF_sub]; rfl
    have hsub2 : (intToF 4 *f (w *f w) -f intToF 8 *f w +f intToF 8) = intToF 5 := by
      have h4w2 : intToF 4 *f (w *f w) = (intToF 2 *f w) *f (intToF 2 *f w) := by
        let env : Nat → K := fun | 0 => w | _ => fzero
        simpa [evalExpr, env] using evalExpr_eq_of_norm_eq (env := env)
          (e1 := .mul (.const 4) (.mul (.var 0) (.var 0)))
          (e2 := .mul (.mul (.const 2) (.var 0)) (.mul (.const 2) (.var 0))) rfl
      have h8w : intToF 8 *f w = intToF 4 *f (intToF 2 *f w) := by
        let env : Nat → K := fun | 0 => w | _ => fzero
        simpa [evalExpr, env] using evalExpr_eq_of_norm_eq (env := env)
          (e1 := .mul (.const 8) (.var 0)) (e2 := .mul (.const 4) (.mul (.const 2) (.var 0))) rfl
      rw [h4w2, h8w, hw2, ← intToF_mul, ← intToF_mul, intToF_sub, ← intToF_add]
      rfl
    have hidL : ((w -f intToF 2) *f (w -f intToF 2) *f (w *f w -f intToF 2 *f w +f intToF 2)) *f intToF 32 =
        intToF 2 *f ((intToF 2 *f w -f intToF 4) *f (intToF 2 *f w -f intToF 4) *f
          (intToF 4 *f (w *f w) -f intToF 8 *f w +f intToF 8)) := by
      let env : Nat → K := fun | 0 => w | _ => fzero
      simpa [evalExpr, env] using evalExpr_eq_of_norm_eq (env := env)
        (e1 := .mul (.mul (.mul (.sub (.var 0) (.const 2)) (.sub (.var 0) (.const 2)))
                          (.add (.sub (.mul (.var 0) (.var 0)) (.mul (.const 2) (.var 0))) (.const 2)))
                    (.const 32))
        (e2 := .mul (.const 2)
                    (.mul (.mul (.sub (.mul (.const 2) (.var 0)) (.const 4))
                                (.sub (.mul (.const 2) (.var 0)) (.const 4)))
                          (.add (.sub (.mul (.const 4) (.mul (.var 0) (.var 0))) (.mul (.const 8) (.var 0))) (.const 8)))) rfl
    have hidR : intToF 5 *f (intToF 8 *f ((w -f fone) *f (w -f fone))) =
        intToF 10 *f ((intToF 2 *f w -f intToF 2) *f (intToF 2 *f w -f intToF 2)) := by
      let env : Nat → K := fun | 0 => w | _ => fzero
      simpa [evalExpr, intToF_one, env] using evalExpr_eq_of_norm_eq (env := env)
        (e1 := .mul (.const 5) (.mul (.const 8) (.mul (.sub (.var 0) (.const 1)) (.sub (.var 0) (.const 1)))))
        (e2 := .mul (.const 10) (.mul (.sub (.mul (.const 2) (.var 0)) (.const 2)) (.sub (.mul (.const 2) (.var 0)) (.const 2)))) rfl
    rw [hidL, hidR, hsub1, hsub2, hsub3, one_mul_f, mul_one_f, ← intToF_mul, ← intToF_mul, ← intToF_mul]
    rfl
  have hg2_val : gamma2 w = intToF 17 /f intToF 8 := by
    apply div_eq_div_of_mul_eq hden2 h8_ne
    apply mul_left_cancel_of_ne_zero h2_ne
    have hidL : intToF 2 *f ((((w -f fone) *f (w -f fone)) *f ((w -f fone) *f (w -f fone)) +f fone) *f intToF 8) =
        (intToF 2 *f w -f intToF 2) *f (intToF 2 *f w -f intToF 2) *f
          ((intToF 2 *f w -f intToF 2) *f (intToF 2 *f w -f intToF 2)) +f intToF 16 := by
      let env : Nat → K := fun | 0 => w | _ => fzero
      simpa [evalExpr, intToF_one, env] using evalExpr_eq_of_norm_eq (env := env)
        (e1 := .mul (.const 2) (.mul (.add (.mul (.mul (.sub (.var 0) (.const 1)) (.sub (.var 0) (.const 1)))
                                                (.mul (.sub (.var 0) (.const 1)) (.sub (.var 0) (.const 1))))
                                          (.const 1))
                                    (.const 8)))
        (e2 := .add (.mul (.mul (.sub (.mul (.const 2) (.var 0)) (.const 2))
                                (.sub (.mul (.const 2) (.var 0)) (.const 2)))
                          (.mul (.sub (.mul (.const 2) (.var 0)) (.const 2))
                                (.sub (.mul (.const 2) (.var 0)) (.const 2))))
                    (.const 16)) rfl
    have hidR : intToF 2 *f (intToF 17 *f (intToF 2 *f ((w -f fone) *f (w -f fone)))) =
        intToF 17 *f ((intToF 2 *f w -f intToF 2) *f (intToF 2 *f w -f intToF 2)) := by
      let env : Nat → K := fun | 0 => w | _ => fzero
      simpa [evalExpr, intToF_one, env] using evalExpr_eq_of_norm_eq (env := env)
        (e1 := .mul (.const 2) (.mul (.const 17) (.mul (.const 2) (.mul (.sub (.var 0) (.const 1)) (.sub (.var 0) (.const 1))))))
        (e2 := .mul (.const 17) (.mul (.sub (.mul (.const 2) (.var 0)) (.const 2)) (.sub (.mul (.const 2) (.var 0)) (.const 2)))) rfl
    rw [hidL, hidR, hsub3, one_mul_f, one_mul_f, ← intToF_one, ← intToF_add, ← intToF_mul]
    rfl
  -- Verify symmetry of P * A_D1Q2(1, 2, 3/2):
  show intToF 37 *f gamma1 w +f fone *f (-f (v *f gamma2 w)) =
       fone *f v +f fone *f ((lam *f lam -f v *f v) *f gamma1 w)
  have hg1_val' : gamma1 w = (intToF 5 : K) /f intToF 32 := hg1_val
  have hg2_val' : gamma2 w = (intToF 17 : K) /f intToF 8 := hg2_val
  rw [hg1_val', hg2_val']
  apply mul_left_cancel_of_ne_zero h32_ne
  have h32_g1 : (intToF 32 : K) *f (intToF 5 /f intToF 32) = intToF 5 := by
    rw [mul_comm_f (intToF 32)]
    change (intToF 5 *f finv (intToF 32)) *f intToF 32 = intToF 5
    rw [mul_assoc_f, inv_mul_cancel_f h32_ne, mul_one_f]
  have h32_g2 : (intToF 32 : K) *f (intToF 17 /f intToF 8) = intToF 4 *f intToF 17 := by
    have h32_48 : (intToF 32 : K) = intToF 4 *f intToF 8 := by rw [← intToF_mul]; rfl
    rw [h32_48, mul_assoc_f, mul_comm_f (intToF 8)]
    change intToF 4 *f ((intToF 17 *f finv (intToF 8)) *f intToF 8) = intToF 4 *f intToF 17
    rw [mul_assoc_f, inv_mul_cancel_f h8_ne, mul_one_f]
  -- Expand both sides after multiplying by 32:
  have hL : intToF 32 *f (intToF 37 *f (intToF 5 /f intToF 32) +f fone *f (-f (v *f (intToF 17 /f intToF 8)))) =
      intToF 37 *f intToF 5 -f intToF 2 *f (intToF 4 *f intToF 17) := by
    rw [left_distrib_f, ← mul_assoc_f (intToF 32), mul_comm_f (intToF 32) (intToF 37),
        mul_assoc_f (intToF 37), h32_g1, one_mul_f, mul_neg_f, ← mul_assoc_f (intToF 32),
        mul_comm_f (intToF 32) v, mul_assoc_f v, h32_g2]
    dsimp only [v]
    rw [← sub_eq_add_neg_f]
  have hR : intToF 32 *f (fone *f v +f fone *f ((lam *f lam -f v *f v) *f (intToF 5 /f intToF 32))) =
      intToF 32 *f intToF 2 +f (intToF 1 -f intToF 4) *f intToF 5 := by
    rw [left_distrib_f, one_mul_f, one_mul_f, ← mul_assoc_f (intToF 32),
        mul_comm_f (intToF 32) (lam *f lam -f v *f v), mul_assoc_f, h32_g1]
    have hl : (lam *f lam -f v *f v : K) = intToF 1 -f intToF 4 := by
      show fone *f fone -f intToF 2 *f intToF 2 = intToF 1 -f intToF 4
      rw [one_mul_f, intToF_one, ← intToF_mul]; rfl
    rw [hl]
  rw [hL, hR, ← intToF_mul, ← intToF_mul, ← intToF_mul, ← intToF_mul,
      intToF_sub, intToF_sub, ← intToF_mul, ← intToF_add]
  rfl
end D1Q2Counterexample
end VLBMConjecture