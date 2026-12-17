/-
  VLBMConjecture/D1Q3Counterexample.lean
  Theorem 3: Refutation of the converse conjecture in D1Q3 with redundant velocity 0.
  - Exact D1Q3 equivalent system matrix A_D1Q3_sub(v) at (lam, alpha, omega) = (1, 1/3, 3/2).
  - Exact cubic discriminant identity 268435456 * disc(A_D1Q3_sub(v)) = f(v^2), where
      f(u) = 11451332475*u^3 + 8683963425*u^2 - 48261975039*u + 29532282571 > 0
    for all u >= 0 via exact sum-of-squares / completing-the-square certificate.
  - Explicit integer SPD symmetrizer witness P_cex3 at v = 1/2 (outside |v| < 1/3).
-/
import VLBMConjecture.D1Q2Counterexample
namespace VLBMConjecture
section D1Q3Counterexample
variable {K : Type} [OrderedField K]
/-- Exact D1Q3 equivalent system transport matrix at (lam, alpha, omega) = (1, 1/3, 3/2):
    A = [[v, 5/32, 0], [(1/3 - v^2)*(5/32), -17*v/8, 17/8], [5*v/48, 17/12, 0]]. -/
def A_D1Q3_sub (v : K) : Mat3 K where
  m00 := v
  m01 := intToF 5 /f intToF 32
  m02 := fzero
  m10 := (fone /f intToF 3 -f v *f v) *f (intToF 5 /f intToF 32)
  m11 := -f (intToF 17 /f intToF 8 *f v)
  m12 := intToF 17 /f intToF 8
  m20 := intToF 5 /f intToF 48 *f v
  m21 := intToF 17 /f intToF 12
  m22 := fzero
/-- Characteristic polynomial coefficients of A_D1Q3_sub(v):
    det(mu I - A) = mu^3 + c2*mu^2 + c1*mu + c0, and its cubic discriminant. -/
def d1q3_c2 (v : K) : K := intToF 9 /f intToF 8 *f v
def d1q3_c1 (v : K) : K :=
  (-f intToF 2151) /f intToF 1024 *f (v *f v) -f intToF 3091 /f intToF 1024
def d1q3_c0 (v : K) : K := intToF 12189 /f intToF 4096 *f v
def cubicDisc (c2 c1 c0 : K) : K :=
  intToF 18 *f c2 *f c1 *f c0
  -f intToF 4 *f (c2 *f c2 *f c2) *f c0
  +f c2 *f c2 *f (c1 *f c1)
  -f intToF 4 *f (c1 *f c1 *f c1)
  -f intToF 27 *f (c0 *f c0)
/-- The cleared-denominator cubic discriminant polynomial f(u) for D1Q3 at (1, 1/3, 3/2). -/
def d1q3_disc_poly (u : K) : K :=
  intToF 11451332475 *f (u *f u *f u)
  +f intToF 8683963425 *f (u *f u)
  -f intToF 48261975039 *f u
  +f intToF 29532282571
/-- Exact SOS / completing-the-square positivity of d1q3_disc_poly(u) for all u >= 0. -/
theorem d1q3_disc_poly_pos (u : K) (hu : fzero <=f u) :
    fzero <f d1q3_disc_poly u := by
  let a2 : K := intToF 31586628375
  let a1 : K := intToF 59713307514
  let a0 : K := intToF 29532282571
  let c3 : K := intToF 11451332475
  let rem := a2 *f (u *f u) -f a1 *f u +f a0
  have hdecomp : d1q3_disc_poly u = c3 *f u *f ((u -f fone) *f (u -f fone)) +f rem := by
    let env : Nat → K := fun | 0 => u | _ => fzero
    simpa [d1q3_disc_poly, rem, a2, a1, a0, c3, intToF_one, evalExpr, env] using
      evalExpr_eq_of_norm_eq (env := env)
        (e1 := .add (.sub (.add (.mul (.const 11451332475) (.mul (.mul (.var 0) (.var 0)) (.var 0)))
                                 (.mul (.const 8683963425) (.mul (.var 0) (.var 0))))
                           (.mul (.const 48261975039) (.var 0)))
                     (.const 29532282571))
        (e2 := .add (.mul (.mul (.const 11451332475) (.var 0))
                          (.mul (.sub (.var 0) (.const 1)) (.sub (.var 0) (.const 1))))
                    (.add (.sub (.mul (.const 31586628375) (.mul (.var 0) (.var 0)))
                                (.mul (.const 59713307514) (.var 0)))
                          (.const 29532282571))) rfl
  have h4a2 : (fzero : K) <f intToF 4 *f a2 :=
    mul_pos_f (natToF_pos (by omega : 0 < 4)) (natToF_pos (by omega : 0 < 31586628375))
  have hsq_id : (intToF 4 *f a2) *f rem =
      (intToF 2 *f a2 *f u -f a1) *f (intToF 2 *f a2 *f u -f a1) +f
      intToF 165621844281137348304 := by
    let env : Nat → K := fun | 0 => u | _ => fzero
    simpa [rem, a2, a1, a0, evalExpr, env] using
      evalExpr_eq_of_norm_eq (env := env)
        (e1 := .mul (.mul (.const 4) (.const 31586628375))
                    (.add (.sub (.mul (.const 31586628375) (.mul (.var 0) (.var 0)))
                                (.mul (.const 59713307514) (.var 0)))
                          (.const 29532282571)))
        (e2 := .add (.mul (.sub (.mul (.mul (.const 2) (.const 31586628375)) (.var 0)) (.const 59713307514))
                          (.sub (.mul (.mul (.const 2) (.const 31586628375)) (.var 0)) (.const 59713307514)))
                    (.const 165621844281137348304)) rfl
  have hconst_pos : (fzero : K) <f intToF 165621844281137348304 :=
    natToF_pos (by omega : 0 < 165621844281137348304)
  have hrhs_pos : fzero <f (intToF 4 *f a2) *f rem := by
    rw [hsq_id]
    exact add_nonneg_pos_f (sq_nonneg_f _) hconst_pos
  have hrem_pos : fzero <f rem := by
    have hdiv := div_pos_f hrhs_pos h4a2
    have hne := pos_ne_zero_f h4a2
    rw [mul_div_cancel_left_f hne rem] at hdiv
    exact hdiv
  have hterm1_nonneg : fzero <=f c3 *f u *f ((u -f fone) *f (u -f fone)) :=
    mul_nonneg_f (mul_nonneg_f (Or.inl (natToF_pos (by omega : 0 < 11451332475))) hu) (sq_nonneg_f _)
  rw [hdecomp]
  exact add_nonneg_pos_f hterm1_nonneg hrem_pos
/-- Exact discriminant identity for A_D1Q3_sub(v):
    2^28 * cubicDisc(c2, c1, c0) = d1q3_disc_poly(v^2) > 0 for all v in K. -/
theorem d1q3_cubic_disc_pos (v : K) :
    fzero <f cubicDisc (d1q3_c2 v) (d1q3_c1 v) (d1q3_c0 v) := by
  have h8_ne : (intToF 8 : K) ≠ fzero := pos_ne_zero_f (natToF_pos (by omega : 0 < 8))
  have h1024_ne : (intToF 1024 : K) ≠ fzero := pos_ne_zero_f (natToF_pos (by omega : 0 < 1024))
  have h4096_ne : (intToF 4096 : K) ≠ fzero := pos_ne_zero_f (natToF_pos (by omega : 0 < 4096))
  have hD_pos : (fzero : K) <f intToF 268435456 := natToF_pos (by omega : 0 < 268435456)
  have hD_ne : (intToF 268435456 : K) ≠ fzero := pos_ne_zero_f hD_pos
  -- Clear denominators: 8 * c2 = 9*v, 1024 * c1 = -2151*v^2 - 3091, 4096 * c0 = 12189*v
  have hc2 : intToF 8 *f d1q3_c2 v = intToF 9 *f v := by
    show intToF 8 *f (intToF 9 *f finv (intToF 8) *f v) = intToF 9 *f v
    rw [← mul_assoc_f (intToF 8), mul_comm_f (intToF 8) (intToF 9 *f finv (intToF 8)),
        mul_assoc_f (intToF 9), inv_mul_cancel_f h8_ne, mul_one_f]
  have hc1 : intToF 1024 *f d1q3_c1 v = intToF (-2151) *f (v *f v) -f intToF 3091 := by
    show intToF 1024 *f ((-f intToF 2151) *f finv (intToF 1024) *f (v *f v) -f intToF 3091 *f finv (intToF 1024)) = _
    rw [sub_eq_add_neg_f, left_distrib_f, ← mul_assoc_f (intToF 1024),
        mul_comm_f (intToF 1024) ((-f intToF 2151) *f finv (intToF 1024)),
        mul_assoc_f (-f intToF 2151), inv_mul_cancel_f h1024_ne, mul_one_f,
        mul_neg_f, mul_comm_f (intToF 1024), mul_assoc_f (intToF 3091),
        inv_mul_cancel_f h1024_ne, mul_one_f, ← sub_eq_add_neg_f, ← intToF_neg]
  have hc0 : intToF 4096 *f d1q3_c0 v = intToF 12189 *f v := by
    show intToF 4096 *f (intToF 12189 *f finv (intToF 4096) *f v) = intToF 12189 *f v
    rw [← mul_assoc_f (intToF 4096), mul_comm_f (intToF 4096) (intToF 12189 *f finv (intToF 4096)),
        mul_assoc_f (intToF 12189), inv_mul_cancel_f h4096_ne, mul_one_f]
  -- Distribute 2^28 = 268435456 = 8^2 * 1024^2 * ... wait: 2^30? 1024^3 = 2^30 = 4 * 268435456!
  -- Multiply by 2^30 = 1073741824 = 1024^3 so every term clears cleanly:
  have hD30_pos : (fzero : K) <f intToF 1073741824 := natToF_pos (by omega : 0 < 1073741824)
  have hD30_ne : (intToF 1073741824 : K) ≠ fzero := pos_ne_zero_f hD30_pos
  have hclear : intToF 1073741824 *f cubicDisc (d1q3_c2 v) (d1q3_c1 v) (d1q3_c0 v) =
      intToF 4 *f d1q3_disc_poly (v *f v) := by
    -- Express 1073741824 * cubicDisc(c2, c1, c0) in terms of C2=8*c2, C1=1024*c1, C0=4096*c0:
    -- 18 * c2 * c1 * c0 * 2^30 = 18 * 2^3 * (8c2) * (1024c1) * (4096c0) * ... wait: 8*1024*4096 = 2^25, * 2^5 = 2^30 -> 32!
    -- 4 * c2^3 * c0 * 2^30 = 4 * 2^9 * (8c2)^3 * (4096c0) (since 8^3*4096 = 2^21) -> 2048!
    -- c2^2 * c1^2 * 2^30 = 2^4 * (8c2)^2 * (1024c1)^2 (since 8^2*1024^2 = 2^26) -> 16!
    -- 4 * c1^3 * 2^30 = 4 * (1024c1)^3 (since 1024^3 = 2^30) -> 4!
    -- 27 * c0^2 * 2^30 = 27 * 2^6 * (4096c0)^2 (since 4096^2 = 2^24) -> 1728!
    have hstep1 : intToF 1073741824 *f cubicDisc (d1q3_c2 v) (d1q3_c1 v) (d1q3_c0 v) =
        intToF 576 *f ((intToF 8 *f d1q3_c2 v) *f (intToF 1024 *f d1q3_c1 v) *f (intToF 4096 *f d1q3_c0 v))
        -f intToF 2048 *f ((intToF 8 *f d1q3_c2 v) *f (intToF 8 *f d1q3_c2 v) *f (intToF 8 *f d1q3_c2 v) *f (intToF 4096 *f d1q3_c0 v))
        +f intToF 16 *f ((intToF 8 *f d1q3_c2 v) *f (intToF 8 *f d1q3_c2 v) *f ((intToF 1024 *f d1q3_c1 v) *f (intToF 1024 *f d1q3_c1 v)))
        -f intToF 4 *f ((intToF 1024 *f d1q3_c1 v) *f (intToF 1024 *f d1q3_c1 v) *f (intToF 1024 *f d1q3_c1 v))
        -f intToF 1728 *f ((intToF 4096 *f d1q3_c0 v) *f (intToF 4096 *f d1q3_c0 v)) := by
      let env : Nat → K := fun | 0 => d1q3_c2 v | 1 => d1q3_c1 v | 2 => d1q3_c0 v | _ => fzero
      simpa [cubicDisc, evalExpr, env] using evalExpr_eq_of_norm_eq (env := env)
        (e1 := .mul (.const 1073741824)
                    (.sub (.sub (.add (.sub (.mul (.mul (.mul (.const 18) (.var 0)) (.var 1)) (.var 2))
                                            (.mul (.mul (.const 4) (.mul (.mul (.var 0) (.var 0)) (.var 0))) (.var 2)))
                                      (.mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))))
                                (.mul (.const 4) (.mul (.mul (.var 1) (.var 1)) (.var 1))))
                          (.mul (.const 27) (.mul (.var 2) (.var 2)))))
        (e2 := .sub (.sub (.add (.sub (.mul (.const 576) (.mul (.mul (.mul (.const 8) (.var 0)) (.mul (.const 1024) (.var 1))) (.mul (.const 4096) (.var 2))))
                                      (.mul (.const 2048) (.mul (.mul (.mul (.mul (.const 8) (.var 0)) (.mul (.const 8) (.var 0))) (.mul (.const 8) (.var 0))) (.mul (.const 4096) (.var 2)))))
                                (.mul (.const 16) (.mul (.mul (.mul (.const 8) (.var 0)) (.mul (.const 8) (.var 0))) (.mul (.mul (.const 1024) (.var 1)) (.mul (.const 1024) (.var 1))))))
                          (.mul (.const 4) (.mul (.mul (.mul (.const 1024) (.var 1)) (.mul (.const 1024) (.var 1))) (.mul (.const 1024) (.var 1)))))
                    (.mul (.const 1728) (.mul (.mul (.const 4096) (.var 2)) (.mul (.const 4096) (.var 2))))) rfl
    rw [hstep1, hc2, hc1, hc0]
    let env : Nat → K := fun | 0 => v | _ => fzero
    simpa [d1q3_disc_poly, evalExpr, env] using evalExpr_eq_of_norm_eq (env := env)
      (e1 := .sub (.sub (.add (.sub (.mul (.const 576) (.mul (.mul (.mul (.const 9) (.var 0))
                                                                  (.sub (.mul (.const (-2151)) (.mul (.var 0) (.var 0))) (.const 3091)))
                                                            (.mul (.const 12189) (.var 0))))
                                    (.mul (.const 2048) (.mul (.mul (.mul (.mul (.const 9) (.var 0)) (.mul (.const 9) (.var 0))) (.mul (.const 9) (.var 0)))
                                                              (.mul (.const 12189) (.var 0)))))
                              (.mul (.const 16) (.mul (.mul (.mul (.const 9) (.var 0)) (.mul (.const 9) (.var 0)))
                                                      (.mul (.sub (.mul (.const (-2151)) (.mul (.var 0) (.var 0))) (.const 3091))
                                                            (.sub (.mul (.const (-2151)) (.mul (.var 0) (.var 0))) (.const 3091))))))
                        (.mul (.const 4) (.mul (.mul (.sub (.mul (.const (-2151)) (.mul (.var 0) (.var 0))) (.const 3091))
                                                     (.sub (.mul (.const (-2151)) (.mul (.var 0) (.var 0))) (.const 3091)))
                                               (.sub (.mul (.const (-2151)) (.mul (.var 0) (.var 0))) (.const 3091)))))
                  (.mul (.const 1728) (.mul (.mul (.const 12189) (.var 0)) (.mul (.const 12189) (.var 0)))))
      (e2 := .mul (.const 4)
                  (.add (.sub (.add (.mul (.const 11451332475) (.mul (.mul (.mul (.var 0) (.var 0)) (.mul (.var 0) (.var 0))) (.mul (.var 0) (.var 0))))
                                    (.mul (.const 8683963425) (.mul (.mul (.var 0) (.var 0)) (.mul (.var 0) (.var 0)))))
                              (.mul (.const 48261975039) (.mul (.var 0) (.var 0))))
                        (.const 29532282571))) rfl
  have hrhs_pos : fzero <f intToF 4 *f d1q3_disc_poly (v *f v) :=
    mul_pos_f (natToF_pos (by omega : 0 < 4)) (d1q3_disc_poly_pos (v *f v) (sq_nonneg_f v))
  rw [← hclear] at hrhs_pos
  have hdiv := div_pos_f hrhs_pos hD30_pos
  rw [mul_div_cancel_left_f hD30_ne] at hdiv
  exact hdiv
/-- Explicit integer SPD symmetrizer witness for D1Q3 at v = 1/2 (outside kinetic entropy interval |v| < 1/3):
    P_cex3 = [[469839, -15945, -69360], [-15945, 5100, 0], [-69360, 0, 15300]] is SPD
    and P_cex3 * A_D1Q3_sub(1/2) is symmetric! -/
theorem d1q3_explicit_spd_counterexample :
    let v : K := fone /f intToF 2
    let P : Mat3 K := Mat3.mk
      (intToF 469839) (intToF (-15945)) (intToF (-69360))
      (intToF (-15945)) (intToF 5100) fzero
      (intToF (-69360)) fzero (intToF 15300)
    P.IsSPD ∧ (P.mul (A_D1Q3_sub v)).IsSym := by
  intro v P
  have hm1 : fzero <f P.minor1 := natToF_pos (by omega : 0 < 469839)
  have hm2 : P.minor2 = intToF 2141935875 := by
    show intToF 469839 *f intToF 5100 -f intToF (-15945) *f intToF (-15945) = intToF 2141935875
    rw [← intToF_mul, ← intToF_mul, intToF_sub]; rfl
  have hm2_pos : fzero <f P.minor2 := by rw [hm2]; exact natToF_pos (by omega : 0 < 2141935875)
  have hdet : P.det = intToF 8236489927500 := by
    show intToF 469839 *f (intToF 5100 *f intToF 15300 -f fzero *f fzero)
         -f intToF (-15945) *f (intToF (-15945) *f intToF 15300 -f fzero *f intToF (-69360))
         +f intToF (-69360) *f (intToF (-15945) *f fzero -f intToF 5100 *f intToF (-69360)) = intToF 8236489927500
    rw [mul_zero_f, zero_mul_f, mul_zero_f, ← intToF_zero]
    rw [← intToF_mul, ← intToF_mul, ← intToF_mul]
    rw [intToF_sub, intToF_sub, intToF_sub]
    rw [← intToF_mul, ← intToF_mul, ← intToF_mul]
    rw [intToF_sub, ← intToF_add]
    rfl
  have hdet_pos : fzero <f P.det := by rw [hdet]; exact natToF_pos (by omega : 0 < 8236489927500)
  have hsymP : P.IsSym := ⟨rfl, rfl, rfl⟩
  refine ⟨⟨hsymP, hm1, hm2_pos, hdet_pos⟩, ?_⟩
  -- Express entries of A_D1Q3_sub(1/2) with common denominator 384:
  have h384_pos : (fzero : K) <f intToF 384 := natToF_pos (by omega : 0 < 384)
  have h384_ne : (intToF 384 : K) ≠ fzero := pos_ne_zero_f h384_pos
  have h2_ne : (intToF 2 : K) ≠ fzero := pos_ne_zero_f (natToF_pos (by omega : 0 < 2))
  have h3_ne : (intToF 3 : K) ≠ fzero := pos_ne_zero_f (natToF_pos (by omega : 0 < 3))
  have h8_ne : (intToF 8 : K) ≠ fzero := pos_ne_zero_f (natToF_pos (by omega : 0 < 8))
  have h12_ne : (intToF 12 : K) ≠ fzero := pos_ne_zero_f (natToF_pos (by omega : 0 < 12))
  have h32_ne : (intToF 32 : K) ≠ fzero := pos_ne_zero_f (natToF_pos (by omega : 0 < 32))
  have h48_ne : (intToF 48 : K) ≠ fzero := pos_ne_zero_f (natToF_pos (by omega : 0 < 48))
  have hv2 : (intToF 2 : K) *f v = fone := by
    show intToF 2 *f (fone *f finv (intToF 2)) = fone
    rw [mul_comm_f (intToF 2), mul_assoc_f, inv_mul_cancel_f h2_ne, mul_one_f]
  have hv_384 : intToF 384 *f v = intToF 192 := by
    have h384 : (intToF 384 : K) = intToF 192 *f intToF 2 := by rw [← intToF_mul]; rfl
    rw [h384, mul_assoc_f, hv2, mul_one_f]
  have hg1_384 : intToF 384 *f (intToF 5 /f intToF 32 : K) = intToF 60 := by
    have h384 : (intToF 384 : K) = intToF 12 *f intToF 32 := by rw [← intToF_mul]; rfl
    rw [h384, mul_assoc_f, mul_comm_f (intToF 32)]
    change intToF 12 *f ((intToF 5 *f finv (intToF 32)) *f intToF 32) = intToF 60
    rw [mul_assoc_f, inv_mul_cancel_f h32_ne, mul_one_f, ← intToF_mul]; rfl
  have hm10_384 : intToF 384 *f ((fone /f intToF 3 -f v *f v) *f (intToF 5 /f intToF 32)) = intToF 5 := by
    have h384_12 : (intToF 384 : K) *f (fone /f intToF 3 -f v *f v) = intToF 32 := by
      have h384a : (intToF 384 : K) = intToF 128 *f intToF 3 := by rw [← intToF_mul]; rfl
      have h384b : (intToF 384 : K) = intToF 96 *f (intToF 2 *f intToF 2) := by
        rw [← intToF_mul, ← intToF_mul]; rfl
      rw [sub_eq_add_neg_f, left_distrib_f, mul_neg_f]
      have ha : intToF 384 *f (fone /f intToF 3 : K) = intToF 128 := by
        rw [h384a, mul_assoc_f, mul_comm_f (intToF 3)]
        change intToF 128 *f ((fone *f finv (intToF 3)) *f intToF 3) = intToF 128
        rw [mul_assoc_f, inv_mul_cancel_f h3_ne, mul_one_f, mul_one_f]
      have hb : intToF 384 *f (v *f v) = intToF 96 := by
        rw [h384b]
        have hre : intToF 96 *f (intToF 2 *f intToF 2) *f (v *f v) =
            intToF 96 *f ((intToF 2 *f v) *f (intToF 2 *f v)) := by
          let env : Nat → K := fun | 0 => v | _ => fzero
          simpa [evalExpr, env] using evalExpr_eq_of_norm_eq (env := env)
            (e1 := .mul (.mul (.const 96) (.mul (.const 2) (.const 2))) (.mul (.var 0) (.var 0)))
            (e2 := .mul (.const 96) (.mul (.mul (.const 2) (.var 0)) (.mul (.const 2) (.var 0)))) rfl
        rw [hre, hv2, one_mul_f, mul_one_f]
      rw [ha, hb, ← sub_eq_add_neg_f, intToF_sub]; rfl
    have hre : intToF 384 *f ((fone /f intToF 3 -f v *f v) *f (intToF 5 /f intToF 32)) =
        (intToF 384 *f (fone /f intToF 3 -f v *f v)) *f (intToF 5 /f intToF 32) := by
      rw [mul_assoc_f]
    rw [hre, h384_12, mul_comm_f (intToF 32)]
    change (intToF 5 *f finv (intToF 32)) *f intToF 32 = intToF 5
    rw [mul_assoc_f, inv_mul_cancel_f h32_ne, mul_one_f]
  have hm11_384 : intToF 384 *f (-f (intToF 17 /f intToF 8 *f v)) = intToF (-408) := by
    have h384 : (intToF 384 : K) = intToF 24 *f (intToF 8 *f intToF 2) := by
      rw [← intToF_mul, ← intToF_mul]; rfl
    rw [mul_neg_f, h384]
    have hre : intToF 24 *f (intToF 8 *f intToF 2) *f (intToF 17 /f intToF 8 *f v) =
        intToF 24 *f (((intToF 17 *f finv (intToF 8)) *f intToF 8) *f (intToF 2 *f v)) := by
      rw [mul_assoc_f (intToF 24), mul_comm_f (intToF 8 *f intToF 2)]
      change intToF 24 *f (intToF 17 *f finv (intToF 8) *f v *f (intToF 8 *f intToF 2)) = _
      have hcomm : intToF 17 *f finv (intToF 8) *f v *f (intToF 8 *f intToF 2) =
          (intToF 17 *f finv (intToF 8) *f intToF 8) *f (intToF 2 *f v) := by
        let env : Nat → K := fun | 0 => finv (intToF 8) | 1 => v | _ => fzero
        simpa [evalExpr, env] using evalExpr_eq_of_norm_eq (env := env)
          (e1 := .mul (.mul (.mul (.const 17) (.var 0)) (.var 1)) (.mul (.const 8) (.const 2)))
          (e2 := .mul (.mul (.mul (.const 17) (.var 0)) (.const 8)) (.mul (.const 2) (.var 1))) rfl
      rw [hcomm]
    rw [hre, mul_assoc_f (intToF 17), inv_mul_cancel_f h8_ne, mul_one_f, hv2, mul_one_f,
        ← intToF_mul, ← intToF_neg]; rfl
  have hm12_384 : intToF 384 *f (intToF 17 /f intToF 8 : K) = intToF 816 := by
    have h384 : (intToF 384 : K) = intToF 48 *f intToF 8 := by rw [← intToF_mul]; rfl
    rw [h384, mul_assoc_f, mul_comm_f (intToF 8)]
    change intToF 48 *f ((intToF 17 *f finv (intToF 8)) *f intToF 8) = intToF 816
    rw [mul_assoc_f, inv_mul_cancel_f h8_ne, mul_one_f, ← intToF_mul]; rfl
  have hm20_384 : intToF 384 *f (intToF 5 /f intToF 48 *f v) = intToF 20 := by
    have h384 : (intToF 384 : K) = intToF 4 *f (intToF 48 *f intToF 2) := by
      rw [← intToF_mul, ← intToF_mul]; rfl
    rw [h384]
    have hre : intToF 4 *f (intToF 48 *f intToF 2) *f (intToF 5 /f intToF 48 *f v) =
        intToF 4 *f (((intToF 5 *f finv (intToF 48)) *f intToF 48) *f (intToF 2 *f v)) := by
      let env : Nat → K := fun | 0 => finv (intToF 48) | 1 => v | _ => fzero
      simpa [fdiv, evalExpr, env] using evalExpr_eq_of_norm_eq (env := env)
        (e1 := .mul (.mul (.const 4) (.mul (.const 48) (.const 2))) (.mul (.mul (.const 5) (.var 0)) (.var 1)))
        (e2 := .mul (.const 4) (.mul (.mul (.mul (.const 5) (.var 0)) (.const 48)) (.mul (.const 2) (.var 1)))) rfl
    rw [hre, mul_assoc_f (intToF 5), inv_mul_cancel_f h48_ne, mul_one_f, hv2, mul_one_f, ← intToF_mul]; rfl
  have hm21_384 : intToF 384 *f (intToF 17 /f intToF 12 : K) = intToF 544 := by
    have h384 : (intToF 384 : K) = intToF 32 *f intToF 12 := by rw [← intToF_mul]; rfl
    rw [h384, mul_assoc_f, mul_comm_f (intToF 12)]
    change intToF 32 *f ((intToF 17 *f finv (intToF 12)) *f intToF 12) = intToF 544
    rw [mul_assoc_f, inv_mul_cancel_f h12_ne, mul_one_f, ← intToF_mul]; rfl
  -- Now verify the three symmetry equalities (PA).m01 = (PA).m10, (PA).m02 = (PA).m20, (PA).m12 = (PA).m21:
  let A := A_D1Q3_sub v
  have h01 : (P.mul A).m01 = (P.mul A).m10 := by
    apply mul_left_cancel_of_ne_zero h384_ne
    show intToF 384 *f (P.m00 *f A.m01 +f P.m01 *f A.m11 +f P.m02 *f A.m21) =
         intToF 384 *f (P.m10 *f A.m00 +f P.m11 *f A.m10 +f P.m12 *f A.m20)
    have hL : intToF 384 *f (P.m00 *f A.m01 +f P.m01 *f A.m11 +f P.m02 *f A.m21) =
        P.m00 *f (intToF 384 *f A.m01) +f P.m01 *f (intToF 384 *f A.m11) +f P.m02 *f (intToF 384 *f A.m21) := by
      let env : Nat → K := fun | 0 => intToF 384 | 1 => P.m00 | 2 => A.m01 | 3 => P.m01 | 4 => A.m11 | 5 => P.m02 | 6 => A.m21 | _ => fzero
      simpa [evalExpr, env] using evalExpr_eq_of_norm_eq (env := env)
        (e1 := .mul (.var 0) (.add (.add (.mul (.var 1) (.var 2)) (.mul (.var 3) (.var 4))) (.mul (.var 5) (.var 6))))
        (e2 := .add (.add (.mul (.var 1) (.mul (.var 0) (.var 2))) (.mul (.var 3) (.mul (.var 0) (.var 4)))) (.mul (.var 5) (.mul (.var 0) (.var 6)))) rfl
    have hR : intToF 384 *f (P.m10 *f A.m00 +f P.m11 *f A.m10 +f P.m12 *f A.m20) =
        P.m10 *f (intToF 384 *f A.m00) +f P.m11 *f (intToF 384 *f A.m10) +f P.m12 *f (intToF 384 *f A.m20) := by
      let env : Nat → K := fun | 0 => intToF 384 | 1 => P.m10 | 2 => A.m00 | 3 => P.m11 | 4 => A.m10 | 5 => P.m12 | 6 => A.m20 | _ => fzero
      simpa [evalExpr, env] using evalExpr_eq_of_norm_eq (env := env)
        (e1 := .mul (.var 0) (.add (.add (.mul (.var 1) (.var 2)) (.mul (.var 3) (.var 4))) (.mul (.var 5) (.var 6))))
        (e2 := .add (.add (.mul (.var 1) (.mul (.var 0) (.var 2))) (.mul (.var 3) (.mul (.var 0) (.var 4)))) (.mul (.var 5) (.mul (.var 0) (.var 6)))) rfl
    rw [hL, hR]
    change intToF 469839 *f (intToF 384 *f (intToF 5 /f intToF 32)) +f
           intToF (-15945) *f (intToF 384 *f (-f (intToF 17 /f intToF 8 *f v))) +f
           intToF (-69360) *f (intToF 384 *f (intToF 17 /f intToF 12)) =
           intToF (-15945) *f (intToF 384 *f v) +f
           intToF 5100 *f (intToF 384 *f ((fone /f intToF 3 -f v *f v) *f (intToF 5 /f intToF 32))) +f
           fzero *f (intToF 384 *f (intToF 5 /f intToF 48 *f v))
    rw [hg1_384, hm11_384, hm21_384, hv_384, hm10_384, zero_mul_f, add_zero_f]
    rw [← intToF_mul, ← intToF_mul, ← intToF_mul, ← intToF_mul, ← intToF_mul, ← intToF_add, ← intToF_add, ← intToF_add]
    rfl
  have h02 : (P.mul A).m02 = (P.mul A).m20 := by
    apply mul_left_cancel_of_ne_zero h384_ne
    show intToF 384 *f (P.m00 *f A.m02 +f P.m01 *f A.m12 +f P.m02 *f A.m22) =
         intToF 384 *f (P.m20 *f A.m00 +f P.m21 *f A.m10 +f P.m22 *f A.m20)
    have hL : intToF 384 *f (P.m00 *f A.m02 +f P.m01 *f A.m12 +f P.m02 *f A.m22) =
        P.m00 *f (intToF 384 *f A.m02) +f P.m01 *f (intToF 384 *f A.m12) +f P.m02 *f (intToF 384 *f A.m22) := by
      let env : Nat → K := fun | 0 => intToF 384 | 1 => P.m00 | 2 => A.m02 | 3 => P.m01 | 4 => A.m12 | 5 => P.m02 | 6 => A.m22 | _ => fzero
      simpa [evalExpr, env] using evalExpr_eq_of_norm_eq (env := env)
        (e1 := .mul (.var 0) (.add (.add (.mul (.var 1) (.var 2)) (.mul (.var 3) (.var 4))) (.mul (.var 5) (.var 6))))
        (e2 := .add (.add (.mul (.var 1) (.mul (.var 0) (.var 2))) (.mul (.var 3) (.mul (.var 0) (.var 4)))) (.mul (.var 5) (.mul (.var 0) (.var 6)))) rfl
    have hR : intToF 384 *f (P.m20 *f A.m00 +f P.m21 *f A.m10 +f P.m22 *f A.m20) =
        P.m20 *f (intToF 384 *f A.m00) +f P.m21 *f (intToF 384 *f A.m10) +f P.m22 *f (intToF 384 *f A.m20) := by
      let env : Nat → K := fun | 0 => intToF 384 | 1 => P.m20 | 2 => A.m00 | 3 => P.m21 | 4 => A.m10 | 5 => P.m22 | 6 => A.m20 | _ => fzero
      simpa [evalExpr, env] using evalExpr_eq_of_norm_eq (env := env)
        (e1 := .mul (.var 0) (.add (.add (.mul (.var 1) (.var 2)) (.mul (.var 3) (.var 4))) (.mul (.var 5) (.var 6))))
        (e2 := .add (.add (.mul (.var 1) (.mul (.var 0) (.var 2))) (.mul (.var 3) (.mul (.var 0) (.var 4)))) (.mul (.var 5) (.mul (.var 0) (.var 6)))) rfl
    rw [hL, hR]
    change intToF 469839 *f (intToF 384 *f fzero) +f
           intToF (-15945) *f (intToF 384 *f (intToF 17 /f intToF 8)) +f
           intToF (-69360) *f (intToF 384 *f fzero) =
           intToF (-69360) *f (intToF 384 *f v) +f
           fzero *f (intToF 384 *f ((fone /f intToF 3 -f v *f v) *f (intToF 5 /f intToF 32))) +f
           intToF 15300 *f (intToF 384 *f (intToF 5 /f intToF 48 *f v))
    rw [mul_zero_f, mul_zero_f, mul_zero_f, zero_add_f, add_zero_f, zero_mul_f, add_zero_f,
        hm12_384, hv_384, hm20_384, ← intToF_mul, ← intToF_mul, ← intToF_mul, ← intToF_add]
    rfl
  have h12 : (P.mul A).m12 = (P.mul A).m21 := by
    apply mul_left_cancel_of_ne_zero h384_ne
    show intToF 384 *f (P.m10 *f A.m02 +f P.m11 *f A.m12 +f P.m12 *f A.m22) =
         intToF 384 *f (P.m20 *f A.m01 +f P.m21 *f A.m11 +f P.m22 *f A.m21)
    have hL : intToF 384 *f (P.m10 *f A.m02 +f P.m11 *f A.m12 +f P.m12 *f A.m22) =
        P.m10 *f (intToF 384 *f A.m02) +f P.m11 *f (intToF 384 *f A.m12) +f P.m12 *f (intToF 384 *f A.m22) := by
      let env : Nat → K := fun | 0 => intToF 384 | 1 => P.m10 | 2 => A.m02 | 3 => P.m11 | 4 => A.m12 | 5 => P.m12 | 6 => A.m22 | _ => fzero
      simpa [evalExpr, env] using evalExpr_eq_of_norm_eq (env := env)
        (e1 := .mul (.var 0) (.add (.add (.mul (.var 1) (.var 2)) (.mul (.var 3) (.var 4))) (.mul (.var 5) (.var 6))))
        (e2 := .add (.add (.mul (.var 1) (.mul (.var 0) (.var 2))) (.mul (.var 3) (.mul (.var 0) (.var 4)))) (.mul (.var 5) (.mul (.var 0) (.var 6)))) rfl
    have hR : intToF 384 *f (P.m20 *f A.m01 +f P.m21 *f A.m11 +f P.m22 *f A.m21) =
        P.m20 *f (intToF 384 *f A.m01) +f P.m21 *f (intToF 384 *f A.m11) +f P.m22 *f (intToF 384 *f A.m21) := by
      let env : Nat → K := fun | 0 => intToF 384 | 1 => P.m20 | 2 => A.m01 | 3 => P.m21 | 4 => A.m11 | 5 => P.m22 | 6 => A.m21 | _ => fzero
      simpa [evalExpr, env] using evalExpr_eq_of_norm_eq (env := env)
        (e1 := .mul (.var 0) (.add (.add (.mul (.var 1) (.var 2)) (.mul (.var 3) (.var 4))) (.mul (.var 5) (.var 6))))
        (e2 := .add (.add (.mul (.var 1) (.mul (.var 0) (.var 2))) (.mul (.var 3) (.mul (.var 0) (.var 4)))) (.mul (.var 5) (.mul (.var 0) (.var 6)))) rfl
    rw [hL, hR]
    change intToF (-15945) *f (intToF 384 *f fzero) +f
           intToF 5100 *f (intToF 384 *f (intToF 17 /f intToF 8)) +f
           fzero *f (intToF 384 *f fzero) =
           intToF (-69360) *f (intToF 384 *f (intToF 5 /f intToF 32)) +f
           fzero *f (intToF 384 *f (-f (intToF 17 /f intToF 8 *f v))) +f
           intToF 15300 *f (intToF 384 *f (intToF 17 /f intToF 12))
    rw [mul_zero_f, mul_zero_f, zero_mul_f, zero_add_f, add_zero_f, zero_mul_f, add_zero_f,
        hm12_384, hg1_384, hm21_384, ← intToF_mul, ← intToF_mul, ← intToF_mul, ← intToF_add]
    rfl
  exact ⟨h01, h02, h12⟩
end D1Q3Counterexample
end VLBMConjecture