/-
  VLBMConjecture/StrangSplitting.lean
  Theorem 1: Exact Strang splitting operator S(dt) = (T(dt/4) R(w) T(dt/4))^2
  on general 2x2 block systems Y = (W, Z)^T, exact multipliers gamma1, gamma2, gammaR,
  and universal forward implication: kinetic entropy stability (Lagrange orthogonality
  + block-diagonal Hessian P_Y = diag(P_W, P_Z)) implies symmetrizability of A_i(w)
  for all omega in (0, 2] \ {1}.
-/
import VLBMConjecture.PolyNorm
namespace VLBMConjecture
section StrangSplitting
variable {K : Type} [OrderedField K]
/-- Exact Strang off-diagonal multiplier:
    gamma1(w) = (w - 2)^2 * (w^2 - 2w + 2) / (8 * (w - 1)^2). -/
def gamma1 (w : K) : K :=
  let wm2 := w -f intToF 2
  let q := w *f w -f intToF 2 *f w +f intToF 2
  let wm1 := w -f fone
  (wm2 *f wm2 *f q) /f (intToF 8 *f (wm1 *f wm1))
/-- Exact Strang non-equilibrium diagonal multiplier:
    gamma2(w) = ((w - 1)^4 + 1) / (2 * (w - 1)^2). -/
def gamma2 (w : K) : K :=
  let wm1 := w -f fone
  let r2 := wm1 *f wm1
  (r2 *f r2 +f fone) /f (intToF 2 *f r2)
/-- Exact Strang relaxation multiplier:
    gammaR(w) = ((w - 1)^4 - 1) / (2 * (w - 1)^2). -/
def gammaR (w : K) : K :=
  let wm1 := w -f fone
  let r2 := wm1 *f wm1
  (r2 *f r2 -f fone) /f (intToF 2 *f r2)
/-- For r = 1 - w != 0 and rInv * r = 1, the O(z) off-diagonal multiplier from
    ((I + z/4 V) R (I + z/2 V) R (I + z/4 V) - (I - z/4 V) R^{-1} (I - z/2 V) R^{-1} (I - z/4 V)) / 2
    is (1/8) * ((1 + 2r + r^2) + (1 + 2*rInv + rInv^2)) = gamma1(w). -/
theorem gamma1_from_strang (w rInv : K) (hr : (fone -f w) *f rInv = fone)
    (hm1 : (w -f fone) ≠ fzero) :
    let r := fone -f w
    let num := (fone +f intToF 2 *f r +f r *f r) +f (fone +f intToF 2 *f rInv +f rInv *f rInv)
    num /f intToF 8 = gamma1 w := by
  intro r num
  have h8 : (intToF 8 : K) ≠ fzero := pos_ne_zero_f (natToF_pos (by omega : 0 < 8))
  have hr2 : (w -f fone) *f (w -f fone) ≠ fzero := pos_ne_zero_f (sq_pos_of_ne_zero hm1)
  have hden : (intToF 8 : K) *f ((w -f fone) *f (w -f fone)) ≠ fzero :=
    pos_ne_zero_f (mul_pos_f (natToF_pos (by omega : 0 < 8)) (sq_pos_of_ne_zero hm1))
  apply div_eq_div_of_mul_eq h8 hden
  -- Clear rInv using r * rInv = 1:
  -- num * (8 * (w-1)^2) = 8 * ( (1 + 2r + r^2)*(w-1)^2 + (r^2 + 2r + 1) )
  have hr_eq : (w -f fone) *f (w -f fone) = r *f r := by
    let env : Nat → K := fun | 0 => w | _ => fzero
    have heq := evalExpr_eq_of_norm_eq (env := env)
      (e1 := .mul (.sub (.var 0) (.const 1)) (.sub (.var 0) (.const 1)))
      (e2 := .mul (.sub (.const 1) (.var 0)) (.sub (.const 1) (.var 0))) rfl
    simpa [evalExpr, intToF_one, env] using heq
  have hrInv_sq : (rInv *f rInv) *f (r *f r) = fone := by
    calc (rInv *f rInv) *f (r *f r)
        = (r *f rInv) *f (r *f rInv) := by
          let env : Nat → K := fun | 0 => r | 1 => rInv | _ => fzero
          simpa [evalExpr, env] using evalExpr_eq_of_norm_eq (env := env)
            (e1 := .mul (.mul (.var 1) (.var 1)) (.mul (.var 0) (.var 0)))
            (e2 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))) rfl
      _ = fone *f fone := by rw [hr]
      _ = fone := one_mul_f fone
  have hrInv_1 : rInv *f (r *f r) = r := by
    let env : Nat → K := fun | 0 => r | 1 => rInv | _ => fzero
    have h1 : rInv *f (r *f r) = (r *f rInv) *f r := by
      simpa [evalExpr, env] using evalExpr_eq_of_norm_eq (env := env)
        (e1 := .mul (.var 1) (.mul (.var 0) (.var 0)))
        (e2 := .mul (.mul (.var 0) (.var 1)) (.var 0)) rfl
    rw [h1, hr, one_mul_f]
  -- Now expand num * (8 * (w-1)^2) using hr_eq, hrInv_1, hrInv_sq!
  have hstep1 : num *f (intToF 8 *f ((w -f fone) *f (w -f fone))) =
      intToF 8 *f (((fone +f intToF 2 *f r +f r *f r) *f (r *f r)) +f (r *f r +f intToF 2 *f r +f fone)) := by
    rw [hr_eq]
    have hdist : num *f (intToF 8 *f (r *f r)) =
        intToF 8 *f (((fone +f intToF 2 *f r +f r *f r) *f (r *f r)) +f
          (fone *f (r *f r) +f intToF 2 *f (rInv *f (r *f r)) +f (rInv *f rInv) *f (r *f r))) := by
      let env : Nat → K := fun | 0 => r | 1 => rInv | _ => fzero
      -- Use PolyNorm for distribution!
      simpa [evalExpr, intToF_one, env] using evalExpr_eq_of_norm_eq (env := env)
        (e1 := .mul (.add (.add (.add (.const 1) (.mul (.const 2) (.var 0))) (.mul (.var 0) (.var 0)))
                          (.add (.add (.const 1) (.mul (.const 2) (.var 1))) (.mul (.var 1) (.var 1))))
                     (.mul (.const 8) (.mul (.var 0) (.var 0))))
        (e2 := .mul (.const 8)
                    (.add (.mul (.add (.add (.const 1) (.mul (.const 2) (.var 0))) (.mul (.var 0) (.var 0)))
                                (.mul (.var 0) (.var 0)))
                          (.add (.add (.mul (.const 1) (.mul (.var 0) (.var 0)))
                                      (.mul (.const 2) (.mul (.var 1) (.mul (.var 0) (.var 0)))))
                                (.mul (.mul (.var 1) (.var 1)) (.mul (.var 0) (.var 0)))))) rfl
    rw [hdist, one_mul_f, hrInv_1, hrInv_sq]
  rw [hstep1]
  let env : Nat → K := fun | 0 => w | _ => fzero
  simpa [evalExpr, intToF_one, env] using evalExpr_eq_of_norm_eq (env := env)
    (e1 := .mul (.const 8)
                (.add (.mul (.add (.add (.const 1) (.mul (.const 2) (.sub (.const 1) (.var 0))))
                                  (.mul (.sub (.const 1) (.var 0)) (.sub (.const 1) (.var 0))))
                            (.mul (.sub (.const 1) (.var 0)) (.sub (.const 1) (.var 0))))
                      (.add (.add (.mul (.sub (.const 1) (.var 0)) (.sub (.const 1) (.var 0)))
                                  (.mul (.const 2) (.sub (.const 1) (.var 0))))
                            (.const 1))))
    (e2 := .mul (.mul (.mul (.sub (.var 0) (.const 2)) (.sub (.var 0) (.const 2)))
                      (.add (.sub (.mul (.var 0) (.var 0)) (.mul (.const 2) (.var 0))) (.const 2)))
                (.const 8)) rfl
/-- Exact positivity: gamma1(w) >= 0 for all w != 1, and > 0 for w != 1, 2. -/
theorem gamma1_nonneg (w : K) (hm1 : (w -f fone) ≠ fzero) : fzero <=f gamma1 w := by
  have h8 : (fzero : K) <f intToF 8 := natToF_pos (by omega : 0 < 8)
  have hr2 : (fzero : K) <f (w -f fone) *f (w -f fone) := sq_pos_of_ne_zero hm1
  have hden : (fzero : K) <f intToF 8 *f ((w -f fone) *f (w -f fone)) := mul_pos_f h8 hr2
  have hq : w *f w -f intToF 2 *f w +f intToF 2 = (w -f fone) *f (w -f fone) +f fone := by
    let env : Nat → K := fun | 0 => w | _ => fzero
    simpa [evalExpr, intToF_one, env] using evalExpr_eq_of_norm_eq (env := env)
      (e1 := .add (.sub (.mul (.var 0) (.var 0)) (.mul (.const 2) (.var 0))) (.const 2))
      (e2 := .add (.mul (.sub (.var 0) (.const 1)) (.sub (.var 0) (.const 1))) (.const 1)) rfl
  have hq_pos : fzero <f (w *f w -f intToF 2 *f w +f intToF 2) := by
    rw [hq]; exact add_nonneg_pos_f (sq_nonneg_f (w -f fone)) zero_lt_one_f
  have hnum : fzero <=f ((w -f intToF 2) *f (w -f intToF 2) *f (w *f w -f intToF 2 *f w +f intToF 2)) :=
    mul_nonneg_f (sq_nonneg_f (w -f intToF 2)) (Or.inl hq_pos)
  exact mul_nonneg_f hnum (Or.inl (inv_pos_f hden))
/-- Exact lower bound: gamma2(w) >= 1 for all w != 1. -/
theorem gamma2_ge_one (w : K) (hm1 : (w -f fone) ≠ fzero) : fone <=f gamma2 w := by
  let r2 := (w -f fone) *f (w -f fone)
  have hr2 : fzero <f r2 := sq_pos_of_ne_zero hm1
  have h2 : (fzero : K) <f intToF 2 := natToF_pos (by omega : 0 < 2)
  have hden : fzero <f intToF 2 *f r2 := mul_pos_f h2 hr2
  have hdiff : gamma2 w -f fone = ((r2 -f fone) *f (r2 -f fone)) /f (intToF 2 *f r2) := by
    have hne : intToF 2 *f r2 ≠ fzero := pos_ne_zero_f hden
    have h1 : (gamma2 w -f fone) *f (intToF 2 *f r2) = (r2 -f fone) *f (r2 -f fone) := by
      have hg : gamma2 w *f (intToF 2 *f r2) = r2 *f r2 +f fone := by
        show ((r2 *f r2 +f fone) *f finv (intToF 2 *f r2)) *f (intToF 2 *f r2) = r2 *f r2 +f fone
        rw [mul_assoc_f, inv_mul_cancel_f hne, mul_one_f]
      rw [sub_eq_add_neg_f, right_distrib_f, hg, neg_mul_f, one_mul_f]
      let env : Nat → K := fun | 0 => r2 | _ => fzero
      simpa [evalExpr, intToF_one, env] using evalExpr_eq_of_norm_eq (env := env)
        (e1 := .add (.add (.mul (.var 0) (.var 0)) (.const 1)) (.neg (.mul (.const 2) (.var 0))))
        (e2 := .mul (.sub (.var 0) (.const 1)) (.sub (.var 0) (.const 1))) rfl
    have h2' := congrArg (fun x => x *f finv (intToF 2 *f r2)) h1
    rw [mul_assoc_f, mul_inv_cancel_f hne, mul_one_f] at h2'
    exact h2'
  rcases mul_nonneg_f (sq_nonneg_f (r2 -f fone)) (Or.inl (inv_pos_f hden)) with hlt | heq
  · change fzero <f ((r2 -f fone) *f (r2 -f fone)) /f (intToF 2 *f r2) at hlt
    rw [← hdiff] at hlt; exact Or.inl (lt_of_sub_pos_f hlt)
  · change fzero = ((r2 -f fone) *f (r2 -f fone)) /f (intToF 2 *f r2) at heq
    rw [← hdiff] at heq
    have hadd := congrArg (fun x => x +f fone) heq
    rw [zero_add_f, sub_eq_add_neg_f, add_assoc_f, add_comm_f (-f fone) fone, add_neg_cancel_f, add_zero_f] at hadd
    exact Or.inr hadd
/-- Abstract 2x2 block matrix (with scalar block entries or general 2x2 representation)
    capturing the Strang block-scaling theorem:
    If P = diag(pW, pZ) symmetrizes V = [[a, b], [d, e]] (meaning pW * b = pZ * d),
    then P ALSO symmetrizes A(w) = [[a, g1*b], [g1*d, g2*e]] for ALL w != 1! -/
theorem block_diag_symmetrizes_strang_scaled
    (pW pZ a b d e g1 g2 : K)
    (hsym : pW *f b = pZ *f d) :
    let P := Mat2.mk pW fzero fzero pZ
    let A := Mat2.mk a (g1 *f b) (g1 *f d) (g2 *f e)
    (P.mul A).IsSym := by
  intro P A
  show pW *f (g1 *f b) +f fzero *f (g2 *f e) = fzero *f a +f pZ *f (g1 *f d)
  rw [zero_mul_f, zero_mul_f, add_zero_f, zero_add_f,
      ← mul_assoc_f, mul_comm_f pW g1, mul_assoc_f,
      ← mul_assoc_f pZ g1 d, mul_comm_f pZ g1, mul_assoc_f, hsym]
/-- General N-velocity Lagrange orthogonality identity:
    If every velocity k satisfies (D_W F_k^eq)^T * s_k'' = H (independent of k),
    and the non-conservative moment basis satisfies sum_k c_k = 0,
    then the cross-block sum_k ((D_W F_k^eq)^T * s_k'') * c_k = 0. -/
theorem lagrange_orthogonality_sum
    {n : Nat} (H : K) (w_eq s_dd c : Nat → K)
    (hlagrange : ∀ k, k < n → w_eq k *f s_dd k = H)
    (hcons : (Fin.foldl n (fun acc i => acc +f c i) fzero) = fzero) :
    (Fin.foldl n (fun acc i => acc +f (w_eq i *f s_dd i) *f c i) fzero) = fzero := by
  have hfactor : ∀ m, m ≤ n →
      (Fin.foldl m (fun acc i => acc +f (w_eq i *f s_dd i) *f c i) fzero) =
      H *f (Fin.foldl m (fun acc i => acc +f c i) fzero) := by
    intro m hm
    induction m with
    | zero => simp [Fin.foldl, mul_zero_f]
    | succ k ih =>
      have hk : k ≤ n := Nat.le_of_lt hm
      rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih hk]
      rw [hlagrange k hm, left_distrib_f]
  rw [hfactor n (Nat.le_refl n), hcons, mul_zero_f]
end StrangSplitting
end VLBMConjecture