import Main

namespace BarryKevrekidis.Spectral

open BigOperators Set

noncomputable section
set_option maxHeartbeats 4000000

private def f0 (s : ℝ) := 32+27*s-(32-11*s)*Real.exp s -
  (6*s-5*s^2+s^3/6+s^4/2)
private def f1 (s : ℝ) := 27-(21-11*s)*Real.exp s -
  (6-10*s+s^2/2+2*s^3)
private def f2 (s : ℝ) := (11*s-10)*Real.exp s + 10-s-6*s^2
private def f3 (s : ℝ) := (11*s+1)*Real.exp s-1-12*s

private theorem df0 (x : ℝ) : HasDerivAt f0 (f1 x) x := by
  unfold f0 f1
  have h := hasDerivAt_id x
  have h1 := ((hasDerivAt_const x (32:ℝ)).add (h.const_mul 27)).sub
    (((hasDerivAt_const x (32:ℝ)).sub (h.const_mul 11)).mul (Real.hasDerivAt_exp x))
  have h2 := (((h.const_mul 6).sub ((h.pow 2).const_mul 5)).add
    ((h.pow 3).div_const 6)).add ((h.pow 4).div_const 2)
  convert h1.sub h2 using 1 <;> first | (funext t; simp <;> ring) | (simp <;> ring)

private theorem df1 (x : ℝ) : HasDerivAt f1 (f2 x) x := by
  unfold f1 f2
  have h := hasDerivAt_id x
  have h1 := (hasDerivAt_const x (27:ℝ)).sub
    (((hasDerivAt_const x (21:ℝ)).sub (h.const_mul 11)).mul (Real.hasDerivAt_exp x))
  have h2 := (((hasDerivAt_const x (6:ℝ)).sub (h.const_mul 10)).add
    ((h.pow 2).div_const 2)).add ((h.pow 3).const_mul 2)
  convert h1.sub h2 using 1 <;> first | (funext t; simp <;> ring) | (simp <;> ring)

private theorem df2 (x : ℝ) : HasDerivAt f2 (f3 x) x := by
  unfold f2 f3
  have h := hasDerivAt_id x
  have hh := ((((h.const_mul 11).sub (hasDerivAt_const x (10:ℝ))).mul
    (Real.hasDerivAt_exp x)).add (hasDerivAt_const x (10:ℝ))).sub h
  convert hh.sub ((h.pow 2).const_mul 6) using 1 <;> first | (funext t; simp <;> ring) | (simp <;> ring)

private theorem nonneg_of_derivative {f g : ℝ → ℝ}
    (hd : ∀ x : ℝ, HasDerivAt f (g x) x) (h0 : f 0 = 0)
    (hg : ∀ x : ℝ, 0 ≤ x → 0 ≤ g x) (x : ℝ) (hx : 0 ≤ x) : 0 ≤ f x := by
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici (0:ℝ))
    · intro y hy
      exact (hd y).continuousAt.continuousWithinAt
    · exact fun y hy => (hd y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [(hd y).deriv]
      exact hg y (interior_subset hy)
  have h := hm (show (0:ℝ) ∈ Ici 0 by simp) (Set.mem_Ici.mpr hx) hx
  simpa [h0] using h

private theorem f3_nonneg (s : ℝ) (hs : 0 ≤ s) : 0 ≤ f3 s := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp s)
    (show 0 ≤ 11*s+1 by linarith)
  unfold f3
  nlinarith [sq_nonneg s]

/-- The scalar exponential inequality used in the all-even-N cut estimate.
The proof bounds the third derivative of the Taylor remainder and then uses
an explicit positive polynomial. No numerical approximation is used. -/
theorem scalar_exponential_bound (s : ℝ) (hs : 0 < s) :
    (1-Real.exp (-s))/s ≤ (11/32:ℝ)*(1+Real.exp (-s))+(1/2:ℝ)*Real.exp (-s) := by
  have h2 := nonneg_of_derivative df2 (by norm_num [f2]) f3_nonneg
  have h1 := nonneg_of_derivative df1 (by norm_num [f1]) h2
  have h0 := nonneg_of_derivative df0 (by norm_num [f0]) h1 s hs.le
  have hp : 0 ≤ 6-5*s+s^2/6+s^3/2 := by
    have ha := mul_nonneg (sq_nonneg (s-7/4)) (show 0 ≤ s+7/2 by linarith)
    have hb := sq_nonneg (s-39/32)
    nlinarith
  have hpoly := mul_nonneg hs.le hp
  have hf : 0 ≤ 32+27*s-(32-11*s)*Real.exp s := by
    unfold f0 at h0
    nlinarith
  have hh := mul_nonneg hf (Real.exp_pos (-s)).le
  have he : Real.exp s * Real.exp (-s) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hid : (32+27*s-(32-11*s)*Real.exp s)*Real.exp (-s) =
      (32+27*s)*Real.exp (-s)-(32-11*s) := by
    calc
      _ = (32+27*s)*Real.exp (-s)-(32-11*s)*(Real.exp s*Real.exp (-s)) := by ring
      _ = _ := by rw [he, mul_one]
  rw [hid] at hh
  apply (div_le_iff₀ hs).2
  nlinarith

theorem gamma_gt_half : (1/2:ℝ) < Real.exp (-(11/16:ℝ)) := by
  have hl : (11/16:ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h := Real.exp_lt_exp.mpr (neg_lt_neg hl)
  rw [Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ)<2)] at h
  simpa using h

/-- Abstract terminal step of the hyperbolic cut proof. A, B, D, Z are the
series quantities in the manuscript; this lemma does not assert the
geometric/series identities themselves. -/
theorem cut_comparison_of_bounds (A B D Z : ℝ)
    (hA : A < 2) (hZ : 0 < Z)
    (hB : B ≤ (11/32:ℝ)*A+D/2)
    (hZD : Z ≤ 1-D/2) :
    Real.exp (-(11/16:ℝ)) < Real.exp (-B)/Z := by
  have hlog := Real.log_le_sub_one_of_pos hZ
  have h : Real.log Z+B < (11/16:ℝ) := by linarith
  have he := Real.exp_lt_exp.mpr (show -(11/16:ℝ)+Real.log Z < -B by linarith)
  rw [Real.exp_add, Real.exp_log hZ] at he
  exact (lt_div_iff₀ hZ).2 he

/-- Pointwise loss comparison for the absolutely summable odd-mode series.
The conversion to actual vortex residues is a separate remaining task. -/
theorem mode_loss_bound (s delta k U V : ℝ)
    (hs : 0 < s) (hd : 0 < delta) (hk : 0 < k)
    (hsk : s = k*delta) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hscale : delta ≤ Real.sinh delta) :
    2*((1-Real.exp (-s))/k)*(U+V) ≤
      (11/32:ℝ)*(2*Real.sinh delta*(1+Real.exp (-s))*(U+V))+
        (2*Real.sinh delta*Real.exp (-s)*(U+V))/2 := by
  let R : ℝ := (11/32:ℝ)*(1+Real.exp (-s))+(1/2:ℝ)*Real.exp (-s)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have h := (div_le_iff₀ hs).1 (scalar_exponential_bound s hs)
  change 1-Real.exp (-s) ≤ R*s at h
  have h' : (1-Real.exp (-s))/k ≤ R*delta := by
    apply (div_le_iff₀ hk).2
    calc
      1-Real.exp (-s) ≤ R*s := h
      _ = R*(k*delta) := congrArg (fun t : ℝ => R*t) hsk
      _ = R*delta*k := by ring
  have h'' := h'.trans (mul_le_mul_of_nonneg_left hscale hR)
  have hmul := mul_le_mul_of_nonneg_right h'' (show 0 ≤ 2*(U+V) by linarith)
  dsimp [R] at hmul
  nlinarith only [hmul]

theorem alternating_tail_product_bound (U V : ℝ)
    (hU : 0 ≤ U) (hU' : U ≤ 1) (hV : 0 ≤ V) (hV' : V ≤ 1) :
    (1-U)*(1-V) ≤ 1-(U+V)/2 := by
  nlinarith [mul_nonneg hU (sub_nonneg.mpr hV'), mul_nonneg hV (sub_nonneg.mpr hU')]

/-- Actual Hessian action, not an abstract matrix hypothesis. -/
def hessianAction {n : ℕ} (x v : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j, (-1:ℝ)^(i.val+j.val)/(x j-x i)^2*(v j-v i)

theorem hessian_constant {n : ℕ} (x : Fin n → ℝ) (c : ℝ) (i : Fin n) :
    hessianAction x (fun _ => c) i = 0 := by
  simp [hessianAction]

theorem hessian_position {n : ℕ} (x : Fin n → ℝ)
    (hx : StrictMono x) (i : Fin n) :
    hessianAction x x i = RealModel.force x i := by
  unfold hessianAction RealModel.force
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j=i
  · subst j
    simp [RealModel.pairTerm]
  · have hd : x j-x i ≠ 0 := sub_ne_zero.mpr (fun he => h (hx.injective he))
    unfold RealModel.pairTerm
    field_simp [hd] <;> ring

theorem hessian_equilibrium_position {n : ℕ} (x : Fin n → ℝ)
    (hx : RealModel.Equilibrium x) (i : Fin n) :
    hessianAction x x i = x i := by
  rw [hessian_position x hx.1 i]
  exact (hx.2 i).symm

/-- The rational folded interaction equals the hyperbolic kernel on the
actual log-radius variables. -/
theorem folded_pair_hyperbolic (p q : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q) :
    p*(1/(q-p)+1/(q+p)) = 1/Real.sinh (Real.log q-Real.log p) := by
  have he1 : Real.exp (Real.log q-Real.log p) = q/p := by
    rw [Real.exp_sub, Real.exp_log hq, Real.exp_log hp]
  have he2 : Real.exp (-(Real.log q-Real.log p)) = p/q := by
    rw [show -(Real.log q-Real.log p)=Real.log p-Real.log q by ring,
      Real.exp_sub, Real.exp_log hp, Real.exp_log hq]
  have hsh : Real.sinh (Real.log q-Real.log p) = (q^2-p^2)/(2*p*q) := by
    rw [Real.sinh_eq, he1, he2]
    field_simp [hp.ne', hq.ne'] <;> ring
  have hd : q-p ≠ 0 := sub_ne_zero.mpr (Ne.symm hpq)
  have hs : q+p ≠ 0 := (add_pos hq hp).ne'
  have hsq : q^2-p^2 ≠ 0 := by
    rw [show q^2-p^2=(q-p)*(q+p) by ring]
    exact mul_ne_zero hd hs
  rw [hsh]
  field_simp [hp.ne', hq.ne', hd, hs, hsq] <;> ring

theorem mode_loss_unconditional (k delta U V : ℝ)
    (hk : 0 < k) (hd : 0 < delta) (hU : 0 ≤ U) (hV : 0 ≤ V) :
    2*((1-Real.exp (-(k*delta)))/k)*(U+V) ≤
      (11/32:ℝ)*(2*Real.sinh delta*(1+Real.exp (-(k*delta)))*(U+V))+
        (2*Real.sinh delta*Real.exp (-(k*delta))*(U+V))/2 :=
  mode_loss_bound (k*delta) delta k U V (mul_pos hk hd) hd hk rfl hU hV
    (Real.self_le_sinh_iff.mpr hd.le)

/-- Summation of the two pointwise inequalities, with all convergence
hypotheses visible. This is an analytic cut theorem, not yet a geometric
identification of the four series with vortex quantities. -/
theorem cut_comparison_of_summable_modes
    (a b d z mass : ℕ → ℝ)
    (ha : Summable a) (hb : Summable b) (hd : Summable d)
    (hz : Summable z) (hm : Summable mass)
    (hA : (∑' n, a n) < 2) (hZ : 0 < ∑' n, z n)
    (hM : (∑' n, mass n) = 1)
    (hba : ∀ n, b n ≤ (11/32:ℝ)*a n+(1/2:ℝ)*d n)
    (hzd : ∀ n, z n ≤ mass n+(-(1/2:ℝ))*d n) :
    Real.exp (-(11/16:ℝ)) < Real.exp (-(∑' n, b n))/(∑' n, z n) := by
  have ha' : Summable (fun n => (11/32:ℝ)*a n) := ha.mul_left _
  have hd' : Summable (fun n => (1/2:ℝ)*d n) := hd.mul_left _
  have hd'' : Summable (fun n => (-(1/2:ℝ))*d n) := hd.mul_left _
  have hB := hb.tsum_le_tsum hba (ha'.add hd')
  rw [ha'.tsum_add hd', ha.tsum_mul_left, hd.tsum_mul_left] at hB
  have hZD := hz.tsum_le_tsum hzd (hm.add hd'')
  rw [hm.tsum_add hd'', hd.tsum_mul_left, hM] at hZD
  apply cut_comparison_of_bounds (∑' n, a n) (∑' n, b n)
    (∑' n, d n) (∑' n, z n) hA hZ
  · linarith
  · linarith

private theorem sum_even_range (m : ℕ) :
    ∑ j ∈ Finset.range (2*m), (-1:ℝ)^j = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1)=2*m+1+1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, pow_succ]
    ring

theorem sum_even_charges (m : ℕ) (i : Fin (2*m)) :
    ∑ j : Fin (2*m), (-1:ℝ)^(i.val+j.val) = 0 := by
  simp_rw [pow_add, ← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (-1:ℝ)^j) (2*m), sum_even_range]
  ring

/-- Exact quadratic mode of the actual Hessian at every even equilibrium. -/
theorem hessian_equilibrium_square (m : ℕ) (x : Fin (2*m) → ℝ)
    (hx : RealModel.Equilibrium x) (i : Fin (2*m)) :
    hessianAction x (fun j => (x j)^2) i = 2*(x i)^2-1 := by
  have hpow : (-1:ℝ)^(i.val+i.val)=1 := by
    rw [show i.val+i.val=2*i.val by omega, pow_mul]
    norm_num
  have hpair (j : Fin (2*m)) :
      (-1:ℝ)^(i.val+j.val)/(x j-x i)^2*((x j)^2-(x i)^2) =
        2*x i*RealModel.pairTerm x i j+(-1:ℝ)^(i.val+j.val)-
          (if j=i then 1 else 0) := by
    by_cases hij : j=i
    · subst j
      simp [RealModel.pairTerm, hpow]
    · have hdiff : x j-x i ≠ 0 :=
        sub_ne_zero.mpr (fun he => hij (hx.1.injective he))
      simp only [hij, if_false, sub_zero, RealModel.pairTerm]
      field_simp [hdiff] <;> ring
  unfold hessianAction
  simp_rw [hpair, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, sum_even_charges]
  change 2*x i*RealModel.force x i+0-(∑ j : Fin (2*m), if j=i then (1:ℝ) else 0) = _
  rw [← hx.2 i]
  simp
  <;> ring


/-- The actual finite-dimensional ground-state identity. The eigenvector
relation and positive coordinates are explicit hypotheses, not axioms. -/
theorem ground_state_identity {n : ℕ} (M : Fin n → Fin n → ℝ)
    (v z : Fin n → ℝ) (lam : ℝ)
    (hSym : ∀ i j, M i j = M j i) (hv : ∀ i, 0 < v i)
    (hEig : ∀ i, (∑ j, M i j * v j) = lam * v i) :
    (∑ i, ∑ j, M i j * z i * z j)-lam*(∑ i, (z i)^2) =
      (1/2:ℝ)*(∑ i, ∑ j, (-M i j)*v i*v j*(z i/v i-z j/v j)^2) := by
  let q := fun i j : Fin n => M i j*z i*z j
  let p := fun i j : Fin n => M i j*v j*((z i)^2/v i)
  let r := fun i j : Fin n => M i j*v i*((z j)^2/v j)
  have hterm (i j : Fin n) :
      (-M i j)*v i*v j*(z i/v i-z j/v j)^2 =
        2*q i j-p i j-r i j := by
    unfold q p r
    field_simp [(hv i).ne', (hv j).ne'] <;> ring
  have hp : (∑ i, ∑ j, p i j)=lam*(∑ i, (z i)^2) := by
    calc
      _ = ∑ i, (∑ j, M i j*v j)*((z i)^2/v i) := by
        unfold p
        simp_rw [Finset.sum_mul]
      _ = ∑ i, lam*(z i)^2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hEig i]
        field_simp [(hv i).ne'] <;> ring
      _ = _ := by rw [Finset.mul_sum]
  have hr : (∑ i, ∑ j, r i j)=∑ i, ∑ j, p i j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    unfold r p
    rw [hSym j i]
  have hs : (∑ i, ∑ j, (-M i j)*v i*v j*(z i/v i-z j/v j)^2) =
      2*(∑ i, ∑ j, q i j)-(∑ i, ∑ j, p i j)-(∑ i, ∑ j, r i j) := by
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hs, hr, hp]
  unfold q
  ring

theorem ground_state_term_nonneg {n : ℕ} (M : Fin n → Fin n → ℝ)
    (v z : Fin n → ℝ) (hv : ∀ i, 0 < v i)
    (hOff : ∀ i j, i ≠ j → M i j ≤ 0) (i j : Fin n) :
    0 ≤ (-M i j)*v i*v j*(z i/v i-z j/v j)^2 := by
  by_cases hij : i=j
  · subst j
    simp
  · exact mul_nonneg (mul_nonneg (mul_nonneg (neg_nonneg.mpr (hOff i j hij))
      (hv i).le) (hv j).le) (sq_nonneg _)

theorem ground_state_lower_bound {n : ℕ} (M : Fin n → Fin n → ℝ)
    (v z : Fin n → ℝ) (lam : ℝ)
    (hSym : ∀ i j, M i j = M j i) (hv : ∀ i, 0 < v i)
    (hEig : ∀ i, (∑ j, M i j * v j) = lam * v i)
    (hOff : ∀ i j, i ≠ j → M i j ≤ 0) :
    lam*(∑ i, (z i)^2) ≤ ∑ i, ∑ j, M i j*z i*z j := by
  have hs : 0 ≤ ∑ i, ∑ j, (-M i j)*v i*v j*(z i/v i-z j/v j)^2 := by
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    exact ground_state_term_nonneg M v z hv hOff i j
  linarith [ground_state_identity M v z lam hSym hv hEig]

/-- Strict positivity on any displacement with a nonconstant scaled ratio
along a strictly negative edge. This is the equality mechanism in the odd
sector and in the path Laplacian proof. -/
theorem ground_state_strict_of_edge {n : ℕ} (M : Fin n → Fin n → ℝ)
    (v z : Fin n → ℝ) (lam : ℝ)
    (hSym : ∀ i j, M i j = M j i) (hv : ∀ i, 0 < v i)
    (hEig : ∀ i, (∑ j, M i j * v j) = lam * v i)
    (hOff : ∀ i j, i ≠ j → M i j ≤ 0)
    (i j : Fin n) (hEdge : M i j < 0) (hRatio : z i/v i ≠ z j/v j) :
    lam*(∑ i, (z i)^2) < ∑ i, ∑ j, M i j*z i*z j := by
  let k := fun i j : Fin n => (-M i j)*v i*v j*(z i/v i-z j/v j)^2
  have hn (i j : Fin n) : 0 ≤ k i j :=
    ground_state_term_nonneg M v z hv hOff i j
  have hp : 0 < k i j := by
    unfold k
    exact mul_pos (mul_pos (mul_pos (neg_pos.mpr hEdge) (hv i)) (hv j))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hRatio))
  have hi : k i j ≤ ∑ b, k i b :=
    Finset.single_le_sum (fun b _ => hn i b) (Finset.mem_univ j)
  have hj : (∑ b, k i b) ≤ ∑ a, ∑ b, k a b :=
    Finset.single_le_sum (fun a _ => Finset.sum_nonneg (fun b _ => hn a b))
      (Finset.mem_univ i)
  have hsum := hp.trans_le (hi.trans hj)
  change 0 < ∑ i, ∑ j, (-M i j)*v i*v j*(z i/v i-z j/v j)^2 at hsum
  linarith [ground_state_identity M v z lam hSym hv hEig]

end
end BarryKevrekidis.Spectral
