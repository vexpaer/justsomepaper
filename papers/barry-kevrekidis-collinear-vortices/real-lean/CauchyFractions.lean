import SpectralBridge

namespace BarryKevrekidis.Spectral

open BigOperators Filter Polynomial
open scoped Topology

noncomputable section
set_option maxHeartbeats 4000000

/-- Monic polynomial with the specified finite real roots. -/
def rootPolynomial {n : ℕ} (a : Fin n → ℝ) : ℝ[X] :=
  Lagrange.nodal Finset.univ a

/-- Signed residue of f/P at a simple root of P. -/
def poleResidue {n : ℕ} (a : Fin n → ℝ) (f : ℝ[X]) (i : Fin n) : ℝ :=
  f.eval (a i)*Lagrange.nodalWeight Finset.univ a i

theorem rootPolynomial_degree {n : ℕ} (a : Fin n → ℝ) :
    (rootPolynomial a).degree=n := by
  simp [rootPolynomial,Lagrange.degree_nodal]

theorem rootPolynomial_eval_ne_zero {n : ℕ} (a : Fin n → ℝ) (z : ℝ)
    (hz : ∀ i, z ≠ a i) : (rootPolynomial a).eval z ≠ 0 :=
  Lagrange.eval_nodal_not_at_node (fun i _ => hz i)

theorem poleResidue_derivative_formula {n : ℕ} (a : Fin n → ℝ) (f : ℝ[X])
    (i : Fin n) :
    poleResidue a f i = f.eval (a i)/(rootPolynomial a).derivative.eval (a i) := by
  unfold poleResidue rootPolynomial
  rw [Lagrange.nodalWeight_eq_eval_derivative_nodal (Finset.mem_univ i)]
  rfl

/-- Barycentric partial fractions, valid for every polynomial of degree
strictly below the denominator degree. -/
theorem partialFraction {n : ℕ} (a : Fin n → ℝ) (f : ℝ[X])
    (ha : Function.Injective a) (hf : f.degree < n) (z : ℝ)
    (hz : ∀ i, z ≠ a i) :
    (∑ i, poleResidue a f i/(z-a i)) = f.eval z/(rootPolynomial a).eval z := by
  classical
  have hi : f = Lagrange.interpolate Finset.univ a (fun i => f.eval (a i)) :=
    Lagrange.eq_interpolate ha.injOn (by simpa using hf)
  have h := congrArg (fun p : ℝ[X] => p.eval z) hi
  rw [Lagrange.eval_interpolate_not_at_node _ (fun i _ => hz i)] at h
  have hp := rootPolynomial_eval_ne_zero a z hz
  apply (eq_div_iff hp).2
  change _ = (rootPolynomial a).eval z*
    (∑ i, Lagrange.nodalWeight Finset.univ a i*(z-a i)⁻¹*f.eval (a i)) at h
  rw [h,mul_comm ((rootPolynomial a).eval z)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold poleResidue
  rw [div_eq_mul_inv]
  ring

theorem pole_sum_hasDerivAt {n : ℕ} (a d : Fin n → ℝ) (z : ℝ)
    (hz : ∀ i, z ≠ a i) :
    HasDerivAt (fun t => ∑ i, d i/(t-a i))
      (-(∑ i, d i/(z-a i)^2)) z := by
  rw [← Finset.sum_neg_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  have h := (hasDerivAt_const z (d i)).div
    ((hasDerivAt_id z).sub_const (a i)) (sub_ne_zero.mpr (hz i))
  convert h using 1
  · funext t
    rfl
  · simp <;> ring

theorem partialFraction_derivative {n : ℕ} (a : Fin n → ℝ) (f : ℝ[X])
    (ha : Function.Injective a) (hf : f.degree < n) (z : ℝ)
    (hz : ∀ i, z ≠ a i) :
    (∑ i, poleResidue a f i/(z-a i)^2) =
      (f.eval z*(rootPolynomial a).derivative.eval z-
        f.derivative.eval z*(rootPolynomial a).eval z)/((rootPolynomial a).eval z)^2 := by
  let P := rootPolynomial a
  have hp : P.eval z ≠ 0 := rootPolynomial_eval_ne_zero a z hz
  have hsum := pole_sum_hasDerivAt a (poleResidue a f) z hz
  have hquot := (f.hasDerivAt z).div (P.hasDerivAt z) hp
  have he : (fun t : ℝ => f.eval t/P.eval t) =ᶠ[𝓝 z]
      (fun t => ∑ i, poleResidue a f i/(t-a i)) := by
    have hne : ∀ᶠ t in 𝓝 z, ∀ i, t ≠ a i := by
      rw [Filter.eventually_all]
      intro i
      exact continuousAt_id.eventually_ne (hz i)
    filter_upwards [hne] with t ht
    exact (partialFraction a f ha hf t ht).symm
  have hh := (hsum.congr_of_eventuallyEq he).unique hquot
  change -(∑ i, poleResidue a f i/(z-a i)^2) =
    (f.derivative.eval z*P.eval z-f.eval z*P.derivative.eval z)/(P.eval z)^2 at hh
  have he : -((f.derivative.eval z*P.eval z-f.eval z*P.derivative.eval z)/(P.eval z)^2) =
      (f.eval z*P.derivative.eval z-f.derivative.eval z*P.eval z)/(P.eval z)^2 := by
    rw [← neg_div,neg_sub]
  linarith only [hh,he]

/-- Same-degree monic polynomials differ by a polynomial of lower degree. -/
theorem rootPolynomial_sub_degree {n : ℕ} (a b : Fin n → ℝ) :
    ((rootPolynomial b)-(rootPolynomial a)).degree < n := by
  have hpa : (rootPolynomial a).Monic := Lagrange.nodal_monic
  have hpb : (rootPolynomial b).Monic := Lagrange.nodal_monic
  have h := Polynomial.degree_sub_lt_left (p := rootPolynomial b) (q := rootPolynomial a)
    (by simp only [rootPolynomial_degree]) hpb.ne_zero
    (by rw [hpb.leadingCoeff,hpa.leadingCoeff])
  simpa only [rootPolynomial_degree] using h

theorem odd_root_partialFraction {n : ℕ} (a : Fin (n+1) → ℝ) (b : Fin n → ℝ)
    (ha : Function.Injective a) (j : Fin n) (hdis : ∀ i, b j ≠ a i) :
    ∑ i, poleResidue a (rootPolynomial b) i/(b j-a i)=0 := by
  have h := partialFraction a (rootPolynomial b) ha
    (by rw [rootPolynomial_degree]; exact_mod_cast Nat.lt_succ_self n) (b j) hdis
  rw [show (rootPolynomial b).eval (b j)=0 from
    Lagrange.eval_nodal_at_node (Finset.mem_univ j),zero_div] at h
  exact h

theorem even_root_partialFraction {n : ℕ} (a b : Fin n → ℝ)
    (ha : Function.Injective a) (j : Fin n) (hdis : ∀ i, b j ≠ a i) :
    ∑ i, poleResidue a (rootPolynomial b) i/(b j-a i) = -1 := by
  have he (i : Fin n) :
      poleResidue a (rootPolynomial b-rootPolynomial a) i =
        poleResidue a (rootPolynomial b) i := by
    unfold poleResidue
    rw [Polynomial.eval_sub,
      show (rootPolynomial a).eval (a i)=0 from
        Lagrange.eval_nodal_at_node (Finset.mem_univ i),sub_zero]
  have h := partialFraction a (rootPolynomial b-rootPolynomial a) ha
    (rootPolynomial_sub_degree a b) (b j) hdis
  simp_rw [he] at h
  rw [Polynomial.eval_sub,
    show (rootPolynomial b).eval (b j)=0 from
      Lagrange.eval_nodal_at_node (Finset.mem_univ j),zero_sub,neg_div,
    div_self (rootPolynomial_eval_ne_zero a (b j) hdis)] at h
  exact h

/-- The off-diagonal Cauchy inner product vanishes whenever the first
partial-fraction sums agree at the two distinct evaluation nodes. -/
theorem cauchy_offdiag_zero {n : ℕ} (a d : Fin n → ℝ) (p q : ℝ)
    (hp : ∀ i, p ≠ a i) (hq : ∀ i, q ≠ a i) (hne : p ≠ q)
    (hs : (∑ i, d i/(p-a i)) = ∑ i, d i/(q-a i)) :
    ∑ i, d i/((p-a i)*(q-a i))=0 := by
  have h : (q-p)*(∑ i, d i/((p-a i)*(q-a i))) =
      (∑ i, d i/(p-a i))-(∑ i, d i/(q-a i)) := by
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    field_simp [sub_ne_zero.mpr (hp i),sub_ne_zero.mpr (hq i)] <;> ring
  rw [hs,sub_self] at h
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne.symm)

/-- Cauchy columns are orthonormal, once their two partial-fraction
identities and the positive residues are supplied. -/
theorem cauchy_columns_orthonormal {n m : ℕ} (a d : Fin n → ℝ) (b c : Fin m → ℝ)
    (hd : ∀ i, 0 < d i) (hc : ∀ j, 0 < c j)
    (hb : Function.Injective b) (hdis : ∀ j i, b j ≠ a i)
    (C : ℝ) (hrow : ∀ j, (∑ i, d i/(b j-a i))=C)
    (hnorm : ∀ j, (∑ i, d i/(b j-a i)^2)=1/c j)
    (j k : Fin m) :
    (∑ i, (Real.sqrt (d i)*Real.sqrt (c j)/(b j-a i))*
      (Real.sqrt (d i)*Real.sqrt (c k)/(b k-a i))) =
      if j=k then 1 else 0 := by
  have h : (∑ i, (Real.sqrt (d i)*Real.sqrt (c j)/(b j-a i))*
      (Real.sqrt (d i)*Real.sqrt (c k)/(b k-a i))) =
      Real.sqrt (c j)*Real.sqrt (c k)*(∑ i, d i/((b j-a i)*(b k-a i))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hsq := Real.sq_sqrt (hd i).le
    calc
      _ = (Real.sqrt (d i))^2*(Real.sqrt (c j)*Real.sqrt (c k))*
        (1/((b j-a i)*(b k-a i))) := by
          field_simp [sub_ne_zero.mpr (hdis j i),sub_ne_zero.mpr (hdis k i)] <;> ring
      _ = _ := by rw [hsq]; ring
  rw [h]
  by_cases hjk : j=k
  · subst k
    rw [if_pos rfl]
    have he : (∑ i, d i/((b j-a i)*(b j-a i)))=1/c j := by
      simpa only [pow_two] using hnorm j
    rw [he,← pow_two,Real.sq_sqrt (hc j).le]
    field_simp [(hc j).ne']
  · rw [if_neg hjk,cauchy_offdiag_zero a d (b j) (b k) (hdis j) (hdis k)
      (fun he => hjk (hb he)) (by rw [hrow j,hrow k]),mul_zero]

end
end BarryKevrekidis.Spectral
