import Spectral

namespace BarryKevrekidis.Spectral
open BigOperators Set Filter
open scoped Topology

noncomputable section
set_option maxHeartbeats 4000000

/-- Odd exponential modes indexed by all natural numbers. -/
def oddRate (n : ℕ) : ℝ := 2*(n:ℝ)+1

def oddDecay (z : ℝ) (n : ℕ) : ℝ := Real.exp (-(oddRate n*z))

theorem oddRate_pos (n : ℕ) : 0 < oddRate n := by
  unfold oddRate
  positivity

theorem oddDecay_pos (z : ℝ) (n : ℕ) : 0 < oddDecay z n :=
  Real.exp_pos _

theorem oddDecay_lt_one (z : ℝ) (hz : 0 < z) (n : ℕ) : oddDecay z n < 1 := by
  unfold oddDecay
  exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos (oddRate_pos n) hz))

theorem oddDecay_antitone (n : ℕ) : Antitone (fun z => oddDecay z n) := by
  intro a b hab
  unfold oddDecay
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hab (oddRate_pos n).le))

theorem oddDecay_eq_pow (z : ℝ) (n : ℕ) :
    oddDecay z n = (Real.exp (-z))^(2*n+1) := by
  unfold oddDecay oddRate
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Exact geometric expansion of the reciprocal hyperbolic sine. -/
theorem oddDecay_hasSum (z : ℝ) (hz : 0 < z) :
    HasSum (oddDecay z) (1/(2*Real.sinh z)) := by
  let q := Real.exp (-z)
  have hq : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hz)
  have hq2 : q^2 < 1 := by nlinarith [mul_pos hq (sub_pos.mpr hq1)]
  have he : Real.exp z*q=1 := by
    dsimp [q]
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hh : 2*Real.sinh z*q=1-q^2 := by
    rw [Real.sinh_eq]
    change 2*((Real.exp z-q)/2)*q=1-q^2
    nlinarith only [he]
  have hgeom := (hasSum_geometric_of_lt_one (r:=q^2) (sq_nonneg q) hq2).mul_left q
  convert hgeom using 1
  · funext n
    rw [oddDecay_eq_pow]
    change q^(2*n+1)=q*(q^2)^n
    rw [pow_succ, pow_mul]
    ring
  · have hsh : 0 < Real.sinh z := Real.sinh_pos_iff.mpr hz
    field_simp [hsh.ne', (sub_pos.mpr hq2).ne'] <;> nlinarith only [hh]

theorem oddDecay_summable (z : ℝ) (hz : 0 < z) : Summable (oddDecay z) :=
  (oddDecay_hasSum z hz).summable

theorem oddDecay_mass_hasSum (z : ℝ) (hz : 0 < z) :
    HasSum (fun n => 2*Real.sinh z*oddDecay z n) 1 := by
  have h := (oddDecay_hasSum z hz).mul_left (2*Real.sinh z)
  have he : 2*Real.sinh z*(1/(2*Real.sinh z))=1 := by
    field_simp [(Real.sinh_pos_iff.mpr hz).ne']
  rwa [he] at h

/-- Exact logarithmic odd-mode expansion; this is the analytic ingredient
for the adjacent Cauchy residue product. -/
theorem oddLog_hasSum (z : ℝ) (hz : 0 < z) :
    HasSum (fun n => (2/oddRate n)*oddDecay z n)
      (Real.log (1+Real.exp (-z))-Real.log (1-Real.exp (-z))) := by
  have hq : 0 < Real.exp (-z) := Real.exp_pos _
  have hq1 : |Real.exp (-z)| < 1 := by
    rw [abs_of_pos hq]
    exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hz)
  convert Real.hasSum_log_sub_log_of_abs_lt_one hq1 using 1
  funext n
  rw [oddDecay_eq_pow]
  unfold oddRate
  ring

theorem oddLog_radius_hasSum (p q : ℝ) (hp : 0 < p) (hpq : p < q) :
    HasSum (fun n => (2/oddRate n)*oddDecay (Real.log q-Real.log p) n)
      (-Real.log ((q-p)/(q+p))) := by
  have hq : 0 < q := hp.trans hpq
  have hz : 0 < Real.log q-Real.log p := sub_pos.mpr (Real.log_lt_log hp hpq)
  have he : Real.exp (-(Real.log q-Real.log p)) = p/q := by
    rw [show -(Real.log q-Real.log p)=Real.log p-Real.log q by ring,
      Real.exp_sub, Real.exp_log hp, Real.exp_log hq]
  have ha : 1+p/q=(q+p)/q := by field_simp [hq.ne']
  have hb : 1-p/q=(q-p)/q := by field_simp [hq.ne']
  have h := oddLog_hasSum (Real.log q-Real.log p) hz
  rw [he, ha, hb, Real.log_div (add_pos hq hp).ne' hq.ne',
    Real.log_div (sub_pos.mpr hpq).ne' hq.ne'] at h
  rw [Real.log_div (sub_pos.mpr hpq).ne' (add_pos hq hp).ne']
  convert h using 1 <;> ring

/-- Alternating finite tails, starting with positive sign. -/
def altTail : ℕ → (ℕ → ℝ) → ℝ
  | 0, _ => 0
  | n+1, a => a 0-altTail n (fun i => a (i+1))

theorem altTail_eq_sum (n : ℕ) (a : ℕ → ℝ) :
    altTail n a = ∑ i ∈ Finset.range n, (-1:ℝ)^i*a i := by
  induction n generalizing a with
  | zero => simp [altTail]
  | succ n ih =>
    rw [altTail, ih, Finset.sum_range_succ']
    have h : (∑ i ∈ Finset.range n, (-1:ℝ)^(i+1)*a (i+1)) =
        -(∑ i ∈ Finset.range n, (-1:ℝ)^i*a (i+1)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_succ]
      ring
    rw [h]
    simp
    <;> ring

theorem altTail_bounds (n : ℕ) (a : ℕ → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hm : Antitone a) :
    0 ≤ altTail n a ∧ altTail n a ≤ a 0 := by
  induction n generalizing a with
  | zero => exact ⟨le_rfl, ha 0⟩
  | succ n ih =>
    have hb := ih (fun i => a (i+1)) (fun i => ha (i+1))
      (fun i j hij => hm (by omega : i+1 ≤ j+1))
    rw [altTail]
    have h := hm (show (0:ℕ) ≤ 1 by omega)
    exact ⟨sub_nonneg.mpr (hb.2.trans h), sub_le_self _ hb.1⟩

/-- Concrete alternating exponential tails of positive ordered distances.
The sequence can be extended constantly past the finite tail. -/
def distanceTail (m : ℕ) (dist : ℕ → ℝ) (n : ℕ) : ℝ :=
  altTail m (fun i => oddDecay (dist i) n)

theorem distanceTail_bounds (m : ℕ) (dist : ℕ → ℝ)
    (hm : Monotone dist) (n : ℕ) :
    0 ≤ distanceTail m dist n ∧ distanceTail m dist n ≤ oddDecay (dist 0) n := by
  exact altTail_bounds m _ (fun i => (oddDecay_pos _ _).le)
    (fun i j hij => oddDecay_antitone n (hm hij))

theorem distanceTail_lt_one (m : ℕ) (dist : ℕ → ℝ)
    (hm : Monotone dist) (hp : 0 < dist 0) (n : ℕ) :
    distanceTail m dist n < 1 :=
  (distanceTail_bounds m dist hm n).2.trans_lt (oddDecay_lt_one _ hp n)

theorem distanceTail_summable (m : ℕ) (dist : ℕ → ℝ)
    (hm : Monotone dist) (hp : 0 < dist 0) :
    Summable (distanceTail m dist) :=
  Summable.of_nonneg_of_le (fun n => (distanceTail_bounds m dist hm n).1)
    (fun n => (distanceTail_bounds m dist hm n).2) (oddDecay_summable _ hp)

/-- Actual force derivative along a line through the ordered chamber. -/
theorem pairTerm_line_deriv {n : ℕ} (x v : Fin n → ℝ) (hx : StrictMono x)
    (i j : Fin n) :
    HasDerivAt (fun t => RealModel.pairTerm (RealModel.line x v t) i j)
      (-((-1:ℝ)^(i.val+j.val)/(x j-x i)^2*(v j-v i))) 0 := by
  by_cases hij : i=j
  · subst j
    simp [RealModel.pairTerm_self, hasDerivAt_const]
  · have hdiff : x j-x i ≠ 0 :=
      sub_ne_zero.mpr (fun h => hij (hx.injective h).symm)
    have ha (k : Fin n) : HasDerivAt (fun t : ℝ => RealModel.line x v t k) (v k) 0 := by
      simpa [RealModel.line] using ((hasDerivAt_id (0:ℝ)).mul_const (v k)).const_add (x k)
    have hb := (ha j).sub (ha i)
    have hz : RealModel.line x v 0 j-RealModel.line x v 0 i ≠ 0 := by
      simpa [RealModel.line] using hdiff
    have hc := (hb.inv hz).const_mul ((-1:ℝ)^(i.val+j.val))
    convert hc using 1
    · funext t
      simp [RealModel.pairTerm, div_eq_mul_inv]
    · simp [RealModel.line]
      ring

theorem force_line_deriv {n : ℕ} (x v : Fin n → ℝ) (hx : StrictMono x) (i : Fin n) :
    HasDerivAt (fun t => RealModel.force (RealModel.line x v t) i)
      (-hessianAction x v i) 0 := by
  unfold RealModel.force hessianAction
  rw [← Finset.sum_neg_distrib]
  apply HasDerivAt.fun_sum
  intro j _
  exact pairTerm_line_deriv x v hx i j

/-- The actual Hessian is positive semidefinite on every ordered configuration.
Independent of the Cauchy determinant proof: differentiate the previously
verified force antimonotonicity. -/
theorem hessian_quadratic_nonneg {n : ℕ} (x v : Fin n → ℝ) (hx : StrictMono x) :
    0 ≤ ∑ i, v i*hessianAction x v i := by
  let s : Set ℝ := {t | StrictMono (RealModel.line x v t)}
  let f : ℝ → ℝ := fun t => ∑ i, v i*RealModel.force (RealModel.line x v t) i
  have hn : s ∈ 𝓝 (0:ℝ) := by
    change ∀ᶠ t in 𝓝 (0:ℝ), StrictMono (RealModel.line x v t)
    simp only [StrictMono, Filter.eventually_all]
    intro i j hij
    have hi : ContinuousAt (fun t : ℝ => RealModel.line x v t i) 0 := by unfold RealModel.line; fun_prop
    have hj : ContinuousAt (fun t : ℝ => RealModel.line x v t j) 0 := by unfold RealModel.line; fun_prop
    exact hi.eventually_lt hj (by simpa [RealModel.line] using hx hij)
  have hm : AntitoneOn f s := by
    intro a ha b hb hab
    rcases eq_or_lt_of_le hab with h | h
    · rw [h]
    · have hsec := RealModel.force_antimonotone n
        (RealModel.line x v b) (RealModel.line x v a) hb ha
      have he : (∑ i, (RealModel.line x v b i-RealModel.line x v a i)*
          (RealModel.force (RealModel.line x v b) i-RealModel.force (RealModel.line x v a) i)) =
          (b-a)*(f b-f a) := by
        unfold f
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        unfold RealModel.line
        ring
      rw [he] at hsec
      exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hsec (sub_pos.mpr h))
  have hd : HasDerivAt f (-(∑ i, v i*hessianAction x v i)) 0 := by
    unfold f
    rw [← Finset.sum_neg_distrib]
    apply HasDerivAt.fun_sum
    intro i _
    simpa only [mul_neg] using (force_line_deriv x v hx i).const_mul (v i)
  have h := hm.derivWithin_nonpos (x:=0)
  rw [derivWithin_of_mem_nhds hn, hd.deriv] at h
  linarith

end
end BarryKevrekidis.Spectral
