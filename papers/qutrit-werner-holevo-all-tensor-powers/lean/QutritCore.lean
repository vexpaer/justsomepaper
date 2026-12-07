import Mathlib

/-! Exact scalar and finite-dimensional certificate for the qutrit
Werner--Holevo manuscript, Sections 3 and 4. The analytic representation
and de Finetti bridges are not established in this file. -/

namespace QutritWernerHolevo

theorem separable_gate (R v : ℝ) (hR : 1 ≤ R) (hv : 0 ≤ v)
    (hv4 : v ≤ 1 / 4)
    (hgate : R^2 * (1 + 4*v) ≤ 1 + 3*v + 2*v*Real.sqrt v) :
    R = 1 := by
  have hs0 := Real.sqrt_nonneg v
  have hs2 := Real.sq_sqrt hv
  have hs : Real.sqrt v ≤ 1 / 2 := by
    by_contra! h
    have hm := mul_pos (sub_pos.mpr h) (show 0 < Real.sqrt v + 1/2 by linarith)
    nlinarith
  have hvprod := mul_nonneg hv (show 0 ≤ 1 - 2*Real.sqrt v by linarith)
  apply le_antisymm ?_ hR
  by_contra! h
  have hrprod := mul_pos (sub_pos.mpr h) (show 0 < R + 1 by linarith)
  have hr2 : 0 < R^2 - 1 := by nlinarith
  have hprod := mul_pos hr2 (show 0 < 1 + 4*v by linarith)
  nlinarith

/-- A telescoping alternative to the manuscript's Cesaro/Fekete step.
    No compactness, quantum state, or representation theory is assumed here. -/
theorem superadditive_exact_of_small_increments (f : ℕ → ℝ)
    (hnonneg : ∀ n, 0 ≤ f n)
    (hsuper : ∀ n k, f n + f k ≤ f (n+k))
    (htail : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n ≥ N, f (n+1) - f n ≤ e) :
    ∀ k, f k = 0 := by
  intro k
  apply le_antisymm ?_ (hnonneg k)
  by_contra! hp
  let e : ℝ := f k / ((k : ℝ) + 1)
  have he : 0 < e := div_pos hp (by positivity)
  have hd : (k : ℝ) + 1 ≠ 0 := by positivity
  have heq : e * ((k : ℝ) + 1) = f k := by
    dsimp [e]
    field_simp
  obtain ⟨N, hN⟩ := htail e he
  have htel : ∀ j : ℕ, f (N+j) ≤ f N + (j : ℝ)*e := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hj : N ≤ N+j := by omega
      have hstep := hN (N+j) hj
      have hstep' : f (N + Nat.succ j) - f (N+j) ≤ e := by
        simpa [Nat.succ_eq_add_one, Nat.add_assoc] using hstep
      push_cast
      nlinarith
  have hs := hsuper N k
  have ht := htel k
  nlinarith [heq]

theorem multiplicative_exact_of_small_log_increments (a : ℕ → ℝ)
    (ha : ∀ n, 1 ≤ a n)
    (hmul : ∀ n k, a n * a k ≤ a (n+k))
    (htail : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n ≥ N,
      Real.log (a (n+1)) - Real.log (a n) ≤ e) :
    ∀ n, a n = 1 := by
  have hpos (n : ℕ) : 0 < a n := by linarith [ha n]
  have hsuper (n k : ℕ) :
      Real.log (a n) + Real.log (a k) ≤ Real.log (a (n+k)) := by
    rw [← Real.log_mul (ne_of_gt (hpos n)) (ne_of_gt (hpos k))]
    exact Real.log_le_log (mul_pos (hpos n) (hpos k)) (hmul n k)
  intro n
  have h := superadditive_exact_of_small_increments (fun k => Real.log (a k))
    (fun k => Real.log_nonneg (ha k)) hsuper htail n
  change Real.log (a n) = 0 at h
  have h' := congrArg Real.exp h
  rwa [Real.exp_log (hpos n), Real.exp_zero] at h'

/-- Quantitative version of the separable variance gate. A variance excess
    delta forces at most delta/4 excess in the odd/even norm ratio. -/
theorem near_separable_gate (R v delta : ℝ) (hR : 1 ≤ R) (hv : 0 ≤ v)
    (hd : 0 ≤ delta) (hv4 : v ≤ 1 / 4 + delta)
    (hgate : R^2 * (1 + 4*v) ≤ 1 + 3*v + 2*v*Real.sqrt v) :
    R ≤ 1 + delta/4 := by
  have hs0 := Real.sqrt_nonneg v
  have hs2 := Real.sq_sqrt hv
  have hs : Real.sqrt v ≤ 1/2 + delta := by
    by_contra! h
    have hm := mul_pos (sub_pos.mpr h)
      (show 0 < Real.sqrt v + (1/2 + delta) by linarith)
    nlinarith [sq_nonneg delta]
  have hp := mul_nonneg hv
    (show 0 ≤ 1 + 2*delta - 2*Real.sqrt v by linarith)
  have hg : (R^2-1)*(1+4*v) ≤ 2*v*delta := by nlinarith
  have hc : 2*v*delta ≤ (delta/2)*(1+4*v) := by nlinarith
  have hr : R^2-1 ≤ delta/2 := by
    by_contra! h
    have hm := mul_pos (sub_pos.mpr h) (show 0 < 1+4*v by linarith)
    nlinarith only [hg,hc,hm]
  nlinarith [sq_nonneg (R-1)]

/-- Exact all-copy values from the parity identity and asymptotically small
    odd/even ratios. This theorem does not assume the desired finite-copy
    answer, nor does it require a limit of nth roots. -/
theorem all_copy_from_parity_and_small_ratios
    (t : ℕ → ℝ) (beta : ℝ) (hb : 0 < beta)
    (hpos : ∀ n, 0 < t n) (h0 : t 0 = 1) (h1 : t 1 = 1)
    (hsuper : ∀ n k, t n * t k ≤ t (n+k))
    (hparity : ∀ m, t (2*m+2) = beta * t (2*m+1))
    (htail : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ m ≥ N,
      t (2*m+1) / t (2*m) ≤ 1+e) :
    ∀ m, t (2*m) = beta^m ∧ t (2*m+1) = beta^m := by
  let a : ℕ → ℝ := fun m => t (2*m) / beta^m
  have hb0 : beta ≠ 0 := ne_of_gt hb
  have ht2 : t 2 = beta := by simpa [h1] using hparity 0
  have hlow (m : ℕ) : beta^m ≤ t (2*m) := by
    induction m with
    | zero => simpa [h0]
    | succ m ih =>
      have h := hsuper (2*m) 2
      rw [ht2] at h
      have h' := (mul_le_mul_of_nonneg_right ih hb.le).trans h
      simpa [pow_succ, Nat.succ_eq_add_one, Nat.mul_add] using h'
  have ha (m : ℕ) : 1 ≤ a m := by
    dsimp [a]
    exact (le_div_iff₀ (pow_pos hb m)).2 (by simpa using hlow m)
  have haPos (m : ℕ) : 0 < a m := by linarith [ha m]
  have hmul (n k : ℕ) : a n * a k ≤ a (n+k) := by
    have h : t (2*n) * t (2*k) ≤ t (2*(n+k)) := by
      simpa [Nat.mul_add] using hsuper (2*n) (2*k)
    dsimp [a]
    rw [div_mul_div_comm, pow_add]
    exact div_le_div_of_nonneg_right h (by positivity)
  have hratio (m : ℕ) : a (m+1) / a m = t (2*m+1)/t (2*m) := by
    dsimp [a]
    rw [show 2*(m+1) = 2*m+2 by omega, hparity m, pow_succ]
    field_simp [hb0, ne_of_gt (hpos (2*m))] <;> ring
  have hlogtail : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ m ≥ N,
      Real.log (a (m+1)) - Real.log (a m) ≤ e := by
    intro e he
    obtain ⟨N, hN⟩ := htail e he
    refine ⟨N, ?_⟩
    intro m hm
    rw [← Real.log_div (ne_of_gt (haPos (m+1))) (ne_of_gt (haPos m))]
    calc
      Real.log (a (m+1) / a m) ≤ a (m+1) / a m - 1 :=
        Real.log_le_sub_one_of_pos (div_pos (haPos (m+1)) (haPos m))
      _ ≤ e := by rw [hratio]; linarith [hN m hm]
  have hexact := multiplicative_exact_of_small_log_increments a ha hmul hlogtail
  have heven (m : ℕ) : t (2*m) = beta^m := by
    have h := hexact m
    change t (2*m) / beta^m = 1 at h
    simpa using (div_eq_iff (pow_ne_zero m hb0)).1 h
  intro m
  refine ⟨heven m, ?_⟩
  have h := heven (m+1)
  rw [show 2*(m+1) = 2*m+2 by omega, hparity m, pow_succ] at h
  have hz : beta * (t (2*m+1) - beta^m) = 0 := by nlinarith only [h]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hb0)

/-- The complete abstract reduction from near-separable variances and the
    calibrated moment inequality to all finite-copy injective-norm values.
    The hypotheses must be proved for the actual complex qutrit forms. -/
theorem all_copy_from_near_separable_variance
    (t : ℕ → ℝ) (beta : ℝ) (v : ℕ → ℝ) (hb : 0 < beta)
    (hpos : ∀ n, 0 < t n) (h0 : t 0 = 1) (h1 : t 1 = 1)
    (hsuper : ∀ n k, t n * t k ≤ t (n+k))
    (hparity : ∀ m, t (2*m+2) = beta * t (2*m+1))
    (hv : ∀ m, 0 ≤ v m)
    (hgate : ∀ m, (t (2*m+1)/t (2*m))^2 * (1+4*v m) ≤
      1+3*v m+2*v m*Real.sqrt (v m))
    (htail : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ m ≥ N, v m ≤ 1/4+e) :
    ∀ m, t (2*m) = beta^m ∧ t (2*m+1) = beta^m := by
  apply all_copy_from_parity_and_small_ratios t beta hb hpos h0 h1 hsuper hparity
  intro e he
  obtain ⟨N, hN⟩ := htail (4*e) (by linarith)
  refine ⟨N, ?_⟩
  intro m hm
  have hR : 1 ≤ t (2*m+1)/t (2*m) := by
    apply (le_div_iff₀ (hpos (2*m))).2
    simpa [h1] using hsuper (2*m) 1
  have h := near_separable_gate (t (2*m+1)/t (2*m)) (v m) (4*e)
    hR (hv m) (by linarith) (hN m hm) (hgate m)
  linarith

/-- Algebraic certificate replacing the centered-SVD derivative argument.
    It proves the scalar estimate on the entire interval t^2 ≤ 7. -/
theorem centered_cubic_squared (t : ℝ) (ht : 0 ≤ t) (ht2 : t^2 ≤ 7) :
    (1+(3/10)*t^2+(4/Real.sqrt 15)*t^3)^2 ≤ (1+t^2)^3 := by
  let b : ℝ := 4/Real.sqrt 15
  have hb2 : b^2 = 16/15 := by
    dsimp [b]
    rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 15)]
    norm_num
  have hb0 : 0 ≤ b := by dsimp [b]; positivity
  have hb : b ≤ 21/20 := by
    by_contra! h
    have hp := mul_pos (sub_pos.mpr h) (show 0 < b+21/20 by linarith)
    nlinarith only [hb2,hp]
  have htmax : t ≤ 8/3 := by
    by_contra! h
    have hp := mul_pos (sub_pos.mpr h) (show 0 < t+8/3 by linarith)
    nlinarith only [ht2,hp]
  have hbt : 2*b*t ≤ (21/10)*t := by
    have hp := mul_nonneg ht (sub_nonneg.mpr hb)
    nlinarith only [hp]
  have ht3 : t^3 ≤ (8/3)*t^2 := by
    have hp := mul_nonneg (sq_nonneg t) (sub_nonneg.mpr htmax)
    nlinarith only [hp]
  have hbt3 : (3/5)*b*t^3 ≤ (42/25)*t^2 := by
    have hp := mul_nonneg (pow_nonneg ht 3) (sub_nonneg.mpr hb)
    nlinarith only [hp,ht3]
  have ht4 : t^4 ≤ 7*t^2 := by
    have hp := mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht2)
    nlinarith only [hp]
  have hpoly : 0 ≤ (12/5:ℝ)-2*b*t+(291/100)*t^2-(3/5)*b*t^3-t^4/15 := by
    nlinarith only [hbt,hbt3,ht4,sq_nonneg (t-7/5),sq_nonneg t]
  have hnon := mul_nonneg (sq_nonneg t) hpoly
  have hpow := congrArg (fun x : ℝ => x*t^6) hb2
  change b^2*t^6 = (16/15)*t^6 at hpow
  change (1+(3/10)*t^2+b*t^3)^2 ≤ (1+t^2)^3
  nlinarith only [hnon,hpow]

/-- The centered-SVD estimate on the positive unit quadrant. -/
theorem centered_cubic_unit (x y : ℝ) (hx : 0 < x) (hy : 0 ≤ y)
    (hunit : x^2+y^2 = 1) (hy7 : y^2 ≤ 7*x^2) :
    x^3+(3/10)*x*y^2+(4/Real.sqrt 15)*y^3 ≤ 1 := by
  let t : ℝ := y/x
  have ht : 0 ≤ t := div_nonneg hy hx.le
  have ht2 : t^2 ≤ 7 := by
    dsimp [t]
    rw [div_pow]
    exact (div_le_iff₀ (pow_pos hx 2)).2 hy7
  have h := centered_cubic_squared t ht ht2
  have hmul := mul_le_mul_of_nonneg_left h (pow_nonneg hx.le 6)
  have hleft : x^6 * (1+(3/10)*t^2+(4/Real.sqrt 15)*t^3)^2 =
      (x^3+(3/10)*x*y^2+(4/Real.sqrt 15)*y^3)^2 := by
    dsimp [t]
    field_simp [ne_of_gt hx] <;> ring
  have hright : x^6 * (1+t^2)^3 = 1 := by
    calc
      x^6 * (1+t^2)^3 = (x^2+y^2)^3 := by
        dsimp [t]
        field_simp [ne_of_gt hx] <;> ring
      _ = 1 := by rw [hunit]; norm_num
  rw [hleft,hright] at hmul
  by_contra! hn
  have hp := mul_pos (sub_pos.mpr hn)
    (show 0 < (x^3+(3/10)*x*y^2+(4/Real.sqrt 15)*y^3)+1 by linarith)
  nlinarith only [hp,hmul]

/-- The actual scalar bound used in the manuscript, parameterized by Delta. -/
theorem centered_svd_delta_bound (d : ℝ) (hd : 0 ≤ d) (hd7 : d ≤ 7/8) :
    (1-d)*Real.sqrt (1-d)+(3/10)*d*Real.sqrt (1-d)+
      (4/Real.sqrt 15)*d*Real.sqrt d ≤ 1 := by
  let x := Real.sqrt (1-d)
  let y := Real.sqrt d
  have hx : 0 < x := Real.sqrt_pos.2 (by linarith)
  have hy : 0 ≤ y := Real.sqrt_nonneg d
  have hx2 : x^2 = 1-d := Real.sq_sqrt (by linarith)
  have hy2 : y^2 = d := Real.sq_sqrt hd
  have hunit : x^2+y^2 = 1 := by rw [hx2,hy2]; ring
  have hy7 : y^2 ≤ 7*x^2 := by rw [hx2,hy2]; linarith
  have h := centered_cubic_unit x y hx hy hunit hy7
  have hrewrite : x^3+(3/10)*x*y^2+(4/Real.sqrt 15)*y^3 =
      (1-d)*x+(3/10)*d*x+(4/Real.sqrt 15)*d*y := by
    calc
      _ = x^2*x+(3/10)*y^2*x+(4/Real.sqrt 15)*y^2*y := by ring
      _ = _ := by rw [hx2,hy2]
  rw [hrewrite] at h
  exact h

/-- Exact normalization of injective-norm powers to the channel formula,
    once the Choi/isometry bridge has been established. -/
theorem channel_scalar_values (beta : ℝ) (hb : beta^2 = 4/3) (m : ℕ) :
    (beta^m)^2/(2:ℝ)^(2*m) = (1/3:ℝ)^m ∧
    (beta^m)^2/(2:ℝ)^(2*m+1) = (1/3:ℝ)^m/2 := by
  have he : (beta^m)^2/(2:ℝ)^(2*m) = (1/3:ℝ)^m := by
    calc
      _ = beta^(2*m)/(2:ℝ)^(2*m) := by rw [← pow_mul, Nat.mul_comm m 2]
      _ = (beta^2)^m/((2:ℝ)^2)^m := by simp only [pow_mul]
      _ = _ := by rw [← div_pow,hb]; norm_num
  refine ⟨he,?_⟩
  rw [pow_succ (2:ℝ) (2*m), ← div_div, he]

theorem endpoint_rational_certificate :
    (5 : ℚ)^2 * (16/15) > 7 ∧
    (28 : ℚ)^2 * (7/15) < (96/5)^2 ∧
    (31/10 + 96/5 : ℚ)^2 < 512 := by norm_num

/-- Integer Levi-Civita coordinates. -/
def eps (a b c : ℕ) : ℤ :=
  if a = b ∨ a = c ∨ b = c then 0
  else if (a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b) then 1 else -1

def sumN (n : ℕ) (f : ℕ → ℤ) : ℤ :=
  (List.range n).foldl (fun s i => s + f i) 0

set_option maxRecDepth 4096
set_option maxHeartbeats 0

theorem wedge_contraction (a b c d : Fin 3) :
    sumN 3 (fun k => eps a.val b.val k * eps c.val d.val k) =
      (if a = c ∧ b = d then 1 else 0) -
      (if a = d ∧ b = c then 1 else 0) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide

theorem wedge_norm :
    sumN 3 (fun a => sumN 3 (fun b => sumN 3 (fun c => eps a b c ^ 2))) = 6 := by
  decide

/-- Gram weights of the rational Hermitian basis in verify.py. -/
def g (i : ℕ) : ℤ := if i = 7 then 6 else 2

/-- Real and imaginary parts of the eight Hermitian basis matrices. -/
def br : ℕ → ℕ → ℕ → ℤ
  | 0, 0, 1 | 0, 1, 0 | 2, 0, 2 | 2, 2, 0 | 4, 1, 2 | 4, 2, 1 => 1
  | 6, 0, 0 | 7, 0, 0 | 7, 1, 1 => 1
  | 6, 1, 1 => -1
  | 7, 2, 2 => -2
  | _, _, _ => 0

def bi : ℕ → ℕ → ℕ → ℤ
  | 1, 0, 1 | 3, 0, 2 | 5, 1, 2 => 1
  | 1, 1, 0 | 3, 2, 0 | 5, 2, 1 => -1
  | _, _, _ => 0

/-- Coefficients of -i[B_k,B_b] in that basis. -/
def adj : ℕ → ℕ → ℕ → ℤ
  | 0, 1, 6 => 2
  | 0, 2, 5 => 1
  | 0, 3, 4 => (-1)
  | 0, 4, 3 => 1
  | 0, 5, 2 => (-1)
  | 0, 6, 1 => (-2)
  | 1, 0, 6 => (-2)
  | 1, 2, 4 => 1
  | 1, 3, 5 => 1
  | 1, 4, 2 => (-1)
  | 1, 5, 3 => (-1)
  | 1, 6, 0 => 2
  | 2, 0, 5 => (-1)
  | 2, 1, 4 => (-1)
  | 2, 3, 6 => 1
  | 2, 3, 7 => 3
  | 2, 4, 1 => 1
  | 2, 5, 0 => 1
  | 2, 6, 3 => (-1)
  | 2, 7, 3 => (-1)
  | 3, 0, 4 => 1
  | 3, 1, 5 => (-1)
  | 3, 2, 6 => (-1)
  | 3, 2, 7 => (-3)
  | 3, 4, 0 => (-1)
  | 3, 5, 1 => 1
  | 3, 6, 2 => 1
  | 3, 7, 2 => 1
  | 4, 0, 3 => (-1)
  | 4, 1, 2 => 1
  | 4, 2, 1 => (-1)
  | 4, 3, 0 => 1
  | 4, 5, 6 => (-1)
  | 4, 5, 7 => 3
  | 4, 6, 5 => 1
  | 4, 7, 5 => (-1)
  | 5, 0, 2 => 1
  | 5, 1, 3 => 1
  | 5, 2, 0 => (-1)
  | 5, 3, 1 => (-1)
  | 5, 4, 6 => 1
  | 5, 4, 7 => (-3)
  | 5, 6, 4 => (-1)
  | 5, 7, 4 => 1
  | 6, 0, 1 => 2
  | 6, 1, 0 => (-2)
  | 6, 2, 3 => 1
  | 6, 3, 2 => (-1)
  | 6, 4, 5 => (-1)
  | 6, 5, 4 => 1
  | 7, 2, 3 => 3
  | 7, 3, 2 => (-3)
  | 7, 4, 5 => 3
  | 7, 5, 4 => (-3)
  | _, _, _ => 0

def commRe (k b i j : ℕ) : ℤ :=
  sumN 3 (fun l => br k i l * bi b l j + bi k i l * br b l j -
    br b i l * bi k l j - bi b i l * br k l j)

def commIm (k b i j : ℕ) : ℤ :=
  sumN 3 (fun l => -(br k i l * br b l j - bi k i l * bi b l j -
    br b i l * br k l j + bi b i l * bi k l j))

theorem commutator_coordinates (k b : Fin 8) :
    ∀ i j : Fin 3,
      commRe k.val b.val i.val j.val =
        sumN 8 (fun a => adj k.val a b.val * br a i.val j.val) ∧
      commIm k.val b.val i.val j.val =
        sumN 8 (fun a => adj k.val a b.val * bi a i.val j.val) := by
  fin_cases k <;> fin_cases b <;> decide

theorem basis_gram (a b : Fin 8) :
    sumN 3 (fun i => sumN 3 (fun j =>
      br a.val i j * br b.val j i - bi a.val i j * bi b.val j i)) =
      (if a = b then g a.val else 0) := by
  fin_cases a <;> fin_cases b <;> decide

/-- Twice the single-adjoint Casimir sum (the eighth weight is 6). -/
def single (a b : ℕ) : ℤ :=
  sumN 7 (fun k => sumN 8 (fun l => adj k a l * adj k l b)) +
  sumN 8 (fun l => adj 7 a l * (adj 7 l b / 3))

theorem single_casimir (a b : Fin 8) :
    single a.val b.val = (if a = b then -12 else 0) := by
  fin_cases a <;> fin_cases b <;> decide

def symPair : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | 1 => (1, 1)
  | 2 => (2, 2)
  | 3 => (3, 3)
  | 4 => (4, 4)
  | 5 => (5, 5)
  | 6 => (6, 6)
  | 7 => (7, 7)
  | 8 => (0, 1)
  | 9 => (0, 2)
  | 10 => (0, 3)
  | 11 => (0, 4)
  | 12 => (0, 5)
  | 13 => (0, 6)
  | 14 => (0, 7)
  | 15 => (1, 2)
  | 16 => (1, 3)
  | 17 => (1, 4)
  | 18 => (1, 5)
  | 19 => (1, 6)
  | 20 => (1, 7)
  | 21 => (2, 3)
  | 22 => (2, 4)
  | 23 => (2, 5)
  | 24 => (2, 6)
  | 25 => (2, 7)
  | 26 => (3, 4)
  | 27 => (3, 5)
  | 28 => (3, 6)
  | 29 => (3, 7)
  | 30 => (4, 5)
  | 31 => (4, 6)
  | 32 => (4, 7)
  | 33 => (5, 6)
  | 34 => (5, 7)
  | 35 => (6, 7)
  | _ => (0, 0)

def k8Entry (a b c d : ℕ) : ℤ :=
  sumN 7 (fun k => adj k a c * adj k b d) +
  adj 7 a c * (adj 7 b d / 3)

def symK8 (i j : ℕ) : ℤ :=
  let (a,b) := symPair i
  let (c,d) := symPair j
  k8Entry a b c d + if c = d then 0 else k8Entry a b d c

/-- Sparse integer matrix 8K on the symmetric square. -/
def K8 : ℕ → ℕ → ℤ
  | 0, 1 => 4
  | 0, 2 => 1
  | 0, 3 => 1
  | 0, 4 => 1
  | 0, 5 => 1
  | 0, 6 => 4
  | 1, 0 => 4
  | 1, 2 => 1
  | 1, 3 => 1
  | 1, 4 => 1
  | 1, 5 => 1
  | 1, 6 => 4
  | 2, 0 => 1
  | 2, 1 => 1
  | 2, 3 => 4
  | 2, 4 => 1
  | 2, 5 => 1
  | 2, 6 => 1
  | 2, 7 => 9
  | 2, 35 => 6
  | 3, 0 => 1
  | 3, 1 => 1
  | 3, 2 => 4
  | 3, 4 => 1
  | 3, 5 => 1
  | 3, 6 => 1
  | 3, 7 => 9
  | 3, 35 => 6
  | 4, 0 => 1
  | 4, 1 => 1
  | 4, 2 => 1
  | 4, 3 => 1
  | 4, 5 => 4
  | 4, 6 => 1
  | 4, 7 => 9
  | 4, 35 => (-6)
  | 5, 0 => 1
  | 5, 1 => 1
  | 5, 2 => 1
  | 5, 3 => 1
  | 5, 4 => 4
  | 5, 6 => 1
  | 5, 7 => 9
  | 5, 35 => (-6)
  | 6, 0 => 4
  | 6, 1 => 4
  | 6, 2 => 1
  | 6, 3 => 1
  | 6, 4 => 1
  | 6, 5 => 1
  | 7, 2 => 1
  | 7, 3 => 1
  | 7, 4 => 1
  | 7, 5 => 1
  | 8, 8 => (-4)
  | 9, 9 => (-1)
  | 9, 16 => 3
  | 9, 31 => (-3)
  | 9, 32 => (-3)
  | 10, 10 => (-1)
  | 10, 15 => (-3)
  | 10, 33 => (-3)
  | 10, 34 => (-3)
  | 11, 11 => (-1)
  | 11, 18 => (-3)
  | 11, 24 => 3
  | 11, 25 => (-3)
  | 12, 12 => (-1)
  | 12, 17 => 3
  | 12, 28 => 3
  | 12, 29 => (-3)
  | 13, 13 => (-4)
  | 14, 22 => 2
  | 14, 27 => 2
  | 15, 10 => (-3)
  | 15, 15 => (-1)
  | 15, 33 => 3
  | 15, 34 => 3
  | 16, 9 => 3
  | 16, 16 => (-1)
  | 16, 31 => (-3)
  | 16, 32 => (-3)
  | 17, 12 => 3
  | 17, 17 => (-1)
  | 17, 28 => 3
  | 17, 29 => (-3)
  | 18, 11 => (-3)
  | 18, 18 => (-1)
  | 18, 24 => (-3)
  | 18, 25 => 3
  | 19, 19 => (-4)
  | 20, 23 => (-2)
  | 20, 26 => 2
  | 21, 21 => (-4)
  | 22, 14 => 6
  | 22, 22 => (-1)
  | 22, 27 => 3
  | 23, 20 => (-6)
  | 23, 23 => (-1)
  | 23, 26 => (-3)
  | 24, 11 => 3
  | 24, 18 => (-3)
  | 24, 24 => (-1)
  | 24, 25 => (-3)
  | 25, 11 => (-1)
  | 25, 18 => 1
  | 25, 24 => (-1)
  | 25, 25 => (-3)
  | 26, 20 => 6
  | 26, 23 => (-3)
  | 26, 26 => (-1)
  | 27, 14 => 6
  | 27, 22 => 3
  | 27, 27 => (-1)
  | 28, 12 => 3
  | 28, 17 => 3
  | 28, 28 => (-1)
  | 28, 29 => (-3)
  | 29, 12 => (-1)
  | 29, 17 => (-1)
  | 29, 28 => (-1)
  | 29, 29 => (-3)
  | 30, 30 => (-4)
  | 31, 9 => (-3)
  | 31, 16 => (-3)
  | 31, 31 => (-1)
  | 31, 32 => 3
  | 32, 9 => (-1)
  | 32, 16 => (-1)
  | 32, 31 => 1
  | 32, 32 => (-3)
  | 33, 10 => (-3)
  | 33, 15 => 3
  | 33, 33 => (-1)
  | 33, 34 => 3
  | 34, 10 => (-1)
  | 34, 15 => 1
  | 34, 33 => 1
  | 34, 34 => (-3)
  | 35, 2 => 1
  | 35, 3 => 1
  | 35, 4 => (-1)
  | 35, 5 => (-1)
  | _, _ => 0

theorem symmetric_square_coordinates (i : Fin 36) :
    ∀ j : Fin 36, K8 i.val j.val = symK8 i.val j.val := by
  fin_cases i <;> decide

def diag (i j : ℕ) : ℤ := if i = j then 1 else 0

def gram36 (i : ℕ) : ℤ :=
  let (a,b) := symPair i
  g a * g b * (if a = b then 1 else 2)

def proj96 (i j : ℕ) : ℤ :=
  if i < 8 ∧ j < 8 then 12 * g j / g i else 0

def omega6 (i : ℕ) : ℤ := if i < 8 then 6 / g i else 0

theorem weighted_self_adjoint (i : Fin 36) :
    ∀ j : Fin 36, gram36 i.val * K8 i.val j.val =
      K8 j.val i.val * gram36 j.val := by
  fin_cases i <;> decide

theorem scalar_eigenvector (i : Fin 36) :
    sumN 36 (fun j => K8 i.val j * omega6 j) = 12 * omega6 i.val := by
  fin_cases i <;> decide

/-- (8K-6I)(8K+4I)=96P: scaled polynomial spectral certificate. -/
theorem casimir_polynomial (i : Fin 36) :
    ∀ j : Fin 36,
      sumN 36 (fun l => (K8 i.val l - 6 * diag i.val l) *
        (K8 l j.val + 4 * diag l j.val)) = proj96 i.val j.val := by
  fin_cases i <;> decide

theorem casimir_trace : sumN 36 (fun i => K8 i i) = -48 := by decide


open scoped BigOperators

/-- Connect the executable integer sums to mathematical finite sums. -/
theorem sumN_eq_sum_fin (n : ℕ) (f : ℕ → ℤ) :
    sumN n f = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp [sumN]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    change (List.range (n+1)).foldl (fun s i => s+f i) 0 = _
    rw [List.range_succ, List.foldl_append]
    change sumN n f + f n = _
    rw [ih]

def diffK (i j : ℕ) : ℤ := K8 i j - 6*diag i j

def metricWeight (i : ℕ) : ℤ := if i < 8 then g i else 0

theorem gram36_positive (i : Fin 36) : 0 < gram36 i.val := by
  fin_cases i <;> decide

/-- Direct weighted Gram certificate:
    (8K-6I)^T D (8K-6I) = 10 D(6I-8K)+12 vv^T,
    where v is the weighted metric coordinate vector. -/
theorem gram_square_certificate (i : Fin 36) :
    ∀ j : Fin 36,
      sumN 36 (fun l => gram36 l * diffK l i.val * diffK l j.val) =
        10*gram36 i.val*(6*diag i.val j.val-K8 i.val j.val) +
        12*metricWeight i.val*metricWeight j.val := by
  fin_cases i <;> decide

theorem gram_square_real (i j : Fin 36) :
    (∑ l : Fin 36, (gram36 l.val:ℝ)*(diffK l.val i.val:ℝ)*
      (diffK l.val j.val:ℝ)) =
      10*(gram36 i.val:ℝ)*(6*(diag i.val j.val:ℝ)-(K8 i.val j.val:ℝ)) +
      12*(metricWeight i.val:ℝ)*(metricWeight j.val:ℝ) := by
  have h := gram_square_certificate i j
  rw [sumN_eq_sum_fin] at h
  have hc := congrArg (fun z : ℤ => (z:ℝ)) h
  push_cast at hc
  exact hc

/-- Actual real quadratic-form bound on the 36-dimensional symmetric square,
    orthogonal to the metric vector. This is the scaled Casimir bound
    K ≤ 3/4 on that subspace, not merely a check of its characteristic roots. -/
theorem casimir_quadratic_bound (w : Fin 36 → ℝ)
    (horth : ∑ i : Fin 36, (metricWeight i.val:ℝ)*w i = 0) :
    (∑ i : Fin 36, ∑ j : Fin 36,
      (gram36 i.val:ℝ)*w i*(K8 i.val j.val:ℝ)*w j)
      ≤ 6*∑ i : Fin 36, (gram36 i.val:ℝ)*(w i)^2 := by
  have hnon : 0 ≤ ∑ l : Fin 36, (gram36 l.val:ℝ)*
      (∑ i : Fin 36, (diffK l.val i.val:ℝ)*w i)^2 := by
    apply Finset.sum_nonneg
    intro l _
    have hd : 0 ≤ (gram36 l.val:ℝ) := by
      exact_mod_cast (le_of_lt (gram36_positive l))
    exact mul_nonneg hd (sq_nonneg _)
  have hdiag :
      (∑ i : Fin 36, ∑ j : Fin 36,
        (gram36 i.val:ℝ)*(diag i.val j.val:ℝ)*w i*w j) =
      ∑ i : Fin 36, (gram36 i.val:ℝ)*(w i)^2 := by
    apply Finset.sum_congr rfl
    intro i _
    have hterm (j : Fin 36) :
        (gram36 i.val:ℝ)*(diag i.val j.val:ℝ)*w i*w j =
          if i=j then (gram36 i.val:ℝ)*(w i)^2 else 0 := by
      by_cases h : i=j
      · subst j
        simp [diag,pow_two] <;> ring
      · have hv : i.val ≠ j.val := fun hh => h (Fin.ext hh)
        simp [diag,hv,h]
    simp_rw [hterm]
    simp
  have hmetric :
      (∑ i : Fin 36, ∑ j : Fin 36,
        (metricWeight i.val:ℝ)*(metricWeight j.val:ℝ)*w i*w j) =
      (∑ i : Fin 36, (metricWeight i.val:ℝ)*w i)^2 := by
    rw [pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hsq :
      (∑ l : Fin 36, (gram36 l.val:ℝ)*
        (∑ i : Fin 36, (diffK l.val i.val:ℝ)*w i)^2) =
      ∑ i : Fin 36, ∑ j : Fin 36,
        (10*(gram36 i.val:ℝ)*(6*(diag i.val j.val:ℝ)-(K8 i.val j.val:ℝ)) +
        12*(metricWeight i.val:ℝ)*(metricWeight j.val:ℝ))*w i*w j := by
    calc
      _ = ∑ l : Fin 36, ∑ i : Fin 36, ∑ j : Fin 36,
          (gram36 l.val:ℝ)*(diffK l.val i.val:ℝ)*
          (diffK l.val j.val:ℝ)*w i*w j := by
        apply Finset.sum_congr rfl
        intro l _
        simp only [pow_two, Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = ∑ i : Fin 36, ∑ j : Fin 36, ∑ l : Fin 36,
          (gram36 l.val:ℝ)*(diffK l.val i.val:ℝ)*
          (diffK l.val j.val:ℝ)*w i*w j := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
      _ = ∑ i : Fin 36, ∑ j : Fin 36,
          (∑ l : Fin 36, (gram36 l.val:ℝ)*(diffK l.val i.val:ℝ)*
            (diffK l.val j.val:ℝ))*w i*w j := by
        simp only [Finset.sum_mul]
      _ = _ := by simp_rw [gram_square_real]
  have hlin :
      (∑ i : Fin 36, ∑ j : Fin 36,
        (10*(gram36 i.val:ℝ)*(6*(diag i.val j.val:ℝ)-(K8 i.val j.val:ℝ)) +
          12*(metricWeight i.val:ℝ)*(metricWeight j.val:ℝ))*w i*w j) =
      60*(∑ i : Fin 36, ∑ j : Fin 36,
        (gram36 i.val:ℝ)*(diag i.val j.val:ℝ)*w i*w j) -
      10*(∑ i : Fin 36, ∑ j : Fin 36,
        (gram36 i.val:ℝ)*w i*(K8 i.val j.val:ℝ)*w j) +
      12*(∑ i : Fin 36, ∑ j : Fin 36,
        (metricWeight i.val:ℝ)*(metricWeight j.val:ℝ)*w i*w j) := by
    calc
      _ = ∑ i : Fin 36, ∑ j : Fin 36,
          (60*((gram36 i.val:ℝ)*(diag i.val j.val:ℝ)*w i*w j) -
          10*((gram36 i.val:ℝ)*w i*(K8 i.val j.val:ℝ)*w j) +
          12*((metricWeight i.val:ℝ)*(metricWeight j.val:ℝ)*w i*w j)) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hsq,hlin,hdiag,hmetric,horth] at hnon
  linarith only [hnon]


/-- Universal polarized quartic trace identity in dimension three.
    The matrices are arbitrary traceless complex matrices, not just the
    fixed rational Hermitian basis. -/
theorem polarized_quartic_trace (X Y : Matrix (Fin 3) (Fin 3) ℂ)
    (hX : Matrix.trace X = 0) (hY : Matrix.trace Y = 0) :
    4*Matrix.trace ((X*X)*(Y*Y)) + 2*Matrix.trace ((X*Y)*(X*Y)) =
      Matrix.trace (X*X)*Matrix.trace (Y*Y) + 2*(Matrix.trace (X*Y))^2 := by
  have hx : X 2 2 = -X 0 0-X 1 1 := by
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three] at hX
    linear_combination hX
  have hy : Y 2 2 = -Y 0 0-Y 1 1 := by
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three] at hY
    linear_combination hY
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three, hx, hy]
  ring

/-- Scalar relation yielding 3D_ij+F_ij=1/2 in an orthonormal
    traceless Hermitian basis, including the coincident-index case. -/
theorem df_pair_from_polarized (p q r : ℝ)
    (h : 4*p+2*q = 1+2*r^2) :
    3*((p+q)/2-r^2/3)+(p-q)/2 = 1/2 := by
  nlinarith only [h]


open MeasureTheory

/-- The integrated calibrated moment inequality on a genuine probability
    measure. In the intended complex calibration, q is the real part of
    the orthogonal remainder; discarding the imaginary square suffices. -/
theorem calibrated_gate_integral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y q : Ω → ℝ) (R v : ℝ)
    (hY : Integrable Y μ) (hY2 : Integrable (fun x => Y x^2) μ)
    (hY3 : Integrable (fun x => Y x^3) μ)
    (hq : Integrable q μ) (hq2 : Integrable (fun x => q x^2) μ)
    (hYq : Integrable (fun x => Y x*q x) μ)
    (hm : (∫ x, Y x ∂μ) = 0) (hv : (∫ x, Y x^2 ∂μ) = v)
    (hqm : (∫ x, q x ∂μ) = 0) (hYqm : (∫ x, Y x*q x ∂μ) = 0)
    (hthird : (∫ x, Y x^3 ∂μ) ≤ 2*v*Real.sqrt v)
    (hpoint : ∀ᵐ x ∂μ, (R*(1+2*Y x)+q x)^2 ≤ (1+Y x)^3) :
    R^2*(1+4*v) ≤ 1+3*v+2*v*Real.sqrt v := by
  let f0 : Ω → ℝ := fun _ => R^2
  let f1 : Ω → ℝ := fun x => (4*R^2)*Y x
  let f2 : Ω → ℝ := fun x => (4*R^2)*Y x^2
  let f3 : Ω → ℝ := fun x => (2*R)*q x
  let f4 : Ω → ℝ := fun x => (4*R)*(Y x*q x)
  let f5 : Ω → ℝ := fun x => q x^2
  have hf0 : Integrable f0 μ := integrable_const _
  have hf1 : Integrable f1 μ := hY.const_mul _
  have hf2 : Integrable f2 μ := hY2.const_mul _
  have hf3 : Integrable f3 μ := hq.const_mul _
  have hf4 : Integrable f4 μ := hYq.const_mul _
  have hf5 : Integrable f5 μ := hq2
  have hpoly : (fun x => (R*(1+2*Y x)+q x)^2) =
      f0+f1+f2+f3+f4+f5 := by
    funext x
    simp only [Pi.add_apply,f0,f1,f2,f3,f4,f5]
    ring
  have hlInt : Integrable (fun x => (R*(1+2*Y x)+q x)^2) μ := by
    rw [hpoly]
    exact ((((hf0.add hf1).add hf2).add hf3).add hf4).add hf5
  have hl : (∫ x, (R*(1+2*Y x)+q x)^2 ∂μ) =
      R^2*(1+4*v)+(∫ x, q x^2 ∂μ) := by
    rw [hpoly, integral_add' ((((hf0.add hf1).add hf2).add hf3).add hf4) hf5,
      integral_add' (((hf0.add hf1).add hf2).add hf3) hf4,
      integral_add' ((hf0.add hf1).add hf2) hf3,
      integral_add' (hf0.add hf1) hf2, integral_add' hf0 hf1]
    simp [f0,f1,f2,f3,f4,f5,integral_const_mul,hm,hv,hqm,hYqm] <;> ring
  let u0 : Ω → ℝ := fun _ => 1
  let u1 : Ω → ℝ := fun x => 3*Y x
  let u2 : Ω → ℝ := fun x => 3*Y x^2
  let u3 : Ω → ℝ := fun x => Y x^3
  have hu0 : Integrable u0 μ := integrable_const _
  have hu1 : Integrable u1 μ := hY.const_mul _
  have hu2 : Integrable u2 μ := hY2.const_mul _
  have hu3 : Integrable u3 μ := hY3
  have hcube : (fun x => (1+Y x)^3) = u0+u1+u2+u3 := by
    funext x
    simp only [Pi.add_apply,u0,u1,u2,u3]
    ring
  have huInt : Integrable (fun x => (1+Y x)^3) μ := by
    rw [hcube]
    exact ((hu0.add hu1).add hu2).add hu3
  have hu : (∫ x, (1+Y x)^3 ∂μ) = 1+3*v+(∫ x, Y x^3 ∂μ) := by
    rw [hcube, integral_add' ((hu0.add hu1).add hu2) hu3,
      integral_add' (hu0.add hu1) hu2, integral_add' hu0 hu1]
    simp [u0,u1,u2,u3,integral_const_mul,hm,hv]
  have hmono := integral_mono_ae hlInt huInt hpoint
  rw [hl,hu] at hmono
  have hqnon : 0 ≤ ∫ x, q x^2 ∂μ := integral_nonneg (fun x => sq_nonneg _)
  linarith only [hmono,hqnon,hthird]


/-- Uniform neighborhood approximation for a decreasing closed extension
    hierarchy on a compact set. In the quantum application, K is the state
    space, E_n is the n-extendible set, and the intersection-to-separability
    inclusion is the quantum de Finetti input, which is not assumed proven here. -/
theorem extension_hierarchy_uniform
    {X : Type*} [TopologicalSpace X] (K U : Set X)
    (hK : IsCompact K) (hU : IsOpen U)
    (E : ℕ → Set X) (hclosed : ∀ n, IsClosed (E n))
    (hanti : Antitone E)
    (hlim : K ∩ (⋂ n, E n) ⊆ U) :
    ∃ N : ℕ, ∀ n ≥ N, K ∩ E n ⊆ U := by
  have hdis : Disjoint (K \ U) (⋂ n, E n) := by
    apply Set.disjoint_left.mpr
    intro x hx hE
    exact hx.2 (hlim ⟨hx.1,hE⟩)
  have hdir : Directed (· ⊇ ·) E := by
    intro i j
    exact ⟨max i j, hanti (le_max_left i j), hanti (le_max_right i j)⟩
  obtain ⟨N,hN⟩ := (hK.diff hU).elim_directed_family_closed E hclosed hdis hdir
  refine ⟨N, ?_⟩
  intro n hn x hx
  by_contra hxU
  exact Set.disjoint_left.mp hN ⟨hx.1,hxU⟩ (hanti hn hx.2)


/-- Integer coefficients of the regrouped n-copy determinant tensor. -/
def eTensor {n : ℕ} (a b c : Fin n → Fin 3) : ℤ :=
  ∏ i : Fin n, eps (a i).val (b i).val (c i).val

/-- Twice the unnormalized one-copy antisymmetric projector kernel. -/
def oneCopyKernel (a b c d : Fin 3) : ℤ :=
  (if a = c ∧ b = d then 1 else 0) -
  (if a = d ∧ b = c then 1 else 0)

/-- All-copy contraction of the third tensor party; arbitrary copy count
    and arbitrary tensor-product basis indices. -/
theorem tensor_wedge_contraction (n : ℕ) (a b c d : Fin n → Fin 3) :
    (∑ z : Fin n → Fin 3, eTensor a b z * eTensor c d z) =
    ∏ i : Fin n, oneCopyKernel (a i) (b i) (c i) (d i) := by
  calc
    _ = ∑ z : Fin n → Fin 3, ∏ i : Fin n,
        eps (a i).val (b i).val (z i).val *
        eps (c i).val (d i).val (z i).val := by
      apply Finset.sum_congr rfl
      intro z _
      simp only [eTensor,Finset.prod_mul_distrib]
    _ = ∏ i : Fin n, ∑ k : Fin 3,
        eps (a i).val (b i).val k.val *
        eps (c i).val (d i).val k.val := by
      rw [Fintype.prod_sum]
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      have h := wedge_contraction (a i) (b i) (c i) (d i)
      rw [sumN_eq_sum_fin] at h
      exact h

/-- Exact all-copy Choi kernel identity after the 2^n normalization.
    The remaining channel bridge is the optimization over complex unit vectors. -/
theorem tensor_choi_kernel (n : ℕ) (a b c d : Fin n → Fin 3) :
    (∑ z : Fin n → Fin 3, (eTensor a b z:ℝ)*(eTensor c d z:ℝ))/(2:ℝ)^n =
      ∏ i : Fin n, (oneCopyKernel (a i) (b i) (c i) (d i):ℝ)/2 := by
  have h := congrArg (fun x : ℤ => (x:ℝ)) (tensor_wedge_contraction n a b c d)
  push_cast at h
  rw [h]
  simp [Finset.prod_div_distrib]


open scoped Matrix

abbrev QWord (n : ℕ) := Fin n → Fin 3

/-- The determinant tensor as a genuine complex matrix from its third
    party into the product of its first two parties. -/
def tensorMap (n : ℕ) : Matrix (QWord n × QWord n) (QWord n) ℂ :=
  fun i z => (eTensor i.1 i.2 z:ℂ)

def tensorGramKernel (n : ℕ) : Matrix (QWord n × QWord n) (QWord n × QWord n) ℂ :=
  fun i j => ∏ l : Fin n, (oneCopyKernel (i.1 l) (i.2 l) (j.1 l) (j.2 l):ℂ)

/-- All-copy Gram equality for the complex determinant tensor matrix. -/
theorem tensorMap_gram (n : ℕ) :
    tensorMap n * (tensorMap n)ᴴ = tensorGramKernel n := by
  ext i j
  change (∑ z : QWord n, (eTensor i.1 i.2 z:ℂ) *
    star (eTensor j.1 j.2 z:ℂ)) =
    ∏ l : Fin n, (oneCopyKernel (i.1 l) (i.2 l) (j.1 l) (j.2 l):ℂ)
  have h := congrArg (fun x : ℤ => (x:ℂ))
    (tensor_wedge_contraction n i.1 i.2 j.1 j.2)
  push_cast at h
  simpa only [star_intCast] using h

/-- Actual complex quadratic-form identity for every vector, in particular
    for a product tester. No optimality or unit-vector assertion is assumed. -/
theorem tensor_gram_expectation (n : ℕ) (v : QWord n × QWord n → ℂ) :
    star v ⬝ᵥ (tensorGramKernel n *ᵥ v) =
      star ((tensorMap n)ᴴ *ᵥ v) ⬝ᵥ ((tensorMap n)ᴴ *ᵥ v) := by
  calc
    _ = (star v ᵥ* tensorMap n) ⬝ᵥ ((tensorMap n)ᴴ *ᵥ v) := by
      rw [← tensorMap_gram, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    _ = _ := by rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]


/-- Contraction over the first two indices of one Levi-Civita tensor. -/
theorem wedge_isometry_coeff (c d : Fin 3) :
    sumN 3 (fun a => sumN 3 (fun b => eps a b c.val * eps a b d.val)) =
      if c=d then 2 else 0 := by
  fin_cases c <;> fin_cases d <;> decide

/-- The analogous column orthogonality holds for every tensor power. -/
theorem tensor_isometry_coeff (n : ℕ) (c d : QWord n) :
    (∑ a : QWord n, ∑ b : QWord n, eTensor a b c * eTensor a b d) =
      if c=d then (2:ℤ)^n else 0 := by
  calc
    _ = ∑ a : QWord n, ∑ b : QWord n, ∏ i : Fin n,
        eps (a i).val (b i).val (c i).val *
        eps (a i).val (b i).val (d i).val := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      simp only [eTensor,Finset.prod_mul_distrib]
    _ = ∑ a : QWord n, ∏ i : Fin n, ∑ b : Fin 3,
        eps (a i).val b.val (c i).val *
        eps (a i).val b.val (d i).val := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Fintype.prod_sum]
    _ = ∏ i : Fin n, ∑ a : Fin 3, ∑ b : Fin 3,
        eps a.val b.val (c i).val * eps a.val b.val (d i).val := by
      rw [Fintype.prod_sum]
    _ = ∏ i : Fin n, if c i = d i then 2 else 0 := by
      apply Finset.prod_congr rfl
      intro i _
      have h := wedge_isometry_coeff (c i) (d i)
      simp_rw [sumN_eq_sum_fin] at h
      exact h
    _ = _ := by
      by_cases h : c=d
      · subst d
        simp
      · have h' : ∃ i : Fin n, c i ≠ d i := by
          by_contra! hn
          exact h (funext hn)
        obtain ⟨i,hi⟩ := h'
        rw [if_neg h]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem tensorMap_adjoint_gram (n : ℕ) :
    (tensorMap n)ᴴ * tensorMap n =
      (2:ℂ)^n • (1 : Matrix (QWord n) (QWord n) ℂ) := by
  ext i j
  change (∑ p : QWord n × QWord n,
    star (eTensor p.1 p.2 i:ℂ)*(eTensor p.1 p.2 j:ℂ)) = _
  rw [Fintype.sum_prod_type]
  simp only [star_intCast]
  have h := congrArg (fun x : ℤ => (x:ℂ)) (tensor_isometry_coeff n i j)
  push_cast at h
  by_cases hh : i=j
  · subst j
    simpa [Matrix.smul_apply,Matrix.one_apply] using h
  · simpa [hh,Matrix.smul_apply,Matrix.one_apply] using h


open scoped InnerProductSpace

section NormBridge

variable {ι : Type*} [Fintype ι]

noncomputable def vecSq (x : ι → ℂ) : ℝ := ∑ i, Complex.normSq (x i)

theorem vecSq_l2 (x : ι → ℂ) :
    vecSq x = ‖(WithLp.toLp 2 x : EuclideanSpace ℂ ι)‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [vecSq,PiLp.toLp_apply,Complex.sq_norm]

theorem inner_ofLp_dot (X Y : EuclideanSpace ℂ ι) :
    inner ℂ X Y = star (WithLp.ofLp X) ⬝ᵥ WithLp.ofLp Y := by
  simp [PiLp.inner_apply,RCLike.inner_apply',dotProduct,Pi.star_apply,Complex.star_def]

theorem vecSq_dot (x : ι → ℂ) :
    (star x ⬝ᵥ x).re = vecSq x := by
  have h := inner_self_eq_norm_sq (𝕜 := ℂ) (WithLp.toLp 2 x : EuclideanSpace ℂ ι)
  rw [← vecSq_l2] at h
  simpa only [inner_ofLp_dot] using h

theorem vecSq_nonneg (x : ι → ℂ) : 0 ≤ vecSq x := by
  rw [vecSq_l2]
  positivity

theorem vecSq_star (x : ι → ℂ) : vecSq (star x) = vecSq x := by
  simp only [vecSq,Pi.star_apply,Complex.star_def,Complex.normSq_conj]

theorem vecSq_unit_compact : IsCompact {x : ι → ℂ | vecSq x=1} := by
  have hcont : Continuous (vecSq : (ι → ℂ) → ℝ) := by
    unfold vecSq
    fun_prop
  apply (isCompact_closedBall (0 : ι → ℂ) 1).of_isClosed_subset
    (isClosed_eq hcont continuous_const)
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).mpr
  intro i
  have h := Finset.single_le_sum (f := fun j => Complex.normSq (x j))
    (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
  change Complex.normSq (x i) ≤ vecSq x at h
  change vecSq x = 1 at hx
  rw [hx,← Complex.sq_norm] at h
  nlinarith only [h,norm_nonneg (x i)]

theorem vecSq_basis [DecidableEq ι] (i : ι) :
    vecSq (fun j => if j=i then (1:ℂ) else 0) = 1 := by
  simp [vecSq,apply_ite,Complex.normSq_one,Complex.normSq_zero]

/-- The squared modulus of the linear functional attains exactly its
    Hilbert-space norm on the unit sphere, including the zero vector. -/
theorem linear_functional_max [Nonempty ι] (w : ι → ℂ) :
    IsGreatest {r : ℝ | ∃ z : ι → ℂ, vecSq z=1 ∧
      r = ‖star w ⬝ᵥ z‖^2} (vecSq w) := by
  classical
  let W : EuclideanSpace ℂ ι := WithLp.toLp 2 w
  have hw : vecSq w = ‖W‖^2 := vecSq_l2 w
  constructor
  · by_cases h : W = 0
    · let i : ι := Classical.choice inferInstance
      refine ⟨fun j => if j=i then 1 else 0, vecSq_basis i, ?_⟩
      have hz : w=0 := by
        have hh := congrArg (WithLp.ofLp : EuclideanSpace ℂ ι → (ι → ℂ)) h
        exact hh
      simp [hz,vecSq,dotProduct]
    · let Z : EuclideanSpace ℂ ι := ((‖W‖:ℂ)⁻¹) • W
      have hnorm : ‖W‖ ≠ 0 := norm_ne_zero_iff.mpr h
      have hz : ‖Z‖ = 1 := by
        dsimp [Z]
        rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg W)]
        exact inv_mul_cancel₀ hnorm
      refine ⟨WithLp.ofLp Z, ?_, ?_⟩
      · rw [vecSq_l2]
        change ‖Z‖^2=1
        simp [hz]
      · change vecSq w = ‖star (WithLp.ofLp W) ⬝ᵥ WithLp.ofLp Z‖^2
        rw [← inner_ofLp_dot]
        rw [hw]
        have hi : inner ℂ W Z = (‖W‖:ℂ) := by
          dsimp [Z]
          rw [inner_smul_right,inner_self_eq_norm_sq_to_K]
          have hh : (‖W‖:ℂ) ≠ 0 := by exact_mod_cast hnorm
          field_simp
        rw [hi,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg W)]
  · rintro r ⟨z,hz,rfl⟩
    let Z : EuclideanSpace ℂ ι := WithLp.toLp 2 z
    have hZ : ‖Z‖^2=1 := (vecSq_l2 z).symm.trans hz
    have hZ1 : ‖Z‖=1 := by nlinarith [norm_nonneg Z]
    have hb := norm_inner_le_norm (𝕜 := ℂ) W Z
    rw [hZ1,mul_one] at hb
    change ‖star (WithLp.ofLp W) ⬝ᵥ WithLp.ofLp Z‖^2 ≤ vecSq w
    rw [← inner_ofLp_dot]
    rw [hw]
    exact pow_le_pow_left₀ (norm_nonneg _) hb 2

end NormBridge

noncomputable def qProduct (n : ℕ) (x y : QWord n → ℂ) : QWord n × QWord n → ℂ :=
  fun p => x p.1 * y p.2

/-- The conjugate-linear tester convention is equivalent to the trilinear
    determinant convention by conjugating the first two vectors. -/
noncomputable def determinantTester (n : ℕ) (x y z : QWord n → ℂ) : ℂ :=
  star ((tensorMap n)ᴴ *ᵥ qProduct n x y) ⬝ᵥ z

noncomputable def determinantValuesSq (n : ℕ) : Set ℝ :=
  {r | ∃ x y z : QWord n → ℂ, vecSq x=1 ∧ vecSq y=1 ∧ vecSq z=1 ∧
    r = ‖determinantTester n x y z‖^2}

noncomputable def gramValues (n : ℕ) : Set ℝ :=
  {r | ∃ x y : QWord n → ℂ, vecSq x=1 ∧ vecSq y=1 ∧
    r = (star (qProduct n x y) ⬝ᵥ (tensorGramKernel n *ᵥ qProduct n x y)).re}

/-- Every product-tester expectation is attained by a third unit vector. -/
theorem gramValues_subset_determinant (n : ℕ) :
    gramValues n ⊆ determinantValuesSq n := by
  rintro r ⟨x,y,hx,hy,rfl⟩
  let w := (tensorMap n)ᴴ *ᵥ qProduct n x y
  have h := (linear_functional_max w).1
  obtain ⟨z,hz,he⟩ := h
  refine ⟨x,y,z,hx,hy,hz,?_⟩
  rw [tensor_gram_expectation,vecSq_dot]
  exact he

/-- Every triple product tester is bounded by the corresponding Gram
    expectation, with no restriction on correlations within a party. -/
theorem determinant_le_gram (n : ℕ) :
    ∀ r ∈ determinantValuesSq n, ∃ s ∈ gramValues n, r ≤ s := by
  rintro r ⟨x,y,z,hx,hy,hz,rfl⟩
  refine ⟨_,⟨x,y,hx,hy,rfl⟩,?_⟩
  rw [tensor_gram_expectation,vecSq_dot]
  exact (linear_functional_max ((tensorMap n)ᴴ *ᵥ qProduct n x y)).2
    ⟨z,hz,rfl⟩

theorem determinantValues_compact (n : ℕ) :
    IsCompact (determinantValuesSq n) := by
  let U : Set (QWord n → ℂ) := {x | vecSq x=1}
  let F : ((QWord n → ℂ) × (QWord n → ℂ) × (QWord n → ℂ)) → ℝ :=
    fun p => ‖determinantTester n p.1 p.2.1 p.2.2‖^2
  have hc : IsCompact U := vecSq_unit_compact
  have hF : Continuous F := by
    unfold F determinantTester qProduct
    simp only [dotProduct,Matrix.mulVec,Pi.star_apply]
    fun_prop
  have he : determinantValuesSq n = F '' (U ×ˢ (U ×ˢ U)) := by
    ext r
    constructor
    · rintro ⟨x,y,z,hx,hy,hz,hr⟩
      exact ⟨(x,y,z),⟨hx,hy,hz⟩,hr.symm⟩
    · rintro ⟨⟨x,y,z⟩,⟨hx,hy,hz⟩,hr⟩
      exact ⟨x,y,z,hx,hy,hz,hr.symm⟩
  rw [he]
  exact (hc.prod (hc.prod hc)).image hF

theorem gramValues_compact (n : ℕ) : IsCompact (gramValues n) := by
  let U : Set (QWord n → ℂ) := {x | vecSq x=1}
  let F : ((QWord n → ℂ) × (QWord n → ℂ)) → ℝ := fun p =>
    (star (qProduct n p.1 p.2) ⬝ᵥ (tensorGramKernel n *ᵥ qProduct n p.1 p.2)).re
  have hc : IsCompact U := vecSq_unit_compact
  have hF : Continuous F := by
    unfold F qProduct
    simp only [dotProduct,Matrix.mulVec,Pi.star_apply]
    fun_prop
  have he : gramValues n = F '' (U ×ˢ U) := by
    ext r
    constructor
    · rintro ⟨x,y,hx,hy,hr⟩
      exact ⟨(x,y),⟨hx,hy⟩,hr.symm⟩
    · rintro ⟨⟨x,y⟩,⟨hx,hy⟩,hr⟩
      exact ⟨x,y,hx,hy,hr.symm⟩
  rw [he]
  exact (hc.prod hc).image hF

theorem gramValues_nonempty (n : ℕ) : (gramValues n).Nonempty := by
  classical
  let b : QWord n → ℂ := fun j => if j=(fun _ => 0 : QWord n) then 1 else 0
  have h : vecSq b=1 := vecSq_basis (fun _ => 0)
  exact ⟨_,b,b,h,h,rfl⟩

/-- The exact maximum-product Choi bridge at every copy number. -/
theorem determinant_gram_max_eq (n : ℕ) :
    sSup (determinantValuesSq n) = sSup (gramValues n) := by
  have hg := (gramValues_compact n).isGreatest_sSup (gramValues_nonempty n)
  have hd := (determinantValues_compact n).isGreatest_sSup
    ((gramValues_nonempty n).mono (gramValues_subset_determinant n))
  apply le_antisymm
  · obtain ⟨s,hs,hle⟩ := determinant_le_gram n _ hd.1
    exact hle.trans (hg.2 hs)
  · exact hd.2 (gramValues_subset_determinant n hg.1)


/-! Root-coordinate certificate for the two cubic trace invariants of
the complexified qutrit adjoint.  Only actual infinitesimal invariance
equations are assumed; the classification is proved by exact elimination. -/

def slBasisEntry : ℕ → ℕ → ℕ → ℤ
  | 0, 0, 1 => 1
  | 1, 1, 0 => 1
  | 2, 1, 2 => 1
  | 3, 2, 1 => 1
  | 4, 0, 2 => 1
  | 5, 2, 0 => 1
  | 6, 0, 0 => 1
  | 6, 1, 1 => (-1)
  | 7, 1, 1 => 1
  | 7, 2, 2 => (-1)
  | _, _, _ => 0

def slAd : ℕ → ℕ → ℕ → ℤ
  | 0, 1, 6 => 1
  | 0, 2, 4 => 1
  | 0, 5, 3 => (-1)
  | 0, 6, 0 => (-2)
  | 0, 7, 0 => 1
  | 1, 0, 6 => (-1)
  | 1, 3, 5 => (-1)
  | 1, 4, 2 => 1
  | 1, 6, 1 => 2
  | 1, 7, 1 => (-1)
  | 2, 0, 4 => (-1)
  | 2, 3, 7 => 1
  | 2, 5, 1 => 1
  | 2, 6, 2 => 1
  | 2, 7, 2 => (-2)
  | 3, 1, 5 => 1
  | 3, 2, 7 => (-1)
  | 3, 4, 0 => (-1)
  | 3, 6, 3 => (-1)
  | 3, 7, 3 => 2
  | 4, 1, 2 => (-1)
  | 4, 3, 0 => 1
  | 4, 5, 6 => 1
  | 4, 5, 7 => 1
  | 4, 6, 4 => (-1)
  | 4, 7, 4 => (-1)
  | 5, 0, 3 => 1
  | 5, 2, 1 => (-1)
  | 5, 4, 6 => (-1)
  | 5, 4, 7 => (-1)
  | 5, 6, 5 => 1
  | 5, 7, 5 => 1
  | 6, 0, 0 => 2
  | 6, 1, 1 => (-2)
  | 6, 2, 2 => (-1)
  | 6, 3, 3 => 1
  | 6, 4, 4 => 1
  | 6, 5, 5 => (-1)
  | 7, 0, 0 => (-1)
  | 7, 1, 1 => 1
  | 7, 2, 2 => 2
  | 7, 3, 3 => (-2)
  | 7, 4, 4 => 1
  | 7, 5, 5 => (-1)
  | _, _, _ => 0

def slWeight : ℕ → ℕ → ℤ
  | 0, 0 => 2
  | 1, 0 => (-1)
  | 0, 1 => (-2)
  | 1, 1 => 1
  | 0, 2 => (-1)
  | 1, 2 => 2
  | 0, 3 => 1
  | 1, 3 => (-2)
  | 0, 4 => 1
  | 1, 4 => 1
  | 0, 5 => (-1)
  | 1, 5 => (-1)
  | _, _ => 0

def slTraceF : ℕ → ℕ → ℕ → ℤ
  | 0, 1, 6 => 1
  | 0, 2, 5 => 1
  | 0, 6, 1 => (-1)
  | 0, 7, 1 => 1
  | 1, 0, 6 => (-1)
  | 1, 0, 7 => 1
  | 1, 4, 3 => 1
  | 1, 6, 0 => 1
  | 2, 3, 6 => (-1)
  | 2, 3, 7 => 1
  | 2, 5, 0 => 1
  | 2, 7, 3 => (-1)
  | 3, 1, 4 => 1
  | 3, 2, 7 => (-1)
  | 3, 6, 2 => (-1)
  | 3, 7, 2 => 1
  | 4, 3, 1 => 1
  | 4, 5, 6 => 1
  | 4, 7, 5 => (-1)
  | 5, 0, 2 => 1
  | 5, 4, 7 => (-1)
  | 5, 6, 4 => 1
  | 6, 0, 1 => 1
  | 6, 1, 0 => (-1)
  | 6, 2, 3 => (-1)
  | 6, 4, 5 => 1
  | 6, 6, 7 => 1
  | 6, 7, 6 => 1
  | 6, 7, 7 => (-1)
  | 7, 1, 0 => 1
  | 7, 2, 3 => 1
  | 7, 3, 2 => (-1)
  | 7, 5, 4 => (-1)
  | 7, 6, 6 => 1
  | 7, 6, 7 => (-1)
  | 7, 7, 6 => (-1)
  | _, _, _ => 0

theorem sl_commutator_table (r b : Fin 8) :
    ∀ i j : Fin 3,
      sumN 3 (fun l => slBasisEntry r.val i.val l * slBasisEntry b.val l j.val -
        slBasisEntry b.val i.val l * slBasisEntry r.val l j.val) =
      sumN 8 (fun a => slAd r.val b.val a * slBasisEntry a i.val j.val) := by
  fin_cases r <;> fin_cases b <;> decide

theorem sl_trace_table (a b : Fin 8) :
    ∀ c : Fin 8, slTraceF a.val b.val c.val =
      sumN 3 (fun i => sumN 3 (fun j => sumN 3 (fun k =>
        slBasisEntry a.val i j * slBasisEntry b.val j k * slBasisEntry c.val k i))) := by
  fin_cases a <;> fin_cases b <;> decide

theorem sl_cartan_table (k : Fin 2) (b : Fin 8) :
    ∀ a : Fin 8, slAd (k.val+6) b.val a.val =
      if a=b then slWeight k.val b.val else 0 := by
  fin_cases k <;> fin_cases b <;> decide

def slWeightSum (k : ℕ) (a b c : Fin 8) : ℤ :=
  slWeight k a.val + slWeight k b.val + slWeight k c.val

def slDeriv (T : Fin 8 → Fin 8 → Fin 8 → ℂ) (r : Fin 4) (a b c : Fin 8) : ℂ :=
  (∑ j : Fin 8, (slAd r.val a.val j.val:ℂ)*T j b c) +
  (∑ j : Fin 8, (slAd r.val b.val j.val:ℂ)*T a j c) +
  (∑ j : Fin 8, (slAd r.val c.val j.val:ℂ)*T a b j)

theorem sl_trace_weight_support (a b c : Fin 8) :
    (slWeightSum 0 a b c ≠ 0 ∨ slWeightSum 1 a b c ≠ 0) →
      slTraceF a.val b.val c.val=0 ∧ slTraceF a.val c.val b.val=0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

/-- Every trilinear coefficient tensor invariant under the two Cartan
directions and four simple root directions lies in the span of
Tr(ABC) and Tr(ACB).  The 56 weight-zero coordinates are determined by
two entries, with the elimination replayed over the complex numbers. -/
theorem sl_cubic_invariant_classification
    (T : Fin 8 → Fin 8 → Fin 8 → ℂ)
    (hcartan : ∀ k : Fin 2, ∀ a b c : Fin 8,
      (slWeightSum k.val a b c:ℂ)*T a b c=0)
    (hroot : ∀ r : Fin 4, ∀ a b c : Fin 8, slDeriv T r a b c=0) :
    ∀ a b c : Fin 8,
      T a b c = (slTraceF a.val b.val c.val:ℂ)*T 0 2 5 +
        (slTraceF a.val c.val b.val:ℂ)*T 0 5 2 := by
  have hE0 : 1 * T 0 1 6 + 1 * T 0 6 1 = 0 := by
    have h := hroot 0 0 1 1
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE1 : 1 * T 1 0 6 + 1 * T 6 0 1 = 0 := by
    have h := hroot 0 1 0 1
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE3 : 1 * T 1 4 3 + 1 * T 6 2 3 = 0 := by
    have h := hroot 0 1 2 3
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE6 : (-1) * T 1 3 4 + 1 * T 6 5 4 = 0 := by
    have h := hroot 0 1 5 4
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE7 : (-2) * T 1 0 6 + (-2) * T 1 6 0 + 1 * T 6 6 6 = 0 := by
    have h := hroot 0 1 6 6
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE8 : (-2) * T 1 0 7 + 1 * T 1 6 0 + 1 * T 6 6 7 = 0 := by
    have h := hroot 0 1 6 7
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE10 : 1 * T 1 0 7 + 1 * T 1 7 0 + 1 * T 6 7 7 = 0 := by
    have h := hroot 0 1 7 7
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE11 : 1 * T 2 6 3 + 1 * T 4 1 3 = 0 := by
    have h := hroot 0 2 1 3
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE12 : 1 * T 2 3 6 + 1 * T 4 3 1 = 0 := by
    have h := hroot 0 2 3 1
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE13 : (-1) * T 2 3 6 + (-2) * T 2 5 0 + 1 * T 4 5 6 = 0 := by
    have h := hroot 0 2 5 6
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE14 : (-1) * T 2 3 7 + 1 * T 2 5 0 + 1 * T 4 5 7 = 0 := by
    have h := hroot 0 2 5 7
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE15 : (-2) * T 2 0 5 + (-1) * T 2 6 3 + 1 * T 4 6 5 = 0 := by
    have h := hroot 0 2 6 5
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE16 : 1 * T 2 0 5 + (-1) * T 2 7 3 + 1 * T 4 7 5 = 0 := by
    have h := hroot 0 2 7 5
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE18 : 1 * T 3 2 6 + 1 * T 3 4 1 = 0 := by
    have h := hroot 0 3 2 1
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE19 : (-1) * T 4 1 3 + 1 * T 4 6 5 = 0 := by
    have h := hroot 0 4 1 5
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE20 : (-1) * T 4 3 1 + 1 * T 4 5 6 = 0 := by
    have h := hroot 0 4 5 1
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE21 : (-1) * T 3 1 4 + 1 * T 5 6 4 = 0 := by
    have h := hroot 0 5 1 4
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE22 : (-1) * T 3 2 6 + (-2) * T 5 2 0 + 1 * T 5 4 6 = 0 := by
    have h := hroot 0 5 2 6
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE23 : (-1) * T 3 2 7 + 1 * T 5 2 0 + 1 * T 5 4 7 = 0 := by
    have h := hroot 0 5 2 7
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE25 : (-1) * T 3 6 2 + (-2) * T 5 0 2 + 1 * T 5 6 4 = 0 := by
    have h := hroot 0 5 6 2
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE26 : (-1) * T 3 7 2 + 1 * T 5 0 2 + 1 * T 5 7 4 = 0 := by
    have h := hroot 0 5 7 2
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE27 : (-2) * T 0 1 6 + (-2) * T 6 1 0 + 1 * T 6 6 6 = 0 := by
    have h := hroot 0 6 1 6
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE28 : (-2) * T 0 1 7 + 1 * T 6 1 0 + 1 * T 6 6 7 = 0 := by
    have h := hroot 0 6 1 7
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE29 : (-2) * T 0 2 5 + (-1) * T 6 2 3 + 1 * T 6 4 5 = 0 := by
    have h := hroot 0 6 2 5
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE30 : (-2) * T 0 5 2 + (-1) * T 6 3 2 + 1 * T 6 5 4 = 0 := by
    have h := hroot 0 6 5 2
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE32 : (-2) * T 0 7 1 + 1 * T 6 0 1 + 1 * T 6 7 6 = 0 := by
    have h := hroot 0 6 7 1
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE36 : 1 * T 0 5 2 + (-1) * T 7 3 2 + 1 * T 7 5 4 = 0 := by
    have h := hroot 0 7 5 2
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE37 : 1 * T 0 6 1 + (-2) * T 7 0 1 + 1 * T 7 6 6 = 0 := by
    have h := hroot 0 7 6 1
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE38 : 1 * T 0 7 1 + 1 * T 7 0 1 + 1 * T 7 7 6 = 0 := by
    have h := hroot 0 7 7 1
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE39 : (-1) * T 0 6 1 + (-1) * T 6 0 1 = 0 := by
    have h := hroot 1 0 0 1
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE41 : (-1) * T 0 2 5 + (-1) * T 6 2 3 = 0 := by
    have h := hroot 1 0 2 3
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE42 : (-1) * T 0 5 2 + (-1) * T 6 3 2 = 0 := by
    have h := hroot 1 0 3 2
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE45 : 2 * T 0 1 6 + 2 * T 0 6 1 + (-1) * T 6 6 6 = 0 := by
    have h := hroot 1 0 6 6
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE48 : (-1) * T 0 1 7 + (-1) * T 0 7 1 + (-1) * T 6 7 7 = 0 := by
    have h := hroot 1 0 7 7
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE52 : (-1) * T 3 6 2 + (-1) * T 5 0 2 = 0 := by
    have h := hroot 1 3 0 2
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE53 : (-1) * T 3 2 6 + (-1) * T 5 2 0 = 0 := by
    have h := hroot 1 3 2 0
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE73 : (-1) * T 1 0 7 + (-1) * T 7 0 1 + (-1) * T 7 6 7 = 0 := by
    have h := hroot 1 7 0 7
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE75 : (-1) * T 1 4 3 + 1 * T 7 2 3 + (-1) * T 7 4 5 = 0 := by
    have h := hroot 1 7 4 3
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE76 : (-1) * T 1 6 0 + 2 * T 7 1 0 + (-1) * T 7 6 6 = 0 := by
    have h := hroot 1 7 6 0
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE78 : 1 * T 0 1 7 + (-1) * T 4 1 3 = 0 := by
    have h := hroot 2 0 1 3
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE79 : 1 * T 0 7 1 + (-1) * T 4 3 1 = 0 := by
    have h := hroot 2 0 3 1
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE80 : 1 * T 0 1 6 + 1 * T 0 5 2 + (-1) * T 4 5 6 = 0 := by
    have h := hroot 2 0 5 6
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE81 : 1 * T 0 1 7 + (-2) * T 0 5 2 + (-1) * T 4 5 7 = 0 := by
    have h := hroot 2 0 5 7
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE82 : 1 * T 0 2 5 + 1 * T 0 6 1 + (-1) * T 4 6 5 = 0 := by
    have h := hroot 2 0 6 5
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE83 : (-2) * T 0 2 5 + 1 * T 0 7 1 + (-1) * T 4 7 5 = 0 := by
    have h := hroot 2 0 7 5
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE87 : (-1) * T 3 4 1 + 1 * T 7 0 1 = 0 := by
    have h := hroot 2 3 0 1
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE88 : (-1) * T 3 1 4 + 1 * T 7 1 0 = 0 := by
    have h := hroot 2 3 1 0
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE89 : 1 * T 3 2 7 + 1 * T 7 2 3 = 0 := by
    have h := hroot 2 3 2 3
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE90 : 1 * T 3 7 2 + 1 * T 7 3 2 = 0 := by
    have h := hroot 2 3 3 2
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE91 : 1 * T 3 4 1 + 1 * T 7 4 5 = 0 := by
    have h := hroot 2 3 4 5
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE92 : 1 * T 3 1 4 + 1 * T 7 5 4 = 0 := by
    have h := hroot 2 3 5 4
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE94 : 1 * T 3 2 7 + (-2) * T 3 6 2 + 1 * T 7 6 7 = 0 := by
    have h := hroot 2 3 6 7
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE95 : (-2) * T 3 2 6 + 1 * T 3 7 2 + 1 * T 7 7 6 = 0 := by
    have h := hroot 2 3 7 6
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE96 : (-2) * T 3 2 7 + (-2) * T 3 7 2 + 1 * T 7 7 7 = 0 := by
    have h := hroot 2 3 7 7
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hT016 : T 0 1 6 = 1 * T 0 2 5 + (-1) * T 0 5 2 := by
    linear_combination (-4 / 8 : ℂ) * hE82 + (4 / 8 : ℂ) * hE78 + (-4 / 8 : ℂ) * hE19 + (4 / 8 : ℂ) * hE73 + (-2 / 8 : ℂ) * hE8 + (4 / 8 : ℂ) * hE0 + (2 / 8 : ℂ) * hE28 + (1 / 8 : ℂ) * hE27 + (-2 / 8 : ℂ) * hE37 + (4 / 8 : ℂ) * hE94 + hE25 + (-16 / 8 : ℂ) * hE52 + (-4 / 8 : ℂ) * hE89 + (4 / 8 : ℂ) * hE88 + (-1) * hE21 + (-2 / 8 : ℂ) * hE76 + (1 / 8 : ℂ) * hE45 + (4 / 8 : ℂ) * hE41 + (4 / 8 : ℂ) * hE75 + (4 / 8 : ℂ) * hE3 + (4 / 8 : ℂ) * hE91 + (-4 / 8 : ℂ) * hE95 + (-1) * hE18 + (4 / 8 : ℂ) * hE90 + (4 / 8 : ℂ) * hE80 + (-4 / 8 : ℂ) * hE79 + (4 / 8 : ℂ) * hE20 + (4 / 8 : ℂ) * hE38 + (4 / 8 : ℂ) * hE36 + (-4 / 8 : ℂ) * hE92 + (-4 / 8 : ℂ) * hE87
  have hT017 : T 0 1 7 = 0 * T 0 2 5 + 1 * T 0 5 2 := by
    linear_combination (-4 / 8 : ℂ) * hE73 + (2 / 8 : ℂ) * hE8 + (-2 / 8 : ℂ) * hE28 + (-1 / 8 : ℂ) * hE27 + (2 / 8 : ℂ) * hE37 + (4 / 8 : ℂ) * hE0 + (-4 / 8 : ℂ) * hE94 + (-1) * hE25 + (16 / 8 : ℂ) * hE52 + (4 / 8 : ℂ) * hE89 + (-4 / 8 : ℂ) * hE88 + hE21 + (2 / 8 : ℂ) * hE76 + (-1 / 8 : ℂ) * hE45 + (-4 / 8 : ℂ) * hE41 + (-4 / 8 : ℂ) * hE75 + (-4 / 8 : ℂ) * hE3 + (-4 / 8 : ℂ) * hE91 + (4 / 8 : ℂ) * hE95 + hE18 + (-4 / 8 : ℂ) * hE90 + (-4 / 8 : ℂ) * hE80 + (4 / 8 : ℂ) * hE79 + (-4 / 8 : ℂ) * hE20 + (-4 / 8 : ℂ) * hE38 + (-4 / 8 : ℂ) * hE36 + (4 / 8 : ℂ) * hE92 + (-4 / 8 : ℂ) * hE82 + (4 / 8 : ℂ) * hE78 + (-4 / 8 : ℂ) * hE19 + (4 / 8 : ℂ) * hE87
  have hT025 : T 0 2 5 = 1 * T 0 2 5 + 0 * T 0 5 2 := by
    ring
  have hT052 : T 0 5 2 = 0 * T 0 2 5 + 1 * T 0 5 2 := by
    ring
  have hT061 : T 0 6 1 = (-1) * T 0 2 5 + 1 * T 0 5 2 := by
    linear_combination (4 / 8 : ℂ) * hE0 + (4 / 8 : ℂ) * hE82 + (-4 / 8 : ℂ) * hE78 + (4 / 8 : ℂ) * hE19 + (-4 / 8 : ℂ) * hE73 + (2 / 8 : ℂ) * hE8 + (-2 / 8 : ℂ) * hE28 + (-1 / 8 : ℂ) * hE27 + (2 / 8 : ℂ) * hE37 + (-4 / 8 : ℂ) * hE94 + (-1) * hE25 + (16 / 8 : ℂ) * hE52 + (4 / 8 : ℂ) * hE89 + (-4 / 8 : ℂ) * hE88 + hE21 + (2 / 8 : ℂ) * hE76 + (-1 / 8 : ℂ) * hE45 + (-4 / 8 : ℂ) * hE41 + (-4 / 8 : ℂ) * hE75 + (-4 / 8 : ℂ) * hE3 + (-4 / 8 : ℂ) * hE91 + (4 / 8 : ℂ) * hE95 + hE18 + (-4 / 8 : ℂ) * hE90 + (-4 / 8 : ℂ) * hE80 + (4 / 8 : ℂ) * hE79 + (-4 / 8 : ℂ) * hE20 + (-4 / 8 : ℂ) * hE38 + (-4 / 8 : ℂ) * hE36 + (4 / 8 : ℂ) * hE92 + (4 / 8 : ℂ) * hE87
  have hT071 : T 0 7 1 = 1 * T 0 2 5 + 0 * T 0 5 2 := by
    linear_combination (4 / 8 : ℂ) * hE38 + (4 / 8 : ℂ) * hE0 + (-4 / 8 : ℂ) * hE82 + (4 / 8 : ℂ) * hE78 + (-4 / 8 : ℂ) * hE19 + (4 / 8 : ℂ) * hE73 + (-2 / 8 : ℂ) * hE8 + (2 / 8 : ℂ) * hE28 + (1 / 8 : ℂ) * hE27 + (-4 / 8 : ℂ) * hE95 + (-4 / 8 : ℂ) * hE87 + (-1) * hE18 + (4 / 8 : ℂ) * hE90 + (-2 / 8 : ℂ) * hE37 + (-4 / 8 : ℂ) * hE80 + (4 / 8 : ℂ) * hE79 + (-4 / 8 : ℂ) * hE20 + (4 / 8 : ℂ) * hE36 + (-4 / 8 : ℂ) * hE92 + (4 / 8 : ℂ) * hE88 + (-2 / 8 : ℂ) * hE76 + (1 / 8 : ℂ) * hE45 + (4 / 8 : ℂ) * hE94 + hE25 + (-16 / 8 : ℂ) * hE52 + (-4 / 8 : ℂ) * hE89 + (-1) * hE21 + (4 / 8 : ℂ) * hE41 + (4 / 8 : ℂ) * hE75 + (4 / 8 : ℂ) * hE3 + (4 / 8 : ℂ) * hE91
  have hT106 : T 1 0 6 = (-1) * T 0 2 5 + 1 * T 0 5 2 := by
    linear_combination (4 / 8 : ℂ) * hE0 + (4 / 8 : ℂ) * hE82 + (-4 / 8 : ℂ) * hE78 + (4 / 8 : ℂ) * hE19 + (-4 / 8 : ℂ) * hE73 + hE1 + (2 / 8 : ℂ) * hE8 + (-2 / 8 : ℂ) * hE28 + (-1 / 8 : ℂ) * hE27 + hE39 + (2 / 8 : ℂ) * hE37 + (-4 / 8 : ℂ) * hE94 + (-1) * hE25 + (16 / 8 : ℂ) * hE52 + (4 / 8 : ℂ) * hE89 + (-4 / 8 : ℂ) * hE88 + hE21 + (2 / 8 : ℂ) * hE76 + (-1 / 8 : ℂ) * hE45 + (-4 / 8 : ℂ) * hE41 + (-4 / 8 : ℂ) * hE75 + (-4 / 8 : ℂ) * hE3 + (-4 / 8 : ℂ) * hE91 + (4 / 8 : ℂ) * hE95 + hE18 + (-4 / 8 : ℂ) * hE90 + (-4 / 8 : ℂ) * hE80 + (4 / 8 : ℂ) * hE79 + (-4 / 8 : ℂ) * hE20 + (-4 / 8 : ℂ) * hE38 + (-4 / 8 : ℂ) * hE36 + (4 / 8 : ℂ) * hE92 + (4 / 8 : ℂ) * hE87
  have hT107 : T 1 0 7 = 1 * T 0 2 5 + 0 * T 0 5 2 := by
    linear_combination (4 / 8 : ℂ) * hE0 + (-4 / 8 : ℂ) * hE1 + (-2 / 8 : ℂ) * hE7 + (-4 / 8 : ℂ) * hE39 + (-1) * hE82 + hE78 + (-1) * hE19 + (-4 / 8 : ℂ) * hE8 + (4 / 8 : ℂ) * hE28 + (2 / 8 : ℂ) * hE27
  have hT134 : T 1 3 4 = 0 * T 0 2 5 + 1 * T 0 5 2 := by
    linear_combination (-1) * hE6 + (-1) * hE42 + hE30
  have hT143 : T 1 4 3 = 1 * T 0 2 5 + 0 * T 0 5 2 := by
    linear_combination hE41 + hE3
  have hT160 : T 1 6 0 = 1 * T 0 2 5 + (-1) * T 0 5 2 := by
    linear_combination (-4 / 8 : ℂ) * hE82 + (4 / 8 : ℂ) * hE78 + (-4 / 8 : ℂ) * hE19 + (4 / 8 : ℂ) * hE73 + (-1) * hE1 + (-4 / 8 : ℂ) * hE7 + (-2 / 8 : ℂ) * hE8 + (4 / 8 : ℂ) * hE0 + (2 / 8 : ℂ) * hE28 + (1 / 8 : ℂ) * hE27 + (-1) * hE39 + (-2 / 8 : ℂ) * hE37 + (-3 / 8 : ℂ) * hE45 + (4 / 8 : ℂ) * hE94 + hE25 + (-16 / 8 : ℂ) * hE52 + (-4 / 8 : ℂ) * hE89 + (4 / 8 : ℂ) * hE88 + (-1) * hE21 + (-2 / 8 : ℂ) * hE76 + (4 / 8 : ℂ) * hE41 + (4 / 8 : ℂ) * hE75 + (4 / 8 : ℂ) * hE3 + (4 / 8 : ℂ) * hE91 + (-4 / 8 : ℂ) * hE95 + (-1) * hE18 + (4 / 8 : ℂ) * hE90 + (4 / 8 : ℂ) * hE80 + (-4 / 8 : ℂ) * hE79 + (4 / 8 : ℂ) * hE20 + (4 / 8 : ℂ) * hE38 + (4 / 8 : ℂ) * hE36 + (-4 / 8 : ℂ) * hE92 + (-4 / 8 : ℂ) * hE87
  have hT170 : T 1 7 0 = 0 * T 0 2 5 + 1 * T 0 5 2 := by
    linear_combination hE10 + (4 / 8 : ℂ) * hE8 + hE48 + (-4 / 8 : ℂ) * hE28 + (-2 / 8 : ℂ) * hE27 + (4 / 8 : ℂ) * hE1 + (2 / 8 : ℂ) * hE7 + (4 / 8 : ℂ) * hE0 + (4 / 8 : ℂ) * hE39 + (-1) * hE80 + hE79 + (-1) * hE20
  have hT205 : T 2 0 5 = 0 * T 0 2 5 + 1 * T 0 5 2 := by
    linear_combination (-4 / 8 : ℂ) * hE11 + (-4 / 8 : ℂ) * hE15 + (-4 / 8 : ℂ) * hE78 + (-4 / 8 : ℂ) * hE73 + (2 / 8 : ℂ) * hE8 + (-2 / 8 : ℂ) * hE28 + (-1 / 8 : ℂ) * hE27 + (2 / 8 : ℂ) * hE37 + (4 / 8 : ℂ) * hE0 + (-4 / 8 : ℂ) * hE94 + (-1) * hE25 + (16 / 8 : ℂ) * hE52 + (4 / 8 : ℂ) * hE89 + (-4 / 8 : ℂ) * hE88 + hE21 + (2 / 8 : ℂ) * hE76 + (-1 / 8 : ℂ) * hE45 + (-4 / 8 : ℂ) * hE41 + (-4 / 8 : ℂ) * hE75 + (-4 / 8 : ℂ) * hE3 + (-4 / 8 : ℂ) * hE91 + (4 / 8 : ℂ) * hE95 + hE18 + (-4 / 8 : ℂ) * hE90 + (-4 / 8 : ℂ) * hE80 + (4 / 8 : ℂ) * hE79 + (-4 / 8 : ℂ) * hE20 + (-4 / 8 : ℂ) * hE38 + (-4 / 8 : ℂ) * hE36 + (4 / 8 : ℂ) * hE92 + (-4 / 8 : ℂ) * hE82 + (4 / 8 : ℂ) * hE87
  have hT236 : T 2 3 6 = (-1) * T 0 2 5 + 0 * T 0 5 2 := by
    linear_combination hE12 + (4 / 8 : ℂ) * hE79 + (-4 / 8 : ℂ) * hE38 + (-4 / 8 : ℂ) * hE0 + (4 / 8 : ℂ) * hE82 + (-4 / 8 : ℂ) * hE78 + (4 / 8 : ℂ) * hE19 + (-4 / 8 : ℂ) * hE73 + (2 / 8 : ℂ) * hE8 + (-2 / 8 : ℂ) * hE28 + (-1 / 8 : ℂ) * hE27 + (4 / 8 : ℂ) * hE95 + (4 / 8 : ℂ) * hE87 + hE18 + (-4 / 8 : ℂ) * hE90 + (2 / 8 : ℂ) * hE37 + (4 / 8 : ℂ) * hE80 + (4 / 8 : ℂ) * hE20 + (-4 / 8 : ℂ) * hE36 + (4 / 8 : ℂ) * hE92 + (-4 / 8 : ℂ) * hE88 + (2 / 8 : ℂ) * hE76 + (-1 / 8 : ℂ) * hE45 + (-4 / 8 : ℂ) * hE94 + (-1) * hE25 + (16 / 8 : ℂ) * hE52 + (4 / 8 : ℂ) * hE89 + hE21 + (-4 / 8 : ℂ) * hE41 + (-4 / 8 : ℂ) * hE75 + (-4 / 8 : ℂ) * hE3 + (-4 / 8 : ℂ) * hE91
  have hT237 : T 2 3 7 = 1 * T 0 2 5 + (-1) * T 0 5 2 := by
    linear_combination (-1) * hE14 + (-4 / 8 : ℂ) * hE12 + (-4 / 8 : ℂ) * hE13 + (-4 / 8 : ℂ) * hE20 + (-1) * hE81 + hE0 + (-1) * hE80 + (-1) * hE82 + hE78 + (-1) * hE19
  have hT250 : T 2 5 0 = 1 * T 0 2 5 + 0 * T 0 5 2 := by
    linear_combination (-4 / 8 : ℂ) * hE12 + (-4 / 8 : ℂ) * hE13 + (-4 / 8 : ℂ) * hE79 + (4 / 8 : ℂ) * hE38 + (4 / 8 : ℂ) * hE0 + (-4 / 8 : ℂ) * hE82 + (4 / 8 : ℂ) * hE78 + (-4 / 8 : ℂ) * hE19 + (4 / 8 : ℂ) * hE73 + (-2 / 8 : ℂ) * hE8 + (2 / 8 : ℂ) * hE28 + (1 / 8 : ℂ) * hE27 + (-4 / 8 : ℂ) * hE95 + (-4 / 8 : ℂ) * hE87 + (-1) * hE18 + (4 / 8 : ℂ) * hE90 + (-2 / 8 : ℂ) * hE37 + (-4 / 8 : ℂ) * hE80 + (4 / 8 : ℂ) * hE36 + (-4 / 8 : ℂ) * hE92 + (4 / 8 : ℂ) * hE88 + (-2 / 8 : ℂ) * hE76 + (1 / 8 : ℂ) * hE45 + (4 / 8 : ℂ) * hE94 + hE25 + (-16 / 8 : ℂ) * hE52 + (-4 / 8 : ℂ) * hE89 + (-1) * hE21 + (4 / 8 : ℂ) * hE41 + (4 / 8 : ℂ) * hE75 + (4 / 8 : ℂ) * hE3 + (4 / 8 : ℂ) * hE91
  have hT263 : T 2 6 3 = 0 * T 0 2 5 + (-1) * T 0 5 2 := by
    linear_combination hE11 + (4 / 8 : ℂ) * hE78 + (4 / 8 : ℂ) * hE73 + (-2 / 8 : ℂ) * hE8 + (2 / 8 : ℂ) * hE28 + (1 / 8 : ℂ) * hE27 + (-2 / 8 : ℂ) * hE37 + (-4 / 8 : ℂ) * hE0 + (4 / 8 : ℂ) * hE94 + hE25 + (-16 / 8 : ℂ) * hE52 + (-4 / 8 : ℂ) * hE89 + (4 / 8 : ℂ) * hE88 + (-1) * hE21 + (-2 / 8 : ℂ) * hE76 + (1 / 8 : ℂ) * hE45 + (4 / 8 : ℂ) * hE41 + (4 / 8 : ℂ) * hE75 + (4 / 8 : ℂ) * hE3 + (4 / 8 : ℂ) * hE91 + (-4 / 8 : ℂ) * hE95 + (-1) * hE18 + (4 / 8 : ℂ) * hE90 + (4 / 8 : ℂ) * hE80 + (-4 / 8 : ℂ) * hE79 + (4 / 8 : ℂ) * hE20 + (4 / 8 : ℂ) * hE38 + (4 / 8 : ℂ) * hE36 + (-4 / 8 : ℂ) * hE92 + (4 / 8 : ℂ) * hE82 + (4 / 8 : ℂ) * hE19 + (-4 / 8 : ℂ) * hE87
  have hT273 : T 2 7 3 = (-1) * T 0 2 5 + 1 * T 0 5 2 := by
    linear_combination (-4 / 8 : ℂ) * hE11 + (-1) * hE16 + (-4 / 8 : ℂ) * hE15 + (-1) * hE83 + hE0 + (-1) * hE82 + (-1) * hE80 + hE79 + (-1) * hE20 + (-4 / 8 : ℂ) * hE19
  have hT314 : T 3 1 4 = 1 * T 0 2 5 + 0 * T 0 5 2 := by
    linear_combination (-4 / 8 : ℂ) * hE82 + (4 / 8 : ℂ) * hE78 + (-4 / 8 : ℂ) * hE19 + (4 / 8 : ℂ) * hE73 + (-2 / 8 : ℂ) * hE1 + (-1 / 8 : ℂ) * hE7 + (-2 / 8 : ℂ) * hE8 + (2 / 8 : ℂ) * hE0 + (2 / 8 : ℂ) * hE28 + (1 / 8 : ℂ) * hE27 + (-2 / 8 : ℂ) * hE39 + (4 / 8 : ℂ) * hE94 + hE25 + (-16 / 8 : ℂ) * hE52 + (-4 / 8 : ℂ) * hE89 + (-1) * hE21 + (4 / 8 : ℂ) * hE41 + (4 / 8 : ℂ) * hE75 + (4 / 8 : ℂ) * hE3 + (4 / 8 : ℂ) * hE91 + (4 / 8 : ℂ) * hE87
  have hT326 : T 3 2 6 = 0 * T 0 2 5 + (-1) * T 0 5 2 := by
    linear_combination (-2 / 8 : ℂ) * hE0 + (-4 / 8 : ℂ) * hE95 + (4 / 8 : ℂ) * hE90 + (2 / 8 : ℂ) * hE37 + (4 / 8 : ℂ) * hE80 + (-4 / 8 : ℂ) * hE79 + (4 / 8 : ℂ) * hE20 + (4 / 8 : ℂ) * hE38 + (4 / 8 : ℂ) * hE36 + (-4 / 8 : ℂ) * hE92 + (-4 / 8 : ℂ) * hE88 + (2 / 8 : ℂ) * hE76 + (-1 / 8 : ℂ) * hE45 + (-2 / 8 : ℂ) * hE1 + (-1 / 8 : ℂ) * hE7 + (-2 / 8 : ℂ) * hE39
  have hT327 : T 3 2 7 = (-1) * T 0 2 5 + 1 * T 0 5 2 := by
    linear_combination hE89 + (-1) * hE41 + (-1) * hE75 + (-1) * hE3 + (2 / 8 : ℂ) * hE0 + (-1) * hE91 + (4 / 8 : ℂ) * hE95 + hE18 + (-4 / 8 : ℂ) * hE90 + (-2 / 8 : ℂ) * hE37 + (-4 / 8 : ℂ) * hE80 + (4 / 8 : ℂ) * hE79 + (-4 / 8 : ℂ) * hE20 + (-4 / 8 : ℂ) * hE38 + (-4 / 8 : ℂ) * hE36 + (4 / 8 : ℂ) * hE92 + (4 / 8 : ℂ) * hE88 + (-2 / 8 : ℂ) * hE76 + (1 / 8 : ℂ) * hE45 + (2 / 8 : ℂ) * hE1 + (1 / 8 : ℂ) * hE7 + (2 / 8 : ℂ) * hE39
  have hT341 : T 3 4 1 = 0 * T 0 2 5 + 1 * T 0 5 2 := by
    linear_combination (2 / 8 : ℂ) * hE0 + (4 / 8 : ℂ) * hE95 + hE18 + (-4 / 8 : ℂ) * hE90 + (-2 / 8 : ℂ) * hE37 + (-4 / 8 : ℂ) * hE80 + (4 / 8 : ℂ) * hE79 + (-4 / 8 : ℂ) * hE20 + (-4 / 8 : ℂ) * hE38 + (-4 / 8 : ℂ) * hE36 + (4 / 8 : ℂ) * hE92 + (4 / 8 : ℂ) * hE88 + (-2 / 8 : ℂ) * hE76 + (1 / 8 : ℂ) * hE45 + (2 / 8 : ℂ) * hE1 + (1 / 8 : ℂ) * hE7 + (2 / 8 : ℂ) * hE39
  have hT362 : T 3 6 2 = (-1) * T 0 2 5 + 0 * T 0 5 2 := by
    linear_combination (4 / 8 : ℂ) * hE82 + (-4 / 8 : ℂ) * hE78 + (4 / 8 : ℂ) * hE19 + (-4 / 8 : ℂ) * hE73 + (2 / 8 : ℂ) * hE1 + (1 / 8 : ℂ) * hE7 + (2 / 8 : ℂ) * hE8 + (-2 / 8 : ℂ) * hE0 + (-2 / 8 : ℂ) * hE28 + (-1 / 8 : ℂ) * hE27 + (2 / 8 : ℂ) * hE39 + (-4 / 8 : ℂ) * hE94 + (4 / 8 : ℂ) * hE89 + (-4 / 8 : ℂ) * hE41 + (-4 / 8 : ℂ) * hE75 + (-4 / 8 : ℂ) * hE3 + (-4 / 8 : ℂ) * hE91 + (-4 / 8 : ℂ) * hE87
  have hT372 : T 3 7 2 = 1 * T 0 2 5 + (-1) * T 0 5 2 := by
    linear_combination hE90 + (2 / 8 : ℂ) * hE0 + hE36 + (-1) * hE92 + (-4 / 8 : ℂ) * hE82 + (4 / 8 : ℂ) * hE78 + (-4 / 8 : ℂ) * hE19 + (4 / 8 : ℂ) * hE73 + (-2 / 8 : ℂ) * hE8 + (2 / 8 : ℂ) * hE28 + (1 / 8 : ℂ) * hE27 + (4 / 8 : ℂ) * hE94 + hE25 + (-16 / 8 : ℂ) * hE52 + (-4 / 8 : ℂ) * hE89 + (-1) * hE21 + (4 / 8 : ℂ) * hE41 + (4 / 8 : ℂ) * hE75 + (4 / 8 : ℂ) * hE3 + (4 / 8 : ℂ) * hE91 + (4 / 8 : ℂ) * hE87 + (-2 / 8 : ℂ) * hE1 + (-1 / 8 : ℂ) * hE7 + (-2 / 8 : ℂ) * hE39
  have hT413 : T 4 1 3 = 0 * T 0 2 5 + 1 * T 0 5 2 := by
    linear_combination (-4 / 8 : ℂ) * hE78 + (-4 / 8 : ℂ) * hE73 + (2 / 8 : ℂ) * hE8 + (-2 / 8 : ℂ) * hE28 + (-1 / 8 : ℂ) * hE27 + (2 / 8 : ℂ) * hE37 + (4 / 8 : ℂ) * hE0 + (-4 / 8 : ℂ) * hE94 + (-1) * hE25 + (16 / 8 : ℂ) * hE52 + (4 / 8 : ℂ) * hE89 + (-4 / 8 : ℂ) * hE88 + hE21 + (2 / 8 : ℂ) * hE76 + (-1 / 8 : ℂ) * hE45 + (-4 / 8 : ℂ) * hE41 + (-4 / 8 : ℂ) * hE75 + (-4 / 8 : ℂ) * hE3 + (-4 / 8 : ℂ) * hE91 + (4 / 8 : ℂ) * hE95 + hE18 + (-4 / 8 : ℂ) * hE90 + (-4 / 8 : ℂ) * hE80 + (4 / 8 : ℂ) * hE79 + (-4 / 8 : ℂ) * hE20 + (-4 / 8 : ℂ) * hE38 + (-4 / 8 : ℂ) * hE36 + (4 / 8 : ℂ) * hE92 + (-4 / 8 : ℂ) * hE82 + (-4 / 8 : ℂ) * hE19 + (4 / 8 : ℂ) * hE87
  have hT431 : T 4 3 1 = 1 * T 0 2 5 + 0 * T 0 5 2 := by
    linear_combination (-4 / 8 : ℂ) * hE79 + (4 / 8 : ℂ) * hE38 + (4 / 8 : ℂ) * hE0 + (-4 / 8 : ℂ) * hE82 + (4 / 8 : ℂ) * hE78 + (-4 / 8 : ℂ) * hE19 + (4 / 8 : ℂ) * hE73 + (-2 / 8 : ℂ) * hE8 + (2 / 8 : ℂ) * hE28 + (1 / 8 : ℂ) * hE27 + (-4 / 8 : ℂ) * hE95 + (-4 / 8 : ℂ) * hE87 + (-1) * hE18 + (4 / 8 : ℂ) * hE90 + (-2 / 8 : ℂ) * hE37 + (-4 / 8 : ℂ) * hE80 + (-4 / 8 : ℂ) * hE20 + (4 / 8 : ℂ) * hE36 + (-4 / 8 : ℂ) * hE92 + (4 / 8 : ℂ) * hE88 + (-2 / 8 : ℂ) * hE76 + (1 / 8 : ℂ) * hE45 + (4 / 8 : ℂ) * hE94 + hE25 + (-16 / 8 : ℂ) * hE52 + (-4 / 8 : ℂ) * hE89 + (-1) * hE21 + (4 / 8 : ℂ) * hE41 + (4 / 8 : ℂ) * hE75 + (4 / 8 : ℂ) * hE3 + (4 / 8 : ℂ) * hE91
  have hT456 : T 4 5 6 = 1 * T 0 2 5 + 0 * T 0 5 2 := by
    linear_combination (-4 / 8 : ℂ) * hE79 + (4 / 8 : ℂ) * hE20 + (4 / 8 : ℂ) * hE38 + (4 / 8 : ℂ) * hE0 + (-4 / 8 : ℂ) * hE82 + (4 / 8 : ℂ) * hE78 + (-4 / 8 : ℂ) * hE19 + (4 / 8 : ℂ) * hE73 + (-2 / 8 : ℂ) * hE8 + (2 / 8 : ℂ) * hE28 + (1 / 8 : ℂ) * hE27 + (-4 / 8 : ℂ) * hE95 + (-4 / 8 : ℂ) * hE87 + (-1) * hE18 + (4 / 8 : ℂ) * hE90 + (-2 / 8 : ℂ) * hE37 + (-4 / 8 : ℂ) * hE80 + (4 / 8 : ℂ) * hE36 + (-4 / 8 : ℂ) * hE92 + (4 / 8 : ℂ) * hE88 + (-2 / 8 : ℂ) * hE76 + (1 / 8 : ℂ) * hE45 + (4 / 8 : ℂ) * hE94 + hE25 + (-16 / 8 : ℂ) * hE52 + (-4 / 8 : ℂ) * hE89 + (-1) * hE21 + (4 / 8 : ℂ) * hE41 + (4 / 8 : ℂ) * hE75 + (4 / 8 : ℂ) * hE3 + (4 / 8 : ℂ) * hE91
  have hT457 : T 4 5 7 = 0 * T 0 2 5 + (-1) * T 0 5 2 := by
    linear_combination (-1) * hE81 + (-4 / 8 : ℂ) * hE80 + (4 / 8 : ℂ) * hE79 + (-4 / 8 : ℂ) * hE20 + (-4 / 8 : ℂ) * hE38 + (4 / 8 : ℂ) * hE0 + (2 / 8 : ℂ) * hE37 + (-4 / 8 : ℂ) * hE82 + (4 / 8 : ℂ) * hE78 + (-4 / 8 : ℂ) * hE19 + (-4 / 8 : ℂ) * hE88 + (2 / 8 : ℂ) * hE76 + (-1 / 8 : ℂ) * hE45 + (4 / 8 : ℂ) * hE87 + (4 / 8 : ℂ) * hE95 + hE18 + (-4 / 8 : ℂ) * hE90 + (-4 / 8 : ℂ) * hE36 + (4 / 8 : ℂ) * hE92 + (-4 / 8 : ℂ) * hE73 + (2 / 8 : ℂ) * hE8 + (-2 / 8 : ℂ) * hE28 + (-1 / 8 : ℂ) * hE27 + (-4 / 8 : ℂ) * hE94 + (-1) * hE25 + (16 / 8 : ℂ) * hE52 + (4 / 8 : ℂ) * hE89 + hE21 + (-4 / 8 : ℂ) * hE41 + (-4 / 8 : ℂ) * hE75 + (-4 / 8 : ℂ) * hE3 + (-4 / 8 : ℂ) * hE91
  have hT465 : T 4 6 5 = 0 * T 0 2 5 + 1 * T 0 5 2 := by
    linear_combination (-4 / 8 : ℂ) * hE78 + (4 / 8 : ℂ) * hE19 + (-4 / 8 : ℂ) * hE73 + (2 / 8 : ℂ) * hE8 + (-2 / 8 : ℂ) * hE28 + (-1 / 8 : ℂ) * hE27 + (2 / 8 : ℂ) * hE37 + (4 / 8 : ℂ) * hE0 + (-4 / 8 : ℂ) * hE94 + (-1) * hE25 + (16 / 8 : ℂ) * hE52 + (4 / 8 : ℂ) * hE89 + (-4 / 8 : ℂ) * hE88 + hE21 + (2 / 8 : ℂ) * hE76 + (-1 / 8 : ℂ) * hE45 + (-4 / 8 : ℂ) * hE41 + (-4 / 8 : ℂ) * hE75 + (-4 / 8 : ℂ) * hE3 + (-4 / 8 : ℂ) * hE91 + (4 / 8 : ℂ) * hE95 + hE18 + (-4 / 8 : ℂ) * hE90 + (-4 / 8 : ℂ) * hE80 + (4 / 8 : ℂ) * hE79 + (-4 / 8 : ℂ) * hE20 + (-4 / 8 : ℂ) * hE38 + (-4 / 8 : ℂ) * hE36 + (4 / 8 : ℂ) * hE92 + (-4 / 8 : ℂ) * hE82 + (4 / 8 : ℂ) * hE87
  have hT475 : T 4 7 5 = (-1) * T 0 2 5 + 0 * T 0 5 2 := by
    linear_combination (-1) * hE83 + (4 / 8 : ℂ) * hE0 + (-4 / 8 : ℂ) * hE82 + (4 / 8 : ℂ) * hE78 + (-4 / 8 : ℂ) * hE19 + (4 / 8 : ℂ) * hE73 + (-2 / 8 : ℂ) * hE8 + (2 / 8 : ℂ) * hE28 + (1 / 8 : ℂ) * hE27 + (4 / 8 : ℂ) * hE38 + (-4 / 8 : ℂ) * hE95 + (-4 / 8 : ℂ) * hE87 + (-1) * hE18 + (4 / 8 : ℂ) * hE90 + (-2 / 8 : ℂ) * hE37 + (-4 / 8 : ℂ) * hE80 + (4 / 8 : ℂ) * hE79 + (-4 / 8 : ℂ) * hE20 + (4 / 8 : ℂ) * hE36 + (-4 / 8 : ℂ) * hE92 + (4 / 8 : ℂ) * hE88 + (-2 / 8 : ℂ) * hE76 + (1 / 8 : ℂ) * hE45 + (4 / 8 : ℂ) * hE94 + hE25 + (-16 / 8 : ℂ) * hE52 + (-4 / 8 : ℂ) * hE89 + (-1) * hE21 + (4 / 8 : ℂ) * hE41 + (4 / 8 : ℂ) * hE75 + (4 / 8 : ℂ) * hE3 + (4 / 8 : ℂ) * hE91
  have hT502 : T 5 0 2 = 1 * T 0 2 5 + 0 * T 0 5 2 := by
    linear_combination (-1) * hE52 + (-4 / 8 : ℂ) * hE82 + (4 / 8 : ℂ) * hE78 + (-4 / 8 : ℂ) * hE19 + (4 / 8 : ℂ) * hE73 + (-2 / 8 : ℂ) * hE1 + (-1 / 8 : ℂ) * hE7 + (-2 / 8 : ℂ) * hE8 + (2 / 8 : ℂ) * hE0 + (2 / 8 : ℂ) * hE28 + (1 / 8 : ℂ) * hE27 + (-2 / 8 : ℂ) * hE39 + (4 / 8 : ℂ) * hE94 + (-4 / 8 : ℂ) * hE89 + (4 / 8 : ℂ) * hE41 + (4 / 8 : ℂ) * hE75 + (4 / 8 : ℂ) * hE3 + (4 / 8 : ℂ) * hE91 + (4 / 8 : ℂ) * hE87
  have hT520 : T 5 2 0 = 0 * T 0 2 5 + 1 * T 0 5 2 := by
    linear_combination (-1) * hE53 + (2 / 8 : ℂ) * hE0 + (4 / 8 : ℂ) * hE95 + (-4 / 8 : ℂ) * hE90 + (-2 / 8 : ℂ) * hE37 + (-4 / 8 : ℂ) * hE80 + (4 / 8 : ℂ) * hE79 + (-4 / 8 : ℂ) * hE20 + (-4 / 8 : ℂ) * hE38 + (-4 / 8 : ℂ) * hE36 + (4 / 8 : ℂ) * hE92 + (4 / 8 : ℂ) * hE88 + (-2 / 8 : ℂ) * hE76 + (1 / 8 : ℂ) * hE45 + (2 / 8 : ℂ) * hE1 + (1 / 8 : ℂ) * hE7 + (2 / 8 : ℂ) * hE39
  have hT546 : T 5 4 6 = 0 * T 0 2 5 + 1 * T 0 5 2 := by
    linear_combination hE22 + (-16 / 8 : ℂ) * hE53 + (2 / 8 : ℂ) * hE0 + (4 / 8 : ℂ) * hE95 + (-4 / 8 : ℂ) * hE90 + (-2 / 8 : ℂ) * hE37 + (-4 / 8 : ℂ) * hE80 + (4 / 8 : ℂ) * hE79 + (-4 / 8 : ℂ) * hE20 + (-4 / 8 : ℂ) * hE38 + (-4 / 8 : ℂ) * hE36 + (4 / 8 : ℂ) * hE92 + (4 / 8 : ℂ) * hE88 + (-2 / 8 : ℂ) * hE76 + (1 / 8 : ℂ) * hE45 + (2 / 8 : ℂ) * hE1 + (1 / 8 : ℂ) * hE7 + (2 / 8 : ℂ) * hE39
  have hT547 : T 5 4 7 = (-1) * T 0 2 5 + 0 * T 0 5 2 := by
    linear_combination hE89 + hE23 + hE53 + hE18 + (-1) * hE41 + (-1) * hE75 + (-1) * hE3 + (-1) * hE91
  have hT564 : T 5 6 4 = 1 * T 0 2 5 + 0 * T 0 5 2 := by
    linear_combination (-4 / 8 : ℂ) * hE82 + (4 / 8 : ℂ) * hE78 + (-4 / 8 : ℂ) * hE19 + (4 / 8 : ℂ) * hE73 + (-2 / 8 : ℂ) * hE1 + (-1 / 8 : ℂ) * hE7 + (-2 / 8 : ℂ) * hE8 + (2 / 8 : ℂ) * hE0 + (2 / 8 : ℂ) * hE28 + (1 / 8 : ℂ) * hE27 + (-2 / 8 : ℂ) * hE39 + (4 / 8 : ℂ) * hE94 + hE25 + (-16 / 8 : ℂ) * hE52 + (-4 / 8 : ℂ) * hE89 + (4 / 8 : ℂ) * hE41 + (4 / 8 : ℂ) * hE75 + (4 / 8 : ℂ) * hE3 + (4 / 8 : ℂ) * hE91 + (4 / 8 : ℂ) * hE87
  have hT574 : T 5 7 4 = 0 * T 0 2 5 + (-1) * T 0 5 2 := by
    linear_combination hE90 + hE26 + (-1) * hE52 + hE25 + (-1) * hE21 + hE36 + (-1) * hE92
  have hT601 : T 6 0 1 = 1 * T 0 2 5 + (-1) * T 0 5 2 := by
    linear_combination (-4 / 8 : ℂ) * hE0 + (-4 / 8 : ℂ) * hE82 + (4 / 8 : ℂ) * hE78 + (-4 / 8 : ℂ) * hE19 + (4 / 8 : ℂ) * hE73 + (-2 / 8 : ℂ) * hE8 + (2 / 8 : ℂ) * hE28 + (1 / 8 : ℂ) * hE27 + (-1) * hE39 + (-2 / 8 : ℂ) * hE37 + (4 / 8 : ℂ) * hE94 + hE25 + (-16 / 8 : ℂ) * hE52 + (-4 / 8 : ℂ) * hE89 + (4 / 8 : ℂ) * hE88 + (-1) * hE21 + (-2 / 8 : ℂ) * hE76 + (1 / 8 : ℂ) * hE45 + (4 / 8 : ℂ) * hE41 + (4 / 8 : ℂ) * hE75 + (4 / 8 : ℂ) * hE3 + (4 / 8 : ℂ) * hE91 + (-4 / 8 : ℂ) * hE95 + (-1) * hE18 + (4 / 8 : ℂ) * hE90 + (4 / 8 : ℂ) * hE80 + (-4 / 8 : ℂ) * hE79 + (4 / 8 : ℂ) * hE20 + (4 / 8 : ℂ) * hE38 + (4 / 8 : ℂ) * hE36 + (-4 / 8 : ℂ) * hE92 + (-4 / 8 : ℂ) * hE87
  have hT610 : T 6 1 0 = (-1) * T 0 2 5 + 1 * T 0 5 2 := by
    linear_combination (-5 / 8 : ℂ) * hE27 + (-5 / 8 : ℂ) * hE45 + (4 / 8 : ℂ) * hE0 + (4 / 8 : ℂ) * hE82 + (-4 / 8 : ℂ) * hE78 + (4 / 8 : ℂ) * hE19 + (-4 / 8 : ℂ) * hE73 + (2 / 8 : ℂ) * hE8 + (-2 / 8 : ℂ) * hE28 + (2 / 8 : ℂ) * hE37 + (-4 / 8 : ℂ) * hE94 + (-1) * hE25 + (16 / 8 : ℂ) * hE52 + (4 / 8 : ℂ) * hE89 + (-4 / 8 : ℂ) * hE88 + hE21 + (2 / 8 : ℂ) * hE76 + (-4 / 8 : ℂ) * hE41 + (-4 / 8 : ℂ) * hE75 + (-4 / 8 : ℂ) * hE3 + (-4 / 8 : ℂ) * hE91 + (4 / 8 : ℂ) * hE95 + hE18 + (-4 / 8 : ℂ) * hE90 + (-4 / 8 : ℂ) * hE80 + (4 / 8 : ℂ) * hE79 + (-4 / 8 : ℂ) * hE20 + (-4 / 8 : ℂ) * hE38 + (-4 / 8 : ℂ) * hE36 + (4 / 8 : ℂ) * hE92 + (4 / 8 : ℂ) * hE87
  have hT623 : T 6 2 3 = (-1) * T 0 2 5 + 0 * T 0 5 2 := by
    linear_combination (-1) * hE41
  have hT632 : T 6 3 2 = 0 * T 0 2 5 + (-1) * T 0 5 2 := by
    linear_combination (-1) * hE42
  have hT645 : T 6 4 5 = 1 * T 0 2 5 + 0 * T 0 5 2 := by
    linear_combination (-1) * hE41 + hE29
  have hT654 : T 6 5 4 = 0 * T 0 2 5 + 1 * T 0 5 2 := by
    linear_combination (-1) * hE42 + hE30
  have hT666 : T 6 6 6 = 0 * T 0 2 5 + 0 * T 0 5 2 := by
    linear_combination (-1) * hE45 + (16 / 8 : ℂ) * hE0
  have hT667 : T 6 6 7 = 1 * T 0 2 5 + 1 * T 0 5 2 := by
    linear_combination (2 / 8 : ℂ) * hE37 + (3 / 8 : ℂ) * hE45 + (-4 / 8 : ℂ) * hE73 + (2 / 8 : ℂ) * hE8 + (4 / 8 : ℂ) * hE0 + (-4 / 8 : ℂ) * hE94 + (-1) * hE25 + (16 / 8 : ℂ) * hE52 + (4 / 8 : ℂ) * hE89 + (-4 / 8 : ℂ) * hE88 + hE21 + (2 / 8 : ℂ) * hE76 + (-12 / 8 : ℂ) * hE82 + (12 / 8 : ℂ) * hE78 + (-12 / 8 : ℂ) * hE19 + (-4 / 8 : ℂ) * hE41 + (-4 / 8 : ℂ) * hE75 + (-4 / 8 : ℂ) * hE3 + (6 / 8 : ℂ) * hE28 + (3 / 8 : ℂ) * hE27 + (-4 / 8 : ℂ) * hE91 + (4 / 8 : ℂ) * hE95 + hE18 + (-4 / 8 : ℂ) * hE90 + (-4 / 8 : ℂ) * hE80 + (4 / 8 : ℂ) * hE79 + (-4 / 8 : ℂ) * hE20 + (-4 / 8 : ℂ) * hE38 + (-4 / 8 : ℂ) * hE36 + (4 / 8 : ℂ) * hE92 + (4 / 8 : ℂ) * hE87
  have hT676 : T 6 7 6 = 1 * T 0 2 5 + 1 * T 0 5 2 := by
    linear_combination hE39 + (4 / 8 : ℂ) * hE38 + hE32 + (-2 / 8 : ℂ) * hE37 + (4 / 8 : ℂ) * hE88 + (12 / 8 : ℂ) * hE0 + (-2 / 8 : ℂ) * hE76 + (1 / 8 : ℂ) * hE45 + (-4 / 8 : ℂ) * hE87 + (-4 / 8 : ℂ) * hE95 + (-1) * hE18 + (4 / 8 : ℂ) * hE90 + (-12 / 8 : ℂ) * hE80 + (12 / 8 : ℂ) * hE79 + (-12 / 8 : ℂ) * hE20 + (4 / 8 : ℂ) * hE36 + (-4 / 8 : ℂ) * hE92 + (-4 / 8 : ℂ) * hE82 + (4 / 8 : ℂ) * hE78 + (-4 / 8 : ℂ) * hE19 + (4 / 8 : ℂ) * hE73 + (-2 / 8 : ℂ) * hE8 + (2 / 8 : ℂ) * hE28 + (1 / 8 : ℂ) * hE27 + (4 / 8 : ℂ) * hE94 + hE25 + (-16 / 8 : ℂ) * hE52 + (-4 / 8 : ℂ) * hE89 + (-1) * hE21 + (4 / 8 : ℂ) * hE41 + (4 / 8 : ℂ) * hE75 + (4 / 8 : ℂ) * hE3 + (4 / 8 : ℂ) * hE91
  have hT677 : T 6 7 7 = (-1) * T 0 2 5 + (-1) * T 0 5 2 := by
    linear_combination (-1) * hE0 + (-1) * hE48 + hE82 + (-1) * hE78 + hE19 + hE80 + (-1) * hE79 + hE20
  have hT701 : T 7 0 1 = 0 * T 0 2 5 + 1 * T 0 5 2 := by
    linear_combination (2 / 8 : ℂ) * hE0 + (4 / 8 : ℂ) * hE95 + hE87 + hE18 + (-4 / 8 : ℂ) * hE90 + (-2 / 8 : ℂ) * hE37 + (-4 / 8 : ℂ) * hE80 + (4 / 8 : ℂ) * hE79 + (-4 / 8 : ℂ) * hE20 + (-4 / 8 : ℂ) * hE38 + (-4 / 8 : ℂ) * hE36 + (4 / 8 : ℂ) * hE92 + (4 / 8 : ℂ) * hE88 + (-2 / 8 : ℂ) * hE76 + (1 / 8 : ℂ) * hE45 + (2 / 8 : ℂ) * hE1 + (1 / 8 : ℂ) * hE7 + (2 / 8 : ℂ) * hE39
  have hT710 : T 7 1 0 = 1 * T 0 2 5 + 0 * T 0 5 2 := by
    linear_combination (-4 / 8 : ℂ) * hE82 + (4 / 8 : ℂ) * hE78 + (-4 / 8 : ℂ) * hE19 + (4 / 8 : ℂ) * hE73 + (-2 / 8 : ℂ) * hE1 + (-1 / 8 : ℂ) * hE7 + (-2 / 8 : ℂ) * hE8 + (2 / 8 : ℂ) * hE0 + (2 / 8 : ℂ) * hE28 + (1 / 8 : ℂ) * hE27 + (-2 / 8 : ℂ) * hE39 + (4 / 8 : ℂ) * hE94 + hE25 + (-16 / 8 : ℂ) * hE52 + (-4 / 8 : ℂ) * hE89 + hE88 + (-1) * hE21 + (4 / 8 : ℂ) * hE41 + (4 / 8 : ℂ) * hE75 + (4 / 8 : ℂ) * hE3 + (4 / 8 : ℂ) * hE91 + (4 / 8 : ℂ) * hE87
  have hT723 : T 7 2 3 = 1 * T 0 2 5 + (-1) * T 0 5 2 := by
    linear_combination hE41 + hE75 + hE3 + (-2 / 8 : ℂ) * hE0 + hE91 + (-4 / 8 : ℂ) * hE95 + (-1) * hE18 + (4 / 8 : ℂ) * hE90 + (2 / 8 : ℂ) * hE37 + (4 / 8 : ℂ) * hE80 + (-4 / 8 : ℂ) * hE79 + (4 / 8 : ℂ) * hE20 + (4 / 8 : ℂ) * hE38 + (4 / 8 : ℂ) * hE36 + (-4 / 8 : ℂ) * hE92 + (-4 / 8 : ℂ) * hE88 + (2 / 8 : ℂ) * hE76 + (-1 / 8 : ℂ) * hE45 + (-2 / 8 : ℂ) * hE1 + (-1 / 8 : ℂ) * hE7 + (-2 / 8 : ℂ) * hE39
  have hT732 : T 7 3 2 = (-1) * T 0 2 5 + 1 * T 0 5 2 := by
    linear_combination (-2 / 8 : ℂ) * hE0 + (-1) * hE36 + hE92 + (4 / 8 : ℂ) * hE82 + (-4 / 8 : ℂ) * hE78 + (4 / 8 : ℂ) * hE19 + (-4 / 8 : ℂ) * hE73 + (2 / 8 : ℂ) * hE8 + (-2 / 8 : ℂ) * hE28 + (-1 / 8 : ℂ) * hE27 + (-4 / 8 : ℂ) * hE94 + (-1) * hE25 + (16 / 8 : ℂ) * hE52 + (4 / 8 : ℂ) * hE89 + hE21 + (-4 / 8 : ℂ) * hE41 + (-4 / 8 : ℂ) * hE75 + (-4 / 8 : ℂ) * hE3 + (-4 / 8 : ℂ) * hE91 + (-4 / 8 : ℂ) * hE87 + (2 / 8 : ℂ) * hE1 + (1 / 8 : ℂ) * hE7 + (2 / 8 : ℂ) * hE39
  have hT745 : T 7 4 5 = 0 * T 0 2 5 + (-1) * T 0 5 2 := by
    linear_combination (-2 / 8 : ℂ) * hE0 + hE91 + (-4 / 8 : ℂ) * hE95 + (-1) * hE18 + (4 / 8 : ℂ) * hE90 + (2 / 8 : ℂ) * hE37 + (4 / 8 : ℂ) * hE80 + (-4 / 8 : ℂ) * hE79 + (4 / 8 : ℂ) * hE20 + (4 / 8 : ℂ) * hE38 + (4 / 8 : ℂ) * hE36 + (-4 / 8 : ℂ) * hE92 + (-4 / 8 : ℂ) * hE88 + (2 / 8 : ℂ) * hE76 + (-1 / 8 : ℂ) * hE45 + (-2 / 8 : ℂ) * hE1 + (-1 / 8 : ℂ) * hE7 + (-2 / 8 : ℂ) * hE39
  have hT754 : T 7 5 4 = (-1) * T 0 2 5 + 0 * T 0 5 2 := by
    linear_combination (4 / 8 : ℂ) * hE82 + (-4 / 8 : ℂ) * hE78 + (4 / 8 : ℂ) * hE19 + (-4 / 8 : ℂ) * hE73 + (2 / 8 : ℂ) * hE1 + (1 / 8 : ℂ) * hE7 + (2 / 8 : ℂ) * hE8 + (-2 / 8 : ℂ) * hE0 + (-2 / 8 : ℂ) * hE28 + (-1 / 8 : ℂ) * hE27 + (2 / 8 : ℂ) * hE39 + hE92 + (-4 / 8 : ℂ) * hE94 + (-1) * hE25 + (16 / 8 : ℂ) * hE52 + (4 / 8 : ℂ) * hE89 + hE21 + (-4 / 8 : ℂ) * hE41 + (-4 / 8 : ℂ) * hE75 + (-4 / 8 : ℂ) * hE3 + (-4 / 8 : ℂ) * hE91 + (-4 / 8 : ℂ) * hE87
  have hT766 : T 7 6 6 = 1 * T 0 2 5 + 1 * T 0 5 2 := by
    linear_combination (12 / 8 : ℂ) * hE88 + (-6 / 8 : ℂ) * hE76 + (4 / 8 : ℂ) * hE1 + (2 / 8 : ℂ) * hE7 + (3 / 8 : ℂ) * hE45 + (4 / 8 : ℂ) * hE39 + (12 / 8 : ℂ) * hE87 + (2 / 8 : ℂ) * hE37 + (4 / 8 : ℂ) * hE95 + hE18 + (-4 / 8 : ℂ) * hE90 + (-4 / 8 : ℂ) * hE80 + (4 / 8 : ℂ) * hE79 + (-4 / 8 : ℂ) * hE20 + (-4 / 8 : ℂ) * hE38 + (-4 / 8 : ℂ) * hE36 + (4 / 8 : ℂ) * hE92 + (-4 / 8 : ℂ) * hE82 + (4 / 8 : ℂ) * hE78 + (-4 / 8 : ℂ) * hE19 + (4 / 8 : ℂ) * hE73 + (-2 / 8 : ℂ) * hE8 + (2 / 8 : ℂ) * hE28 + (1 / 8 : ℂ) * hE27 + (4 / 8 : ℂ) * hE94 + hE25 + (-16 / 8 : ℂ) * hE52 + (-4 / 8 : ℂ) * hE89 + (-1) * hE21 + (4 / 8 : ℂ) * hE41 + (4 / 8 : ℂ) * hE75 + (4 / 8 : ℂ) * hE3 + (4 / 8 : ℂ) * hE91
  have hT767 : T 7 6 7 = (-1) * T 0 2 5 + (-1) * T 0 5 2 := by
    linear_combination (-4 / 8 : ℂ) * hE95 + (-1) * hE87 + (-1) * hE18 + (4 / 8 : ℂ) * hE90 + (2 / 8 : ℂ) * hE37 + (4 / 8 : ℂ) * hE80 + (-4 / 8 : ℂ) * hE79 + (4 / 8 : ℂ) * hE20 + (4 / 8 : ℂ) * hE38 + (4 / 8 : ℂ) * hE36 + (-4 / 8 : ℂ) * hE92 + (-4 / 8 : ℂ) * hE88 + (2 / 8 : ℂ) * hE76 + (2 / 8 : ℂ) * hE1 + (1 / 8 : ℂ) * hE7 + (-1 / 8 : ℂ) * hE45 + (2 / 8 : ℂ) * hE39 + hE82 + (-1) * hE78 + hE19 + (-1) * hE73 + (4 / 8 : ℂ) * hE8 + (-4 / 8 : ℂ) * hE28 + (-2 / 8 : ℂ) * hE27 + (-6 / 8 : ℂ) * hE0
  have hT776 : T 7 7 6 = (-1) * T 0 2 5 + (-1) * T 0 5 2 := by
    linear_combination (-6 / 8 : ℂ) * hE0 + (4 / 8 : ℂ) * hE37 + hE80 + (-1) * hE79 + hE20 + hE38 + (-2 / 8 : ℂ) * hE1 + (-1 / 8 : ℂ) * hE7 + (-2 / 8 : ℂ) * hE39 + (4 / 8 : ℂ) * hE82 + (-4 / 8 : ℂ) * hE78 + (4 / 8 : ℂ) * hE19 + (-4 / 8 : ℂ) * hE73 + (2 / 8 : ℂ) * hE8 + (-2 / 8 : ℂ) * hE28 + (-1 / 8 : ℂ) * hE27 + (-4 / 8 : ℂ) * hE94 + (-1) * hE25 + (16 / 8 : ℂ) * hE52 + (4 / 8 : ℂ) * hE89 + (-1) * hE88 + hE21 + (4 / 8 : ℂ) * hE76 + (-2 / 8 : ℂ) * hE45 + (-4 / 8 : ℂ) * hE41 + (-4 / 8 : ℂ) * hE75 + (-4 / 8 : ℂ) * hE3 + (-4 / 8 : ℂ) * hE91 + (-4 / 8 : ℂ) * hE87
  have hT777 : T 7 7 7 = 0 * T 0 2 5 + 0 * T 0 5 2 := by
    linear_combination hE96 + hE90 + hE0 + (-4 / 8 : ℂ) * hE37 + (-1) * hE80 + hE79 + (-1) * hE20 + (-1) * hE38 + hE36 + (-1) * hE92 + hE88 + (-4 / 8 : ℂ) * hE76 + (2 / 8 : ℂ) * hE45 + hE94 + (16 / 8 : ℂ) * hE25 + (-32 / 8 : ℂ) * hE52 + (-16 / 8 : ℂ) * hE21 + hE95 + hE87 + (16 / 8 : ℂ) * hE18 + hE89 + (-1) * hE82 + hE78 + (-1) * hE19 + (-1) * hE41 + (-1) * hE75 + (-1) * hE3 + hE73 + (-4 / 8 : ℂ) * hE8 + (4 / 8 : ℂ) * hE28 + (2 / 8 : ℂ) * hE27 + (-1) * hE91
  intro a b c
  by_cases hz : slWeightSum 0 a b c = 0 ∧ slWeightSum 1 a b c = 0
  · fin_cases a <;> fin_cases b <;> fin_cases c
    all_goals norm_num [slWeightSum,slWeight] at hz
    all_goals norm_num [slTraceF] <;> first
      | simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT016
      | simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT017
      | simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT025
      | simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT052
      | simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT061
      | simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT071
      | simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT106
      | simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT107
      | simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT134
      | simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT143
      | simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT160
      | simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT170
      | simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT205
      | simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT236
      | simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT237
      | simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT250
      | simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT263
      | simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT273
      | simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT314
      | simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT326
      | simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT327
      | simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT341
      | simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT362
      | simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT372
      | simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT413
      | simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT431
      | simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT456
      | simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT457
      | simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT465
      | simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT475
      | simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT502
      | simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT520
      | simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT546
      | simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT547
      | simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT564
      | simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT574
      | simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT601
      | simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT610
      | simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT623
      | simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT632
      | simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT645
      | simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT654
      | simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT666
      | simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT667
      | simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT676
      | simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT677
      | simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT701
      | simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT710
      | simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT723
      | simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT732
      | simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT745
      | simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT754
      | simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT766
      | simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT767
      | simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT776
      | simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT777
  · have hne : slWeightSum 0 a b c ≠ 0 ∨ slWeightSum 1 a b c ≠ 0 := by tauto
    have hT : T a b c=0 := by
      rcases hne with h | h
      · exact (mul_eq_zero.mp (hcartan 0 a b c)).resolve_left (by exact_mod_cast h)
      · exact (mul_eq_zero.mp (hcartan 1 a b c)).resolve_left (by exact_mod_cast h)
    obtain ⟨hf,hr⟩ := sl_trace_weight_support a b c hne
    simp [hT,hf,hr]


abbrev M3 := Matrix (Fin 3) (Fin 3) ℂ

def slBasisC (b : Fin 8) : M3 :=
  fun i j => (slBasisEntry b.val i.val j.val:ℂ)

def slCoords (X : M3) : Fin 8 → ℂ :=
  ![X 0 1,X 1 0,X 1 2,X 2 1,X 0 2,X 2 0,X 0 0,-X 2 2]

theorem sl_basis_reconstruct (X : M3) (hX : Matrix.trace X=0) :
    X = ∑ b : Fin 8, slCoords X b • slBasisC b := by
  simp only [Matrix.trace,Matrix.diag,Fin.sum_univ_three] at hX
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [slCoords,slBasisC,slBasisEntry,Fin.sum_univ_succ,Matrix.sum_apply,Matrix.smul_apply] <;>
    linear_combination hX

theorem sl_basis_commutator (r b : Fin 8) :
    slBasisC r * slBasisC b - slBasisC b * slBasisC r =
      ∑ a : Fin 8, (slAd r.val b.val a.val:ℂ) • slBasisC a := by
  ext i j
  have h := sl_commutator_table r b i j
  simp_rw [sumN_eq_sum_fin] at h
  have hc := congrArg (fun z : ℤ => (z:ℂ)) h
  push_cast at hc
  simpa [slBasisC,Matrix.sub_apply,Matrix.mul_apply,Matrix.sum_apply,
    Matrix.smul_apply,Finset.sum_sub_distrib] using hc

theorem sl_basis_trace (a b c : Fin 8) :
    Matrix.trace (slBasisC a * slBasisC b * slBasisC c) =
      (slTraceF a.val b.val c.val:ℂ) := by
  have h := sl_trace_table a b c
  simp_rw [sumN_eq_sum_fin] at h
  have hc := congrArg (fun z : ℤ => (z:ℂ)) h
  push_cast at hc
  symm
  calc
    _ = ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      (slBasisC a i j) * (slBasisC b j k) * (slBasisC c k i) := hc
    _ = _ := by
      simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]

theorem sl_basis_cartan (k : Fin 2) (b : Fin 8) :
    let r : Fin 8 := ⟨k.val+6,by omega⟩
    slBasisC r * slBasisC b - slBasisC b * slBasisC r =
      (slWeight k.val b.val:ℂ) • slBasisC b := by
  dsimp
  rw [sl_basis_commutator]
  simp only [sl_cartan_table]
  simp [apply_ite,ite_smul]

abbrev CubicLinear := M3 →ₗ[ℂ] M3 →ₗ[ℂ] M3 →ₗ[ℂ] ℂ

/-- Genuine matrix Lie-invariant trilinear forms, on the eight explicit
basis vectors. This theorem derives the root and Cartan constraints
from infinitesimal conjugation invariance rather than assuming them. -/
theorem sl_matrix_invariant_basis (T : CubicLinear)
    (hinv : ∀ X A B C : M3,
      T (X*A-A*X) B C + T A (X*B-B*X) C + T A B (X*C-C*X)=0) :
    ∀ a b c : Fin 8,
      T (slBasisC a) (slBasisC b) (slBasisC c) =
        Matrix.trace (slBasisC a*slBasisC b*slBasisC c) *
          T (slBasisC 0) (slBasisC 2) (slBasisC 5) +
        Matrix.trace (slBasisC a*slBasisC c*slBasisC b) *
          T (slBasisC 0) (slBasisC 5) (slBasisC 2) := by
  let t : Fin 8 → Fin 8 → Fin 8 → ℂ :=
    fun a b c => T (slBasisC a) (slBasisC b) (slBasisC c)
  have hcartan : ∀ k : Fin 2, ∀ a b c : Fin 8,
      (slWeightSum k.val a b c:ℂ)*t a b c=0 := by
    intro k a b c
    let r : Fin 8 := ⟨k.val+6,by omega⟩
    have h := hinv (slBasisC r) (slBasisC a) (slBasisC b) (slBasisC c)
    have ha := sl_basis_cartan k a
    have hb := sl_basis_cartan k b
    have hc := sl_basis_cartan k c
    change slBasisC r*slBasisC a-slBasisC a*slBasisC r =
      (slWeight k.val a.val:ℂ) • slBasisC a at ha
    change slBasisC r*slBasisC b-slBasisC b*slBasisC r =
      (slWeight k.val b.val:ℂ) • slBasisC b at hb
    change slBasisC r*slBasisC c-slBasisC c*slBasisC r =
      (slWeight k.val c.val:ℂ) • slBasisC c at hc
    rw [ha,hb,hc] at h
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul] at h
    simp only [slWeightSum,Int.cast_add,t]
    linear_combination h
  have hroot : ∀ r : Fin 4, ∀ a b c : Fin 8, slDeriv t r a b c=0 := by
    intro r a b c
    let R : Fin 8 := ⟨r.val,by omega⟩
    have h := hinv (slBasisC R) (slBasisC a) (slBasisC b) (slBasisC c)
    rw [sl_basis_commutator,sl_basis_commutator,sl_basis_commutator] at h
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul] at h
    exact h
  intro a b c
  rw [sl_basis_trace,sl_basis_trace]
  exact sl_cubic_invariant_classification t hcartan hroot a b c

end QutritWernerHolevo
