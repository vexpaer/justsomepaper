import SpectralBridge

namespace BarryKevrekidis.Spectral

open BigOperators

noncomputable section
set_option maxHeartbeats 4000000

/-- The Möbius coordinate maps positive radii into (-1,1). -/
def gramCoordinate (r : ℝ) : ℝ := (r-1)/(r+1)

theorem gramCoordinate_abs_lt_one (r : ℝ) (hr : 0 < r) :
    |gramCoordinate r| < 1 := by
  unfold gramCoordinate
  apply abs_lt.mpr
  have h : 0 < r+1 := by linarith
  constructor
  · apply (lt_div_iff₀ h).2
    linarith
  · apply (div_lt_iff₀ h).2
    linarith

theorem gramCoordinate_injective (p q : ℝ) (hp : 0 < p) (hq : 0 < q)
    (h : gramCoordinate p=gramCoordinate q) : p=q := by
  unfold gramCoordinate at h
  have hp' : p+1 ≠ 0 := by linarith
  have hq' : q+1 ≠ 0 := by linarith
  field_simp [hp',hq'] at h
  nlinarith only [h]

theorem squared_geometric_hasSum (z : ℝ) (hz : |z| < 1) :
    HasSum (fun k : ℕ => ((k:ℝ)+1)*z^k) (1/(1-z)^2) := by
  have hn : ‖z‖ < 1 := by simpa only [Real.norm_eq_abs] using hz
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one hn).add
    (hasSum_geometric_of_norm_lt_one hn)
  have hne : 1-z ≠ 0 := by
    have hh := (abs_lt.mp hz).2
    linarith
  convert h using 1
  · funext k
    ring
  · field_simp [hne] <;> ring

/-- Cauchy kernel is an absolutely summable positive Gram expansion.
This avoids integration and differentiating a family of exponentials. -/
theorem cauchy_pair_hasSum (p q a b : ℝ) (hp : 0 < p) (hq : 0 < q) :
    HasSum (fun k : ℕ => 4*((k:ℝ)+1)*
      (a/(p+1)^2*(gramCoordinate p)^k)*
      (b/(q+1)^2*(gramCoordinate q)^k)) (a*b/(p+q)^2) := by
  let z := gramCoordinate p
  let w := gramCoordinate q
  have hz := gramCoordinate_abs_lt_one p hp
  have hw := gramCoordinate_abs_lt_one q hq
  have hzw : |z*w| < 1 := by
    rw [abs_mul]
    have h1 : |z| < 1 := hz
    have h2 : |w| < 1 := hw
    calc
      |z| * |w| ≤ 1 * |w| := mul_le_mul_of_nonneg_right h1.le (abs_nonneg _)
      _ < 1 := by simpa using h2
  have h := (squared_geometric_hasSum (z*w) hzw).mul_left
    (4*(a/(p+1)^2)*(b/(q+1)^2))
  have hp' : p+1 ≠ 0 := by linarith
  have hq' : q+1 ≠ 0 := by linarith
  have hs : p+q ≠ 0 := (add_pos hp hq).ne'
  have he : 1-z*w=2*(p+q)/((p+1)*(q+1)) := by
    dsimp [z,w,gramCoordinate]
    field_simp [hp',hq'] <;> ring
  convert h using 1
  · funext k
    change 4*((k:ℝ)+1)*(a/(p+1)^2*z^k)*(b/(q+1)^2*w^k) =
      4*(a/(p+1)^2)*(b/(q+1)^2)*(((k:ℝ)+1)*(z*w)^k)
    rw [mul_pow]
    ring
  · rw [he]
    field_simp [hp',hq',hs] <;> ring

private theorem hasSum_finset_real {ι : Type*} (s : Finset ι)
    (f : ι → ℕ → ℝ) (a : ι → ℝ) (h : ∀ i ∈ s, HasSum (f i) (a i)) :
    HasSum (fun k => ∑ i ∈ s, f i k) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have ha := h i (Finset.mem_insert_self _ _)
    have hb := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.sum_insert hi] using ha.add hb

def gramMoment {n : ℕ} (r v : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ i, (v i/(r i+1)^2)*(gramCoordinate (r i))^k

theorem cauchy_quadratic_hasSum {n : ℕ} (r v : Fin n → ℝ)
    (hr : ∀ i, 0 < r i) :
    HasSum (fun k : ℕ => 4*((k:ℝ)+1)*(gramMoment r v k)^2)
      (∑ i, ∑ j, v i*v j/(r i+r j)^2) := by
  let f := fun (i j : Fin n) (k : ℕ) =>
    4*((k:ℝ)+1)*(v i/(r i+1)^2*(gramCoordinate (r i))^k)*
      (v j/(r j+1)^2*(gramCoordinate (r j))^k)
  have h := hasSum_finset_real (Finset.univ : Finset (Fin n))
    (fun i k => ∑ j, f i j k)
    (fun i => ∑ j, v i*v j/(r i+r j)^2)
    (fun i _ => hasSum_finset_real Finset.univ (f i)
      (fun j => v i*v j/(r i+r j)^2)
      (fun j _ => cauchy_pair_hasSum (r i) (r j) (v i) (v j) (hr i) (hr j)))
  convert h using 1
  funext k
  unfold gramMoment
  rw [pow_two,Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  unfold f
  ring

theorem cauchy_gram_nonneg {n : ℕ} (r v : Fin n → ℝ)
    (hr : ∀ i, 0 < r i) :
    0 ≤ ∑ i, ∑ j, v i*v j/(r i+r j)^2 := by
  rw [← (cauchy_quadratic_hasSum r v hr).tsum_eq]
  apply tsum_nonneg
  intro k
  positivity

/-- Strict positive definiteness of the actual reciprocal-square Cauchy
Gram matrix. Vandermonde invertibility supplies a nonzero series moment. -/
theorem cauchy_gram_pos {n : ℕ} (r v : Fin n → ℝ)
    (hr : ∀ i, 0 < r i) (hinj : Function.Injective r) (hv : v ≠ 0) :
    0 < ∑ i, ∑ j, v i*v j/(r i+r j)^2 := by
  let z := fun i => gramCoordinate (r i)
  let a := fun i => v i/(r i+1)^2
  have hz : Function.Injective z := by
    intro i j hij
    exact hinj (gramCoordinate_injective _ _ (hr i) (hr j) hij)
  have hm : ∃ k : Fin n, gramMoment r v k.val ≠ 0 := by
    by_contra! h
    have ha : a=0 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hz h
    apply hv
    funext i
    have hi : a i=0 := congrFun ha i
    change v i/(r i+1)^2=0 at hi
    have hn : (r i+1)^2 ≠ 0 := pow_ne_zero _ (by linarith [hr i])
    exact (div_eq_zero_iff.mp hi).resolve_right hn
  obtain ⟨k,hk⟩ := hm
  have hsum := cauchy_quadratic_hasSum r v hr
  have hn (j : ℕ) : 0 ≤ 4*((j:ℝ)+1)*(gramMoment r v j)^2 := by positivity
  have hp : 0 < 4*((k.val:ℝ)+1)*(gramMoment r v k.val)^2 :=
    mul_pos (by positivity) (sq_pos_of_ne_zero hk)
  have hle := hsum.summable.sum_le_tsum ({k.val}:Finset ℕ) (fun j _ => hn j)
  rw [Finset.sum_singleton,hsum.tsum_eq] at hle
  exact hp.trans_le hle

theorem signed_cauchy_gram_pos {n : ℕ} (r v s : Fin n → ℝ)
    (hr : ∀ i, 0 < r i) (hinj : Function.Injective r) (hv : v ≠ 0)
    (hs : ∀ i, s i ≠ 0) :
    0 < ∑ i, ∑ j, s i*s j*v i*v j/(r i+r j)^2 := by
  let a := fun i => s i*v i
  have ha : a ≠ 0 := by
    intro he
    apply hv
    funext i
    have h : s i*v i=0 := congrFun he i
    exact (mul_eq_zero.mp h).resolve_left (hs i)
  have hp := cauchy_gram_pos r a hr hinj ha
  convert hp using 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  unfold a
  ring

end
end BarryKevrekidis.Spectral
