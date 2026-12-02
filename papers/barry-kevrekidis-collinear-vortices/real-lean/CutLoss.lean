import CutSeries

namespace BarryKevrekidis.Spectral
open BigOperators
noncomputable section
set_option maxHeartbeats 4000000

def cutDelta (u : ℕ → ℝ) (k : ℕ) : ℝ := u (k+1)-u k

/-- The distances are extended constantly beyond the finite tail, or set
to 1 for an empty tail; this does not change the actual finite sums. -/
def leftDistance (u : ℕ → ℝ) (k j : ℕ) : ℝ :=
  if k=0 then 1 else u k-u (k-1-j)

def rightDistance (u : ℕ → ℝ) (m k j : ℕ) : ℝ :=
  if m ≤ k+2 then 1 else u (min (k+2+j) (m-1))-u (k+1)

private theorem weak_order (m : ℕ) (u : ℕ → ℝ)
    (hu : ∀ i j, i < j → j < m → u i < u j)
    (i j : ℕ) (hij : i ≤ j) (hj : j < m) : u i ≤ u j := by
  rcases eq_or_lt_of_le hij with h | h
  · rw [h]
  · exact (hu i j h hj).le

theorem leftDistance_mono (m : ℕ) (u : ℕ → ℝ) (k : ℕ)
    (hk : k+1 < m) (hu : ∀ i j, i < j → j < m → u i < u j) :
    Monotone (leftDistance u k) := by
  intro i j hij
  by_cases h0 : k=0
  · simp [leftDistance,h0]
  · simp only [leftDistance,if_neg h0]
    have h := weak_order m u hu (k-1-j) (k-1-i) (by omega) (by omega)
    linarith

theorem leftDistance_pos (m : ℕ) (u : ℕ → ℝ) (k : ℕ)
    (hk : k+1 < m) (hu : ∀ i j, i < j → j < m → u i < u j) :
    0 < leftDistance u k 0 := by
  unfold leftDistance
  split
  · norm_num
  · exact sub_pos.mpr (hu _ _ (by omega) (by omega))

theorem rightDistance_mono (m : ℕ) (u : ℕ → ℝ) (k : ℕ)
    (hk : k+1 < m) (hu : ∀ i j, i < j → j < m → u i < u j) :
    Monotone (rightDistance u m k) := by
  intro i j hij
  by_cases h0 : m≤k+2
  · simp [rightDistance,h0]
  · simp only [rightDistance,if_neg h0]
    have hm : min (k+2+i) (m-1) ≤ min (k+2+j) (m-1) :=
      min_le_min (by omega) le_rfl
    have hb : min (k+2+j) (m-1) < m := by
      have h := min_le_right (k+2+j) (m-1)
      omega
    linarith [weak_order m u hu _ _ hm hb]

theorem rightDistance_pos (m : ℕ) (u : ℕ → ℝ) (k : ℕ)
    (hk : k+1 < m) (hu : ∀ i j, i < j → j < m → u i < u j) :
    0 < rightDistance u m k 0 := by
  unfold rightDistance
  split
  · norm_num
  · rw [Nat.add_zero, min_eq_left (by omega)]
    exact sub_pos.mpr (hu _ _ (by omega) (by omega))

theorem oddDecay_add (z d : ℝ) (n : ℕ) :
    oddDecay (z+d) n = oddDecay z n*oddDecay d n := by
  unfold oddDecay
  rw [← Real.exp_add]
  congr 1
  ring

private theorem hasSum_finite_range (m : ℕ) (f : ℕ → ℕ → ℝ) (s : ℕ → ℝ)
    (h : ∀ i < m, HasSum (f i) (s i)) :
    HasSum (fun n => ∑ i ∈ Finset.range m, f i n) (∑ i ∈ Finset.range m, s i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hh := ih (fun i hi => h i (by omega))
    have hl := h m (by omega)
    simpa only [Finset.sum_range_succ] using hh.add hl

/-- Summing a finite alternating distance tail and its shifted copy. -/
theorem tail_csch_hasSum (m : ℕ) (dist : ℕ → ℝ) (delta : ℝ)
    (hd : 0 < delta) (hp : ∀ i < m, 0 < dist i) :
    HasSum (fun n => (1+oddDecay delta n)*distanceTail m dist n)
      (∑ i ∈ Finset.range m, (-1:ℝ)^i*
        (1/(2*Real.sinh (dist i))+1/(2*Real.sinh (dist i+delta)))) := by
  have h := hasSum_finite_range m
    (fun i n => (-1:ℝ)^i*(oddDecay (dist i) n+oddDecay (dist i+delta) n))
    (fun i => (-1:ℝ)^i*(1/(2*Real.sinh (dist i))+
      1/(2*Real.sinh (dist i+delta))))
    (fun i hi => ((oddDecay_hasSum _ (hp i hi)).add
      (oddDecay_hasSum _ (add_pos (hp i hi) hd))).mul_left ((-1:ℝ)^i))
  convert h using 1
  funext n
  unfold distanceTail
  rw [altTail_eq_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [oddDecay_add]
  ring

def cschTail (m : ℕ) (dist : ℕ → ℝ) (delta : ℝ) : ℝ :=
  ∑ i ∈ Finset.range m, (-1:ℝ)^i*
    (1/Real.sinh (dist i)+1/Real.sinh (dist i+delta))

theorem cschTail_halves (m : ℕ) (dist : ℕ → ℝ) (delta : ℝ) :
    (∑ i ∈ Finset.range m, (-1:ℝ)^i*
        (1/(2*Real.sinh (dist i))+1/(2*Real.sinh (dist i+delta)))) =
      (1/2:ℝ)*cschTail m dist delta := by
  unfold cschTail
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem cutA_hasSum (delta : ℝ) (m l : ℕ) (left right : ℕ → ℝ)
    (hd : 0 < delta) (hl : ∀ i < m, 0 < left i) (hr : ∀ i < l, 0 < right i) :
    HasSum (cutA delta (distanceTail m left) (distanceTail l right))
      (Real.sinh delta*(cschTail m left delta+cschTail l right delta)) := by
  have h1 := tail_csch_hasSum m left delta hd hl
  have h2 := tail_csch_hasSum l right delta hd hr
  rw [cschTail_halves] at h1 h2
  have h := (h1.add h2).mul_left (2*Real.sinh delta)
  convert h using 1
  · funext n
    unfold cutA
    simp only [Pi.add_apply]
    ring
  · ring

def hyperForce (m : ℕ) (u : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m, (-1:ℝ)^(i+j)/Real.sinh (u j-u i)

def adjacentKernel (u : ℕ → ℝ) (k j : ℕ) : ℝ :=
  (-1:ℝ)^(k+1+j)/Real.sinh (u j-u (k+1))-
    (-1:ℝ)^(k+j)/Real.sinh (u j-u k)

private theorem next_sign (k j : ℕ) :
    (-1:ℝ)^(k+1+j) = -((-1:ℝ)^(k+j)) := by
  rw [show k+1+j=k+j+1 by omega, pow_succ]
  ring

private theorem even_sign (k : ℕ) : (-1:ℝ)^(k+k)=1 := by
  rw [show k+k=2*k by omega,pow_mul]
  norm_num

theorem adjacent_left_kernel (u : ℕ → ℝ) (k j : ℕ) (hj : j < k) :
    adjacentKernel u k (k-1-j) =
      -((-1:ℝ)^j*(1/Real.sinh (leftDistance u k j)+
        1/Real.sinh (leftDistance u k j+cutDelta u k))) := by
  have hs : (-1:ℝ)^(k+(k-1-j)) = -((-1:ℝ)^j) := by
    rw [show k+(k-1-j)=j+1+2*(k-1-j) by omega,pow_add,pow_mul,pow_succ]
    norm_num
    <;> ring
  have h1 : u (k-1-j)-u (k+1) = -(leftDistance u k j+cutDelta u k) := by
    simp [leftDistance, cutDelta, show k≠0 by omega]
    ring
  have h2 : u (k-1-j)-u k = -leftDistance u k j := by
    simp [leftDistance, show k≠0 by omega]
    ring
  unfold adjacentKernel
  rw [next_sign,hs,h1,h2,Real.sinh_neg,Real.sinh_neg]
  simp only [div_neg,neg_neg]
  ring

theorem adjacent_right_kernel (m : ℕ) (u : ℕ → ℝ) (k j : ℕ)
    (hj : j < m-(k+2)) :
    adjacentKernel u k (k+2+j) =
      -((-1:ℝ)^j*(1/Real.sinh (rightDistance u m k j)+
        1/Real.sinh (rightDistance u m k j+cutDelta u k))) := by
  have hs : (-1:ℝ)^(k+(k+2+j)) = (-1:ℝ)^j := by
    rw [show k+(k+2+j)=j+2*(k+1) by omega,pow_add,pow_mul]
    norm_num
  have h1 : u (k+2+j)-u (k+1) = rightDistance u m k j := by
    simp [rightDistance, show ¬m≤k+2 by omega, min_eq_left (by omega : k+2+j ≤ m-1)]
  have h2 : u (k+2+j)-u k = rightDistance u m k j+cutDelta u k := by
    rw [← h1]
    unfold cutDelta
    ring
  unfold adjacentKernel
  rw [next_sign,hs,h1,h2]
  ring

theorem adjacent_kernel_at_left (u : ℕ → ℝ) (k : ℕ) :
    adjacentKernel u k k = 1/Real.sinh (cutDelta u k) := by
  unfold adjacentKernel cutDelta
  rw [next_sign,even_sign, show u k-u (k+1)=-(u (k+1)-u k) by ring, Real.sinh_neg]
  simp

theorem adjacent_kernel_at_right (u : ℕ → ℝ) (k : ℕ) :
    adjacentKernel u k (k+1) = 1/Real.sinh (cutDelta u k) := by
  unfold adjacentKernel cutDelta
  rw [show k+1+(k+1)=(k+1)+(k+1) by omega,even_sign,
    show k+(k+1)=k+k+1 by omega,pow_succ,even_sign]
  simp

private theorem range_split_cut (m k : ℕ) (hk : k+1 < m) (f : ℕ → ℝ) :
    (∑ j ∈ Finset.range m, f j) =
      (∑ j ∈ Finset.range k, f (k-1-j))+f k+f (k+1)+
        ∑ j ∈ Finset.range (m-(k+2)), f (k+2+j) := by
  calc
    _ = (∑ j ∈ Finset.range (k+2), f j)+
        ∑ j ∈ Finset.range (m-(k+2)), f (k+2+j) := by
      rw [← Finset.sum_range_add, show k+2+(m-(k+2))=m by omega]
    _ = _ := by
      rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_reflect]

/-- Exact adjacent subtraction of the finite hyperbolic force equations. -/
theorem hyperForce_adjacent (m : ℕ) (u : ℕ → ℝ) (k : ℕ) (hk : k+1 < m) :
    hyperForce m u (k+1)-hyperForce m u k =
      2/Real.sinh (cutDelta u k)-cschTail k (leftDistance u k) (cutDelta u k)-
        cschTail (m-(k+2)) (rightDistance u m k) (cutDelta u k) := by
  unfold hyperForce
  rw [← Finset.sum_sub_distrib]
  change (∑ j ∈ Finset.range m, adjacentKernel u k j) = _
  rw [range_split_cut m k hk,adjacent_kernel_at_left,adjacent_kernel_at_right]
  have hl : (∑ j ∈ Finset.range k, adjacentKernel u k (k-1-j)) =
      -cschTail k (leftDistance u k) (cutDelta u k) := by
    unfold cschTail
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    exact adjacent_left_kernel u k j (Finset.mem_range.mp hj)
  have hr : (∑ j ∈ Finset.range (m-(k+2)), adjacentKernel u k (k+2+j)) =
      -cschTail (m-(k+2)) (rightDistance u m k) (cutDelta u k) := by
    unfold cschTail
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    exact adjacent_right_kernel m u k j (Finset.mem_range.mp hj)
  rw [hl,hr]
  ring

/-- The equilibrium loss bound used in the uniform cut estimate.
The input t,u are the folded coordinates satisfying the finite hyperbolic
equations, proved for the actual vortex model in EvenFold.lean. -/
theorem cutA_lt_two_of_folded_equations (m : ℕ) (u t : ℕ → ℝ) (k : ℕ)
    (hk : k+1 < m) (hu : ∀ i j, i < j → j < m → u i < u j)
    (ht : t k < t (k+1))
    (heq : ∀ i < m, t i = 1/2+hyperForce m u i) :
    (∑' n, cutA (cutDelta u k) (distanceTail k (leftDistance u k))
      (distanceTail (m-(k+2)) (rightDistance u m k)) n) < 2 := by
  have hd : 0 < cutDelta u k := sub_pos.mpr (hu _ _ (by omega) hk)
  have hleft := leftDistance_pos m u k hk hu
  have hright := rightDistance_pos m u k hk hu
  have hl := leftDistance_mono m u k hk hu
  have hr := rightDistance_mono m u k hk hu
  have hsum := cutA_hasSum (cutDelta u k) k (m-(k+2)) (leftDistance u k)
    (rightDistance u m k) hd
    (fun i _ => hleft.trans_le (hl (Nat.zero_le i)))
    (fun i _ => hright.trans_le (hr (Nat.zero_le i)))
  rw [hsum.tsum_eq]
  have hdiff := hyperForce_adjacent m u k hk
  have h1 := heq k (by omega)
  have h2 := heq (k+1) hk
  have hpos := Real.sinh_pos_iff.mpr hd
  have h := calc
    t (k+1)-t k = hyperForce m u (k+1)-hyperForce m u k := by linarith
    _ = _ := hdiff
  have hn : Real.sinh (cutDelta u k) ≠ 0 := hpos.ne'
  have hmul : Real.sinh (cutDelta u k)*(2/Real.sinh (cutDelta u k))=2 := by
    field_simp [hn]
  have hh := congrArg (fun a : ℝ => Real.sinh (cutDelta u k)*a) h
  change Real.sinh (cutDelta u k)*(t (k+1)-t k) = _ at hh
  rw [mul_sub,mul_sub,hmul] at hh
  have hp := mul_pos hpos (sub_pos.mpr ht)
  nlinarith only [hh,hp]

/-- Extend the finite positive-half coordinates to natural-number indexing.
Only the values with k<m are used by the physical cut theorem. -/
def naturalRadius {m : ℕ} (x : Fin (m+m) → ℝ) (k : ℕ) : ℝ :=
  if h : k<m then radiusAt x ⟨k,h⟩ else 1

def naturalLogRadius {m : ℕ} (x : Fin (m+m) → ℝ) (k : ℕ) : ℝ :=
  Real.log (naturalRadius x k)

theorem naturalRadius_apply {m : ℕ} (x : Fin (m+m) → ℝ) (i : Fin m) :
    naturalRadius x i.val = radiusAt x i := by
  simp [naturalRadius, i.isLt]

theorem naturalRadius_pos {m : ℕ} (x : Fin (m+m) → ℝ)
    (hx : RealModel.Equilibrium x) (i : ℕ) :
    0 < naturalRadius x i := by
  have hs := RealModel.symmetric_of_antimonotone
    (RealModel.force_antimonotone (m+m)) hx
  unfold naturalRadius
  split
  · exact radiusAt_pos x hx.1 hs _
  · norm_num

theorem naturalRadius_strict {m : ℕ} (x : Fin (m+m) → ℝ)
    (hx : RealModel.Equilibrium x) (i j : ℕ) (hij : i < j) (hj : j < m) :
    naturalRadius x i < naturalRadius x j := by
  have hi : i<m := by omega
  simp only [naturalRadius,dif_pos hi,dif_pos hj]
  exact radiusAt_strictMono x hx.1
    (show (⟨i,hi⟩ : Fin m) < ⟨j,hj⟩ from hij)

theorem naturalLogRadius_strict {m : ℕ} (x : Fin (m+m) → ℝ)
    (hx : RealModel.Equilibrium x) (i j : ℕ) (hij : i < j) (hj : j < m) :
    naturalLogRadius x i < naturalLogRadius x j :=
  Real.log_lt_log (naturalRadius_pos x hx i) (naturalRadius_strict x hx i j hij hj)

theorem natural_folded_equilibrium {m : ℕ} (x : Fin (m+m) → ℝ)
    (hx : RealModel.Equilibrium x) (i : ℕ) (hi : i < m) :
    (naturalRadius x i)^2 = 1/2+hyperForce m (naturalLogRadius x) i := by
  let a : Fin m := ⟨i,hi⟩
  have h := folded_equilibrium_hyperbolic x hx a
  calc
    (naturalRadius x i)^2 = (radiusAt x a)^2 := by simp [naturalRadius,hi,a]
    _ = _ := h
    _ = _ := by
      unfold hyperForce
      rw [← Fin.sum_univ_eq_sum_range
        (fun j : ℕ => (-1:ℝ)^(i+j)/Real.sinh
          (naturalLogRadius x j-naturalLogRadius x i)) m]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      have ha : naturalRadius x i = radiusAt x a := by simp [naturalRadius,hi,a]
      simp only [naturalLogRadius,naturalRadius_apply,ha,a]

/-- The scalar loss bound A<2 is now derived from the actual full
even-dimensional reciprocal-force equilibrium, not postulated. -/
theorem actual_even_cut_loss_lt_two {m : ℕ} (x : Fin (m+m) → ℝ)
    (hx : RealModel.Equilibrium x) (k : ℕ) (hk : k+1<m) :
    (∑' n, cutA (cutDelta (naturalLogRadius x) k)
      (distanceTail k (leftDistance (naturalLogRadius x) k))
      (distanceTail (m-(k+2)) (rightDistance (naturalLogRadius x) m k)) n) < 2 := by
  apply cutA_lt_two_of_folded_equations m (naturalLogRadius x)
    (fun i => (naturalRadius x i)^2) k hk
    (naturalLogRadius_strict x hx)
  · have h := naturalRadius_strict x hx k (k+1) (by omega) hk
    have hp := naturalRadius_pos x hx k
    have hq := naturalRadius_pos x hx (k+1)
    nlinarith [mul_pos (sub_pos.mpr h) (add_pos hp hq)]
  · exact natural_folded_equilibrium x hx

/-- The analytic cut comparison at each actual even equilibrium.
Only the remaining identification of these series with residue edge weights
and the folded Laplacian flux is needed to convert this to a spectral theorem. -/
theorem actual_even_cut_series_comparison {m : ℕ} (x : Fin (m+m) → ℝ)
    (hx : RealModel.Equilibrium x) (k : ℕ) (hk : k+1<m) :
    Real.exp (-(11/16:ℝ)) <
      Real.exp (-(∑' n, cutB (cutDelta (naturalLogRadius x) k)
        (distanceTail k (leftDistance (naturalLogRadius x) k))
        (distanceTail (m-(k+2)) (rightDistance (naturalLogRadius x) m k)) n))/
      (∑' n, cutZ (cutDelta (naturalLogRadius x) k)
        (distanceTail k (leftDistance (naturalLogRadius x) k))
        (distanceTail (m-(k+2)) (rightDistance (naturalLogRadius x) m k)) n) := by
  let u := naturalLogRadius x
  have hu := naturalLogRadius_strict x hx
  have hd : 0 < cutDelta u k := sub_pos.mpr (hu k (k+1) (by omega) hk)
  exact cut_comparison_of_distances (cutDelta u k) k (m-(k+2))
    (leftDistance u k) (rightDistance u m k) hd
    (leftDistance_mono m u k hk hu) (rightDistance_mono m u k hk hu)
    (leftDistance_pos m u k hk hu) (rightDistance_pos m u k hk hu)
    (actual_even_cut_loss_lt_two x hx k hk)

theorem oddDecay_zero (n : ℕ) : oddDecay 0 n = 1 := by
  simp [oddDecay]

/-- Restore the zero-distance endpoint to an alternating left tail. -/
theorem left_full_decay_sum (u : ℕ → ℝ) (k n : ℕ) :
    1-distanceTail k (leftDistance u k) n =
      ∑ i ∈ Finset.range (k+1), (-1:ℝ)^i*oddDecay (u k-u (k-i)) n := by
  rw [Finset.sum_range_succ']
  simp only [Nat.sub_zero, sub_self, oddDecay_zero, pow_zero, one_mul]
  unfold distanceTail
  rw [altTail_eq_sum]
  have h : (∑ i ∈ Finset.range k, (-1:ℝ)^(i+1)*oddDecay (u k-u (k-(i+1))) n) =
      -(∑ i ∈ Finset.range k, (-1:ℝ)^i*oddDecay (leftDistance u k i) n) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hii := Finset.mem_range.mp hi
    rw [leftDistance, if_neg (by omega : k≠0), show k-(i+1)=k-1-i by omega,pow_succ]
    ring
  rw [h]
  ring

theorem right_full_decay_sum (m : ℕ) (u : ℕ → ℝ) (k n : ℕ)
    (hk : k+1<m) :
    1-distanceTail (m-(k+2)) (rightDistance u m k) n =
      ∑ j ∈ Finset.range (m-(k+1)), (-1:ℝ)^j*
        oddDecay (u (k+1+j)-u (k+1)) n := by
  rw [show m-(k+1)=m-(k+2)+1 by omega, Finset.sum_range_succ']
  simp only [Nat.add_zero, sub_self, oddDecay_zero, pow_zero, one_mul]
  unfold distanceTail
  rw [altTail_eq_sum]
  have h : (∑ i ∈ Finset.range (m-(k+2)), (-1:ℝ)^(i+1)*
        oddDecay (u (k+1+(i+1))-u (k+1)) n) =
      -(∑ i ∈ Finset.range (m-(k+2)), (-1:ℝ)^i*
        oddDecay (rightDistance u m k i) n) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hii := Finset.mem_range.mp hi
    rw [rightDistance, if_neg (by omega : ¬m≤k+2),
      min_eq_left (by omega : k+2+i≤m-1),
      show k+1+(i+1)=k+2+i by omega,pow_succ]
    ring
  rw [h]
  ring

def cutCrossCsch (m : ℕ) (u : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k+1), ∑ j ∈ Finset.range (m-(k+1)),
    (-1:ℝ)^(i+j)/Real.sinh (u (k+1+j)-u (k-i))

/-- The normalized flux Z is the exact finite cross-cut hyperbolic sum. -/
theorem cutZ_hasSum_cross (m : ℕ) (u : ℕ → ℝ) (k : ℕ)
    (hk : k+1<m) (hu : ∀ i j, i<j → j<m → u i<u j) :
    HasSum (cutZ (cutDelta u k) (distanceTail k (leftDistance u k))
      (distanceTail (m-(k+2)) (rightDistance u m k)))
      (Real.sinh (cutDelta u k)*cutCrossCsch m u k) := by
  have h := hasSum_finite_range (k+1)
    (fun i n => ∑ j ∈ Finset.range (m-(k+1)),
      (-1:ℝ)^(i+j)*oddDecay (u (k+1+j)-u (k-i)) n)
    (fun i => ∑ j ∈ Finset.range (m-(k+1)),
      (-1:ℝ)^(i+j)*(1/(2*Real.sinh (u (k+1+j)-u (k-i)))))
    (fun i hi => hasSum_finite_range (m-(k+1))
      (fun j n => (-1:ℝ)^(i+j)*oddDecay (u (k+1+j)-u (k-i)) n)
      (fun j => (-1:ℝ)^(i+j)*(1/(2*Real.sinh (u (k+1+j)-u (k-i)))))
      (fun j hj => (oddDecay_hasSum _
        (sub_pos.mpr (hu _ _ (by omega) (by omega)))).mul_left ((-1:ℝ)^(i+j))))
  have hh := h.mul_left (2*Real.sinh (cutDelta u k))
  convert hh using 1
  · funext n
    unfold cutZ cutMass
    rw [left_full_decay_sum,right_full_decay_sum m u k n hk]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [show u (k+1+j)-u (k-i)=cutDelta u k+(u k-u (k-i))+
        (u (k+1+j)-u (k+1)) by unfold cutDelta; ring,
      oddDecay_add,oddDecay_add,pow_add]
    ring
  · unfold cutCrossCsch
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring

private def hyperKernel (u : ℕ → ℝ) (i j : ℕ) : ℝ :=
  (-1:ℝ)^(i+j)/Real.sinh (u j-u i)

private theorem hyperKernel_swap (u : ℕ → ℝ) (i j : ℕ) :
    hyperKernel u i j = -hyperKernel u j i := by
  unfold hyperKernel
  rw [show u j-u i=-(u i-u j) by ring, Real.sinh_neg,div_neg,Nat.add_comm i j]

private theorem hyperKernel_internal_zero (u : ℕ → ℝ) (k : ℕ) :
    ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k, hyperKernel u i j = 0 := by
  have h : (∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k, hyperKernel u i j) =
      -(∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k, hyperKernel u i j) := by
    calc
      _ = ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k, hyperKernel u j i := Finset.sum_comm
      _ = _ := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro j _
        exact hyperKernel_swap u j i
  linarith

/-- Internal interactions cancel exactly; only the cross-cut terms remain. -/
theorem hyperForce_prefix (m : ℕ) (u : ℕ → ℝ) (k : ℕ) (hk : k+1<m) :
    ∑ i ∈ Finset.range (k+1), hyperForce m u i = -cutCrossCsch m u k := by
  have hsplit : (∑ i ∈ Finset.range (k+1), ∑ j ∈ Finset.range m, hyperKernel u i j) =
      (∑ i ∈ Finset.range (k+1), ∑ j ∈ Finset.range (k+1), hyperKernel u i j)+
      ∑ i ∈ Finset.range (k+1), ∑ j ∈ Finset.range (m-(k+1)),
        hyperKernel u i (k+1+j) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_range_add, show k+1+(m-(k+1))=m by omega]
  change (∑ i ∈ Finset.range (k+1), ∑ j ∈ Finset.range m, hyperKernel u i j) = _
  rw [hsplit,hyperKernel_internal_zero,zero_add]
  rw [← Finset.sum_range_reflect
    (fun i => ∑ j ∈ Finset.range (m-(k+1)), hyperKernel u i (k+1+j)) (k+1)]
  unfold cutCrossCsch
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hii := Finset.mem_range.mp hi
  have he : k+1-1-i=k-i := by omega
  unfold hyperKernel
  rw [he, show k-i+(k+1+j)=i+j+1+2*(k-i) by omega,pow_add,pow_mul,pow_succ]
  norm_num
  <;> ring

/-- Exact prefix moment identity from the actual even-vortex equations. -/
theorem actual_prefix_moment {m : ℕ} (x : Fin (m+m) → ℝ)
    (hx : RealModel.Equilibrium x) (k : ℕ) (hk : k+1<m) :
    ((k+1:ℕ):ℝ)-2*(∑ i ∈ Finset.range (k+1), (naturalRadius x i)^2) =
      2*cutCrossCsch m (naturalLogRadius x) k := by
  have h : (∑ i ∈ Finset.range (k+1), (naturalRadius x i)^2) =
      ((k+1:ℕ):ℝ)/2 + ∑ i ∈ Finset.range (k+1), hyperForce m (naturalLogRadius x) i := by
    calc
      _ = ∑ i ∈ Finset.range (k+1), (1/2+hyperForce m (naturalLogRadius x) i) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact natural_folded_equilibrium x hx i (by have := Finset.mem_range.mp hi; omega)
      _ = _ := by rw [Finset.sum_add_distrib]; simp; ring
  rw [hyperForce_prefix m (naturalLogRadius x) k hk] at h
  linarith

theorem actual_cutZ_prefix {m : ℕ} (x : Fin (m+m) → ℝ)
    (hx : RealModel.Equilibrium x) (k : ℕ) (hk : k+1<m) :
    (∑' n, cutZ (cutDelta (naturalLogRadius x) k)
      (distanceTail k (leftDistance (naturalLogRadius x) k))
      (distanceTail (m-(k+2)) (rightDistance (naturalLogRadius x) m k)) n) =
      Real.sinh (cutDelta (naturalLogRadius x) k)/2*
        (((k+1:ℕ):ℝ)-2*(∑ i ∈ Finset.range (k+1), (naturalRadius x i)^2)) := by
  rw [(cutZ_hasSum_cross m (naturalLogRadius x) k hk (naturalLogRadius_strict x hx)).tsum_eq,
    actual_prefix_moment x hx k hk]
  ring

/-- Positive-distance logarithmic Cauchy kernel. -/
def logOdds (d : ℝ) : ℝ :=
  Real.log (1+Real.exp (-d))-Real.log (1-Real.exp (-d))

theorem logOdds_gap (p q : ℝ) (hp : 0 < p) (hpq : p < q) :
    logOdds (Real.log q-Real.log p) = -Real.log ((q-p)/(q+p)) := by
  have hd := sub_pos.mpr (Real.log_lt_log hp hpq)
  unfold logOdds
  rw [← (oddLog_hasSum _ hd).tsum_eq, (oddLog_radius_hasSum p q hp hpq).tsum_eq]

theorem logOdds_abs_gap (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hne : p ≠ q) :
    logOdds |Real.log q-Real.log p| = -Real.log (|q-p|/(p+q)) := by
  rcases lt_or_gt_of_ne hne with h | h
  · rw [abs_of_pos (sub_pos.mpr (Real.log_lt_log hp h)), logOdds_gap p q hp h,
      abs_of_pos (sub_pos.mpr h)]
    rw [add_comm p q]
  · rw [abs_of_neg (sub_neg.mpr (Real.log_lt_log hq h)),
      show -(Real.log q-Real.log p)=Real.log p-Real.log q by ring,
      logOdds_gap q p hq h, abs_of_neg (sub_neg.mpr h)]
    congr 1
    congr 1
    ring

theorem logOdds_shift_hasSum (d delta : ℝ) (hd : 0 < d) (hdelta : 0 < delta) :
    HasSum (fun n => (2/oddRate n)*(1-oddDecay delta n)*oddDecay d n)
      (logOdds d-logOdds (d+delta)) := by
  have h := (oddLog_hasSum d hd).sub (oddLog_hasSum (d+delta) (add_pos hd hdelta))
  change HasSum _ (logOdds d-logOdds (d+delta)) at h
  convert h using 1
  funext n
  simp only [Pi.sub_apply]
  rw [oddDecay_add]
  ring

def logTail (m : ℕ) (dist : ℕ → ℝ) (delta : ℝ) : ℝ :=
  ∑ i ∈ Finset.range m, (-1:ℝ)^i*(logOdds (dist i)-logOdds (dist i+delta))

theorem tail_log_hasSum (m : ℕ) (dist : ℕ → ℝ) (delta : ℝ)
    (hd : 0 < delta) (hp : ∀ i < m, 0 < dist i) :
    HasSum (fun n => (2/oddRate n)*(1-oddDecay delta n)*distanceTail m dist n)
      (logTail m dist delta) := by
  have h := hasSum_finite_range m
    (fun i n => (-1:ℝ)^i*((2/oddRate n)*(1-oddDecay delta n)*oddDecay (dist i) n))
    (fun i => (-1:ℝ)^i*(logOdds (dist i)-logOdds (dist i+delta)))
    (fun i hi => (logOdds_shift_hasSum (dist i) delta (hp i hi) hd).mul_left ((-1:ℝ)^i))
  unfold logTail
  convert h using 1
  funext n
  unfold distanceTail
  rw [altTail_eq_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Exact summation of B_loss as a finite alternating log-ratio expression. -/
theorem cutB_hasSum_log (delta : ℝ) (m l : ℕ) (left right : ℕ → ℝ)
    (hd : 0 < delta) (hl : ∀ i < m, 0 < left i) (hr : ∀ i < l, 0 < right i) :
    HasSum (cutB delta (distanceTail m left) (distanceTail l right))
      (logTail m left delta+logTail l right delta) := by
  have h := (tail_log_hasSum m left delta hd hl).add (tail_log_hasSum l right delta hd hr)
  convert h using 1
  funext n
  unfold cutB
  simp only [Pi.add_apply]
  ring

theorem actual_cutB_log {m : ℕ} (x : Fin (m+m) → ℝ)
    (hx : RealModel.Equilibrium x) (k : ℕ) (hk : k+1<m) :
    (∑' n, cutB (cutDelta (naturalLogRadius x) k)
      (distanceTail k (leftDistance (naturalLogRadius x) k))
      (distanceTail (m-(k+2)) (rightDistance (naturalLogRadius x) m k)) n) =
      logTail k (leftDistance (naturalLogRadius x) k) (cutDelta (naturalLogRadius x) k)+
      logTail (m-(k+2)) (rightDistance (naturalLogRadius x) m k)
        (cutDelta (naturalLogRadius x) k) := by
  let u := naturalLogRadius x
  have hu := naturalLogRadius_strict x hx
  have hd : 0 < cutDelta u k := sub_pos.mpr (hu k (k+1) (by omega) hk)
  have hl := leftDistance_pos m u k hk hu
  have hr := rightDistance_pos m u k hk hu
  exact (cutB_hasSum_log (cutDelta u k) k (m-(k+2))
    (leftDistance u k) (rightDistance u m k) hd
    (fun i _ => hl.trans_le (leftDistance_mono m u k hk hu (Nat.zero_le i)))
    (fun i _ => hr.trans_le (rightDistance_mono m u k hk hu (Nat.zero_le i)))).tsum_eq

end
end BarryKevrekidis.Spectral
