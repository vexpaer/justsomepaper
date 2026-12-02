import CutLoss

namespace BarryKevrekidis.Spectral
open BigOperators

noncomputable section
set_option maxHeartbeats 4000000

/-- The logarithm of the normalized Cauchy residue. -/
def residueLogTerm (u : ℕ → ℝ) (i j : ℕ) : ℝ :=
  if i=j then 0 else (-1:ℝ)^(i+j)*logOdds |u j-u i|

def residueLog (m : ℕ) (u : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m, residueLogTerm u i j

def signedRadius (r : ℕ → ℝ) (i : ℕ) : ℝ := (-1:ℝ)^i*r i

/-- Actual rational Cauchy residue for the two reflected charge sets. -/
def rationalResidue (m : ℕ) (r : ℕ → ℝ) (i : ℕ) : ℝ :=
  2*r i*∏ j ∈ Finset.range m,
    if i=j then 1 else |(signedRadius r i+signedRadius r j)/
                         (signedRadius r i-signedRadius r j)|

theorem exp_logOdds_ratio (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hne : p ≠ q) :
    Real.exp (logOdds |Real.log q-Real.log p|) = (p+q)/|q-p| := by
  have hd : 0 < |q-p| := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
  rw [logOdds_abs_gap p q hp hq hne, Real.exp_neg,
    Real.exp_log (div_pos hd (add_pos hp hq))]
  field_simp [hd.ne', (add_pos hp hq).ne']

theorem exp_neg_logOdds_ratio (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hne : p ≠ q) :
    Real.exp (-logOdds |Real.log q-Real.log p|) = |q-p|/(p+q) := by
  rw [logOdds_abs_gap p q hp hq hne, neg_neg,
    Real.exp_log (div_pos (abs_pos.mpr (sub_ne_zero.mpr hne.symm)) (add_pos hp hq))]

theorem exp_residueLogTerm (r : ℕ → ℝ) (i j : ℕ)
    (hp : 0 < r i) (hq : 0 < r j) (hne : i ≠ j → r i ≠ r j) :
    Real.exp (residueLogTerm (fun k => Real.log (r k)) i j) =
      if i=j then 1 else |(signedRadius r i+signedRadius r j)/
                           (signedRadius r i-signedRadius r j)| := by
  by_cases hij : i=j
  · simp [residueLogTerm,hij]
  · simp only [residueLogTerm,if_neg hij,signedRadius,pow_add]
    have hd := hne hij
    have hsum := add_pos hp hq
    have hsum' := add_pos hq hp
    rcases neg_one_pow_eq_or ℝ i with hi | hi <;>
      rcases neg_one_pow_eq_or ℝ j with hj | hj
    · rw [hi,hj]
      simp only [one_mul]
      rw [exp_logOdds_ratio _ _ hp hq hd,abs_div,abs_of_pos hsum,abs_sub_comm (r i) (r j)]
    · rw [hi,hj]
      simp only [one_mul,neg_one_mul]
      rw [exp_neg_logOdds_ratio _ _ hp hq hd,abs_div]
      have he : r i - -r j = r i+r j := by ring
      rw [he,abs_of_pos hsum,show r i + -r j = r i-r j by ring,abs_sub_comm (r i) (r j)]
    · rw [hi,hj]
      simp only [mul_one,one_mul,neg_one_mul]
      rw [exp_neg_logOdds_ratio _ _ hp hq hd,abs_div]
      have he : -r i-r j = -(r i+r j) := by ring
      rw [he,abs_neg,abs_of_pos hsum,neg_add_eq_sub]
    · rw [hi,hj]
      norm_num only [neg_mul_neg,one_mul,neg_one_mul]
      rw [exp_logOdds_ratio _ _ hp hq hd,abs_div]
      have he : -r i + -r j = -(r i+r j) := by ring
      have hf : -r i - -r j = r j-r i := by ring
      rw [he,hf,abs_neg,abs_of_pos hsum]

theorem rationalResidue_eq_exp (m : ℕ) (r : ℕ → ℝ)
    (hp : ∀ i < m, 0 < r i)
    (hr : ∀ i j, i < j → j < m → r i < r j) (i : ℕ) (hi : i < m) :
    rationalResidue m r i =
      2*r i*Real.exp (residueLog m (fun k => Real.log (r k)) i) := by
  unfold rationalResidue residueLog
  congr 1
  rw [Real.exp_sum]
  apply Finset.prod_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  symm
  apply exp_residueLogTerm r i j (hp i hi) (hp j hj')
  intro hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact (hr i j h hj').ne
  · exact (hr j i h hi).ne'

theorem rationalResidue_pos (m : ℕ) (r : ℕ → ℝ)
    (hp : ∀ i < m, 0 < r i)
    (hr : ∀ i j, i < j → j < m → r i < r j) (i : ℕ) (hi : i < m) :
    0 < rationalResidue m r i := by
  rw [rationalResidue_eq_exp m r hp hr i hi]
  exact mul_pos (mul_pos (by norm_num) (hp i hi)) (Real.exp_pos _)

private theorem nextSign (k j : ℕ) : (-1:ℝ)^(k+1+j) = -((-1:ℝ)^(k+j)) := by
  rw [show k+1+j=k+j+1 by omega,pow_succ]
  ring

private theorem selfSign (k : ℕ) : (-1:ℝ)^(k+k)=1 := by
  rw [show k+k=2*k by omega,pow_mul]
  norm_num

private theorem residueLog_left (m : ℕ) (u : ℕ → ℝ) (k j : ℕ)
    (hk : k+1 < m) (hj : j < k)
    (hu : ∀ i j, i < j → j < m → u i < u j) :
    residueLogTerm u k (k-1-j)+residueLogTerm u (k+1) (k-1-j) =
      -((-1:ℝ)^j*(logOdds (leftDistance u k j)-
        logOdds (leftDistance u k j+cutDelta u k))) := by
  have hs : (-1:ℝ)^(k+(k-1-j)) = -((-1:ℝ)^j) := by
    rw [show k+(k-1-j)=j+1+2*(k-1-j) by omega,pow_add,pow_mul,pow_succ]
    norm_num <;> ring
  have h1 := hu (k-1-j) k (by omega) (by omega)
  have h2 := hu (k-1-j) (k+1) (by omega) hk
  unfold residueLogTerm
  rw [if_neg (by omega : k ≠ k-1-j),if_neg (by omega : k+1 ≠ k-1-j),
    nextSign,hs,abs_of_neg (sub_neg.mpr h1),abs_of_neg (sub_neg.mpr h2)]
  simp only [leftDistance,if_neg (by omega : k ≠ 0),cutDelta]
  rw [show u k-u (k-1-j)+(u (k+1)-u k)= -(u (k-1-j)-u (k+1)) by ring,
    show u k-u (k-1-j)= -(u (k-1-j)-u k) by ring]
  ring

private theorem residueLog_right (m : ℕ) (u : ℕ → ℝ) (k j : ℕ)
    (hk : k+1 < m) (hj : j < m-(k+2))
    (hu : ∀ i j, i < j → j < m → u i < u j) :
    residueLogTerm u k (k+2+j)+residueLogTerm u (k+1) (k+2+j) =
      -((-1:ℝ)^j*(logOdds (rightDistance u m k j)-
        logOdds (rightDistance u m k j+cutDelta u k))) := by
  have hs : (-1:ℝ)^(k+(k+2+j)) = (-1:ℝ)^j := by
    rw [show k+(k+2+j)=j+2*(k+1) by omega,pow_add,pow_mul]
    norm_num
  have h1 := hu k (k+2+j) (by omega) (by omega)
  have h2 := hu (k+1) (k+2+j) (by omega) (by omega)
  unfold residueLogTerm
  rw [if_neg (by omega : k ≠ k+2+j),if_neg (by omega : k+1 ≠ k+2+j),
    nextSign,hs,abs_of_pos (sub_pos.mpr h1),abs_of_pos (sub_pos.mpr h2)]
  simp only [rightDistance,if_neg (by omega : ¬m ≤ k+2),
    min_eq_left (by omega : k+2+j ≤ m-1),cutDelta]
  rw [show u (k+2+j)-u (k+1)+(u (k+1)-u k)=u (k+2+j)-u k by ring]
  ring

private theorem residueLog_endpoints (m : ℕ) (u : ℕ → ℝ) (k : ℕ)
    (hk : k+1 < m) (hu : ∀ i j, i < j → j < m → u i < u j) :
    (residueLogTerm u k k+residueLogTerm u (k+1) k)+
      (residueLogTerm u k (k+1)+residueLogTerm u (k+1) (k+1)) =
      -2*logOdds (cutDelta u k) := by
  have hd := hu k (k+1) (by omega) hk
  unfold residueLogTerm cutDelta
  simp only [if_pos rfl,if_neg (by omega : k+1 ≠ k),if_neg (by omega : k ≠ k+1),
    zero_add,add_zero]
  rw [nextSign,selfSign,show k+(k+1)=k+k+1 by omega,pow_succ,selfSign,
    abs_of_neg (sub_neg.mpr hd),abs_of_pos (sub_pos.mpr hd),
    show -(u k-u (k+1))=u (k+1)-u k by ring]
  simp <;> ring

/-- Exact cancellation of all neighboring log-residue factors. -/
theorem residueLog_adjacent (m : ℕ) (u : ℕ → ℝ) (k : ℕ)
    (hk : k+1 < m) (hu : ∀ i j, i < j → j < m → u i < u j) :
    residueLog m u k+residueLog m u (k+1) =
      -2*logOdds (cutDelta u k)-logTail k (leftDistance u k) (cutDelta u k)-
        logTail (m-(k+2)) (rightDistance u m k) (cutDelta u k) := by
  let f := fun j => residueLogTerm u k j+residueLogTerm u (k+1) j
  have hsplit : (∑ j ∈ Finset.range m, f j) =
      (∑ j ∈ Finset.range k, f (k-1-j))+f k+f (k+1)+
        ∑ j ∈ Finset.range (m-(k+2)), f (k+2+j) := by
    calc
      _ = (∑ j ∈ Finset.range (k+2), f j)+
          ∑ j ∈ Finset.range (m-(k+2)), f (k+2+j) := by
        rw [← Finset.sum_range_add,show k+2+(m-(k+2))=m by omega]
      _ = _ := by rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_reflect]
  have hl : (∑ j ∈ Finset.range k, f (k-1-j)) =
      -logTail k (leftDistance u k) (cutDelta u k) := by
    unfold logTail
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    exact residueLog_left m u k j hk (Finset.mem_range.mp hj) hu
  have hr : (∑ j ∈ Finset.range (m-(k+2)), f (k+2+j)) =
      -logTail (m-(k+2)) (rightDistance u m k) (cutDelta u k) := by
    unfold logTail
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    exact residueLog_right m u k j hk (Finset.mem_range.mp hj) hu
  have he : f k+f (k+1)=-2*logOdds (cutDelta u k) :=
    residueLog_endpoints m u k hk hu
  unfold residueLog
  rw [← Finset.sum_add_distrib]
  change (∑ j ∈ Finset.range m, f j) = _
  rw [hsplit,hl,hr]
  linarith only [he]

def prefixMoment (m : ℕ) (r : ℕ → ℝ) (k : ℕ) : ℝ :=
  ((k+1:ℕ):ℝ)-2*(∑ i ∈ Finset.range (k+1), (r i)^2)

def pathConductance (m : ℕ) (r : ℕ → ℝ) (k : ℕ) : ℝ :=
  prefixMoment m r k/((r (k+1))^2-(r k)^2)

def adjacentResidueWeight (m : ℕ) (r : ℕ → ℝ) (k : ℕ) : ℝ :=
  rationalResidue m r k*rationalResidue m r (k+1)/(r (k+1)-r k)^4

/-- At actual even equilibria, the rational adjacent residue weight has
exactly the exponential loss found in the analytic cut argument. -/
theorem actual_adjacent_weight_identity {m : ℕ} (x : Fin (m+m) → ℝ)
    (hx : RealModel.Equilibrium x) (k : ℕ) (hk : k+1 < m) :
    adjacentResidueWeight m (naturalRadius x) k =
      (4*naturalRadius x k*naturalRadius x (k+1))/
        ((naturalRadius x (k+1))^2-(naturalRadius x k)^2)^2 *
      Real.exp (-(∑' n, cutB (cutDelta (naturalLogRadius x) k)
        (distanceTail k (leftDistance (naturalLogRadius x) k))
        (distanceTail (m-(k+2)) (rightDistance (naturalLogRadius x) m k)) n)) := by
  let r := naturalRadius x
  let u := naturalLogRadius x
  let p := r k
  let q := r (k+1)
  have hp : 0 < p := naturalRadius_pos x hx k
  have hq : 0 < q := naturalRadius_pos x hx (k+1)
  have hpq : p < q := naturalRadius_strict x hx k (k+1) (by omega) hk
  have hgap : 0 < q-p := sub_pos.mpr hpq
  have hsum : 0 < q+p := add_pos hq hp
  have hsq : 0 < q^2-p^2 := by nlinarith [mul_pos hgap hsum]
  have hlog := residueLog_adjacent m u k hk (naturalLogRadius_strict x hx)
  have hB := actual_cutB_log x hx k hk
  let B : ℝ := ∑' n, cutB (cutDelta u k) (distanceTail k (leftDistance u k))
      (distanceTail (m-(k+2)) (rightDistance u m k)) n
  have hB' : B=logTail k (leftDistance u k) (cutDelta u k)+
      logTail (m-(k+2)) (rightDistance u m k) (cutDelta u k) := hB
  have hlog' : residueLog m u k+residueLog m u (k+1) =
      -2*logOdds (cutDelta u k)-B := by linarith only [hlog,hB']
  have hbase : Real.exp (-logOdds (cutDelta u k)) = (q-p)/(q+p) := by
    change Real.exp (-logOdds (Real.log q-Real.log p)) = _
    rw [logOdds_gap p q hp hpq,neg_neg,Real.exp_log (div_pos hgap hsum)]
  change adjacentResidueWeight m r k = 4*p*q/(q^2-p^2)^2*Real.exp (-B)
  unfold adjacentResidueWeight
  rw [rationalResidue_eq_exp m r (fun i _ => naturalRadius_pos x hx i)
      (naturalRadius_strict x hx) k (by omega),
    rationalResidue_eq_exp m r (fun i _ => naturalRadius_pos x hx i)
      (naturalRadius_strict x hx) (k+1) hk]
  change 2*p*Real.exp (residueLog m u k)*(2*q*Real.exp (residueLog m u (k+1)))/
    (q-p)^4 = _
  calc
    _ = 4*p*q*Real.exp (residueLog m u k+residueLog m u (k+1))/(q-p)^4 := by
      rw [Real.exp_add]; ring
    _ = 4*p*q*(Real.exp (-logOdds (cutDelta u k)))^2*Real.exp (-B)/(q-p)^4 := by
      rw [hlog',show -2*logOdds (cutDelta u k)-B=
        (-logOdds (cutDelta u k))+(-logOdds (cutDelta u k))+(-B) by ring,
        Real.exp_add,Real.exp_add]; ring
    _ = _ := by
      rw [hbase]
      have he : q^2-p^2=(q-p)*(q+p) := by ring
      rw [he]
      field_simp [hgap.ne',hsum.ne'] <;> ring

/-- Uniform strict adjacent conductance comparison for rational residues
at every actual even equilibrium. This is not yet the full spectral gap:
the Cauchy SOS and path spectral arguments remain separate. -/
theorem actual_even_adjacent_comparison {m : ℕ} (x : Fin (m+m) → ℝ)
    (hx : RealModel.Equilibrium x) (k : ℕ) (hk : k+1 < m) :
    Real.exp (-(11/16:ℝ))*pathConductance m (naturalRadius x) k <
      adjacentResidueWeight m (naturalRadius x) k := by
  let r := naturalRadius x
  let u := naturalLogRadius x
  let p := r k
  let q := r (k+1)
  have hp : 0 < p := naturalRadius_pos x hx k
  have hq : 0 < q := naturalRadius_pos x hx (k+1)
  have hpq : p < q := naturalRadius_strict x hx k (k+1) (by omega) hk
  have hsq : 0 < q^2-p^2 := by nlinarith [mul_pos (sub_pos.mpr hpq) (add_pos hq hp)]
  let B : ℝ := ∑' n, cutB (cutDelta u k) (distanceTail k (leftDistance u k))
      (distanceTail (m-(k+2)) (rightDistance u m k)) n
  let Z : ℝ := ∑' n, cutZ (cutDelta u k) (distanceTail k (leftDistance u k))
      (distanceTail (m-(k+2)) (rightDistance u m k)) n
  have h : Real.exp (-(11/16:ℝ)) < Real.exp (-B)/Z :=
    actual_even_cut_series_comparison x hx k hk
  have hz : 0 < Z := by
    by_contra! hz
    have hn := div_nonpos_of_nonneg_of_nonpos (Real.exp_pos (-B)).le hz
    linarith [Real.exp_pos (-(11/16:ℝ))]
  have hsh : Real.sinh (cutDelta u k)=(q^2-p^2)/(2*p*q) := by
    change Real.sinh (Real.log q-Real.log p)=_
    rw [Real.sinh_eq,Real.exp_sub,Real.exp_log hq,Real.exp_log hp,
      show -(Real.log q-Real.log p)=Real.log p-Real.log q by ring,
      Real.exp_sub,Real.exp_log hp,Real.exp_log hq]
    field_simp [hp.ne',hq.ne'] <;> ring
  have hzid : Z=Real.sinh (cutDelta u k)/2*prefixMoment m r k :=
    actual_cutZ_prefix x hx k hk
  rw [hsh] at hzid
  have hzid' : Z=(q^2-p^2)/(4*p*q)*prefixMoment m r k := by
    rw [hzid]; ring
  have hscale : 0 < 4*p*q/(q^2-p^2)^2 := by positivity
  have hmult := mul_lt_mul_of_pos_right ((lt_div_iff₀ hz).mp h) hscale
  have hid : Z*(4*p*q/(q^2-p^2)^2)=pathConductance m r k := by
    rw [hzid']
    change _=prefixMoment m r k/(q^2-p^2)
    field_simp [hp.ne',hq.ne',hsq.ne'] <;> ring
  have hw : adjacentResidueWeight m r k =
      4*p*q/(q^2-p^2)^2*Real.exp (-B) := actual_adjacent_weight_identity x hx k hk
  change Real.exp (-(11/16:ℝ))*pathConductance m r k < adjacentResidueWeight m r k
  rw [← hid,hw]
  nlinarith only [hmult]

end
end BarryKevrekidis.Spectral
