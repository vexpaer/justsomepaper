import PathGap
import ResidueCut

namespace BarryKevrekidis.Spectral
open BigOperators Matrix
noncomputable section
set_option maxHeartbeats 4000000

/-- The hyperbolic force sums to zero because each pair is antisymmetric. -/
theorem hyperForce_total_zero (m : ℕ) (u : ℕ → ℝ) :
    ∑ i ∈ Finset.range m, hyperForce m u i=0 := by
  let K := fun i j : ℕ => (-1:ℝ)^(i+j)/Real.sinh (u j-u i)
  have hswap (i j : ℕ) : K i j= -K j i := by
    unfold K
    rw [Nat.add_comm i j,show u j-u i= -(u i-u j) by ring,Real.sinh_neg,div_neg]
  have h : (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, K i j)=
      -(∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, K i j) := by
    calc
      _ = ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, K j i := Finset.sum_comm
      _ = _ := by
        simp_rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        exact hswap j i
  change (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, K i j)=0
  linarith only [h]

theorem actual_squared_radius_total {m : ℕ} (x : Fin (m+m) → ℝ)
    (hx : RealModel.Equilibrium x) :
    (∑ i ∈ Finset.range m, (naturalRadius x i)^2)=(m:ℝ)/2 := by
  calc
    _ = ∑ i ∈ Finset.range m, (1/2+hyperForce m (naturalLogRadius x) i) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact natural_folded_equilibrium x hx i (Finset.mem_range.mp hi)
    _ = _ := by
      rw [Finset.sum_add_distrib,hyperForce_total_zero,add_zero]
      simp
      <;> ring

theorem actual_prefix_positive {m : ℕ} (x : Fin (m+m) → ℝ)
    (hx : RealModel.Equilibrium x) (k : ℕ) (hk : k+1 < m) :
    0 < prefixMoment m (naturalRadius x) k := by
  let u := naturalLogRadius x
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
  have hzid : Z=Real.sinh (cutDelta u k)/2*prefixMoment m (naturalRadius x) k :=
    actual_cutZ_prefix x hx k hk
  have hd : 0 < cutDelta u k :=
    sub_pos.mpr (naturalLogRadius_strict x hx k (k+1) (by omega) hk)
  have hs : 0 < Real.sinh (cutDelta u k)/2 :=
    div_pos (Real.sinh_pos_iff.mpr hd) (by norm_num)
  rw [hzid] at hz
  by_contra! hn
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hs.le hn)) hz

theorem actual_squared_radius_strict {m : ℕ} (x : Fin (m+m) → ℝ)
    (hx : RealModel.Equilibrium x) :
    StrictMono (fun i : Fin m => (naturalRadius x i.val)^2) := by
  intro i j hij
  have h := naturalRadius_strict x hx i.val j.val hij j.isLt
  have hp := naturalRadius_pos x hx i.val
  have hq := naturalRadius_pos x hx j.val
  nlinarith [mul_pos (sub_pos.mpr h) (add_pos hp hq)]

theorem actual_conductance_positive {m : ℕ} (x : Fin (m+m) → ℝ)
    (hx : RealModel.Equilibrium x) (k : ℕ) (hk : k+1 < m) :
    0 < pathConductance m (naturalRadius x) k := by
  have hp := naturalRadius_pos x hx k
  have hq := naturalRadius_pos x hx (k+1)
  have hlt := naturalRadius_strict x hx k (k+1) (by omega) hk
  have hsq : 0 < (naturalRadius x (k+1))^2-(naturalRadius x k)^2 := by
    nlinarith [mul_pos (sub_pos.mpr hlt) (add_pos hp hq)]
  exact div_pos (actual_prefix_positive x hx k hk) hsq

def prefixValue (r : ℕ → ℝ) (k : ℕ) : ℝ :=
  (k:ℝ)-2*(∑ i ∈ Finset.range k, (r i)^2)

theorem prefixValue_step (r : ℕ → ℝ) (k : ℕ) :
    prefixValue r k-prefixValue r (k+1)=2*(r k)^2-1 := by
  unfold prefixValue
  rw [Finset.sum_range_succ,Nat.cast_add,Nat.cast_one]
  ring

/-- Exact evaluation of the path incidence divergence in terms of a
prefix flux that vanishes at both endpoints. -/
theorem path_prefix_divergence {n : ℕ} (F : ℕ → ℝ)
    (h0 : F 0=0) (hn : F (n+1)=0) (j : Fin (n+1)) :
    (∑ i : Fin n, F (i.val+1)*
      ((if j=i.succ then (1:ℝ) else 0)-(if j=i.castSucc then 1 else 0))) =
      F j.val-F (j.val+1) := by
  have hplus : (∑ i : Fin n, if j=i.succ then F (i.val+1) else 0)=F j.val := by
    by_cases hj : j.val=0
    · rw [hj,h0]
      apply Finset.sum_eq_zero
      intro i _
      have he : j ≠ i.succ := by
        intro h
        have hh := congrArg Fin.val h
        change j.val=i.val+1 at hh
        omega
      simp [he]
    · let k : Fin n := ⟨j.val-1,by have hj' := j.isLt; omega⟩
      have hval : k.val+1=j.val := by dsimp [k]; omega
      have he (i : Fin n) : j=i.succ ↔ i=k := by
        constructor
        · intro h
          apply Fin.ext
          have hh := congrArg Fin.val h
          change j.val=i.val+1 at hh
          omega
        · intro h
          subst i
          apply Fin.ext
          exact hval.symm
      simp_rw [he]
      simp [hval]
  have hminus : (∑ i : Fin n, if j=i.castSucc then F (i.val+1) else 0)=F (j.val+1) := by
    by_cases hj : j.val < n
    · let k : Fin n := ⟨j.val,hj⟩
      have he (i : Fin n) : j=i.castSucc ↔ i=k := by
        constructor
        · intro h
          apply Fin.ext
          have hh := congrArg Fin.val h
          exact hh.symm
        · intro h
          subst i
          apply Fin.ext
          rfl
      simp_rw [he]
      simp [k]
    · have hj' : j.val=n := by have h := j.isLt; omega
      rw [hj',hn]
      apply Finset.sum_eq_zero
      intro i _
      have he : j ≠ i.castSucc := by
        intro h
        have hh := congrArg Fin.val h
        change j.val=i.val at hh
        have hi := i.isLt
        omega
      simp [he]
  have he (i : Fin n) : F (i.val+1)*
      ((if j=i.succ then (1:ℝ) else 0)-(if j=i.castSucc then 1 else 0)) =
      (if j=i.succ then F (i.val+1) else 0)-
        (if j=i.castSucc then F (i.val+1) else 0) := by
    split <;> split <;> simp_all
  simp_rw [he,Finset.sum_sub_distrib,hplus,hminus]

theorem pathMatrix_of_prefix {n : ℕ} (c : Fin n → ℝ) (t : Fin (n+1) → ℝ)
    (F : ℕ → ℝ) (hc : ∀ i, 0 ≤ c i)
    (h0 : F 0=0) (hn : F (n+1)=0)
    (hflux : ∀ i : Fin n, c i*(t i.succ-t i.castSucc)=F (i.val+1)) :
    pathMatrix c *ᵥ t = fun j => F j.val-F (j.val+1) := by
  ext j
  unfold pathMatrix
  rw [← Matrix.mulVec_mulVec]
  change (∑ i : Fin n, pathIncidence c i j*((pathIncidence c *ᵥ t) i))=_
  simp_rw [pathIncidence_mulVec]
  have hterm (i : Fin n) :
      pathIncidence c i j*(Real.sqrt (c i)*(t i.succ-t i.castSucc)) =
      F (i.val+1)*((if j=i.succ then (1:ℝ) else 0)-(if j=i.castSucc then 1 else 0)) := by
    unfold pathIncidence
    calc
      _ = (Real.sqrt (c i))^2*(t i.succ-t i.castSucc)*
          ((if j=i.succ then (1:ℝ) else 0)-(if j=i.castSucc then 1 else 0)) := by ring
      _ = _ := by rw [Real.sq_sqrt (hc i),hflux]
  simp_rw [hterm]
  exact path_prefix_divergence F h0 hn j

def actualPathWeights {n : ℕ} (x : Fin ((n+1)+(n+1)) → ℝ) : Fin n → ℝ :=
  fun i => pathConductance (n+1) (naturalRadius x) i.val

def actualPathPosition {n : ℕ} (x : Fin ((n+1)+(n+1)) → ℝ) : Fin (n+1) → ℝ :=
  fun i => (naturalRadius x i.val)^2

theorem actual_path_weights_pos {n : ℕ} (x : Fin ((n+1)+(n+1)) → ℝ)
    (hx : RealModel.Equilibrium x) (i : Fin n) :
    0 < actualPathWeights x i :=
  actual_conductance_positive x hx i.val (by have h := i.isLt; omega)

/-- The path built from the true equilibrium prefix moments has the
required exact eigenmode, rather than an assumed path eigenvector. -/
theorem actual_path_mode {n : ℕ} (x : Fin ((n+1)+(n+1)) → ℝ)
    (hx : RealModel.Equilibrium x) :
    pathMatrix (actualPathWeights x) *ᵥ actualPathPosition x =
      fun j => 2*actualPathPosition x j-1 := by
  let F := prefixValue (naturalRadius x)
  have h0 : F 0=0 := by simp [F,prefixValue]
  have hn : F (n+1)=0 := by
    unfold F prefixValue
    rw [actual_squared_radius_total x hx]
    ring
  have hflux (i : Fin n) :
      actualPathWeights x i*(actualPathPosition x i.succ-actualPathPosition x i.castSucc)=F (i.val+1) := by
    have hc := actual_path_weights_pos x hx i
    have hlt := actual_squared_radius_strict x hx (show i.castSucc < i.succ from by
      change i.val < i.val+1; omega)
    have hne : (naturalRadius x (i.val+1))^2-(naturalRadius x i.val)^2 ≠ 0 :=
      (sub_pos.mpr hlt).ne'
    change prefixMoment (n+1) (naturalRadius x) i.val/
      ((naturalRadius x (i.val+1))^2-(naturalRadius x i.val)^2)*
      ((naturalRadius x (i.val+1))^2-(naturalRadius x i.val)^2)=F (i.val+1)
    rw [div_mul_cancel₀ _ hne]
    rfl
  rw [pathMatrix_of_prefix (actualPathWeights x) (actualPathPosition x) F
    (fun i => (actual_path_weights_pos x hx i).le) h0 hn hflux]
  funext j
  exact prefixValue_step (naturalRadius x) j.val

/-- The genuine equilibrium path has spectral gap at least two. -/
theorem actual_path_eigenvalue_gap {n : ℕ} (x : Fin ((n+1)+(n+1)) → ℝ)
    (hx : RealModel.Equilibrium x) (v : Fin (n+1) → ℝ) (lam : ℝ)
    (hEig : pathMatrix (actualPathWeights x) *ᵥ v = lam • v)
    (hv : v ≠ 0) (hlam : lam ≠ 0) : 2 ≤ lam := by
  apply path_eigenvalue_gap (actualPathWeights x) (actualPathPosition x) v
    (actual_path_weights_pos x hx) (actual_squared_radius_strict x hx) 2 (-1) lam
  · simpa only [sub_eq_add_neg] using actual_path_mode x hx
  · exact hEig
  · exact hv
  · exact hlam

end
end BarryKevrekidis.Spectral
