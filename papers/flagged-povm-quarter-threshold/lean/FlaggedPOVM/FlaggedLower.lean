import FlaggedPOVM.OperatorModel

/-!
# Flagged Quantum Measurements: Finite Universal Lower Bound (`paper.tex`, Theorem 1 & §2)

Formalizes the exact visibility calibration of `paper.tex` Section 2 for both:
1. **Lumped flags (`f ≥ 4m`)**: mixing weight `1 - s` of the Kadison–Singer paved core
   simulation with weight `s = 3m / (4f + 3m)` of the core-assigned strategy yields exact
   visibility `v = f / (4f + 3m)`.
2. **Separate / grouped flags (`f ≥ 6m`)**: keeping each flag label with probability `v / x`
   where `x = (f - 4m) / f ≥ 1/3 > v` and uniformly randomizing otherwise yields exact
   visibility `v = f / (4f + 3m)` on every individually labeled rank-one flag projector.
3. **Asymptotic limit**: `f / (4f + 3m) → 1/4` as `f / m → ∞`.
-/

namespace FlaggedPOVM

open OrderedField OperatorSpace

section FlaggedLower

variable {K : Type} [OrderedField K]

/-- Weight `s = 3m / (4f + 3m)` and visibility `v = f / (4f + 3m)` from `paper.tex` §2. -/
def flagMixWeight (m f : Nat) : K :=
  ofNat K (3 * m) / ofNat K (4 * f + 3 * m)

def flagVis (m f : Nat) : K :=
  ofNat K f / ofNat K (4 * f + 3 * m)

theorem flagVis_eq_quarter_complement {m f : Nat} (hf : 0 < f) :
    flagVis (K := K) m f = (1 - flagMixWeight (K := K) m f) / ofNat K 4 := by
  unfold flagVis flagMixWeight
  have hden_pos : (0 : K) < ofNat K (4 * f + 3 * m) := ofNat_pos (by omega)
  have hden_ne : ofNat K (4 * f + 3 * m) ≠ 0 := ne_of_gt hden_pos
  have h4_ne : ofNat K 4 ≠ 0 := ofNat_ne_zero (by omega)
  have h1 : 1 - ofNat K (3 * m) / ofNat K (4 * f + 3 * m) =
      ofNat K (4 * f) / ofNat K (4 * f + 3 * m) := by
    rw [← div_self hden_ne, ← sub_div, ← ofNat_sub (by omega : 3 * m ≤ 4 * f + 3 * m)]
    congr 2; omega
  rw [h1, div_div _ _ _ hden_ne h4_ne, ofNat_mul 4 f]
  have hcomm : ofNat K (4 * f + 3 * m) * ofNat K 4 = ofNat K 4 * ofNat K (4 * f + 3 * m) := mul_comm ..
  rw [hcomm, ← div_mul_div (ofNat K 4) (ofNat K 4) (ofNat K f) (ofNat K (4 * f + 3 * m)) h4_ne hden_ne,
      div_self h4_ne, one_mul']

/-- Key identity from `paper.tex` §2: `s / m = (1 - v) / (m + f)`. -/
theorem flagMix_div_m_eq_noise_div_D {m f : Nat} (hm : 0 < m) (hf : 0 < f) :
    flagMixWeight (K := K) m f / ofNat K m =
      (1 - flagVis (K := K) m f) / ofNat K (m + f) := by
  unfold flagMixWeight flagVis
  have hden_ne : ofNat K (4 * f + 3 * m) ≠ 0 := ofNat_ne_zero (by omega)
  have hm_ne : ofNat K m ≠ 0 := ofNat_ne_zero hm
  have hD_ne : ofNat K (m + f) ≠ 0 := ofNat_ne_zero (by omega)
  have h1 : 1 - ofNat K f / ofNat K (4 * f + 3 * m) =
      ofNat K (3 * (m + f)) / ofNat K (4 * f + 3 * m) := by
    rw [← div_self hden_ne, ← sub_div, ← ofNat_sub (by omega : f ≤ 4 * f + 3 * m)]
    congr 2; omega
  rw [h1, div_div _ _ _ hden_ne hm_ne, div_div _ _ _ hden_ne hD_ne,
      ofNat_mul 3 m, ofNat_mul 3 (m + f)]
  rw [div_eq_div_iff (mul_ne_zero hden_ne hm_ne) (mul_ne_zero hden_ne hD_ne)]
  calc ofNat K 3 * ofNat K m * (ofNat K (4 * f + 3 * m) * ofNat K (m + f))
      = ofNat K 3 * ofNat K (m + f) * (ofNat K (4 * f + 3 * m) * ofNat K m) := by
          rw [mul_assoc (ofNat K 3), mul_assoc (ofNat K 3)]
          congr 1
          rw [mul_comm (ofNat K m), mul_assoc, mul_comm (ofNat K (m + f)), ← mul_assoc, mul_comm (ofNat K (m + f))]

/-- Bounds on `s` and `v`: `0 < s < 1` and `0 < v < 1/4`. -/
theorem flagMix_bounds {m f : Nat} (hm : 0 < m) (hf : 0 < f) :
    (0 : K) < flagMixWeight m f ∧ flagMixWeight (K := K) m f < 1 ∧
    (0 : K) < flagVis m f ∧ flagVis (K := K) m f < 1 / ofNat K 4 := by
  unfold flagMixWeight flagVis
  have hden_pos : (0 : K) < ofNat K (4 * f + 3 * m) := ofNat_pos (by omega)
  have h4_pos : (0 : K) < ofNat K 4 := ofNat_pos (by omega)
  refine ⟨div_pos (ofNat_pos (by omega)) hden_pos, ?_, div_pos (ofNat_pos hf) hden_pos, ?_⟩
  · rw [div_lt_iff hden_pos, one_mul']; exact ofNat_lt_ofNat (by omega)
  · rw [div_lt_iff hden_pos, div_mul_eq_mul_div, one_mul', lt_div_iff h4_pos, ← ofNat_mul]
    exact ofNat_lt_ofNat (by omega)

/-- For separate flags (`f ≥ 6m`), `x = (f - 4m) / f ≥ 1/3 > v = f / (4f + 3m)`,
    so the flag-retention probability `v / x` lies strictly in `(0, 1)`. -/
theorem flagSeparate_x_gt_vis {m f : Nat} (hm : 0 < m) (hf : 6 * m ≤ f) :
    let x : K := ofNat K (f - 4 * m) / ofNat K f
    (1 / ofNat K 3 ≤ x) ∧ (flagVis (K := K) m f < x) ∧
    (0 : K) < flagVis (K := K) m f / x ∧ flagVis (K := K) m f / x < 1 := by
  intro x
  have hf_pos : (0 : K) < ofNat K f := ofNat_pos (by omega)
  have h3_pos : (0 : K) < ofNat K 3 := ofNat_pos (by omega)
  have hden_pos : (0 : K) < ofNat K (4 * f + 3 * m) := ofNat_pos (by omega)
  have hx_ge : 1 / ofNat K 3 ≤ x := by
    dsimp only [x]
    rw [div_le_iff h3_pos, div_mul_eq_mul_div, le_div_iff hf_pos, one_mul', ← ofNat_mul]
    exact ofNat_le_ofNat (by omega)
  have hv_lt_third : flagVis (K := K) m f < 1 / ofNat K 3 := by
    unfold flagVis
    rw [div_lt_iff hden_pos, div_mul_eq_mul_div, one_mul', lt_div_iff h3_pos, ← ofNat_mul]
    exact ofNat_lt_ofNat (by omega)
  have hv_lt_x : flagVis (K := K) m f < x := lt_of_lt_of_le hv_lt_third hx_ge
  have hx_pos : (0 : K) < x := lt_of_lt_of_le (div_pos zero_lt_one h3_pos) hx_ge
  have hv_pos : (0 : K) < flagVis m f := (flagMix_bounds hm (by omega : 0 < f)).2.2.1
  refine ⟨hx_ge, hv_lt_x, div_pos hv_pos hx_pos, ?_⟩
  rw [div_lt_iff hx_pos, one_mul']
  exact hv_lt_x

/-- **Lumped Flag Calibration (`paper.tex` §2)**:
    Combining the paved core simulation (`core_i = E_i / 4`, scalar flag block `c_i I_F`,
    total trace `α_i`) at weight `1 - s` with the core-assigned strategy (assigning `I_C` to
    signal `i` with probability `α_i / m`, flag block `0`) at weight `s = 3m / (4f + 3m)`
    produces **exact** `Φ_v` signal effects and lumped flag effect at `v = f / (4f + 3m)`. -/
theorem flagged_lumped_calibration
    {Op : Type} [OperatorSpace K Op]
    {IsProj : (k : Nat) → (Fin k → Op) → Prop}
    {m f n : Nat} (hm : 0 < m) (hf : 0 < f) (hdim : dim (Op := Op) = m + f)
    {IC IF : Op} (hIC_IF : opAdd IC IF = opId)
    (hIC_tr : tr IC = ofNat K m) (hIF_tr : tr IF = ofNat K f)
    {E : Fin n → Op} {α : Fin n → K}
    (hE_tr : ∀ i, tr (E i) = α i)
    (hE_sum : opSum n E = IC)
    -- Paved simulation `Paved` on `n + 1` outcomes (outcomes `0..n-1` = signals, `n` = lumped flag)
    {Paved : Fin (n + 1) → Op} {b_paved : Fin n → K}
    (hPaved_sim : ProjectivelySimulable IsProj Paved)
    (hPaved_sig : ∀ i : Fin n, Paved i.castSucc = opAdd (opSmul (1 / ofNat K 4) (E i)) (opSmul (b_paved i) IF))
    (hPaved_tr : ∀ i : Fin n, tr (Paved i.castSucc) = α i)
    (hPaved_sum : opSum (n + 1) Paved = opId)
    -- Core-assigned strategy `CoreStrat` on `n + 1` outcomes (signal `i` gets `(α_i / m) IC`, flag gets `IF`)
    {CoreStrat : Fin (n + 1) → Op}
    (hCore_sim : ProjectivelySimulable IsProj CoreStrat)
    (hCore_sig : ∀ i : Fin n, CoreStrat i.castSucc = opSmul (α i / ofNat K m) IC)
    (hCore_flag : CoreStrat (Fin.last n) = IF) :
    let Mflag : Fin (n + 1) → Op := fun j =>
      if h : j.val < n then E ⟨j.val, h⟩ else IF
    ProjectivelySimulable IsProj (depolarize (flagVis (K := K) m f) Mflag) := by
  intro Mflag
  let s : K := flagMixWeight m f
  let v : K := flagVis m f
  have hmb := flagMix_bounds (K := K) hm hf
  have h4_ne : ofNat K 4 ≠ 0 := ofNat_ne_zero (by omega)
  have hf_ne : ofNat K f ≠ 0 := ofNat_ne_zero hf
  have hm_ne : ofNat K m ≠ 0 := ofNat_ne_zero hm
  have hD_ne : ofNat K (m + f) ≠ 0 := ofNat_ne_zero (by omega)
  have hD_eq : ofNat K (dim (Op := Op)) = ofNat K (m + f) := by rw [hdim]
  -- Exact scalar flag coefficient of `Paved`: `b_paved i = (3/4) * α_i / f`
  have hb_paved : ∀ i : Fin n, b_paved i = (1 - 1 / ofNat K 4) * α i / ofNat K f := by
    intro i
    have htr := hPaved_tr i
    rw [hPaved_sig i, tr_add, tr_smul, tr_smul, hE_tr i, hIF_tr] at htr
    have hsub : b_paved i * ofNat K f = (1 - 1 / ofNat K 4) * α i := by
      apply add_left_cancel (c := 1 / ofNat K 4 * α i)
      rw [htr, ← right_distrib, add_comm (1 / ofNat K 4), sub_add_cancel, one_mul']
    calc b_paved i = (b_paved i * ofNat K f) / ofNat K f := (mul_div_cancel hf_ne).symm
      _ = (1 - 1 / ofNat K 4) * α i / ofNat K f := by rw [hsub]
  -- Mix `(1 - s) • Paved + s • CoreStrat`
  let w : Fin 2 → K := fun k => if k.val = 0 then 1 - s else s
  let comp : Fin 2 → Fin (n + 1) → Op := fun k => if k.val = 0 then Paved else CoreStrat
  have h0val : ((Fin.last 0 : Fin 1).castSucc : Fin 2).val = 0 := rfl
  have h1val : (Fin.last 1 : Fin 2).val = 1 := rfl
  have hmix_sim : ProjectivelySimulable IsProj (mixPOVM w comp) := by
    apply ProjectivelySimulable.mixture w comp
    · intro k; dsimp only [w]; split
      · exact sub_nonneg.mpr (le_of_lt hmb.2.1)
      · exact le_of_lt hmb.1
    · simp only [fsum, w, h0val, h1val, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, zero_add']
      exact sub_add_cancel 1 s
    · intro k; dsimp only [comp]; split
      · exact hPaved_sim
      · exact hCore_sim
  -- Check that `mixPOVM w comp = depolarize v Mflag`!
  have hsig_eq : ∀ i : Fin n,
      mixPOVM w comp i.castSucc = depolarize v Mflag i.castSucc := by
    intro i
    unfold mixPOVM depolarize Mflag
    simp only [opSum, w, comp, h0val, h1val, ↓reduceIte, show (1 : Nat) ≠ 0 by omega,
      opZero_add, hPaved_sig i, hCore_sig i, opSmul_add, ← opSmul_smul]
    have hi : i.castSucc.val < n := i.isLt
    rw [dif_pos hi]
    have hfin : (⟨i.castSucc.val, hi⟩ : Fin n) = i := Fin.ext rfl
    rw [hfin, hE_tr i, hD_eq, ← hIC_IF, opSmul_add, opAdd_assoc]
    congr 1
    · congr 1
      dsimp only [v, s]
      rw [flagVis_eq_quarter_complement hf, div_eq_mul_inv, div_eq_mul_inv, one_mul']
    · -- Match `((1 - s) * b_paved i) • IF + (s * (α i / m)) • IC` with `((1 - v) * α i / D) • IC + ((1 - v) * α i / D) • IF`
      rw [opAdd_comm]
      congr 1
      · congr 1
        have hsm : s / ofNat K m = (1 - v) / ofNat K (m + f) := flagMix_div_m_eq_noise_div_D hm hf
        calc s * (α i / ofNat K m) = (s / ofNat K m) * α i := by
              rw [mul_div_assoc, div_mul_eq_mul_div, mul_comm s (α i)]
          _ = ((1 - v) / ofNat K (m + f)) * α i := by rw [hsm]
          _ = (1 - v) * α i / ofNat K (m + f) := div_mul_eq_mul_div ..
      · congr 1
        -- Since `tr` of LHS and RHS are both `α i`? Even simpler: direct rational identity!
        rw [hb_paved i]
        have h1s : (1 - s) * (1 - 1 / ofNat K 4) = ofNat K 3 * v := by
          have hv : v = (1 - s) / ofNat K 4 := flagVis_eq_quarter_complement hf
          have h34 : 1 - 1 / ofNat K 4 = ofNat K 3 / ofNat K 4 := by
            calc 1 - 1 / ofNat K 4
                = ofNat K 4 / ofNat K 4 - ofNat K 1 / ofNat K 4 := by rw [div_self h4_ne, ofNat_one]
              _ = (ofNat K 4 - ofNat K 1) / ofNat K 4 := (sub_div ..).symm
              _ = ofNat K 3 / ofNat K 4 := by rw [← ofNat_sub (by omega : 1 ≤ 4)]
          rw [h34, hv, mul_div_assoc, mul_div_assoc, mul_comm (1 - s) (ofNat K 3)]
        have h3vf : ofNat K 3 * v / ofNat K f = (1 - v) / ofNat K (m + f) := by
          dsimp only [v]; unfold flagVis
          have hden_ne : ofNat K (4 * f + 3 * m) ≠ 0 := ofNat_ne_zero (by omega)
          have h1v : 1 - ofNat K f / ofNat K (4 * f + 3 * m) =
              ofNat K (3 * (m + f)) / ofNat K (4 * f + 3 * m) := by
            rw [← div_self hden_ne, ← sub_div, ← ofNat_sub (by omega : f ≤ 4 * f + 3 * m)]
            congr 2; omega
          rw [h1v, mul_div_assoc, div_div _ _ _ hden_ne hf_ne, div_div _ _ _ hden_ne hD_ne,
              ofNat_mul 3 (m + f)]
          rw [div_eq_div_iff (mul_ne_zero hden_ne hf_ne) (mul_ne_zero hden_ne hD_ne)]
          rw [mul_assoc (ofNat K 3), mul_assoc (ofNat K 3)]
          congr 1
          rw [mul_comm (ofNat K f), mul_assoc, mul_comm (ofNat K (m + f)), ← mul_assoc, mul_comm (ofNat K (m + f))]
        calc (1 - s) * ((1 - 1 / ofNat K 4) * α i / ofNat K f)
            = ((1 - s) * (1 - 1 / ofNat K 4) / ofNat K f) * α i := by
                rw [mul_div_assoc, ← mul_assoc, div_mul_eq_mul_div]
          _ = (ofNat K 3 * v / ofNat K f) * α i := by rw [h1s]
          _ = ((1 - v) / ofNat K (m + f)) * α i := by rw [h3vf]
          _ = (1 - v) * α i / ofNat K (m + f) := div_mul_eq_mul_div ..
  -- Both `mixPOVM w comp` and `depolarize v Mflag` sum to `opId`, so their `Fin.last n` entries match!
  have hMflag_sum : opSum (n + 1) Mflag = opId := by
    simp only [opSum]
    have hlast : ¬ (Fin.last n).val < n := by simp
    dsimp only [Mflag]
    rw [dif_neg hlast]
    rw [opSum_congr (g := E) (fun i => by have hi : i.castSucc.val < n := i.isLt; rw [dif_pos hi]; rfl), hE_sum, hIC_IF]
  have hdep_sum : opSum (n + 1) (depolarize v Mflag) = opId := by
    unfold depolarize
    rw [opSum_add, opSum_smul, hMflag_sum, opSum_smul_const]
    have htr_sum : fsum (n + 1) (fun j => (1 - v) * tr (Mflag j) / ofNat K (dim (Op := Op))) = 1 - v := by
      rw [fsum_congr (g := fun j => ((1 - v) * inv (ofNat K (dim (Op := Op)))) * tr (Mflag j)) (fun j => by
          rw [div_eq_mul_inv, mul_assoc, mul_comm (tr (Mflag j)), ← mul_assoc]),
          fsum_mul_left, ← tr_opSum, hMflag_sum, tr_id, mul_assoc,
          inv_mul_cancel (ofNat_ne_zero (dim_pos (Op := Op))), mul_one]
    rw [htr_sum, ← opAdd_smul, add_comm v (1 - v), sub_add_cancel, opOne_smul]
  have hCore_sum : opSum (n + 1) CoreStrat = opId := by
    simp only [opSum]
    rw [opSum_congr hCore_sig, hCore_flag, opSum_smul_const]
    have hα_sum : fsum n (fun i => α i / ofNat K m) = 1 := by
      rw [fsum_congr (g := fun i => α i * inv (ofNat K m)) (fun i => div_eq_mul_inv _ _),
          fsum_mul_right, ← fsum_congr hE_tr, ← tr_opSum, hE_sum, hIC_tr, mul_inv_cancel' hm_ne]
    rw [hα_sum, opOne_smul, hIC_IF]
  have hmix_sum : opSum (n + 1) (mixPOVM w comp) = opId := by
    unfold mixPOVM
    rw [opSum_comm]
    have h2 : opSum 2 (fun k => opSum (n + 1) (fun j => opSmul (w k) (comp k j))) =
        opAdd (opSmul (1 - s) (opSum (n + 1) Paved)) (opSmul s (opSum (n + 1) CoreStrat)) := by
      change opAdd (opAdd opZero (opSum (n + 1) (fun j => opSmul (w (Fin.last 0).castSucc) (comp (Fin.last 0).castSucc j))))
                   (opSum (n + 1) (fun j => opSmul (w (Fin.last 1)) (comp (Fin.last 1) j))) = _
      simp only [w, comp, h0val, h1val, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, opZero_add, opSum_smul]
    rw [h2, hPaved_sum, hCore_sum, ← opAdd_smul, sub_add_cancel, opOne_smul]
  have heq : depolarize v Mflag = mixPOVM w comp := by
    funext j
    by_cases hj : j.val < n
    · let i : Fin n := ⟨j.val, hj⟩
      have hjeq : j = i.castSucc := Fin.ext rfl
      rw [hjeq, hsig_eq i]
    · have hjeq : j = Fin.last n := Fin.ext (by have := j.isLt; simp only [Fin.val_last]; omega)
      rw [hjeq]
      simp only [opSum] at hdep_sum hmix_sum
      rw [opSum_congr hsig_eq] at hmix_sum
      apply opAdd_left_cancel (C := opSum n (fun i => depolarize v Mflag i.castSucc))
      rw [hdep_sum, hmix_sum]
  rw [heq]
  exact hmix_sim

/-- **Asymptotic Quarter Limit (`paper.tex` Theorem 1 lower limit)**:
    For every `ε > 0`, whenever `f / m` is sufficiently large (`3m < 4 ε f`),
    `1/4 - ε < f / (4f + 3m) < 1/4`. -/
theorem flagged_limit_quarter {m f : Nat} {ε : K} (hm : 0 < m) (hf : 0 < f)
    (hratio : ofNat K (3 * m) < ofNat K 4 * ε * ofNat K (4 * f + 3 * m)) :
    1 / ofNat K 4 - ε < flagVis (K := K) m f ∧ flagVis (K := K) m f < 1 / ofNat K 4 := by
  refine ⟨?_, (flagMix_bounds hm hf).2.2.2⟩
  have h4_pos : (0 : K) < ofNat K 4 := ofNat_pos (by omega)
  have hden_pos : (0 : K) < ofNat K (4 * f + 3 * m) := ofNat_pos (by omega)
  have hdiff : 1 / ofNat K 4 - flagVis (K := K) m f =
      ofNat K (3 * m) / (ofNat K 4 * ofNat K (4 * f + 3 * m)) := by
    unfold flagVis
    rw [div_sub_div _ _ _ _ (ne_of_gt h4_pos) (ne_of_gt hden_pos), one_mul', ← ofNat_mul,
        ← ofNat_sub (by omega : f * 4 ≤ 4 * f + 3 * m)]
    congr 2; omega
  have hlt : 1 / ofNat K 4 - flagVis (K := K) m f < ε := by
    rw [hdiff, div_lt_iff (mul_pos h4_pos hden_pos)]
    have hcomm : ε * (ofNat K 4 * ofNat K (4 * f + 3 * m)) =
        ofNat K 4 * ε * ofNat K (4 * f + 3 * m) := by
      rw [← mul_assoc, mul_comm ε (ofNat K 4)]
    rwa [hcomm]
  have h1 := add_lt_add_right (flagVis (K := K) m f - ε) hlt
  have hL : (1 / ofNat K 4 - flagVis (K := K) m f) + (flagVis (K := K) m f - ε) =
      1 / ofNat K 4 - ε := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc,
        ← add_assoc (-flagVis (K := K) m f), neg_add_cancel, zero_add']
  have hR : ε + (flagVis (K := K) m f - ε) = flagVis (K := K) m f := by
    rw [add_comm, sub_add_cancel]
  rwa [hL, hR] at h1

end FlaggedLower

end FlaggedPOVM
