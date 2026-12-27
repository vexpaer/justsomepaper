import FlaggedPOVM.OperatorModel

/-!
# Pooled-Repair Lemma (`native-lower.tex`, Lemma 1 / `lem:repair`)

Formalizes the core algebraic and convex-mixture construction of `native-lower.tex`:
given a finite rank-one POVM `M_i = α_i P_i` partitioned into `K_grp` groups, each
equipped with its dimension-deficient Naimark group simulation `F^S` and two-projector
subspace test `(P_{W_S}, P_{W_S^⊥})`, setting `c_i = v (λ - α_i) / (d - s_S)`:

If
  `v * λ * K_grp + ∑_i c_i ≤ 1`  and  `∀ i, c_i ≤ (1 - v) * α_i / d`,
then `Φ_v(M)` is projectively simulable on `ℂ^d` without an ancillary system.
-/

namespace FlaggedPOVM

open OrderedField OperatorSpace

section PooledRepair

attribute [local instance] Classical.propDecidable

variable {K : Type} [OrderedField K] {Op : Type} [OperatorSpace K Op]

/-- Helper: if a sum of nonnegative terms is `0`, every term is `0`. -/
theorem eq_zero_of_fsum_eq_zero {n : Nat} {f : Fin n → K}
    (hf : ∀ i, (0 : K) ≤ f i) (hsum : fsum n f = 0) : ∀ i, f i = 0 := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    simp only [fsum] at hsum
    have h1 : (0 : K) ≤ fsum n (fun i => f i.castSucc) := fsum_nonneg (fun i => hf i.castSucc)
    have h2 : (0 : K) ≤ f (Fin.last n) := hf (Fin.last n)
    have hlast_le : f (Fin.last n) ≤ 0 := by
      have := add_le_add_right (f (Fin.last n)) h1
      rw [zero_add', hsum] at this
      exact this
    have hlast_eq : f (Fin.last n) = 0 := le_antisymm hlast_le h2
    have hinit_eq : fsum n (fun i => f i.castSucc) = 0 := by
      rwa [hlast_eq, add_zero] at hsum
    intro i
    by_cases hi : i = Fin.last n
    · rwa [hi]
    · have hi_lt : i.val < n := by
        have : i.val ≠ n := fun h => hi (Fin.ext h)
        omega
      let i' : Fin n := ⟨i.val, hi_lt⟩
      have heq : i = i'.castSucc := Fin.ext rfl
      rw [heq]
      exact ih (fun j => hf j.castSucc) hinit_eq i'

/-- Partitioning a finite sum over `Fin n` by group assignment `grp : Fin n → Fin k`. -/
theorem fsum_partition {n k : Nat} (grp : Fin n → Fin k) (f : Fin n → K) :
    fsum k (fun g => fsum n (fun i => if grp i = g then f i else 0)) = fsum n f := by
  rw [fsum_comm]
  apply fsum_congr
  intro i
  rw [fsum_congr (g := fun g => if g = grp i then f i else 0) (fun g => by
    by_cases h : g = grp i
    · subst h; simp
    · have h' : grp i ≠ g := fun heq => h heq.symm
      simp [h, h'])]
  exact fsum_single (grp i) (f i)

/-- **Lemma 1 (Pooled repair, `native-lower.tex` §2)**:
    Under the two budget conditions `v λ K_grp + ∑ c_i ≤ 1` and `c_i ≤ (1 - v) α_i / d`,
    the depolarized POVM `Φ_v(M)` is projectively simulable without an ancillary system. -/
theorem pooled_repair_lemma
    {IsProj : (m : Nat) → (Fin m → Op) → Prop}
    (hTriv : IsProj 1 trivialProj)
    {n K_grp : Nat}
    (hn_pos : 0 < n)
    {M : Fin n → Op} {α : Fin n → K}
    (hM_povm : IsPOVM M)
    (hM_tr : ∀ i, tr (M i) = α i)
    (grp : Fin n → Fin K_grp)
    (s : Fin K_grp → Nat)
    (hs_lt : ∀ g, s g < dim (Op := Op))
    (PW PWcomp : Fin K_grp → Op)
    (hPW_comp : ∀ g, opAdd (PW g) (PWcomp g) = opId)
    (hTwoProj : ∀ g, IsProj 2 (fun b : Fin 2 => if b.val = 0 then PW g else PWcomp g))
    {lam v : K}
    (hlam_pos : (0 : K) < lam)
    (hv_nonneg : (0 : K) ≤ v)
    (hα_le_lam : ∀ i, α i ≤ lam)
    -- Dimension-deficient Naimark group simulations `F^g` on `n + 1` outcomes (last = failure)
    (Fgrp : Fin K_grp → Fin (n + 1) → Op)
    (hFgrp_sim : ∀ g, ProjectivelySimulable IsProj (Fgrp g))
    (hFgrp_sum : ∀ g, opSum (n + 1) (Fgrp g) = opId)
    (hFgrp_sig : ∀ g (i : Fin n),
      Fgrp g i.castSucc =
        if grp i = g then
          opAdd (opSmul (1 / lam) (M i))
                (opSmul ((1 - α i / lam) / ofNat K (dim (Op := Op) - s g)) (PWcomp g))
        else opZero)
    -- The two conditions of Lemma 1 (`eq:conditions`):
    (hcond_budget : v * lam * ofNat K K_grp +
      fsum n (fun i => v * (lam - α i) / ofNat K (dim (Op := Op) - s (grp i))) ≤ 1)
    (hcond_local : ∀ i : Fin n,
      v * (lam - α i) / ofNat K (dim (Op := Op) - s (grp i)) ≤
        (1 - v) * α i / ofNat K (dim (Op := Op))) :
    ProjectivelySimulable IsProj (depolarize v M) := by
  have hd_pos : (0 : K) < ofNat K (dim (Op := Op)) := ofNat_pos (dim_pos (Op := Op))
  have hd_ne : ofNat K (dim (Op := Op)) ≠ 0 := ne_of_gt hd_pos
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam_pos
  -- Repair coefficients `c i = v * (lam - α i) / (d - s (grp i)) ≥ 0`
  let c : Fin n → K := fun i => v * (lam - α i) / ofNat K (dim (Op := Op) - s (grp i))
  have hc_nonneg : ∀ i, (0 : K) ≤ c i := fun i =>
    div_nonneg (mul_nonneg hv_nonneg (sub_nonneg.mpr (hα_le_lam i)))
      (ofNat_pos (by have := hs_lt (grp i); omega))
  -- Group repair weights `C_g = ∑_{i : grp i = g} c i ≥ 0`
  let Cgrp : Fin K_grp → K := fun g => fsum n (fun i => if grp i = g then c i else 0)
  have hCgrp_nonneg : ∀ g, (0 : K) ≤ Cgrp g := fun g =>
    fsum_nonneg (fun i => by split; exact hc_nonneg i; exact le_refl 0)
  have hCgrp_sum : fsum K_grp Cgrp = fsum n c := fsum_partition grp c
  -- Always-fail measurement on `n + 1` outcomes (all mass on `Fin.last n`)
  let Qfail : Fin 1 → Fin (n + 1) → K := fun _ j => if j = Fin.last n then 1 else 0
  let Efail : Fin (n + 1) → Op := relabel Qfail trivialProj
  have hEfail_sim : ProjectivelySimulable IsProj Efail := by
    apply ProjectivelySimulable.postprocess Qfail (ProjectivelySimulable.base hTriv)
    · intro _ j; dsimp only [Qfail]; split; exact zero_le_one; exact le_refl 0
    · intro _; exact fsum_single (Fin.last n) 1
  have hEfail_sig : ∀ i : Fin n, Efail i.castSucc = opZero := fun i => by
    unfold Efail relabel trivialProj; dsimp only [Qfail]
    have hne : i.castSucc ≠ Fin.last n := fun h => by
      have := congrArg Fin.val h; simp at this; omega
    simp only [opSum, hne, ↓reduceIte, opZero_smul, opZero_add]
  have hEfail_sum : opSum (n + 1) Efail = opId := by
    simp only [opSum]
    rw [opSum_congr (g := fun _ => opZero) hEfail_sig, opSum_zero, opZero_add]
    unfold Efail relabel trivialProj; dsimp only [Qfail]
    simp only [opSum, ↓reduceIte, opOne_smul, opZero_add]
  -- Two-projector repair measurement `Rgrp g` on `n + 1` outcomes
  let Qrep : Fin K_grp → Fin 2 → Fin (n + 1) → K := fun g b j =>
    if b.val = 0 then
      if h : j.val < n then
        if grp ⟨j.val, h⟩ = g then c ⟨j.val, h⟩ / Cgrp g else 0
      else 0
    else
      if j = Fin.last n then 1 else 0
  let twoP : Fin K_grp → Fin 2 → Op := fun g b => if b.val = 0 then PW g else PWcomp g
  let Rgrp : Fin K_grp → Fin (n + 1) → Op := fun g =>
    if Cgrp g = 0 then Efail else relabel (Qrep g) (twoP g)
  have hRgrp_sim : ∀ g, ProjectivelySimulable IsProj (Rgrp g) := by
    intro g
    dsimp only [Rgrp]
    by_cases h0 : Cgrp g = 0
    · rw [if_pos h0]; exact hEfail_sim
    · rw [if_neg h0]
      have hCg_pos : (0 : K) < Cgrp g := by
        rw [lt_iff_le_not_le]
        exact ⟨hCgrp_nonneg g, fun hle => h0 (le_antisymm hle (hCgrp_nonneg g))⟩
      apply ProjectivelySimulable.postprocess (Qrep g) (ProjectivelySimulable.base (hTwoProj g))
      · intro b j
        dsimp only [Qrep]
        split
        · split
          · split
            · exact div_nonneg (hc_nonneg _) hCg_pos
            · exact le_refl 0
          · exact le_refl 0
        · split
          · exact zero_le_one
          · exact le_refl 0
      · intro b
        dsimp only [Qrep]
        split
        · simp only [fsum]
          have hlast : ¬ (Fin.last n).val < n := by simp
          rw [dif_neg hlast, add_zero]
          have hcongr : ∀ i : Fin n,
              (if h : i.castSucc.val < n then
                if grp ⟨i.castSucc.val, h⟩ = g then c ⟨i.castSucc.val, h⟩ / Cgrp g else 0
              else 0) = (if grp i = g then c i else 0) * inv (Cgrp g) := by
            intro i
            have hi : i.castSucc.val < n := i.isLt
            rw [dif_pos hi]
            have heq_fin : (⟨i.castSucc.val, hi⟩ : Fin n) = i := Fin.ext rfl
            rw [heq_fin]
            by_cases hgi : grp i = g
            · rw [if_pos hgi, if_pos hgi, div_eq_mul_inv]
            · rw [if_neg hgi, if_neg hgi, zero_mul]
          rw [fsum_congr hcongr, fsum_mul_right]
          change Cgrp g * inv (Cgrp g) = 1
          exact mul_inv_cancel' h0
        · exact fsum_single (Fin.last n) 1
  have hRgrp_sig : ∀ g (i : Fin n),
      opSmul (Cgrp g) (Rgrp g i.castSucc) =
        if grp i = g then opSmul (c i) (PW g) else opZero := by
    intro g i
    dsimp only [Rgrp]
    by_cases h0 : Cgrp g = 0
    · rw [if_pos h0, hEfail_sig i, opSmul_zero]
      by_cases hgi : grp i = g
      · rw [if_pos hgi]
        have hci0 : c i = 0 := by
          have hall := eq_zero_of_fsum_eq_zero (fun j => by
            by_cases h : grp j = g
            · rw [if_pos h]; exact hc_nonneg j
            · rw [if_neg h]; exact le_refl 0) h0 i
          rwa [if_pos hgi] at hall
        rw [hci0, opZero_smul]
      · rw [if_neg hgi]
    · rw [if_neg h0]
      unfold relabel
      have h0val : ((Fin.last 0 : Fin 1).castSucc : Fin 2).val = 0 := rfl
      have h1val : (Fin.last 1 : Fin 2).val = 1 := rfl
      have hne_last : i.castSucc ≠ Fin.last n := fun h => by
        have := congrArg Fin.val h; simp at this; omega
      simp only [opSum, Qrep, twoP, h0val, h1val, ↓reduceIte, show (1 : Nat) ≠ 0 by omega,
        hne_last, opZero_smul, opZero_add, opAdd_zero]
      have hi : i.castSucc.val < n := i.isLt
      rw [dif_pos hi]
      have heq_fin : (⟨i.castSucc.val, hi⟩ : Fin n) = i := Fin.ext rfl
      rw [heq_fin]
      by_cases hgi : grp i = g
      · rw [if_pos hgi, if_pos hgi, ← opSmul_smul, mul_comm (Cgrp g), div_mul_cancel h0]
      · rw [if_neg hgi, if_neg hgi, opZero_smul, opSmul_zero]
  have hRgrp_sum : ∀ g, opSum (n + 1) (Rgrp g) = opId := by
    intro g
    dsimp only [Rgrp]
    by_cases h0 : Cgrp g = 0
    · rw [if_pos h0]; exact hEfail_sum
    · rw [if_neg h0]
      unfold relabel
      rw [opSum_comm]
      have h0val : ((Fin.last 0 : Fin 1).castSucc : Fin 2).val = 0 := rfl
      have h1val : (Fin.last 1 : Fin 2).val = 1 := rfl
      have h2 : opSum 2 (fun b => opSum (n + 1) (fun j => opSmul (Qrep g b j) (twoP g b))) =
          opAdd (opSum (n + 1) (fun j => opSmul (Qrep g (Fin.last 0).castSucc j) (PW g)))
                (opSum (n + 1) (fun j => opSmul (Qrep g (Fin.last 1) j) (PWcomp g))) := by
        change opAdd (opAdd opZero _) _ = _
        simp only [twoP, h0val, h1val, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, opZero_add]
      rw [h2, opSum_smul_const, opSum_smul_const]
      have hsum0 : fsum (n + 1) (fun j => Qrep g (Fin.last 0).castSucc j) = 1 := by
        simp only [Qrep, h0val, ↓reduceIte]
        simp only [fsum]
        have hlast : ¬ (Fin.last n).val < n := by simp
        rw [dif_neg hlast, add_zero]
        have hcongr : ∀ i : Fin n,
            (if h : i.castSucc.val < n then
              if grp ⟨i.castSucc.val, h⟩ = g then c ⟨i.castSucc.val, h⟩ / Cgrp g else 0
            else 0) = (if grp i = g then c i else 0) * inv (Cgrp g) := by
          intro i
          have hi : i.castSucc.val < n := i.isLt
          rw [dif_pos hi]
          have heq_fin : (⟨i.castSucc.val, hi⟩ : Fin n) = i := Fin.ext rfl
          rw [heq_fin]
          by_cases hgi : grp i = g
          · rw [if_pos hgi, if_pos hgi, div_eq_mul_inv]
          · rw [if_neg hgi, if_neg hgi, zero_mul]
        rw [fsum_congr hcongr, fsum_mul_right]
        change Cgrp g * inv (Cgrp g) = 1
        exact mul_inv_cancel' h0
      have hsum1 : fsum (n + 1) (fun j => Qrep g (Fin.last 1) j) = 1 := by
        simp only [Qrep, h1val, show (1 : Nat) ≠ 0 by omega, ↓reduceIte]
        exact fsum_single (Fin.last n) 1
      rw [hsum0, hsum1, opOne_smul, opOne_smul, hPW_comp g]
  -- Build the precursor `(n + 1)`-outcome mixture of `K_grp + K_grp + 1` components!
  let wFail : K := 1 - (v * lam * ofNat K K_grp + fsum n c)
  have hwFail_nonneg : (0 : K) ≤ wFail := sub_nonneg.mpr hcond_budget
  -- Combine into 3 top-level mixtures cleanly:
  -- Actually let's use a single flat `Fin (K_grp + K_grp + 1)` mixture!
  let wAll : Fin (K_grp + K_grp + 1) → K := fun idx =>
    if h1 : idx.val < K_grp then v * lam
    else if h2 : idx.val < K_grp + K_grp then Cgrp ⟨idx.val - K_grp, by omega⟩
    else wFail
  let EAll : Fin (K_grp + K_grp + 1) → Fin (n + 1) → Op := fun idx =>
    if h1 : idx.val < K_grp then Fgrp ⟨idx.val, h1⟩
    else if h2 : idx.val < K_grp + K_grp then Rgrp ⟨idx.val - K_grp, by omega⟩
    else Efail
  -- Helper to split `fsum (a + b)` and `opSum (a + b)`
  have fsum_add_split : ∀ (a b : Nat) (f : Fin (a + b) → K),
      fsum (a + b) f = fsum a (fun i => f ⟨i.val, by omega⟩) + fsum b (fun j => f ⟨a + j.val, by omega⟩) := by
    intro a b; induction b with
    | zero => intro f; simp [fsum, add_zero]
    | succ b ih =>
      intro f
      change fsum (a + b + 1) f = _
      simp only [fsum]
      rw [ih (fun k => f k.castSucc), add_assoc]
      rfl
  have opSum_add_split : ∀ (a b : Nat) (f : Fin (a + b) → Op),
      opSum (a + b) f = opAdd (opSum a (fun i => f ⟨i.val, by omega⟩)) (opSum b (fun j => f ⟨a + j.val, by omega⟩)) := by
    intro a b; induction b with
    | zero => intro f; simp [opSum, opAdd_zero]
    | succ b ih =>
      intro f
      change opSum (a + b + 1) f = _
      simp only [opSum]
      rw [ih (fun k => f k.castSucc), opAdd_assoc]
      rfl
  have hwAll_sum : fsum (K_grp + K_grp + 1) wAll = 1 := by
    rw [fsum_add_split (K_grp + K_grp) 1, fsum_add_split K_grp K_grp]
    have h1 : fsum K_grp (fun g => wAll ⟨g.val, by omega⟩) = v * lam * ofNat K K_grp := by
      rw [fsum_congr (g := fun _ => v * lam) (fun g => by dsimp only [wAll]; rw [dif_pos g.isLt])]
      rw [fsum_const, mul_comm]
    have h2 : fsum K_grp (fun g => wAll ⟨K_grp + g.val, by omega⟩) = fsum n c := by
      rw [fsum_congr (g := Cgrp) (fun g => by
        dsimp only [wAll]
        rw [dif_neg (by omega), dif_pos (by omega)]
        congr 1; exact Fin.ext (by dsimp only; omega))]
      exact hCgrp_sum
    have h3 : fsum 1 (fun j => wAll ⟨K_grp + K_grp + j.val, by omega⟩) = wFail := by
      simp only [fsum, zero_add']
      dsimp only [wAll]
      rw [dif_neg (by omega), dif_neg (by omega)]
    rw [h1, h2, h3]
    dsimp only [wFail]
    rw [add_comm _ (1 - _), sub_add_cancel]
  have hwAll_nonneg : ∀ idx, (0 : K) ≤ wAll idx := by
    intro idx; dsimp only [wAll]; split
    · exact mul_nonneg hv_nonneg (le_of_lt hlam_pos)
    · split
      · exact hCgrp_nonneg _
      · exact hwFail_nonneg
  have hEAll_sim : ∀ idx, ProjectivelySimulable IsProj (EAll idx) := by
    intro idx; dsimp only [EAll]; split
    · exact hFgrp_sim _
    · split
      · exact hRgrp_sim _
      · exact hEfail_sim
  have hPrec_sim : ProjectivelySimulable IsProj (mixPOVM wAll EAll) :=
    ProjectivelySimulable.mixture wAll EAll hwAll_nonneg hwAll_sum hEAll_sim
  -- Precursor signal effect at `i : Fin n` is EXACTLY `v • M i + c i • I`!
  have hPrec_sig : ∀ i : Fin n,
      mixPOVM wAll EAll i.castSucc = opAdd (opSmul v (M i)) (opSmul (c i) opId) := by
    intro i
    unfold mixPOVM
    rw [opSum_add_split (K_grp + K_grp) 1, opSum_add_split K_grp K_grp]
    have h1 : opSum K_grp (fun g => opSmul (wAll ⟨g.val, by omega⟩) (EAll ⟨g.val, by omega⟩ i.castSucc)) =
        opAdd (opSmul v (M i)) (opSmul (c i) (PWcomp (grp i))) := by
      rw [opSum_congr (g := fun g => if g = grp i then
          opAdd (opSmul v (M i)) (opSmul (c i) (PWcomp (grp i))) else opZero) (fun g => by
        dsimp only [wAll, EAll]
        rw [dif_pos g.isLt, dif_pos g.isLt, hFgrp_sig g i]
        by_cases hgi : g = grp i
        · subst hgi
          rw [if_pos rfl, if_pos rfl, opSmul_add, ← opSmul_smul, ← opSmul_smul]
          congr 1
          · congr 1; rw [mul_div_assoc, mul_one, mul_div_cancel hlam_ne]
          · congr 1; dsimp only [c]
            rw [mul_div_assoc, mul_assoc v lam, mul_sub, mul_one, mul_comm lam (α i / lam), div_mul_cancel hlam_ne]
        · have hne : grp i ≠ g := fun heq => hgi heq.symm
          rw [if_neg hne, if_neg hgi, opSmul_zero])]
      exact opSum_single (grp i) _
    have h2 : opSum K_grp (fun g => opSmul (wAll ⟨K_grp + g.val, by omega⟩) (EAll ⟨K_grp + g.val, by omega⟩ i.castSucc)) =
        opSmul (c i) (PW (grp i)) := by
      rw [opSum_congr (g := fun g => if g = grp i then opSmul (c i) (PW (grp i)) else opZero) (fun g => by
        dsimp only [wAll, EAll]
        rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)]
        have hfin : (⟨K_grp + g.val - K_grp, by omega⟩ : Fin K_grp) = g := Fin.ext (by dsimp only; omega)
        rw [hfin, hRgrp_sig g i]
        by_cases hgi : g = grp i
        · subst hgi; simp
        · have hne : grp i ≠ g := fun heq => hgi heq.symm
          rw [if_neg hne, if_neg hgi])]
      exact opSum_single (grp i) _
    have h3 : opSum 1 (fun j => opSmul (wAll ⟨K_grp + K_grp + j.val, by omega⟩) (EAll ⟨K_grp + K_grp + j.val, by omega⟩ i.castSucc)) = opZero := by
      simp only [opSum, opZero_add]
      dsimp only [wAll, EAll]
      rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), hEfail_sig i, opSmul_zero]
    rw [h1, h2, h3, opAdd_zero, opAdd_assoc, ← opSmul_add, opAdd_comm (PWcomp (grp i)), hPW_comp (grp i)]
  -- Precursor total sum is `opId`, so pooled failure effect is EXACT scalar `(1 - v - ∑ c_i) • opId`!
  have hPrec_total : opSum (n + 1) (mixPOVM wAll EAll) = opId := by
    unfold mixPOVM
    rw [opSum_comm]
    have hcomp_sum : ∀ idx : Fin (K_grp + K_grp + 1), opSum (n + 1) (EAll idx) = opId := by
      intro idx; dsimp only [EAll]
      split
      · exact hFgrp_sum _
      · split
        · exact hRgrp_sum _
        · exact hEfail_sum
    rw [opSum_congr (fun idx => by rw [opSum_smul, hcomp_sum idx]), opSum_smul_const, hwAll_sum, opOne_smul]
  have hPrec_fail : mixPOVM wAll EAll (Fin.last n) = opSmul (1 - v - fsum n c) opId := by
    simp only [opSum] at hPrec_total
    rw [opSum_congr hPrec_sig, opSum_add, opSum_smul, hM_povm.2, opSum_smul_const, ← opAdd_smul] at hPrec_total
    apply opAdd_left_cancel (C := opSmul (v + fsum n c) opId)
    rw [hPrec_total, ← opAdd_smul]
    have h1 : (v + fsum n c) + (1 - v - fsum n c) = 1 := by
      rw [sub_eq_add_neg, sub_eq_add_neg, add_comm (v + fsum n c), add_assoc, add_assoc,
          ← add_assoc (-fsum n c) v (fsum n c), add_comm (-fsum n c) v, add_assoc v (-fsum n c) (fsum n c),
          neg_add_cancel, add_zero, neg_add_cancel, add_zero]
    rw [h1, opOne_smul]
  -- Now redistribute the scalar pooled failure outcome `Fin.last n` with probabilities `def_i / failCoeff`!
  let def_i : Fin n → K := fun i => (1 - v) * α i / ofNat K (dim (Op := Op)) - c i
  have hdef_nonneg : ∀ i, (0 : K) ≤ def_i i := fun i => sub_nonneg.mpr (hcond_local i)
  have hα_sum : fsum n α = ofNat K (dim (Op := Op)) := by
    rw [← fsum_congr hM_tr, ← tr_opSum, hM_povm.2, tr_id]
  let failCoeff : K := 1 - v - fsum n c
  have hdef_sum : fsum n def_i = failCoeff := by
    dsimp only [def_i, failCoeff]
    rw [fsum_sub]
    congr 1
    rw [fsum_congr (g := fun i => ((1 - v) * inv (ofNat K (dim (Op := Op)))) * α i) (fun i => by
        rw [div_eq_mul_inv, mul_assoc, mul_comm (α i), ← mul_assoc]),
        fsum_mul_left, hα_sum, mul_assoc, inv_mul_cancel hd_ne, mul_one]
  have hfail_nonneg : (0 : K) ≤ failCoeff := by rw [← hdef_sum]; exact fsum_nonneg hdef_nonneg
  let i0 : Fin n := ⟨0, hn_pos⟩
  let Qpost : Fin (n + 1) → Fin n → K := fun j i =>
    if h : j.val < n then (if i.val = j.val then 1 else 0)
    else if failCoeff = 0 then (if i = i0 then 1 else 0)
    else def_i i / failCoeff
  have hfinal_eq : depolarize v M = relabel Qpost (mixPOVM wAll EAll) := by
    funext i
    unfold depolarize relabel
    simp only [opSum]
    have hsig_part : opSum n (fun j : Fin n => opSmul (Qpost j.castSucc i) (mixPOVM wAll EAll j.castSucc)) =
        opAdd (opSmul v (M i)) (opSmul (c i) opId) := by
      rw [opSum_congr (g := fun j : Fin n => if j = i then mixPOVM wAll EAll i.castSucc else opZero) (fun j => by
        dsimp only [Qpost]
        have hjlt : j.castSucc.val < n := j.isLt
        rw [dif_pos hjlt]
        by_cases hji : j = i
        · subst hji; simp [opOne_smul]
        · have hne : i.val ≠ j.castSucc.val := fun hv => hji (Fin.ext hv.symm)
          rw [if_neg hne, if_neg hji, opZero_smul])]
      rw [opSum_single i, hPrec_sig i]
    rw [hsig_part, hPrec_fail]
    have hlast_not_lt : ¬ (Fin.last n).val < n := by simp
    dsimp only [Qpost]
    rw [dif_neg hlast_not_lt, opAdd_assoc, ← opSmul_smul, ← opAdd_smul]
    congr 1
    congr 1
    rw [hM_tr i]
    by_cases hf0 : failCoeff = 0
    · rw [if_pos hf0]
      have hfail_eq0 : 1 - v - fsum n c = 0 := hf0
      rw [hfail_eq0, mul_zero, add_zero]
      have hdef0 : def_i i = 0 := eq_zero_of_fsum_eq_zero hdef_nonneg (hdef_sum.trans hf0) i
      dsimp only [def_i] at hdef0
      have := congrArg (· + c i) hdef0
      rwa [sub_add_cancel, zero_add'] at this
    · rw [if_neg hf0]
      change (1 - v) * α i / ofNat K (dim (Op := Op)) = c i + (def_i i / failCoeff) * failCoeff
      rw [div_mul_cancel hf0]
      dsimp only [def_i]
      rw [add_comm (c i), sub_add_cancel]
  rw [hfinal_eq]
  apply ProjectivelySimulable.postprocess Qpost hPrec_sim
  · intro j i
    dsimp only [Qpost]
    split
    · split; exact zero_le_one; exact le_refl 0
    · split
      · split; exact zero_le_one; exact le_refl 0
      · rename_i hne
        have hf_pos : (0 : K) < failCoeff := by
          rw [lt_iff_le_not_le]
          exact ⟨hfail_nonneg, fun hle => hne (le_antisymm hle hfail_nonneg)⟩
        exact div_nonneg (hdef_nonneg i) hf_pos
  · intro j
    dsimp only [Qpost]
    by_cases hj : j.val < n
    · simp only [hj, ↓reduceDIte]
      let j' : Fin n := ⟨j.val, hj⟩
      rw [fsum_congr (g := fun i : Fin n => if i = j' then 1 else 0) (fun i => by
        by_cases h : i = j'
        · have hv : i.val = j.val := congrArg Fin.val h
          rw [if_pos hv, if_pos h]
        · have hne : i.val ≠ j.val := fun hv => h (Fin.ext hv)
          rw [if_neg hne, if_neg h])]
      exact fsum_single j' 1
    · simp only [hj, ↓reduceDIte]
      by_cases hf0 : failCoeff = 0
      · simp only [hf0, ↓reduceIte]; exact fsum_single i0 1
      · simp only [hf0, ↓reduceIte]
        rw [fsum_congr (g := fun i => def_i i * inv failCoeff) (fun i => div_eq_mul_inv _ _),
            fsum_mul_right, hdef_sum, mul_inv_cancel' hf0]

end PooledRepair

end FlaggedPOVM
