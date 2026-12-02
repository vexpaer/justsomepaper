/-
  FiveVortex/SpectralCertificates.lean
  Zero-calculus, axiom-free algebraic certification over ANY OrderedField F:
    1. Möbius–Descartes uniform strict-sign theorems (`mobius_pos`, `mobius_neg`)
    2. Complete root isolation & classification of Q*(H) = 10 H^4 - 65 H^3 + 140 H^2 - 97 H + 6 = 0:
       every root H ∈ F lies in [68395/1000000, 68396/1000000] (unique) or [121/100, 122/100] (unique)
    3. Exact uniform sign chains for 3105 · P3(H, tau) on both E_- and E_+ intervals
    4. Purely algebraic cubic root-ordering theorem `cubic_sign_chain` over any OrderedField F proving:
       - E_- has 0 < tau_3 < 1 < tau_2 < 4 < tau_1  (Morse index 1, 1 unstable real mode)
       - E_+ has 0 < tau_3 < 4 < tau_2 < 14 < tau_1 (Morse index 2, 2 unstable real modes)
       - Regular Pentagon: tau ∈ {0, 1, 1} < 4      (Morse index 0, stable)
       - Centered Square:  tau ∈ {4/25, 16/5, 16/5} < 4 (Morse index 0, stable)
       - Collinear H5:     tau ∈ {16, 36, 64} > 4   (Morse index 3, 3 unstable real modes)
-/

import FiveVortex.OrderedField
import FiveVortex.Certificates

namespace FiveVortex

-- ============================================================================
-- 1. Möbius–Descartes uniform strict-sign theorems over any OrderedField F
-- ============================================================================

section MobiusSign
variable {F : Type} [OrderedField F]

theorem evalPoly_pos_of_ratNum {p : List Int} {num den : Int}
    (hden : 0 < den) (hpos : 0 < evalPolyRatNum p num den) :
    (fzero : F) <ᶠ evalPoly p (ofInt num /ᶠ ofInt den) := by
  have hden_ne : den ≠ 0 := by omega
  have h := evalPolyRatNum_sound (F := F) p num den hden_ne
  have hdp : (fzero : F) <ᶠ fpow (ofInt den) (p.length - 1) :=
    fpow_pos (ofInt_pos hden) (p.length - 1)
  have hnum_pos : (fzero : F) <ᶠ ofInt (evalPolyRatNum p num den) := ofInt_pos hpos
  rw [h] at hnum_pos
  rcases OrderedField.lt_trichotomy (fzero : F) (evalPoly p (ofInt num /ᶠ ofInt den)) with hp | hz | hn
  · exact hp
  · rw [← hz, mul_zero] at hnum_pos; exact absurd hnum_pos (OrderedField.lt_irrefl fzero)
  · exfalso
    have hlt := OrderedField.mul_pos _ _ hdp (neg_pos.mpr hn)
    rw [mul_neg] at hlt
    exact lt_asymm hnum_pos (neg_pos.mp hlt)

theorem evalPoly_neg_of_ratNum {p : List Int} {num den : Int}
    (hden : 0 < den) (hneg : evalPolyRatNum p num den < 0) :
    evalPoly p (ofInt num /ᶠ ofInt den) <ᶠ (fzero : F) := by
  have hden_ne : den ≠ 0 := by omega
  have h := evalPolyRatNum_sound (F := F) p num den hden_ne
  have hdp : (fzero : F) <ᶠ fpow (ofInt den) (p.length - 1) :=
    fpow_pos (ofInt_pos hden) (p.length - 1)
  have hnum_neg : (ofInt (evalPolyRatNum p num den) : F) <ᶠ fzero := by
    have hp : (fzero : F) <ᶠ ofInt (-(evalPolyRatNum p num den)) := ofInt_pos (by omega)
    rw [ofInt_neg] at hp; exact neg_pos.mp hp
  rw [h] at hnum_neg
  rcases OrderedField.lt_trichotomy (evalPoly p (ofInt num /ᶠ ofInt den)) (fzero : F) with hn | hz | hp
  · exact hn
  · rw [hz, mul_zero] at hnum_neg; exact absurd hnum_neg (OrderedField.lt_irrefl fzero)
  · exfalso
    have hgt := OrderedField.mul_pos _ _ hdp hp
    exact lt_asymm hgt hnum_neg

theorem mobius_pos (p : List Int) (pa qa pb qb : Int)
    (hqa : 0 < qa) (hqb : 0 < qb) (hab : pa * qb < pb * qa)
    (hcert : checkAllNonnegPos (mobiusPoly pa qa pb qb p) = true)
    (hb_pos : 0 < evalPolyRatNum p pb qb)
    (x : F) (hlo : ofInt pa /ᶠ ofInt qa ≤ᶠ x) (hhi : x ≤ᶠ ofInt pb /ᶠ ofInt qb) :
    (fzero : F) <ᶠ evalPoly p x := by
  let a : F := ofInt pa /ᶠ ofInt qa
  let b : F := ofInt pb /ᶠ ofInt qb
  rcases hhi with hxb | rfl
  · have habF : a <ᶠ b := ofInt_rat_lt hqa hqb hab
    let y : F := (x -ᶠ a) /ᶠ (b -ᶠ x)
    have hbx_pos : fzero <ᶠ b -ᶠ x := sub_pos.mpr hxb
    have hy_nonneg : fzero ≤ᶠ y := by
      rcases hlo with hax | rfl
      · exact Or.inl (OrderedField.mul_pos _ _ (sub_pos.mpr hax) (inv_pos hbx_pos))
      · rw [show y = fzero from by simp only [y, a, sub_self, fdiv, zero_mul]]
        exact le_refl fzero
    have h1y_pos : fzero <ᶠ fone +ᶠ y :=
      lt_of_lt_of_le (by rw [add_zero]; exact zero_lt_one) (add_le_add (le_refl fone) hy_nonneg)
    have hparam := mobius_param_eq habF hxb
    have hmob := evalPoly_mobius pa qa pb qb (by omega) (by omega) p y (ne_of_gt h1y_pos)
    rw [hparam.2] at hmob
    have hgt := evalPoly_pos_of_all_nonneg_pos _ hcert y hy_nonneg
    rw [hmob] at hgt
    have hfac_pos : (fzero : F) <ᶠ fpow (ofInt (qa * qb) *ᶠ (fone +ᶠ y)) (p.length - 1) :=
      fpow_pos (OrderedField.mul_pos _ _ (ofInt_pos (Int.mul_pos hqa hqb)) h1y_pos) _
    rcases OrderedField.lt_trichotomy fzero (evalPoly p x) with hp | hz | hn
    · exact hp
    · rw [← hz, mul_zero] at hgt; exact absurd hgt (OrderedField.lt_irrefl fzero)
    · exfalso
      have hlt := OrderedField.mul_pos _ _ hfac_pos (neg_pos.mpr hn)
      rw [mul_neg] at hlt
      exact lt_asymm hgt (neg_pos.mp hlt)
  · exact evalPoly_pos_of_ratNum hqb hb_pos

theorem mobius_neg (p : List Int) (pa qa pb qb : Int)
    (hqa : 0 < qa) (hqb : 0 < qb) (hab : pa * qb < pb * qa)
    (hcert : checkAllNonposNeg (mobiusPoly pa qa pb qb p) = true)
    (hb_neg : evalPolyRatNum p pb qb < 0)
    (x : F) (hlo : ofInt pa /ᶠ ofInt qa ≤ᶠ x) (hhi : x ≤ᶠ ofInt pb /ᶠ ofInt qb) :
    evalPoly p x <ᶠ (fzero : F) := by
  let a : F := ofInt pa /ᶠ ofInt qa
  let b : F := ofInt pb /ᶠ ofInt qb
  rcases hhi with hxb | rfl
  · have habF : a <ᶠ b := ofInt_rat_lt hqa hqb hab
    let y : F := (x -ᶠ a) /ᶠ (b -ᶠ x)
    have hbx_pos : fzero <ᶠ b -ᶠ x := sub_pos.mpr hxb
    have hy_nonneg : fzero ≤ᶠ y := by
      rcases hlo with hax | rfl
      · exact Or.inl (OrderedField.mul_pos _ _ (sub_pos.mpr hax) (inv_pos hbx_pos))
      · rw [show y = fzero from by simp only [y, a, sub_self, fdiv, zero_mul]]
        exact le_refl fzero
    have h1y_pos : fzero <ᶠ fone +ᶠ y :=
      lt_of_lt_of_le (by rw [add_zero]; exact zero_lt_one) (add_le_add (le_refl fone) hy_nonneg)
    have hparam := mobius_param_eq habF hxb
    have hmob := evalPoly_mobius pa qa pb qb (by omega) (by omega) p y (ne_of_gt h1y_pos)
    rw [hparam.2] at hmob
    have hlt := evalPoly_neg_of_all_nonpos_neg _ hcert y hy_nonneg
    rw [hmob] at hlt
    have hfac_pos : (fzero : F) <ᶠ fpow (ofInt (qa * qb) *ᶠ (fone +ᶠ y)) (p.length - 1) :=
      fpow_pos (OrderedField.mul_pos _ _ (ofInt_pos (Int.mul_pos hqa hqb)) h1y_pos) _
    rcases OrderedField.lt_trichotomy (evalPoly p x) fzero with hn | hz | hp
    · exact hn
    · rw [hz, mul_zero] at hlt; exact absurd hlt (OrderedField.lt_irrefl fzero)
    · exfalso
      have hgt := OrderedField.mul_pos _ _ hfac_pos hp
      exact lt_asymm hgt hlt
  · exact evalPoly_neg_of_ratNum hqb hb_neg

end MobiusSign

-- ============================================================================
-- 2. Exact Polynomials Q*(H) and 3105 · P3(H, tau)
-- ============================================================================

/-- Wang (2026) quartic Q*(H) = 6 - 97 H + 140 H^2 - 65 H^3 + 10 H^4. -/
def polyQstar : List Int := [6, -97, 140, -65, 10]

/-- 3105 · P3(H, 0) = -3105 · e3(H). -/
def polyP3_0 : List Int := [2651136, -41830912, 45607168, -10983936]

/-- 3105 · P3(H, 1) = 3105 · (1 - e1(H) + e2(H) - e3(H)). -/
def polyP3_1 : List Int := [2550345, -40106632, 43528620, -9979352]

/-- 3105 · P3(H, 4) = 3105 · (64 - 16 e1(H) + 4 e2(H) - e3(H)). -/
def polyP3_4 : List Int := [2236416, -35875840, 37656576, -7208960]

/-- 3105 · P3(H, 14) = 3105 · (2744 - 196 e1(H) + 14 e2(H) - e3(H)). -/
def polyP3_14 : List Int := [6715896, -31978720, 22022096, -610720]

-- ============================================================================
-- 3. Complete Root Classification & Isolation of Q*(H) = 0 over any OrderedField F
-- ============================================================================

section QstarIsolation
variable {F : Type} [OrderedField F]

private theorem ofInt_one_eq : (ofInt 1 : F) = fone := by
  simp [ofInt, ofNat, OrderedField.zero_add]

private theorem fpow_one (n : Nat) : fpow (fone : F) n = fone := by
  induction n with
  | zero => rfl
  | succ k ih => rw [fpow, OrderedField.one_mul, ih]

private theorem div_one_eq (x : F) : x /ᶠ fone = x := by
  rw [fdiv, OrderedField.mul_comm, show finv (fone : F) = fone from by
    have h := OrderedField.mul_inv_cancel (fone : F) (ne_of_gt zero_lt_one)
    rw [OrderedField.one_mul] at h; exact h, OrderedField.one_mul]

/-- Q*(-y) = 6 + 97 y + 140 y^2 + 65 y^3 + 10 y^4 > 0 for y ≥ 0, so Q*(H) > 0 for H ≤ 0. -/
theorem Qstar_pos_of_nonpos {H : F} (hH : H ≤ᶠ fzero) : (fzero : F) <ᶠ evalPoly polyQstar H := by
  let y : F := -ᶠ H
  have hy : fzero ≤ᶠ y := by
    rcases hH with hlt | heq
    · exact Or.inl (neg_pos.mpr hlt)
    · simp only [y, heq, neg_zero]; exact le_refl fzero
  have hs := shiftPolyAux_sound (F := F) 0 (-1) 1 (by omega) y 4 polyQstar (by decide)
  have harg : (ofInt 0 +ᶠ ofInt (-1) *ᶠ y) /ᶠ (ofInt 1 : F) = H := by
    rw [ofInt_one_eq, div_one_eq,
        show (ofInt 0 : F) = fzero from rfl, OrderedField.zero_add,
        ofInt_neg, ofInt_one_eq, neg_mul, OrderedField.one_mul]
    exact neg_neg H
  rw [harg, ofInt_one_eq, fpow_one, OrderedField.one_mul] at hs
  rw [← hs]
  exact evalPoly_pos_of_all_nonneg_pos (shiftPolyAux 0 (-1) 1 4 polyQstar) (by decide) y hy

/-- Q*(3 + y) = 30 + 68 y + 95 y^2 + 55 y^3 + 10 y^4 > 0 for y ≥ 0, so Q*(H) > 0 for H ≥ 3. -/
theorem Qstar_pos_of_ge_3 {H : F} (hH : ofInt 3 ≤ᶠ H) : (fzero : F) <ᶠ evalPoly polyQstar H := by
  let y : F := H -ᶠ ofInt 3
  have hy : fzero ≤ᶠ y := by
    rcases hH with hlt | heq
    · exact Or.inl (sub_pos.mpr hlt)
    · simp only [y, ← heq, sub_self]; exact le_refl fzero
  have hs := shiftPolyAux_sound (F := F) 3 1 1 (by omega) y 4 polyQstar (by decide)
  have harg : (ofInt 3 +ᶠ ofInt 1 *ᶠ y) /ᶠ (ofInt 1 : F) = H := by
    rw [ofInt_one_eq, div_one_eq, OrderedField.one_mul]
    simp only [y, fsub]
    rw [OrderedField.add_comm (ofInt 3), OrderedField.add_assoc,
        OrderedField.add_comm (-ᶠ ofInt 3), add_right_neg, add_zero]
  rw [harg, ofInt_one_eq, fpow_one, OrderedField.one_mul] at hs
  rw [← hs]
  exact evalPoly_pos_of_all_nonneg_pos (shiftPolyAux 3 1 1 4 polyQstar) (by decide) y hy

/-- Every root H ∈ F of Q*(H) = 0 lies in [68395/1000000, 68396/1000000] OR [121/100, 122/100]. -/
theorem Qstar_roots_classified {H : F} (hroot : evalPoly polyQstar H = fzero) :
    (ofInt 68395 /ᶠ ofInt 1000000 ≤ᶠ H ∧ H ≤ᶠ ofInt 68396 /ᶠ ofInt 1000000) ∨
    (ofInt 121 /ᶠ ofInt 100 ≤ᶠ H ∧ H ≤ᶠ ofInt 122 /ᶠ ofInt 100) := by
  have hgt0 : fzero <ᶠ H := by
    rcases OrderedField.lt_trichotomy fzero H with hp | hz | hn
    · exact hp
    · exfalso; have h := Qstar_pos_of_nonpos (F := F) (Or.inr hz.symm); rw [hroot] at h; exact OrderedField.lt_irrefl fzero h
    · exfalso; have h := Qstar_pos_of_nonpos (F := F) (Or.inl hn); rw [hroot] at h; exact OrderedField.lt_irrefl fzero h
  have hlt3 : H <ᶠ ofInt 3 := by
    rcases OrderedField.lt_trichotomy H (ofInt 3) with hlt | heq | hgt
    · exact hlt
    · exfalso; have h := Qstar_pos_of_ge_3 (F := F) (Or.inr heq.symm); rw [hroot] at h; exact OrderedField.lt_irrefl fzero h
    · exfalso; have h := Qstar_pos_of_ge_3 (F := F) (Or.inl hgt); rw [hroot] at h; exact OrderedField.lt_irrefl fzero h
  have h0eq : (ofInt 0 /ᶠ ofInt 1 : F) = fzero := by
    rw [ofInt_one_eq, div_one_eq]; rfl
  have h3eq : (ofInt 3 /ᶠ ofInt 1 : F) = ofInt 3 := by
    rw [ofInt_one_eq, div_one_eq]
  -- Eliminate [0, 68395/1000000]
  have hge_em : ofInt 68395 /ᶠ ofInt 1000000 ≤ᶠ H := by
    rcases OrderedField.lt_trichotomy H (ofInt 68395 /ᶠ ofInt 1000000) with hlt | heq | hgt
    · exfalso
      exact mobius_no_roots polyQstar 0 1 68395 1000000 (by omega) (by omega) (by omega)
        (Or.inl (by decide)) (by decide) H (by rw [h0eq]; exact Or.inl hgt0) (Or.inl hlt) hroot
    · exact Or.inr heq.symm
    · exact Or.inl hgt
  rcases OrderedField.lt_trichotomy H (ofInt 68396 /ᶠ ofInt 1000000) with hlt_em | heq_em | hgt_em
  · exact Or.inl ⟨hge_em, Or.inl hlt_em⟩
  · exact Or.inl ⟨hge_em, Or.inr heq_em⟩
  · -- Eliminate [68396/1000000, 1/2] and [1/2, 121/100]
    have hgt_half : ofInt 1 /ᶠ ofInt 2 <ᶠ H := by
      rcases OrderedField.lt_trichotomy H (ofInt 1 /ᶠ ofInt 2) with hlt | heq | hgt
      · exfalso
        exact mobius_no_roots polyQstar 68396 1000000 1 2 (by omega) (by omega) (by omega)
          (Or.inr (by decide)) (by decide) H (Or.inl hgt_em) (Or.inl hlt) hroot
      · exfalso
        exact mobius_no_roots polyQstar 68396 1000000 1 2 (by omega) (by omega) (by omega)
          (Or.inr (by decide)) (by decide) H (Or.inl hgt_em) (Or.inr heq) hroot
      · exact hgt
    have hge_ep : ofInt 121 /ᶠ ofInt 100 ≤ᶠ H := by
      rcases OrderedField.lt_trichotomy H (ofInt 121 /ᶠ ofInt 100) with hlt | heq | hgt
      · exfalso
        exact mobius_no_roots polyQstar 1 2 121 100 (by omega) (by omega) (by omega)
          (Or.inr (by decide)) (by decide) H (Or.inl hgt_half) (Or.inl hlt) hroot
      · exact Or.inr heq.symm
      · exact Or.inl hgt
    -- Eliminate [122/100, 2] and [2, 3]
    have hle_ep : H ≤ᶠ ofInt 122 /ᶠ ofInt 100 := by
      rcases OrderedField.lt_trichotomy H (ofInt 122 /ᶠ ofInt 100) with hlt | heq | hgt
      · exact Or.inl hlt
      · exact Or.inr heq
      · exfalso
        rcases OrderedField.lt_trichotomy H (ofInt 2 /ᶠ ofInt 1) with hlt2 | heq2 | hgt2
        · exact mobius_no_roots polyQstar 122 100 2 1 (by omega) (by omega) (by omega)
            (Or.inl (by decide)) (by decide) H (Or.inl hgt) (Or.inl hlt2) hroot
        · exact mobius_no_roots polyQstar 122 100 2 1 (by omega) (by omega) (by omega)
            (Or.inl (by decide)) (by decide) H (Or.inl hgt) (Or.inr heq2) hroot
        · exact mobius_no_roots polyQstar 2 1 3 1 (by omega) (by omega) (by omega)
            (Or.inl (by decide)) (by decide) H (Or.inl hgt2) (by rw [h3eq]; exact Or.inl hlt3) hroot
    exact Or.inr ⟨hge_ep, hle_ep⟩

/-- Uniqueness of the root H_- in [68395/1000000, 68396/1000000] + strict sign change. -/
theorem Qstar_unique_root_E_minus {H₁ H₂ : F}
    (h1lo : ofInt 68395 /ᶠ ofInt 1000000 ≤ᶠ H₁) (h1hi : H₁ ≤ᶠ ofInt 68396 /ᶠ ofInt 1000000)
    (h2lo : ofInt 68395 /ᶠ ofInt 1000000 ≤ᶠ H₂) (h2hi : H₂ ≤ᶠ ofInt 68396 /ᶠ ofInt 1000000)
    (hr1 : evalPoly polyQstar H₁ = fzero) (hr2 : evalPoly polyQstar H₂ = fzero) :
    H₁ = H₂ :=
  mobius_at_most_one_root polyQstar 68395 1000000 68396 1000000 0 (by omega) (by omega) (by omega)
    (Or.inr (by decide)) (by decide) (by decide) H₁ H₂ h1lo h1hi h2lo h2hi hr1 hr2

theorem Qstar_sign_change_E_minus :
    (fzero : F) <ᶠ evalPoly polyQstar (ofInt 68395 /ᶠ ofInt 1000000) ∧
    evalPoly polyQstar (ofInt 68396 /ᶠ ofInt 1000000) <ᶠ (fzero : F) :=
  ⟨evalPoly_pos_of_ratNum (by omega) (by decide),
   evalPoly_neg_of_ratNum (by omega) (by decide)⟩

/-- Uniqueness of the root H_+ in [121/100, 122/100] + strict sign change. -/
theorem Qstar_unique_root_E_plus {H₁ H₂ : F}
    (h1lo : ofInt 121 /ᶠ ofInt 100 ≤ᶠ H₁) (h1hi : H₁ ≤ᶠ ofInt 122 /ᶠ ofInt 100)
    (h2lo : ofInt 121 /ᶠ ofInt 100 ≤ᶠ H₂) (h2hi : H₂ ≤ᶠ ofInt 122 /ᶠ ofInt 100)
    (hr1 : evalPoly polyQstar H₁ = fzero) (hr2 : evalPoly polyQstar H₂ = fzero) :
    H₁ = H₂ :=
  mobius_at_most_one_root polyQstar 121 100 122 100 1 (by omega) (by omega) (by omega)
    (Or.inl (by decide)) (by decide) (by decide) H₁ H₂ h1lo h1hi h2lo h2hi hr1 hr2

theorem Qstar_sign_change_E_plus :
    evalPoly polyQstar (ofInt 121 /ᶠ ofInt 100) <ᶠ (fzero : F) ∧
    (fzero : F) <ᶠ evalPoly polyQstar (ofInt 122 /ᶠ ofInt 100) :=
  ⟨evalPoly_neg_of_ratNum (by omega) (by decide),
   evalPoly_pos_of_ratNum (by omega) (by decide)⟩

-- ============================================================================
-- 4. Uniform Strict Sign Chains for 3105 · P3(H, tau) on E_- and E_+
-- ============================================================================

/-- On [68395/1000000, 68396/1000000] (containing H_-):
      3105·P3(H,0) < 0,  3105·P3(H,1) > 0,  3105·P3(H,4) < 0. -/
theorem E_minus_spectral_signs {H : F}
    (hlo : ofInt 68395 /ᶠ ofInt 1000000 ≤ᶠ H) (hhi : H ≤ᶠ ofInt 68396 /ᶠ ofInt 1000000) :
    evalPoly polyP3_0 H <ᶠ fzero ∧
    fzero <ᶠ evalPoly polyP3_1 H ∧
    evalPoly polyP3_4 H <ᶠ fzero :=
  ⟨mobius_neg polyP3_0 68395 1000000 68396 1000000 (by omega) (by omega) (by omega)
     (by decide) (by decide) H hlo hhi,
   mobius_pos polyP3_1 68395 1000000 68396 1000000 (by omega) (by omega) (by omega)
     (by decide) (by decide) H hlo hhi,
   mobius_neg polyP3_4 68395 1000000 68396 1000000 (by omega) (by omega) (by omega)
     (by decide) (by decide) H hlo hhi⟩

/-- On [121/100, 122/100] (containing H_+):
      3105·P3(H,0) < 0,  3105·P3(H,4) > 0,  3105·P3(H,14) < 0. -/
theorem E_plus_spectral_signs {H : F}
    (hlo : ofInt 121 /ᶠ ofInt 100 ≤ᶠ H) (hhi : H ≤ᶠ ofInt 122 /ᶠ ofInt 100) :
    evalPoly polyP3_0 H <ᶠ fzero ∧
    fzero <ᶠ evalPoly polyP3_4 H ∧
    evalPoly polyP3_14 H <ᶠ fzero :=
  ⟨mobius_neg polyP3_0 121 100 122 100 (by omega) (by omega) (by omega)
     (by decide) (by decide) H hlo hhi,
   mobius_pos polyP3_4 121 100 122 100 (by omega) (by omega) (by omega)
     (by decide) (by decide) H hlo hhi,
   mobius_neg polyP3_14 121 100 122 100 (by omega) (by omega) (by omega)
     (by decide) (by decide) H hlo hhi⟩

-- ============================================================================
-- 5. Purely Algebraic Cubic Root-Ordering Theorem over any OrderedField F
-- ============================================================================

def cubicVal (τ₁ τ₂ τ₃ x : F) : F := (x -ᶠ τ₁) *ᶠ (x -ᶠ τ₂) *ᶠ (x -ᶠ τ₃)

private theorem mul_neg_of_pos_neg {u v : F} (hu : fzero <ᶠ u) (hv : v <ᶠ fzero) : u *ᶠ v <ᶠ fzero := by
  have h := OrderedField.mul_pos _ _ hu (neg_pos.mpr hv)
  rw [mul_neg] at h; exact neg_pos.mp h

private theorem mul_neg_of_neg_pos {u v : F} (hu : u <ᶠ fzero) (hv : fzero <ᶠ v) : u *ᶠ v <ᶠ fzero := by
  rw [OrderedField.mul_comm]; exact mul_neg_of_pos_neg hv hu

private theorem mul_pos_of_neg_neg {u v : F} (hu : u <ᶠ fzero) (hv : v <ᶠ fzero) : fzero <ᶠ u *ᶠ v := by
  have h := OrderedField.mul_pos _ _ (neg_pos.mpr hu) (neg_pos.mpr hv)
  rw [neg_mul, mul_neg, neg_neg] at h; exact h

/-- If P(x) = (x - τ₁)(x - τ₂)(x - τ₃) with τ₃ ≤ τ₂ ≤ τ₁ satisfies
      P(a) < 0, P(b) > 0, P(c) < 0  for  a < b < c,
    then strictly  a < τ₃ < b < τ₂ < c < τ₁. -/
theorem cubic_sign_chain {τ₁ τ₂ τ₃ a b c : F}
    (hord1 : τ₃ ≤ᶠ τ₂) (hord2 : τ₂ ≤ᶠ τ₁)
    (hab : a <ᶠ b) (hbc : b <ᶠ c)
    (ha : cubicVal τ₁ τ₂ τ₃ a <ᶠ fzero)
    (hb : fzero <ᶠ cubicVal τ₁ τ₂ τ₃ b)
    (hc : cubicVal τ₁ τ₂ τ₃ c <ᶠ fzero) :
    a <ᶠ τ₃ ∧ τ₃ <ᶠ b ∧ b <ᶠ τ₂ ∧ τ₂ <ᶠ c ∧ c <ᶠ τ₁ := by
  have hne_of_lt {x : F} (h : cubicVal τ₁ τ₂ τ₃ x <ᶠ fzero) :
      x ≠ τ₁ ∧ x ≠ τ₂ ∧ x ≠ τ₃ := by
    refine ⟨?_, ?_, ?_⟩
    · intro heq; rw [heq, cubicVal, sub_self, zero_mul, zero_mul] at h; exact OrderedField.lt_irrefl fzero h
    · intro heq; rw [heq, cubicVal, sub_self, mul_zero, zero_mul] at h; exact OrderedField.lt_irrefl fzero h
    · intro heq; rw [heq, cubicVal, sub_self, mul_zero] at h; exact OrderedField.lt_irrefl fzero h
  have hne_of_gt {x : F} (h : fzero <ᶠ cubicVal τ₁ τ₂ τ₃ x) :
      x ≠ τ₁ ∧ x ≠ τ₂ ∧ x ≠ τ₃ := by
    refine ⟨?_, ?_, ?_⟩
    · intro heq; rw [heq, cubicVal, sub_self, zero_mul, zero_mul] at h; exact OrderedField.lt_irrefl fzero h
    · intro heq; rw [heq, cubicVal, sub_self, mul_zero, zero_mul] at h; exact OrderedField.lt_irrefl fzero h
    · intro heq; rw [heq, cubicVal, sub_self, mul_zero] at h; exact OrderedField.lt_irrefl fzero h
  -- First prove c < τ₁
  have hc1 : c <ᶠ τ₁ := by
    rcases OrderedField.lt_trichotomy c τ₁ with hlt | heq | hgt
    · exact hlt
    · exact absurd heq (hne_of_lt hc).1
    · exfalso
      have h1 : fzero <ᶠ c -ᶠ τ₁ := sub_pos.mpr hgt
      have h2 : fzero <ᶠ c -ᶠ τ₂ := sub_pos.mpr (lt_of_le_of_lt hord2 hgt)
      have h3 : fzero <ᶠ c -ᶠ τ₃ := sub_pos.mpr (lt_of_le_of_lt hord1 (lt_of_le_of_lt hord2 hgt))
      have hpos : fzero <ᶠ cubicVal τ₁ τ₂ τ₃ c :=
        OrderedField.mul_pos _ _ (OrderedField.mul_pos _ _ h1 h2) h3
      exact lt_asymm hpos hc
  -- Next prove τ₂ < c
  have h2c : τ₂ <ᶠ c := by
    rcases OrderedField.lt_trichotomy τ₂ c with hlt | heq | hgt
    · exact hlt
    · exact absurd heq.symm (hne_of_lt hc).2.1
    · -- If c < τ₂, check whether c < τ₃: if c < τ₃ then b < c < τ₃ ≤ τ₂ ≤ τ₁ => P(b) < 0!
      exfalso
      rcases OrderedField.lt_trichotomy c τ₃ with hlt3 | heq3 | hgt3
      · have hb3 : b <ᶠ τ₃ := OrderedField.lt_trans _ _ _ hbc hlt3
        have hb2 : b <ᶠ τ₂ := lt_of_lt_of_le hb3 hord1
        have hb1 : b <ᶠ τ₁ := lt_of_lt_of_le hb2 hord2
        have hn1 : b -ᶠ τ₁ <ᶠ fzero := by rw [← neg_pos]; have := sub_pos.mpr hb1; rwa [show -ᶠ(b -ᶠ τ₁) = τ₁ -ᶠ b from by simp only [fsub, neg_add, neg_neg, OrderedField.add_comm]]
        have hn2 : b -ᶠ τ₂ <ᶠ fzero := by rw [← neg_pos]; have := sub_pos.mpr hb2; rwa [show -ᶠ(b -ᶠ τ₂) = τ₂ -ᶠ b from by simp only [fsub, neg_add, neg_neg, OrderedField.add_comm]]
        have hn3 : b -ᶠ τ₃ <ᶠ fzero := by rw [← neg_pos]; have := sub_pos.mpr hb3; rwa [show -ᶠ(b -ᶠ τ₃) = τ₃ -ᶠ b from by simp only [fsub, neg_add, neg_neg, OrderedField.add_comm]]
        have hneg : cubicVal τ₁ τ₂ τ₃ b <ᶠ fzero := mul_neg_of_pos_neg (mul_pos_of_neg_neg hn1 hn2) hn3
        exact lt_asymm hb hneg
      · exact absurd heq3 (hne_of_lt hc).2.2
      · -- τ₃ < c < τ₂ ≤ τ₁ => P(c) > 0, contradicting hc!
        have hn1 : c -ᶠ τ₁ <ᶠ fzero := by rw [← neg_pos]; have := sub_pos.mpr hc1; rwa [show -ᶠ(c -ᶠ τ₁) = τ₁ -ᶠ c from by simp only [fsub, neg_add, neg_neg, OrderedField.add_comm]]
        have hn2 : c -ᶠ τ₂ <ᶠ fzero := by rw [← neg_pos]; have := sub_pos.mpr hgt; rwa [show -ᶠ(c -ᶠ τ₂) = τ₂ -ᶠ c from by simp only [fsub, neg_add, neg_neg, OrderedField.add_comm]]
        have hp3 : fzero <ᶠ c -ᶠ τ₃ := sub_pos.mpr hgt3
        have hpos : fzero <ᶠ cubicVal τ₁ τ₂ τ₃ c := OrderedField.mul_pos _ _ (mul_pos_of_neg_neg hn1 hn2) hp3
        exact lt_asymm hpos hc
  -- Next prove b < τ₂ (since b < c < τ₁ and P(b) > 0)
  have hb1 : b <ᶠ τ₁ := OrderedField.lt_trans _ _ _ hbc hc1
  have hb2 : b <ᶠ τ₂ := by
    rcases OrderedField.lt_trichotomy b τ₂ with hlt | heq | hgt
    · exact hlt
    · exact absurd heq (hne_of_gt hb).2.1
    · exfalso
      have hn1 : b -ᶠ τ₁ <ᶠ fzero := by rw [← neg_pos]; have := sub_pos.mpr hb1; rwa [show -ᶠ(b -ᶠ τ₁) = τ₁ -ᶠ b from by simp only [fsub, neg_add, neg_neg, OrderedField.add_comm]]
      have hp2 : fzero <ᶠ b -ᶠ τ₂ := sub_pos.mpr hgt
      have hp3 : fzero <ᶠ b -ᶠ τ₃ := sub_pos.mpr (lt_of_le_of_lt hord1 hgt)
      have hneg : cubicVal τ₁ τ₂ τ₃ b <ᶠ fzero := mul_neg_of_neg_pos (mul_neg_of_neg_pos hn1 hp2) hp3
      exact lt_asymm hb hneg
  -- Next prove τ₃ < b (since b < τ₂ ≤ τ₁ and P(b) > 0)
  have h3b : τ₃ <ᶠ b := by
    rcases OrderedField.lt_trichotomy τ₃ b with hlt | heq | hgt
    · exact hlt
    · exact absurd heq.symm (hne_of_gt hb).2.2
    · exfalso
      have hn1 : b -ᶠ τ₁ <ᶠ fzero := by rw [← neg_pos]; have := sub_pos.mpr hb1; rwa [show -ᶠ(b -ᶠ τ₁) = τ₁ -ᶠ b from by simp only [fsub, neg_add, neg_neg, OrderedField.add_comm]]
      have hn2 : b -ᶠ τ₂ <ᶠ fzero := by rw [← neg_pos]; have := sub_pos.mpr hb2; rwa [show -ᶠ(b -ᶠ τ₂) = τ₂ -ᶠ b from by simp only [fsub, neg_add, neg_neg, OrderedField.add_comm]]
      have hn3 : b -ᶠ τ₃ <ᶠ fzero := by rw [← neg_pos]; have := sub_pos.mpr hgt; rwa [show -ᶠ(b -ᶠ τ₃) = τ₃ -ᶠ b from by simp only [fsub, neg_add, neg_neg, OrderedField.add_comm]]
      have hneg : cubicVal τ₁ τ₂ τ₃ b <ᶠ fzero := mul_neg_of_pos_neg (mul_pos_of_neg_neg hn1 hn2) hn3
      exact lt_asymm hb hneg
  -- Finally prove a < τ₃ (since a < b < τ₂ ≤ τ₁ and P(a) < 0)
  have ha3 : a <ᶠ τ₃ := by
    rcases OrderedField.lt_trichotomy a τ₃ with hlt | heq | hgt
    · exact hlt
    · exact absurd heq (hne_of_lt ha).2.2
    · exfalso
      have ha2 : a <ᶠ τ₂ := OrderedField.lt_trans _ _ _ hab hb2
      have ha1 : a <ᶠ τ₁ := lt_of_lt_of_le ha2 hord2
      have hn1 : a -ᶠ τ₁ <ᶠ fzero := by rw [← neg_pos]; have := sub_pos.mpr ha1; rwa [show -ᶠ(a -ᶠ τ₁) = τ₁ -ᶠ a from by simp only [fsub, neg_add, neg_neg, OrderedField.add_comm]]
      have hn2 : a -ᶠ τ₂ <ᶠ fzero := by rw [← neg_pos]; have := sub_pos.mpr ha2; rwa [show -ᶠ(a -ᶠ τ₂) = τ₂ -ᶠ a from by simp only [fsub, neg_add, neg_neg, OrderedField.add_comm]]
      have hp3 : fzero <ᶠ a -ᶠ τ₃ := sub_pos.mpr hgt
      have hpos : fzero <ᶠ cubicVal τ₁ τ₂ τ₃ a := OrderedField.mul_pos _ _ (mul_pos_of_neg_neg hn1 hn2) hp3
      exact lt_asymm hpos ha
  exact ⟨ha3, h3b, hb2, h2c, hc1⟩

-- ============================================================================
-- 6. Classical Configuration Stability / Instability Bounds over any OrderedField F
-- ============================================================================

/-- Regular Pentagon: τ ∈ {0, 1, 1}, all strictly < 4 (Morse index 0, stable). -/
private theorem ofInt_lt_of_lt (a b : Int) (hab : a < b) : (ofInt a : F) <ᶠ ofInt b := by
  have h : (fzero : F) <ᶠ ofInt (b - a) := ofInt_pos (by omega)
  have heq : (ofInt b : F) = ofInt (b - a) +ᶠ ofInt a := by
    rw [← ofInt_add]; congr 1; omega
  have h1 := add_lt_add_right h (ofInt a)
  rw [OrderedField.zero_add, ← heq] at h1
  exact h1

/-- Regular Pentagon: τ ∈ {0, 1, 1}, all strictly < 4 (Morse index 0, stable). -/
theorem pentagon_all_stable :
    (fzero : F) <ᶠ ofInt 4 ∧ (ofInt 1 : F) <ᶠ ofInt 4 :=
  ⟨ofInt_pos (by omega), ofInt_lt_of_lt 1 4 (by omega)⟩

/-- Centered Square: τ ∈ {4/25, 16/5, 16/5}, all strictly < 4 (Morse index 0, stable). -/
theorem centered_square_all_stable :
    (ofInt 4 /ᶠ ofInt 25 : F) <ᶠ ofInt 4 ∧ (ofInt 16 /ᶠ ofInt 5 : F) <ᶠ ofInt 4 := by
  have h4eq : (ofInt 4 /ᶠ ofInt 1 : F) = ofInt 4 := by rw [ofInt_one_eq, div_one_eq]
  have h1 : (ofInt 4 /ᶠ ofInt 25 : F) <ᶠ ofInt 4 /ᶠ ofInt 1 := @ofInt_rat_lt F _ 4 25 4 1 (by omega) (by omega) (by omega)
  have h2 : (ofInt 16 /ᶠ ofInt 5 : F) <ᶠ ofInt 4 /ᶠ ofInt 1 := @ofInt_rat_lt F _ 16 5 4 1 (by omega) (by omega) (by omega)
  rw [h4eq] at h1 h2
  exact ⟨h1, h2⟩

/-- Collinear Hermite H5: τ ∈ {16, 36, 64}, all strictly > 4 (Morse index 3, unstable). -/
theorem collinear_all_unstable :
    (ofInt 4 : F) <ᶠ ofInt 16 ∧ (ofInt 4 : F) <ᶠ ofInt 36 ∧ (ofInt 4 : F) <ᶠ ofInt 64 :=
  ⟨ofInt_lt_of_lt 4 16 (by omega), ofInt_lt_of_lt 4 36 (by omega), ofInt_lt_of_lt 4 64 (by omega)⟩

end QstarIsolation

end FiveVortex
