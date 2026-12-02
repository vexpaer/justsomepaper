/-
  MO512552/GreedyPrimes.lean
  Greedy odd-prime selection P(α) for any α ∈ (0, 1):
    - X_n = ∏_{i < n, chosen i} (1 + 1/p_i) ≤ B,  Y_n = ∏_{i < n, chosen i} (1 + 1/p_i²) < 2,
    - ∑_{i < n, chosen i} 1/p_i ≤ X_n ≤ B (so tail sums → 0),
    - ρ_n = (1 + Y_n / 4) / (X_n + Y_n / 4) → α as n → ∞.
  Pure Lean 4.36.0 — zero Mathlib dependencies.
-/

import MO512552.RatReal
import MO512552.Primes

namespace MO512552

/-! ### 1. General rational helpers & monotone bounded Cauchy lemma -/

instance : Std.Associative (· * · : QRat → QRat → QRat) := ⟨QRat.mul_assoc⟩
instance : Std.Commutative (· * · : QRat → QRat → QRat) := ⟨QRat.mul_comm⟩

private theorem div_four_nonneg {y : QRat} (hy : 0 ≤ y) : 0 ≤ y / 4 := by
  have h := QRat.mul_le_mul_of_nonneg_right hy (QRat.le_of_lt (QRat.inv_pos (QRat.ofNat_pos (Nat.zero_lt_succ 3))))
  rw [QRat.zero_mul] at h
  exact h

theorem one_div_le_one_div {a b : QRat} (ha : 0 < a) (hab : a ≤ b) : 1 / b ≤ 1 / a := by
  have hb : 0 < b := QRat.lt_of_lt_of_le ha hab
  rw [QRat.div_le_iff hb]
  have h1 : (1 : QRat) / a * b = b / a := by
    change ((1 : QRat) * QRat.inv a) * b = b * QRat.inv a
    rw [QRat.one_mul, QRat.mul_comm]
  rw [h1, QRat.le_div_iff ha, QRat.one_mul]
  exact hab

theorem mono_bounded_cauchy (f : Nat → QRat) (B : QRat)
    (hmono : ∀ n, f n ≤ f (n + 1)) (hbnd : ∀ n, f n ≤ B) :
    ∀ ε : QRat, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → m ≤ n → f n - f m ≤ ε := by
  have hmono_le : ∀ {a b : Nat}, a ≤ b → f a ≤ f b := by
    intro a b hab
    induction b with
    | zero => have ha0 : a = 0 := by omega
              rw [ha0]; exact QRat.le_refl _
    | succ b ih =>
      by_cases h : a = b + 1
      · rw [h]; exact QRat.le_refl _
      · exact QRat.le_trans (ih (by omega)) (hmono b)
  intro ε hε
  exact Classical.byContradiction fun hno => by
    have hstep : ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ ε < f n - f N := by
      intro N
      exact Classical.byContradiction fun hnot => hno ⟨N, fun m n hNm hmn => by
        have h1 := hmono_le hNm
        have h2 : f n - f m ≤ f n - f N := by
          have := QRat.add_le_add_right (QRat.neg_le_neg h1) (f n)
          rw [QRat.add_comm (-f m), QRat.add_comm (-f N)] at this
          exact this
        have h3 : f n - f N ≤ ε := Classical.byContradiction fun hgt =>
          hnot ⟨n, Nat.le_trans hNm hmn, QRat.lt_iff_le_not_le.mpr ⟨(QRat.le_total _ _).resolve_left hgt, hgt⟩⟩
        exact QRat.le_trans h2 h3⟩
    have hjumps : ∀ k : Nat, ∃ N : Nat, f 0 + QRat.ofNat k * ε ≤ f N := by
      intro k
      induction k with
      | zero =>
        refine ⟨0, ?_⟩
        have : QRat.ofNat 0 * ε = 0 := QRat.zero_mul ε
        rw [this, QRat.add_zero]; exact QRat.le_refl _
      | succ k ih =>
        obtain ⟨N, hN⟩ := ih
        obtain ⟨N', _, hlt⟩ := hstep N
        refine ⟨N', ?_⟩
        rw [QRat.ofNat_add, QRat.right_distrib]
        have h1 : QRat.ofNat 1 * ε = ε := QRat.one_mul ε
        rw [h1, ← QRat.add_assoc]
        have h2 : f N + ε ≤ f N' := by
          have := QRat.add_le_add_right (QRat.le_of_lt hlt) (f N)
          rw [QRat.sub_add_cancel, QRat.add_comm ε] at this; exact this
        exact QRat.le_trans (QRat.add_le_add_right hN ε) h2
    have hex_k : ∃ k : Nat, B < f 0 + QRat.ofNat k * ε := by
      by_cases hle : B ≤ f 0
      · refine ⟨1, ?_⟩
        have h1 : QRat.ofNat 1 * ε = ε := QRat.one_mul ε
        rw [h1]
        have h2 : f 0 < f 0 + ε := by
          have := QRat.add_lt_add_right hε (f 0)
          rw [QRat.zero_add, QRat.add_comm] at this; exact this
        exact QRat.lt_of_le_of_lt hle h2
      · have hdiff : 0 < B - f 0 := by
          have hlt : f 0 < B := QRat.lt_iff_le_not_le.mpr ⟨(QRat.le_total _ _).resolve_left hle, hle⟩
          have := QRat.add_lt_add_right hlt (-f 0)
          rw [QRat.add_neg_cancel] at this; exact this
        have hq : 0 < ε / (B - f 0) := QRat.div_pos hε hdiff
        obtain ⟨k, hk1, hk⟩ := QRat.archimedean (ε / (B - f 0)) hq
        refine ⟨k, ?_⟩
        have hk_pos : (0 : QRat) < QRat.ofNat k := QRat.ofNat_pos hk1
        have hm1 : (1 : QRat) / QRat.ofNat k * (QRat.ofNat k * (B - f 0)) <
                   (ε / (B - f 0)) * (QRat.ofNat k * (B - f 0)) := by
          have hsub : 0 < ε / (B - f 0) - 1 / QRat.ofNat k := by
            have := QRat.add_lt_add_right hk (-(1 / QRat.ofNat k))
            rw [QRat.add_neg_cancel] at this; exact this
          have hm := QRat.mul_pos hsub (QRat.mul_pos hk_pos hdiff)
          rw [QRat.sub_mul] at hm
          have := QRat.add_lt_add_right hm ((1 / QRat.ofNat k) * (QRat.ofNat k * (B - f 0)))
          rw [QRat.zero_add, QRat.sub_add_cancel] at this; exact this
        have hlhs : (1 : QRat) / QRat.ofNat k * (QRat.ofNat k * (B - f 0)) = B - f 0 := by
          change ((1 : QRat) * QRat.inv (QRat.ofNat k)) * (QRat.ofNat k * (B - f 0)) = B - f 0
          rw [QRat.one_mul, ← QRat.mul_assoc, QRat.mul_comm (QRat.inv _),
              QRat.mul_inv_cancel (QRat.ne_zero_of_pos hk_pos), QRat.one_mul]
        have hrhs : (ε / (B - f 0)) * (QRat.ofNat k * (B - f 0)) = QRat.ofNat k * ε := by
          change (ε * QRat.inv (B - f 0)) * (QRat.ofNat k * (B - f 0)) = QRat.ofNat k * ε
          calc (ε * QRat.inv (B - f 0)) * (QRat.ofNat k * (B - f 0))
              = (QRat.ofNat k * ε) * ((B - f 0) * QRat.inv (B - f 0)) := by ac_rfl
            _ = (QRat.ofNat k * ε) * 1 := by rw [QRat.mul_inv_cancel (QRat.ne_zero_of_pos hdiff)]
            _ = QRat.ofNat k * ε := QRat.mul_one _
        rw [hlhs, hrhs] at hm1
        have := QRat.add_lt_add_right hm1 (f 0)
        rw [QRat.sub_add_cancel, QRat.add_comm (QRat.ofNat k * ε)] at this
        exact this
    obtain ⟨k, hk⟩ := hex_k
    obtain ⟨N, hN⟩ := hjumps k
    have hcontr := QRat.lt_of_lt_of_le hk (QRat.le_trans hN (hbnd N))
    exact (QRat.lt_iff_le_not_le.mp hcontr).2 (QRat.le_refl B)

/-! ### 2. The density ratio function `rhoVal X Y = (1 + Y/4) / (X + Y/4)` -/

def rhoVal (X Y : QRat) : QRat :=
  (1 + Y / 4) / (X + Y / 4)

theorem rhoVal_one_one : rhoVal 1 1 = 1 := by
  unfold rhoVal
  have hpos : (0 : QRat) < 1 + (1 : QRat) / 4 := by
    have h14 : (0 : QRat) < (1 : QRat) / 4 := QRat.div_pos (QRat.ofNat_pos Nat.zero_lt_one) (QRat.ofNat_pos (Nat.zero_lt_succ 3))
    have := QRat.add_le_add_right (QRat.le_of_lt h14) 1
    rw [QRat.zero_add, QRat.add_comm] at this
    exact QRat.lt_of_lt_of_le (QRat.ofNat_pos Nat.zero_lt_one) this
  exact QRat.div_self (QRat.ne_zero_of_pos hpos)

theorem rhoVal_le_one {X Y : QRat} (hX : 1 ≤ X) (hY : 0 ≤ Y) : rhoVal X Y ≤ 1 := by
  unfold rhoVal
  have hY4 : 0 ≤ Y / 4 := div_four_nonneg hY
  have hden : 0 < X + Y / 4 := QRat.lt_of_lt_of_le (QRat.ofNat_pos Nat.zero_lt_one)
    (by have := QRat.add_le_add hX hY4; rwa [QRat.add_zero] at this)
  rw [QRat.div_le_iff hden, QRat.one_mul]
  exact QRat.add_le_add_right hX (Y / 4)

theorem rhoVal_step_bounds {X Y : QRat} {p : Nat} (hX : 1 ≤ X) (hY : 1 ≤ Y) (hp : 3 ≤ p) :
    let Xp := X * (1 + 1 / QRat.ofNat p)
    let Yp := Y * (1 + 1 / QRat.ofNat (p * p))
    rhoVal Xp Yp ≤ rhoVal X Y ∧ rhoVal X Y - 1 / QRat.ofNat p ≤ rhoVal Xp Yp := by
  intro Xp Yp
  have hp_pos : (0 : QRat) < QRat.ofNat p := QRat.ofNat_pos (by omega)
  have hpp_pos : (0 : QRat) < QRat.ofNat (p * p) := QRat.ofNat_pos (Nat.mul_pos (by omega) (by omega))
  have h1p_pos : (0 : QRat) < 1 / QRat.ofNat p := QRat.div_pos (QRat.ofNat_pos Nat.zero_lt_one) hp_pos
  have h1pp_pos : (0 : QRat) < 1 / QRat.ofNat (p * p) := QRat.div_pos (QRat.ofNat_pos Nat.zero_lt_one) hpp_pos
  have h1pp_le : 1 / QRat.ofNat (p * p) ≤ 1 / QRat.ofNat p :=
    one_div_le_one_div hp_pos (QRat.ofNat_le_ofNat.mpr (Nat.le_mul_of_pos_right p (by omega)))
  have hY0 : 0 ≤ Y := QRat.le_trans (QRat.ofNat_le_ofNat.mpr (Nat.zero_le 1)) hY
  have hY4 : 0 ≤ Y / 4 := div_four_nonneg hY0
  have hden1 : 0 < X + Y / 4 := QRat.lt_of_lt_of_le (QRat.ofNat_pos Nat.zero_lt_one)
    (by have := QRat.add_le_add hX hY4; rwa [QRat.add_zero] at this)
  have hYp_ge : Y ≤ Yp := by
    have : (1 : QRat) ≤ 1 + 1 / QRat.ofNat (p * p) := by
      have := QRat.add_le_add_right (QRat.le_of_lt h1pp_pos) 1
      rw [QRat.zero_add, QRat.add_comm] at this; exact this
    have := QRat.mul_le_mul_of_nonneg_left this hY0
    rwa [QRat.mul_one] at this
  have hXp_ge : X ≤ Xp := by
    have : (1 : QRat) ≤ 1 + 1 / QRat.ofNat p := by
      have := QRat.add_le_add_right (QRat.le_of_lt h1p_pos) 1
      rw [QRat.zero_add, QRat.add_comm] at this; exact this
    have := QRat.mul_le_mul_of_nonneg_left this (QRat.le_trans (QRat.ofNat_le_ofNat.mpr (Nat.zero_le 1)) hX)
    rwa [QRat.mul_one] at this
  have hYp4_ge : Y / 4 ≤ Yp / 4 := QRat.div_le_div_of_nonneg_right hYp_ge (QRat.ofNat_pos (Nat.zero_lt_succ 3))
  have hden2 : 0 < Xp + Yp / 4 := QRat.lt_of_lt_of_le hden1 (QRat.add_le_add hXp_ge hYp4_ge)
  constructor
  · unfold rhoVal
    rw [QRat.div_le_iff hden2]
    have hmul_div : (1 + Y / 4) / (X + Y / 4) * (Xp + Yp / 4) = ((1 + Y / 4) * (Xp + Yp / 4)) / (X + Y / 4) := by
      change ((1 + Y / 4) * QRat.inv (X + Y / 4)) * (Xp + Yp / 4) = ((1 + Y / 4) * (Xp + Yp / 4)) * QRat.inv (X + Y / 4)
      rw [QRat.mul_assoc, QRat.mul_comm (QRat.inv _), ← QRat.mul_assoc]
    rw [hmul_div, QRat.le_div_iff hden1]
    have hXp_eq : Xp = X + X * (1 / QRat.ofNat p) := by
      dsimp [Xp]; rw [QRat.left_distrib, QRat.mul_one]
    have hYp4_eq : Yp / 4 = Y / 4 + (Y / 4) * (1 / QRat.ofNat (p * p)) := by
      dsimp [Yp]
      change (Y * (1 + 1 / QRat.ofNat (p * p))) * QRat.inv 4 =
             Y * QRat.inv 4 + (Y * QRat.inv 4) * (1 / QRat.ofNat (p * p))
      rw [QRat.left_distrib, QRat.mul_one, QRat.right_distrib]
      congr 1
      rw [QRat.mul_assoc, QRat.mul_comm (1 / QRat.ofNat (p * p)), ← QRat.mul_assoc]
    rw [hXp_eq, hYp4_eq]
    let a := Y / 4
    let b := 1 / QRat.ofNat p
    let c := 1 / QRat.ofNat (p * p)
    have ha0 : 0 ≤ a := hY4
    have hb0 : 0 ≤ b := QRat.le_of_lt h1p_pos
    have hc0 : 0 ≤ c := QRat.le_of_lt h1pp_pos
    have hX0 : 0 ≤ X := QRat.le_trans (QRat.ofNat_le_ofNat.mpr (Nat.zero_le 1)) hX
    have hcb : c ≤ b := h1pp_le
    have hlhs : (1 + (a + a * c)) * (X + a) = (1 + a) * (X + a) + (a * c * X + a * c * a) := by
      rw [← QRat.add_assoc 1 a (a * c), QRat.right_distrib, QRat.left_distrib (a * c)]
    have hrhs : (1 + a) * (X + X * b + (a + a * c)) =
                (1 + a) * (X + a) + (a * b * X + a * c * a) + (X * b + a * c) := by
      have hrearr : X + X * b + (a + a * c) = (X + a) + (X * b + a * c) := by ac_rfl
      rw [hrearr, QRat.left_distrib (1 + a), QRat.right_distrib 1 a (X * b + a * c),
          QRat.one_mul, QRat.left_distrib a (X * b) (a * c)]
      have h1 : a * (X * b) = a * b * X := by ac_rfl
      have h2 : a * (a * c) = a * c * a := QRat.mul_comm a (a * c)
      rw [h1, h2]; ac_rfl
    change (1 + (a + a * c)) * (X + a) ≤ (1 + a) * (X + X * b + (a + a * c))
    rw [hlhs, hrhs]
    have hs1 : a * c * X ≤ a * b * X :=
      QRat.mul_le_mul_of_nonneg_right (QRat.mul_le_mul_of_nonneg_left hcb ha0) hX0
    have hs2 : 0 ≤ X * b + a * c := by
      have := QRat.add_le_add (QRat.mul_le_mul_of_nonneg_left hb0 hX0) (QRat.mul_le_mul_of_nonneg_left hc0 ha0)
      simpa [QRat.mul_zero, QRat.add_zero] using this
    have hs3 : (1 + a) * (X + a) + (a * c * X + a * c * a) ≤ (1 + a) * (X + a) + (a * b * X + a * c * a) :=
      QRat.add_le_add (QRat.le_refl _) (QRat.add_le_add hs1 (QRat.le_refl _))
    have hs4 : (1 + a) * (X + a) + (a * b * X + a * c * a) ≤
               (1 + a) * (X + a) + (a * b * X + a * c * a) + (X * b + a * c) := by
      have := QRat.add_le_add_right hs2 ((1 + a) * (X + a) + (a * b * X + a * c * a))
      rw [QRat.zero_add] at this
      have hc : (X * b + a * c) + ((1 + a) * (X + a) + (a * b * X + a * c * a)) =
                (1 + a) * (X + a) + (a * b * X + a * c * a) + (X * b + a * c) := QRat.add_comm _ _
      rwa [hc] at this
    exact QRat.le_trans hs3 hs4
  · have hfac_pos : (0 : QRat) < 1 + 1 / QRat.ofNat p :=
      QRat.lt_of_lt_of_le (QRat.ofNat_pos Nat.zero_lt_one)
        (by have := QRat.add_le_add_right (QRat.le_of_lt h1p_pos) 1; rw [QRat.zero_add, QRat.add_comm] at this; exact this)
    have hstepA : rhoVal X Y / (1 + 1 / QRat.ofNat p) ≤ rhoVal Xp Yp := by
      unfold rhoVal
      have hden_le : Xp + Yp / 4 ≤ (X + Y / 4) * (1 + 1 / QRat.ofNat p) := by
        rw [QRat.right_distrib]
        apply QRat.add_le_add (QRat.le_refl Xp)
        have h1 : Yp / 4 = (Y / 4) * (1 + 1 / QRat.ofNat (p * p)) := by
          dsimp [Yp]
          change (Y * (1 + 1 / QRat.ofNat (p * p))) * QRat.inv 4 = (Y * QRat.inv 4) * (1 + 1 / QRat.ofNat (p * p))
          rw [QRat.mul_assoc, QRat.mul_comm _ (QRat.inv 4), ← QRat.mul_assoc]
        rw [h1]
        exact QRat.mul_le_mul_of_nonneg_left (QRat.add_le_add (QRat.le_refl 1) h1pp_le) hY4
      have hnum_le : 1 + Y / 4 ≤ 1 + Yp / 4 := QRat.add_le_add (QRat.le_refl 1) hYp4_ge
      have hnum1_nn : 0 ≤ 1 + Y / 4 := QRat.le_of_lt (QRat.lt_of_lt_of_le (QRat.ofNat_pos Nat.zero_lt_one)
        (by have := QRat.add_le_add_right hY4 1; rw [QRat.zero_add, QRat.add_comm] at this; exact this))
      rw [QRat.div_le_iff hfac_pos, QRat.div_le_iff hden1]
      have hrearr : (1 + Yp / 4) / (Xp + Yp / 4) * (1 + 1 / QRat.ofNat p) * (X + Y / 4) =
                    ((1 + Yp / 4) * ((X + Y / 4) * (1 + 1 / QRat.ofNat p))) / (Xp + Yp / 4) := by
        change ((1 + Yp / 4) * QRat.inv (Xp + Yp / 4)) * (1 + 1 / QRat.ofNat p) * (X + Y / 4) =
               ((1 + Yp / 4) * ((X + Y / 4) * (1 + 1 / QRat.ofNat p))) * QRat.inv (Xp + Yp / 4)
        ac_rfl
      rw [hrearr, QRat.le_div_iff hden2]
      have s1 := QRat.mul_le_mul_of_nonneg_right hnum_le (QRat.le_of_lt hden2)
      have s2 := QRat.mul_le_mul_of_nonneg_left hden_le (QRat.le_trans hnum1_nn hnum_le)
      exact QRat.le_trans s1 s2
    have hstepB : rhoVal X Y - 1 / QRat.ofNat p ≤ rhoVal X Y / (1 + 1 / QRat.ofNat p) := by
      rw [QRat.le_div_iff hfac_pos]
      let r := rhoVal X Y
      let b := 1 / QRat.ofNat p
      have hr1 : r ≤ 1 := rhoVal_le_one hX hY0
      have hb0 : 0 ≤ b := QRat.le_of_lt h1p_pos
      have hexp : (r - b) * (1 + b) = r + (b * (r - 1) - b * b) := by
        rw [QRat.left_distrib, QRat.mul_one, QRat.sub_mul, QRat.mul_sub, QRat.mul_one,
            QRat.sub_eq_add_neg, QRat.sub_eq_add_neg, QRat.sub_eq_add_neg, QRat.sub_eq_add_neg,
            QRat.mul_comm r b]
        have : r + -b + (b * r + -(b * b)) = r + (b * r + -b + -(b * b)) := by ac_rfl
        rw [this]
      change (r - b) * (1 + b) ≤ r
      rw [hexp]
      have hrsub : r - 1 ≤ 0 := by
        have := QRat.add_le_add_right hr1 (-1)
        rw [QRat.add_neg_cancel] at this; exact this
      have ht1 : b * (r - 1) ≤ 0 := by
        have := QRat.mul_le_mul_of_nonneg_left hrsub hb0
        rwa [QRat.mul_zero] at this
      have ht2 : 0 ≤ b * b := by
        have := QRat.mul_le_mul_of_nonneg_left hb0 hb0
        rwa [QRat.mul_zero] at this
      have ht3 : b * (r - 1) - b * b ≤ 0 := by
        have := QRat.add_le_add ht1 (QRat.neg_le_neg ht2)
        have hz : -(0 : QRat) = 0 := by
          apply Quotient.sound
          show RawRat.equiv (RawRat.neg (RawRat.ofNat 0)) (RawRat.ofNat 0)
          unfold RawRat.equiv RawRat.neg RawRat.ofNat; simp
        rwa [hz, QRat.add_zero] at this
      have := QRat.add_le_add_right ht3 r
      rw [QRat.zero_add, QRat.add_comm] at this
      exact this
    exact QRat.le_trans hstepB hstepA

/-! ### 3. Greedy prime selection `greedyState α n` -/

noncomputable def greedyState (α : Real) : Nat → QRat × QRat
  | 0 => (1, 1)
  | n + 1 =>
    let (X, Y) := greedyState α n
    let p := nthOddPrime n
    let Xp := X * (1 + 1 / QRat.ofNat p)
    let Yp := Y * (1 + 1 / QRat.ofNat (p * p))
    @ite _ (α ≤ Real.ofRat (rhoVal Xp Yp)) (Classical.propDecidable _) (Xp, Yp) (X, Y)

noncomputable def greedyX (α : Real) (n : Nat) : QRat := (greedyState α n).1
noncomputable def greedyY (α : Real) (n : Nat) : QRat := (greedyState α n).2
noncomputable def greedyRho (α : Real) (n : Nat) : QRat := rhoVal (greedyX α n) (greedyY α n)

noncomputable def greedyChosen (α : Real) (n : Nat) : Bool :=
  let X := greedyX α n
  let Y := greedyY α n
  let p := nthOddPrime n
  let Xp := X * (1 + 1 / QRat.ofNat p)
  let Yp := Y * (1 + 1 / QRat.ofNat (p * p))
  @ite _ (α ≤ Real.ofRat (rhoVal Xp Yp)) (Classical.propDecidable _) true false

def greedyPrimeSet (α : Real) (p : Nat) : Prop :=
  ∃ n : Nat, nthOddPrime n = p ∧ greedyChosen α n = true

theorem greedyX_ge_one (α : Real) : ∀ n, 1 ≤ greedyX α n
  | 0 => QRat.le_refl 1
  | n + 1 => by
    unfold greedyX greedyState
    dsimp only
    split
    · have ih := greedyX_ge_one α n
      have h1p : (1 : QRat) ≤ 1 + 1 / QRat.ofNat (nthOddPrime n) := by
        have hpos : (0 : QRat) < 1 / QRat.ofNat (nthOddPrime n) :=
          QRat.div_pos (QRat.ofNat_pos Nat.zero_lt_one) (QRat.ofNat_pos (by have := nthOddPrime_ge_three n; omega))
        have := QRat.add_le_add_right (QRat.le_of_lt hpos) 1
        rw [QRat.zero_add, QRat.add_comm] at this; exact this
      have := QRat.mul_le_mul_of_nonneg_left h1p (QRat.le_trans (QRat.ofNat_le_ofNat.mpr (Nat.zero_le 1)) ih)
      rw [QRat.mul_one] at this
      exact QRat.le_trans ih this
    · exact greedyX_ge_one α n

theorem greedyY_ge_one (α : Real) : ∀ n, 1 ≤ greedyY α n
  | 0 => QRat.le_refl 1
  | n + 1 => by
    unfold greedyY greedyState
    dsimp only
    split
    · have ih := greedyY_ge_one α n
      have h1pp : (1 : QRat) ≤ 1 + 1 / QRat.ofNat (nthOddPrime n * nthOddPrime n) := by
        have hpos : (0 : QRat) < 1 / QRat.ofNat (nthOddPrime n * nthOddPrime n) :=
          QRat.div_pos (QRat.ofNat_pos Nat.zero_lt_one)
            (QRat.ofNat_pos (Nat.mul_pos (by have := nthOddPrime_ge_three n; omega) (by have := nthOddPrime_ge_three n; omega)))
        have := QRat.add_le_add_right (QRat.le_of_lt hpos) 1
        rw [QRat.zero_add, QRat.add_comm] at this; exact this
      have := QRat.mul_le_mul_of_nonneg_left h1pp (QRat.le_trans (QRat.ofNat_le_ofNat.mpr (Nat.zero_le 1)) ih)
      rw [QRat.mul_one] at this
      exact QRat.le_trans ih this
    · exact greedyY_ge_one α n

theorem greedyX_mono (α : Real) (n : Nat) : greedyX α n ≤ greedyX α (n + 1) := by
  change greedyX α n ≤ (@ite _ (α ≤ Real.ofRat (rhoVal (greedyX α n * (1 + 1 / QRat.ofNat (nthOddPrime n)))
      (greedyY α n * (1 + 1 / QRat.ofNat (nthOddPrime n * nthOddPrime n))))) (Classical.propDecidable _)
      (greedyX α n * (1 + 1 / QRat.ofNat (nthOddPrime n)),
       greedyY α n * (1 + 1 / QRat.ofNat (nthOddPrime n * nthOddPrime n)))
      (greedyX α n, greedyY α n)).1
  split
  · have hpos : (0 : QRat) < 1 / QRat.ofNat (nthOddPrime n) :=
      QRat.div_pos (QRat.ofNat_pos Nat.zero_lt_one) (QRat.ofNat_pos (by have := nthOddPrime_ge_three n; omega))
    have h1p : (1 : QRat) ≤ 1 + 1 / QRat.ofNat (nthOddPrime n) := by
      have := QRat.add_le_add_right (QRat.le_of_lt hpos) 1
      rw [QRat.zero_add, QRat.add_comm] at this; exact this
    have hX0 : 0 ≤ (greedyState α n).1 := QRat.le_trans (QRat.ofNat_le_ofNat.mpr (Nat.zero_le 1)) (greedyX_ge_one α n)
    have := QRat.mul_le_mul_of_nonneg_left h1p hX0
    rwa [QRat.mul_one] at this
  · exact QRat.le_refl _

theorem greedyY_mono (α : Real) (n : Nat) : greedyY α n ≤ greedyY α (n + 1) := by
  change greedyY α n ≤ (@ite _ (α ≤ Real.ofRat (rhoVal (greedyX α n * (1 + 1 / QRat.ofNat (nthOddPrime n)))
      (greedyY α n * (1 + 1 / QRat.ofNat (nthOddPrime n * nthOddPrime n))))) (Classical.propDecidable _)
      (greedyX α n * (1 + 1 / QRat.ofNat (nthOddPrime n)),
       greedyY α n * (1 + 1 / QRat.ofNat (nthOddPrime n * nthOddPrime n)))
      (greedyX α n, greedyY α n)).2
  split
  · have hpos : (0 : QRat) < 1 / QRat.ofNat (nthOddPrime n * nthOddPrime n) :=
      QRat.div_pos (QRat.ofNat_pos Nat.zero_lt_one)
        (QRat.ofNat_pos (Nat.mul_pos (by have := nthOddPrime_ge_three n; omega) (by have := nthOddPrime_ge_three n; omega)))
    have h1pp : (1 : QRat) ≤ 1 + 1 / QRat.ofNat (nthOddPrime n * nthOddPrime n) := by
      have := QRat.add_le_add_right (QRat.le_of_lt hpos) 1
      rw [QRat.zero_add, QRat.add_comm] at this; exact this
    have hY0 : 0 ≤ (greedyState α n).2 := QRat.le_trans (QRat.ofNat_le_ofNat.mpr (Nat.zero_le 1)) (greedyY_ge_one α n)
    have := QRat.mul_le_mul_of_nonneg_left h1pp hY0
    rwa [QRat.mul_one] at this
  · exact QRat.le_refl _

theorem greedyY_le_prodOddSq (α : Real) : ∀ n, greedyY α n ≤ prodOddSq n
  | 0 => QRat.le_refl 1
  | n + 1 => by
    unfold greedyY greedyState prodOddSq
    dsimp only
    have ih := greedyY_le_prodOddSq α n
    have hge : 2 * n + 3 ≤ nthOddPrime n := nthOddPrime_ge n
    have hsq_le : (2 * n + 3) * (2 * n + 3) ≤ nthOddPrime n * nthOddPrime n := Nat.mul_le_mul hge hge
    have hpos1 : (0 : QRat) < QRat.ofNat ((2 * n + 3) * (2 * n + 3)) := QRat.ofNat_pos (Nat.mul_pos (by omega) (by omega))
    have hinv_le : 1 / QRat.ofNat (nthOddPrime n * nthOddPrime n) ≤ 1 / QRat.ofNat ((2 * n + 3) * (2 * n + 3)) :=
      one_div_le_one_div hpos1 (QRat.ofNat_le_ofNat.mpr hsq_le)
    have hfac_ge1 : (1 : QRat) ≤ 1 + 1 / QRat.ofNat ((2 * n + 3) * (2 * n + 3)) := by
      have hpos : (0 : QRat) < 1 / QRat.ofNat ((2 * n + 3) * (2 * n + 3)) :=
        QRat.div_pos (QRat.ofNat_pos Nat.zero_lt_one) hpos1
      have := QRat.add_le_add_right (QRat.le_of_lt hpos) 1
      rw [QRat.zero_add, QRat.add_comm] at this; exact this
    have hY0 : 0 ≤ (greedyState α n).2 := QRat.le_trans (QRat.ofNat_le_ofNat.mpr (Nat.zero_le 1)) (greedyY_ge_one α n)
    split
    · have s1 := QRat.mul_le_mul_of_nonneg_left (QRat.add_le_add (QRat.le_refl 1) hinv_le) hY0
      have s2 := QRat.mul_le_mul_of_nonneg_right ih (QRat.le_trans (QRat.ofNat_le_ofNat.mpr (Nat.zero_le 1)) hfac_ge1)
      exact QRat.le_trans s1 s2
    · have s1 := QRat.mul_le_mul_of_nonneg_left hfac_ge1 (QRat.le_trans hY0 ih)
      rw [QRat.mul_one] at s1
      exact QRat.le_trans ih s1

theorem greedyY_lt_two (α : Real) (n : Nat) : greedyY α n < 2 :=
  QRat.lt_of_le_of_lt (greedyY_le_prodOddSq α n) (prodOddSq_lt_two n)

theorem greedyRho_ge_alpha (α : Real) (h1 : α ≤ Real.one) : ∀ n, α ≤ Real.ofRat (greedyRho α n)
  | 0 => by
    unfold greedyRho greedyX greedyY greedyState
    dsimp only; rw [rhoVal_one_one]; exact h1
  | n + 1 => by
    unfold greedyRho greedyX greedyY greedyState
    dsimp only
    split
    · assumption
    · exact greedyRho_ge_alpha α h1 n

theorem greedyRho_anti (α : Real) (n : Nat) : greedyRho α (n + 1) ≤ greedyRho α n := by
  let p := nthOddPrime n
  let Xp := greedyX α n * (1 + 1 / QRat.ofNat p)
  let Yp := greedyY α n * (1 + 1 / QRat.ofNat (p * p))
  change rhoVal (@ite _ (α ≤ Real.ofRat (rhoVal Xp Yp)) (Classical.propDecidable _) (Xp, Yp) (greedyX α n, greedyY α n)).1
                (@ite _ (α ≤ Real.ofRat (rhoVal Xp Yp)) (Classical.propDecidable _) (Xp, Yp) (greedyX α n, greedyY α n)).2
         ≤ greedyRho α n
  split
  · exact (rhoVal_step_bounds (greedyX_ge_one α n) (greedyY_ge_one α n) (nthOddPrime_ge_three n)).1
  · exact QRat.le_refl _

theorem greedyX_bounded (α : Real) (h0 : Real.zero < α) (h1 : α ≤ Real.one) :
    ∃ B : QRat, 1 ≤ B ∧ ∀ n, greedyX α n ≤ B := by
  obtain ⟨q, hq0, hqa⟩ := Real.exists_rat_between h0
  have hq_pos : (0 : QRat) < q := Real.ofRat_lt_ofRat.mp hq0
  have hq_le1 : q ≤ 1 := Real.ofRat_le_ofRat.mp (Real.le_trans (Real.lt_iff_le_not_le.mp hqa).1 h1)
  refine ⟨2 / q, ?_, fun n => ?_⟩
  · rw [QRat.le_div_iff hq_pos, QRat.one_mul]
    exact QRat.le_trans hq_le1 (QRat.ofNat_le_ofNat.mpr (Nat.le_succ 1))
  · have hge : Real.ofRat q ≤ Real.ofRat (greedyRho α n) :=
      Real.le_trans (Real.lt_iff_le_not_le.mp hqa).1 (greedyRho_ge_alpha α h1 n)
    have hq_le_rho : q ≤ greedyRho α n := Real.ofRat_le_ofRat.mp hge
    unfold greedyRho rhoVal at hq_le_rho
    have hY0 : 0 ≤ greedyY α n := QRat.le_trans (QRat.ofNat_le_ofNat.mpr (Nat.zero_le 1)) (greedyY_ge_one α n)
    have hY4 : 0 ≤ greedyY α n / 4 := div_four_nonneg hY0
    have hden : 0 < greedyX α n + greedyY α n / 4 := QRat.lt_of_lt_of_le (QRat.ofNat_pos Nat.zero_lt_one)
      (by have := QRat.add_le_add (greedyX_ge_one α n) hY4; rwa [QRat.add_zero] at this)
    rw [QRat.le_div_iff hden] at hq_le_rho
    have hYlt2 : greedyY α n ≤ 2 := QRat.le_of_lt (greedyY_lt_two α n)
    have hY4_le1 : greedyY α n / 4 ≤ 1 := by
      have h4pos : (0 : QRat) < 4 := QRat.ofNat_pos (Nat.zero_lt_succ 3)
      rw [QRat.div_le_iff h4pos, QRat.one_mul]
      exact QRat.le_trans hYlt2 (QRat.ofNat_le_ofNat.mpr (Nat.le_trans (Nat.le_succ 2) (Nat.le_succ 3)))
    have hnum_le2 : 1 + greedyY α n / 4 ≤ 2 := by
      have := QRat.add_le_add (QRat.le_refl 1) hY4_le1
      have h11 : (1 : QRat) + 1 = 2 := (QRat.ofNat_add 1 1).symm
      rwa [h11] at this
    have hX_le_den : greedyX α n ≤ greedyX α n + greedyY α n / 4 := by
      have := QRat.add_le_add_right hY4 (greedyX α n)
      rw [QRat.zero_add, QRat.add_comm] at this; exact this
    have hqX_le2 : greedyX α n * q ≤ 2 := by
      have s1 := QRat.mul_le_mul_of_nonneg_left hX_le_den (QRat.le_of_lt hq_pos)
      rw [QRat.mul_comm q (greedyX α n)] at s1
      exact QRat.le_trans s1 (QRat.le_trans hq_le_rho hnum_le2)
    exact (QRat.le_div_iff hq_pos).mpr hqX_le2

/-- Sum of reciprocals of chosen odd primes `< nthOddPrime n`. -/
noncomputable def greedyRecipSum (α : Real) : Nat → QRat
  | 0 => 0
  | n + 1 => greedyRecipSum α n + if greedyChosen α n then 1 / QRat.ofNat (nthOddPrime n) else 0

theorem greedyRecipSum_le_greedyX (α : Real) : ∀ n, 1 + greedyRecipSum α n ≤ greedyX α n
  | 0 => by simp [greedyRecipSum, greedyX, greedyState, QRat.add_zero]; exact QRat.le_refl 1
  | n + 1 => by
    have ih := greedyRecipSum_le_greedyX α n
    have hX1 := greedyX_ge_one α n
    let p := nthOddPrime n
    let Xp := greedyX α n * (1 + 1 / QRat.ofNat p)
    let Yp := greedyY α n * (1 + 1 / QRat.ofNat (p * p))
    change 1 + (greedyRecipSum α n +
        if (@ite _ (α ≤ Real.ofRat (rhoVal Xp Yp)) (Classical.propDecidable _) true false) = true
        then 1 / QRat.ofNat p else 0) ≤
      (@ite _ (α ≤ Real.ofRat (rhoVal Xp Yp)) (Classical.propDecidable _) (Xp, Yp) (greedyX α n, greedyY α n)).1
    by_cases hc : α ≤ Real.ofRat (rhoVal Xp Yp)
    · simp only [hc, ↓reduceIte]
      have h1p_pos : (0 : QRat) ≤ 1 / QRat.ofNat p :=
        QRat.le_of_lt (QRat.div_pos (QRat.ofNat_pos Nat.zero_lt_one) (QRat.ofNat_pos (by have := nthOddPrime_ge_three n; omega)))
      have h2 : 1 / QRat.ofNat p ≤ greedyX α n * (1 / QRat.ofNat p) := by
        have := QRat.mul_le_mul_of_nonneg_right hX1 h1p_pos
        rwa [QRat.one_mul] at this
      dsimp only [Xp]
      rw [QRat.left_distrib, QRat.mul_one, ← QRat.add_assoc]
      exact QRat.add_le_add ih h2
    · simp only [hc, ↓reduceIte, Bool.false_eq_true, QRat.add_zero]
      exact ih

/-- **Main convergence theorem for greedy prime selection**: `greedyRho α n → α`. -/
theorem greedyRho_tendsto (α : Real) (h0 : Real.zero < α) (h1 : α ≤ Real.one) :
    Real.TendstoRat (greedyRho α) α := by
  intro ε hε
  -- Find M such that `1 / nthOddPrime M ≤ ε`
  obtain ⟨N₀, hN₀1, hN₀⟩ := QRat.archimedean ε hε
  -- Since `nthOddPrime N₀ ≥ 2*N₀ + 3 ≥ N₀`, we have `1 / nthOddPrime n ≤ ε` for all `n ≥ N₀`!
  -- Show `∃ K ≥ N₀, Real.ofRat (greedyRho α K - ε) ≤ α`.
  have hexK : ∃ K : Nat, Real.ofRat (greedyRho α K - ε) ≤ α := by
    exact Classical.byContradiction fun hno => by
      -- Then for ALL n ≥ N₀, α < Real.ofRat (greedyRho α n - ε) ≤ Real.ofRat (greedyRho α n - 1/p_n) ≤ Real.ofRat (rhoVal Xp Yp),
      -- so EVERY n ≥ N₀ is chosen!
      have hall_chosen : ∀ n : Nat, N₀ ≤ n → greedyChosen α n = true := by
        intro n hn
        have hnot_le : ¬(Real.ofRat (greedyRho α n - ε) ≤ α) := fun hle => hno ⟨n, hle⟩
        have hlt_a : α < Real.ofRat (greedyRho α n - ε) := by
          rcases Real.trichotomy α (Real.ofRat (greedyRho α n - ε)) with h | h | h
          · exact h
          · exact absurd (h ▸ Real.le_refl _) hnot_le
          · exact absurd (Real.lt_iff_le_not_le.mp h).1 hnot_le
        have h1p_le_eps : 1 / QRat.ofNat (nthOddPrime n) ≤ ε := by
          have hge : N₀ ≤ nthOddPrime n := by have := nthOddPrime_ge n; omega
          have h1 := one_div_le_one_div (QRat.ofNat_pos hN₀1) (QRat.ofNat_le_ofNat.mpr hge)
          exact QRat.le_trans h1 (QRat.le_of_lt hN₀)
        have hsub_le : greedyRho α n - ε ≤ greedyRho α n - 1 / QRat.ofNat (nthOddPrime n) := by
          have := QRat.add_le_add_right (QRat.neg_le_neg h1p_le_eps) (greedyRho α n)
          rw [QRat.add_comm (-ε), QRat.add_comm (-(1 / QRat.ofNat (nthOddPrime n)))] at this
          exact this
        have hstep := (rhoVal_step_bounds (greedyX_ge_one α n) (greedyY_ge_one α n) (nthOddPrime_ge_three n)).2
        have hale : α ≤ Real.ofRat (rhoVal (greedyX α n * (1 + 1 / QRat.ofNat (nthOddPrime n)))
            (greedyY α n * (1 + 1 / QRat.ofNat (nthOddPrime n * nthOddPrime n)))) :=
          Real.le_trans (Real.lt_iff_le_not_le.mp hlt_a).1
            (Real.ofRat_le_ofRat.mpr (QRat.le_trans hsub_le hstep))
        unfold greedyChosen
        dsimp only
        exact @ite_eq_left_iff _ (α ≤ Real.ofRat (rhoVal (greedyX α n * (1 + 1 / QRat.ofNat (nthOddPrime n)))
          (greedyY α n * (1 + 1 / QRat.ofNat (nthOddPrime n * nthOddPrime n))))) (Classical.propDecidable _) true false |>.mpr (fun h => absurd hale h)
      -- Now `sumOddPrimeRecip N₀ len ≤ greedyRecipSum α (N₀ + len) ≤ greedyX α (N₀ + len) ≤ B`,
      -- contradicting `not_bounded_oddPrimeRecip_tail N₀`!
      obtain ⟨B, _, hB⟩ := greedyX_bounded α h0 h1
      apply not_bounded_oddPrimeRecip_tail N₀
      refine ⟨B, fun len => ?_⟩
      have hle_sum : sumOddPrimeRecip N₀ len ≤ greedyRecipSum α (N₀ + len) := by
        induction len with
        | zero =>
          unfold sumOddPrimeRecip
          -- 0 ≤ greedyRecipSum α N₀
          have hnn : ∀ m, 0 ≤ greedyRecipSum α m := by
            intro m
            induction m with
            | zero => exact QRat.le_refl 0
            | succ m ihm =>
              unfold greedyRecipSum
              split
              · have hp : (0 : QRat) ≤ 1 / QRat.ofNat (nthOddPrime m) :=
                  QRat.le_of_lt (QRat.div_pos (QRat.ofNat_pos Nat.zero_lt_one)
                    (QRat.ofNat_pos (by have := nthOddPrime_ge_three m; omega)))
                have := QRat.add_le_add ihm hp; rwa [QRat.add_zero] at this
              · rwa [QRat.add_zero]
          exact hnn N₀
        | succ len ih =>
          rw [Nat.add_succ, sumOddPrimeRecip]
          change sumOddPrimeRecip N₀ len + 1 / QRat.ofNat (nthOddPrime (N₀ + len)) ≤ greedyRecipSum α (N₀ + len) + if greedyChosen α (N₀ + len) = true then 1 / QRat.ofNat (nthOddPrime (N₀ + len)) else 0
          rw [hall_chosen (N₀ + len) (Nat.le_add_right N₀ len)]
          simp only [↓reduceIte]
          exact QRat.add_le_add ih (QRat.le_refl _)
      have hle_X : greedyRecipSum α (N₀ + len) ≤ greedyX α (N₀ + len) := by
        have h1 := greedyRecipSum_le_greedyX α (N₀ + len)
        have h01 : greedyRecipSum α (N₀ + len) ≤ 1 + greedyRecipSum α (N₀ + len) := by
          have h0le1 : (0 : QRat) ≤ 1 := QRat.ofNat_le_ofNat.mpr (Nat.zero_le 1)
          have := QRat.add_le_add_right h0le1 (greedyRecipSum α (N₀ + len))
          rwa [QRat.zero_add] at this
        exact QRat.le_trans h01 h1
      exact QRat.le_trans hle_sum (QRat.le_trans hle_X (hB (N₀ + len)))
  obtain ⟨K, hK⟩ := hexK
  -- Since greedyRho is antitone, for all k ≥ K: α ≤ rho k ≤ rho k + ε and rho k - ε ≤ rho K - ε ≤ α!
  have hanti_le : ∀ {a b : Nat}, a ≤ b → greedyRho α b ≤ greedyRho α a := by
    intro a b hab
    induction b with
    | zero => have ha0 : a = 0 := by omega
              rw [ha0]; exact QRat.le_refl _
    | succ b ih =>
      by_cases h : a = b + 1
      · rw [h]; exact QRat.le_refl _
      · exact QRat.le_trans (greedyRho_anti α b) (ih (by omega))
  refine ⟨K, fun k hk => ⟨?_, ?_⟩⟩
  · have hge := greedyRho_ge_alpha α h1 k
    have hadd : greedyRho α k ≤ greedyRho α k + ε := by
      have := QRat.add_le_add_right (QRat.le_of_lt hε) (greedyRho α k)
      rw [QRat.zero_add, QRat.add_comm] at this; exact this
    exact Real.le_trans hge (Real.ofRat_le_ofRat.mpr hadd)
  · have hsub : greedyRho α k - ε ≤ greedyRho α K - ε :=
      QRat.add_le_add_right (hanti_le hk) (-ε)
    exact Real.le_trans (Real.ofRat_le_ofRat.mpr hsub) hK

end MO512552
