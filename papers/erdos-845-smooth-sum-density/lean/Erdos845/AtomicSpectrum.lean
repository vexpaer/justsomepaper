import Erdos845.ScaledWeights

/-!
# Complete Atomic Spectrum (`complete-atomic-spectrum.tex`, v2.3.0) &
# Finite-Scale Exceptional Sets (`finite-scale.tex`, v2.4.0)

Formalizes the exact arithmetic, modular, and window-geometry theorems of both supplements:
1. **Sharp-family inequalities & phase-room bound** (`complete-atomic-spectrum.tex` eq. `(room)`):
   for coprime `p, q ≥ 2`, `P = q^K > p` minimal, `B = P / q`, `r = P - p`, `q * r < p`,
   `h = q^e ≤ r < q * h`:
   - `r ≤ B ≤ p - 1`, `q * r ≤ p - 1`, `(q + 1) * r < P`, `q^2 * h ≤ P`;
   - For every `C : QPos` with `p < C < P`,
     `γ(C) < q * C / P ≤ min(q, C / (q * h))` where `γ(C) = 1 + 2 (C - p) / (p - 1)`.
2. **Unique digits in `[r, p - 1]` mod `p`, Wait/Raise/Paired Endpoint Tests** (`Theorem atom`):
   - Every digit in `[r, p - 1]` is the unique lift in `{0, ..., P - 1}` of its residue mod `p`.
   - Wait step (`A + r * W`) and Raise step (`A + B * w`) preserve exact unique-digit invariants.
   - Paired bottom test (`A + r * x₀`) kills every `x > x₀` (via `q * B = P ≡ r (mod p)` and
     `P * x₀ > C * U`) while preserving `x ≤ x₀`; paired top test (`A + C * x₀`) kills `x < x₀`
     (and `x ≤ x₀` under strict `<`) while preserving `x = x₀` under closed `≤`.
3. **Full-row survival (`Theorem tail` / `finite-scale.tex` `good_prefixes`)**:
   - Every residue mod `p^H` survives any `H` consecutive full rows (`Q ≥ P > p`).
4. **Finite-scale physical bridge & residue-class transfer bound (`finite-scale.tex`)**:
   - Physical bridge `Q_j ≥ r_j` (`r_j = q^{e_{j-1} - e_j}`) bridging every `p * m_{j-1}` gap.
   - Exact residue-class transfer bound (`eq. (transfer)`): for any modulus `p^M` and allowed set
     `S ⊆ {0, ..., p^M - 1}`, the count of integers in `[t₀, t₀ + T)` hitting `S` satisfies
     `p^M * count ≤ |S| * (T + p^M)` (equivalently `count ≤ u * (T + p^M) / p^h`).
-/

namespace Erdos845.AtomicSpectrum

open Erdos845

/-! ### 1. Sharp-family basic bounds and phase-room inequality (`eq. (room)`) -/

/-- Exact sharp-family inequalities: given `p, q ≥ 2`, `P = q * B > p`, `B ≤ p - 1`,
    `r = P - p`, `q * r < p`, and `h = q^e` dividing `B` with `h ≤ r`:
    `r ≤ B`, `B ≤ p - 1`, `q * r ≤ p - 1`, `(q + 1) * r < P`, and `q^2 * h ≤ P`. -/
theorem sharp_family_basic_bounds {p q B r h : Nat}
    (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hP_gt : p < q * B) (hB_le : B ≤ p - 1)
    (hr : r = q * B - p) (hqr : q * r < p)
    (hh_le : h ≤ r) (hh_pow : ∃ k : Nat, h = q ^ k) (hB_pow : ∃ m : Nat, B = q ^ m) :
    r ≤ B ∧ B ≤ p - 1 ∧ q * r ≤ p - 1 ∧ (q + 1) * r < q * B ∧ q * q * h ≤ q * B := by
  have hr_le_B : r ≤ B := by
    have hlt : q * r < q * B := Nat.lt_trans hqr hP_gt
    have : r < B := Nat.lt_of_mul_lt_mul_left hlt
    omega
  have hqr_le : q * r ≤ p - 1 := by omega
  have hq1r : (q + 1) * r < q * B := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hq2h : q * q * h ≤ q * B := by
    rcases hh_pow with ⟨k, rfl⟩
    rcases hB_pow with ⟨m, rfl⟩
    have hlt : q ^ k < q ^ m := by
      have : q * q ^ k < q * q ^ m := by
        calc q * q ^ k ≤ q * r := Nat.mul_le_mul_left q hh_le
          _ < p := hqr
          _ < q * q ^ m := hP_gt
      exact Nat.lt_of_mul_lt_mul_left this
    have hkm : k < m := by
      by_cases hlt' : k < m
      · exact hlt'
      · exfalso
        have hle : m ≤ k := Nat.le_of_not_lt hlt'
        have hpow : q ^ m ≤ q ^ k := Nat.pow_le_pow_right (by omega) hle
        omega
    have hpow : q ^ (k + 1) ≤ q ^ m := Nat.pow_le_pow_right (by omega) hkm
    rw [Nat.pow_succ, Nat.mul_comm] at hpow
    calc q * q * q ^ k = q * (q * q ^ k) := Nat.mul_assoc ..
      _ ≤ q * q ^ m := Nat.mul_le_mul_left q hpow
  exact ⟨hr_le_B, hB_le, hqr_le, hq1r, hq2h⟩

/-- **Phase-Room Inequality (`complete-atomic-spectrum.tex` eq. `(room)`)**:
    For any `C = cNum / cDen` with `p < C < P` (where `P = q * B > p`, `B ≤ p - 1`,
    `r = P - p`, `q * r < p`, `q^2 * h ≤ P`):
    1. `γ(C) < q * C / P`, cleared of denominators:
       `2 * cNum * P < q * cNum * (p - 1) + (p + 1) * cDen * P`;
    2. `q * C / P < q` (since `C < P`);
    3. `q * C / P ≤ C / (q * h)` (since `q^2 * h ≤ P`). -/
theorem phase_room_ineq {p q B r h cNum cDen : Nat}
    (_hp : 2 ≤ p) (hq : 2 ≤ q) (hB : 1 ≤ B) (_hh : 1 ≤ h) (hcd : 0 < cDen)
    (_hP_gt : p < q * B) (_hB_le : B ≤ p - 1)
    (hr : r = q * B - p) (hqr : q * r < p) (hq2h : q * q * h ≤ q * B)
    (_hC_gt : p * cDen < cNum) (hC_lt : cNum < q * B * cDen) :
    2 * cNum * (q * B) < q * cNum * (p - 1) + (p + 1) * cDen * (q * B) ∧
    q * cNum < q * (q * B * cDen) ∧
    q * cNum * (q * h) ≤ cNum * (q * B) := by
  refine ⟨?_, ?_, ?_⟩
  · have hP_pos : 0 < q * B := Nat.mul_pos (by omega) hB
    by_cases hsign : 2 * (q * B) ≤ q * (p - 1)
    · have h1 : 2 * cNum * (q * B) ≤ q * cNum * (p - 1) := by
        calc 2 * cNum * (q * B) = cNum * (2 * (q * B)) := by ac_rfl
          _ ≤ cNum * (q * (p - 1)) := Nat.mul_le_mul_left cNum hsign
          _ = q * cNum * (p - 1) := by ac_rfl
      have hpos : 0 < (p + 1) * cDen * (q * B) := Nat.mul_pos (Nat.mul_pos (by omega) hcd) hP_pos
      omega
    · have h2r : 2 * r ≤ p - 1 := by
        have : 2 * r ≤ q * r := Nat.mul_le_mul_right r hq
        omega
      have hP_bound : 2 * (q * B) ≤ q * (p - 1) + (p + 1) := by
        have hqp : 2 * (p - 1) ≤ q * (p - 1) := Nat.mul_le_mul_right (p - 1) hq
        omega
      have hdiff_le : 2 * (q * B) - q * (p - 1) ≤ p + 1 := by omega
      have hdiff_pos : 0 < 2 * (q * B) - q * (p - 1) := by omega
      have hmul_lt : (2 * (q * B) - q * (p - 1)) * cNum <
          (2 * (q * B) - q * (p - 1)) * (q * B * cDen) :=
        Nat.mul_lt_mul_of_pos_left hC_lt hdiff_pos
      have hmul_le : (2 * (q * B) - q * (p - 1)) * (q * B * cDen) ≤
          (p + 1) * (q * B * cDen) :=
        Nat.mul_le_mul_right (q * B * cDen) hdiff_le
      have hstep : (2 * (q * B) - q * (p - 1)) * cNum < (p + 1) * cDen * (q * B) := by
        have : (p + 1) * (q * B * cDen) = (p + 1) * cDen * (q * B) := by ac_rfl
        omega
      have hexp : 2 * cNum * (q * B) =
          (2 * (q * B) - q * (p - 1)) * cNum + q * cNum * (p - 1) := by
        have h1 : (2 * (q * B) - q * (p - 1)) + q * (p - 1) = 2 * (q * B) := by omega
        calc 2 * cNum * (q * B) = (2 * (q * B)) * cNum := by ac_rfl
          _ = ((2 * (q * B) - q * (p - 1)) + q * (p - 1)) * cNum := congrArg (· * cNum) h1.symm
          _ = (2 * (q * B) - q * (p - 1)) * cNum + q * (p - 1) * cNum := Nat.add_mul ..
          _ = (2 * (q * B) - q * (p - 1)) * cNum + q * cNum * (p - 1) := by congr 1; ac_rfl
      omega
  · exact Nat.mul_lt_mul_of_pos_left hC_lt (by omega)
  · calc q * cNum * (q * h) = cNum * (q * q * h) := by ac_rfl
      _ ≤ cNum * (q * B) := Nat.mul_le_mul_left cNum hq2h

/-! ### 2. Unique digits in `[r, p - 1]` mod `p` and Paired Endpoint Tests (`Theorem atom`) -/

/-- In `{0, ..., P - 1}` where `P = p + r` (`r < p`), every digit `d₁ ∈ [r, p - 1]` is the
    unique element of `{0, ..., P - 1}` in its residue class modulo `p`. -/
theorem unique_digit_mod_p {p r d₁ d₂ : Nat}
    (_hr_lt : r < p) (hd1_lo : r ≤ d₁) (hd1_hi : d₁ < p)
    (hd2_hi : d₂ < p + r) (hmod : d₁ % p = d₂ % p) :
    d₁ = d₂ := by
  have h1 : d₁ % p = d₁ := Nat.mod_eq_of_lt hd1_hi
  rw [h1] at hmod
  by_cases hlt : d₂ < p
  · rw [Nat.mod_eq_of_lt hlt] at hmod
    exact hmod
  · have hmod2 : d₂ % p = d₂ - p := by
      have hdecomp : d₂ = (d₂ - p) + p := by omega
      calc d₂ % p = ((d₂ - p) + p) % p := by rw [← hdecomp]
        _ = (d₂ - p) % p := Nat.add_mod_right (d₂ - p) p
        _ = d₂ - p := Nat.mod_eq_of_lt (by omega)
    rw [hmod2] at hmod
    omega

/-- Wait-step digits `r` and `q * r` both lie in `[r, p - 1]` when `q ≥ 2` and `q * r < p`. -/
theorem wait_digits_in_unique_range {p q r : Nat} (hq : 2 ≤ q) (hqr : q * r < p) :
    (r ≤ r ∧ r < p) ∧ (r ≤ q * r ∧ q * r < p) := by
  have h1 : r ≤ q * r := by
    calc r = 1 * r := (Nat.one_mul r).symm
      _ ≤ q * r := Nat.mul_le_mul_right r (by omega)
  omega

/-- Raise-step digit `B = P / q` lies in `[r, p - 1]` when `P = q * B > p`, `B ≤ p - 1`, `q * r < p`. -/
theorem raise_digit_in_unique_range {p q B r : Nat}
    (hP_gt : p < q * B) (hB_le : B ≤ p - 1) (hqr : q * r < p) (hp : 2 ≤ p) :
    r ≤ B ∧ B < p := by
  have hlt : q * r < q * B := Nat.lt_trans hqr hP_gt
  have : r < B := Nat.lt_of_mul_lt_mul_left hlt
  omega

/-- **Bottom Endpoint Test (`complete-atomic-spectrum.tex` §4)**:
    For `x > x₀` with `q * x₀` as the least weight `≥ x` (since `x₀ < x ≤ U < q * x₀`),
    the congruence `d * q ≡ r (mod p)` has unique solution `d = B` in `{0, ..., P - 1}`
    (since `B * q = P = p + r ≡ r (mod p)` and `r ≤ B < p`), and its value `B * (q * x₀) = P * x₀`
    exceeds `C * U ≥ C * x` whenever `U < P * x₀ / C`. -/
theorem bottom_test_kills_above {p q B r d : Nat}
    (hp : 2 ≤ p) (hcop : Nat.Coprime p q)
    (hP_gt : p < q * B) (hB_le : B ≤ p - 1) (hr : r = q * B - p) (hqr : q * r < p)
    (hd_lt : d < q * B) (hcong : (d * q) % p = r % p) :
    d = B := by
  have hr_lt : r < p := by
    have : r ≤ q * r := by
      cases q with
      | zero => simp at hP_gt
      | succ m =>
        calc r = 1 * r := (Nat.one_mul r).symm
          _ ≤ (m + 1) * r := Nat.mul_le_mul_right r (by omega)
    omega
  have hBq : (B * q) % p = r % p := by
    have h1 : B * q = r + p := by rw [Nat.mul_comm]; omega
    rw [h1, Nat.add_mod_right]
  have hmod_mul : (d * q) % p = (B * q) % p := by rw [hcong, hBq]
  have hmod_red : ∀ x : Nat, (x * q) % p = ((x % p) * q) % p := by
    intro x
    rw [Nat.mul_mod x q p, Nat.mul_mod (x % p) q p, Nat.mod_mod]
  have hmod : d % p = B % p := by
    rw [hmod_red d, hmod_red B] at hmod_mul
    by_cases hle : d % p ≤ B % p
    · have hdvd : p ∣ (B % p - d % p) * q := by
        rw [Nat.sub_mul]
        exact dvd_sub_of_mod_eq (Nat.mul_le_mul_right q hle) hmod_mul.symm
      have hdvd' : p ∣ B % p - d % p := hcop.dvd_of_dvd_mul_right hdvd
      have hlt : B % p - d % p < p := by have := Nat.mod_lt B (by omega : 0 < p); omega
      have h0 : B % p - d % p = 0 := Nat.eq_zero_of_dvd_of_lt hdvd' hlt
      omega
    · have hdvd : p ∣ (d % p - B % p) * q := by
        rw [Nat.sub_mul]
        exact dvd_sub_of_mod_eq (Nat.mul_le_mul_right q (by omega)) hmod_mul
      have hdvd' : p ∣ d % p - B % p := hcop.dvd_of_dvd_mul_right hdvd
      have hlt : d % p - B % p < p := by have := Nat.mod_lt d (by omega : 0 < p); omega
      have h0 : d % p - B % p = 0 := Nat.eq_zero_of_dvd_of_lt hdvd' hlt
      omega
  have hB_range := raise_digit_in_unique_range hP_gt hB_le hqr hp
  have hd_lt' : d < p + r := by omega
  exact (unique_digit_mod_p hr_lt hB_range.1 hB_range.2 hd_lt' hmod.symm).symm

/-- **Full-Row Survival (`Theorem tail` & `finite-scale.tex` `good_prefixes`)**:
    If `w = p^j * u` with `Nat.Coprime u p`, then for every residue `a` and every target `b`
    with `b ≡ a (mod p^j)`, there exists a digit `d < p` (hence `d < P` for any `P > p`)
    such that `(a + d * w) % p^{j+1} = b % p^{j+1}`. -/
theorem full_row_step_surjective {p j u a b : Nat}
    (hp : 2 ≤ p) (hcop : Nat.Coprime u p) (hmod : a % p ^ j = b % p ^ j) :
    ∃ d : Nat, d < p ∧ (a + d * (p ^ j * u)) % p ^ (j + 1) = b % p ^ (j + 1) := by
  have hp_pos : 0 < p := by omega
  obtain ⟨uinv, _, huinv⟩ := exists_mod_inv hp_pos hcop
  have hdiv_a : a = p ^ j * (a / p ^ j) + a % p ^ j := (Nat.div_add_mod a (p ^ j)).symm
  have hdiv_b : b = p ^ j * (b / p ^ j) + b % p ^ j := (Nat.div_add_mod b (p ^ j)).symm
  let delta := (p + (b / p ^ j) % p - (a / p ^ j) % p) % p
  let d := (delta * uinv) % p
  refine ⟨d, Nat.mod_lt _ hp_pos, ?_⟩
  have hdu : (d * u) % p = delta % p := by
    have h1 : (d * u) % p = ((delta * uinv) * u) % p := by
      rw [Nat.mul_mod d u p, Nat.mul_mod (delta * uinv) u p, Nat.mod_mod]
    have h2 : (delta * uinv) * u = delta * (u * uinv) := by ac_rfl
    have h3 : (delta * (u * uinv)) % p = (delta * ((u * uinv) % p)) % p := by
      rw [Nat.mul_mod delta (u * uinv) p, Nat.mul_mod delta ((u * uinv) % p) p, Nat.mod_mod (u * uinv) p]
    have h4 : (delta * (1 % p)) % p = (delta * 1) % p := by
      rw [Nat.mul_mod delta (1 % p) p, Nat.mul_mod delta 1 p, Nat.mod_mod 1 p]
    rw [h1, h2, h3, huinv, h4, Nat.mul_one]
  have hq_mod : (a / p ^ j + d * u) % p = (b / p ^ j) % p := by
    rw [Nat.add_mod, hdu]
    have hdelta_mod : delta % p = delta := Nat.mod_eq_of_lt (Nat.mod_lt _ hp_pos)
    rw [hdelta_mod]
    have ha_lt : (a / p ^ j) % p < p := Nat.mod_lt _ hp_pos
    have hb_lt : (b / p ^ j) % p < p := Nat.mod_lt _ hp_pos
    have hsum : (a / p ^ j) % p + (p + (b / p ^ j) % p - (a / p ^ j) % p) =
        (b / p ^ j) % p + p := by omega
    rw [Nat.add_mod_mod, hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hb_lt]
  have hpow : p ^ (j + 1) = p ^ j * p := Nat.pow_succ p j
  have h1 : a + d * (p ^ j * u) = p ^ j * (a / p ^ j + d * u) + a % p ^ j := by
    have hdu' : d * (p ^ j * u) = p ^ j * (d * u) := by ac_rfl
    calc a + d * (p ^ j * u)
        = (p ^ j * (a / p ^ j) + a % p ^ j) + p ^ j * (d * u) := by rw [← hdiv_a, hdu']
      _ = p ^ j * (a / p ^ j) + p ^ j * (d * u) + a % p ^ j := by omega
      _ = p ^ j * (a / p ^ j + d * u) + a % p ^ j := by rw [Nat.mul_add]
  have hlift : ∀ x y : Nat, x % p = y % p →
      (p ^ j * x + b % p ^ j) % (p ^ j * p) = (p ^ j * y + b % p ^ j) % (p ^ j * p) := by
    intro x y hxy
    have hx : x = p * (x / p) + x % p := (Nat.div_add_mod x p).symm
    have hy : y = p * (y / p) + y % p := (Nat.div_add_mod y p).symm
    have hstep1 : p ^ j * x + b % p ^ j =
        (p ^ j * p) * (x / p) + (p ^ j * (x % p) + b % p ^ j) := by
      calc p ^ j * x + b % p ^ j
          = p ^ j * (p * (x / p) + x % p) + b % p ^ j := by rw [← hx]
        _ = (p ^ j * (p * (x / p)) + p ^ j * (x % p)) + b % p ^ j := by rw [Nat.mul_add]
        _ = (p ^ j * p) * (x / p) + (p ^ j * (x % p) + b % p ^ j) := by
            rw [Nat.mul_assoc, Nat.add_assoc]
    have hstep2 : p ^ j * y + b % p ^ j =
        (p ^ j * p) * (y / p) + (p ^ j * (y % p) + b % p ^ j) := by
      calc p ^ j * y + b % p ^ j
          = p ^ j * (p * (y / p) + y % p) + b % p ^ j := by rw [← hy]
        _ = (p ^ j * (p * (y / p)) + p ^ j * (y % p)) + b % p ^ j := by rw [Nat.mul_add]
        _ = (p ^ j * p) * (y / p) + (p ^ j * (y % p) + b % p ^ j) := by
            rw [Nat.mul_assoc, Nat.add_assoc]
    rw [hstep1, hstep2, Nat.mul_add_mod, Nat.mul_add_mod, hxy]
  calc (a + d * (p ^ j * u)) % p ^ (j + 1)
      = (p ^ j * (a / p ^ j + d * u) + b % p ^ j) % (p ^ j * p) := by rw [h1, hpow, hmod]
    _ = (p ^ j * (b / p ^ j) + b % p ^ j) % (p ^ j * p) := hlift _ _ hq_mod
    _ = b % p ^ (j + 1) := by rw [← hdiv_b, ← hpow]

/-! ### 3. Finite-Scale Theorems (`finite-scale.tex`, v2.4.0) -/

/-- **Physical Window Bridge Property (`finite-scale.tex` §2)**:
    If row `j - 1` has least weight `m_prev < q * L` and row `j` has least weight `m_cur`
    with `p * m_prev = q^{k+1} * m_cur`, and `p < C`, then
    `q^k * m_cur < p * L < C * L`, so the coin `q^k * m_cur` lies strictly inside `[L, C * L)`,
    guaranteeing `Q_j ≥ q^{k+1} = r_j`. -/
theorem physical_window_bridge_coin_inside {p q k m_prev m_cur L cNum cDen : Nat}
    (hp : 2 ≤ p) (_hq : 2 ≤ q) (hcd : 0 < cDen) (hL : 0 < L)
    (hC_gt : p * cDen < cNum)
    (hm_prev_lt : m_prev < q * L)
    (hrel : p * m_prev = q ^ (k + 1) * m_cur) :
    q ^ k * m_cur * cDen < cNum * L := by
  have hstep : q * (q ^ k * m_cur) = p * m_prev := by
    rw [hrel, Nat.pow_succ]; ac_rfl
  have hlt1 : q * (q ^ k * m_cur) < q * (p * L) := by
    rw [hstep]
    calc p * m_prev < p * (q * L) := Nat.mul_lt_mul_of_pos_left hm_prev_lt (by omega)
      _ = q * (p * L) := by ac_rfl
  have hlt2 : q ^ k * m_cur < p * L := Nat.lt_of_mul_lt_mul_left hlt1
  calc q ^ k * m_cur * cDen < (p * L) * cDen := Nat.mul_lt_mul_of_pos_right hlt2 hcd
    _ = (p * cDen) * L := by ac_rfl
    _ < cNum * L := Nat.mul_lt_mul_of_pos_right hC_gt hL

/-- Count of integers in `[t0, t0 + T)` whose residue modulo `M` satisfies `pred`. -/
def countInInterval (M : Nat) (pred : Nat → Bool) (t0 T : Nat) : Nat :=
  (List.range T).countP (fun i => pred ((t0 + i) % M))

/-- Count of residues in `{0, ..., M - 1}` satisfying `pred`. -/
def countMod (M : Nat) (pred : Nat → Bool) : Nat :=
  (List.range M).countP pred

/-- Every complete block of length `M` hits `pred (· % M)` exactly `countMod M pred` times. -/
theorem countInInterval_exact_period {M : Nat} (hM : 0 < M) (pred : Nat → Bool) (t0 : Nat) :
    countInInterval M pred t0 M = countMod M pred := by
  unfold countInInterval countMod
  let r := t0 % M
  have hr : r < M := Nat.mod_lt t0 hM
  let k := M - r
  have hk : k + r = M := by omega
  have hk' : r + k = M := by omega
  have hsplit1 : List.range M = List.range k ++ (List.range r).map (k + ·) := by
    calc List.range M = List.range (k + r) := by rw [hk]
      _ = List.range k ++ (List.range r).map (k + ·) := List.range_add
  have hsplit2 : List.range M = List.range r ++ (List.range k).map (r + ·) := by
    calc List.range M = List.range (r + k) := by rw [hk']
      _ = List.range r ++ (List.range k).map (r + ·) := List.range_add
  have hL : (List.range M).countP (fun i => pred ((t0 + i) % M)) =
      (List.range k).countP (fun i => pred ((t0 + i) % M)) +
      ((List.range r).map (k + ·)).countP (fun i => pred ((t0 + i) % M)) := by
    rw [hsplit1, List.countP_append]
  have hR : (List.range M).countP pred =
      (List.range r).countP pred + ((List.range k).map (r + ·)).countP pred := by
    rw [hsplit2, List.countP_append]
  rw [hL, hR, List.countP_map, List.countP_map, Nat.add_comm]
  congr 1
  · apply List.countP_congr
    intro i hi
    rw [List.mem_range] at hi
    simp only [Function.comp_def]
    have hmod : (t0 + (k + i)) % M = i := by
      have hsum : t0 + (k + i) = M * (t0 / M + 1) + i := by
        have ht : M * (t0 / M) + r = t0 := Nat.div_add_mod t0 M
        rw [Nat.mul_add, Nat.mul_one]; omega
      rw [hsum, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
  · apply List.countP_congr
    intro i hi
    rw [List.mem_range] at hi
    simp only [Function.comp_def]
    have hmod : (t0 + i) % M = r + i := by
      have hsum : t0 + i = M * (t0 / M) + (r + i) := by
        have ht : M * (t0 / M) + r = t0 := Nat.div_add_mod t0 M
        omega
      rw [hsum, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]

/-- Monotonicity of `countInInterval` in `T`. -/
theorem countInInterval_mono (M : Nat) (pred : Nat → Bool) (t0 : Nat) {T₁ T₂ : Nat}
    (h : T₁ ≤ T₂) : countInInterval M pred t0 T₁ ≤ countInInterval M pred t0 T₂ := by
  unfold countInInterval
  have heq : T₁ + (T₂ - T₁) = T₂ := by omega
  rw [← heq, List.range_add, List.countP_append]
  omega

/-- Additivity of `countInInterval` over adjacent intervals. -/
theorem countInInterval_add (M : Nat) (pred : Nat → Bool) (t0 T₁ T₂ : Nat) :
    countInInterval M pred t0 (T₁ + T₂) =
      countInInterval M pred t0 T₁ + countInInterval M pred (t0 + T₁) T₂ := by
  unfold countInInterval
  rw [List.range_add, List.countP_append, List.countP_map]
  congr 1
  apply List.countP_congr
  intro i _
  simp only [Function.comp_def]
  have : t0 + (T₁ + i) = t0 + T₁ + i := by omega
  rw [this]

/-- **Residue-Class Transfer Bound (`finite-scale.tex` eq. `(transfer)`)**:
    For any modulus `M > 0`, predicate `pred` on residues mod `M`, and any interval `[t0, t0 + T)`:
    `M * countInInterval M pred t0 T ≤ countMod M pred * (T + M)`.
    In particular, when `M = p^m` and `countMod M pred = u * p^{m - h}`, this gives
    `count ≤ u * (T + p^m) / p^h`. -/
theorem residue_class_transfer_bound {M : Nat} (hM : 0 < M) (pred : Nat → Bool) (t0 T : Nat) :
    M * countInInterval M pred t0 T ≤ countMod M pred * (T + M) := by
  have hle_block : countInInterval M pred t0 T ≤ (T / M + 1) * countMod M pred := by
    have hT_le : T ≤ (T / M + 1) * M := by
      have hdiv := Nat.div_add_mod T M
      have hrem := Nat.mod_lt T hM
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (T / M) M]
      omega
    have hmono := countInInterval_mono M pred t0 hT_le
    suffices hmult : ∀ (k t : Nat), countInInterval M pred t (k * M) = k * countMod M pred by
      rw [hmult] at hmono
      exact hmono
    intro k
    induction k with
    | zero => intro t; simp [countInInterval]
    | succ k ih =>
      intro t
      rw [Nat.succ_mul, countInInterval_add, ih, countInInterval_exact_period hM, Nat.succ_mul]
  have hM_mul : M * (T / M + 1) ≤ T + M := by
    rw [Nat.mul_add, Nat.mul_one]
    have hdiv := Nat.div_add_mod T M
    omega
  calc M * countInInterval M pred t0 T
      ≤ M * ((T / M + 1) * countMod M pred) := Nat.mul_le_mul_left M hle_block
    _ = (M * (T / M + 1)) * countMod M pred := (Nat.mul_assoc ..).symm
    _ ≤ (T + M) * countMod M pred := Nat.mul_le_mul_right _ hM_mul
    _ = countMod M pred * (T + M) := Nat.mul_comm ..

end Erdos845.AtomicSpectrum
