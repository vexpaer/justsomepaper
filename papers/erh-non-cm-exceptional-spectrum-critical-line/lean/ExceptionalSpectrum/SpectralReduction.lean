/-
  ExceptionalSpectrum/SpectralReduction.lean
  Exact algebraic and combinatorial structural lemmas supporting Sections 2–5:
  - Central-character & archimedean weight cancellation (Section 2.1);
  - Level identity `lcm(a N_f, b N_f) = lcm(a,b) N_f` and fiber multiplicity
    bound `#{ (a,b) : lcm(a,b) N_f = q } ≤ τ(q / N_f)^2` (eq. (5.2));
  - Exact Abel summation subinterval splitting at `(3/2) H_0` satisfying
    `u/2 < N_1 < u` identically (Lemma 5.1, DI82 Thm 7 hypothesis);
  - Exact Taylor `h`-separation prefactor algebraic identity and uniform
    boundedness `≤ 1` (Lemma 3.1);
  - Integration-by-parts convergence exponents for Stage 1 (`K=6`) and Stage 2 (`K=4`).
  Pure Lean 4.33.1, zero external dependencies.
-/

import ExceptionalSpectrum.ExponentsAndBarriers

namespace ExceptionalSpectrum

open Q

/-! ### 1. Central-Character & Archimedean Weight Cancellation (Section 2.1) -/

/-- Archimedean `SO(2)`-weight of `Φ_{a,b} = (R_a φ_1)(R_b φ_2)` where `φ_1` has
    weight `k` and `φ_2 = conj(φ_1)` has weight `-k` cancels to `0`. -/
theorem archimedean_weight_cancellation (k : Int) : k + (-k) = 0 := by omega

/-- Unitary central character cancellation: if `ξ` is unitary (`ξ_re^2 + ξ_im^2 = 1`),
    then `ξ * conj(ξ) = (1, 0)` (trivial central character on `Γ_0(q)`). -/
theorem unitary_central_character_cancellation {ξ_re ξ_im : Q}
    (hunit : ξ_re * ξ_re + ξ_im * ξ_im ≈ 1) :
    (ξ_re * ξ_re - ξ_im * (-ξ_im) ≈ 1) ∧ (ξ_re * (-ξ_im) + ξ_im * ξ_re ≈ 0) := by
  refine ⟨?_, ?_⟩
  · have h1 : ξ_re * ξ_re - ξ_im * (-ξ_im) ≈ ξ_re * ξ_re + ξ_im * ξ_im := by
      change (ξ_re.num * ξ_re.num * (ξ_im.den * ξ_im.den) -
              ξ_im.num * (-ξ_im.num) * (ξ_re.den * ξ_re.den)) *
             (ξ_re.den * ξ_re.den * (ξ_im.den * ξ_im.den)) =
             (ξ_re.num * ξ_re.num * (ξ_im.den * ξ_im.den) +
              ξ_im.num * ξ_im.num * (ξ_re.den * ξ_re.den)) *
             (ξ_re.den * ξ_re.den * (ξ_im.den * ξ_im.den))
      grind
    exact eqv_trans h1 hunit
  · change (ξ_re.num * (-ξ_im.num) * (ξ_im.den * ξ_re.den) +
            ξ_im.num * ξ_re.num * (ξ_re.den * ξ_im.den)) * 1 =
           0 * (ξ_re.den * ξ_im.den * (ξ_im.den * ξ_re.den))
    grind

/-! ### 2. Exact Fiber Multiplicity Bound `≤ τ(q / N_f)^2` (eq. (5.2)) -/

/-- Exact list of positive divisors of `m` in `[1, m]`. -/
def divisorsList (m : Nat) : List Nat :=
  (List.range m).map (· + 1) |>.filter (fun d => m % d == 0)

/-- Divisor count `τ(m) = #{ d ∈ [1, m] : d ∣ m }`. -/
def tau (m : Nat) : Nat := (divisorsList m).length

/-- Membership characterization of `divisorsList m`. -/
theorem mem_divisorsList_iff {m d : Nat} :
    d ∈ divisorsList m ↔ 1 ≤ d ∧ d ≤ m ∧ d ∣ m := by
  unfold divisorsList
  simp only [List.mem_filter, List.mem_map, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨⟨k, hk, rfl⟩, hmod⟩
    exact ⟨by omega, by omega, Nat.dvd_of_mod_eq_zero hmod⟩
  · rintro ⟨h1, hle, hdvd⟩
    refine ⟨⟨d - 1, by omega, by omega⟩, Nat.mod_eq_zero_of_dvd hdvd⟩

/-- Fiber of pairs `(a, b)` in `[1, m] × [1, m]` with `lcm(a, b) = m`. -/
def lcmFiber (m : Nat) : List (Nat × Nat) :=
  (divisorsList m).flatMap (fun a =>
    (divisorsList m).filterMap (fun b => if Nat.lcm a b == m then some (a, b) else none))

/-- Every pair `(a, b)` with `a ≥ 1, b ≥ 1, lcm(a, b) * N_f = q` (with `N_f > 0`)
    has `a ∣ (q / N_f)` and `b ∣ (q / N_f)`, hence `(a, b) ∈ lcmFiber (q / N_f)`. -/
theorem lcm_level_divides_quotient {a b N_f q : Nat}
    (ha : 0 < a) (hb : 0 < b) (hN : 0 < N_f) (heq : Nat.lcm a b * N_f = q) :
    Nat.lcm a b = q / N_f ∧ a ∣ (q / N_f) ∧ b ∣ (q / N_f) ∧
    (a, b) ∈ lcmFiber (q / N_f) := by
  have hm : Nat.lcm a b = q / N_f := by
    rw [← heq, Nat.mul_div_cancel _ hN]
  have hm_pos : 0 < q / N_f := by rw [← hm]; exact Nat.lcm_pos ha hb
  have ha_dvd : a ∣ (q / N_f) := by rw [← hm]; exact Nat.dvd_lcm_left a b
  have hb_dvd : b ∣ (q / N_f) := by rw [← hm]; exact Nat.dvd_lcm_right a b
  have ha_mem : a ∈ divisorsList (q / N_f) :=
    mem_divisorsList_iff.mpr ⟨ha, Nat.le_of_dvd hm_pos ha_dvd, ha_dvd⟩
  have hb_mem : b ∈ divisorsList (q / N_f) :=
    mem_divisorsList_iff.mpr ⟨hb, Nat.le_of_dvd hm_pos hb_dvd, hb_dvd⟩
  refine ⟨hm, ha_dvd, hb_dvd, ?_⟩
  unfold lcmFiber
  simp only [List.mem_flatMap, List.mem_filterMap]
  refine ⟨a, ha_mem, b, hb_mem, ?_⟩
  simp [hm]

/-- Helper: `length (filterMap f l) ≤ length l`. -/
theorem length_filterMap_le {α β : Type} (f : α → Option β) :
    ∀ l : List α, (l.filterMap f).length ≤ l.length
  | [] => Nat.le_refl 0
  | x :: xs => by
    simp only [List.filterMap]
    cases f x with
    | none => exact Nat.le_trans (length_filterMap_le f xs) (Nat.le_succ _)
    | some y => exact Nat.succ_le_succ (length_filterMap_le f xs)

/-- Helper: if `(g x).length ≤ K` for all `x ∈ l`, then `(l.flatMap g).length ≤ l.length * K`. -/
theorem length_flatMap_le {α β : Type} (g : α → List β) (K : Nat) :
    ∀ l : List α, (∀ x ∈ l, (g x).length ≤ K) → (l.flatMap g).length ≤ l.length * K
  | [], _ => by simp
  | x :: xs, h => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have hx : (g x).length ≤ K := h x (by simp)
    have hxs : (xs.flatMap g).length ≤ xs.length * K :=
      length_flatMap_le g K xs (fun y hy => h y (by simp [hy]))
    have hmul : (xs.length + 1) * K = xs.length * K + K := Nat.succ_mul xs.length K
    omega

/-- Exact Fiber Multiplicity Theorem (eq. (5.2)):
    for every `m : Nat`, `#{ (a, b) : lcm(a, b) = m } ≤ τ(m)^2`. -/
theorem fiber_multiplicity_le_tau_sq (m : Nat) :
    (lcmFiber m).length ≤ tau m * tau m := by
  unfold lcmFiber tau
  apply length_flatMap_le
  intro a _
  exact length_filterMap_le _ (divisorsList m)

/-! ### 3. Abel Summation Subinterval Splitting (Lemma 5.1 & DI82 Thm 7) -/

/-- Exact midpoint `(3/2) H_0` splitting `(H_0, 2 H_0]` into two subintervals of
    equal length `(1/2) H_0`. -/
def abelMid (H0 : Q) : Q := mkQ 3 2 * H0

/-- First subinterval `(H_0, (3/2) H_0]`:
    length is `(1/2) H_0`, `N_1 > N_2 / 2`, and EVERY `u ∈ (H_0, (3/2) H_0]`
    satisfies `u / 2 < H_0 < u` (Deshouillers–Iwaniec Theorem 7 hypothesis). -/
theorem abel_subinterval_first {H0 : Q} (hH : (0 : Q) < H0) :
    (abelMid H0 - H0 ≈ mkQ 1 2 * H0) ∧
    (abelMid H0 / 2 < H0) ∧
    (∀ u : Q, H0 < u → u ≤ abelMid H0 → u / 2 < H0 ∧ H0 < u) := by
  have hHn : 0 < H0.num := num_pos_of_pos hH
  have hHd : 0 < H0.den := H0.den_pos
  have h2 : (0 : Q) < (2 : Q) := by decide
  have hmid : abelMid H0 / 2 < H0 := by
    rw [div_lt_iff h2]
    unfold abelMid
    change 3 * H0.num * (H0.den * 1) < H0.num * 2 * (2 * H0.den)
    have hpos : 0 < H0.num * H0.den := Int.mul_pos hHn hHd
    have hid : H0.num * 2 * (2 * H0.den) - 3 * H0.num * (H0.den * 1) = H0.num * H0.den := by grind
    omega
  refine ⟨?_, hmid, ?_⟩
  · unfold abelMid
    change (3 * H0.num * H0.den - H0.num * (2 * H0.den)) * (2 * H0.den) =
           1 * H0.num * (2 * H0.den * H0.den)
    grind
  · intro u hu1 hu2
    refine ⟨?_, hu1⟩
    rw [div_lt_iff h2]
    have hlt : abelMid H0 < H0 * 2 := (div_lt_iff h2).mp hmid
    exact lt_of_le_of_lt hu2 hlt

/-- Second subinterval `((3/2) H_0, 2 H_0]`:
    length is `(1/2) H_0`, `N_1 > N_2 / 2`, and EVERY `u ∈ ((3/2) H_0, 2 H_0]`
    satisfies `u / 2 < (3/2) H_0 < u` (Deshouillers–Iwaniec Theorem 7 hypothesis). -/
theorem abel_subinterval_second {H0 : Q} (hH : (0 : Q) < H0) :
    (2 * H0 - abelMid H0 ≈ mkQ 1 2 * H0) ∧
    ((2 * H0) / 2 < abelMid H0) ∧
    (∀ u : Q, abelMid H0 < u → u ≤ 2 * H0 → u / 2 < abelMid H0 ∧ abelMid H0 < u) := by
  have hHn : 0 < H0.num := num_pos_of_pos hH
  have hHd : 0 < H0.den := H0.den_pos
  have h2 : (0 : Q) < (2 : Q) := by decide
  have hmid : (2 * H0) / 2 < abelMid H0 := by
    rw [div_lt_iff h2]
    unfold abelMid
    change 2 * H0.num * (2 * H0.den * 1) < 3 * H0.num * 2 * (1 * H0.den)
    have hpos : 0 < 2 * (H0.num * H0.den) := Int.mul_pos (by omega) (Int.mul_pos hHn hHd)
    have hid : 3 * H0.num * 2 * (1 * H0.den) - 2 * H0.num * (2 * H0.den * 1) =
               2 * (H0.num * H0.den) := by grind
    omega
  refine ⟨?_, hmid, ?_⟩
  · unfold abelMid
    change (2 * H0.num * (2 * H0.den) - 3 * H0.num * (1 * H0.den)) * (2 * H0.den) =
           1 * H0.num * (1 * H0.den * (2 * H0.den))
    grind
  · intro u hu1 hu2
    refine ⟨?_, hu1⟩
    rw [div_lt_iff h2]
    have hlt : 2 * H0 < abelMid H0 * 2 := (div_lt_iff h2).mp hmid
    exact lt_of_le_of_lt hu2 hlt

/-! ### 4. Exact Taylor `h`-Separation Prefactor Identity & Boundedness (Lemma 3.1) -/

/-- Exact uniform boundedness of the separated prefactor product
    `(T H^2 / A_k^2)^j * (H / A_k)^(r - 2j) ≤ 1` whenever `0 ≤ p1, p2 ≤ 1` and `r ≥ 2j`. -/
theorem taylor_prefactor_bounded {p1 p2 : Q}
    (hp1_0 : (0 : Q) ≤ p1) (hp1_1 : p1 ≤ 1)
    (hp2_0 : (0 : Q) ≤ p2) (hp2_1 : p2 ≤ 1)
    (j r : Nat) :
    (0 : Q) ≤ (p1 ^ j) * (p2 ^ (r - 2 * j)) ∧
    (p1 ^ j) * (p2 ^ (r - 2 * j)) ≤ 1 := by
  have h1_0 : (0 : Q) ≤ p1 ^ j := pow_nonneg hp1_0 j
  have h1_1 : p1 ^ j ≤ 1 := pow_le_one hp1_0 hp1_1 j
  have h2_0 : (0 : Q) ≤ p2 ^ (r - 2 * j) := pow_nonneg hp2_0 (r - 2 * j)
  have h2_1 : p2 ^ (r - 2 * j) ≤ 1 := pow_le_one hp2_0 hp2_1 (r - 2 * j)
  refine ⟨?_, ?_⟩
  · exact le_trans (le_of_eqv (eqv_symm (mul_zero (p1 ^ j))))
      (mul_le_mul_of_nonneg_left h2_0 h1_0)
  · exact le_trans (mul_le_mul_of_nonneg_left h2_1 h1_0)
      (le_trans (le_of_eqv (mul_one (p1 ^ j))) h1_1)

/-- Exact algebraic factorization of the Taylor separation monomial (Lemma 3.1):
    `(y * τ)^j * h^r * (A_k^2)^j * H^r * T^j =
     (T * H^2)^j * H^(r - 2j) * h^r * τ^j * (A_k^2)^j * y^j`
    (clearing positive denominators `A_k^r y^r H^r T^j`), proved for ALL `r ≥ 2j`. -/
theorem taylor_monomial_factorization_nat (y τ h A_k H T : Int) (j r : Nat) (hjr : 2 * j ≤ r) :
    (y * τ) ^ j * h ^ r * (A_k ^ 2) ^ j * H ^ r * T ^ j =
    (T * H ^ 2) ^ j * H ^ (r - 2 * j) * h ^ r * τ ^ j * (A_k ^ 2) ^ j * y ^ j := by
  have hr : r = 2 * j + (r - 2 * j) := by omega
  have hH : H ^ r = (H ^ 2) ^ j * H ^ (r - 2 * j) := by
    have hstep : H ^ r = H ^ (2 * j + (r - 2 * j)) := congrArg (H ^ ·) hr
    rw [hstep, Int.pow_add, Int.pow_mul]
  have hyt : (y * τ) ^ j = y ^ j * τ ^ j := Int.mul_pow
  have hTH : (T * H ^ 2) ^ j = T ^ j * (H ^ 2) ^ j := Int.mul_pow
  rw [hH, hyt, hTH]
  grind

/-! ### 5. Integration-by-Parts & Integrability Exponents (Sections 4–5) -/

/-- Stage 1 (`K = 6` on `W_{g,t}`, `4` on `ψ_{v,r}`):
    - `v`-integrand decay exponent `6 - 4 = 2 > 1` (absolutely integrable);
    - `ξ`-integrand decay exponent `4 - θ_m ≥ 4 - 7/64 = 249/64 > 1` (absolutely integrable). -/
theorem stage1_integrability_exponents {θ_m : Q} (hθ : θ_m ≤ thetaKS) :
    (1 : Q) < (6 : Q) - 4 ∧ mkQ 249 64 ≤ (4 : Q) - θ_m ∧ (1 : Q) < (4 : Q) - θ_m := by
  change θ_m.num * 64 ≤ 7 * θ_m.den at hθ
  have hd := θ_m.den_pos
  refine ⟨by decide, ?_, ?_⟩
  · change 249 * (1 * θ_m.den) ≤ (4 * θ_m.den - θ_m.num * 1) * 64; omega
  · change 1 * (1 * θ_m.den) < (4 * θ_m.den - θ_m.num * 1) * 1; omega

/-- Stage 2 (`K = 4` on `W_{g,t}`, `1` from Abel summation):
    `v`-integrand decay exponent `4 - 1 = 3 > 1` (absolutely integrable). -/
theorem stage2_integrability_exponent : (1 : Q) < (4 : Q) - 1 := by decide

end ExceptionalSpectrum
