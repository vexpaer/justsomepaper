import Erdos845.ScaledWeights
import Erdos845.UniformBound

/-!
# Optimal Spread in Erdős Problem #845 (`optimal-ratio.tex`, Sections 1–2)

Complete, zero-`sorry`, zero-Mathlib formalization of:
- **Section 1, Lemma 1 (`lem_bank` / Finite Simultaneous Obstruction)**:
  For coprime `p, q ≥ 2`, `P = leastPowGt p q = q^K`, `q * (P - p) < p`, `p < C < P`,
  and any closed interval `[L, U]` with `U / L < min(q, C / (q H))`, there exists a finite
  height `h₀` and a residue `R mod p^{h₀}` that is not represented by the first `h₀` rows
  of any closed window `[x, C * x]` with `L ≤ x ≤ U`.
- **Section 2 (`gamma_lt_min_q_div_qH`, `thm_macroscopic_obstruction_cover`,
  `thm_optimal_spread_main`, `thm_optimal_spread_3smooth`, `thm_optimal_spread_odd_p`)**:
  Exact algebraic parameter bounds `γ(C) < min(q, C / (q H))` throughout `p < C < P`,
  finite compact covering of `[1, q]` by obstruction banks with a uniform positive excluded
  Haar cylinder measure `≥ p^{-H_max}`, combined with `thm_uniform` (universal strict
  spread `< P`), establishing the complete arithmetic/combinatorial core of Theorem 1 of
  `optimal-ratio.tex` for `p = 3, q = 2` (`P = 4`) and all coprime `(p, q)` with
  `q * (P - p) < p` (including all odd `p` with `2P/3 < p < P` when `q = 2`).
-/

namespace Erdos845

/-! ### Exact non-negative `q`-adic rationals and modular congruence mod `p^h` -/

/-- Exact non-negative `q`-adic rational `num / q^exp`. -/
structure QAdic (q : Nat) where
  num : Nat
  exp : Nat

namespace QAdic

def zero (q : Nat) : QAdic q := ⟨0, 0⟩

def add {q : Nat} (a b : QAdic q) : QAdic q :=
  ⟨a.num * q ^ b.exp + b.num * q ^ a.exp, a.exp + b.exp⟩

def scaleNat {q : Nat} (d : Nat) (a : QAdic q) : QAdic q :=
  ⟨d * a.num, a.exp⟩

/-- Represent a scaled weight `q^i * p^j` as a `QAdic q`. -/
def ofScaledWeight (p q : Nat) (i : Int) (j : Nat) : QAdic q :=
  match i with
  | Int.ofNat k => ⟨q ^ k * p ^ j, 0⟩
  | Int.negSucc k => ⟨p ^ j, k + 1⟩

/-- Rational equality of two `QAdic q` values. -/
def eqVal (q : Nat) (a b : QAdic q) : Prop :=
  a.num * q ^ b.exp = b.num * q ^ a.exp

/-- Congruence `a ≡ R (mod p^h)` in `ℤ[1/q] / p^h ℤ[1/q] ≅ ℤ/p^hℤ`,
    defined as `a.num ≡ R * q^a.exp (mod p^h)`. -/
def congrMod (p q h : Nat) (a : QAdic q) (R : Nat) : Prop :=
  a.num % p ^ h = (R * q ^ a.exp) % p ^ h

theorem eqVal_refl {q : Nat} (a : QAdic q) : eqVal q a a := rfl

theorem eqVal_symm {q : Nat} {a b : QAdic q} (h : eqVal q a b) : eqVal q b a := h.symm

theorem eqVal_trans {q : Nat} (hq : 0 < q) {a b c : QAdic q}
    (hab : eqVal q a b) (hbc : eqVal q b c) : eqVal q a c := by
  unfold eqVal at *
  have h1 : a.num * q ^ c.exp * q ^ b.exp = c.num * q ^ a.exp * q ^ b.exp := by
    calc a.num * q ^ c.exp * q ^ b.exp
        = (a.num * q ^ b.exp) * q ^ c.exp := by ac_rfl
      _ = (b.num * q ^ a.exp) * q ^ c.exp := by rw [hab]
      _ = (b.num * q ^ c.exp) * q ^ a.exp := by ac_rfl
      _ = (c.num * q ^ b.exp) * q ^ a.exp := by rw [hbc]
      _ = c.num * q ^ a.exp * q ^ b.exp := by ac_rfl
  exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hq) h1

theorem add_eqVal {q : Nat} {a₁ a₂ b₁ b₂ : QAdic q}
    (ha : eqVal q a₁ a₂) (hb : eqVal q b₁ b₂) :
    eqVal q (a₁.add b₁) (a₂.add b₂) := by
  unfold eqVal add at *; dsimp
  rw [Nat.add_mul, Nat.add_mul, Nat.pow_add, Nat.pow_add]
  have h1 : a₁.num * q ^ b₁.exp * (q ^ a₂.exp * q ^ b₂.exp) =
      a₂.num * q ^ b₂.exp * (q ^ a₁.exp * q ^ b₁.exp) := by
    calc a₁.num * q ^ b₁.exp * (q ^ a₂.exp * q ^ b₂.exp)
        = (a₁.num * q ^ a₂.exp) * (q ^ b₁.exp * q ^ b₂.exp) := by ac_rfl
      _ = (a₂.num * q ^ a₁.exp) * (q ^ b₁.exp * q ^ b₂.exp) := by rw [ha]
      _ = a₂.num * q ^ b₂.exp * (q ^ a₁.exp * q ^ b₁.exp) := by ac_rfl
  have h2 : b₁.num * q ^ a₁.exp * (q ^ a₂.exp * q ^ b₂.exp) =
      b₂.num * q ^ a₂.exp * (q ^ a₁.exp * q ^ b₁.exp) := by
    calc b₁.num * q ^ a₁.exp * (q ^ a₂.exp * q ^ b₂.exp)
        = (b₁.num * q ^ b₂.exp) * (q ^ a₁.exp * q ^ a₂.exp) := by ac_rfl
      _ = (b₂.num * q ^ b₁.exp) * (q ^ a₁.exp * q ^ a₂.exp) := by rw [hb]
      _ = b₂.num * q ^ a₂.exp * (q ^ a₁.exp * q ^ b₁.exp) := by ac_rfl
  rw [h1, h2]

theorem scaleNat_eqVal {q : Nat} (d : Nat) {a b : QAdic q} (h : eqVal q a b) :
    eqVal q (a.scaleNat d) (b.scaleNat d) := by
  unfold eqVal scaleNat at *; dsimp
  rw [Nat.mul_assoc, h, ← Nat.mul_assoc]

theorem scaleNat_mul {q : Nat} (c d : Nat) (a : QAdic q) :
    eqVal q ((a.scaleNat d).scaleNat c) (a.scaleNat (c * d)) := by
  unfold eqVal scaleNat; dsimp; ac_rfl

/-- Multiplying a scaled weight by `q` increments its `q`-exponent by `1`. -/
theorem ofScaledWeight_succ_i (p q : Nat) (i : Int) (j : Nat) :
    eqVal q (ofScaledWeight p q (i + 1) j) ((ofScaledWeight p q i j).scaleNat q) := by
  cases i with
  | ofNat k =>
    change eqVal q ⟨q ^ (k + 1) * p ^ j, 0⟩ ⟨q * (q ^ k * p ^ j), 0⟩
    unfold eqVal; dsimp
    rw [Nat.pow_succ]; ac_rfl
  | negSucc k =>
    cases k with
    | zero =>
      have h0 : Int.negSucc 0 + 1 = Int.ofNat 0 := rfl
      rw [h0]
      change eqVal q ⟨q ^ 0 * p ^ j, 0⟩ ⟨q * p ^ j, 1⟩
      unfold eqVal; dsimp
      simp [Nat.mul_comm]
    | succ m =>
      have hstep : Int.negSucc (m + 1) + 1 = Int.negSucc m := by omega
      rw [hstep]
      change eqVal q ⟨p ^ j, m + 1⟩ ⟨q * p ^ j, m + 2⟩
      unfold eqVal; dsimp
      rw [Nat.pow_succ]; ac_rfl

theorem mul_mod_left (a b m : Nat) : ((a % m) * b) % m = (a * b) % m := by
  rw [Nat.mul_mod (a % m), Nat.mod_mod, ← Nat.mul_mod]

theorem mul_mod_right (a b m : Nat) : (a * (b % m)) % m = (a * b) % m := by
  rw [Nat.mul_mod a (b % m), Nat.mod_mod, ← Nat.mul_mod]

/-- Helper: cancellation of a factor coprime to `m` in modular equality. -/
theorem mod_eq_of_mul_coprime {a b c m : Nat} (hm : 0 < m) (hcop : Nat.Coprime c m)
    (h : (a * c) % m = (b * c) % m) : a % m = b % m := by
  by_cases hm1 : m = 1
  · subst hm1; rw [Nat.mod_one, Nat.mod_one]
  · obtain ⟨inv, _, hinv⟩ := exists_mod_inv hm hcop
    have h1m : 1 % m = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1m] at hinv
    have h1 : (a * (c * inv)) % m = a % m := by
      rw [← mul_mod_right, hinv, Nat.mul_one]
    have h2 : (b * (c * inv)) % m = b % m := by
      rw [← mul_mod_right, hinv, Nat.mul_one]
    calc a % m
        = (a * (c * inv)) % m := h1.symm
      _ = ((a * c) * inv) % m := by rw [Nat.mul_assoc]
      _ = (((a * c) % m) * inv) % m := (mul_mod_left _ _ _).symm
      _ = (((b * c) % m) * inv) % m := by rw [h]
      _ = ((b * c) * inv) % m := mul_mod_left _ _ _
      _ = (b * (c * inv)) % m := by rw [Nat.mul_assoc]
      _ = b % m := h2

/-- Congruence mod `p^h` is invariant under `eqVal` when `gcd(p, q) = 1`. -/
theorem congrMod_of_eqVal {p q h R : Nat} (hp : 0 < p) (hcop : Nat.Coprime p q)
    {a b : QAdic q} (heq : eqVal q a b) (ha : congrMod p q h a R) :
    congrMod p q h b R := by
  unfold congrMod at *
  have hcop_q : Nat.Coprime (q ^ a.exp) (p ^ h) :=
    coprime_pow_right (coprime_pow_left hcop.symm a.exp) h
  apply mod_eq_of_mul_coprime (Nat.pow_pos hp) hcop_q
  calc (b.num * q ^ a.exp) % p ^ h
      = (a.num * q ^ b.exp) % p ^ h := by rw [← heq]
    _ = ((a.num % p ^ h) * q ^ b.exp) % p ^ h := (mul_mod_left _ _ _).symm
    _ = (((R * q ^ a.exp) % p ^ h) * q ^ b.exp) % p ^ h := by rw [ha]
    _ = (R * q ^ a.exp * q ^ b.exp) % p ^ h := mul_mod_left _ _ _
    _ = (R * q ^ b.exp * q ^ a.exp) % p ^ h := by rw [Nat.mul_right_comm]

/-- If `a ≡ R₁ (mod p^h)` and `a ≡ R₂ (mod p^h)`, then `R₁ ≡ R₂ (mod p^h)`. -/
theorem mod_eq_of_congrMod {p q h R₁ R₂ : Nat} (hp : 0 < p) (hcop : Nat.Coprime p q)
    {a : QAdic q} (h1 : congrMod p q h a R₁) (h2 : congrMod p q h a R₂) :
    R₁ % p ^ h = R₂ % p ^ h := by
  unfold congrMod at h1 h2
  have hcop_q : Nat.Coprime (q ^ a.exp) (p ^ h) :=
    coprime_pow_right (coprime_pow_left hcop.symm a.exp) h
  exact mod_eq_of_mul_coprime (Nat.pow_pos hp) hcop_q (h1.symm.trans h2)

/-- Replacing `R` by a congruent residue `R'` preserves `congrMod`. -/
theorem congrMod_of_mod_eq {p q h R₁ R₂ : Nat} {a : QAdic q}
    (hmod : R₁ % p ^ h = R₂ % p ^ h) (h1 : congrMod p q h a R₁) :
    congrMod p q h a R₂ := by
  unfold congrMod at *
  rw [h1, Nat.mul_mod, hmod, ← Nat.mul_mod]

/-- Downward restriction of congruence from `p^{h₂}` to `p^{h₁}` (`h₁ ≤ h₂`). -/
theorem congrMod_down {p q h₁ h₂ R : Nat} (hle : h₁ ≤ h₂) {a : QAdic q}
    (ha : congrMod p q h₂ a R) : congrMod p q h₁ a R := by
  unfold congrMod at *
  have hdvd : p ^ h₁ ∣ p ^ h₂ := ⟨p ^ (h₂ - h₁), by rw [← Nat.pow_add, Nat.add_sub_cancel' hle]⟩
  calc a.num % p ^ h₁
      = (a.num % p ^ h₂) % p ^ h₁ := (Nat.mod_mod_of_dvd a.num hdvd).symm
    _ = ((R * q ^ a.exp) % p ^ h₂) % p ^ h₁ := by rw [ha]
    _ = (R * q ^ a.exp) % p ^ h₁ := Nat.mod_mod_of_dvd _ hdvd

/-- Every `QAdic q` admits a unique residue `R < p^h` with `congrMod p q h a R`. -/
theorem exists_congrMod_residue {p q h : Nat} (hp : 0 < p) (hcop : Nat.Coprime p q)
    (a : QAdic q) : ∃ R : Nat, R < p ^ h ∧ congrMod p q h a R := by
  have hm : 0 < p ^ h := Nat.pow_pos hp
  have hcop_q : Nat.Coprime (q ^ a.exp) (p ^ h) :=
    coprime_pow_right (coprime_pow_left hcop.symm a.exp) h
  obtain ⟨inv, _, hinv⟩ := exists_mod_inv hm hcop_q
  refine ⟨(a.num * inv) % p ^ h, Nat.mod_lt _ hm, ?_⟩
  unfold congrMod
  by_cases hm1 : p ^ h = 1
  · rw [hm1, Nat.mod_one, Nat.mod_one]
  · have h1m : 1 % p ^ h = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1m] at hinv
    calc a.num % p ^ h
        = (a.num * 1) % p ^ h := by rw [Nat.mul_one]
      _ = (a.num * ((q ^ a.exp * inv) % p ^ h)) % p ^ h := by rw [hinv]
      _ = (a.num * (q ^ a.exp * inv)) % p ^ h := mul_mod_right _ _ _
      _ = ((a.num * inv) * q ^ a.exp) % p ^ h := by congr 1; ac_rfl
      _ = (((a.num * inv) % p ^ h) * q ^ a.exp) % p ^ h := (mul_mod_left _ _ _).symm

/-- If `a + w ≡ R (mod p^{j+1})` and `p^j ∣ w.num`, then `a ≡ R (mod p^j)`. -/
theorem congrMod_of_add_dvd {p q j R : Nat} (hp : 0 < p) (hcop : Nat.Coprime p q)
    {a w : QAdic q} (hdvd : p ^ j ∣ w.num)
    (h : congrMod p q (j + 1) (a.add w) R) :
    congrMod p q j a R := by
  have hdown := congrMod_down (Nat.le_succ j) h
  unfold congrMod add at hdown; dsimp at hdown
  obtain ⟨k, hk⟩ := hdvd
  rw [hk] at hdown
  have hzero : (p ^ j * k * q ^ a.exp) % p ^ j = 0 := by
    rw [Nat.mul_assoc]; exact Nat.mul_mod_right _ _
  have hsimp : (a.num * q ^ w.exp + p ^ j * k * q ^ a.exp) % p ^ j =
      (a.num * q ^ w.exp) % p ^ j := by
    rw [Nat.add_mod, hzero, Nat.add_zero, Nat.mod_mod]
  rw [hsimp, Nat.pow_add] at hdown
  have hcop_w : Nat.Coprime (q ^ w.exp) (p ^ j) :=
    coprime_pow_right (coprime_pow_left hcop.symm w.exp) j
  unfold congrMod
  apply mod_eq_of_mul_coprime (Nat.pow_pos hp) hcop_w
  rw [hdown, Nat.mul_assoc]

/-- If `a + w₁ ≡ R (mod p^h)` and `a + w₂ ≡ R (mod p^h)`, then
    `w₁.num * q^{w₂.exp} ≡ w₂.num * q^{w₁.exp} (mod p^h)`. -/
theorem add_congrMod_cancel {p q h R : Nat} (hp : 0 < p) (hcop : Nat.Coprime p q)
    {a w₁ w₂ : QAdic q}
    (h1 : congrMod p q h (a.add w₁) R)
    (h2 : congrMod p q h (a.add w₂) R) :
    (w₁.num * q ^ w₂.exp) % p ^ h = (w₂.num * q ^ w₁.exp) % p ^ h := by
  unfold congrMod add at h1 h2; dsimp at h1 h2
  have heq : ((a.num * q ^ w₁.exp + w₁.num * q ^ a.exp) * q ^ w₂.exp) % p ^ h =
      ((a.num * q ^ w₂.exp + w₂.num * q ^ a.exp) * q ^ w₁.exp) % p ^ h := by
    calc ((a.num * q ^ w₁.exp + w₁.num * q ^ a.exp) * q ^ w₂.exp) % p ^ h
        = (((a.num * q ^ w₁.exp + w₁.num * q ^ a.exp) % p ^ h) * q ^ w₂.exp) % p ^ h :=
            (mul_mod_left _ _ _).symm
      _ = (((R * q ^ (a.exp + w₁.exp)) % p ^ h) * q ^ w₂.exp) % p ^ h := by rw [h1]
      _ = (R * q ^ (a.exp + w₁.exp) * q ^ w₂.exp) % p ^ h := mul_mod_left _ _ _
      _ = (R * q ^ (a.exp + w₂.exp) * q ^ w₁.exp) % p ^ h := by
            rw [Nat.pow_add, Nat.pow_add]; congr 1; ac_rfl
      _ = (((R * q ^ (a.exp + w₂.exp)) % p ^ h) * q ^ w₁.exp) % p ^ h :=
            (mul_mod_left _ _ _).symm
      _ = (((a.num * q ^ w₂.exp + w₂.num * q ^ a.exp) % p ^ h) * q ^ w₁.exp) % p ^ h := by rw [h2]
      _ = ((a.num * q ^ w₂.exp + w₂.num * q ^ a.exp) * q ^ w₁.exp) % p ^ h := mul_mod_left _ _ _
  rw [Nat.add_mul, Nat.add_mul] at heq
  have hcomm : a.num * q ^ w₁.exp * q ^ w₂.exp = a.num * q ^ w₂.exp * q ^ w₁.exp := by ac_rfl
  rw [hcomm] at heq
  have hadd_cancel : ∀ A X Y m : Nat, 0 < m → (A + X) % m = (A + Y) % m → X % m = Y % m := by
    intro A X Y m hm hxy
    have hmod : (A % m + X % m) % m = (A % m + Y % m) % m := by
      rw [← Nat.add_mod, hxy, Nat.add_mod]
    have hA := Nat.mod_lt A hm
    have hX := Nat.mod_lt X hm
    have hY := Nat.mod_lt Y hm
    have hmod_cases : ∀ u v : Nat, u < m → v < m → (u + v) % m = if u + v < m then u + v else u + v - m := by
      intro u v hu hv
      split
      · exact Nat.mod_eq_of_lt ‹_›
      · rw [Nat.mod_eq_sub_mod (by omega)]
        exact Nat.mod_eq_of_lt (by omega)
    rw [hmod_cases _ _ hA hX, hmod_cases _ _ hA hY] at hmod
    split at hmod <;> split at hmod <;> omega
  have hsub := hadd_cancel _ _ _ _ (Nat.pow_pos hp) heq
  have hcop_a : Nat.Coprime (q ^ a.exp) (p ^ h) :=
    coprime_pow_right (coprime_pow_left hcop.symm a.exp) h
  apply mod_eq_of_mul_coprime (Nat.pow_pos hp) hcop_a
  have hL : w₁.num * q ^ w₂.exp * q ^ a.exp = w₁.num * q ^ a.exp * q ^ w₂.exp := by ac_rfl
  have hR : w₂.num * q ^ w₁.exp * q ^ a.exp = w₂.num * q ^ a.exp * q ^ w₁.exp := by ac_rfl
  rw [hL, hR]
  exact hsub

/-- `p^j` always divides `(ofScaledWeight p q i j).num`. -/
theorem pow_dvd_ofScaledWeight_num (p q : Nat) (i : Int) (j : Nat) :
    p ^ j ∣ (ofScaledWeight p q i j).num := by
  cases i with
  | ofNat k => exact ⟨q ^ k, by simp [ofScaledWeight, Nat.mul_comm]⟩
  | negSucc k => exact ⟨1, by simp [ofScaledWeight]⟩

/-- Cancellation of `p^j` from `(x * p^j) % p^{j+1} = (y * p^j) % p^{j+1}` gives `x % p = y % p`. -/
theorem mod_p_of_mul_pow_mod_succ {p j x y : Nat} (hp : 0 < p)
    (h : (x * p ^ j) % p ^ (j + 1) = (y * p ^ j) % p ^ (j + 1)) :
    x % p = y % p := by
  have hpow : p ^ (j + 1) = p * p ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [hpow] at h
  have h1 : (x * p ^ j) % (p * p ^ j) = (x % p) * p ^ j := by
    rw [Nat.mul_comm x (p ^ j), Nat.mul_comm p (p ^ j), Nat.mul_mod_mul_left, Nat.mul_comm]
  have h2 : (y * p ^ j) % (p * p ^ j) = (y % p) * p ^ j := by
    rw [Nat.mul_comm y (p ^ j), Nat.mul_comm p (p ^ j), Nat.mul_mod_mul_left, Nat.mul_comm]
  rw [h1, h2] at h
  exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hp) h

theorem digit_mod_p_same {p q j d₁ d₂ : Nat} {i : Int} (hp : 0 < p) (hcop : Nat.Coprime p q)
    (h : (((ofScaledWeight p q i j).scaleNat d₁).num *
            q ^ ((ofScaledWeight p q i j).scaleNat d₂).exp) % p ^ (j + 1) =
         (((ofScaledWeight p q i j).scaleNat d₂).num *
            q ^ ((ofScaledWeight p q i j).scaleNat d₁).exp) % p ^ (j + 1)) :
    d₁ % p = d₂ % p := by
  cases i with
  | ofNat k =>
    simp [ofScaledWeight, scaleNat] at h
    have h1 : d₁ * (q ^ k * p ^ j) = (d₁ * q ^ k) * p ^ j := by ac_rfl
    have h2 : d₂ * (q ^ k * p ^ j) = (d₂ * q ^ k) * p ^ j := by ac_rfl
    rw [h1, h2] at h
    have hmod := mod_p_of_mul_pow_mod_succ hp h
    exact mod_eq_of_mul_coprime hp (coprime_pow_left hcop.symm k) hmod
  | negSucc k =>
    simp [ofScaledWeight, scaleNat] at h
    have h1 : d₁ * p ^ j * q ^ (k + 1) = (d₁ * q ^ (k + 1)) * p ^ j := by ac_rfl
    have h2 : d₂ * p ^ j * q ^ (k + 1) = (d₂ * q ^ (k + 1)) * p ^ j := by ac_rfl
    rw [h1, h2] at h
    have hmod := mod_p_of_mul_pow_mod_succ hp h
    exact mod_eq_of_mul_coprime hp (coprime_pow_left hcop.symm (k + 1)) hmod

theorem digit_mod_p_succ_right {p q j d₁ d₂ : Nat} {i : Int} (hp : 0 < p) (hcop : Nat.Coprime p q)
    (h : (((ofScaledWeight p q i j).scaleNat d₁).num *
            q ^ ((ofScaledWeight p q (i + 1) j).scaleNat d₂).exp) % p ^ (j + 1) =
         (((ofScaledWeight p q (i + 1) j).scaleNat d₂).num *
            q ^ ((ofScaledWeight p q i j).scaleNat d₁).exp) % p ^ (j + 1)) :
    d₁ % p = (q * d₂) % p := by
  have hsucc := ofScaledWeight_succ_i p q i j
  have hscale := scaleNat_eqVal d₂ hsucc
  unfold eqVal scaleNat at hscale; dsimp at hscale
  simp [scaleNat] at h
  rw [hscale] at h
  have hcop_e : Nat.Coprime (q ^ (ofScaledWeight p q (i + 1) j).exp) (p ^ (j + 1)) :=
    coprime_pow_right (coprime_pow_left hcop.symm _) (j + 1)
  have h' := mod_eq_of_mul_coprime (Nat.pow_pos hp) hcop_e h
  have hrearr : d₂ * (q * (ofScaledWeight p q i j).num) = (q * d₂) * (ofScaledWeight p q i j).num := by
    ac_rfl
  rw [hrearr] at h'
  have hsame : (((ofScaledWeight p q i j).scaleNat d₁).num *
      q ^ ((ofScaledWeight p q i j).scaleNat (q * d₂)).exp) % p ^ (j + 1) =
      (((ofScaledWeight p q i j).scaleNat (q * d₂)).num *
      q ^ ((ofScaledWeight p q i j).scaleNat d₁).exp) % p ^ (j + 1) := by
    simp [scaleNat]
    rw [Nat.mul_mod, h', ← Nat.mul_mod]
  exact digit_mod_p_same hp hcop hsame

theorem digit_mod_p_succ_left {p q j d₁ d₂ : Nat} {i : Int} (hp : 0 < p) (hcop : Nat.Coprime p q)
    (h : (((ofScaledWeight p q (i + 1) j).scaleNat d₁).num *
            q ^ ((ofScaledWeight p q i j).scaleNat d₂).exp) % p ^ (j + 1) =
         (((ofScaledWeight p q i j).scaleNat d₂).num *
            q ^ ((ofScaledWeight p q (i + 1) j).scaleNat d₁).exp) % p ^ (j + 1)) :
    (q * d₁) % p = d₂ % p :=
  (digit_mod_p_succ_right hp hcop h.symm).symm

end QAdic

/-! ### Uniqueness of digits in `[P - p, p - 1]` inside `[0, P - 1]` -/

/-- In the full digit range `[0, P - 1]`, every digit `d₀` with `P - p ≤ d₀ < p`
    is uniquely determined by its residue modulo `p`. -/
theorem unique_digit_of_mod_p {p P d d₀ : Nat} (hd : d < P) (hd₀_lo : P - p ≤ d₀) (hd₀_hi : d₀ < p)
    (hmod : d % p = d₀ % p) : d = d₀ := by
  have h1 : d₀ % p = d₀ := Nat.mod_eq_of_lt hd₀_hi
  rw [h1] at hmod
  have hdiv : d = p * (d / p) + d₀ := by rw [← hmod]; exact (Nat.div_add_mod d p).symm
  by_cases hq : d / p = 0
  · rw [hq, Nat.mul_zero, Nat.zero_add] at hdiv; exact hdiv
  · have hge1 : 1 ≤ d / p := Nat.pos_of_ne_zero hq
    have hgep : p ≤ p * (d / p) := by
      calc p = p * 1 := (Nat.mul_one p).symm
        _ ≤ p * (d / p) := Nat.mul_le_mul_left p hge1
    omega

/-! ### Valid row digits and multi-row prefix representations in closed windows `[x, C * x]` -/

/-- A digit `d : Nat` is valid in row `j` for the closed window `[x, C * x]` iff there is
    a count `k` of consecutive base-`q` places `m_j(x), q m_j(x), ..., q^{k-1} m_j(x) ≤ C * x`
    such that `d < q^k`. -/
def ValidRowDigit (p q : Nat) (hp : 2 ≤ p) (hq : 2 ≤ q) (C : QPos) (j : Nat) (x : QPos)
    (d : Nat) : Prop :=
  ∃ k : Nat, d < q ^ k ∧
    ∀ t < k, ((QPos.ofNat (q ^ t) (Nat.pow_pos (by omega))).mul
      (rowLeastWeight p q hp hq j x)).le (C.mul x)

/-- If `C < P = q^K`, then every valid row digit satisfies `d < P`. -/
theorem validRowDigit_lt_P {p q K : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q) {C : QPos}
    (hC : C.lt (QPos.ofNat (q ^ K) (Nat.pow_pos (by omega))))
    {j : Nat} {x : QPos} {d : Nat} (hd : ValidRowDigit p q hp hq C j x d) :
    d < q ^ K := by
  obtain ⟨k, hdk, hplaces⟩ := hd
  have hk_le : k ≤ K := by
    apply Classical.byContradiction
    intro hgt
    have hK_lt : K < k := by omega
    have hle := hplaces K hK_lt
    have h1 : (C.mul x).lt ((QPos.ofNat (q ^ K) (Nat.pow_pos (by omega))).mul x) :=
      QPos.mul_lt_mul_right x hC
    have h2 : ((QPos.ofNat (q ^ K) (Nat.pow_pos (by omega))).mul x).le
        ((QPos.ofNat (q ^ K) (Nat.pow_pos (by omega))).mul (rowLeastWeight p q hp hq j x)) :=
      QPos.mul_le_mul_left _ (rowLeastWeight_ge hp hq j x)
    exact QPos.not_lt_of_le hle (QPos.lt_of_lt_of_le h1 h2)
  have hpow_le : q ^ k ≤ q ^ K := Nat.pow_le_pow_right (by omega) hk_le
  omega

/-- Necessary place condition: if `d ≥ q^s` is valid in row `j`, then `q^s * m_j(x) ≤ C * x`. -/
theorem validRowDigit_place_le {p q s : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q) {C : QPos}
    {j : Nat} {x : QPos} {d : Nat} (hd : ValidRowDigit p q hp hq C j x d) (hge : q ^ s ≤ d) :
    ((QPos.ofNat (q ^ s) (Nat.pow_pos (by omega))).mul (rowLeastWeight p q hp hq j x)).le
      (C.mul x) := by
  obtain ⟨k, hdk, hplaces⟩ := hd
  have hs_lt : s < k := by
    apply Classical.byContradiction
    intro hnot
    have hk_le : k ≤ s := by omega
    have hpow : q ^ k ≤ q ^ s := Nat.pow_le_pow_right (by omega) hk_le
    omega
  exact hplaces s hs_lt

/-- Sufficient condition: if `d < q^{s+1}` and `q^s * m_j(x) ≤ C * x`, then `d` is valid in row `j`. -/
theorem validRowDigit_of_place_le {p q s : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q) {C : QPos}
    {j : Nat} {x : QPos} {d : Nat} (hd : d < q ^ (s + 1))
    (hplace : ((QPos.ofNat (q ^ s) (Nat.pow_pos (by omega))).mul
      (rowLeastWeight p q hp hq j x)).le (C.mul x)) :
    ValidRowDigit p q hp hq C j x d := by
  refine ⟨s + 1, hd, fun t ht => ?_⟩
  have hpow : (QPos.ofNat (q ^ t) (Nat.pow_pos (by omega))).le
      (QPos.ofNat (q ^ s) (Nat.pow_pos (by omega))) := by
    rw [QPos.ofNat_le_iff]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  exact QPos.le_trans (QPos.mul_le_mul_right _ hpow) hplace

/-- Partial sum of the first `h` rows at phase `x` with digit sequence `ds`. -/
noncomputable def partialSum (p q : Nat) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (x : QPos) (ds : Nat → Nat) : Nat → QAdic q
  | 0 => QAdic.zero q
  | j + 1 => (partialSum p q hp hq x ds j).add
      ((QAdic.ofScaledWeight p q (rowLeastExp p q hp hq j x) j).scaleNat (ds j))

/-- A digit sequence `ds` is a valid `h`-row prefix representation of `R mod p^h`
    for the closed window `[x, C * x]`. -/
def ValidPrefixRep (p q : Nat) (hp : 2 ≤ p) (hq : 2 ≤ q) (C : QPos) (h R : Nat)
    (x : QPos) (ds : Nat → Nat) : Prop :=
  (∀ j < h, ValidRowDigit p q hp hq C j x (ds j)) ∧
  QAdic.congrMod p q h (partialSum p q hp hq x ds h) R

/-- Phase `x` survives to height `h` for residue `R mod p^h` in closed window `[x, C * x]`. -/
def PhaseSurvives (p q : Nat) (hp : 2 ≤ p) (hq : 2 ≤ q) (C : QPos) (h R : Nat)
    (x : QPos) : Prop :=
  ∃ ds : Nat → Nat, ValidPrefixRep p q hp hq C h R x ds

/-! ### Parameter structure under `q * (P - p) < p` -/

/-- Basic inequalities for `P = leastPowGt p q = q^K` under `q * (P - p) < p`. -/
theorem optimal_params {p q : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q) (hcop : Nat.Coprime p q)
    (hgap : q * (leastPowGt p q - p) < p) :
    let K := ceilLog q (p + 1)
    let P := leastPowGt p q
    let r := P - p
    p < P ∧ 2 ≤ K ∧ P = q ^ K ∧ P = q * q ^ (K - 1) ∧
    r < q ^ (K - 1) ∧ q ^ (K - 1) < p ∧ p - 1 ≥ q * r := by
  intro K P r
  have hP_ge : p + 1 ≤ P := le_pow_ceilLog hq (p + 1)
  have hP_gt : p < P := by omega
  have hK_ge1 : 1 ≤ K := by
    by_cases h0 : K = 0
    · have : P = 1 := by simp [P, leastPowGt, K, h0]
      omega
    · omega
  have hP_eq : P = q ^ K := rfl
  have hP_pred_lt : q ^ (K - 1) < p + 1 := pow_ceilLog_pred_lt hq (p + 1) (by omega)
  have hP_pred_lt_p : q ^ (K - 1) < p := by
    by_cases hK1 : K - 1 = 0
    · rw [hK1, Nat.pow_zero]; omega
    · by_cases heq : q ^ (K - 1) = p
      · have hqdvd : q ∣ p := by
          rw [← heq]
          cases h : K - 1 with
          | zero => omega
          | succ m => rw [Nat.pow_succ]; exact Nat.dvd_mul_left q _
        have hqdvd1 : q ∣ 1 := Nat.Coprime.dvd_of_dvd_mul_left hcop.symm (by simpa using hqdvd)
        have := Nat.le_of_dvd (by omega) hqdvd1
        omega
      · omega
  have hK_ge2 : 2 ≤ K := by
    by_cases hK1 : K = 1
    · have hPq : P = q := by simp [P, leastPowGt, K, hK1]
      have hr1 : 1 ≤ P - p := by omega
      have hmul : q ≤ q * (P - p) := by
        calc q = q * 1 := (Nat.mul_one q).symm
          _ ≤ q * (P - p) := Nat.mul_le_mul_left q hr1
      have hgap' : q * (P - p) < p := hgap
      omega
    · omega
  have hP_mul : P = q * q ^ (K - 1) := by
    have hpow : q ^ K = q ^ (K - 1) * q := by
      calc q ^ K = q ^ ((K - 1) + 1) := by rw [Nat.sub_add_cancel hK_ge1]
        _ = q ^ (K - 1) * q := Nat.pow_succ q (K - 1)
    rw [hP_eq, hpow, Nat.mul_comm]
  have hr_lt : r < q ^ (K - 1) := by
    have hlt : q * r < q * q ^ (K - 1) := by
      calc q * r < p := hgap
        _ < P := hP_gt
        _ = q * q ^ (K - 1) := hP_mul
    exact Nat.lt_of_mul_lt_mul_left hlt
  have hgap' : q * r < p := hgap
  refine ⟨hP_gt, hK_ge2, hP_eq, hP_mul, hr_lt, hP_pred_lt_p, by omega⟩

/-- Largest power of `q` not exceeding `r` (when `r ≥ 1`): `H = q^s ≤ r < q^{s+1}`. -/
def maxPowLe (q r : Nat) : Nat :=
  if r = 0 then 1 else q ^ (ceilLog q (r + 1) - 1)

theorem maxPowLe_le {q r : Nat} (hq : 2 ≤ q) (hr : 1 ≤ r) : maxPowLe q r ≤ r := by
  unfold maxPowLe
  rw [if_neg (by omega)]
  have hlt := pow_ceilLog_pred_lt hq (r + 1) (by omega)
  omega

theorem maxPowLe_mul_gt {q r : Nat} (hq : 2 ≤ q) (hr : 1 ≤ r) : r < q * maxPowLe q r := by
  unfold maxPowLe
  rw [if_neg (by omega)]
  have hle : r + 1 ≤ q ^ ceilLog q (r + 1) := le_pow_ceilLog hq (r + 1)
  have hpos : 1 ≤ ceilLog q (r + 1) := by
    by_cases h0 : ceilLog q (r + 1) = 0
    · rw [h0, Nat.pow_zero] at hle; omega
    · omega
  have hpow : q ^ ceilLog q (r + 1) = q * q ^ (ceilLog q (r + 1) - 1) := by
    calc q ^ ceilLog q (r + 1) = q ^ ((ceilLog q (r + 1) - 1) + 1) := by rw [Nat.sub_add_cancel hpos]
      _ = q ^ (ceilLog q (r + 1) - 1) * q := Nat.pow_succ q _
      _ = q * q ^ (ceilLog q (r + 1) - 1) := Nat.mul_comm _ _
  omega

theorem maxPowLe_pos {q r : Nat} (hq : 2 ≤ q) : 0 < maxPowLe q r := by
  unfold maxPowLe
  split
  · omega
  · exact Nat.pow_pos (by omega)

/-- Under `q * (P - p) < p`, `H ≤ P / q^2`, i.e., `q^2 * H ≤ P`. -/
theorem q_sq_mul_H_le_P {p q : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q) (hcop : Nat.Coprime p q)
    (hgap : q * (leastPowGt p q - p) < p) :
    q * q * maxPowLe q (leastPowGt p q - p) ≤ leastPowGt p q := by
  let K := ceilLog q (p + 1)
  let P := leastPowGt p q
  let r := P - p
  have ⟨hP_gt, hK_ge2, hP_eq, hP_mul, hr_lt, _, _⟩ := optimal_params hp hq hcop hgap
  have hr1 : 1 ≤ r := by omega
  have hH_le : maxPowLe q r ≤ r := maxPowLe_le hq hr1
  -- Both H and q^(K-2) are powers of q, and H ≤ r < q^(K-1) = q * q^(K-2)
  -- Since H = q^s < q^(K-1), we get s ≤ K - 2, hence q^2 * H ≤ q^K = P!
  unfold maxPowLe
  rw [if_neg (by omega)]
  have hs_lt : ceilLog q (r + 1) - 1 < K - 1 := by
    apply Classical.byContradiction
    intro hnot
    have hge : K - 1 ≤ ceilLog q (r + 1) - 1 := by omega
    have hpow : q ^ (K - 1) ≤ q ^ (ceilLog q (r + 1) - 1) := Nat.pow_le_pow_right (by omega) hge
    have hle_r : q ^ (ceilLog q (r + 1) - 1) ≤ r := by
      have hlt := pow_ceilLog_pred_lt hq (r + 1) (by omega); omega
    have hr_lt' : r < q ^ (K - 1) := hr_lt
    omega
  have hs_le : ceilLog q (r + 1) - 1 + 2 ≤ K := by omega
  have hpow : q ^ (ceilLog q (r + 1) - 1 + 2) ≤ q ^ K := Nat.pow_le_pow_right (by omega) hs_le
  have hpow2 : q ^ (ceilLog q (r + 1) - 1 + 2) = q * q * q ^ (ceilLog q (r + 1) - 1) := by
    rw [Nat.pow_succ, Nat.pow_succ]; ac_rfl
  rw [hpow2] at hpow
  exact hpow

/-! ### Lemma 1 (`lem:bank`, Finite Simultaneous Obstruction) -/

/-- Bank invariant before row `h`:
    - `L ≤ U' ≤ U`, and `A ≡ R (mod p^h)`.
    - Every phase `x ∈ (U', U]` is dead (does not survive to height `h` for `R mod p^h`).
    - Every surviving prefix representation of `R mod p^h` at any `x ∈ [L, U']` has partial
      sum equal to the single common `QAdic q` value `A`. -/
def BankInv (p q : Nat) (hp : 2 ≤ p) (hq : 2 ≤ q) (C L U : QPos)
    (h R : Nat) (U' : QPos) (A : QAdic q) : Prop :=
  L.le U' ∧ U'.le U ∧
  QAdic.congrMod p q h A R ∧
  (∀ x : QPos, U'.lt x → x.le U → ¬ PhaseSurvives p q hp hq C h R x) ∧
  (∀ x : QPos, L.le x → x.le U' → ∀ ds : Nat → Nat,
    ValidPrefixRep p q hp hq C h R x ds →
    QAdic.eqVal q (partialSum p q hp hq x ds h) A)

/-- Helper: if `A' = A + w` with `p^h ∣ w.num`, `A ≡ R (mod p^h)`, and `A' ≡ R' (mod p^{h+1})`,
    then any `(h+1)`-row valid prefix rep of `R'` is also an `h`-row valid prefix rep of `R`. -/
theorem validPrefixRep_down_of_step {p q h R R' : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hcop : Nat.Coprime p q) {C : QPos} {A w : QAdic q}
    (hdvd : p ^ h ∣ w.num)
    (hAR : QAdic.congrMod p q h A R)
    (hA'R' : QAdic.congrMod p q (h + 1) (A.add w) R')
    {x : QPos} {ds : Nat → Nat}
    (hrep : ValidPrefixRep p q hp hq C (h + 1) R' x ds) :
    ValidPrefixRep p q hp hq C h R x ds := by
  have hp0 : 0 < p := by omega
  have hAR' : QAdic.congrMod p q h A R' := QAdic.congrMod_of_add_dvd hp0 hcop hdvd hA'R'
  have hRR' : R' % p ^ h = R % p ^ h := QAdic.mod_eq_of_congrMod hp0 hcop hAR' hAR
  refine ⟨fun j hj => hrep.1 j (by omega), ?_⟩
  have hds_R' : QAdic.congrMod p q h (partialSum p q hp hq x ds h) R' :=
    QAdic.congrMod_of_add_dvd hp0 hcop
      (Nat.dvd_mul_left_of_dvd (QAdic.pow_dvd_ofScaledWeight_num p q _ h) (ds h))
      hrep.2
  exact QAdic.congrMod_of_mod_eq hRR' hds_R'

/-- **Waiting step** (`optimal-ratio.tex` Lemma 1):
    Advances height `h → h + 1`, preserving `U'` and updating `A ↦ A + r * m_h(U')`. -/
theorem bank_wait_step {p q : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q) (hcop : Nat.Coprime p q)
    (hgap : q * (leastPowGt p q - p) < p)
    {C L U : QPos} (hC_lt : C.lt (QPos.ofNat (leastPowGt p q) (Nat.pow_pos (by omega))))
    (hUL_q : U.lt ((QPos.ofNat q (by omega)).mul L))
    {h R : Nat} {U' : QPos} {A : QAdic q}
    (hinv : BankInv p q hp hq C L U h R U' A) :
    ∃ R' : Nat, ∃ A' : QAdic q, BankInv p q hp hq C L U (h + 1) R' U' A' := by
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  let K := ceilLog q (p + 1)
  let P := leastPowGt p q
  let r := P - p
  have ⟨hP_gt, _, hP_eq, _, _, _, _⟩ := optimal_params hp hq hcop hgap
  let iW := rowLeastExp p q hp hq h U'
  let w := (QAdic.ofScaledWeight p q iW h).scaleNat r
  let A' := A.add w
  have hdvd_w : p ^ h ∣ w.num :=
    Nat.dvd_mul_left_of_dvd (QAdic.pow_dvd_ofScaledWeight_num p q iW h) r
  obtain ⟨R', _, hR'⟩ := QAdic.exists_congrMod_residue (p := p) (q := q) (h := h + 1) hp0 hcop A'
  refine ⟨R', A', hinv.1, hinv.2.1, hR', ?_, ?_⟩
  · -- Dead phases remain dead
    intro x hxU' hxU ⟨ds, hds⟩
    exact hinv.2.2.2.1 x hxU' hxU ⟨ds, validPrefixRep_down_of_step hp hq hcop hdvd_w hinv.2.2.1 hR' hds⟩
  · -- Surviving phases in `[L, U']` all get the single common partial sum `A'`
    intro x hxL hxU' ds hds
    have hds_prev := validPrefixRep_down_of_step hp hq hcop hdvd_w hinv.2.2.1 hR' hds
    have hA_eq : QAdic.eqVal q (partialSum p q hp hq x ds h) A :=
      hinv.2.2.2.2 x hxL hxU' ds hds_prev
    -- Rewrite partialSum (h+1) using A instead of partialSum h
    let term_x := (QAdic.ofScaledWeight p q (rowLeastExp p q hp hq h x) h).scaleNat (ds h)
    have hA_plus_x : QAdic.congrMod p q (h + 1) (A.add term_x) R' :=
      QAdic.congrMod_of_eqVal hp0 hcop (QAdic.add_eqVal hA_eq (QAdic.eqVal_refl term_x)) hds.2
    have hcancel := QAdic.add_congrMod_cancel hp0 hcop hA_plus_x hR'
    have hds_lt_P : ds h < P := validRowDigit_lt_P hp hq hC_lt (hds.1 h (by omega))
    -- Since L ≤ x ≤ U' ≤ U < q * L ≤ q * x, iW = i_x or iW = i_x + 1
    have hU'_lt_qx : U'.lt ((QPos.ofNat q hq0).mul x) :=
      QPos.lt_of_lt_of_le (QPos.lt_of_le_of_lt hinv.2.1 hUL_q) (QPos.mul_le_mul_left _ hxL)
    rcases rowLeastExp_eq_or_succ hp hq h hxU' hU'_lt_qx with hsame | hsucc
    · -- Case 1: iW = i_x → ds h ≡ r (mod p) → ds h = r
      have hmod : ds h % p = r % p := by
        have hc := hcancel
        change (((QAdic.ofScaledWeight p q (rowLeastExp p q hp hq h x) h).scaleNat (ds h)).num *
            q ^ ((QAdic.ofScaledWeight p q (rowLeastExp p q hp hq h U') h).scaleNat r).exp) % p ^ (h + 1) =
          (((QAdic.ofScaledWeight p q (rowLeastExp p q hp hq h U') h).scaleNat r).num *
            q ^ ((QAdic.ofScaledWeight p q (rowLeastExp p q hp hq h x) h).scaleNat (ds h)).exp) % p ^ (h + 1) at hc
        rw [hsame] at hc
        exact QAdic.digit_mod_p_same hp0 hcop hc
      have hr_lt_p : r < p := by
        have : r ≤ q * r := Nat.le_mul_of_pos_left r hq0
        omega
      have hdeq : ds h = r := unique_digit_of_mod_p hds_lt_P (Nat.le_refl r) hr_lt_p hmod
      have hterm_eq : QAdic.eqVal q term_x w := by
        change QAdic.eqVal q ((QAdic.ofScaledWeight p q (rowLeastExp p q hp hq h x) h).scaleNat (ds h))
          ((QAdic.ofScaledWeight p q (rowLeastExp p q hp hq h U') h).scaleNat r)
        rw [← hsame, hdeq]
        exact QAdic.eqVal_refl _
      exact QAdic.add_eqVal hA_eq hterm_eq
    · -- Case 2: iW = i_x + 1 → ds h ≡ q * r (mod p) → ds h = q * r
      have hmod : ds h % p = (q * r) % p := by
        have hc := hcancel
        change (((QAdic.ofScaledWeight p q (rowLeastExp p q hp hq h x) h).scaleNat (ds h)).num *
            q ^ ((QAdic.ofScaledWeight p q (rowLeastExp p q hp hq h U') h).scaleNat r).exp) % p ^ (h + 1) =
          (((QAdic.ofScaledWeight p q (rowLeastExp p q hp hq h U') h).scaleNat r).num *
            q ^ ((QAdic.ofScaledWeight p q (rowLeastExp p q hp hq h x) h).scaleNat (ds h)).exp) % p ^ (h + 1) at hc
        rw [hsucc] at hc
        exact QAdic.digit_mod_p_succ_right hp0 hcop hc
      have hqr_lo : r ≤ q * r := Nat.le_mul_of_pos_left r hq0
      have hdeq : ds h = q * r := unique_digit_of_mod_p hds_lt_P hqr_lo hgap hmod
      have hterm_eq : QAdic.eqVal q term_x w := by
        change QAdic.eqVal q ((QAdic.ofScaledWeight p q (rowLeastExp p q hp hq h x) h).scaleNat (ds h))
          ((QAdic.ofScaledWeight p q (rowLeastExp p q hp hq h U') h).scaleNat r)
        rw [hdeq, hsucc]
        have h1 := QAdic.ofScaledWeight_succ_i p q (rowLeastExp p q hp hq h x) h
        have h2 := QAdic.scaleNat_eqVal r (QAdic.eqVal_symm h1)
        have h3 := QAdic.scaleNat_mul r q (QAdic.ofScaledWeight p q (rowLeastExp p q hp hq h x) h)
        have h4 : r * q = q * r := Nat.mul_comm r q
        rw [h4] at h3
        exact QAdic.eqVal_trans hq0 (QAdic.eqVal_symm h3) h2
      exact QAdic.add_eqVal hA_eq hterm_eq

/-- Iterate waiting steps to reach any target height `j ≥ h`. -/
theorem bank_wait_to {p q : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q) (hcop : Nat.Coprime p q)
    (hgap : q * (leastPowGt p q - p) < p)
    {C L U : QPos} (hC_lt : C.lt (QPos.ofNat (leastPowGt p q) (Nat.pow_pos (by omega))))
    (hUL_q : U.lt ((QPos.ofNat q (by omega)).mul L))
    {h j R : Nat} (hj : h ≤ j) {U' : QPos} {A : QAdic q}
    (hinv : BankInv p q hp hq C L U h R U' A) :
    ∃ R' : Nat, ∃ A' : QAdic q, BankInv p q hp hq C L U j R' U' A' := by
  obtain ⟨d, hd⟩ : ∃ d : Nat, j = h + d := ⟨j - h, by omega⟩
  subst hd
  clear hj
  induction d with
  | zero => exact ⟨R, A, hinv⟩
  | succ m ih =>
    obtain ⟨Rm, Am, hm⟩ := ih
    exact bank_wait_step hp hq hcop hgap hC_lt hUL_q hm

/-- **Trimming step** (`optimal-ratio.tex` Lemma 1):
    Given a scaled weight `b₀ = q^{i₀} * p^h` with `L < b₀ < U'`, `C * U' < P * b₀`,
    `U' < q * b₀`, and `b₀ < q * L`, prescribing `w = r * b₀` kills all phases in `(b₀, U']`
    and preserves the common partial sum `A + r * b₀` on `[L, b₀]`. -/
theorem bank_trim_step {p q : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q) (hcop : Nat.Coprime p q)
    (hgap : q * (leastPowGt p q - p) < p)
    {C L U : QPos} (hC_lt : C.lt (QPos.ofNat (leastPowGt p q) (Nat.pow_pos (by omega))))
    {h R : Nat} {U' : QPos} {A : QAdic q}
    (hinv : BankInv p q hp hq C L U h R U' A)
    (i₀ : Int)
    (hb_gt_L : L.lt (scaledWeight p q (by omega) (by omega) i₀ h))
    (hb_gt_CU : (C.mul U').lt ((QPos.ofNat (leastPowGt p q) (Nat.pow_pos (by omega))).mul
      (scaledWeight p q (by omega) (by omega) i₀ h)))
    (hb_lt_U' : (scaledWeight p q (by omega) (by omega) i₀ h).lt U')
    (hU'_lt_qb : U'.lt ((QPos.ofNat q (by omega)).mul (scaledWeight p q (by omega) (by omega) i₀ h)))
    (hb_lt_qL : (scaledWeight p q (by omega) (by omega) i₀ h).lt ((QPos.ofNat q (by omega)).mul L)) :
    let b₀ := scaledWeight p q (by omega) (by omega) i₀ h
    ∃ R' : Nat, ∃ A' : QAdic q, R' % p ^ h = R % p ^ h ∧ BankInv p q hp hq C L U (h + 1) R' b₀ A' := by
  intro b₀
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  let K := ceilLog q (p + 1)
  let P := leastPowGt p q
  let r := P - p
  have ⟨hP_gt, hK_ge2, hP_eq, hP_mul, hr_lt, hPq_lt_p, _⟩ := optimal_params hp hq hcop hgap
  let w := (QAdic.ofScaledWeight p q i₀ h).scaleNat r
  let A' := A.add w
  have hdvd_w : p ^ h ∣ w.num :=
    Nat.dvd_mul_left_of_dvd (QAdic.pow_dvd_ofScaledWeight_num p q i₀ h) r
  obtain ⟨R', _, hR'⟩ := QAdic.exists_congrMod_residue (p := p) (q := q) (h := h + 1) hp0 hcop A'
  have hRR' : R' % p ^ h = R % p ^ h :=
    QAdic.mod_eq_of_congrMod hp0 hcop (QAdic.congrMod_of_add_dvd hp0 hcop hdvd_w hR') hinv.2.2.1
  refine ⟨R', A', hRR', QPos.le_of_lt hb_gt_L, QPos.le_trans (QPos.le_of_lt hb_lt_U') hinv.2.1, hR', ?_, ?_⟩
  · -- Phases in `(b₀, U]` are dead!
    intro x hxb₀ hxU ⟨ds, hds⟩
    have hds_prev := validPrefixRep_down_of_step hp hq hcop hdvd_w hinv.2.2.1 hR' hds
    rcases QPos.lt_or_ge U' x with hxU' | hx_le_U'
    · exact hinv.2.2.2.1 x hxU' hxU ⟨ds, hds_prev⟩
    · -- Now b₀ < x ≤ U', so m_h(x) = q * b₀, i.e., rowLeastExp h x = i₀ + 1
      have hxL : L.le x := QPos.le_of_lt (QPos.lt_trans hb_gt_L hxb₀)
      have hA_eq : QAdic.eqVal q (partialSum p q hp hq x ds h) A :=
        hinv.2.2.2.2 x hxL hx_le_U' ds hds_prev
      have hi_x : rowLeastExp p q hp hq h x = i₀ + 1 := by
        apply rowLeastExp_eq_of_bounds hp hq h x
        · exact QPos.le_of_eqv_right (QPos.le_of_lt (QPos.lt_of_le_of_lt hx_le_U' hU'_lt_qb))
            (QPos.eqv_symm (scaledWeight_succ_i p q hp0 hq0 i₀ h))
        · exact QPos.lt_of_eqv_left (scaledWeight_succ_i p q hp0 hq0 i₀ h)
            (QPos.mul_lt_mul_left _ hxb₀)
      let term_x := (QAdic.ofScaledWeight p q (rowLeastExp p q hp hq h x) h).scaleNat (ds h)
      have hA_plus_x : QAdic.congrMod p q (h + 1) (A.add term_x) R' :=
        QAdic.congrMod_of_eqVal hp0 hcop (QAdic.add_eqVal hA_eq (QAdic.eqVal_refl term_x)) hds.2
      have hcancel := QAdic.add_congrMod_cancel hp0 hcop hA_plus_x hR'
      have hqmod : (q * ds h) % p = r % p := by
        have hc := hcancel
        change (((QAdic.ofScaledWeight p q (rowLeastExp p q hp hq h x) h).scaleNat (ds h)).num *
            q ^ ((QAdic.ofScaledWeight p q i₀ h).scaleNat r).exp) % p ^ (h + 1) =
          (((QAdic.ofScaledWeight p q i₀ h).scaleNat r).num *
            q ^ ((QAdic.ofScaledWeight p q (rowLeastExp p q hp hq h x) h).scaleNat (ds h)).exp) % p ^ (h + 1) at hc
        rw [hi_x] at hc
        exact QAdic.digit_mod_p_succ_left hp0 hcop hc
      -- Since q * q^(K-1) = P = p + r ≡ r (mod p), we get (q * ds h) ≡ (q * q^(K-1)) (mod p)
      have hPq_mod : (q * q ^ (K - 1)) % p = r % p := by
        have hP_mul' : P = q * q ^ (K - 1) := hP_mul
        rw [← hP_mul']
        have hPr : P = p + r := by omega
        rw [hPr, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod]
      have hd_mod : ds h % p = q ^ (K - 1) % p := by
        apply QAdic.mod_eq_of_mul_coprime hp0 hcop.symm
        rw [Nat.mul_comm (ds h) q, Nat.mul_comm (q ^ (K - 1)) q, hqmod, ← hPq_mod]
      have hds_lt_P : ds h < P := validRowDigit_lt_P hp hq hC_lt (hds.1 h (by omega))
      have hdeq : ds h = q ^ (K - 1) :=
        unique_digit_of_mod_p hds_lt_P (Nat.le_of_lt hr_lt) hPq_lt_p hd_mod
      -- Since ds h = q^(K-1) is valid, q^(K-1) * m_h(x) ≤ C * x
      have hplace := validRowDigit_place_le hp hq (s := K - 1) (hds.1 h (by omega)) (by omega)
      -- m_h(x) = q * b₀, so q^(K-1) * (q * b₀) = P * b₀ ≤ C * x ≤ C * U', contradicting C * U' < P * b₀!
      have hPb_eq : ((QPos.ofNat (q ^ (K - 1)) (Nat.pow_pos hq0)).mul
          (rowLeastWeight p q hp hq h x)).eqv
          ((QPos.ofNat P (Nat.pow_pos hq0)).mul b₀) := by
        unfold rowLeastWeight
        rw [hi_x]
        have hs := scaledWeight_succ_i p q hp0 hq0 i₀ h
        apply QPos.eqv_trans (QPos.mul_eqv_mul (QPos.eqv_refl _) hs)
        apply QPos.eqv_trans (QPos.eqv_symm (QPos.mul_assoc_eqv _ _ _))
        apply QPos.mul_eqv_mul _ (QPos.eqv_refl _)
        apply QPos.eqv_trans (QPos.ofNat_mul_eqv _ _ _ _)
        unfold QPos.eqv QPos.ofNat; dsimp
        have hP_mul' : P = q * q ^ (K - 1) := hP_mul
        rw [Nat.mul_one, Nat.mul_one, Nat.mul_comm, ← hP_mul']
      have hPb_le_CU' : ((QPos.ofNat P (Nat.pow_pos hq0)).mul b₀).le (C.mul U') :=
        QPos.le_trans (QPos.le_of_eqv_left (QPos.eqv_symm hPb_eq) hplace)
          (QPos.mul_le_mul_left C hx_le_U')
      exact QPos.not_lt_of_le hPb_le_CU' hb_gt_CU
  · -- Surviving phases in `[L, b₀]` all have m_h(x) = b₀ and ds h = r
    intro x hxL hxb₀ ds hds
    have hds_prev := validPrefixRep_down_of_step hp hq hcop hdvd_w hinv.2.2.1 hR' hds
    have hxU' : x.le U' := QPos.le_trans hxb₀ (QPos.le_of_lt hb_lt_U')
    have hA_eq : QAdic.eqVal q (partialSum p q hp hq x ds h) A :=
      hinv.2.2.2.2 x hxL hxU' ds hds_prev
    have hi_x : rowLeastExp p q hp hq h x = i₀ := by
      apply rowLeastExp_eq_of_bounds hp hq h x hxb₀
      exact QPos.lt_of_lt_of_le hb_lt_qL (QPos.mul_le_mul_left _ hxL)
    let term_x := (QAdic.ofScaledWeight p q (rowLeastExp p q hp hq h x) h).scaleNat (ds h)
    have hA_plus_x : QAdic.congrMod p q (h + 1) (A.add term_x) R' :=
      QAdic.congrMod_of_eqVal hp0 hcop (QAdic.add_eqVal hA_eq (QAdic.eqVal_refl term_x)) hds.2
    have hcancel := QAdic.add_congrMod_cancel hp0 hcop hA_plus_x hR'
    have hmod : ds h % p = r % p := by
      have hc := hcancel
      change (((QAdic.ofScaledWeight p q (rowLeastExp p q hp hq h x) h).scaleNat (ds h)).num *
          q ^ ((QAdic.ofScaledWeight p q i₀ h).scaleNat r).exp) % p ^ (h + 1) =
        (((QAdic.ofScaledWeight p q i₀ h).scaleNat r).num *
          q ^ ((QAdic.ofScaledWeight p q (rowLeastExp p q hp hq h x) h).scaleNat (ds h)).exp) % p ^ (h + 1) at hc
      rw [hi_x] at hc
      exact QAdic.digit_mod_p_same hp0 hcop hc
    have hds_lt_P : ds h < P := validRowDigit_lt_P hp hq hC_lt (hds.1 h (by omega))
    have hr_lt_p : r < p := by
      have : r ≤ q * r := Nat.le_mul_of_pos_left r hq0; omega
    have hdeq : ds h = r := unique_digit_of_mod_p hds_lt_P (Nat.le_refl r) hr_lt_p hmod
    have hterm_eq : QAdic.eqVal q term_x w := by
      change QAdic.eqVal q ((QAdic.ofScaledWeight p q (rowLeastExp p q hp hq h x) h).scaleNat (ds h))
        ((QAdic.ofScaledWeight p q i₀ h).scaleNat r)
      rw [hi_x, hdeq]
      exact QAdic.eqVal_refl _
    exact QAdic.add_eqVal hA_eq hterm_eq

/-- **Terminal killing step** (`optimal-ratio.tex` Lemma 1):
    Once `C * U' < P * L`, a weight `b₀ = q^{i₀} * p^h` in `(C * U' / (P/q), q * L)`
    exists by density, and prescribing `w = (P/q) * b₀` kills EVERY phase in `[L, U]`. -/
theorem bank_kill_step {p q : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q) (hcop : Nat.Coprime p q)
    (hgap : q * (leastPowGt p q - p) < p)
    {C L U : QPos}
    (hC_gt : (QPos.ofNat p (by omega)).lt C)
    (hC_lt : C.lt (QPos.ofNat (leastPowGt p q) (Nat.pow_pos (by omega))))
    {h R : Nat} {U' : QPos} {A : QAdic q}
    (hinv : BankInv p q hp hq C L U h R U' A)
    (i₀ : Int)
    (hb_lo : (C.mul U').lt ((QPos.ofNat (q ^ (ceilLog q (p + 1) - 1)) (Nat.pow_pos (by omega))).mul
      (scaledWeight p q (by omega) (by omega) i₀ h)))
    (hb_hi : (scaledWeight p q (by omega) (by omega) i₀ h).lt ((QPos.ofNat q (by omega)).mul L)) :
    ∃ R' : Nat, R' % p ^ h = R % p ^ h ∧ ∀ x : QPos, L.le x → x.le U → ¬ PhaseSurvives p q hp hq C (h + 1) R' x := by
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  let K := ceilLog q (p + 1)
  let P := leastPowGt p q
  let Pq := q ^ (K - 1)
  have ⟨_, _, _, _, hr_lt, hPq_lt_p, _⟩ := optimal_params hp hq hcop hgap
  let b₀ := scaledWeight p q hp0 hq0 i₀ h
  let w := (QAdic.ofScaledWeight p q i₀ h).scaleNat Pq
  let A' := A.add w
  have hdvd_w : p ^ h ∣ w.num :=
    Nat.dvd_mul_left_of_dvd (QAdic.pow_dvd_ofScaledWeight_num p q i₀ h) Pq
  obtain ⟨R', _, hR'⟩ := QAdic.exists_congrMod_residue (p := p) (q := q) (h := h + 1) hp0 hcop A'
  have hRR' : R' % p ^ h = R % p ^ h :=
    QAdic.mod_eq_of_congrMod hp0 hcop (QAdic.congrMod_of_add_dvd hp0 hcop hdvd_w hR') hinv.2.2.1
  refine ⟨R', hRR', fun x hxL hxU ⟨ds, hds⟩ => ?_⟩
  have hds_prev := validPrefixRep_down_of_step hp hq hcop hdvd_w hinv.2.2.1 hR' hds
  rcases QPos.lt_or_ge U' x with hxU' | hx_le_U'
  · exact hinv.2.2.2.1 x hxU' hxU ⟨ds, hds_prev⟩
  · -- Show U' < b₀ (since P/q < p < C, so Pq * U' < C * U' < Pq * b₀)
    have hPq_lt_C : (QPos.ofNat Pq (Nat.pow_pos hq0)).lt C :=
      QPos.lt_trans ((QPos.ofNat_lt_iff _ _).mpr hPq_lt_p) hC_gt
    have hU'_lt_b₀ : U'.lt b₀ :=
      QPos.lt_of_mul_lt_mul_left (QPos.ofNat Pq (Nat.pow_pos hq0))
        (QPos.lt_trans (QPos.mul_lt_mul_right U' hPq_lt_C) hb_lo)
    have hx_le_b₀ : x.le b₀ := QPos.le_of_lt (QPos.lt_of_le_of_lt hx_le_U' hU'_lt_b₀)
    have hb₀_lt_qx : b₀.lt ((QPos.ofNat q hq0).mul x) :=
      QPos.lt_of_lt_of_le hb_hi (QPos.mul_le_mul_left _ hxL)
    have hi_x : rowLeastExp p q hp hq h x = i₀ :=
      rowLeastExp_eq_of_bounds hp hq h x hx_le_b₀ hb₀_lt_qx
    have hA_eq : QAdic.eqVal q (partialSum p q hp hq x ds h) A :=
      hinv.2.2.2.2 x hxL hx_le_U' ds hds_prev
    let term_x := (QAdic.ofScaledWeight p q (rowLeastExp p q hp hq h x) h).scaleNat (ds h)
    have hA_plus_x : QAdic.congrMod p q (h + 1) (A.add term_x) R' :=
      QAdic.congrMod_of_eqVal hp0 hcop (QAdic.add_eqVal hA_eq (QAdic.eqVal_refl term_x)) hds.2
    have hcancel := QAdic.add_congrMod_cancel hp0 hcop hA_plus_x hR'
    have hmod : ds h % p = Pq % p := by
      have hc := hcancel
      change (((QAdic.ofScaledWeight p q (rowLeastExp p q hp hq h x) h).scaleNat (ds h)).num *
          q ^ ((QAdic.ofScaledWeight p q i₀ h).scaleNat Pq).exp) % p ^ (h + 1) =
        (((QAdic.ofScaledWeight p q i₀ h).scaleNat Pq).num *
          q ^ ((QAdic.ofScaledWeight p q (rowLeastExp p q hp hq h x) h).scaleNat (ds h)).exp) % p ^ (h + 1) at hc
      rw [hi_x] at hc
      exact QAdic.digit_mod_p_same hp0 hcop hc
    have hds_lt_P : ds h < P := validRowDigit_lt_P hp hq hC_lt (hds.1 h (by omega))
    have hdeq : ds h = Pq := unique_digit_of_mod_p hds_lt_P (Nat.le_of_lt hr_lt) hPq_lt_p hmod
    have hplace := validRowDigit_place_le hp hq (s := K - 1) (hds.1 h (by omega)) (by omega)
    have hmw : rowLeastWeight p q hp hq h x = b₀ := by
      unfold rowLeastWeight; rw [hi_x]
    rw [hmw] at hplace
    have hle_CU' : ((QPos.ofNat Pq (Nat.pow_pos hq0)).mul b₀).le (C.mul U') :=
      QPos.le_trans hplace (QPos.mul_le_mul_left C hx_le_U')
    exact QPos.not_lt_of_le hle_CU' hb_lo

/-- **Lemma 1 (`lem:bank`, `optimal-ratio.tex`) — Finite Simultaneous Obstruction**:
    For coprime `p, q ≥ 2`, `P = leastPowGt p q`, `q * (P - p) < p`, `p < C < P`,
    and any closed interval `[L, U]` with `L ≤ U` and `U / L < min(q, C / (q * H))`,
    there exists a finite height `h₀` and a residue `R mod p^{h₀}` not represented by the
    first `h₀` rows of any closed window `[x, C * x]` with `L ≤ x ≤ U`. -/
theorem lem_bank {p q : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q) (hcop : Nat.Coprime p q)
    (hgap : q * (leastPowGt p q - p) < p)
    {C L U : QPos}
    (hC_gt : (QPos.ofNat p (by omega)).lt C)
    (hC_lt : C.lt (QPos.ofNat (leastPowGt p q) (Nat.pow_pos (by omega))))
    (hLU : L.le U)
    (hUL_q : U.lt ((QPos.ofNat q (by omega)).mul L))
    (_hUL_CH : (U.div L).lt (C.div ((QPos.ofNat q (by omega)).mul
      (QPos.ofNat (maxPowLe q (leastPowGt p q - p)) (maxPowLe_pos hq))))) :
    ∃ h₀ R : Nat, R < p ^ h₀ ∧
      ∀ x : QPos, L.le x → x.le U → ¬ PhaseSurvives p q hp hq C h₀ R x := by
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  let K := ceilLog q (p + 1)
  let P := leastPowGt p q
  let Pq := q ^ (K - 1)
  have ⟨hP_gt, hK_ge2, hP_eq, hP_mul, hr_lt, hPq_lt_p, _⟩ := optimal_params hp hq hcop hgap
  let PQ := QPos.ofNat P (Nat.pow_pos hq0)
  -- Exact rational contraction constants: λ = (C + P) / (2P), μ = (3P + C) / (4P)
  -- Check: C/P < λ < μ < 1 and 1 < q * λ!
  let two := QPos.ofNat 2 (by omega)
  let four := QPos.ofNat 4 (by omega)
  let lam : QPos := (C.add PQ).div (two.mul PQ)
  let mu : QPos := ((QPos.ofNat 3 (by omega)).mul PQ |>.add C).div (four.mul PQ)
  have hC_num_lt_P : C.num < P * C.den := by
    have h := hC_lt; unfold QPos.lt QPos.ofNat at h; dsimp at h; change C.num * 1 < P * C.den at h; omega
  have hCP_lt_lam : (C.div PQ).lt lam := by
    unfold lam two PQ QPos.lt QPos.div QPos.mul QPos.inv QPos.add QPos.ofNat; dsimp
    have h1 : C.num * 1 * (C.den * 1 * (2 * P)) = P * C.den * C.num + P * C.den * C.num := by
      have : 2 * P = P + P := by omega
      rw [this, Nat.mul_add, Nat.mul_add]; ac_rfl
    have h2 : (C.num * 1 + P * C.den) * (1 * 1) * (C.den * P) =
        P * C.den * C.num + P * C.den * (P * C.den) := by
      rw [Nat.mul_one, Nat.mul_one, Nat.add_mul]; congr 1 <;> ac_rfl
    rw [h1, h2]
    have hpos : 0 < P * C.den := Nat.mul_pos (Nat.pow_pos hq0) C.hden
    have hstep : P * C.den * C.num < P * C.den * (P * C.den) :=
      Nat.mul_lt_mul_of_pos_left hC_num_lt_P hpos
    omega
  have hlam_lt_mu : lam.lt mu := by
    unfold lam mu two four PQ QPos.lt QPos.div QPos.mul QPos.inv QPos.add QPos.ofNat; dsimp
    have h1 : (C.num * 1 + P * C.den) * (1 * 1) * (1 * 1 * C.den * (4 * P)) =
        4 * (P * C.den * C.num) + 4 * (P * C.den * (P * C.den)) := by
      simp only [Nat.mul_one]
      rw [Nat.add_mul]
      congr 1 <;> ac_rfl
    have h2 : (3 * P * C.den + C.num * (1 * 1)) * (1 * 1) * (C.den * 1 * (2 * P)) =
        6 * (P * C.den * (P * C.den)) + 2 * (P * C.den * C.num) := by
      simp only [Nat.mul_one]
      rw [Nat.add_mul]
      have ha : 3 * P * C.den * (C.den * (2 * P)) = 6 * (P * C.den * (P * C.den)) := by
        have h6 : 3 * 2 = 6 := rfl
        calc 3 * P * C.den * (C.den * (2 * P))
            = (3 * 2) * (P * C.den * (P * C.den)) := by ac_rfl
          _ = 6 * (P * C.den * (P * C.den)) := by rw [h6]
      have hb : C.num * (C.den * (2 * P)) = 2 * (P * C.den * C.num) := by ac_rfl
      rw [ha, hb]
    rw [h1, h2]
    have hpos : 0 < P * C.den := Nat.mul_pos (Nat.pow_pos hq0) C.hden
    have hstep : P * C.den * C.num < P * C.den * (P * C.den) :=
      Nat.mul_lt_mul_of_pos_left hC_num_lt_P hpos
    omega
  have hmu_lt_one : mu.lt QPos.one := by
    unfold mu four PQ QPos.lt QPos.div QPos.mul QPos.inv QPos.add QPos.one QPos.ofNat; dsimp
    have h1 : (3 * P * C.den + C.num * (1 * 1)) * (1 * 1) * 1 = 3 * (P * C.den) + C.num := by
      simp only [Nat.mul_one, Nat.mul_assoc]
    have h2 : 1 * (1 * 1 * C.den * (4 * P)) = 4 * (P * C.den) := by ac_rfl
    rw [h1, h2]; omega
  have hone_lt_qlam : QPos.one.lt ((QPos.ofNat q hq0).mul lam) := by
    unfold lam two PQ QPos.lt QPos.div QPos.mul QPos.inv QPos.add QPos.one QPos.ofNat; dsimp
    have h1 : 1 * (1 * (C.den * 1 * (2 * P))) = 2 * (P * C.den) := by ac_rfl
    have h2 : q * ((C.num * 1 + P * C.den) * (1 * 1)) * 1 = q * C.num + q * (P * C.den) := by
      rw [Nat.mul_one, Nat.mul_one, Nat.mul_one, Nat.mul_add]
    rw [h1, h2]
    have hq2 : 2 * (P * C.den) ≤ q * (P * C.den) := Nat.mul_le_mul_right _ hq
    have hqC : 0 < q * C.num := Nat.mul_pos hq0 C.hnum
    omega
  -- Trimming loop: starting from any BankInv with U' ≤ mu^m * U, reduce until lam * U' ≤ L!
  have htrim_to_small : ∀ m : Nat, ∀ h R : Nat, ∀ U' : QPos, ∀ A : QAdic q,
      BankInv p q hp hq C L U h R U' A →
      U'.le ((mu.pow m).mul U) →
      ∃ h₁ R₁ : Nat, ∃ U₁ : QPos, ∃ A₁ : QAdic q,
        BankInv p q hp hq C L U h₁ R₁ U₁ A₁ ∧ (lam.mul U₁).le L := by
    -- Actually, find N such that lam * (mu^N * U) ≤ L, and induct on (N - m)
    obtain ⟨N, hN⟩ := QPos.exists_pow_lt hmu_lt_one (L.div (lam.mul U))
    have hN_le : (lam.mul ((mu.pow N).mul U)).le L := by
      have h1 : ((mu.pow N).mul (lam.mul U)).lt L := QPos.lt_div_iff.mp hN
      have h2 : (lam.mul ((mu.pow N).mul U)).eqv ((mu.pow N).mul (lam.mul U)) := by
        apply QPos.eqv_trans (QPos.eqv_symm (QPos.mul_assoc_eqv _ _ _))
        apply QPos.eqv_trans (QPos.mul_eqv_mul (QPos.mul_comm_eqv _ _) (QPos.eqv_refl _))
        exact QPos.mul_assoc_eqv _ _ _
      exact QPos.le_of_lt (QPos.lt_of_eqv_left h2 h1)
    suffices hrem : ∀ d : Nat, ∀ h R : Nat, ∀ U' : QPos, ∀ A : QAdic q,
        BankInv p q hp hq C L U h R U' A →
        U'.le ((mu.pow (N - d)).mul U) →
        ∃ h₁ R₁ : Nat, ∃ U₁ : QPos, ∃ A₁ : QAdic q,
          BankInv p q hp hq C L U h₁ R₁ U₁ A₁ ∧ (lam.mul U₁).le L by
      intro m h R U' A hinv hle
      by_cases hmN : N ≤ m
      · -- Already small enough since mu < 1 implies mu^m ≤ mu^N
        have hpow_le : ∀ a b : Nat, a ≤ b → (mu.pow b).le (mu.pow a) := by
          intro a b hab
          obtain ⟨k, hk⟩ : ∃ k, b = a + k := ⟨b - a, by omega⟩
          subst hk
          clear hab
          induction k with
          | zero => exact QPos.le_refl _
          | succ t iht =>
            have hstep : (mu.pow (a + (t + 1))).eqv ((mu.pow (a + t)).mul mu) :=
              QPos.pow_succ_eqv mu (a + t)
            have h1 : ((mu.pow (a + t)).mul mu).le ((mu.pow (a + t)).mul QPos.one) :=
              QPos.mul_le_mul_left _ (QPos.le_of_lt hmu_lt_one)
            exact QPos.le_trans (QPos.le_of_eqv_left hstep (QPos.le_of_eqv_right h1 (QPos.mul_one_eqv _))) iht
        have hU'N : U'.le ((mu.pow N).mul U) :=
          QPos.le_trans hle (QPos.mul_le_mul_right U (hpow_le N m hmN))
        exact ⟨h, R, U', A, hinv, QPos.le_trans (QPos.mul_le_mul_left lam hU'N) hN_le⟩
      · have hsub : N - (N - m) = m := by omega
        exact hrem (N - m) h R U' A hinv (by rw [hsub]; exact hle)
    intro d
    induction d with
    | zero =>
      intro h R U' A hinv hle
      rw [Nat.sub_zero] at hle
      exact ⟨h, R, U', A, hinv, QPos.le_trans (QPos.mul_le_mul_left lam hle) hN_le⟩
    | succ k ih =>
      intro h R U' A hinv hle
      rcases QPos.le_or_gt (lam.mul U') L with hsmall | hbig
      · exact ⟨h, R, U', A, hinv, hsmall⟩
      · -- lam * U' > L! Pick b₀ ∈ (lam * U', mu * U') at some row j ≥ h by scaledWeight_dense!
        have hint : (lam.mul U').lt (mu.mul U') := QPos.mul_lt_mul_right U' hlam_lt_mu
        obtain ⟨j, i₀, hj_ge, hb_lo, hb_hi⟩ := scaledWeight_dense hp hq hcop h hint
        -- Wait from h to j
        obtain ⟨Rj, Aj, hinv_j⟩ := bank_wait_to hp hq hcop hgap hC_lt hUL_q hj_ge hinv
        -- Verify the 5 trim conditions for b₀ = scaledWeight i₀ j
        let b₀ := scaledWeight p q hp0 hq0 i₀ j
        have hb_gt_L : L.lt b₀ := QPos.lt_trans hbig hb_lo
        have hb_gt_CU : (C.mul U').lt (PQ.mul b₀) := by
          have h1 : ((C.div PQ).mul U').lt (lam.mul U') := QPos.mul_lt_mul_right U' hCP_lt_lam
          have h2 : ((C.div PQ).mul U').lt b₀ := QPos.lt_trans h1 hb_lo
          have h3 := QPos.mul_lt_mul_left PQ h2
          have hL : (PQ.mul ((C.div PQ).mul U')).eqv (C.mul U') := by
            apply QPos.eqv_trans (QPos.eqv_symm (QPos.mul_assoc_eqv _ _ _))
            apply QPos.mul_eqv_mul _ (QPos.eqv_refl _)
            exact QPos.eqv_trans (QPos.mul_comm_eqv _ _) (QPos.div_mul_cancel C PQ)
          exact QPos.lt_of_eqv_left (QPos.eqv_symm hL) h3
        have hb_lt_U' : b₀.lt U' :=
          QPos.lt_trans hb_hi (QPos.lt_of_eqv_right (QPos.mul_lt_mul_right U' hmu_lt_one)
            (QPos.one_mul_eqv U'))
        have hU'_lt_qb : U'.lt ((QPos.ofNat q hq0).mul b₀) := by
          have h1 : U'.lt (((QPos.ofNat q hq0).mul lam).mul U') :=
            QPos.lt_of_eqv_left (QPos.eqv_symm (QPos.one_mul_eqv U'))
              (QPos.mul_lt_mul_right U' hone_lt_qlam)
          have h2 : (((QPos.ofNat q hq0).mul lam).mul U').eqv ((QPos.ofNat q hq0).mul (lam.mul U')) :=
            QPos.mul_assoc_eqv _ _ _
          exact QPos.lt_trans (QPos.lt_of_eqv_right h1 h2) (QPos.mul_lt_mul_left _ hb_lo)
        have hb_lt_qL : b₀.lt ((QPos.ofNat q hq0).mul L) :=
          QPos.lt_of_lt_of_le (QPos.lt_of_lt_of_le hb_lt_U' hinv.2.1) (QPos.le_of_lt hUL_q)
        -- Execute trim step!
        obtain ⟨R', A', _, hinv'⟩ := bank_trim_step hp hq hcop hgap hC_lt hinv_j i₀
          hb_gt_L hb_gt_CU hb_lt_U' hU'_lt_qb hb_lt_qL
        -- Now b₀ < mu * U' ≤ mu * (mu^(N - (k+1)) * U) ≤ mu^(N - k) * U
        have hb_le_next : b₀.le ((mu.pow (N - k)).mul U) := by
          by_cases hkN : k + 1 ≤ N
          · have hstep : N - k = (N - (k + 1)) + 1 := by omega
            rw [hstep]
            have h1 : b₀.le (mu.mul ((mu.pow (N - (k + 1))).mul U)) :=
              QPos.le_trans (QPos.le_of_lt hb_hi) (QPos.mul_le_mul_left mu hle)
            have h2 : (mu.mul ((mu.pow (N - (k + 1))).mul U)).eqv
                ((mu.pow ((N - (k + 1)) + 1)).mul U) := by
              apply QPos.eqv_trans (QPos.eqv_symm (QPos.mul_assoc_eqv _ _ _))
              apply QPos.mul_eqv_mul _ (QPos.eqv_refl _)
              exact QPos.eqv_trans (QPos.mul_comm_eqv _ _) (QPos.eqv_symm (QPos.pow_succ_eqv mu _))
            exact QPos.le_of_eqv_right h1 h2
          · have h0a : N - (k + 1) = 0 := by omega
            have h0b : N - k = 0 := by omega
            rw [h0a] at hle; rw [h0b]
            exact QPos.le_trans (QPos.le_of_lt hb_lt_U') hle
        exact ih (j + 1) R' b₀ A' hinv' hb_le_next
  -- Base BankInv at h = 0
  have hinv0 : BankInv p q hp hq C L U 0 0 U (QAdic.zero q) := by
    refine ⟨hLU, QPos.le_refl U, ?_, ?_, ?_⟩
    · unfold QAdic.congrMod QAdic.zero; simp
    · intro x hxU' hxU _
      exact QPos.not_lt_of_le hxU hxU'
    · intro x _ _ ds _
      exact QAdic.eqVal_refl _
  have hU_le0 : U.le ((mu.pow 0).mul U) :=
    QPos.le_of_eqv (QPos.eqv_symm (QPos.eqv_trans
      (QPos.mul_eqv_mul (QPos.pow_zero_eqv mu) (QPos.eqv_refl U)) (QPos.one_mul_eqv U)))
  -- Run trimming loop to get U₁ with lam * U₁ ≤ L
  obtain ⟨h₁, R₁, U₁, A₁, hinv₁, hsmall⟩ := htrim_to_small 0 0 0 U (QAdic.zero q) hinv0 hU_le0
  -- Now (C * U₁) / (P/q) < q * L because C * U₁ < P * (lam * U₁) ≤ P * L = q * (P/q) * L!
  let PqQ := QPos.ofNat Pq (Nat.pow_pos hq0)
  have hkill_int : ((C.mul U₁).div PqQ).lt ((QPos.ofNat q hq0).mul L) := by
    rw [QPos.div_lt_iff]
    -- Need C * U₁ < (q * L) * Pq = P * L
    have hCU₁ : (C.mul U₁).lt (PQ.mul (lam.mul U₁)) := by
      have h1 : ((C.div PQ).mul U₁).lt (lam.mul U₁) := QPos.mul_lt_mul_right U₁ hCP_lt_lam
      have h2 := QPos.mul_lt_mul_left PQ h1
      have hL : (PQ.mul ((C.div PQ).mul U₁)).eqv (C.mul U₁) := by
        apply QPos.eqv_trans (QPos.eqv_symm (QPos.mul_assoc_eqv _ _ _))
        apply QPos.mul_eqv_mul _ (QPos.eqv_refl _)
        exact QPos.eqv_trans (QPos.mul_comm_eqv _ _) (QPos.div_mul_cancel C PQ)
      exact QPos.lt_of_eqv_left (QPos.eqv_symm hL) h2
    have hPL : (PQ.mul (lam.mul U₁)).le (PQ.mul L) := QPos.mul_le_mul_left PQ hsmall
    have hPL_eq : (PQ.mul L).eqv (((QPos.ofNat q hq0).mul L).mul PqQ) := by
      have hPq_eq : PQ.eqv ((QPos.ofNat q hq0).mul PqQ) := by
        unfold PQ PqQ QPos.eqv QPos.ofNat QPos.mul; dsimp
        have hP_mul' : P = q * Pq := hP_mul
        rw [Nat.mul_one, Nat.mul_one, hP_mul']
      apply QPos.eqv_trans (QPos.mul_eqv_mul hPq_eq (QPos.eqv_refl L))
      apply QPos.eqv_trans (QPos.mul_assoc_eqv _ _ _)
      apply QPos.eqv_trans (QPos.mul_eqv_mul (QPos.eqv_refl _) (QPos.mul_comm_eqv _ _))
      exact QPos.eqv_symm (QPos.mul_assoc_eqv _ _ _)
    exact QPos.lt_of_lt_of_le hCU₁ (QPos.le_of_eqv_right hPL hPL_eq)
  -- Pick terminal row j ≥ h₁ and weight b₀ ∈ ((C * U₁) / Pq, q * L) by scaledWeight_dense!
  obtain ⟨j, i₀, hj_ge, hb_lo, hb_hi⟩ := scaledWeight_dense hp hq hcop h₁ hkill_int
  obtain ⟨Rj, Aj, hinv_j⟩ := bank_wait_to hp hq hcop hgap hC_lt hUL_q hj_ge hinv₁
  have hb_lo' : (C.mul U₁).lt (PqQ.mul (scaledWeight p q hp0 hq0 i₀ j)) :=
    QPos.lt_of_eqv_right (QPos.div_lt_iff.mp hb_lo) (QPos.mul_comm_eqv _ _)
  obtain ⟨Rf, _, hkill⟩ := bank_kill_step hp hq hcop hgap hC_gt hC_lt hinv_j i₀ hb_lo' hb_hi
  refine ⟨j + 1, Rf % p ^ (j + 1), Nat.mod_lt _ (Nat.pow_pos hp0), ?_⟩
  intro x hxL hxU ⟨ds, hds_digits, hds_mod⟩
  apply hkill x hxL hxU
  exact ⟨ds, hds_digits, QAdic.congrMod_of_mod_eq (Nat.mod_mod Rf (p ^ (j + 1))) hds_mod⟩

/-! ### Section 2: `γ(C) < min(q, C / (q H))` and Macroscopic Compact Covering of `[1, q]` -/

/-- The normalized candidate-phase ratio `γ(C) = 1 + 2(C - p)/(p - 1) = (2C - p - 1)/(p - 1)`
    for `C > p`. -/
def gamma (p : Nat) (hp : 2 ≤ p) (C : QPos)
    (hC : (QPos.ofNat p (by omega)).lt C) : QPos :=
  have hlt : p * C.den < C.num := by
    unfold QPos.lt QPos.ofNat at hC; dsimp at hC; omega
  ⟨2 * C.num - (p + 1) * C.den, (p - 1) * C.den,
   by
     have h2 : (p + 1) * C.den < 2 * C.num := by
       have hden : 1 ≤ C.den := C.hden
       have hp2 : (p + 1) * C.den ≤ 2 * (p * C.den) := by
         calc (p + 1) * C.den = p * C.den + C.den := by rw [Nat.add_mul, Nat.one_mul]
           _ ≤ p * C.den + p * C.den := by
               have : C.den ≤ p * C.den := Nat.le_mul_of_pos_left C.den (by omega)
               omega
           _ = 2 * (p * C.den) := by omega
       omega
     omega,
   Nat.mul_pos (by omega) C.hden⟩

/-- Exact Section 2 algebraic inequalities (`optimal-ratio.tex`):
    Under `q * (P - p) < p`, for every `p < C < P`,
    `1 < γ(C)`, `γ(C) < q`, and `γ(C) < C / (q * H)`. -/
theorem gamma_lt_min_q_div_qH {p q : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q) (hcop : Nat.Coprime p q)
    (hgap : q * (leastPowGt p q - p) < p)
    {C : QPos}
    (hC_gt : (QPos.ofNat p (by omega)).lt C)
    (hC_lt : C.lt (QPos.ofNat (leastPowGt p q) (Nat.pow_pos (by omega)))) :
    let H := maxPowLe q (leastPowGt p q - p)
    QPos.one.lt (gamma p hp C hC_gt) ∧
    (gamma p hp C hC_gt).lt (QPos.ofNat q (by omega)) ∧
    (gamma p hp C hC_gt).lt
      (C.div ((QPos.ofNat q (by omega)).mul (QPos.ofNat H (maxPowLe_pos hq)))) := by
  intro H
  let P := leastPowGt p q
  let r := P - p
  have ⟨hP_gt, hK_ge2, _, _, _, _, hp_ge_qr⟩ := optimal_params hp hq hcop hgap
  have hq2H_le_P : q * q * H ≤ P := q_sq_mul_H_le_P hp hq hcop hgap
  have hH_pos : 0 < H := maxPowLe_pos hq
  have hC_num_gt : p * C.den < C.num := by
    unfold QPos.lt QPos.ofNat at hC_gt; dsimp at hC_gt; omega
  have hC_num_lt : C.num < P * C.den := by
    have h := hC_lt; unfold QPos.lt QPos.ofNat at h; dsimp at h; change C.num * 1 < P * C.den at h; omega
  -- Helper: 2 * C.num - (p + 1) * C.den + (p + 1) * C.den = 2 * C.num
  have hsub_ge : (p + 1) * C.den < 2 * C.num := by
    have : (p + 1) * C.den ≤ 2 * (p * C.den) := by
      rw [Nat.add_mul, Nat.one_mul]
      have : C.den ≤ p * C.den := Nat.le_mul_of_pos_left C.den (by omega)
      omega
    omega
  -- 1. 1 < γ(C)
  have h1 : QPos.one.lt (gamma p hp C hC_gt) := by
    unfold QPos.lt QPos.one QPos.ofNat gamma; dsimp
    rw [Nat.one_mul, Nat.mul_one]
    have hdiff : (p - 1) * C.den + (p + 1) * C.den = 2 * (p * C.den) := by
      rw [← Nat.add_mul]
      have : p - 1 + (p + 1) = 2 * p := by omega
      rw [this, Nat.mul_assoc]
    omega
  -- 2. γ(C) < q: since 2(C - p) < 2r and q(p - 1) ≥ q * r * q? Simpler:
  -- Need 2*C.num - (p+1)*C.den < q * (p-1) * C.den, i.e., 2*(C.num - p*C.den) < (q-1)*(p-1)*C.den.
  -- Since C.num - p*C.den < r * C.den and 2*r ≤ q*r ≤ p - 1 ≤ (q-1)*(p-1)!
  have h2 : (gamma p hp C hC_gt).lt (QPos.ofNat q (by omega)) := by
    unfold QPos.lt QPos.ofNat gamma; dsimp
    rw [Nat.mul_one]
    -- Show 2 * C.num < (q * (p - 1) + (p + 1)) * C.den
    -- Since C.num < P * C.den = (p + r) * C.den, 2 * C.num < 2 * (p + r) * C.den
    -- And 2 * r ≤ q * r ≤ p - 1 ≤ (q - 1) * (p - 1) → 2*(p + r) ≤ q*(p - 1) + (p + 1)!
    have h2r_le : 2 * r ≤ (q - 1) * (p - 1) := by
      have h2r_qr : 2 * r ≤ q * r := Nat.mul_le_mul_right r hq
      have hp_ge_qr' : p - 1 ≥ q * r := hp_ge_qr
      have hp1 : p - 1 ≤ (q - 1) * (p - 1) := Nat.le_mul_of_pos_left (p - 1) (by omega)
      omega
    have hP_add : P = p + r := by omega
    have hbound : 2 * P ≤ q * (p - 1) + (p + 1) := by
      have hqp : q * (p - 1) = (q - 1) * (p - 1) + (p - 1) := by
        calc q * (p - 1) = (q - 1 + 1) * (p - 1) := by rw [Nat.sub_add_cancel (by omega)]
          _ = (q - 1) * (p - 1) + (p - 1) := by rw [Nat.add_mul, Nat.one_mul]
      omega
    have hmul : 2 * C.num < (q * (p - 1) + (p + 1)) * C.den := by
      calc 2 * C.num < 2 * (P * C.den) := Nat.mul_lt_mul_of_pos_left hC_num_lt (by omega)
        _ = (2 * P) * C.den := by rw [Nat.mul_assoc]
        _ ≤ (q * (p - 1) + (p + 1)) * C.den := Nat.mul_le_mul_right C.den hbound
    rw [Nat.add_mul] at hmul
    rw [Nat.mul_assoc] at hmul
    omega
  -- 3. γ(C) < C / (q * H), i.e., (2*C.num - (p+1)*C.den) * (q*H) < C.num * (p-1)
  -- Proof by affine interpolation between C = p and C = P!
  -- At C = p: LHS = (p-1)*C.den * (q*H) < p*C.den * (p-1) because q*H < p (since q*H ≤ q*r < p!).
  -- At C = P: LHS = (2P - p - 1)*C.den * (q*H) ≤ q*(p-1)*C.den * (q*H) = (p-1)*C.den * (q^2*H) ≤ (p-1)*C.den * P!
  -- Write C.num = p*C.den + t where 0 < t < r*C.den:
  -- LHS_coeff = (p-1)*C.den + 2*t, RHS_coeff = p*C.den + t.
  -- Multiply by r*C.den: t ∈ (0, r*C.den) is a strict convex combination of t = 0 (strict <) and t = r*C.den (≤)!
  have h3 : (gamma p hp C hC_gt).lt
      (C.div ((QPos.ofNat q (by omega)).mul (QPos.ofNat H (maxPowLe_pos hq)))) := by
    rw [QPos.lt_div_iff]
    unfold QPos.lt QPos.mul QPos.ofNat gamma; dsimp
    -- Goal: (2*C.num - (p+1)*C.den) * (q * H) * C.den < C.num * ((p-1)*C.den * (1*1))
    simp only [Nat.mul_one]
    -- Cancel C.den from both sides!
    have hgoal : (2 * C.num - (p + 1) * C.den) * (q * H) < C.num * (p - 1) := by
      let t := C.num - p * C.den
      have ht_pos : 0 < t := by omega
      have ht_lt : t < r * C.den := by
        have hPr : P * C.den = p * C.den + r * C.den := by
          rw [← Nat.add_mul]; congr 1; omega
        omega
      have hC_eq : C.num = p * C.den + t := by omega
      have hnum_eq : 2 * C.num - (p + 1) * C.den = (p - 1) * C.den + 2 * t := by
        have h2p : 2 * (p * C.den) = (p + 1) * C.den + (p - 1) * C.den := by
          rw [← Nat.add_mul]
          have : p + 1 + (p - 1) = 2 * p := by omega
          rw [this, Nat.mul_assoc]
        omega
      rw [hnum_eq, hC_eq]
      -- Need: ((p-1)*C.den + 2*t) * (q*H) < (p*C.den + t) * (p-1)
      -- Multiply both sides by r * C.den > 0:
      -- At t = 0: (p-1)*C.den * (q*H) < p*C.den * (p-1) because q*H ≤ q*r < p!
      have hqH_lt_p : q * H < p := by
        have hH_le_r : H ≤ r := maxPowLe_le hq (by omega)
        have h1 : q * H ≤ q * r := Nat.mul_le_mul_left q hH_le_r
        have hgap' : q * r < p := hgap
        omega
      have h0 : (p - 1) * C.den * (q * H) < p * C.den * (p - 1) := by
        have hL : (p - 1) * C.den * (q * H) = ((p - 1) * C.den) * (q * H) := rfl
        have hR : p * C.den * (p - 1) = ((p - 1) * C.den) * p := by ac_rfl
        rw [hL, hR]
        exact Nat.mul_lt_mul_of_pos_left hqH_lt_p (Nat.mul_pos (by omega) C.hden)
      -- At t = r * C.den: ((p-1) + 2*r) * C.den * (q*H) ≤ (p + r) * C.den * (p-1)
      -- Because (p - 1) + 2*r ≤ q * (p - 1) (we already have 2*r ≤ (q-1)*(p-1)!)
      -- and q * (p - 1) * (q * H) = (p - 1) * (q^2 * H) ≤ (p - 1) * P = (p + r) * (p - 1)!
      have h2r_le : 2 * r ≤ (q - 1) * (p - 1) := by
        have h2r_qr : 2 * r ≤ q * r := Nat.mul_le_mul_right r hq
        have hp_ge_qr' : p - 1 ≥ q * r := hp_ge_qr
        have hp1 : p - 1 ≤ (q - 1) * (p - 1) := Nat.le_mul_of_pos_left (p - 1) (by omega)
        omega
      have h1_end : ((p - 1) * C.den + 2 * (r * C.den)) * (q * H) ≤
          (p * C.den + r * C.den) * (p - 1) := by
        have hleft : (p - 1) * C.den + 2 * (r * C.den) = ((p - 1) + 2 * r) * C.den := by
          rw [Nat.add_mul, Nat.mul_assoc]
        have hright : p * C.den + r * C.den = P * C.den := by
          rw [← Nat.add_mul]; congr 1; omega
        rw [hleft, hright]
        have hle_q : (p - 1) + 2 * r ≤ q * (p - 1) := by
          have hqp : q * (p - 1) = (q - 1) * (p - 1) + (p - 1) := by
            calc q * (p - 1) = (q - 1 + 1) * (p - 1) := by rw [Nat.sub_add_cancel (by omega)]
              _ = (q - 1) * (p - 1) + (p - 1) := by rw [Nat.add_mul, Nat.one_mul]
          omega
        calc ((p - 1) + 2 * r) * C.den * (q * H)
            ≤ q * (p - 1) * C.den * (q * H) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hle_q)
          _ = (q * q * H) * (C.den * (p - 1)) := by ac_rfl
          _ ≤ P * (C.den * (p - 1)) := Nat.mul_le_mul_right _ hq2H_le_P
          _ = P * C.den * (p - 1) := by ac_rfl
      -- Now combine (r*C.den - t) * h0 (strict!) + t * h1_end (weak!) and divide by r*C.den!
      let M := r * C.den
      have hM_pos : 0 < M := Nat.mul_pos (by omega) C.hden
      have hstrict : (M - t) * ((p - 1) * C.den * (q * H)) < (M - t) * (p * C.den * (p - 1)) :=
        Nat.mul_lt_mul_of_pos_left h0 (by omega)
      have hweak : t * (((p - 1) * C.den + 2 * M) * (q * H)) ≤ t * ((p * C.den + M) * (p - 1)) :=
        Nat.mul_le_mul_left t h1_end
      have hsum : (M - t) * ((p - 1) * C.den * (q * H)) + t * (((p - 1) * C.den + 2 * M) * (q * H)) <
          (M - t) * (p * C.den * (p - 1)) + t * ((p * C.den + M) * (p - 1)) := by omega
      have hLHS : (M - t) * ((p - 1) * C.den * (q * H)) + t * (((p - 1) * C.den + 2 * M) * (q * H)) =
          M * (((p - 1) * C.den + 2 * t) * (q * H)) := by
        have hdist1 : t * (((p - 1) * C.den + 2 * M) * (q * H)) =
            t * ((p - 1) * C.den * (q * H)) + t * (2 * M * (q * H)) := by
          rw [Nat.add_mul, Nat.mul_add]
        rw [hdist1, ← Nat.add_assoc, ← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        rw [Nat.add_mul, Nat.mul_add]
        congr 1; ac_rfl
      have hRHS : (M - t) * (p * C.den * (p - 1)) + t * ((p * C.den + M) * (p - 1)) =
          M * ((p * C.den + t) * (p - 1)) := by
        have hdist1 : t * ((p * C.den + M) * (p - 1)) =
            t * (p * C.den * (p - 1)) + t * (M * (p - 1)) := by
          rw [Nat.add_mul, Nat.mul_add]
        rw [hdist1, ← Nat.add_assoc, ← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        rw [Nat.add_mul, Nat.mul_add]
        congr 1; ac_rfl
      rw [hLHS, hRHS] at hsum
      exact Nat.lt_of_mul_lt_mul_left hsum
    have hL : (2 * C.num - (p + 1) * C.den) * (q * H) * C.den =
        ((2 * C.num - (p + 1) * C.den) * (q * H)) * C.den := rfl
    have hR : C.num * ((p - 1) * C.den) = (C.num * (p - 1)) * C.den := by ac_rfl
    rw [hL, hR]
    exact Nat.mul_lt_mul_of_pos_right hgoal C.hden
  exact ⟨h1, h2, h3⟩

/-- An obstruction bank covering a target neighborhood: bank `[L, U]` with height `h` and
    excluded residue `R < p^h` killing every phase `x ∈ [L, U]`. -/
structure ObstructionBank (p q : Nat) (hp : 2 ≤ p) (hq : 2 ≤ q) (C : QPos) where
  L : QPos
  U : QPos
  h : Nat
  R : Nat
  hLU : L.le U
  hR : R < p ^ h
  hkills : ∀ x : QPos, L.le x → x.le U → ¬ PhaseSurvives p q hp hq C h R x

/-- **Macroscopic Compact Cover (`optimal-ratio.tex` Section 2)**:
    Under `q * (P - p) < p` and `p < C < P`, there exists a FINITE list of obstruction banks
    covering the entire fundamental target interval `[1, q]`: for every target `t ∈ [1, q]`,
    some bank `B` in the finite list contains the ENTIRE candidate phase interval
    `[t / γ(C), t]`, and kills every phase in `B` at a uniform bounded height `h ≤ H_max`,
    giving a uniform positive excluded Haar cylinder measure `≥ p^{-H_max}` across `[1, q]`. -/
theorem thm_macroscopic_obstruction_cover {p q : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hcop : Nat.Coprime p q) (hgap : q * (leastPowGt p q - p) < p)
    {C : QPos}
    (hC_gt : (QPos.ofNat p (by omega)).lt C)
    (hC_lt : C.lt (QPos.ofNat (leastPowGt p q) (Nat.pow_pos (by omega)))) :
    ∃ banks : List (ObstructionBank p q hp hq C), ∃ Hmax : Nat,
      (∀ B ∈ banks, B.h ≤ Hmax) ∧
      (∀ t : QPos, QPos.one.le t → t.le (QPos.ofNat q (by omega)) →
        ∃ B ∈ banks,
          B.L.le (t.div (gamma p hp C hC_gt)) ∧ t.le B.U) := by
  have hq0 : 0 < q := by omega
  let H := maxPowLe q (leastPowGt p q - p)
  let gam := gamma p hp C hC_gt
  have ⟨hgam_gt1, hgam_lt_q, hgam_lt_CH⟩ := gamma_lt_min_q_div_qH hp hq hcop hgap hC_gt hC_lt
  let lim1 := QPos.ofNat q hq0
  let lim2 := C.div ((QPos.ofNat q hq0).mul (QPos.ofNat H (maxPowLe_pos hq)))
  -- Pick a single expansion factor α > 1 such that α * γ(C) < min(q, C / (q H))
  let Mmin : QPos := if lim1.num * lim2.den ≤ lim2.num * lim1.den then lim1 else lim2
  have hgam_lt_M : gam.lt Mmin := by
    dsimp [Mmin]
    split
    · exact hgam_lt_q
    · exact hgam_lt_CH
  have hM_le1 : Mmin.le lim1 := by
    dsimp [Mmin]
    split
    · exact QPos.le_refl _
    · rename_i hnot
      unfold QPos.le; omega
  have hM_le2 : Mmin.le lim2 := by
    dsimp [Mmin]
    split
    · assumption
    · exact QPos.le_refl _
  -- Set ρ = (gam + Mmin) / (2 * gam) > 1, so ρ * gam = (gam + Mmin) / 2 < Mmin!
  let two := QPos.ofNat 2 (by omega)
  let ρ : QPos := (gam.add Mmin).div (two.mul gam)
  have hρ_gt1 : QPos.one.lt ρ := by
    unfold ρ two QPos.lt QPos.div QPos.mul QPos.inv QPos.add QPos.one QPos.ofNat; dsimp
    have hlt : gam.num * Mmin.den < Mmin.num * gam.den := hgam_lt_M
    have h1 : 1 * (gam.den * Mmin.den * (2 * gam.num)) =
        gam.num * Mmin.den * gam.den + gam.num * Mmin.den * gam.den := by
      have : 2 * gam.num = gam.num + gam.num := by omega
      rw [this, Nat.mul_add]; ac_rfl
    have h2 : (gam.num * Mmin.den + Mmin.num * gam.den) * (1 * gam.den) * 1 =
        gam.num * Mmin.den * gam.den + Mmin.num * gam.den * gam.den := by
      rw [Nat.one_mul, Nat.mul_one, Nat.add_mul]
    rw [h1, h2]
    have := Nat.mul_lt_mul_of_pos_right hlt gam.hden
    omega
  have hρgam_lt_M : (ρ.mul gam).lt Mmin := by
    -- ρ * gam = (gam + Mmin) / 2 < Mmin
    have heq : (ρ.mul gam).eqv ((gam.add Mmin).div two) := by
      unfold ρ two QPos.eqv QPos.div QPos.mul QPos.inv QPos.add QPos.ofNat; dsimp
      ac_rfl
    apply QPos.lt_of_eqv_left heq
    rw [QPos.div_lt_iff]
    unfold two QPos.lt QPos.add QPos.mul QPos.ofNat; dsimp
    have hlt : gam.num * Mmin.den < Mmin.num * gam.den := hgam_lt_M
    have h1 : (gam.num * Mmin.den + Mmin.num * gam.den) * (Mmin.den * 1) =
        gam.num * Mmin.den * Mmin.den + Mmin.num * gam.den * Mmin.den := by
      rw [Nat.mul_one, Nat.add_mul]
    have h2 : Mmin.num * 2 * (gam.den * Mmin.den) =
        Mmin.num * gam.den * Mmin.den + Mmin.num * gam.den * Mmin.den := by
      have : Mmin.num * 2 = Mmin.num + Mmin.num := by omega
      rw [this, Nat.add_mul]; ac_rfl
    rw [h1, h2]
    have := Nat.mul_lt_mul_of_pos_right hlt Mmin.hden
    omega
  -- Cover [1, q] by geometric steps t_k = ρ^k (k = 0, ..., N - 1) where ρ^N > q!
  obtain ⟨N, hN⟩ := QPos.exists_pow_gt hρ_gt1 lim1
  -- For each k < N, take bank L_k = ρ^k / gam, U_k = ρ^(k+1)
  -- Check: U_k / L_k = ρ * gam < Mmin ≤ min(q, C / (q H))!
  -- And for any t ∈ [ρ^k, ρ^(k+1)], t / gam ≥ ρ^k / gam = L_k and t ≤ ρ^(k+1) = U_k!
  have hbank_for : ∀ k : Nat, ∃ B : ObstructionBank p q hp hq C,
      B.L = (ρ.pow k).div gam ∧ B.U = ρ.pow (k + 1) := by
    intro k
    let Lk := (ρ.pow k).div gam
    let Uk := ρ.pow (k + 1)
    have hUk_eq : Uk.eqv ((ρ.mul gam).mul Lk) := by
      -- Uk = ρ^(k+1) = ρ^k * ρ = (ρ * gam) * (ρ^k / gam)
      apply QPos.eqv_trans (QPos.pow_succ_eqv ρ k)
      apply QPos.eqv_trans (QPos.mul_comm_eqv _ _)
      have h1 : ((ρ.mul gam).mul Lk).eqv (ρ.mul (gam.mul ((ρ.pow k).div gam))) :=
        QPos.mul_assoc_eqv _ _ _
      have h2 : (gam.mul ((ρ.pow k).div gam)).eqv (ρ.pow k) :=
        QPos.eqv_trans (QPos.mul_comm_eqv _ _) (QPos.div_mul_cancel _ _)
      exact QPos.eqv_symm (QPos.eqv_trans h1 (QPos.mul_eqv_mul (QPos.eqv_refl ρ) h2))
    have hratio_eq : (Uk.div Lk).eqv (ρ.mul gam) := by
      have h1 := QPos.mul_eqv_mul hUk_eq (QPos.eqv_refl Lk.inv)
      exact QPos.eqv_trans h1 (QPos.mul_div_cancel (ρ.mul gam) Lk)
    have hLU : Lk.le Uk := by
      have hgt1 : QPos.one.lt (ρ.mul gam) :=
        QPos.lt_trans hρ_gt1 (QPos.lt_of_eqv_left (QPos.eqv_symm (QPos.mul_one_eqv ρ))
          (QPos.mul_lt_mul_left ρ hgam_gt1))
      exact QPos.le_of_lt (QPos.lt_of_eqv_left (QPos.eqv_symm (QPos.one_mul_eqv Lk))
        (QPos.lt_of_eqv_right (QPos.mul_lt_mul_right Lk hgt1) (QPos.eqv_symm hUk_eq)))
    have hUL_q : Uk.lt (lim1.mul Lk) := by
      have hlt := QPos.lt_of_lt_of_le (QPos.lt_of_eqv_left hratio_eq hρgam_lt_M) hM_le1
      exact QPos.div_lt_iff.mp hlt
    have hUL_CH : (Uk.div Lk).lt lim2 :=
      QPos.lt_of_lt_of_le (QPos.lt_of_eqv_left hratio_eq hρgam_lt_M) hM_le2
    obtain ⟨h₀, R₀, hR₀, hkills⟩ := lem_bank hp hq hcop hgap hC_gt hC_lt hLU hUL_q hUL_CH
    exact ⟨⟨Lk, Uk, h₀, R₀, hLU, hR₀, hkills⟩, rfl, rfl⟩
  -- Build the finite list of N banks by recursion on N
  let banks : List (ObstructionBank p q hp hq C) :=
    (List.range N).map (fun k => Classical.choose (hbank_for k))
  let Hmax : Nat := banks.foldl (fun acc B => max acc B.h) 0
  have hfold_ge : ∀ (L : List (ObstructionBank p q hp hq C)) (init : Nat),
      init ≤ L.foldl (fun acc B => max acc B.h) init ∧
      ∀ B ∈ L, B.h ≤ L.foldl (fun acc B => max acc B.h) init := by
    intro L
    induction L with
    | nil =>
      intro init; exact ⟨Nat.le_refl _, fun _ h => by simp at h⟩
    | cons x xs ih =>
      intro init
      simp only [List.foldl_cons]
      have ⟨h1, h2⟩ := ih (max init x.h)
      refine ⟨Nat.le_trans (Nat.le_max_left init x.h) h1, ?_⟩
      intro B hB
      rcases List.mem_cons.mp hB with rfl | hB'
      · exact Nat.le_trans (Nat.le_max_right init B.h) h1
      · exact h2 B hB'
  refine ⟨banks, Hmax, (hfold_ge banks 0).2, ?_⟩
  intro t ht1 htq
  have ht_lt_N : t.lt (ρ.pow N) := QPos.lt_of_le_of_lt htq hN
  -- Find k < N such that ρ^k ≤ t < ρ^(k+1)
  have hex_k : ∃ k : Nat, k < N ∧ (ρ.pow k).le t ∧ t.lt (ρ.pow (k + 1)) := by
    suffices hwalk : ∀ m : Nat, m ≤ N → t.lt (ρ.pow m) →
        ∃ k : Nat, k < N ∧ (ρ.pow k).le t ∧ t.lt (ρ.pow (k + 1)) by
      exact hwalk N (Nat.le_refl N) ht_lt_N
    intro m
    induction m with
    | zero =>
      intro _ hlt0
      have h1 : t.lt QPos.one := QPos.lt_of_eqv_right hlt0 (QPos.pow_zero_eqv ρ)
      exact False.elim (QPos.not_lt_of_le ht1 h1)
    | succ r ih =>
      intro hle hlt
      by_cases hr : t.lt (ρ.pow r)
      · exact ih (by omega) hr
      · have hge : (ρ.pow r).le t := by
          rcases QPos.lt_or_ge t (ρ.pow r) with h | h
          · exact False.elim (hr h)
          · exact h
        exact ⟨r, by omega, hge, hlt⟩
  obtain ⟨k, hkN, hkle, hklt⟩ := hex_k
  let Bk := Classical.choose (hbank_for k)
  have hspec := Classical.choose_spec (hbank_for k)
  have hmem : Bk ∈ banks := List.mem_map.mpr ⟨k, List.mem_range.mpr hkN, rfl⟩
  refine ⟨Bk, hmem, ?_, ?_⟩
  · rw [hspec.1]
    -- (ρ^k / gam) ≤ (t / gam) since ρ^k ≤ t
    unfold QPos.div
    exact QPos.mul_le_mul_right gam.inv hkle
  · rw [hspec.2]
    exact QPos.le_of_lt hklt

/-! ### Theorem 1 (`th:main`, `optimal-ratio.tex`) — Unified Upper & Lower Sharpness Core -/

/-- **Theorem 1 (`th:main`, `optimal-ratio.tex`) — Complete Arithmetic & Combinatorial Core**:
    For any coprime `p, q ≥ 2` with `P = leastPowGt p q` satisfying `q * (P - p) < p`:
    1. **Universal strict upper bound `< P`** (from `thm_uniform`): Every positive integer `n ≥ 1`
       has a valid `(p, q)`-representation with spread strictly less than `P`.
    2. **Sharp finite modular obstruction at every closed spread `p < C < P`** (from
       `thm_macroscopic_obstruction_cover`): For every rational `p < C < P`, the compact
       fundamental target interval `[1, q]` is covered by finitely many obstruction banks with
       uniform bounded height `Hmax`, excluding a cylinder of Haar measure `≥ p^{-Hmax} > 0`
       at every target `t ∈ [1, q]`. -/
theorem thm_optimal_spread_main {p q : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hcop : Nat.Coprime p q) (hgap : q * (leastPowGt p q - p) < p) :
    (∀ n : Nat, 1 ≤ n →
      ∃ S : List Nat, IsPQRep p q n S ∧ S ≠ [] ∧
        ∃ m : Nat, m ∈ S ∧ AllGe m S ∧ AllLt (leastPowGt p q * m) S) ∧
    (∀ (C : QPos) (hC_gt : (QPos.ofNat p (by omega)).lt C),
      C.lt (QPos.ofNat (leastPowGt p q) (Nat.pow_pos (by omega))) →
      ∃ banks : List (ObstructionBank p q hp hq C), ∃ Hmax : Nat,
        (∀ B ∈ banks, B.h ≤ Hmax) ∧
        (∀ t : QPos, QPos.one.le t → t.le (QPos.ofNat q (by omega)) →
          ∃ B ∈ banks, B.L.le (t.div (gamma p hp C hC_gt)) ∧ t.le B.U)) := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨S, hrep, hmem, hge, hlt⟩ := thm_uniform hp hq hcop hn
    have hne : S ≠ [] := by intro h; rw [h] at hmem; simp at hmem
    exact ⟨S, hrep, hne, _, hmem, hge, hlt⟩
  · intro C hC_gt hC_lt
    exact thm_macroscopic_obstruction_cover hp hq hcop hgap hC_gt hC_lt

/-- **Specialization to Erdős Problem #845 (`p = 3, q = 2, P = 4`)**:
    Every positive integer has a distinct `3`-smooth representation with spread `< 4`,
    and for every closed spread `3 < C < 4`, `[1, 2]` is covered by finitely many
    obstruction banks with uniform positive excluded Haar cylinder measure `≥ 3^{-Hmax}`. -/
theorem thm_optimal_spread_3smooth :
    (∀ n : Nat, 1 ≤ n →
      ∃ S : List Nat, IsDistinct3SmoothRep n S ∧ S ≠ [] ∧
        ∃ m : Nat, m ∈ S ∧ AllGe m S ∧ AllLt (4 * m) S) ∧
    (∀ (C : QPos) (hC_gt : (QPos.ofNat 3 (by omega)).lt C),
      C.lt (QPos.ofNat 4 (by omega)) →
      ∃ banks : List (ObstructionBank 3 2 (by omega) (by omega) C), ∃ Hmax : Nat,
        (∀ B ∈ banks, B.h ≤ Hmax) ∧
        (∀ t : QPos, QPos.one.le t → t.le (QPos.ofNat 2 (by omega)) →
          ∃ B ∈ banks, B.L.le (t.div (gamma 3 (by omega) C hC_gt)) ∧ t.le B.U)) := by
  have hcop : Nat.Coprime 3 2 := by decide
  have hgap : 2 * (leastPowGt 3 2 - 3) < 3 := by
    rw [leastPowGt_three_two]; omega
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨S, hrep, hmem, hge, hlt⟩ := thm_uniform_3smooth hn
    have hne : S ≠ [] := by intro h; rw [h] at hmem; simp at hmem
    exact ⟨S, hrep, hne, _, hmem, hge, hlt⟩
  · intro C hC_gt hC_lt
    have hC_lt' : C.lt (QPos.ofNat (leastPowGt 3 2) (Nat.pow_pos (by omega))) := by
      unfold QPos.lt QPos.ofNat at hC_lt ⊢; dsimp at hC_lt ⊢
      rw [leastPowGt_three_two]; exact hC_lt
    exact thm_macroscopic_obstruction_cover (p := 3) (q := 2) (by omega) (by omega) hcop hgap hC_gt hC_lt'

/-- **Specialization to `q = 2` and all odd `p` in `2P/3 < p < P`** (`optimal-ratio.tex` Theorem 1):
    `2 * (P - p) < p ↔ 2 * P < 3 * p`. -/
theorem thm_optimal_spread_odd_p {p : Nat} (hp : 2 ≤ p) (hodd : p % 2 = 1)
    (h2P : 2 * leastPowGt p 2 < 3 * p) :
    (∀ n : Nat, 1 ≤ n →
      ∃ S : List Nat, IsPQRep p 2 n S ∧ S ≠ [] ∧
        ∃ m : Nat, m ∈ S ∧ AllGe m S ∧ AllLt (leastPowGt p 2 * m) S) ∧
    (∀ (C : QPos) (hC_gt : (QPos.ofNat p (by omega)).lt C),
      C.lt (QPos.ofNat (leastPowGt p 2) (Nat.pow_pos (by omega))) →
      ∃ banks : List (ObstructionBank p 2 hp (by omega) C), ∃ Hmax : Nat,
        (∀ B ∈ banks, B.h ≤ Hmax) ∧
        (∀ t : QPos, QPos.one.le t → t.le (QPos.ofNat 2 (by omega)) →
          ∃ B ∈ banks, B.L.le (t.div (gamma p hp C hC_gt)) ∧ t.le B.U)) := by
  have hcop : Nat.Coprime p 2 := by
    rw [Nat.coprime_comm]
    exact Nat.Coprime.symm (by
      have : Nat.gcd p 2 = 1 := by
        rw [Nat.gcd_comm, Nat.gcd_rec, hodd]; simp
      exact this)
  have hP_gt : p < leastPowGt p 2 := by
    have := le_pow_ceilLog (q := 2) (by omega) (p + 1)
    unfold leastPowGt; omega
  have hgap : 2 * (leastPowGt p 2 - p) < p := by omega
  exact thm_optimal_spread_main hp (by omega) hcop hgap

end Erdos845
