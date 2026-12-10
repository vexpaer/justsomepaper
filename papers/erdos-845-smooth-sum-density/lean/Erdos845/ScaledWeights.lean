import Erdos845.Basic

/-!
# Scaled `(p, q)`-Weights, Positive Rational Arithmetic, and Density

Provides exact positive rational arithmetic (`QPos`), integer-exponent scaled weights
`q^i * p^j` (`i : Int`, `j : Nat`), the unique row least weight `m_j(x)` satisfying
`x ≤ m_j(x) < q * x`, and a purely elementary (zero-Mathlib, zero-real-analysis)
proof of the density of `{q^i * p^j : i ∈ ℤ, j ≥ J}` in every positive open rational
interval `(a, b)` for coprime `p, q ≥ 2`.
-/

namespace Erdos845

/-- Exact positive rational number `num / den` with `0 < num` and `0 < den`. -/
structure QPos where
  num : Nat
  den : Nat
  hnum : 0 < num
  hden : 0 < den

namespace QPos

/-- Embed a positive natural number into `QPos`. -/
def ofNat (n : Nat) (hn : 0 < n) : QPos := ⟨n, 1, hn, by omega⟩

/-- The rational number `1`. -/
def one : QPos := ofNat 1 (by omega)

/-- Equivalence (equality as rational numbers). -/
def eqv (a b : QPos) : Prop := a.num * b.den = b.num * a.den

/-- Ordering `a ≤ b`. -/
def le (a b : QPos) : Prop := a.num * b.den ≤ b.num * a.den

/-- Strict ordering `a < b`. -/
def lt (a b : QPos) : Prop := a.num * b.den < b.num * a.den

/-- Multiplication. -/
def mul (a b : QPos) : QPos :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.hnum b.hnum, Nat.mul_pos a.hden b.hden⟩

/-- Reciprocal. -/
def inv (a : QPos) : QPos := ⟨a.den, a.num, a.hden, a.hnum⟩

/-- Division. -/
def div (a b : QPos) : QPos := a.mul b.inv

/-- Addition. -/
def add (a b : QPos) : QPos :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den,
   Nat.add_pos_left (Nat.mul_pos a.hnum b.hden) _,
   Nat.mul_pos a.hden b.hden⟩

/-- Natural-number power. -/
def pow (a : QPos) (k : Nat) : QPos :=
  ⟨a.num ^ k, a.den ^ k, Nat.pow_pos a.hnum, Nat.pow_pos a.hden⟩

/-- Integer power `q^i` for `q > 0` and `i : Int`. -/
def powInt (q : Nat) (hq : 0 < q) : Int → QPos
  | Int.ofNat k => ofNat (q ^ k) (Nat.pow_pos hq)
  | Int.negSucc k => ⟨1, q ^ (k + 1), by omega, Nat.pow_pos hq⟩

theorem eqv_refl (a : QPos) : a.eqv a := rfl

theorem eqv_symm {a b : QPos} (h : a.eqv b) : b.eqv a := h.symm

theorem eqv_trans {a b c : QPos} (hab : a.eqv b) (hbc : b.eqv c) : a.eqv c := by
  unfold eqv at *
  have h1 : a.num * c.den * b.den = c.num * a.den * b.den := by
    calc a.num * c.den * b.den
        = (a.num * b.den) * c.den := by rw [Nat.mul_right_comm]
      _ = (b.num * a.den) * c.den := by rw [hab]
      _ = (b.num * c.den) * a.den := by rw [Nat.mul_right_comm]
      _ = (c.num * b.den) * a.den := by rw [hbc]
      _ = c.num * a.den * b.den := by rw [Nat.mul_right_comm]
  exact Nat.eq_of_mul_eq_mul_right b.hden h1

theorem le_refl (a : QPos) : a.le a := Nat.le_refl _

theorem le_of_eqv {a b : QPos} (h : a.eqv b) : a.le b := Nat.le_of_eq h

theorem eqv_of_le_of_le {a b : QPos} (h1 : a.le b) (h2 : b.le a) : a.eqv b :=
  Nat.le_antisymm h1 h2

theorem le_of_lt {a b : QPos} (h : a.lt b) : a.le b := Nat.le_of_lt h

theorem le_trans {a b c : QPos} (hab : a.le b) (hbc : b.le c) : a.le c := by
  unfold le at *
  have h1 : a.num * c.den * b.den ≤ c.num * a.den * b.den := by
    calc a.num * c.den * b.den
        = (a.num * b.den) * c.den := by rw [Nat.mul_right_comm]
      _ ≤ (b.num * a.den) * c.den := Nat.mul_le_mul_right c.den hab
      _ = (b.num * c.den) * a.den := by rw [Nat.mul_right_comm]
      _ ≤ (c.num * b.den) * a.den := Nat.mul_le_mul_right a.den hbc
      _ = c.num * a.den * b.den := by rw [Nat.mul_right_comm]
  exact Nat.le_of_mul_le_mul_right h1 b.hden

theorem lt_trans {a b c : QPos} (hab : a.lt b) (hbc : b.lt c) : a.lt c := by
  unfold lt at *
  have h1 : a.num * c.den * b.den < c.num * a.den * b.den := by
    calc a.num * c.den * b.den
        = (a.num * b.den) * c.den := by rw [Nat.mul_right_comm]
      _ < (b.num * a.den) * c.den := Nat.mul_lt_mul_of_pos_right hab c.hden
      _ = (b.num * c.den) * a.den := by rw [Nat.mul_right_comm]
      _ < (c.num * b.den) * a.den := Nat.mul_lt_mul_of_pos_right hbc a.hden
      _ = c.num * a.den * b.den := by rw [Nat.mul_right_comm]
  exact Nat.lt_of_mul_lt_mul_right h1

theorem lt_of_lt_of_le {a b c : QPos} (hab : a.lt b) (hbc : b.le c) : a.lt c := by
  unfold lt le at *
  have h1 : a.num * c.den * b.den < c.num * a.den * b.den := by
    calc a.num * c.den * b.den
        = (a.num * b.den) * c.den := by rw [Nat.mul_right_comm]
      _ < (b.num * a.den) * c.den := Nat.mul_lt_mul_of_pos_right hab c.hden
      _ = (b.num * c.den) * a.den := by rw [Nat.mul_right_comm]
      _ ≤ (c.num * b.den) * a.den := Nat.mul_le_mul_right a.den hbc
      _ = c.num * a.den * b.den := by rw [Nat.mul_right_comm]
  exact Nat.lt_of_mul_lt_mul_right h1

theorem lt_of_le_of_lt {a b c : QPos} (hab : a.le b) (hbc : b.lt c) : a.lt c := by
  unfold lt le at *
  have h1 : a.num * c.den * b.den < c.num * a.den * b.den := by
    calc a.num * c.den * b.den
        = (a.num * b.den) * c.den := by rw [Nat.mul_right_comm]
      _ ≤ (b.num * a.den) * c.den := Nat.mul_le_mul_right c.den hab
      _ = (b.num * c.den) * a.den := by rw [Nat.mul_right_comm]
      _ < (c.num * b.den) * a.den := Nat.mul_lt_mul_of_pos_right hbc a.hden
      _ = c.num * a.den * b.den := by rw [Nat.mul_right_comm]
  exact Nat.lt_of_mul_lt_mul_right h1

theorem lt_irrefl (a : QPos) : ¬ a.lt a := Nat.lt_irrefl _

theorem not_lt_of_le {a b : QPos} (h : a.le b) : ¬ b.lt a := Nat.not_lt.mpr h

theorem lt_or_ge (a b : QPos) : a.lt b ∨ b.le a := Nat.lt_or_ge _ _

theorem le_or_gt (a b : QPos) : a.le b ∨ b.lt a := (Nat.lt_or_ge _ _).symm

theorem lt_of_eqv_left {a b c : QPos} (hab : a.eqv b) (hbc : b.lt c) : a.lt c :=
  lt_of_le_of_lt (le_of_eqv hab) hbc

theorem lt_of_eqv_right {a b c : QPos} (hab : a.lt b) (hbc : b.eqv c) : a.lt c :=
  lt_of_lt_of_le hab (le_of_eqv hbc)

theorem le_of_eqv_left {a b c : QPos} (hab : a.eqv b) (hbc : b.le c) : a.le c :=
  le_trans (le_of_eqv hab) hbc

theorem le_of_eqv_right {a b c : QPos} (hab : a.le b) (hbc : b.eqv c) : a.le c :=
  le_trans hab (le_of_eqv hbc)

theorem mul_comm_eqv (a b : QPos) : (a.mul b).eqv (b.mul a) := by
  unfold eqv mul; dsimp
  rw [Nat.mul_comm a.num b.num, Nat.mul_comm a.den b.den]

theorem mul_assoc_eqv (a b c : QPos) : ((a.mul b).mul c).eqv (a.mul (b.mul c)) := by
  unfold eqv mul; dsimp; ac_rfl

theorem one_mul_eqv (a : QPos) : (one.mul a).eqv a := by
  unfold eqv mul one ofNat; dsimp; simp

theorem mul_one_eqv (a : QPos) : (a.mul one).eqv a := by
  unfold eqv mul one ofNat; dsimp; simp

theorem mul_eqv_mul {a₁ a₂ b₁ b₂ : QPos} (ha : a₁.eqv a₂) (hb : b₁.eqv b₂) :
    (a₁.mul b₁).eqv (a₂.mul b₂) := by
  unfold eqv mul at *; dsimp
  calc a₁.num * b₁.num * (a₂.den * b₂.den)
      = (a₁.num * a₂.den) * (b₁.num * b₂.den) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm b₁.num a₂.den, ← Nat.mul_assoc]
    _ = (a₂.num * a₁.den) * (b₂.num * b₁.den) := by rw [ha, hb]
    _ = a₂.num * b₂.num * (a₁.den * b₁.den) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm a₁.den b₂.num, ← Nat.mul_assoc]

theorem mul_lt_mul_left (c : QPos) {a b : QPos} (h : a.lt b) : (c.mul a).lt (c.mul b) := by
  unfold lt mul at *; dsimp
  have h1 : c.num * a.num * (c.den * b.den) = (c.num * c.den) * (a.num * b.den) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm a.num c.den, ← Nat.mul_assoc]
  have h2 : c.num * b.num * (c.den * a.den) = (c.num * c.den) * (b.num * a.den) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm b.num c.den, ← Nat.mul_assoc]
  rw [h1, h2]
  exact Nat.mul_lt_mul_of_pos_left h (Nat.mul_pos c.hnum c.hden)

theorem mul_lt_mul_right (c : QPos) {a b : QPos} (h : a.lt b) : (a.mul c).lt (b.mul c) := by
  exact lt_of_eqv_left (mul_comm_eqv a c) (lt_of_eqv_right (mul_lt_mul_left c h) (mul_comm_eqv c b))

theorem mul_le_mul_left (c : QPos) {a b : QPos} (h : a.le b) : (c.mul a).le (c.mul b) := by
  unfold le mul at *; dsimp
  have h1 : c.num * a.num * (c.den * b.den) = (c.num * c.den) * (a.num * b.den) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm a.num c.den, ← Nat.mul_assoc]
  have h2 : c.num * b.num * (c.den * a.den) = (c.num * c.den) * (b.num * a.den) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm b.num c.den, ← Nat.mul_assoc]
  rw [h1, h2]
  exact Nat.mul_le_mul_left (c.num * c.den) h

theorem mul_le_mul_right (c : QPos) {a b : QPos} (h : a.le b) : (a.mul c).le (b.mul c) :=
  le_of_eqv_left (mul_comm_eqv a c) (le_of_eqv_right (mul_le_mul_left c h) (mul_comm_eqv c b))

theorem lt_of_mul_lt_mul_left (c : QPos) {a b : QPos} (h : (c.mul a).lt (c.mul b)) : a.lt b := by
  unfold lt mul at *; dsimp at h
  have h1 : c.num * a.num * (c.den * b.den) = (c.num * c.den) * (a.num * b.den) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm a.num c.den, ← Nat.mul_assoc]
  have h2 : c.num * b.num * (c.den * a.den) = (c.num * c.den) * (b.num * a.den) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm b.num c.den, ← Nat.mul_assoc]
  rw [h1, h2] at h
  exact Nat.lt_of_mul_lt_mul_left h

theorem le_of_mul_le_mul_left (c : QPos) {a b : QPos} (h : (c.mul a).le (c.mul b)) : a.le b := by
  unfold le mul at *; dsimp at h
  have h1 : c.num * a.num * (c.den * b.den) = (c.num * c.den) * (a.num * b.den) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm a.num c.den, ← Nat.mul_assoc]
  have h2 : c.num * b.num * (c.den * a.den) = (c.num * c.den) * (b.num * a.den) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm b.num c.den, ← Nat.mul_assoc]
  rw [h1, h2] at h
  exact Nat.le_of_mul_le_mul_left h (Nat.mul_pos c.hnum c.hden)

theorem div_lt_iff {a b c : QPos} : (a.div b).lt c ↔ a.lt (c.mul b) := by
  unfold lt div mul inv; dsimp
  have hL : a.num * (c.den * b.den) = a.num * b.den * c.den := by ac_rfl
  have hR : c.num * b.num * a.den = c.num * (a.den * b.num) := by ac_rfl
  rw [hL, hR]

theorem lt_div_iff {a b c : QPos} : a.lt (b.div c) ↔ (a.mul c).lt b := by
  unfold lt div mul inv; dsimp
  have hL : a.num * (b.den * c.num) = a.num * c.num * b.den := by
    rw [Nat.mul_comm b.den c.num, Nat.mul_assoc]
  have hR : b.num * c.den * a.den = b.num * (a.den * c.den) := by
    rw [Nat.mul_assoc, Nat.mul_comm c.den a.den]
  rw [hL, hR]

theorem div_le_iff {a b c : QPos} : (a.div b).le c ↔ a.le (c.mul b) := by
  unfold le div mul inv; dsimp
  have hL : a.num * (c.den * b.den) = a.num * b.den * c.den := by
    rw [Nat.mul_comm c.den b.den, Nat.mul_assoc]
  have hR : c.num * b.num * a.den = c.num * (a.den * b.num) := by
    rw [Nat.mul_assoc, Nat.mul_comm b.num a.den]
  rw [hL, hR]

theorem le_div_iff {a b c : QPos} : a.le (b.div c) ↔ (a.mul c).le b := by
  unfold le div mul inv; dsimp
  have hL : a.num * (b.den * c.num) = a.num * c.num * b.den := by
    rw [Nat.mul_comm b.den c.num, Nat.mul_assoc]
  have hR : b.num * c.den * a.den = b.num * (a.den * c.den) := by
    rw [Nat.mul_assoc, Nat.mul_comm c.den a.den]
  rw [hL, hR]

theorem div_mul_cancel (a b : QPos) : ((a.div b).mul b).eqv a := by
  unfold eqv div mul inv; dsimp; ac_rfl

theorem mul_div_cancel (a b : QPos) : ((a.mul b).div b).eqv a := by
  unfold eqv div mul inv; dsimp; ac_rfl

theorem div_self_eqv_one (a : QPos) : (a.div a).eqv one := by
  unfold eqv div mul inv one ofNat; dsimp
  rw [Nat.mul_one, Nat.one_mul, Nat.mul_comm]

theorem ofNat_mul_eqv (m n : Nat) (hm : 0 < m) (hn : 0 < n) :
    ((ofNat m hm).mul (ofNat n hn)).eqv (ofNat (m * n) (Nat.mul_pos hm hn)) := by
  unfold eqv mul ofNat; simp

theorem ofNat_lt_iff {m n : Nat} (hm : 0 < m) (hn : 0 < n) :
    (ofNat m hm).lt (ofNat n hn) ↔ m < n := by
  unfold lt ofNat; dsimp; simp

theorem ofNat_le_iff {m n : Nat} (hm : 0 < m) (hn : 0 < n) :
    (ofNat m hm).le (ofNat n hn) ↔ m ≤ n := by
  unfold le ofNat; dsimp; simp

theorem pow_zero_eqv (a : QPos) : (a.pow 0).eqv one := by
  unfold eqv pow one ofNat; simp

theorem pow_succ_eqv (a : QPos) (k : Nat) : (a.pow (k + 1)).eqv ((a.pow k).mul a) := by
  unfold eqv pow mul; dsimp
  rw [Nat.pow_succ, Nat.pow_succ]

theorem pow_add_eqv (a : QPos) (m n : Nat) : (a.pow (m + n)).eqv ((a.pow m).mul (a.pow n)) := by
  unfold eqv pow mul; dsimp
  rw [Nat.pow_add, Nat.pow_add]

/-- Bernoulli-style bound: if `1 < a`, then `a^N` exceeds any positive rational `B`. -/
theorem exists_pow_gt {a : QPos} (ha : one.lt a) (B : QPos) : ∃ N : Nat, B.lt (a.pow N) := by
  unfold lt one ofNat at ha; dsimp at ha
  have hgt : a.den < a.num := by omega
  -- By induction on k, a.num^k ≥ a.den^k + k * a.den^(k-1) for k ≥ 1, or simply:
  -- (a.den + 1)^k ≥ a.den^k + k * a.den^(k-1), wait even simpler:
  -- a.num^k * B.den > B.num * a.den^k.
  -- Show ∀ M : Nat, ∃ N : Nat, M * a.den^N < a.num^N.
  suffices h : ∀ M : Nat, ∃ N : Nat, M * a.den ^ N < a.num ^ N by
    obtain ⟨N, hN⟩ := h (B.num + 1)
    refine ⟨N, ?_⟩
    unfold lt pow; dsimp
    have h1 : B.num * a.den ^ N < (B.num + 1) * a.den ^ N :=
      Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos a.hden)
    have h2 : B.num * a.den ^ N < a.num ^ N := Nat.lt_trans h1 hN
    calc B.num * a.den ^ N < a.num ^ N := h2
      _ = a.num ^ N * 1 := (Nat.mul_one _).symm
      _ ≤ a.num ^ N * B.den := Nat.mul_le_mul_left _ B.hden
  -- Prove ∀ M, ∃ N, M * d^N < n^N using (d + 1)^k ≥ d^k + k * d^(k-1) -> no, even simpler:
  -- Prove by induction on k: a.den^k + k * a.den^(k-1) ≤ a.num^k? No, prove:
  -- a.den * (k * a.den^k) ... actually: n^k ≥ d^k + k * d^(k-1) for k ≥ 1.
  -- Wait: for k = M * d + 1: n^k ≥ d^k + (M * d + 1) * d^(k-1) = d^k + M * d^k + d^(k-1) > M * d^k!
  intro M
  have hbern : ∀ k : Nat, a.den ^ (k + 1) + (k + 1) * a.den ^ k ≤ a.num ^ (k + 1) := by
    intro k
    induction k with
    | zero =>
      simp; omega
    | succ m ih =>
      have hge : a.den + 1 ≤ a.num := hgt
      calc a.den ^ (m + 2) + (m + 2) * a.den ^ (m + 1)
          = a.den ^ (m + 1) * a.den + (m + 1 + 1) * a.den ^ (m + 1) := by
              rw [Nat.pow_succ]
        _ = a.den ^ (m + 1) * a.den + ((m + 1) * a.den ^ (m + 1) + a.den ^ (m + 1)) := by
              rw [Nat.add_mul, Nat.one_mul]
        _ = (a.den ^ (m + 1) * a.den + (m + 1) * (a.den ^ m * a.den)) + a.den ^ (m + 1) := by
              rw [Nat.pow_succ a.den m, Nat.add_assoc]
        _ = (a.den ^ (m + 1) + (m + 1) * a.den ^ m) * a.den + a.den ^ (m + 1) := by
              rw [Nat.add_mul (a.den ^ (m + 1)), Nat.mul_assoc]
        _ ≤ a.num ^ (m + 1) * a.den + a.num ^ (m + 1) := by
              have hle1 : (a.den ^ (m + 1) + (m + 1) * a.den ^ m) * a.den ≤ a.num ^ (m + 1) * a.den :=
                Nat.mul_le_mul_right a.den ih
              have hle2 : a.den ^ (m + 1) ≤ a.num ^ (m + 1) :=
                Nat.pow_le_pow_left (by omega) (m + 1)
              omega
        _ = a.num ^ (m + 1) * (a.den + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ ≤ a.num ^ (m + 1) * a.num := Nat.mul_le_mul_left _ hge
        _ = a.num ^ (m + 2) := (Nat.pow_succ _ _).symm
  refine ⟨M * a.den + 1, ?_⟩
  have hb := hbern (M * a.den)
  have hdpos : 0 < a.den ^ (M * a.den) := Nat.pow_pos a.hden
  have h1 : M * a.den ^ (M * a.den + 1) = (M * a.den) * a.den ^ (M * a.den) := by
    rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm (a.den ^ (M * a.den)) a.den, ← Nat.mul_assoc]
  have h2 : (M * a.den) * a.den ^ (M * a.den) < (M * a.den + 1) * a.den ^ (M * a.den) :=
    Nat.mul_lt_mul_of_pos_right (by omega) hdpos
  omega

/-- For `a < 1`, `a^N` eventually drops below any `B`. -/
theorem exists_pow_lt {a : QPos} (ha : a.lt one) (B : QPos) : ∃ N : Nat, (a.pow N).lt B := by
  have hinv : one.lt a.inv := by
    unfold lt one ofNat inv at *; dsimp at *; omega
  obtain ⟨N, hN⟩ := exists_pow_gt hinv B.inv
  refine ⟨N, ?_⟩
  unfold lt pow inv at hN; dsimp at hN
  unfold lt pow; dsimp
  rw [Nat.mul_comm] at hN
  rw [Nat.mul_comm B.num (a.den ^ N)]
  exact hN

/-! ### Integer powers `powInt` -/

theorem powInt_zero (q : Nat) (hq : 0 < q) : (powInt q hq 0).eqv one := by
  unfold eqv powInt one ofNat; simp

theorem powInt_succ (q : Nat) (hq : 0 < q) (i : Int) :
    (powInt q hq (i + 1)).eqv ((ofNat q hq).mul (powInt q hq i)) := by
  cases i with
  | ofNat k =>
    change (ofNat (q ^ (k + 1)) _).eqv ((ofNat q hq).mul (ofNat (q ^ k) _))
    unfold eqv ofNat mul; dsimp
    rw [Nat.pow_succ, Nat.mul_one, Nat.mul_one, Nat.mul_comm]
  | negSucc k =>
    cases k with
    | zero =>
      change (powInt q hq 0).eqv ((ofNat q hq).mul ⟨1, q ^ 1, by omega, Nat.pow_pos hq⟩)
      unfold eqv powInt ofNat mul; dsimp; simp
    | succ m =>
      have hstep : Int.negSucc (m + 1) + 1 = Int.negSucc m := by omega
      rw [hstep]
      unfold eqv powInt ofNat mul; dsimp
      rw [Nat.pow_succ, Nat.mul_one, Nat.one_mul, Nat.one_mul, Nat.mul_comm]

theorem powInt_pred (q : Nat) (hq : 0 < q) (i : Int) :
    ((ofNat q hq).mul (powInt q hq (i - 1))).eqv (powInt q hq i) := by
  have h : (i - 1) + 1 = i := by omega
  have hs := powInt_succ q hq (i - 1)
  rw [h] at hs
  exact eqv_symm hs

theorem powInt_add (q : Nat) (hq : 0 < q) (i j : Int) :
    (powInt q hq (i + j)).eqv ((powInt q hq i).mul (powInt q hq j)) := by
  -- Induction on j : Int
  cases j with
  | ofNat k =>
    induction k with
    | zero =>
      have h0 : i + Int.ofNat 0 = i := Int.add_zero i
      rw [h0]
      exact eqv_trans (eqv_symm (mul_one_eqv _)) (mul_eqv_mul (eqv_refl _) (eqv_symm (powInt_zero q hq)))
    | succ m ih =>
      have h2 : Int.ofNat (m + 1) = Int.ofNat m + 1 := rfl
      have h1 : i + Int.ofNat (m + 1) = (i + Int.ofNat m) + 1 := by
        rw [h2, ← Int.add_assoc]
      rw [h1]
      apply eqv_trans (powInt_succ q hq (i + Int.ofNat m))
      apply eqv_trans (mul_eqv_mul (eqv_refl _) ih)
      apply eqv_trans (eqv_symm (mul_assoc_eqv _ _ _))
      apply eqv_trans (mul_eqv_mul (mul_comm_eqv _ _) (eqv_refl _))
      apply eqv_trans (mul_assoc_eqv _ _ _)
      apply mul_eqv_mul (eqv_refl _)
      rw [h2]
      exact eqv_symm (powInt_succ q hq (Int.ofNat m))
  | negSucc k =>
    induction k with
    | zero =>
      have h1 : (i + Int.negSucc 0) + 1 = i := by omega
      -- multiply both sides by q
      have hL : ((ofNat q hq).mul (powInt q hq (i + Int.negSucc 0))).eqv (powInt q hq i) := by
        have hs := powInt_succ q hq (i + Int.negSucc 0)
        rw [h1] at hs
        exact eqv_symm hs
      have hR : ((ofNat q hq).mul ((powInt q hq i).mul (powInt q hq (Int.negSucc 0)))).eqv
          (powInt q hq i) := by
        apply eqv_trans (eqv_symm (mul_assoc_eqv _ _ _))
        apply eqv_trans (mul_eqv_mul (mul_comm_eqv _ _) (eqv_refl _))
        apply eqv_trans (mul_assoc_eqv _ _ _)
        have hqinv : ((ofNat q hq).mul (powInt q hq (Int.negSucc 0))).eqv one := by
          change ((ofNat q hq).mul ⟨1, q ^ 1, by omega, Nat.pow_pos hq⟩).eqv one
          unfold eqv ofNat mul one; dsimp; simp [ofNat]
        exact eqv_trans (mul_eqv_mul (eqv_refl _) hqinv) (mul_one_eqv _)
      -- cancel ofNat q hq
      have hboth := eqv_trans hL (eqv_symm hR)
      exact eqv_of_le_of_le
        (le_of_mul_le_mul_left (ofNat q hq) (le_of_eqv hboth))
        (le_of_mul_le_mul_left (ofNat q hq) (le_of_eqv (eqv_symm hboth)))
    | succ m ih =>
      have hstep : (i + Int.negSucc (m + 1)) + 1 = i + Int.negSucc m := by omega
      have hstep2 : Int.negSucc (m + 1) + 1 = Int.negSucc m := by omega
      have hL : ((ofNat q hq).mul (powInt q hq (i + Int.negSucc (m + 1)))).eqv
          (powInt q hq (i + Int.negSucc m)) := by
        have hs := powInt_succ q hq (i + Int.negSucc (m + 1))
        rw [hstep] at hs
        exact eqv_symm hs
      have hR : ((ofNat q hq).mul ((powInt q hq i).mul (powInt q hq (Int.negSucc (m + 1))))).eqv
          ((powInt q hq i).mul (powInt q hq (Int.negSucc m))) := by
        apply eqv_trans (eqv_symm (mul_assoc_eqv _ _ _))
        apply eqv_trans (mul_eqv_mul (mul_comm_eqv _ _) (eqv_refl _))
        apply eqv_trans (mul_assoc_eqv _ _ _)
        apply mul_eqv_mul (eqv_refl _)
        have hs := powInt_succ q hq (Int.negSucc (m + 1))
        rw [hstep2] at hs
        exact eqv_symm hs
      have hboth := eqv_trans hL (eqv_trans ih (eqv_symm hR))
      exact eqv_of_le_of_le
        (le_of_mul_le_mul_left (ofNat q hq) (le_of_eqv hboth))
        (le_of_mul_le_mul_left (ofNat q hq) (le_of_eqv (eqv_symm hboth)))

theorem powInt_neg (q : Nat) (hq : 0 < q) (i : Int) :
    (powInt q hq (-i)).eqv (powInt q hq i).inv := by
  have h1 : (powInt q hq (-i + i)).eqv one := by
    have h0 : -i + i = 0 := by omega
    rw [h0]; exact powInt_zero q hq
  have h2 := eqv_trans (eqv_symm (powInt_add q hq (-i) i)) h1
  have h3 : ((powInt q hq (-i)).mul (powInt q hq i)).eqv
      ((powInt q hq i).inv.mul (powInt q hq i)) := by
    apply eqv_trans h2
    unfold eqv one ofNat mul inv; dsimp
    rw [Nat.one_mul, Nat.mul_one, Nat.mul_comm]
  have h4 := eqv_trans (mul_comm_eqv _ _) (eqv_trans h3 (mul_comm_eqv _ _))
  exact eqv_of_le_of_le
    (le_of_mul_le_mul_left (powInt q hq i) (le_of_eqv h4))
    (le_of_mul_le_mul_left (powInt q hq i) (le_of_eqv (eqv_symm h4)))

theorem powInt_sub (q : Nat) (hq : 0 < q) (i j : Int) :
    (powInt q hq (i - j)).eqv ((powInt q hq i).div (powInt q hq j)) := by
  have hsub : i - j = i + (-j) := by omega
  rw [hsub]
  unfold div
  exact eqv_trans (powInt_add q hq i (-j)) (mul_eqv_mul (eqv_refl _) (powInt_neg q hq j))

theorem powInt_lt_succ {q : Nat} (hq : 2 ≤ q) (i : Int) :
    (powInt q (by omega) i).lt (powInt q (by omega) (i + 1)) := by
  have hqpos : 0 < q := by omega
  have h1 : one.lt (ofNat q hqpos) := by unfold lt one ofNat; dsimp; omega
  have h2 := mul_lt_mul_right (powInt q hqpos i) h1
  exact lt_of_eqv_left (eqv_symm (one_mul_eqv _))
    (lt_of_eqv_right h2 (eqv_symm (powInt_succ q hqpos i)))

theorem powInt_strictMono {q : Nat} (hq : 2 ≤ q) {i j : Int} (h : i < j) :
    (powInt q (by omega) i).lt (powInt q (by omega) j) := by
  obtain ⟨k, hk⟩ : ∃ k : Nat, j = i + ((k + 1 : Nat) : Int) := ⟨(j - i - 1).toNat, by omega⟩
  subst hk
  clear h
  induction k with
  | zero => exact powInt_lt_succ hq i
  | succ m ih =>
    have hstep : i + ((m + 1 + 1 : Nat) : Int) = (i + ((m + 1 : Nat) : Int)) + 1 := by omega
    rw [hstep]
    exact lt_trans ih (powInt_lt_succ hq _)

theorem powInt_mono {q : Nat} (hq : 2 ≤ q) {i j : Int} (h : i ≤ j) :
    (powInt q (by omega) i).le (powInt q (by omega) j) := by
  by_cases heq : i = j
  · subst heq; exact le_refl _
  · exact le_of_lt (powInt_strictMono hq (by omega))

theorem powInt_inj {q : Nat} (hq : 2 ≤ q) {i j : Int}
    (h : (powInt q (by omega) i).eqv (powInt q (by omega) j)) : i = j := by
  by_cases hlt : i < j
  · exact False.elim (not_lt_of_le (le_of_eqv (eqv_symm h)) (powInt_strictMono hq hlt))
  · by_cases hgt : j < i
    · exact False.elim (not_lt_of_le (le_of_eqv h) (powInt_strictMono hq hgt))
    · omega

end QPos

/-! ### Scaled weights `q^i * p^j` and unique row least weight `m_j(x)` -/

/-- The scaled weight `q^i * p^j` with `i : Int` and `j : Nat`. -/
def scaledWeight (p q : Nat) (hp : 0 < p) (hq : 0 < q) (i : Int) (j : Nat) : QPos :=
  (QPos.powInt q hq i).mul (QPos.ofNat (p ^ j) (Nat.pow_pos hp))

theorem scaledWeight_succ_i (p q : Nat) (hp : 0 < p) (hq : 0 < q) (i : Int) (j : Nat) :
    (scaledWeight p q hp hq (i + 1) j).eqv
      ((QPos.ofNat q hq).mul (scaledWeight p q hp hq i j)) := by
  unfold scaledWeight
  exact QPos.eqv_trans
    (QPos.mul_eqv_mul (QPos.powInt_succ q hq i) (QPos.eqv_refl _))
    (QPos.mul_assoc_eqv _ _ _)

theorem scaledWeight_mul (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (i₁ i₂ : Int) (j₁ j₂ : Nat) :
    ((scaledWeight p q hp hq i₁ j₁).mul (scaledWeight p q hp hq i₂ j₂)).eqv
      (scaledWeight p q hp hq (i₁ + i₂) (j₁ + j₂)) := by
  unfold scaledWeight
  have hq' := QPos.eqv_symm (QPos.powInt_add q hq i₁ i₂)
  have hp' : ((QPos.ofNat (p ^ j₁) (Nat.pow_pos hp)).mul
      (QPos.ofNat (p ^ j₂) (Nat.pow_pos hp))).eqv
      (QPos.ofNat (p ^ (j₁ + j₂)) (Nat.pow_pos hp)) := by
    unfold QPos.eqv QPos.mul QPos.ofNat; dsimp
    rw [Nat.pow_add]
  -- (a * b) * (c * d) = (a * c) * (b * d)
  have hrearr : ∀ a b c d : QPos, ((a.mul b).mul (c.mul d)).eqv ((a.mul c).mul (b.mul d)) := by
    intro a b c d
    unfold QPos.eqv QPos.mul; dsimp
    have h1 : a.num * b.num * (c.num * d.num) = a.num * c.num * (b.num * d.num) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm b.num c.num, ← Nat.mul_assoc]
    have h2 : a.den * b.den * (c.den * d.den) = a.den * c.den * (b.den * d.den) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm b.den c.den, ← Nat.mul_assoc]
    rw [h1, h2]
  exact QPos.eqv_trans (hrearr _ _ _ _) (QPos.mul_eqv_mul hq' hp')

/-- Coprime bases make `(i, j) ↦ q^i * p^j` injective (modulo `QPos.eqv`). -/
theorem scaledWeight_inj {p q : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q) (hcop : Nat.Coprime p q)
    {i₁ i₂ : Int} {j₁ j₂ : Nat}
    (heq : (scaledWeight p q (by omega) (by omega) i₁ j₁).eqv
           (scaledWeight p q (by omega) (by omega) i₂ j₂)) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  -- Helper: if p^a = q^b with coprime p, q ≥ 2, then a = 0 ∧ b = 0
  have hpow_eq : ∀ a b : Nat, p ^ a = q ^ b → a = 0 ∧ b = 0 := by
    intro a b hab
    by_cases ha : a = 0
    · subst ha
      simp at hab
      by_cases hb : b = 0
      · exact ⟨rfl, hb⟩
      · have hgt : 1 < q ^ b := by
          calc 1 = q ^ 0 := (Nat.pow_zero q).symm
            _ < q ^ b := pow_strictMono hq (by omega)
        omega
    · have hpdvd : p ∣ q ^ b := by
        rw [← hab]
        cases a with
        | zero => omega
        | succ a' => rw [Nat.pow_succ]; exact Nat.dvd_mul_left p _
      have hcop_qb : Nat.Coprime p (q ^ b) := coprime_pow_right hcop b
      have hpdvd1 : p ∣ 1 := Nat.Coprime.dvd_of_dvd_mul_left hcop_qb (by simpa using hpdvd)
      have hple1 : p ≤ 1 := Nat.le_of_dvd (by omega) hpdvd1
      omega
  -- Reduce to j₁ = j₂ first
  have hj : j₁ = j₂ := by
    apply Classical.byContradiction
    intro hne
    -- WLOG j₁ < j₂ or j₂ < j₁
    have hcase : ∀ a₁ a₂ : Int, ∀ b₁ b₂ : Nat, b₁ < b₂ →
        (scaledWeight p q hp0 hq0 a₁ b₁).eqv (scaledWeight p q hp0 hq0 a₂ b₂) → False := by
      intro a₁ a₂ b₁ b₂ hlt h
      -- Multiply by powInt q (-a₂) so we get q^(a₁ - a₂) * p^b₁ = p^b₂, hence q^(a₁ - a₂) = p^(b₂ - b₁)
      have hdiff : (QPos.powInt q hq0 (a₁ - a₂)).eqv
          (QPos.ofNat (p ^ (b₂ - b₁)) (Nat.pow_pos hp0)) := by
        -- From h: powInt q a₁ * p^b₁ = powInt q a₂ * p^b₂
        -- Multiply both sides by powInt q (-a₂)
        have h1 := QPos.mul_eqv_mul (QPos.eqv_refl (QPos.powInt q hq0 (-a₂))) h
        -- LHS = powInt q (a₁ - a₂) * p^b₁, RHS = p^b₂
        have hL : ((QPos.powInt q hq0 (-a₂)).mul (scaledWeight p q hp0 hq0 a₁ b₁)).eqv
            ((QPos.powInt q hq0 (a₁ - a₂)).mul (QPos.ofNat (p ^ b₁) (Nat.pow_pos hp0))) := by
          unfold scaledWeight
          apply QPos.eqv_trans (QPos.eqv_symm (QPos.mul_assoc_eqv _ _ _))
          apply QPos.mul_eqv_mul _ (QPos.eqv_refl _)
          have he : -a₂ + a₁ = a₁ - a₂ := by omega
          rw [← he]
          exact QPos.eqv_symm (QPos.powInt_add q hq0 (-a₂) a₁)
        have hR : ((QPos.powInt q hq0 (-a₂)).mul (scaledWeight p q hp0 hq0 a₂ b₂)).eqv
            (QPos.ofNat (p ^ b₂) (Nat.pow_pos hp0)) := by
          unfold scaledWeight
          apply QPos.eqv_trans (QPos.eqv_symm (QPos.mul_assoc_eqv _ _ _))
          have h0 : ((QPos.powInt q hq0 (-a₂)).mul (QPos.powInt q hq0 a₂)).eqv QPos.one := by
            have he : -a₂ + a₂ = 0 := by omega
            have ha := QPos.powInt_add q hq0 (-a₂) a₂
            rw [he] at ha
            exact QPos.eqv_trans (QPos.eqv_symm ha) (QPos.powInt_zero q hq0)
          exact QPos.eqv_trans (QPos.mul_eqv_mul h0 (QPos.eqv_refl _)) (QPos.one_mul_eqv _)
        have hcomb := QPos.eqv_trans (QPos.eqv_symm hL) (QPos.eqv_trans h1 hR)
        -- hcomb: powInt q (a₁ - a₂) * p^b₁ = p^b₂ = p^(b₂ - b₁) * p^b₁
        have hpb2 : (QPos.ofNat (p ^ b₂) (Nat.pow_pos hp0)).eqv
            ((QPos.ofNat (p ^ (b₂ - b₁)) (Nat.pow_pos hp0)).mul
             (QPos.ofNat (p ^ b₁) (Nat.pow_pos hp0))) := by
          unfold QPos.eqv QPos.ofNat QPos.mul; dsimp
          rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
        have hfinal := QPos.eqv_trans hcomb hpb2
        have hfinal' := QPos.eqv_trans (QPos.mul_comm_eqv _ _) (QPos.eqv_trans hfinal (QPos.mul_comm_eqv _ _))
        exact QPos.eqv_of_le_of_le
          (QPos.le_of_mul_le_mul_left _ (QPos.le_of_eqv hfinal'))
          (QPos.le_of_mul_le_mul_left _ (QPos.le_of_eqv (QPos.eqv_symm hfinal')))
      -- Now powInt q (a₁ - a₂) = p^(b₂ - b₁)
      cases hd : (a₁ - a₂) with
      | ofNat k =>
        rw [hd] at hdiff
        unfold QPos.powInt QPos.eqv QPos.ofNat at hdiff; dsimp at hdiff
        have heqnat : p ^ (b₂ - b₁) = q ^ k := by omega
        have ⟨hz, _⟩ := hpow_eq (b₂ - b₁) k heqnat
        omega
      | negSucc k =>
        rw [hd] at hdiff
        unfold QPos.powInt QPos.eqv QPos.ofNat at hdiff; dsimp at hdiff
        -- 1 * 1 = p^(b₂ - b₁) * q^(k + 1)
        have hgt1 : 1 < p ^ (b₂ - b₁) := by
          calc 1 = p ^ 0 := (Nat.pow_zero p).symm
            _ < p ^ (b₂ - b₁) := pow_strictMono hp (by omega)
        have hgt2 : 1 ≤ q ^ (k + 1) := Nat.pow_pos hq0
        have hmul : 1 < p ^ (b₂ - b₁) * q ^ (k + 1) :=
          Nat.lt_of_lt_of_le hgt1 (Nat.le_mul_of_pos_right _ hgt2)
        omega
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact hcase i₁ i₂ j₁ j₂ hlt heq
    · exact hcase i₂ i₁ j₂ j₁ hgt (QPos.eqv_symm heq)
  subst hj
  refine ⟨?_, rfl⟩
  -- Now cancel p^j₁
  unfold scaledWeight at heq
  have heq' := QPos.eqv_trans (QPos.mul_comm_eqv _ _) (QPos.eqv_trans heq (QPos.mul_comm_eqv _ _))
  have hpow := QPos.eqv_of_le_of_le
    (QPos.le_of_mul_le_mul_left _ (QPos.le_of_eqv heq'))
    (QPos.le_of_mul_le_mul_left _ (QPos.le_of_eqv (QPos.eqv_symm heq')))
  exact QPos.powInt_inj hq hpow

/-- Existence of the unique row exponent `i : Int` such that `x ≤ q^i * p^j < q * x`. -/
theorem exists_rowLeastExp {p q : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q) (j : Nat) (x : QPos) :
    ∃ i : Int, x.le (scaledWeight p q (by omega) (by omega) i j) ∧
      (scaledWeight p q (by omega) (by omega) i j).lt ((QPos.ofNat q (by omega)).mul x) := by
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  have hq1 : QPos.one.lt (QPos.ofNat q hq0) := by unfold QPos.lt QPos.one QPos.ofNat; dsimp; omega
  let pj := QPos.ofNat (p ^ j) (Nat.pow_pos hp0)
  -- Find an upper exponent hi : Nat with x ≤ q^hi * p^j
  obtain ⟨hi, hhi⟩ := QPos.exists_pow_gt hq1 (x.div pj)
  have hhi_le : x.le (scaledWeight p q hp0 hq0 (Int.ofNat hi) j) := by
    apply QPos.le_of_lt
    unfold scaledWeight
    have hpoweq : ((QPos.ofNat q hq0).pow hi).eqv (QPos.powInt q hq0 (Int.ofNat hi)) := by
      unfold QPos.eqv QPos.pow QPos.powInt QPos.ofNat; dsimp; simp
    have h1 := QPos.lt_of_eqv_right hhi hpoweq
    exact QPos.div_lt_iff.mp h1
  -- Find a lower exponent lo : Nat with q^(-lo) * p^j < x
  obtain ⟨lo, hlo⟩ := QPos.exists_pow_gt hq1 (pj.div x)
  have hlo_lt : (scaledWeight p q hp0 hq0 (-(Int.ofNat lo)) j).lt x := by
    unfold scaledWeight
    have hpoweq : (QPos.powInt q hq0 (-(Int.ofNat lo))).eqv ((QPos.ofNat q hq0).pow lo).inv := by
      have h1 := QPos.powInt_neg q hq0 (Int.ofNat lo)
      have h2 : (QPos.powInt q hq0 (Int.ofNat lo)).inv.eqv ((QPos.ofNat q hq0).pow lo).inv := by
        unfold QPos.eqv QPos.powInt QPos.pow QPos.ofNat QPos.inv; dsimp; simp
      exact QPos.eqv_trans h1 h2
    have hmul := QPos.mul_eqv_mul hpoweq (QPos.eqv_refl pj)
    apply QPos.lt_of_eqv_left hmul
    -- ((q^lo).inv * pj) < x ↔ pj < x * q^lo ↔ pj / x < q^lo
    have hcomm : (((QPos.ofNat q hq0).pow lo).inv.mul pj).eqv (pj.div ((QPos.ofNat q hq0).pow lo)) := by
      unfold QPos.div; exact QPos.mul_comm_eqv _ _
    apply QPos.lt_of_eqv_left hcomm
    rw [QPos.div_lt_iff]
    exact QPos.lt_of_eqv_right (QPos.div_lt_iff.mp hlo) (QPos.mul_comm_eqv _ _)
  -- Now walk down from Int.ofNat hi to -(Int.ofNat lo) in `hi + lo` steps
  suffices hwalk : ∀ d : Nat, ∀ a : Int,
      (scaledWeight p q hp0 hq0 a j).lt x →
      x.le (scaledWeight p q hp0 hq0 (a + d) j) →
      ∃ i : Int, x.le (scaledWeight p q hp0 hq0 i j) ∧
        (scaledWeight p q hp0 hq0 i j).lt ((QPos.ofNat q hq0).mul x) by
    have heq : -(Int.ofNat lo) + ((lo + hi : Nat) : Int) = Int.ofNat hi := by
      change -(lo : Int) + ((lo + hi : Nat) : Int) = (hi : Int); omega
    apply hwalk (lo + hi) (-(Int.ofNat lo)) hlo_lt
    rw [heq]; exact hhi_le
  intro d
  induction d with
  | zero =>
    intro a hlt hle
    have h0 : a + (0 : Nat) = a := by omega
    rw [h0] at hle
    exact False.elim (QPos.not_lt_of_le hle hlt)
  | succ m ih =>
    intro a hlt hle
    have hstep : a + ((m + 1 : Nat) : Int) = (a + (m : Nat)) + 1 := by omega
    by_cases hmid : x.le (scaledWeight p q hp0 hq0 (a + (m : Nat)) j)
    · exact ih a hlt hmid
    · have hmid_lt : (scaledWeight p q hp0 hq0 (a + (m : Nat)) j).lt x := by
        rcases QPos.lt_or_ge (scaledWeight p q hp0 hq0 (a + (m : Nat)) j) x with h | h
        · exact h
        · exact False.elim (hmid h)
      refine ⟨a + ((m + 1 : Nat) : Int), hle, ?_⟩
      rw [hstep]
      exact QPos.lt_of_eqv_left (scaledWeight_succ_i p q hp0 hq0 (a + (m : Nat)) j)
        (QPos.mul_lt_mul_left (QPos.ofNat q hq0) hmid_lt)

/-- Uniqueness of the row least exponent. -/
theorem rowLeastExp_unique {p q : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q) (j : Nat) (x : QPos)
    {i₁ i₂ : Int}
    (h1a : x.le (scaledWeight p q (by omega) (by omega) i₁ j))
    (h1b : (scaledWeight p q (by omega) (by omega) i₁ j).lt ((QPos.ofNat q (by omega)).mul x))
    (h2a : x.le (scaledWeight p q (by omega) (by omega) i₂ j))
    (h2b : (scaledWeight p q (by omega) (by omega) i₂ j).lt ((QPos.ofNat q (by omega)).mul x)) :
    i₁ = i₂ := by
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  apply Classical.byContradiction
  intro hne
  have hcontra : ∀ a b : Int, a < b →
      x.le (scaledWeight p q hp0 hq0 a j) →
      (scaledWeight p q hp0 hq0 b j).lt ((QPos.ofNat q hq0).mul x) → False := by
    intro a b hab ha hb
    have hle1 : a + 1 ≤ b := by omega
    have h1 : ((QPos.ofNat q hq0).mul x).le (scaledWeight p q hp0 hq0 (a + 1) j) :=
      QPos.le_of_eqv_right (QPos.mul_le_mul_left (QPos.ofNat q hq0) ha)
        (QPos.eqv_symm (scaledWeight_succ_i p q hp0 hq0 a j))
    have h2 : (scaledWeight p q hp0 hq0 (a + 1) j).le (scaledWeight p q hp0 hq0 b j) := by
      unfold scaledWeight
      exact QPos.mul_le_mul_right _ (QPos.powInt_mono hq hle1)
    exact QPos.not_lt_of_le (QPos.le_trans h1 h2) hb
  by_cases hlt : i₁ < i₂
  · exact hcontra i₁ i₂ hlt h1a h2b
  · exact hcontra i₂ i₁ (by omega) h2a h1b

/-- The unique row least exponent `i_j(x) ∈ ℤ` such that `x ≤ q^{i_j(x)} p^j < q x`. -/
noncomputable def rowLeastExp (p q : Nat) (hp : 2 ≤ p) (hq : 2 ≤ q) (j : Nat) (x : QPos) : Int :=
  Classical.choose (exists_rowLeastExp hp hq j x)

/-- The unique row least weight `m_j(x) = q^{i_j(x)} p^j`. -/
noncomputable def rowLeastWeight (p q : Nat) (hp : 2 ≤ p) (hq : 2 ≤ q) (j : Nat) (x : QPos) : QPos :=
  scaledWeight p q (by omega) (by omega) (rowLeastExp p q hp hq j x) j

theorem rowLeastWeight_ge {p q : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q) (j : Nat) (x : QPos) :
    x.le (rowLeastWeight p q hp hq j x) :=
  (Classical.choose_spec (exists_rowLeastExp hp hq j x)).1

theorem rowLeastWeight_lt {p q : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q) (j : Nat) (x : QPos) :
    (rowLeastWeight p q hp hq j x).lt ((QPos.ofNat q (by omega)).mul x) :=
  (Classical.choose_spec (exists_rowLeastExp hp hq j x)).2

theorem rowLeastExp_eq_of_bounds {p q : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q) (j : Nat) (x : QPos)
    {i : Int}
    (ha : x.le (scaledWeight p q (by omega) (by omega) i j))
    (hb : (scaledWeight p q (by omega) (by omega) i j).lt ((QPos.ofNat q (by omega)).mul x)) :
    rowLeastExp p q hp hq j x = i :=
  rowLeastExp_unique hp hq j x (rowLeastWeight_ge hp hq j x) (rowLeastWeight_lt hp hq j x) ha hb

theorem rowLeastExp_mono {p q : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q) (j : Nat)
    {x y : QPos} (hxy : x.le y) :
    rowLeastExp p q hp hq j x ≤ rowLeastExp p q hp hq j y := by
  apply Classical.byContradiction
  intro hgt
  have hlt : rowLeastExp p q hp hq j y + 1 ≤ rowLeastExp p q hp hq j x := by omega
  have h1 : (scaledWeight p q (by omega) (by omega) (rowLeastExp p q hp hq j y + 1) j).le
      (rowLeastWeight p q hp hq j x) := by
    unfold rowLeastWeight scaledWeight
    exact QPos.mul_le_mul_right _ (QPos.powInt_mono hq hlt)
  have h2 : ((QPos.ofNat q (by omega)).mul x).le
      (scaledWeight p q (by omega) (by omega) (rowLeastExp p q hp hq j y + 1) j) := by
    have hy := rowLeastWeight_ge hp hq j y
    have hxy' := QPos.le_trans hxy hy
    exact QPos.le_of_eqv_right (QPos.mul_le_mul_left _ hxy')
      (QPos.eqv_symm (scaledWeight_succ_i p q (by omega) (by omega) _ j))
  exact QPos.not_lt_of_le (QPos.le_trans h2 h1) (rowLeastWeight_lt hp hq j x)

theorem rowLeastExp_le_add_one {p q : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q) (j : Nat)
    {x y : QPos} (hxy : y.lt ((QPos.ofNat q (by omega)).mul x)) :
    rowLeastExp p q hp hq j y ≤ rowLeastExp p q hp hq j x + 1 := by
  apply Classical.byContradiction
  intro hgt
  have hge : rowLeastExp p q hp hq j x + 2 ≤ rowLeastExp p q hp hq j y := by omega
  have h1 : (rowLeastWeight p q hp hq j x).lt ((QPos.ofNat q (by omega)).mul x) :=
    rowLeastWeight_lt hp hq j x
  -- Actually even simpler: m_j(x) ≥ x, so q * m_j(x) ≥ q * x > y, hence m_j(y) ≤ q * m_j(x)
  have hqm : y.lt (scaledWeight p q (by omega) (by omega) (rowLeastExp p q hp hq j x + 1) j) := by
    have hqx : ((QPos.ofNat q (by omega)).mul x).le
        (scaledWeight p q (by omega) (by omega) (rowLeastExp p q hp hq j x + 1) j) :=
      QPos.le_of_eqv_right (QPos.mul_le_mul_left _ (rowLeastWeight_ge hp hq j x))
        (QPos.eqv_symm (scaledWeight_succ_i p q (by omega) (by omega) _ j))
    exact QPos.lt_of_lt_of_le hxy hqx
  -- Since i_y ≥ i_x + 2, q * (q^{i_x + 1} p^j) ≤ m_j(y), so q * y < q * q^{i_x+1} p^j ≤ m_j(y), contradicting m_j(y) < q * y
  have hqy : ((QPos.ofNat q (by omega)).mul y).lt
      (scaledWeight p q (by omega) (by omega) (rowLeastExp p q hp hq j x + 2) j) := by
    have hs := scaledWeight_succ_i p q (by omega) (by omega) (rowLeastExp p q hp hq j x + 1) j
    have heq : rowLeastExp p q hp hq j x + 1 + 1 = rowLeastExp p q hp hq j x + 2 := by omega
    rw [heq] at hs
    exact QPos.lt_of_eqv_right (QPos.mul_lt_mul_left _ hqm) (QPos.eqv_symm hs)
  have hle : (scaledWeight p q (by omega) (by omega) (rowLeastExp p q hp hq j x + 2) j).le
      (rowLeastWeight p q hp hq j y) := by
    unfold rowLeastWeight scaledWeight
    exact QPos.mul_le_mul_right _ (QPos.powInt_mono hq hge)
  exact QPos.not_lt_of_le (QPos.le_of_lt (QPos.lt_of_lt_of_le hqy hle)) (rowLeastWeight_lt hp hq j y)

/-- Key ratio dichotomy: if `x ≤ y < q * x`, then `i_j(y) = i_j(x)` or `i_j(y) = i_j(x) + 1`. -/
theorem rowLeastExp_eq_or_succ {p q : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q) (j : Nat)
    {x y : QPos} (hle : x.le y) (hlt : y.lt ((QPos.ofNat q (by omega)).mul x)) :
    rowLeastExp p q hp hq j y = rowLeastExp p q hp hq j x ∨
    rowLeastExp p q hp hq j y = rowLeastExp p q hp hq j x + 1 := by
  have h1 := rowLeastExp_mono hp hq j hle
  have h2 := rowLeastExp_le_add_one hp hq j hlt
  omega

/-! ### Elementary Pigeonhole Principle and Density of `{q^i * p^j : i ∈ ℤ, j ≥ J}` -/

/-- Finite pigeonhole principle on `Fin (n + 1) → Fin n`. -/
theorem pigeonhole_fin : ∀ {n : Nat} (f : Fin (n + 1) → Fin n),
    ∃ a b : Fin (n + 1), a.val < b.val ∧ f a = f b
  | 0, f => Fin.elim0 (f ⟨0, by omega⟩)
  | n + 1, f => by
    -- Check if any k < n + 1 has f k = f (last)
    let last : Fin (n + 2) := ⟨n + 1, by omega⟩
    by_cases hhit : ∃ k : Fin (n + 1), f ⟨k.val, by omega⟩ = f last
    · obtain ⟨k, hk⟩ := hhit
      exact ⟨⟨k.val, by omega⟩, last, k.isLt, hk⟩
    · -- Otherwise, all f k for k < n + 1 avoid f last; compress Fin (n + 1) \ {f last} to Fin n
      let g : Fin (n + 1) → Fin n := fun k =>
        let v := (f ⟨k.val, by omega⟩).val
        let fl := (f last).val
        if hlt : v < fl then ⟨v, by omega⟩
        else ⟨v - 1, by
          have hne : v ≠ fl := by
            intro heq
            apply hhit
            exact ⟨k, Fin.ext heq⟩
          have hvlt : v < n + 1 := (f ⟨k.val, by omega⟩).isLt
          omega⟩
      obtain ⟨a, b, hab, hgab⟩ := pigeonhole_fin g
      refine ⟨⟨a.val, by omega⟩, ⟨b.val, by omega⟩, hab, ?_⟩
      have hne_a : (f ⟨a.val, by omega⟩).val ≠ (f last).val := fun h => hhit ⟨a, Fin.ext h⟩
      have hne_b : (f ⟨b.val, by omega⟩).val ≠ (f last).val := fun h => hhit ⟨b, Fin.ext h⟩
      have hv : (g a).val = (g b).val := congrArg Fin.val hgab
      apply Fin.ext
      dsimp [g] at hv
      by_cases ha : (f ⟨a.val, by omega⟩).val < (f last).val
      · by_cases hb : (f ⟨b.val, by omega⟩).val < (f last).val
        · simp [ha, hb] at hv; exact hv
        · simp [ha, hb] at hv; omega
      · by_cases hb : (f ⟨b.val, by omega⟩).val < (f last).val
        · simp [ha, hb] at hv; omega
        · simp [ha, hb] at hv; omega

/-- **Elementary Density Theorem** (no Mathlib, no real analysis):
    For coprime `p, q ≥ 2`, any starting row `J : Nat`, and any open positive rational
    interval `(a, b)` with `a < b`, there exist `j ≥ J` and `i : Int` such that
    `a < q^i * p^j < b`. -/
theorem scaledWeight_dense {p q : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q) (hcop : Nat.Coprime p q)
    (J : Nat) {a b : QPos} (hab : a.lt b) :
    ∃ j : Nat, ∃ i : Int, J ≤ j ∧
      a.lt (scaledWeight p q (by omega) (by omega) i j) ∧
      (scaledWeight p q (by omega) (by omega) i j).lt b := by
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  let r := b.div a
  have hr1 : QPos.one.lt r := by
    unfold r QPos.lt QPos.one QPos.ofNat QPos.div QPos.mul QPos.inv at *; dsimp at *
    rw [Nat.one_mul, Nat.mul_one, Nat.mul_comm]
    exact hab
  -- Choose M : Nat such that q < r^M
  obtain ⟨M, hM⟩ := QPos.exists_pow_gt hr1 (QPos.ofNat q hq0)
  have hMpos : 0 < M := by
    by_cases h0 : M = 0
    · subst h0
      have hq1 : QPos.one.lt (QPos.ofNat q hq0) := by unfold QPos.lt QPos.one QPos.ofNat; dsimp; omega
      have hle := QPos.le_of_eqv (QPos.pow_zero_eqv r)
      exact False.elim (QPos.not_lt_of_le (QPos.le_of_lt (QPos.lt_of_lt_of_le hq1 (QPos.le_refl _)))
        (QPos.lt_of_lt_of_le hM hle))
    · omega
  -- For each k ∈ Fin (M + 1), let u_k = rowLeastWeight p q hp hq k 1 ∈ [1, q)
  let u : Nat → QPos := fun k => rowLeastWeight p q hp hq k QPos.one
  -- For each k, 1 ≤ u k < q < r^M, so there is a unique bin c < M with r^c ≤ u k < r^(c+1)
  have hbin_exists : ∀ k : Nat, ∃ c : Fin M, (r.pow c.val).le (u k) ∧ (u k).lt (r.pow (c.val + 1)) := by
    intro k
    have hge1 : QPos.one.le (u k) := rowLeastWeight_ge hp hq k QPos.one
    have hltq : (u k).lt (QPos.ofNat q hq0) :=
      QPos.lt_of_eqv_right (rowLeastWeight_lt hp hq k QPos.one) (QPos.mul_one_eqv _)
    have hltM : (u k).lt (r.pow M) := QPos.lt_trans hltq hM
    -- Induction on M' ≤ M
    suffices hwalk : ∀ m : Nat, m ≤ M → (u k).lt (r.pow m) →
        ∃ c : Fin M, (r.pow c.val).le (u k) ∧ (u k).lt (r.pow (c.val + 1)) by
      exact hwalk M (Nat.le_refl M) hltM
    intro m
    induction m with
    | zero =>
      intro _ hlt0
      have h1 : (u k).lt QPos.one := QPos.lt_of_eqv_right hlt0 (QPos.pow_zero_eqv r)
      exact False.elim (QPos.not_lt_of_le hge1 h1)
    | succ t ih =>
      intro hle hlt
      by_cases hlt_t : (u k).lt (r.pow t)
      · exact ih (by omega) hlt_t
      · have hge_t : (r.pow t).le (u k) := by
          rcases QPos.lt_or_ge (u k) (r.pow t) with h | h
          · exact False.elim (hlt_t h)
          · exact h
        exact ⟨⟨t, by omega⟩, hge_t, hlt⟩
  let bin : Fin (M + 1) → Fin M := fun k => Classical.choose (hbin_exists k.val)
  obtain ⟨k₁, k₂, hklt, hbin_eq⟩ := pigeonhole_fin bin
  have hspec1 := Classical.choose_spec (hbin_exists k₁.val)
  have hspec2 := Classical.choose_spec (hbin_exists k₂.val)
  have hsame : bin k₁ = bin k₂ := hbin_eq
  let c := bin k₁
  have hc1a : (r.pow c.val).le (u k₁.val) := hspec1.1
  have hc1b : (u k₁.val).lt (r.pow (c.val + 1)) := hspec1.2
  have hc2a : (r.pow c.val).le (u k₂.val) := by
    have h := hspec2.1; change (r.pow (bin k₂).val).le (u k₂.val) at h; rwa [← hsame] at h
  have hc2b : (u k₂.val).lt (r.pow (c.val + 1)) := by
    have h := hspec2.2; change (u k₂.val).lt (r.pow ((bin k₂).val + 1)) at h; rwa [← hsame] at h
  -- Note u k₁ ≠ u k₂ by coprimality
  have hne : ¬ (u k₁.val).eqv (u k₂.val) := by
    intro heq
    have ⟨_, hj⟩ := scaledWeight_inj hp hq hcop heq
    omega
  -- Define step weight ρ = scaledWeight (i₂ - i₁) (k₂ - k₁) = u k₂ / u k₁
  let dj : Nat := k₂.val - k₁.val
  let di : Int := rowLeastExp p q hp hq k₂.val QPos.one - rowLeastExp p q hp hq k₁.val QPos.one
  let ρ : QPos := scaledWeight p q hp0 hq0 di dj
  have hdj_pos : 0 < dj := by omega
  have hρ_eq : ρ.eqv ((u k₂.val).div (u k₁.val)) := by
    -- ρ * u k₁ = u k₂
    have hmul : (ρ.mul (u k₁.val)).eqv (u k₂.val) := by
      have h1 := scaledWeight_mul p q hp0 hq0 di (rowLeastExp p q hp hq k₁.val QPos.one) dj k₁.val
      have hi_eq : di + rowLeastExp p q hp hq k₁.val QPos.one = rowLeastExp p q hp hq k₂.val QPos.one := by omega
      have hj_eq : dj + k₁.val = k₂.val := by omega
      rw [hi_eq, hj_eq] at h1
      exact h1
    have h2 := QPos.mul_eqv_mul hmul (QPos.eqv_refl (u k₁.val).inv)
    -- (ρ * u k₁) / u k₁ = ρ
    exact QPos.eqv_trans (QPos.eqv_symm (QPos.mul_div_cancel ρ (u k₁.val))) h2
  -- Show ρ < r and r.inv < ρ
  have hρ_lt_r : ρ.lt r := by
    apply QPos.lt_of_eqv_left hρ_eq
    rw [QPos.div_lt_iff]
    -- Need u k₂ < r * u k₁; we have u k₂ < r^(c+1) = r^c * r ≤ u k₁ * r = r * u k₁
    have h1 : (u k₂.val).lt ((r.pow c.val).mul r) :=
      QPos.lt_of_eqv_right hc2b (QPos.pow_succ_eqv r c.val)
    have h2 : ((r.pow c.val).mul r).le ((u k₁.val).mul r) := QPos.mul_le_mul_right r hc1a
    exact QPos.lt_of_lt_of_le h1 (QPos.le_of_eqv_right h2 (QPos.mul_comm_eqv _ _))
  have hr_inv_lt_ρ : r.inv.lt ρ := by
    -- Equivalently 1 < r * ρ, i.e. u k₁ < r * u k₂
    have h1 : (u k₁.val).lt ((r.pow c.val).mul r) :=
      QPos.lt_of_eqv_right hc1b (QPos.pow_succ_eqv r c.val)
    have h2 : ((r.pow c.val).mul r).le ((u k₂.val).mul r) := QPos.mul_le_mul_right r hc2a
    have h3 : (u k₁.val).lt (r.mul (u k₂.val)) :=
      QPos.lt_of_lt_of_le h1 (QPos.le_of_eqv_right h2 (QPos.mul_comm_eqv _ _))
    -- h3 : u k₁ < r * u k₂ → u k₁ / r < u k₂ → 1 / r < u k₂ / u k₁ = ρ
    have h4 : (r.inv.mul (u k₁.val)).lt (u k₂.val) := by
      have heq : (r.inv.mul (u k₁.val)).eqv ((u k₁.val).div r) := by
        unfold QPos.div; exact QPos.mul_comm_eqv _ _
      apply QPos.lt_of_eqv_left heq
      rw [QPos.div_lt_iff]
      exact QPos.lt_of_eqv_right h3 (QPos.mul_comm_eqv _ _)
    exact QPos.lt_of_eqv_right (QPos.lt_div_iff.mpr h4) (QPos.eqv_symm hρ_eq)
  -- Helper: multiplying scaledWeight i0 j0 by ρ^m gives scaledWeight (i0 + m*di) (j0 + m*dj)
  have hpow_sw : ∀ (m : Nat) (i0 : Int) (j0 : Nat),
      ((scaledWeight p q hp0 hq0 i0 j0).mul (ρ.pow m)).eqv
        (scaledWeight p q hp0 hq0 (i0 + m * di) (j0 + m * dj)) := by
    intro m i0 j0
    induction m with
    | zero =>
      have hi0 : i0 + (0 : Nat) * di = i0 := by omega
      have hj0 : j0 + 0 * dj = j0 := by omega
      rw [hi0, hj0]
      exact QPos.eqv_trans (QPos.mul_eqv_mul (QPos.eqv_refl _) (QPos.pow_zero_eqv ρ))
        (QPos.mul_one_eqv _)
    | succ t ih =>
      have hi1 : i0 + ((t + 1 : Nat) : Int) * di = (i0 + (t : Nat) * di) + di := by
        rw [Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul, ← Int.add_assoc]
      have hj1 : j0 + (t + 1) * dj = (j0 + t * dj) + dj := by
        rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]
      rw [hi1, hj1]
      apply QPos.eqv_trans (QPos.mul_eqv_mul (QPos.eqv_refl _) (QPos.pow_succ_eqv ρ t))
      apply QPos.eqv_trans (QPos.eqv_symm (QPos.mul_assoc_eqv _ _ _))
      apply QPos.eqv_trans (QPos.mul_eqv_mul ih (QPos.eqv_refl ρ))
      exact scaledWeight_mul p q hp0 hq0 _ di _ dj
  -- Case split on whether 1 < ρ or ρ < 1
  rcases QPos.lt_or_ge QPos.one ρ with hρ_gt1 | hρ_le1
  · -- Case 1: 1 < ρ < b/a. Start from a scaled weight w0 = q^{i0} * p^J ≤ a and step up by ρ!
    let i0 := rowLeastExp p q hp hq J a - 1
    let w0 := scaledWeight p q hp0 hq0 i0 J
    have hw0_lt_a : w0.lt a := by
      have hsucc := scaledWeight_succ_i p q hp0 hq0 i0 J
      have hi_eq : i0 + 1 = rowLeastExp p q hp hq J a := by omega
      rw [hi_eq] at hsucc
      have hlt := rowLeastWeight_lt hp hq J a
      exact QPos.lt_of_mul_lt_mul_left (QPos.ofNat q hq0) (QPos.lt_of_eqv_left (QPos.eqv_symm hsucc) hlt)
    -- Find N such that a < w0 * ρ^N
    obtain ⟨N, hN⟩ := QPos.exists_pow_gt hρ_gt1 (a.div w0)
    have hN_gt : a.lt (w0.mul (ρ.pow N)) :=
      QPos.lt_of_eqv_right (QPos.div_lt_iff.mp hN) (QPos.mul_comm_eqv _ _)
    -- Find the first m ≤ N where a < w0 * ρ^m
    suffices hfirst : ∀ m : Nat, a.lt (w0.mul (ρ.pow m)) →
        ∃ t : Nat, a.lt (w0.mul (ρ.pow t)) ∧ (w0.mul (ρ.pow t)).lt b by
      obtain ⟨t, ht1, ht2⟩ := hfirst N hN_gt
      refine ⟨J + t * dj, i0 + t * di, by omega, ?_, ?_⟩
      · exact QPos.lt_of_eqv_right ht1 (hpow_sw t i0 J)
      · exact QPos.lt_of_eqv_left (QPos.eqv_symm (hpow_sw t i0 J)) ht2
    intro m
    induction m with
    | zero =>
      intro h0
      have h1 : a.lt w0 := QPos.lt_of_eqv_right h0
        (QPos.eqv_trans (QPos.mul_eqv_mul (QPos.eqv_refl _) (QPos.pow_zero_eqv ρ)) (QPos.mul_one_eqv _))
      exact False.elim (QPos.not_lt_of_le (QPos.le_of_lt hw0_lt_a) h1)
    | succ k ih =>
      intro hgt
      by_cases hk : a.lt (w0.mul (ρ.pow k))
      · exact ih hk
      · have hle : (w0.mul (ρ.pow k)).le a := by
          rcases QPos.lt_or_ge a (w0.mul (ρ.pow k)) with h | h
          · exact False.elim (hk h)
          · exact h
        refine ⟨k + 1, hgt, ?_⟩
        -- w0 * ρ^(k+1) = (w0 * ρ^k) * ρ ≤ a * ρ < a * (b / a) = b
        have hstep1 : (w0.mul (ρ.pow (k + 1))).eqv ((w0.mul (ρ.pow k)).mul ρ) :=
          QPos.eqv_trans (QPos.mul_eqv_mul (QPos.eqv_refl _) (QPos.pow_succ_eqv ρ k))
            (QPos.eqv_symm (QPos.mul_assoc_eqv _ _ _))
        have hstep2 : ((w0.mul (ρ.pow k)).mul ρ).le (a.mul ρ) := QPos.mul_le_mul_right ρ hle
        have hstep3 : (a.mul ρ).lt (a.mul r) := QPos.mul_lt_mul_left a hρ_lt_r
        have hstep4 : (a.mul r).eqv b :=
          QPos.eqv_trans (QPos.mul_comm_eqv a r) (QPos.div_mul_cancel b a)
        exact QPos.lt_of_eqv_left hstep1 (QPos.lt_of_le_of_lt hstep2 (QPos.lt_of_eqv_right hstep3 hstep4))
  · -- Case 2: a/b < ρ < 1. Start from w0 = rowLeastWeight J b ≥ b and step down by ρ!
    have hρ_lt1 : ρ.lt QPos.one := by
      rcases QPos.lt_or_ge ρ QPos.one with h | h
      · exact h
      · have heq1 : ρ.eqv QPos.one := QPos.eqv_of_le_of_le hρ_le1 h
        have hdiv : ((u k₂.val).div (u k₁.val)).eqv QPos.one := QPos.eqv_trans (QPos.eqv_symm hρ_eq) heq1
        have hu_eq : (u k₂.val).eqv (u k₁.val) := by
          have hmul := QPos.mul_eqv_mul hdiv (QPos.eqv_refl (u k₁.val))
          exact QPos.eqv_trans (QPos.eqv_symm (QPos.div_mul_cancel _ _))
            (QPos.eqv_trans hmul (QPos.one_mul_eqv _))
        exact False.elim (hne (QPos.eqv_symm hu_eq))
    let i0 := rowLeastExp p q hp hq J b
    let w0 := scaledWeight p q hp0 hq0 i0 J
    have hw0_ge_b : b.le w0 := rowLeastWeight_ge hp hq J b
    -- Find N such that w0 * ρ^N < b
    obtain ⟨N, hN⟩ := QPos.exists_pow_lt hρ_lt1 (b.div w0)
    have hN_lt : (w0.mul (ρ.pow N)).lt b :=
      QPos.lt_of_eqv_left (QPos.mul_comm_eqv _ _) (QPos.lt_div_iff.mp hN)
    -- Find the first m ≤ N where w0 * ρ^m < b
    suffices hfirst : ∀ m : Nat, (w0.mul (ρ.pow m)).lt b →
        ∃ t : Nat, a.lt (w0.mul (ρ.pow t)) ∧ (w0.mul (ρ.pow t)).lt b by
      obtain ⟨t, ht1, ht2⟩ := hfirst N hN_lt
      refine ⟨J + t * dj, i0 + t * di, by omega, ?_, ?_⟩
      · exact QPos.lt_of_eqv_right ht1 (hpow_sw t i0 J)
      · exact QPos.lt_of_eqv_left (QPos.eqv_symm (hpow_sw t i0 J)) ht2
    intro m
    induction m with
    | zero =>
      intro h0
      have h1 : w0.lt b := QPos.lt_of_eqv_left
        (QPos.eqv_symm (QPos.eqv_trans (QPos.mul_eqv_mul (QPos.eqv_refl _) (QPos.pow_zero_eqv ρ))
          (QPos.mul_one_eqv _))) h0
      exact False.elim (QPos.not_lt_of_le hw0_ge_b h1)
    | succ k ih =>
      intro hlt
      by_cases hk : (w0.mul (ρ.pow k)).lt b
      · exact ih hk
      · have hge : b.le (w0.mul (ρ.pow k)) := by
          rcases QPos.lt_or_ge (w0.mul (ρ.pow k)) b with h | h
          · exact False.elim (hk h)
          · exact h
        refine ⟨k + 1, ?_, hlt⟩
        -- a = b * r.inv < b * ρ ≤ (w0 * ρ^k) * ρ = w0 * ρ^(k+1)
        have ha_eq : a.eqv (b.mul r.inv) := by
          unfold QPos.eqv QPos.mul QPos.inv r QPos.div; dsimp
          unfold QPos.mul QPos.inv; dsimp; ac_rfl
        have h1 : (b.mul r.inv).lt (b.mul ρ) := QPos.mul_lt_mul_left b hr_inv_lt_ρ
        have h2 : (b.mul ρ).le ((w0.mul (ρ.pow k)).mul ρ) := QPos.mul_le_mul_right ρ hge
        have h3 : ((w0.mul (ρ.pow k)).mul ρ).eqv (w0.mul (ρ.pow (k + 1))) :=
          QPos.eqv_symm (QPos.eqv_trans (QPos.mul_eqv_mul (QPos.eqv_refl _) (QPos.pow_succ_eqv ρ k))
            (QPos.eqv_symm (QPos.mul_assoc_eqv _ _ _)))
        exact QPos.lt_of_eqv_left ha_eq (QPos.lt_of_lt_of_le h1 (QPos.le_of_eqv_right h2 h3))

end Erdos845
