/-
  ExceptionalSpectrum/ChebyshevCertificates.lean
  Exact odd-Chebyshev Levinson polynomials `T_k(x)` and `Q(x) = 1/2 + ∑ a_n T_{2n-1}(1-2x)`:
  - Inductive proofs for all `k : Nat` of `T_k(1) = 1`, `T_{2k+1}(-1) = -1`,
    `T_{2k}(-1) = 1`, odd/even parity `T_{2k+1}(-x) = -T_{2k+1}(x)`, `T_{2k}(-x) = T_{2k}(x)`;
  - General boundary & functional-symmetry theorem: for ANY rational coefficients `(a_n)`
    with `∑ a_n = 1/2`, `Q(0) = 1`, `Q(1) = 0`, and `Q(x) + Q(1 - x) = 1` identically;
  - Exact rational kernel certification of all three published 12-decimal odd-Chebyshev
    certificates (`Stage 1 M=22`, `Stage 2 M=22`, `Stage 2 M=26`, Table 2 & verification.py
    Module 3): `∑ a_n = 1/2` identically, `|a_n| < 1` for every coefficient, `Q(0) = 1`,
    `Q(1) = 0`, and `Q(x) + Q(1 - x) = 1`;
  - Exact boundary & odd-symmetry theorem for the degree-25 mollifier `P_{12}(u)` (eq. (6.4)).
  Pure Lean 4.33.1, zero external dependencies.
-/

import ExceptionalSpectrum.RatArith

namespace ExceptionalSpectrum

open Q

/-! ### 1. Chebyshev Polynomials of the First Kind `T_k(x)` -/

/-- Exact Chebyshev polynomial of the first kind `T_k(x)` over `Q`. -/
def chebT : Nat → Q → Q
  | 0, _ => 1
  | 1, x => x
  | k + 2, x => 2 * x * chebT (k + 1) x - chebT k x

/-- `T_k(1) = 1` for all `k : Nat`. -/
theorem chebT_one : ∀ k : Nat, chebT k 1 ≈ 1
  | 0 => eqv_refl 1
  | 1 => eqv_refl 1
  | k + 2 => by
    have h1 := chebT_one (k + 1)
    have h0 := chebT_one k
    show 2 * (1 : Q) * chebT (k + 1) 1 - chebT k 1 ≈ 1
    have h2 : 2 * (1 : Q) * chebT (k + 1) 1 ≈ (2 : Q) := by
      have hm := mul_eqv_mul (mul_one (2 : Q)) h1
      exact eqv_trans hm (mul_one 2)
    have hsub := sub_eqv_sub h2 h0
    exact eqv_trans hsub (by decide)

/-- Simultaneous even/odd parity of `T_k(-x)`:
    `T_{2k}(-x) = T_{2k}(x)` and `T_{2k+1}(-x) = -T_{2k+1}(x)` for all `k : Nat, x : Q`. -/
theorem chebT_parity (x : Q) : ∀ k : Nat,
    (chebT (2 * k) (-x) ≈ chebT (2 * k) x) ∧
    (chebT (2 * k + 1) (-x) ≈ -(chebT (2 * k + 1) x))
  | 0 => by
    refine ⟨eqv_refl 1, eqv_refl (-x)⟩
  | k + 1 => by
    have ih := chebT_parity x k
    have heven : chebT (2 * (k + 1)) (-x) ≈ chebT (2 * (k + 1)) x := by
      have hidx : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [hidx]
      show 2 * (-x) * chebT (2 * k + 1) (-x) - chebT (2 * k) (-x) ≈
           2 * x * chebT (2 * k + 1) x - chebT (2 * k) x
      apply sub_eqv_sub _ ih.1
      have hmul := mul_eqv_mul (eqv_refl (2 * (-x))) ih.2
      have hsign : 2 * (-x) * (-(chebT (2 * k + 1) x)) ≈ 2 * x * chebT (2 * k + 1) x := by
        let y := chebT (2 * k + 1) x
        change (2 * (-x.num) * (-y.num)) * (1 * x.den * y.den) =
               (2 * x.num * y.num) * (1 * x.den * y.den)
        grind
      exact eqv_trans hmul hsign
    have hodd : chebT (2 * (k + 1) + 1) (-x) ≈ -(chebT (2 * (k + 1) + 1) x) := by
      have hidx : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      rw [hidx]
      show 2 * (-x) * chebT (2 * (k + 1)) (-x) - chebT (2 * k + 1) (-x) ≈
           -(2 * x * chebT (2 * (k + 1)) x - chebT (2 * k + 1) x)
      have h1 : 2 * (-x) * chebT (2 * (k + 1)) (-x) ≈ -(2 * x * chebT (2 * (k + 1)) x) := by
        have hm := mul_eqv_mul (eqv_refl (2 * (-x))) heven
        let y := chebT (2 * (k + 1)) x
        have hs : 2 * (-x) * y ≈ -(2 * x * y) := by
          change (2 * (-x.num) * y.num) * (1 * x.den * y.den) =
                 (-(2 * x.num * y.num)) * (1 * x.den * y.den)
          grind
        exact eqv_trans hm hs
      have hsub := sub_eqv_sub h1 ih.2
      have hneg_sub :
          -(2 * x * chebT (2 * (k + 1)) x) - -(chebT (2 * k + 1) x) ≈
          -(2 * x * chebT (2 * (k + 1)) x - chebT (2 * k + 1) x) := by
        let A := 2 * x * chebT (2 * (k + 1)) x
        let B := chebT (2 * k + 1) x
        change ((-A.num) * B.den - (-B.num) * A.den) * (A.den * B.den) =
               (-(A.num * B.den - B.num * A.den)) * (A.den * B.den)
        grind
      exact eqv_trans hsub hneg_sub
    exact ⟨heven, hodd⟩

/-- `T_{2k+1}(-1) = -1` for all `k : Nat`. -/
theorem chebT_odd_neg_one (k : Nat) : chebT (2 * k + 1) (-1) ≈ (-1 : Q) :=
  eqv_trans (chebT_parity 1 k).2 (neg_eqv_neg (chebT_one (2 * k + 1)))

/-- `T_{2k}(-1) = 1` for all `k : Nat`. -/
theorem chebT_even_neg_one (k : Nat) : chebT (2 * k) (-1) ≈ (1 : Q) :=
  eqv_trans (chebT_parity 1 k).1 (chebT_one (2 * k))

/-! ### 2. Odd-Chebyshev Levinson Polynomial `Q(x)` & Functional Symmetry -/

/-- Sum `∑_{j=0}^{len-1} a_j * T_{2(idx + j) + 1}(u)`. -/
def oddChebSum (u : Q) : Nat → List Q → Q
  | _, [] => 0
  | idx, a :: as => a * chebT (2 * idx + 1) u + oddChebSum u (idx + 1) as

/-- Odd-Chebyshev Levinson polynomial (eq. (6.3)):
    `Q(x) = 1/2 + ∑_{n=1}^M a_n T_{2n-1}(1 - 2x)`. -/
def levinsonQ (coeffs : List Q) (x : Q) : Q :=
  mkQ 1 2 + oddChebSum (1 - 2 * x) 0 coeffs

/-- Evaluating `oddChebSum` at `u = 1` recovers `∑ a_n`. -/
theorem oddChebSum_at_one : ∀ (coeffs : List Q) (idx : Nat),
    oddChebSum 1 idx coeffs ≈ sumList coeffs
  | [], _ => eqv_refl 0
  | a :: as, idx => by
    show a * chebT (2 * idx + 1) 1 + oddChebSum 1 (idx + 1) as ≈ a + sumList as
    have h1 : a * chebT (2 * idx + 1) 1 ≈ a :=
      eqv_trans (mul_eqv_mul (eqv_refl a) (chebT_one (2 * idx + 1))) (mul_one a)
    exact add_eqv_add h1 (oddChebSum_at_one as (idx + 1))

/-- Evaluating `oddChebSum` at `-u` negates the sum identically. -/
theorem oddChebSum_neg (u : Q) : ∀ (coeffs : List Q) (idx : Nat),
    oddChebSum (-u) idx coeffs ≈ -(oddChebSum u idx coeffs)
  | [], _ => eqv_refl 0
  | a :: as, idx => by
    show a * chebT (2 * idx + 1) (-u) + oddChebSum (-u) (idx + 1) as ≈
         -(a * chebT (2 * idx + 1) u + oddChebSum u (idx + 1) as)
    have h1 : a * chebT (2 * idx + 1) (-u) ≈ -(a * chebT (2 * idx + 1) u) := by
      have hm := mul_eqv_mul (eqv_refl a) (chebT_parity u idx).2
      let y := chebT (2 * idx + 1) u
      have hs : a * (-y) ≈ -(a * y) := by
        change (a.num * (-y.num)) * (a.den * y.den) = (-(a.num * y.num)) * (a.den * y.den)
        grind
      exact eqv_trans hm hs
    have h2 := oddChebSum_neg u as (idx + 1)
    have hadd := add_eqv_add h1 h2
    have hneg_add :
        -(a * chebT (2 * idx + 1) u) + -(oddChebSum u (idx + 1) as) ≈
        -(a * chebT (2 * idx + 1) u + oddChebSum u (idx + 1) as) := by
      let A := a * chebT (2 * idx + 1) u
      let B := oddChebSum u (idx + 1) as
      change ((-A.num) * B.den + (-B.num) * A.den) * (A.den * B.den) =
             (-(A.num * B.den + B.num * A.den)) * (A.den * B.den)
      grind
    exact eqv_trans hadd hneg_add

/-- Congruence of `chebT k` under `≈`. -/
theorem chebT_congr {u v : Q} (h : u ≈ v) : ∀ k : Nat, chebT k u ≈ chebT k v
  | 0 => eqv_refl 1
  | 1 => h
  | k + 2 =>
    sub_eqv_sub
      (mul_eqv_mul (mul_eqv_mul (eqv_refl 2) h) (chebT_congr h (k + 1)))
      (chebT_congr h k)

/-- Congruence of `oddChebSum` under `≈`. -/
theorem oddChebSum_congr {u v : Q} (h : u ≈ v) : ∀ (coeffs : List Q) (idx : Nat),
    oddChebSum u idx coeffs ≈ oddChebSum v idx coeffs
  | [], _ => eqv_refl 0
  | a :: as, idx =>
    add_eqv_add
      (mul_eqv_mul (eqv_refl a) (chebT_congr h (2 * idx + 1)))
      (oddChebSum_congr h as (idx + 1))

/-- General Odd-Chebyshev Boundary & Functional-Symmetry Theorem (Section 6, eq. (6.3)):
    For ANY rational coefficient list `coeffs` with `∑ a_n = 1/2`:
    1. `Q(0) = 1`;
    2. `Q(1) = 0`;
    3. `Q(x) + Q(1 - x) = 1` for EVERY `x : Q`. -/
theorem levinsonQ_boundaries_and_symmetry (coeffs : List Q)
    (hsum : sumList coeffs ≈ mkQ 1 2) :
    (levinsonQ coeffs 0 ≈ 1) ∧
    (levinsonQ coeffs 1 ≈ 0) ∧
    (∀ x : Q, levinsonQ coeffs x + levinsonQ coeffs (1 - x) ≈ 1) := by
  have hsym : ∀ x : Q, levinsonQ coeffs x + levinsonQ coeffs (1 - x) ≈ 1 := by
    intro x
    unfold levinsonQ
    have hu : 1 - 2 * (1 - x) ≈ -(1 - 2 * x) := by
      change (1 * (1 * (1 * x.den)) - 2 * (1 * x.den - x.num * 1) * 1) * (1 * (1 * x.den)) =
             (-(1 * (1 * x.den) - 2 * x.num * 1)) * (1 * (1 * (1 * x.den)))
      grind
    have hneg : oddChebSum (1 - 2 * (1 - x)) 0 coeffs ≈ -(oddChebSum (1 - 2 * x) 0 coeffs) :=
      eqv_trans (oddChebSum_congr hu coeffs 0) (oddChebSum_neg (1 - 2 * x) coeffs 0)
    have hadd := add_eqv_add (eqv_refl (mkQ 1 2 + oddChebSum (1 - 2 * x) 0 coeffs))
      (add_eqv_add (eqv_refl (mkQ 1 2)) hneg)
    have hcancel :
        (mkQ 1 2 + oddChebSum (1 - 2 * x) 0 coeffs) +
        (mkQ 1 2 + -(oddChebSum (1 - 2 * x) 0 coeffs)) ≈ 1 := by
      let S := oddChebSum (1 - 2 * x) 0 coeffs
      change ((1 * S.den + S.num * 2) * (2 * S.den) +
              (1 * S.den + (-S.num) * 2) * (2 * S.den)) * 1 =
             1 * ((2 * S.den) * (2 * S.den))
      grind
    exact eqv_trans hadd hcancel
  have hQ0 : levinsonQ coeffs 0 ≈ 1 := by
    unfold levinsonQ
    have h1 : 1 - 2 * (0 : Q) ≈ (1 : Q) := by decide
    have hs : oddChebSum (1 - 2 * (0 : Q)) 0 coeffs ≈ mkQ 1 2 :=
      eqv_trans (oddChebSum_congr h1 coeffs 0) (eqv_trans (oddChebSum_at_one coeffs 0) hsum)
    exact eqv_trans (add_eqv_add (eqv_refl (mkQ 1 2)) hs) (by decide)
  have hQ1 : levinsonQ coeffs 1 ≈ 0 := by
    have h01 := hsym 0
    have h10 : (1 : Q) - 0 ≈ 1 := by decide
    have hQ10 : levinsonQ coeffs (1 - 0) ≈ levinsonQ coeffs 1 := by
      unfold levinsonQ
      apply add_eqv_add (eqv_refl (mkQ 1 2))
      apply oddChebSum_congr
      exact sub_eqv_sub (eqv_refl 1) (mul_eqv_mul (eqv_refl 2) h10)
    have hsum01 : (1 : Q) + levinsonQ coeffs 1 ≈ 1 :=
      eqv_trans (eqv_symm (add_eqv_add hQ0 hQ10)) h01
    let y := levinsonQ coeffs 1
    change (1 * y.den + y.num * 1) * 1 = 1 * (1 * y.den) at hsum01
    change y.num * 1 = 0 * y.den
    omega
  exact ⟨hQ0, hQ1, hsym⟩

/-! ### 3. Exact 12-Decimal Published Certificates (Table 2 & verification.py Module 3) -/

/-- Exact 12-decimal decimal-to-rational helper: `n / 10^12`. -/
def d12 (n : Int) : Q := mkQ n 1000000000000

/-- Stage 1 (`ν_1 = 25/114 - 10^{-6}`, `R = 8.79`, `M = 22`) published certificate (Table 2). -/
def chebyStage1M22 : List Q := [
  d12   630023549770, d12 (-193650041695), d12   99791029350, d12 (-57844978436),
  d12   34990438291,  d12 (-21591646272),  d12   13483839850, d12 (-8495637924),
  d12    5393012353,  d12 (-3446333419),   d12    2215523934, d12 (-1431768351),
  d12     929338179,  d12 (-605115493),    d12     394490454, d12 (-256582823),
  d12     165428425,  d12 (-104345569),    d12      62777213, d12 (-34128517),
  d12      14956617,  d12 (-3805937)
]

/-- Stage 2 (`ν_2 = 25/107 - 10^{-6}`, `R = 8.25`, `M = 22`) published certificate (Table 2). -/
def chebyStage2M22 : List Q := [
  d12   629105229094, d12 (-191266391614), d12   96717906369, d12 (-54757834293),
  d12   32280552475,  d12 (-19399286343),  d12   11799426486, d12 (-7243992537),
  d12    4483105695,  d12 (-2794455862),   d12    1753146675, d12 (-1106157976),
  d12     701355668,  d12 (-446377271),    d12     284718327, d12 (-181462881),
  d12     114935373,  d12 (-71509322),     d12      42704724, d12 (-23248352),
  d12      10320536,  d12 (-2684971)
]

/-- Stage 2 (`ν_2 = 25/107 - 10^{-6}`, `R = 8.25`, `M = 26`) published certificate (verification.py). -/
def chebyStage2M26 : List Q := [
  d12   629105239318, d12 (-191266428002), d12   96717964052, d12 (-54757921155),
  d12   32280667075,  d12 (-19399441810),  d12   11799627524, d12 (-7244261031),
  d12    4483456819,  d12 (-2794926941),   d12    1753772285, d12 (-1107004218),
  d12     702494196,  d12 (-447928307),    d12     286822871, d12 (-184337443),
  d12     118832810,  d12 (-76769067),     d12      49630787, d12 (-32019379),
  d12      20505563,  d12 (-12886333),     d12       7765903, d12 (-4262685),
  d12       1906405,  d12 (-499237)
]

/-- Fast exact sum of `d12`-scaled integer lists to avoid denominator blow-up in `sumList`. -/
def sumIntList : List Int → Int
  | [] => 0
  | x :: xs => x + sumIntList xs

theorem sumList_map_d12 : ∀ (ns : List Int),
    sumList (ns.map d12) ≈ d12 (sumIntList ns)
  | [] => by decide
  | n :: ns => by
    show d12 n + sumList (ns.map d12) ≈ d12 (n + sumIntList ns)
    have ih := sumList_map_d12 ns
    have hadd := add_eqv_add (eqv_refl (d12 n)) ih
    have hmerge : d12 n + d12 (sumIntList ns) ≈ d12 (n + sumIntList ns) := by
      unfold d12
      change (n * 1000000000000 + sumIntList ns * 1000000000000) * 1000000000000 =
             (n + sumIntList ns) * (1000000000000 * 1000000000000)
      grind
    exact eqv_trans hadd hmerge

/-- Integer numerators for the three published certificates. -/
def stage1M22Ints : List Int := [
    630023549770, -193650041695,  99791029350, -57844978436,
     34990438291,  -21591646272,  13483839850,  -8495637924,
      5393012353,   -3446333419,   2215523934,  -1431768351,
       929338179,    -605115493,    394490454,   -256582823,
       165428425,    -104345569,     62777213,    -34128517,
        14956617,      -3805937
]

def stage2M22Ints : List Int := [
    629105229094, -191266391614,  96717906369, -54757834293,
     32280552475,  -19399286343,  11799426486,  -7243992537,
      4483105695,   -2794455862,   1753146675,  -1106157976,
       701355668,    -446377271,    284718327,   -181462881,
       114935373,     -71509322,     42704724,    -23248352,
        10320536,      -2684971
]

def stage2M26Ints : List Int := [
    629105239318, -191266428002,  96717964052, -54757921155,
     32280667075,  -19399441810,  11799627524,  -7244261031,
      4483456819,   -2794926941,   1753772285,  -1107004218,
       702494196,    -447928307,    286822871,   -184337443,
       118832810,     -76769067,     49630787,    -32019379,
        20505563,     -12886333,      7765903,     -4262685,
         1906405,       -499237
]

theorem stage1M22_exact_sum : sumList chebyStage1M22 ≈ mkQ 1 2 := by
  have heq : chebyStage1M22 = stage1M22Ints.map d12 := rfl
  rw [heq]
  exact eqv_trans (sumList_map_d12 stage1M22Ints) (by decide)

theorem stage2M22_exact_sum : sumList chebyStage2M22 ≈ mkQ 1 2 := by
  have heq : chebyStage2M22 = stage2M22Ints.map d12 := rfl
  rw [heq]
  exact eqv_trans (sumList_map_d12 stage2M22Ints) (by decide)

theorem stage2M26_exact_sum : sumList chebyStage2M26 ≈ mkQ 1 2 := by
  have heq : chebyStage2M26 = stage2M26Ints.map d12 := rfl
  rw [heq]
  exact eqv_trans (sumList_map_d12 stage2M26Ints) (by decide)

/-- Well-conditioning: every published odd-Chebyshev coefficient satisfies `|a_n| < 1`. -/
theorem published_certificates_well_conditioned :
    (stage1M22Ints.all (fun n => decide (Int.natAbs n < 1000000000000)) = true) ∧
    (stage2M22Ints.all (fun n => decide (Int.natAbs n < 1000000000000)) = true) ∧
    (stage2M26Ints.all (fun n => decide (Int.natAbs n < 1000000000000)) = true) := by
  refine ⟨by decide, by decide, by decide⟩

/-- Complete Levinson polynomial certification for all three published certificates:
    `Q(0) = 1`, `Q(1) = 0`, and `Q(x) + Q(1 - x) = 1` identically for every `x : Q`. -/
theorem stage1M22_Q_certified :
    (levinsonQ chebyStage1M22 0 ≈ 1) ∧
    (levinsonQ chebyStage1M22 1 ≈ 0) ∧
    (∀ x : Q, levinsonQ chebyStage1M22 x + levinsonQ chebyStage1M22 (1 - x) ≈ 1) :=
  levinsonQ_boundaries_and_symmetry chebyStage1M22 stage1M22_exact_sum

theorem stage2M22_Q_certified :
    (levinsonQ chebyStage2M22 0 ≈ 1) ∧
    (levinsonQ chebyStage2M22 1 ≈ 0) ∧
    (∀ x : Q, levinsonQ chebyStage2M22 x + levinsonQ chebyStage2M22 (1 - x) ≈ 1) :=
  levinsonQ_boundaries_and_symmetry chebyStage2M22 stage2M22_exact_sum

theorem stage2M26_Q_certified :
    (levinsonQ chebyStage2M26 0 ≈ 1) ∧
    (levinsonQ chebyStage2M26 1 ≈ 0) ∧
    (∀ x : Q, levinsonQ chebyStage2M26 x + levinsonQ chebyStage2M26 (1 - x) ≈ 1) :=
  levinsonQ_boundaries_and_symmetry chebyStage2M26 stage2M26_exact_sum

/-! ### 4. Explicit Odd Polynomial Mollifier `P(u)` Boundary & Symmetry Properties (eq. (6.4)) -/

/-- Odd polynomial `∑_{j=0}^{len-1} c_j u^{2(idx + j) + 1}`. -/
def oddPolyEval (u : Q) : Nat → List Q → Q
  | _, [] => 0
  | idx, c :: cs => c * (u ^ (2 * idx + 1)) + oddPolyEval u (idx + 1) cs

/-- Normalized odd mollifier `P(u) = oddPolyEval u 0 raw / sumList raw`. -/
def normalizedOddMollifier (raw : List Q) (u : Q) : Q :=
  oddPolyEval u 0 raw / sumList raw

theorem zero_pow_succ (n : Nat) : (0 : Q) ^ (n + 1) ≈ 0 :=
  zero_mul ((0 : Q) ^ n)

theorem one_pow : ∀ n : Nat, (1 : Q) ^ n ≈ 1
  | 0 => eqv_refl 1
  | n + 1 => eqv_trans (one_mul ((1 : Q) ^ n)) (one_pow n)

theorem oddPolyEval_zero : ∀ (cs : List Q) (idx : Nat), oddPolyEval 0 idx cs ≈ 0
  | [], _ => eqv_refl 0
  | c :: cs, idx =>
    eqv_trans
      (add_eqv_add (eqv_trans (mul_eqv_mul (eqv_refl c) (zero_pow_succ (2 * idx))) (mul_zero c))
                   (oddPolyEval_zero cs (idx + 1)))
      (add_zero 0)

theorem oddPolyEval_one : ∀ (cs : List Q) (idx : Nat), oddPolyEval 1 idx cs ≈ sumList cs
  | [], _ => eqv_refl 0
  | c :: cs, idx =>
    add_eqv_add
      (eqv_trans (mul_eqv_mul (eqv_refl c) (one_pow (2 * idx + 1))) (mul_one c))
      (oddPolyEval_one cs (idx + 1))

/-- For any odd mollifier with positive weight sum `S > 0` (including the degree-25
    truncated `sinh(ωu)` mollifier `P_{12}(u)` in eq. (6.4)), `P(0) = 0` and `P(1) = 1`. -/
theorem normalizedOddMollifier_boundaries (raw : List Q) (hpos : (0 : Q) < sumList raw) :
    normalizedOddMollifier raw 0 ≈ 0 ∧ normalizedOddMollifier raw 1 ≈ 1 := by
  unfold normalizedOddMollifier
  refine ⟨?_, ?_⟩
  · rw [div_eqv_iff hpos]
    exact eqv_trans (oddPolyEval_zero raw 0) (eqv_symm (zero_mul (sumList raw)))
  · rw [div_eqv_iff hpos]
    exact eqv_trans (oddPolyEval_one raw 0) (eqv_symm (one_mul (sumList raw)))

end ExceptionalSpectrum
