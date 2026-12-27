import WHTensorNorm.ChannelAndBounds

/-!
# Bipartite-Source Network Bound (§9) and Distributed Concurrence Inequalities (§10)

Formalizes the two quantum-information applications in Sections 9 and 10 of
*Exact Werner–Holevo Tensor-Power Norms and a Sharp Seven-Copy Tail*:
- **§9 Bipartite-Source Network Bound**:
  - Exact purity lower bound `∑_{i=0}^{d-1} p_i^2 ≥ 1 / d` for any probability distribution
    `∑_i p_i = 1` (via `fsum_cauchy_schwarz`).
  - Consequent subsystem bound `(1 - tr(ρ_i^2)) / 2 ≤ (d_i - 1) / (2 d_i)` and finite-product
    network bound `∏_i (1 - tr(ρ_i^2)) / 2 ≤ ∏_i (d_i - 1) / (2 d_i)`.
- **§10 Distributed Concurrence & Bloch-Sector Inequalities**:
  - Exact algebraic derivation for `n = 4`: under pure-state complementary-purity identities
    `C_0 = C_4` and `C_1 = C_3`, the four-copy bound `blochSum4 d S1 S2 S3 S4 ≤ 4 d^2 (d-1)^2`
    implies `S_3 ≥ (d - 1)(d - 3) S_1` (for all `d > 0`).
  - Exact algebraic derivation for `n = 6`: under pure-state complementary-purity identities
    `C_0 = C_6`, `C_1 = C_5`, `C_2 = C_4`, the six-copy bound
    `blochSum6 d S1 S2 S3 S4 S5 S6 ≤ 8 d^3 (d-1)^3` implies
    `(d - 1) S_3 + S_5 ≥ (d - 1)^2 (d^2 - 5) S_1` (for all `d > 0`).
  - Exact `n = 8` alternating Bloch-sector inequality:
    `∑_{j=0}^8 (-1)^j (d-1)^{8-j} S_j ≤ 16 d^4 (d - 1)^4`.

Zero Mathlib, zero external dependencies, standard Lean 4 axioms only.
-/

namespace WHTensorNorm

section NetworkBound

variable {K : Type} [OrderedField K]

/-- Finite product `∏_{i=0}^{n-1} f(i)` in an ordered field `K`. -/
def fprod : (n : Nat) → (Fin n → K) → K
  | 0,     _ => 1
  | n + 1, f => fprod n (fun i => f i.castSucc) * f (Fin.last n)

theorem fprod_nonneg {n : Nat} {f : Fin n → K} (hf : ∀ i, (0 : K) ≤ f i) :
    (0 : K) ≤ fprod n f := by
  induction n with
  | zero => exact OrderedField.zero_le_one
  | succ k ih =>
    unfold fprod
    exact OrderedField.mul_nonneg (ih (fun i => hf i.castSucc)) (hf (Fin.last k))

theorem fprod_le_fprod {n : Nat} {f g : Fin n → K}
    (hf : ∀ i, (0 : K) ≤ f i) (hfg : ∀ i, f i ≤ g i) :
    fprod n f ≤ fprod n g := by
  induction n with
  | zero => exact OrderedField.le_refl 1
  | succ k ih =>
    unfold fprod
    have h1 : fprod k (fun i => f i.castSucc) * f (Fin.last k) ≤
        fprod k (fun i => g i.castSucc) * f (Fin.last k) :=
      OrderedField.mul_le_mul_of_nonneg_right
        (ih (fun i => hf i.castSucc) (fun i => hfg i.castSucc)) (hf (Fin.last k))
    have hg_nn : ∀ i, (0 : K) ≤ g i := fun i => OrderedField.le_trans (hf i) (hfg i)
    have h2 : fprod k (fun i => g i.castSucc) * f (Fin.last k) ≤
        fprod k (fun i => g i.castSucc) * g (Fin.last k) :=
      OrderedField.mul_le_mul_of_nonneg_left (hfg (Fin.last k))
        (fprod_nonneg (fun i => hg_nn i.castSucc))
    exact OrderedField.le_trans h1 h2

/-- **Purity Lower Bound (§9)**: For any probability distribution `p : Fin d → K`
with `∑_i p_i = 1` and `d ≥ 1`, `∑_i p_i^2 ≥ 1 / d`. -/
theorem purity_lower_bound {d : Nat} (hd : 1 ≤ d) (p : Fin d → K)
    (hsum : OrderedField.fsum d p = 1) :
    (1 : K) / OrderedField.ofNat K d ≤ OrderedField.fsum d (fun i => p i * p i) := by
  have hd_pos : (0 : K) < OrderedField.ofNat K d := OrderedField.ofNat_pos (by omega)
  rw [OrderedField.div_le_iff hd_pos, OrderedField.mul_comm]
  have hCS := fsum_cauchy_schwarz (fun _ : Fin d => (1 : K)) p
  have h1 : OrderedField.fsum d (fun i => (1 : K) * p i) = 1 := by
    rw [OrderedField.fsum_congr (fun i => OrderedField.one_mul' (p i)), hsum]
  have h2 : OrderedField.fsum d (fun _ : Fin d => (1 : K) * 1) = OrderedField.ofNat K d := by
    rw [OrderedField.fsum_congr (fun _ => OrderedField.mul_one (1 : K)),
        OrderedField.fsum_const, OrderedField.mul_one]
  rw [h1, h2, OrderedField.mul_one] at hCS
  exact hCS

/-- **Single-Subsystem Antisymmetric Margin Bound (§9)**:
If `tr(ρ^2) ≥ 1 / d`, then `(1 - tr(ρ^2)) / 2 ≤ (d - 1) / (2 d)`. -/
theorem subsystem_antisym_margin_bound {d : Nat} (hd : 2 ≤ d) {purity : K}
    (hp : (1 : K) / OrderedField.ofNat K d ≤ purity) :
    (1 - purity) / OrderedField.ofNat K 2 ≤
      OrderedField.ofNat K (d - 1) / (OrderedField.ofNat K 2 * OrderedField.ofNat K d) := by
  have hd_pos : (0 : K) < OrderedField.ofNat K d := OrderedField.ofNat_pos (by omega)
  have hd_ne : OrderedField.ofNat K d ≠ 0 := OrderedField.ne_of_gt hd_pos
  have h2_pos : (0 : K) < OrderedField.ofNat K 2 := OrderedField.ofNat_pos (by omega)
  have h2_ne : OrderedField.ofNat K 2 ≠ 0 := OrderedField.ne_of_gt h2_pos
  have h1 : 1 - purity ≤ 1 - (1 : K) / OrderedField.ofNat K d := by
    rw [OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg]
    exact OrderedField.add_le_add_left 1 (OrderedField.neg_le_neg hp)
  have hdiv := OrderedField.div_le_div_of_nonneg_right h1 h2_pos
  have hrhs : (1 - (1 : K) / OrderedField.ofNat K d) / OrderedField.ofNat K 2 =
      OrderedField.ofNat K (d - 1) / (OrderedField.ofNat K 2 * OrderedField.ofNat K d) := by
    rw [OrderedField.div_eq_div_iff h2_ne (OrderedField.mul_ne_zero h2_ne hd_ne)]
    have hd1 : OrderedField.ofNat K (d - 1) = OrderedField.ofNat K d - 1 := by
      rw [OrderedField.ofNat_sub (by omega), OrderedField.ofNat_one]
    rw [hd1, OrderedField.sub_mul, OrderedField.one_mul', OrderedField.sub_mul, OrderedField.one_mul']
    have hcancel : (1 : K) / OrderedField.ofNat K d * (OrderedField.ofNat K 2 * OrderedField.ofNat K d) =
        OrderedField.ofNat K 2 := by
      calc
        (1 : K) / OrderedField.ofNat K d * (OrderedField.ofNat K 2 * OrderedField.ofNat K d)
            = ((1 : K) / OrderedField.ofNat K d * OrderedField.ofNat K d) * OrderedField.ofNat K 2 := by ac_rfl
        _ = 1 * OrderedField.ofNat K 2 := by rw [OrderedField.div_mul_cancel hd_ne]
        _ = OrderedField.ofNat K 2 := OrderedField.one_mul' _
    rw [hcancel, OrderedField.mul_comm (OrderedField.ofNat K 2) (OrderedField.ofNat K d)]
  rw [← hrhs]
  exact hdiv

/-- **Bipartite-Source Network Product Bound (§9)**:
For an `n`-party network with subsystem dimensions `dims i ≥ 2` and purities
`1 / dims i ≤ purity i ≤ 1`,
`∏_i (1 - purity i) / 2 ≤ ∏_i (dims i - 1) / (2 · dims i)`. -/
theorem bipartite_network_product_bound {n : Nat} (dims : Fin n → Nat)
    (hdims : ∀ i, 2 ≤ dims i) (purity : Fin n → K)
    (hp_low : ∀ i, (1 : K) / OrderedField.ofNat K (dims i) ≤ purity i)
    (hp_hi : ∀ i, purity i ≤ 1) :
    fprod n (fun i => (1 - purity i) / OrderedField.ofNat K 2) ≤
      fprod n (fun i => OrderedField.ofNat K (dims i - 1) /
        (OrderedField.ofNat K 2 * OrderedField.ofNat K (dims i))) := by
  have h2_pos : (0 : K) < OrderedField.ofNat K 2 := OrderedField.ofNat_pos (by omega)
  apply fprod_le_fprod
  · intro i
    exact OrderedField.div_nonneg (OrderedField.sub_nonneg.mpr (hp_hi i)) h2_pos
  · intro i
    exact subsystem_antisym_margin_bound (hdims i) (hp_low i)

end NetworkBound

/-! ## Exact Univariate Integer Polynomial Evaluator (for §10 Coefficient Identities) -/

section PolyInt

variable {K : Type} [OrderedField K]

/-- Evaluate a univariate integer polynomial (stored low-degree first: `[a_0, a_1, …]`) at `x : K`. -/
def evalPoly (K : Type) [OrderedField K] : List Int → K → K
  | [], _ => 0
  | a :: ps, x => OrderedField.ofInt K a + x * evalPoly K ps x

/-- Coefficientwise addition of integer polynomials. -/
def polyAdd : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: ps, b :: qs => (a + b) :: polyAdd ps qs

/-- Negation of an integer polynomial. -/
def polyNeg : List Int → List Int
  | [] => []
  | a :: ps => (-a) :: polyNeg ps

/-- Subtraction of integer polynomials. -/
def polySub (p q : List Int) : List Int := polyAdd p (polyNeg q)

/-- Scalar multiplication of an integer polynomial. -/
def polyScale (c : Int) : List Int → List Int
  | [] => []
  | a :: ps => (c * a) :: polyScale c ps

/-- Multiplication of integer polynomials. -/
def polyMul : List Int → List Int → List Int
  | [], _ => []
  | a :: ps, q => polyAdd (polyScale a q) (0 :: polyMul ps q)

/-- Check whether every coefficient of a polynomial is zero. -/
def polyIsZero : List Int → Bool
  | [] => true
  | a :: ps => (a == 0) && polyIsZero ps

theorem evalPoly_add (p q : List Int) (x : K) :
    evalPoly K (polyAdd p q) x = evalPoly K p x + evalPoly K q x := by
  induction p generalizing q with
  | nil => simp [polyAdd, evalPoly, OrderedField.zero_add']
  | cons a ps ih =>
    cases q with
    | nil => simp [polyAdd, evalPoly, OrderedField.add_zero]
    | cons b qs =>
      simp only [polyAdd, evalPoly, ofInt_add, ih qs, OrderedField.left_distrib]
      ac_rfl

theorem evalPoly_neg (p : List Int) (x : K) :
    evalPoly K (polyNeg p) x = -(evalPoly K p x) := by
  induction p with
  | nil => simp [polyNeg, evalPoly, OrderedField.neg_zero]
  | cons a ps ih =>
    simp only [polyNeg, evalPoly, ofInt_neg, ih, OrderedField.mul_neg, OrderedField.neg_add]

theorem evalPoly_sub (p q : List Int) (x : K) :
    evalPoly K (polySub p q) x = evalPoly K p x - evalPoly K q x := by
  rw [polySub, evalPoly_add, evalPoly_neg, OrderedField.sub_eq_add_neg]

theorem evalPoly_scale (c : Int) (q : List Int) (x : K) :
    evalPoly K (polyScale c q) x = OrderedField.ofInt K c * evalPoly K q x := by
  induction q with
  | nil => simp [polyScale, evalPoly, OrderedField.mul_zero]
  | cons b qs ih =>
    simp only [polyScale, evalPoly, ofInt_mul, ih, OrderedField.left_distrib]
    have hcomm : x * (OrderedField.ofInt K c * evalPoly K qs x) =
        OrderedField.ofInt K c * (x * evalPoly K qs x) := by ac_rfl
    rw [hcomm]

theorem evalPoly_mul (p q : List Int) (x : K) :
    evalPoly K (polyMul p q) x = evalPoly K p x * evalPoly K q x := by
  induction p with
  | nil => simp [polyMul, evalPoly, OrderedField.zero_mul]
  | cons a ps ih =>
    simp only [polyMul, evalPoly_add, evalPoly_scale, evalPoly, ofInt_zero,
      OrderedField.zero_add', ih, OrderedField.right_distrib, OrderedField.mul_assoc]

theorem evalPoly_eq_zero_of_isZero {p : List Int} (h : polyIsZero p = true) (x : K) :
    evalPoly K p x = 0 := by
  induction p with
  | nil => rfl
  | cons a ps ih =>
    simp only [polyIsZero, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨ha, hps⟩
    simp only [evalPoly, ha, ofInt_zero, ih hps, OrderedField.mul_zero, OrderedField.add_zero]

theorem evalPoly_eq_of_sub_isZero {p q : List Int} (h : polyIsZero (polySub p q) = true) (x : K) :
    evalPoly K p x = evalPoly K q x := by
  have hz := evalPoly_eq_zero_of_isZero (K := K) h x
  rw [evalPoly_sub] at hz
  have h1 := congrArg (· + evalPoly K q x) hz
  rw [OrderedField.sub_eq_add_neg, OrderedField.add_assoc, OrderedField.neg_add_cancel,
      OrderedField.add_zero, OrderedField.zero_add'] at h1
  exact h1

/-- Helper: `evalPoly K [0, 1] x = x`. -/
theorem evalPoly_X (x : K) : evalPoly K [0, 1] x = x := by
  simp [evalPoly, ofInt_zero, ofInt_one, OrderedField.zero_add', OrderedField.mul_zero,
    OrderedField.add_zero, OrderedField.mul_one]

/-- Helper: `evalPoly K [-1, 1] x = x - 1`. -/
theorem evalPoly_Xm1 (x : K) : evalPoly K [-1, 1] x = x - 1 := by
  simp only [evalPoly, ofInt_neg, ofInt_one, OrderedField.mul_zero, OrderedField.add_zero,
    OrderedField.mul_one, OrderedField.sub_eq_add_neg]
  rw [OrderedField.add_comm]

/-- Helper: `evalPoly K [c] x = ofInt K c`. -/
theorem evalPoly_const (c : Int) (x : K) : evalPoly K [c] x = OrderedField.ofInt K c := by
  simp [evalPoly, OrderedField.mul_zero, OrderedField.add_zero]

/-- Power of a polynomial. -/
def polyPow (p : List Int) : Nat → List Int
  | 0     => [1]
  | n + 1 => polyMul (polyPow p n) p

theorem evalPoly_pow (p : List Int) (n : Nat) (x : K) :
    evalPoly K (polyPow p n) x = powK (evalPoly K p x) n := by
  induction n with
  | zero => simp [polyPow, evalPoly, ofInt_one, OrderedField.mul_zero, OrderedField.add_zero, powK_zero]
  | succ k ih => rw [polyPow, evalPoly_mul, ih, powK_succ]

end PolyInt

/-! ## Distributed Concurrence & Bloch-Sector Inequalities (§10) -/

section DistributedConcurrence

variable {K : Type} [OrderedField K]

/-- Exact four-copy Bloch-sector alternating sum `E_4(d, S) = ∑_{j=0}^4 (-1)^j (d-1)^{4-j} S_j`
(with `S_0 = 1`), scaled by `d^4`. -/
def blochSum4 (d : K) (S1 S2 S3 S4 : K) : K :=
  powK (d - 1) 4 - powK (d - 1) 3 * S1 + powK (d - 1) 2 * S2 - (d - 1) * S3 + S4

/-- **Four-Copy Bloch-Sector Concurrence Inequality (§10, Theorem 2 Corollary)**:
For any pure `4`-qudit state (`d > 0`), the two complementary-purity identities
- `C_0 = C_4`: `1 + S1 + S2 + S3 + S4 = d^4`,
- `C_1 = C_3`: `d^2 (4 + S1) = 4 + 3 S1 + 2 S2 + S3`,
together with the four-copy bound `blochSum4 d S1 S2 S3 S4 ≤ 4 d^2 (d - 1)^2`
imply the exact odd-sector inequality `S3 ≥ (d - 1)(d - 3) S1`! -/
theorem concurrence_n4_bloch_inequality {d S1 S2 S3 S4 : K}
    (hd : (0 : K) < d)
    (hC04 : 1 + S1 + S2 + S3 + S4 = powK d 4)
    (hC13 : powK d 2 * (OrderedField.ofNat K 4 + S1) =
            OrderedField.ofNat K 4 + OrderedField.ofNat K 3 * S1 +
            OrderedField.ofNat K 2 * S2 + S3)
    (hBound : blochSum4 d S1 S2 S3 S4 ≤
              OrderedField.ofNat K 4 * powK d 2 * powK (d - 1) 2) :
    (d - 1) * (d - OrderedField.ofNat K 3) * S1 ≤ S3 := by
  have h2_pos : (0 : K) < OrderedField.ofNat K 2 := OrderedField.ofNat_pos (by omega)
  -- Define the two zero residuals from complementary purity
  let E0 : K := 1 + S1 + S2 + S3 + S4 - powK d 4
  let E1 : K := OrderedField.ofNat K 4 + OrderedField.ofNat K 3 * S1 +
                OrderedField.ofNat K 2 * S2 + S3 - powK d 2 * (OrderedField.ofNat K 4 + S1)
  have hE0 : E0 = 0 := by
    dsimp only [E0]; rw [hC04, OrderedField.sub_self]
  have hE1 : E1 = 0 := by
    dsimp only [E1]; rw [hC13, OrderedField.sub_self]
  -- Exact polynomial linear combination:
  --   2 * (4 d^2 (d - 1)^2 - blochSum4) + 2 * E0 + (d^2 - 2 d) * E1
  --   = d^2 * (S3 - (d - 1) (d - 3) S1)
  have h_comb :
      OrderedField.ofNat K 2 * (OrderedField.ofNat K 4 * powK d 2 * powK (d - 1) 2 -
        blochSum4 d S1 S2 S3 S4) +
      OrderedField.ofNat K 2 * E0 +
      (powK d 2 - OrderedField.ofNat K 2 * d) * E1 =
      powK d 2 * (S3 - (d - 1) * (d - OrderedField.ofNat K 3) * S1) := by
    -- Match coefficients of 1, S1, S2, S3, S4 using evalPoly
    let pX : List Int := [0, 1]
    let pXm1 : List Int := [-1, 1]
    let pM : List Int := [0, -2, 1] -- d^2 - 2d
    have hpX : evalPoly K pX d = d := evalPoly_X d
    have hpXm1 : evalPoly K pXm1 d = d - 1 := evalPoly_Xm1 d
    have hM : powK d 2 - OrderedField.ofNat K 2 * d = evalPoly K pM d := by
      have := evalPoly_eq_of_sub_isZero (K := K) (p := polySub (polyPow pX 2) (polyMul [2] pX)) (q := pM) (by decide) d
      simp only [evalPoly_sub, evalPoly_pow, evalPoly_mul, hpX, evalPoly_const] at this
      exact this
    have hc0 :
        OrderedField.ofNat K 2 * (OrderedField.ofNat K 4 * powK d 2 * powK (d - 1) 2 - powK (d - 1) 4) +
        OrderedField.ofNat K 2 * (1 - powK d 4) +
        (powK d 2 - OrderedField.ofNat K 2 * d) * (OrderedField.ofNat K 4 - powK d 2 * OrderedField.ofNat K 4) = 0 := by
      have hz := evalPoly_eq_zero_of_isZero (K := K) (p :=
        polyAdd
          (polyAdd
            (polyMul [2] (polySub (polyMul (polyMul [4] (polyPow pX 2)) (polyPow pXm1 2)) (polyPow pXm1 4)))
            (polyMul [2] (polySub [1] (polyPow pX 4))))
          (polyMul pM (polySub [4] (polyMul (polyPow pX 2) [4])))) (by decide) d
      simp only [evalPoly_add, evalPoly_mul, evalPoly_sub, evalPoly_pow, hpX,
        hpXm1, evalPoly_const, ofInt_one] at hz
      rw [← hM] at hz
      exact hz
    have hc1 :
        OrderedField.ofNat K 2 * powK (d - 1) 3 +
        OrderedField.ofNat K 2 +
        (powK d 2 - OrderedField.ofNat K 2 * d) * (OrderedField.ofNat K 3 - powK d 2) =
        -(powK d 2 * ((d - 1) * (d - OrderedField.ofNat K 3))) := by
      have heq := evalPoly_eq_of_sub_isZero (K := K)
        (p := polyAdd (polyAdd (polyMul [2] (polyPow pXm1 3)) [2])
                (polyMul pM (polySub [3] (polyPow pX 2))))
        (q := polyNeg (polyMul (polyPow pX 2) (polyMul pXm1 (polySub pX [3])))) (by decide) d
      simp only [evalPoly_add, evalPoly_mul, evalPoly_sub, evalPoly_neg, evalPoly_pow,
        hpX, hpXm1, evalPoly_const] at heq
      rw [← hM] at heq
      exact heq
    have hc2 :
        -(OrderedField.ofNat K 2 * powK (d - 1) 2) +
        OrderedField.ofNat K 2 +
        (powK d 2 - OrderedField.ofNat K 2 * d) * OrderedField.ofNat K 2 = 0 := by
      have hz := evalPoly_eq_zero_of_isZero (K := K)
        (p := polyAdd (polyAdd (polyNeg (polyMul [2] (polyPow pXm1 2))) [2])
                (polyMul pM [2])) (by decide) d
      simp only [evalPoly_add, evalPoly_mul, evalPoly_neg, evalPoly_pow,
        hpXm1, evalPoly_const] at hz
      rw [← hM] at hz
      exact hz
    have hc3 :
        OrderedField.ofNat K 2 * (d - 1) +
        OrderedField.ofNat K 2 +
        (powK d 2 - OrderedField.ofNat K 2 * d) = powK d 2 := by
      have heq := evalPoly_eq_of_sub_isZero (K := K)
        (p := polyAdd (polyAdd (polyMul [2] pXm1) [2]) pM)
        (q := polyPow pX 2) (by decide) d
      simp only [evalPoly_add, evalPoly_mul, evalPoly_pow, hpX, hpXm1,
        evalPoly_const] at heq
      rw [← hM] at heq
      exact heq
    have hc4 : -(OrderedField.ofNat K 2) + OrderedField.ofNat K 2 = (0 : K) :=
      OrderedField.neg_add_cancel _
    -- Assemble by grouping terms in 1, S1, S2, S3, S4
    dsimp only [blochSum4, E0, E1]
    have hgroup :
        OrderedField.ofNat K 2 *
          (OrderedField.ofNat K 4 * powK d 2 * powK (d - 1) 2 -
            (powK (d - 1) 4 - powK (d - 1) 3 * S1 + powK (d - 1) 2 * S2 - (d - 1) * S3 + S4)) +
        OrderedField.ofNat K 2 * (1 + S1 + S2 + S3 + S4 - powK d 4) +
        (powK d 2 - OrderedField.ofNat K 2 * d) *
          (OrderedField.ofNat K 4 + OrderedField.ofNat K 3 * S1 + OrderedField.ofNat K 2 * S2 + S3 -
            powK d 2 * (OrderedField.ofNat K 4 + S1)) =
        (OrderedField.ofNat K 2 * (OrderedField.ofNat K 4 * powK d 2 * powK (d - 1) 2 - powK (d - 1) 4) +
         OrderedField.ofNat K 2 * (1 - powK d 4) +
         (powK d 2 - OrderedField.ofNat K 2 * d) * (OrderedField.ofNat K 4 - powK d 2 * OrderedField.ofNat K 4)) +
        (OrderedField.ofNat K 2 * powK (d - 1) 3 + OrderedField.ofNat K 2 +
          (powK d 2 - OrderedField.ofNat K 2 * d) * (OrderedField.ofNat K 3 - powK d 2)) * S1 +
        (-(OrderedField.ofNat K 2 * powK (d - 1) 2) + OrderedField.ofNat K 2 +
          (powK d 2 - OrderedField.ofNat K 2 * d) * OrderedField.ofNat K 2) * S2 +
        (OrderedField.ofNat K 2 * (d - 1) + OrderedField.ofNat K 2 +
          (powK d 2 - OrderedField.ofNat K 2 * d)) * S3 +
        (-(OrderedField.ofNat K 2) + OrderedField.ofNat K 2) * S4 := by
      simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, OrderedField.right_distrib,
        OrderedField.neg_add, OrderedField.mul_neg, OrderedField.neg_mul, OrderedField.neg_neg,
        OrderedField.mul_one, OrderedField.one_mul', OrderedField.mul_assoc]
      ac_rfl
    rw [hgroup, hc0, hc1, hc2, hc3, hc4]
    simp only [OrderedField.zero_add', OrderedField.zero_mul, OrderedField.add_zero]
    simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, OrderedField.right_distrib,
      OrderedField.mul_neg, OrderedField.neg_mul, OrderedField.mul_assoc]
    ac_rfl
  rw [hE0, hE1, OrderedField.mul_zero, OrderedField.mul_zero,
      OrderedField.add_zero, OrderedField.add_zero] at h_comb
  have hnn : (0 : K) ≤ powK d 2 * (S3 - (d - 1) * (d - OrderedField.ofNat K 3) * S1) := by
    rw [← h_comb]
    exact OrderedField.mul_nonneg (OrderedField.le_of_lt h2_pos) (OrderedField.sub_nonneg.mpr hBound)
  have hd2_pos : (0 : K) < powK d 2 := powK_pos hd 2
  cases OrderedField.le_total (0 : K) (S3 - (d - 1) * (d - OrderedField.ofNat K 3) * S1) with
  | inl h => exact OrderedField.sub_nonneg.mp h
  | inr h =>
    have hle0 : powK d 2 * (S3 - (d - 1) * (d - OrderedField.ofNat K 3) * S1) ≤ 0 := by
      have := OrderedField.mul_le_mul_of_nonneg_left h (OrderedField.le_of_lt hd2_pos)
      rw [OrderedField.mul_zero] at this; exact this
    have hzero := OrderedField.le_antisymm hle0 hnn
    cases OrderedField.mul_eq_zero_iff.mp hzero with
    | inl hd0 => exact False.elim (OrderedField.ne_of_gt hd2_pos hd0)
    | inr h0 => exact OrderedField.sub_nonneg.mp (by rw [h0]; exact OrderedField.le_refl 0)

/-- Exact six-copy Bloch-sector alternating sum `E_6(d, S) = ∑_{j=0}^6 (-1)^j (d-1)^{6-j} S_j`
(with `S_0 = 1`), scaled by `d^6`. -/
def blochSum6 (d : K) (S1 S2 S3 S4 S5 S6 : K) : K :=
  powK (d - 1) 6 - powK (d - 1) 5 * S1 + powK (d - 1) 4 * S2 -
  powK (d - 1) 3 * S3 + powK (d - 1) 2 * S4 - (d - 1) * S5 + S6

/-- **Six-Copy Bloch-Sector Concurrence Inequality (§10, Theorem 4 Corollary)**:
For any pure `6`-qudit state (`d > 0`), the three complementary-purity identities
- `C_0 = C_6`: `1 + S1 + S2 + S3 + S4 + S5 + S6 = d^6`,
- `C_1 = C_5`: `d^4 (6 + S1) = 6 + 5 S1 + 4 S2 + 3 S3 + 2 S4 + S5`,
- `C_2 = C_4`: `d^2 (15 + 5 S1 + S2) = 15 + 10 S1 + 6 S2 + 3 S3 + S4`,
together with the six-copy bound `blochSum6 d S1 S2 S3 S4 S5 S6 ≤ 8 d^3 (d - 1)^3`
imply the exact odd-sector inequality `(d - 1) S3 + S5 ≥ (d - 1)^2 (d^2 - 5) S1`! -/
theorem concurrence_n6_bloch_inequality {d S1 S2 S3 S4 S5 S6 : K}
    (hd : (0 : K) < d)
    (hC06 : 1 + S1 + S2 + S3 + S4 + S5 + S6 = powK d 6)
    (hC15 : powK d 4 * (OrderedField.ofNat K 6 + S1) =
            OrderedField.ofNat K 6 + OrderedField.ofNat K 5 * S1 +
            OrderedField.ofNat K 4 * S2 + OrderedField.ofNat K 3 * S3 +
            OrderedField.ofNat K 2 * S4 + S5)
    (hC24 : powK d 2 * (OrderedField.ofNat K 15 + OrderedField.ofNat K 5 * S1 + S2) =
            OrderedField.ofNat K 15 + OrderedField.ofNat K 10 * S1 +
            OrderedField.ofNat K 6 * S2 + OrderedField.ofNat K 3 * S3 + S4)
    (hBound : blochSum6 d S1 S2 S3 S4 S5 S6 ≤
              OrderedField.ofNat K 8 * powK d 3 * powK (d - 1) 3) :
    powK (d - 1) 2 * (powK d 2 - OrderedField.ofNat K 5) * S1 ≤ (d - 1) * S3 + S5 := by
  have h2_pos : (0 : K) < OrderedField.ofNat K 2 := OrderedField.ofNat_pos (by omega)
  have hdp2_pos : (0 : K) < d + OrderedField.ofNat K 2 := by
    have := OrderedField.add_le_add_left d (OrderedField.le_of_lt h2_pos)
    rw [OrderedField.add_zero] at this
    exact OrderedField.lt_of_lt_of_le hd this
  let E0 : K := 1 + S1 + S2 + S3 + S4 + S5 + S6 - powK d 6
  let E1 : K := OrderedField.ofNat K 6 + OrderedField.ofNat K 5 * S1 +
                OrderedField.ofNat K 4 * S2 + OrderedField.ofNat K 3 * S3 +
                OrderedField.ofNat K 2 * S4 + S5 - powK d 4 * (OrderedField.ofNat K 6 + S1)
  let E2 : K := OrderedField.ofNat K 15 + OrderedField.ofNat K 10 * S1 +
                OrderedField.ofNat K 6 * S2 + OrderedField.ofNat K 3 * S3 + S4 -
                powK d 2 * (OrderedField.ofNat K 15 + OrderedField.ofNat K 5 * S1 + S2)
  have hE0 : E0 = 0 := by dsimp only [E0]; rw [hC06, OrderedField.sub_self]
  have hE1 : E1 = 0 := by dsimp only [E1]; rw [hC15, OrderedField.sub_self]
  have hE2 : E2 = 0 := by dsimp only [E2]; rw [hC24, OrderedField.sub_self]
  let A : K := d + OrderedField.ofNat K 2
  let B : K := d * (d - OrderedField.ofNat K 2) * (d + 1)
  let C : K := -(powK d 2 * (d - OrderedField.ofNat K 2))
  -- Exact polynomial combination:
  --   A * (8 d^3 (d - 1)^3 - blochSum6) + A * E0 + B * E1 + C * E2
  --   = d^3 * ((d - 1) S3 + S5 - (d - 1)^2 (d^2 - 5) S1)
  have h_comb :
      A * (OrderedField.ofNat K 8 * powK d 3 * powK (d - 1) 3 - blochSum6 d S1 S2 S3 S4 S5 S6) +
      A * E0 + B * E1 + C * E2 =
      powK d 3 * ((d - 1) * S3 + S5 - powK (d - 1) 2 * (powK d 2 - OrderedField.ofNat K 5) * S1) := by
    let pX : List Int := [0, 1]
    let pXm1 : List Int := [-1, 1]
    let pA : List Int := [2, 1]
    let pB : List Int := polyMul (polyMul pX (polySub pX [2])) [1, 1]
    let pC : List Int := polyNeg (polyMul (polyPow pX 2) (polySub pX [2]))
    have hpX : evalPoly K pX d = d := evalPoly_X d
    have hpXm1 : evalPoly K pXm1 d = d - 1 := evalPoly_Xm1 d
    have hA : A = evalPoly K pA d := by
      simp only [A, pA, evalPoly, ofInt_one, OrderedField.mul_zero, OrderedField.add_zero,
        OrderedField.mul_one]
      exact OrderedField.add_comm d (OrderedField.ofNat K 2)
    have hB : B = evalPoly K pB d := by
      simp only [B, pB, evalPoly_mul, evalPoly_sub, hpX, evalPoly, ofInt_one,
        OrderedField.mul_zero, OrderedField.add_zero, OrderedField.mul_one]
      have h1 : (1 : K) + d = d + 1 := OrderedField.add_comm 1 d
      rw [h1]
      rfl
    have hC : C = evalPoly K pC d := by
      simp only [C, pC, evalPoly_neg, evalPoly_mul, evalPoly_sub, evalPoly_pow,
        hpX, evalPoly_const]
      rfl
    -- Coefficient of 1
    have hc0 :
        A * (OrderedField.ofNat K 8 * powK d 3 * powK (d - 1) 3 - powK (d - 1) 6) +
        A * (1 - powK d 6) +
        B * (OrderedField.ofNat K 6 - powK d 4 * OrderedField.ofNat K 6) +
        C * (OrderedField.ofNat K 15 - powK d 2 * OrderedField.ofNat K 15) = 0 := by
      have hz := evalPoly_eq_zero_of_isZero (K := K) (p :=
        polyAdd (polyAdd (polyAdd
          (polyMul pA (polySub (polyMul (polyMul [8] (polyPow pX 3)) (polyPow pXm1 3)) (polyPow pXm1 6)))
          (polyMul pA (polySub [1] (polyPow pX 6))))
          (polyMul pB (polySub [6] (polyMul (polyPow pX 4) [6]))))
          (polyMul pC (polySub [15] (polyMul (polyPow pX 2) [15])))) (by decide) d
      simp only [evalPoly_add, evalPoly_mul, evalPoly_sub, evalPoly_pow, hpX,
        hpXm1, evalPoly_const, ofInt_one] at hz
      rw [← hA, ← hB, ← hC] at hz
      exact hz
    -- Coefficient of S1
    have hc1 :
        A * powK (d - 1) 5 + A +
        B * (OrderedField.ofNat K 5 - powK d 4) +
        C * (OrderedField.ofNat K 10 - powK d 2 * OrderedField.ofNat K 5) =
        -(powK d 3 * (powK (d - 1) 2 * (powK d 2 - OrderedField.ofNat K 5))) := by
      have heq := evalPoly_eq_of_sub_isZero (K := K)
        (p := polyAdd (polyAdd (polyAdd (polyMul pA (polyPow pXm1 5)) pA)
                (polyMul pB (polySub [5] (polyPow pX 4))))
                (polyMul pC (polySub [10] (polyMul (polyPow pX 2) [5]))))
        (q := polyNeg (polyMul (polyPow pX 3) (polyMul (polyPow pXm1 2) (polySub (polyPow pX 2) [5]))))
        (by decide) d
      simp only [evalPoly_add, evalPoly_mul, evalPoly_sub, evalPoly_neg, evalPoly_pow,
        hpX, hpXm1, evalPoly_const] at heq
      rw [← hA, ← hB, ← hC] at heq
      exact heq
    -- Coefficient of S2
    have hc2 :
        -(A * powK (d - 1) 4) + A +
        B * OrderedField.ofNat K 4 +
        C * (OrderedField.ofNat K 6 - powK d 2) = 0 := by
      have hz := evalPoly_eq_zero_of_isZero (K := K)
        (p := polyAdd (polyAdd (polyAdd (polyNeg (polyMul pA (polyPow pXm1 4))) pA)
                (polyMul pB [4]))
                (polyMul pC (polySub [6] (polyPow pX 2)))) (by decide) d
      simp only [evalPoly_add, evalPoly_mul, evalPoly_sub, evalPoly_neg, evalPoly_pow,
        hpX, hpXm1, evalPoly_const] at hz
      rw [← hA, ← hB, ← hC] at hz
      exact hz
    -- Coefficient of S3
    have hc3 :
        A * powK (d - 1) 3 + A +
        B * OrderedField.ofNat K 3 +
        C * OrderedField.ofNat K 3 = powK d 3 * (d - 1) := by
      have heq := evalPoly_eq_of_sub_isZero (K := K)
        (p := polyAdd (polyAdd (polyAdd (polyMul pA (polyPow pXm1 3)) pA)
                (polyMul pB [3]))
                (polyMul pC [3]))
        (q := polyMul (polyPow pX 3) pXm1) (by decide) d
      simp only [evalPoly_add, evalPoly_mul, evalPoly_pow, hpX, hpXm1,
        evalPoly_const] at heq
      rw [← hA, ← hB, ← hC] at heq
      exact heq
    -- Coefficient of S4
    have hc4 :
        -(A * powK (d - 1) 2) + A + B * OrderedField.ofNat K 2 + C = 0 := by
      have hz := evalPoly_eq_zero_of_isZero (K := K)
        (p := polyAdd (polyAdd (polyAdd (polyNeg (polyMul pA (polyPow pXm1 2))) pA)
                (polyMul pB [2])) pC) (by decide) d
      simp only [evalPoly_add, evalPoly_mul, evalPoly_neg, evalPoly_pow,
        hpXm1, evalPoly_const] at hz
      rw [← hA, ← hB, ← hC] at hz
      exact hz
    -- Coefficient of S5
    have hc5 : A * (d - 1) + A + B = powK d 3 := by
      have heq := evalPoly_eq_of_sub_isZero (K := K)
        (p := polyAdd (polyAdd (polyMul pA pXm1) pA) pB)
        (q := polyPow pX 3) (by decide) d
      simp only [evalPoly_add, evalPoly_mul, evalPoly_pow, hpX, hpXm1] at heq
      rw [← hA, ← hB] at heq
      exact heq
    -- Coefficient of S6
    have hc6 : -A + A = (0 : K) := OrderedField.neg_add_cancel A
    -- Group terms by 1, S1, S2, S3, S4, S5, S6
    dsimp only [blochSum6, E0, E1, E2]
    have hgroup :
        A * (OrderedField.ofNat K 8 * powK d 3 * powK (d - 1) 3 -
          (powK (d - 1) 6 - powK (d - 1) 5 * S1 + powK (d - 1) 4 * S2 -
           powK (d - 1) 3 * S3 + powK (d - 1) 2 * S4 - (d - 1) * S5 + S6)) +
        A * (1 + S1 + S2 + S3 + S4 + S5 + S6 - powK d 6) +
        B * (OrderedField.ofNat K 6 + OrderedField.ofNat K 5 * S1 +
             OrderedField.ofNat K 4 * S2 + OrderedField.ofNat K 3 * S3 +
             OrderedField.ofNat K 2 * S4 + S5 - powK d 4 * (OrderedField.ofNat K 6 + S1)) +
        C * (OrderedField.ofNat K 15 + OrderedField.ofNat K 10 * S1 +
             OrderedField.ofNat K 6 * S2 + OrderedField.ofNat K 3 * S3 + S4 -
             powK d 2 * (OrderedField.ofNat K 15 + OrderedField.ofNat K 5 * S1 + S2)) =
        (A * (OrderedField.ofNat K 8 * powK d 3 * powK (d - 1) 3 - powK (d - 1) 6) +
         A * (1 - powK d 6) +
         B * (OrderedField.ofNat K 6 - powK d 4 * OrderedField.ofNat K 6) +
         C * (OrderedField.ofNat K 15 - powK d 2 * OrderedField.ofNat K 15)) +
        (A * powK (d - 1) 5 + A + B * (OrderedField.ofNat K 5 - powK d 4) +
         C * (OrderedField.ofNat K 10 - powK d 2 * OrderedField.ofNat K 5)) * S1 +
        (-(A * powK (d - 1) 4) + A + B * OrderedField.ofNat K 4 +
         C * (OrderedField.ofNat K 6 - powK d 2)) * S2 +
        (A * powK (d - 1) 3 + A + B * OrderedField.ofNat K 3 + C * OrderedField.ofNat K 3) * S3 +
        (-(A * powK (d - 1) 2) + A + B * OrderedField.ofNat K 2 + C) * S4 +
        (A * (d - 1) + A + B) * S5 +
        (-A + A) * S6 := by
      simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, OrderedField.right_distrib,
        OrderedField.neg_add, OrderedField.mul_neg, OrderedField.neg_mul, OrderedField.neg_neg,
        OrderedField.mul_one, OrderedField.one_mul', OrderedField.mul_assoc]
      ac_rfl
    rw [hgroup, hc0, hc1, hc2, hc3, hc4, hc5, hc6]
    simp only [OrderedField.zero_add', OrderedField.zero_mul, OrderedField.add_zero]
    simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, OrderedField.right_distrib,
      OrderedField.mul_neg, OrderedField.neg_mul, OrderedField.one_mul', OrderedField.mul_one,
      OrderedField.mul_assoc]
    ac_rfl
  rw [hE0, hE1, hE2, OrderedField.mul_zero, OrderedField.mul_zero, OrderedField.mul_zero,
      OrderedField.add_zero, OrderedField.add_zero, OrderedField.add_zero] at h_comb
  have hnn : (0 : K) ≤ powK d 3 *
      ((d - 1) * S3 + S5 - powK (d - 1) 2 * (powK d 2 - OrderedField.ofNat K 5) * S1) := by
    rw [← h_comb]
    exact OrderedField.mul_nonneg (OrderedField.le_of_lt hdp2_pos) (OrderedField.sub_nonneg.mpr hBound)
  have hd3_pos : (0 : K) < powK d 3 := powK_pos hd 3
  cases OrderedField.le_total (0 : K)
      ((d - 1) * S3 + S5 - powK (d - 1) 2 * (powK d 2 - OrderedField.ofNat K 5) * S1) with
  | inl h => exact OrderedField.sub_nonneg.mp h
  | inr h =>
    have hle0 : powK d 3 *
        ((d - 1) * S3 + S5 - powK (d - 1) 2 * (powK d 2 - OrderedField.ofNat K 5) * S1) ≤ 0 := by
      have := OrderedField.mul_le_mul_of_nonneg_left h (OrderedField.le_of_lt hd3_pos)
      rw [OrderedField.mul_zero] at this; exact this
    have hzero := OrderedField.le_antisymm hle0 hnn
    cases OrderedField.mul_eq_zero_iff.mp hzero with
    | inl hd0 => exact False.elim (OrderedField.ne_of_gt hd3_pos hd0)
    | inr h0 => exact OrderedField.sub_nonneg.mp (by rw [h0]; exact OrderedField.le_refl 0)

/-- **Eight-Copy Alternating Bloch-Sector Inequality (§10, Theorem 7 Corollary)**:
From `⟨aa | P_-^{⊗8} | aa⟩ ≤ (d - 1)^4 / (16 d^4)` and
`2^8 ⟨aa | P_-^{⊗8} | aa⟩ = d^{-8} ∑_{j=0}^8 (-1)^j (d - 1)^{8 - j} S_j`,
clearing the positive denominator `d^8` yields
`∑_{j=0}^8 (-1)^j (d - 1)^{8 - j} S_j ≤ 16 d^4 (d - 1)^4`. -/
theorem concurrence_n8_bloch_inequality {d : Nat} (hd : 2 ≤ d) (blochSum8 : K)
    (hBound : blochSum8 / powK (OrderedField.ofNat K d) 8 ≤
              powK (OrderedField.ofNat K 2) 8 * (hsepPaired d 8 : K)) :
    blochSum8 ≤ OrderedField.ofNat K 16 * powK (OrderedField.ofNat K d) 4 *
                powK (OrderedField.ofNat K (d - 1)) 4 := by
  have hd_pos : (0 : K) < OrderedField.ofNat K d := OrderedField.ofNat_pos (by omega)
  have hd_ne : OrderedField.ofNat K d ≠ 0 := OrderedField.ne_of_gt hd_pos
  have h2_ne : OrderedField.ofNat K 2 ≠ 0 := OrderedField.ne_of_gt (OrderedField.ofNat_pos (by omega))
  have h2d_ne : OrderedField.ofNat K 2 * OrderedField.ofNat K d ≠ 0 :=
    OrderedField.mul_ne_zero h2_ne hd_ne
  have hd8_pos : (0 : K) < powK (OrderedField.ofNat K d) 8 := powK_pos hd_pos 8
  rw [OrderedField.div_le_iff hd8_pos] at hBound
  have hrhs_eq :
      powK (OrderedField.ofNat K 2) 8 * (hsepPaired d 8 : K) * powK (OrderedField.ofNat K d) 8 =
      OrderedField.ofNat K 16 * powK (OrderedField.ofNat K d) 4 *
        powK (OrderedField.ofNat K (d - 1)) 4 := by
    unfold hsepPaired
    simp only [↓reduceIte, show 8 / 2 = 4 from rfl]
    rw [powK_div h2d_ne, powK_mul_base]
    have h2_8 : powK (OrderedField.ofNat K 2) 8 =
        OrderedField.ofNat K 16 * powK (OrderedField.ofNat K 2) 4 := by
      have h16 : OrderedField.ofNat K 16 = powK (OrderedField.ofNat K 2) 4 := by
        rw [powK_four]; simp only [← OrderedField.ofNat_mul]
      rw [h16, ← powK_add]
    have hd_8 : powK (OrderedField.ofNat K d) 8 =
        powK (OrderedField.ofNat K d) 4 * powK (OrderedField.ofNat K d) 4 := by
      rw [← powK_add]
    rw [h2_8, hd_8]
    have hden_ne : powK (OrderedField.ofNat K 2) 4 * powK (OrderedField.ofNat K d) 4 ≠ 0 :=
      OrderedField.mul_ne_zero (powK_ne_zero h2_ne 4) (powK_ne_zero hd_ne 4)
    calc
      OrderedField.ofNat K 16 * powK (OrderedField.ofNat K 2) 4 *
          (powK (OrderedField.ofNat K (d - 1)) 4 /
            (powK (OrderedField.ofNat K 2) 4 * powK (OrderedField.ofNat K d) 4)) *
          (powK (OrderedField.ofNat K d) 4 * powK (OrderedField.ofNat K d) 4)
          = (powK (OrderedField.ofNat K (d - 1)) 4 /
              (powK (OrderedField.ofNat K 2) 4 * powK (OrderedField.ofNat K d) 4) *
              (powK (OrderedField.ofNat K 2) 4 * powK (OrderedField.ofNat K d) 4)) *
            (OrderedField.ofNat K 16 * powK (OrderedField.ofNat K d) 4) := by ac_rfl
      _ = powK (OrderedField.ofNat K (d - 1)) 4 *
            (OrderedField.ofNat K 16 * powK (OrderedField.ofNat K d) 4) := by
          rw [OrderedField.div_mul_cancel hden_ne]
      _ = OrderedField.ofNat K 16 * powK (OrderedField.ofNat K d) 4 *
            powK (OrderedField.ofNat K (d - 1)) 4 := by ac_rfl
  rw [hrhs_eq] at hBound
  exact hBound

end DistributedConcurrence

end WHTensorNorm
