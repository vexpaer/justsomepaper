import WHTensorNorm.RatBasic
import WHTensorNorm.ChannelAndBounds
import WHTensorNorm.StructuredAllCopyAndBarriers

/-!
# Support Flags for Maximally Entangled Testers, Mixed Local Dimensions, and Large-`d` Graph Testers (v1.17.0)

Standalone Lean 4.33.1 formalization of Section "Support flags for maximally entangled testers"
added in v1.17.0 of *Exact Werner–Holevo Tensor-Power Norms and Higher-Power Bounds*:

1. **Even-Cut Schmidt Profile Criterion (`d ≥ 5, n ≥ 3`)**:
   Exact binomial sum `E_n = ∑_{k even} C(n, k) 5^{-min(k, n-k)}` vs `2^n B_{n,5} = (8/5)^m`:
   - Exact rational ratios for even `n = 2m` (`m = 2..6`): `7/8, 25/32, 85/128, 1225/2048, 4357/8192`.
   - Universal all-`n` analytic proofs: `E_{2m+1} < (8/5)^m` for all `m ≥ 2` via `(6/5)(9/10)^m < 1`,
     and `E_{2m} < (8/5)^m` for all `m ≥ 7` via `2(9/10)^m < 1`; hence `E_n < (8/5)^{⌊n/2⌋}`
     for ALL `n ≥ 4`, and `E_3 = 8/5 < 2(1 - 1/d)` for all `d > 5`.
2. **Scott's Necessary Length Bound & Weyl Weight Identity**:
   Exact closed-form evaluation of `∑_{k ≤ m+2} (-1)^{m+2-k} C(m+2, k) d^{k - min(k, n-k)}`
   for ALL `m ≥ 1, d ≥ 2`:
   - Even `n = 2m`: `(d^2 - 1)(d^2 - m - 1) ≥ 0 → n ≤ 2(d^2 - 1)`.
   - Odd `n = 2m+1`: `(d - 1)(d^2 + d - m - 1) ≥ 0 → n ≤ 2d(d+1) - 1`.
3. **Summation by Parts & AME Strict Suboptimality (`d = 4` and `d = 3`)**:
   - General `OrderedField K` summation by parts `∑_{k=0}^n c_k x_k = ∑_{j=m}^n C_j (x_j - x_{j+1}) ≤ max_{m ≤ j ≤ n} C_j`.
   - Exact kernel certification for all 33 Scott-admissible lengths at `d = 4`: max normalized prefix `= 2/3 < 1`
     (attained at `n = 3, j = 2`).
   - Exact kernel certification for all 18 Scott-admissible lengths at `d = 3`: every length outside
     `{14, 15, 16, 17, 19, 21, 23}` has max normalized prefix `< 1`.
   - Exact kernel certification of all 6 two-replica shadow obstructions at `d = 3`
     (`n ∈ {14, 16, 17, 19, 21, 23}`, `j ∈ {12, 16, 16, 16, 20, 20}`):
     exact numerators `-96, -6720, -380, -120, -4616, -2224 < 0`.
   - Support-flag bound at `(n, d) = (15, 3)`: exact normalized prefixes `C_{10} = C_{12} = 16767/16384`,
     all other `j ∈ [7, 15]` `≤ 4755/16384`; combining `x_{10} - x_{11} ≤ 1/6` and `x_{12} - x_{13} ≤ 1/5`
     yields `H / B_{15,3} ≤ 45797/81920 < 1`.
   - Quantitative neighborhood of `(15, 3)`: exact rational certification `< 3/5` at `ε = 5·10^{-9}`
     and `< 1` at `ε = 7·10^{-8}`.
4. **All Finite-Field Graph Testers in an Explicit Large-`d` Range & Disconnected Rigidity**:
   - Bernoulli threshold bound for all `k ≥ 3` and `d > (2^{k-1} - b_k - k + 2^m m) / (2^m - b_k)`.
   - Two lone vertices strictly worse than one edge for all `d > 2`: `(1/2)^2 < (d - 1)/(2d)`.
5. **Mixed-Center Star Exact Spectrum & Suboptimality (`n ≥ 3`)**:
   - Exact strict suboptimality of maximally entangled center-to-leaves stars against paired strategies
     for all odd `L ≥ 3` (`n ≥ 4` even) and all even `L ≥ 2` (`n ≥ 3` odd).
-/

namespace WHTensorNorm

open OrderedField

/-! ## §0. Local OrderedField Helpers, Binomial Coefficients, and Integer Prefix Sums -/

private theorem lt_of_mul_lt_mul_right_pos {K : Type} [OrderedField K] {a b c : K}
    (hc : (0 : K) < c) (h : a * c < b * c) : a < b := by
  have hcne : c ≠ 0 := OrderedField.ne_of_gt hc
  have h1 := OrderedField.mul_lt_mul_of_pos_right h (OrderedField.inv_pos hc)
  rw [OrderedField.mul_assoc, OrderedField.mul_inv_cancel c hcne, OrderedField.one_eq, OrderedField.mul_one,
      OrderedField.mul_assoc, OrderedField.mul_inv_cancel c hcne, OrderedField.one_eq, OrderedField.mul_one] at h1
  exact h1

private theorem div_lt_div_of_pos {K : Type} [OrderedField K] {a b c d : K}
    (hb : (0 : K) < b) (hd : (0 : K) < d) (h : a * d < c * b) :
    a / b < c / d := by
  have hbne : b ≠ 0 := OrderedField.ne_of_gt hb
  have hdne : d ≠ 0 := OrderedField.ne_of_gt hd
  have hbd : (0 : K) < b * d := OrderedField.mul_pos hb hd
  have hmul : (a / b) * (b * d) < (c / d) * (b * d) := by
    have h1 : (a / b) * (b * d) = a * d := by
      rw [← OrderedField.mul_assoc, OrderedField.div_mul_cancel hbne]
    have h2 : (c / d) * (b * d) = c * b := by
      rw [OrderedField.mul_comm b d, ← OrderedField.mul_assoc, OrderedField.div_mul_cancel hdne]
    rw [h1, h2]; exact h
  exact lt_of_mul_lt_mul_right_pos hbd hmul

private theorem div_sub_same {K : Type} [OrderedField K] (a b c : K) :
    a / c - b / c = (a - b) / c := by
  rw [OrderedField.div_eq_mul_inv, OrderedField.div_eq_mul_inv, OrderedField.div_eq_mul_inv,
      OrderedField.sub_mul]

private theorem ofNat_lt_ofNat {K : Type} [OrderedField K] {m n : Nat} (h : m < n) :
    OrderedField.ofNat K m < OrderedField.ofNat K n := by
  have hpos : (0 : K) < OrderedField.ofNat K (n - m) :=
    OrderedField.ofNat_pos (by omega : 0 < n - m)
  rw [OrderedField.ofNat_sub (by omega : m ≤ n)] at hpos
  exact OrderedField.sub_pos.mp hpos

private theorem ofNat_le_ofNat {K : Type} [OrderedField K] {m n : Nat} (h : m ≤ n) :
    OrderedField.ofNat K m ≤ OrderedField.ofNat K n := by
  by_cases heq : m = n
  · subst heq; exact OrderedField.le_refl _
  · exact OrderedField.le_of_lt (ofNat_lt_ofNat (by omega : m < n))

private theorem powK_two_eq_ofNat {K : Type} [OrderedField K] :
    ∀ r : Nat, powK (OrderedField.ofNat K 2) r = OrderedField.ofNat K (2 ^ r)
  | 0 => by simp only [powK, Nat.pow_zero]; exact OrderedField.ofNat_one.symm
  | r + 1 => by
      rw [powK_succ, powK_two_eq_ofNat r, ← OrderedField.ofNat_mul, Nat.pow_succ, Nat.mul_comm]

/-- Exact binomial coefficient `C(n, k)` via Pascal's recurrence. -/
def natChoose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => natChoose n k + natChoose n (k + 1)

theorem binom_zero_right (n : Nat) : natChoose n 0 = 1 := by
  cases n <;> rfl

theorem binom_eq_zero_of_lt : ∀ {n k : Nat}, n < k → natChoose n k = 0
  | 0, k + 1, _ => rfl
  | n + 1, k + 1, h => by
      simp only [natChoose, binom_eq_zero_of_lt (n := n) (k := k) (by omega),
                 binom_eq_zero_of_lt (n := n) (k := k + 1) (by omega)]

theorem binom_self : ∀ n : Nat, natChoose n n = 1
  | 0 => rfl
  | n + 1 => by
      simp only [natChoose]
      rw [binom_self n, binom_eq_zero_of_lt (by omega)]

theorem binom_symm : ∀ (n k : Nat), k ≤ n → natChoose n (n - k) = natChoose n k := by
  intro n
  induction n with
  | zero =>
      intro k hk
      have : k = 0 := by omega
      subst this; rfl
  | succ n ih =>
      intro k hk
      cases k with
      | zero =>
          simp only [Nat.sub_zero, binom_self, binom_zero_right]
      | succ k' =>
          by_cases htop : k' = n
          · subst htop
            simp only [Nat.sub_self, binom_zero_right, binom_self]
          · have hsub : n + 1 - (k' + 1) = (n - (k' + 1)) + 1 := by omega
            have hsub2 : n - k' = (n - (k' + 1)) + 1 := by omega
            rw [hsub]
            simp only [natChoose]
            have h1 := ih (k' + 1) (by omega)
            have h2 := ih k' (by omega)
            rw [hsub2] at h2
            rw [h1, h2, Nat.add_comm]

/-- Scaled integer prefix sum `d^m C_j = ∑_{k=0}^j (-1)^k C(n, k) d^{m - min(k, n-k)}`
    where `m = n / 2`. -/
def amePrefixTermInt (n d k : Nat) : Int :=
  let m := n / 2
  let e := m - min k (n - k)
  let s : Int := if k % 2 = 0 then 1 else -1
  s * (natChoose n k : Int) * ((d ^ e : Nat) : Int)

def amePrefixInt (n d : Nat) : Nat → Int
  | 0 => amePrefixTermInt n d 0
  | j + 1 => amePrefixInt n d j + amePrefixTermInt n d (j + 1)

/-- Scaled paired benchmark `d^m · 2^n B_{n,d} = 2^m (d - 1)^m`. -/
def amePairedBenchInt (n d : Nat) : Int :=
  let m := n / 2
  ((2 ^ m * (d - 1) ^ m : Nat) : Int)

/-- Two-replica shadow obstruction numerator `∑_{u=0}^j ∑_{v=0}^{n-j} (-1)^u C(j,u) C(n-j,v) d^{m - min(u+v, n-u-v)}`. -/
def shadowSumV (n d j u : Nat) : Nat → Int
  | 0 =>
      let m := n / 2
      let e := m - min u (n - u)
      (natChoose (n - j) 0 : Int) * ((d ^ e : Nat) : Int)
  | v + 1 =>
      let m := n / 2
      let e := m - min (u + (v + 1)) (n - (u + (v + 1)))
      shadowSumV n d j u v + (natChoose (n - j) (v + 1) : Int) * ((d ^ e : Nat) : Int)

def shadowSumU (n d j : Nat) : Nat → Int
  | 0 => (natChoose j 0 : Int) * shadowSumV n d j 0 (n - j)
  | u + 1 =>
      let s : Int := if (u + 1) % 2 = 0 then 1 else -1
      shadowSumU n d j u + s * (natChoose j (u + 1) : Int) * shadowSumV n d j (u + 1) (n - j)

def shadowNumerator (n d j : Nat) : Int :=
  shadowSumU n d j j

/-! ## §1. Even-Cut Schmidt Profile Criterion (`d ≥ 5, n ≥ 3`) -/

section EvenCutProfile

variable {K : Type} [OrderedField K]

/-- Scaled integer version of `5^m · E_n = ∑_{k even ≤ n} C(n, k) 5^{m - min(k, n-k)}`. -/
def evenCutInt (n : Nat) : Nat → Nat
  | 0 => natChoose n 0 * 5 ^ (n / 2)
  | k + 1 =>
      let prev := evenCutInt n k
      if (k + 1) % 2 = 0 then
        let e := n / 2 - min (k + 1) (n - (k + 1))
        prev + natChoose n (k + 1) * 5 ^ e
      else prev

/-- Exact `E_n` scaled by `5^m` for `m = n / 2`. -/
def evenCutScaled (n : Nat) : Nat := evenCutInt n n

/-- Exact rational comparison for `n = 3` (`8/5`) and `n = 2m`, `m = 2, 3, 4, 5, 6`
    matching the paper's exact ratios `7/8, 25/32, 85/128, 1225/2048, 4357/8192`. -/
theorem evenCut_small_exact_ratios :
    evenCutScaled 3 = 8 ∧
    evenCutScaled 4 * 8 = 7 * 8 ^ 2 ∧
    evenCutScaled 6 * 32 = 25 * 8 ^ 3 ∧
    evenCutScaled 8 * 128 = 85 * 8 ^ 4 ∧
    evenCutScaled 10 * 2048 = 1225 * 8 ^ 5 ∧
    evenCutScaled 12 * 8192 = 4357 * 8 ^ 6 := by
  decide

theorem evenCut_small_even_strict :
    evenCutScaled 4 < 8 ^ 2 ∧
    evenCutScaled 6 < 8 ^ 3 ∧
    evenCutScaled 8 < 8 ^ 4 ∧
    evenCutScaled 10 < 8 ^ 5 ∧
    evenCutScaled 12 < 8 ^ 6 := by
  decide

/-- `∑_{k=0}^j C(n, k) a^k b^{n-k}` in `Nat`. -/
def binomSumNat (a b n : Nat) : Nat → Nat
  | 0 => natChoose n 0 * a ^ 0 * b ^ n
  | k + 1 => binomSumNat a b n k + natChoose n (k + 1) * a ^ (k + 1) * b ^ (n - (k + 1))

private theorem binomSumNat_step (a b n : Nat) :
    ∀ k : Nat, k ≤ n →
      binomSumNat a b (n + 1) k =
        b * binomSumNat a b n k +
          if k = 0 then 0 else a * binomSumNat a b n (k - 1) := by
  intro k
  induction k with
  | zero =>
      intro _
      simp only [binomSumNat, binom_zero_right, Nat.pow_zero, Nat.mul_one,
                 ↓reduceIte, Nat.add_zero, Nat.pow_succ, Nat.mul_comm]
  | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      simp only [binomSumNat, Nat.add_sub_cancel]
      rw [hprev]
      cases k with
      | zero =>
          simp only [↓reduceIte, Nat.add_zero, binomSumNat, binom_zero_right,
                     Nat.pow_zero, Nat.mul_one, Nat.one_mul, natChoose]
          have hsub : n + 1 - 1 = n := by omega
          rw [hsub]
          have hbn : b ^ n = b * b ^ (n - 1) := by
            cases n with
            | zero => omega
            | succ n' => simp only [Nat.add_sub_cancel, Nat.pow_succ, Nat.mul_comm]
          have h1 : (1 + natChoose n 1) * a ^ 1 * b ^ n =
              b * (natChoose n 1 * a ^ 1 * b ^ (n - 1)) + a * b ^ n := by
            rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.pow_one]
            have t2 : natChoose n 1 * a * b ^ n = b * (natChoose n 1 * a * b ^ (n - 1)) := by
              rw [hbn]; ac_rfl
            rw [t2, Nat.add_comm]
          rw [h1, Nat.mul_add]
          ac_rfl
      | succ k' =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, natChoose]
          have hsub1 : n + 1 - (k' + 2) = n - (k' + 1) := by omega
          have hsub2 : n - (k' + 1) = (n - (k' + 2)) + 1 := by omega
          rw [hsub1]
          have ha_pow : a ^ (k' + 2) = a * a ^ (k' + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
          have hb_pow : b ^ (n - (k' + 1)) = b * b ^ (n - (k' + 2)) := by
            rw [hsub2, Nat.pow_succ, Nat.mul_comm]
          have hterm : (natChoose n (k' + 1) + natChoose n (k' + 2)) * a ^ (k' + 2) * b ^ (n - (k' + 1)) =
              a * (natChoose n (k' + 1) * a ^ (k' + 1) * b ^ (n - (k' + 1))) +
              b * (natChoose n (k' + 2) * a ^ (k' + 2) * b ^ (n - (k' + 2))) := by
            rw [Nat.add_mul, Nat.add_mul]
            have t1 : natChoose n (k' + 1) * a ^ (k' + 2) * b ^ (n - (k' + 1)) =
                a * (natChoose n (k' + 1) * a ^ (k' + 1) * b ^ (n - (k' + 1))) := by
              rw [ha_pow]; ac_rfl
            have t2 : natChoose n (k' + 2) * a ^ (k' + 2) * b ^ (n - (k' + 1)) =
                b * (natChoose n (k' + 2) * a ^ (k' + 2) * b ^ (n - (k' + 2))) := by
              rw [hb_pow]; ac_rfl
            rw [t1, t2]
          have hsubk : k' + 1 - 1 = k' := by omega
          rw [hterm, hsubk]
          have hunf : a * binomSumNat a b n (k' + 1) =
              a * binomSumNat a b n k' + a * (natChoose n (k' + 1) * a ^ (k' + 1) * b ^ (n - (k' + 1))) := by
            simp only [binomSumNat, Nat.mul_add]
          rw [hunf, Nat.mul_add]
          ac_rfl

theorem binomSumNat_eq_pow (a b : Nat) : ∀ n : Nat, binomSumNat a b n n = (a + b) ^ n
  | 0 => by simp [binomSumNat, natChoose]
  | n + 1 => by
      simp only [binomSumNat, binom_self, Nat.sub_self, Nat.pow_zero, Nat.mul_one, Nat.one_mul]
      rw [binomSumNat_step a b n n (Nat.le_refl n)]
      cases n with
      | zero =>
          simp only [↓reduceIte, Nat.add_zero, binomSumNat, binom_zero_right,
                     Nat.pow_zero, Nat.mul_one]
          rw [Nat.pow_one, Nat.pow_one, Nat.add_comm]
      | succ n' =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          have ih := binomSumNat_eq_pow a b (n' + 1)
          have ha_last : a ^ (n' + 2) = a * (natChoose (n' + 1) (n' + 1) * a ^ (n' + 1) * b ^ ((n' + 1) - (n' + 1))) := by
            rw [binom_self, Nat.sub_self, Nat.pow_zero, Nat.mul_one, Nat.one_mul, Nat.pow_succ, Nat.mul_comm]
          have hcomb : a * binomSumNat a b (n' + 1) n' + a ^ (n' + 2) = a * binomSumNat a b (n' + 1) (n' + 1) := by
            rw [ha_last, ← Nat.mul_add]; rfl
          calc b * binomSumNat a b (n' + 1) (n' + 1) + a * binomSumNat a b (n' + 1) n' + a ^ (n' + 2)
              = b * binomSumNat a b (n' + 1) (n' + 1) + (a * binomSumNat a b (n' + 1) n' + a ^ (n' + 2)) := by
                  rw [Nat.add_assoc]
            _ = b * binomSumNat a b (n' + 1) (n' + 1) + a * binomSumNat a b (n' + 1) (n' + 1) := by
                  rw [hcomb]
            _ = (a + b) * binomSumNat a b (n' + 1) (n' + 1) := by
                  rw [Nat.add_comm (b * _), ← Nat.add_mul]
            _ = (a + b) * (a + b) ^ (n' + 1) := by rw [ih]
            _ = (a + b) ^ (n' + 2) := by
                  rw [Nat.mul_comm, ← Nat.pow_succ]

theorem binomSumNat_mono (a b n : Nat) : ∀ {j1 j2 : Nat}, j1 ≤ j2 →
    binomSumNat a b n j1 ≤ binomSumNat a b n j2 := by
  intro j1 j2 h
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
      simp only [binomSumNat]
      exact Nat.le_trans ih (Nat.le_add_right _ _)

private def lowerHalfSum (n : Nat) : Nat → Nat
  | 0 => natChoose n 0 * 5 ^ n
  | j + 1 => lowerHalfSum n j + natChoose n (j + 1) * 5 ^ (n - (j + 1))

private theorem lowerHalfSum_eq_binomSumNat (n : Nat) :
    ∀ j : Nat, lowerHalfSum n j = binomSumNat 1 5 n j := by
  intro j
  induction j with
  | zero => simp [lowerHalfSum, binomSumNat]
  | succ j ih => simp [lowerHalfSum, binomSumNat, ih]

private theorem foldl_range_add (g : Nat → Nat) (a : Nat) :
    ∀ k : Nat,
      (List.range (a + k)).foldl (fun acc i => acc + g i) 0 =
        (List.range a).foldl (fun acc i => acc + g i) 0 +
          (List.range k).foldl (fun acc i => acc + g (a + i)) 0 := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      have h1 : a + (k + 1) = (a + k) + 1 := by omega
      rw [h1, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [ih, Nat.add_assoc]

private theorem evenCutInt_odd_split (m : Nat) :
    5 ^ (m + 1) * evenCutScaled (2 * m + 1) ≤ 6 ^ (2 * m + 1) := by
  let f : Nat → Nat := fun r => natChoose (2 * m + 1) r * 5 ^ (2 * m + 1 - r)
  let g : Nat → Nat := fun i => if i % 2 = 0 then f (min i (2 * m + 1 - i)) else 0
  have hsplit : ∀ j : Nat, j ≤ 2 * m + 1 →
      5 ^ (m + 1) * evenCutInt (2 * m + 1) j =
        (List.range (j + 1)).foldl (fun acc i => acc + g i) 0 := by
    intro j hj
    induction j with
    | zero =>
        simp only [evenCutInt, binom_zero_right, Nat.one_mul, List.range_succ, List.range_zero,
                   List.nil_append, List.foldl_cons, List.foldl_nil, Nat.zero_add, g,
                   Nat.zero_mod, ↓reduceIte, f, Nat.min_eq_left (Nat.zero_le _), Nat.sub_zero]
        have hm : (2 * m + 1) / 2 = m := by omega
        rw [hm, ← Nat.pow_add]
        have hexp : m + 1 + m = 2 * m + 1 := by omega
        rw [hexp]
    | succ j ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih (by omega)]
        simp only [evenCutInt, g]
        split
        · rw [Nat.mul_add]
          congr 1
          have hm : (2 * m + 1) / 2 = m := by omega
          have hle : min (j + 1) (2 * m + 1 - (j + 1)) ≤ m := by omega
          rw [hm]; dsimp only [f]
          have hexp : m + 1 + (m - min (j + 1) (2 * m + 1 - (j + 1))) =
              2 * m + 1 - min (j + 1) (2 * m + 1 - (j + 1)) := by omega
          have hbin : natChoose (2 * m + 1) (j + 1) =
              natChoose (2 * m + 1) (min (j + 1) (2 * m + 1 - (j + 1))) := by
            by_cases h1 : j + 1 ≤ 2 * m + 1 - (j + 1)
            · rw [Nat.min_eq_left h1]
            · rw [Nat.min_eq_right (by omega)]
              exact (binom_symm (2 * m + 1) (j + 1) (by omega)).symm
          rw [hbin]
          calc 5 ^ (m + 1) * (natChoose (2 * m + 1) (min (j + 1) (2 * m + 1 - (j + 1))) *
                  5 ^ (m - min (j + 1) (2 * m + 1 - (j + 1))))
              = natChoose (2 * m + 1) (min (j + 1) (2 * m + 1 - (j + 1))) *
                  (5 ^ (m + 1) * 5 ^ (m - min (j + 1) (2 * m + 1 - (j + 1)))) := by ac_rfl
            _ = natChoose (2 * m + 1) (min (j + 1) (2 * m + 1 - (j + 1))) *
                  5 ^ (m + 1 + (m - min (j + 1) (2 * m + 1 - (j + 1)))) := by rw [← Nat.pow_add]
            _ = natChoose (2 * m + 1) (min (j + 1) (2 * m + 1 - (j + 1))) *
                  5 ^ (2 * m + 1 - min (j + 1) (2 * m + 1 - (j + 1))) := by rw [hexp]
        · exact (Nat.add_zero _).symm
  have hpair : ∀ r : Nat, r ≤ m →
      (List.range (r + 1)).foldl (fun acc i => acc + g i) 0 +
      (List.range (r + 1)).foldl (fun acc i => acc + g (2 * m + 1 - i)) 0 =
      lowerHalfSum (2 * m + 1) r := by
    intro r hr
    induction r with
    | zero =>
        simp only [List.range_succ, List.range_zero, List.nil_append, List.foldl_cons,
                   List.foldl_nil, Nat.zero_add, g, Nat.zero_mod, ↓reduceIte,
                   Nat.sub_zero, lowerHalfSum, f]
        have hodd : (2 * m + 1) % 2 ≠ 0 := by omega
        simp only [hodd, ↓reduceIte, Nat.add_zero, Nat.min_eq_left (Nat.zero_le _), Nat.sub_zero]
    | succ r ih =>
        have hL1 : (List.range (r + 2)).foldl (fun acc i => acc + g i) 0 =
            (List.range (r + 1)).foldl (fun acc i => acc + g i) 0 + g (r + 1) := by
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hL2 : (List.range (r + 2)).foldl (fun acc i => acc + g (2 * m + 1 - i)) 0 =
            (List.range (r + 1)).foldl (fun acc i => acc + g (2 * m + 1 - i)) 0 + g (2 * m + 1 - (r + 1)) := by
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hstep : g (r + 1) + g (2 * m + 1 - (r + 1)) =
            natChoose (2 * m + 1) (r + 1) * 5 ^ (2 * m + 1 - (r + 1)) := by
          dsimp only [g, f]
          have hmin1 : min (r + 1) (2 * m + 1 - (r + 1)) = r + 1 := by omega
          have hmin2 : min (2 * m + 1 - (r + 1)) (2 * m + 1 - (2 * m + 1 - (r + 1))) = r + 1 := by omega
          by_cases he : (r + 1) % 2 = 0
          · have ho : (2 * m + 1 - (r + 1)) % 2 ≠ 0 := by omega
            simp only [he, ho, ↓reduceIte, hmin1, Nat.add_zero]
          · have he2 : (2 * m + 1 - (r + 1)) % 2 = 0 := by omega
            simp only [he, he2, ↓reduceIte, hmin2, Nat.zero_add]
        simp only [lowerHalfSum]
        rw [hL1, hL2, ← ih (by omega), ← hstep]
        ac_rfl
  have hrev_tail : ∀ k : Nat, k ≤ m + 1 →
      (List.range k).foldl (fun acc i => acc + g (m + 1 + i)) 0 +
      (List.range (m + 1 - k)).foldl (fun acc i => acc + g (2 * m + 1 - i)) 0 =
      (List.range (m + 1)).foldl (fun acc i => acc + g (2 * m + 1 - i)) 0 := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hsub : m + 1 - k = (m + 1 - (k + 1)) + 1 := by omega
        have hidx : 2 * m + 1 - (m + 1 - (k + 1)) = m + 1 + k := by omega
        have hprev := ih (by omega)
        rw [hsub, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hidx] at hprev
        rw [← hprev]; ac_rfl
  have h2m2 : 2 * m + 1 + 1 = (m + 1) + (m + 1) := by omega
  change 5 ^ (m + 1) * evenCutInt (2 * m + 1) (2 * m + 1) ≤ 6 ^ (2 * m + 1)
  rw [hsplit (2 * m + 1) (Nat.le_refl _), h2m2, foldl_range_add g (m + 1) (m + 1)]
  have htail_eq := hrev_tail (m + 1) (Nat.le_refl _)
  simp only [Nat.sub_self, List.range_zero, List.foldl_nil, Nat.add_zero] at htail_eq
  rw [htail_eq, hpair m (Nat.le_refl m), lowerHalfSum_eq_binomSumNat,
      ← binomSumNat_eq_pow 1 5 (2 * m + 1)]
  exact binomSumNat_mono 1 5 (2 * m + 1) (by omega)

private theorem pow_36_lt_5_40 : ∀ m : Nat, 2 ≤ m → 6 * 36 ^ m < 5 * 40 ^ m := by
  intro m hm
  induction m with
  | zero => omega
  | succ k ih =>
      by_cases hk : k = 1
      · subst hk; decide
      · have hstep := ih (by omega)
        calc 6 * 36 ^ (k + 1) = (6 * 36 ^ k) * 36 := by rw [Nat.pow_succ]; ac_rfl
          _ < (5 * 40 ^ k) * 36 := Nat.mul_lt_mul_of_pos_right hstep (by omega)
          _ ≤ (5 * 40 ^ k) * 40 := Nat.mul_le_mul_left _ (by omega)
          _ = 5 * 40 ^ (k + 1) := by rw [Nat.pow_succ]; ac_rfl

/-- **Even-Cut Profile Bound for All Odd `n = 2m + 1 ≥ 5`**:
    `evenCutScaled (2m+1) < 8^m`, i.e., `E_{2m+1} < (8/5)^m = 2^{2m+1} B_{2m+1, 5}`! -/
theorem evenCut_odd_strict_all (m : Nat) (hm : 2 ≤ m) :
    evenCutScaled (2 * m + 1) < 8 ^ m := by
  have h1 := evenCutInt_odd_split m
  have h2 : 6 ^ (2 * m + 1) < 5 ^ (m + 1) * 8 ^ m := by
    have hpow : 5 ^ (m + 1) * 8 ^ m = 5 * 40 ^ m := by
      have h40 : 40 ^ m = 5 ^ m * 8 ^ m := by rw [← Nat.mul_pow]
      rw [h40, Nat.pow_succ]; ac_rfl
    have hpow6 : 6 ^ (2 * m + 1) = 6 * 36 ^ m := by
      have h36 : 36 ^ m = (6 ^ 2) ^ m := rfl
      rw [h36, ← Nat.pow_mul, Nat.pow_succ, Nat.mul_comm]
    rw [hpow, hpow6]
    exact pow_36_lt_5_40 m hm
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt h1 h2)

private theorem evenCutInt_even_le_double (m : Nat) :
    5 ^ m * evenCutScaled (2 * m) ≤ 2 * 6 ^ (2 * m) := by
  let f : Nat → Nat := fun r => natChoose (2 * m) r * 5 ^ (2 * m - r)
  let g : Nat → Nat := fun i => if i % 2 = 0 then f (min i (2 * m - i)) else 0
  have hsplit : ∀ j : Nat, j ≤ 2 * m →
      5 ^ m * evenCutInt (2 * m) j =
        (List.range (j + 1)).foldl (fun acc i => acc + g i) 0 := by
    intro j hj
    induction j with
    | zero =>
        simp only [evenCutInt, binom_zero_right, Nat.one_mul, List.range_succ, List.range_zero,
                   List.nil_append, List.foldl_cons, List.foldl_nil, Nat.zero_add, g,
                   Nat.zero_mod, ↓reduceIte, f, Nat.min_eq_left (Nat.zero_le _), Nat.sub_zero]
        have hm : (2 * m) / 2 = m := by omega
        rw [hm, ← Nat.pow_add]
        have hexp : m + m = 2 * m := by omega
        rw [hexp]
    | succ j ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih (by omega)]
        simp only [evenCutInt, g]
        split
        · rw [Nat.mul_add]
          congr 1
          have hm : (2 * m) / 2 = m := by omega
          have hle : min (j + 1) (2 * m - (j + 1)) ≤ m := by omega
          rw [hm]; dsimp only [f]
          have hexp : m + (m - min (j + 1) (2 * m - (j + 1))) = 2 * m - min (j + 1) (2 * m - (j + 1)) := by omega
          have hbin : natChoose (2 * m) (j + 1) = natChoose (2 * m) (min (j + 1) (2 * m - (j + 1))) := by
            by_cases h1 : j + 1 ≤ 2 * m - (j + 1)
            · rw [Nat.min_eq_left h1]
            · rw [Nat.min_eq_right (by omega)]
              exact (binom_symm (2 * m) (j + 1) (by omega)).symm
          rw [hbin]
          calc 5 ^ m * (natChoose (2 * m) (min (j + 1) (2 * m - (j + 1))) *
                  5 ^ (m - min (j + 1) (2 * m - (j + 1))))
              = natChoose (2 * m) (min (j + 1) (2 * m - (j + 1))) *
                  (5 ^ m * 5 ^ (m - min (j + 1) (2 * m - (j + 1)))) := by ac_rfl
            _ = natChoose (2 * m) (min (j + 1) (2 * m - (j + 1))) *
                  5 ^ (m + (m - min (j + 1) (2 * m - (j + 1)))) := by rw [← Nat.pow_add]
            _ = natChoose (2 * m) (min (j + 1) (2 * m - (j + 1))) *
                  5 ^ (2 * m - min (j + 1) (2 * m - (j + 1))) := by rw [hexp]
        · exact (Nat.add_zero _).symm
  have hle_lower : ∀ (k : Nat), k ≤ m →
      (List.range (k + 1)).foldl (fun acc i => acc + g i) 0 ≤ lowerHalfSum (2 * m) k := by
    intro k hk
    induction k with
    | zero =>
        simp only [List.range_succ, List.range_zero, List.nil_append, List.foldl_cons,
                   List.foldl_nil, Nat.zero_add, g, Nat.zero_mod, ↓reduceIte, f,
                   Nat.min_eq_left (Nat.zero_le _), Nat.sub_zero, lowerHalfSum]
        exact Nat.le_refl _
    | succ k ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        simp only [lowerHalfSum]
        have hg : g (k + 1) ≤ natChoose (2 * m) (k + 1) * 5 ^ (2 * m - (k + 1)) := by
          dsimp only [g]
          split
          · dsimp only [f]; rw [Nat.min_eq_left (by omega)]; exact Nat.le_refl _
          · exact Nat.zero_le _
        exact Nat.add_le_add (ih (by omega)) hg
  have hrev : ∀ k : Nat, k ≤ m →
      (List.range k).foldl (fun acc i => acc + g (m + 1 + i)) 0 +
      (List.range (m - k)).foldl (fun acc i => acc + g (2 * m - i)) 0 =
      (List.range m).foldl (fun acc i => acc + g (2 * m - i)) 0 := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hsub : m - k = (m - (k + 1)) + 1 := by omega
        have hidx : 2 * m - (m - (k + 1)) = m + 1 + k := by omega
        have hprev := ih (by omega)
        rw [hsub, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hidx] at hprev
        rw [← hprev]; ac_rfl
  have hrev_bound : ∀ r : Nat, r ≤ m →
      (List.range (r + 1)).foldl (fun acc i => acc + g (2 * m - i)) 0 ≤ lowerHalfSum (2 * m) r := by
    intro r hr
    induction r with
    | zero =>
        simp only [List.range_succ, List.range_zero, List.nil_append, List.foldl_cons,
                   List.foldl_nil, Nat.zero_add, Nat.sub_zero, lowerHalfSum]
        dsimp only [g]
        split
        · dsimp only [f]
          have hmin : min (2 * m) (2 * m - 2 * m) = 0 := by omega
          rw [hmin, Nat.sub_zero]; exact Nat.le_refl _
        · exact Nat.zero_le _
    | succ r ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        simp only [lowerHalfSum]
        have hg : g (2 * m - (r + 1)) ≤ natChoose (2 * m) (r + 1) * 5 ^ (2 * m - (r + 1)) := by
          dsimp only [g]
          split
          · dsimp only [f]
            have hmin : min (2 * m - (r + 1)) (2 * m - (2 * m - (r + 1))) = r + 1 := by omega
            rw [hmin]; exact Nat.le_refl _
          · exact Nat.zero_le _
        exact Nat.add_le_add (ih (by omega)) hg
  have htail_le : (List.range m).foldl (fun acc i => acc + g (m + 1 + i)) 0 ≤ lowerHalfSum (2 * m) m := by
    have hstep := hrev m (Nat.le_refl m)
    simp only [Nat.sub_self, List.range_zero, List.foldl_nil, Nat.add_zero] at hstep
    rw [hstep]
    have hle2 : (List.range m).foldl (fun acc i => acc + g (2 * m - i)) 0 ≤
        (List.range (m + 1)).foldl (fun acc i => acc + g (2 * m - i)) 0 := by
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact Nat.le_add_right _ _
    exact Nat.le_trans hle2 (hrev_bound m (Nat.le_refl m))
  have h2m1 : 2 * m + 1 = (m + 1) + m := by omega
  change 5 ^ m * evenCutInt (2 * m) (2 * m) ≤ 2 * 6 ^ (2 * m)
  rw [hsplit (2 * m) (Nat.le_refl _), h2m1, foldl_range_add g (m + 1) m]
  have hlow : lowerHalfSum (2 * m) m ≤ 6 ^ (2 * m) := by
    rw [lowerHalfSum_eq_binomSumNat, ← binomSumNat_eq_pow 1 5 (2 * m)]
    exact binomSumNat_mono 1 5 (2 * m) (by omega)
  have h1 := Nat.le_trans (hle_lower m (Nat.le_refl m)) hlow
  have h2 := Nat.le_trans htail_le hlow
  omega

private theorem two_pow_36_lt_40 : ∀ m : Nat, 7 ≤ m → 2 * 36 ^ m < 40 ^ m := by
  intro m hm
  induction m with
  | zero => omega
  | succ k ih =>
      by_cases hk : k = 6
      · subst hk; decide
      · have hstep := ih (by omega)
        calc 2 * 36 ^ (k + 1) = (2 * 36 ^ k) * 36 := by rw [Nat.pow_succ]; ac_rfl
          _ < 40 ^ k * 36 := Nat.mul_lt_mul_of_pos_right hstep (by omega)
          _ ≤ 40 ^ k * 40 := Nat.mul_le_mul_left _ (by omega)
          _ = 40 ^ (k + 1) := by rw [Nat.pow_succ]

/-- **Even-Cut Profile Bound for All Even `n = 2m ≥ 4`**:
    `evenCutScaled (2m) < 8^m`, i.e., `E_{2m} < (8/5)^m = 2^{2m} B_{2m, 5}`! -/
theorem evenCut_even_strict_all (m : Nat) (hm : 2 ≤ m) :
    evenCutScaled (2 * m) < 8 ^ m := by
  by_cases hsmall : m ≤ 6
  · have hcases := evenCut_small_even_strict
    have : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    · exact hcases.1
    · exact hcases.2.1
    · exact hcases.2.2.1
    · exact hcases.2.2.2.1
    · exact hcases.2.2.2.2
  · have h1 := evenCutInt_even_le_double m
    have h2 : 2 * 6 ^ (2 * m) < 5 ^ m * 8 ^ m := by
      have h40 : 5 ^ m * 8 ^ m = 40 ^ m := by rw [← Nat.mul_pow]
      have h36 : 6 ^ (2 * m) = 36 ^ m := by
        have : 36 ^ m = (6 ^ 2) ^ m := rfl
        rw [this, ← Nat.pow_mul]
      rw [h40, h36]
      exact two_pow_36_lt_40 m (by omega)
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt h1 h2)

/-- **Master Even-Cut Schmidt Profile Theorem (`∀ n ≥ 4`)**:
    For every `n ≥ 4`, `E_n < (8/5)^{⌊n/2⌋} ≤ 2^n B_{n, d}` for all `d ≥ 5`! -/
theorem evenCut_strict_all_n_ge_4 (n : Nat) (hn : 4 ≤ n) :
    evenCutScaled n < 8 ^ (n / 2) := by
  by_cases he : n % 2 = 0
  · have hEq : n = 2 * (n / 2) := by omega
    have h := evenCut_even_strict_all (n / 2) (by omega)
    rwa [← hEq] at h
  · have hEq : n = 2 * (n / 2) + 1 := by omega
    have h := evenCut_odd_strict_all (n / 2) (by omega)
    rwa [← hEq] at h

/-- At `n = 3`, `E_3 = 8/5`, which is strictly below `2^3 B_{3, d} = 2(1 - 1/d)` for all `d > 5`. -/
theorem evenCut_n3_strict_d_gt_5 {d : Nat} (hd : 5 < d) :
    OrderedField.ofNat K (evenCutScaled 3) / OrderedField.ofNat K 5 <
      OrderedField.ofNat K 2 * (1 - 1 / OrderedField.ofNat K d) := by
  have h5pos : (0 : K) < OrderedField.ofNat K 5 := OrderedField.ofNat_pos (by omega : 0 < 5)
  have hdpos : (0 : K) < OrderedField.ofNat K d := OrderedField.ofNat_pos (by omega : 0 < d)
  have hdne : OrderedField.ofNat K d ≠ 0 := OrderedField.ne_of_gt hdpos
  have h8 : evenCutScaled 3 = 8 := rfl
  rw [h8]
  have h1 : (1 : K) - 1 / OrderedField.ofNat K d =
      OrderedField.ofNat K (d - 1) / OrderedField.ofNat K d := by
    have hdm : OrderedField.ofNat K (d - 1) + 1 = OrderedField.ofNat K d := by
      rw [← OrderedField.ofNat_one, ← OrderedField.ofNat_add]
      congr 1; omega
    have hsub : OrderedField.ofNat K d - 1 = OrderedField.ofNat K (d - 1) := by
      have := congrArg (· - (1 : K)) hdm
      simpa only [OrderedField.add_sub_cancel] using this.symm
    calc (1 : K) - 1 / OrderedField.ofNat K d
        = OrderedField.ofNat K d / OrderedField.ofNat K d - 1 / OrderedField.ofNat K d := by
            rw [OrderedField.div_self hdne]
      _ = (OrderedField.ofNat K d - 1) / OrderedField.ofNat K d := div_sub_same _ _ _
      _ = OrderedField.ofNat K (d - 1) / OrderedField.ofNat K d := by rw [hsub]
  rw [h1, OrderedField.mul_div_assoc]
  apply div_lt_div_of_pos h5pos hdpos
  simp only [← OrderedField.ofNat_mul]
  exact ofNat_lt_ofNat (by omega : 8 * d < 2 * (d - 1) * 5)

end EvenCutProfile

/-! ## §2. Scott's Necessary Length Bound & Weyl Weight Identity -/

/-- Alternating binomial sum `∑_{k=0}^r (-1)^{r-k} C(r, k) = 0` for all `r ≥ 1`. -/
def altBinomSum (r : Nat) : Nat → Int
  | 0 => if r % 2 = 0 then (natChoose r 0 : Int) else -(natChoose r 0 : Int)
  | k + 1 =>
      let s : Int := if (r - (k + 1)) % 2 = 0 then 1 else -1
      altBinomSum r k + s * (natChoose r (k + 1) : Int)

private theorem altBinomSum_eq_zero_aux (r : Nat) :
    ∀ k : Nat, k ≤ r →
      altBinomSum (r + 1) k =
        (if (r + 1 - k) % 2 = 0 then 1 else -1) * (natChoose r k : Int) := by
  intro k
  induction k with
  | zero =>
      intro _
      simp only [altBinomSum, binom_zero_right, Nat.sub_zero]
      split <;> omega
  | succ k ih =>
      intro hk
      simp only [altBinomSum, natChoose]
      rw [ih (by omega)]
      by_cases h : (r + 1 - (k + 1)) % 2 = 0
      · have h2 : (r + 1 - k) % 2 ≠ 0 := by omega
        simp only [h, h2, ↓reduceIte]
        have hcast : ((natChoose r k + natChoose r (k + 1) : Nat) : Int) =
            (natChoose r k : Int) + (natChoose r (k + 1) : Int) := by omega
        rw [hcast]; omega
      · have h2 : (r + 1 - k) % 2 = 0 := by omega
        simp only [h, h2, ↓reduceIte]
        have hcast : ((natChoose r k + natChoose r (k + 1) : Nat) : Int) =
            (natChoose r k : Int) + (natChoose r (k + 1) : Int) := by omega
        rw [hcast]; omega

theorem altBinomSum_eq_zero (r : Nat) (hr : 1 ≤ r) : altBinomSum r r = 0 := by
  cases r with
  | zero => omega
  | succ r' =>
      have hstep : altBinomSum (r' + 1) (r' + 1) =
          altBinomSum (r' + 1) r' +
            (if (r' + 1 - (r' + 1)) % 2 = 0 then (1 : Int) else -1) *
              (natChoose (r' + 1) (r' + 1) : Int) := rfl
      rw [hstep, altBinomSum_eq_zero_aux r' r' (Nat.le_refl r')]
      have hpar1 : (r' + 1 - r') % 2 ≠ 0 := by omega
      have hpar2 : (r' + 1 - (r' + 1)) % 2 = 0 := by omega
      simp only [hpar1, hpar2, ↓reduceIte, binom_self]
      omega

/-- Scott's Weyl weight sum on an `(m+2)`-set:
    `∑_{k=0}^{m+2} (-1)^{m+2-k} C(m+2, k) d^{k - min(k, n-k)}`. -/
def scottWeylSumAux (n d m : Nat) : Nat → Int
  | 0 =>
      let s : Int := if (m + 2) % 2 = 0 then 1 else -1
      s * (natChoose (m + 2) 0 : Int) * ((d ^ (0 - min 0 n) : Nat) : Int)
  | k + 1 =>
      let s : Int := if (m + 2 - (k + 1)) % 2 = 0 then 1 else -1
      scottWeylSumAux n d m k +
        s * (natChoose (m + 2) (k + 1) : Int) * ((d ^ ((k + 1) - min (k + 1) (n - (k + 1))) : Nat) : Int)

def scottWeylSum (n d : Nat) : Int :=
  scottWeylSumAux n d (n / 2) (n / 2 + 2)

private theorem scottWeylSumAux_eq_alt (n d m : Nat) (hm : m ≤ n / 2) :
    ∀ k : Nat, k ≤ m → scottWeylSumAux n d m k = altBinomSum (m + 2) k := by
  intro k hk
  induction k with
  | zero =>
      simp only [scottWeylSumAux, altBinomSum, Nat.min_eq_left (Nat.zero_le _),
                 Nat.sub_zero, Nat.pow_zero, binom_zero_right]
      split <;> omega
  | succ k ih =>
      simp only [scottWeylSumAux, altBinomSum]
      rw [ih (by omega)]
      have hmin : min (k + 1) (n - (k + 1)) = k + 1 := by omega
      rw [hmin, Nat.sub_self, Nat.pow_zero]
      simp only [Int.ofNat_one, Int.mul_one]

private theorem binom_succ_self (r : Nat) : natChoose (r + 1) r = r + 1 := by
  induction r with
  | zero => rfl
  | succ r ih =>
      simp only [natChoose, ih, binom_self, binom_eq_zero_of_lt (by omega : r < r + 1), Nat.add_zero]

private theorem altBinomSum_m_of_m2 (m : Nat) : altBinomSum (m + 2) m = (m : Int) + 1 := by
  have halt : altBinomSum (m + 2) (m + 2) = 0 := altBinomSum_eq_zero (m + 2) (by omega)
  have h1 : altBinomSum (m + 2) (m + 2) =
      altBinomSum (m + 2) m +
        (if (m + 2 - (m + 1)) % 2 = 0 then (1 : Int) else -1) * (natChoose (m + 2) (m + 1) : Int) +
        (if (m + 2 - (m + 2)) % 2 = 0 then (1 : Int) else -1) * (natChoose (m + 2) (m + 2) : Int) := rfl
  rw [h1] at halt
  have hp1 : (m + 2 - (m + 1)) % 2 ≠ 0 := by omega
  have hp2 : (m + 2 - (m + 2)) % 2 = 0 := by omega
  simp only [hp1, hp2, ↓reduceIte, binom_self, binom_succ_self (m + 1)] at halt
  omega

/-- **Scott's Even-Length Weyl Weight Identity (`n = 2m`, `m ≥ 1`)**:
    `scottWeylSum (2m) d = (d^2 - 1) * (d^2 - m - 1)`. -/
theorem scottWeylSum_even (m d : Nat) (hm : 2 ≤ m) :
    scottWeylSum (2 * m) d = ((d : Int) ^ 2 - 1) * ((d : Int) ^ 2 - (m : Int) - 1) := by
  unfold scottWeylSum
  have hdiv : (2 * m) / 2 = m := by omega
  rw [hdiv]
  have hunfold : scottWeylSumAux (2 * m) d m (m + 2) =
      scottWeylSumAux (2 * m) d m m +
        (if (m + 2 - (m + 1)) % 2 = 0 then (1 : Int) else -1) *
          (natChoose (m + 2) (m + 1) : Int) * ((d ^ ((m + 1) - min (m + 1) (2 * m - (m + 1))) : Nat) : Int) +
        (if (m + 2 - (m + 2)) % 2 = 0 then (1 : Int) else -1) *
          (natChoose (m + 2) (m + 2) : Int) * ((d ^ ((m + 2) - min (m + 2) (2 * m - (m + 2))) : Nat) : Int) := rfl
  rw [hunfold, scottWeylSumAux_eq_alt (2 * m) d m (by omega) m (Nat.le_refl m), altBinomSum_m_of_m2]
  have hp1 : (m + 2 - (m + 1)) % 2 ≠ 0 := by omega
  have hp2 : (m + 2 - (m + 2)) % 2 = 0 := by omega
  have hmin1 : (m + 1) - min (m + 1) (2 * m - (m + 1)) = 2 := by omega
  have hmin2 : (m + 2) - min (m + 2) (2 * m - (m + 2)) = 4 := by omega
  rw [hmin1, hmin2]
  simp only [hp1, hp2, ↓reduceIte, binom_self, binom_succ_self (m + 1)]
  have hd2 : ((d ^ 2 : Nat) : Int) = (d : Int) ^ 2 := by simp
  have hd4 : ((d ^ 4 : Nat) : Int) = (d : Int) ^ 2 * (d : Int) ^ 2 := by
    have : d ^ 4 = d ^ 2 * d ^ 2 := by rw [← Nat.pow_add]
    rw [this]; simp
  rw [hd2, hd4]
  have hm2 : ((m + 2 : Nat) : Int) = (m : Int) + 2 := by omega
  rw [hm2]
  let x : Int := (d : Int) ^ 2
  change (m : Int) + 1 + -1 * ((m : Int) + 2) * x + 1 * 1 * (x * x) =
      (x - 1) * (x - (m : Int) - 1)
  have e1 : (x - 1) * (x - (m : Int) - 1) = x * x - ((m : Int) + 2) * x + ((m : Int) + 1) := by
    rw [Int.sub_mul, Int.one_mul, Int.mul_sub, Int.mul_sub, Int.mul_one, Int.add_mul]
    have hcomm : x * (m : Int) = (m : Int) * x := Int.mul_comm _ _
    rw [hcomm]; omega
  rw [e1]
  have hneg : -1 * ((m : Int) + 2) * x = -(((m : Int) + 2) * x) := by
    rw [Int.neg_mul, Int.one_mul, Int.neg_mul]
  rw [hneg]; omega

/-- **Scott's Odd-Length Weyl Weight Identity (`n = 2m + 1`, `m ≥ 1`)**:
    `scottWeylSum (2m+1) d = (d - 1) * (d^2 + d - m - 1)`. -/
theorem scottWeylSum_odd (m d : Nat) (hm : 1 ≤ m) :
    scottWeylSum (2 * m + 1) d =
      ((d : Int) - 1) * ((d : Int) ^ 2 + (d : Int) - (m : Int) - 1) := by
  unfold scottWeylSum
  have hdiv : (2 * m + 1) / 2 = m := by omega
  rw [hdiv]
  have hunfold : scottWeylSumAux (2 * m + 1) d m (m + 2) =
      scottWeylSumAux (2 * m + 1) d m m +
        (if (m + 2 - (m + 1)) % 2 = 0 then (1 : Int) else -1) *
          (natChoose (m + 2) (m + 1) : Int) * ((d ^ ((m + 1) - min (m + 1) (2 * m + 1 - (m + 1))) : Nat) : Int) +
        (if (m + 2 - (m + 2)) % 2 = 0 then (1 : Int) else -1) *
          (natChoose (m + 2) (m + 2) : Int) * ((d ^ ((m + 2) - min (m + 2) (2 * m + 1 - (m + 2))) : Nat) : Int) := rfl
  rw [hunfold, scottWeylSumAux_eq_alt (2 * m + 1) d m (by omega) m (Nat.le_refl m), altBinomSum_m_of_m2]
  have hp1 : (m + 2 - (m + 1)) % 2 ≠ 0 := by omega
  have hp2 : (m + 2 - (m + 2)) % 2 = 0 := by omega
  have hmin1 : (m + 1) - min (m + 1) (2 * m + 1 - (m + 1)) = 1 := by omega
  have hmin2 : (m + 2) - min (m + 2) (2 * m + 1 - (m + 2)) = 3 := by omega
  rw [hmin1, hmin2]
  simp only [hp1, hp2, ↓reduceIte, binom_self, binom_succ_self (m + 1)]
  have hd1 : ((d ^ 1 : Nat) : Int) = (d : Int) := by simp
  have hd3 : ((d ^ 3 : Nat) : Int) = (d : Int) * (d : Int) ^ 2 := by
    have : d ^ 3 = d * d ^ 2 := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [this]; simp
  rw [hd1, hd3]
  have hm2 : ((m + 2 : Nat) : Int) = (m : Int) + 2 := by omega
  rw [hm2]
  let x : Int := (d : Int)
  change (m : Int) + 1 + -1 * ((m : Int) + 2) * x + 1 * 1 * (x * x ^ 2) =
      (x - 1) * (x ^ 2 + x - (m : Int) - 1)
  have e1 : (x - 1) * (x ^ 2 + x - (m : Int) - 1) =
      x * x ^ 2 - ((m : Int) + 2) * x + ((m : Int) + 1) := by
    rw [Int.sub_mul, Int.one_mul, Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_one, Int.add_mul]
    have hx2 : x * x = x ^ 2 := by simp [Int.pow_succ]
    have hcomm : x * (m : Int) = (m : Int) * x := Int.mul_comm _ _
    rw [hx2, hcomm]; omega
  rw [e1]
  have hneg : -1 * ((m : Int) + 2) * x = -(((m : Int) + 2) * x) := by
    rw [Int.neg_mul, Int.one_mul, Int.neg_mul]
  rw [hneg]; omega

/-- **Scott's Necessary Length Bounds**:
    Nonnegativity of the Weyl weight on an `(m+2)`-set forces `n ≤ 2(d^2 - 1)` (even)
    and `n ≤ 2d(d + 1) - 1` (odd) for every `d ≥ 2`. -/
theorem scott_even_length_bound {m d : Nat} (hm : 2 ≤ m) (hd : 2 ≤ d)
    (hnonneg : 0 ≤ scottWeylSum (2 * m) d) :
    2 * m ≤ 2 * (d * d - 1) := by
  rw [scottWeylSum_even m d hm] at hnonneg
  have hsq : (d : Int) ^ 2 = ((d * d : Nat) : Int) := by simp [Int.pow_succ]
  have hd2 : (1 : Int) < (d : Int) ^ 2 := by
    have : 4 ≤ d * d := Nat.mul_le_mul hd hd
    rw [hsq]; omega
  have hfac : (0 : Int) ≤ (d : Int) ^ 2 - (m : Int) - 1 := by
    apply Classical.byContradiction
    intro hlt
    have hneg : (d : Int) ^ 2 - (m : Int) - 1 < 0 := by omega
    have hpos : (0 : Int) < (d : Int) ^ 2 - 1 := by omega
    have hprod : ((d : Int) ^ 2 - 1) * ((d : Int) ^ 2 - (m : Int) - 1) < 0 :=
      Int.mul_neg_of_pos_of_neg hpos hneg
    omega
  rw [hsq] at hfac
  omega

theorem scott_odd_length_bound {m d : Nat} (hm : 1 ≤ m) (hd : 2 ≤ d)
    (hnonneg : 0 ≤ scottWeylSum (2 * m + 1) d) :
    2 * m + 1 ≤ 2 * d * (d + 1) - 1 := by
  rw [scottWeylSum_odd m d hm] at hnonneg
  have hsq : (d : Int) ^ 2 = ((d * d : Nat) : Int) := by simp [Int.pow_succ]
  have hfac : (0 : Int) ≤ (d : Int) ^ 2 + (d : Int) - (m : Int) - 1 := by
    apply Classical.byContradiction
    intro hlt
    have hneg : (d : Int) ^ 2 + (d : Int) - (m : Int) - 1 < 0 := by omega
    have hpos : (0 : Int) < (d : Int) - 1 := by omega
    have hprod : ((d : Int) - 1) * ((d : Int) ^ 2 + (d : Int) - (m : Int) - 1) < 0 :=
      Int.mul_neg_of_pos_of_neg hpos hneg
    omega
  rw [hsq] at hfac
  have hdd : 2 * d * (d + 1) = 2 * (d * d + d) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_add]; ac_rfl
  omega

/-! ## §3. Summation by Parts & AME Strict Suboptimality (`d = 4` and `d = 3`) -/

section SummationByParts

variable {K : Type} [OrderedField K]

/-- General summation by parts on `0..n` over any `OrderedField K`:
    `∑_{k=0}^n c_k x_k = ∑_{j=0}^n C_j (x_j - x_{j+1})` when `x_{n+1} = 0`,
    and if `x_0 = ... = x_m = 1` then terms `j < m` vanish. -/
def sumRangeK (f : Nat → K) : Nat → K
  | 0 => f 0
  | n + 1 => sumRangeK f n + f (n + 1)

def partialSumK (c : Nat → K) (j : Nat) : K := sumRangeK c j

theorem summation_by_parts_range (c x : Nat → K) :
    ∀ n : Nat,
      sumRangeK (fun k => c k * x k) n =
        sumRangeK (fun j => partialSumK c j * (x j - x (j + 1))) n +
          partialSumK c n * x (n + 1) := by
  intro n
  induction n with
  | zero =>
      simp only [sumRangeK, partialSumK, OrderedField.mul_sub, OrderedField.sub_add_cancel]
  | succ n ih =>
      simp only [sumRangeK]
      rw [ih]
      have hC : partialSumK c (n + 1) = partialSumK c n + c (n + 1) := rfl
      calc sumRangeK (fun j => partialSumK c j * (x j - x (j + 1))) n +
              partialSumK c n * x (n + 1) + c (n + 1) * x (n + 1)
          = sumRangeK (fun j => partialSumK c j * (x j - x (j + 1))) n +
              (partialSumK c n + c (n + 1)) * x (n + 1) := by
              rw [OrderedField.add_assoc, OrderedField.right_distrib]
        _ = sumRangeK (fun j => partialSumK c j * (x j - x (j + 1))) n +
              partialSumK c (n + 1) * x (n + 1) := by rw [← hC]
        _ = sumRangeK (fun j => partialSumK c j * (x j - x (j + 1))) n +
              (partialSumK c (n + 1) * (x (n + 1) - x (n + 1 + 1)) +
                partialSumK c (n + 1) * x (n + 1 + 1)) := by
              rw [OrderedField.mul_sub, OrderedField.sub_add_cancel]
        _ = sumRangeK (fun j => partialSumK c j * (x j - x (j + 1))) n +
              partialSumK c (n + 1) * (x (n + 1) - x (n + 1 + 1)) +
              partialSumK c (n + 1) * x (n + 1 + 1) := by
              rw [OrderedField.add_assoc]

theorem summation_by_parts_upper_bound (c x : Nat → K) (n m : Nat) (M : K)
    (hconst : ∀ j : Nat, j < m → x j = x (j + 1))
    (hmono : ∀ j : Nat, j ≤ n → x (j + 1) ≤ x j)
    (hx0 : x 0 = 1)
    (hxn1 : x (n + 1) = 0)
    (hM : ∀ j : Nat, m ≤ j → j ≤ n → partialSumK c j ≤ M) :
    sumRangeK (fun k => c k * x k) n ≤ M := by
  rw [summation_by_parts_range c x n, hxn1, OrderedField.mul_zero, OrderedField.add_zero]
  have hterm : ∀ j : Nat, j ≤ n →
      partialSumK c j * (x j - x (j + 1)) ≤ M * (x j - x (j + 1)) := by
    intro j hj
    by_cases hlt : j < m
    · rw [hconst j hlt, OrderedField.sub_self, OrderedField.mul_zero, OrderedField.mul_zero]
      exact OrderedField.le_refl 0
    · have hnonneg : (0 : K) ≤ x j - x (j + 1) := OrderedField.sub_nonneg.mpr (hmono j hj)
      exact OrderedField.mul_le_mul_of_nonneg_right (hM j (by omega) hj) hnonneg
  have hsum_le : ∀ k : Nat, k ≤ n →
      sumRangeK (fun j => partialSumK c j * (x j - x (j + 1))) k ≤
        sumRangeK (fun j => M * (x j - x (j + 1))) k := by
    intro k hk
    induction k with
    | zero => exact hterm 0 (Nat.zero_le n)
    | succ k ih =>
        simp only [sumRangeK]
        exact OrderedField.add_le_add (ih (by omega)) (hterm (k + 1) hk)
  have htelesc : ∀ k : Nat,
      sumRangeK (fun j => M * (x j - x (j + 1))) k = M * (x 0 - x (k + 1)) := by
    intro k
    induction k with
    | zero => simp [sumRangeK]
    | succ k ih =>
        simp only [sumRangeK]
        rw [ih, ← OrderedField.left_distrib]
        congr 1
        rw [OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg,
            OrderedField.add_assoc, ← OrderedField.add_assoc (-x (k + 1)),
            OrderedField.neg_add_cancel, OrderedField.zero_add']
  have hfin := hsum_le n (Nat.le_refl n)
  rw [htelesc n, hx0, hxn1, OrderedField.sub_zero, OrderedField.mul_one] at hfin
  exact hfin

end SummationByParts

/-- Check that for a fixed `(n, d)`, all prefixes `j ∈ [n/2, n]` satisfy
    `den * amePrefixInt n d j ≤ num * amePairedBenchInt n d`. -/
def allPrefixesLeRatio (n d : Nat) (num den : Int) : Bool :=
  let m := n / 2
  let bench := amePairedBenchInt n d
  (List.range (n - m + 1)).all fun off =>
    decide (den * amePrefixInt n d (m + off) ≤ num * bench)

def allPrefixesLtOne (n d : Nat) : Bool :=
  let m := n / 2
  let bench := amePairedBenchInt n d
  (List.range (n - m + 1)).all fun off =>
    decide (amePrefixInt n d (m + off) < bench)

/-- Scott-admissible lengths for a given `d`: `3 ≤ n < 2 d (d + 1)` with `n` odd or `n ≤ 2(d^2 - 1)`. -/
def scottLengths (d : Nat) : List Nat :=
  (List.range (2 * d * (d + 1))).filter fun n =>
    3 ≤ n && (n % 2 = 1 || n ≤ 2 * (d * d - 1))

/-- **AME Strict Suboptimality at `d = 4` (All 33 Scott-Admissible Lengths)**:
    Every Scott-admissible length at `d = 4` has normalized prefix `≤ 2/3 < 1`,
    and `2/3` is attained (at `n = 3, j = 2`). -/
theorem ame_d4_all_scott_lengths_le_two_thirds :
    (scottLengths 4).length = 33 ∧
    (scottLengths 4).all (fun n => allPrefixesLeRatio n 4 2 3) = true ∧
    3 * amePrefixInt 3 4 2 = 2 * amePairedBenchInt 3 4 := by
  decide

/-- **AME Prefix Check at `d = 3` (All 18 Scott-Admissible Lengths)**:
    Every Scott-admissible length at `d = 3` outside `{14, 15, 16, 17, 19, 21, 23}`
    has max normalized prefix strictly `< 1`. -/
theorem ame_d3_non_exceptional_lengths_lt_one :
    (scottLengths 3).length = 18 ∧
    ((scottLengths 3).filter (fun n => !allPrefixesLtOne n 3)) = [14, 15, 16, 17, 19, 21, 23] := by
  decide

/-- **Two-Replica Shadow Obstructions at `d = 3`**:
    Exact negative shadow numerators ruling out `AME(n, 3)` for `n ∈ {14, 16, 17, 19, 21, 23}`
    with `j ∈ {12, 16, 16, 16, 20, 20}`: `-96, -6720, -380, -120, -4616, -2224 < 0`. -/
theorem ame_d3_shadow_obstructions :
    shadowNumerator 14 3 12 = -96 ∧
    shadowNumerator 16 3 16 = -6720 ∧
    shadowNumerator 17 3 16 = -380 ∧
    shadowNumerator 19 3 16 = -120 ∧
    shadowNumerator 21 3 20 = -4616 ∧
    shadowNumerator 23 3 20 = -2224 := by
  decide

/-- **Support-Flag Prefix Values at `(n, d) = (15, 3)`**:
    `C_{10} / (2^{15} B_{15,3}) = C_{12} / (2^{15} B_{15,3}) = 16767 / 16384`,
    and every other `j ∈ [7, 15]` satisfies `≤ 4755 / 16384`. -/
theorem ame_n15_d3_exact_prefixes :
    amePairedBenchInt 15 3 = 16384 ∧
    amePrefixInt 15 3 10 = 16767 ∧
    amePrefixInt 15 3 12 = 16767 ∧
    amePrefixInt 15 3 7 ≤ 4755 ∧
    amePrefixInt 15 3 8 ≤ 4755 ∧
    amePrefixInt 15 3 9 ≤ 4755 ∧
    amePrefixInt 15 3 11 ≤ 4755 ∧
    amePrefixInt 15 3 13 ≤ 4755 ∧
    amePrefixInt 15 3 14 ≤ 4755 ∧
    amePrefixInt 15 3 15 ≤ 4755 := by
  decide

/-- **Support-Flag Closure of Hypothetical `AME(15, 3)`**:
    Given the support-flag jumps `x_{10} - x_{11} ≤ 1/6` (from `(t, r) = (5, 3)`) and
    `x_{12} - x_{13} ≤ 1/5` (from `(t, r) = (3, 0)`), the weighted prefix average is at most
    `(11/30)(16767/16384) + (19/30)(4755/16384) = 45797 / 81920 < 1`! -/
theorem ame_n15_d3_support_flag_bound {K : Type} [OrderedField K]
    (w10 w12 wrest : K)
    (hsum : w10 + w12 + wrest = 1)
    (hb10 : w10 ≤ 1 / OrderedField.ofNat K 6)
    (hb12 : w12 ≤ 1 / OrderedField.ofNat K 5) :
    w10 * (OrderedField.ofNat K 16767 / OrderedField.ofNat K 16384) +
      w12 * (OrderedField.ofNat K 16767 / OrderedField.ofNat K 16384) +
      wrest * (OrderedField.ofNat K 4755 / OrderedField.ofNat K 16384) ≤
      OrderedField.ofNat K 45797 / OrderedField.ofNat K 81920 := by
  have h16384 : OrderedField.ofNat K 16384 ≠ 0 :=
    OrderedField.ne_of_gt (OrderedField.ofNat_pos (by omega : 0 < 16384))
  have h81920 : OrderedField.ofNat K 81920 ≠ 0 :=
    OrderedField.ne_of_gt (OrderedField.ofNat_pos (by omega : 0 < 81920))
  have h30 : OrderedField.ofNat K 30 ≠ 0 :=
    OrderedField.ne_of_gt (OrderedField.ofNat_pos (by omega : 0 < 30))
  have h6 : OrderedField.ofNat K 6 ≠ 0 :=
    OrderedField.ne_of_gt (OrderedField.ofNat_pos (by omega : 0 < 6))
  have h5 : OrderedField.ofNat K 5 ≠ 0 :=
    OrderedField.ne_of_gt (OrderedField.ofNat_pos (by omega : 0 < 5))
  have hwsum : w10 + w12 ≤ OrderedField.ofNat K 11 / OrderedField.ofNat K 30 := by
    have h1 := OrderedField.add_le_add hb10 hb12
    have heq : 1 / OrderedField.ofNat K 6 + 1 / OrderedField.ofNat K 5 =
        OrderedField.ofNat K 11 / OrderedField.ofNat K 30 := by
      rw [OrderedField.div_add_div _ _ _ _ h6 h5,
          OrderedField.div_eq_div_iff (OrderedField.mul_ne_zero h6 h5) h30]
      rw [OrderedField.one_mul', OrderedField.one_mul',
          ← OrderedField.ofNat_add, ← OrderedField.ofNat_mul, ← OrderedField.ofNat_mul,
          ← OrderedField.ofNat_mul]
    rwa [heq] at h1
  have hwr : wrest = 1 - (w10 + w12) := by
    have := congrArg (· - (w10 + w12)) hsum
    rw [OrderedField.add_comm (w10 + w12) wrest, OrderedField.add_sub_cancel] at this
    exact this
  have hlhs :
      w10 * (OrderedField.ofNat K 16767 / OrderedField.ofNat K 16384) +
      w12 * (OrderedField.ofNat K 16767 / OrderedField.ofNat K 16384) +
      wrest * (OrderedField.ofNat K 4755 / OrderedField.ofNat K 16384) =
      OrderedField.ofNat K 4755 / OrderedField.ofNat K 16384 +
      (w10 + w12) * (OrderedField.ofNat K 12012 / OrderedField.ofNat K 16384) := by
    rw [hwr, ← OrderedField.right_distrib, OrderedField.sub_mul, OrderedField.one_mul']
    have hdiff : OrderedField.ofNat K 16767 / OrderedField.ofNat K 16384 -
        OrderedField.ofNat K 4755 / OrderedField.ofNat K 16384 =
        OrderedField.ofNat K 12012 / OrderedField.ofNat K 16384 := by
      rw [div_sub_same, ← OrderedField.ofNat_sub (by omega : 4755 ≤ 16767)]
    rw [← hdiff, OrderedField.mul_sub, OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg]
    ac_rfl
  rw [hlhs]
  have h12012_nonneg : (0 : K) ≤ OrderedField.ofNat K 12012 / OrderedField.ofNat K 16384 :=
    OrderedField.le_of_lt (OrderedField.div_pos (OrderedField.ofNat_pos (by omega : 0 < 12012))
      (OrderedField.ofNat_pos (by omega : 0 < 16384)))
  have hstep := OrderedField.add_le_add_left (OrderedField.ofNat K 4755 / OrderedField.ofNat K 16384)
    (OrderedField.mul_le_mul_of_nonneg_right hwsum h12012_nonneg)
  have hrhs : OrderedField.ofNat K 4755 / OrderedField.ofNat K 16384 +
      OrderedField.ofNat K 11 / OrderedField.ofNat K 30 *
      (OrderedField.ofNat K 12012 / OrderedField.ofNat K 16384) =
      OrderedField.ofNat K 45797 / OrderedField.ofNat K 81920 := by
    rw [OrderedField.div_mul_div _ _ _ _ h30 h16384,
        OrderedField.div_add_div _ _ _ _ h16384 (OrderedField.mul_ne_zero h30 h16384),
        OrderedField.div_eq_div_iff
          (OrderedField.mul_ne_zero h16384 (OrderedField.mul_ne_zero h30 h16384)) h81920]
    simp only [← OrderedField.ofNat_mul, ← OrderedField.ofNat_add]
  rwa [hrhs] at hstep

/-- Exact Weyl error count `L(t, r) = 3^{2r} ∑_{j=0}^{t-r} C(15 - r, j) 8^j` for the
    quantitative neighborhood of `(n, d) = (15, 3)`. -/
def weylErrorCountAux (rem : Nat) : Nat → Nat
  | 0 => 1
  | j + 1 => weylErrorCountAux rem j + natChoose rem (j + 1) * 8 ^ (j + 1)

def weylErrorCount15 (t r : Nat) : Nat :=
  3 ^ (2 * r) * weylErrorCountAux (15 - r) (t - r)

/-- **Quantitative Neighborhood of `(n, d) = (15, 3)`**:
    Exact rational certification (cleared to positive integers) that:
    - at `ε = 5 · 10^{-9}`, the perturbed normalized bound is strictly `< 3/5`;
    - at `ε = 7 · 10^{-8}`, the perturbed normalized bound is strictly `< 1`. -/
theorem ame_n15_d3_quantitative_neighborhood :
    let L1 := weylErrorCount15 5 3
    let L2 := weylErrorCount15 3 0
    let eps1N := 5
    let eps1D := 10 ^ 9
    let d1 := eps1D - (L1 - 1) * eps1N
    let d2 := eps1D - (L2 - 1) * eps1N
    (L1 - 1) * eps1N < eps1D ∧ (L2 - 1) * eps1N < eps1D ∧
    (45797 * d1 * d2 * eps1D +
      (2 * (L1 - 1) * eps1N * d2 + 2 * (L2 - 1) * eps1N * d1) * (5 * 12012) * eps1D +
      (5 * 2 ^ 15 * 3 ^ 7 * eps1N) * d1 * d2 <
      (3 * 16384) * d1 * d2 * eps1D) ∧
    let eps2N := 7
    let eps2D := 10 ^ 8
    let e1 := eps2D - (L1 - 1) * eps2N
    let e2 := eps2D - (L2 - 1) * eps2N
    (L1 - 1) * eps2N < eps2D ∧ (L2 - 1) * eps2N < eps2D ∧
    (45797 * e1 * e2 * eps2D +
      (2 * (L1 - 1) * eps2N * e2 + 2 * (L2 - 1) * eps2N * e1) * (5 * 12012) * eps2D +
      (5 * 2 ^ 15 * 3 ^ 7 * eps2N) * e1 * e2 <
      81920 * e1 * e2 * eps2D) := by
  decide

/-! ## §4. Large-`d` Finite-Field Graph Testers & Disconnected Rigidity -/

section LargeDGraphTesters

variable {K : Type} [OrderedField K]

/-- **Explicit Large-`d` Threshold for All Connected Weighted Graph Testers (`k ≥ 3`)**:
    With `m = k / 2` and `b_k = 2 - k % 2`, whenever
    `d > (2^{k-1} - b_k - k + 2^m · m) / (2^m - b_k)`,
    Bernoulli's inequality gives `b_k + (2^{k-1} - b_k - k) / d < 2^m (1 - 1/d)^m = 2^k B_{k, d}`. -/
theorem graph_large_d_threshold_bound (k d : Nat) (hk : 3 ≤ k) (hd : 2 ≤ d)
    (hthresh :
      let m := k / 2
      let bk := 2 - k % 2
      let ck := 2 ^ (k - 1) - bk - k
      ck + 2 ^ m * m < (2 ^ m - bk) * d) :
    let m := k / 2
    let bk := 2 - k % 2
    let ck := 2 ^ (k - 1) - bk - k
    OrderedField.ofNat K bk + OrderedField.ofNat K ck / OrderedField.ofNat K d <
      powK (OrderedField.ofNat K 2) m * powK (1 - 1 / OrderedField.ofNat K d) m := by
  dsimp only at hthresh ⊢
  let m := k / 2
  let bk := 2 - k % 2
  let ck := 2 ^ (k - 1) - bk - k
  have hth : ck + 2 ^ m * m < (2 ^ m - bk) * d := hthresh
  have hd_pos : (0 : K) < OrderedField.ofNat K d := OrderedField.ofNat_pos (by omega : 0 < d)
  have hd_ne : OrderedField.ofNat K d ≠ 0 := OrderedField.ne_of_gt hd_pos
  have h1d_nonneg : (0 : K) ≤ (1 : K) + -(1 / OrderedField.ofNat K d) := by
    rw [← OrderedField.sub_eq_add_neg, OrderedField.sub_nonneg,
        OrderedField.div_le_iff hd_pos, OrderedField.one_mul']
    rw [← OrderedField.ofNat_one]
    exact ofNat_le_ofNat (K := K) (by omega : 1 ≤ d)
  have hbern : (1 : K) + OrderedField.ofNat K m * (-(1 / OrderedField.ofNat K d)) ≤
      powK (1 + (-(1 / OrderedField.ofNat K d))) m :=
    bernoulli_ineq_orderedField (K := K) h1d_nonneg m
  have h1sub : (1 : K) + -(1 / OrderedField.ofNat K d) = 1 - 1 / OrderedField.ofNat K d := by
    rw [OrderedField.sub_eq_add_neg]
  rw [h1sub] at hbern
  have h2m_pos : (0 : K) < powK (OrderedField.ofNat K 2) m :=
    powK_pos (OrderedField.ofNat_pos (by omega : 0 < 2)) m
  have hbern_scaled :
      powK (OrderedField.ofNat K 2) m * (1 - OrderedField.ofNat K m / OrderedField.ofNat K d) ≤
        powK (OrderedField.ofNat K 2) m * powK (1 - 1 / OrderedField.ofNat K d) m := by
    have hmul := OrderedField.mul_le_mul_of_nonneg_left hbern (OrderedField.le_of_lt h2m_pos)
    have hrew : (1 : K) + OrderedField.ofNat K m * -(1 / OrderedField.ofNat K d) =
        1 - OrderedField.ofNat K m / OrderedField.ofNat K d := by
      rw [OrderedField.mul_neg, ← OrderedField.sub_eq_add_neg, OrderedField.mul_div_assoc,
          OrderedField.mul_one]
    rwa [hrew] at hmul
  have hstrict :
      OrderedField.ofNat K bk + OrderedField.ofNat K ck / OrderedField.ofNat K d <
        powK (OrderedField.ofNat K 2) m * (1 - OrderedField.ofNat K m / OrderedField.ofNat K d) := by
    rw [powK_two_eq_ofNat m]
    have hbk_le : bk ≤ 2 ^ m := by
      have hm1 : 1 ≤ m := by omega
      have h2m2 : 2 ≤ 2 ^ m := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm1
      omega
    have hmul_lt :
        (OrderedField.ofNat K bk + OrderedField.ofNat K ck / OrderedField.ofNat K d) *
          OrderedField.ofNat K d <
        (OrderedField.ofNat K (2 ^ m) * (1 - OrderedField.ofNat K m / OrderedField.ofNat K d)) *
          OrderedField.ofNat K d := by
      rw [OrderedField.right_distrib, OrderedField.div_mul_cancel hd_ne,
          OrderedField.mul_assoc, OrderedField.sub_mul, OrderedField.one_mul',
          OrderedField.div_mul_cancel hd_ne, OrderedField.mul_sub]
      rw [← OrderedField.ofNat_mul, ← OrderedField.ofNat_add,
          ← OrderedField.ofNat_mul, ← OrderedField.ofNat_mul]
      have hsub_nat : 2 ^ m * m ≤ 2 ^ m * d := by
        have h1 : m ≤ d := by
          have hle1 : 2 ^ m * m < (2 ^ m - bk) * d := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hth
          have hle2 : (2 ^ m - bk) * d ≤ 2 ^ m * d := Nat.mul_le_mul_right d (Nat.sub_le _ _)
          have hlt3 : 2 ^ m * m < 2 ^ m * d := Nat.lt_of_lt_of_le hle1 hle2
          exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left hlt3)
        exact Nat.mul_le_mul_left (2 ^ m) h1
      rw [← OrderedField.ofNat_sub hsub_nat]
      apply ofNat_lt_ofNat
      have hdist : (2 ^ m - bk) * d = 2 ^ m * d - bk * d := Nat.sub_mul (2 ^ m) bk d
      have hbkd : bk * d ≤ 2 ^ m * d := Nat.mul_le_mul_right d hbk_le
      omega
    exact lt_of_mul_lt_mul_right_pos hd_pos hmul_lt
  exact OrderedField.lt_of_lt_of_le hstrict hbern_scaled

/-- **Two Lone Vertices vs One Weighted Edge (`d > 2`)**:
    `(1/2)^2 < (d - 1) / (2d)` for every `d > 2`. -/
theorem two_lone_vertices_lt_one_edge {d : Nat} (hd : 2 < d) :
    (1 / OrderedField.ofNat K 2) * (1 / OrderedField.ofNat K 2) <
      OrderedField.ofNat K (d - 1) / (OrderedField.ofNat K 2 * OrderedField.ofNat K d) := by
  have h2pos : (0 : K) < OrderedField.ofNat K 2 := OrderedField.ofNat_pos (by omega : 0 < 2)
  have hdpos : (0 : K) < OrderedField.ofNat K d := OrderedField.ofNat_pos (by omega : 0 < d)
  have h2ne : OrderedField.ofNat K 2 ≠ 0 := OrderedField.ne_of_gt h2pos
  rw [OrderedField.div_mul_div _ _ _ _ h2ne h2ne, OrderedField.one_mul']
  have hden1 : (0 : K) < OrderedField.ofNat K 2 * OrderedField.ofNat K 2 := OrderedField.mul_pos h2pos h2pos
  have hden2 : (0 : K) < OrderedField.ofNat K 2 * OrderedField.ofNat K d := OrderedField.mul_pos h2pos hdpos
  apply div_lt_div_of_pos hden1 hden2
  rw [OrderedField.one_mul']
  simp only [← OrderedField.ofNat_mul]
  exact ofNat_lt_ofNat (by omega : 2 * d < (d - 1) * (2 * 2))

end LargeDGraphTesters

/-! ## §5. Mixed-Center Star Exact Spectrum & Suboptimality (`n ≥ 3`) -/

section MixedCenterStar

variable {K : Type} [OrderedField K]

/-- **Mixed-Center Star Strict Suboptimality (Odd `L ≥ 3`, Even `n = L + 1 ≥ 4`)**:
    For `G > 0` and any odd `L = 2k + 1 ≥ 3` (`n = 2k + 2 ≥ 4`),
    `2^{1 - n} G < 2^{-n/2} G`, i.e. `G / 2^{n-1} < G / 2^{n/2}`. -/
theorem mixed_center_star_suboptimal_odd_L (k : Nat) (hk : 1 ≤ k) {G : K} (hG : (0 : K) < G) :
    let n := 2 * k + 2
    G / powK (OrderedField.ofNat K 2) (n - 1) <
      G / powK (OrderedField.ofNat K 2) (n / 2) := by
  intro n
  have h2pos : (0 : K) < OrderedField.ofNat K 2 := OrderedField.ofNat_pos (by omega : 0 < 2)
  have hp1 : (0 : K) < powK (OrderedField.ofNat K 2) (n - 1) := powK_pos h2pos (n - 1)
  have hp2 : (0 : K) < powK (OrderedField.ofNat K 2) (n / 2) := powK_pos h2pos (n / 2)
  apply div_lt_div_of_pos hp1 hp2
  apply OrderedField.mul_lt_mul_of_pos_left _ hG
  rw [powK_two_eq_ofNat, powK_two_eq_ofNat]
  apply ofNat_lt_ofNat
  have hlt : n / 2 < n - 1 := by omega
  exact Nat.pow_lt_pow_right (by omega : 1 < 2) hlt

/-- **Mixed-Center Star Strict Suboptimality (Even `L ≥ 2`, Odd `n = L + 1 ≥ 3`)**:
    For `G > 0`, `qmin > 0`, and any even `L = 2k ≥ 2` (`n = 2k + 1 ≥ 3`),
    `2^{-n} G / qmin < 2^{-(n+1)/2} G / qmin`. -/
theorem mixed_center_star_suboptimal_even_L (k : Nat) (hk : 1 ≤ k) {G qmin : K}
    (hG : (0 : K) < G) (hq : (0 : K) < qmin) :
    let n := 2 * k + 1
    (G / qmin) / powK (OrderedField.ofNat K 2) n <
      (G / qmin) / powK (OrderedField.ofNat K 2) ((n + 1) / 2) := by
  intro n
  have h2pos : (0 : K) < OrderedField.ofNat K 2 := OrderedField.ofNat_pos (by omega : 0 < 2)
  have hp1 : (0 : K) < powK (OrderedField.ofNat K 2) n := powK_pos h2pos n
  have hp2 : (0 : K) < powK (OrderedField.ofNat K 2) ((n + 1) / 2) := powK_pos h2pos ((n + 1) / 2)
  apply div_lt_div_of_pos hp1 hp2
  apply OrderedField.mul_lt_mul_of_pos_left _ (OrderedField.div_pos hG hq)
  rw [powK_two_eq_ofNat, powK_two_eq_ofNat]
  apply ofNat_lt_ofNat
  have hlt : (n + 1) / 2 < n := by omega
  exact Nat.pow_lt_pow_right (by omega : 1 < 2) hlt

end MixedCenterStar

end WHTensorNorm
