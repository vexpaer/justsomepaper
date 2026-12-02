import MO512552.LocalizedZ2
import MO512552.Primes
import MO512552.GreedyPrimes

/-!
# Asymptotic Subgroup Count of `AS2 S` and Prime Omission

For a set of primes `S : Nat → Bool` with `∀ p, S p = true → IsPrime p` and
bounded reciprocal sum `∑_{p ∈ S} 1/p < ∞`, we prove:
1. `exists_prime_not_in_S`: `∀ N, ∃ q > N, IsPrime q ∧ S q = false`.
2. `as2Count_eq_sum_T`: `as2Count S k = ∑_{1 ≤ b ≤ k, CoprimeToS S b} T_S (k / b)`.
3. `as2Count_asymptotic`: there is an explicit rational sequence `cS_approx S M`
   bounded in `[c₀, 1]` (for some `c₀ > 0`) such that `as2Count S k / k²`
   converges to the limit of `cS_approx S M`.
-/

namespace MO512552

/-! ### 0. Additional `QRat` algebra helpers -/

namespace QRat

theorem div_eq_mul_inv (a b : QRat) : a / b = a * inv b := rfl

theorem neg_zero : -(0 : QRat) = 0 := by
  have h := add_neg_cancel (0 : QRat)
  rwa [zero_add] at h

theorem neg_add_cancel (a : QRat) : -a + a = 0 := by
  rw [add_comm]; exact add_neg_cancel a

theorem inv_mul_cancel {a : QRat} (ha : a ≠ 0) : inv a * a = 1 := by
  rw [mul_comm]; exact mul_inv_cancel ha

theorem mul_right_cancel {a b c : QRat} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  have h1 := congrArg (fun x => x * inv c) h
  simpa [mul_assoc, mul_inv_cancel hc, mul_one] using h1

theorem add_le_add_left {a b : QRat} (h : a ≤ b) (c : QRat) : c + a ≤ c + b := by
  rw [add_comm c a, add_comm c b]; exact add_le_add_right h c

theorem add_lt_add_left {a b : QRat} (h : a < b) (c : QRat) : c + a < c + b := by
  rw [add_comm c a, add_comm c b]; exact add_lt_add_right h c

theorem add_lt_add {a b c d : QRat} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  lt_trans (add_lt_add_right h1 c) (add_lt_add_left h2 b)

theorem add_lt_add_of_le_of_lt {a b c d : QRat} (h1 : a ≤ b) (h2 : c < d) : a + c < b + d :=
  lt_of_le_of_lt (add_le_add_right h1 c) (add_lt_add_left h2 b)

theorem mul_nonneg {a b : QRat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  simpa [zero_mul] using mul_le_mul_of_nonneg_right ha hb

theorem div_nonneg {a b : QRat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b :=
  mul_nonneg ha (le_of_lt (inv_pos hb))

theorem mul_le_mul {a b c d : QRat} (h1 : a ≤ b) (h2 : c ≤ d) (hc : 0 ≤ c) (hb : 0 ≤ b) :
    a * c ≤ b * d :=
  le_trans (mul_le_mul_of_nonneg_right h1 hc) (mul_le_mul_of_nonneg_left h2 hb)

theorem mul_lt_mul_of_pos_left {a b c : QRat} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  rw [lt_iff_le_not_le]
  refine ⟨mul_le_mul_of_nonneg_left (le_of_lt h) (le_of_lt hc), fun hle => ?_⟩
  have h1 := mul_le_mul_of_nonneg_left hle (le_of_lt (inv_pos hc))
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel (ne_zero_of_pos hc), one_mul, one_mul] at h1
  exact (lt_iff_le_not_le.mp h).2 h1

theorem mul_lt_mul_of_pos_right {a b c : QRat} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_lt_mul_of_pos_left h hc

theorem not_lt_of_le {a b : QRat} (h : a ≤ b) : ¬(b < a) :=
  fun hlt => (lt_iff_le_not_le.mp hlt).2 h

theorem mul_add (a b c : QRat) : a * (b + c) = a * b + a * c := left_distrib a b c
theorem add_mul (a b c : QRat) : (a + b) * c = a * c + b * c := right_distrib a b c

theorem ofNat_zero : ofNat 0 = 0 := rfl
theorem ofNat_one : ofNat 1 = 1 := rfl
theorem zero_lt_one : (0 : QRat) < 1 := ofNat_pos (n := 1) (by omega)
theorem ofNat_two : ofNat 2 = 2 := rfl
theorem zero_lt_two : (0 : QRat) < 2 := ofNat_pos (n := 2) (by omega)
theorem zero_lt_three : (0 : QRat) < 3 := ofNat_pos (n := 3) (by omega)
theorem zero_lt_four : (0 : QRat) < 4 := ofNat_pos (n := 4) (by omega)
theorem zero_lt_six : (0 : QRat) < 6 := ofNat_pos (n := 6) (by omega)
theorem zero_le_one : (0 : QRat) ≤ 1 := le_of_lt zero_lt_one

end QRat

/-! ### 1. Elementary finite-sum and `QRat` inequalities -/

/-- Sum of `f 0 + f 1 + ... + f (n - 1)` in `QRat`. -/
def qSum (f : Nat → QRat) : Nat → QRat
  | 0 => 0
  | n + 1 => qSum f n + f n

theorem qSum_nonneg {f : Nat → QRat} (hf : ∀ i, 0 ≤ f i) : ∀ n, 0 ≤ qSum f n
  | 0 => QRat.le_refl 0
  | n + 1 => by
    simp only [qSum]
    calc (0 : QRat) = 0 + 0 := by rw [QRat.add_zero]
      _ ≤ qSum f n + f n := QRat.add_le_add (qSum_nonneg hf n) (hf n)

theorem qSum_mono_fun {f g : Nat → QRat} (hfg : ∀ i, f i ≤ g i) : ∀ n, qSum f n ≤ qSum g n
  | 0 => QRat.le_refl 0
  | n + 1 => QRat.add_le_add (qSum_mono_fun hfg n) (hfg n)

theorem qSum_mono_fun_lt {f g : Nat → QRat} {n : Nat} (hfg : ∀ i, i < n → f i ≤ g i) :
    qSum f n ≤ qSum g n := by
  induction n with
  | zero => exact QRat.le_refl 0
  | succ n ih =>
    simp only [qSum]
    exact QRat.add_le_add (ih (fun i hi => hfg i (by omega))) (hfg n (by omega))

theorem qSum_mono_len {f : Nat → QRat} (hf : ∀ i, 0 ≤ f i) {a b : Nat} (h : a ≤ b) :
    qSum f a ≤ qSum f b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    rw [ha]; exact QRat.le_refl _
  | succ b ih =>
    by_cases hle : a ≤ b
    · simp only [qSum]
      calc qSum f a ≤ qSum f b := ih hle
        _ = qSum f b + 0 := (QRat.add_zero _).symm
        _ ≤ qSum f b + f b := QRat.add_le_add_left (hf b) _
    · have ha : a = b + 1 := by omega
      rw [ha]; exact QRat.le_refl _

theorem qSum_congr {f g : Nat → QRat} {n : Nat} (h : ∀ i, i < n → f i = g i) :
    qSum f n = qSum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [qSum]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem qSum_add (f g : Nat → QRat) : ∀ n, qSum (fun i => f i + g i) n = qSum f n + qSum g n
  | 0 => by simp only [qSum, QRat.add_zero]
  | n + 1 => by
    simp only [qSum]
    rw [qSum_add f g n]
    calc (qSum f n + qSum g n) + (f n + g n)
        = qSum f n + (qSum g n + (f n + g n)) := QRat.add_assoc _ _ _
      _ = qSum f n + (f n + (qSum g n + g n)) := by
          congr 1; rw [← QRat.add_assoc, QRat.add_comm (qSum g n) (f n), QRat.add_assoc]
      _ = (qSum f n + f n) + (qSum g n + g n) := (QRat.add_assoc _ _ _).symm

theorem qSum_sub (f g : Nat → QRat) : ∀ n, qSum (fun i => f i - g i) n = qSum f n - qSum g n
  | 0 => by simp only [qSum, QRat.sub_eq_add_neg, QRat.neg_zero, QRat.add_zero]
  | n + 1 => by
    simp only [qSum]
    rw [qSum_sub f g n]
    simp only [QRat.sub_eq_add_neg, QRat.neg_add]
    calc (qSum f n + -qSum g n) + (f n + -g n)
        = qSum f n + (-qSum g n + (f n + -g n)) := QRat.add_assoc _ _ _
      _ = qSum f n + (f n + (-qSum g n + -g n)) := by
          congr 1; rw [← QRat.add_assoc, QRat.add_comm (-qSum g n) (f n), QRat.add_assoc]
      _ = (qSum f n + f n) + (-qSum g n + -g n) := (QRat.add_assoc _ _ _).symm

theorem qSum_mul_left (c : QRat) (f : Nat → QRat) : ∀ n, qSum (fun i => c * f i) n = c * qSum f n
  | 0 => by simp [qSum, QRat.mul_zero]
  | n + 1 => by
    simp only [qSum]
    rw [qSum_mul_left c f n, QRat.mul_add]

theorem qSum_div_right (f : Nat → QRat) (c : QRat) : ∀ n, qSum (fun i => f i / c) n = qSum f n / c
  | 0 => by simp [qSum, QRat.div_eq_mul_inv, QRat.zero_mul]
  | n + 1 => by
    simp only [qSum]
    rw [qSum_div_right f c n, QRat.div_eq_mul_inv, QRat.div_eq_mul_inv, QRat.div_eq_mul_inv, QRat.add_mul]

theorem qSum_abs_le (f : Nat → QRat) : ∀ n, QRat.abs (qSum f n) ≤ qSum (fun i => QRat.abs (f i)) n
  | 0 => by simp only [qSum, QRat.abs_of_nonneg (QRat.le_refl 0)]; exact QRat.le_refl 0
  | n + 1 => by
    simp only [qSum]
    exact QRat.le_trans (QRat.abs_add _ _) (QRat.add_le_add (qSum_abs_le f n) (QRat.le_refl _))

theorem qSum_const (c : QRat) : ∀ n, qSum (fun _ => c) n = QRat.ofNat n * c
  | 0 => by simp only [qSum]; exact (QRat.zero_mul c).symm
  | n + 1 => by
    simp only [qSum]
    rw [qSum_const c n, QRat.ofNat_add, QRat.add_mul, QRat.ofNat_one, QRat.one_mul]

theorem qSum_split (f : Nat → QRat) (a : Nat) : ∀ b,
    qSum f (a + b) = qSum f a + qSum (fun i => f (a + i)) b
  | 0 => by simp [qSum, QRat.add_zero]
  | b + 1 => by
    rw [← Nat.add_assoc]
    simp only [qSum]
    rw [qSum_split f a b, QRat.add_assoc]

/-- Sum of `f 0 + f 1 + ... + f (n - 1)` in `Nat`. -/
def natSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => natSum f n + f n

theorem qSum_ofNat (f : Nat → Nat) : ∀ n, qSum (fun i => QRat.ofNat (f i)) n = QRat.ofNat (natSum f n)
  | 0 => rfl
  | n + 1 => by
    unfold qSum natSum
    rw [qSum_ofNat f n, QRat.ofNat_add]

theorem natSum_congr {f g : Nat → Nat} {n : Nat} (h : ∀ i, i < n → f i = g i) :
    natSum f n = natSum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [natSum]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem natSum_mono {f g : Nat → Nat} {n : Nat} (h : ∀ i, i < n → f i ≤ g i) :
    natSum f n ≤ natSum g n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [natSum]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

theorem natSum_add (f g : Nat → Nat) : ∀ n, natSum (fun i => f i + g i) n = natSum f n + natSum g n
  | 0 => rfl
  | n + 1 => by unfold natSum; rw [natSum_add f g n]; omega

theorem natSum_mul_left (c : Nat) (f : Nat → Nat) : ∀ n, natSum (fun i => c * f i) n = c * natSum f n
  | 0 => by simp [natSum]
  | n + 1 => by unfold natSum; rw [natSum_mul_left c f n, Nat.mul_add]

theorem natSum_mul_right (f : Nat → Nat) (c : Nat) : ∀ n, natSum (fun i => f i * c) n = natSum f n * c
  | 0 => by simp [natSum]
  | n + 1 => by unfold natSum; rw [natSum_mul_right f c n, Nat.add_mul]

theorem natSum_const (c : Nat) : ∀ n, natSum (fun _ => c) n = n * c
  | 0 => by simp [natSum]
  | n + 1 => by unfold natSum; rw [natSum_const c n, Nat.add_mul, Nat.one_mul]

theorem natSum_split (f : Nat → Nat) (a : Nat) : ∀ b,
    natSum f (a + b) = natSum f a + natSum (fun i => f (a + i)) b
  | 0 => by simp [natSum]
  | b + 1 => by
    rw [← Nat.add_assoc]
    simp only [natSum]
    rw [natSum_split f a b]
    omega

theorem natSum_mul_blocks (f : Nat → Nat) (M : Nat) : ∀ Q,
    natSum f (Q * M) = natSum (fun q => natSum (fun r => f (q * M + r)) M) Q
  | 0 => by simp [natSum]
  | Q + 1 => by
    rw [Nat.add_mul, Nat.one_mul, natSum_split f (Q * M) M]
    simp only [natSum]
    rw [natSum_mul_blocks f M Q]

theorem natSum_swap (g : Nat → Nat → Nat) (M : Nat) : ∀ Q,
    natSum (fun q => natSum (fun r => g q r) M) Q =
    natSum (fun r => natSum (fun q => g q r) Q) M
  | 0 => by
    simp only [natSum]
    induction M with
    | zero => rfl
    | succ M ih => unfold natSum; rw [← ih]
  | Q + 1 => by
    simp only [natSum]
    rw [natSum_swap g M Q, ← natSum_add]

/-- `2 * ∑_{i < n} i = n * (n - 1)` in `Nat`. -/
theorem two_mul_natSum_id : ∀ n, 2 * natSum (fun i => i) n = n * (n - 1)
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    have ih := two_mul_natSum_id (n + 1)
    have hstep : natSum (fun i => i) (n + 2) = natSum (fun i => i) (n + 1) + (n + 1) := rfl
    rw [hstep, Nat.mul_add, ih]
    have hsub : n + 1 - 1 = n := by omega
    have hsub2 : n + 2 - 1 = n + 1 := by omega
    rw [hsub, hsub2]
    calc (n + 1) * n + 2 * (n + 1) = (n + 1) * n + (n + 1) * 2 := by rw [Nat.mul_comm 2 (n + 1)]
      _ = (n + 1) * (n + 2) := (Nat.mul_add (n + 1) n 2).symm
      _ = (n + 2) * (n + 1) := Nat.mul_comm _ _

/-- `natSum (fun a => a) (y + 1) ≤ y * y` for all `y`. -/
theorem natSum_id_le_sq (y : Nat) : natSum (fun a => a) (y + 1) ≤ y * y := by
  have h := two_mul_natSum_id (y + 1)
  have hsub : y + 1 - 1 = y := by omega
  rw [hsub] at h
  cases y with
  | zero => simp [natSum]
  | succ m =>
    have hle : (m + 2) * (m + 1) ≤ 2 * ((m + 1) * (m + 1)) := by
      have : m + 2 ≤ 2 * (m + 1) := by omega
      calc (m + 2) * (m + 1) ≤ (2 * (m + 1)) * (m + 1) := Nat.mul_le_mul_right _ this
        _ = 2 * ((m + 1) * (m + 1)) := Nat.mul_assoc _ _ _
    have h2 : 2 * natSum (fun a => a) (m + 2) ≤ 2 * ((m + 1) * (m + 1)) := by rw [h]; exact hle
    exact Nat.le_of_mul_le_mul_left h2 (by omega)

/-- Telescoping bound: `∑_{i=0}^{len-1} 1 / (M + 1 + i)² ≤ 1 / M - 1 / (M + len)` for `M ≥ 1`. -/
theorem telescoping_inv_sq (M : Nat) (hM : 1 ≤ M) : ∀ len : Nat,
    qSum (fun i => (1 : QRat) / QRat.ofNat ((M + 1 + i) * (M + 1 + i))) len ≤
    (1 : QRat) / QRat.ofNat M - (1 : QRat) / QRat.ofNat (M + len)
  | 0 => by
    simp only [qSum, Nat.add_zero]
    rw [QRat.sub_eq_add_neg, QRat.add_neg_cancel]
    exact QRat.le_refl 0
  | len + 1 => by
    simp only [qSum]
    have ih := telescoping_inv_sq M hM len
    let k := M + len
    have hk1 : 1 ≤ k := by omega
    have hstep : (1 : QRat) / QRat.ofNat ((k + 1) * (k + 1)) ≤
                 (1 : QRat) / QRat.ofNat k - (1 : QRat) / QRat.ofNat (k + 1) := by
      have hkp : (0 : QRat) < QRat.ofNat k := QRat.ofNat_pos (by omega)
      have hk1p : (0 : QRat) < QRat.ofNat (k + 1) := QRat.ofNat_pos (by omega)
      have hdiff : (1 : QRat) / QRat.ofNat k - (1 : QRat) / QRat.ofNat (k + 1) =
                   (1 : QRat) / (QRat.ofNat k * QRat.ofNat (k + 1)) := by
        have hne1 := QRat.ne_zero_of_pos hkp
        have hne2 := QRat.ne_zero_of_pos hk1p
        have hne12 := QRat.ne_zero_of_pos (QRat.mul_pos hkp hk1p)
        apply QRat.mul_right_cancel hne12
        rw [QRat.sub_mul, QRat.div_eq_mul_inv, QRat.div_eq_mul_inv, QRat.div_eq_mul_inv]
        rw [QRat.one_mul, QRat.one_mul, QRat.one_mul, QRat.inv_mul_cancel hne12]
        have t1 : QRat.inv (QRat.ofNat k) * (QRat.ofNat k * QRat.ofNat (k + 1)) = QRat.ofNat (k + 1) := by
          rw [← QRat.mul_assoc, QRat.inv_mul_cancel hne1, QRat.one_mul]
        have t2 : QRat.inv (QRat.ofNat (k + 1)) * (QRat.ofNat k * QRat.ofNat (k + 1)) = QRat.ofNat k := by
          rw [QRat.mul_comm (QRat.ofNat k), ← QRat.mul_assoc, QRat.inv_mul_cancel hne2, QRat.one_mul]
        rw [t1, t2, QRat.ofNat_add, QRat.add_comm, QRat.add_sub_cancel, QRat.ofNat_one]
      rw [hdiff, QRat.ofNat_mul]
      apply one_div_le_one_div (QRat.mul_pos hkp hk1p)
      exact QRat.mul_le_mul_of_nonneg_right (QRat.ofNat_le_ofNat.mpr (by omega)) (QRat.le_of_lt hk1p)
    have hEq : M + 1 + len = k + 1 := by omega
    have hEq2 : M + (len + 1) = k + 1 := by omega
    rw [hEq, hEq2]
    calc qSum (fun i => (1 : QRat) / QRat.ofNat ((M + 1 + i) * (M + 1 + i))) len +
            (1 : QRat) / QRat.ofNat ((k + 1) * (k + 1))
        ≤ ((1 : QRat) / QRat.ofNat M - (1 : QRat) / QRat.ofNat k) +
            ((1 : QRat) / QRat.ofNat k - (1 : QRat) / QRat.ofNat (k + 1)) :=
          QRat.add_le_add ih hstep
      _ = (1 : QRat) / QRat.ofNat M - (1 : QRat) / QRat.ofNat (k + 1) := by
          simp only [QRat.sub_eq_add_neg]
          rw [QRat.add_assoc, ← QRat.add_assoc (-((1 : QRat) / QRat.ofNat k)),
              QRat.neg_add_cancel, QRat.zero_add]

theorem telescoping_inv_sq_le (M : Nat) (hM : 1 ≤ M) (len : Nat) :
    qSum (fun i => (1 : QRat) / QRat.ofNat ((M + 1 + i) * (M + 1 + i))) len ≤
    (1 : QRat) / QRat.ofNat M := by
  have h1 := telescoping_inv_sq M hM len
  have h2 : (0 : QRat) ≤ (1 : QRat) / QRat.ofNat (M + len) :=
    QRat.le_of_lt (QRat.div_pos QRat.zero_lt_one (QRat.ofNat_pos (by omega)))
  have h3 : (1 : QRat) / QRat.ofNat M - (1 : QRat) / QRat.ofNat (M + len) ≤
            (1 : QRat) / QRat.ofNat M := by
    rw [QRat.sub_eq_add_neg]
    calc (1 : QRat) / QRat.ofNat M + -((1 : QRat) / QRat.ofNat (M + len))
        ≤ (1 : QRat) / QRat.ofNat M + 0 :=
          QRat.add_le_add_left (by simpa [QRat.neg_zero] using QRat.neg_le_neg h2) _
      _ = (1 : QRat) / QRat.ofNat M := QRat.add_zero _
  exact QRat.le_trans h1 h3

/-- Sum of multiples of `p` up to `y`: `p * ∑_{1 ≤ a ≤ y, p ∣ a} a ≤ y²`. -/
theorem sum_multiples_mul_le (y p : Nat) (hp : 1 ≤ p) :
    p * natSum (fun a => if p ∣ a then a else 0) (y + 1) ≤ y * y := by
  suffices hEq : natSum (fun a => if p ∣ a then a else 0) (y + 1) = p * natSum (fun j => j) (y / p + 1) by
    rw [hEq]
    have h2 := natSum_id_le_sq (y / p)
    have hpm : p * (y / p) ≤ y := Nat.mul_div_le y p
    calc p * (p * natSum (fun j => j) (y / p + 1))
        ≤ p * (p * (y / p * (y / p))) := Nat.mul_le_mul_left p (Nat.mul_le_mul_left p h2)
      _ = (p * (y / p)) * (p * (y / p)) := by ac_rfl
      _ ≤ y * y := Nat.mul_le_mul hpm hpm
  induction y with
  | zero =>
    simp [natSum, Nat.zero_div]
  | succ y ih =>
    have hstep : natSum (fun a => if p ∣ a then a else 0) (y + 2) = natSum (fun a => if p ∣ a then a else 0) (y + 1) + (if p ∣ (y + 1) then y + 1 else 0) := rfl
    rw [hstep, ih]
    by_cases hdvd : p ∣ (y + 1)
    · simp only [hdvd, ↓reduceIte]
      obtain ⟨q, hq⟩ := hdvd
      have hq1 : 1 ≤ q := by
        cases q with
        | zero => simp at hq
        | succ _ => exact Nat.zero_lt_succ _
      have hdiv1 : (y + 1) / p = q := by rw [hq, Nat.mul_div_cancel_left q (by omega)]
      have hdiv0 : y / p = q - 1 := by
        have hlt : p * (q - 1) ≤ y := by
          have : p * (q - 1) + p = p * q := by
            have : q - 1 + 1 = q := by omega
            rw [← Nat.mul_add_one, this]
          omega
        have hgt : y < p * q := by omega
        have h1 : q - 1 ≤ y / p := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact hlt)
        have h2 : y / p < q := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.mul_comm]; exact hgt)
        omega
      rw [hdiv1, hdiv0]
      have hq_eq : q - 1 + 1 = q := by omega
      rw [hq_eq]
      have hstep2 : natSum (fun j => j) (q + 1) = natSum (fun j => j) q + q := rfl
      rw [hstep2, Nat.mul_add, ← hq]
    · simp only [hdvd, ↓reduceIte]
      have hdiv_eq : (y + 1) / p = y / p := by
        have h1 : p * (y / p) + y % p = y := Nat.div_add_mod y p
        have hlt : y % p < p := Nat.mod_lt y (by omega)
        have hlt2 : y % p + 1 < p := Classical.byContradiction fun hge => by
          have heq : y % p + 1 = p := by omega
          have hdivp : p ∣ (y + 1) := ⟨y / p + 1, by rw [Nat.mul_add_one]; omega⟩
          exact hdvd hdivp
        have h3 : y / p ≤ (y + 1) / p := Nat.div_le_div_right (by omega)
        have h4 : (y + 1) / p < y / p + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega)
        omega
      rw [hdiv_eq, Nat.add_zero]

/-! ### 2. Reciprocal sum of `S` and `exists_prime_not_in_S` -/

/-- Sum of `1 / p` for `p < n` with `S p = true` and `1 ≤ p`. -/
def recipSumUpTo (S : Nat → Bool) : Nat → QRat
  | 0 => 0
  | n + 1 => recipSumUpTo S n + if S n && decide (1 ≤ n) then (1 : QRat) / QRat.ofNat n else 0

theorem recipSumUpTo_mono (S : Nat → Bool) {a b : Nat} (h : a ≤ b) :
    recipSumUpTo S a ≤ recipSumUpTo S b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    rw [ha]; exact QRat.le_refl _
  | succ b ih =>
    by_cases hle : a ≤ b
    · have hstep : recipSumUpTo S (b + 1) = recipSumUpTo S b + if S b && decide (1 ≤ b) then (1 : QRat) / QRat.ofNat b else 0 := rfl
      rw [hstep]
      have hterm : (0 : QRat) ≤ if S b && decide (1 ≤ b) then (1 : QRat) / QRat.ofNat b else 0 := by
        split
        · rename_i hc
          have hb1 : 1 ≤ b := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.2
          exact QRat.le_of_lt (QRat.div_pos QRat.zero_lt_one (QRat.ofNat_pos (by omega)))
        · exact QRat.le_refl 0
      calc recipSumUpTo S a ≤ recipSumUpTo S b := ih hle
        _ = recipSumUpTo S b + 0 := (QRat.add_zero _).symm
        _ ≤ _ := QRat.add_le_add_left hterm _
    · have ha : a = b + 1 := by omega
      rw [ha]; exact QRat.le_refl _

theorem recipSumUpTo_nonneg (S : Nat → Bool) (n : Nat) : 0 ≤ recipSumUpTo S n :=
  recipSumUpTo_mono S (Nat.zero_le n)

theorem recipSumUpTo_cauchy {S : Nat → Bool} {B : QRat} (hB : ∀ n, recipSumUpTo S n ≤ B) :
    ∀ ε : QRat, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → m ≤ n →
      recipSumUpTo S n - recipSumUpTo S m < ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := mono_bounded_cauchy (recipSumUpTo S) B (fun n => recipSumUpTo_mono S (Nat.le_succ n)) hB (ε / 2) (QRat.half_pos hε)
  refine ⟨N, fun m n hm hmn => ?_⟩
  have h1 := hN m n hm hmn
  have hhalf_lt : ε / 2 < ε := by
    have h := QRat.add_lt_add_right (QRat.half_pos hε) (ε / 2)
    rwa [QRat.zero_add, QRat.half_add_half] at h
  exact QRat.lt_of_le_of_lt h1 hhalf_lt

/-- If `S : Nat → Bool` has bounded reciprocal sum, then for every `N` there is a prime `q > N`
    with `S q = false`. -/
theorem exists_prime_not_in_S {S : Nat → Bool} {B : QRat} (hB : ∀ n, recipSumUpTo S n ≤ B) :
    ∀ N : Nat, ∃ q : Nat, N < q ∧ IsPrime q ∧ S q = false := by
  intro N
  refine Classical.byContradiction fun hnone => ?_
  have hall : ∀ q : Nat, N < q → IsPrime q → S q = true := by
    intro q hq hp
    cases hSq : S q with
    | true => rfl
    | false => exact absurd ⟨q, hq, hp, hSq⟩ hnone
  have hsum_le : ∀ len : Nat, sumOddPrimeRecip N len ≤ recipSumUpTo S (nthOddPrime (N + len)) := by
    intro len
    induction len with
    | zero =>
      simp only [sumOddPrimeRecip]
      exact recipSumUpTo_nonneg S _
    | succ len ih =>
      unfold sumOddPrimeRecip
      let p := nthOddPrime (N + len)
      have hp_prime : IsPrime p := nthOddPrime_isPrime (N + len)
      have hp_ge : 2 * (N + len) + 3 ≤ p := nthOddPrime_ge (N + len)
      have hp_gt : N < p := by omega
      have hp_S : S p = true := hall p hp_gt hp_prime
      have hp1 : 1 ≤ p := by omega
      have hcond : (S p && decide (1 ≤ p)) = true := by simp [hp_S, hp1]
      have hstep : recipSumUpTo S p + (1 : QRat) / QRat.ofNat p = recipSumUpTo S (p + 1) := by
        change recipSumUpTo S p + (1 : QRat) / QRat.ofNat p = recipSumUpTo S p + if S p && decide (1 ≤ p) then (1 : QRat) / QRat.ofNat p else 0
        rw [hcond]; simp
      have hlt_next : p + 1 ≤ nthOddPrime (N + (len + 1)) := nthOddPrime_strictMono (by omega)
      calc sumOddPrimeRecip N len + (1 : QRat) / QRat.ofNat p
          ≤ recipSumUpTo S p + (1 : QRat) / QRat.ofNat p := QRat.add_le_add_right ih _
        _ = recipSumUpTo S (p + 1) := hstep
        _ ≤ recipSumUpTo S (nthOddPrime (N + (len + 1))) := recipSumUpTo_mono S hlt_next
  exact not_bounded_oddPrimeRecip_tail N ⟨B, fun len =>
    QRat.le_trans (hsum_le len) (hB (nthOddPrime (N + len)))⟩

/-! ### 3. Prefix sieve `prefixS`, modulus `M_N`, totient `Φ_N`, and density `δ_N` -/

/-- Finite prefix of `S` up to `N`: primes `p ≤ N` in `S`. -/
def prefixS (S : Nat → Bool) (N : Nat) (p : Nat) : Bool :=
  decide (p ≤ N) && S p

theorem prefixS_imp_S {S : Nat → Bool} {N p : Nat} (h : prefixS S N p = true) : S p = true := by
  simp only [prefixS, Bool.and_eq_true] at h; exact h.2

theorem prefixS_le {S : Nat → Bool} {N p : Nat} (h : prefixS S N p = true) : p ≤ N := by
  simp only [prefixS, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1

theorem coprimeToS_prefix_of_coprimeToS {S : Nat → Bool} {N a : Nat} (h : CoprimeToS S a) :
    CoprimeToS (prefixS S N) a :=
  ⟨h.1, fun p hp hdvd => by unfold prefixS; rw [h.2 p hp hdvd, Bool.and_false]⟩

/-- Modulus `M_N = ∏_{p ≤ N, S p = true} p`. -/
def prefixMod (S : Nat → Bool) : Nat → Nat
  | 0 => 1
  | n + 1 => if S (n + 1) then (n + 1) * prefixMod S n else prefixMod S n

theorem prefixMod_pos (S : Nat → Bool) : ∀ N, 1 ≤ prefixMod S N
  | 0 => Nat.le_refl 1
  | n + 1 => by
    unfold prefixMod
    split
    · exact Nat.mul_le_mul (Nat.zero_lt_succ n) (prefixMod_pos S n)
    · exact prefixMod_pos S n

theorem dvd_prefixMod_of_prefixS {S : Nat → Bool} (hS : ∀ p, S p = true → IsPrime p) :
    ∀ N p, prefixS S N p = true → p ∣ prefixMod S N
  | 0, p, hp => by
    have hle := prefixS_le hp
    have hpr := hS p (prefixS_imp_S hp)
    have := hpr.1
    omega
  | n + 1, p, hp => by
    have hle := prefixS_le hp
    have hSp := prefixS_imp_S hp
    unfold prefixMod
    by_cases hEq : p = n + 1
    · subst hEq; simp only [hSp, ↓reduceIte]
      exact Nat.dvd_mul_right (n + 1) (prefixMod S n)
    · have hpre : prefixS S n p = true := by
        simp only [prefixS, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨by omega, hSp⟩
      have ih := dvd_prefixMod_of_prefixS hS n p hpre
      split
      · exact Nat.dvd_mul_left_of_dvd ih (n + 1)
      · exact ih

theorem not_dvd_prefixMod_of_gt {S : Nat → Bool} (hS : ∀ p, S p = true → IsPrime p)
    {q : Nat} (hq : IsPrime q) : ∀ N, N < q → ¬(q ∣ prefixMod S N)
  | 0, _ => by
    unfold prefixMod
    intro h
    have := Nat.le_of_dvd (by omega) h
    have := hq.1
    omega
  | n + 1, hlt => by
    unfold prefixMod
    split
    · intro hdvd
      cases isPrime_dvd_mul hq hdvd with
      | inl h1 =>
        have := Nat.le_of_dvd (by omega) h1
        omega
      | inr h2 => exact not_dvd_prefixMod_of_gt hS hq n (by omega) h2
    · exact not_dvd_prefixMod_of_gt hS hq n (by omega)

/-- Totient `Φ_N = |{a ∈ {1, ..., M_N} : CoprimeToS (prefixS S N) a}|`. -/
def prefixPhi (S : Nat → Bool) (N : Nat) : Nat :=
  natSum (fun r => if coprimeToSBool (prefixS S N) (r + 1) then 1 else 0) (prefixMod S N)

/-- Weighted residue sum `B_N = ∑_{a ∈ {1, ..., M_N}, CoprimeToS (prefixS S N) a} a`. -/
def prefixResSum (S : Nat → Bool) (N : Nat) : Nat :=
  natSum (fun r => if coprimeToSBool (prefixS S N) (r + 1) then r + 1 else 0) (prefixMod S N)

theorem prefixPhi_zero (S : Nat → Bool) : prefixPhi S 0 = 1 := by
  change natSum (fun r => if coprimeToSBool (prefixS S 0) (r + 1) then 1 else 0) 1 = 1
  have hc : coprimeToSBool (prefixS S 0) 1 = true :=
    (coprimeToSBool_eq_true _ 1).mpr (coprimeToS_one _)
  simp [natSum, hc]

theorem prefixPhi_le_mod (S : Nat → Bool) (N : Nat) : prefixPhi S N ≤ prefixMod S N := by
  unfold prefixPhi
  calc natSum (fun r => if coprimeToSBool (prefixS S N) (r + 1) then 1 else 0) (prefixMod S N)
      ≤ natSum (fun _ => 1) (prefixMod S N) := natSum_mono (fun _ _ => by split <;> omega)
    _ = prefixMod S N := by rw [natSum_const, Nat.mul_one]

theorem prefixResSum_le (S : Nat → Bool) (N : Nat) : prefixResSum S N ≤ prefixMod S N * prefixPhi S N := by
  unfold prefixResSum prefixPhi
  rw [← natSum_mul_left]
  exact natSum_mono (fun r hr => by split <;> omega)

/-- Periodicity of `CoprimeToS (prefixS S N)` with period `prefixMod S N`. -/
theorem coprimeToS_prefix_add_mul {S : Nat → Bool} (hS : ∀ p, S p = true → IsPrime p)
    (N q r : Nat) :
    CoprimeToS (prefixS S N) (q * prefixMod S N + (r + 1)) ↔
    CoprimeToS (prefixS S N) (r + 1) := by
  constructor
  · intro ⟨_, h⟩
    refine ⟨by omega, fun p hpr hdvd => ?_⟩
    cases hpre : prefixS S N p with
    | false => rfl
    | true =>
      have hd2 : p ∣ q * prefixMod S N + (r + 1) :=
        Nat.dvd_add (Nat.dvd_mul_left_of_dvd (dvd_prefixMod_of_prefixS hS N p hpre) q) hdvd
      have hf := h p hpr hd2
      rw [hpre] at hf; cases hf
  · intro ⟨_, h⟩
    refine ⟨by omega, fun p hpr hdvd => ?_⟩
    cases hpre : prefixS S N p with
    | false => rfl
    | true =>
      have h1 : p ∣ q * prefixMod S N :=
        Nat.dvd_mul_left_of_dvd (dvd_prefixMod_of_prefixS hS N p hpre) q
      have hd2 : p ∣ (r + 1) := (Nat.dvd_add_right h1).mp hdvd
      have hf := h p hpr hd2
      rw [hpre] at hf; cases hf

/-- Unique multiple of prime `p` among `{q * M + a : q < p}` when `¬(p ∣ M)`. -/
theorem unique_dvd_linear {p M a : Nat} (hp : IsPrime p) (hnd : ¬(p ∣ M)) :
    ∃ q₀ : Nat, q₀ < p ∧ p ∣ (q₀ * M + a) ∧ ∀ q : Nat, q < p → p ∣ (q * M + a) → q = q₀ := by
  have hcop : Nat.gcd p M = 1 := isPrime_coprime_of_not_dvd hp hnd
  have hbez := bezout_spec p M
  rw [hcop] at hbez
  let u : Int := (bezout p M).1
  let v : Int := (bezout p M).2
  have hp0 : (0 : Int) < (p : Int) := by have := hp.1; omega
  let target : Int := (-(a : Int) * v) % (p : Int)
  have ht_nn : 0 ≤ target := Int.emod_nonneg _ (by omega)
  have ht_lt : target < (p : Int) := Int.emod_lt_of_pos _ hp0
  let q₀ : Nat := target.toNat
  have hq₀_lt : q₀ < p := by omega
  have hq₀_int : (q₀ : Int) = target := by omega
  have hdvd₀ : p ∣ (q₀ * M + a) := by
    apply Int.ofNat_dvd.mp
    rw [Int.natCast_add, Int.natCast_mul, hq₀_int]
    -- `target = -(a : Int) * v - (p : Int) * k`
    let k : Int := (-(a : Int) * v) / (p : Int)
    have hdiv : (p : Int) * k + target = -(a : Int) * v := Int.mul_ediv_add_emod _ (p : Int)
    have htarget_eq : target = -(a : Int) * v - (p : Int) * k := by omega
    rw [htarget_eq, Int.sub_mul]
    -- `(-(a : Int) * v) * M + a = a * (1 - v * M) = a * (u * p)`
    have h1 : (-(a : Int) * v) * (M : Int) - (p : Int) * k * (M : Int) + (a : Int) =
              (p : Int) * ((a : Int) * u - k * (M : Int)) := by
      have hvm : v * (M : Int) = 1 - u * (p : Int) := by
        have hc1 : (p : Int) * u = u * (p : Int) := Int.mul_comm _ _
        have hc2 : (M : Int) * v = v * (M : Int) := Int.mul_comm _ _
        have hbez' : (p : Int) * u + (M : Int) * v = 1 := hbez
        omega
      have e1 : (-(a : Int) * v) * (M : Int) = -(a : Int) * (v * (M : Int)) := by ac_rfl
      rw [e1, hvm, Int.mul_sub, Int.mul_one, Int.mul_sub]
      have e2 : (-(a : Int)) * (u * (p : Int)) = -((p : Int) * ((a : Int) * u)) := by
        rw [Int.neg_mul]; congr 1; ac_rfl
      have e3 : (p : Int) * k * (M : Int) = (p : Int) * (k * (M : Int)) := by ac_rfl
      rw [e2, e3]; omega
    exact ⟨(a : Int) * u - k * (M : Int), h1⟩
  refine ⟨q₀, hq₀_lt, hdvd₀, fun q hq hdvd => ?_⟩
  by_cases hle : q₀ ≤ q
  · have hdiff : (q - q₀) * M + (q₀ * M + a) = q * M + a := by
      rw [Nat.sub_mul]; have : q₀ * M ≤ q * M := Nat.mul_le_mul_right M hle; omega
    have hpd : p ∣ (q - q₀) * M := (Nat.dvd_add_left hdvd₀).mp (hdiff ▸ hdvd)
    cases isPrime_dvd_mul hp hpd with
    | inl h1 =>
      cases h0 : q - q₀ with
      | zero => omega
      | succ d =>
        rw [h0] at h1
        have := Nat.le_of_dvd (Nat.zero_lt_succ d) h1
        omega
    | inr h2 => exact absurd h2 hnd
  · have hle2 : q ≤ q₀ := by omega
    have hdiff : (q₀ - q) * M + (q * M + a) = q₀ * M + a := by
      rw [Nat.sub_mul]; have : q * M ≤ q₀ * M := Nat.mul_le_mul_right M hle2; omega
    have hpd : p ∣ (q₀ - q) * M := (Nat.dvd_add_left hdvd).mp (hdiff ▸ hdvd₀)
    cases isPrime_dvd_mul hp hpd with
    | inl h1 =>
      cases h0 : q₀ - q with
      | zero => omega
      | succ d =>
        rw [h0] at h1
        have := Nat.le_of_dvd (Nat.zero_lt_succ d) h1
        omega
    | inr h2 => exact absurd h2 hnd

theorem natSum_skip_one (q₀ : Nat) : ∀ n,
    natSum (fun q => if q = q₀ then 0 else 1) n = if q₀ < n then n - 1 else n
  | 0 => rfl
  | n + 1 => by
    simp only [natSum]
    rw [natSum_skip_one q₀ n]
    by_cases h1 : q₀ < n
    · have h2 : q₀ < n + 1 := by omega
      have hne : n ≠ q₀ := by omega
      simp [h1, h2, hne]; omega
    · by_cases hEq : n = q₀
      · subst hEq; simp [Nat.lt_irrefl]
      · have h2 : ¬(q₀ < n + 1) := by omega
        simp only [h1, h2, hEq, ↓reduceIte]

theorem prefixPhi_step_false {S : Nat → Bool} {N : Nat} (hf : S (N + 1) = false) :
    prefixMod S (N + 1) = prefixMod S N ∧ prefixPhi S (N + 1) = prefixPhi S N := by
  have hmod : prefixMod S (N + 1) = prefixMod S N := by
    change (if S (N + 1) then (N + 1) * prefixMod S N else prefixMod S N) = prefixMod S N
    simp [hf]
  have hS_eq : prefixS S (N + 1) = prefixS S N := by
    funext p; unfold prefixS
    by_cases hEq : p = N + 1
    · subst hEq; simp [hf]
    · have : decide (p ≤ N + 1) = decide (p ≤ N) := by
        by_cases hle : p ≤ N <;> simp [hle, (by omega : p ≤ N + 1 ↔ p ≤ N)]
      rw [this]
  refine ⟨hmod, ?_⟩
  unfold prefixPhi; rw [hmod, hS_eq]

theorem prefixPhi_step_true {S : Nat → Bool} (hS : ∀ p, S p = true → IsPrime p)
    {N : Nat} (ht : S (N + 1) = true) :
    prefixMod S (N + 1) = (N + 1) * prefixMod S N ∧
    prefixPhi S (N + 1) = N * prefixPhi S N := by
  let p := N + 1
  have hp : IsPrime p := hS p ht
  have hmod : prefixMod S (N + 1) = p * prefixMod S N := by
    change (if S (N + 1) then (N + 1) * prefixMod S N else prefixMod S N) = p * prefixMod S N
    simp [ht, p]
  refine ⟨hmod, ?_⟩
  unfold prefixPhi
  rw [hmod, natSum_mul_blocks, natSum_swap]
  rw [← natSum_mul_left]
  apply natSum_congr
  intro r hr
  have hnd : ¬(p ∣ prefixMod S N) := not_dvd_prefixMod_of_gt hS hp N (by omega)
  by_cases hcop : CoprimeToS (prefixS S N) (r + 1)
  · have hcb : coprimeToSBool (prefixS S N) (r + 1) = true := (coprimeToSBool_eq_true _ _).mpr hcop
    simp only [hcb, ↓reduceIte, Nat.mul_one]
    obtain ⟨q₀, hq₀_lt, hq₀_dvd, hq₀_uniq⟩ := unique_dvd_linear hp hnd (a := r + 1)
    have hcongr : natSum (fun q => if coprimeToSBool (prefixS S (N + 1)) (q * prefixMod S N + r + 1) then 1 else 0) p =
                  natSum (fun q => if q = q₀ then 0 else 1) p := by
      apply natSum_congr; intro q hq
      have hiff : CoprimeToS (prefixS S (N + 1)) (q * prefixMod S N + (r + 1)) ↔ q ≠ q₀ := by
        constructor
        · intro h1 hEq; subst hEq
          have hp_in : prefixS S (N + 1) p = true := by
            simp only [prefixS, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨by omega, ht⟩
          have hf := h1.2 p hp hq₀_dvd
          rw [hp_in] at hf; cases hf
        · intro hne
          have hpre := (coprimeToS_prefix_add_mul hS N q r).mpr hcop
          refine ⟨by omega, fun q' hq'pr hdvd => ?_⟩
          cases hq' : prefixS S (N + 1) q' with
          | false => rfl
          | true =>
            have hle := prefixS_le hq'
            have hSq' := prefixS_imp_S hq'
            by_cases hEq : q' = p
            · subst hEq; exact absurd (hq₀_uniq q hq hdvd) hne
            · have hpre' : prefixS S N q' = true := by
                simp only [prefixS, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨by omega, hSq'⟩
              have hf := hpre.2 q' hq'pr hdvd
              rw [hpre'] at hf; cases hf
      have hadd : q * prefixMod S N + r + 1 = q * prefixMod S N + (r + 1) := by omega
      rw [hadd]
      by_cases hEq : q = q₀
      · have hcf : coprimeToSBool (prefixS S (N + 1)) (q * prefixMod S N + (r + 1)) = false := by
          cases hc : coprimeToSBool (prefixS S (N + 1)) (q * prefixMod S N + (r + 1)) with
          | false => rfl
          | true => exact absurd hEq (hiff.mp ((coprimeToSBool_eq_true _ _).mp hc))
        rw [hcf, hEq]; simp
      · have hct : coprimeToSBool (prefixS S (N + 1)) (q * prefixMod S N + (r + 1)) = true :=
          (coprimeToSBool_eq_true _ _).mpr (hiff.mpr hEq)
        rw [hct]; simp [hEq]
    rw [hcongr, natSum_skip_one q₀ p]
    simp only [hq₀_lt, ↓reduceIte, p, Nat.add_sub_cancel]
  · have hcf : coprimeToSBool (prefixS S N) (r + 1) = false := by
      cases hc : coprimeToSBool (prefixS S N) (r + 1) with
      | false => rfl
      | true => exact absurd ((coprimeToSBool_eq_true _ _).mp hc) hcop
    simp only [hcf, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero]
    have hzero : natSum (fun q => if coprimeToSBool (prefixS S (N + 1)) (q * prefixMod S N + r + 1) then 1 else 0) p =
                 natSum (fun _ => 0) p := by
      apply natSum_congr; intro q _
      have hadd : q * prefixMod S N + r + 1 = q * prefixMod S N + (r + 1) := by omega
      rw [hadd]
      have hcf2 : coprimeToSBool (prefixS S (N + 1)) (q * prefixMod S N + (r + 1)) = false := by
        cases hc : coprimeToSBool (prefixS S (N + 1)) (q * prefixMod S N + (r + 1)) with
        | false => rfl
        | true =>
          have h1 := (coprimeToSBool_eq_true _ _).mp hc
          have h2 : CoprimeToS (prefixS S N) (q * prefixMod S N + (r + 1)) :=
            ⟨h1.1, fun q' hq'pr hdvd => by
              have hf := h1.2 q' hq'pr hdvd
              cases hq' : prefixS S N q' with
              | false => rfl
              | true =>
                have hle := prefixS_le hq'
                have hSq' := prefixS_imp_S hq'
                have ht' : prefixS S (N + 1) q' = true := by
                  simp only [prefixS, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨by omega, hSq'⟩
                rw [ht'] at hf; cases hf⟩
          exact absurd ((coprimeToS_prefix_add_mul hS N q r).mp h2) hcop
      simp [hcf2]
    rw [hzero, natSum_const, Nat.mul_zero]

theorem prefixPhi_pos {S : Nat → Bool} (hS : ∀ p, S p = true → IsPrime p) :
    ∀ N, 1 ≤ prefixPhi S N
  | 0 => by rw [prefixPhi_zero]; exact Nat.le_refl 1
  | N + 1 => by
    cases h : S (N + 1) with
    | false => rw [(prefixPhi_step_false h).2]; exact prefixPhi_pos hS N
    | true =>
      have hp := hS (N + 1) h
      have hN1 : 1 ≤ N := by have := hp.1; omega
      rw [(prefixPhi_step_true hS h).2]
      exact Nat.mul_le_mul hN1 (prefixPhi_pos hS N)

/-- Prefix density `δ_N = Φ_N / (2 * M_N)`. -/
def deltaN (S : Nat → Bool) (N : Nat) : QRat :=
  QRat.ofNat (prefixPhi S N) / QRat.ofNat (2 * prefixMod S N)

theorem deltaN_pos {S : Nat → Bool} (hS : ∀ p, S p = true → IsPrime p) (N : Nat) :
    0 < deltaN S N :=
  QRat.div_pos (QRat.ofNat_pos (prefixPhi_pos hS N))
    (QRat.ofNat_pos (by have := prefixMod_pos S N; omega))

theorem deltaN_le_half (S : Nat → Bool) (N : Nat) : deltaN S N ≤ (1 : QRat) / 2 := by
  unfold deltaN
  have hM : (0 : QRat) < QRat.ofNat (prefixMod S N) := QRat.ofNat_pos (prefixMod_pos S N)
  have h2 : (0 : QRat) < (2 : QRat) := QRat.zero_lt_two
  have h2M : (0 : QRat) < QRat.ofNat (2 * prefixMod S N) := QRat.ofNat_pos (by have := prefixMod_pos S N; omega)
  rw [QRat.div_le_iff h2M]
  have hle : QRat.ofNat (prefixPhi S N) ≤ QRat.ofNat (prefixMod S N) :=
    QRat.ofNat_le_ofNat.mpr (prefixPhi_le_mod S N)
  have hEq : ((1 : QRat) / 2) * QRat.ofNat (2 * prefixMod S N) = QRat.ofNat (prefixMod S N) := by
    rw [QRat.ofNat_mul, QRat.ofNat_two, QRat.div_eq_mul_inv, QRat.one_mul, ← QRat.mul_assoc,
        QRat.inv_mul_cancel (QRat.ne_zero_of_pos h2), QRat.one_mul]
  rw [hEq]; exact hle

theorem deltaN_step_false {S : Nat → Bool} {N : Nat} (hf : S (N + 1) = false) :
    deltaN S (N + 1) = deltaN S N := by
  unfold deltaN
  rw [(prefixPhi_step_false hf).1, (prefixPhi_step_false hf).2]

theorem deltaN_step_true {S : Nat → Bool} (hS : ∀ p, S p = true → IsPrime p)
    {N : Nat} (ht : S (N + 1) = true) :
    deltaN S (N + 1) = deltaN S N * (1 - (1 : QRat) / QRat.ofNat (N + 1)) := by
  unfold deltaN
  rw [(prefixPhi_step_true hS ht).1, (prefixPhi_step_true hS ht).2]
  have hMpos : (0 : QRat) < QRat.ofNat (2 * prefixMod S N) :=
    QRat.ofNat_pos (by have := prefixMod_pos S N; omega)
  have hppos : (0 : QRat) < QRat.ofNat (N + 1) := QRat.ofNat_pos (by omega)
  have hne1 := QRat.ne_zero_of_pos hMpos
  have hne2 := QRat.ne_zero_of_pos hppos
  have h1sub : (1 : QRat) - (1 : QRat) / QRat.ofNat (N + 1) = QRat.ofNat N / QRat.ofNat (N + 1) := by
    apply QRat.mul_right_cancel hne2
    rw [QRat.sub_mul, QRat.one_mul, QRat.div_eq_mul_inv, QRat.div_eq_mul_inv,
        QRat.one_mul, QRat.inv_mul_cancel hne2, QRat.mul_assoc, QRat.inv_mul_cancel hne2, QRat.mul_one]
    rw [QRat.ofNat_add, QRat.ofNat_one, QRat.add_sub_cancel]
  rw [h1sub]
  have hden : 2 * ((N + 1) * prefixMod S N) = (N + 1) * (2 * prefixMod S N) := by ac_rfl
  rw [hden, QRat.ofNat_mul, QRat.ofNat_mul]
  have hne12 := QRat.ne_zero_of_pos (QRat.mul_pos hppos hMpos)
  apply QRat.mul_right_cancel hne12
  rw [QRat.div_eq_mul_inv, QRat.mul_assoc, QRat.inv_mul_cancel hne12, QRat.mul_one]
  rw [QRat.div_eq_mul_inv, QRat.div_eq_mul_inv]
  have e : (QRat.ofNat (prefixPhi S N) * QRat.inv (QRat.ofNat (2 * prefixMod S N))) *
           (QRat.ofNat N * QRat.inv (QRat.ofNat (N + 1))) *
           (QRat.ofNat (N + 1) * QRat.ofNat (2 * prefixMod S N)) =
           QRat.ofNat N * QRat.ofNat (prefixPhi S N) := by
    have t1 : (QRat.ofNat (prefixPhi S N) * QRat.inv (QRat.ofNat (2 * prefixMod S N))) *
              (QRat.ofNat N * QRat.inv (QRat.ofNat (N + 1))) *
              (QRat.ofNat (N + 1) * QRat.ofNat (2 * prefixMod S N)) =
              (QRat.ofNat N * QRat.ofNat (prefixPhi S N)) *
              ((QRat.inv (QRat.ofNat (N + 1)) * QRat.ofNat (N + 1)) *
               (QRat.inv (QRat.ofNat (2 * prefixMod S N)) * QRat.ofNat (2 * prefixMod S N))) := by
      ac_rfl
    rw [t1, QRat.inv_mul_cancel hne2, QRat.inv_mul_cancel hne1, QRat.mul_one, QRat.mul_one]
  exact e.symm

theorem deltaN_anti {S : Nat → Bool} (hS : ∀ p, S p = true → IsPrime p) (N : Nat) :
    deltaN S (N + 1) ≤ deltaN S N := by
  cases h : S (N + 1) with
  | false => rw [deltaN_step_false h]; exact QRat.le_refl _
  | true =>
    rw [deltaN_step_true hS h]
    have hpos := deltaN_pos hS N
    have hle1 : (1 : QRat) - (1 : QRat) / QRat.ofNat (N + 1) ≤ 1 := by
      have hinv : (0 : QRat) ≤ (1 : QRat) / QRat.ofNat (N + 1) :=
        QRat.le_of_lt (QRat.div_pos QRat.zero_lt_one (QRat.ofNat_pos (by omega)))
      rw [QRat.sub_eq_add_neg]
      calc (1 : QRat) + -((1 : QRat) / QRat.ofNat (N + 1))
          ≤ 1 + 0 := QRat.add_le_add_left (by simpa [QRat.neg_zero] using QRat.neg_le_neg hinv) 1
        _ = 1 := QRat.add_zero 1
    calc deltaN S N * (1 - (1 : QRat) / QRat.ofNat (N + 1))
        ≤ deltaN S N * 1 := QRat.mul_le_mul_of_nonneg_left hle1 (QRat.le_of_lt hpos)
      _ = deltaN S N := QRat.mul_one _

/-- Bernoulli/Weierstrass lower bound:
    `deltaN S N ≥ deltaN S N₀ * (1 - (recipSumUpTo S (N + 1) - recipSumUpTo S (N₀ + 1)))` for `N₀ ≤ N`. -/
theorem deltaN_lower_bound {S : Nat → Bool} (hS : ∀ p, S p = true → IsPrime p) (N₀ : Nat) :
    ∀ N, N₀ ≤ N →
      deltaN S N₀ * (1 - (recipSumUpTo S (N + 1) - recipSumUpTo S (N₀ + 1))) ≤ deltaN S N := by
  intro N hle
  induction N with
  | zero =>
    have h0 : N₀ = 0 := by omega
    subst h0
    rw [QRat.sub_self, QRat.sub_eq_add_neg, QRat.neg_zero, QRat.add_zero, QRat.mul_one]
    exact QRat.le_refl _
  | succ N ih =>
    by_cases hEq : N₀ = N + 1
    · subst hEq
      rw [QRat.sub_self, QRat.sub_eq_add_neg, QRat.neg_zero, QRat.add_zero, QRat.mul_one]
      exact QRat.le_refl _
    · have hle' : N₀ ≤ N := by omega
      have ih' := ih hle'
      cases h : S (N + 1) with
      | false =>
        rw [deltaN_step_false h]
        have hrec : recipSumUpTo S (N + 2) = recipSumUpTo S (N + 1) := by
          change recipSumUpTo S (N + 1) + (if S (N + 1) && decide (1 ≤ N + 1) then (1 : QRat) / QRat.ofNat (N + 1) else 0) = recipSumUpTo S (N + 1)
          simp [h, QRat.add_zero]
        rw [hrec]; exact ih'
      | true =>
        rw [deltaN_step_true hS h]
        let a : QRat := (1 : QRat) / QRat.ofNat (N + 1)
        let r : QRat := recipSumUpTo S (N + 1) - recipSumUpTo S (N₀ + 1)
        have hrec : recipSumUpTo S (N + 2) = recipSumUpTo S (N + 1) + a := by
          change recipSumUpTo S (N + 1) + (if S (N + 1) && decide (1 ≤ N + 1) then (1 : QRat) / QRat.ofNat (N + 1) else 0) = recipSumUpTo S (N + 1) + a
          have hc : (S (N + 1) && decide (1 ≤ N + 1)) = true := by simp [h]
          rw [hc]; simp [a]
        have hr_nn : 0 ≤ r := by
          have := recipSumUpTo_mono S (by omega : N₀ + 1 ≤ N + 1)
          have := QRat.add_le_add_right this (-recipSumUpTo S (N₀ + 1))
          simpa [r, QRat.sub_eq_add_neg, QRat.add_neg_cancel] using this
        have ha_nn : 0 ≤ a :=
          QRat.le_of_lt (QRat.div_pos QRat.zero_lt_one (QRat.ofNat_pos (by omega)))
        have h1a_nn : 0 ≤ 1 - a := by
          have ha1 : a ≤ 1 := by
            have hp : (0 : QRat) < QRat.ofNat (N + 1) := QRat.ofNat_pos (by omega)
            rw [QRat.div_le_iff hp, QRat.one_mul]
            exact QRat.ofNat_le_ofNat.mpr (Nat.zero_lt_succ N)
          have := QRat.add_le_add_left (QRat.neg_le_neg ha1) 1
          simpa [QRat.sub_eq_add_neg, QRat.add_neg_cancel] using this
        have hsub_eq : recipSumUpTo S (N + 2) - recipSumUpTo S (N₀ + 1) = r + a := by
          rw [hrec]; simp only [r, QRat.sub_eq_add_neg]
          rw [QRat.add_assoc, QRat.add_comm a (-recipSumUpTo S (N₀ + 1)), ← QRat.add_assoc]
        rw [hsub_eq]
        have hbern : 1 - (r + a) ≤ (1 - r) * (1 - a) := by
          have hexp : (1 - r) * (1 - a) = (1 - (r + a)) + r * a := by
            rw [QRat.sub_mul, QRat.one_mul, QRat.mul_sub, QRat.mul_one]
            simp only [QRat.sub_eq_add_neg, QRat.neg_add, QRat.neg_neg]
            ac_rfl
          rw [hexp]
          calc 1 - (r + a) = (1 - (r + a)) + 0 := (QRat.add_zero _).symm
            _ ≤ (1 - (r + a)) + r * a := QRat.add_le_add_left (QRat.mul_nonneg hr_nn ha_nn) _
        calc deltaN S N₀ * (1 - (r + a))
            ≤ deltaN S N₀ * ((1 - r) * (1 - a)) :=
              QRat.mul_le_mul_of_nonneg_left hbern (QRat.le_of_lt (deltaN_pos hS N₀))
          _ = (deltaN S N₀ * (1 - r)) * (1 - a) := (QRat.mul_assoc _ _ _).symm
          _ ≤ deltaN S N * (1 - a) := QRat.mul_le_mul_of_nonneg_right ih' h1a_nn

/-- Positive uniform lower bound on `deltaN S N` when `S` has bounded reciprocal sum. -/
theorem deltaN_pos_lower {S : Nat → Bool} (hS : ∀ p, S p = true → IsPrime p)
    {B : QRat} (hB : ∀ n, recipSumUpTo S n ≤ B) :
    ∃ c₀ : QRat, 0 < c₀ ∧ ∀ N, c₀ ≤ deltaN S N := by
  have hhalf : (0 : QRat) < (1 : QRat) / 2 :=
    QRat.div_pos QRat.zero_lt_one QRat.zero_lt_two
  obtain ⟨N₀, hN₀⟩ := recipSumUpTo_cauchy hB ((1 : QRat) / 2) hhalf
  refine ⟨deltaN S N₀ * ((1 : QRat) / 2), QRat.mul_pos (deltaN_pos hS N₀) hhalf, fun N => ?_⟩
  by_cases hle : N₀ ≤ N
  · have htail := hN₀ (N₀ + 1) (N + 1) (by omega) (by omega)
    have h1 : (1 : QRat) / 2 ≤ 1 - (recipSumUpTo S (N + 1) - recipSumUpTo S (N₀ + 1)) := by
      have hneg := QRat.neg_le_neg (QRat.le_of_lt htail)
      have hadd := QRat.add_le_add_left hneg 1
      have h12 : (1 : QRat) + -((1 : QRat) / 2) = (1 : QRat) / 2 := by
        have := QRat.half_add_half (1 : QRat)
        have h2 := congrArg (fun x => x + -((1 : QRat) / 2)) this
        simpa [QRat.add_assoc, QRat.add_neg_cancel, QRat.add_zero] using h2.symm
      rw [h12] at hadd; exact hadd
    exact QRat.le_trans (QRat.mul_le_mul_of_nonneg_left h1 (QRat.le_of_lt (deltaN_pos hS N₀)))
      (deltaN_lower_bound hS N₀ N hle)
  · have hanti : ∀ m n, m ≤ n → deltaN S n ≤ deltaN S m := by
      intro m n hmn
      induction n with
      | zero =>
        have hm0 : m = 0 := by omega
        rw [hm0]; exact QRat.le_refl _
      | succ n ih =>
        by_cases hm : m ≤ n
        · exact QRat.le_trans (deltaN_anti hS n) (ih hm)
        · have hmn' : m = n + 1 := by omega
          rw [hmn']; exact QRat.le_refl _
    have h1 : deltaN S N₀ ≤ deltaN S N := hanti N N₀ (by omega)
    have h2 : deltaN S N₀ * ((1 : QRat) / 2) ≤ deltaN S N₀ := by
      have hle1 : (1 : QRat) / 2 ≤ 1 := by
        rw [QRat.div_le_iff QRat.zero_lt_two, QRat.one_mul, ← QRat.ofNat_one, ← QRat.ofNat_two]
        exact QRat.ofNat_le_ofNat.mpr (by omega)
      calc deltaN S N₀ * ((1 : QRat) / 2) ≤ deltaN S N₀ * 1 :=
            QRat.mul_le_mul_of_nonneg_left hle1 (QRat.le_of_lt (deltaN_pos hS N₀))
        _ = deltaN S N₀ := QRat.mul_one _
    exact QRat.le_trans h2 h1

theorem deltaN_cauchy {S : Nat → Bool} (hS : ∀ p, S p = true → IsPrime p) :
    ∀ ε : QRat, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n →
      QRat.abs (deltaN S m - deltaN S n) < ε := by
  intro ε hε
  let g : Nat → QRat := fun n => 1 - deltaN S n
  have hg_mono : ∀ n, g n ≤ g (n + 1) := fun n =>
    QRat.add_le_add_left (QRat.neg_le_neg (deltaN_anti hS n)) 1
  have hg_bdd : ∀ n, g n ≤ 1 := fun n => by
    have hpos := QRat.le_of_lt (deltaN_pos hS n)
    calc (1 : QRat) + -(deltaN S n) ≤ 1 + 0 :=
          QRat.add_le_add_left (by simpa [QRat.neg_zero] using QRat.neg_le_neg hpos) 1
      _ = 1 := QRat.add_zero 1
  obtain ⟨N, hN⟩ := mono_bounded_cauchy g 1 hg_mono hg_bdd (ε / 2) (QRat.half_pos hε)
  refine ⟨N, fun m n hm hn => ?_⟩
  have hhalf_lt : ε / 2 < ε := by
    have h := QRat.add_lt_add_right (QRat.half_pos hε) (ε / 2)
    rwa [QRat.zero_add, QRat.half_add_half] at h
  have hcase : ∀ a b, N ≤ a → a ≤ b → QRat.abs (deltaN S a - deltaN S b) < ε := by
    intro a b ha hab
    have h1 := hN a b ha hab
    have heq : g b - g a = deltaN S a - deltaN S b := by
      simp only [g, QRat.sub_eq_add_neg, QRat.neg_add, QRat.neg_neg]
      calc (1 + -deltaN S b) + (-1 + deltaN S a)
          = (1 + -1) + (deltaN S a + -deltaN S b) := by ac_rfl
        _ = deltaN S a + -deltaN S b := by rw [QRat.add_neg_cancel, QRat.zero_add]
    rw [heq] at h1
    have hnn : 0 ≤ deltaN S a - deltaN S b := by
      have hanti : ∀ x y, x ≤ y → deltaN S y ≤ deltaN S x := by
        intro x y hxy
        induction y with
        | zero =>
          have hx : x = 0 := by omega
          rw [hx]; exact QRat.le_refl _
        | succ y ih =>
          by_cases hxy' : x ≤ y
          · exact QRat.le_trans (deltaN_anti hS y) (ih hxy')
          · have hx : x = y + 1 := by omega
            rw [hx]; exact QRat.le_refl _
      have := QRat.add_le_add_right (hanti a b hab) (-deltaN S b)
      simpa [QRat.sub_eq_add_neg, QRat.add_neg_cancel] using this
    rw [QRat.abs_of_nonneg hnn]
    exact QRat.lt_of_le_of_lt h1 hhalf_lt
  by_cases hmn : m ≤ n
  · exact hcase m n hm hmn
  · rw [QRat.abs_sub_comm]; exact hcase n m hn (by omega)

/-! ### 4. Asymptotic of `sumCoprime S y = ∑_{1 ≤ a ≤ y, CoprimeToS S a} a` -/

/-- `T_S(y) = ∑_{1 ≤ a ≤ y, CoprimeToS S a} a`. -/
def sumCoprime (S : Nat → Bool) (y : Nat) : Nat :=
  natSum (fun i => if coprimeToSBool S (i + 1) then i + 1 else 0) y

theorem sumCoprime_le_sq (S : Nat → Bool) (y : Nat) : sumCoprime S y ≤ y * y := by
  have h1 : sumCoprime S y ≤ natSum (fun i => i + 1) y :=
    natSum_mono (fun i _ => by split <;> omega)
  have h2 : ∀ z, natSum (fun i => i + 1) z = natSum (fun a => a) (z + 1) := by
    intro z; induction z with
    | zero => rfl
    | succ z ih =>
      change natSum (fun i => i + 1) z + (z + 1) = natSum (fun a => a) (z + 1) + (z + 1)
      rw [ih]
  rw [h2 y] at h1; exact Nat.le_trans h1 (natSum_id_le_sq y)

/-- Exact block formula for `sumCoprime (prefixS S N) (Q * M_N)`. -/
theorem sumCoprime_prefix_mul {S : Nat → Bool} (hS : ∀ p, S p = true → IsPrime p) (N Q : Nat) :
    sumCoprime (prefixS S N) (Q * prefixMod S N) =
    prefixMod S N * prefixPhi S N * natSum (fun q => q) Q + Q * prefixResSum S N := by
  unfold sumCoprime
  rw [natSum_mul_blocks]
  have hblock : ∀ q, natSum (fun r => if coprimeToSBool (prefixS S N) (q * prefixMod S N + r + 1)
                                      then q * prefixMod S N + r + 1 else 0) (prefixMod S N) =
                     q * (prefixMod S N * prefixPhi S N) + prefixResSum S N := by
    intro q
    have hsplit : natSum (fun r => if coprimeToSBool (prefixS S N) (q * prefixMod S N + r + 1)
                                   then q * prefixMod S N + r + 1 else 0) (prefixMod S N) =
                  natSum (fun r => (if coprimeToSBool (prefixS S N) (r + 1) then q * prefixMod S N else 0) +
                                   (if coprimeToSBool (prefixS S N) (r + 1) then r + 1 else 0)) (prefixMod S N) := by
      apply natSum_congr; intro r _
      have hadd : q * prefixMod S N + r + 1 = q * prefixMod S N + (r + 1) := by omega
      rw [hadd]
      have hcb : coprimeToSBool (prefixS S N) (q * prefixMod S N + (r + 1)) =
                 coprimeToSBool (prefixS S N) (r + 1) := by
        cases h1 : coprimeToSBool (prefixS S N) (r + 1) with
        | true =>
          exact (coprimeToSBool_eq_true _ _).mpr ((coprimeToS_prefix_add_mul hS N q r).mpr
            ((coprimeToSBool_eq_true _ _).mp h1))
        | false =>
          cases h2 : coprimeToSBool (prefixS S N) (q * prefixMod S N + (r + 1)) with
          | false => rfl
          | true =>
            have hc := (coprimeToS_prefix_add_mul hS N q r).mp ((coprimeToSBool_eq_true _ _).mp h2)
            have ht := (coprimeToSBool_eq_true _ _).mpr hc
            rw [ht] at h1; cases h1
      rw [hcb]; split <;> omega
    rw [hsplit, natSum_add]
    congr 1
    unfold prefixPhi
    have hmul : natSum (fun r => if coprimeToSBool (prefixS S N) (r + 1) then q * prefixMod S N else 0) (prefixMod S N) =
                natSum (fun r => (q * prefixMod S N) * (if coprimeToSBool (prefixS S N) (r + 1) then 1 else 0)) (prefixMod S N) := by
      apply natSum_congr; intro r _; split <;> simp
    rw [hmul, natSum_mul_left, Nat.mul_assoc]
  rw [natSum_congr (fun q _ => hblock q), natSum_add, natSum_mul_right, natSum_const]
  congr 1; ac_rfl

/-- Explicit `Nat` upper and lower bounds comparing `2 * M_N * T_{S_N}(y)` with `Φ_N * y²`. -/
theorem sumCoprime_prefix_bounds {S : Nat → Bool} (hS : ∀ p, S p = true → IsPrime p) (N y : Nat) :
    let M := prefixMod S N
    let Φ := prefixPhi S N
    2 * M * sumCoprime (prefixS S N) y ≤ Φ * (y * y) + 4 * M * M * y ∧
    Φ * (y * y) ≤ 2 * M * sumCoprime (prefixS S N) y + 3 * M * M * y + M * M * M := by
  let M := prefixMod S N
  let Φ := prefixPhi S N
  let B := prefixResSum S N
  have hM1 : 1 ≤ M := prefixMod_pos S N
  have hΦle : Φ ≤ M := prefixPhi_le_mod S N
  have hBle : B ≤ M * Φ := prefixResSum_le S N
  let Q := y / M
  let r₀ := y % M
  have hy_eq : Q * M + r₀ = y := by rw [Nat.mul_comm]; exact Nat.div_add_mod y M
  have hr₀_lt : r₀ < M := Nat.mod_lt y (by omega)
  have hQM_le : Q * M ≤ y := by omega
  have hsplit : sumCoprime (prefixS S N) y =
                sumCoprime (prefixS S N) (Q * M) +
                natSum (fun j => if coprimeToSBool (prefixS S N) (Q * M + j + 1)
                                 then Q * M + j + 1 else 0) r₀ := by
    unfold sumCoprime
    conv => lhs; rw [← hy_eq]
    rw [natSum_split]
  have hrem_le : natSum (fun j => if coprimeToSBool (prefixS S N) (Q * M + j + 1)
                                  then Q * M + j + 1 else 0) r₀ ≤ M * y := by
    calc natSum (fun j => if coprimeToSBool (prefixS S N) (Q * M + j + 1)
                          then Q * M + j + 1 else 0) r₀
        ≤ natSum (fun _ => y) r₀ := natSum_mono (fun j hj => by split <;> omega)
      _ = r₀ * y := natSum_const y r₀
      _ ≤ M * y := Nat.mul_le_mul_right y (by omega)
  have hblock := sumCoprime_prefix_mul hS N Q
  have h2sum : 2 * natSum (fun q => q) Q = Q * (Q - 1) := two_mul_natSum_id Q
  have h2block : 2 * M * sumCoprime (prefixS S N) (Q * M) =
                 M * M * Φ * (Q * (Q - 1)) + 2 * M * Q * B := by
    rw [hblock, Nat.mul_add]
    have t1 : 2 * M * (M * Φ * natSum (fun q => q) Q) = M * M * Φ * (2 * natSum (fun q => q) Q) := by ac_rfl
    have t2 : 2 * M * (Q * B) = 2 * M * Q * B := by ac_rfl
    rw [t1, t2, h2sum]
  have hQ_sub : Q * (Q - 1) + Q = Q * Q := by
    cases Q with
    | zero => rfl
    | succ q => simp only [Nat.add_sub_cancel]; rw [Nat.mul_add_one]
  have h2B_le : 2 * M * Q * B ≤ 2 * M * M * y := by
    calc 2 * M * Q * B ≤ 2 * M * Q * (M * Φ) := Nat.mul_le_mul_left _ hBle
      _ ≤ 2 * M * Q * (M * M) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left M hΦle)
      _ = 2 * M * M * (Q * M) := by ac_rfl
      _ ≤ 2 * M * M * y := Nat.mul_le_mul_left _ hQM_le
  have hMQ_le : M * M * Φ * Q ≤ M * M * y := by
    calc M * M * Φ * Q ≤ M * M * M * Q := Nat.mul_le_mul_right Q (Nat.mul_le_mul_left (M * M) hΦle)
      _ = M * M * (Q * M) := by ac_rfl
      _ ≤ M * M * y := Nat.mul_le_mul_left _ hQM_le
  have hy2 : Φ * (y * y) = M * M * Φ * (Q * Q) + 2 * M * Φ * Q * r₀ + Φ * (r₀ * r₀) := by
    conv => lhs; rw [← hy_eq]
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
    have e1 : Φ * (Q * M * (Q * M)) = M * M * Φ * (Q * Q) := by ac_rfl
    have e2 : Φ * (Q * M * r₀) + Φ * (r₀ * (Q * M)) = 2 * M * Φ * Q * r₀ := by
      have a1 : Φ * (Q * M * r₀) = M * Φ * Q * r₀ := by ac_rfl
      have a2 : Φ * (r₀ * (Q * M)) = M * Φ * Q * r₀ := by ac_rfl
      have a3 : 2 * M * Φ * Q * r₀ = (M * Φ * Q * r₀) + (M * Φ * Q * r₀) := by
        calc 2 * M * Φ * Q * r₀ = (1 + 1) * (M * Φ * Q * r₀) := by ac_rfl
          _ = M * Φ * Q * r₀ + M * Φ * Q * r₀ := by rw [Nat.add_mul, Nat.one_mul]
      rw [a1, a2, a3]
    rw [e1, Nat.add_assoc (M * M * Φ * (Q * Q)), ← Nat.add_assoc (Φ * (Q * M * r₀)), e2, ← Nat.add_assoc]
  constructor
  · -- Upper bound
    rw [hsplit, Nat.mul_add, h2block]
    have hrem2 : 2 * M * natSum (fun j => if coprimeToSBool (prefixS S N) (Q * M + j + 1)
                                          then Q * M + j + 1 else 0) r₀ ≤ 2 * M * M * y := by
      calc 2 * M * _ ≤ 2 * M * (M * y) := Nat.mul_le_mul_left _ hrem_le
        _ = 2 * M * M * y := by ac_rfl
    have hle1 : M * M * Φ * (Q * (Q - 1)) ≤ M * M * Φ * (Q * Q) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left Q (Nat.sub_le Q 1))
    have hle2 : M * M * Φ * (Q * Q) ≤ Φ * (y * y) := by rw [hy2]; omega
    have h4 : 2 * M * M * y + 2 * M * M * y = 4 * M * M * y := by
      calc 2 * M * M * y + 2 * M * M * y = (2 + 2) * (M * M * y) := by
            rw [Nat.add_mul]; congr 1 <;> ac_rfl
        _ = 4 * M * M * y := by ac_rfl
    calc M * M * Φ * (Q * (Q - 1)) + 2 * M * Q * B +
          2 * M * natSum (fun j => if coprimeToSBool (prefixS S N) (Q * M + j + 1)
                                   then Q * M + j + 1 else 0) r₀
        ≤ Φ * (y * y) + 2 * M * M * y + 2 * M * M * y :=
          Nat.add_le_add (Nat.add_le_add (Nat.le_trans hle1 hle2) h2B_le) hrem2
      _ = Φ * (y * y) + (2 * M * M * y + 2 * M * M * y) := Nat.add_assoc _ _ _
      _ = Φ * (y * y) + 4 * M * M * y := by rw [h4]
  · -- Lower bound
    rw [hsplit, Nat.mul_add, h2block, hy2]
    have h1 : M * M * Φ * (Q * Q) = M * M * Φ * (Q * (Q - 1)) + M * M * Φ * Q := by
      rw [← hQ_sub, Nat.mul_add]
    have h2 : 2 * M * Φ * Q * r₀ ≤ 2 * M * M * y := by
      calc 2 * M * Φ * Q * r₀ ≤ 2 * M * M * Q * M :=
            Nat.mul_le_mul (Nat.mul_le_mul_right Q (Nat.mul_le_mul_left (2 * M) hΦle)) (by omega)
        _ = 2 * M * M * (Q * M) := by ac_rfl
        _ ≤ 2 * M * M * y := Nat.mul_le_mul_left _ hQM_le
    have h3 : Φ * (r₀ * r₀) ≤ M * M * M := by
      calc Φ * (r₀ * r₀) ≤ M * (M * M) := Nat.mul_le_mul hΦle (Nat.mul_le_mul (by omega) (by omega))
        _ = M * M * M := by ac_rfl
    have h3m : M * M * y + 2 * M * M * y = 3 * M * M * y := by
      calc M * M * y + 2 * M * M * y = (1 + 2) * (M * M * y) := by
            rw [Nat.add_mul, Nat.one_mul]; congr 1; ac_rfl
        _ = 3 * M * M * y := by ac_rfl
    have hstep1 : M * M * Φ * (Q * Q) + 2 * M * Φ * Q * r₀ + Φ * (r₀ * r₀) ≤
                  M * M * Φ * (Q * (Q - 1)) + M * M * y + 2 * M * M * y + M * M * M := by
      rw [h1]
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hMQ_le _) h2) h3
    have hstep2 : M * M * Φ * (Q * (Q - 1)) + M * M * y + 2 * M * M * y + M * M * M =
                  M * M * Φ * (Q * (Q - 1)) + 3 * M * M * y + M * M * M := by
      rw [Nat.add_assoc (M * M * Φ * (Q * (Q - 1))), h3m]
    rw [hstep2] at hstep1
    have hstep3 : M * M * Φ * (Q * (Q - 1)) ≤
                  M * M * Φ * (Q * (Q - 1)) + 2 * M * Q * B +
                  2 * M * natSum (fun j => if coprimeToSBool (prefixS S N) (Q * M + j + 1)
                                           then Q * M + j + 1 else 0) r₀ := by omega
    exact Nat.le_trans hstep1 (Nat.add_le_add_right (Nat.add_le_add_right hstep3 _) _)

/-- `QRat` version of `sumCoprime_prefix_bounds`. -/
theorem sumCoprime_prefix_approx {S : Nat → Bool} (hS : ∀ p, S p = true → IsPrime p)
    (N y : Nat) (hy : 1 ≤ y) :
    QRat.abs (QRat.ofNat (sumCoprime (prefixS S N) y) / QRat.ofNat (y * y) - deltaN S N) ≤
    QRat.ofNat (2 * prefixMod S N) / QRat.ofNat y +
    QRat.ofNat (prefixMod S N * prefixMod S N) / QRat.ofNat (y * y) := by
  let M := prefixMod S N
  let Φ := prefixPhi S N
  let T := sumCoprime (prefixS S N) y
  have hM1 : 1 ≤ M := prefixMod_pos S N
  have h2My2_pos : (0 : QRat) < QRat.ofNat (2 * M * (y * y)) :=
    QRat.ofNat_pos (Nat.mul_pos (Nat.mul_pos (by omega) hM1) (Nat.mul_pos hy hy))
  have h2M_pos : (0 : QRat) < QRat.ofNat (2 * M) := QRat.ofNat_pos (Nat.mul_pos (by omega) hM1)
  have hy_pos : (0 : QRat) < QRat.ofNat y := QRat.ofNat_pos hy
  have hy2_pos : (0 : QRat) < QRat.ofNat (y * y) := QRat.ofNat_pos (Nat.mul_pos hy hy)
  have ⟨hup, hlo⟩ := sumCoprime_prefix_bounds hS N y
  have hnum : QRat.abs (QRat.ofNat (2 * M * T) - QRat.ofNat (Φ * (y * y))) ≤
              QRat.ofNat (4 * M * M * y + M * M * M) := by
    rw [QRat.abs_le]
    constructor
    · -- `-(4 M² y + M³) ≤ 2 M T - Φ y²`, i.e. `Φ y² ≤ 2 M T + 4 M² y + M³`
      have h34 : 3 * M * M * y ≤ 4 * M * M * y := by
        have : 3 * (M * M * y) ≤ 4 * (M * M * y) := Nat.mul_le_mul_right _ (by omega)
        have e1 : 3 * M * M * y = 3 * (M * M * y) := by ac_rfl
        have e2 : 4 * M * M * y = 4 * (M * M * y) := by ac_rfl
        omega
      have hlo' : Φ * (y * y) ≤ 2 * M * T + (4 * M * M * y + M * M * M) := by
        calc Φ * (y * y) ≤ 2 * M * T + 3 * M * M * y + M * M * M := hlo
          _ ≤ 2 * M * T + 4 * M * M * y + M * M * M := Nat.add_le_add_right (Nat.add_le_add_left h34 _) _
          _ = 2 * M * T + (4 * M * M * y + M * M * M) := Nat.add_assoc _ _ _
      have hq : QRat.ofNat (Φ * (y * y)) ≤ QRat.ofNat (2 * M * T) + QRat.ofNat (4 * M * M * y + M * M * M) := by
        rw [← QRat.ofNat_add]; exact QRat.ofNat_le_ofNat.mpr hlo'
      have h1 := QRat.add_le_add_right hq (-QRat.ofNat (Φ * (y * y)) + -QRat.ofNat (4 * M * M * y + M * M * M))
      have lhs_eq : QRat.ofNat (Φ * (y * y)) + (-QRat.ofNat (Φ * (y * y)) + -QRat.ofNat (4 * M * M * y + M * M * M)) =
                    -QRat.ofNat (4 * M * M * y + M * M * M) := by
        rw [← QRat.add_assoc, QRat.add_neg_cancel, QRat.zero_add]
      have rhs_eq : (QRat.ofNat (2 * M * T) + QRat.ofNat (4 * M * M * y + M * M * M)) +
                    (-QRat.ofNat (Φ * (y * y)) + -QRat.ofNat (4 * M * M * y + M * M * M)) =
                    QRat.ofNat (2 * M * T) - QRat.ofNat (Φ * (y * y)) := by
        rw [QRat.sub_eq_add_neg]
        calc (QRat.ofNat (2 * M * T) + QRat.ofNat (4 * M * M * y + M * M * M)) +
               (-QRat.ofNat (Φ * (y * y)) + -QRat.ofNat (4 * M * M * y + M * M * M))
            = (QRat.ofNat (2 * M * T) + -QRat.ofNat (Φ * (y * y))) +
              (QRat.ofNat (4 * M * M * y + M * M * M) + -QRat.ofNat (4 * M * M * y + M * M * M)) := by ac_rfl
          _ = QRat.ofNat (2 * M * T) + -QRat.ofNat (Φ * (y * y)) := by rw [QRat.add_neg_cancel, QRat.add_zero]
      rwa [lhs_eq, rhs_eq] at h1
    · have hup' : 2 * M * T ≤ Φ * (y * y) + (4 * M * M * y + M * M * M) :=
        Nat.le_trans hup (Nat.add_le_add_left (Nat.le_add_right _ _) _)
      have hq : QRat.ofNat (2 * M * T) ≤ QRat.ofNat (Φ * (y * y)) + QRat.ofNat (4 * M * M * y + M * M * M) := by
        rw [← QRat.ofNat_add]; exact QRat.ofNat_le_ofNat.mpr hup'
      have h1 := QRat.add_le_add_right hq (-QRat.ofNat (Φ * (y * y)))
      have rhs_eq : (QRat.ofNat (Φ * (y * y)) + QRat.ofNat (4 * M * M * y + M * M * M)) +
                    -QRat.ofNat (Φ * (y * y)) = QRat.ofNat (4 * M * M * y + M * M * M) := by
        rw [QRat.add_comm (QRat.ofNat (Φ * (y * y))), QRat.add_assoc, QRat.add_neg_cancel, QRat.add_zero]
      rwa [rhs_eq] at h1
  -- Divide by `2 * M * y²`
  have hdiv_eq : QRat.ofNat T / QRat.ofNat (y * y) - deltaN S N =
                 (QRat.ofNat (2 * M * T) - QRat.ofNat (Φ * (y * y))) / QRat.ofNat (2 * M * (y * y)) := by
    unfold deltaN
    have hne := QRat.ne_zero_of_pos h2My2_pos
    apply QRat.mul_right_cancel hne
    rw [QRat.div_eq_mul_inv (QRat.ofNat (2 * M * T) - _), QRat.mul_assoc, QRat.inv_mul_cancel hne, QRat.mul_one]
    rw [QRat.sub_mul, QRat.ofNat_mul (2 * M) (y * y), QRat.ofNat_mul (2 * M) T, QRat.ofNat_mul Φ (y * y)]
    have hne1 := QRat.ne_zero_of_pos hy2_pos
    have hne2 := QRat.ne_zero_of_pos h2M_pos
    congr 1
    · rw [QRat.div_eq_mul_inv]
      calc QRat.ofNat T * QRat.inv (QRat.ofNat (y * y)) * (QRat.ofNat (2 * M) * QRat.ofNat (y * y))
          = QRat.ofNat (2 * M) * QRat.ofNat T * (QRat.inv (QRat.ofNat (y * y)) * QRat.ofNat (y * y)) := by ac_rfl
        _ = QRat.ofNat (2 * M) * QRat.ofNat T := by rw [QRat.inv_mul_cancel hne1, QRat.mul_one]
    · rw [QRat.div_eq_mul_inv]
      calc QRat.ofNat Φ * QRat.inv (QRat.ofNat (2 * M)) * (QRat.ofNat (2 * M) * QRat.ofNat (y * y))
          = QRat.ofNat Φ * QRat.ofNat (y * y) * (QRat.inv (QRat.ofNat (2 * M)) * QRat.ofNat (2 * M)) := by ac_rfl
        _ = QRat.ofNat Φ * QRat.ofNat (y * y) := by rw [QRat.inv_mul_cancel hne2, QRat.mul_one]
  have habs_div_le : ∀ a b c : QRat, 0 < b → QRat.abs a ≤ c → QRat.abs (a / b) ≤ c / b := by
    intro a b c hb hle
    have ⟨hlo', hhi'⟩ := QRat.abs_le.mp hle
    rw [QRat.abs_le]
    refine ⟨?_, QRat.div_le_div_of_nonneg_right hhi' hb⟩
    have hneg : -(c / b) = (-c) / b := by
      rw [QRat.div_eq_mul_inv, QRat.div_eq_mul_inv, QRat.neg_mul]
    rw [hneg]
    exact QRat.div_le_div_of_nonneg_right hlo' hb
  rw [hdiv_eq]
  have h1 := habs_div_le _ _ _ h2My2_pos hnum
  have h2 : QRat.ofNat (4 * M * M * y + M * M * M) / QRat.ofNat (2 * M * (y * y)) ≤
            QRat.ofNat (2 * M) / QRat.ofNat y + QRat.ofNat (M * M) / QRat.ofNat (y * y) := by
    rw [QRat.div_le_iff h2My2_pos, QRat.add_mul]
    have hne_y := QRat.ne_zero_of_pos hy_pos
    have hne_y2 := QRat.ne_zero_of_pos hy2_pos
    have t1 : (QRat.ofNat (2 * M) / QRat.ofNat y) * QRat.ofNat (2 * M * (y * y)) =
              QRat.ofNat (4 * M * M * y) := by
      rw [QRat.div_eq_mul_inv, QRat.ofNat_mul (2 * M) (y * y), QRat.ofNat_mul y y]
      have e : QRat.ofNat (2 * M) * QRat.inv (QRat.ofNat y) * (QRat.ofNat (2 * M) * (QRat.ofNat y * QRat.ofNat y)) =
               (QRat.ofNat (2 * M) * QRat.ofNat (2 * M) * QRat.ofNat y) * (QRat.inv (QRat.ofNat y) * QRat.ofNat y) := by
        ac_rfl
      rw [e, QRat.inv_mul_cancel hne_y, QRat.mul_one, ← QRat.ofNat_mul, ← QRat.ofNat_mul]
      congr 1; ac_rfl
    have t2 : (QRat.ofNat (M * M) / QRat.ofNat (y * y)) * QRat.ofNat (2 * M * (y * y)) =
              QRat.ofNat (2 * M * M * M) := by
      rw [QRat.div_eq_mul_inv, QRat.ofNat_mul (2 * M) (y * y)]
      have e : QRat.ofNat (M * M) * QRat.inv (QRat.ofNat (y * y)) * (QRat.ofNat (2 * M) * QRat.ofNat (y * y)) =
               (QRat.ofNat (M * M) * QRat.ofNat (2 * M)) * (QRat.inv (QRat.ofNat (y * y)) * QRat.ofNat (y * y)) := by
        ac_rfl
      rw [e, QRat.inv_mul_cancel hne_y2, QRat.mul_one, ← QRat.ofNat_mul]
      congr 1; ac_rfl
    rw [t1, t2, ← QRat.ofNat_add]
    have hM3 : M * M * M ≤ 2 * M * M * M := by
      have : 1 * (M * M * M) ≤ 2 * (M * M * M) := Nat.mul_le_mul_right _ (by omega)
      have e1 : 2 * M * M * M = 2 * (M * M * M) := by ac_rfl
      rw [Nat.one_mul] at this; omega
    exact QRat.ofNat_le_ofNat.mpr (Nat.add_le_add_left hM3 _)
  exact QRat.le_trans h1 h2

/-- Tail bound: `sumCoprime S y ≤ sumCoprime (prefixS S N) y` and the difference is bounded
    by `y² * (recipSumUpTo S (y + 1) - recipSumUpTo S (N + 1))` for `N ≤ y` (and `= 0` for `y ≤ N`). -/
theorem sumCoprime_le_prefix (S : Nat → Bool) (N y : Nat) :
    sumCoprime S y ≤ sumCoprime (prefixS S N) y := by
  unfold sumCoprime
  apply natSum_mono; intro i _
  cases h : coprimeToSBool S (i + 1) with
  | false => simp
  | true =>
    have hc := coprimeToS_prefix_of_coprimeToS (N := N) ((coprimeToSBool_eq_true _ _).mp h)
    have hcb : coprimeToSBool (prefixS S N) (i + 1) = true := (coprimeToSBool_eq_true _ _).mpr hc
    simp [hcb]

theorem sumCoprime_tail_bound {S : Nat → Bool} (hS : ∀ p, S p = true → IsPrime p)
    (N y : Nat) :
    QRat.ofNat (sumCoprime (prefixS S N) y) - QRat.ofNat (sumCoprime S y) ≤
    QRat.ofNat (y * y) * (recipSumUpTo S (max (N + 1) (y + 1)) - recipSumUpTo S (N + 1)) := by
  -- Every `1 ≤ a ≤ y` with `CoprimeToS (prefixS S N) a` and `¬ CoprimeToS S a` is divisible
  -- by some `p` with `N < p ≤ y` and `S p = true`.
  let K := max (N + 1) (y + 1)
  have hN_le_K : N + 1 ≤ K := Nat.le_max_left _ _
  have hy_le_K : y + 1 ≤ K := Nat.le_max_right _ _
  -- Step 1: pointwise union bound over `a ∈ {1, ..., y}`:
  -- `(if prefixS a ∧ ¬ S a then a else 0) ≤ ∑_{N < p < K, S p} (if p ∣ a then a else 0)`.
  have hpt : ∀ a : Nat, 1 ≤ a → a ≤ y →
      (if coprimeToSBool (prefixS S N) a && !coprimeToSBool S a then a else 0) ≤
      natSum (fun j => let p := N + 1 + j; if S p && decide (p ∣ a) then a else 0) (K - (N + 1)) := by
    intro a ha1 hay
    cases h1 : coprimeToSBool (prefixS S N) a with
    | false => simp
    | true =>
      cases h2 : coprimeToSBool S a with
      | true => simp
      | false =>
        simp only [Bool.not_false, Bool.and_self, ↓reduceIte]
        have hnotS : ¬ CoprimeToS S a := fun hc => by
          have := (coprimeToSBool_eq_true S a).mpr hc; rw [this] at h2; cases h2
        have hpre : CoprimeToS (prefixS S N) a := (coprimeToSBool_eq_true _ _).mp h1
        have hex : ∃ p, IsPrime p ∧ S p = true ∧ p ∣ a := Classical.byContradiction fun hall =>
          hnotS ⟨ha1, fun p hpr hd => by
            cases hSp : S p with
            | false => rfl
            | true => exact absurd ⟨p, hpr, hSp, hd⟩ hall⟩
        obtain ⟨p, _, hSp, hpa⟩ := hex
        have hp_le_a : p ≤ a := Nat.le_of_dvd (by omega) hpa
        have hp_gt_N : N < p := Classical.byContradiction fun hle => by
          have hpre_p : prefixS S N p = true := by
            simp only [prefixS, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨by omega, hSp⟩
          have hf := hpre.2 p (hS p hSp) hpa
          rw [hpre_p] at hf; cases hf
        have hj_lt : p - (N + 1) < K - (N + 1) := by omega
        -- A single term in `natSum` is ≤ the whole sum!
        have hterm_le : ∀ (f : Nat → Nat) (n j : Nat), j < n → f j ≤ natSum f n := by
          intro f n
          induction n with
          | zero => intro j hj; omega
          | succ n ih =>
            intro j hj; simp only [natSum]
            by_cases hEq : j = n
            · subst hEq; omega
            · have := ih j (by omega); omega
        have hsingle := hterm_le (fun j => let p := N + 1 + j; if S p && decide (p ∣ a) then a else 0)
          (K - (N + 1)) (p - (N + 1)) hj_lt
        have hp_eq : N + 1 + (p - (N + 1)) = p := by omega
        simp only [hp_eq, hSp, hpa, decide_true, Bool.and_self, ↓reduceIte] at hsingle
        exact hsingle
  -- Step 2: sum over `a = 1, ..., y` and swap the sums!
  have hdiff_eq : sumCoprime (prefixS S N) y =
                  sumCoprime S y +
                  natSum (fun i => if coprimeToSBool (prefixS S N) (i + 1) && !coprimeToSBool S (i + 1)
                                   then i + 1 else 0) y := by
    unfold sumCoprime
    rw [← natSum_add]
    apply natSum_congr; intro i _
    cases h2 : coprimeToSBool S (i + 1) with
    | true =>
      have hc := coprimeToS_prefix_of_coprimeToS (N := N) ((coprimeToSBool_eq_true _ _).mp h2)
      have h1 : coprimeToSBool (prefixS S N) (i + 1) = true := (coprimeToSBool_eq_true _ _).mpr hc
      simp [h1]
    | false =>
      cases h1 : coprimeToSBool (prefixS S N) (i + 1) <;> simp
  have hsum_le : natSum (fun i => if coprimeToSBool (prefixS S N) (i + 1) && !coprimeToSBool S (i + 1)
                                  then i + 1 else 0) y ≤
                 natSum (fun j => let p := N + 1 + j;
                   if S p then natSum (fun i => if p ∣ (i + 1) then i + 1 else 0) y else 0) (K - (N + 1)) := by
    calc natSum (fun i => if coprimeToSBool (prefixS S N) (i + 1) && !coprimeToSBool S (i + 1)
                          then i + 1 else 0) y
        ≤ natSum (fun i => natSum (fun j => let p := N + 1 + j;
            if S p && decide (p ∣ (i + 1)) then i + 1 else 0) (K - (N + 1))) y :=
          natSum_mono (fun i hi => hpt (i + 1) (by omega) (by omega))
      _ = natSum (fun j => natSum (fun i => let p := N + 1 + j;
            if S p && decide (p ∣ (i + 1)) then i + 1 else 0) y) (K - (N + 1)) :=
          natSum_swap _ (K - (N + 1)) y
      _ = _ := by
          apply natSum_congr; intro j _
          dsimp only
          cases hSp : S (N + 1 + j) with
          | false =>
            simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            rw [natSum_const, Nat.mul_zero]
          | true =>
            simp only [Bool.true_and, ↓reduceIte]
            apply natSum_congr; intro i _
            by_cases hd : (N + 1 + j) ∣ (i + 1) <;> simp [hd]
  -- Step 3: convert to `QRat` and bound each `p`-term by `y² / p`!
  have hdiff_q : QRat.ofNat (sumCoprime (prefixS S N) y) - QRat.ofNat (sumCoprime S y) =
                 QRat.ofNat (natSum (fun i => if coprimeToSBool (prefixS S N) (i + 1) && !coprimeToSBool S (i + 1)
                                              then i + 1 else 0) y) := by
    rw [hdiff_eq, QRat.ofNat_add, QRat.add_comm, QRat.add_sub_cancel]
  rw [hdiff_q]
  have hrec_split : recipSumUpTo S K - recipSumUpTo S (N + 1) =
                    qSum (fun j => let p := N + 1 + j; if S p then (1 : QRat) / QRat.ofNat p else 0) (K - (N + 1)) := by
    have hK_eq : K = (N + 1) + (K - (N + 1)) := by omega
    have hrec_q : ∀ m, recipSumUpTo S m =
        qSum (fun n => if S n && decide (1 ≤ n) then (1 : QRat) / QRat.ofNat n else 0) m := by
      intro m; induction m with
      | zero => rfl
      | succ m ih => unfold recipSumUpTo qSum; rw [ih]
    rw [hrec_q K, hrec_q (N + 1)]
    conv => lhs; arg 1; rw [hK_eq]
    rw [qSum_split, QRat.add_comm, QRat.add_sub_cancel]
    apply qSum_congr; intro j _
    have hp1 : 1 ≤ N + 1 + j := by omega
    simp [hp1]
  rw [hrec_split, ← qSum_mul_left]
  calc QRat.ofNat (natSum (fun i => if coprimeToSBool (prefixS S N) (i + 1) && !coprimeToSBool S (i + 1)
                                    then i + 1 else 0) y)
      ≤ QRat.ofNat (natSum (fun j => let p := N + 1 + j;
          if S p then natSum (fun i => if p ∣ (i + 1) then i + 1 else 0) y else 0) (K - (N + 1))) :=
        QRat.ofNat_le_ofNat.mpr hsum_le
    _ = qSum (fun j => QRat.ofNat (let p := N + 1 + j;
          if S p then natSum (fun i => if p ∣ (i + 1) then i + 1 else 0) y else 0)) (K - (N + 1)) :=
        (qSum_ofNat _ _).symm
    _ ≤ qSum (fun j => QRat.ofNat (y * y) * (let p := N + 1 + j; if S p then (1 : QRat) / QRat.ofNat p else 0)) (K - (N + 1)) := by
        apply qSum_mono_fun_lt; intro j _
        dsimp only
        let p := N + 1 + j
        cases hSp : S p with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, QRat.mul_zero]
          exact QRat.le_refl 0
        | true =>
          simp only [↓reduceIte]
          have hp1 : 1 ≤ p := by omega
          have hp_pos : (0 : QRat) < QRat.ofNat p := QRat.ofNat_pos hp1
          have hmul_eq : QRat.ofNat (y * y) * ((1 : QRat) / QRat.ofNat p) = QRat.ofNat (y * y) / QRat.ofNat p := by
            rw [QRat.div_eq_mul_inv, QRat.div_eq_mul_inv, QRat.one_mul]
          rw [hmul_eq, QRat.le_div_iff hp_pos, ← QRat.ofNat_mul, Nat.mul_comm]
          have hshift : ∀ z, natSum (fun i => if p ∣ (i + 1) then i + 1 else 0) z =
                             natSum (fun a => if p ∣ a then a else 0) (z + 1) := by
            intro z; induction z with
            | zero => simp [natSum]
            | succ z ih =>
              change natSum (fun i => if p ∣ (i + 1) then i + 1 else 0) z + (if p ∣ (z + 1) then z + 1 else 0) =
                     natSum (fun a => if p ∣ a then a else 0) (z + 1) + (if p ∣ (z + 1) then z + 1 else 0)
              rw [ih]
          rw [hshift y]
          exact QRat.ofNat_le_ofNat.mpr (sum_multiples_mul_le y p hp1)

/-- Main asymptotic for `sumCoprime S y / y²`: approaches `deltaN S N` as `N, y → ∞`. -/
theorem sumCoprime_asymptotic {S : Nat → Bool} (hS : ∀ p, S p = true → IsPrime p)
    {B : QRat} (hB : ∀ n, recipSumUpTo S n ≤ B) :
    ∀ ε : QRat, 0 < ε → ∃ N₀ : Nat, ∀ N : Nat, N₀ ≤ N →
      ∃ Y₀ : Nat, 1 ≤ Y₀ ∧ ∀ y : Nat, Y₀ ≤ y →
        QRat.abs (QRat.ofNat (sumCoprime S y) / QRat.ofNat (y * y) - deltaN S N) < ε := by
  intro ε hε
  have hε2 : 0 < ε / 2 := QRat.half_pos hε
  obtain ⟨N₀, hN₀⟩ := recipSumUpTo_cauchy hB (ε / 2) hε2
  refine ⟨N₀, fun N hN => ?_⟩
  let M := prefixMod S N
  have hM1 : 1 ≤ M := prefixMod_pos S N
  -- Choose `Y₀ ≥ 1` so that `2 M / Y₀ + M² / Y₀² < ε / 2`, e.g. `(2 M + M²) / Y₀ < ε / 2`.
  have hC_pos : (0 : QRat) < QRat.ofNat (2 * M + M * M) :=
    QRat.ofNat_pos (by have := Nat.mul_le_mul hM1 hM1; omega)
  obtain ⟨Y₀, hY₀1, hY₀⟩ := QRat.archimedean ((ε / 2) / QRat.ofNat (2 * M + M * M)) (QRat.div_pos hε2 hC_pos)
  refine ⟨Y₀, hY₀1, fun y hy => ?_⟩
  have hy1 : 1 ≤ y := Nat.le_trans hY₀1 hy
  have hy_pos : (0 : QRat) < QRat.ofNat y := QRat.ofNat_pos hy1
  have hy2_pos : (0 : QRat) < QRat.ofNat (y * y) := QRat.ofNat_pos (Nat.mul_le_mul hy1 hy1)
  have htri := QRat.abs_sub_le
    (QRat.ofNat (sumCoprime S y) / QRat.ofNat (y * y))
    (QRat.ofNat (sumCoprime (prefixS S N) y) / QRat.ofNat (y * y))
    (deltaN S N)
  -- First piece: `|T_S(y)/y² - T_{S_N}(y)/y²| < ε / 2`
  have hpart1 : QRat.abs (QRat.ofNat (sumCoprime S y) / QRat.ofNat (y * y) -
                          QRat.ofNat (sumCoprime (prefixS S N) y) / QRat.ofNat (y * y)) < ε / 2 := by
    rw [QRat.abs_sub_comm]
    have hnn : 0 ≤ QRat.ofNat (sumCoprime (prefixS S N) y) / QRat.ofNat (y * y) -
                   QRat.ofNat (sumCoprime S y) / QRat.ofNat (y * y) := by
      have hle := QRat.div_le_div_of_nonneg_right
        (QRat.ofNat_le_ofNat.mpr (sumCoprime_le_prefix S N y)) hy2_pos
      have := QRat.add_le_add_right hle (-(QRat.ofNat (sumCoprime S y) / QRat.ofNat (y * y)))
      simpa [QRat.sub_eq_add_neg, QRat.add_neg_cancel] using this
    rw [QRat.abs_of_nonneg hnn]
    have hdiv_sub : QRat.ofNat (sumCoprime (prefixS S N) y) / QRat.ofNat (y * y) -
                    QRat.ofNat (sumCoprime S y) / QRat.ofNat (y * y) =
                    (QRat.ofNat (sumCoprime (prefixS S N) y) - QRat.ofNat (sumCoprime S y)) / QRat.ofNat (y * y) := by
      rw [QRat.div_eq_mul_inv, QRat.div_eq_mul_inv, QRat.div_eq_mul_inv, QRat.sub_mul]
    rw [hdiv_sub]
    have htail := sumCoprime_tail_bound hS N y
    have hle1 := QRat.div_le_div_of_nonneg_right htail hy2_pos
    have hcancel : QRat.ofNat (y * y) * (recipSumUpTo S (max (N + 1) (y + 1)) - recipSumUpTo S (N + 1)) /
                   QRat.ofNat (y * y) =
                   recipSumUpTo S (max (N + 1) (y + 1)) - recipSumUpTo S (N + 1) := by
      rw [QRat.div_eq_mul_inv, QRat.mul_comm (QRat.ofNat (y * y)), QRat.mul_assoc,
          QRat.mul_inv_cancel (QRat.ne_zero_of_pos hy2_pos), QRat.mul_one]
    rw [hcancel] at hle1
    have hlt := hN₀ (N + 1) (max (N + 1) (y + 1)) (by omega) (Nat.le_max_left _ _)
    exact QRat.lt_of_le_of_lt hle1 hlt
  -- Second piece: `|T_{S_N}(y)/y² - δ_N| < ε / 2`
  have hpart2 : QRat.abs (QRat.ofNat (sumCoprime (prefixS S N) y) / QRat.ofNat (y * y) - deltaN S N) < ε / 2 := by
    have happrox := sumCoprime_prefix_approx hS N y hy1
    have hle_y : QRat.ofNat (2 * M) / QRat.ofNat y + QRat.ofNat (M * M) / QRat.ofNat (y * y) ≤
                 QRat.ofNat (2 * M + M * M) / QRat.ofNat y := by
      have h1 : QRat.ofNat (M * M) / QRat.ofNat (y * y) ≤ QRat.ofNat (M * M) / QRat.ofNat y := by
        rw [QRat.div_eq_mul_inv, QRat.div_eq_mul_inv]
        apply QRat.mul_le_mul_of_nonneg_left _ (QRat.ofNat_le_ofNat.mpr (Nat.zero_le _))
        have hinv := one_div_le_one_div hy_pos (QRat.ofNat_le_ofNat.mpr (Nat.le_mul_of_pos_right y hy1))
        simpa [QRat.div_eq_mul_inv, QRat.one_mul] using hinv
      have hsum : QRat.ofNat (2 * M) / QRat.ofNat y + QRat.ofNat (M * M) / QRat.ofNat y =
                  QRat.ofNat (2 * M + M * M) / QRat.ofNat y := by
        rw [QRat.div_eq_mul_inv, QRat.div_eq_mul_inv, QRat.div_eq_mul_inv, ← QRat.add_mul, QRat.ofNat_add]
      rw [← hsum]; exact QRat.add_le_add_left h1 _
    have hle_Y0 : QRat.ofNat (2 * M + M * M) / QRat.ofNat y ≤ QRat.ofNat (2 * M + M * M) / QRat.ofNat Y₀ := by
      rw [QRat.div_eq_mul_inv, QRat.div_eq_mul_inv]
      apply QRat.mul_le_mul_of_nonneg_left _ (QRat.le_of_lt hC_pos)
      have hinv := one_div_le_one_div (QRat.ofNat_pos hY₀1) (QRat.ofNat_le_ofNat.mpr hy)
      simpa [QRat.div_eq_mul_inv, QRat.one_mul] using hinv
    have hlt_eps : QRat.ofNat (2 * M + M * M) / QRat.ofNat Y₀ < ε / 2 := by
      have hmul := QRat.mul_lt_mul_of_pos_left hY₀ hC_pos
      have h1 : QRat.ofNat (2 * M + M * M) * ((1 : QRat) / QRat.ofNat Y₀) =
                QRat.ofNat (2 * M + M * M) / QRat.ofNat Y₀ := by
        rw [QRat.div_eq_mul_inv, QRat.div_eq_mul_inv, QRat.one_mul]
      have h2 : QRat.ofNat (2 * M + M * M) * ((ε / 2) / QRat.ofNat (2 * M + M * M)) = ε / 2 := by
        rw [QRat.div_eq_mul_inv, QRat.mul_comm (ε / 2), ← QRat.mul_assoc,
            QRat.mul_inv_cancel (QRat.ne_zero_of_pos hC_pos), QRat.one_mul]
      rwa [h1, h2] at hmul
    exact QRat.lt_of_le_of_lt (QRat.le_trans happrox (QRat.le_trans hle_y hle_Y0)) hlt_eps
  have hsum := QRat.add_lt_add hpart1 hpart2
  rw [QRat.half_add_half] at hsum
  exact QRat.lt_of_le_of_lt htri hsum

/-! ### 5. Hyperbola identity and asymptotic of `as2Count S k / k²` -/

theorem coprimeToS_mul_iff {S : Nat → Bool} {a b : Nat} :
    CoprimeToS S (a * b) ↔ CoprimeToS S a ∧ CoprimeToS S b := by
  constructor
  · intro ⟨h1, h2⟩
    have ha1 : 1 ≤ a := by cases a with | zero => simp at h1 | succ _ => exact Nat.zero_lt_succ _
    have hb1 : 1 ≤ b := by cases b with | zero => simp at h1 | succ _ => exact Nat.zero_lt_succ _
    exact ⟨coprimeToS_of_dvd ⟨h1, h2⟩ ha1 (Nat.dvd_mul_right a b),
           coprimeToS_of_dvd ⟨h1, h2⟩ hb1 (Nat.dvd_mul_left b a)⟩
  · intro ⟨ha, hb⟩
    refine ⟨Nat.mul_le_mul ha.1 hb.1, fun p hp hdvd => ?_⟩
    cases isPrime_dvd_mul hp hdvd with
    | inl h1 => exact ha.2 p hp h1
    | inr h2 => exact hb.2 p hp h2

/-- Hyperbola identity: `as2Count S k = ∑_{1 ≤ b ≤ k, CoprimeToS S b} sumCoprime S (k / b)`. -/
theorem as2Count_eq_sum_T {S : Nat → Bool} (_hS : ∀ p, S p = true → IsPrime p) (k : Nat) :
    as2Count S k =
    natSum (fun j => if coprimeToSBool S (j + 1) then sumCoprime S (k / (j + 1)) else 0) k := by
  -- Express both sides as `∑_{a=1}^k ∑_{b=1}^k (if a * b ≤ k ∧ CoprimeToS S a ∧ CoprimeToS S b then a else 0)`.
  let F : Nat → Nat → Nat := fun i j =>
    if (i + 1) * (j + 1) ≤ k ∧ CoprimeToS S (i + 1) ∧ CoprimeToS S (j + 1) then i + 1 else 0
  -- First, `RHS = ∑_{j < k} ∑_{i < k} F i j`.
  have hRHS : natSum (fun j => if coprimeToSBool S (j + 1) then sumCoprime S (k / (j + 1)) else 0) k =
              natSum (fun j => natSum (fun i => F i j) k) k := by
    apply natSum_congr; intro j hj
    cases hcb : coprimeToSBool S (j + 1) with
    | false =>
      have hnc : ¬ CoprimeToS S (j + 1) := fun hc => by
        have := (coprimeToSBool_eq_true S (j + 1)).mpr hc; rw [this] at hcb; cases hcb
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hz : natSum (fun i => F i j) k = natSum (fun _ => 0) k :=
        natSum_congr (fun i _ => by dsimp only [F]; simp [hnc])
      rw [hz, natSum_const, Nat.mul_zero]
    | true =>
      have hc : CoprimeToS S (j + 1) := (coprimeToSBool_eq_true S (j + 1)).mp hcb
      simp only [↓reduceIte]
      have hdiv_le : k / (j + 1) ≤ k := Nat.div_le_self k (j + 1)
      have hk_split : k = k / (j + 1) + (k - k / (j + 1)) := by omega
      conv => rhs; rw [hk_split]
      rw [natSum_split]
      have hhead : natSum (fun i => F i j) (k / (j + 1)) = sumCoprime S (k / (j + 1)) := by
        unfold sumCoprime; apply natSum_congr; intro i hi
        have hmul_le : (i + 1) * (j + 1) ≤ k := by
          have : i + 1 ≤ k / (j + 1) := by omega
          calc (i + 1) * (j + 1) ≤ (k / (j + 1)) * (j + 1) := Nat.mul_le_mul_right _ this
            _ ≤ k := by rw [Nat.mul_comm]; exact Nat.mul_div_le k (j + 1)
        dsimp only [F]
        cases hca : coprimeToSBool S (i + 1) with
        | true =>
          have ha := (coprimeToSBool_eq_true S (i + 1)).mp hca
          simp [hmul_le, ha, hc]
        | false =>
          have hna : ¬ CoprimeToS S (i + 1) := fun h => by
            have := (coprimeToSBool_eq_true S (i + 1)).mpr h; rw [this] at hca; cases hca
          simp [hna]
      have htail : natSum (fun i => F (k / (j + 1) + i) j) (k - k / (j + 1)) = 0 := by
        have hz : natSum (fun i => F (k / (j + 1) + i) j) (k - k / (j + 1)) =
                  natSum (fun _ => 0) (k - k / (j + 1)) := by
          apply natSum_congr; intro i _
          have hgt : k < (k / (j + 1) + i + 1) * (j + 1) := by
            have h1 : k < (k / (j + 1) + 1) * (j + 1) := by
              rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (k / (j + 1))]
              have hda := Nat.div_add_mod k (j + 1)
              have hml : k % (j + 1) < j + 1 := Nat.mod_lt k (Nat.zero_lt_succ j)
              omega
            have h2 : k / (j + 1) + 1 ≤ k / (j + 1) + i + 1 := by omega
            exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ h2)
          dsimp only [F]; simp [Nat.not_le.mpr hgt]
        rw [hz, natSum_const, Nat.mul_zero]
      rw [hhead, htail]; exact (Nat.add_zero _).symm
  -- Second, for fixed `a = i + 1`, `∑_{j < k} F i j = ∑_{d < k} (if a ∣ d+1 ∧ CoprimeToS S (d+1) then a else 0)`.
  have hLHS_inner : ∀ (m : Nat) (i : Nat),
      natSum (fun j => if (i + 1) * (j + 1) ≤ m ∧ CoprimeToS S (i + 1) ∧ CoprimeToS S (j + 1) then i + 1 else 0) m =
      natSum (fun d => if (i + 1) ∣ (d + 1) ∧ CoprimeToS S (d + 1) then i + 1 else 0) m := by
    intro m i
    induction m with
    | zero => rfl
    | succ m ih =>
      -- Step `m → m + 1`: on the left, the `j < m` terms where `(i+1)*(j+1) = m+1` flip from 0 to `i+1`,
      -- plus the new term `j = m` (which has `(i+1)*(m+1) ≤ m+1` iff `i = 0`).
      -- Let's evaluate `natSum (fun j => if (i+1)*(j+1) ≤ m+1 ∧ ... ) (m+1) - natSum (... ≤ m ...) m`!
      have hdiff_left :
          natSum (fun j => if (i + 1) * (j + 1) ≤ m + 1 ∧ CoprimeToS S (i + 1) ∧ CoprimeToS S (j + 1) then i + 1 else 0) (m + 1) =
          natSum (fun j => if (i + 1) * (j + 1) ≤ m ∧ CoprimeToS S (i + 1) ∧ CoprimeToS S (j + 1) then i + 1 else 0) m +
          natSum (fun j => if (i + 1) * (j + 1) = m + 1 ∧ CoprimeToS S (i + 1) ∧ CoprimeToS S (j + 1) then i + 1 else 0) (m + 1) := by
        -- First extend `m` to `m + 1` in the `≤ m` sum (the `j = m` term is 0 since `(i+1)*(m+1) > m`).
        have hzero_last : (if (i + 1) * (m + 1) ≤ m ∧ CoprimeToS S (i + 1) ∧ CoprimeToS S (m + 1) then i + 1 else 0) = 0 := by
          have hgt : m < (i + 1) * (m + 1) := by
            calc m < m + 1 := Nat.lt_succ_self m
              _ = 1 * (m + 1) := (Nat.one_mul _).symm
              _ ≤ (i + 1) * (m + 1) := Nat.mul_le_mul_right _ (by omega)
          simp [Nat.not_le.mpr hgt]
        have hext : natSum (fun j => if (i + 1) * (j + 1) ≤ m ∧ CoprimeToS S (i + 1) ∧ CoprimeToS S (j + 1) then i + 1 else 0) m =
                    natSum (fun j => if (i + 1) * (j + 1) ≤ m ∧ CoprimeToS S (i + 1) ∧ CoprimeToS S (j + 1) then i + 1 else 0) (m + 1) := by
          have hstep : natSum (fun j => if (i + 1) * (j + 1) ≤ m ∧ CoprimeToS S (i + 1) ∧ CoprimeToS S (j + 1) then i + 1 else 0) (m + 1) =
                       natSum (fun j => if (i + 1) * (j + 1) ≤ m ∧ CoprimeToS S (i + 1) ∧ CoprimeToS S (j + 1) then i + 1 else 0) m +
                       (if (i + 1) * (m + 1) ≤ m ∧ CoprimeToS S (i + 1) ∧ CoprimeToS S (m + 1) then i + 1 else 0) := rfl
          rw [hstep, hzero_last]; exact (Nat.add_zero _).symm
        rw [hext, ← natSum_add]
        apply natSum_congr; intro j _
        by_cases hle : (i + 1) * (j + 1) ≤ m
        · have hle1 : (i + 1) * (j + 1) ≤ m + 1 := by omega
          have hne : (i + 1) * (j + 1) ≠ m + 1 := by omega
          simp [hle, hle1, hne]
        · by_cases hEq : (i + 1) * (j + 1) = m + 1
          · have hle1 : (i + 1) * (j + 1) ≤ m + 1 := by omega
            by_cases hc : CoprimeToS S (i + 1) ∧ CoprimeToS S (j + 1)
            · simp [hEq, hc]
            · have hnc1 : ¬((i + 1) * (j + 1) ≤ m + 1 ∧ CoprimeToS S (i + 1) ∧ CoprimeToS S (j + 1)) := fun h => hc h.2
              have hnc2 : ¬((i + 1) * (j + 1) ≤ m ∧ CoprimeToS S (i + 1) ∧ CoprimeToS S (j + 1)) := fun h => hc h.2
              have hnc3 : ¬((i + 1) * (j + 1) = m + 1 ∧ CoprimeToS S (i + 1) ∧ CoprimeToS S (j + 1)) := fun h => hc h.2
              simp [hnc1, hnc2, hnc3]
          · have hle1 : ¬((i + 1) * (j + 1) ≤ m + 1) := by omega
            simp [hle, hle1, hEq]
      -- And the equality sum over `j < m + 1` equals `if (i + 1) ∣ (m + 1) ∧ CoprimeToS S (m + 1) then i + 1 else 0`!
      have heq_sum :
          natSum (fun j => if (i + 1) * (j + 1) = m + 1 ∧ CoprimeToS S (i + 1) ∧ CoprimeToS S (j + 1) then i + 1 else 0) (m + 1) =
          if (i + 1) ∣ (m + 1) ∧ CoprimeToS S (m + 1) then i + 1 else 0 := by
        by_cases hcond : (i + 1) ∣ (m + 1) ∧ CoprimeToS S (m + 1)
        · simp only [hcond]
          obtain ⟨⟨q, hq⟩, hcop⟩ := hcond
          have hq1 : 1 ≤ q := by cases q with | zero => simp at hq | succ _ => exact Nat.zero_lt_succ _
          have hq_le : q ≤ m + 1 := Nat.le_of_dvd (Nat.zero_lt_succ m) ⟨i + 1, by rw [Nat.mul_comm]; exact hq⟩
          let j₀ := q - 1
          have hj₀_lt : j₀ < m + 1 := by omega
          have hj₀_eq : (i + 1) * (j₀ + 1) = m + 1 := by
            have : j₀ + 1 = q := by omega
            rw [this, hq]
          have hcop_pair : CoprimeToS S (i + 1) ∧ CoprimeToS S (j₀ + 1) :=
            coprimeToS_mul_iff.mp (hj₀_eq.symm ▸ hcop)
          have hsingle : ∀ (n : Nat),
              natSum (fun j => if j = j₀ then i + 1 else 0) n = if j₀ < n then i + 1 else 0 := by
            intro n; induction n with
            | zero => rfl
            | succ n ih' =>
              unfold natSum; rw [ih']
              by_cases h1 : j₀ < n
              · have h2 : j₀ < n + 1 := by omega
                have hne : n ≠ j₀ := by omega
                simp [h1, h2, hne]
              · by_cases hEq : n = j₀
                · subst hEq; simp [Nat.lt_irrefl]
                · have h2 : ¬(j₀ < n + 1) := by omega
                  simp only [h1, h2, hEq, ↓reduceIte]
          have hcongr : natSum (fun j => if (i + 1) * (j + 1) = m + 1 ∧ CoprimeToS S (i + 1) ∧ CoprimeToS S (j + 1) then i + 1 else 0) (m + 1) =
                        natSum (fun j => if j = j₀ then i + 1 else 0) (m + 1) := by
            apply natSum_congr; intro j _
            by_cases hEq : j = j₀
            · subst hEq; simp [hj₀_eq, hcop_pair]
            · have hne : (i + 1) * (j + 1) ≠ m + 1 := by
                intro hmul
                have h1 : (i + 1) * (j + 1) = (i + 1) * (j₀ + 1) := hmul.trans hj₀_eq.symm
                have h2 : j + 1 = j₀ + 1 := Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ i) h1
                exact hEq (by omega)
              simp [hEq, hne]
          rw [hcongr, hsingle (m + 1)]; simp [hj₀_lt]
        · simp only [hcond, ↓reduceIte]
          have hz : natSum (fun j => if (i + 1) * (j + 1) = m + 1 ∧ CoprimeToS S (i + 1) ∧ CoprimeToS S (j + 1) then i + 1 else 0) (m + 1) =
                    natSum (fun _ => 0) (m + 1) := by
            apply natSum_congr; intro j _
            have hfalse : ¬((i + 1) * (j + 1) = m + 1 ∧ CoprimeToS S (i + 1) ∧ CoprimeToS S (j + 1)) := by
              rintro ⟨hmul, ha, hb⟩
              apply hcond
              exact ⟨⟨j + 1, hmul.symm⟩, hmul ▸ coprimeToS_mul_iff.mpr ⟨ha, hb⟩⟩
            simp [hfalse]
          rw [hz, natSum_const, Nat.mul_zero]
      rw [hdiff_left, ih, heq_sum]
      rfl
  -- Third, `∑_{d < k} ∑_{i < k} (if i+1 ∣ d+1 ∧ CoprimeToS S (d+1) then i+1 else 0) = as2Count S k`.
  have hLHS : as2Count S k =
              natSum (fun d => natSum (fun i => if (i + 1) ∣ (d + 1) ∧ CoprimeToS S (d + 1) then i + 1 else 0) k) k := by
    have has2_sum : ∀ n, as2Count S n = natSum (fun d => as2CountAt S (d + 1)) n := by
      intro n; induction n with
      | zero => rfl
      | succ n ih => unfold as2Count natSum; rw [ih]
    rw [has2_sum k]
    apply natSum_congr; intro d hd
    unfold as2CountAt
    cases hcb : coprimeToSBool S (d + 1) with
    | false =>
      have hnc : ¬ CoprimeToS S (d + 1) := fun hc => by
        have := (coprimeToSBool_eq_true S (d + 1)).mpr hc; rw [this] at hcb; cases hcb
      simp only [hnc, and_false, ↓reduceIte]
      have hz : natSum (fun _ => 0) k = 0 := by rw [natSum_const, Nat.mul_zero]
      exact hz.symm
    | true =>
      have hc : CoprimeToS S (d + 1) := (coprimeToSBool_eq_true S (d + 1)).mp hcb
      simp only [hc, and_true, ↓reduceIte]
      have hk_split : k = (d + 1) + (k - (d + 1)) := by omega
      conv => rhs; rw [hk_split]
      rw [natSum_split]
      have hsig_eq : sigma1 (d + 1) = natSum (fun i => if (i + 1) ∣ (d + 1) then i + 1 else 0) (d + 1) := by
        have hfold : ∀ (n acc : Nat),
            (List.range n).foldl (fun a i => if (i + 1) ∣ (d + 1) then a + (i + 1) else a) acc =
            acc + natSum (fun i => if (i + 1) ∣ (d + 1) then i + 1 else 0) n := by
          intro n
          induction n with
          | zero => intro acc; simp [natSum]
          | succ n ih =>
            intro acc
            rw [List.range_succ, List.foldl_append, ih acc]
            simp only [List.foldl_cons, List.foldl_nil]
            change (if (n + 1) ∣ (d + 1) then acc + natSum (fun i => if (i + 1) ∣ (d + 1) then i + 1 else 0) n + (n + 1)
                    else acc + natSum (fun i => if (i + 1) ∣ (d + 1) then i + 1 else 0) n) =
                   acc + (natSum (fun i => if (i + 1) ∣ (d + 1) then i + 1 else 0) n + if (n + 1) ∣ (d + 1) then n + 1 else 0)
            by_cases hdvd : (n + 1) ∣ (d + 1) <;> simp [hdvd, Nat.add_assoc]
        unfold sigma1
        rw [hfold (d + 1) 0, Nat.zero_add]
      have htail : natSum (fun i => if (d + 1 + i + 1) ∣ (d + 1) then d + 1 + i + 1 else 0) (k - (d + 1)) = 0 := by
        have hz : natSum (fun i => if (d + 1 + i + 1) ∣ (d + 1) then d + 1 + i + 1 else 0) (k - (d + 1)) =
                  natSum (fun _ => 0) (k - (d + 1)) := by
          apply natSum_congr; intro i _
          have hnd : ¬((d + 1 + i + 1) ∣ (d + 1)) := fun h => by
            have := Nat.le_of_dvd (Nat.zero_lt_succ d) h; omega
          simp [hnd]
        rw [hz, natSum_const, Nat.mul_zero]
      rw [hsig_eq, htail]; exact (Nat.add_zero _).symm
  rw [hRHS, natSum_swap, hLHS, natSum_swap]
  apply natSum_congr; intro i _
  exact (hLHS_inner k i).symm

/-- Partial zeta factor `Z_S(M) = ∑_{1 ≤ b ≤ M, CoprimeToS S b} 1 / b²`. -/
def zetaS (S : Nat → Bool) (M : Nat) : QRat :=
  qSum (fun j => if coprimeToSBool S (j + 1) then (1 : QRat) / QRat.ofNat ((j + 1) * (j + 1)) else 0) M

theorem zetaS_mono (S : Nat → Bool) {a b : Nat} (h : a ≤ b) : zetaS S a ≤ zetaS S b := by
  unfold zetaS
  apply qSum_mono_len _ h
  intro j
  split
  · exact QRat.le_of_lt (QRat.div_pos QRat.zero_lt_one
      (QRat.ofNat_pos (Nat.mul_pos (Nat.zero_lt_succ j) (Nat.zero_lt_succ j))))
  · exact QRat.le_refl 0

theorem zetaS_ge_one (S : Nat → Bool) {M : Nat} (hM : 1 ≤ M) : (1 : QRat) ≤ zetaS S M := by
  have h1 : zetaS S 1 = 1 := by
    change (0 : QRat) + (if coprimeToSBool S 1 then (1 : QRat) / QRat.ofNat (1 * 1) else 0) = 1
    have hc : coprimeToSBool S 1 = true := (coprimeToSBool_eq_true S 1).mpr (coprimeToS_one S)
    simp only [hc, ↓reduceIte, QRat.zero_add, Nat.mul_one, QRat.ofNat_one]
    exact QRat.div_self (QRat.ne_zero_of_pos QRat.zero_lt_one)
  rw [← h1]; exact zetaS_mono S hM

theorem zetaS_le_two (S : Nat → Bool) (M : Nat) : zetaS S M ≤ 2 := by
  cases M with
  | zero =>
    change QRat.ofNat 0 ≤ QRat.ofNat 2; exact QRat.ofNat_le_ofNat.mpr (by omega)
  | succ m =>
    unfold zetaS
    have h1 : qSum (fun j => if coprimeToSBool S (j + 1) then (1 : QRat) / QRat.ofNat ((j + 1) * (j + 1)) else 0) (1 + m) =
              qSum (fun j => if coprimeToSBool S (j + 1) then (1 : QRat) / QRat.ofNat ((j + 1) * (j + 1)) else 0) 1 +
              qSum (fun i => if coprimeToSBool S (1 + i + 1) then (1 : QRat) / QRat.ofNat ((1 + i + 1) * (1 + i + 1)) else 0) m :=
      qSum_split _ 1 m
    have hM_eq : m + 1 = 1 + m := by omega
    rw [hM_eq, h1]
    have hhead : qSum (fun j => if coprimeToSBool S (j + 1) then (1 : QRat) / QRat.ofNat ((j + 1) * (j + 1)) else 0) 1 ≤ 1 := by
      change (0 : QRat) + (if coprimeToSBool S 1 then (1 : QRat) / QRat.ofNat (1 * 1) else 0) ≤ 1
      rw [QRat.zero_add]
      split
      · simp only [Nat.mul_one, QRat.ofNat_one]
        rw [QRat.div_self (QRat.ne_zero_of_pos QRat.zero_lt_one)]; exact QRat.le_refl 1
      · change QRat.ofNat 0 ≤ QRat.ofNat 1; exact QRat.ofNat_le_ofNat.mpr (by omega)
    have htail : qSum (fun i => if coprimeToSBool S (1 + i + 1) then (1 : QRat) / QRat.ofNat ((1 + i + 1) * (1 + i + 1)) else 0) m ≤ 1 := by
      calc _ ≤ qSum (fun i => (1 : QRat) / QRat.ofNat ((1 + 1 + i) * (1 + 1 + i))) m := by
            apply qSum_mono_fun_lt; intro i _
            have hEq : 1 + i + 1 = 1 + 1 + i := by omega
            rw [hEq]
            split
            · exact QRat.le_refl _
            · exact QRat.le_of_lt (QRat.div_pos QRat.zero_lt_one
                (QRat.ofNat_pos (Nat.mul_pos (by omega) (by omega))))
        _ ≤ (1 : QRat) / QRat.ofNat 1 := telescoping_inv_sq_le 1 (Nat.le_refl 1) m
        _ = 1 := by rw [QRat.ofNat_one]; exact QRat.div_self (QRat.ne_zero_of_pos QRat.zero_lt_one)
    calc _ ≤ (1 : QRat) + 1 := QRat.add_le_add hhead htail
      _ = 2 := by rw [← QRat.ofNat_one, ← QRat.ofNat_add]; rfl

theorem zetaS_cauchy (S : Nat → Bool) :
    ∀ ε : QRat, 0 < ε → ∃ M : Nat, ∀ m n : Nat, M ≤ m → M ≤ n →
      QRat.abs (zetaS S m - zetaS S n) < ε := by
  intro ε hε
  obtain ⟨M, hM⟩ := mono_bounded_cauchy (zetaS S) 2 (fun n => zetaS_mono S (Nat.le_succ n)) (zetaS_le_two S) (ε / 2) (QRat.half_pos hε)
  have hhalf_lt : ε / 2 < ε := by
    have h := QRat.add_lt_add_right (QRat.half_pos hε) (ε / 2)
    rwa [QRat.zero_add, QRat.half_add_half] at h
  refine ⟨M, fun m n hm hn => ?_⟩
  by_cases hmn : m ≤ n
  · rw [QRat.abs_sub_comm]
    have hnn : 0 ≤ zetaS S n - zetaS S m := by
      have := QRat.add_le_add_right (zetaS_mono S hmn) (-zetaS S m)
      simpa [QRat.sub_eq_add_neg, QRat.add_neg_cancel] using this
    rw [QRat.abs_of_nonneg hnn]
    exact QRat.lt_of_le_of_lt (hM m n hm hmn) hhalf_lt
  · have hnn : 0 ≤ zetaS S m - zetaS S n := by
      have := QRat.add_le_add_right (zetaS_mono S (by omega : n ≤ m)) (-zetaS S n)
      simpa [QRat.sub_eq_add_neg, QRat.add_neg_cancel] using this
    rw [QRat.abs_of_nonneg hnn]
    exact QRat.lt_of_le_of_lt (hM n m hn (by omega)) hhalf_lt

/-- Rational approximant `cS_approx S M = deltaN S M * zetaS S M` to the asymptotic constant `c_S`. -/
def cS_approx (S : Nat → Bool) (M : Nat) : QRat :=
  deltaN S M * zetaS S M

theorem cS_approx_bounds {S : Nat → Bool} (hS : ∀ p, S p = true → IsPrime p)
    {B : QRat} (hB : ∀ n, recipSumUpTo S n ≤ B) :
    ∃ c₀ : QRat, 0 < c₀ ∧ ∀ M, 1 ≤ M → c₀ ≤ cS_approx S M ∧ cS_approx S M ≤ 1 := by
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := deltaN_pos_lower hS hB
  refine ⟨c₀, hc₀_pos, fun M hM => ⟨?_, ?_⟩⟩
  · unfold cS_approx
    calc c₀ = c₀ * 1 := (QRat.mul_one c₀).symm
      _ ≤ deltaN S M * zetaS S M :=
        QRat.mul_le_mul (hc₀ M) (zetaS_ge_one S hM) QRat.zero_le_one
          (QRat.le_of_lt (deltaN_pos hS M))
  · unfold cS_approx
    have h1 : deltaN S M ≤ (1 : QRat) / 2 := deltaN_le_half S M
    have h2 : zetaS S M ≤ 2 := zetaS_le_two S M
    have hhalf2 : ((1 : QRat) / 2) * 2 = 1 := by
      rw [QRat.div_eq_mul_inv, QRat.one_mul, QRat.inv_mul_cancel (QRat.ne_zero_of_pos QRat.zero_lt_two)]
    calc deltaN S M * zetaS S M
        ≤ ((1 : QRat) / 2) * 2 :=
          QRat.mul_le_mul h1 h2 (QRat.le_trans QRat.zero_le_one (zetaS_ge_one S hM))
            (QRat.le_of_lt (QRat.div_pos QRat.zero_lt_one QRat.zero_lt_two))
      _ = 1 := hhalf2

theorem cS_approx_cauchy {S : Nat → Bool} (hS : ∀ p, S p = true → IsPrime p) :
    ∀ ε : QRat, 0 < ε → ∃ M : Nat, ∀ m n : Nat, M ≤ m → M ≤ n →
      QRat.abs (cS_approx S m - cS_approx S n) < ε := by
  intro ε hε
  have hε4 : 0 < ε / 4 := QRat.div_pos hε QRat.zero_lt_four
  have hε2 : 0 < ε / 2 := QRat.half_pos hε
  obtain ⟨M₁, hM₁⟩ := deltaN_cauchy hS (ε / 4) hε4
  obtain ⟨M₂, hM₂⟩ := zetaS_cauchy S ε hε
  refine ⟨max M₁ M₂, fun m n hm hn => ?_⟩
  have hm1 : M₁ ≤ m := Nat.le_trans (Nat.le_max_left _ _) hm
  have hn1 : M₁ ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have hm2 : M₂ ≤ m := Nat.le_trans (Nat.le_max_right _ _) hm
  have hn2 : M₂ ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
  unfold cS_approx
  have hsplit : deltaN S m * zetaS S m - deltaN S n * zetaS S n =
                (deltaN S m - deltaN S n) * zetaS S m + deltaN S n * (zetaS S m - zetaS S n) := by
    rw [QRat.sub_mul, QRat.mul_sub]
    simp only [QRat.sub_eq_add_neg]
    rw [QRat.add_assoc, ← QRat.add_assoc (-(deltaN S n * zetaS S m)),
        QRat.neg_add_cancel, QRat.zero_add]
  rw [hsplit]
  have habs_mul : ∀ a b : QRat, 0 ≤ b → QRat.abs (a * b) ≤ QRat.abs a * b := by
    intro a b hb
    rw [QRat.abs_le]
    have h1 := QRat.le_abs_self a
    have h2 := QRat.neg_le_abs_self a
    refine ⟨?_, QRat.mul_le_mul_of_nonneg_right h1 hb⟩
    have h3 := QRat.mul_le_mul_of_nonneg_right h2 hb
    rw [QRat.neg_mul] at h3
    have h4 := QRat.neg_le_neg h3
    simpa [QRat.neg_neg, QRat.neg_mul] using h4
  have hzm_nn : 0 ≤ zetaS S m := by
    unfold zetaS; apply qSum_nonneg; intro j
    split
    · exact QRat.le_of_lt (QRat.div_pos QRat.zero_lt_one
        (QRat.ofNat_pos (Nat.mul_pos (Nat.zero_lt_succ j) (Nat.zero_lt_succ j))))
    · exact QRat.le_refl 0
  have hdn_nn : 0 ≤ deltaN S n := QRat.le_of_lt (deltaN_pos hS n)
  have hp1 : QRat.abs ((deltaN S m - deltaN S n) * zetaS S m) < ε / 2 := by
    have h1 := habs_mul (deltaN S m - deltaN S n) (zetaS S m) hzm_nn
    have h2 : QRat.abs (deltaN S m - deltaN S n) * zetaS S m ≤ QRat.abs (deltaN S m - deltaN S n) * 2 :=
      QRat.mul_le_mul_of_nonneg_left (zetaS_le_two S m) (QRat.abs_nonneg _)
    have h3 : QRat.abs (deltaN S m - deltaN S n) * 2 < (ε / 4) * 2 :=
      QRat.mul_lt_mul_of_pos_right (hM₁ m n hm1 hn1) QRat.zero_lt_two
    have h4 : (ε / 4) * 2 = ε / 2 := by
      have hne4 := QRat.ne_zero_of_pos QRat.zero_lt_four
      apply QRat.mul_right_cancel hne4
      rw [QRat.div_eq_mul_inv, QRat.div_eq_mul_inv]
      have e1 : ε * QRat.inv 4 * 2 * 4 = ε * 2 * (QRat.inv 4 * 4) := by ac_rfl
      have h4eq : (4 : QRat) = 2 * 2 := by change QRat.ofNat (2 * 2) = QRat.ofNat 2 * QRat.ofNat 2; exact QRat.ofNat_mul 2 2
      have hne2 := QRat.ne_zero_of_pos QRat.zero_lt_two
      have e2 : ε * QRat.inv 2 * 4 = ε * 2 * (QRat.inv 2 * 2) := by rw [h4eq]; ac_rfl
      rw [e1, e2, QRat.inv_mul_cancel hne4, QRat.inv_mul_cancel hne2]
    rw [h4] at h3
    exact QRat.lt_of_le_of_lt (QRat.le_trans h1 h2) h3
  have hp2 : QRat.abs (deltaN S n * (zetaS S m - zetaS S n)) < ε / 2 := by
    rw [QRat.mul_comm]
    have h1 := habs_mul (zetaS S m - zetaS S n) (deltaN S n) hdn_nn
    have h2 : QRat.abs (zetaS S m - zetaS S n) * deltaN S n ≤ QRat.abs (zetaS S m - zetaS S n) * ((1 : QRat) / 2) :=
      QRat.mul_le_mul_of_nonneg_left (deltaN_le_half S n) (QRat.abs_nonneg _)
    have h3 : QRat.abs (zetaS S m - zetaS S n) * ((1 : QRat) / 2) < ε * ((1 : QRat) / 2) :=
      QRat.mul_lt_mul_of_pos_right (hM₂ m n hm2 hn2)
        (QRat.div_pos QRat.zero_lt_one QRat.zero_lt_two)
    have h4 : ε * ((1 : QRat) / 2) = ε / 2 := by rw [QRat.div_eq_mul_inv, QRat.div_eq_mul_inv, QRat.one_mul]
    rw [h4] at h3
    exact QRat.lt_of_le_of_lt (QRat.le_trans h1 h2) h3
  have hsum := QRat.add_lt_add hp1 hp2
  rw [QRat.half_add_half] at hsum
  exact QRat.lt_of_le_of_lt (QRat.abs_add _ _) hsum

/-- Uniform upper bound `as2Count S k ≤ 2 * k²`. -/
theorem as2Count_le_two_sq {S : Nat → Bool} (hS : ∀ p, S p = true → IsPrime p) (k : Nat) :
    QRat.ofNat (as2Count S k) ≤ 2 * QRat.ofNat (k * k) := by
  cases k with
  | zero =>
    change QRat.ofNat 0 ≤ 2 * QRat.ofNat 0
    rw [QRat.ofNat_zero, QRat.mul_zero]; exact QRat.le_refl 0
  | succ k' =>
    let k := k' + 1
    have hk2_pos : (0 : QRat) < QRat.ofNat (k * k) := QRat.ofNat_pos (Nat.mul_pos (Nat.zero_lt_succ k') (Nat.zero_lt_succ k'))
    rw [← QRat.div_le_iff hk2_pos, as2Count_eq_sum_T hS k, ← qSum_ofNat, ← qSum_div_right]
    calc qSum (fun j => QRat.ofNat (if coprimeToSBool S (j + 1) then sumCoprime S (k / (j + 1)) else 0) /
                        QRat.ofNat (k * k)) k
        ≤ qSum (fun j => if coprimeToSBool S (j + 1) then (1 : QRat) / QRat.ofNat ((j + 1) * (j + 1)) else 0) k := by
          apply qSum_mono_fun_lt; intro j _
          cases hcb : coprimeToSBool S (j + 1) with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, QRat.ofNat_zero, QRat.div_eq_mul_inv, QRat.zero_mul]
            exact QRat.le_refl 0
          | true =>
            simp only [↓reduceIte]
            have hT := sumCoprime_le_sq S (k / (j + 1))
            have hkb : (j + 1) * (k / (j + 1)) ≤ k := Nat.mul_div_le k (j + 1)
            have hsq : ((j + 1) * (j + 1)) * (sumCoprime S (k / (j + 1))) ≤ k * k := by
              calc ((j + 1) * (j + 1)) * sumCoprime S (k / (j + 1))
                  ≤ ((j + 1) * (j + 1)) * ((k / (j + 1)) * (k / (j + 1))) := Nat.mul_le_mul_left _ hT
                _ = ((j + 1) * (k / (j + 1))) * ((j + 1) * (k / (j + 1))) := by ac_rfl
                _ ≤ k * k := Nat.mul_le_mul hkb hkb
            have hb2_pos : (0 : QRat) < QRat.ofNat ((j + 1) * (j + 1)) :=
              QRat.ofNat_pos (Nat.mul_pos (Nat.zero_lt_succ j) (Nat.zero_lt_succ j))
            rw [QRat.div_le_iff hk2_pos, QRat.div_eq_mul_inv, QRat.one_mul, QRat.mul_comm,
                ← QRat.div_eq_mul_inv, QRat.le_div_iff hb2_pos, ← QRat.ofNat_mul, Nat.mul_comm]
            exact QRat.ofNat_le_ofNat.mpr hsq
      _ = zetaS S k := rfl
      _ ≤ 2 := zetaS_le_two S k

/-- Main asymptotic theorem for `as2Count S k / k²`:
    For every `ε > 0`, there is `M₁ ≥ 1` such that for all `M ≥ M₁`, there is `K₀ ≥ 1` such that
    for all `k ≥ K₀`, `|as2Count S k / k² - cS_approx S M| < ε`. -/
theorem as2Count_asymptotic {S : Nat → Bool} (hS : ∀ p, S p = true → IsPrime p)
    {B : QRat} (hB : ∀ n, recipSumUpTo S n ≤ B) :
    ∀ ε : QRat, 0 < ε → ∃ M₁ : Nat, 1 ≤ M₁ ∧ ∀ M : Nat, M₁ ≤ M →
      ∃ K₀ : Nat, 1 ≤ K₀ ∧ ∀ k : Nat, K₀ ≤ k →
        QRat.abs (QRat.ofNat (as2Count S k) / QRat.ofNat (k * k) - cS_approx S M) < ε := by
  intro ε hε
  have hε3 : 0 < ε / 3 := QRat.div_pos hε QRat.zero_lt_three
  have hε6 : 0 < ε / 6 := QRat.div_pos hε QRat.zero_lt_six
  obtain ⟨M_tail, hM_tail1, hM_tail⟩ := QRat.archimedean (ε / 3) hε3
  obtain ⟨N₀, hN₀⟩ := sumCoprime_asymptotic hS hB (ε / 6) hε6
  refine ⟨max M_tail N₀, Nat.le_trans hM_tail1 (Nat.le_max_left _ _), fun M hM => ?_⟩
  have hM_ge_tail : M_tail ≤ M := Nat.le_trans (Nat.le_max_left _ _) hM
  have hM_ge_N0 : N₀ ≤ M := Nat.le_trans (Nat.le_max_right _ _) hM
  have hM1 : 1 ≤ M := Nat.le_trans hM_tail1 hM_ge_tail
  obtain ⟨Y₀, hY₀1, hY₀⟩ := hN₀ M hM_ge_N0
  -- Also need `|⌊k/b⌋² / k² - 1/b²| < ε / (6 * M)` for all `1 ≤ b ≤ M`.
  -- Notice `0 ≤ 1/b² - ⌊k/b⌋²/k² ≤ 2 / (b * k) ≤ 2 / k`!
  -- So pick `K₁` such that `2 * M / K₁ < ε / 3`, and `K₀ = max (M * Y₀) K₁`.
  have h2M_pos : (0 : QRat) < QRat.ofNat (2 * M) := QRat.ofNat_pos (by omega)
  obtain ⟨K₁, hK₁1, hK₁⟩ := QRat.archimedean ((ε / 3) / QRat.ofNat (2 * M)) (QRat.div_pos hε3 h2M_pos)
  refine ⟨max (M * Y₀) K₁, Nat.le_trans hK₁1 (Nat.le_max_right _ _), fun k hk => ?_⟩
  have hk_MY : M * Y₀ ≤ k := Nat.le_trans (Nat.le_max_left _ _) hk
  have hk_K1 : K₁ ≤ k := Nat.le_trans (Nat.le_max_right _ _) hk
  have hk_M : M ≤ k := Nat.le_trans (Nat.le_mul_of_pos_right M hY₀1) hk_MY
  have hk1 : 1 ≤ k := Nat.le_trans hM1 hk_M
  have hk2_pos : (0 : QRat) < QRat.ofNat (k * k) := QRat.ofNat_pos (Nat.mul_pos hk1 hk1)
  -- Split `as2Count S k / k²` into head `j < M` and tail `M ≤ j < k`.
  have hk_split : k = M + (k - M) := by omega
  have hsum_split :
      QRat.ofNat (as2Count S k) / QRat.ofNat (k * k) =
      qSum (fun j => QRat.ofNat (if coprimeToSBool S (j + 1) then sumCoprime S (k / (j + 1)) else 0) /
                     QRat.ofNat (k * k)) M +
      qSum (fun i => QRat.ofNat (if coprimeToSBool S (M + i + 1) then sumCoprime S (k / (M + i + 1)) else 0) /
                     QRat.ofNat (k * k)) (k - M) := by
    rw [as2Count_eq_sum_T hS k, ← qSum_ofNat, ← qSum_div_right]
    have hsp := qSum_split (fun j => QRat.ofNat (if coprimeToSBool S (j + 1) then sumCoprime S (k / (j + 1)) else 0) / QRat.ofNat (k * k)) M (k - M)
    rw [← hk_split] at hsp
    exact hsp
  -- Bound the tail by `1 / M ≤ 1 / M_tail < ε / 3`.
  have htail_nn : 0 ≤ qSum (fun i => QRat.ofNat (if coprimeToSBool S (M + i + 1) then sumCoprime S (k / (M + i + 1)) else 0) /
                                     QRat.ofNat (k * k)) (k - M) := by
    apply qSum_nonneg; intro i
    exact QRat.div_nonneg (QRat.ofNat_le_ofNat.mpr (Nat.zero_le _)) hk2_pos
  have htail_lt : qSum (fun i => QRat.ofNat (if coprimeToSBool S (M + i + 1) then sumCoprime S (k / (M + i + 1)) else 0) /
                                 QRat.ofNat (k * k)) (k - M) < ε / 3 := by
    have hle1 : qSum (fun i => QRat.ofNat (if coprimeToSBool S (M + i + 1) then sumCoprime S (k / (M + i + 1)) else 0) /
                               QRat.ofNat (k * k)) (k - M) ≤
                qSum (fun i => (1 : QRat) / QRat.ofNat ((M + 1 + i) * (M + 1 + i))) (k - M) := by
      apply qSum_mono_fun_lt; intro i _
      have hEq : M + i + 1 = M + 1 + i := by omega
      rw [hEq]
      split
      · have hT := sumCoprime_le_sq S (k / (M + 1 + i))
        have hkb : (M + 1 + i) * (k / (M + 1 + i)) ≤ k := Nat.mul_div_le k (M + 1 + i)
        have hsq : ((M + 1 + i) * (M + 1 + i)) * sumCoprime S (k / (M + 1 + i)) ≤ k * k := by
          calc ((M + 1 + i) * (M + 1 + i)) * sumCoprime S (k / (M + 1 + i))
              ≤ ((M + 1 + i) * (M + 1 + i)) * ((k / (M + 1 + i)) * (k / (M + 1 + i))) := Nat.mul_le_mul_left _ hT
            _ = ((M + 1 + i) * (k / (M + 1 + i))) * ((M + 1 + i) * (k / (M + 1 + i))) := by ac_rfl
            _ ≤ k * k := Nat.mul_le_mul hkb hkb
        have hb2_pos : (0 : QRat) < QRat.ofNat ((M + 1 + i) * (M + 1 + i)) :=
          QRat.ofNat_pos (Nat.mul_pos (by omega) (by omega))
        rw [QRat.div_le_iff hk2_pos, QRat.div_eq_mul_inv, QRat.one_mul, QRat.mul_comm,
            ← QRat.div_eq_mul_inv, QRat.le_div_iff hb2_pos, ← QRat.ofNat_mul, Nat.mul_comm]
        exact QRat.ofNat_le_ofNat.mpr hsq
      · rw [QRat.ofNat_zero, QRat.div_eq_mul_inv, QRat.zero_mul]
        exact QRat.le_of_lt (QRat.div_pos QRat.zero_lt_one
          (QRat.ofNat_pos (Nat.mul_pos (by omega) (by omega))))
    have hle2 := telescoping_inv_sq_le M hM1 (k - M)
    have hle3 : (1 : QRat) / QRat.ofNat M ≤ (1 : QRat) / QRat.ofNat M_tail :=
      one_div_le_one_div (QRat.ofNat_pos hM_tail1) (QRat.ofNat_le_ofNat.mpr hM_ge_tail)
    exact QRat.lt_of_le_of_lt (QRat.le_trans hle1 (QRat.le_trans hle2 hle3)) hM_tail
  -- Bound the head difference `|head - cS_approx S M| < 2 * ε / 3`.
  have hhead_lt :
      QRat.abs (qSum (fun j => QRat.ofNat (if coprimeToSBool S (j + 1) then sumCoprime S (k / (j + 1)) else 0) /
                               QRat.ofNat (k * k)) M - cS_approx S M) < ε / 3 + ε / 3 := by
    unfold cS_approx zetaS
    rw [← qSum_mul_left, ← qSum_sub]
    have htri := qSum_abs_le
      (fun j => QRat.ofNat (if coprimeToSBool S (j + 1) then sumCoprime S (k / (j + 1)) else 0) / QRat.ofNat (k * k) -
                deltaN S M * (if coprimeToSBool S (j + 1) then (1 : QRat) / QRat.ofNat ((j + 1) * (j + 1)) else 0)) M
    -- For each `j < M`, bound the term by `(ε / 6) * (1 / (j + 1)²) + 2 / k`!
    have hterm : ∀ j, j < M →
        QRat.abs (QRat.ofNat (if coprimeToSBool S (j + 1) then sumCoprime S (k / (j + 1)) else 0) / QRat.ofNat (k * k) -
                  deltaN S M * (if coprimeToSBool S (j + 1) then (1 : QRat) / QRat.ofNat ((j + 1) * (j + 1)) else 0)) ≤
        (ε / 6) * ((1 : QRat) / QRat.ofNat ((j + 1) * (j + 1))) + (2 : QRat) / QRat.ofNat k := by
      intro j hj
      cases hcb : coprimeToSBool S (j + 1) with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, QRat.ofNat_zero, QRat.div_eq_mul_inv, QRat.zero_mul, QRat.mul_zero,
                   QRat.sub_eq_add_neg, QRat.neg_zero, QRat.add_zero, QRat.abs_of_nonneg (QRat.le_refl 0)]
        have h1 : 0 ≤ (ε / 6) * ((1 : QRat) / QRat.ofNat ((j + 1) * (j + 1))) :=
          QRat.le_of_lt (QRat.mul_pos hε6 (QRat.div_pos QRat.zero_lt_one
            (QRat.ofNat_pos (Nat.mul_pos (Nat.zero_lt_succ j) (Nat.zero_lt_succ j)))))
        have h2 : 0 ≤ (2 : QRat) / QRat.ofNat k :=
          QRat.le_of_lt (QRat.div_pos QRat.zero_lt_two (QRat.ofNat_pos hk1))
        calc (0 : QRat) = 0 + 0 := by rw [QRat.add_zero]
          _ ≤ _ := QRat.add_le_add h1 h2
      | true =>
        simp only [↓reduceIte]
        let b := j + 1
        let y := k / b
        have hb1 : 1 ≤ b := by omega
        have hb_le : b ≤ M := by omega
        have hy_ge : Y₀ ≤ y := (Nat.le_div_iff_mul_le hb1).mpr (by
          calc Y₀ * b ≤ Y₀ * M := Nat.mul_le_mul_left Y₀ hb_le
            _ = M * Y₀ := Nat.mul_comm _ _
            _ ≤ k := hk_MY)
        have hy1 : 1 ≤ y := Nat.le_trans hY₀1 hy_ge
        have hy2_pos : (0 : QRat) < QRat.ofNat (y * y) := QRat.ofNat_pos (Nat.mul_pos hy1 hy1)
        have hb2_pos : (0 : QRat) < QRat.ofNat (b * b) := QRat.ofNat_pos (Nat.mul_pos hb1 hb1)
        -- Split via intermediate term `deltaN S M * (y² / k²)`!
        have hmid := QRat.abs_sub_le
          (QRat.ofNat (sumCoprime S y) / QRat.ofNat (k * k))
          (deltaN S M * (QRat.ofNat (y * y) / QRat.ofNat (k * k)))
          (deltaN S M * ((1 : QRat) / QRat.ofNat (b * b)))
        -- First sub-piece: `|(T_S(y)/y² - δ_M) * (y²/k²)| ≤ (ε/6) * (1/b²)`
        have hsub1 : QRat.abs (QRat.ofNat (sumCoprime S y) / QRat.ofNat (k * k) -
                               deltaN S M * (QRat.ofNat (y * y) / QRat.ofNat (k * k))) ≤
                     (ε / 6) * ((1 : QRat) / QRat.ofNat (b * b)) := by
          have hfac : QRat.ofNat (sumCoprime S y) / QRat.ofNat (k * k) -
                      deltaN S M * (QRat.ofNat (y * y) / QRat.ofNat (k * k)) =
                      (QRat.ofNat (sumCoprime S y) / QRat.ofNat (y * y) - deltaN S M) *
                      (QRat.ofNat (y * y) / QRat.ofNat (k * k)) := by
            rw [QRat.sub_mul]
            congr 1
            rw [QRat.div_eq_mul_inv, QRat.div_eq_mul_inv, QRat.div_eq_mul_inv]
            have e : QRat.ofNat (sumCoprime S y) * QRat.inv (QRat.ofNat (y * y)) *
                     (QRat.ofNat (y * y) * QRat.inv (QRat.ofNat (k * k))) =
                     QRat.ofNat (sumCoprime S y) * QRat.inv (QRat.ofNat (k * k)) *
                     (QRat.inv (QRat.ofNat (y * y)) * QRat.ofNat (y * y)) := by ac_rfl
            rw [e, QRat.inv_mul_cancel (QRat.ne_zero_of_pos hy2_pos), QRat.mul_one]
          rw [hfac]
          have hy2k2_nn : 0 ≤ QRat.ofNat (y * y) / QRat.ofNat (k * k) :=
            QRat.le_of_lt (QRat.div_pos hy2_pos hk2_pos)
          have hy2k2_le : QRat.ofNat (y * y) / QRat.ofNat (k * k) ≤ (1 : QRat) / QRat.ofNat (b * b) := by
            rw [QRat.div_le_iff hk2_pos, QRat.div_eq_mul_inv, QRat.one_mul, QRat.mul_comm,
                ← QRat.div_eq_mul_inv, QRat.le_div_iff hb2_pos, ← QRat.ofNat_mul, Nat.mul_comm]
            have hby : b * y ≤ k := Nat.mul_div_le k b
            have : (b * b) * (y * y) = (b * y) * (b * y) := by ac_rfl
            rw [this]; exact QRat.ofNat_le_ofNat.mpr (Nat.mul_le_mul hby hby)
          have habs_m : QRat.abs ((QRat.ofNat (sumCoprime S y) / QRat.ofNat (y * y) - deltaN S M) *
                                  (QRat.ofNat (y * y) / QRat.ofNat (k * k))) ≤
                        QRat.abs (QRat.ofNat (sumCoprime S y) / QRat.ofNat (y * y) - deltaN S M) *
                        (QRat.ofNat (y * y) / QRat.ofNat (k * k)) := by
            rw [QRat.abs_le]
            refine ⟨?_, QRat.mul_le_mul_of_nonneg_right (QRat.le_abs_self _) hy2k2_nn⟩
            have h3 := QRat.mul_le_mul_of_nonneg_right (QRat.neg_le_abs_self (QRat.ofNat (sumCoprime S y) / QRat.ofNat (y * y) - deltaN S M)) hy2k2_nn
            rw [QRat.neg_mul] at h3
            have h4 := QRat.neg_le_neg h3
            simpa [QRat.neg_neg, QRat.neg_mul] using h4
          exact QRat.le_trans habs_m (QRat.mul_le_mul (QRat.le_of_lt (hY₀ y hy_ge)) hy2k2_le hy2k2_nn (QRat.le_of_lt hε6))
        -- Second sub-piece: `|δ_M * (y²/k² - 1/b²)| ≤ 2 / k`
        have hsub2 : QRat.abs (deltaN S M * (QRat.ofNat (y * y) / QRat.ofNat (k * k)) -
                               deltaN S M * ((1 : QRat) / QRat.ofNat (b * b))) ≤
                     (2 : QRat) / QRat.ofNat k := by
          rw [QRat.abs_sub_comm, ← QRat.mul_sub]
          have hby_le : b * y ≤ k := Nat.mul_div_le k b
          have hdiff_nn : 0 ≤ (1 : QRat) / QRat.ofNat (b * b) - QRat.ofNat (y * y) / QRat.ofNat (k * k) := by
            have hle : QRat.ofNat (y * y) / QRat.ofNat (k * k) ≤ (1 : QRat) / QRat.ofNat (b * b) := by
              rw [QRat.div_le_iff hk2_pos, QRat.div_eq_mul_inv, QRat.one_mul, QRat.mul_comm,
                  ← QRat.div_eq_mul_inv, QRat.le_div_iff hb2_pos, ← QRat.ofNat_mul, Nat.mul_comm]
              have : (b * b) * (y * y) = (b * y) * (b * y) := by ac_rfl
              rw [this]; exact QRat.ofNat_le_ofNat.mpr (Nat.mul_le_mul hby_le hby_le)
            have := QRat.add_le_add_right hle (-(QRat.ofNat (y * y) / QRat.ofNat (k * k)))
            simpa [QRat.sub_eq_add_neg, QRat.add_neg_cancel] using this
          rw [QRat.abs_of_nonneg (QRat.mul_nonneg (QRat.le_of_lt (deltaN_pos hS M)) hdiff_nn)]
          -- Since `k < b * (y + 1)`, `k² - (b*y)² ≤ 2 * b * k`!
          have hdiff_le : (1 : QRat) / QRat.ofNat (b * b) - QRat.ofNat (y * y) / QRat.ofNat (k * k) ≤
                          (2 : QRat) / QRat.ofNat k := by
            have hk_lt : k ≤ b * y + b := by
              have hdiv : b * y + k % b = k := Nat.div_add_mod k b
              have hmod : k % b < b := Nat.mod_lt k hb1
              omega
            have hsq_diff : k * k ≤ (b * y) * (b * y) + 2 * b * b * k := by
              have h1 : k * k ≤ (b * y + b) * k := Nat.mul_le_mul_right k hk_lt
              have h2 : b * y * k ≤ b * y * (b * y + b) := Nat.mul_le_mul_left (b * y) hk_lt
              have h3 : (b * y) * b ≤ b * b * k := by
                have : b * y * b = b * (b * y) := by ac_rfl
                rw [this, Nat.mul_assoc]; exact Nat.mul_le_mul_left b (Nat.le_trans hby_le (Nat.le_mul_of_pos_left k hb1))
              have h4 : b * k ≤ b * b * k := Nat.mul_le_mul_right k (Nat.le_mul_of_pos_left b hb1)
              rw [Nat.add_mul] at h1
              rw [Nat.mul_add] at h2
              have h2b : b * b * k + b * b * k = 2 * b * b * k := by
                calc b * b * k + b * b * k = (1 + 1) * (b * b * k) := (by rw [Nat.add_mul, Nat.one_mul] : (1 + 1) * (b * b * k) = b * b * k + b * b * k).symm
                  _ = 2 * b * b * k := by ac_rfl
              calc k * k ≤ b * y * k + b * k := h1
                _ ≤ (b * y * (b * y) + b * y * b) + b * b * k := Nat.add_le_add h2 h4
                _ ≤ (b * y * (b * y) + b * b * k) + b * b * k := Nat.add_le_add_right (Nat.add_le_add_left h3 _) _
                _ = (b * y) * (b * y) + (b * b * k + b * b * k) := Nat.add_assoc _ _ _
                _ = (b * y) * (b * y) + 2 * b * b * k := by rw [h2b]
            have hbk2_pos : (0 : QRat) < QRat.ofNat (b * b * (k * k)) :=
              QRat.ofNat_pos (Nat.mul_pos (Nat.mul_pos hb1 hb1) (Nat.mul_pos hk1 hk1))
            have hmul_le : ((1 : QRat) / QRat.ofNat (b * b) - QRat.ofNat (y * y) / QRat.ofNat (k * k)) *
                           QRat.ofNat (b * b * (k * k)) ≤
                           ((2 : QRat) / QRat.ofNat k) * QRat.ofNat (b * b * (k * k)) := by
              rw [QRat.sub_mul, QRat.ofNat_mul (b * b) (k * k)]
              have hne_b2 := QRat.ne_zero_of_pos hb2_pos
              have hne_k2 := QRat.ne_zero_of_pos hk2_pos
              have hne_k := QRat.ne_zero_of_pos (QRat.ofNat_pos hk1)
              have t1 : ((1 : QRat) / QRat.ofNat (b * b)) * (QRat.ofNat (b * b) * QRat.ofNat (k * k)) =
                        QRat.ofNat (k * k) := by
                rw [QRat.div_eq_mul_inv, QRat.one_mul, ← QRat.mul_assoc, QRat.inv_mul_cancel hne_b2, QRat.one_mul]
              have t2 : (QRat.ofNat (y * y) / QRat.ofNat (k * k)) * (QRat.ofNat (b * b) * QRat.ofNat (k * k)) =
                        QRat.ofNat ((b * y) * (b * y)) := by
                rw [QRat.div_eq_mul_inv]
                have e : QRat.ofNat (y * y) * QRat.inv (QRat.ofNat (k * k)) * (QRat.ofNat (b * b) * QRat.ofNat (k * k)) =
                         (QRat.ofNat (b * b) * QRat.ofNat (y * y)) * (QRat.inv (QRat.ofNat (k * k)) * QRat.ofNat (k * k)) := by
                  ac_rfl
                rw [e, QRat.inv_mul_cancel hne_k2, QRat.mul_one, ← QRat.ofNat_mul]
                congr 1; ac_rfl
              have t3 : ((2 : QRat) / QRat.ofNat k) * (QRat.ofNat (b * b) * QRat.ofNat (k * k)) =
                        QRat.ofNat (2 * b * b * k) := by
                rw [QRat.div_eq_mul_inv, QRat.ofNat_mul k k]
                have e : (2 : QRat) * QRat.inv (QRat.ofNat k) * (QRat.ofNat (b * b) * (QRat.ofNat k * QRat.ofNat k)) =
                         ((2 : QRat) * QRat.ofNat (b * b) * QRat.ofNat k) * (QRat.inv (QRat.ofNat k) * QRat.ofNat k) := by
                  ac_rfl
                rw [e, QRat.inv_mul_cancel hne_k, QRat.mul_one, ← QRat.ofNat_two, ← QRat.ofNat_mul, ← QRat.ofNat_mul]
                congr 1; ac_rfl
              rw [t1, t2, t3]
              have hq := QRat.ofNat_le_ofNat.mpr hsq_diff
              rw [QRat.ofNat_add] at hq
              have h1 := QRat.add_le_add_right hq (-QRat.ofNat ((b * y) * (b * y)))
              have hr : (QRat.ofNat ((b * y) * (b * y)) + QRat.ofNat (2 * b * b * k)) +
                        -QRat.ofNat ((b * y) * (b * y)) = QRat.ofNat (2 * b * b * k) := by
                rw [QRat.add_comm (QRat.ofNat ((b * y) * (b * y))), QRat.add_assoc, QRat.add_neg_cancel, QRat.add_zero]
              rwa [hr] at h1
            have hmul_inv := QRat.mul_le_mul_of_nonneg_right hmul_le (QRat.le_of_lt (QRat.inv_pos hbk2_pos))
            have hne := QRat.ne_zero_of_pos hbk2_pos
            rwa [QRat.mul_assoc, QRat.mul_assoc, QRat.mul_inv_cancel hne, QRat.mul_one, QRat.mul_one] at hmul_inv
          calc deltaN S M * ((1 : QRat) / QRat.ofNat (b * b) - QRat.ofNat (y * y) / QRat.ofNat (k * k))
              ≤ 1 * ((2 : QRat) / QRat.ofNat k) :=
                QRat.mul_le_mul (QRat.le_trans (deltaN_le_half S M) (by
                  rw [QRat.div_le_iff QRat.zero_lt_two, QRat.one_mul, ← QRat.ofNat_one, ← QRat.ofNat_two]
                  exact QRat.ofNat_le_ofNat.mpr (by omega)))
                  hdiff_le hdiff_nn QRat.zero_le_one
            _ = (2 : QRat) / QRat.ofNat k := QRat.one_mul _
        exact QRat.le_trans hmid (QRat.add_le_add hsub1 hsub2)
    have hsum_bound :
        qSum (fun j => QRat.abs (QRat.ofNat (if coprimeToSBool S (j + 1) then sumCoprime S (k / (j + 1)) else 0) / QRat.ofNat (k * k) -
                                 deltaN S M * (if coprimeToSBool S (j + 1) then (1 : QRat) / QRat.ofNat ((j + 1) * (j + 1)) else 0))) M ≤
        (ε / 6) * qSum (fun j => (1 : QRat) / QRat.ofNat ((j + 1) * (j + 1))) M +
        QRat.ofNat (2 * M) / QRat.ofNat k := by
      have h1 := qSum_mono_fun_lt hterm
      rw [qSum_add, qSum_mul_left, qSum_const] at h1
      have h2 : QRat.ofNat M * ((2 : QRat) / QRat.ofNat k) = QRat.ofNat (2 * M) / QRat.ofNat k := by
        rw [QRat.div_eq_mul_inv, QRat.div_eq_mul_inv, ← QRat.mul_assoc, QRat.mul_comm (QRat.ofNat M), ← QRat.ofNat_two, ← QRat.ofNat_mul]
      rwa [h2] at h1
    -- `qSum (1/(j+1)²) M ≤ 2`
    have hzeta_all : qSum (fun j => (1 : QRat) / QRat.ofNat ((j + 1) * (j + 1))) M ≤ 2 := by
      have := zetaS_le_two (fun _ => false) M
      unfold zetaS at this
      have hcongr : qSum (fun j => if coprimeToSBool (fun _ => false) (j + 1) then (1 : QRat) / QRat.ofNat ((j + 1) * (j + 1)) else 0) M =
                    qSum (fun j => (1 : QRat) / QRat.ofNat ((j + 1) * (j + 1))) M := by
        apply qSum_congr; intro j _
        have hc : coprimeToSBool (fun _ => false) (j + 1) = true :=
          (coprimeToSBool_eq_true _ _).mpr ⟨by omega, fun _ _ _ => rfl⟩
        simp [hc]
      rwa [hcongr] at this
    have hp1 : (ε / 6) * qSum (fun j => (1 : QRat) / QRat.ofNat ((j + 1) * (j + 1))) M ≤ ε / 3 := by
      calc (ε / 6) * qSum (fun j => (1 : QRat) / QRat.ofNat ((j + 1) * (j + 1))) M
          ≤ (ε / 6) * 2 := QRat.mul_le_mul_of_nonneg_left hzeta_all (QRat.le_of_lt hε6)
        _ = ε / 3 := by
            have hne6 := QRat.ne_zero_of_pos QRat.zero_lt_six
            have hne3 := QRat.ne_zero_of_pos QRat.zero_lt_three
            apply QRat.mul_right_cancel hne6
            rw [QRat.div_eq_mul_inv, QRat.div_eq_mul_inv]
            have h6eq : (6 : QRat) = 2 * 3 := by change QRat.ofNat (2 * 3) = QRat.ofNat 2 * QRat.ofNat 3; exact QRat.ofNat_mul 2 3
            have e1 : ε * QRat.inv 6 * 2 * 6 = ε * 2 * (QRat.inv 6 * 6) := by ac_rfl
            have e2 : ε * QRat.inv 3 * 6 = ε * 2 * (QRat.inv 3 * 3) := by rw [h6eq]; ac_rfl
            rw [e1, e2, QRat.inv_mul_cancel hne6, QRat.inv_mul_cancel hne3]
    have hp2 : QRat.ofNat (2 * M) / QRat.ofNat k < ε / 3 := by
      have hle : QRat.ofNat (2 * M) / QRat.ofNat k ≤ QRat.ofNat (2 * M) / QRat.ofNat K₁ := by
        rw [QRat.div_eq_mul_inv, QRat.div_eq_mul_inv]
        apply QRat.mul_le_mul_of_nonneg_left _ (QRat.le_of_lt h2M_pos)
        have hinv := one_div_le_one_div (QRat.ofNat_pos hK₁1) (QRat.ofNat_le_ofNat.mpr hk_K1)
        simpa [QRat.div_eq_mul_inv, QRat.one_mul] using hinv
      have hlt : QRat.ofNat (2 * M) / QRat.ofNat K₁ < ε / 3 := by
        have hmul := QRat.mul_lt_mul_of_pos_left hK₁ h2M_pos
        have e1 : QRat.ofNat (2 * M) * ((1 : QRat) / QRat.ofNat K₁) = QRat.ofNat (2 * M) / QRat.ofNat K₁ := by
          rw [QRat.div_eq_mul_inv, QRat.div_eq_mul_inv, QRat.one_mul]
        have e2 : QRat.ofNat (2 * M) * ((ε / 3) / QRat.ofNat (2 * M)) = ε / 3 := by
          rw [QRat.div_eq_mul_inv, QRat.mul_comm (ε / 3), ← QRat.mul_assoc,
              QRat.mul_inv_cancel (QRat.ne_zero_of_pos h2M_pos), QRat.one_mul]
        rwa [e1, e2] at hmul
      exact QRat.lt_of_le_of_lt hle hlt
    exact QRat.lt_of_le_of_lt (QRat.le_trans htri hsum_bound) (QRat.add_lt_add_of_le_of_lt hp1 hp2)
  -- Combine head and tail!
  rw [hsum_split]
  have hrearr :
      (qSum (fun j => QRat.ofNat (if coprimeToSBool S (j + 1) then sumCoprime S (k / (j + 1)) else 0) /
                      QRat.ofNat (k * k)) M +
       qSum (fun i => QRat.ofNat (if coprimeToSBool S (M + i + 1) then sumCoprime S (k / (M + i + 1)) else 0) /
                      QRat.ofNat (k * k)) (k - M)) - cS_approx S M =
      (qSum (fun j => QRat.ofNat (if coprimeToSBool S (j + 1) then sumCoprime S (k / (j + 1)) else 0) /
                      QRat.ofNat (k * k)) M - cS_approx S M) +
      qSum (fun i => QRat.ofNat (if coprimeToSBool S (M + i + 1) then sumCoprime S (k / (M + i + 1)) else 0) /
                     QRat.ofNat (k * k)) (k - M) := by
    simp only [QRat.sub_eq_add_neg]
    rw [QRat.add_assoc, QRat.add_comm _ (-cS_approx S M), ← QRat.add_assoc]
  rw [hrearr]
  have h3thirds : (ε / 3 + ε / 3) + ε / 3 = ε := by
    rw [QRat.div_eq_mul_inv]
    have h111 : ((1 : QRat) + 1 + 1) = 3 := by
      change QRat.ofNat 1 + QRat.ofNat 1 + QRat.ofNat 1 = QRat.ofNat 3
      rw [← QRat.ofNat_add, ← QRat.ofNat_add]
    have e : ε * QRat.inv 3 + ε * QRat.inv 3 + ε * QRat.inv 3 = ε * ((1 + 1 + 1) * QRat.inv 3) := by
      rw [QRat.add_mul, QRat.add_mul, QRat.one_mul, QRat.mul_add, QRat.mul_add]
    rw [e, h111, QRat.mul_inv_cancel (QRat.ne_zero_of_pos QRat.zero_lt_three), QRat.mul_one]
  have h1 := QRat.abs_add
    (qSum (fun j => QRat.ofNat (if coprimeToSBool S (j + 1) then sumCoprime S (k / (j + 1)) else 0) / QRat.ofNat (k * k)) M - cS_approx S M)
    (qSum (fun i => QRat.ofNat (if coprimeToSBool S (M + i + 1) then sumCoprime S (k / (M + i + 1)) else 0) / QRat.ofNat (k * k)) (k - M))
  rw [QRat.abs_of_nonneg htail_nn] at h1
  have h2 := QRat.lt_of_le_of_lt h1 (QRat.add_lt_add hhead_lt htail_lt)
  rwa [h3thirds] at h2

end MO512552
