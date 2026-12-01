/-
  RiveraConjecture/PowerSeries.lean
  Formal power series FPS := Nat -> Q, Cauchy convolution product, Euler operator
  theta, logarithmic derivative uniqueness, binomial series (1 - x^d)^c,
  monomial exponentials exp(c * x^d), and finite product lemmas.
  Pure Lean 4.36.0 (zero Mathlib).
-/

import RiveraConjecture.NumberTheory

namespace RiveraConjecture

/-! ### 1. Finite Sums in Q -/

/-- sumQ n f = f 0 + f 1 + ... + f n. -/
def sumQ : Nat → (Nat → Q) → Q
  | 0, f => f 0
  | n + 1, f => sumQ n f + f (n + 1)

theorem sumQ_zero (f : Nat → Q) : sumQ 0 f = f 0 := rfl
theorem sumQ_succ (n : Nat) (f : Nat → Q) : sumQ (n + 1) f = sumQ n f + f (n + 1) := rfl

theorem sumQ_congr {n : Nat} {f g : Nat → Q} (h : ∀ i, i ≤ n → f i = g i) :
    sumQ n f = sumQ n g := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ k ih =>
    simp only [sumQ]
    rw [ih (fun i hi => h i (by omega)), h (k + 1) (Nat.le_refl _)]

theorem sumQ_eq_zero {n : Nat} {f : Nat → Q} (h : ∀ i, i ≤ n → f i = 0) :
    sumQ n f = 0 := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ k ih =>
    simp only [sumQ]
    rw [ih (fun i hi => h i (by omega)), h (k + 1) (Nat.le_refl _), Q.add_zero]

theorem sumQ_add (n : Nat) (f g : Nat → Q) :
    sumQ n (fun i => f i + g i) = sumQ n f + sumQ n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumQ, ih]
    calc sumQ k f + sumQ k g + (f (k + 1) + g (k + 1))
        = sumQ k f + (sumQ k g + (f (k + 1) + g (k + 1))) := Q.add_assoc _ _ _
      _ = sumQ k f + (f (k + 1) + (sumQ k g + g (k + 1))) := by
            rw [← Q.add_assoc (sumQ k g), Q.add_comm (sumQ k g) (f (k + 1)), Q.add_assoc]
      _ = (sumQ k f + f (k + 1)) + (sumQ k g + g (k + 1)) := (Q.add_assoc _ _ _).symm

theorem sumQ_mul_left (c : Q) (n : Nat) (f : Nat → Q) :
    c * sumQ n f = sumQ n (fun i => c * f i) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumQ, Q.mul_add, ih]

theorem sumQ_mul_right (c : Q) (n : Nat) (f : Nat → Q) :
    sumQ n f * c = sumQ n (fun i => f i * c) := by
  rw [Q.mul_comm, sumQ_mul_left]
  exact sumQ_congr (fun i _ => Q.mul_comm c (f i))

theorem sumQ_single {n m : Nat} (hm : m ≤ n) (f : Nat → Q)
    (hzero : ∀ i, i ≤ n → i ≠ m → f i = 0) :
    sumQ n f = f m := by
  induction n with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0; rfl
  | succ k ih =>
    simp only [sumQ]
    by_cases hkm : k + 1 = m
    · subst hkm
      rw [sumQ_eq_zero (fun i hi => hzero i (by omega) (by omega)), Q.zero_add]
    · rw [ih (by omega) (fun i hi hne => hzero i (by omega) hne),
          hzero (k + 1) (Nat.le_refl _) hkm, Q.add_zero]

theorem sumQ_succ_left (n : Nat) (f : Nat → Q) :
    sumQ (n + 1) f = f 0 + sumQ n (fun i => f (i + 1)) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [sumQ_succ, ih, sumQ_succ, Q.add_assoc]

theorem sumQ_reverse (n : Nat) (f : Nat → Q) :
    sumQ n (fun i => f (n - i)) = sumQ n f := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [sumQ_succ_left, Nat.sub_zero, sumQ_succ, Q.add_comm]
    congr 1
    have hcongr : sumQ k (fun i => f (k + 1 - (i + 1))) = sumQ k (fun i => f (k - i)) := by
      apply sumQ_congr
      intro i _
      congr 1; omega
    rw [hcongr, ih]

theorem sumQ_triangle_swap (n : Nat) (f : Nat → Nat → Q) :
    sumQ n (fun i => sumQ (n - i) (fun j => f i j)) =
    sumQ n (fun s => sumQ s (fun i => f i (s - i))) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [sumQ_succ, Nat.sub_self, sumQ_zero]
    have h1 : sumQ k (fun i => sumQ (k + 1 - i) (fun j => f i j)) =
              sumQ k (fun i => sumQ (k - i) (fun j => f i j)) +
              sumQ k (fun i => f i (k + 1 - i)) := by
      rw [← sumQ_add]
      apply sumQ_congr
      intro i hi
      have hsub : k + 1 - i = (k - i) + 1 := by omega
      rw [hsub, sumQ_succ]
    rw [h1, ih, Q.add_assoc]
    rw [sumQ_succ k (fun s => sumQ s (fun i => f i (s - i)))]
    congr 1
    rw [sumQ_succ k (fun i => f i (k + 1 - i)), Nat.sub_self]

theorem sumQ_isPInt {p : Nat} (hp : IsPrime p) {n : Nat} {f : Nat → Q}
    (h : ∀ i, i ≤ n → Q.IsPInt p (f i)) : Q.IsPInt p (sumQ n f) := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ k ih =>
    simp only [sumQ]
    exact (ih (fun i hi => h i (by omega))).add hp (h (k + 1) (Nat.le_refl _))

theorem sumQ_modP_zero {p : Nat} (hp : IsPrime p) {n : Nat} {f : Nat → Q}
    (h : ∀ i, i ≤ n → Q.ModP p (f i) 0) : Q.ModP p (sumQ n f) 0 := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ k ih =>
    simp only [sumQ]
    have hadd := (ih (fun i hi => h i (by omega))).add hp (h (k + 1) (Nat.le_refl _))
    rw [Q.add_zero] at hadd
    exact hadd

/-! ### 2. Formal Power Series FPS := Nat -> Q -/

abbrev FPS := Nat → Q

namespace FPS

def zero : FPS := fun _ => 0
def one : FPS := fun n => if n = 0 then 1 else 0
def add (f g : FPS) : FPS := fun n => f n + g n
def mul (f g : FPS) : FPS := fun n => sumQ n (fun i => f i * g (n - i))
def theta (f : FPS) : FPS := fun n => Q.ofNat n * f n

theorem mul_comm (f g : FPS) (n : Nat) : mul f g n = mul g f n := by
  unfold mul
  rw [← sumQ_reverse n (fun i => f i * g (n - i))]
  apply sumQ_congr
  intro i hi
  have hsub : n - (n - i) = i := by omega
  rw [hsub, Q.mul_comm]

theorem mul_one (f : FPS) (n : Nat) : mul f one n = f n := by
  unfold mul one
  have h := sumQ_single (n := n) (m := n) (Nat.le_refl n)
    (fun i => f i * (if n - i = 0 then 1 else 0))
    (fun i hi hne => by
      have hsub : ¬ (n - i = 0) := by omega
      simp [hsub, Q.mul_zero])
  rw [h, Nat.sub_self]
  simp [Q.mul_one]

theorem one_mul (f : FPS) (n : Nat) : mul one f n = f n := by
  rw [mul_comm, mul_one]

theorem mul_add (f g h : FPS) (n : Nat) :
    mul f (add g h) n = add (mul f g) (mul f h) n := by
  unfold mul add
  rw [← sumQ_add]
  exact sumQ_congr (fun i _ => Q.mul_add _ _ _)

theorem add_mul (f g h : FPS) (n : Nat) :
    mul (add f g) h n = add (mul f h) (mul g h) n := by
  rw [mul_comm, mul_add]
  unfold add
  rw [mul_comm h f, mul_comm h g]

theorem mul_assoc (f g h : FPS) (n : Nat) :
    mul (mul f g) h n = mul f (mul g h) n := by
  -- Use mul_comm + sumQ_triangle_swap
  unfold mul
  have hL : sumQ n (fun s => sumQ s (fun i => f i * g (s - i)) * h (n - s)) =
            sumQ n (fun s => sumQ s (fun i => f i * g (s - i) * h (n - s))) :=
    sumQ_congr (fun s _ => sumQ_mul_right (h (n - s)) s _)
  have hR : sumQ n (fun i => f i * sumQ (n - i) (fun j => g j * h (n - i - j))) =
            sumQ n (fun i => sumQ (n - i) (fun j => f i * (g j * h (n - i - j)))) :=
    sumQ_congr (fun i _ => sumQ_mul_left (f i) (n - i) _)
  rw [hL, hR, sumQ_triangle_swap]
  apply sumQ_congr
  intro s hs
  apply sumQ_congr
  intro i hi
  have hsub : n - i - (s - i) = n - s := by omega
  rw [hsub, Q.mul_assoc]

theorem mul_congr_upto {N : Nat} {f₁ f₂ g₁ g₂ : FPS}
    (hf : ∀ n, n ≤ N → f₁ n = f₂ n) (hg : ∀ n, n ≤ N → g₁ n = g₂ n)
    {n : Nat} (hn : n ≤ N) :
    mul f₁ g₁ n = mul f₂ g₂ n := by
  unfold mul
  apply sumQ_congr
  intro i hi
  rw [hf i (by omega), hg (n - i) (by omega)]

/-- Product rule for the Euler operator theta(f)(n) = n * f(n). -/
theorem theta_mul (f g : FPS) (n : Nat) :
    theta (mul f g) n = add (mul (theta f) g) (mul f (theta g)) n := by
  unfold theta mul add
  rw [sumQ_mul_left, ← sumQ_add]
  apply sumQ_congr
  intro i hi
  have hn : n = i + (n - i) := by omega
  have h1 : Q.ofNat n * (f i * g (n - i)) = Q.ofNat i * (f i * g (n - i)) + Q.ofNat (n - i) * (f i * g (n - i)) := by
    have h2 : Q.ofNat n = Q.ofNat i + Q.ofNat (n - i) := by rw [← Q.ofNat_add, ← hn]
    rw [h2, Q.add_mul]
  rw [h1]
  congr 1
  · rw [Q.mul_assoc]
  · rw [← Q.mul_assoc, Q.mul_comm (Q.ofNat (n - i)) (f i), Q.mul_assoc]

/-! ### 3. Logarithmic Derivative up to Degree N -/

def HasLogDerivUpTo (N : Nat) (f g : FPS) : Prop :=
  f 0 = 1 ∧ g 0 = 0 ∧ ∀ n, n ≤ N → theta f n = mul g f n

theorem HasLogDerivUpTo.one (N : Nat) : HasLogDerivUpTo N FPS.one FPS.zero := by
  refine ⟨rfl, rfl, ?_⟩
  intro n _
  unfold theta FPS.one mul FPS.zero
  rw [sumQ_eq_zero (fun i _ => Q.zero_mul _)]
  cases n with
  | zero => exact Q.zero_mul _
  | succ k => simp [Q.mul_zero]

theorem HasLogDerivUpTo.congr_g {N : Nat} {f g₁ g₂ : FPS}
    (h : HasLogDerivUpTo N f g₁) (hg : ∀ n, n ≤ N → g₁ n = g₂ n) :
    HasLogDerivUpTo N f g₂ := by
  refine ⟨h.1, by rw [← hg 0 (Nat.zero_le N), h.2.1], ?_⟩
  intro n hn
  rw [h.2.2 n hn]
  exact mul_congr_upto hg (fun _ _ => rfl) hn

theorem HasLogDerivUpTo.mul {N : Nat} {f₁ f₂ g₁ g₂ : FPS}
    (h₁ : HasLogDerivUpTo N f₁ g₁) (h₂ : HasLogDerivUpTo N f₂ g₂) :
    HasLogDerivUpTo N (FPS.mul f₁ f₂) (FPS.add g₁ g₂) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold FPS.mul
    rw [sumQ_zero, Nat.sub_zero, h₁.1, h₂.1, Q.mul_one]
  · unfold FPS.add
    rw [h₁.2.1, h₂.2.1, Q.add_zero]
  · intro n hn
    rw [theta_mul]
    unfold FPS.add
    have hL1 : FPS.mul (theta f₁) f₂ n = FPS.mul (FPS.mul g₁ f₁) f₂ n :=
      mul_congr_upto h₁.2.2 (fun _ _ => rfl) hn
    have hL2 : FPS.mul f₁ (theta f₂) n = FPS.mul f₁ (FPS.mul g₂ f₂) n :=
      mul_congr_upto (fun _ _ => rfl) h₂.2.2 hn
    have hcomm : FPS.mul (FPS.mul f₁ g₂) f₂ n = FPS.mul (FPS.mul g₂ f₁) f₂ n :=
      mul_congr_upto (fun m _ => mul_comm f₁ g₂ m) (fun _ _ => rfl) hn
    rw [hL1, hL2, mul_assoc g₁ f₁ f₂, ← mul_assoc f₁ g₂ f₂, hcomm, mul_assoc g₂ f₁ f₂]
    exact (add_mul g₁ g₂ (FPS.mul f₁ f₂) n).symm

/-- Uniqueness of solution to theta f = g * f with f(0) = 1 up to degree N. -/
theorem HasLogDerivUpTo.unique {N : Nat} {f₁ f₂ g : FPS}
    (h₁ : HasLogDerivUpTo N f₁ g) (h₂ : HasLogDerivUpTo N f₂ g) :
    ∀ n, n ≤ N → f₁ n = f₂ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    cases n with
    | zero => rw [h₁.1, h₂.1]
    | succ k =>
      apply Q.mul_left_cancel_ofNat (Nat.succ_pos k)
      change theta f₁ (k + 1) = theta f₂ (k + 1)
      rw [h₁.2.2 (k + 1) hn, h₂.2.2 (k + 1) hn]
      unfold FPS.mul
      apply sumQ_congr
      intro i hi
      by_cases hi0 : i = 0
      · subst hi0
        rw [h₁.2.1, Q.zero_mul, Q.zero_mul]
      · have hlt : k + 1 - i < k + 1 := by omega
        rw [ih (k + 1 - i) hlt (by omega)]

/-! ### 4. Binomial Series (1 - x^d)^c and Monomial Exponentials exp(c * x^d) -/

def binomSeries (c : Q) (d : Nat) : FPS :=
  fun n => if d ∣ n then Q.binomQ c (n / d) * (-1 : Q) ^ (n / d) else 0

theorem binomSeries_zero (c : Q) (d : Nat) : binomSeries c d 0 = 1 := by
  unfold binomSeries
  simp [Nat.dvd_zero, Q.binomQ, Q.pow_zero, Q.mul_one]

theorem binomSeries_isPInt {p : Nat} (hp : IsPrime p) {c : Q} (hc : Q.IsPInt p c) (d n : Nat) :
    Q.IsPInt p (binomSeries c d n) := by
  unfold binomSeries
  split
  · exact (Q.binomQ_isPInt hp hc (n / d)).mul hp ((Q.IsPInt.one hp).neg.pow hp (n / d))
  · exact Q.IsPInt.zero hp

theorem binomSeries_hasLogDeriv (c : Q) (d : Nat) (hd : d > 0) (N : Nat) :
    HasLogDerivUpTo N (binomSeries c d) (fun n => if n > 0 ∧ d ∣ n then -c * Q.ofNat d else 0) := by
  refine ⟨binomSeries_zero c d, by simp, ?_⟩
  intro n _
  by_cases hdvd : d ∣ n
  · rcases hdvd with ⟨m, rfl⟩
    induction m with
    | zero =>
      unfold theta FPS.mul
      rw [Nat.mul_zero, sumQ_zero]
      change (0 : Q) * binomSeries c d 0 = _
      rw [Q.zero_mul]
      simp [Q.zero_mul]
    | succ k ih =>
      -- Compare theta f (d * (k + 1)) with sumQ (d * (k + 1)) (fun i => g i * f (d*(k+1) - i))
      have hsum_step : ∀ (f g : FPS),
          (∀ i, ¬ (d ∣ i) → f i = 0) →
          (∀ i, ¬ (d ∣ i) → g i = 0) →
          g 0 = 0 →
          (∀ j, j ≥ 1 → g (d * j) = -c * Q.ofNat d) →
          FPS.mul g f (d * (k + 1)) = (-c * Q.ofNat d) * f (d * k) + FPS.mul g f (d * k) := by
        intro f g hf0 hg0 hg00 hgval
        unfold FPS.mul
        -- Split sumQ (d*(k+1)) at d*k: Wait, reverse!
        have hrev1 : sumQ (d * (k + 1)) (fun i => g i * f (d * (k + 1) - i)) =
                     sumQ (d * (k + 1)) (fun i => g (d * (k + 1) - i) * f i) := by
          rw [← sumQ_reverse (d * (k + 1))]
          apply sumQ_congr; intro i hi; congr 2; omega
        have hrev2 : sumQ (d * k) (fun i => g i * f (d * k - i)) =
                     sumQ (d * k) (fun i => g (d * k - i) * f i) := by
          rw [← sumQ_reverse (d * k)]
          apply sumQ_congr; intro i hi; congr 2; omega
        rw [hrev1, hrev2]
        have hsplit : ∀ (a b : Nat) (h : Nat → Q),
            sumQ (a + (b + 1)) h = sumQ a h + sumQ b (fun r => h (a + 1 + r)) := by
          intro a b h
          induction b with
          | zero => simp [sumQ]
          | succ b' ihb =>
            rw [Nat.add_succ, sumQ_succ, ihb, sumQ_succ, Q.add_assoc]
            congr 1; congr 1; congr 1; omega
        have hmul : d * (k + 1) = d * k + ((d - 1) + 1) := by rw [Nat.mul_succ]; omega
        conv => lhs; rw [hmul]
        rw [hsplit (d * k) (d - 1)]
        have hrewrite : ∀ i, d * k + ((d - 1) + 1) - i = d * k + d - i := fun i => by omega
        have h1_congr : sumQ (d * k) (fun i => g (d * k + ((d - 1) + 1) - i) * f i) =
                        sumQ (d * k) (fun i => g (d * k + d - i) * f i) :=
          sumQ_congr (fun i _ => by rw [hrewrite])
        have h2_congr : sumQ (d - 1) (fun r => g (d * k + ((d - 1) + 1) - (d * k + 1 + r)) * f (d * k + 1 + r)) =
                        sumQ (d - 1) (fun r => g (d * k + d - (d * k + 1 + r)) * f (d * k + 1 + r)) :=
          sumQ_congr (fun r _ => by rw [hrewrite])
        rw [h1_congr, h2_congr]
        have htail0 : sumQ (d - 1) (fun r => g (d * k + d - (d * k + 1 + r)) * f (d * k + 1 + r)) = 0 := by
          apply sumQ_eq_zero
          intro r hr
          by_cases hlast : r = d - 1
          · subst hlast
            have hsub : d * k + d - (d * k + 1 + (d - 1)) = 0 := by omega
            rw [hsub, hg00, Q.zero_mul]
          · have hnd : ¬ (d ∣ (d * k + 1 + r)) := by
              intro hdiv
              have hdiv' : d ∣ (1 + r) := by
                have hadd : d * k + 1 + r = d * k + (1 + r) := by omega
                rw [hadd] at hdiv
                exact (Nat.dvd_add_right (Nat.dvd_mul_right d k)).mp hdiv
              have hle := Nat.le_of_dvd (by omega) hdiv'
              omega
            rw [hf0 _ hnd, Q.mul_zero]
        rw [htail0, Q.add_zero]
        -- Now we have sumQ (d * k) (fun i => g (d * k + d - i) * f i)
        -- Split off i = d * k (gives g d * f (d*k) = (-c * d) * f (d*k)), and for i < d*k, g(d*k+d-i) = g(d*k-i) whenever d ∣ i!
        cases hk0 : k with
        | zero =>
          simp only [Nat.mul_zero, sumQ_zero, Nat.zero_add, Nat.sub_zero]
          rw [hg00, Q.zero_mul, Q.add_zero]
          have hgd : g d = -c * Q.ofNat d := by simpa using hgval 1 (Nat.le_refl 1)
          rw [hgd]
        | succ k' =>
          have hdk_pos : d * (k' + 1) ≥ 1 := by
            have : d * (k' + 1) ≥ 1 * 1 := Nat.mul_le_mul hd (by omega)
            omega
          have hdk_eq : d * (k' + 1) = (d * (k' + 1) - 1) + 1 := by omega
          have hterm_last : g (d * (k' + 1) + d - d * (k' + 1)) * f (d * (k' + 1)) =
                            (-c * Q.ofNat d) * f (d * (k' + 1)) := by
            have hsub : d * (k' + 1) + d - d * (k' + 1) = d := by omega
            rw [hsub]
            have hgd : g d = -c * Q.ofNat d := by simpa using hgval 1 (Nat.le_refl 1)
            rw [hgd]
          have hL_split : sumQ (d * (k' + 1)) (fun i => g (d * (k' + 1) + d - i) * f i) =
                          sumQ (d * (k' + 1) - 1) (fun i => g (d * (k' + 1) + d - i) * f i) +
                          (-c * Q.ofNat d) * f (d * (k' + 1)) := by
            conv => lhs; rw [hdk_eq, sumQ_succ, ← hdk_eq]
            rw [hterm_last]
          have hR_split : sumQ (d * (k' + 1)) (fun i => g (d * (k' + 1) - i) * f i) =
                          sumQ (d * (k' + 1) - 1) (fun i => g (d * (k' + 1) - i) * f i) := by
            conv => lhs; rw [hdk_eq, sumQ_succ, ← hdk_eq]
            rw [Nat.sub_self, hg00, Q.zero_mul, Q.add_zero]
          rw [hL_split, hR_split, Q.add_comm]
          congr 1
          apply sumQ_congr
          intro i hi
          by_cases hdi : d ∣ i
          · rcases hdi with ⟨q, rfl⟩
            have hqlt : q < k' + 1 := by
              by_cases hge : q ≥ k' + 1
              · have : d * (k' + 1) ≤ d * q := Nat.mul_le_mul_left d hge
                omega
              · omega
            have h1 : d * (k' + 1) + d - d * q = d * (k' + 2 - q) := by
              rw [← Nat.mul_succ d (k' + 1), Nat.mul_sub_left_distrib]
            have h2 : d * (k' + 1) - d * q = d * (k' + 1 - q) := by
              rw [Nat.mul_sub_left_distrib]
            rw [h1, h2, hgval (k' + 2 - q) (by omega), hgval (k' + 1 - q) (by omega)]
          · rw [hf0 i hdi, Q.mul_zero, Q.mul_zero]
      rw [hsum_step (binomSeries c d) (fun n => if n > 0 ∧ d ∣ n then -c * Q.ofNat d else 0)
            (fun i hnd => by unfold binomSeries; simp [hnd])
            (fun i hnd => by simp [hnd])
            (by simp)
            (fun j hj => by
              have hpos : d * j > 0 := Nat.mul_pos hd hj
              have hdvd' : d ∣ d * j := Nat.dvd_mul_right d j
              simp [hpos, hdvd'])]
      have hle_k : d * k ≤ N := Nat.le_trans (Nat.mul_le_mul_left d (Nat.le_succ k)) ‹d * (k + 1) ≤ N›
      rw [← ih hle_k]
      -- Now check theta (binomSeries c d) (d * (k + 1)) = (-c * d) * f (d*k) + theta f (d*k)
      unfold theta binomSeries
      have hd1 : d ∣ d * (k + 1) := Nat.dvd_mul_right d (k + 1)
      have hd2 : d ∣ d * k := Nat.dvd_mul_right d k
      simp only [hd1, hd2, ↓reduceIte, Nat.mul_div_cancel_left _ hd]
      rw [Q.ofNat_mul d (k + 1), Q.ofNat_mul d k]
      have hbin : Q.binomQ c (k + 1) = Q.divNat (Q.binomQ c k * (c - Q.ofNat k)) (k + 1) (Nat.succ_pos k) := rfl
      rw [hbin]
      -- LHS: d * (k + 1) * (divNat (binomQ c k * (c - k)) (k + 1) * (-1)^(k+1))
      have hcancel : Q.ofNat (k + 1) * (Q.divNat (Q.binomQ c k * (c - Q.ofNat k)) (k + 1) (Nat.succ_pos k) * (-1 : Q) ^ (k + 1)) =
                     Q.binomQ c k * (c - Q.ofNat k) * (-1 : Q) ^ (k + 1) := by
        rw [← Q.mul_assoc, Q.mul_divNat_cancel]
      rw [Q.mul_assoc (Q.ofNat d), hcancel, Q.pow_succ]
      -- LHS: d * (binomQ c k * (c - k) * ((-1)^k * (-1)))
      -- RHS: (-c * d) * (binomQ c k * (-1)^k) + d * k * (binomQ c k * (-1)^k)
      have hfactor : (-c * Q.ofNat d) * (Q.binomQ c k * (-1 : Q) ^ k) +
                     Q.ofNat d * Q.ofNat k * (Q.binomQ c k * (-1 : Q) ^ k) =
                     Q.ofNat d * (Q.binomQ c k * ((Q.ofNat k - c) * (-1 : Q) ^ k)) := by
        rw [← Q.add_mul, Q.mul_comm (-c) (Q.ofNat d), ← Q.mul_add, Q.mul_assoc (Q.ofNat d)]
        congr 1
        rw [Q.mul_comm (-c + Q.ofNat k), Q.mul_assoc]
        congr 1
        rw [Q.mul_comm ((-1 : Q) ^ k), Q.sub_eq_add_neg, Q.add_comm]
      rw [hfactor]
      congr 1
      have hneg : (c - Q.ofNat k) * ((-1 : Q) ^ k * (-1 : Q)) = (Q.ofNat k - c) * (-1 : Q) ^ k := by
        rw [Q.mul_comm ((-1 : Q) ^ k) (-1 : Q), ← Q.mul_assoc, Q.mul_neg, Q.mul_one,
            Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg, Q.add_comm, ← Q.sub_eq_add_neg]
      rw [Q.mul_assoc (Q.binomQ c k), hneg]
  · unfold theta binomSeries FPS.mul
    simp only [hdvd, ↓reduceIte, Q.mul_zero]
    symm
    apply sumQ_eq_zero
    intro i hi
    by_cases hdi : d ∣ i
    · have hnd2 : ¬ (d ∣ (n - i)) := by
        intro h2
        have hadd : i + (n - i) = n := by omega
        rw [← hadd] at hdvd
        exact hdvd (Nat.dvd_add hdi h2)
      simp [hnd2, Q.mul_zero]
    · simp [hdi, Q.zero_mul]

/-- Monomial exponential exp(c * x^d) = ∑_{m ≥ 0} (c^m / m!) * x^{d*m}. -/
def expMono (c : Q) (d : Nat) : FPS :=
  fun n => if d ∣ n then Q.divNat (c ^ (n / d)) (fact (n / d)) (fact_pos _) else 0

theorem expMono_zero (c : Q) (d : Nat) : expMono c d 0 = 1 := by
  unfold expMono
  simp only [Nat.dvd_zero, ↓reduceIte, Nat.zero_div, Q.pow_zero, fact]
  unfold Q.divNat
  apply Q.mk_eq; simp

theorem expMono_hasLogDeriv (c : Q) (d : Nat) (hd : d > 0) (N : Nat) :
    HasLogDerivUpTo N (expMono c d) (fun n => if n = d then c * Q.ofNat d else 0) := by
  refine ⟨expMono_zero c d, by simp [show ¬ (0 = d) by omega], ?_⟩
  intro n _
  unfold theta FPS.mul
  by_cases hlt : n < d
  · cases n with
    | zero =>
      change (0 : Q) * expMono c d 0 = sumQ 0 (fun i => (if i = d then c * Q.ofNat d else 0) * expMono c d (0 - i))
      rw [Q.zero_mul, sumQ_zero]
      simp [show ¬ (0 = d) by omega, Q.zero_mul]
    | succ k =>
      have hnd : ¬ (d ∣ k + 1) := by
        intro hdvd
        have hle := Nat.le_of_dvd (Nat.succ_pos k) hdvd
        omega
      unfold expMono
      simp only [hnd, ↓reduceIte, Q.mul_zero]
      symm
      apply sumQ_eq_zero
      intro i hi
      simp [show ¬ (i = d) by omega, Q.zero_mul]
  · have hge : d ≤ n := by omega
    rw [sumQ_single (m := d) hge (fun i => (if i = d then c * Q.ofNat d else 0) * expMono c d (n - i))
          (fun i _ hne => by simp [hne, Q.zero_mul])]
    simp only [↓reduceIte]
    by_cases hdvd : d ∣ n
    · rcases hdvd with ⟨m, rfl⟩
      cases m with
      | zero => omega
      | succ k =>
        unfold expMono
        have hd1 : d ∣ d * (k + 1) := Nat.dvd_mul_right d (k + 1)
        have hsub : d * (k + 1) - d = d * k := by rw [Nat.mul_succ]; omega
        have hd2 : d ∣ d * k := Nat.dvd_mul_right d k
        rw [hsub]
        simp only [hd1, hd2, ↓reduceIte, Nat.mul_div_cancel_left _ hd]
        rw [Q.ofNat_mul d (k + 1), Q.mul_assoc (Q.ofNat d)]
        have hfact : Q.ofNat (k + 1) * Q.divNat (c ^ (k + 1)) (fact (k + 1)) (fact_pos _) =
                     Q.divNat (c ^ (k + 1)) (fact k) (fact_pos k) := by
          apply Q.mul_left_cancel_ofNat (fact_pos k)
          rw [Q.mul_divNat_cancel, ← Q.mul_assoc, ← Q.ofNat_mul, Nat.mul_comm (fact k) (k + 1)]
          change Q.ofNat (fact (k + 1)) * Q.divNat (c ^ (k + 1)) (fact (k + 1)) (fact_pos _) = _
          rw [Q.mul_divNat_cancel]
        rw [hfact, Q.pow_succ]
        -- Goal: d * divNat (c^k * c) (fact k) = (c * d) * divNat (c^k) (fact k)
        apply Q.mul_left_cancel_ofNat (fact_pos k)
        rw [← Q.mul_assoc, Q.mul_comm (Q.ofNat (fact k)) (Q.ofNat d), Q.mul_assoc (Q.ofNat d),
            Q.mul_divNat_cancel]
        rw [← Q.mul_assoc (Q.ofNat (fact k)), Q.mul_comm (Q.ofNat (fact k)) (c * Q.ofNat d), Q.mul_assoc (c * Q.ofNat d),
            Q.mul_divNat_cancel]
        rw [Q.mul_comm c (Q.ofNat d), Q.mul_assoc (Q.ofNat d), Q.mul_comm c (c ^ k)]
    · have hnd2 : ¬ (d ∣ (n - d)) := by
        intro h2
        have hadd : d + (n - d) = n := by omega
        rw [← hadd] at hdvd
        exact hdvd (Nat.dvd_add (Nat.dvd_refl d) h2)
      unfold expMono
      simp only [hdvd, hnd2, ↓reduceIte, Q.mul_zero]

/-! ### 5. Finite Products of FPS -/

def prodList : List FPS → FPS
  | [] => FPS.one
  | f :: fs => FPS.mul f (prodList fs)

def sumList : List FPS → FPS
  | [] => FPS.zero
  | g :: gs => FPS.add g (sumList gs)

theorem prodList_hasLogDeriv (N : Nat) :
    ∀ (l : List (FPS × FPS)),
      (∀ p ∈ l, HasLogDerivUpTo N p.1 p.2) →
      HasLogDerivUpTo N (prodList (l.map Prod.fst)) (sumList (l.map Prod.snd))
  | [], _ => HasLogDerivUpTo.one N
  | (f, g) :: rest, hall => by
    simp only [List.map_cons, prodList, sumList]
    have hfg : HasLogDerivUpTo N f g := hall (f, g) (List.mem_cons_self ..)
    have hrest := prodList_hasLogDeriv N rest (fun p hp => hall p (List.mem_cons_of_mem _ hp))
    exact hfg.mul hrest

theorem mul_isPInt {p : Nat} (hp : IsPrime p) {f g : FPS}
    (hf : ∀ n, Q.IsPInt p (f n)) (hg : ∀ n, Q.IsPInt p (g n)) (n : Nat) :
    Q.IsPInt p (FPS.mul f g n) :=
  sumQ_isPInt hp (fun i _ => (hf i).mul hp (hg (n - i)))

theorem prodList_isPInt {p : Nat} (hp : IsPrime p) :
    ∀ (fs : List FPS), (∀ f ∈ fs, ∀ n, Q.IsPInt p (f n)) → ∀ n, Q.IsPInt p (prodList fs n)
  | [], _, n => by
    unfold prodList FPS.one
    split
    · exact Q.IsPInt.one hp
    · exact Q.IsPInt.zero hp
  | f :: fs, hall, n => by
    unfold prodList
    exact mul_isPInt hp (hall f (List.mem_cons_self ..))
            (prodList_isPInt hp fs (fun g hg => hall g (List.mem_cons_of_mem _ hg))) n

end FPS
end RiveraConjecture
