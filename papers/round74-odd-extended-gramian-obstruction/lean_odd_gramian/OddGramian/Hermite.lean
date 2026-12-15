import OddGramian.Poly

namespace OddGramian

namespace Hermite

open Poly

section Defs

variable {K : Type} [LinOrderedField K]

private theorem zero_sub' (a : K) : (0 : K) - a = -a := by
  rw [sub_eq_add_neg, zero_add]

private theorem mul_eq_zero' {a b : K} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    have h1 := congrArg (LinOrderedField.inv a * ·) h
    have hinv : a * LinOrderedField.inv a = 1 := LinOrderedField.mul_inv_cancel a ha
    rw [← mul_assoc, mul_comm (LinOrderedField.inv a) a, hinv, one_mul, mul_zero] at h1
    exact h1

/-- Probabilist's Hermite polynomial He_k(z) over any linearly ordered field K. -/
def He : Nat → Poly K
  | 0 => C 1
  | 1 => X
  | k + 2 => sub (mulX (He (k + 1))) (smul (natCast (k + 1)) (He k))

@[simp] theorem He_zero : (He 0 : Poly K) = C 1 := rfl
@[simp] theorem He_one : (He 1 : Poly K) = X := rfl
@[simp] theorem He_succ_succ (k : Nat) :
    (He (k + 2) : Poly K) = sub (mulX (He (k + 1))) (smul (natCast (k + 1)) (He k)) := rfl

theorem He_coeff_gt : ∀ (k j : Nat), k < j → (He k : Poly K).coeff j = 0 := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro j hj
    cases k with
    | zero =>
      cases j with
      | zero => contradiction
      | succ j' => rfl
    | succ k1 =>
      cases k1 with
      | zero =>
        change (if j = 1 then (1 : K) else 0) = 0
        rw [ite_eq_right]
        intro h1; omega
      | succ k2 =>
        cases j with
        | zero => contradiction
        | succ j' =>
          rw [He_succ_succ, sub_coeff, mulX_coeff_succ, smul_coeff]
          have h1 : k2 + 1 < j' := by omega
          have h2 : k2 < j' + 1 := by omega
          rw [ih (k2 + 1) (by omega) j' h1, ih k2 (by omega) (j' + 1) h2, mul_zero, sub_self]

theorem He_coeff_top : ∀ k : Nat, (He k : Poly K).coeff k = 1 := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero => rfl
    | succ k1 =>
      cases k1 with
      | zero => rfl
      | succ k2 =>
        rw [He_succ_succ, sub_coeff, mulX_coeff_succ, smul_coeff]
        rw [ih (k2 + 1) (by omega), He_coeff_gt k2 (k2 + 2) (by omega), mul_zero,
            sub_eq_add_neg, neg_zero, add_zero]

theorem He_coeff_sub1 : ∀ k : Nat, 1 ≤ k → (He k : Poly K).coeff (k - 1) = 0 := by
  intro k hk
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero => contradiction
    | succ k1 =>
      cases k1 with
      | zero => rfl
      | succ k2 =>
        rw [Nat.succ_sub_one, He_succ_succ, sub_coeff, mulX_coeff_succ, smul_coeff]
        have hk1 : (He (k2 + 1) : Poly K).coeff k2 = 0 := by
          have := ih (k2 + 1) (by omega) (by omega)
          rwa [Nat.succ_sub_one] at this
        rw [hk1, He_coeff_gt k2 (k2 + 1) (by omega), mul_zero, sub_self]

theorem He_coeff_sub2_mul_two :
    ∀ k : Nat, 2 ≤ k → (2 : K) * (He k : Poly K).coeff (k - 2) = -(natCast (k * (k - 1))) := by
  intro k hk
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero => contradiction
    | succ k1 =>
      cases k1 with
      | zero => contradiction
      | succ k2 =>
        rw [show k2 + 2 - 2 = k2 from by omega, He_succ_succ, sub_coeff]
        cases k2 with
        | zero =>
          change (2 : K) * ((mulX X).coeff 0 - natCast 1 * (C 1).coeff 0) = -(natCast (2 * 1))
          rw [mulX_coeff_zero, C_coeff_zero, natCast_one, mul_one, sub_eq_add_neg, zero_add]
          rw [mul_neg, mul_one]; rfl
        | succ k3 =>
          rw [mulX_coeff_succ, smul_coeff, He_coeff_top]
          have ih' := ih (k3 + 2) (by omega) (by omega)
          rw [show k3 + 2 - 2 = k3 from by omega] at ih'
          rw [mul_sub, ih', mul_one]
          have h2 : (2 : K) = natCast 2 := rfl
          rw [h2, ← natCast_mul]
          rw [sub_eq_add_neg, ← neg_add, ← natCast_add]
          congr 1
          have hnat : (k3 + 2) * (k3 + 2 - 1) + 2 * (k3 + 2) = (k3 + 3) * (k3 + 3 - 1) := by
            have h1 : k3 + 2 - 1 = k3 + 1 := by omega
            have h2' : k3 + 3 - 1 = k3 + 2 := by omega
            rw [h1, h2', Nat.mul_comm 2 (k3 + 2), ← Nat.mul_add (k3 + 2) (k3 + 1) 2, Nat.mul_comm]
          exact congrArg natCast hnat

theorem He_coeff_sub3 : ∀ k : Nat, 3 ≤ k → (He k : Poly K).coeff (k - 3) = 0 := by
  intro k hk
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero => contradiction
    | succ k1 =>
      cases k1 with
      | zero => contradiction
      | succ k2 =>
        cases k2 with
        | zero => contradiction
        | succ k3 =>
          rw [show k3 + 3 - 3 = k3 from by omega, He_succ_succ]
          cases k3 with
          | zero =>
            rw [sub_coeff, mulX_coeff_zero, smul_coeff, He_one]
            change 0 - natCast 2 * (if (0 : Nat) = 1 then (1 : K) else 0) = 0
            simp [mul_zero, sub_self]
          | succ k4 =>
            rw [sub_coeff, mulX_coeff_succ, smul_coeff]
            have h1 : (He (k4 + 3) : Poly K).coeff k4 = 0 := by
              have := ih (k4 + 3) (by omega) (by omega)
              rwa [show k4 + 3 - 3 = k4 from by omega] at this
            have h2 : (He (k4 + 2) : Poly K).coeff (k4 + 1) = 0 := by
              have := He_coeff_sub1 (K := K) (k4 + 2) (by omega)
              rwa [show k4 + 2 - 1 = k4 + 1 from by omega] at this
            rw [h1, h2, mul_zero, sub_self]

theorem He_coeff_sub4_mul_eight :
    ∀ k : Nat, 4 ≤ k →
      (8 : K) * (He k : Poly K).coeff (k - 4) = natCast (k * (k - 1) * (k - 2) * (k - 3)) := by
  intro k hk
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero => contradiction
    | succ k1 =>
      cases k1 with
      | zero => contradiction
      | succ k2 =>
        cases k2 with
        | zero => contradiction
        | succ k3 =>
          cases k3 with
          | zero => contradiction
          | succ k4 =>
            rw [show k4 + 4 - 4 = k4 from by omega, He_succ_succ, sub_coeff]
            cases k4 with
            | zero =>
              rw [mulX_coeff_zero, smul_coeff]
              have hc2 : (2 : K) * (He 2 : Poly K).coeff 0 = -(natCast (2 * 1)) :=
                He_coeff_sub2_mul_two 2 (by omega)
              have h8 : (8 : K) = (natCast 4 : K) * 2 := by
                change (natCast 8 : K) = natCast 4 * natCast 2
                rw [← natCast_mul]
              rw [zero_sub', mul_neg, h8, mul_assoc (natCast 4 : K) 2 ((natCast 3 : K) * (He 2 : Poly K).coeff 0),
                  mul_comm (2 : K) ((natCast 3 : K) * (He 2 : Poly K).coeff 0),
                  mul_assoc (natCast 3 : K) ((He 2 : Poly K).coeff 0) 2,
                  mul_comm ((He 2 : Poly K).coeff 0) 2, hc2]
              rw [mul_neg (natCast 3 : K) _, mul_neg (natCast 4 : K) _, neg_neg]
              have h3 : (natCast 3 : K) * natCast 2 = natCast 6 := by rw [← natCast_mul]
              rw [h3, ← natCast_mul]
            | succ k5 =>
              rw [mulX_coeff_succ, smul_coeff]
              have ih' := ih (k5 + 4) (by omega) (by omega)
              rw [show k5 + 4 - 4 = k5 from by omega] at ih'
              have hc2 := He_coeff_sub2_mul_two (K := K) (k5 + 3) (by omega)
              rw [show k5 + 3 - 2 = k5 + 1 from by omega] at hc2
              rw [mul_sub, ih']
              have h8 : (8 : K) = (natCast 4 : K) * 2 := by
                change (natCast 8 : K) = natCast 4 * natCast 2
                rw [← natCast_mul]
              rw [h8, mul_assoc (natCast 4 : K) 2 _,
                  mul_comm (2 : K) (natCast (k5 + 4) * (He (k5 + 3) : Poly K).coeff (k5 + 1)),
                  mul_assoc (natCast (k5 + 4) : K) _ 2,
                  mul_comm ((He (k5 + 3) : Poly K).coeff (k5 + 1)) 2, hc2]
              rw [mul_neg, mul_neg, sub_eq_add_neg, neg_neg]
              rw [← natCast_mul, ← natCast_mul, ← natCast_add]
              congr 1
              have h1 : k5 + 4 - 1 = k5 + 3 := by omega
              have h2 : k5 + 4 - 2 = k5 + 2 := by omega
              have h3 : k5 + 4 - 3 = k5 + 1 := by omega
              have h4 : k5 + 3 - 1 = k5 + 2 := by omega
              have h5 : k5 + 5 - 1 = k5 + 4 := by omega
              have h6 : k5 + 5 - 2 = k5 + 3 := by omega
              have h7 : k5 + 5 - 3 = k5 + 2 := by omega
              rw [h1, h2, h3, h4, h5, h6, h7]
              have hm : (k5 + 4) * (k5 + 3) * (k5 + 2) * (k5 + 1) + 4 * ((k5 + 4) * ((k5 + 3) * (k5 + 2))) =
                  (k5 + 5) * (k5 + 4) * (k5 + 3) * (k5 + 2) := by
                have e1 : 4 * ((k5 + 4) * ((k5 + 3) * (k5 + 2))) = (k5 + 4) * (k5 + 3) * (k5 + 2) * 4 := by
                  rw [Nat.mul_comm 4 _, Nat.mul_assoc (k5 + 4) (k5 + 3) (k5 + 2)]
                rw [e1, ← Nat.mul_add ((k5 + 4) * (k5 + 3) * (k5 + 2)) (k5 + 1) 4]
                rw [show k5 + 1 + 4 = k5 + 5 from by omega]
                rw [Nat.mul_comm ((k5 + 4) * (k5 + 3) * (k5 + 2)) (k5 + 5)]
                simp only [Nat.mul_assoc]
              exact hm

-- Evaluation lemmas for Theorem 4
theorem eval_add (p q : Poly K) (d : Nat) (x : K) :
    eval (add p q) d x = eval p d x + eval q d x := by
  unfold eval
  induction d with
  | zero => simp [finSum, zero_add, add_coeff, right_distrib]
  | succ k ih =>
    change finSum (fun i : Fin (k + 1) => (add p q).coeff i.val * x ^ i.val) +
           (add p q).coeff (k + 1) * x ^ (k + 1) =
           (finSum (fun i : Fin (k + 1) => p.coeff i.val * x ^ i.val) + p.coeff (k + 1) * x ^ (k + 1)) +
           (finSum (fun i : Fin (k + 1) => q.coeff i.val * x ^ i.val) + q.coeff (k + 1) * x ^ (k + 1))
    rw [ih, add_coeff, right_distrib]
    let A := finSum (fun i : Fin (k + 1) => p.coeff i.val * x ^ i.val)
    let B := finSum (fun i : Fin (k + 1) => q.coeff i.val * x ^ i.val)
    let c := p.coeff (k + 1) * x ^ (k + 1)
    let d' := q.coeff (k + 1) * x ^ (k + 1)
    change (A + B) + (c + d') = (A + c) + (B + d')
    rw [add_assoc A B (c + d'), ← add_assoc B c d', add_comm B c,
        add_assoc c B d', ← add_assoc A c (B + d')]

theorem eval_neg (p : Poly K) (d : Nat) (x : K) :
    eval (neg p) d x = -(eval p d x) := by
  unfold eval
  induction d with
  | zero => simp [finSum, zero_add, neg_coeff, neg_mul]
  | succ k ih =>
    change finSum (fun i : Fin (k + 1) => (neg p).coeff i.val * x ^ i.val) +
           (neg p).coeff (k + 1) * x ^ (k + 1) =
           -(finSum (fun i : Fin (k + 1) => p.coeff i.val * x ^ i.val) + p.coeff (k + 1) * x ^ (k + 1))
    rw [ih, neg_coeff, neg_mul, neg_add]

theorem eval_sub (p q : Poly K) (d : Nat) (x : K) :
    eval (sub p q) d x = eval p d x - eval q d x := by
  change eval (add p (neg q)) d x = eval p d x + -(eval q d x)
  rw [eval_add, eval_neg]

theorem eval_smul (c : K) (p : Poly K) (d : Nat) (x : K) :
    eval (smul c p) d x = c * eval p d x := by
  unfold eval
  induction d with
  | zero => simp [finSum, zero_add, smul_coeff, mul_assoc]
  | succ k ih =>
    change finSum (fun i : Fin (k + 1) => (smul c p).coeff i.val * x ^ i.val) +
           (smul c p).coeff (k + 1) * x ^ (k + 1) =
           c * (finSum (fun i : Fin (k + 1) => p.coeff i.val * x ^ i.val) + p.coeff (k + 1) * x ^ (k + 1))
    rw [ih, smul_coeff, mul_assoc, ← left_distrib]

theorem eval_mulX (p : Poly K) (d : Nat) (x : K) :
    eval (mulX p) (d + 1) x = x * eval p d x := by
  unfold eval
  induction d with
  | zero =>
    change ((0 : K) + (mulX p).coeff 0 * x ^ 0) + (mulX p).coeff 1 * x ^ 1 =
           x * ((0 : K) + p.coeff 0 * x ^ 0)
    rw [zero_add, zero_add, mulX_coeff_zero, zero_mul, zero_add, mulX_coeff_succ]
    change p.coeff 0 * (1 * x) = x * (p.coeff 0 * 1)
    rw [one_mul, mul_one, mul_comm]
  | succ k ih =>
    change finSum (fun i : Fin (k + 2) => (mulX p).coeff i.val * x ^ i.val) +
           (mulX p).coeff (k + 2) * x ^ (k + 2) =
           x * (finSum (fun i : Fin (k + 1) => p.coeff i.val * x ^ i.val) + p.coeff (k + 1) * x ^ (k + 1))
    rw [ih, mulX_coeff_succ]
    change x * eval p k x + p.coeff (k + 1) * (x ^ (k + 1) * x) =
           x * (eval p k x + p.coeff (k + 1) * x ^ (k + 1))
    rw [left_distrib, mul_comm x (p.coeff (k + 1) * x ^ (k + 1)), mul_assoc]

theorem eval_eq_of_coeff_gt (p : Poly K) (d d' : Nat) (hd : d ≤ d')
    (hgt : ∀ j, d < j → p.coeff j = 0) (x : K) :
    eval p d' x = eval p d x := by
  induction d' with
  | zero =>
    have : d = 0 := by omega
    subst this; rfl
  | succ k ih =>
    by_cases hle : d ≤ k
    · change eval p k x + p.coeff (k + 1) * x ^ (k + 1) = eval p d x
      rw [ih hle, hgt (k + 1) (by omega), zero_mul, add_zero]
    · have : d = k + 1 := by omega
      subst this; rfl

theorem eval_He_recurrence (k : Nat) (r : K) :
    eval (He (k + 2) : Poly K) (k + 2) r =
      r * eval (He (k + 1) : Poly K) (k + 1) r - natCast (k + 1) * eval (He k : Poly K) k r := by
  rw [He_succ_succ, eval_sub, eval_mulX, eval_smul]
  rw [eval_eq_of_coeff_gt (He k) k (k + 2) (by omega) (He_coeff_gt k) r]

/-- Theorem 4 (part 1): No nonzero r can be a common root of He_{n-1} and He_{n+1} for any n ≥ 1. -/
theorem he_no_common_nonzero_root (n : Nat) (hn : 1 ≤ n) (r : K) (hr : r ≠ 0)
    (h1 : eval (He (n - 1) : Poly K) (n - 1) r = 0)
    (h2 : eval (He (n + 1) : Poly K) (n + 1) r = 0) : False := by
  have hmid : eval (He n : Poly K) n r = 0 := by
    have hrec := eval_He_recurrence (n - 1) r
    rw [show n - 1 + 2 = n + 1 from by omega, show n - 1 + 1 = n from by omega] at hrec
    rw [h2, h1, mul_zero, sub_eq_add_neg, neg_zero, add_zero] at hrec
    rcases mul_eq_zero' hrec.symm with h | h
    · exact absurd h hr
    · exact h
  have hdown : ∀ m : Nat,
      eval (He m : Poly K) m r = 0 → eval (He (m + 1) : Poly K) (m + 1) r = 0 → False := by
    intro m hm hm1
    induction m with
    | zero =>
      have h0 : eval (He 0 : Poly K) 0 r = 1 := by
        change (0 : K) + (C (1 : K)).coeff 0 * r ^ 0 = 1
        rw [zero_add, C_coeff_zero]; change (1 : K) * 1 = 1; rw [one_mul]
      rw [h0] at hm
      exact LinOrderedField.zero_ne_one hm.symm
    | succ m' ih =>
      have hrec := eval_He_recurrence m' r
      rw [hm1, hm, mul_zero, zero_sub'] at hrec
      have hneg : natCast (m' + 1) * eval (He m' : Poly K) m' r = 0 := by
        have := congrArg (- ·) hrec.symm
        rwa [neg_zero, neg_neg] at this
      have hm' : eval (He m' : Poly K) m' r = 0 := by
        rcases mul_eq_zero' hneg with hk | hval
        · exact absurd hk (natCast_ne_zero (by omega))
        · exact hval
      exact ih hm' hm
  have hprev : n - 1 + 1 = n := by omega
  rw [← hprev] at hmid
  exact hdown (n - 1) h1 hmid

theorem He_eval_zero_parity (k : Nat) :
    (k % 2 = 0 → eval (He k : Poly K) k 0 ≠ 0) ∧
    (k % 2 = 1 → eval (He k : Poly K) k 0 = 0) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero =>
      constructor
      · intro _
        change (0 : K) + (C (1 : K)).coeff 0 * (0 : K) ^ 0 ≠ 0
        rw [zero_add, C_coeff_zero]; change (1 : K) * 1 ≠ 0; rw [one_mul]
        intro h; exact LinOrderedField.zero_ne_one h.symm
      · intro h; omega
    | succ k1 =>
      cases k1 with
      | zero =>
        constructor
        · intro h; omega
        · intro _
          change ((0 : K) + (X : Poly K).coeff 0 * (0 : K) ^ 0) + (X : Poly K).coeff 1 * (0 : K) ^ 1 = 0
          change ((0 : K) + (if (0 : Nat) = 1 then (1 : K) else 0) * 1) +
                 (if (1 : Nat) = 1 then (1 : K) else 0) * (1 * 0) = 0
          simp [zero_mul, mul_zero, zero_add]
      | succ k2 =>
        have hrec := eval_He_recurrence k2 (0 : K)
        rw [zero_mul, zero_sub'] at hrec
        have ih2 := ih k2 (by omega)
        constructor
        · intro hev
          have hev2 : k2 % 2 = 0 := by omega
          have hnz := ih2.1 hev2
          rw [hrec]
          intro h0
          have hpos : natCast (k2 + 1) * eval (He k2 : Poly K) k2 0 = 0 := by
            have := congrArg (- ·) h0
            rwa [neg_zero, neg_neg] at this
          rcases mul_eq_zero' hpos with hk | hv
          · exact natCast_ne_zero (by omega) hk
          · exact hnz hv
        · intro hodd
          have hodd2 : k2 % 2 = 1 := by omega
          rw [hrec, ih2.2 hodd2, mul_zero, neg_zero]

end Defs

end Hermite

end OddGramian
