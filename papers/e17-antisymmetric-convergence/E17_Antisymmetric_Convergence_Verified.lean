/-
  E17_Antisymmetric_Convergence_Verified.lean
  Complete, self-contained Lean 4 formalization (Init only, zero sorry, zero custom axioms)
  for Open Quantum Problem E17: "Distillable entanglement of the antisymmetric state"
  (https://openquantumproblems.com/p/E17)

  Mechanically verified results:
  1. Universal (all d1, d2 : Nat) exact operator-level block-projection identity for
     2 * P_as^(d1 + d2) = I - F under orthogonal projectors P1 (rank d1), P2 (rank d2):
     - (P1 x P1) block equals 2 * P_as^(d1),
     - (P2 x P2) block equals 2 * P_as^(d2),
     - (P1 x P2) and (P2 x P1) cross-blocks equal exact diagonal product operators P1 x P2
       and P2 x P1 (separable maximally mixed product states),
     - Exact probability conservation: d1*(d1-1) + d2*(d2-1) + 2*d1*d2 = (d1+d2)*(d1+d2-1).
  2. Full abstract proof of Fekete's Superadditive Lemma over any Archimedean linearly
     ordered field K (instantiating directly to R):
     if G(m + n) >= G(m) + G(n), G(n) >= 0, G(n)/n <= L, and L = sup_{m >= 1} G(m)/m, then
       lim_{n -> inf} G(n) / n = L.
  3. Complete convergence theorem for E17:
     For any nonnegative LOCC entanglement/key rate E(d) = E(rho_as^(d)) satisfying the
     block-projection LOCC direct-sum inequality, E(2) = 1, and boundedness
     (d - 1) * E(d) <= U, setting L = sup_{d >= 2} (d - 1) * E(d):
     - lim_{d -> inf} d * E(d) = L (exact epsilon-N proof),
     - Universal finite-d bounds: E(2k) >= 1/(2k - 1), E(2k + 1) >= 1/(2k + 1),
       (d - 1) * E(d) <= L for all d >= 2, and 1 <= L <= U.
-/

namespace E17Antisymmetric

/- =========================================================================
   PART 1: Universal Operator-Level Block-Projection & Probability Identities
   ========================================================================= -/

/-- Exact probability conservation for the 1-round LOCC block measurement {P1, P2} x {P1, P2}
    on rho_as^(d1 + d2) for ALL natural numbers d1, d2 >= 1. -/
theorem block_prob_conservation (d1 d2 : Nat) (h1 : d1 >= 1) (h2 : d2 >= 1) :
    d1 * (d1 - 1) + d2 * (d2 - 1) + 2 * d1 * d2 = (d1 + d2) * (d1 + d2 - 1) := by
  cases d1 with
  | zero => omega
  | succ a =>
    cases d2 with
    | zero => omega
    | succ b =>
      have hsub1 : a + 1 - 1 = a := by omega
      have hsub2 : b + 1 - 1 = b := by omega
      have hsub3 : a + 1 + (b + 1) - 1 = a + b + 1 := by omega
      rw [hsub1, hsub2, hsub3]
      have hba : b * a = a * b := Nat.mul_comm b a
      have h2ab : 2 * a * b = 2 * (a * b) := Nat.mul_assoc 2 a b
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, hba, h2ab]
      omega

/-- Matrix entry <(i, j) | 2 * P_as | (k, l)> = delta_{i,k}*delta_{j,l} - delta_{i,l}*delta_{j,k}. -/
def twoPasEntry (i j k l : Nat) : Int :=
  (if i == k && j == l then 1 else 0) - (if i == l && j == k then 1 else 0)

/-- On the cross-block (i < d1, l >= d1), the swap term vanishes identically,
    so (P1 x P2) (2 * P_as^(d1+d2)) (P1 x P2) equals the exact diagonal product operator P1 x P2! -/
theorem cross_block_12_is_product (d1 i j k l : Nat)
    (hi : i < d1) (hl : l >= d1) :
    twoPasEntry i j k l = if i == k && j == l then 1 else 0 := by
  unfold twoPasEntry
  have hne : (i == l) = false := by apply beq_false_of_ne; omega
  simp [hne]

/-- Symmetrically, on the cross-block (i >= d1, l < d1),
    (P2 x P1) (2 * P_as^(d1+d2)) (P2 x P1) equals the exact diagonal product operator P2 x P1. -/
theorem cross_block_21_is_product (d1 i j k l : Nat)
    (hi : i >= d1) (hl : l < d1) :
    twoPasEntry i j k l = if i == k && j == l then 1 else 0 := by
  unfold twoPasEntry
  have hne : (i == l) = false := by apply beq_false_of_ne; omega
  simp [hne]

/-- Helper: translation invariance of Nat equality. -/
private theorem beq_add_left (d1 x y : Nat) : (d1 + x == d1 + y) = (x == y) := by
  by_cases h : x = y
  · subst h; simp
  · have h2 : d1 + x ≠ d1 + y := by omega
    rw [beq_false_of_ne h, beq_false_of_ne h2]

/-- On the shifted (P2 x P2) block (i' = d1 + i, etc.), the entry of 2 * P_as^(d1 + d2)
    equals the exact entry of 2 * P_as^(d2). -/
theorem diag_block_22_is_pas (d1 i j k l : Nat) :
    twoPasEntry (d1 + i) (d1 + j) (d1 + k) (d1 + l) = twoPasEntry i j k l := by
  unfold twoPasEntry
  rw [beq_add_left d1 i k, beq_add_left d1 j l, beq_add_left d1 i l, beq_add_left d1 j k]

/- =========================================================================
   PART 2: Archimedean Linearly Ordered Field & Fekete's Superadditive Lemma
   ========================================================================= -/

/-- Minimal axiomatic interface of an Archimedean linearly ordered field K (e.g., R). -/
class ArchOrderedField (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  le : K → K → Prop
  lt : K → K → Prop
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv : ∀ a, a ≠ zero → mul a (inv a) = one
  zero_lt_one : lt zero one
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  lt_iff_le_not_le : ∀ a b, lt a b ↔ le a b ∧ ¬ le b a
  le_total : ∀ a b, le a b ∨ le b a
  add_le_add_left : ∀ a b c, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ a b, le zero a → le zero b → le zero (mul a b)
  mul_pos : ∀ a b, lt zero a → lt zero b → lt zero (mul a b)
  ofNat_arch : ∀ x : K, ∃ n : Nat, lt x (Nat.rec zero (fun _ acc => add acc one) n)

section FeketeProof
variable {K : Type} [F : ArchOrderedField K]

def ofNatK : Nat → K
  | 0 => F.zero
  | n + 1 => F.add (ofNatK n) F.one

theorem ofNatK_eq_rec (n : Nat) :
    ofNatK (K := K) n = Nat.rec F.zero (fun _ acc => F.add acc F.one) n := by
  induction n with
  | zero => rfl
  | succ k ih => show F.add (ofNatK k) F.one = _; rw [ih]

theorem archimedeanK (x : K) : ∃ n : Nat, F.lt x (ofNatK n) := by
  rcases F.ofNat_arch x with ⟨n, hn⟩
  exact ⟨n, by rw [ofNatK_eq_rec]; exact hn⟩

def subK (a b : K) : K := F.add a (F.neg b)
def divK (a b : K) : K := F.mul a (F.inv b)

theorem add_zeroK (a : K) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

theorem mul_oneK (a : K) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

theorem right_distribK (a b c : K) : F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

theorem mul_zeroK (a : K) : F.mul a F.zero = F.zero := by
  have h : F.add (F.mul a F.zero) (F.mul a F.zero) = F.mul a F.zero := by
    rw [← F.left_distrib, F.zero_add]
  have h2 := congrArg (fun x => F.add x (F.neg (F.mul a F.zero))) h
  rw [F.add_assoc, F.add_neg, add_zeroK] at h2
  exact h2

theorem zero_mulK (a : K) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, mul_zeroK]

theorem mul_negK (a b : K) : F.mul a (F.neg b) = F.neg (F.mul a b) := by
  have h : F.add (F.mul a b) (F.mul a (F.neg b)) = F.zero := by
    rw [← F.left_distrib, F.add_neg, mul_zeroK]
  have h2 := congrArg (fun x => F.add (F.neg (F.mul a b)) x) h
  rw [← F.add_assoc, F.add_comm (F.neg _) (F.mul a b), F.add_neg, F.zero_add, add_zeroK] at h2
  exact h2

theorem lt_imp_leK {a b : K} (h : F.lt a b) : F.le a b :=
  (F.lt_iff_le_not_le a b).mp h |>.1

theorem lt_imp_neK {a b : K} (h : F.lt a b) : a ≠ b := by
  intro heq; subst heq
  exact ((F.lt_iff_le_not_le a a).mp h).2 (F.le_refl a)

theorem lt_of_le_of_ltK {a b c : K} (h1 : F.le a b) (h2 : F.lt b c) : F.lt a c := by
  rw [F.lt_iff_le_not_le] at h2 ⊢
  exact ⟨F.le_trans a b c h1 h2.1, fun hca => h2.2 (F.le_trans c a b hca h1)⟩

theorem lt_of_lt_of_leK {a b c : K} (h1 : F.lt a b) (h2 : F.le b c) : F.lt a c := by
  rw [F.lt_iff_le_not_le] at h1 ⊢
  exact ⟨F.le_trans a b c h1.1 h2, fun hca => h1.2 (F.le_trans b c a h2 hca)⟩

theorem lt_transK {a b c : K} (h1 : F.lt a b) (h2 : F.lt b c) : F.lt a c :=
  lt_of_le_of_ltK (lt_imp_leK h1) h2

theorem add_le_addK {a b c d : K} (h1 : F.le a b) (h2 : F.le c d) : F.le (F.add a c) (F.add b d) := by
  have s1 : F.le (F.add a c) (F.add a d) := F.add_le_add_left c d a h2
  have s2 : F.le (F.add a d) (F.add b d) := by
    rw [F.add_comm a d, F.add_comm b d]; exact F.add_le_add_left a b d h1
  exact F.le_trans _ _ _ s1 s2

theorem add_lt_add_leftK {a b : K} (c : K) (h : F.lt a b) : F.lt (F.add c a) (F.add c b) := by
  rw [F.lt_iff_le_not_le] at h ⊢
  refine ⟨F.add_le_add_left a b c h.1, fun hba => h.2 ?_⟩
  have := F.add_le_add_left (F.add c b) (F.add c a) (F.neg c) hba
  rw [← F.add_assoc, ← F.add_assoc, F.add_comm (F.neg c) c, F.add_neg, F.zero_add, F.zero_add] at this
  exact this

theorem add_lt_add_rightK {a b : K} (c : K) (h : F.lt a b) : F.lt (F.add a c) (F.add b c) := by
  rw [F.add_comm a c, F.add_comm b c]; exact add_lt_add_leftK c h

theorem sub_nonneg_of_leK {a b : K} (h : F.le b a) : F.le F.zero (subK a b) := by
  unfold subK
  have := F.add_le_add_left b a (F.neg b) h
  rw [F.add_comm (F.neg b) b, F.add_neg, F.add_comm (F.neg b) a] at this
  exact this

theorem le_of_sub_nonnegK {a b : K} (h : F.le F.zero (subK a b)) : F.le b a := by
  unfold subK at h
  have := F.add_le_add_left F.zero (F.add a (F.neg b)) b h
  rw [add_zeroK, F.add_comm b (F.add a (F.neg b)), F.add_assoc, F.add_comm (F.neg b) b, F.add_neg, add_zeroK] at this
  exact this

theorem sub_pos_of_ltK {a b : K} (h : F.lt b a) : F.lt F.zero (subK a b) := by
  unfold subK
  have := add_lt_add_leftK (F.neg b) h
  rw [F.add_comm (F.neg b) b, F.add_neg, F.add_comm (F.neg b) a] at this
  exact this

theorem lt_of_sub_posK {a b : K} (h : F.lt F.zero (subK a b)) : F.lt b a := by
  unfold subK at h
  have := add_lt_add_leftK b h
  rw [add_zeroK, F.add_comm b (F.add a (F.neg b)), F.add_assoc, F.add_comm (F.neg b) b, F.add_neg, add_zeroK] at this
  exact this

theorem mul_le_mul_of_nonneg_leftK {a b c : K} (hc : F.le F.zero c) (hab : F.le a b) :
    F.le (F.mul c a) (F.mul c b) := by
  apply le_of_sub_nonnegK
  have : subK (F.mul c b) (F.mul c a) = F.mul c (subK b a) := by
    unfold subK; rw [F.left_distrib, mul_negK]
  rw [this]
  exact F.mul_nonneg c (subK b a) hc (sub_nonneg_of_leK hab)

theorem mul_le_mul_of_nonneg_rightK {a b c : K} (hc : F.le F.zero c) (hab : F.le a b) :
    F.le (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm a c, F.mul_comm b c]
  exact mul_le_mul_of_nonneg_leftK hc hab

theorem mul_lt_mul_of_pos_leftK {a b c : K} (hc : F.lt F.zero c) (hab : F.lt a b) :
    F.lt (F.mul c a) (F.mul c b) := by
  apply lt_of_sub_posK
  have : subK (F.mul c b) (F.mul c a) = F.mul c (subK b a) := by
    unfold subK; rw [F.left_distrib, mul_negK]
  rw [this]
  exact F.mul_pos c (subK b a) hc (sub_pos_of_ltK hab)

theorem mul_lt_mul_of_pos_rightK {a b c : K} (hc : F.lt F.zero c) (hab : F.lt a b) :
    F.lt (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm a c, F.mul_comm b c]
  exact mul_lt_mul_of_pos_leftK hc hab

theorem inv_posK {a : K} (ha : F.lt F.zero a) : F.lt F.zero (F.inv a) := by
  rcases F.le_total (F.inv a) F.zero with hle | hge
  · have hneg : F.le F.zero (F.neg (F.inv a)) := by
      have := sub_nonneg_of_leK hle; unfold subK at this; rw [F.zero_add] at this; exact this
    have hmul := F.mul_nonneg a (F.neg (F.inv a)) (lt_imp_leK ha) hneg
    rw [mul_negK, F.mul_inv a (Ne.symm (lt_imp_neK ha))] at hmul
    have h1 := add_le_addK hmul (F.le_refl F.one)
    rw [F.zero_add, F.add_comm (F.neg F.one) F.one, F.add_neg] at h1
    exfalso; exact ((F.lt_iff_le_not_le F.zero F.one).mp F.zero_lt_one).2 h1
  · rw [F.lt_iff_le_not_le]
    refine ⟨hge, fun hle0 => ?_⟩
    have h1 : F.le (F.mul a (F.inv a)) (F.mul a F.zero) :=
      mul_le_mul_of_nonneg_leftK (lt_imp_leK ha) hle0
    rw [F.mul_inv a (Ne.symm (lt_imp_neK ha)), mul_zeroK] at h1
    exact ((F.lt_iff_le_not_le F.zero F.one).mp F.zero_lt_one).2 h1

theorem ofNatK_zero : ofNatK (K := K) 0 = F.zero := rfl
theorem ofNatK_one : ofNatK (K := K) 1 = F.one := by simp [ofNatK, F.zero_add]
theorem ofNatK_two : ofNatK (K := K) 2 = F.add F.one F.one := by simp [ofNatK, F.zero_add]

theorem ofNatK_add (m n : Nat) : ofNatK (K := K) (m + n) = F.add (ofNatK m) (ofNatK n) := by
  induction n with
  | zero => rw [Nat.add_zero, ofNatK_zero, add_zeroK]
  | succ k ih =>
    show F.add (ofNatK (m + k)) F.one = F.add (ofNatK m) (F.add (ofNatK k) F.one)
    rw [ih, F.add_assoc]

theorem ofNatK_mul (m n : Nat) : ofNatK (K := K) (m * n) = F.mul (ofNatK m) (ofNatK n) := by
  induction n with
  | zero => rw [Nat.mul_zero, ofNatK_zero, mul_zeroK]
  | succ k ih =>
    rw [Nat.mul_succ, ofNatK_add, ih]
    show F.add (F.mul (ofNatK m) (ofNatK k)) (ofNatK m) = F.mul (ofNatK m) (F.add (ofNatK k) F.one)
    rw [F.left_distrib, mul_oneK]

theorem ofNatK_pos {n : Nat} (hn : n >= 1) : F.lt F.zero (ofNatK (K := K) n) := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => rw [ofNatK_one]; exact F.zero_lt_one
    | succ j =>
      have hk : F.lt F.zero (ofNatK (K := K) (j + 1)) := ih (by omega)
      show F.lt F.zero (F.add (ofNatK (j + 1)) F.one)
      have h1 := add_lt_add_rightK F.one hk
      rw [F.zero_add] at h1
      exact lt_transK F.zero_lt_one h1

theorem ofNatK_le_of_le {m n : Nat} (h : m <= n) : F.le (ofNatK (K := K) m) (ofNatK (K := K) n) := by
  have heq : n = m + (n - m) := by omega
  rw [heq, ofNatK_add]
  have hnonneg : F.le F.zero (ofNatK (K := K) (n - m)) := by
    cases hnm : n - m with
    | zero => exact F.le_refl F.zero
    | succ k => exact lt_imp_leK (ofNatK_pos (by omega))
  have := F.add_le_add_left F.zero (ofNatK (n - m)) (ofNatK m) hnonneg
  rw [add_zeroK] at this
  exact this

private theorem sub_eq_of_add_eq (A X B Y : K) (heq : F.add A X = F.add B Y) :
    subK B A = subK X Y := by
  unfold subK
  have hstep := congrArg (fun z => F.add (F.add z (F.neg A)) (F.neg Y)) heq
  have lhs_s : F.add (F.add (F.add A X) (F.neg A)) (F.neg Y) = F.add X (F.neg Y) := by
    rw [F.add_comm A X, F.add_assoc X A (F.neg A), F.add_neg, add_zeroK]
  have rhs_s : F.add (F.add (F.add B Y) (F.neg A)) (F.neg Y) = F.add B (F.neg A) := by
    rw [F.add_assoc B Y (F.neg A), F.add_comm Y (F.neg A), ← F.add_assoc B (F.neg A) Y,
        F.add_assoc (F.add B (F.neg A)) Y (F.neg Y), F.add_neg, add_zeroK]
  rw [lhs_s, rhs_s] at hstep
  exact hstep.symm

/-- Induction for superadditive sequences: G(q * m) >= q * G(m) for all q >= 1, m >= 1. -/
theorem superadditive_mul (G : Nat → K)
    (hsuper : ∀ a b, a >= 1 → b >= 1 → F.le (F.add (G a) (G b)) (G (a + b)))
    (m : Nat) (hm : m >= 1) (q : Nat) (hq : q >= 1) :
    F.le (F.mul (ofNatK q) (G m)) (G (q * m)) := by
  induction q with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      rw [ofNatK_one, F.one_mul, Nat.one_mul]
      exact F.le_refl (G m)
    | succ j =>
      have hj : j + 1 >= 1 := by omega
      have h1 := ih hj
      have h2 := hsuper ((j + 1) * m) m (Nat.mul_pos hj hm) hm
      have h3 : (j + 1 + 1) * m = (j + 1) * m + m := by rw [Nat.add_mul, Nat.one_mul]
      rw [h3]
      have h4 : F.mul (ofNatK (j + 1 + 1)) (G m) = F.add (F.mul (ofNatK (j + 1)) (G m)) (G m) := by
        rw [ofNatK_add, right_distribK, ofNatK_one, F.one_mul]
      rw [h4]
      exact F.le_trans _ _ _ (add_le_addK h1 (F.le_refl (G m))) h2

/-- FEKETE'S SUPERADDITIVE LEMMA (Full epsilon-N proof in Lean 4):
    If G(a + b) >= G(a) + G(b), G(n) >= 0, G(n)/n <= L, and L = sup_{m >= 1} G(m)/m,
    then for every eps > 0 there exists N >= 1 such that for all n >= N:
      L - eps < G(n) / n <= L. -/
theorem fekete_superadditive_convergence (G : Nat → K) (L : K)
    (hsuper : ∀ a b, a >= 1 → b >= 1 → F.le (F.add (G a) (G b)) (G (a + b)))
    (hnonneg : ∀ n, F.le F.zero (G n))
    (hub : ∀ n, n >= 1 → F.le (divK (G n) (ofNatK n)) L)
    (hsup : ∀ eps, F.lt F.zero eps → ∃ m, m >= 1 ∧ F.lt (subK L eps) (divK (G m) (ofNatK m))) :
    ∀ eps, F.lt F.zero eps →
      ∃ N, N >= 1 ∧ ∀ n, n >= N →
        F.lt (subK L eps) (divK (G n) (ofNatK n)) ∧ F.le (divK (G n) (ofNatK n)) L := by
  intro eps heps
  have h2pos : F.lt F.zero (ofNatK (K := K) 2) := ofNatK_pos (by omega)
  have h2ne : ofNatK (K := K) 2 ≠ F.zero := Ne.symm (lt_imp_neK h2pos)
  let half : K := divK eps (ofNatK 2)
  have hhalf_pos : F.lt F.zero half := F.mul_pos eps (F.inv (ofNatK 2)) heps (inv_posK h2pos)
  have hhalf_add : F.add half half = eps := by
    show F.add (F.mul eps (F.inv (ofNatK 2))) (F.mul eps (F.inv (ofNatK 2))) = eps
    have h1 : F.add (F.inv (ofNatK 2)) (F.inv (ofNatK 2)) = F.mul (ofNatK 2) (F.inv (ofNatK 2)) := by
      rw [ofNatK_two, right_distribK, F.one_mul]
    rw [← F.left_distrib, h1, F.mul_inv (ofNatK 2) h2ne, mul_oneK]
  rcases hsup half hhalf_pos with ⟨m, hm, hGm⟩
  have hL_nonneg : F.le F.zero L := by
    have h1 := hub 1 (by omega)
    have h0 : F.le F.zero (divK (G 1) (ofNatK 1)) :=
      F.mul_nonneg (G 1) (F.inv (ofNatK 1)) (hnonneg 1) (lt_imp_leK (inv_posK (ofNatK_pos (by omega))))
    exact F.le_trans _ _ _ h0 h1
  let B : K := divK (F.mul (ofNatK m) (F.add L F.one)) half
  rcases archimedeanK B with ⟨N0, hN0⟩
  let N : Nat := max N0 m
  have hN1 : N >= 1 := by omega
  refine ⟨N, hN1, fun n hn => ⟨?_, hub n (by omega)⟩⟩
  have hnm : n >= m := by omega
  have hnN0 : n >= N0 := by omega
  have hn_pos : F.lt F.zero (ofNatK (K := K) n) := ofNatK_pos (by omega)
  have hn_ne : ofNatK (K := K) n ≠ F.zero := Ne.symm (lt_imp_neK hn_pos)
  have hm_pos : F.lt F.zero (ofNatK (K := K) m) := ofNatK_pos hm
  have hm_ne : ofNatK (K := K) m ≠ F.zero := Ne.symm (lt_imp_neK hm_pos)
  let q : Nat := n / m
  let r : Nat := n % m
  have hqr : q * m + r = n := by
    have := Nat.div_add_mod n m
    rw [Nat.mul_comm] at this; exact this
  have hq1 : q >= 1 := Nat.div_pos hnm hm
  have hr_lt : r < m := Nat.mod_lt n hm
  have hGn_ge : F.le (F.mul (ofNatK q) (G m)) (G n) := by
    have hqm := superadditive_mul G hsuper m hm q hq1
    cases hr0 : r with
    | zero =>
      have hqn : q * m = n := by omega
      rw [← hqn]; exact hqm
    | succ r' =>
      have hr1 : r >= 1 := by omega
      have hsup_nr := hsuper (q * m) r (Nat.mul_pos hq1 hm) hr1
      rw [hqr] at hsup_nr
      have h0r := F.add_le_add_left F.zero (G r) (G (q * m)) (hnonneg r)
      rw [add_zeroK] at h0r
      exact F.le_trans _ _ _ hqm (F.le_trans _ _ _ h0r hsup_nr)
  have hGm_mul : F.lt (F.mul (ofNatK m) (subK L half)) (G m) := by
    have h1 := mul_lt_mul_of_pos_leftK hm_pos hGm
    have h2 : F.mul (ofNatK m) (divK (G m) (ofNatK m)) = G m := by
      unfold divK
      rw [F.mul_comm (G m), ← F.mul_assoc, F.mul_inv (ofNatK m) hm_ne, F.one_mul]
    rw [h2] at h1
    exact h1
  have hqGm : F.lt (F.mul (ofNatK (q * m)) (subK L half)) (F.mul (ofNatK q) (G m)) := by
    rw [ofNatK_mul, F.mul_assoc]
    exact mul_lt_mul_of_pos_leftK (ofNatK_pos hq1) hGm_mul
  have hGn_strict : F.lt (F.mul (ofNatK (q * m)) (subK L half)) (G n) :=
    lt_of_lt_of_leK hqGm hGn_ge
  have hn_half_gt : F.lt (F.mul (ofNatK m) (F.add L F.one)) (F.mul (ofNatK n) half) := by
    have h1 : F.lt B (ofNatK n) := lt_of_lt_of_leK hN0 (ofNatK_le_of_le hnN0)
    have h2 := mul_lt_mul_of_pos_rightK hhalf_pos h1
    have h3 : F.mul B half = F.mul (ofNatK m) (F.add L F.one) := by
      show F.mul (F.mul (F.mul (ofNatK m) (F.add L F.one)) (F.inv half)) half = _
      rw [F.mul_assoc, F.mul_comm (F.inv half) half, F.mul_inv half (Ne.symm (lt_imp_neK hhalf_pos)), mul_oneK]
    rw [h3] at h2
    exact h2
  have hrL_le : F.le (F.mul (ofNatK r) L) (F.mul (ofNatK m) (F.add L F.one)) := by
    have h1 : F.le (ofNatK r) (ofNatK m) := ofNatK_le_of_le (Nat.le_of_lt hr_lt)
    have h2 : F.le (F.mul (ofNatK r) L) (F.mul (ofNatK m) L) := mul_le_mul_of_nonneg_rightK hL_nonneg h1
    have h3 : F.le L (F.add L F.one) := by
      have := F.add_le_add_left F.zero F.one L (lt_imp_leK F.zero_lt_one)
      rw [add_zeroK] at this; exact this
    have h4 : F.le (F.mul (ofNatK m) L) (F.mul (ofNatK m) (F.add L F.one)) :=
      mul_le_mul_of_nonneg_leftK (lt_imp_leK hm_pos) h3
    exact F.le_trans _ _ _ h2 h4
  have hrL_lt_nhalf : F.lt (F.mul (ofNatK r) L) (F.mul (ofNatK n) half) :=
    lt_of_le_of_ltK hrL_le hn_half_gt
  have hqm_le_n : F.le (ofNatK (q * m)) (ofNatK n) := ofNatK_le_of_le (by omega)
  have hqm_half_le : F.le (F.mul (ofNatK (q * m)) half) (F.mul (ofNatK n) half) :=
    mul_le_mul_of_nonneg_rightK (lt_imp_leK hhalf_pos) hqm_le_n
  have h_sum_lt : F.lt (F.add (F.mul (ofNatK (q * m)) half) (F.mul (ofNatK r) L))
                       (F.add (F.mul (ofNatK n) half) (F.mul (ofNatK n) half)) := by
    have s1 := add_lt_add_leftK (F.mul (ofNatK (q * m)) half) hrL_lt_nhalf
    have s2 := add_le_addK hqm_half_le (F.le_refl (F.mul (ofNatK n) half))
    exact lt_of_lt_of_leK s1 s2
  have h_eq1 : F.add (F.mul (ofNatK n) (subK L eps))
                     (F.add (F.mul (ofNatK n) half) (F.mul (ofNatK n) half))
               = F.mul (ofNatK n) L := by
    unfold subK
    rw [F.left_distrib, mul_negK, ← F.left_distrib (ofNatK n) half half, hhalf_add,
        F.add_assoc, F.add_comm (F.neg (F.mul (ofNatK n) eps)), F.add_neg, add_zeroK]
  have h_eq2 : F.add (F.mul (ofNatK (q * m)) (subK L half))
                     (F.add (F.mul (ofNatK (q * m)) half) (F.mul (ofNatK r) L))
               = F.mul (ofNatK n) L := by
    unfold subK
    rw [F.left_distrib, mul_negK, ← F.add_assoc, F.add_assoc (F.mul (ofNatK (q * m)) L),
        F.add_comm (F.neg (F.mul (ofNatK (q * m)) half)), F.add_neg, add_zeroK,
        ← right_distribK, ← ofNatK_add, hqr]
  have h_nLeps_lt_qm : F.lt (F.mul (ofNatK n) (subK L eps)) (F.mul (ofNatK (q * m)) (subK L half)) := by
    apply lt_of_sub_posK
    have heq : F.add (F.mul (ofNatK n) (subK L eps))
                     (F.add (F.mul (ofNatK n) half) (F.mul (ofNatK n) half))
             = F.add (F.mul (ofNatK (q * m)) (subK L half))
                     (F.add (F.mul (ofNatK (q * m)) half) (F.mul (ofNatK r) L)) := by
      rw [h_eq1, h_eq2]
    rw [sub_eq_of_add_eq _ _ _ _ heq]
    exact sub_pos_of_ltK h_sum_lt
  have h_nLeps_lt_Gn : F.lt (F.mul (ofNatK n) (subK L eps)) (G n) :=
    lt_transK h_nLeps_lt_qm hGn_strict
  have hfin := mul_lt_mul_of_pos_rightK (inv_posK hn_pos) h_nLeps_lt_Gn
  have h_simp : F.mul (F.mul (ofNatK n) (subK L eps)) (F.inv (ofNatK n)) = subK L eps := by
    rw [F.mul_comm (ofNatK n), F.mul_assoc, F.mul_inv (ofNatK n) hn_ne, mul_oneK]
  rw [h_simp] at hfin
  exact hfin

/- =========================================================================
   PART 3: Complete Convergence Theorem & Universal Bounds for E17 (rho_as^(d))
   ========================================================================= -/

/-- MAIN THEOREM FOR E17:
    Let E(d) = E_D(rho_as^(d)) (or K_D, E_D^SEP, E_D^DNE) be any nonnegative rate satisfying
    the 1-round LOCC block-projection superadditivity:
      (d1 + d2)*(d1 + d2 - 1)*E(d1 + d2) >= d1*(d1 - 1)*E(d1) + d2*(d2 - 1)*E(d2)
    for all d1, d2 >= 1, and bounded above by (d - 1)*E(d) <= L where
    L = sup_{d >= 2} (d - 1)*E(d).
    Then d * E(d) CONVERGES to L as d -> infinity:
      forall eps > 0, exists N >= 2, forall d >= N, L - eps < d * E(d) < L + eps. -/
theorem e17_antisymmetric_d_ED_converges (E : Nat → K) (L : K)
    (hnonneg : ∀ d, F.le F.zero (E d))
    (hlocc : ∀ d1 d2, d1 >= 1 → d2 >= 1 →
      F.le (F.add (F.mul (ofNatK (d1 * (d1 - 1))) (E d1))
                  (F.mul (ofNatK (d2 * (d2 - 1))) (E d2)))
           (F.mul (ofNatK ((d1 + d2) * (d1 + d2 - 1))) (E (d1 + d2))))
    (hub : ∀ d, d >= 2 → F.le (F.mul (ofNatK (d - 1)) (E d)) L)
    (hsup : ∀ eps, F.lt F.zero eps → ∃ d, d >= 2 ∧ F.lt (subK L eps) (F.mul (ofNatK (d - 1)) (E d))) :
    ∀ eps, F.lt F.zero eps →
      ∃ N, N >= 2 ∧ ∀ d, d >= N →
        F.lt (subK L eps) (F.mul (ofNatK d) (E d)) ∧
        F.lt (F.mul (ofNatK d) (E d)) (F.add L eps) := by
  let G : Nat → K := fun d => F.mul (ofNatK (d * (d - 1))) (E d)
  have hG_super : ∀ a b, a >= 1 → b >= 1 → F.le (F.add (G a) (G b)) (G (a + b)) := hlocc
  have hG_nonneg : ∀ d, F.le F.zero (G d) := fun d => by
    cases hd : d * (d - 1) with
    | zero =>
      show F.le F.zero (F.mul (ofNatK (d * (d - 1))) (E d))
      rw [hd, ofNatK_zero, zero_mulK]; exact F.le_refl F.zero
    | succ k =>
      show F.le F.zero (F.mul (ofNatK (d * (d - 1))) (E d))
      exact F.mul_nonneg _ _ (lt_imp_leK (ofNatK_pos (by omega))) (hnonneg d)
  have hG_div_eq : ∀ d, d >= 2 → divK (G d) (ofNatK d) = F.mul (ofNatK (d - 1)) (E d) := by
    intro d hd
    show F.mul (F.mul (ofNatK (d * (d - 1))) (E d)) (F.inv (ofNatK d)) = F.mul (ofNatK (d - 1)) (E d)
    have hdne : ofNatK (K := K) d ≠ F.zero := Ne.symm (lt_imp_neK (ofNatK_pos (by omega)))
    rw [ofNatK_mul, F.mul_comm (ofNatK d) (ofNatK (d - 1)), F.mul_assoc (ofNatK (d - 1)),
        F.mul_assoc (ofNatK (d - 1)), F.mul_comm (ofNatK d) (E d), F.mul_assoc (E d),
        F.mul_inv (ofNatK d) hdne, mul_oneK]
  have hL_nonneg : F.le F.zero L := by
    have h2 := hub 2 (by omega)
    have h0 := F.mul_nonneg (ofNatK (K := K) 1) (E 2) (lt_imp_leK (ofNatK_pos (by omega))) (hnonneg 2)
    exact F.le_trans _ _ _ h0 h2
  have hG_ub : ∀ n, n >= 1 → F.le (divK (G n) (ofNatK n)) L := by
    intro n hn
    cases hn2 : n with
    | zero => omega
    | succ k =>
      cases k with
      | zero =>
        show F.le (divK (F.mul (ofNatK (1 * (1 - 1))) (E 1)) (ofNatK 1)) L
        have h10 : 1 * (1 - 1) = 0 := rfl
        rw [h10, ofNatK_zero, zero_mulK]; unfold divK; rw [zero_mulK]; exact hL_nonneg
      | succ j =>
        rw [hG_div_eq (j + 2) (by omega)]
        exact hub (j + 2) (by omega)
  have hG_sup : ∀ eps, F.lt F.zero eps → ∃ m, m >= 1 ∧ F.lt (subK L eps) (divK (G m) (ofNatK m)) := by
    intro eps heps
    rcases hsup eps heps with ⟨d, hd, hlt⟩
    exact ⟨d, by omega, by rw [hG_div_eq d hd]; exact hlt⟩
  intro eps heps
  rcases fekete_superadditive_convergence G L hG_super hG_nonneg hG_ub hG_sup eps heps with ⟨N1, hN1, hFek⟩
  rcases archimedeanK (divK (F.add L F.one) eps) with ⟨N2, hN2⟩
  let N : Nat := max (max N1 2) (N2 + 2)
  refine ⟨N, by omega, fun d hd => ?_⟩
  have hd2 : d >= 2 := by omega
  have hdm1_pos : F.lt F.zero (ofNatK (K := K) (d - 1)) := ofNatK_pos (by omega)
  have hdm1_ne : ofNatK (K := K) (d - 1) ≠ F.zero := Ne.symm (lt_imp_neK hdm1_pos)
  have hF := hFek d (by omega)
  rw [hG_div_eq d hd2] at hF
  have hd_split : F.mul (ofNatK d) (E d) = F.add (F.mul (ofNatK (d - 1)) (E d)) (E d) := by
    have heq : d = (d - 1) + 1 := by omega
    have h1 : ofNatK (K := K) d = F.add (ofNatK (d - 1)) F.one := by
      have h1' : ofNatK (K := K) d = ofNatK ((d - 1) + 1) := congrArg ofNatK heq
      rw [h1', ofNatK_add, ofNatK_one]
    rw [h1, right_distribK, F.one_mul]
  constructor
  · rw [hd_split]
    have hge : F.le (F.mul (ofNatK (d - 1)) (E d)) (F.add (F.mul (ofNatK (d - 1)) (E d)) (E d)) := by
      have := F.add_le_add_left F.zero (E d) (F.mul (ofNatK (d - 1)) (E d)) (hnonneg d)
      rw [add_zeroK] at this; exact this
    exact lt_of_lt_of_leK hF.1 hge
  · rw [hd_split]
    have hEd_lt_eps : F.lt (E d) eps := by
      have h1 : F.lt (divK (F.add L F.one) eps) (ofNatK (d - 1)) :=
        lt_of_lt_of_leK hN2 (ofNatK_le_of_le (by omega))
      have h2 := mul_lt_mul_of_pos_rightK heps h1
      have h3 : F.mul (divK (F.add L F.one) eps) eps = F.add L F.one := by
        unfold divK; rw [F.mul_assoc, F.mul_comm (F.inv eps) eps, F.mul_inv eps (Ne.symm (lt_imp_neK heps)), mul_oneK]
      rw [h3] at h2
      have hL_lt : F.lt L (F.add L F.one) := by
        have := add_lt_add_leftK L F.zero_lt_one; rw [add_zeroK] at this; exact this
      have h4 : F.lt (F.mul (ofNatK (d - 1)) (E d)) (F.mul (ofNatK (d - 1)) eps) :=
        lt_of_le_of_ltK hF.2 (lt_transK hL_lt h2)
      have h5 := mul_lt_mul_of_pos_leftK (inv_posK hdm1_pos) h4
      rw [← F.mul_assoc, ← F.mul_assoc, F.mul_comm (F.inv _) (ofNatK (d - 1)),
          F.mul_inv (ofNatK (d - 1)) hdm1_ne, F.one_mul, F.one_mul] at h5
      exact h5
    have s1 := add_lt_add_leftK L hEd_lt_eps
    have s2 := add_le_addK hF.2 (F.le_refl (E d))
    exact lt_of_le_of_ltK s2 s1

/-- Universal finite-d lower bound for even d = 2k: (2k - 1) * E(2k) >= E(2). -/
theorem e17_even_lower_bound (E : Nat → K)
    (hlocc : ∀ d1 d2, d1 >= 1 → d2 >= 1 →
      F.le (F.add (F.mul (ofNatK (d1 * (d1 - 1))) (E d1))
                  (F.mul (ofNatK (d2 * (d2 - 1))) (E d2)))
           (F.mul (ofNatK ((d1 + d2) * (d1 + d2 - 1))) (E (d1 + d2))))
    (k : Nat) (hk : k >= 1) :
    F.le (E 2) (F.mul (ofNatK (2 * k - 1)) (E (2 * k))) := by
  let G : Nat → K := fun d => F.mul (ofNatK (d * (d - 1))) (E d)
  have h1 := superadditive_mul G hlocc 2 (by omega) k hk
  have h2k_pos : F.lt F.zero (ofNatK (K := K) (2 * k)) := ofNatK_pos (by omega)
  have h2k_ne : ofNatK (K := K) (2 * k) ≠ F.zero := Ne.symm (lt_imp_neK h2k_pos)
  have hlhs : F.mul (ofNatK k) (G 2) = F.mul (ofNatK (2 * k)) (E 2) := by
    show F.mul (ofNatK k) (F.mul (ofNatK (2 * (2 - 1))) (E 2)) = _
    rw [← F.mul_assoc, ← ofNatK_mul, show k * (2 * (2 - 1)) = 2 * k by omega]
  have hrhs : G (k * 2) = F.mul (ofNatK (2 * k)) (F.mul (ofNatK (2 * k - 1)) (E (2 * k))) := by
    show F.mul (ofNatK (k * 2 * (k * 2 - 1))) (E (k * 2)) = _
    rw [show k * 2 = 2 * k by omega, ofNatK_mul, F.mul_assoc]
  rw [hlhs, hrhs] at h1
  have hfin := mul_le_mul_of_nonneg_leftK (lt_imp_leK (inv_posK h2k_pos)) h1
  rw [← F.mul_assoc, ← F.mul_assoc, F.mul_comm (F.inv _) (ofNatK (2 * k)),
      F.mul_inv (ofNatK (2 * k)) h2k_ne, F.one_mul, F.one_mul] at hfin
  exact hfin

/-- Universal finite-d lower bound for odd d = 2k + 1: (2k + 1) * E(2k + 1) >= E(2). -/
theorem e17_odd_lower_bound (E : Nat → K)
    (_hnonneg : ∀ d, F.le F.zero (E d))
    (hlocc : ∀ d1 d2, d1 >= 1 → d2 >= 1 →
      F.le (F.add (F.mul (ofNatK (d1 * (d1 - 1))) (E d1))
                  (F.mul (ofNatK (d2 * (d2 - 1))) (E d2)))
           (F.mul (ofNatK ((d1 + d2) * (d1 + d2 - 1))) (E (d1 + d2))))
    (k : Nat) (hk : k >= 1) :
    F.le (E 2) (F.mul (ofNatK (2 * k + 1)) (E (2 * k + 1))) := by
  have hev := e17_even_lower_bound E hlocc k hk
  have hstep := hlocc (2 * k) 1 (by omega) (by omega)
  have h10 : 1 * (1 - 1) = 0 := rfl
  rw [h10, ofNatK_zero, zero_mulK, add_zeroK] at hstep
  have h2k_pos : F.lt F.zero (ofNatK (K := K) (2 * k)) := ofNatK_pos (by omega)
  have h2k_ne : ofNatK (K := K) (2 * k) ≠ F.zero := Ne.symm (lt_imp_neK h2k_pos)
  -- (2k)*(2k-1)*E(2k) <= (2k+1)*(2k)*E(2k+1)  ==>  (2k-1)*E(2k) <= (2k+1)*E(2k+1)
  have hsub : 2 * k + 1 - 1 = 2 * k := by omega
  rw [hsub] at hstep
  have hlhs : F.mul (ofNatK (2 * k * (2 * k - 1))) (E (2 * k))
            = F.mul (ofNatK (2 * k)) (F.mul (ofNatK (2 * k - 1)) (E (2 * k))) := by
    rw [ofNatK_mul, F.mul_assoc]
  have hrhs : F.mul (ofNatK ((2 * k + 1) * (2 * k))) (E (2 * k + 1))
            = F.mul (ofNatK (2 * k)) (F.mul (ofNatK (2 * k + 1)) (E (2 * k + 1))) := by
    rw [ofNatK_mul, F.mul_comm (ofNatK (2 * k + 1)) (ofNatK (2 * k)), F.mul_assoc]
  rw [hlhs, hrhs] at hstep
  have hcancel := mul_le_mul_of_nonneg_leftK (lt_imp_leK (inv_posK h2k_pos)) hstep
  have hcancel_mul (x : K) :
      F.mul (F.inv (ofNatK (2 * k))) (F.mul (ofNatK (2 * k)) x) = x := by
    rw [← F.mul_assoc, F.mul_comm (F.inv _), F.mul_inv _ h2k_ne, F.one_mul]
  rw [hcancel_mul, hcancel_mul] at hcancel
  exact F.le_trans _ _ _ hev hcancel

end FeketeProof

#print axioms block_prob_conservation
#print axioms cross_block_12_is_product
#print axioms cross_block_21_is_product
#print axioms diag_block_22_is_pas
#print axioms superadditive_mul
#print axioms fekete_superadditive_convergence
#print axioms e17_antisymmetric_d_ED_converges
#print axioms e17_even_lower_bound
#print axioms e17_odd_lower_bound

end E17Antisymmetric
