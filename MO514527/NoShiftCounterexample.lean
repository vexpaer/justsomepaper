module
/-
  MO514527.NoShiftCounterexample
  Pillar 4 of the resolution of MathOverflow 514527:
  Sharp Counterexample — A Traced Distributive SMC with Finite Biproducts and
  Absorbing Zero Object Whose Int(C) Has NO Binary Products, Coproducts, or Biproducts!

  Construction:
  Let C_no_shift ⊂ FinVect_{F_2}^Z be the full sub-SMC of finitely supported N-graded
  finite-dimensional F_2-vector spaces X = ⊕_{i ≥ 0} X_i such that either X = 0 or X_0 ≠ 0
  (so C_no_shift contains no nontrivial invertible degree shifts k[n] for n ≥ 1).
  - C_no_shift is closed under 0, ⊕, ⊗, contains I = k[0], and inherits the graded trace.
  - Int(C_no_shift) embeds fully faithfully into FinVect_{F_2}^Z via (A+, A-) ↦ A+ ⊗ (A-)^*,
    and has zero object (0, 0).
  - Yet the pair A = (k[0] ⊕ k[1], k[0]) and B = (k[0], k[0]^2 ⊕ k[1]) has NO binary
    product (and dually A^*, B^* have NO binary coproduct) in Int(C_no_shift), proved via
    exact F_2-hom cardinality probes on X = (k[0] ⊕ k[n], k[0]) and (k[0], k[0] ⊕ k[n])
    combined with the primality of dim(A ⊕ B) = 1 + 3 + 1 = 5!
-/
public import MO514527.Basic

@[expose] public section

namespace MO514527

section NoShiftCounterexample

/-! ### 1. Finite-Support N-Graded Dimension Vectors & No-Shift Closure -/

def polyAt (p : List Nat) (i : Nat) : Nat := p.getD i 0

def polySum : List Nat → Nat
  | [] => 0
  | x :: xs => x + polySum xs

theorem polyAt_le_polySum : ∀ (p : List Nat) (i : Nat), polyAt p i ≤ polySum p
  | [], _ => Nat.zero_le 0
  | x :: xs, 0 => by simp [polyAt, polySum]
  | x :: xs, i + 1 => by
      have ih := polyAt_le_polySum xs i
      simp only [polyAt, List.getD_cons_succ, polySum] at ih ⊢
      omega

theorem polyAt_eq_zero_of_ge_length : ∀ (p : List Nat) (i : Nat), p.length ≤ i → polyAt p i = 0
  | [], _, _ => rfl
  | _ :: xs, 0, h => by simp at h
  | _ :: xs, i + 1, h => by
      simp only [polyAt, List.getD_cons_succ]
      exact polyAt_eq_zero_of_ge_length xs i (by simp at h; omega)

theorem polyAt_pos_eq_zero_of_sum_one : ∀ (p : List Nat),
    polyAt p 0 ≥ 1 → polySum p = 1 → ∀ i ≥ 1, polyAt p i = 0
  | [], h0, _, _, _ => by simp [polyAt] at h0
  | x :: xs, h0, hsum, i, hi => by
      simp only [polyAt, List.getD_cons_zero] at h0
      simp only [polySum] at hsum
      have hxs : polySum xs = 0 := by omega
      cases i with
      | zero => omega
      | succ j =>
        have hle := polyAt_le_polySum xs j
        have hle' : xs.getD j 0 ≤ polySum xs := hle
        simp only [polyAt, List.getD_cons_succ]
        omega

def IsNoShift (p : List Nat) : Prop :=
  polySum p = 0 ∨ polyAt p 0 ≥ 1

def polyAdd : List Nat → List Nat → List Nat
  | [], q => q
  | p, [] => p
  | x :: xs, y :: ys => (x + y) :: polyAdd xs ys

theorem polyAt_polyAdd : ∀ (p q : List Nat) (i : Nat),
    polyAt (polyAdd p q) i = polyAt p i + polyAt q i
  | [], q, i => by simp [polyAdd, polyAt]
  | p, [], i => by cases p <;> simp [polyAdd, polyAt]
  | x :: xs, y :: ys, 0 => by simp [polyAdd, polyAt]
  | x :: xs, y :: ys, i + 1 => by
      simp only [polyAdd, polyAt, List.getD_cons_succ]
      exact polyAt_polyAdd xs ys i

theorem polySum_polyAdd : ∀ (p q : List Nat), polySum (polyAdd p q) = polySum p + polySum q
  | [], q => by simp [polyAdd, polySum]
  | p, [] => by cases p <;> simp [polyAdd, polySum]
  | x :: xs, y :: ys => by
      simp only [polyAdd, polySum, polySum_polyAdd xs ys]; omega

theorem noShift_zero : IsNoShift [] := Or.inl rfl
theorem noShift_unit : IsNoShift [1] := Or.inr (by decide)

theorem noShift_add {p q : List Nat} (hp : IsNoShift p) (hq : IsNoShift q) :
    IsNoShift (polyAdd p q) := by
  rcases hp with hp | hp
  · rcases hq with hq | hq
    · left; rw [polySum_polyAdd, hp, hq]
    · right; rw [polyAt_polyAdd]; omega
  · right; rw [polyAt_polyAdd]; omega

theorem noShift_tens_deg0 {p q : List Nat} (hp : IsNoShift p) (hq : IsNoShift q) :
    polySum p * polySum q = 0 ∨ polyAt p 0 * polyAt q 0 ≥ 1 := by
  rcases hp with hp | hp
  · left; rw [hp, Nat.zero_mul]
  · rcases hq with hq | hq
    · left; rw [hq, Nat.mul_zero]
    · right; exact Nat.mul_pos hp hq

structure NoShiftObj where
  dims : List Nat
  noShift : IsNoShift dims

abbrev IntNoShiftObj := NoShiftObj × NoShiftObj

/-! ### 2. The Graded Dimension `phiDim(A+, A-, k) = dim((A+ ⊗ (A-)^*)_k)` -/

def sumFin : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumFin n f + f n

theorem sumFin_add (n : Nat) (f g : Nat → Nat) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumFin, ih]; omega

theorem sumFin_mul_const (n : Nat) (f : Nat → Nat) (c : Nat) :
    sumFin n (fun i => f i * c) = sumFin n f * c := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih => simp only [sumFin, ih, Nat.add_mul]

theorem sumFin_const_mul (n : Nat) (c : Nat) (f : Nat → Nat) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih => simp only [sumFin, ih, Nat.mul_add]

theorem sumFin_zero (n : Nat) : sumFin n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumFin, ih]

theorem sumFin_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i < n, f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumFin_succ_head (m : Nat) (f : Nat → Nat) :
    sumFin (m + 1) f = f 0 + sumFin m (fun i => f (i + 1)) := by
  induction m with
  | zero => simp [sumFin]
  | succ k ih =>
    change sumFin (k + 1) f + f (k + 1) = f 0 + (sumFin k (fun i => f (i + 1)) + f (k + 1))
    rw [ih]; omega

theorem sumFin_pad (m n : Nat) (f : Nat → Nat) (hmn : m ≤ n) (h0 : ∀ i ≥ m, f i = 0) :
    sumFin m f = sumFin n f := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    rw [hm]
  | succ r ihr =>
    by_cases hmr : m ≤ r
    · simp only [sumFin, h0 r hmr, Nat.add_zero]
      exact ihr hmr
    · have hm : m = r + 1 := by omega
      rw [hm]

theorem sumFin_shift (m j : Nat) (g : Nat → Nat) :
    sumFin m (fun i => if j ≤ i then g i else 0) =
    sumFin (m - j) (fun d => g (j + d)) := by
  induction m with
  | zero => simp [sumFin]
  | succ k ih =>
    by_cases hjk : j ≤ k
    · have hsub : k + 1 - j = (k - j) + 1 := by omega
      have hadd : j + (k - j) = k := by omega
      rw [hsub]
      simp only [sumFin, hjk, ↓reduceIte, hadd, ih]
    · have hsub1 : k + 1 - j = 0 := by omega
      have hsub2 : k - j = 0 := by omega
      rw [hsub1]
      simp only [sumFin, hjk, ↓reduceIte, Nat.add_zero, ih, hsub2]

theorem sumFin_polyAt (p : List Nat) : sumFin p.length (fun i => polyAt p i) = polySum p := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons, polySum]
    rw [sumFin_succ_head]
    have hrest : sumFin xs.length (fun i => polyAt (x :: xs) (i + 1)) =
                 sumFin xs.length (fun i => polyAt xs i) :=
      sumFin_congr fun i _ => rfl
    rw [hrest, ih]
    rfl

/-- Exact dimension of `Phi(A+, A-) = A+ ⊗ (A-)^*` in integer degree `k : Int`. -/
def phiDim (Ap Am : List Nat) : Int → Nat
  | Int.ofNat d => sumFin Am.length (fun j => polyAt Ap (j + d) * polyAt Am j)
  | Int.negSucc d => sumFin Ap.length (fun i => polyAt Ap i * polyAt Am (i + (d + 1)))

/-- Total dimension of `Phi(A+, A-)` summed over `-Am.length ≤ k ≤ Ap.length` equals
    `polySum Ap * polySum Am`! -/
theorem phiDim_total_sum (Ap Am : List Nat) :
    sumFin (Ap.length + 1) (fun d => phiDim Ap Am (Int.ofNat d)) +
    sumFin Am.length (fun d => phiDim Ap Am (Int.negSucc d)) =
    polySum Ap * polySum Am := by
  have hswap : ∀ (m n : Nat) (f : Nat → Nat → Nat),
      sumFin m (fun a => sumFin n (fun b => f a b)) =
      sumFin n (fun b => sumFin m (fun a => f a b)) := by
    intro m n f
    induction m with
    | zero => simp [sumFin, sumFin_zero]
    | succ k ih => simp only [sumFin, ih, ← sumFin_add]
  have hpos : sumFin (Ap.length + 1) (fun d => phiDim Ap Am (Int.ofNat d)) =
      sumFin Am.length (fun j => sumFin (Ap.length + 1) (fun d => polyAt Ap (j + d) * polyAt Am j)) :=
    hswap (Ap.length + 1) Am.length (fun d j => polyAt Ap (j + d) * polyAt Am j)
  have hneg : sumFin Am.length (fun d => phiDim Ap Am (Int.negSucc d)) =
      sumFin Ap.length (fun i => sumFin Am.length (fun d => polyAt Ap i * polyAt Am (i + (d + 1)))) :=
    hswap Am.length Ap.length (fun d i => polyAt Ap i * polyAt Am (i + (d + 1)))
  have hpos_ind : ∀ j,
      sumFin (Ap.length + 1) (fun d => polyAt Ap (j + d) * polyAt Am j) =
      sumFin Ap.length (fun i => if j ≤ i then polyAt Ap i * polyAt Am j else 0) := by
    intro j
    rw [sumFin_shift]
    symm
    exact sumFin_pad (Ap.length - j) (Ap.length + 1) (fun d => polyAt Ap (j + d) * polyAt Am j)
      (by omega) (fun d hd => by rw [polyAt_eq_zero_of_ge_length Ap (j + d) (by omega), Nat.zero_mul])
  have hneg_ind : ∀ i,
      sumFin Am.length (fun d => polyAt Ap i * polyAt Am (i + (d + 1))) =
      sumFin Am.length (fun j => if i < j then polyAt Ap i * polyAt Am j else 0) := by
    intro i
    have hEq : sumFin Am.length (fun j => if i < j then polyAt Ap i * polyAt Am j else 0) =
               sumFin Am.length (fun j => if i + 1 ≤ j then polyAt Ap i * polyAt Am j else 0) :=
      sumFin_congr fun j _ => by
        by_cases h : i < j
        · have h' : i + 1 ≤ j := by omega
          simp [h, h']
        · have h' : ¬ (i + 1 ≤ j) := by omega
          simp [h, h']
    rw [hEq, sumFin_shift]
    have hpad := sumFin_pad (Am.length - (i + 1)) Am.length
      (fun d => polyAt Ap i * polyAt Am (i + 1 + d)) (by omega)
      (fun d hd => by rw [polyAt_eq_zero_of_ge_length Am (i + 1 + d) (by omega), Nat.mul_zero])
    rw [hpad]
    exact sumFin_congr fun d _ => by congr 2; omega
  rw [hpos, hneg, sumFin_congr (fun j _ => hpos_ind j), hswap Am.length Ap.length,
      sumFin_congr (fun i _ => hneg_ind i), ← sumFin_add]
  have hcomb : ∀ i,
      sumFin Am.length (fun j => if j ≤ i then polyAt Ap i * polyAt Am j else 0) +
      sumFin Am.length (fun j => if i < j then polyAt Ap i * polyAt Am j else 0) =
      polyAt Ap i * polySum Am := by
    intro i
    rw [← sumFin_add]
    have htot : sumFin Am.length (fun j =>
        (if j ≤ i then polyAt Ap i * polyAt Am j else 0) +
        (if i < j then polyAt Ap i * polyAt Am j else 0)) =
        sumFin Am.length (fun j => polyAt Ap i * polyAt Am j) := by
      apply sumFin_congr; intro j _
      by_cases h : j ≤ i
      · have h2 : ¬ (i < j) := by omega
        simp [h, h2]
      · have h2 : i < j := by omega
        simp [h, h2]
    rw [htot, sumFin_const_mul, sumFin_polyAt]
  rw [sumFin_congr (fun i _ => hcomb i), sumFin_mul_const, sumFin_polyAt]

/-! ### 3. Concrete Category `IntNoShiftCat` (Full Subcategory of `FinVect_{F_2}^Z`) -/

def f2Dot : {m : Nat} → (Fin m → Bool) → (Fin m → Bool) → Bool
  | 0, _, _ => false
  | _ + 1, u, v => xor (u ⟨0, Nat.zero_lt_succ _⟩ && v ⟨0, Nat.zero_lt_succ _⟩)
                       (f2Dot (fun i => u i.succ) (fun i => v i.succ))

theorem f2Dot_false_left : ∀ {m : Nat} (v : Fin m → Bool), f2Dot (fun _ => false) v = false
  | 0, _ => rfl
  | _ + 1, v => by simp [f2Dot, f2Dot_false_left]

theorem f2Dot_false_right : ∀ {m : Nat} (u : Fin m → Bool), f2Dot u (fun _ => false) = false
  | 0, _ => rfl
  | _ + 1, u => by simp [f2Dot, f2Dot_false_right]

theorem f2Dot_xor_left : ∀ {m : Nat} (u1 u2 v : Fin m → Bool),
    f2Dot (fun i => xor (u1 i) (u2 i)) v = xor (f2Dot u1 v) (f2Dot u2 v)
  | 0, _, _, _ => rfl
  | _ + 1, u1, u2, v => by
    simp only [f2Dot, f2Dot_xor_left]
    cases u1 ⟨0, Nat.zero_lt_succ _⟩ <;> cases u2 ⟨0, Nat.zero_lt_succ _⟩ <;>
    cases v ⟨0, Nat.zero_lt_succ _⟩ <;> cases f2Dot (fun i => u1 i.succ) (fun i => v i.succ) <;>
    cases f2Dot (fun i => u2 i.succ) (fun i => v i.succ) <;> rfl

theorem f2Dot_delta_left : ∀ {m : Nat} (a : Fin m) (v : Fin m → Bool),
    f2Dot (fun i => decide (a = i)) v = v a
  | 0, a, _ => Fin.elim0 a
  | m + 1, ⟨0, _⟩, v => by
    simp only [f2Dot, decide_true, Bool.true_and]
    have h0 : (fun i : Fin m => decide ((⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) = i.succ)) =
              (fun _ => false) := by
      funext i; simp [Fin.ext_iff]
    rw [h0, f2Dot_false_left, Bool.xor_false]
  | m + 1, ⟨a + 1, ha⟩, v => by
    simp only [f2Dot]
    have hne : decide ((⟨a + 1, ha⟩ : Fin (m + 1)) = ⟨0, Nat.zero_lt_succ m⟩) = false := by
      simp [Fin.ext_iff]
    rw [hne, Bool.false_and, Bool.false_xor]
    have hsucc : (fun i : Fin m => decide ((⟨a + 1, ha⟩ : Fin (m + 1)) = i.succ)) =
                 (fun i : Fin m => decide ((⟨a, Nat.lt_of_succ_lt_succ ha⟩ : Fin m) = i)) := by
      funext i; simp [Fin.ext_iff]
    rw [hsucc]
    exact f2Dot_delta_left ⟨a, Nat.lt_of_succ_lt_succ ha⟩ (fun i => v i.succ)

theorem f2Dot_delta_right : ∀ {m : Nat} (u : Fin m → Bool) (b : Fin m),
    f2Dot u (fun i => decide (i = b)) = u b
  | 0, _, b => Fin.elim0 b
  | m + 1, u, ⟨0, _⟩ => by
    simp only [f2Dot, decide_true, Bool.and_true]
    have h0 : (fun i : Fin m => decide (i.succ = (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)))) =
              (fun _ => false) := by
      funext i; simp [Fin.ext_iff]
    rw [h0, f2Dot_false_right, Bool.xor_false]
  | m + 1, u, ⟨b + 1, hb⟩ => by
    simp only [f2Dot]
    have hne : decide ((⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) = ⟨b + 1, hb⟩) = false := by
      simp [Fin.ext_iff]
    rw [hne, Bool.and_false, Bool.false_xor]
    have hsucc : (fun i : Fin m => decide (i.succ = (⟨b + 1, hb⟩ : Fin (m + 1)))) =
                 (fun i : Fin m => decide (i = (⟨b, Nat.lt_of_succ_lt_succ hb⟩ : Fin m))) := by
      funext i; simp [Fin.ext_iff]
    rw [hsucc]
    exact f2Dot_delta_right (fun i => u i.succ) ⟨b, Nat.lt_of_succ_lt_succ hb⟩

theorem f2Dot_assoc : ∀ {m n : Nat} (a : Fin m → Bool) (M : Fin m → Fin n → Bool) (b : Fin n → Bool),
    f2Dot (fun j => f2Dot a (fun i => M i j)) b =
    f2Dot a (fun i => f2Dot (fun j => M i j) b)
  | 0, _, _, _, _ => by simp [f2Dot, f2Dot_false_left]
  | _ + 1, _, a, M, b => by
    simp only [f2Dot]
    rw [f2Dot_xor_left, ← f2Dot_assoc]
    congr 1
    cases a ⟨0, Nat.zero_lt_succ _⟩
    · simp [f2Dot_false_left]
    · simp

def IntNoShiftCat : Cat.{0, 0} where
  Obj := IntNoShiftObj
  Hom A B := (k : Int) → Fin (phiDim B.1.dims B.2.dims k) → Fin (phiDim A.1.dims A.2.dims k) → Bool
  id _ _ i j := decide (i = j)
  comp g f k r c := f2Dot (fun m => g k r m) (fun m => f k m c)
  id_comp f := by funext k r c; exact f2Dot_delta_left r (fun m => f k m c)
  comp_id f := by funext k r c; exact f2Dot_delta_right (fun m => f k r m) c
  comp_assoc h g f := by
    funext k r c; exact f2Dot_assoc (fun m => h k r m) (fun m j => g k m j) (fun j => f k j c)

@[reducible] def zeroNoShiftObj : IntNoShiftObj := (⟨[], noShift_zero⟩, ⟨[], noShift_zero⟩)

theorem phiDim_zero (k : Int) : phiDim [] [] k = 0 := by
  cases k <;> rfl

theorem intNoShift_has_zero : IsZero IntNoShiftCat zeroNoShiftObj := by
  constructor
  · intro X
    refine ⟨fun k i _ => Fin.elim0 (Fin.cast (phiDim_zero k) i), fun f => ?_⟩
    funext k i; exact Fin.elim0 (Fin.cast (phiDim_zero k) i)
  · intro X
    refine ⟨fun k _ j => Fin.elim0 (Fin.cast (phiDim_zero k) j), fun f => ?_⟩
    funext k _ j; exact Fin.elim0 (Fin.cast (phiDim_zero k) j)

/-! ### 4. Cardinality Probe Lemma for `Fin n → Bool` (Zero Axioms!) -/

def encodeBits : {n : Nat} → (Fin n → Bool) → Fin (2 ^ n)
  | 0, _ => ⟨0, by decide⟩
  | n + 1, f =>
    let rest := encodeBits (fun i : Fin n => f i.succ)
    let bit := if f ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0
    ⟨bit + 2 * rest.1, by
      have hr : rest.1 < 2 ^ n := rest.2
      have hbit : bit ≤ 1 := by dsimp only [bit]; cases f ⟨0, Nat.zero_lt_succ n⟩ <;> simp
      have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
      omega⟩

def decodeBits : {n : Nat} → Fin (2 ^ n) → (Fin n → Bool)
  | 0, _ => Fin.elim0
  | n + 1, ⟨v, hv⟩ => fun i =>
    match i with
    | ⟨0, _⟩ => decide (v % 2 = 1)
    | ⟨j + 1, hj⟩ => decodeBits ⟨v / 2, by rw [Nat.pow_succ] at hv; omega⟩ ⟨j, Nat.lt_of_succ_lt_succ hj⟩

theorem decode_encodeBits : ∀ {n : Nat} (f : Fin n → Bool), decodeBits (encodeBits f) = f
  | 0, f => funext fun i => Fin.elim0 i
  | n + 1, f => by
    funext ⟨idx, hidx⟩
    cases idx with
    | zero =>
      simp only [encodeBits, decodeBits]
      have h0 : ∀ b : Bool, ∀ r : Nat, decide (((if b then 1 else 0) + 2 * r) % 2 = 1) = b := by
        intro b r; cases b <;> simp <;> omega
      exact h0 (f ⟨0, Nat.zero_lt_succ n⟩) (encodeBits (fun i : Fin n => f i.succ)).1
    | succ j =>
      simp only [encodeBits, decodeBits]
      have hdiv : ((if f ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) +
                   2 * (encodeBits (fun i : Fin n => f i.succ)).1) / 2 =
                  (encodeBits (fun i : Fin n => f i.succ)).1 := by
        cases f ⟨0, Nat.zero_lt_succ n⟩ <;> simp <;> omega
      have hlt : ((if f ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) +
                  2 * (encodeBits (fun i : Fin n => f i.succ)).1) / 2 < 2 ^ n := by
        rw [hdiv]; exact (encodeBits (fun i : Fin n => f i.succ)).2
      have hsub : (⟨((if f ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) +
                    2 * (encodeBits (fun i : Fin n => f i.succ)).1) / 2, hlt⟩ : Fin (2 ^ n)) =
                  encodeBits (fun i : Fin n => f i.succ) := Fin.ext hdiv
      rw [hsub, decode_encodeBits]
      rfl

theorem encode_decodeBits : ∀ {n : Nat} (x : Fin (2 ^ n)), encodeBits (decodeBits x) = x
  | 0, ⟨v, hv⟩ => Fin.ext (by simp at hv; omega)
  | n + 1, ⟨v, hv⟩ => by
    apply Fin.ext
    simp only [encodeBits, decodeBits]
    have ih := congrArg Fin.val (encode_decodeBits (n := n) ⟨v / 2, by rw [Nat.pow_succ] at hv; omega⟩)
    have hfun : (fun i : Fin n => decodeBits (n := n) ⟨v / 2, by rw [Nat.pow_succ] at hv; omega⟩ i) =
                decodeBits ⟨v / 2, by rw [Nat.pow_succ] at hv; omega⟩ := rfl
    change (if decide (v % 2 = 1) = true then 1 else 0) +
           2 * (encodeBits (decodeBits ⟨v / 2, by rw [Nat.pow_succ] at hv; omega⟩)).1 = v
    rw [ih]
    by_cases h : v % 2 = 1 <;> simp [h] <;> omega

theorem fin_inj_le : ∀ {m n : Nat} (f : Fin m → Fin n), (∀ a b, f a = f b → a = b) → m ≤ n
  | 0, _, _, _ => Nat.zero_le _
  | m + 1, 0, f, _ => Fin.elim0 (f ⟨0, Nat.zero_lt_succ m⟩)
  | m + 1, n + 1, f, h => by
    let top := f ⟨m, Nat.lt_succ_self m⟩
    let g : Fin m → Fin n := fun i =>
      let y := f ⟨i.1, Nat.lt_succ_of_lt i.2⟩
      if hlt : y.1 < top.1 then ⟨y.1, by omega⟩
      else ⟨y.1 - 1, by
        have hne : y ≠ top := fun heq => by
          have := h ⟨i.1, Nat.lt_succ_of_lt i.2⟩ ⟨m, Nat.lt_succ_self m⟩ heq
          simp [Fin.ext_iff] at this; omega
        have : y.1 ≠ top.1 := fun heq => hne (Fin.ext heq)
        omega⟩
    have hg : ∀ a b, g a = g b → a = b := by
      intro a b hab
      have hne_a : (f ⟨a.1, Nat.lt_succ_of_lt a.2⟩).1 ≠ top.1 := fun heq => by
        have := h ⟨a.1, Nat.lt_succ_of_lt a.2⟩ ⟨m, Nat.lt_succ_self m⟩ (Fin.ext heq)
        simp [Fin.ext_iff] at this; omega
      have hne_b : (f ⟨b.1, Nat.lt_succ_of_lt b.2⟩).1 ≠ top.1 := fun heq => by
        have := h ⟨b.1, Nat.lt_succ_of_lt b.2⟩ ⟨m, Nat.lt_succ_self m⟩ (Fin.ext heq)
        simp [Fin.ext_iff] at this; omega
      have hval := congrArg Fin.val hab
      dsimp only [g] at hval
      have hfEq : f ⟨a.1, Nat.lt_succ_of_lt a.2⟩ = f ⟨b.1, Nat.lt_succ_of_lt b.2⟩ := by
        apply Fin.ext
        split at hval <;> split at hval <;> simp at hval <;> omega
      have := h _ _ hfEq
      exact Fin.ext (by simpa [Fin.ext_iff] using this)
    exact Nat.succ_le_succ (fin_inj_le g hg)

theorem pow2_bijection_eq {a b : Nat} (f : Fin (2 ^ a) → Fin (2 ^ b)) (g : Fin (2 ^ b) → Fin (2 ^ a))
    (hfg : ∀ y, f (g y) = y) (hgf : ∀ x, g (f x) = x) : a = b := by
  have hle1 : 2 ^ a ≤ 2 ^ b := fin_inj_le f fun x1 x2 hx => by rw [← hgf x1, ← hgf x2, hx]
  have hle2 : 2 ^ b ≤ 2 ^ a := fin_inj_le g fun y1 y2 hy => by rw [← hfg y1, ← hfg y2, hy]
  have heq : 2 ^ a = 2 ^ b := Nat.le_antisymm hle1 hle2
  have hmono : ∀ u v : Nat, u < v → 2 ^ u < 2 ^ v := fun u v huv =>
    Nat.pow_lt_pow_right (by decide) huv
  by_cases h1 : a < b
  · exact absurd heq (Nat.ne_of_lt (hmono a b h1))
  · by_cases h2 : b < a
    · exact absurd heq.symm (Nat.ne_of_lt (hmono b a h2))
    · omega

theorem bits_bijection_eq {a b : Nat} (f : (Fin a → Bool) → (Fin b → Bool))
    (g : (Fin b → Bool) → (Fin a → Bool))
    (hfg : ∀ y, f (g y) = y) (hgf : ∀ x, g (f x) = x) : a = b :=
  pow2_bijection_eq
    (fun x => encodeBits (f (decodeBits x)))
    (fun y => encodeBits (g (decodeBits y)))
    (fun y => by rw [decode_encodeBits, hfg, encode_decodeBits])
    (fun x => by rw [decode_encodeBits, hgf, encode_decodeBits])

def pairToBits {a b : Nat} (p : (Fin a → Bool) × (Fin b → Bool)) : Fin (a + b) → Bool :=
  fun i => if h : i.1 < a then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - a, by omega⟩

def bitsToPair {a b : Nat} (f : Fin (a + b) → Bool) : (Fin a → Bool) × (Fin b → Bool) :=
  (fun i => f ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right a b)⟩,
   fun j => f ⟨a + j.1, by omega⟩)

theorem bitsToPair_pairToBits {a b : Nat} (p : (Fin a → Bool) × (Fin b → Bool)) :
    bitsToPair (pairToBits p) = p := by
  apply Prod.ext
  · funext i; simp [bitsToPair, pairToBits]
  · funext j
    simp only [bitsToPair, pairToBits]
    have hnot : ¬ (a + j.1 < a) := by omega
    simp only [hnot, ↓reduceDIte]
    have hj : (⟨a + j.1 - a, by omega⟩ : Fin b) = j := Fin.ext (by simp)
    rw [hj]

theorem pairToBits_bitsToPair {a b : Nat} (f : Fin (a + b) → Bool) :
    pairToBits (bitsToPair f) = f := by
  funext i
  simp only [pairToBits, bitsToPair]
  split
  · rfl
  · rename_i h
    have hi : a + (i.1 - a) = i.1 := by omega
    congr 1; exact Fin.ext hi

/-! ### 5. Exact Probe Objects & Proof of Theorem 4 (No Product / No Coproduct) -/

def probeUnit : IntNoShiftCat.Obj := (⟨[1], noShift_unit⟩, ⟨[1], noShift_unit⟩)

theorem phiDim_probeUnit (k : Int) :
    phiDim probeUnit.1.dims probeUnit.2.dims k = if k = 0 then 1 else 0 := by
  cases k with
  | ofNat d =>
    cases d with
    | zero => rfl
    | succ d' =>
      change 0 = if ((d' + 1 : Nat) : Int) = 0 then 1 else 0
      split <;> omega
  | negSucc d =>
    simp [probeUnit, phiDim, sumFin, polyAt]

def unitPlusShift (n : Nat) : List Nat :=
  1 :: (List.replicate (n - 1) 0 ++ [1])

theorem polyAt_unitPlusShift (n : Nat) (hn : n ≥ 1) (i : Nat) :
    polyAt (unitPlusShift n) i = if i = 0 ∨ i = n then 1 else 0 := by
  cases i with
  | zero => simp [unitPlusShift, polyAt]
  | succ j =>
    simp only [unitPlusShift, polyAt, List.getD_cons_succ]
    have hlen : (List.replicate (n - 1) 0).length = n - 1 := List.length_replicate
    by_cases hjn : j + 1 = n
    · have hj : j = n - 1 := by omega
      subst hj
      have hge : (List.replicate (n - 1) 0).length ≤ n - 1 := by omega
      have hget := List.getElem?_append_right (l₁ := List.replicate (n - 1) 0) (l₂ := [1]) hge
      rw [hlen] at hget
      simp [List.getD_eq_getElem?_getD, hget, hjn]
    · by_cases hlt : j < n - 1
      · have h1 : (List.replicate (n - 1) 0 ++ [1])[j]? = (List.replicate (n - 1) 0)[j]? :=
          List.getElem?_append_left (by rw [hlen]; exact hlt)
        simp [List.getD_eq_getElem?_getD, h1, hlt, hjn]
      · have hlen2 : (List.replicate (n - 1) 0 ++ [1]).length ≤ j := by
          simp [List.length_append, hlen]; omega
        have hnone : (List.replicate (n - 1) 0 ++ [1])[j]? = none := List.getElem?_eq_none hlen2
        simp [List.getD_eq_getElem?_getD, hnone, hjn]

def probePos (n : Nat) (_hn : n ≥ 1) : IntNoShiftObj :=
  (⟨unitPlusShift n, Or.inr (by simp [unitPlusShift, polyAt])⟩, ⟨[1], noShift_unit⟩)

def probeNeg (n : Nat) (_hn : n ≥ 1) : IntNoShiftObj :=
  (⟨[1], noShift_unit⟩, ⟨unitPlusShift n, Or.inr (by simp [unitPlusShift, polyAt])⟩)

theorem phiDim_probePos (n : Nat) (hn : n ≥ 1) (k : Int) :
    phiDim (probePos n hn).1.dims (probePos n hn).2.dims k =
    if k = 0 ∨ k = (n : Int) then 1 else 0 := by
  cases k with
  | ofNat d =>
    simp only [probePos, phiDim, List.length_cons, List.length_nil, sumFin, Nat.zero_add]
    simp only [polyAt, List.getD_cons_zero, Nat.mul_one]
    have h := polyAt_unitPlusShift n hn d
    simp only [polyAt] at h
    rw [h]
    change (if d = 0 ∨ d = n then 1 else 0) = if (d : Int) = 0 ∨ (d : Int) = (n : Int) then 1 else 0
    split <;> split <;> omega
  | negSucc d =>
    have h0 : ∀ i, polyAt [1] (i + (d + 1)) = 0 := fun i => by simp [polyAt]
    simp only [probePos, phiDim]
    rw [sumFin_congr (g := fun _ => 0) (fun i _ => by rw [h0 i, Nat.mul_zero]), sumFin_zero]
    split <;> omega

theorem phiDim_probeNeg (n : Nat) (hn : n ≥ 1) (k : Int) :
    phiDim (probeNeg n hn).1.dims (probeNeg n hn).2.dims k =
    if k = 0 ∨ k = -(n : Int) then 1 else 0 := by
  cases k with
  | ofNat d =>
    cases d with
    | zero =>
      simp only [probeNeg, phiDim, unitPlusShift, List.length_cons]
      rw [sumFin_succ_head]
      have hrest : sumFin (List.replicate (n - 1) 0 ++ [1]).length
          (fun i => polyAt [1] (i + 1 + 0) * polyAt (1 :: (List.replicate (n - 1) 0 ++ [1])) (i + 1)) = 0 := by
        rw [sumFin_congr (g := fun _ => 0) (fun i _ => by simp [polyAt]), sumFin_zero]
      rw [hrest, Nat.add_zero]
      simp [polyAt]
    | succ d' =>
      simp only [probeNeg, phiDim]
      have h0 : ∀ j, polyAt [1] (j + (d' + 1)) = 0 := fun j => by simp [polyAt]
      rw [sumFin_congr (g := fun _ => 0) (fun j _ => by rw [h0 j, Nat.zero_mul]), sumFin_zero]
      have hne : ¬ ((d' + 1 : Int) = 0 ∨ (d' + 1 : Int) = -(n : Int)) := by omega
      change 0 = if ((d' + 1 : Nat) : Int) = 0 ∨ ((d' + 1 : Nat) : Int) = -(n : Int) then 1 else 0
      simp [hne]
  | negSucc d =>
    simp only [probeNeg, phiDim, List.length_cons, List.length_nil, sumFin, Nat.zero_add]
    simp only [polyAt, List.getD_cons_zero, Nat.one_mul]
    have h := polyAt_unitPlusShift n hn (d + 1)
    simp only [polyAt] at h
    rw [h]
    split <;> split <;> omega

def homFromUnitToBits (Y : IntNoShiftCat.Obj) (f : IntNoShiftCat.Hom probeUnit Y) :
    Fin (phiDim Y.1.dims Y.2.dims 0) → Bool :=
  fun r => f 0 r ⟨0, by rw [phiDim_probeUnit]; decide⟩

def bitsToHomFromUnit (Y : IntNoShiftCat.Obj) (v : Fin (phiDim Y.1.dims Y.2.dims 0) → Bool) :
    IntNoShiftCat.Hom probeUnit Y :=
  fun k r c =>
    if hk : k = 0 then v (hk ▸ r)
    else Fin.elim0 (Fin.cast (by rw [phiDim_probeUnit]; simp [hk]) c)

theorem homFromUnit_bijection (Y : IntNoShiftCat.Obj) :
    (∀ v, homFromUnitToBits Y (bitsToHomFromUnit Y v) = v) ∧
    (∀ f, bitsToHomFromUnit Y (homFromUnitToBits Y f) = f) := by
  constructor
  · intro v; funext r; simp [homFromUnitToBits, bitsToHomFromUnit]
  · intro f; funext k r c
    by_cases hk : k = 0
    · subst hk
      have hdim1 : phiDim probeUnit.1.dims probeUnit.2.dims 0 = 1 := rfl
      have hc : c = ⟨0, by rw [hdim1]; decide⟩ := Fin.ext (by have := c.2; omega)
      simp [bitsToHomFromUnit, homFromUnitToBits, hc]
    · exact Fin.elim0 (Fin.cast (by rw [phiDim_probeUnit]; simp [hk]) c)

def homFromTwoPointToBits (X Y : IntNoShiftCat.Obj) (target : Int)
    (hX : ∀ k, phiDim X.1.dims X.2.dims k = if k = 0 ∨ k = target then 1 else 0)
    (f : IntNoShiftCat.Hom X Y) :
    Fin (phiDim Y.1.dims Y.2.dims 0 + phiDim Y.1.dims Y.2.dims target) → Bool :=
  pairToBits
    (fun r => f 0 r ⟨0, by rw [hX 0]; simp⟩,
     fun r => f target r ⟨0, by rw [hX target]; simp⟩)

def bitsToHomFromTwoPoint (X Y : IntNoShiftCat.Obj) (target : Int)
    (hX : ∀ k, phiDim X.1.dims X.2.dims k = if k = 0 ∨ k = target then 1 else 0)
    (v : Fin (phiDim Y.1.dims Y.2.dims 0 + phiDim Y.1.dims Y.2.dims target) → Bool) :
    IntNoShiftCat.Hom X Y :=
  fun k r c =>
    if hk0 : k = 0 then (bitsToPair v).1 (hk0 ▸ r)
    else if hkt : k = target then (bitsToPair v).2 (hkt ▸ r)
    else Fin.elim0 (Fin.cast (by rw [hX k]; simp [hk0, hkt]) c)

theorem homFromTwoPoint_bijection (X Y : IntNoShiftCat.Obj) (target : Int)
    (ht0 : target ≠ 0)
    (hX : ∀ k, phiDim X.1.dims X.2.dims k = if k = 0 ∨ k = target then 1 else 0) :
    (∀ v, homFromTwoPointToBits X Y target hX (bitsToHomFromTwoPoint X Y target hX v) = v) ∧
    (∀ f, bitsToHomFromTwoPoint X Y target hX (homFromTwoPointToBits X Y target hX f) = f) := by
  constructor
  · intro v
    unfold homFromTwoPointToBits bitsToHomFromTwoPoint
    have h2 : (fun r => if h : target = 0 then (bitsToPair v).1 (h ▸ r) else (bitsToPair v).2 r) =
              (bitsToPair v).2 := by funext r; simp [ht0]
    simp only [↓reduceDIte, h2]
    exact pairToBits_bitsToPair v
  · intro f
    funext k r c
    unfold bitsToHomFromTwoPoint homFromTwoPointToBits
    rw [bitsToPair_pairToBits]
    by_cases hk0 : k = 0
    · subst hk0
      have hdim1 : phiDim X.1.dims X.2.dims 0 = 1 := by rw [hX 0]; simp
      have hc : c = ⟨0, by rw [hdim1]; decide⟩ := Fin.ext (by have := c.2; omega)
      simp [hc]
    · by_cases hkt : k = target
      · subst hkt
        have hdim1 : phiDim X.1.dims X.2.dims k = 1 := by rw [hX k]; simp
        have hc : c = ⟨0, by rw [hdim1]; decide⟩ := Fin.ext (by have := c.2; omega)
        simp [hk0, hc]
      · exact Fin.elim0 (Fin.cast (by rw [hX k]; simp [hk0, hkt]) c)

theorem product_phiDim_eq {A B P : IntNoShiftCat.Obj} (prod : IsBinaryProduct IntNoShiftCat A B P) :
    ∀ k : Int, phiDim P.1.dims P.2.dims k = phiDim A.1.dims A.2.dims k + phiDim B.1.dims B.2.dims k := by
  have h0 : phiDim P.1.dims P.2.dims 0 = phiDim A.1.dims A.2.dims 0 + phiDim B.1.dims B.2.dims 0 := by
    let toF : (Fin (phiDim P.1.dims P.2.dims 0) → Bool) →
              (Fin (phiDim A.1.dims A.2.dims 0 + phiDim B.1.dims B.2.dims 0) → Bool) :=
      fun v =>
        let h := bitsToHomFromUnit P v
        pairToBits (homFromUnitToBits A (IntNoShiftCat.comp prod.fst h),
                    homFromUnitToBits B (IntNoShiftCat.comp prod.snd h))
    let fromF : (Fin (phiDim A.1.dims A.2.dims 0 + phiDim B.1.dims B.2.dims 0) → Bool) →
                (Fin (phiDim P.1.dims P.2.dims 0) → Bool) :=
      fun w =>
        let p := bitsToPair w
        homFromUnitToBits P (prod.lift (bitsToHomFromUnit A p.1) (bitsToHomFromUnit B p.2))
    apply bits_bijection_eq toF fromF
    · intro w
      dsimp only [toF, fromF]
      rw [(homFromUnit_bijection P).2, prod.fst_lift, prod.snd_lift,
          (homFromUnit_bijection A).1, (homFromUnit_bijection B).1, pairToBits_bitsToPair]
    · intro v
      dsimp only [toF, fromF]
      rw [bitsToPair_pairToBits, (homFromUnit_bijection A).2, (homFromUnit_bijection B).2]
      have hu := prod.uniq (IntNoShiftCat.comp prod.fst (bitsToHomFromUnit P v))
                           (IntNoShiftCat.comp prod.snd (bitsToHomFromUnit P v))
                           (bitsToHomFromUnit P v) rfl rfl
      rw [← hu, (homFromUnit_bijection P).1]
  intro k
  by_cases hk0 : k = 0
  · subst hk0; exact h0
  · have hprobe : ∃ X : IntNoShiftCat.Obj,
        ∀ m, phiDim X.1.dims X.2.dims m = if m = 0 ∨ m = k then 1 else 0 := by
      cases k with
      | ofNat d =>
        have hd : d ≥ 1 := by
          cases d with
          | zero => exact absurd rfl hk0
          | succ _ => omega
        exact ⟨probePos d hd, phiDim_probePos d hd⟩
      | negSucc d =>
        have hd : d + 1 ≥ 1 := by omega
        refine ⟨probeNeg (d + 1) hd, fun m => ?_⟩
        rw [phiDim_probeNeg (d + 1) hd m]
        have hneg : -((d + 1 : Nat) : Int) = Int.negSucc d := rfl
        rw [hneg]
    rcases hprobe with ⟨X, hX⟩
    let toF : (Fin (phiDim P.1.dims P.2.dims 0 + phiDim P.1.dims P.2.dims k) → Bool) →
              (Fin ((phiDim A.1.dims A.2.dims 0 + phiDim A.1.dims A.2.dims k) +
                    (phiDim B.1.dims B.2.dims 0 + phiDim B.1.dims B.2.dims k)) → Bool) :=
      fun v =>
        let h := bitsToHomFromTwoPoint X P k hX v
        pairToBits (homFromTwoPointToBits X A k hX (IntNoShiftCat.comp prod.fst h),
                    homFromTwoPointToBits X B k hX (IntNoShiftCat.comp prod.snd h))
    let fromF : (Fin ((phiDim A.1.dims A.2.dims 0 + phiDim A.1.dims A.2.dims k) +
                      (phiDim B.1.dims B.2.dims 0 + phiDim B.1.dims B.2.dims k)) → Bool) →
                (Fin (phiDim P.1.dims P.2.dims 0 + phiDim P.1.dims P.2.dims k) → Bool) :=
      fun w =>
        let p := bitsToPair w
        homFromTwoPointToBits X P k hX
          (prod.lift (bitsToHomFromTwoPoint X A k hX p.1)
                     (bitsToHomFromTwoPoint X B k hX p.2))
    have hsum := bits_bijection_eq toF fromF
      (fun w => by
        dsimp only [toF, fromF]
        rw [(homFromTwoPoint_bijection X P k hk0 hX).2, prod.fst_lift, prod.snd_lift,
            (homFromTwoPoint_bijection X A k hk0 hX).1,
            (homFromTwoPoint_bijection X B k hk0 hX).1, pairToBits_bitsToPair])
      (fun v => by
        dsimp only [toF, fromF]
        rw [bitsToPair_pairToBits,
            (homFromTwoPoint_bijection X A k hk0 hX).2,
            (homFromTwoPoint_bijection X B k hk0 hX).2]
        have hu := prod.uniq (IntNoShiftCat.comp prod.fst (bitsToHomFromTwoPoint X P k hX v))
                             (IntNoShiftCat.comp prod.snd (bitsToHomFromTwoPoint X P k hX v))
                             (bitsToHomFromTwoPoint X P k hX v) rfl rfl
        rw [← hu, (homFromTwoPoint_bijection X P k hk0 hX).1])
    omega

def witnessA : IntNoShiftCat.Obj := (⟨[1, 1], Or.inr (by decide)⟩, ⟨[1], noShift_unit⟩)
def witnessB : IntNoShiftCat.Obj := (⟨[1], noShift_unit⟩, ⟨[2, 1], Or.inr (by decide)⟩)

theorem phiDim_witnessA (k : Int) :
    phiDim witnessA.1.dims witnessA.2.dims k =
    if k = 0 ∨ k = 1 then 1 else 0 := by
  cases k with
  | ofNat d =>
    cases d with
    | zero => rfl
    | succ d' =>
      cases d' with
      | zero => rfl
      | succ d'' =>
        change 0 = if ((d'' + 2 : Nat) : Int) = 0 ∨ ((d'' + 2 : Nat) : Int) = 1 then 1 else 0
        split <;> omega
  | negSucc d =>
    have hz : phiDim witnessA.1.dims witnessA.2.dims (Int.negSucc d) = 0 := by
      simp [witnessA, phiDim, sumFin, polyAt]
    rw [hz]
    split <;> omega

theorem phiDim_witnessB (k : Int) :
    phiDim witnessB.1.dims witnessB.2.dims k =
    if k = 0 then 2 else if k = -1 then 1 else 0 := by
  cases k with
  | ofNat d =>
    cases d with
    | zero => rfl
    | succ d' =>
      change 0 = if ((d' + 1 : Nat) : Int) = 0 then 2 else if ((d' + 1 : Nat) : Int) = -1 then 1 else 0
      split <;> try omega
      split <;> omega
  | negSucc d =>
    cases d with
    | zero => rfl
    | succ d' =>
      change 0 = if Int.negSucc (d' + 1) = 0 then 2 else if Int.negSucc (d' + 1) = -1 then 1 else 0
      split <;> try omega
      split <;> omega

theorem sumFin_head_le (m : Nat) (f : Nat → Nat) : f 0 ≤ sumFin (m + 1) f := by
  rw [sumFin_succ_head]; omega

theorem sumFin_head2_le (m : Nat) (f : Nat → Nat) (hm : m ≥ 2) :
    f 0 + f 1 ≤ sumFin (m + 1) f := by
  cases m with
  | zero => omega
  | succ r =>
    cases r with
    | zero => omega
    | succ r' =>
      rw [sumFin_succ_head, sumFin_succ_head]
      simp only [Nat.zero_add]
      omega

/-- **Theorem 4 (Sharp Counterexample — No Binary Product in `Int(C_no_shift)`)**. -/
theorem noShift_int_no_binary_product :
    ¬ ∃ (P : IntNoShiftObj), Nonempty (IsBinaryProduct IntNoShiftCat witnessA witnessB P) := by
  rintro ⟨P, ⟨prod⟩⟩
  have hdim := product_phiDim_eq prod
  have hm1 : phiDim P.1.dims P.2.dims (Int.negSucc 0) = 1 := by
    rw [hdim (Int.negSucc 0), phiDim_witnessA, phiDim_witnessB]; rfl
  have h0 : phiDim P.1.dims P.2.dims (Int.ofNat 0) = 3 := by
    rw [hdim (Int.ofNat 0), phiDim_witnessA, phiDim_witnessB]; rfl
  have hp1 : phiDim P.1.dims P.2.dims (Int.ofNat 1) = 1 := by
    rw [hdim (Int.ofNat 1), phiDim_witnessA, phiDim_witnessB]; rfl
  have hge2_pos : ∀ d ≥ 2, phiDim P.1.dims P.2.dims (Int.ofNat d) = 0 := by
    intro d hd
    rw [hdim (Int.ofNat d), phiDim_witnessA, phiDim_witnessB]
    change (if (d : Int) = 0 ∨ (d : Int) = 1 then 1 else 0) +
           (if (d : Int) = 0 then 2 else if (d : Int) = -1 then 1 else 0) = 0
    split <;> try omega
    split <;> try omega
    split <;> omega
  have hge1_neg : ∀ d ≥ 1, phiDim P.1.dims P.2.dims (Int.negSucc d) = 0 := by
    intro d hd
    rw [hdim (Int.negSucc d), phiDim_witnessA, phiDim_witnessB]
    split <;> try omega
    split <;> try omega
    split <;> omega
  have htot := phiDim_total_sum P.1.dims P.2.dims
  have hpos_le : sumFin (P.1.dims.length + 1) (fun d => phiDim P.1.dims P.2.dims (Int.ofNat d)) ≤ 4 := by
    have haux : ∀ n, sumFin n (fun d => phiDim P.1.dims P.2.dims (Int.ofNat d)) ≤ 4 := by
      intro n; induction n with
      | zero => simp [sumFin]
      | succ k ih =>
        cases k with
        | zero =>
          change 0 + phiDim P.1.dims P.2.dims (Int.ofNat 0) ≤ 4; omega
        | succ k' =>
          cases k' with
          | zero =>
            change (0 + phiDim P.1.dims P.2.dims (Int.ofNat 0)) + phiDim P.1.dims P.2.dims (Int.ofNat 1) ≤ 4; omega
          | succ k'' =>
            simp only [sumFin, hge2_pos (k'' + 2) (by omega), Nat.add_zero]
            exact ih
    exact haux (P.1.dims.length + 1)
  have hneg_le : sumFin P.2.dims.length (fun d => phiDim P.1.dims P.2.dims (Int.negSucc d)) ≤ 1 := by
    have haux : ∀ n, sumFin n (fun d => phiDim P.1.dims P.2.dims (Int.negSucc d)) ≤ 1 := by
      intro n; induction n with
      | zero => simp [sumFin]
      | succ k ih =>
        cases k with
        | zero => simp [sumFin]; exact Nat.le_of_eq hm1
        | succ k' =>
          simp only [sumFin, hge1_neg (k' + 1) (by omega), Nat.add_zero]
          exact ih
    exact haux P.2.dims.length
  have hge0 : phiDim P.1.dims P.2.dims (Int.ofNat 0) ≤
      sumFin (P.1.dims.length + 1) (fun d => phiDim P.1.dims P.2.dims (Int.ofNat d)) :=
    sumFin_head_le P.1.dims.length (fun d => phiDim P.1.dims P.2.dims (Int.ofNat d))
  have hP1_ne0 : polySum P.1.dims ≠ 0 := by
    intro hz
    have : polySum P.1.dims * polySum P.2.dims = 0 := by rw [hz, Nat.zero_mul]
    omega
  have hP2_ne0 : polySum P.2.dims ≠ 0 := by
    intro hz
    have : polySum P.1.dims * polySum P.2.dims = 0 := by rw [hz, Nat.mul_zero]
    omega
  have hP1_0 : polyAt P.1.dims 0 ≥ 1 := by rcases P.1.noShift with h | h; exact absurd h hP1_ne0; exact h
  have hP2_0 : polyAt P.2.dims 0 ≥ 1 := by rcases P.2.noShift with h | h; exact absurd h hP2_ne0; exact h
  have hP1_ge2 : polySum P.1.dims ≥ 2 := by
    have hge1 : polySum P.1.dims ≥ 1 := Nat.le_trans hP1_0 (polyAt_le_polySum P.1.dims 0)
    by_cases h1 : polySum P.1.dims = 1
    · have hzero := polyAt_pos_eq_zero_of_sum_one P.1.dims hP1_0 h1
      have hp1_zero : phiDim P.1.dims P.2.dims (Int.ofNat 1) = 0 := by
        simp only [phiDim]
        rw [sumFin_congr (g := fun _ => 0) (fun j _ => by rw [hzero (j + 1) (by omega), Nat.zero_mul]), sumFin_zero]
      omega
    · omega
  have hP2_ge2 : polySum P.2.dims ≥ 2 := by
    have hge1 : polySum P.2.dims ≥ 1 := Nat.le_trans hP2_0 (polyAt_le_polySum P.2.dims 0)
    by_cases h1 : polySum P.2.dims = 1
    · have hzero := polyAt_pos_eq_zero_of_sum_one P.2.dims hP2_0 h1
      have hm1_zero : phiDim P.1.dims P.2.dims (Int.negSucc 0) = 0 := by
        simp only [phiDim]
        rw [sumFin_congr (g := fun _ => 0) (fun i _ => by rw [hzero (i + 1) (by omega), Nat.mul_zero]), sumFin_zero]
      omega
    · omega
  have hP1_len2 : P.1.dims.length ≥ 2 := by
    by_cases hlt : P.1.dims.length < 2
    · have hp1_zero : phiDim P.1.dims P.2.dims (Int.ofNat 1) = 0 := by
        simp only [phiDim]
        rw [sumFin_congr (g := fun _ => 0) (fun j _ => by
          rw [polyAt_eq_zero_of_ge_length P.1.dims (j + 1) (by omega), Nat.zero_mul]), sumFin_zero]
      omega
    · omega
  have hP2_len2 : P.2.dims.length ≥ 2 := by
    by_cases hlt : P.2.dims.length < 2
    · have hm1_zero : phiDim P.1.dims P.2.dims (Int.negSucc 0) = 0 := by
        simp only [phiDim]
        rw [sumFin_congr (g := fun _ => 0) (fun i _ => by
          rw [polyAt_eq_zero_of_ge_length P.2.dims (i + 1) (by omega), Nat.mul_zero]), sumFin_zero]
      omega
    · omega
  have hpos_ge4 : sumFin (P.1.dims.length + 1) (fun d => phiDim P.1.dims P.2.dims (Int.ofNat d)) ≥ 4 := by
    have h := sumFin_head2_le P.1.dims.length (fun d => phiDim P.1.dims P.2.dims (Int.ofNat d)) hP1_len2
    omega
  have hneg_ge1 : sumFin P.2.dims.length (fun d => phiDim P.1.dims P.2.dims (Int.negSucc d)) ≥ 1 := by
    have hlen : P.2.dims.length = (P.2.dims.length - 1) + 1 := by omega
    rw [hlen]
    have h := sumFin_head_le (P.2.dims.length - 1) (fun d => phiDim P.1.dims P.2.dims (Int.negSucc d))
    omega
  have hprod5 : polySum P.1.dims * polySum P.2.dims = 5 := by omega
  have hprime5 : ∀ a b : Nat, a ≥ 2 → b ≥ 2 → a * b ≠ 5 := by
    intro a b ha hb
    by_cases ha2 : a = 2
    · subst ha2; omega
    · have ha3 : a ≥ 3 := by omega
      have hge6 : a * b ≥ 3 * 2 := Nat.mul_le_mul ha3 hb
      omega
  exact hprime5 (polySum P.1.dims) (polySum P.2.dims) hP1_ge2 hP2_ge2 hprod5

/-! ### 6. Self-Duality of `IntNoShiftCat` & No Binary Coproduct -/

theorem phiDim_swap (Ap Am : List Nat) (k : Int) : phiDim Am Ap (-k) = phiDim Ap Am k := by
  cases k with
  | ofNat d =>
    cases d with
    | zero =>
      change sumFin Ap.length (fun j => polyAt Am (j + 0) * polyAt Ap j) =
             sumFin Am.length (fun j => polyAt Ap (j + 0) * polyAt Am j)
      have hL := sumFin_pad Ap.length (max Ap.length Am.length)
        (fun j => polyAt Am (j + 0) * polyAt Ap j) (Nat.le_max_left _ _)
        (fun i hi => by rw [polyAt_eq_zero_of_ge_length Ap i hi, Nat.mul_zero])
      have hR := sumFin_pad Am.length (max Ap.length Am.length)
        (fun j => polyAt Ap (j + 0) * polyAt Am j) (Nat.le_max_right _ _)
        (fun i hi => by rw [polyAt_eq_zero_of_ge_length Am i hi, Nat.mul_zero])
      rw [hL, hR]
      exact sumFin_congr fun i _ => Nat.mul_comm _ _
    | succ d' =>
      change phiDim Am Ap (Int.negSucc d') = phiDim Ap Am (Int.ofNat (d' + 1))
      simp only [phiDim]
      exact sumFin_congr fun i _ => Nat.mul_comm _ _
  | negSucc d =>
    change phiDim Am Ap (Int.ofNat (d + 1)) = phiDim Ap Am (Int.negSucc d)
    simp only [phiDim]
    exact sumFin_congr fun i _ => Nat.mul_comm _ _

/-- Clean transpose map `(A+, A-) → (B+, B-)` ↦ `(B-, B+) → (A-, A+)` using `Fin.cast`. -/
def intNoShiftDualMap {A B : IntNoShiftCat.Obj} (f : IntNoShiftCat.Hom A B) :
    IntNoShiftCat.Hom ((B.2, B.1) : IntNoShiftCat.Obj) ((A.2, A.1) : IntNoShiftCat.Obj) :=
  fun k r c =>
    f (-k) (Fin.cast (by simpa [Int.neg_neg] using phiDim_swap B.1.dims B.2.dims (-k)) c)
           (Fin.cast (by simpa [Int.neg_neg] using phiDim_swap A.1.dims A.2.dims (-k)) r)

theorem intNoShiftDualMap_invol {A B : IntNoShiftCat.Obj} (f : IntNoShiftCat.Hom A B) :
    intNoShiftDualMap (intNoShiftDualMap f) = f := by
  funext k r c
  unfold intNoShiftDualMap
  have hcast2 : ∀ {n1 n2 n3 : Nat} (h1 : n1 = n2) (h2 : n2 = n3) (i : Fin n1),
      Fin.cast h2 (Fin.cast h1 i) = Fin.cast (h1.trans h2) i := fun _ _ _ => rfl
  rw [hcast2, hcast2]
  have haux : ∀ (k1 k2 : Int) (hk : k1 = k2)
      (h1 : phiDim B.1.dims B.2.dims k2 = phiDim B.1.dims B.2.dims k1)
      (h2 : phiDim A.1.dims A.2.dims k2 = phiDim A.1.dims A.2.dims k1)
      (r' : Fin (phiDim B.1.dims B.2.dims k2)) (c' : Fin (phiDim A.1.dims A.2.dims k2)),
      f k1 (Fin.cast h1 r') (Fin.cast h2 c') = f k2 r' c' := by
    intro k1 k2 hk h1 h2 r' c'; subst hk; rfl
  exact haux (- -k) k (Int.neg_neg k) _ _ r c

theorem intNoShiftDualMap_comp {A B C : IntNoShiftCat.Obj}
    (g : IntNoShiftCat.Hom B C) (f : IntNoShiftCat.Hom A B) :
    intNoShiftDualMap (IntNoShiftCat.comp g f) =
    IntNoShiftCat.comp (intNoShiftDualMap f) (intNoShiftDualMap g) := by
  funext k r c
  unfold intNoShiftDualMap
  simp only [IntNoShiftCat]
  have hdot_symm : ∀ {m : Nat} (u v : Fin m → Bool), f2Dot u v = f2Dot v u := by
    intro m; induction m with
    | zero => intros; rfl
    | succ _ ih => intro u v; simp only [f2Dot, Bool.and_comm, ih]
  have hdot_cast : ∀ {m n : Nat} (h : m = n) (u v : Fin m → Bool),
      f2Dot u v = f2Dot (fun i : Fin n => u (Fin.cast h.symm i))
                        (fun i : Fin n => v (Fin.cast h.symm i)) := by
    intro m n h u v; subst h; rfl
  have hB : phiDim B.1.dims B.2.dims (-k) = phiDim B.2.dims B.1.dims k := by
    simpa [Int.neg_neg] using (phiDim_swap B.1.dims B.2.dims (-k)).symm
  rw [hdot_cast hB, hdot_symm]

/-- Corollary: `Int(C_no_shift)` ALSO has NO binary coproduct of `witnessA^*` and `witnessB^*`! -/
theorem noShift_int_no_binary_coproduct :
    ¬ ∃ (S : IntNoShiftObj),
      Nonempty (IsBinaryCoproduct IntNoShiftCat (witnessA.2, witnessA.1) (witnessB.2, witnessB.1) S) := by
  rintro ⟨S, ⟨cop⟩⟩
  let prod : IsBinaryProduct IntNoShiftCat witnessA witnessB (S.2, S.1) := {
    fst := intNoShiftDualMap cop.inl
    snd := intNoShiftDualMap cop.inr
    lift := fun {X} f g =>
      intNoShiftDualMap (cop.desc (intNoShiftDualMap f) (intNoShiftDualMap g))
    fst_lift := fun f g => by
      exact (intNoShiftDualMap_comp (cop.desc (intNoShiftDualMap f) (intNoShiftDualMap g)) cop.inl).symm.trans
        ((congrArg intNoShiftDualMap (cop.desc_inl (intNoShiftDualMap f) (intNoShiftDualMap g))).trans
          (intNoShiftDualMap_invol f))
    snd_lift := fun f g => by
      exact (intNoShiftDualMap_comp (cop.desc (intNoShiftDualMap f) (intNoShiftDualMap g)) cop.inr).symm.trans
        ((congrArg intNoShiftDualMap (cop.desc_inr (intNoShiftDualMap f) (intNoShiftDualMap g))).trans
          (intNoShiftDualMap_invol g))
    uniq := fun {X} f g h hf hg => by
      have h1 : IntNoShiftCat.comp (intNoShiftDualMap h) cop.inl = intNoShiftDualMap f := by
        rw [← hf]
        have hc := intNoShiftDualMap_comp (intNoShiftDualMap cop.inl) h
        have hi := intNoShiftDualMap_invol cop.inl
        exact (congrArg (IntNoShiftCat.comp (intNoShiftDualMap h)) hi.symm).trans hc.symm
      have h2 : IntNoShiftCat.comp (intNoShiftDualMap h) cop.inr = intNoShiftDualMap g := by
        rw [← hg]
        have hc := intNoShiftDualMap_comp (intNoShiftDualMap cop.inr) h
        have hi := intNoShiftDualMap_invol cop.inr
        exact (congrArg (IntNoShiftCat.comp (intNoShiftDualMap h)) hi.symm).trans hc.symm
      have hu := cop.uniq (intNoShiftDualMap f) (intNoShiftDualMap g) (intNoShiftDualMap h) h1 h2
      rw [← intNoShiftDualMap_invol h, hu]
  }
  exact noShift_int_no_binary_product ⟨(S.2, S.1), ⟨prod⟩⟩

end NoShiftCounterexample

end MO514527
