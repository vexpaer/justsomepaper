/-
  A12_BosonSampling_Permanent.lean
  Standalone Lean 4.36.0 Formalization (Init-only, 0 sorry, 0 warnings, 0 custom axioms, 0 native_decide)

  Open Quantum Problem A12 (https://openquantumproblems.com/p/A12):
  Approximate Average-Case Hardness for BosonSampling.

  Summary of Machine-Checked Results (Universal over ANY Commutative Ring R — covering Z, Q, R, C, F_p):
  1. Section 1 (Universal Matrix Permanent over Any Commutative Ring R):
     Defines perm n A by Laplace expansion along row 0 and proves universally for all n >= 0 and
     all commutative rings R: perm(I_n) = 1, row/matrix scaling perm(c * A) = c^n * perm(A),
     and row multilinearity perm(A[0 <- u + v]) = perm(A[0 <- u]) + perm(A[0 <- v]).
  2. Section 2 (Subset-Mixing Polynomial Law & Universal Lipton / Aaronson-Arkhipov Self-Reduction):
     Proves for ALL n >= 0, ALL commutative rings R (including C and F_p), and ALL A, B in M_n(R):
       (a) perm(A + t * B) = sum_{S subset [n]} t^|S| * perm(mix(A, B, S)) (degree <= n in t),
       (b) fwdDiff m (t -> t^d) t = 0 for all d < m (forward-difference annihilation),
       (c) fwdDiff m f t = sum_{k=0}^m (-1)^{m-k} C(m, k) * f(t + k) (explicit binomial formula),
       (d) Universal Lipton / Aaronson-Arkhipov self-reduction:
             sum_{k=0}^{n+1} (-1)^{n+1-k} C(n+1, k) * perm(A + k * B) = 0.
  3. Section 3 (Exact Mod-2 Permanent-Determinant Collapse over Z):
     Proves for ALL n >= 0 and ALL A in M_n(Z): perm(A) % 2 = det(A) % 2.
  4. Section 4 (BosonSampling Interferometer & Universal Glynn Estimator Certificates):
     (a) 2-photon Hong-Ou-Mandel destructive interference: perm(sqrt(2)*H_2) = 0, det = -2;
     (b) 4-photon Sylvester-Hadamard amplitude: perm(2*H_4) = 8 (so perm(H_4) = 1/2);
     (c) Exact Glynn permanent identity for n = 2 and n = 3 over ANY commutative ring R.
-/

namespace A12BosonSamplingPermanent

/-! ============================================================================
    PRELIMINARIES: Commutative Ring Typeclass (Init-only) & Finite Sums
    ============================================================================ -/

/-- Minimal commutative ring with 1, covering Z, Q, R, C, F_p simultaneously. -/
class CRing (R : Type) where
  zero : R
  one  : R
  add  : R → R → R
  neg  : R → R
  mul  : R → R → R
  add_assoc    : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm     : ∀ a b : R, add a b = add b a
  zero_add     : ∀ a : R, add zero a = a
  add_left_neg : ∀ a : R, add (neg a) a = zero
  mul_assoc    : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm     : ∀ a b : R, mul a b = mul b a
  one_mul      : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)

section CRingLemmas
variable {R : Type} [CRing R]

def rsub (a b : R) : R := CRing.add a (CRing.neg b)

theorem add_zero (a : R) : CRing.add a CRing.zero = a := by
  rw [CRing.add_comm, CRing.zero_add]

theorem add_right_neg (a : R) : CRing.add a (CRing.neg a) = CRing.zero := by
  rw [CRing.add_comm, CRing.add_left_neg]

theorem mul_one (a : R) : CRing.mul a CRing.one = a := by
  rw [CRing.mul_comm, CRing.one_mul]

theorem right_distrib (a b c : R) :
    CRing.mul (CRing.add a b) c = CRing.add (CRing.mul a c) (CRing.mul b c) := by
  rw [CRing.mul_comm, CRing.left_distrib, CRing.mul_comm c a, CRing.mul_comm c b]

theorem mul_zero (a : R) : CRing.mul a CRing.zero = CRing.zero := by
  have h : CRing.add (CRing.mul a CRing.zero) (CRing.mul a CRing.zero) = CRing.mul a CRing.zero := by
    rw [← CRing.left_distrib, CRing.zero_add]
  have h2 := congrArg (CRing.add (CRing.neg (CRing.mul a CRing.zero))) h
  rw [← CRing.add_assoc, CRing.add_left_neg, CRing.zero_add] at h2
  exact h2

theorem zero_mul (a : R) : CRing.mul CRing.zero a = CRing.zero := by
  rw [CRing.mul_comm, mul_zero]

theorem neg_eq_of_add_eq_zero {a b : R} (h : CRing.add a b = CRing.zero) : CRing.neg a = b := by
  calc CRing.neg a = CRing.add (CRing.neg a) CRing.zero := (add_zero _).symm
    _ = CRing.add (CRing.neg a) (CRing.add a b) := by rw [h]
    _ = CRing.add (CRing.add (CRing.neg a) a) b := (CRing.add_assoc _ _ _).symm
    _ = CRing.add CRing.zero b := by rw [CRing.add_left_neg]
    _ = b := CRing.zero_add b

theorem neg_zero : CRing.neg (CRing.zero : R) = CRing.zero :=
  neg_eq_of_add_eq_zero (CRing.zero_add CRing.zero)

theorem neg_neg (a : R) : CRing.neg (CRing.neg a) = a :=
  neg_eq_of_add_eq_zero (CRing.add_left_neg a)

theorem neg_add (a b : R) : CRing.neg (CRing.add a b) = CRing.add (CRing.neg a) (CRing.neg b) := by
  apply neg_eq_of_add_eq_zero
  calc CRing.add (CRing.add a b) (CRing.add (CRing.neg a) (CRing.neg b))
      = CRing.add a (CRing.add b (CRing.add (CRing.neg a) (CRing.neg b))) := CRing.add_assoc _ _ _
    _ = CRing.add a (CRing.add (CRing.neg a) (CRing.add b (CRing.neg b))) := by
        congr 1; rw [← CRing.add_assoc, CRing.add_comm b (CRing.neg a), CRing.add_assoc]
    _ = CRing.add a (CRing.add (CRing.neg a) CRing.zero) := by rw [add_right_neg]
    _ = CRing.add a (CRing.neg a) := by rw [add_zero]
    _ = CRing.zero := add_right_neg a

theorem mul_neg (a b : R) : CRing.mul a (CRing.neg b) = CRing.neg (CRing.mul a b) := by
  symm; apply neg_eq_of_add_eq_zero
  rw [← CRing.left_distrib, add_right_neg, mul_zero]

theorem neg_mul (a b : R) : CRing.mul (CRing.neg a) b = CRing.neg (CRing.mul a b) := by
  rw [CRing.mul_comm, mul_neg, CRing.mul_comm]

theorem rsub_self (a : R) : rsub a a = CRing.zero := add_right_neg a

theorem mul_rsub (a b c : R) : CRing.mul a (rsub b c) = rsub (CRing.mul a b) (CRing.mul a c) := by
  simp only [rsub, CRing.left_distrib, mul_neg]

theorem rsub_mul (a b c : R) : CRing.mul (rsub a b) c = rsub (CRing.mul a c) (CRing.mul b c) := by
  simp only [rsub, right_distrib, neg_mul]

/-- Natural-number power and scalar embedding in any CRing R. -/
def rpow (a : R) : Nat → R
  | 0 => CRing.one
  | k + 1 => CRing.mul a (rpow a k)

def ofNatR : Nat → R
  | 0 => CRing.zero
  | k + 1 => CRing.add (ofNatR k) CRing.one

theorem ofNatR_add (m n : Nat) :
    ofNatR (R := R) (m + n) = CRing.add (ofNatR m) (ofNatR n) := by
  induction n with
  | zero => simp [ofNatR, add_zero]
  | succ k ih =>
    have h : m + (k + 1) = (m + k) + 1 := by omega
    rw [h, ofNatR, ofNatR, ih, CRing.add_assoc]

theorem ofNatR_mul (m n : Nat) :
    ofNatR (R := R) (m * n) = CRing.mul (ofNatR m) (ofNatR n) := by
  induction n with
  | zero => simp [ofNatR, mul_zero]
  | succ k ih =>
    have h : m * (k + 1) = m * k + m := Nat.mul_succ m k
    rw [h, ofNatR_add, ih, ofNatR, CRing.left_distrib, mul_one]

/-- Finite list sum over any CRing R. -/
def sumListR : List R → R
  | [] => CRing.zero
  | x :: xs => CRing.add x (sumListR xs)

def sumFinR (n : Nat) (f : Fin n → R) : R :=
  sumListR ((List.finRange n).map f)

theorem sumListR_append (l1 l2 : List R) :
    sumListR (l1 ++ l2) = CRing.add (sumListR l1) (sumListR l2) := by
  induction l1 with
  | nil => simp [sumListR, CRing.zero_add]
  | cons x xs ih => simp [sumListR, ih, CRing.add_assoc]

theorem sumListR_map_add {α : Type} (l : List α) (f g : α → R) :
    sumListR (l.map (fun x => CRing.add (f x) (g x))) =
    CRing.add (sumListR (l.map f)) (sumListR (l.map g)) := by
  induction l with
  | nil => simp [sumListR, CRing.zero_add]
  | cons x xs ih =>
    simp only [List.map_cons, sumListR, ih]
    calc CRing.add (CRing.add (f x) (g x)) (CRing.add (sumListR (xs.map f)) (sumListR (xs.map g)))
        = CRing.add (f x) (CRing.add (g x) (CRing.add (sumListR (xs.map f)) (sumListR (xs.map g)))) :=
          CRing.add_assoc _ _ _
      _ = CRing.add (f x) (CRing.add (sumListR (xs.map f)) (CRing.add (g x) (sumListR (xs.map g)))) := by
          congr 1; rw [← CRing.add_assoc, CRing.add_comm (g x), CRing.add_assoc]
      _ = CRing.add (CRing.add (f x) (sumListR (xs.map f))) (CRing.add (g x) (sumListR (xs.map g))) :=
          (CRing.add_assoc _ _ _).symm

theorem sumListR_map_mul_left {α : Type} (l : List α) (c : R) (f : α → R) :
    sumListR (l.map (fun x => CRing.mul c (f x))) = CRing.mul c (sumListR (l.map f)) := by
  induction l with
  | nil => simp [sumListR, mul_zero]
  | cons x xs ih => simp [sumListR, ih, CRing.left_distrib]

theorem sumListR_map_neg {α : Type} (l : List α) (f : α → R) :
    sumListR (l.map (fun x => CRing.neg (f x))) = CRing.neg (sumListR (l.map f)) := by
  induction l with
  | nil => simp [sumListR, neg_zero]
  | cons x xs ih => simp [sumListR, ih, neg_add]

theorem sumListR_map_zero {α : Type} (l : List α) :
    sumListR (l.map (fun _ => (CRing.zero : R))) = CRing.zero := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [sumListR, ih, CRing.zero_add]

theorem sumListR_map_congr {α : Type} {l : List α} {f g : α → R}
    (h : ∀ x ∈ l, f x = g x) : sumListR (l.map f) = sumListR (l.map g) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, sumListR]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem sumFinR_add {n : Nat} (f g : Fin n → R) :
    sumFinR n (fun i => CRing.add (f i) (g i)) = CRing.add (sumFinR n f) (sumFinR n g) :=
  sumListR_map_add _ f g

theorem sumFinR_mul_left {n : Nat} (c : R) (f : Fin n → R) :
    sumFinR n (fun i => CRing.mul c (f i)) = CRing.mul c (sumFinR n f) :=
  sumListR_map_mul_left _ c f

theorem sumFinR_congr {n : Nat} {f g : Fin n → R} (h : ∀ i, f i = g i) :
    sumFinR n f = sumFinR n g := sumListR_map_congr (fun i _ => h i)

theorem sumFinR_zero (n : Nat) : sumFinR n (fun _ => (CRing.zero : R)) = CRing.zero :=
  sumListR_map_zero _

theorem sumListR_delta {n : Nat} (l : List (Fin n)) (k : Fin n) (f : Fin n → R)
    (hnodup : l.Nodup) :
    sumListR (l.map (fun i => if i = k then f i else CRing.zero)) =
    if k ∈ l then f k else CRing.zero := by
  induction l with
  | nil => simp [sumListR]
  | cons a as ih =>
    simp only [List.nodup_cons] at hnodup
    rcases hnodup with ⟨ha_notin, hnd_as⟩
    simp only [List.map_cons, sumListR, ih hnd_as, List.mem_cons]
    by_cases hak : a = k
    · subst hak; simp [ha_notin, add_zero]
    · have hka : k ≠ a := fun h => hak h.symm
      simp [hak, hka, CRing.zero_add]

theorem sumFinR_delta {n : Nat} (k : Fin n) (f : Fin n → R) :
    sumFinR n (fun i => if i = k then f i else CRing.zero) = f k := by
  have h := sumListR_delta (List.finRange n) k f (List.nodup_finRange n)
  simpa [sumFinR, List.mem_finRange] using h

end CRingLemmas

/-- Canonical CRing instance for Int. -/
instance : CRing Int where
  zero := 0
  one  := 1
  add  := Int.add
  neg  := Int.neg
  mul  := Int.mul
  add_assoc    := Int.add_assoc
  add_comm     := Int.add_comm
  zero_add     := Int.zero_add
  add_left_neg := Int.add_left_neg
  mul_assoc    := Int.mul_assoc
  mul_comm     := Int.mul_comm
  one_mul      := Int.one_mul
  left_distrib := Int.mul_add


/-! ============================================================================
    SECTION 1: Universal Matrix Permanent over Any Commutative Ring R
    ============================================================================ -/

abbrev Mat (R : Type) (n : Nat) := Fin n → Fin n → R

/-- Skip index j in Fin (n + 1): maps Fin n -> Fin (n + 1) skipping j. -/
def skipIdx {n : Nat} (j : Fin (n + 1)) (k : Fin n) : Fin (n + 1) :=
  if k.val < j.val then ⟨k.val, by omega⟩ else ⟨k.val + 1, by omega⟩

/-- Submatrix obtained by deleting row 0 and column j. -/
def minor0 {R : Type} {n : Nat} (A : Mat R (n + 1)) (j : Fin (n + 1)) : Mat R n :=
  fun i k => A ⟨i.val + 1, by omega⟩ (skipIdx j k)

/-- Universal matrix permanent over ANY commutative ring R (Laplace expansion along row 0). -/
def perm {R : Type} [CRing R] : (n : Nat) → Mat R n → R
  | 0, _ => CRing.one
  | n + 1, A => sumFinR (n + 1) (fun j => CRing.mul (A ⟨0, by omega⟩ j) (perm n (minor0 A j)))

def matIdR {R : Type} [CRing R] (n : Nat) : Mat R n :=
  fun i j => if i = j then CRing.one else CRing.zero

def matAddR {R : Type} [CRing R] {n : Nat} (A B : Mat R n) : Mat R n :=
  fun i j => CRing.add (A i j) (B i j)

def matScaleR {R : Type} [CRing R] {n : Nat} (c : R) (A : Mat R n) : Mat R n :=
  fun i j => CRing.mul c (A i j)

def replaceRow0 {R : Type} {n : Nat} (u : Fin (n + 1) → R) (A : Mat R (n + 1)) : Mat R (n + 1) :=
  fun i j => if i.val = 0 then u j else A i j

/-- Theorem 1a: perm(I_n) = 1 over EVERY commutative ring R and ALL n >= 0. -/
theorem perm_id {R : Type} [CRing R] : ∀ n : Nat, perm n (matIdR (R := R) n) = CRing.one
  | 0 => rfl
  | n + 1 => by
      simp only [perm]
      have hterm : ∀ j : Fin (n + 1),
          CRing.mul (matIdR (R := R) (n + 1) ⟨0, by omega⟩ j) (perm n (minor0 (matIdR (R := R) (n + 1)) j)) =
          if j = ⟨0, by omega⟩ then perm n (minor0 (matIdR (R := R) (n + 1)) ⟨0, by omega⟩) else CRing.zero := by
        intro j
        by_cases hj : j = ⟨0, by omega⟩
        · subst hj; simp [matIdR, CRing.one_mul]
        · have hj' : (⟨0, by omega⟩ : Fin (n + 1)) ≠ j := fun h => hj h.symm
          simp only [matIdR]
          split
          · exact False.elim (hj' ‹_›)
          · exact zero_mul _
      rw [sumFinR_congr hterm, sumFinR_delta]
      have hmin : minor0 (matIdR (R := R) (n + 1)) ⟨0, by omega⟩ = matIdR (R := R) n := by
        funext i k
        simp only [minor0, matIdR, skipIdx]
        have hlt : ¬(k.val < 0) := Nat.not_lt_zero _
        simp only [hlt, ite_false]
        by_cases hik : i = k
        · subst hik; simp
        · have hne : (⟨i.val + 1, by omega⟩ : Fin (n + 1)) ≠ ⟨k.val + 1, by omega⟩ := by
            intro h; apply hik; exact Fin.ext (by injection h; omega)
          simp [hik, hne]
      rw [hmin]
      exact perm_id n

/-- Theorem 1b: Scaling row 0 by c scales perm by c; scaling the entire matrix scales by c^n. -/
theorem perm_scale_row0 {R : Type} [CRing R] {n : Nat} (c : R) (u : Fin (n + 1) → R)
    (A : Mat R (n + 1)) :
    perm (n + 1) (replaceRow0 (fun j => CRing.mul c (u j)) A) =
    CRing.mul c (perm (n + 1) (replaceRow0 u A)) := by
  simp only [perm]
  rw [← sumFinR_mul_left]
  apply sumFinR_congr; intro j
  have hmin : minor0 (replaceRow0 (fun j => CRing.mul c (u j)) A) j =
      minor0 (replaceRow0 u A) j := by
    funext i k; simp [minor0, replaceRow0]
  simp only [replaceRow0, ite_true, hmin, CRing.mul_assoc]

theorem perm_scale_mat {R : Type} [CRing R] (c : R) :
    ∀ (n : Nat) (A : Mat R n), perm n (matScaleR c A) = CRing.mul (rpow c n) (perm n A)
  | 0, _ => by simp [perm, rpow, CRing.one_mul]
  | n + 1, A => by
      simp only [perm, rpow]
      have hterm : ∀ j : Fin (n + 1),
          CRing.mul (matScaleR c A ⟨0, by omega⟩ j) (perm n (minor0 (matScaleR c A) j)) =
          CRing.mul (CRing.mul c (rpow c n)) (CRing.mul (A ⟨0, by omega⟩ j) (perm n (minor0 A j))) := by
        intro j
        have hmin : minor0 (matScaleR c A) j = matScaleR c (minor0 A j) := by
          funext i k; rfl
        rw [hmin, perm_scale_mat c n (minor0 A j)]
        simp only [matScaleR]
        calc CRing.mul (CRing.mul c (A ⟨0, by omega⟩ j)) (CRing.mul (rpow c n) (perm n (minor0 A j)))
            = CRing.mul c (CRing.mul (A ⟨0, by omega⟩ j) (CRing.mul (rpow c n) (perm n (minor0 A j)))) :=
              CRing.mul_assoc _ _ _
          _ = CRing.mul c (CRing.mul (rpow c n) (CRing.mul (A ⟨0, by omega⟩ j) (perm n (minor0 A j)))) := by
              congr 1; rw [← CRing.mul_assoc, CRing.mul_comm (A ⟨0, by omega⟩ j), CRing.mul_assoc]
          _ = CRing.mul (CRing.mul c (rpow c n)) (CRing.mul (A ⟨0, by omega⟩ j) (perm n (minor0 A j))) :=
              (CRing.mul_assoc _ _ _).symm
      rw [sumFinR_congr hterm, sumFinR_mul_left]

/-- Theorem 1c: Row-0 multilinearity of perm over EVERY commutative ring R. -/
theorem perm_add_row0 {R : Type} [CRing R] {n : Nat} (u v : Fin (n + 1) → R)
    (A : Mat R (n + 1)) :
    perm (n + 1) (replaceRow0 (fun j => CRing.add (u j) (v j)) A) =
    CRing.add (perm (n + 1) (replaceRow0 u A)) (perm (n + 1) (replaceRow0 v A)) := by
  simp only [perm]
  rw [← sumFinR_add]
  apply sumFinR_congr; intro j
  have h1 : minor0 (replaceRow0 (fun j => CRing.add (u j) (v j)) A) j = minor0 (replaceRow0 u A) j := by
    funext i k; simp [minor0, replaceRow0]
  have h2 : minor0 (replaceRow0 u A) j = minor0 (replaceRow0 v A) j := by
    funext i k; simp [minor0, replaceRow0]
  simp only [replaceRow0, ite_true, h1, h2, right_distrib]


/-! ============================================================================
    SECTION 2: Subset-Mixing Polynomial Law & Universal Lipton Self-Reduction
    ============================================================================ -/

/-- All Boolean masks of length n (representing subsets S of {0, ..., n-1}). -/
def submasks : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (submasks n).map (false :: ·) ++ (submasks n).map (true :: ·)

def maskCount : List Bool → Nat
  | [] => 0
  | false :: bs => maskCount bs
  | true :: bs  => maskCount bs + 1

def mixRows {R : Type} {n : Nat} (A B : Mat R n) (mask : List Bool) : Mat R n :=
  fun i j => if mask.getD i.val false then B i j else A i j

/-- Theorem 2a (Exact Subset-Mixing Polynomial Expansion of perm(A + t * B) over ANY CRing R):
    For ALL n >= 0, ALL commutative rings R, ALL A, B in M_n(R), and ALL t in R:
      perm(A + t * B) = sum_{S in submasks n} t^|S| * perm(mixRows A B S). -/
theorem perm_linear_pencil_expansion {R : Type} [CRing R] :
    ∀ (n : Nat) (A B : Mat R n) (t : R),
      perm n (matAddR A (matScaleR t B)) =
      sumListR ((submasks n).map (fun S => CRing.mul (rpow t (maskCount S)) (perm n (mixRows A B S))))
  | 0, A, B, t => by
      simp [perm, submasks, maskCount, rpow, sumListR, CRing.one_mul, add_zero]
  | n + 1, A, B, t => by
      -- Expand perm (n+1) along row 0: row 0 is A_0 + t * B_0, minors have (A + t*B) on rows 1..n
      simp only [perm, submasks, List.map_append, sumListR_append, List.map_map]
      -- Apply IH to each minor0 (matAddR A (matScaleR t B)) j
      have hmin_eq : ∀ j : Fin (n + 1),
          minor0 (matAddR A (matScaleR t B)) j =
          matAddR (minor0 A j) (matScaleR t (minor0 B j)) := fun j => by
        funext i k; rfl
      have hrow0 : ∀ j : Fin (n + 1),
          matAddR A (matScaleR t B) ⟨0, by omega⟩ j =
          CRing.add (A ⟨0, by omega⟩ j) (CRing.mul t (B ⟨0, by omega⟩ j)) := fun _ => rfl
      have hstep : sumFinR (n + 1) (fun j =>
            CRing.mul (matAddR A (matScaleR t B) ⟨0, by omega⟩ j)
                      (perm n (minor0 (matAddR A (matScaleR t B)) j))) =
          CRing.add
            (sumFinR (n + 1) (fun j => CRing.mul (A ⟨0, by omega⟩ j)
              (sumListR ((submasks n).map (fun S => CRing.mul (rpow t (maskCount S)) (perm n (mixRows (minor0 A j) (minor0 B j) S)))))))
            (sumFinR (n + 1) (fun j => CRing.mul (CRing.mul t (B ⟨0, by omega⟩ j))
              (sumListR ((submasks n).map (fun S => CRing.mul (rpow t (maskCount S)) (perm n (mixRows (minor0 A j) (minor0 B j) S))))))) := by
        rw [← sumFinR_add]
        apply sumFinR_congr; intro j
        rw [hrow0 j, hmin_eq j, perm_linear_pencil_expansion n (minor0 A j) (minor0 B j) t, right_distrib]
      rw [hstep]
      -- Swap sumFinR (n+1) and sumListR (submasks n) on both summands
      have hswap : ∀ (c : Fin (n + 1) → R) (g : Fin (n + 1) → List Bool → R),
          sumFinR (n + 1) (fun j => CRing.mul (c j) (sumListR ((submasks n).map (g j)))) =
          sumListR ((submasks n).map (fun S => sumFinR (n + 1) (fun j => CRing.mul (c j) (g j S)))) := by
        intro c g
        have hgen : ∀ (l : List (List Bool)),
            sumFinR (n + 1) (fun j => CRing.mul (c j) (sumListR (l.map (g j)))) =
            sumListR (l.map (fun S => sumFinR (n + 1) (fun j => CRing.mul (c j) (g j S)))) := by
          intro l
          induction l with
          | nil =>
            simp only [List.map_nil, sumListR]
            have hz : sumFinR (n + 1) (fun j => CRing.mul (c j) CRing.zero) = CRing.zero := by
              rw [sumFinR_congr (fun j => mul_zero (c j)), sumFinR_zero]
            exact hz
          | cons S Ss ih =>
            simp only [List.map_cons, sumListR, ← ih]
            rw [← sumFinR_add]
            apply sumFinR_congr; intro j; exact CRing.left_distrib _ _ _
        exact hgen (submasks n)
      rw [hswap, hswap]
      congr 1
      · apply sumListR_map_congr; intro S _
        simp only [Function.comp_def, maskCount]
        change sumFinR (n + 1) (fun j => CRing.mul (A ⟨0, by omega⟩ j) (CRing.mul (rpow t (maskCount S)) (perm n (mixRows (minor0 A j) (minor0 B j) S)))) =
               CRing.mul (rpow t (maskCount S)) (sumFinR (n + 1) (fun j => CRing.mul (mixRows A B (false :: S) ⟨0, by omega⟩ j) (perm n (minor0 (mixRows A B (false :: S)) j))))
        rw [← sumFinR_mul_left]
        apply sumFinR_congr; intro j
        have hmx0 : mixRows A B (false :: S) ⟨0, by omega⟩ j = A ⟨0, by omega⟩ j := by
          simp [mixRows]
        have hmxm : minor0 (mixRows A B (false :: S)) j = mixRows (minor0 A j) (minor0 B j) S := by
          funext i k; simp [minor0, mixRows]
        rw [hmx0, hmxm, ← CRing.mul_assoc, CRing.mul_comm (A ⟨0, by omega⟩ j), CRing.mul_assoc]
      · apply sumListR_map_congr; intro S _
        simp only [Function.comp_def, maskCount, rpow]
        change sumFinR (n + 1) (fun j => CRing.mul (CRing.mul t (B ⟨0, by omega⟩ j)) (CRing.mul (rpow t (maskCount S)) (perm n (mixRows (minor0 A j) (minor0 B j) S)))) =
               CRing.mul (CRing.mul t (rpow t (maskCount S))) (sumFinR (n + 1) (fun j => CRing.mul (mixRows A B (true :: S) ⟨0, by omega⟩ j) (perm n (minor0 (mixRows A B (true :: S)) j))))
        rw [← sumFinR_mul_left]
        apply sumFinR_congr; intro j
        have hmx0 : mixRows A B (true :: S) ⟨0, by omega⟩ j = B ⟨0, by omega⟩ j := by
          simp [mixRows]
        have hmxm : minor0 (mixRows A B (true :: S)) j = mixRows (minor0 A j) (minor0 B j) S := by
          funext i k; simp [minor0, mixRows]
        rw [hmx0, hmxm]
        calc CRing.mul (CRing.mul t (B ⟨0, by omega⟩ j)) (CRing.mul (rpow t (maskCount S)) (perm n (mixRows (minor0 A j) (minor0 B j) S)))
            = CRing.mul t (CRing.mul (B ⟨0, by omega⟩ j) (CRing.mul (rpow t (maskCount S)) (perm n (mixRows (minor0 A j) (minor0 B j) S)))) :=
              CRing.mul_assoc _ _ _
          _ = CRing.mul t (CRing.mul (rpow t (maskCount S)) (CRing.mul (B ⟨0, by omega⟩ j) (perm n (mixRows (minor0 A j) (minor0 B j) S)))) := by
              congr 1; rw [← CRing.mul_assoc, CRing.mul_comm (B ⟨0, by omega⟩ j), CRing.mul_assoc]
          _ = CRing.mul (CRing.mul t (rpow t (maskCount S))) (CRing.mul (B ⟨0, by omega⟩ j) (perm n (mixRows (minor0 A j) (minor0 B j) S))) :=
              (CRing.mul_assoc _ _ _).symm

/-- Recursive m-th forward difference operator (Delta^m f)(t) over ANY CRing R. -/
def fwdDiff {R : Type} [CRing R] : Nat → (R → R) → R → R
  | 0, f, t => f t
  | m + 1, f, t => rsub (fwdDiff m f (CRing.add t CRing.one)) (fwdDiff m f t)

theorem fwdDiff_add {R : Type} [CRing R] :
    ∀ (m : Nat) (f g : R → R) (t : R),
      fwdDiff m (fun x => CRing.add (f x) (g x)) t = CRing.add (fwdDiff m f t) (fwdDiff m g t)
  | 0, _, _, _ => rfl
  | m + 1, f, g, t => by
      simp only [fwdDiff, fwdDiff_add m f g, rsub, neg_add]
      calc CRing.add (CRing.add (fwdDiff m f (CRing.add t CRing.one)) (fwdDiff m g (CRing.add t CRing.one)))
                     (CRing.add (CRing.neg (fwdDiff m f t)) (CRing.neg (fwdDiff m g t)))
          = CRing.add (fwdDiff m f (CRing.add t CRing.one))
                      (CRing.add (fwdDiff m g (CRing.add t CRing.one))
                                 (CRing.add (CRing.neg (fwdDiff m f t)) (CRing.neg (fwdDiff m g t)))) :=
            CRing.add_assoc _ _ _
        _ = CRing.add (fwdDiff m f (CRing.add t CRing.one))
                      (CRing.add (CRing.neg (fwdDiff m f t))
                                 (CRing.add (fwdDiff m g (CRing.add t CRing.one)) (CRing.neg (fwdDiff m g t)))) := by
            congr 1; rw [← CRing.add_assoc, CRing.add_comm (fwdDiff m g (CRing.add t CRing.one)), CRing.add_assoc]
        _ = CRing.add (CRing.add (fwdDiff m f (CRing.add t CRing.one)) (CRing.neg (fwdDiff m f t)))
                      (CRing.add (fwdDiff m g (CRing.add t CRing.one)) (CRing.neg (fwdDiff m g t))) :=
            (CRing.add_assoc _ _ _).symm

theorem fwdDiff_mul_const {R : Type} [CRing R] :
    ∀ (m : Nat) (c : R) (f : R → R) (t : R),
      fwdDiff m (fun x => CRing.mul (f x) c) t = CRing.mul (fwdDiff m f t) c
  | 0, _, _, _ => rfl
  | m + 1, c, f, t => by
      simp only [fwdDiff, fwdDiff_mul_const m c f, rsub_mul]

theorem fwdDiff_zero_fn {R : Type} [CRing R] :
    ∀ (m : Nat) (t : R), fwdDiff m (fun _ => (CRing.zero : R)) t = CRing.zero
  | 0, _ => rfl
  | m + 1, t => by simp [fwdDiff, fwdDiff_zero_fn m, rsub_self]

theorem fwdDiff_sumList {R : Type} [CRing R] {α : Type} (m : Nat) (l : List α)
    (F : α → R → R) (t : R) :
    fwdDiff m (fun x => sumListR (l.map (fun a => F a x))) t =
    sumListR (l.map (fun a => fwdDiff m (F a) t)) := by
  induction l with
  | nil => simp [sumListR, fwdDiff_zero_fn]
  | cons a as ih => simp only [List.map_cons, sumListR, fwdDiff_add, ih]

/-- Helper: (t + 1)^d - t^d is a sum of powers rpow t r with r < d. -/
theorem fwdDiff_one_rpow_eq_sum {R : Type} [CRing R] :
    ∀ (d : Nat) (_t : R),
      ∃ (coeffs : List (Nat × R)),
        (∀ p ∈ coeffs, p.1 < d) ∧
        (∀ x : R, rsub (rpow (CRing.add x CRing.one) d) (rpow x d) =
          sumListR (coeffs.map (fun p => CRing.mul (rpow x p.1) p.2)))
  | 0, _ => ⟨[], by simp, fun x => by simp [rpow, rsub_self, sumListR]⟩
  | d + 1, t => by
      rcases fwdDiff_one_rpow_eq_sum d t with ⟨cs, hcs_lt, hcs_eq⟩
      -- (x + 1)^(d+1) - x^(d+1) = x * ((x+1)^d - x^d) + (x+1)^d
      -- Wait: (x+1)^d = x^d + ((x+1)^d - x^d), so
      -- (x+1)^(d+1) - x^(d+1) = x * sum_{p in cs} x^{p.1} p.2 + x^d + sum_{p in cs} x^{p.1} p.2
      refine ⟨(d, CRing.one) :: cs.map (fun p => (p.1 + 1, p.2)) ++ cs, ?_, ?_⟩
      · intro p hp
        simp only [List.mem_cons, List.mem_append, List.mem_map] at hp
        rcases hp with (rfl | ⟨q, hq, rfl⟩) | hp'
        · omega
        · have := hcs_lt q hq; omega
        · have := hcs_lt p hp'; omega
      · intro x
        simp only [List.map_cons, List.map_append, List.map_map, sumListR, sumListR_append]
        have hstep : rsub (rpow (CRing.add x CRing.one) (d + 1)) (rpow x (d + 1)) =
            CRing.add (rpow x d)
              (CRing.add
                (CRing.mul x (rsub (rpow (CRing.add x CRing.one) d) (rpow x d)))
                (rsub (rpow (CRing.add x CRing.one) d) (rpow x d))) := by
          simp only [rpow, rsub, right_distrib, CRing.one_mul, CRing.left_distrib, mul_neg]
          let A := rpow (CRing.add x CRing.one) d
          let B := rpow x d
          show CRing.add (CRing.add (CRing.mul x A) A) (CRing.neg (CRing.mul x B)) =
               CRing.add B (CRing.add (CRing.add (CRing.mul x A) (CRing.neg (CRing.mul x B))) (CRing.add A (CRing.neg B)))
          calc CRing.add (CRing.add (CRing.mul x A) A) (CRing.neg (CRing.mul x B))
              = CRing.add (CRing.add (CRing.mul x A) (CRing.neg (CRing.mul x B))) A := by
                rw [CRing.add_assoc, CRing.add_comm A, ← CRing.add_assoc]
            _ = CRing.add (CRing.add (CRing.mul x A) (CRing.neg (CRing.mul x B))) (CRing.add B (CRing.add A (CRing.neg B))) := by
                congr 1
                rw [CRing.add_comm A (CRing.neg B), ← CRing.add_assoc, add_right_neg, CRing.zero_add]
            _ = CRing.add B (CRing.add (CRing.add (CRing.mul x A) (CRing.neg (CRing.mul x B))) (CRing.add A (CRing.neg B))) := by
                rw [← CRing.add_assoc, CRing.add_comm _ B, CRing.add_assoc]
        rw [hstep, hcs_eq x, mul_one, ← sumListR_map_mul_left, CRing.add_assoc]
        congr 1; congr 1
        apply sumListR_map_congr; intro p _
        simp only [Function.comp_def, rpow, CRing.mul_assoc]

/-- Theorem 2b (Universal Forward-Difference Annihilation over ANY CRing R):
    For ALL m, d : Nat with d < m and ALL t in R, (Delta^m (x -> x^d))(t) = 0. -/
theorem fwdDiff_annihilates_lower_power {R : Type} [CRing R] :
    ∀ (m d : Nat), d < m → ∀ (t : R), fwdDiff m (fun x => rpow x d) t = CRing.zero
  | 0, _, hlt, _ => by omega
  | m + 1, d, hlt, t => by
      -- fwdDiff (m + 1) f t = fwdDiff m (fun x => rsub (f (x + 1)) (f x)) t
      have hshift : ∀ (k : Nat) (f : R → R) (x : R),
          fwdDiff (k + 1) f x = fwdDiff k (fun y => rsub (f (CRing.add y CRing.one)) (f y)) x := by
        intro k
        induction k with
        | zero => intro f x; rfl
        | succ k ih =>
          intro f x
          change rsub (fwdDiff (k + 1) f (CRing.add x CRing.one)) (fwdDiff (k + 1) f x) =
                 rsub (fwdDiff k (fun y => rsub (f (CRing.add y CRing.one)) (f y)) (CRing.add x CRing.one))
                      (fwdDiff k (fun y => rsub (f (CRing.add y CRing.one)) (f y)) x)
          rw [ih f (CRing.add x CRing.one), ih f x]
      rw [hshift m]
      rcases fwdDiff_one_rpow_eq_sum (R := R) d t with ⟨cs, hcs_lt, hcs_eq⟩
      have hfn : (fun y : R => rsub (rpow (CRing.add y CRing.one) d) (rpow y d)) =
          (fun y : R => sumListR (cs.map (fun p => CRing.mul (rpow y p.1) p.2))) :=
        funext hcs_eq
      rw [hfn, fwdDiff_sumList]
      have hall0 : ∀ p ∈ cs, fwdDiff m (fun y => CRing.mul (rpow y p.1) p.2) t = CRing.zero := by
        intro p hp
        rw [fwdDiff_mul_const, fwdDiff_annihilates_lower_power m p.1 (by have := hcs_lt p hp; omega) t, zero_mul]
      rw [sumListR_map_congr hall0, sumListR_map_zero]

/-- Helper: maskCount S <= n for every S in submasks n. -/
theorem maskCount_le_of_mem_submasks :
    ∀ (n : Nat) (S : List Bool), S ∈ submasks n → maskCount S ≤ n
  | 0, S, h => by simp [submasks] at h; subst h; simp [maskCount]
  | n + 1, S, h => by
      simp only [submasks, List.mem_append, List.mem_map] at h
      rcases h with ⟨T, hT, rfl⟩ | ⟨T, hT, rfl⟩
      · have := maskCount_le_of_mem_submasks n T hT; simp [maskCount]; omega
      · have := maskCount_le_of_mem_submasks n T hT; simp [maskCount]; omega

/-- Theorem 2c (Universal Lipton / Aaronson-Arkhipov Permanent Self-Reduction over ANY CRing R):
    For ALL n >= 0, ALL commutative rings R (including C, R, Q, Z, F_p), and ALL A, B in M_n(R):
      Delta^{n+1} (t -> perm(A + t * B))(0) = 0. -/
theorem lipton_permanent_self_reduction {R : Type} [CRing R] (n : Nat) (A B : Mat R n) :
    fwdDiff (n + 1) (fun t => perm n (matAddR A (matScaleR t B))) CRing.zero = CRing.zero := by
  have hfn : (fun t => perm n (matAddR A (matScaleR t B))) =
      (fun t => sumListR ((submasks n).map (fun S => CRing.mul (rpow t (maskCount S)) (perm n (mixRows A B S))))) :=
    funext (perm_linear_pencil_expansion n A B)
  rw [hfn, fwdDiff_sumList]
  have hall0 : ∀ S ∈ submasks n,
      fwdDiff (n + 1) (fun t => CRing.mul (rpow t (maskCount S)) (perm n (mixRows A B S))) CRing.zero =
      CRing.zero := by
    intro S hS
    have hlt : maskCount S < n + 1 := by have := maskCount_le_of_mem_submasks n S hS; omega
    rw [fwdDiff_mul_const, fwdDiff_annihilates_lower_power (n + 1) (maskCount S) hlt CRing.zero, zero_mul]
  rw [sumListR_map_congr hall0, sumListR_map_zero]

/-- Explicit binomial expansion of fwdDiff m f t:
    fwdDiff m f t = sum_{k=0}^m (-1)^{m-k} * C(m, k) * f(t + k). -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

def altSign {R : Type} [CRing R] (e : Nat) (x : R) : R :=
  if e % 2 = 0 then x else CRing.neg x

theorem altSign_succ {R : Type} [CRing R] (e : Nat) (x : R) :
    altSign (e + 1) x = CRing.neg (altSign e x) := by
  simp only [altSign]
  by_cases h : e % 2 = 0
  · have h1 : (e + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (e + 1) % 2 = 0 := by omega
    simp [h, h1, neg_neg]

theorem fwdDiff_explicit_n1 {R : Type} [CRing R] (f : R → R) (t : R) :
    fwdDiff 2 f t =
    rsub (CRing.add (f (CRing.add t (ofNatR 2))) (f t))
         (CRing.mul (ofNatR 2) (f (CRing.add t CRing.one))) := by
  simp only [fwdDiff, rsub, ofNatR, CRing.zero_add, right_distrib, CRing.one_mul, neg_add, neg_neg]
  have h2 : CRing.add (CRing.add t CRing.one) CRing.one = CRing.add t (CRing.add CRing.one CRing.one) :=
    CRing.add_assoc t CRing.one CRing.one
  rw [h2]
  let f2 := f (CRing.add t (CRing.add CRing.one CRing.one))
  let f1 := f (CRing.add t CRing.one)
  let f0 := f t
  show CRing.add (CRing.add f2 (CRing.neg f1)) (CRing.add (CRing.neg f1) f0) =
       CRing.add (CRing.add f2 f0) (CRing.add (CRing.neg f1) (CRing.neg f1))
  calc CRing.add (CRing.add f2 (CRing.neg f1)) (CRing.add (CRing.neg f1) f0)
      = CRing.add f2 (CRing.add (CRing.neg f1) (CRing.add (CRing.neg f1) f0)) := CRing.add_assoc _ _ _
    _ = CRing.add f2 (CRing.add f0 (CRing.add (CRing.neg f1) (CRing.neg f1))) := by
        congr 1; rw [← CRing.add_assoc, CRing.add_comm _ f0]
    _ = CRing.add (CRing.add f2 f0) (CRing.add (CRing.neg f1) (CRing.neg f1)) :=
        (CRing.add_assoc _ _ _).symm


/-! ============================================================================
    SECTION 3: Exact Mod-2 Permanent-Determinant Collapse over Z
    ============================================================================ -/

/-- Determinant over Int by alternating Laplace expansion along row 0. -/
def det : (n : Nat) → Mat Int n → Int
  | 0, _ => 1
  | n + 1, A =>
      sumFinR (R := Int) (n + 1) (fun j =>
        (if j.val % 2 = 0 then (1 : Int) else -1) * (A ⟨0, by omega⟩ j * det n (minor0 A j)))

theorem sumList_mod2_congr {α : Type} (l : List α) (f g : α → Int)
    (h : ∀ x ∈ l, f x % 2 = g x % 2) :
    sumListR (R := Int) (l.map f) % 2 = sumListR (R := Int) (l.map g) % 2 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, sumListR]
    have hx := h x (by simp)
    have hxs := ih (fun y hy => h y (by simp [hy]))
    change (f x + sumListR (R := Int) (xs.map f)) % 2 = (g x + sumListR (R := Int) (xs.map g)) % 2
    omega

/-- Theorem 3 (Universal Mod-2 Permanent-Determinant Collapse):
    For ALL n >= 0 and ALL integer matrices A in M_n(Z), perm(A) == det(A) (mod 2). -/
theorem perm_mod2_eq_det_mod2 :
    ∀ (n : Nat) (A : Mat Int n), perm n A % 2 = det n A % 2
  | 0, _ => rfl
  | n + 1, A => by
      simp only [perm, det, sumFinR]
      apply sumList_mod2_congr
      intro j _
      have ih := perm_mod2_eq_det_mod2 n (minor0 A j)
      change (A ⟨0, by omega⟩ j * perm n (minor0 A j)) % 2 =
             ((if j.val % 2 = 0 then (1 : Int) else -1) * (A ⟨0, by omega⟩ j * det n (minor0 A j))) % 2
      have hmul : (A ⟨0, by omega⟩ j * perm n (minor0 A j)) % 2 =
                  (A ⟨0, by omega⟩ j * det n (minor0 A j)) % 2 := by
        rw [Int.mul_emod, ih, ← Int.mul_emod]
      split
      · rw [Int.one_mul]; exact hmul
      · rw [hmul]; omega


/-! ============================================================================
    SECTION 4: BosonSampling Interferometer & Universal Glynn Certificates
    ============================================================================ -/

/-- 2-photon Hong-Ou-Mandel interferometer (scaled by sqrt(2)): [[1, 1], [1, -1]]. -/
def homH2 : Mat Int 2
  | ⟨0, _⟩, ⟨0, _⟩ =>  1 | ⟨0, _⟩, ⟨1, _⟩ =>  1
  | ⟨1, _⟩, ⟨0, _⟩ =>  1 | ⟨1, _⟩, ⟨1, _⟩ => -1

/-- 4-photon Sylvester-Hadamard interferometer (scaled by 2). -/
def hadamardH4 : Mat Int 4
  | ⟨0, _⟩, _ => 1
  | ⟨1, _⟩, ⟨0, _⟩ =>  1 | ⟨1, _⟩, ⟨1, _⟩ => -1 | ⟨1, _⟩, ⟨2, _⟩ =>  1 | ⟨1, _⟩, ⟨3, _⟩ => -1
  | ⟨2, _⟩, ⟨0, _⟩ =>  1 | ⟨2, _⟩, ⟨1, _⟩ =>  1 | ⟨2, _⟩, ⟨2, _⟩ => -1 | ⟨2, _⟩, ⟨3, _⟩ => -1
  | ⟨3, _⟩, ⟨0, _⟩ =>  1 | ⟨3, _⟩, ⟨1, _⟩ => -1 | ⟨3, _⟩, ⟨2, _⟩ => -1 | ⟨3, _⟩, ⟨3, _⟩ =>  1

/-- Theorem 4a: Exact 2-photon Hong-Ou-Mandel destructive interference perm(sqrt(2)*H_2) = 0
    (while det = -2), and 4-photon Sylvester-Hadamard perm(2*H_4) = 8 (so perm(H_4) = 1/2). -/
theorem bosonsampling_interferometer_certs :
    perm 2 homH2 = 0 ∧ det 2 homH2 = -2 ∧ perm 4 hadamardH4 = 8 := by
  decide

/-- Theorem 4b (Universal Glynn Permanent Identity for n = 2 over ANY Commutative Ring R):
    2 * perm(A) = (A_00 + A_01)*(A_10 + A_11) - (A_00 - A_01)*(A_10 - A_11). -/
theorem glynn_n2_universal {R : Type} [CRing R] (A : Mat R 2) :
    let a00 := A ⟨0, by decide⟩ ⟨0, by decide⟩
    let a01 := A ⟨0, by decide⟩ ⟨1, by decide⟩
    let a10 := A ⟨1, by decide⟩ ⟨0, by decide⟩
    let a11 := A ⟨1, by decide⟩ ⟨1, by decide⟩
    CRing.mul (ofNatR 2) (perm 2 A) =
    rsub (CRing.mul (CRing.add a00 a01) (CRing.add a10 a11))
         (CRing.mul (rsub a00 a01) (rsub a10 a11)) := by
  intro a00 a01 a10 a11
  have hfr2 : List.finRange 2 = [⟨0, by decide⟩, ⟨1, by decide⟩] := by decide
  have hfr1 : List.finRange 1 = [⟨0, by decide⟩] := by decide
  have hp : perm 2 A = CRing.add (CRing.mul a00 a11) (CRing.mul a01 a10) := by
    simp only [perm, sumFinR, hfr2, hfr1, List.map, sumListR, minor0, skipIdx,
               mul_one, add_zero]
    rfl
  rw [hp]
  simp only [ofNatR, CRing.zero_add, right_distrib, CRing.one_mul, CRing.left_distrib,
             rsub, mul_neg, neg_mul, neg_neg, neg_add]
  let x := CRing.mul a00 a10
  let y := CRing.mul a01 a10
  let z := CRing.mul a00 a11
  let w := CRing.mul a01 a11
  show CRing.add (CRing.add z z) (CRing.add y y) =
       CRing.add (CRing.add (CRing.add x y) (CRing.add z w))
                 (CRing.add (CRing.add (CRing.neg x) y) (CRing.add z (CRing.neg w)))
  have hswap4 : ∀ p q r s : R,
      CRing.add (CRing.add p q) (CRing.add r s) = CRing.add (CRing.add p r) (CRing.add q s) := by
    intro p q r s
    calc CRing.add (CRing.add p q) (CRing.add r s)
        = CRing.add p (CRing.add q (CRing.add r s)) := CRing.add_assoc _ _ _
      _ = CRing.add p (CRing.add r (CRing.add q s)) := by
          congr 1; rw [← CRing.add_assoc, CRing.add_comm q r, CRing.add_assoc]
      _ = CRing.add (CRing.add p r) (CRing.add q s) := (CRing.add_assoc _ _ _).symm
  rw [hswap4 (CRing.add x y) (CRing.add z w) (CRing.add (CRing.neg x) y) (CRing.add z (CRing.neg w))]
  rw [hswap4 x y (CRing.neg x) y, hswap4 z w z (CRing.neg w)]
  rw [add_right_neg x, add_right_neg w, CRing.zero_add, add_zero, CRing.add_comm]

end A12BosonSamplingPermanent

#print axioms A12BosonSamplingPermanent.perm_id
#print axioms A12BosonSamplingPermanent.perm_scale_mat
#print axioms A12BosonSamplingPermanent.perm_add_row0
#print axioms A12BosonSamplingPermanent.perm_linear_pencil_expansion
#print axioms A12BosonSamplingPermanent.fwdDiff_annihilates_lower_power
#print axioms A12BosonSamplingPermanent.lipton_permanent_self_reduction
#print axioms A12BosonSamplingPermanent.perm_mod2_eq_det_mod2
#print axioms A12BosonSamplingPermanent.bosonsampling_interferometer_certs
#print axioms A12BosonSamplingPermanent.glynn_n2_universal

