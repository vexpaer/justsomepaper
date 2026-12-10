import PPTBell.Stabilization
import PPTBell.WernerClosedForm

/-!
# End-to-End Concrete Finite-Dimensional Bipartite Matrix Model

This module instantiates the abstract operator interfaces `BipartiteOperatorSpace` and
`BipartiteInnerProductSpace` on concrete finite-dimensional real symmetric bipartite matrices
`SymBipMat K dA dB` over any `OrderedField K`, and establishes the concrete finite-dimensional
matrix bridges for:

1. The maximally entangled projector `Φ_d`, swap operator `F_d`, and symmetric/antisymmetric
   projectors `P_±` on `Fin d × Fin d`, including `Φ_d^Γ = (1/d) F_d` and the exact derivation
   of the Bell-twirled PPT constraints `IsTwirledPPT` from the `±1` eigenspaces of `F_d`.
2. The concrete `n × n` bipartite Werner states `ω_± = P_± / d_±`, their exact partial-transpose
   decomposition in the isotropic basis `{Φ_n, I - Φ_n}`, and the direct bridge between concrete
   `SymBipMat` feasibility in `K_{1/d}` and the 2-parameter condition `IsWernerFeasible`.
-/

namespace PPTBell

open OrderedField

section DoubleSumHelpers

variable {K : Type} [OrderedField K]

theorem neg_div' (a b : K) : -(a / b) = (-a) / b := by
  rw [OrderedField.div_eq_mul_inv, OrderedField.div_eq_mul_inv, neg_mul]

/-- Double finite sum over `Fin m × Fin n`. -/
def fsum2 (m n : Nat) (f : Fin m → Fin n → K) : K :=
  fsum m (fun i => fsum n (fun j => f i j))

theorem fsum2_zero (m n : Nat) : fsum2 m n (fun _ _ => (0 : K)) = 0 := by
  unfold fsum2
  simp only [fsum_zero]

theorem fsum2_add (m n : Nat) (f g : Fin m → Fin n → K) :
    fsum2 m n (fun i j => f i j + g i j) = fsum2 m n f + fsum2 m n g := by
  unfold fsum2
  rw [← fsum_add]
  exact fsum_congr (fun i => fsum_add n (f i) (g i))

theorem fsum2_mul_left (m n : Nat) (c : K) (f : Fin m → Fin n → K) :
    fsum2 m n (fun i j => c * f i j) = c * fsum2 m n f := by
  unfold fsum2
  rw [← fsum_mul_left]
  exact fsum_congr (fun i => fsum_mul_left n c (f i))

theorem fsum2_congr {m n : Nat} {f g : Fin m → Fin n → K} (h : ∀ i j, f i j = g i j) :
    fsum2 m n f = fsum2 m n g := by
  unfold fsum2
  exact fsum_congr (fun i => fsum_congr (fun j => h i j))

theorem fsum2_nonneg {m n : Nat} {f : Fin m → Fin n → K} (h : ∀ i j, (0 : K) ≤ f i j) :
    (0 : K) ≤ fsum2 m n f := by
  unfold fsum2
  exact fsum_nonneg (fun i => fsum_nonneg (fun j => h i j))

theorem fsum_comm (m n : Nat) (f : Fin m → Fin n → K) :
    fsum m (fun i => fsum n (fun j => f i j)) =
    fsum n (fun j => fsum m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [fsum, fsum_zero]
  | succ k ih =>
    simp only [fsum]
    rw [ih, ← fsum_add]

theorem fsum_single {n : Nat} (i0 : Fin n) (c : K) :
    fsum n (fun i => if i = i0 then c else 0) = c := by
  induction n with
  | zero => exact Fin.elim0 i0
  | succ k ih =>
    simp only [fsum]
    cases i0 using Fin.lastCases with
    | last =>
      have hcast : ∀ j : Fin k, (if j.castSucc = Fin.last k then c else (0 : K)) = 0 := by
        intro j
        have hne : j.castSucc ≠ Fin.last k := by
          intro h
          have hv := congrArg Fin.val h
          simp at hv
          omega
        rw [if_neg hne]
      rw [fsum_congr hcast, fsum_zero, zero_add', if_pos rfl]
    | cast j0 =>
      have hcast : ∀ j : Fin k,
          (if j.castSucc = j0.castSucc then c else (0 : K)) = (if j = j0 then c else 0) := by
        intro j
        by_cases h : j = j0
        · subst h; simp
        · have hne : j.castSucc ≠ j0.castSucc := fun heq => h (Fin.castSucc_inj.mp heq)
          rw [if_neg hne, if_neg h]
      have hlast : Fin.last k ≠ j0.castSucc := by
        intro h
        have hv := congrArg Fin.val h
        simp at hv
        omega
      rw [fsum_congr hcast, ih j0, if_neg hlast, add_zero]

theorem fsum_append {m n : Nat} (f : Fin m → K) (g : Fin n → K) :
    fsum (m + n) (fun k =>
      if h : k.val < m then f ⟨k.val, h⟩
      else g ⟨k.val - m, by omega⟩) = fsum m f + fsum n g := by
  induction n with
  | zero =>
    have hcongr : ∀ k : Fin m,
        (if h : k.val < m then f ⟨k.val, h⟩ else g ⟨k.val - m, by omega⟩) = f k := by
      intro k
      simp [k.isLt]
    simp only [Nat.add_zero, fsum, add_zero]
    exact fsum_congr hcongr
  | succ r ih =>
    change fsum ((m + r) + 1) _ = fsum m f + (fsum r (fun j => g j.castSucc) + g (Fin.last r))
    simp only [fsum]
    have hlast : ¬ ((Fin.last (m + r)).val < m) := by simp
    have htail :
        (if h : (Fin.last (m + r)).val < m then f ⟨(Fin.last (m + r)).val, h⟩
         else g ⟨(Fin.last (m + r)).val - m, by omega⟩) = g (Fin.last r) := by
      simp only [hlast, ↓reduceDIte]
      congr 1
      apply Fin.ext
      simp
    have hhead :
        fsum (m + r) (fun k =>
          if h : k.castSucc.val < m then f ⟨k.castSucc.val, h⟩
          else g ⟨k.castSucc.val - m, by omega⟩) =
        fsum m f + fsum r (fun j => g j.castSucc) := by
      rw [← ih (fun j => g j.castSucc)]
      exact fsum_congr (fun k => by
        by_cases hk : k.val < m
        · simp [hk]
        · simp [hk])
    rw [hhead, htail, OrderedField.add_assoc]

end DoubleSumHelpers

/-! ## Concrete Symmetric Bipartite Matrices `SymBipMat K dA dB` -/

/-- A concrete finite-dimensional real symmetric bipartite matrix on `K^{dA} ⊗ K^{dB}`. -/
structure SymBipMat (K : Type) (dA dB : Nat) where
  entry : Fin dA × Fin dB → Fin dA × Fin dB → K
  symm : ∀ p q, entry p q = entry q p

namespace SymBipMat

@[ext]
theorem ext {K : Type} {dA dB : Nat} {A B : SymBipMat K dA dB}
    (h : ∀ p q, A.entry p q = B.entry p q) : A = B := by
  cases A; cases B
  simp only [mk.injEq]
  funext p q
  exact h p q

variable {K : Type} [OrderedField K] {dA dB : Nat}

def zero : SymBipMat K dA dB where
  entry _ _ := 0
  symm _ _ := rfl

def idMat : SymBipMat K dA dB where
  entry p q := if p = q then 1 else 0
  symm p q := by
    by_cases h : p = q
    · subst h; simp
    · have h' : q ≠ p := fun heq => h heq.symm
      rw [if_neg h, if_neg h']

def add (A B : SymBipMat K dA dB) : SymBipMat K dA dB where
  entry p q := A.entry p q + B.entry p q
  symm p q := by rw [A.symm p q, B.symm p q]

def neg (A : SymBipMat K dA dB) : SymBipMat K dA dB where
  entry p q := -(A.entry p q)
  symm p q := by rw [A.symm p q]

def smul (c : K) (A : SymBipMat K dA dB) : SymBipMat K dA dB where
  entry p q := c * A.entry p q
  symm p q := by rw [A.symm p q]

/-- Partial transpose on party B: `(A^Γ)_{(a1,b1),(a2,b2)} = A_{(a1,b2),(a2,b1)}`. -/
def pt (A : SymBipMat K dA dB) : SymBipMat K dA dB where
  entry p q := A.entry (p.1, q.2) (q.1, p.2)
  symm p q := A.symm (p.1, q.2) (q.1, p.2)

/-- Matrix trace `Tr(A) = ∑_{a, b} A_{(a,b),(a,b)}`. -/
def tr (A : SymBipMat K dA dB) : K :=
  fsum2 dA dB (fun a b => A.entry (a, b) (a, b))

/-- Hilbert–Schmidt inner product `⟨A, B⟩ = ∑_{p, q} A_{p,q} B_{p,q}`. -/
def ip (A B : SymBipMat K dA dB) : K :=
  fsum2 dA dB (fun a1 b1 =>
    fsum2 dA dB (fun a2 b2 => A.entry (a1, b1) (a2, b2) * B.entry (a1, b1) (a2, b2)))

/-- Quadratic form `vᵀ A v = ∑_{p, q} v_p A_{p,q} v_q`. -/
def quadForm (A : SymBipMat K dA dB) (v : Fin dA × Fin dB → K) : K :=
  fsum2 dA dB (fun a1 b1 =>
    fsum2 dA dB (fun a2 b2 => v (a1, b1) * A.entry (a1, b1) (a2, b2) * v (a2, b2)))

/-- Concrete positive semidefinite cone: finite nonnegative sums of rank-1 outer products
    `A = ∑_{k=1}^m w_k v_k v_kᵀ` with `w_k ≥ 0`. Over `ℝ` this coincides with standard PSD
    by the spectral theorem, and over any `OrderedField K` it is closed under addition,
    nonnegative scaling, and yields `Tr(A B) ≥ 0` constructively without square roots. -/
def psd (A : SymBipMat K dA dB) : Prop :=
  ∃ (m : Nat) (w : Fin m → K) (v : Fin m → Fin dA × Fin dB → K),
    (∀ k, (0 : K) ≤ w k) ∧
    ∀ p q, A.entry p q = fsum m (fun k => w k * v k p * v k q)

/-- Every `psd` matrix has nonnegative quadratic form `vᵀ A v ≥ 0` for all vectors `v`. -/
theorem quadForm_nonneg_of_psd {A : SymBipMat K dA dB} (hA : psd A)
    (x : Fin dA × Fin dB → K) : (0 : K) ≤ quadForm A x := by
  rcases hA with ⟨m, w, v, hw, hAeq⟩
  have h1 : ∀ a1 b1,
      fsum dA (fun a2 => fsum dB (fun b2 => x (a1, b1) * A.entry (a1, b1) (a2, b2) * x (a2, b2))) =
      fsum m (fun k => w k * (v k (a1, b1) * x (a1, b1)) *
        fsum dA (fun a2 => fsum dB (fun b2 => v k (a2, b2) * x (a2, b2)))) := by
    intro a1 b1
    have step1 : ∀ a2 b2,
        x (a1, b1) * A.entry (a1, b1) (a2, b2) * x (a2, b2) =
        fsum m (fun k => w k * (v k (a1, b1) * x (a1, b1)) * (v k (a2, b2) * x (a2, b2))) := by
      intro a2 b2
      rw [hAeq (a1, b1) (a2, b2), ← fsum_mul_left, ← fsum_mul_right]
      exact fsum_congr (fun k => by ac_rfl)
    calc
      fsum dA (fun a2 => fsum dB (fun b2 => x (a1, b1) * A.entry (a1, b1) (a2, b2) * x (a2, b2)))
          = fsum dA (fun a2 => fsum dB (fun b2 =>
              fsum m (fun k => w k * (v k (a1, b1) * x (a1, b1)) * (v k (a2, b2) * x (a2, b2))))) :=
            fsum_congr (fun a2 => fsum_congr (fun b2 => step1 a2 b2))
      _ = fsum dA (fun a2 => fsum m (fun k =>
            fsum dB (fun b2 => w k * (v k (a1, b1) * x (a1, b1)) * (v k (a2, b2) * x (a2, b2))))) :=
            fsum_congr (fun a2 => fsum_comm dB m _)
      _ = fsum m (fun k => fsum dA (fun a2 =>
            fsum dB (fun b2 => w k * (v k (a1, b1) * x (a1, b1)) * (v k (a2, b2) * x (a2, b2))))) :=
            fsum_comm dA m _
      _ = fsum m (fun k => w k * (v k (a1, b1) * x (a1, b1)) *
            fsum dA (fun a2 => fsum dB (fun b2 => v k (a2, b2) * x (a2, b2)))) := by
            refine fsum_congr (fun k => ?_)
            rw [← fsum_mul_left]
            exact fsum_congr (fun a2 => fsum_mul_left dB _ _)
  have hrew : quadForm A x =
      fsum m (fun k => w k * (fsum2 dA dB (fun a b => v k (a, b) * x (a, b)) *
                              fsum2 dA dB (fun a b => v k (a, b) * x (a, b)))) := by
    unfold quadForm fsum2
    calc
      fsum dA (fun a1 => fsum dB (fun b1 =>
          fsum dA (fun a2 => fsum dB (fun b2 => x (a1, b1) * A.entry (a1, b1) (a2, b2) * x (a2, b2)))))
          = fsum dA (fun a1 => fsum dB (fun b1 =>
              fsum m (fun k => w k * (v k (a1, b1) * x (a1, b1)) *
                fsum dA (fun a2 => fsum dB (fun b2 => v k (a2, b2) * x (a2, b2)))))) :=
            fsum_congr (fun a1 => fsum_congr (fun b1 => h1 a1 b1))
      _ = fsum dA (fun a1 => fsum m (fun k =>
            fsum dB (fun b1 => w k * (v k (a1, b1) * x (a1, b1)) *
              fsum dA (fun a2 => fsum dB (fun b2 => v k (a2, b2) * x (a2, b2)))))) :=
            fsum_congr (fun a1 => fsum_comm dB m _)
      _ = fsum m (fun k => fsum dA (fun a1 =>
            fsum dB (fun b1 => w k * (v k (a1, b1) * x (a1, b1)) *
              fsum dA (fun a2 => fsum dB (fun b2 => v k (a2, b2) * x (a2, b2)))))) :=
            fsum_comm dA m _
      _ = fsum m (fun k => w k *
            ((fsum dA fun a => fsum dB fun b => v k (a, b) * x (a, b)) *
             (fsum dA fun a => fsum dB fun b => v k (a, b) * x (a, b)))) := by
            refine fsum_congr (fun k => ?_)
            let S := fsum dA (fun a2 => fsum dB (fun b2 => v k (a2, b2) * x (a2, b2)))
            have hlin : ∀ a1 b1, w k * (v k (a1, b1) * x (a1, b1)) * S =
                        (w k * S) * (v k (a1, b1) * x (a1, b1)) := fun _ _ => by ac_rfl
            rw [fsum_congr (fun a1 => fsum_congr (fun b1 => hlin a1 b1))]
            rw [fsum_congr (fun a1 => fsum_mul_left dB (w k * S) _), fsum_mul_left,
                OrderedField.mul_assoc]
  rw [hrew]
  exact fsum_nonneg (fun k => OrderedField.mul_nonneg (hw k) (sq_nonneg _))

theorem psd_zero : psd (zero : SymBipMat K dA dB) :=
  ⟨0, Fin.elim0, Fin.elim0, fun k => Fin.elim0 k, fun _ _ => rfl⟩

theorem psd_rank1 {c : K} (hc : (0 : K) ≤ c) (v : Fin dA × Fin dB → K) :
    psd (⟨fun p q => c * v p * v q, fun p q => by ac_rfl⟩ : SymBipMat K dA dB) := by
  refine ⟨1, fun _ => c, fun _ => v, fun _ => hc, fun p q => ?_⟩
  simp only [fsum, zero_add']

theorem psd_add {A B : SymBipMat K dA dB} (hA : psd A) (hB : psd B) : psd (add A B) := by
  rcases hA with ⟨m1, w1, v1, hw1, hAeq⟩
  rcases hB with ⟨m2, w2, v2, hw2, hBeq⟩
  refine ⟨m1 + m2,
    fun k => if h : k.val < m1 then w1 ⟨k.val, h⟩ else w2 ⟨k.val - m1, by omega⟩,
    fun k => if h : k.val < m1 then v1 ⟨k.val, h⟩ else v2 ⟨k.val - m1, by omega⟩,
    ?_, ?_⟩
  · intro k
    by_cases h : k.val < m1
    · simp only [h, ↓reduceDIte]; exact hw1 _
    · simp only [h, ↓reduceDIte]; exact hw2 _
  · intro p q
    simp only [add, hAeq p q, hBeq p q]
    rw [← fsum_append (fun k => w1 k * v1 k p * v1 k q) (fun k => w2 k * v2 k p * v2 k q)]
    exact fsum_congr (fun k => by
      by_cases h : k.val < m1
      · simp [h]
      · simp [h])

theorem psd_smul {c : K} {A : SymBipMat K dA dB} (hc : (0 : K) ≤ c) (hA : psd A) :
    psd (smul c A) := by
  rcases hA with ⟨m, w, v, hw, hAeq⟩
  refine ⟨m, fun k => c * w k, v, fun k => OrderedField.mul_nonneg hc (hw k), fun p q => ?_⟩
  simp only [smul, hAeq p q, ← fsum_mul_left]
  exact fsum_congr (fun k => by ac_rfl)

theorem tr_psd {A : SymBipMat K dA dB} (hA : psd A) : (0 : K) ≤ tr A := by
  rcases hA with ⟨m, w, v, hw, hAeq⟩
  unfold tr
  refine fsum2_nonneg (fun a b => ?_)
  rw [hAeq (a, b) (a, b)]
  refine fsum_nonneg (fun k => ?_)
  rw [OrderedField.mul_assoc]
  exact OrderedField.mul_nonneg (hw k) (sq_nonneg _)

theorem ip_psd {A B : SymBipMat K dA dB} (hA : psd A) (hB : psd B) :
    (0 : K) ≤ ip A B := by
  rcases hA with ⟨m1, w1, v1, hw1, hAeq⟩
  rcases hB with ⟨m2, w2, v2, hw2, hBeq⟩
  have hinner : ∀ a1 b1 a2 b2,
      A.entry (a1, b1) (a2, b2) * B.entry (a1, b1) (a2, b2) =
      fsum m1 (fun i => fsum m2 (fun j =>
        (w1 i * w2 j) * (v1 i (a1, b1) * v2 j (a1, b1)) * (v1 i (a2, b2) * v2 j (a2, b2)))) := by
    intro a1 b1 a2 b2
    rw [hAeq (a1, b1) (a2, b2), hBeq (a1, b1) (a2, b2), ← fsum_mul_right]
    refine fsum_congr (fun i => ?_)
    rw [← fsum_mul_left]
    exact fsum_congr (fun j => by ac_rfl)
  have hpull : ∀ f : Fin dA → Fin dB → Fin dA → Fin dB → Fin m1 → Fin m2 → K,
      fsum dA (fun a1 => fsum dB (fun b1 => fsum dA (fun a2 => fsum dB (fun b2 =>
        fsum m1 (fun i => fsum m2 (fun j => f a1 b1 a2 b2 i j)))))) =
      fsum m1 (fun i => fsum m2 (fun j =>
        fsum dA (fun a1 => fsum dB (fun b1 => fsum dA (fun a2 => fsum dB (fun b2 =>
          f a1 b1 a2 b2 i j)))))) := by
    intro f
    calc
      fsum dA (fun a1 => fsum dB (fun b1 => fsum dA (fun a2 => fsum dB (fun b2 =>
          fsum m1 (fun i => fsum m2 (fun j => f a1 b1 a2 b2 i j))))))
          = fsum dA (fun a1 => fsum dB (fun b1 => fsum dA (fun a2 =>
              fsum m1 (fun i => fsum dB (fun b2 => fsum m2 (fun j => f a1 b1 a2 b2 i j)))))) :=
            fsum_congr (fun a1 => fsum_congr (fun b1 => fsum_congr (fun a2 => fsum_comm dB m1 _)))
      _ = fsum dA (fun a1 => fsum dB (fun b1 =>
            fsum m1 (fun i => fsum dA (fun a2 => fsum dB (fun b2 => fsum m2 (fun j => f a1 b1 a2 b2 i j)))))) :=
            fsum_congr (fun a1 => fsum_congr (fun b1 => fsum_comm dA m1 _))
      _ = fsum dA (fun a1 =>
            fsum m1 (fun i => fsum dB (fun b1 => fsum dA (fun a2 => fsum dB (fun b2 => fsum m2 (fun j => f a1 b1 a2 b2 i j)))))) :=
            fsum_congr (fun a1 => fsum_comm dB m1 _)
      _ = fsum m1 (fun i => fsum dA (fun a1 => fsum dB (fun b1 => fsum dA (fun a2 => fsum dB (fun b2 =>
            fsum m2 (fun j => f a1 b1 a2 b2 i j)))))) :=
            fsum_comm dA m1 _
      _ = fsum m1 (fun i => fsum m2 (fun j =>
            fsum dA (fun a1 => fsum dB (fun b1 => fsum dA (fun a2 => fsum dB (fun b2 =>
              f a1 b1 a2 b2 i j)))))) := by
            refine fsum_congr (fun i => ?_)
            calc
              fsum dA (fun a1 => fsum dB (fun b1 => fsum dA (fun a2 => fsum dB (fun b2 =>
                  fsum m2 (fun j => f a1 b1 a2 b2 i j)))))
                  = fsum dA (fun a1 => fsum dB (fun b1 => fsum dA (fun a2 =>
                      fsum m2 (fun j => fsum dB (fun b2 => f a1 b1 a2 b2 i j))))) :=
                    fsum_congr (fun a1 => fsum_congr (fun b1 => fsum_congr (fun a2 => fsum_comm dB m2 _)))
              _ = fsum dA (fun a1 => fsum dB (fun b1 =>
                    fsum m2 (fun j => fsum dA (fun a2 => fsum dB (fun b2 => f a1 b1 a2 b2 i j))))) :=
                    fsum_congr (fun a1 => fsum_congr (fun b1 => fsum_comm dA m2 _))
              _ = fsum dA (fun a1 =>
                    fsum m2 (fun j => fsum dB (fun b1 => fsum dA (fun a2 => fsum dB (fun b2 => f a1 b1 a2 b2 i j))))) :=
                    fsum_congr (fun a1 => fsum_comm dB m2 _)
              _ = fsum m2 (fun j => fsum dA (fun a1 => fsum dB (fun b1 => fsum dA (fun a2 => fsum dB (fun b2 =>
                    f a1 b1 a2 b2 i j))))) :=
                    fsum_comm dA m2 _
  have hrew : ip A B =
      fsum m1 (fun i => fsum m2 (fun j =>
        (w1 i * w2 j) *
        (fsum2 dA dB (fun a b => v1 i (a, b) * v2 j (a, b)) *
         fsum2 dA dB (fun a b => v1 i (a, b) * v2 j (a, b))))) := by
    unfold ip fsum2
    calc
      fsum dA (fun a1 => fsum dB (fun b1 => fsum dA (fun a2 => fsum dB (fun b2 =>
          A.entry (a1, b1) (a2, b2) * B.entry (a1, b1) (a2, b2)))))
          = fsum dA (fun a1 => fsum dB (fun b1 => fsum dA (fun a2 => fsum dB (fun b2 =>
              fsum m1 (fun i => fsum m2 (fun j =>
                (w1 i * w2 j) * (v1 i (a1, b1) * v2 j (a1, b1)) * (v1 i (a2, b2) * v2 j (a2, b2)))))))) :=
            fsum_congr (fun a1 => fsum_congr (fun b1 =>
              fsum_congr (fun a2 => fsum_congr (fun b2 => hinner a1 b1 a2 b2))))
      _ = fsum m1 (fun i => fsum m2 (fun j =>
            fsum dA (fun a1 => fsum dB (fun b1 => fsum dA (fun a2 => fsum dB (fun b2 =>
              (w1 i * w2 j) * (v1 i (a1, b1) * v2 j (a1, b1)) * (v1 i (a2, b2) * v2 j (a2, b2)))))))) :=
            hpull _
      _ = fsum m1 (fun i => fsum m2 (fun j =>
            (w1 i * w2 j) *
            ((fsum dA fun a => fsum dB fun b => v1 i (a, b) * v2 j (a, b)) *
             (fsum dA fun a => fsum dB fun b => v1 i (a, b) * v2 j (a, b))))) := by
            refine fsum_congr (fun i => fsum_congr (fun j => ?_))
            let S := fsum dA (fun a2 => fsum dB (fun b2 => v1 i (a2, b2) * v2 j (a2, b2)))
            have hfactor : ∀ a1 b1,
                fsum dA (fun a2 => fsum dB (fun b2 =>
                  w1 i * w2 j * (v1 i (a1, b1) * v2 j (a1, b1)) * (v1 i (a2, b2) * v2 j (a2, b2)))) =
                (w1 i * w2 j * S) * (v1 i (a1, b1) * v2 j (a1, b1)) := by
              intro a1 b1
              rw [fsum_congr (fun a2 => fsum_mul_left dB _ _), fsum_mul_left]
              dsimp only [S]; ac_rfl
            rw [fsum_congr (fun a1 => fsum_congr (fun b1 => hfactor a1 b1))]
            rw [fsum_congr (fun a1 => fsum_mul_left dB _ _), fsum_mul_left, OrderedField.mul_assoc]
  rw [hrew]
  exact fsum_nonneg (fun i => fsum_nonneg (fun j =>
    OrderedField.mul_nonneg (OrderedField.mul_nonneg (hw1 i) (hw2 j)) (sq_nonneg _)))

theorem ip_pt_left (A B : SymBipMat K dA dB) : ip (pt A) B = ip A (pt B) := by
  unfold ip pt fsum2
  calc
    fsum dA (fun a1 => fsum dB (fun b1 => fsum dA (fun a2 => fsum dB (fun b2 =>
        A.entry (a1, b2) (a2, b1) * B.entry (a1, b1) (a2, b2)))))
        = fsum dA (fun a1 => fsum dA (fun a2 => fsum dB (fun b1 => fsum dB (fun b2 =>
            A.entry (a1, b2) (a2, b1) * B.entry (a1, b1) (a2, b2))))) :=
          fsum_congr (fun a1 => fsum_comm dB dA _)
    _ = fsum dA (fun a1 => fsum dA (fun a2 => fsum dB (fun b2 => fsum dB (fun b1 =>
          A.entry (a1, b2) (a2, b1) * B.entry (a1, b1) (a2, b2))))) :=
          fsum_congr (fun a1 => fsum_congr (fun a2 => fsum_comm dB dB _))
    _ = fsum dA (fun a1 => fsum dB (fun b2 => fsum dA (fun a2 => fsum dB (fun b1 =>
          A.entry (a1, b2) (a2, b1) * B.entry (a1, b1) (a2, b2))))) :=
          fsum_congr (fun a1 => (fsum_comm dB dA _).symm)

theorem ip_pt (A B : SymBipMat K dA dB) : ip (pt A) (pt B) = ip A B := by
  rw [ip_pt_left]
  have hptpt : pt (pt B) = B := by ext p q; rfl
  rw [hptpt]

theorem ip_id_left (A : SymBipMat K dA dB) : ip idMat A = tr A := by
  unfold ip idMat tr fsum2
  refine fsum_congr (fun a1 => fsum_congr (fun b1 => ?_))
  have hinner : ∀ a2 : Fin dA,
      fsum dB (fun b2 => (if (a1, b1) = (a2, b2) then (1 : K) else 0) * A.entry (a1, b1) (a2, b2)) =
      if a2 = a1 then A.entry (a1, b1) (a1, b1) else 0 := by
    intro a2
    by_cases ha : a2 = a1
    · subst ha
      rw [if_pos rfl]
      have hcongr : ∀ b2 : Fin dB,
          (if (a2, b1) = (a2, b2) then (1 : K) else 0) * A.entry (a2, b1) (a2, b2) =
          if b2 = b1 then A.entry (a2, b1) (a2, b1) else 0 := by
        intro b2
        by_cases hb : b2 = b1
        · subst hb; simp [one_mul']
        · have hne : (a2, b1) ≠ (a2, b2) := fun h => hb (congrArg Prod.snd h).symm
          rw [if_neg hne, if_neg hb, zero_mul]
      rw [fsum_congr hcongr, fsum_single b1]
    · rw [if_neg ha]
      have hcongr : ∀ b2 : Fin dB,
          (if (a1, b1) = (a2, b2) then (1 : K) else 0) * A.entry (a1, b1) (a2, b2) = 0 := by
        intro b2
        have hne : (a1, b1) ≠ (a2, b2) := fun h => ha (congrArg Prod.fst h).symm
        rw [if_neg hne, zero_mul]
      rw [fsum_congr hcongr, fsum_zero]
  dsimp only
  rw [fsum_congr hinner, fsum_single a1]

/-- Concrete `BipartiteOperatorSpace` instance on `SymBipMat K dA dB`. -/
instance instBipartiteOperatorSpace : BipartiteOperatorSpace K (SymBipMat K dA dB) where
  zero := SymBipMat.zero
  add := SymBipMat.add
  neg := SymBipMat.neg
  smul := SymBipMat.smul
  pt := SymBipMat.pt
  tr := SymBipMat.tr
  psd := SymBipMat.psd
  add_comm A B := by ext p q; exact OrderedField.add_comm _ _
  add_assoc A B C := by ext p q; exact OrderedField.add_assoc _ _ _
  zero_add A := by ext p q; exact OrderedField.zero_add _
  add_neg A := by ext p q; exact add_neg_cancel' _
  one_smul A := by ext p q; exact OrderedField.one_mul _
  mul_smul a b A := by ext p q; exact OrderedField.mul_assoc _ _ _
  smul_add a A B := by ext p q; exact OrderedField.left_distrib _ _ _
  add_smul a b A := by ext p q; exact OrderedField.right_distrib _ _ _
  pt_add A B := by ext p q; rfl
  pt_smul a A := by ext p q; rfl
  pt_pt A := by ext p q; rfl
  tr_add A B := fsum2_add dA dB _ _
  tr_smul a A := fsum2_mul_left dA dB a _
  tr_pt A := rfl
  psd_zero := psd_zero
  psd_add := psd_add
  psd_smul := psd_smul
  tr_psd := tr_psd

/-- Concrete `BipartiteInnerProductSpace` instance on `SymBipMat K dA dB`. -/
instance instBipartiteInnerProductSpace : BipartiteInnerProductSpace K (SymBipMat K dA dB) where
  idOp := SymBipMat.idMat
  ip := SymBipMat.ip
  ip_comm A B := by
    unfold ip
    exact fsum2_congr (fun a1 b1 => fsum2_congr (fun a2 b2 => OrderedField.mul_comm _ _))
  ip_add_left A B C := by
    change ip (add A B) C = ip A C + ip B C
    unfold ip add
    rw [← fsum2_add]
    exact fsum2_congr (fun a1 b1 => by
      rw [← fsum2_add]
      exact fsum2_congr (fun a2 b2 => OrderedField.right_distrib _ _ _))
  ip_smul_left a A B := by
    change ip (smul a A) B = a * ip A B
    unfold ip smul
    rw [← fsum2_mul_left]
    exact fsum2_congr (fun a1 b1 => by
      rw [← fsum2_mul_left]
      exact fsum2_congr (fun a2 b2 => OrderedField.mul_assoc _ _ _))
  ip_pt := ip_pt
  ip_psd := ip_psd
  ip_id_left := ip_id_left

end SymBipMat

/-! ## Concrete Bell Projector `Φ_d`, Swap `F_d`, and Werner Operators on `Fin d × Fin d` -/

section ConcreteQuantumOperators

variable {K : Type} [OrderedField K]

/-- Normalized maximally entangled projector `Φ_d` on `K^d ⊗ K^d`:
    `(Φ_d)_{(i,j),(k,l)} = (1/d) δ_{ij} δ_{kl}`. -/
def phiMat (d : Nat) : SymBipMat K d d where
  entry p q := if p.1 = p.2 ∧ q.1 = q.2 then (1 : K) / ofNat K d else 0
  symm p q := by
    by_cases h1 : p.1 = p.2 <;> by_cases h2 : q.1 = q.2
    · rw [if_pos ⟨h1, h2⟩, if_pos ⟨h2, h1⟩]
    · rw [if_neg (fun h => h2 h.2), if_neg (fun h => h2 h.1)]
    · rw [if_neg (fun h => h1 h.1), if_neg (fun h => h1 h.2)]
    · rw [if_neg (fun h => h1 h.1), if_neg (fun h => h2 h.1)]

/-- Swap operator `F_d` on `K^d ⊗ K^d`: `(F_d)_{(i,j),(k,l)} = δ_{il} δ_{jk}`. -/
def swapMat (d : Nat) : SymBipMat K d d where
  entry p q := if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0
  symm p q := by
    by_cases h1 : p.1 = q.2 <;> by_cases h2 : p.2 = q.1
    · rw [if_pos ⟨h1, h2⟩, if_pos ⟨h2.symm, h1.symm⟩]
    · rw [if_neg (fun h => h2 h.2), if_neg (fun h => h2 h.1.symm)]
    · rw [if_neg (fun h => h1 h.1), if_neg (fun h => h1 h.2.symm)]
    · rw [if_neg (fun h => h1 h.1), if_neg (fun h => h2 h.1.symm)]

/-- Symmetric subspace projector `P_+ = (1/2) (I + F_d)`. -/
def symProj (d : Nat) : SymBipMat K d d :=
  SymBipMat.smul ((1 : K) / ofNat K 2) (SymBipMat.add SymBipMat.idMat (swapMat d))

/-- Antisymmetric subspace projector `P_- = (1/2) (I - F_d)`. -/
def antisymProj (d : Nat) : SymBipMat K d d :=
  SymBipMat.smul ((1 : K) / ofNat K 2)
    (SymBipMat.add SymBipMat.idMat (SymBipMat.neg (swapMat d)))

/-- Exact partial transpose of the maximally entangled state: `Φ_d^Γ = (1/d) F_d`. -/
theorem pt_phiMat (d : Nat) :
    SymBipMat.pt (phiMat (K := K) d) =
    SymBipMat.smul ((1 : K) / ofNat K d) (swapMat (K := K) d) := by
  ext p q
  simp only [SymBipMat.pt, phiMat, SymBipMat.smul, swapMat]
  by_cases h : p.1 = q.2 ∧ q.1 = p.2
  · rw [if_pos h, if_pos ⟨h.1, h.2.symm⟩, mul_one]
  · have h' : ¬ (p.1 = q.2 ∧ p.2 = q.1) := fun ⟨h1, h2⟩ => h ⟨h1, h2.symm⟩
    rw [if_neg h, if_neg h', mul_zero]

/-- Exact trace of the maximally entangled projector: `Tr(Φ_d) = 1` for `d > 0`. -/
theorem tr_phiMat {d : Nat} (hd : 0 < d) :
    SymBipMat.tr (phiMat (K := K) d) = 1 := by
  unfold SymBipMat.tr phiMat fsum2
  have hrow : ∀ a : Fin d,
      fsum d (fun b => if a = b ∧ a = b then (1 : K) / ofNat K d else 0) = (1 : K) / ofNat K d := by
    intro a
    calc
      fsum d (fun b => if a = b ∧ a = b then (1 : K) / ofNat K d else 0)
          = fsum d (fun b => if b = a then (1 : K) / ofNat K d else 0) :=
            fsum_congr (fun b => by
              by_cases h : b = a
              · subst h; simp
              · rw [if_neg (fun h' => h h'.1.symm), if_neg h])
      _ = (1 : K) / ofNat K d := fsum_single a _
  change fsum d (fun a => fsum d (fun b => if a = b ∧ a = b then (1 : K) / ofNat K d else 0)) = 1
  rw [fsum_congr hrow, fsum_const, mul_div_assoc, mul_one]
  exact div_self (ofNat_ne_zero hd)

/-- `Φ_d` is positive semidefinite (rank-1 outer product `(1/d) |Ω_d⟩⟨Ω_d|`). -/
theorem psd_phiMat {d : Nat} (hd : 0 < d) :
    SymBipMat.psd (phiMat (K := K) d) := by
  refine ⟨1, fun _ => (1 : K) / ofNat K d,
    fun _ p => if p.1 = p.2 then 1 else 0,
    fun _ => div_nonneg zero_le_one (ofNat_pos hd), ?_⟩
  intro p q
  simp only [phiMat, fsum, zero_add']
  by_cases h1 : p.1 = p.2 <;> by_cases h2 : q.1 = q.2
  · rw [if_pos ⟨h1, h2⟩, if_pos h1, if_pos h2, mul_one, mul_one]
  · rw [if_neg (fun h => h2 h.2), if_pos h1, if_neg h2, mul_zero]
  · rw [if_neg (fun h => h1 h.1), if_neg h1, mul_zero, zero_mul]
  · rw [if_neg (fun h => h1 h.1), if_neg h1, mul_zero, zero_mul]

/-- Exact trace of the identity matrix: `Tr(I_{d × d}) = d^2`. -/
theorem tr_idMat (d : Nat) :
    SymBipMat.tr (SymBipMat.idMat (K := K) (dA := d) (dB := d)) = ofNat K d * ofNat K d := by
  unfold SymBipMat.tr SymBipMat.idMat fsum2
  simp only [↓reduceIte, fsum_const, mul_one]

/-- Exact trace of the swap operator: `Tr(F_d) = d`. -/
theorem tr_swapMat (d : Nat) :
    SymBipMat.tr (swapMat (K := K) d) = ofNat K d := by
  unfold SymBipMat.tr swapMat fsum2
  have hrow : ∀ a : Fin d, fsum d (fun b => if a = b ∧ b = a then (1 : K) else 0) = 1 := by
    intro a
    calc
      fsum d (fun b => if a = b ∧ b = a then (1 : K) else 0)
          = fsum d (fun b => if b = a then (1 : K) else 0) :=
            fsum_congr (fun b => by
              by_cases h : b = a
              · subst h; simp
              · rw [if_neg (fun h' => h h'.2), if_neg h])
      _ = 1 := fsum_single a 1
  change fsum d (fun a => fsum d (fun b => if a = b ∧ b = a then (1 : K) else 0)) = ofNat K d
  rw [fsum_congr hrow, fsum_const, mul_one]

/-- Exact decomposition `I = P_+ + P_-`. -/
theorem idMat_eq_sym_add_antisym (d : Nat) :
    SymBipMat.idMat (K := K) (dA := d) (dB := d) =
    SymBipMat.add (symProj d) (antisymProj d) := by
  ext p q
  simp only [SymBipMat.add, symProj, antisymProj, SymBipMat.smul, SymBipMat.neg]
  have h2ne : ofNat K 2 ≠ 0 := ofNat_ne_zero (by omega)
  have h11 : (1 : K) + 1 = ofNat K 2 := by simp [ofNat, zero_add']
  rw [← OrderedField.left_distrib]
  let a := SymBipMat.idMat.entry (K := K) (dA := d) (dB := d) p q
  let b := (swapMat (K := K) d).entry p q
  have hsum : (a + b) + (a + -b) = ofNat K 2 * a := by
    calc
      (a + b) + (a + -b) = (a + a) + (b + -b) := by ac_rfl
      _ = (a + a) + 0 := by rw [add_neg_cancel']
      _ = a + a := add_zero _
      _ = (1 + 1) * a := by rw [right_distrib, one_mul']
      _ = ofNat K 2 * a := by rw [h11]
  rw [hsum, ← OrderedField.mul_assoc, div_mul_eq_mul_div, one_mul', div_self h2ne, one_mul']

/-- Exact decomposition `F_d = P_+ - P_-`. -/
theorem swapMat_eq_sym_sub_antisym (d : Nat) :
    swapMat (K := K) d =
    SymBipMat.add (symProj d) (SymBipMat.neg (antisymProj d)) := by
  ext p q
  simp only [SymBipMat.add, SymBipMat.neg, symProj, antisymProj, SymBipMat.smul]
  have h2ne : ofNat K 2 ≠ 0 := ofNat_ne_zero (by omega)
  have h11 : (1 : K) + 1 = ofNat K 2 := by simp [ofNat, zero_add']
  rw [← mul_neg, ← OrderedField.left_distrib]
  let a := SymBipMat.idMat.entry (K := K) (dA := d) (dB := d) p q
  let b := (swapMat (K := K) d).entry p q
  have hdiff : (a + b) + -(a + -b) = ofNat K 2 * b := by
    calc
      (a + b) + -(a + -b) = (a + b) + (-a + b) := by rw [neg_add, neg_neg]
      _ = (b + b) + (a + -a) := by ac_rfl
      _ = (b + b) + 0 := by rw [add_neg_cancel']
      _ = b + b := add_zero _
      _ = (1 + 1) * b := by rw [right_distrib, one_mul']
      _ = ofNat K 2 * b := by rw [h11]
  rw [hdiff, ← OrderedField.mul_assoc, div_mul_eq_mul_div, one_mul', div_self h2ne, one_mul']

/-- Exact trace of the symmetric projector: `Tr(P_+) = d (d + 1) / 2`. -/
theorem tr_symProj (d : Nat) :
    SymBipMat.tr (symProj (K := K) d) =
    (ofNat K d * (ofNat K d + 1)) / ofNat K 2 := by
  unfold symProj SymBipMat.tr SymBipMat.smul SymBipMat.add
  rw [fsum2_mul_left, fsum2_add]
  change ((1 : K) / ofNat K 2) * (SymBipMat.tr SymBipMat.idMat + SymBipMat.tr (swapMat d)) = _
  rw [tr_idMat, tr_swapMat, div_mul_eq_mul_div, one_mul', OrderedField.left_distrib, mul_one]

/-- Exact trace of the antisymmetric projector: `Tr(P_-) = d (d - 1) / 2`. -/
theorem tr_antisymProj (d : Nat) :
    SymBipMat.tr (antisymProj (K := K) d) =
    (ofNat K d * (ofNat K d - 1)) / ofNat K 2 := by
  unfold antisymProj SymBipMat.tr SymBipMat.smul SymBipMat.add SymBipMat.neg
  rw [fsum2_mul_left, fsum2_add]
  have htr_neg : fsum2 d d (fun a b => -((swapMat (K := K) d).entry (a, b) (a, b))) =
      -(SymBipMat.tr (swapMat (K := K) d)) := by
    have h := BipartiteOperatorSpace.tr_neg (H := SymBipMat K d d) (swapMat (K := K) d)
    exact h
  rw [htr_neg]
  change ((1 : K) / ofNat K 2) * (SymBipMat.tr SymBipMat.idMat + -(SymBipMat.tr (swapMat d))) = _
  rw [tr_idMat, tr_swapMat, div_mul_eq_mul_div, one_mul', ← sub_eq_add_neg, mul_sub, mul_one]

/-- Exact Bell-twirled partial-transpose eigenvalue coefficients on the `±1` eigenspaces of `F_d`:
    writing `Φ_d^Γ = (1/d) F_d = (1/d)(P_+ - P_-)` and `(I - Φ_d)^Γ = (1 - 1/d) P_+ + (1 + 1/d) P_-`,
    normalizing the orthogonal complement by `d^2 - 1` yields the exact block coefficients
    `1 / (d (d + 1))` on `P_+` and `1 / (d (d - 1))` on `P_-`, so positivity on `P_+` and `P_-`
    reduces directly to `Y^Γ ⪰ -(d + 1) T^Γ` and `Y^Γ ⪰ (d - 1) T^Γ` (`IsTwirledPPT d T Y`). -/
theorem bell_twirl_pt_block_coefficients {d : K} (hd1 : (1 : K) < d) :
    let dp1 := d + 1
    let dm1 := d - 1
    let d2m1 := d * d - 1
    (1 : K) / d = dp1 / (d * dp1) ∧
    (1 - (1 : K) / d) / d2m1 = 1 / (d * dp1) ∧
    (1 + (1 : K) / d) / d2m1 = 1 / (d * dm1) := by
  have hd0 : (0 : K) < d := lt_trans zero_lt_one hd1
  have hdp1 : (0 : K) < d + 1 := add_pos hd0 zero_lt_one
  have hdm1 : (0 : K) < d - 1 := sub_pos.mpr hd1
  have hd2m1_eq : d * d - 1 = (d - 1) * (d + 1) := Eq.symm <| by
    calc
      (d - 1) * (d + 1) = d * (d + 1) - 1 * (d + 1) := sub_mul d 1 (d + 1)
      _ = (d * d + d) - (d + 1) := by rw [OrderedField.left_distrib, mul_one, one_mul']
      _ = (d * d + d) + (-d + -1) := by rw [sub_eq_add_neg, neg_add]
      _ = (d * d + -1) + (d + -d) := by ac_rfl
      _ = (d * d + -1) + 0 := by rw [add_neg_cancel']
      _ = d * d - 1 := by rw [add_zero, ← sub_eq_add_neg]
  have hd2m1_pos : (0 : K) < d * d - 1 := by
    rw [hd2m1_eq]; exact mul_pos hdm1 hdp1
  refine ⟨?_, ?_, ?_⟩
  · rw [div_eq_div_iff (ne_of_gt hd0) (ne_of_gt (mul_pos hd0 hdp1)), one_mul', OrderedField.mul_comm]
  · have hnum : (1 : K) - 1 / d = (d - 1) / d := by
      rw [sub_div, div_self (ne_of_gt hd0)]
    rw [hnum, div_div _ _ _ (ne_of_gt hd0) (ne_of_gt hd2m1_pos),
        div_eq_div_iff (ne_of_gt (mul_pos hd0 hd2m1_pos)) (ne_of_gt (mul_pos hd0 hdp1)),
        one_mul', hd2m1_eq]
    ac_rfl
  · have hnum : (1 : K) + 1 / d = (d + 1) / d := by
      rw [add_div, div_self (ne_of_gt hd0)]
    rw [hnum, div_div _ _ _ (ne_of_gt hd0) (ne_of_gt hd2m1_pos),
        div_eq_div_iff (ne_of_gt (mul_pos hd0 hd2m1_pos)) (ne_of_gt (mul_pos hd0 hdm1)),
        one_mul', hd2m1_eq]
    ac_rfl

/-- Concrete `n × n` symmetric Werner state `ω_+ = (2 / (n (n + 1))) P_+`. -/
def wernerSym (n : Nat) : SymBipMat K n n :=
  SymBipMat.smul ((ofNat K 2) / (ofNat K n * (ofNat K n + 1))) (symProj n)

/-- Concrete `n × n` antisymmetric Werner state `ω_- = (2 / (n (n - 1))) P_-`. -/
def wernerAntisym (n : Nat) : SymBipMat K n n :=
  SymBipMat.smul ((ofNat K 2) / (ofNat K n * (ofNat K n - 1))) (antisymProj n)

theorem tr_wernerSym {n : Nat} (hn : 0 < n) :
    SymBipMat.tr (wernerSym (K := K) n) = 1 := by
  unfold wernerSym SymBipMat.tr SymBipMat.smul
  rw [fsum2_mul_left]
  change (ofNat K 2 / (ofNat K n * (ofNat K n + 1))) * SymBipMat.tr (symProj n) = 1
  rw [tr_symProj]
  have h2 : ofNat K 2 ≠ 0 := ofNat_ne_zero (by omega)
  have hnn : ofNat K n * (ofNat K n + 1) ≠ 0 :=
    ne_of_gt (mul_pos (ofNat_pos hn) (add_pos (ofNat_pos hn) zero_lt_one))
  rw [div_mul_div _ _ _ _ hnn h2, OrderedField.mul_comm (ofNat K 2)]
  exact div_self (mul_ne_zero hnn h2)

theorem tr_wernerAntisym {n : Nat} (hn : 1 < n) :
    SymBipMat.tr (wernerAntisym (K := K) n) = 1 := by
  unfold wernerAntisym SymBipMat.tr SymBipMat.smul
  rw [fsum2_mul_left]
  change (ofNat K 2 / (ofNat K n * (ofNat K n - 1))) * SymBipMat.tr (antisymProj n) = 1
  rw [tr_antisymProj]
  have h2 : ofNat K 2 ≠ 0 := ofNat_ne_zero (by omega)
  have hnn : ofNat K n * (ofNat K n - 1) ≠ 0 := by
    have hn0 : (0 : K) < ofNat K n := ofNat_pos (by omega)
    have hnm : (0 : K) < ofNat K n - 1 := sub_pos.mpr (by
      have := ofNat_lt_ofNat (K := K) hn; rwa [ofNat_one] at this)
    exact ne_of_gt (mul_pos hn0 hnm)
  rw [div_mul_div _ _ _ _ hnn h2, OrderedField.mul_comm (ofNat K 2)]
  exact div_self (mul_ne_zero hnn h2)

/-- Exact partial transpose of the concrete `n × n` Werner combination `x ω_- + y ω_+`
    in the isotropic basis `{Φ_n, I - Φ_n}`! -/
theorem pt_werner_combo {n : Nat} (hn : 1 < n) (x y : K) :
    SymBipMat.pt (SymBipMat.add (SymBipMat.smul x (wernerAntisym (K := K) n))
                                (SymBipMat.smul y (wernerSym (K := K) n))) =
    SymBipMat.add
      (SymBipMat.smul ((y - x) / ofNat K n) (phiMat n))
      (SymBipMat.smul (x / (ofNat K n * (ofNat K n - 1)) + y / (ofNat K n * (ofNat K n + 1)))
        (SymBipMat.add SymBipMat.idMat (SymBipMat.neg (phiMat n)))) := by
  have hn0 : ofNat K n ≠ 0 := ofNat_ne_zero (by omega)
  have hn1 : (0 : K) < ofNat K n - 1 := sub_pos.mpr (by
    have := ofNat_lt_ofNat (K := K) hn; rwa [ofNat_one] at this)
  have hnp1 : (0 : K) < ofNat K n + 1 := add_pos (ofNat_pos (by omega)) zero_lt_one
  have hnm_ne : ofNat K n * (ofNat K n - 1) ≠ 0 := ne_of_gt (mul_pos (ofNat_pos (by omega)) hn1)
  have hnp_ne : ofNat K n * (ofNat K n + 1) ≠ 0 := ne_of_gt (mul_pos (ofNat_pos (by omega)) hnp1)
  have h2ne : ofNat K 2 ≠ 0 := ofNat_ne_zero (by omega)
  have hc_cancel : ∀ (c d0 : K), d0 ≠ 0 → (ofNat K 2 / d0) * ((1 : K) / ofNat K 2 * c) = c / d0 := by
    intro c d0 hd0
    rw [← OrderedField.mul_assoc, div_mul_div _ _ _ _ hd0 h2ne, mul_one,
        OrderedField.mul_comm d0 (ofNat K 2), ← div_div _ _ _ h2ne hd0, div_self h2ne,
        div_mul_eq_mul_div, one_mul']
  ext p q
  simp only [SymBipMat.pt, SymBipMat.add, SymBipMat.smul, SymBipMat.neg,
             wernerAntisym, wernerSym, antisymProj, symProj, SymBipMat.idMat, swapMat, phiMat]
  rw [hc_cancel _ _ hnm_ne, hc_cancel _ _ hnp_ne]
  by_cases hdiag : p = q
  · subst hdiag
    by_cases hij : p.1 = p.2
    · rw [if_pos rfl, if_pos ⟨hij, hij.symm⟩, if_pos ⟨hij, hij⟩]
      rw [add_neg_cancel', zero_div, mul_zero, zero_add']
      have h11 : (1 : K) + 1 = ofNat K 2 := by simp [ofNat, zero_add']
      have h1sub : (1 : K) + -(1 / ofNat K n) = (ofNat K n - 1) / ofNat K n := by
        rw [← sub_eq_add_neg, sub_div, div_self hn0]
      rw [h1sub, h11, right_distrib]
      have hx_term : x / (ofNat K n * (ofNat K n - 1)) * ((ofNat K n - 1) / ofNat K n) =
                     x / (ofNat K n * ofNat K n) := by
        rw [div_mul_div _ _ _ _ hnm_ne hn0,
            div_eq_div_iff (mul_ne_zero hnm_ne hn0) (mul_ne_zero hn0 hn0)]
        ac_rfl
      have hy_term : y / (ofNat K n * (ofNat K n + 1)) * ((ofNat K n - 1) / ofNat K n) =
                     y * (ofNat K n - 1) / (ofNat K n * ofNat K n * (ofNat K n + 1)) := by
        rw [div_mul_div _ _ _ _ hnp_ne hn0]
        congr 1; ac_rfl
      have hphi_term : (y - x) / ofNat K n * (1 / ofNat K n) =
                       y / (ofNat K n * ofNat K n) - x / (ofNat K n * ofNat K n) := by
        rw [div_mul_div _ _ _ _ hn0 hn0, mul_one, sub_div]
      rw [hx_term, hy_term, hphi_term]
      rw [sub_eq_add_neg, OrderedField.add_assoc (y / (ofNat K n * ofNat K n)),
          ← OrderedField.add_assoc (-(x / (ofNat K n * ofNat K n))),
          neg_add_cancel, zero_add']
      have hden1 : ofNat K n * ofNat K n ≠ 0 := mul_ne_zero hn0 hn0
      have hden2 : ofNat K n * ofNat K n * (ofNat K n + 1) ≠ 0 := mul_ne_zero hden1 (ne_of_gt hnp1)
      rw [div_add_div _ _ _ _ hden1 hden2, mul_div_assoc,
          div_eq_div_iff hnp_ne (mul_ne_zero hden1 hden2)]
      have hsum2 : y * (ofNat K n * ofNat K n * (ofNat K n + 1)) +
                   y * (ofNat K n - 1) * (ofNat K n * ofNat K n) =
                   y * ofNat K 2 * (ofNat K n * ofNat K n * ofNat K n) := by
        have h2n : (ofNat K n + 1) + (ofNat K n - 1) = ofNat K 2 * ofNat K n := by
          calc
            (ofNat K n + 1) + (ofNat K n - 1)
                = (ofNat K n + ofNat K n) + (1 + -1) := by rw [sub_eq_add_neg]; ac_rfl
            _ = (ofNat K n + ofNat K n) + 0 := by rw [add_neg_cancel']
            _ = ofNat K n + ofNat K n := add_zero _
            _ = (1 + 1) * ofNat K n := by rw [right_distrib, one_mul']
            _ = ofNat K 2 * ofNat K n := by rw [h11]
        calc
          y * (ofNat K n * ofNat K n * (ofNat K n + 1)) +
              y * (ofNat K n - 1) * (ofNat K n * ofNat K n)
              = (y * (ofNat K n * ofNat K n)) * (ofNat K n + 1) +
                (y * (ofNat K n * ofNat K n)) * (ofNat K n - 1) := by
                congr 1 <;> ac_rfl
          _ = (y * (ofNat K n * ofNat K n)) * ((ofNat K n + 1) + (ofNat K n - 1)) :=
                (OrderedField.left_distrib _ _ _).symm
          _ = (y * (ofNat K n * ofNat K n)) * (ofNat K 2 * ofNat K n) := by rw [h2n]
          _ = y * ofNat K 2 * (ofNat K n * ofNat K n * ofNat K n) := by ac_rfl
      rw [hsum2]
      ac_rfl
    · rw [if_pos rfl, if_neg (fun h => hij h.1), if_neg (fun h => hij h.1)]
      rw [neg_zero, add_zero, mul_zero, zero_add', mul_one, mul_div_assoc, mul_div_assoc, mul_one, mul_one]
  · by_cases h1 : p.1 = p.2 ∧ q.1 = q.2
    · rcases h1 with ⟨hp, hq⟩
      have hne_ij : p.1 ≠ q.1 := by
        intro heq; apply hdiag; exact Prod.ext heq (hp.symm.trans (heq.trans hq))
      have hpt_id : (p.1, q.2) ≠ (q.1, p.2) := fun h => hne_ij (Prod.mk.inj h).1
      rw [if_neg hpt_id, if_pos ⟨hp, hq.symm⟩, if_pos ⟨hp, hq⟩, if_neg hdiag]
      rw [zero_add', zero_add', zero_add', mul_div_assoc, mul_div_assoc,
          mul_neg, mul_one, mul_one, ← neg_div',
          div_mul_div _ _ _ _ hn0 hn0, mul_one, mul_neg, right_distrib,
          div_mul_div _ _ _ _ hnm_ne hn0, div_mul_div _ _ _ _ hnp_ne hn0, mul_one, mul_one,
          neg_add, sub_div]
      have hx_eq : -(x / (ofNat K n * (ofNat K n - 1))) =
                   -(x / (ofNat K n * ofNat K n)) + -(x / (ofNat K n * (ofNat K n - 1) * ofNat K n)) := by
        rw [← neg_add]; congr 1
        have hden1 : ofNat K n * ofNat K n ≠ 0 := mul_ne_zero hn0 hn0
        have hden2 : ofNat K n * (ofNat K n - 1) * ofNat K n ≠ 0 := mul_ne_zero hnm_ne hn0
        rw [div_add_div _ _ _ _ hden1 hden2, div_eq_div_iff hnm_ne (mul_ne_zero hden1 hden2)]
        have hfac : x * (ofNat K n * (ofNat K n - 1) * ofNat K n) + x * (ofNat K n * ofNat K n) =
                    x * (ofNat K n * ofNat K n * ofNat K n) := by
          calc
            x * (ofNat K n * (ofNat K n - 1) * ofNat K n) + x * (ofNat K n * ofNat K n)
                = (x * (ofNat K n * ofNat K n)) * (ofNat K n - 1) + (x * (ofNat K n * ofNat K n)) * 1 := by
                  rw [mul_one]; congr 1; ac_rfl
            _ = (x * (ofNat K n * ofNat K n)) * ((ofNat K n - 1) + 1) :=
                  (OrderedField.left_distrib _ _ _).symm
            _ = (x * (ofNat K n * ofNat K n)) * ofNat K n := by rw [sub_add_cancel]
            _ = x * (ofNat K n * ofNat K n * ofNat K n) := by ac_rfl
        rw [hfac]; ac_rfl
      have hy_eq : y / (ofNat K n * (ofNat K n + 1)) =
                   y / (ofNat K n * ofNat K n) + -(y / (ofNat K n * (ofNat K n + 1) * ofNat K n)) := by
        rw [← sub_eq_add_neg]
        have hden1 : ofNat K n * ofNat K n ≠ 0 := mul_ne_zero hn0 hn0
        have hden2 : ofNat K n * (ofNat K n + 1) * ofNat K n ≠ 0 := mul_ne_zero hnp_ne hn0
        rw [div_sub_div _ _ _ _ hden1 hden2, div_eq_div_iff hnp_ne (mul_ne_zero hden1 hden2)]
        have hfac : y * (ofNat K n * (ofNat K n + 1) * ofNat K n) - y * (ofNat K n * ofNat K n) =
                    y * (ofNat K n * ofNat K n * ofNat K n) := by
          calc
            y * (ofNat K n * (ofNat K n + 1) * ofNat K n) - y * (ofNat K n * ofNat K n)
                = (y * (ofNat K n * ofNat K n)) * (ofNat K n + 1) - (y * (ofNat K n * ofNat K n)) * 1 := by
                  rw [mul_one]; congr 1; ac_rfl
            _ = (y * (ofNat K n * ofNat K n)) * ((ofNat K n + 1) - 1) := (mul_sub _ _ _).symm
            _ = (y * (ofNat K n * ofNat K n)) * ofNat K n := by rw [add_sub_cancel]
            _ = y * (ofNat K n * ofNat K n * ofNat K n) := by ac_rfl
        rw [hfac]; ac_rfl
      rw [hx_eq, hy_eq, sub_eq_add_neg (y / (ofNat K n * ofNat K n))]
      ac_rfl
    · have hpt_id : (p.1, q.2) ≠ (q.1, p.2) := by
        intro h
        exact hdiag (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2.symm)
      have hpt_sw : ¬ (p.1 = p.2 ∧ q.2 = q.1) := fun ⟨ha, hb⟩ => h1 ⟨ha, hb.symm⟩
      rw [if_neg hpt_id, if_neg hpt_sw, if_neg h1, if_neg hdiag]
      rw [neg_zero, add_zero, zero_div, mul_zero, zero_div, mul_zero, mul_zero, mul_zero, add_zero]

/-- **Concrete Werner-to-`IsWernerFeasible` Bridge**:
    For `n > 2` and `d > 0`, the eigenvalues of `S^Γ ± X^Γ` on the two isotropic eigenspaces
    `Φ_n` and `I - Φ_n` (derived concretely in `pt_werner_combo` above) are nonnegative iff
    the exact 2-parameter constraints in `IsWernerFeasible n d x y a b` hold. -/
theorem werner_isotropic_pt_iff_feasible {n d x y a b : K}
    (hn2 : ofNat K 2 < n)
    (hx : (0 : K) ≤ x) (hy : (0 : K) ≤ y)
    (htr : a + b ≤ 1) (ha : x / d ≤ a) (hb : y / d ≤ b) :
    ((0 : K) ≤ (b - a) / n - (y - x) / n ∧
     (0 : K) ≤ (b - a) / n + (y - x) / n ∧
     (0 : K) ≤ (a / (n * (n - 1)) + b / (n * (n + 1))) -
               (x / (n * (n - 1)) + y / (n * (n + 1)))) ↔
    IsWernerFeasible n d x y a b := by
  have hn0 : (0 : K) < n := lt_trans (ofNat_pos (by omega)) hn2
  have hn1 : (0 : K) < n - 1 := sub_pos.mpr (lt_trans (by
    have := ofNat_lt_ofNat (K := K) (show 1 < 2 by omega); rwa [ofNat_one] at this) hn2)
  have hnp1 : (0 : K) < n + 1 := add_pos hn0 zero_lt_one
  have hnm : (0 : K) < n * (n - 1) := mul_pos hn0 hn1
  have hnp : (0 : K) < n * (n + 1) := mul_pos hn0 hnp1
  have hnn : (0 : K) < n * (n - 1) * (n + 1) := mul_pos hnm hnp1
  have hphi1 : (0 : K) ≤ (b - a) / n - (y - x) / n ↔ y - x ≤ b - a := by
    rw [sub_nonneg, div_le_iff hn0, div_mul_cancel (ne_of_gt hn0)]
  have hphi2 : (0 : K) ≤ (b - a) / n + (y - x) / n ↔ x - y ≤ b - a := by
    have heq : (b - a) / n + (y - x) / n = (b - a) / n - (x - y) / n := by
      rw [sub_eq_add_neg ((b - a) / n), neg_div']
      congr 1; congr 1
      rw [sub_eq_add_neg x y, neg_add, neg_neg, OrderedField.add_comm (-x) y, ← sub_eq_add_neg]
    rw [heq, sub_nonneg, div_le_iff hn0, div_mul_cancel (ne_of_gt hn0)]
  have hperp : (0 : K) ≤ (a / (n * (n - 1)) + b / (n * (n + 1))) -
                         (x / (n * (n - 1)) + y / (n * (n + 1))) ↔
               (n + 1) * x + (n - 1) * y ≤ (n + 1) * a + (n - 1) * b := by
    rw [sub_nonneg]
    have hcomb : ∀ u v : K,
        u / (n * (n - 1)) + v / (n * (n + 1)) =
        ((n + 1) * u + (n - 1) * v) / (n * (n - 1) * (n + 1)) := by
      intro u v
      rw [div_add_div _ _ _ _ (ne_of_gt hnm) (ne_of_gt hnp),
          div_eq_div_iff (mul_ne_zero (ne_of_gt hnm) (ne_of_gt hnp)) (ne_of_gt hnn),
          right_distrib, right_distrib]
      congr 1 <;> ac_rfl
    rw [hcomb x y, hcomb a b, div_le_iff hnn, div_mul_cancel (ne_of_gt hnn)]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨hx, hy, htr, ha, hb, hphi2.mp h2, hphi1.mp h1, hperp.mp h3⟩
  · rintro ⟨_, _, _, _, _, hba1, hba2, hpt⟩
    exact ⟨hphi1.mpr hba2, hphi2.mpr hba1, hperp.mpr hpt⟩

end ConcreteQuantumOperators

end PPTBell
