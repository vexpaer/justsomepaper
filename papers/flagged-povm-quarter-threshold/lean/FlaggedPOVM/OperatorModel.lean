import FlaggedPOVM.RatBasic

/-!
# Abstract Finite-Dimensional Hermitian Operator Space & Projective Simulation

Provides a faithful, axiom-free algebraic model of finite-dimensional quantum measurements
(POVMs), trace-weighted white-noise depolarization `Φ_v(M)`, and the convex hull of
projective measurements with classical stochastic relabeling (`ProjectivelySimulable`).

Proves:
- `depolarize_isPOVM` & `depolarize_tr`: white-noise depolarization preserves POVMs and traces.
- `depolarize_commutes_merging`: depolarization commutes with classical outcome merging.
- `depolarize_zero_simulable`: completely depolarized POVMs are trivially projectively simulable.
- `depolarize_mono_down`: if `Φ_v(M)` is projectively simulable and `0 ≤ v' ≤ v`, then `Φ_{v'}(M)` is too.
- `elementary_inv_d_protocol` & `elementary_inv_d_ge_1_15`: `native-lower.tex` §4 elementary `1/d`
  native protocol (proving `u_d ≥ 1/15` for all `1 ≤ d ≤ 15`).
- `state_discrimination_consequence`: `native-lower.tex` Theorem 1 state-discrimination corollary.
-/

namespace FlaggedPOVM

open OrderedField

/-- Abstract Hermitian operator space of dimension `dim ≥ 1` over an ordered field `K`. -/
class OperatorSpace (K : outParam Type) [OrderedField K] (Op : Type) where
  dim : Nat
  dim_pos : 0 < dim
  opZero : Op
  opId : Op
  opAdd : Op → Op → Op
  opSmul : K → Op → Op
  opAdd_comm : ∀ A B : Op, opAdd A B = opAdd B A
  opAdd_assoc : ∀ A B C : Op, opAdd (opAdd A B) C = opAdd A (opAdd B C)
  opZero_add : ∀ A : Op, opAdd opZero A = A
  opAdd_left_cancel : ∀ {A B C : Op}, opAdd C A = opAdd C B → A = B
  opSmul_add : ∀ (c : K) (A B : Op), opSmul c (opAdd A B) = opAdd (opSmul c A) (opSmul c B)
  opAdd_smul : ∀ (a b : K) (A : Op), opSmul (a + b) A = opAdd (opSmul a A) (opSmul b A)
  opSmul_smul : ∀ (a b : K) (A : Op), opSmul (a * b) A = opSmul a (opSmul b A)
  opOne_smul : ∀ A : Op, opSmul 1 A = A
  opZero_smul : ∀ A : Op, opSmul 0 A = opZero
  PSD : Op → Prop
  psd_zero : PSD opZero
  psd_id : PSD opId
  psd_add : ∀ {A B : Op}, PSD A → PSD B → PSD (opAdd A B)
  psd_smul : ∀ {c : K} {A : Op}, (0 : K) ≤ c → PSD A → PSD (opSmul c A)
  tr : Op → K
  tr_zero : tr opZero = 0
  tr_id : tr opId = ofNat K dim
  tr_add : ∀ A B : Op, tr (opAdd A B) = tr A + tr B
  tr_smul : ∀ (c : K) (A : Op), tr (opSmul c A) = c * tr A
  tr_nonneg : ∀ {A : Op}, PSD A → (0 : K) ≤ tr A
  /-- Linear Born-rule pairing `expect ρ E = tr(ρ E)` used for state discrimination. -/
  expect : Op → Op → K
  expect_zero : ∀ ρ : Op, expect ρ opZero = 0
  expect_add : ∀ ρ A B : Op, expect ρ (opAdd A B) = expect ρ A + expect ρ B
  expect_smul : ∀ (ρ : Op) (c : K) (A : Op), expect ρ (opSmul c A) = c * expect ρ A
  expect_nonneg : ∀ {ρ A : Op}, PSD ρ → PSD A → (0 : K) ≤ expect ρ A

namespace OperatorSpace

variable {K : Type} [OrderedField K] {Op : Type} [OperatorSpace K Op]

theorem opAdd_zero (A : Op) : opAdd A opZero = A := by
  rw [opAdd_comm, opZero_add]

theorem opSmul_zero (c : K) : opSmul c (opZero : Op) = opZero := by
  rw [← opZero_smul opId, ← opSmul_smul, mul_zero, opZero_smul]

/-- Finite sum of operators indexed by `Fin n`. -/
def opSum : (n : Nat) → (Fin n → Op) → Op
  | 0, _ => opZero
  | n + 1, f => opAdd (opSum n (fun i => f i.castSucc)) (f (Fin.last n))

theorem opSum_zero (n : Nat) : opSum n (fun _ => (opZero : Op)) = opZero := by
  induction n with
  | zero => rfl
  | succ n ih => simp [opSum, ih, opAdd_zero]

theorem opSum_congr {n : Nat} {f g : Fin n → Op} (h : ∀ i, f i = g i) :
    opSum n f = opSum n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [opSum]; rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem opSum_add (n : Nat) (f g : Fin n → Op) :
    opSum n (fun i => opAdd (f i) (g i)) = opAdd (opSum n f) (opSum n g) := by
  induction n with
  | zero => simp [opSum, opAdd_zero]
  | succ n ih =>
    simp only [opSum]
    rw [ih]
    rw [opAdd_assoc, ← opAdd_assoc (opSum n (fun i => g i.castSucc)),
        opAdd_comm (opSum n (fun i => g i.castSucc)) (f (Fin.last n)),
        opAdd_assoc (f (Fin.last n)), ← opAdd_assoc]

theorem opSum_smul (n : Nat) (c : K) (f : Fin n → Op) :
    opSum n (fun i => opSmul c (f i)) = opSmul c (opSum n f) := by
  induction n with
  | zero => simp [opSum, opSmul_zero]
  | succ n ih => simp only [opSum]; rw [ih, opSmul_add]

theorem opSum_smul_const (n : Nat) (f : Fin n → K) (A : Op) :
    opSum n (fun i => opSmul (f i) A) = opSmul (fsum n f) A := by
  induction n with
  | zero => simp [opSum, fsum, opZero_smul]
  | succ n ih => simp only [opSum, fsum]; rw [ih, opAdd_smul]

theorem opSum_psd {n : Nat} {f : Fin n → Op} (h : ∀ i, PSD (f i)) : PSD (opSum n f) := by
  induction n with
  | zero => exact psd_zero
  | succ n ih => exact psd_add (ih (fun i => h i.castSucc)) (h (Fin.last n))

theorem tr_opSum (n : Nat) (f : Fin n → Op) :
    tr (opSum n f) = fsum n (fun i => tr (f i)) := by
  induction n with
  | zero => simp [opSum, fsum, tr_zero]
  | succ n ih => simp only [opSum, fsum, tr_add]; rw [ih]

theorem expect_opSum (ρ : Op) (n : Nat) (f : Fin n → Op) :
    expect ρ (opSum n f) = fsum n (fun i => expect ρ (f i)) := by
  induction n with
  | zero => simp [opSum, fsum, expect_zero]
  | succ n ih => simp only [opSum, fsum, expect_add]; rw [ih]

theorem fsum_single {n : Nat} (j : Fin n) (a : K) :
    fsum n (fun i => if i = j then a else 0) = a := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    simp only [fsum]
    by_cases hj : j = Fin.last n
    · subst hj
      have h0 : fsum n (fun i : Fin n => if i.castSucc = Fin.last n then a else 0) = 0 := by
        rw [fsum_congr (g := fun _ => (0 : K)) (fun i => by
          have : i.castSucc ≠ Fin.last n := fun h => by
            have := congrArg Fin.val h; simp at this; omega
          simp [this])]
        exact fsum_zero n
      rw [h0, zero_add']; simp
    · have hj_lt : j.val < n := by
        have : j.val ≠ n := fun h => hj (Fin.ext h)
        omega
      let j' : Fin n := ⟨j.val, hj_lt⟩
      have hlast : (if Fin.last n = j then a else 0) = 0 := by
        have : Fin.last n ≠ j := fun h => hj h.symm
        simp [this]
      rw [hlast, add_zero]
      have hcongr : ∀ i : Fin n, (if i.castSucc = j then a else 0) = (if i = j' then a else 0) := by
        intro i
        by_cases h : i = j'
        · have heq : i.castSucc = j := Fin.ext (by rw [h]; rfl)
          rw [if_pos heq, if_pos h]
        · have hne : i.castSucc ≠ j := fun heq => h (Fin.ext (by
            have hv := congrArg Fin.val heq; exact hv))
          simp [h, hne]
      rw [fsum_congr hcongr]
      exact ih j'

theorem opSum_single {n : Nat} (j : Fin n) (A : Op) :
    opSum n (fun i => if i = j then A else opZero) = A := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    simp only [opSum]
    by_cases hj : j = Fin.last n
    · subst hj
      have h0 : opSum n (fun i : Fin n => if i.castSucc = Fin.last n then A else opZero) = opZero := by
        rw [opSum_congr (g := fun _ => opZero) (fun i => by
          have : i.castSucc ≠ Fin.last n := fun h => by
            have := congrArg Fin.val h; simp at this; omega
          simp [this])]
        exact opSum_zero n
      rw [h0, opZero_add]; simp
    · have hj_lt : j.val < n := by
        have : j.val ≠ n := fun h => hj (Fin.ext h)
        omega
      let j' : Fin n := ⟨j.val, hj_lt⟩
      have hlast : (if Fin.last n = j then A else opZero) = opZero := by
        have : Fin.last n ≠ j := fun h => hj h.symm
        simp [this]
      rw [hlast, opAdd_zero]
      have hcongr : ∀ i : Fin n, (if i.castSucc = j then A else opZero) = (if i = j' then A else opZero) := by
        intro i
        by_cases h : i = j'
        · have heq : i.castSucc = j := Fin.ext (by rw [h]; rfl)
          rw [if_pos heq, if_pos h]
        · have hne : i.castSucc ≠ j := fun heq => h (Fin.ext (by
            have hv := congrArg Fin.val heq; exact hv))
          simp [h, hne]
      rw [opSum_congr hcongr]
      exact ih j'

theorem opSum_comm (m n : Nat) (f : Fin m → Fin n → Op) :
    opSum m (fun i => opSum n (fun j => f i j)) =
    opSum n (fun j => opSum m (fun i => f i j)) := by
  induction m with
  | zero => simp [opSum, opSum_zero]
  | succ m ih =>
    simp only [opSum]
    rw [ih, ← opSum_add]

theorem fsum_comm (m n : Nat) (f : Fin m → Fin n → K) :
    fsum m (fun i => fsum n (fun j => f i j)) =
    fsum n (fun j => fsum m (fun i => f i j)) := by
  induction m with
  | zero => simp [fsum, fsum_zero]
  | succ m ih =>
    simp only [fsum]
    rw [ih, ← fsum_add]

/-! ### POVMs and trace-weighted white-noise depolarization -/

/-- A finite POVM with `n` outcomes on `Op`. -/
def IsPOVM {n : Nat} (M : Fin n → Op) : Prop :=
  (∀ i, PSD (M i)) ∧ opSum n M = opId

/-- Trace-weighted white-noise depolarization `Φ_v(M)_i = v M_i + (1 - v) tr(M_i)/d · I`. -/
def depolarize (v : K) {n : Nat} (M : Fin n → Op) : Fin n → Op :=
  fun i => opAdd (opSmul v (M i))
    (opSmul ((1 - v) * tr (M i) / ofNat K (dim (Op := Op))) opId)

theorem depolarize_tr (v : K) {n : Nat} (M : Fin n → Op) (i : Fin n) :
    tr (depolarize v M i) = tr (M i) := by
  unfold depolarize
  rw [tr_add, tr_smul, tr_smul, tr_id]
  have hd : ofNat K (dim (Op := Op)) ≠ 0 := ofNat_ne_zero (dim_pos (Op := Op))
  rw [div_mul_cancel hd, ← right_distrib, add_comm v (1 - v), sub_add_cancel, one_mul']

theorem depolarize_isPOVM {v : K} (hv0 : (0 : K) ≤ v) (hv1 : v ≤ 1) {n : Nat} {M : Fin n → Op}
    (hM : IsPOVM M) : IsPOVM (depolarize v M) := by
  have hd_pos : (0 : K) < ofNat K (dim (Op := Op)) := ofNat_pos (dim_pos (Op := Op))
  have hd_ne : ofNat K (dim (Op := Op)) ≠ 0 := ne_of_gt hd_pos
  constructor
  · intro i
    apply psd_add (psd_smul hv0 (hM.1 i))
    apply psd_smul _ psd_id
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hv1) (tr_nonneg (hM.1 i))) hd_pos
  · unfold depolarize
    rw [opSum_add, opSum_smul, hM.2, opSum_smul_const]
    have hsum_tr : fsum n (fun i => (1 - v) * tr (M i) / ofNat K (dim (Op := Op))) = 1 - v := by
      have h1 : fsum n (fun i => (1 - v) * tr (M i) / ofNat K (dim (Op := Op))) =
          ((1 - v) * fsum n (fun i => tr (M i))) / ofNat K (dim (Op := Op)) := by
        rw [← fsum_mul_left, div_eq_mul_inv, ← fsum_mul_right]
        exact fsum_congr (fun i => by rw [div_eq_mul_inv])
      rw [h1, ← tr_opSum, hM.2, tr_id, mul_div_cancel hd_ne]
    rw [hsum_tr, ← opAdd_smul, add_comm v (1 - v), sub_add_cancel, opOne_smul]

/-- Classical outcome merging (coarse-graining) along `g : Fin n → Fin m`. -/
def mergePOVM {n m : Nat} (g : Fin n → Fin m) (M : Fin n → Op) : Fin m → Op :=
  fun j => opSum n (fun i => if g i = j then M i else opZero)

/-- Depolarization commutes with classical outcome merging (`paper.tex` §2 & `native-lower.tex` §2). -/
theorem depolarize_commutes_merging (v : K) {n m : Nat} (g : Fin n → Fin m) (M : Fin n → Op) :
    depolarize v (mergePOVM g M) = mergePOVM g (depolarize v M) := by
  funext j
  unfold depolarize mergePOVM
  have hrhs : (opSum n fun i => if g i = j then opAdd (opSmul v (M i))
      (opSmul ((1 - v) * tr (M i) / ofNat K (dim (Op := Op))) opId) else opZero) =
      opAdd (opSum n fun i => if g i = j then opSmul v (M i) else opZero)
            (opSum n fun i => if g i = j then opSmul ((1 - v) * tr (M i) / ofNat K (dim (Op := Op))) opId else opZero) := by
    rw [← opSum_add]
    exact opSum_congr (fun i => by by_cases h : g i = j <;> simp [h, opAdd_zero])
  rw [hrhs]
  congr 1
  · rw [← opSum_smul]
    exact opSum_congr (fun i => by by_cases h : g i = j <;> simp [h, opSmul_zero])
  · rw [tr_opSum]
    have hcoeff : (1 - v) * fsum n (fun i => tr (if g i = j then M i else opZero)) /
        ofNat K (dim (Op := Op)) =
        fsum n (fun i => if g i = j then (1 - v) * tr (M i) / ofNat K (dim (Op := Op)) else 0) := by
      rw [← fsum_mul_left, div_eq_mul_inv, ← fsum_mul_right]
      exact fsum_congr (fun i => by
        by_cases h : g i = j
        · simp [h, div_eq_mul_inv]
        · simp [h, tr_zero, mul_zero, zero_mul])
    rw [hcoeff, ← opSum_smul_const]
    exact opSum_congr (fun i => by by_cases h : g i = j <;> simp [h, opZero_smul])

/-! ### Convex hull of projective measurements with stochastic classical relabeling -/

/-- Stochastic classical post-processing of an `m`-outcome measurement into an `n`-outcome one. -/
def relabel {m n : Nat} (Q : Fin m → Fin n → K) (E : Fin m → Op) : Fin n → Op :=
  fun i => opSum m (fun j => opSmul (Q j i) (E j))

/-- Convex mixture of `r` measurements of `n` outcomes with weights `w`. -/
def mixPOVM {r n : Nat} (w : Fin r → K) (E : Fin r → Fin n → Op) : Fin n → Op :=
  fun i => opSum r (fun k => opSmul (w k) (E k i))

/-- Projective simulability relative to a base class `IsProj` of native projective measurements. -/
inductive ProjectivelySimulable (IsProj : (n : Nat) → (Fin n → Op) → Prop) :
    {n : Nat} → (Fin n → Op) → Prop
  | base {n : Nat} {P : Fin n → Op} (hP : IsProj n P) :
      ProjectivelySimulable IsProj P
  | postprocess {m n : Nat} {E : Fin m → Op} (Q : Fin m → Fin n → K)
      (hE : ProjectivelySimulable IsProj E)
      (hQ_nonneg : ∀ j i, (0 : K) ≤ Q j i)
      (hQ_sum : ∀ j, fsum n (fun i => Q j i) = 1) :
      ProjectivelySimulable IsProj (relabel Q E)
  | mixture {r n : Nat} (w : Fin r → K) (E : Fin r → Fin n → Op)
      (hw_nonneg : ∀ k, (0 : K) ≤ w k)
      (hw_sum : fsum r w = 1)
      (hE : ∀ k, ProjectivelySimulable IsProj (E k)) :
      ProjectivelySimulable IsProj (mixPOVM w E)

/-- The trivial 1-outcome measurement `(I)` is always projective. -/
def trivialProj : Fin 1 → Op := fun _ => opId

/-- Any completely depolarized POVM `Φ_0(M)` is projectively simulable (classical sampling). -/
theorem depolarize_zero_simulable {IsProj : (n : Nat) → (Fin n → Op) → Prop}
    (hTriv : IsProj 1 trivialProj) {n : Nat} {M : Fin n → Op} (hM : IsPOVM M) :
    ProjectivelySimulable IsProj (depolarize 0 M) := by
  have hd_pos : (0 : K) < ofNat K (dim (Op := Op)) := ofNat_pos (dim_pos (Op := Op))
  have hd_ne : ofNat K (dim (Op := Op)) ≠ 0 := ne_of_gt hd_pos
  let Q : Fin 1 → Fin n → K := fun _ i => tr (M i) / ofNat K (dim (Op := Op))
  have heq : depolarize 0 M = relabel Q trivialProj := by
    funext i
    unfold depolarize relabel trivialProj
    simp only [opSum, Q, opZero_smul, opZero_add, sub_zero, one_mul']
  rw [heq]
  apply ProjectivelySimulable.postprocess Q (ProjectivelySimulable.base hTriv)
  · intro _ i; exact div_nonneg (tr_nonneg (hM.1 i)) hd_pos
  · intro _
    dsimp only [Q]
    rw [fsum_congr (g := fun i => tr (M i) * inv (ofNat K (dim (Op := Op))))
        (fun i => div_eq_mul_inv _ _),
        fsum_mul_right, ← tr_opSum, hM.2, tr_id, ← div_eq_mul_inv, div_self hd_ne]

/-- Monotonicity of projective simulability under decreasing visibility (`0 ≤ v' ≤ v`). -/
theorem depolarize_mono_down {IsProj : (n : Nat) → (Fin n → Op) → Prop}
    (hTriv : IsProj 1 trivialProj) {n : Nat} {M : Fin n → Op} (hM : IsPOVM M)
    {v v' : K} (hv'0 : (0 : K) ≤ v') (hv'le : v' ≤ v) (hv_pos : (0 : K) < v)
    (hSim : ProjectivelySimulable IsProj (depolarize v M)) :
    ProjectivelySimulable IsProj (depolarize v' M) := by
  let t : K := v' / v
  have ht0 : (0 : K) ≤ t := div_nonneg hv'0 hv_pos
  have ht1 : t ≤ 1 := (div_le_iff hv_pos).mpr (by rwa [one_mul'])
  let w : Fin 2 → K := fun k => if k.val = 0 then t else 1 - t
  let E : Fin 2 → Fin n → Op := fun k => if k.val = 0 then depolarize v M else depolarize 0 M
  have heq : depolarize v' M = mixPOVM w E := by
    funext i
    unfold depolarize mixPOVM
    have h0val : ((Fin.last 0 : Fin 1).castSucc : Fin 2).val = 0 := rfl
    have h1val : (Fin.last 1 : Fin 2).val = 1 := rfl
    simp only [opSum, w, E, h0val, h1val, ↓reduceIte, show (1 : Nat) ≠ 0 by omega,
      opZero_add, depolarize, opSmul_add, opZero_smul, sub_zero, one_mul']
    rw [opAdd_assoc]
    congr 1
    · rw [← opSmul_smul]; dsimp only [t]; rw [div_mul_cancel (ne_of_gt hv_pos)]
    · rw [← opSmul_smul, ← opSmul_smul, ← opAdd_smul]
      congr 1
      have h1 : t * ((1 - v) * tr (M i) / ofNat K (dim (Op := Op))) +
          (1 - t) * (tr (M i) / ofNat K (dim (Op := Op))) =
          (t * (1 - v) + (1 - t)) * (tr (M i) / ofNat K (dim (Op := Op))) := by
        rw [right_distrib, mul_assoc t (1 - v), ← mul_div_assoc (1 - v)]
      rw [h1]
      have h2 : t * (1 - v) + (1 - t) = 1 - v' := by
        rw [mul_sub, mul_one]
        have htv : t * v = v' := div_mul_cancel (ne_of_gt hv_pos)
        rw [htv, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_comm t (-v'),
            add_assoc (-v') t (1 + -t), add_comm t (1 + -t), add_assoc 1 (-t) t,
            neg_add_cancel, add_zero, add_comm]
      rw [h2, mul_div_assoc]
  rw [heq]
  apply ProjectivelySimulable.mixture w E
  · intro k; dsimp only [w]; split
    · exact ht0
    · exact sub_nonneg.mpr ht1
  · have h0val : ((Fin.last 0 : Fin 1).castSucc : Fin 2).val = 0 := rfl
    have h1val : (Fin.last 1 : Fin 2).val = 1 := rfl
    simp only [fsum, w, h0val, h1val, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, zero_add']
    rw [add_comm t (1 - t), sub_add_cancel]
  · intro k; dsimp only [E]; split
    · exact hSim
    · exact depolarize_zero_simulable hTriv hM

/-! ### Elementary `1/d` native protocol (`native-lower.tex` §4, covering `1 ≤ d ≤ 15`) -/

/-- **Elementary `1/d` protocol** (`native-lower.tex` §4):
    For any rank-one POVM `M_i = α_i P_i` (`tr P_i = 1`, `α_i ≥ 0`, `∑ α_i = d`) where each
    two-projector test `(P_i, I - P_i)` is a native projective measurement, `Φ_{1/d}(M)` is
    projectively simulable without an ancilla. -/
theorem elementary_inv_d_protocol {IsProj : (n : Nat) → (Fin n → Op) → Prop}
    {n : Nat} {α : Fin n → K} {P Pcomp : Fin n → Op} {M : Fin n → Op}
    (hα_nonneg : ∀ i, (0 : K) ≤ α i)
    (hM_eq : ∀ i, M i = opSmul (α i) (P i))
    (hM_povm : IsPOVM M)
    (hP_tr : ∀ i, tr (P i) = 1)
    (hP_comp : ∀ i, opAdd (P i) (Pcomp i) = opId)
    (hTwoProj : ∀ i, IsProj 2 (fun b : Fin 2 => if b.val = 0 then P i else Pcomp i)) :
    ProjectivelySimulable IsProj (depolarize (1 / ofNat K (dim (Op := Op))) M) := by
  have hd_pos : (0 : K) < ofNat K (dim (Op := Op)) := ofNat_pos (dim_pos (Op := Op))
  have hd_ne : ofNat K (dim (Op := Op)) ≠ 0 := ne_of_gt hd_pos
  have htrM : ∀ i, tr (M i) = α i := fun i => by rw [hM_eq i, tr_smul, hP_tr i, mul_one]
  have hα_sum : fsum n α = ofNat K (dim (Op := Op)) := by
    rw [← fsum_congr htrM, ← tr_opSum, hM_povm.2, tr_id]
  let w : Fin n → K := fun k => α k / ofNat K (dim (Op := Op))
  let Q : Fin n → Fin 2 → Fin n → K := fun k b i =>
    if b.val = 0 then (if i = k then 1 else 0) else w i
  let twoP : Fin n → Fin 2 → Op := fun k b => if b.val = 0 then P k else Pcomp k
  let comp : Fin n → Fin n → Op := fun k => relabel (Q k) (twoP k)
  have hw_nonneg : ∀ k, (0 : K) ≤ w k := fun k => div_nonneg (hα_nonneg k) hd_pos
  have hw_sum : fsum n w = 1 := by
    dsimp only [w]
    rw [fsum_congr (g := fun k => α k * inv (ofNat K (dim (Op := Op))))
        (fun k => div_eq_mul_inv _ _),
        fsum_mul_right, hα_sum, ← div_eq_mul_inv, div_self hd_ne]
  have heq : depolarize (1 / ofNat K (dim (Op := Op))) M = mixPOVM w comp := by
    funext i
    unfold depolarize mixPOVM comp relabel
    have hcomp : ∀ k : Fin n,
        opSum 2 (fun b => opSmul (Q k b i) (twoP k b)) =
        opAdd (if i = k then P k else opZero) (opSmul (w i) (Pcomp k)) := by
      intro k
      simp only [opSum, Q, twoP, Fin.castSucc, Fin.last, ↓reduceIte,
        show (1 : Nat) ≠ 0 by omega, opZero_add]
      by_cases hik : i = k
      · simp [hik, opOne_smul]
      · simp [hik, opZero_smul]
    rw [opSum_congr (fun k => congrArg (opSmul (w k)) (hcomp k))]
    rw [opSum_congr (fun k => opSmul_add (w k) _ _), opSum_add]
    have hfirst : opSum n (fun k => opSmul (w k) (if i = k then P k else opZero)) =
        opSmul (1 / ofNat K (dim (Op := Op))) (M i) := by
      rw [opSum_congr (g := fun k => if k = i then opSmul (w i) (P i) else opZero) (fun k => by
        by_cases h : k = i
        · subst h; simp
        · have h' : i ≠ k := fun heq => h heq.symm
          simp [h, h', opSmul_zero])]
      rw [opSum_single i, hM_eq i, ← opSmul_smul]
      congr 1
      dsimp only [w]
      rw [div_mul_eq_mul_div, one_mul']
    have hsecond : opSum n (fun k => opSmul (w k) (opSmul (w i) (Pcomp k))) =
        opSmul ((1 - 1 / ofNat K (dim (Op := Op))) * tr (M i) /
          ofNat K (dim (Op := Op))) opId := by
      have hPsum : opSum n (fun k => opSmul (w k) (P k)) =
          opSmul (1 / ofNat K (dim (Op := Op))) opId := by
        rw [opSum_congr (g := fun k => opSmul (1 / ofNat K (dim (Op := Op))) (M k)) (fun k => by
          rw [hM_eq k, ← opSmul_smul]
          congr 1; dsimp only [w]; rw [div_mul_eq_mul_div, one_mul'])]
        rw [opSum_smul, hM_povm.2]
      have hPadd : opAdd (opSum n (fun k => opSmul (w k) (P k)))
          (opSum n (fun k => opSmul (w k) (Pcomp k))) = opId := by
        rw [← opSum_add, opSum_congr (fun k => by rw [← opSmul_add, hP_comp k]),
            opSum_smul_const, hw_sum, opOne_smul]
      have hPcomp_sum : opSum n (fun k => opSmul (w k) (Pcomp k)) =
          opSmul (1 - 1 / ofNat K (dim (Op := Op))) opId := by
        apply opAdd_left_cancel (C := opSmul (1 / ofNat K (dim (Op := Op))) opId)
        rw [← hPsum, hPadd, hPsum, ← opAdd_smul,
            add_comm (1 / ofNat K (dim (Op := Op))), sub_add_cancel, opOne_smul]
      rw [opSum_congr (fun k => by rw [← opSmul_smul, mul_comm (w k) (w i), opSmul_smul]),
          opSum_smul, hPcomp_sum, ← opSmul_smul]
      congr 1
      rw [htrM i]
      dsimp only [w]
      rw [mul_comm (α i / ofNat K (dim (Op := Op))), mul_div_assoc]
    rw [hfirst, hsecond]
  rw [heq]
  apply ProjectivelySimulable.mixture w comp hw_nonneg hw_sum
  intro k
  apply ProjectivelySimulable.postprocess (Q k) (ProjectivelySimulable.base (hTwoProj k))
  · intro b i
    dsimp only [Q]
    split
    · split
      · exact zero_le_one
      · exact le_refl 0
    · exact hw_nonneg i
  · intro b
    dsimp only [Q]
    split
    · exact fsum_single k 1
    · exact hw_sum

/-- Corollary for `1 ≤ d ≤ 15`: the elementary `1/d` protocol guarantees visibility `1/15`. -/
theorem elementary_inv_d_ge_1_15 {IsProj : (n : Nat) → (Fin n → Op) → Prop}
    (hTriv : IsProj 1 trivialProj)
    (hd_le : dim (K := K) (Op := Op) ≤ 15)
    {n : Nat} {α : Fin n → K} {P Pcomp : Fin n → Op} {M : Fin n → Op}
    (hα_nonneg : ∀ i, (0 : K) ≤ α i)
    (hM_eq : ∀ i, M i = opSmul (α i) (P i))
    (hM_povm : IsPOVM M)
    (hP_tr : ∀ i, tr (P i) = 1)
    (hP_comp : ∀ i, opAdd (P i) (Pcomp i) = opId)
    (hTwoProj : ∀ i, IsProj 2 (fun b : Fin 2 => if b.val = 0 then P i else Pcomp i)) :
    ProjectivelySimulable IsProj (depolarize (1 / ofNat K 15) M) := by
  have hd_pos : (0 : K) < ofNat K (dim (Op := Op)) := ofNat_pos (dim_pos (Op := Op))
  have h15_pos : (0 : K) < ofNat K 15 := ofNat_pos (by omega)
  have hle : 1 / ofNat K 15 ≤ 1 / ofNat K (dim (Op := Op)) :=
    div_le_div_of_nonneg_left zero_le_one hd_pos (ofNat_le_ofNat hd_le)
  exact depolarize_mono_down hTriv hM_povm (div_nonneg zero_le_one h15_pos) hle
    (div_pos zero_lt_one hd_pos)
    (elementary_inv_d_protocol hα_nonneg hM_eq hM_povm hP_tr hP_comp hTwoProj)

/-! ### State-discrimination consequence (`native-lower.tex` Theorem 1 corollary) -/

/-- Success probability of a measurement `E` on a state ensemble `(p_i, ρ_i)`. -/
def succProb {n : Nat} (p : Fin n → K) (ρ : Fin n → Op) (E : Fin n → Op) : K :=
  fsum n (fun i => p i * expect (ρ i) (E i))

/-- A single relabeled projective measurement (one extreme point of the simulation polytope). -/
def IsSingleRelabeledProj (IsProj : (n : Nat) → (Fin n → Op) → Prop) {n : Nat} (E : Fin n → Op) : Prop :=
  ∃ (m : Nat) (P : Fin m → Op) (Q : Fin m → Fin n → K),
    IsProj m P ∧ (∀ j i, (0 : K) ≤ Q j i) ∧ (∀ j, fsum n (fun i => Q j i) = 1) ∧
    E = relabel Q P

/-- Composition of two classical stochastic relabelings. -/
theorem relabel_relabel {m k n : Nat} (Q2 : Fin k → Fin n → K) (Q1 : Fin m → Fin k → K)
    (P : Fin m → Op) :
    relabel Q2 (relabel Q1 P) =
    relabel (fun j i => fsum k (fun t => Q1 j t * Q2 t i)) P := by
  funext i
  unfold relabel
  have h1 : (opSum k fun t => opSmul (Q2 t i) (opSum m fun j => opSmul (Q1 j t) (P j))) =
      opSum k fun t => opSum m fun j => opSmul (Q1 j t * Q2 t i) (P j) := by
    apply opSum_congr; intro t
    rw [← opSum_smul]
    exact opSum_congr (fun j => by rw [← opSmul_smul, mul_comm (Q2 t i) (Q1 j t)])
  rw [h1, opSum_comm]
  exact opSum_congr (fun j => opSum_smul_const k (fun t => Q1 j t * Q2 t i) (P j))

/-- A linear score on `n`-outcome measurements (generalizes state-discrimination success probability). -/
structure LinearScore (K : Type) [OrderedField K] (Op : Type) [OperatorSpace K Op] (n : Nat) where
  eval : (Fin n → Op) → K
  eval_mix : ∀ (r : Nat) (w : Fin r → K) (E : Fin r → Fin n → Op),
    eval (mixPOVM w E) = fsum r (fun k => w k * eval (E k))

/-- Pullback of a `LinearScore` along a classical stochastic relabeling `Q`. -/
def LinearScore.pullback {m n : Nat} (S : LinearScore K Op n) (Q : Fin m → Fin n → K) : LinearScore K Op m where
  eval := fun E => S.eval (relabel Q E)
  eval_mix := fun r w E => by
    have hcomm : relabel Q (mixPOVM w E) = mixPOVM w (fun k => relabel Q (E k)) := by
      funext i
      unfold relabel mixPOVM
      have h1 : (opSum m fun j => opSmul (Q j i) (opSum r fun k => opSmul (w k) (E k j))) =
          opSum m fun j => opSum r fun k => opSmul (w k) (opSmul (Q j i) (E k j)) := by
        apply opSum_congr; intro j
        rw [← opSum_smul]
        exact opSum_congr (fun k => by rw [← opSmul_smul, mul_comm (Q j i) (w k), opSmul_smul])
      rw [h1, opSum_comm]
      exact opSum_congr (fun k => opSum_smul m (w k) (fun j => opSmul (Q j i) (E k j)))
    rw [hcomm, S.eval_mix]

/-- Every projectively simulable measurement has a single relabeled projective component
    achieving at least the same linear score. -/
theorem exists_single_proj_ge_score {IsProj : (n : Nat) → (Fin n → Op) → Prop}
    {n : Nat} {E : Fin n → Op} (hSim : ProjectivelySimulable IsProj E) :
    ∀ (S : LinearScore K Op n),
      ∃ E' : Fin n → Op, IsSingleRelabeledProj IsProj E' ∧ S.eval E ≤ S.eval E' := by
  induction hSim with
  | @base m P hP =>
    intro S
    let Qid : Fin m → Fin m → K := fun j i => if i = j then 1 else 0
    refine ⟨P, ⟨m, P, Qid, hP, ?_, ?_, ?_⟩, le_refl _⟩
    · intro j i; dsimp only [Qid]; split
      · exact zero_le_one
      · exact le_refl 0
    · intro j; exact fsum_single j 1
    · funext i; unfold relabel; dsimp only [Qid]
      rw [opSum_congr (g := fun j => if j = i then P i else opZero) (fun j => by
        by_cases h : j = i
        · subst h; simp [opOne_smul]
        · have h' : i ≠ j := fun heq => h heq.symm
          simp [h, h', opZero_smul])]
      exact (opSum_single i (P i)).symm
  | @postprocess m k E Q _ hQ_nonneg hQ_sum ih =>
    intro S
    obtain ⟨E', ⟨r, P, Q1, hP, hQ1_nonneg, hQ1_sum, rfl⟩, hle⟩ := ih (S.pullback Q)
    refine ⟨relabel Q (relabel Q1 P), ⟨r, P, fun j i => fsum m (fun t => Q1 j t * Q t i),
      hP, ?_, ?_, relabel_relabel Q Q1 P⟩, hle⟩
    · intro j i; exact fsum_nonneg (fun t => mul_nonneg (hQ1_nonneg j t) (hQ_nonneg t i))
    · intro j
      rw [fsum_comm, fsum_congr (fun t => by rw [fsum_mul_left, hQ_sum t, mul_one]), hQ1_sum j]
  | @mixture r k w E hw_nonneg hw_sum _ ih =>
    intro S
    have hval := S.eval_mix r w E
    obtain ⟨k0, hk0⟩ := exists_le_of_fsum_le hw_nonneg hw_sum (le_refl (fsum r (fun j => w j * S.eval (E j))))
    rw [← hval] at hk0
    obtain ⟨E', hSingle, hle⟩ := ih k0 S
    exact ⟨E', hSingle, le_trans hk0 hle⟩

/-- **State-Discrimination Consequence** (`native-lower.tex` Theorem 1):
    If `Φ_v(M)` is projectively simulable (with `0 ≤ v ≤ 1`), then for any state ensemble
    `(p_i, ρ_i)` with `p_i ≥ 0` and `PSD (ρ_i)`, there exists a single native relabeled
    projective measurement `E'` whose success probability is at least `v` times that of `M`. -/
theorem state_discrimination_consequence {IsProj : (n : Nat) → (Fin n → Op) → Prop}
    {n : Nat} {v : K} {M : Fin n → Op}
    (hv1 : v ≤ 1) (hM : IsPOVM M)
    (hSim : ProjectivelySimulable IsProj (depolarize v M))
    (p : Fin n → K) (ρ : Fin n → Op)
    (hp : ∀ i, (0 : K) ≤ p i) (hρ : ∀ i, PSD (ρ i)) :
    ∃ E' : Fin n → Op, IsSingleRelabeledProj IsProj E' ∧
      v * succProb p ρ M ≤ succProb p ρ E' := by
  let S : LinearScore K Op n := {
    eval := succProb p ρ
    eval_mix := fun r w E => by
      unfold succProb mixPOVM
      have h1 : (fsum n fun i => p i * expect (ρ i) (opSum r fun k => opSmul (w k) (E k i))) =
          fsum n fun i => fsum r fun k => w k * (p i * expect (ρ i) (E k i)) := by
        apply fsum_congr; intro i
        rw [expect_opSum, ← fsum_mul_left]
        exact fsum_congr (fun k => by rw [expect_smul, ← mul_assoc, mul_comm (p i) (w k), mul_assoc])
      rw [h1, fsum_comm]
      exact fsum_congr (fun k => fsum_mul_left n (w k) (fun i => p i * expect (ρ i) (E k i)))
  }
  obtain ⟨E', hSingle, hle⟩ := exists_single_proj_ge_score hSim S
  refine ⟨E', hSingle, le_trans ?_ hle⟩
  change v * succProb p ρ M ≤ succProb p ρ (depolarize v M)
  unfold succProb depolarize
  rw [← fsum_mul_left]
  apply fsum_le_fsum
  intro i
  rw [expect_add, expect_smul, expect_smul, left_distrib]
  have h1 : v * (p i * expect (ρ i) (M i)) = p i * (v * expect (ρ i) (M i)) := by
    rw [← mul_assoc, mul_comm v (p i), mul_assoc]
  rw [h1]
  have hnoise : (0 : K) ≤ p i * ((1 - v) * tr (M i) / ofNat K (dim (Op := Op)) * expect (ρ i) opId) := by
    apply mul_nonneg (hp i)
    apply mul_nonneg
    · exact div_nonneg (mul_nonneg (sub_nonneg.mpr hv1) (tr_nonneg (hM.1 i)))
        (ofNat_pos (dim_pos (Op := Op)))
    · exact expect_nonneg (hρ i) psd_id
  have := add_le_add_left (p i * (v * expect (ρ i) (M i))) hnoise
  rwa [add_zero] at this

end OperatorSpace

end FlaggedPOVM
