import Mathlib
import KrausChannel
import LOCCSchmidt
import LOCCOperationalBridge
import MonotoneTransportCost
import GramFactorTwirlCore
import GramFactorCertCore
import ExactFiveSixCore

/-!
# Full Heterogeneous Rank-5 Box Certification Core (`n = 5, 6`)

Shared Lean 4.36.0 + Mathlib infrastructure for
`papers/isotropic-zero-error-schmidt/rank-five-full-heterogeneous-boxes`:
1. `scaledM` and `scaledM_approx` (generic in `n`): zero-division `Q`-scaled integer moment trees
   with automatic `1 / Q` uniform approximation error.
2. `HasProjMix`: existence of a nonnegative rank-5 projector mixture matching all `2^n - 1`
   non-full Walsh moments with Bell-sum `∑ V, R_V(P_j) = 5` and `R_∅(P_j) = 1`, closed under
   convex combinations (`hasProjMix_finset_sum`) and site permutations (`hasProjMix_perm`), and
   implying `IsSchmidtNumberLe 5` on the exact Bell surface `∏ i, (2 * F i) = 5`.
3. `proj_point_hasProjMix`: certified exact-point Neumann solver reusing the already-compiled
   rank-5 projector frames `(X, A, d, M)` and cached inverse `(pivK, pivP, cCols, cDens, V_tree)`
   from `ExactFiveSixN5Data` / `ExactFiveSixN6Data` + `ExactFiveSixN6V0..3`, with pure-integer
   residual checking (`checkHetRep`) and zero `Nodup` overhead on the sparse `extra` list.
4. `bTargetTree` / `bTargetDen` / `bTarget_eq_bTargetTree`: exact integer rational representation
   of degree-2 tensor-Bernstein targets (zero hardcoded target trees needed in certificate files).
5. `bernstein_full_box_surface_isSchmidtNumberLe_five` & `fullHetBox_theorem`: one-call master
   theorem certifying all statements of Theorem 1 of `rank-five-full-heterogeneous-boxes`.
-/

namespace IsotropicZeroErrorSchmidt.FullHetBoxCore

open Matrix BigOperators IsotropicZeroErrorSchmidt.KrausChannel
  IsotropicZeroErrorSchmidt.LOCCSchmidt IsotropicZeroErrorSchmidt.LOCCOperationalBridge
  IsotropicZeroErrorSchmidt.MonotoneTransportCost
  IsotropicZeroErrorSchmidt.GramFactorTwirlCore
  IsotropicZeroErrorSchmidt.GramFactorCertCore
  IsotropicZeroErrorSchmidt.ExactFiveSixCore

private lemma int_natAbs_cast_real (z : ℤ) : ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := by
  rcases Int.natAbs_eq z with h | h
  · have hR : (z : ℝ) = (z.natAbs : ℝ) := by
      simpa using congrArg (fun k : ℤ => (k : ℝ)) h
    rw [hR, abs_of_nonneg (Nat.cast_nonneg _)]
  · have hR : (z : ℝ) = -(z.natAbs : ℝ) := by
      simpa using congrArg (fun k : ℤ => (k : ℝ)) h
    rw [hR, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]

private lemma prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (h1 a (Finset.mem_insert_self a s))
      (ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
          (fun i hi => h1 i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (le_trans (h0 a (Finset.mem_insert_self a s)) (h1 a (Finset.mem_insert_self a s)))

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by decide +revert

private lemma sum_zmod2' {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) :
    ∑ x : ZMod 2, f x = f 0 + f 1 := by
  have h : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [h, Finset.sum_pair (by decide)]

private lemma sum_G2_succ' {n : ℕ} {M : Type*} [AddCommMonoid M] (f : G2 (n + 1) → M) :
    ∑ x : G2 (n + 1), f x =
      (∑ x : G2 n, f (Fin.cons 0 x)) + (∑ x : G2 n, f (Fin.cons 1 x)) := by
  let e : G2 (n + 1) ≃ ZMod 2 × G2 n :=
    { toFun := fun x => (x 0, fun i => x i.succ)
      invFun := fun p => Fin.cons p.1 p.2
      left_inv := fun x => by ext i; refine Fin.cases ?_ ?_ i <;> simp
      right_inv := fun p => by ext <;> simp }
  rw [Fintype.sum_equiv e f (fun p => f (Fin.cons p.1 p.2)) (fun x => by
    dsimp only [e, Equiv.coe_fn_mk]
    congr 1; ext i; refine Fin.cases ?_ ?_ i <;> simp)]
  rw [Fintype.sum_prod_type, sum_zmod2']

/-! ### Part 1: Generic `Q`-Scaled Moment Trees -/

/-- `Q`-scaled integer moment tree: `⌊(m(u) * Q) / m(0)⌋`. -/
def scaledM {n : ℕ} (Q : ℕ) (m : BinTree ℤ n) : BinTree ℤ n :=
  mapTree (fun x => (x * (Q : ℤ)) / evalTree m 0) m

/-- Uniform `1 / Q` approximation bound for `scaledM Q m`. -/
lemma scaledM_approx {n : ℕ} (Q : ℕ) (hQ : 0 < Q) (m : BinTree ℤ n)
    (hD : 0 < evalTree m 0) (u : G2 n) :
    |((evalTree m u : ℤ) : ℝ) / ((evalTree m 0 : ℤ) : ℝ) -
      ((evalTree (scaledM Q m) u : ℤ) : ℝ) / (Q : ℝ)| ≤ 1 / (Q : ℝ) := by
  simp only [scaledM, evalTree_mapTree]
  set x : ℤ := evalTree m u
  set d : ℤ := evalTree m 0
  set q : ℤ := (x * (Q : ℤ)) / d
  set r : ℤ := (x * (Q : ℤ)) % d
  have hdiv : d * q + r = x * (Q : ℤ) := Int.mul_ediv_add_emod (x * (Q : ℤ)) d
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (ne_of_gt hD)
  have hrd : r < d := Int.emod_lt_of_pos _ hD
  have hdR_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hD
  have hQR_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hdivR : (d : ℝ) * (q : ℝ) + (r : ℝ) = (x : ℝ) * (Q : ℝ) := by exact_mod_cast hdiv
  have hdiff : (x : ℝ) / (d : ℝ) - (q : ℝ) / (Q : ℝ) = (r : ℝ) / ((d : ℝ) * (Q : ℝ)) := by
    have hdne : (d : ℝ) ≠ 0 := ne_of_gt hdR_pos
    have hQne : (Q : ℝ) ≠ 0 := ne_of_gt hQR_pos
    field_simp [hdne, hQne]
    linarith
  rw [hdiff, abs_of_nonneg (div_nonneg (by exact_mod_cast hr0)
    (mul_nonneg (le_of_lt hdR_pos) (le_of_lt hQR_pos)))]
  have hrR_le : (r : ℝ) ≤ (d : ℝ) := by exact_mod_cast le_of_lt hrd
  calc (r : ℝ) / ((d : ℝ) * (Q : ℝ))
      ≤ (d : ℝ) / ((d : ℝ) * (Q : ℝ)) :=
        div_le_div_of_nonneg_right hrR_le (mul_nonneg (le_of_lt hdR_pos) (le_of_lt hQR_pos))
    _ = 1 / (Q : ℝ) := by field_simp [ne_of_gt hdR_pos]

/-! ### Part 2: `HasProjMix` Closure Properties & Surface Achievability -/

/-- Existence of a finite nonnegative mixture of rank-5 Bell-sum-5 Gram factors matching
every non-full Walsh moment `b (indVec U)` (`U ≠ Finset.univ`). -/
def HasProjMix {n : ℕ} (b : G2 n → ℝ) : Prop :=
  ∃ (N : ℕ) (w : Fin N → ℝ) (Y : Fin N → Matrix (G2 n) (Fin 5) ℝ),
    (∀ j : Fin N, 0 ≤ w j) ∧
    (∀ j : Fin N, 0 < ∑ a : G2 n, ∑ c : G2 n, (Y j * (Y j)ᵀ) a c ^ 2) ∧
    (∀ j : Fin N, gramWalshMoment (Y j * (Y j)ᵀ) ∅ = 1) ∧
    (∀ j : Fin N, ∑ V : Finset (Fin n), gramWalshMoment (Y j * (Y j)ᵀ) V = 5) ∧
    (∀ U : Finset (Fin n), U ≠ Finset.univ →
      ∑ j : Fin N, w j * gramWalshMoment (Y j * (Y j)ᵀ) U = b (indVec U))

lemma hasProjMix_congr {n : ℕ} {b₁ b₂ : G2 n → ℝ}
    (h : ∀ u : G2 n, u ≠ allOnes n → b₁ u = b₂ u) (h₁ : HasProjMix b₁) : HasProjMix b₂ := by
  rcases h₁ with ⟨N, w, Y, hw, hpos, h0, hbell, hmatch⟩
  refine ⟨N, w, Y, hw, hpos, h0, hbell, fun U hU => ?_⟩
  have hind : indVec U ≠ allOnes n := fun heq => by
    apply hU; rw [← suppOfG2_indVec U, heq, suppOfG2_allOnes]
  rw [hmatch U hU, h (indVec U) hind]

private lemma permFactor_frob_sq {n k : ℕ} (σ : Equiv.Perm (Fin n)) (Y : Matrix (G2 n) (Fin k) ℝ) :
    (∑ a : G2 n, ∑ b : G2 n, (permFactor σ Y * (permFactor σ Y)ᵀ) a b ^ 2) =
    (∑ a : G2 n, ∑ b : G2 n, (Y * Yᵀ) a b ^ 2) := by
  let eG : G2 n ≃ G2 n :=
    { toFun := fun a i => a (σ i)
      invFun := fun a i => a (σ.symm i)
      left_inv := fun a => by ext i; dsimp only; rw [Equiv.apply_symm_apply]
      right_inv := fun a => by ext i; dsimp only; rw [Equiv.symm_apply_apply] }
  have hP : ∀ a b : G2 n,
      (permFactor σ Y * (permFactor σ Y)ᵀ) a b = (Y * Yᵀ) (eG a) (eG b) := fun a b => by
    simp [Matrix.mul_apply, permFactor, eG]
  simp_rw [hP]
  rw [Fintype.sum_equiv eG _ (fun a => ∑ b : G2 n, (Y * Yᵀ) a (eG b) ^ 2) (fun _ => rfl)]
  refine Finset.sum_congr rfl fun a _ =>
    Fintype.sum_equiv eG _ (fun b => (Y * Yᵀ) a b ^ 2) (fun _ => rfl)

private lemma permFactor_bell_sum {n k : ℕ} (σ : Equiv.Perm (Fin n)) (Y : Matrix (G2 n) (Fin k) ℝ) :
    ∑ V : Finset (Fin n), gramWalshMoment (permFactor σ Y * (permFactor σ Y)ᵀ) V =
    ∑ V : Finset (Fin n), gramWalshMoment (Y * Yᵀ) V := by
  simp_rw [gramFactor_perm_walshMoment]
  let eF : Finset (Fin n) ≃ Finset (Fin n) :=
    { toFun := fun V => V.map σ.symm.toEmbedding
      invFun := fun V => V.map σ.toEmbedding
      left_inv := fun V => by ext i; simp
      right_inv := fun V => by ext i; simp }
  exact Fintype.sum_equiv eF _ _ (fun _ => rfl)

/-- `HasProjMix` is preserved under arbitrary site permutations `σ : Equiv.Perm (Fin n)`. -/
theorem hasProjMix_perm {n : ℕ} {b : G2 n → ℝ} (σ : Equiv.Perm (Fin n))
    (h : HasProjMix b) : HasProjMix (fun u => b (permG2 σ u)) := by
  rcases h with ⟨N, w, Y, hw, hpos, h0, hbell, hmatch⟩
  refine ⟨N, w, fun j => permFactor σ (Y j), hw, fun j => ?_, fun j => ?_, fun j => ?_, fun U hU => ?_⟩
  · rw [permFactor_frob_sq]; exact hpos j
  · rw [gramFactor_perm_walshMoment, Finset.map_empty]; exact h0 j
  · rw [permFactor_bell_sum]; exact hbell j
  · simp_rw [gramFactor_perm_walshMoment]
    have hU' : U.map σ.symm.toEmbedding ≠ Finset.univ := by
      intro heq
      apply hU
      ext i
      simp only [Finset.mem_univ, iff_true]
      have hmem : σ.symm i ∈ U.map σ.symm.toEmbedding := by rw [heq]; exact Finset.mem_univ _
      rw [Finset.mem_map] at hmem
      rcases hmem with ⟨a, ha, haeq⟩
      have : a = i := σ.symm.injective haeq
      rwa [← this]
    rw [hmatch (U.map σ.symm.toEmbedding) hU', indVec_map_symm]

/-- `HasProjMix` is closed under finite nonnegative linear combinations. -/
theorem hasProjMix_finset_sum {n : ℕ} {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (b : ι → G2 n → ℝ)
    (hc : ∀ t : ι, 0 ≤ c t)
    (hb : ∀ t : ι, HasProjMix (b t)) :
    HasProjMix (fun u => ∑ t : ι, c t * b t u) := by
  choose N w Y hw hpos h0 hbell hmatch using hb
  let SigmaIdx := (t : ι) × Fin (N t)
  let e : Fin (Fintype.card SigmaIdx) ≃ SigmaIdx := (Fintype.equivFin SigmaIdx).symm
  refine ⟨Fintype.card SigmaIdx, fun idx => c (e idx).1 * w (e idx).1 (e idx).2,
    fun idx => Y (e idx).1 (e idx).2, ?_, ?_, ?_, ?_, ?_⟩
  · intro idx; exact mul_nonneg (hc (e idx).1) (hw (e idx).1 (e idx).2)
  · intro idx; exact hpos (e idx).1 (e idx).2
  · intro idx; exact h0 (e idx).1 (e idx).2
  · intro idx; exact hbell (e idx).1 (e idx).2
  · intro U hU
    rw [Fintype.sum_equiv e _ (fun p : SigmaIdx => (c p.1 * w p.1 p.2) *
      gramWalshMoment (Y p.1 p.2 * (Y p.1 p.2)ᵀ) U) (fun _ => rfl)]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← hmatch t U hU, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring

/-- On the exact Bell surface `∏ i, (2 * F i) = 5`, `HasProjMix` recovers the omitted full-mask
moment and yields `IsSchmidtNumberLe 5 (prodIsoState (fun _ => 2) F)`. -/
theorem hasProjMix_surface_isSchmidtNumberLe_five {n : ℕ} (hn : 0 < n)
    (F : Fin n → ℝ) (hSurf : ∏ i : Fin n, (2 * F i) = 5)
    (hmix : HasProjMix (fun u => ∏ i ∈ suppOfG2 u, (2 * F i - 1))) :
    IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin n => 2) F) := by
  rcases hmix with ⟨N, w, Y, hw, hpos, h0, hbell, hmatch⟩
  have hwalsh_all : ∀ U : Finset (Fin n),
      ∑ j : Fin N, w j * gramWalshMoment (Y j * (Y j)ᵀ) U = ∏ i ∈ U, (2 * F i - 1) := by
    intro U
    by_cases hU : U = Finset.univ
    · subst hU
      have hempty_ne : (∅ : Finset (Fin n)) ≠ Finset.univ := by
        intro h
        have hcard : (0 : ℕ) = n := by
          have := congrArg Finset.card h
          simpa [Fintype.card_fin] using this
        omega
      have hw_sum : ∑ j : Fin N, w j = 1 := by
        have h0eq := hmatch ∅ hempty_ne
        simp_rw [h0, mul_one, suppOfG2_indVec, Finset.prod_empty] at h0eq
        exact h0eq
      have htotal_lhs : ∑ V : Finset (Fin n),
          ∑ j : Fin N, w j * gramWalshMoment (Y j * (Y j)ᵀ) V = 5 := by
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, hbell, ← Finset.sum_mul, hw_sum, one_mul]
      have htotal_rhs : ∑ V : Finset (Fin n), ∏ i ∈ V, (2 * F i - 1) = 5 := by
        have hprod := Finset.prod_one_add (s := (Finset.univ : Finset (Fin n)))
          (f := fun i => 2 * F i - 1)
        have h1 : ∏ i : Fin n, (1 + (2 * F i - 1)) = ∏ i : Fin n, (2 * F i) :=
          Finset.prod_congr rfl fun i _ => by ring
        rw [h1, hSurf, Finset.powerset_univ] at hprod
        exact hprod.symm
      have hsplit_lhs : ∑ V : Finset (Fin n),
          ∑ j : Fin N, w j * gramWalshMoment (Y j * (Y j)ᵀ) V =
          (∑ j : Fin N, w j * gramWalshMoment (Y j * (Y j)ᵀ) Finset.univ) +
          ∑ V ∈ Finset.univ.erase Finset.univ,
            ∑ j : Fin N, w j * gramWalshMoment (Y j * (Y j)ᵀ) V :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
      have hsplit_rhs : ∑ V : Finset (Fin n), ∏ i ∈ V, (2 * F i - 1) =
          (∏ i ∈ (Finset.univ : Finset (Fin n)), (2 * F i - 1)) +
          ∑ V ∈ Finset.univ.erase Finset.univ, ∏ i ∈ V, (2 * F i - 1) :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
      have herase_eq :
          ∑ V ∈ Finset.univ.erase Finset.univ,
            ∑ j : Fin N, w j * gramWalshMoment (Y j * (Y j)ᵀ) V =
          ∑ V ∈ Finset.univ.erase Finset.univ, ∏ i ∈ V, (2 * F i - 1) :=
        Finset.sum_congr rfl fun V hV => by
          simpa [suppOfG2_indVec] using hmatch V (Finset.ne_of_mem_erase hV)
      linarith
    · simpa [suppOfG2_indVec] using hmatch U hU
  exact gramFactor_mixture_isSchmidtNumberLe_five F w Y hw hpos hwalsh_all

/-! ### Part 3: Pure-Integer Residual Checker & Exact-Point Neumann Solver -/

/-- Sum of negative magnitudes `∑_{v < 0} (-v)` in an integer-weighted sparse list. -/
def extraNegSum {n m : ℕ} : List (Fin m × Equiv.Perm (Fin n) × ℤ) → ℕ
  | [] => 0
  | (_, _, v) :: rest => (if v < 0 then v.natAbs else 0) + extraNegSum rest

/-- Sum of absolute weights `∑ |v|` in an integer-weighted sparse list. -/
def extraAbsSum {n m : ℕ} : List (Fin m × Equiv.Perm (Fin n) × ℤ) → ℕ
  | [] => 0
  | (_, _, v) :: rest => v.natAbs + extraAbsSum rest

/-- Evaluate `∑_{(k, σ, v) ∈ extra} v * evalTree (sM k) (permG2 σ u)` in `ℤ`. -/
def evalExtra {n m : ℕ} (sM : Fin m → BinTree ℤ n)
    (extra : List (Fin m × Equiv.Perm (Fin n) × ℤ)) (u : G2 n) : ℤ :=
  extra.foldl (fun acc e => acc + e.2.2 * evalTree (sM e.1) (permG2 e.2.1 u)) 0

private lemma evalExtra_foldl {n m : ℕ} (sM : Fin m → BinTree ℤ n)
    (extra : List (Fin m × Equiv.Perm (Fin n) × ℤ)) (u : G2 n) (init : ℤ) :
    extra.foldl (fun acc e => acc + e.2.2 * evalTree (sM e.1) (permG2 e.2.1 u)) init =
    init + (extra.map (fun e => e.2.2 * evalTree (sM e.1) (permG2 e.2.1 u))).sum := by
  induction extra generalizing init with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    ring

lemma evalExtra_eq {n m : ℕ} (sM : Fin m → BinTree ℤ n)
    (extra : List (Fin m × Equiv.Perm (Fin n) × ℤ)) (u : G2 n) :
    (evalExtra sM extra u : ℝ) =
      (extra.map (fun e => (e.2.2 : ℝ) * ((evalTree (sM e.1) (permG2 e.2.1 u) : ℤ) : ℝ))).sum := by
  unfold evalExtra
  rw [evalExtra_foldl, zero_add]
  induction extra with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul, ih]

private lemma list_neg_bound {n m : ℕ} (extra : List (Fin m × Equiv.Perm (Fin n) × ℤ))
    (p : Fin m × Equiv.Perm (Fin n)) :
    -((extraNegSum extra : ℕ) : ℝ) ≤
      (extra.map (fun e => if (e.1, e.2.1) = p then (e.2.2 : ℝ) else 0)).sum := by
  induction extra with
  | nil => simp [extraNegSum]
  | cons hd tl ih =>
    rcases hd with ⟨k, σ, v⟩
    simp only [extraNegSum, Nat.cast_add, List.map_cons, List.sum_cons]
    have h1 : -(if v < 0 then (v.natAbs : ℝ) else 0) ≤
        (if (k, σ) = p then (v : ℝ) else 0) := by
      split_ifs with hlt hpeq hpeq
      · have hv : (v : ℝ) = -(v.natAbs : ℝ) := by
          have : (v.natAbs : ℤ) = -v := Int.ofNat_natAbs_of_nonpos (le_of_lt hlt)
          exact_mod_cast (show v = -(v.natAbs : ℤ) by omega)
        linarith
      · have : (0 : ℝ) ≤ (v.natAbs : ℝ) := Nat.cast_nonneg _
        linarith
      · have hv : (0 : ℝ) ≤ (v : ℝ) := by exact_mod_cast (not_lt.mp hlt)
        linarith
      · norm_num
    push_cast at h1 ⊢
    linarith

/-- Pure-integer recursive checker for all non-`allOnes` leaves `u : G2 n`:
`|bNum u * (Q * W_den) - bDen * (fl_num * rsQ (popcount u) + evalExtra sM extra u)| ≤ rMax * bDen * W_den`. -/
def checkHetRepAux {n m : ℕ} (Q W_den bDen fl_num rMax : ℕ)
    (sM : Fin m → BinTree ℤ n) (rsQ : Fin n → ℤ)
    (extra : List (Fin m × Equiv.Perm (Fin n) × ℤ)) :
    {k : ℕ} → (Bits k → Bits n) → ℕ → Bool → BinTree ℤ k → Bool
  | 0, mkIdx, wt, isAllOnes, .leaf bn =>
      if isAllOnes then true
      else
        let u := evalBits (mkIdx .nil)
        let rs : ℤ := if h : wt < n then rsQ ⟨wt, h⟩ else 0
        let approx : ℤ := (fl_num : ℤ) * rs + evalExtra sM extra u
        decide ((bn * ((Q : ℤ) * (W_den : ℤ)) - (bDen : ℤ) * approx).natAbs ≤
          rMax * bDen * W_den)
  | _ + 1, mkIdx, wt, isAllOnes, .node l r =>
      checkHetRepAux Q W_den bDen fl_num rMax sM rsQ extra
        (fun bs => mkIdx (.cons false bs)) wt false l &&
      checkHetRepAux Q W_den bDen fl_num rMax sM rsQ extra
        (fun bs => mkIdx (.cons true bs)) (wt + 1) isAllOnes r

/-- Top-level pure-integer certificate checker for a single representative `bNum`. -/
def checkHetRep {n m : ℕ} (Q W_den bDen fl_num rMax : ℕ)
    (sM : Fin m → BinTree ℤ n) (rsQ : Fin n → ℤ)
    (extra : List (Fin m × Equiv.Perm (Fin n) × ℤ)) (bNum : BinTree ℤ n) : Bool :=
  checkHetRepAux Q W_den bDen fl_num rMax sM rsQ extra id 0 true bNum

private def bitsCount : {k : ℕ} → Bits k → ℕ
  | 0, .nil => 0
  | _ + 1, .cons b bs => (if b then 1 else 0) + bitsCount bs

private def bitsAllTrue : {k : ℕ} → Bits k → Bool
  | 0, .nil => true
  | _ + 1, .cons b bs => b && bitsAllTrue bs

private lemma bitsCount_bitsOfG2 : {k : ℕ} → (u : G2 k) →
    bitsCount (bitsOfG2 u) = (suppOfG2 u).card
  | 0, u => by
    have : suppOfG2 u = ∅ := by ext i; exact i.elim0
    simp [bitsOfG2, bitsCount, this]
  | k + 1, u => by
    simp only [bitsOfG2, bitsCount]
    rw [bitsCount_bitsOfG2 (fun i => u i.succ)]
    have hcard : (suppOfG2 u).card =
        (if u 0 ≠ 0 then 1 else 0) + (suppOfG2 (fun i : Fin k => u i.succ)).card := by
      have himg : suppOfG2 u =
          (if u 0 ≠ 0 then {(0 : Fin (k + 1))} else ∅) ∪
          (suppOfG2 (fun i : Fin k => u i.succ)).map (Fin.succEmb k) := by
        ext i
        refine Fin.cases ?_ ?_ i
        · by_cases h0 : u 0 ≠ 0 <;> simp [suppOfG2, h0]
        · intro j
          by_cases h0 : u 0 ≠ 0 <;> simp [suppOfG2, h0]
      rw [himg, Finset.card_union_of_disjoint]
      · rw [Finset.card_map]
        by_cases h0 : u 0 ≠ 0 <;> simp [h0]
      · rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [Finset.mem_map] at hx2
        rcases hx2 with ⟨j, _, rfl⟩
        by_cases h0 : u 0 ≠ 0 <;> simp [h0] at hx1
    simpa [decide_eq_true_eq] using hcard.symm

private lemma bitsAllTrue_bitsOfG2 : {k : ℕ} → (u : G2 k) →
    bitsAllTrue (bitsOfG2 u) = decide (u = allOnes k)
  | 0, u => by
    have hu : u = allOnes 0 := by ext i; exact i.elim0
    simp [bitsOfG2, bitsAllTrue, hu]
  | k + 1, u => by
    simp only [bitsOfG2, bitsAllTrue, bitsAllTrue_bitsOfG2 (fun i => u i.succ)]
    rcases zmod2_cases (u 0) with h0 | h0
    · have hne : u ≠ allOnes (k + 1) := fun h => by
        have := congr_fun h 0; simp [allOnes, h0] at this
      simp [h0, hne]
    · have hiff : (u = allOnes (k + 1)) ↔ (fun i : Fin k => u i.succ) = allOnes k := by
        constructor
        · intro h; ext i; simpa [allOnes] using congr_fun h i.succ
        · intro h; ext i; refine Fin.cases ?_ ?_ i
          · simpa [allOnes] using h0
          · intro j; simpa [allOnes] using congr_fun h j
      simp [h0, hiff]

private lemma checkHetRepAux_sound {n m : ℕ} (Q W_den bDen fl_num rMax : ℕ)
    (sM : Fin m → BinTree ℤ n) (rsQ : Fin n → ℤ)
    (extra : List (Fin m × Equiv.Perm (Fin n) × ℤ)) :
    {k : ℕ} → (mkIdx : Bits k → Bits n) → (wt : ℕ) → (isAllOnes : Bool) → (bNum : BinTree ℤ k) →
    (∀ bs : Bits k, bitsCount (mkIdx bs) = wt + bitsCount bs) →
    (∀ bs : Bits k, bitsAllTrue (mkIdx bs) = (isAllOnes && bitsAllTrue bs)) →
    checkHetRepAux Q W_den bDen fl_num rMax sM rsQ extra mkIdx wt isAllOnes bNum = true →
    ∀ u : G2 k,
      bitsAllTrue (mkIdx (bitsOfG2 u)) = false →
      let fullU := evalBits (mkIdx (bitsOfG2 u))
      let fullWt := bitsCount (mkIdx (bitsOfG2 u))
      ∀ (hwt : fullWt < n),
      ((evalTree bNum u * ((Q : ℤ) * (W_den : ℤ)) -
        (bDen : ℤ) * ((fl_num : ℤ) * rsQ ⟨fullWt, hwt⟩ + evalExtra sM extra fullU)).natAbs : ℕ) ≤
        rMax * bDen * W_den
  | 0, mkIdx, wt, isAllOnes, .leaf bn, hwt_eq, hall_eq, hchk, u, hnotAll, hwt => by
    have hu : bitsOfG2 u = .nil := rfl
    have hall : isAllOnes = false := by
      have := hall_eq .nil
      simp only [bitsAllTrue, Bool.and_true] at this
      rw [← hu] at this
      rw [← this, hnotAll]
    simp only [checkHetRepAux, hall, Bool.false_eq_true, ↓reduceIte] at hchk
    have hwteq : bitsCount (mkIdx .nil) = wt := by
      simpa [bitsCount] using hwt_eq .nil
    have hwt' : wt < n := by rwa [hu, hwteq] at hwt
    simp only [hwt', ↓reduceDIte, decide_eq_true_eq] at hchk
    have hfin : (⟨bitsCount (mkIdx (bitsOfG2 u)), hwt⟩ : Fin n) = ⟨wt, hwt'⟩ :=
      Fin.ext (by dsimp only; rw [hu]; exact hwteq)
    rw [hfin]
    simpa only [evalTree, hu] using hchk
  | k + 1, mkIdx, wt, isAllOnes, .node l r, hwt_eq, hall_eq, hchk, u, hnotAll, hwt => by
    simp only [checkHetRepAux, Bool.and_eq_true] at hchk
    rcases zmod2_cases (u 0) with h0 | h0
    · have hbits : bitsOfG2 u = .cons false (bitsOfG2 (fun i => u i.succ)) := by
        simp [bitsOfG2, h0]
      have hL := checkHetRepAux_sound Q W_den bDen fl_num rMax sM rsQ extra
        (fun bs => mkIdx (.cons false bs)) wt false l
        (fun bs => by simpa [bitsCount] using hwt_eq (.cons false bs))
        (fun bs => by simpa [bitsAllTrue] using hall_eq (.cons false bs))
        hchk.1 (fun i => u i.succ)
        (by rwa [← hbits])
        (by rwa [← hbits])
      simpa [evalTree, h0, hbits] using hL
    · have hbits : bitsOfG2 u = .cons true (bitsOfG2 (fun i => u i.succ)) := by
        simp [bitsOfG2, h0]
      have hR := checkHetRepAux_sound Q W_den bDen fl_num rMax sM rsQ extra
        (fun bs => mkIdx (.cons true bs)) (wt + 1) isAllOnes r
        (fun bs => by
          have := hwt_eq (.cons true bs)
          simp only [bitsCount, ↓reduceIte] at this
          omega)
        (fun bs => by simpa [bitsAllTrue] using hall_eq (.cons true bs))
        hchk.2 (fun i => u i.succ)
        (by rwa [← hbits])
        (by rwa [← hbits])
      simpa [evalTree, h0, one_ne_zero, hbits] using hR

lemma checkHetRep_sound {n m : ℕ} (Q W_den bDen fl_num rMax : ℕ)
    (sM : Fin m → BinTree ℤ n) (rsQ : Fin n → ℤ)
    (extra : List (Fin m × Equiv.Perm (Fin n) × ℤ)) (bNum : BinTree ℤ n)
    (hchk : checkHetRep Q W_den bDen fl_num rMax sM rsQ extra bNum = true)
    (u : G2 n) (hu : u ≠ allOnes n) (hwt : (suppOfG2 u).card < n) :
    ((evalTree bNum u * ((Q : ℤ) * (W_den : ℤ)) -
      (bDen : ℤ) * ((fl_num : ℤ) * rsQ ⟨(suppOfG2 u).card, hwt⟩ + evalExtra sM extra u)).natAbs : ℕ) ≤
      rMax * bDen * W_den := by
  have h1 := checkHetRepAux_sound Q W_den bDen fl_num rMax sM rsQ extra id 0 true bNum
    (fun bs => by simp) (fun bs => by simp) hchk u
    (by simp [bitsAllTrue_bitsOfG2, hu])
    (by simpa [bitsCount_bitsOfG2] using hwt)
  simpa [evalBits_bitsOfG2, bitsCount_bitsOfG2] using h1

private lemma checkRowErr_sound'' {n : ℕ} (M_V Q_err eMax : ℕ) (vRow : BinTree ℤ n)
    (hMV : 0 < M_V) (hQ : 0 < Q_err) :
    {m : ℕ} → (rowIdx : Bits m) → (isDiag : Bool) →
      (cCols : BinTree (BinTree ℤ n) m) → (cDens : BinTree ℤ m) →
      (∀ j : G2 m, 0 < evalTree cDens j) →
      checkRowErr M_V Q_err eMax vRow rowIdx isDiag cCols cDens = true →
      ∑ j : G2 m,
        |(if isDiag && decide (evalBits rowIdx = j) then (1 : ℝ) else 0) -
          (dotTree vRow (evalTree cCols j) : ℝ) / ((M_V : ℝ) * ((evalTree cDens j : ℤ) : ℝ))| ≤
        ((2 ^ m * eMax : ℕ) : ℝ) / (Q_err : ℝ)
  | 0, .nil, isDiag, .leaf cCol, .leaf cDen, hDen, hchk => by
    have hu : (Finset.univ : Finset (G2 0)) = {Fin.elim0} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim x Fin.elim0
    rw [hu, Finset.sum_singleton]
    have hEq : evalBits Bits.nil = (Fin.elim0 : G2 0) := rfl
    simp only [hEq, decide_true, Bool.and_true, evalTree, pow_zero, one_mul]
    exact checkCellErr_sound M_V Q_err eMax isDiag cDen (dotTree vRow cCol) hMV hQ (hDen Fin.elim0) hchk
  | m + 1, .cons b bs, isDiag, .node cl cr, .node dl dr, hDen, hchk => by
    simp only [checkRowErr, Bool.and_eq_true] at hchk
    rw [sum_G2_succ']
    simp only [evalTree, Fin.cons_zero, Fin.cons_succ, ↓reduceIte, one_ne_zero]
    have hDenL : ∀ j : G2 m, 0 < evalTree dl j := fun j => by
      simpa [evalTree] using hDen (Fin.cons 0 j)
    have hDenR : ∀ j : G2 m, 0 < evalTree dr j := fun j => by
      simpa [evalTree] using hDen (Fin.cons 1 j)
    have hL := checkRowErr_sound'' M_V Q_err eMax vRow hMV hQ bs (isDiag && !b) cl dl hDenL hchk.1
    have hR := checkRowErr_sound'' M_V Q_err eMax vRow hMV hQ bs (isDiag && b) cr dr hDenR hchk.2
    have hConsEq : ∀ (x y : ZMod 2) (u v : G2 m),
        ((Fin.cons x u : G2 (m + 1)) = Fin.cons y v) ↔ (x = y ∧ u = v) := fun x y u v => by
      constructor
      · intro h
        refine ⟨by simpa using congr_fun h 0, ?_⟩
        ext i; simpa using congr_fun h i.succ
      · rintro ⟨rfl, rfl⟩; rfl
    have hL' : ∀ j : G2 m,
        (isDiag && decide (evalBits (Bits.cons b bs) = Fin.cons 0 j)) =
        ((isDiag && !b) && decide (evalBits bs = j)) := fun j => by
      simp only [evalBits, hConsEq]; cases b <;> cases isDiag <;> simp
    have hR' : ∀ j : G2 m,
        (isDiag && decide (evalBits (Bits.cons b bs) = Fin.cons 1 j)) =
        ((isDiag && b) && decide (evalBits bs = j)) := fun j => by
      simp only [evalBits, hConsEq]; cases b <;> cases isDiag <;> simp
    simp_rw [hL', hR']
    have hsum : ((2 ^ m * eMax : ℕ) : ℝ) / (Q_err : ℝ) + ((2 ^ m * eMax : ℕ) : ℝ) / (Q_err : ℝ) =
        ((2 ^ (m + 1) * eMax : ℕ) : ℝ) / (Q_err : ℝ) := by
      rw [pow_succ]; push_cast; ring
    linarith

private lemma checkRowsErr_sound'' {n : ℕ} (M_V Q_err eMax : ℕ)
    (cCols : BinTree (BinTree ℤ n) n) (cDens : BinTree ℤ n) :
    {m : ℕ} → (pfx : Bits m → Bits n) → (vRows : BinTree (BinTree ℤ n) m) →
      checkRowsErr M_V Q_err eMax cCols cDens pfx vRows = true →
      ∀ i : G2 m, checkRowErr M_V Q_err eMax (evalTree vRows i) (pfx (bitsOfG2 i)) true cCols cDens = true
  | 0, pfx, .leaf vRow, h, i => by
    have hi : bitsOfG2 i = .nil := rfl
    rw [hi]; simpa [checkRowsErr, evalTree] using h
  | _ + 1, pfx, .node l r, h, i => by
    simp only [checkRowsErr, Bool.and_eq_true] at h
    simp only [evalTree, bitsOfG2]
    rcases zmod2_cases (i 0) with hi | hi
    · simp only [hi, ↓reduceIte, ne_eq, not_true_eq_false, decide_false]
      exact checkRowsErr_sound'' M_V Q_err eMax cCols cDens _ l h.1 (fun k => i k.succ)
    · simp only [hi, one_ne_zero, ↓reduceIte, ne_eq, not_false_eq_true, decide_true]
      exact checkRowsErr_sound'' M_V Q_err eMax cCols cDens _ r h.2 (fun k => i k.succ)

private lemma checkRowsAbs_sound'' {n : ℕ} (K_V_num : ℕ) :
    {m : ℕ} → (vRows : BinTree (BinTree ℤ n) m) →
      checkRowsAbs K_V_num vRows = true →
      ∀ i : G2 m, absSumTree (evalTree vRows i) ≤ K_V_num
  | 0, .leaf vRow, h, _ => by
    simp only [checkRowsAbs, decide_eq_true_eq] at h; exact h
  | _ + 1, .node l r, h, i => by
    simp only [checkRowsAbs, Bool.and_eq_true] at h
    simp only [evalTree]
    split_ifs
    · exact checkRowsAbs_sound'' K_V_num l h.1 _
    · exact checkRowsAbs_sound'' K_V_num r h.2 _

/-- Master exact-point Neumann certificate theorem:
reuses the pre-compiled rank-5 projector frames `(X, A, d, M)` and cached inverse
`(pivK, pivP, cCols, cDens, V_tree)` to prove `HasProjMix (fun u => bNum u / bDen)`
from a single pure-integer `checkHetRep = true` check and one scalar margin inequality. -/
theorem proj_point_hasProjMix {n m : ℕ}
    (X : Fin m → BinTree Vec5 n)
    (A : Fin m → Mat5)
    (d : Fin m → ℤ)
    (hAdj : ∀ k : Fin m, checkGramAdj (X k) (A k) (d k) = true)
    (M : Fin m → BinTree ℤ n)
    (hM : ∀ k : Fin m, projMomentsTree (X k) (A k) = M k)
    (hD_pos : ∀ k : Fin m, 0 < evalTree (M k) 0)
    (hBellSum : ∀ k : Fin m, sumTree (M k) = 5 * evalTree (M k) 0)
    (orbSize : Fin m → ℕ)
    (orbMin : ℕ)
    (horbMin : ∀ k : Fin m, orbMin ≤ orbSize k)
    (Q : ℕ) (hQ_pos_nat : 0 < Q)
    (sM : Fin m → BinTree ℤ n)
    (hsM : ∀ k : Fin m, sM k = scaledM Q (M k))
    (rsQ : Fin n → ℤ)
    (hrsQ : ∀ c : Fin n,
      |(∑ k : Fin m, (orbSize k : ℝ) *
          (((cardSumsTree (M k)).getD c.val 0 : ℝ) /
            ((n.choose c.val : ℝ) * ((evalTree (M k) 0 : ℤ) : ℝ)))) -
        (rsQ c : ℝ) / (Q : ℝ)| ≤ 1 / (Q : ℝ))
    (pivK : BinTree (Fin m) n)
    (pivP : BinTree (Equiv.Perm (Fin n)) n)
    (h_piv_inj : ∀ j1 j2 : G2 n, j1 ≠ allOnes n → j2 ≠ allOnes n →
      (evalTree pivK j1, evalTree pivP j1) = (evalTree pivK j2, evalTree pivP j2) → j1 = j2)
    (cCols : BinTree (BinTree ℤ n) n)
    (cDens : BinTree ℤ n)
    (hcCols : ∀ j u : G2 n,
      evalTree (evalTree cCols j) u =
        if j = allOnes n then (if u = allOnes n then 1 else 0)
        else (if u = allOnes n then 0 else evalTree (M (evalTree pivK j)) (permG2 (evalTree pivP j) u)))
    (hcDens : ∀ j : G2 n,
      evalTree cDens j = if j = allOnes n then 1 else evalTree (M (evalTree pivK j)) 0)
    (V_tree : BinTree (BinTree ℤ n) n)
    (M_V Q_err eMax K_V_num : ℕ)
    (hMV : 0 < M_V) (hQerr : 0 < Q_err)
    (heMax : 2 * (2 ^ n * eMax) ≤ Q_err)
    (h_err : checkRowsErr M_V Q_err eMax cCols cDens id V_tree = true)
    (h_V : checkRowsAbs K_V_num V_tree = true)
    (W_den bDen fl_num rMax negSum absSum : ℕ)
    (hWden : 0 < W_den) (hbDen : 0 < bDen)
    (extra : List (Fin m × Equiv.Perm (Fin n) × ℤ))
    (hNeg : extraNegSum extra = negSum)
    (hAbs : extraAbsSum extra = absSum)
    (bNum : BinTree ℤ n)
    (hchk : checkHetRep Q W_den bDen fl_num rMax sM rsQ extra bNum = true)
    (h_margin :
      2 * ((K_V_num : ℝ) / (M_V : ℝ)) *
        (((rMax : ℝ) + ((fl_num : ℝ) + (absSum : ℝ)) / (W_den : ℝ)) / (Q : ℝ)) +
      (negSum : ℝ) / (W_den : ℝ) ≤
      ((fl_num : ℝ) / (W_den : ℝ)) * ((orbMin : ℝ) / (n.factorial : ℝ))) :
    HasProjMix (fun u => ((evalTree bNum u : ℤ) : ℝ) / (bDen : ℝ)) := by
  have hS_ex : ∀ k : Fin m, ∃ S : Matrix (Fin 5) (Fin 5) ℝ, S * Sᵀ = evalMat5 (A k) := fun k =>
    exists_sqrt_of_checkGramAdj (X k) (A k) (d k) (hAdj k)
  choose S hS using hS_ex
  let Y : Fin m → Matrix (G2 n) (Fin 5) ℝ := fun k => evalVec5 (X k) * S k
  have hYYT : ∀ k : Fin m, Y k * (Y k)ᵀ = evalVec5 (X k) * evalMat5 (A k) * (evalVec5 (X k))ᵀ := fun k => by
    dsimp only [Y]
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (S k), hS k, ← Matrix.mul_assoc]
  have hSym : ∀ k : Fin m, (evalMat5 (A k))ᵀ = evalMat5 (A k) := fun k =>
    (checkGramAdj_sound (X k) (A k) (d k) (hAdj k)).2.1
  have hwalsh_k : ∀ (k : Fin m) (V : Finset (Fin n)),
      gramWalshMoment (Y k * (Y k)ᵀ) V =
      ((evalTree (M k) (indVec V) : ℤ) : ℝ) / ((evalTree (M k) 0 : ℤ) : ℝ) := fun k V => by
    have hD_ne : ((evalTree (projMomentsTree (X k) (A k)) 0 : ℤ) : ℝ) ≠ 0 := by
      rw [hM k]; exact ne_of_gt (by exact_mod_cast hD_pos k)
    rw [hYYT k, projMomentsTree_walsh_eq (X k) (A k) (hSym k) V hD_ne, hM k]
  let C : Matrix (G2 n) (G2 n) ℝ := fun u j =>
    ((evalTree (evalTree cCols j) u : ℤ) : ℝ) / ((evalTree cDens j : ℤ) : ℝ)
  let V : Matrix (G2 n) (G2 n) ℝ := fun i k =>
    ((evalTree (evalTree V_tree i) k : ℤ) : ℝ) / (M_V : ℝ)
  have hDens_pos : ∀ j : G2 n, 0 < evalTree cDens j := fun j => by
    rw [hcDens j]; split_ifs
    · norm_num
    · exact hD_pos (evalTree pivK j)
  have hMV_pos : (0 : ℝ) < (M_V : ℝ) := by exact_mod_cast hMV
  have hQerr_pos : (0 : ℝ) < (Q_err : ℝ) := by exact_mod_cast hQerr
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ_pos_nat
  have hW_pos : (0 : ℝ) < (W_den : ℝ) := by exact_mod_cast hWden
  have hb_pos : (0 : ℝ) < (bDen : ℝ) := by exact_mod_cast hbDen
  have h_V_bound : ∀ i : G2 n, ∑ k : G2 n, |V i k| ≤ (K_V_num : ℝ) / (M_V : ℝ) := by
    intro i
    have hrow := checkRowsAbs_sound'' K_V_num V_tree h_V i
    have hsum : ∑ k : G2 n, |V i k| = (absSumTree (evalTree V_tree i) : ℝ) / (M_V : ℝ) := by
      rw [absSumTree_eq, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [V, abs_div, abs_of_pos hMV_pos]
    rw [hsum]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hrow) (le_of_lt hMV_pos)
  have h_err_bound : ∀ i : G2 n, ∑ j : G2 n, |(1 - V * C) i j| ≤ 1 / 2 := by
    intro i
    have hrow_chk := checkRowsErr_sound'' M_V Q_err eMax cCols cDens id V_tree h_err i
    have hrow_le : ((2 ^ n * eMax : ℕ) : ℝ) / (Q_err : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hQerr_pos (by norm_num : (0 : ℝ) < 2)]
      have hnat : ((2 * (2 ^ n * eMax) : ℕ) : ℝ) ≤ (Q_err : ℝ) := by exact_mod_cast heMax
      push_cast at hnat ⊢; linarith
    have hcell : ∀ j : G2 n,
        (1 - V * C) i j =
        (if true && decide (evalBits (bitsOfG2 i) = j) then (1 : ℝ) else 0) -
          (dotTree (evalTree V_tree i) (evalTree cCols j) : ℝ) /
            ((M_V : ℝ) * ((evalTree cDens j : ℤ) : ℝ)) := by
      intro j
      simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, evalBits_bitsOfG2,
        Bool.true_and, decide_eq_true_eq]
      congr 1
      rw [dotTree_eq, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => by simp only [V, C]; ring
    simp_rw [hcell]
    exact le_trans
      (checkRowErr_sound'' M_V Q_err eMax (evalTree V_tree i) hMV hQerr (bitsOfG2 i) true cCols cDens hDens_pos hrow_chk)
      hrow_le
  let fl : ℝ := (fl_num : ℝ) / (W_den : ℝ)
  let baseMom : Finset (Fin n) → ℝ := fun U =>
    fl * ∑ k : Fin m, (orbSize k : ℝ) *
      (((n.factorial : ℝ)⁻¹) * ∑ σ : Equiv.Perm (Fin n),
        gramWalshMoment (permFactor σ (Y k) * (permFactor σ (Y k))ᵀ) U)
  let extraMom : Finset (Fin n) → ℝ := fun U =>
    (extra.map (fun e => ((e.2.2 : ℝ) / (W_den : ℝ)) *
      gramWalshMoment (permFactor e.2.1 (Y e.1) * (permFactor e.2.1 (Y e.1))ᵀ) U)).sum
  let rBound : ℝ := ((rMax : ℝ) + ((fl_num : ℝ) + (absSum : ℝ)) / (W_den : ℝ)) / (Q : ℝ)
  have hrBound_nn : 0 ≤ rBound := by dsimp only [rBound]; positivity
  let r : G2 n → ℝ := fun u =>
    if u = allOnes n then 0
    else ((evalTree bNum u : ℤ) : ℝ) / (bDen : ℝ) - baseMom (suppOfG2 u) - extraMom (suppOfG2 u)
  have hbase_eq : ∀ U : Finset (Fin n),
      baseMom U = fl * ∑ k : Fin m, (orbSize k : ℝ) *
        (((cardSumsTree (M k)).getD U.card 0 : ℝ) /
          ((n.choose U.card : ℝ) * ((evalTree (M k) 0 : ℤ) : ℝ))) := by
    intro U
    dsimp only [baseMom]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    rw [perm_avg_walshMoment_eq]
    simp_rw [hwalsh_k k, ← Finset.sum_div, ← cardSumsTree_eq (M k) U.card]
    ring
  have hr_bound : ∀ u : G2 n, |r u| ≤ rBound := by
    intro u
    by_cases hu : u = allOnes n
    · simp only [r, hu, ↓reduceIte, abs_zero]; exact hrBound_nn
    · simp only [r, hu, ↓reduceIte]
      let U := suppOfG2 u
      have hU_ne_univ : U ≠ Finset.univ := fun h => by
        apply hu
        rw [← indVec_suppOfG2 u]
        change indVec U = allOnes n
        rw [h, indVec_univ]
      have hUcard : U.card < n := by
        have hlt : U ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr hU_ne_univ
        simpa [Fintype.card_fin] using Finset.card_lt_card hlt
      have hchk_u := checkHetRep_sound Q W_den bDen fl_num rMax sM rsQ extra bNum hchk u hu hUcard
      have h1 : |((evalTree bNum u : ℤ) : ℝ) / (bDen : ℝ) -
          (fl * ((rsQ ⟨U.card, hUcard⟩ : ℝ) / (Q : ℝ)) +
            (evalExtra sM extra u : ℝ) / ((Q : ℝ) * (W_den : ℝ)))| ≤
          (rMax : ℝ) / (Q : ℝ) := by
        have hint : |((evalTree bNum u : ℤ) : ℝ) * ((Q : ℝ) * (W_den : ℝ)) -
            (bDen : ℝ) * ((fl_num : ℝ) * (rsQ ⟨U.card, hUcard⟩ : ℝ) + (evalExtra sM extra u : ℝ))| ≤
            (rMax : ℝ) * (bDen : ℝ) * (W_den : ℝ) := by
          have hc : (((evalTree bNum u * ((Q : ℤ) * (W_den : ℤ)) -
              (bDen : ℤ) * ((fl_num : ℤ) * rsQ ⟨U.card, hUcard⟩ + evalExtra sM extra u)).natAbs : ℕ) : ℝ) ≤
              ((rMax * bDen * W_den : ℕ) : ℝ) := by exact_mod_cast hchk_u
          rw [int_natAbs_cast_real] at hc
          push_cast at hc ⊢
          exact hc
        have hden_pos : (0 : ℝ) < (bDen : ℝ) * (Q : ℝ) * (W_den : ℝ) := by positivity
        have heq : ((evalTree bNum u : ℤ) : ℝ) / (bDen : ℝ) -
            (fl * ((rsQ ⟨U.card, hUcard⟩ : ℝ) / (Q : ℝ)) +
              (evalExtra sM extra u : ℝ) / ((Q : ℝ) * (W_den : ℝ))) =
            (((evalTree bNum u : ℤ) : ℝ) * ((Q : ℝ) * (W_den : ℝ)) -
              (bDen : ℝ) * ((fl_num : ℝ) * (rsQ ⟨U.card, hUcard⟩ : ℝ) + (evalExtra sM extra u : ℝ))) /
              ((bDen : ℝ) * (Q : ℝ) * (W_den : ℝ)) := by
          dsimp only [fl]; field_simp [ne_of_gt hb_pos, ne_of_gt hQ_pos, ne_of_gt hW_pos]
        rw [heq, abs_div, abs_of_pos hden_pos, div_le_div_iff₀ hden_pos hQ_pos]
        nlinarith
      have h2 : |fl * ((rsQ ⟨U.card, hUcard⟩ : ℝ) / (Q : ℝ)) - baseMom U| ≤
          ((fl_num : ℝ) / (W_den : ℝ)) / (Q : ℝ) := by
        rw [hbase_eq U, ← mul_sub, abs_mul, abs_of_nonneg (by dsimp only [fl]; positivity)]
        have hrs := hrsQ ⟨U.card, hUcard⟩
        rw [abs_sub_comm] at hrs
        calc fl * |(rsQ ⟨U.card, hUcard⟩ : ℝ) / (Q : ℝ) - _|
            ≤ fl * (1 / (Q : ℝ)) := mul_le_mul_of_nonneg_left hrs (by dsimp only [fl]; positivity)
          _ = ((fl_num : ℝ) / (W_den : ℝ)) / (Q : ℝ) := by dsimp only [fl]; ring
      have h3 : |(evalExtra sM extra u : ℝ) / ((Q : ℝ) * (W_den : ℝ)) - extraMom U| ≤
          ((absSum : ℝ) / (W_den : ℝ)) / (Q : ℝ) := by
        rw [evalExtra_eq]
        have hlist_diff : ∀ L : List (Fin m × Equiv.Perm (Fin n) × ℤ),
            |(L.map (fun e => (e.2.2 : ℝ) * ((evalTree (sM e.1) (permG2 e.2.1 u) : ℤ) : ℝ))).sum /
              ((Q : ℝ) * (W_den : ℝ)) -
              (L.map (fun e => ((e.2.2 : ℝ) / (W_den : ℝ)) *
                gramWalshMoment (permFactor e.2.1 (Y e.1) * (permFactor e.2.1 (Y e.1))ᵀ) U)).sum| ≤
            ((extraAbsSum L : ℝ) / (W_den : ℝ)) / (Q : ℝ) := by
          intro L
          induction L with
          | nil => simp [extraAbsSum]
          | cons hd tl ih =>
            rcases hd with ⟨k, σ, v⟩
            simp only [List.map_cons, List.sum_cons, extraAbsSum, Nat.cast_add]
            have hterm : |((v : ℝ) * ((evalTree (sM k) (permG2 σ u) : ℤ) : ℝ)) / ((Q : ℝ) * (W_den : ℝ)) -
                ((v : ℝ) / (W_den : ℝ)) * gramWalshMoment (permFactor σ (Y k) * (permFactor σ (Y k))ᵀ) U| ≤
                ((v.natAbs : ℝ) / (W_den : ℝ)) / (Q : ℝ) := by
              rw [gramFactor_perm_walshMoment, hwalsh_k k, indVec_map_symm]
              have hu_eq : indVec U = u := indVec_suppOfG2 u
              rw [hu_eq]
              have hfac : ((v : ℝ) * ((evalTree (sM k) (permG2 σ u) : ℤ) : ℝ)) / ((Q : ℝ) * (W_den : ℝ)) -
                  ((v : ℝ) / (W_den : ℝ)) * (((evalTree (M k) (permG2 σ u) : ℤ) : ℝ) / ((evalTree (M k) 0 : ℤ) : ℝ)) =
                  ((v : ℝ) / (W_den : ℝ)) *
                    (((evalTree (sM k) (permG2 σ u) : ℤ) : ℝ) / (Q : ℝ) -
                      ((evalTree (M k) (permG2 σ u) : ℤ) : ℝ) / ((evalTree (M k) 0 : ℤ) : ℝ)) := by
                field_simp [ne_of_gt hQ_pos, ne_of_gt hW_pos]
              rw [hfac, abs_mul, abs_div, abs_of_pos hW_pos]
              have happrox := scaledM_approx Q hQ_pos_nat (M k) (hD_pos k) (permG2 σ u)
              rw [← hsM k, abs_sub_comm] at happrox
              have hvabs : |(v : ℝ)| = (v.natAbs : ℝ) := (int_natAbs_cast_real v).symm
              rw [hvabs]
              calc (v.natAbs : ℝ) / (W_den : ℝ) * _
                  ≤ (v.natAbs : ℝ) / (W_den : ℝ) * (1 / (Q : ℝ)) :=
                    mul_le_mul_of_nonneg_left happrox (by positivity)
                _ = ((v.natAbs : ℝ) / (W_den : ℝ)) / (Q : ℝ) := by ring
            have hsplit : ((v : ℝ) * ((evalTree (sM k) (permG2 σ u) : ℤ) : ℝ) +
                (tl.map (fun e => (e.2.2 : ℝ) * ((evalTree (sM e.1) (permG2 e.2.1 u) : ℤ) : ℝ))).sum) /
                  ((Q : ℝ) * (W_den : ℝ)) -
                (((v : ℝ) / (W_den : ℝ)) * gramWalshMoment (permFactor σ (Y k) * (permFactor σ (Y k))ᵀ) U +
                (tl.map (fun e => ((e.2.2 : ℝ) / (W_den : ℝ)) *
                  gramWalshMoment (permFactor e.2.1 (Y e.1) * (permFactor e.2.1 (Y e.1))ᵀ) U)).sum) =
                (((v : ℝ) * ((evalTree (sM k) (permG2 σ u) : ℤ) : ℝ)) / ((Q : ℝ) * (W_den : ℝ)) -
                  ((v : ℝ) / (W_den : ℝ)) * gramWalshMoment (permFactor σ (Y k) * (permFactor σ (Y k))ᵀ) U) +
                ((tl.map (fun e => (e.2.2 : ℝ) * ((evalTree (sM e.1) (permG2 e.2.1 u) : ℤ) : ℝ))).sum /
                  ((Q : ℝ) * (W_den : ℝ)) -
                  (tl.map (fun e => ((e.2.2 : ℝ) / (W_den : ℝ)) *
                    gramWalshMoment (permFactor e.2.1 (Y e.1) * (permFactor e.2.1 (Y e.1))ᵀ) U)).sum) := by ring
            rw [hsplit]
            have htri := abs_add_le
              (((v : ℝ) * ((evalTree (sM k) (permG2 σ u) : ℤ) : ℝ)) / ((Q : ℝ) * (W_den : ℝ)) -
                ((v : ℝ) / (W_den : ℝ)) * gramWalshMoment (permFactor σ (Y k) * (permFactor σ (Y k))ᵀ) U)
              ((tl.map (fun e => (e.2.2 : ℝ) * ((evalTree (sM e.1) (permG2 e.2.1 u) : ℤ) : ℝ))).sum /
                ((Q : ℝ) * (W_den : ℝ)) -
                (tl.map (fun e => ((e.2.2 : ℝ) / (W_den : ℝ)) *
                  gramWalshMoment (permFactor e.2.1 (Y e.1) * (permFactor e.2.1 (Y e.1))ᵀ) U)).sum)
            have hrhs : ((v.natAbs : ℝ) / (W_den : ℝ)) / (Q : ℝ) +
                ((extraAbsSum tl : ℝ) / (W_den : ℝ)) / (Q : ℝ) =
                (((v.natAbs : ℝ) + (extraAbsSum tl : ℝ)) / (W_den : ℝ)) / (Q : ℝ) := by ring
            linarith
        simpa [extraMom, hAbs] using hlist_diff extra
      have hdecomp : ((evalTree bNum u : ℤ) : ℝ) / (bDen : ℝ) - baseMom U - extraMom U =
          (((evalTree bNum u : ℤ) : ℝ) / (bDen : ℝ) -
            (fl * ((rsQ ⟨U.card, hUcard⟩ : ℝ) / (Q : ℝ)) +
              (evalExtra sM extra u : ℝ) / ((Q : ℝ) * (W_den : ℝ)))) +
          (fl * ((rsQ ⟨U.card, hUcard⟩ : ℝ) / (Q : ℝ)) - baseMom U) +
          ((evalExtra sM extra u : ℝ) / ((Q : ℝ) * (W_den : ℝ)) - extraMom U) := by ring
      rw [hdecomp]
      have htri1 := abs_add_le
        ((((evalTree bNum u : ℤ) : ℝ) / (bDen : ℝ) -
            (fl * ((rsQ ⟨U.card, hUcard⟩ : ℝ) / (Q : ℝ)) +
              (evalExtra sM extra u : ℝ) / ((Q : ℝ) * (W_den : ℝ)))) +
          (fl * ((rsQ ⟨U.card, hUcard⟩ : ℝ) / (Q : ℝ)) - baseMom U))
        ((evalExtra sM extra u : ℝ) / ((Q : ℝ) * (W_den : ℝ)) - extraMom U)
      have htri2 := abs_add_le
        (((evalTree bNum u : ℤ) : ℝ) / (bDen : ℝ) -
            (fl * ((rsQ ⟨U.card, hUcard⟩ : ℝ) / (Q : ℝ)) +
              (evalExtra sM extra u : ℝ) / ((Q : ℝ) * (W_den : ℝ))))
        (fl * ((rsQ ⟨U.card, hUcard⟩ : ℝ) / (Q : ℝ)) - baseMom U)
      have hsum_r : (rMax : ℝ) / (Q : ℝ) + ((fl_num : ℝ) / (W_den : ℝ)) / (Q : ℝ) +
          ((absSum : ℝ) / (W_den : ℝ)) / (Q : ℝ) = rBound := by
        dsimp only [rBound]; ring
      linarith
  obtain ⟨δ, hCδ, hδ_bound⟩ := neumann_inv_perturbation C V
    ((K_V_num : ℝ) / (M_V : ℝ)) rBound
    (div_nonneg (Nat.cast_nonneg _) (le_of_lt hMV_pos)) hrBound_nn
    h_err_bound h_V_bound r hr_bound
  have hδ_allOnes : δ (allOnes n) = 0 := by
    have hrow := congr_fun hCδ (allOnes n)
    simp only [Matrix.mulVec, dotProduct, r, ↓reduceIte] at hrow
    have hsum : ∑ j : G2 n, C (allOnes n) j * δ j = δ (allOnes n) := by
      rw [Finset.sum_eq_single (allOnes n)]
      · simp [C, hcCols, hcDens]
      · intro j _ hj; simp [C, hcCols, hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    linarith
  let eIdx : Fin (Fintype.card (Fin m × Equiv.Perm (Fin n))) ≃ Fin m × Equiv.Perm (Fin n) :=
    (Fintype.equivFin (Fin m × Equiv.Perm (Fin n))).symm
  let wPair : Fin m × Equiv.Perm (Fin n) → ℝ := fun p =>
    fl * ((orbSize p.1 : ℝ) / (n.factorial : ℝ)) +
      (extra.map (fun e => if (e.1, e.2.1) = p then (e.2.2 : ℝ) else 0)).sum / (W_den : ℝ) +
      ∑ j : G2 n, if j ≠ allOnes n ∧ (evalTree pivK j, evalTree pivP j) = p then δ j else 0
  let XPair : Fin m × Equiv.Perm (Fin n) → Matrix (G2 n) (Fin 5) ℝ := fun p =>
    permFactor p.2 (Y p.1)
  have hwPair_nonneg : ∀ p : Fin m × Equiv.Perm (Fin n), 0 ≤ wPair p := by
    intro p
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have hbase_ge : fl * ((orbMin : ℝ) / (n.factorial : ℝ)) ≤
        fl * ((orbSize p.1 : ℝ) / (n.factorial : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by dsimp only [fl]; positivity)
      exact div_le_div_of_nonneg_right (by exact_mod_cast horbMin p.1) (le_of_lt hfac_pos)
    have hextra_ge : -((negSum : ℝ) / (W_den : ℝ)) ≤
        (extra.map (fun e => if (e.1, e.2.1) = p then (e.2.2 : ℝ) else 0)).sum / (W_den : ℝ) := by
      rw [← neg_div]
      apply div_le_div_of_nonneg_right _ (le_of_lt hW_pos)
      rw [← hNeg]
      exact list_neg_bound extra p
    by_cases hex : ∃ j : G2 n, j ≠ allOnes n ∧ (evalTree pivK j, evalTree pivP j) = p
    · rcases hex with ⟨j₀, hj₀_ne, hj₀⟩
      have hsum : (∑ j : G2 n, if j ≠ allOnes n ∧ (evalTree pivK j, evalTree pivP j) = p then δ j else 0) =
          δ j₀ := by
        rw [Finset.sum_eq_single j₀]
        · simp [hj₀_ne, hj₀]
        · intro j _ hne
          have hnot : ¬ (j ≠ allOnes n ∧ (evalTree pivK j, evalTree pivP j) = p) := fun h =>
            hne (h_piv_inj j j₀ h.1 hj₀_ne (h.2.trans hj₀.symm))
          simp [hnot]
        · intro h; exact absurd (Finset.mem_univ j₀) h
      dsimp only [wPair]
      rw [hsum]
      have hlo := (abs_le.mp (hδ_bound j₀)).1
      linarith
    · have hsum : (∑ j : G2 n, if j ≠ allOnes n ∧ (evalTree pivK j, evalTree pivP j) = p then δ j else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => by
          have hnot : ¬ (j ≠ allOnes n ∧ (evalTree pivK j, evalTree pivP j) = p) := fun h => hex ⟨j, h⟩
          simp [hnot]
      dsimp only [wPair]
      rw [hsum, add_zero]
      have hK_nn : 0 ≤ 2 * ((K_V_num : ℝ) / (M_V : ℝ)) * rBound :=
        mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (Nat.cast_nonneg _) (le_of_lt hMV_pos))) hrBound_nn
      linarith
  have hDPair_pos : ∀ p : Fin m × Equiv.Perm (Fin n),
      0 < ∑ a : G2 n, ∑ b : G2 n, (XPair p * (XPair p)ᵀ) a b ^ 2 := by
    intro p
    dsimp only [XPair]
    rw [permFactor_frob_sq, hYYT p.1]
    have hD2 : (0 : ℝ) < ((evalTree (projMomentsTree (X p.1) (A p.1)) 0 : ℤ) : ℝ) := by
      rw [hM p.1]; exact_mod_cast hD_pos p.1
    rw [projMomentsTree_D_eq (X p.1) (A p.1) (hSym p.1)] at hD2
    exact pos_of_mul_pos_right hD2 (le_of_lt (pow_pos (by norm_num) n))
  have hMom0Pair : ∀ p : Fin m × Equiv.Perm (Fin n),
      gramWalshMoment (XPair p * (XPair p)ᵀ) ∅ = 1 := by
    intro p
    dsimp only [XPair]
    rw [gramFactor_perm_walshMoment, Finset.map_empty, hwalsh_k p.1, indVec_empty]
    exact div_self (ne_of_gt (by exact_mod_cast hD_pos p.1))
  have hBellPair : ∀ p : Fin m × Equiv.Perm (Fin n),
      ∑ V : Finset (Fin n), gramWalshMoment (XPair p * (XPair p)ᵀ) V = 5 := by
    intro p
    dsimp only [XPair]
    rw [permFactor_bell_sum]
    have hM_ne : ((evalTree (M p.1) 0 : ℤ) : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hD_pos p.1)
    simp_rw [hwalsh_k p.1, ← Finset.sum_div]
    let eInd : Finset (Fin n) ≃ G2 n :=
      { toFun := indVec, invFun := suppOfG2, left_inv := suppOfG2_indVec, right_inv := indVec_suppOfG2 }
    have hsum_e : ∑ V : Finset (Fin n), ((evalTree (M p.1) (indVec V) : ℤ) : ℝ) =
        ∑ u : G2 n, ((evalTree (M p.1) u : ℤ) : ℝ) :=
      Fintype.sum_equiv eInd (fun V => ((evalTree (M p.1) (indVec V) : ℤ) : ℝ))
        (fun u => ((evalTree (M p.1) u : ℤ) : ℝ)) (fun _ => rfl)
    rw [hsum_e, ← sumTree_eq (M p.1)]
    have h5 : (sumTree (M p.1) : ℝ) = 5 * ((evalTree (M p.1) 0 : ℤ) : ℝ) := by
      exact_mod_cast hBellSum p.1
    rw [h5, mul_div_cancel_right₀ _ hM_ne]
  refine ⟨Fintype.card (Fin m × Equiv.Perm (Fin n)), fun idx => wPair (eIdx idx),
    fun idx => XPair (eIdx idx), fun idx => hwPair_nonneg (eIdx idx),
    fun idx => hDPair_pos (eIdx idx), fun idx => hMom0Pair (eIdx idx),
    fun idx => hBellPair (eIdx idx), ?_⟩
  intro U hU_ne
  rw [Fintype.sum_equiv eIdx _ (fun p => wPair p * gramWalshMoment (XPair p * (XPair p)ᵀ) U) (fun _ => rfl)]
  have hind_ne : indVec U ≠ allOnes n := fun h => by
    apply hU_ne
    rw [← suppOfG2_indVec U, h, suppOfG2_allOnes]
  have hsplit : ∑ p : Fin m × Equiv.Perm (Fin n),
      wPair p * gramWalshMoment (XPair p * (XPair p)ᵀ) U =
    (∑ p : Fin m × Equiv.Perm (Fin n),
      (fl * ((orbSize p.1 : ℝ) / (n.factorial : ℝ))) * gramWalshMoment (XPair p * (XPair p)ᵀ) U) +
    (∑ p : Fin m × Equiv.Perm (Fin n),
      ((extra.map (fun e => if (e.1, e.2.1) = p then (e.2.2 : ℝ) else 0)).sum / (W_den : ℝ)) *
        gramWalshMoment (XPair p * (XPair p)ᵀ) U) +
    (∑ p : Fin m × Equiv.Perm (Fin n),
      (∑ j : G2 n, if j ≠ allOnes n ∧ (evalTree pivK j, evalTree pivP j) = p then δ j else 0) *
        gramWalshMoment (XPair p * (XPair p)ᵀ) U) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => by dsimp only [wPair]; ring
  rw [hsplit]
  have hpart1 : (∑ p : Fin m × Equiv.Perm (Fin n),
      (fl * ((orbSize p.1 : ℝ) / (n.factorial : ℝ))) * gramWalshMoment (XPair p * (XPair p)ᵀ) U) =
      baseMom U := by
    rw [Fintype.sum_prod_type]
    dsimp only [baseMom, XPair]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum]; ring
  have hpart2 : (∑ p : Fin m × Equiv.Perm (Fin n),
      ((extra.map (fun e => if (e.1, e.2.1) = p then (e.2.2 : ℝ) else 0)).sum / (W_den : ℝ)) *
        gramWalshMoment (XPair p * (XPair p)ᵀ) U) =
      extraMom U := by
    have hgen : ∀ L : List (Fin m × Equiv.Perm (Fin n) × ℤ),
        (∑ p : Fin m × Equiv.Perm (Fin n),
          ((L.map (fun e => if (e.1, e.2.1) = p then (e.2.2 : ℝ) else 0)).sum / (W_den : ℝ)) *
            gramWalshMoment (XPair p * (XPair p)ᵀ) U) =
        (L.map (fun e => ((e.2.2 : ℝ) / (W_den : ℝ)) *
          gramWalshMoment (permFactor e.2.1 (Y e.1) * (permFactor e.2.1 (Y e.1))ᵀ) U)).sum := by
      intro L
      induction L with
      | nil => simp
      | cons hd tl ih =>
        rcases hd with ⟨k, σ, v⟩
        simp only [List.map_cons, List.sum_cons, add_div, add_mul, Finset.sum_add_distrib, ih]
        congr 1
        have hsingle : ∀ p : Fin m × Equiv.Perm (Fin n),
            ((if (k, σ) = p then (v : ℝ) else 0) / (W_den : ℝ)) *
              gramWalshMoment (XPair p * (XPair p)ᵀ) U =
            if (k, σ) = p then ((v : ℝ) / (W_den : ℝ)) *
              gramWalshMoment (XPair (k, σ) * (XPair (k, σ))ᵀ) U else 0 := fun p => by
          split_ifs with h
          · rw [h]
          · simp
        rw [Finset.sum_congr rfl (fun p _ => hsingle p), Finset.sum_ite_eq]
        simp [XPair]
    exact hgen extra
  have hpart3 : (∑ p : Fin m × Equiv.Perm (Fin n),
      (∑ j : G2 n, if j ≠ allOnes n ∧ (evalTree pivK j, evalTree pivP j) = p then δ j else 0) *
        gramWalshMoment (XPair p * (XPair p)ᵀ) U) =
      (C.mulVec δ) (indVec U) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = allOnes n
    · subst hj
      have hzero : ∀ p : Fin m × Equiv.Perm (Fin n),
          (if allOnes n ≠ allOnes n ∧ (evalTree pivK (allOnes n), evalTree pivP (allOnes n)) = p
            then δ (allOnes n) else 0) * gramWalshMoment (XPair p * (XPair p)ᵀ) U = 0 := fun p => by simp
      simp_rw [hzero, Finset.sum_const_zero, hδ_allOnes, mul_zero]
    · have hite : ∀ p : Fin m × Equiv.Perm (Fin n),
          (if j ≠ allOnes n ∧ (evalTree pivK j, evalTree pivP j) = p then δ j else 0) *
            gramWalshMoment (XPair p * (XPair p)ᵀ) U =
          if (evalTree pivK j, evalTree pivP j) = p then
            δ j * gramWalshMoment (XPair (evalTree pivK j, evalTree pivP j) *
              (XPair (evalTree pivK j, evalTree pivP j))ᵀ) U
          else 0 := fun p => by
        simp only [hj, ne_eq, not_false_eq_true, true_and]
        split_ifs with h
        · rw [h]
        · simp
      rw [Finset.sum_congr rfl (fun p _ => hite p), Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ↓reduceIte]
      have hCentry : C (indVec U) j =
          gramWalshMoment (XPair (evalTree pivK j, evalTree pivP j) *
            (XPair (evalTree pivK j, evalTree pivP j))ᵀ) U := by
        dsimp only [XPair, C]
        rw [gramFactor_perm_walshMoment, hwalsh_k, indVec_map_symm, hcCols, hcDens]
        simp [hj, hind_ne]
      rw [hCentry, mul_comm]
  rw [hpart1, hpart2, hpart3, hCδ]
  dsimp only [r]
  simp only [hind_ne, ↓reduceIte, suppOfG2_indVec]
  ring

/-! ### Part 4: Degree-2 Tensor Bernstein Reduction & Exact Integer Target Trees -/

/-- Degree-2 univariate Bernstein basis polynomials on `[0, 1]`. -/
def B2 (j : Fin 3) (t : ℝ) : ℝ :=
  match j with
  | ⟨0, _⟩ => (1 - t) ^ 2
  | ⟨1, _⟩ => 2 * t * (1 - t)
  | ⟨2, _⟩ => t ^ 2

lemma B2_nonneg (j : Fin 3) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 0 ≤ B2 j t := by
  fin_cases j <;> simp only [B2] <;> nlinarith

/-- Univariate degree-2 Bernstein coefficients for `x^u * (1 + x)^h` on `x(t) = a + (b - a) * t`. -/
noncomputable def uniCoeff (lo hi : ℝ) (u h : Bool) (j : Fin 3) : ℝ :=
  let a := 2 * lo - 1
  let b := 2 * hi - 1
  match u, h, j with
  | false, false, _ => 1
  | false, true, ⟨0, _⟩ => 1 + a
  | false, true, ⟨1, _⟩ => 1 + (a + b) / 2
  | false, true, ⟨2, _⟩ => 1 + b
  | true, false, ⟨0, _⟩ => a
  | true, false, ⟨1, _⟩ => (a + b) / 2
  | true, false, ⟨2, _⟩ => b
  | true, true, ⟨0, _⟩ => a * (1 + a)
  | true, true, ⟨1, _⟩ => (a * (1 + b) + b * (1 + a)) / 2
  | true, true, ⟨2, _⟩ => b * (1 + b)

/-- Exact integer `2 * den^2`-scaled univariate degree-2 Bernstein coefficients for
`lo = loN / den`, `hi = hiN / den`. -/
def uniCoeffInt (loN hiN den : ℤ) (u h : Bool) (j : Fin 3) : ℤ :=
  let A := 2 * loN - den
  let B := 2 * hiN - den
  match u, h, j with
  | false, false, _ => 2 * den * den
  | false, true, ⟨0, _⟩ => 2 * den * (den + A)
  | false, true, ⟨1, _⟩ => den * (2 * den + A + B)
  | false, true, ⟨2, _⟩ => 2 * den * (den + B)
  | true, false, ⟨0, _⟩ => 2 * den * A
  | true, false, ⟨1, _⟩ => den * (A + B)
  | true, false, ⟨2, _⟩ => 2 * den * B
  | true, true, ⟨0, _⟩ => 2 * A * (den + A)
  | true, true, ⟨1, _⟩ => A * (den + B) + B * (den + A)
  | true, true, ⟨2, _⟩ => 2 * B * (den + B)

lemma uniCoeffInt_eq (loN hiN den : ℤ) (hden : (den : ℝ) ≠ 0) (u h : Bool) (j : Fin 3) :
    (uniCoeffInt loN hiN den u h j : ℝ) =
      2 * (den : ℝ) ^ 2 * uniCoeff ((loN : ℝ) / (den : ℝ)) ((hiN : ℝ) / (den : ℝ)) u h j := by
  cases u <;> cases h <;> fin_cases j <;>
    (simp only [uniCoeffInt, uniCoeff]; push_cast; field_simp [hden])
  ring

lemma uniCoeff_01_pos {lo hi : ℝ} (hlo : (1 / 4 : ℝ) < lo) (hlt : lo < hi) (j : Fin 3) :
    0 < uniCoeff lo hi false true j := by
  fin_cases j <;> simp only [uniCoeff] <;> linarith

lemma bernstein_uni_id (lo hi t : ℝ) (u h : Bool) :
    ∑ j : Fin 3, B2 j t * uniCoeff lo hi u h j =
      (let x := (2 * lo - 1) + (2 * hi - 2 * lo) * t
       (if u then x else 1) * (if h then (1 + x) else 1)) := by
  rw [Fin.sum_univ_three]
  cases u <;> cases h <;> simp only [B2, uniCoeff, ↓reduceIte, Bool.false_eq_true] <;> ring

/-- Tensor-Bernstein rational Walsh target vector for label `js : Fin d → Fin 3`
(site `0` is the distinguished copy; sites `1..d` correspond to `js 0 .. js (d-1)`). -/
noncomputable def bTarget {d : ℕ} (lo hi : ℝ) (js : Fin d → Fin 3) (u : G2 (d + 1)) : ℝ :=
  let D := ∏ i : Fin d, uniCoeff lo hi false true (js i)
  let a := ∏ i : Fin d, uniCoeff lo hi (decide (u i.succ ≠ 0)) true (js i)
  let b := ∏ i : Fin d, uniCoeff lo hi (decide (u i.succ ≠ 0)) false (js i)
  (if u 0 = 0 then a else 5 * b - a) / D

/-- Pure structural product over `Fin d` (reduces by `rfl` without `Finset`/`Quot`). -/
def prodFin : {d : ℕ} → (Fin d → ℤ) → ℤ
  | 0, _ => 1
  | _ + 1, f => f 0 * prodFin (fun i => f i.succ)

lemma prodFin_eq_prod : {d : ℕ} → (f : Fin d → ℤ) → prodFin f = ∏ i : Fin d, f i
  | 0, _ => by simp [prodFin]
  | d + 1, f => by
    simp only [prodFin, Fin.prod_univ_succ, prodFin_eq_prod (fun i => f i.succ)]

/-- Exact integer numerator tree of `bTarget (loN / den) (hiN / den) js`. -/
def bTargetTree {d : ℕ} (loN hiN den : ℤ) (js : Fin d → Fin 3) : BinTree ℤ (d + 1) :=
  buildTree (d + 1) fun u =>
    let a := prodFin fun i : Fin d => uniCoeffInt loN hiN den (decide (u i.succ ≠ 0)) true (js i)
    let b := prodFin fun i : Fin d => uniCoeffInt loN hiN den (decide (u i.succ ≠ 0)) false (js i)
    if u 0 = 0 then a else 5 * b - a

/-- Exact positive integer denominator of `bTarget (loN / den) (hiN / den) js`. -/
def bTargetDen {d : ℕ} (loN hiN den : ℤ) (js : Fin d → Fin 3) : ℕ :=
  (prodFin fun i : Fin d => uniCoeffInt loN hiN den false true (js i)).toNat

lemma bTargetDen_pos {d : ℕ} (loN hiN den : ℤ) (hden : 0 < den)
    (hlo : (1 / 4 : ℝ) < (loN : ℝ) / (den : ℝ)) (hlt : (loN : ℝ) / (den : ℝ) < (hiN : ℝ) / (den : ℝ))
    (js : Fin d → Fin 3) :
    0 < bTargetDen loN hiN den js := by
  have hdenR : (den : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hden)
  have hposR : (0 : ℝ) < ((∏ i : Fin d, uniCoeffInt loN hiN den false true (js i) : ℤ) : ℝ) := by
    rw [Int.cast_prod]
    refine Finset.prod_pos fun i _ => ?_
    rw [uniCoeffInt_eq loN hiN den hdenR]
    exact mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hdenR)) (uniCoeff_01_pos hlo hlt (js i))
  have hposZ : (0 : ℤ) < ∏ i : Fin d, uniCoeffInt loN hiN den false true (js i) := by
    exact_mod_cast hposR
  unfold bTargetDen
  rw [prodFin_eq_prod]
  omega

lemma bTarget_eq_bTargetTree {d : ℕ} (loN hiN den : ℤ) (hden : 0 < den)
    (hlo : (1 / 4 : ℝ) < (loN : ℝ) / (den : ℝ)) (hlt : (loN : ℝ) / (den : ℝ) < (hiN : ℝ) / (den : ℝ))
    (js : Fin d → Fin 3) (u : G2 (d + 1)) :
    bTarget ((loN : ℝ) / (den : ℝ)) ((hiN : ℝ) / (den : ℝ)) js u =
      ((evalTree (bTargetTree loN hiN den js) u : ℤ) : ℝ) / (bTargetDen loN hiN den js : ℝ) := by
  have hdenR : (den : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hden)
  have hc_pos : (0 : ℝ) < (2 * (den : ℝ) ^ 2) ^ d :=
    pow_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hdenR)) d
  have hc_ne : (2 * (den : ℝ) ^ 2) ^ d ≠ 0 := ne_of_gt hc_pos
  have hprod_scale : ∀ (f : Fin d → Bool) (h : Bool),
      ((∏ i : Fin d, uniCoeffInt loN hiN den (f i) h (js i) : ℤ) : ℝ) =
      (2 * (den : ℝ) ^ 2) ^ d *
        ∏ i : Fin d, uniCoeff ((loN : ℝ) / (den : ℝ)) ((hiN : ℝ) / (den : ℝ)) (f i) h (js i) := by
    intro f h
    rw [Int.cast_prod]
    simp_rw [uniCoeffInt_eq loN hiN den hdenR]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hDposZ : (0 : ℤ) < ∏ i : Fin d, uniCoeffInt loN hiN den false true (js i) := by
    have hposR : (0 : ℝ) < ((∏ i : Fin d, uniCoeffInt loN hiN den false true (js i) : ℤ) : ℝ) := by
      rw [hprod_scale]
      exact mul_pos hc_pos (Finset.prod_pos fun i _ => uniCoeff_01_pos hlo hlt (js i))
    exact_mod_cast hposR
  have hDenCast : (bTargetDen loN hiN den js : ℝ) =
      ((∏ i : Fin d, uniCoeffInt loN hiN den false true (js i) : ℤ) : ℝ) := by
    unfold bTargetDen
    rw [prodFin_eq_prod]
    have : ((∏ i : Fin d, uniCoeffInt loN hiN den false true (js i)).toNat : ℤ) =
        ∏ i : Fin d, uniCoeffInt loN hiN den false true (js i) := Int.toNat_of_nonneg (le_of_lt hDposZ)
    exact_mod_cast this
  rw [bTargetTree, evalTree_buildTree, hDenCast]
  simp only [prodFin_eq_prod]
  unfold bTarget
  rw [hprod_scale (fun _ => false) true]
  by_cases hu0 : u 0 = 0
  · simp only [hu0, ↓reduceIte]
    rw [hprod_scale (fun i => decide (u i.succ ≠ 0)) true]
    rw [mul_div_mul_left _ _ hc_ne]
  · simp only [hu0, ↓reduceIte, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
    rw [hprod_scale (fun i => decide (u i.succ ≠ 0)) false,
      hprod_scale (fun i => decide (u i.succ ≠ 0)) true]
    have hnum : 5 * ((2 * (den : ℝ) ^ 2) ^ d *
          ∏ i : Fin d, uniCoeff ((loN : ℝ) / (den : ℝ)) ((hiN : ℝ) / (den : ℝ)) (decide (u i.succ ≠ 0)) false (js i)) -
        (2 * (den : ℝ) ^ 2) ^ d *
          ∏ i : Fin d, uniCoeff ((loN : ℝ) / (den : ℝ)) ((hiN : ℝ) / (den : ℝ)) (decide (u i.succ ≠ 0)) true (js i) =
        (2 * (den : ℝ) ^ 2) ^ d *
          (5 * ∏ i : Fin d, uniCoeff ((loN : ℝ) / (den : ℝ)) ((hiN : ℝ) / (den : ℝ)) (decide (u i.succ ≠ 0)) false (js i) -
           ∏ i : Fin d, uniCoeff ((loN : ℝ) / (den : ℝ)) ((hiN : ℝ) / (den : ℝ)) (decide (u i.succ ≠ 0)) true (js i)) := by ring
    rw [hnum, mul_div_mul_left _ _ hc_ne]

/-- Lift a permutation `τ : Equiv.Perm (Fin d)` to `Equiv.Perm (Fin (d + 1))` fixing site `0`. -/
def liftPerm0 {d : ℕ} (τ : Equiv.Perm (Fin d)) : Equiv.Perm (Fin (d + 1)) where
  toFun := Fin.cases 0 (fun i => (τ i).succ)
  invFun := Fin.cases 0 (fun i => (τ.symm i).succ)
  left_inv := fun i => by refine Fin.cases ?_ ?_ i <;> simp
  right_inv := fun i => by refine Fin.cases ?_ ?_ i <;> simp

lemma bTarget_perm {d : ℕ} (lo hi : ℝ) (js : Fin d → Fin 3)
    (τ : Equiv.Perm (Fin d)) (u : G2 (d + 1)) :
    bTarget lo hi js u = bTarget lo hi (js ∘ τ) (permG2 (liftPerm0 τ) u) := by
  unfold bTarget
  have h0 : permG2 (liftPerm0 τ) u 0 = u 0 := by simp [permG2, liftPerm0]
  have hsucc : ∀ i : Fin d, permG2 (liftPerm0 τ) u i.succ = u (τ i).succ := fun i => by
    simp [permG2, liftPerm0]
  simp_rw [h0, hsucc]
  have hD : ∏ i : Fin d, uniCoeff lo hi false true (js (τ i)) =
      ∏ i : Fin d, uniCoeff lo hi false true (js i) :=
    Fintype.prod_equiv τ _ _ (fun _ => rfl)
  have ha : ∏ i : Fin d, uniCoeff lo hi (decide (u (τ i).succ ≠ 0)) true (js (τ i)) =
      ∏ i : Fin d, uniCoeff lo hi (decide (u i.succ ≠ 0)) true (js i) :=
    Fintype.prod_equiv τ _ _ (fun _ => rfl)
  have hb : ∏ i : Fin d, uniCoeff lo hi (decide (u (τ i).succ ≠ 0)) false (js (τ i)) =
      ∏ i : Fin d, uniCoeff lo hi (decide (u i.succ ≠ 0)) false (js i) :=
    Fintype.prod_equiv τ _ _ (fun _ => rfl)
  simp only [Function.comp_apply, hD, ha, hb]

/-- Tensor-Bernstein reduction: if every `Monotone` representative `js : Fin d → Fin 3`
satisfies `HasProjMix (bTarget lo hi js)`, then EVERY point on the `d`-dimensional product
surface `F 0 = 5 / (2 * ∏ i : Fin d, (2 * F i.succ))` over `F i.succ ∈ [lo, hi]`
has `IsSchmidtNumberLe 5`. -/
theorem bernstein_full_box_surface_isSchmidtNumberLe_five {d : ℕ}
    (lo hi : ℝ) (hlo : (1 / 4 : ℝ) < lo) (hlt : lo < hi)
    (hSorted : ∀ js : Fin d → Fin 3, Monotone js → HasProjMix (bTarget lo hi js))
    (F : Fin (d + 1) → ℝ)
    (hBox : ∀ i : Fin d, lo ≤ F i.succ ∧ F i.succ ≤ hi)
    (hSurf : ∏ i : Fin (d + 1), (2 * F i) = 5) :
    IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin (d + 1) => 2) F) := by
  have hAll : ∀ js : Fin d → Fin 3, HasProjMix (bTarget lo hi js) := by
    intro js
    let τ : Equiv.Perm (Fin d) := Tuple.sort js
    have hmono : Monotone (js ∘ τ) := Tuple.monotone_sort js
    have hmix := hasProjMix_perm (liftPerm0 τ) (hSorted (js ∘ τ) hmono)
    have heq : (fun u => bTarget lo hi (js ∘ τ) (permG2 (liftPerm0 τ) u)) = bTarget lo hi js :=
      funext fun u => (bTarget_perm lo hi js τ u).symm
    rwa [heq] at hmix
  let t : Fin d → ℝ := fun i => (F i.succ - lo) / (hi - lo)
  have ht : ∀ i : Fin d, 0 ≤ t i ∧ t i ≤ 1 := fun i => by
    have hsub : 0 < hi - lo := by linarith
    exact ⟨div_nonneg (by linarith [(hBox i).1]) (le_of_lt hsub),
      (div_le_one hsub).mpr (by linarith [(hBox i).2])⟩
  have hx_eq : ∀ i : Fin d, (2 * lo - 1) + (2 * hi - 2 * lo) * t i = 2 * F i.succ - 1 := fun i => by
    dsimp only [t]
    have hne : hi - lo ≠ 0 := by linarith
    field_simp [hne]; ring
  let H : ℝ := ∏ i : Fin d, (2 * F i.succ)
  have hH_pos : 0 < H := Finset.prod_pos fun i _ => by linarith [(hBox i).1]
  have hF0_eq : 2 * F 0 - 1 = 5 / H - 1 := by
    have hsplit : ∏ i : Fin (d + 1), (2 * F i) = (2 * F 0) * H := by
      rw [Fin.prod_univ_succ]
    have h1 : (2 * F 0) * H = 5 := by linarith
    have h2 : 2 * F 0 = 5 / H := eq_div_of_mul_eq (ne_of_gt hH_pos) h1
    linarith
  let c : (Fin d → Fin 3) → ℝ := fun js =>
    ((∏ i : Fin d, B2 (js i) (t i)) * (∏ i : Fin d, uniCoeff lo hi false true (js i))) / H
  have hc_nn : ∀ js : Fin d → Fin 3, 0 ≤ c js := fun js => by
    apply div_nonneg _ (le_of_lt hH_pos)
    exact mul_nonneg (Finset.prod_nonneg fun i _ => B2_nonneg (js i) (ht i).1 (ht i).2)
      (Finset.prod_nonneg fun i _ => le_of_lt (uniCoeff_01_pos hlo hlt (js i)))
  have hmix_sum := hasProjMix_finset_sum c (bTarget lo hi) hc_nn hAll
  have hEq : (fun u : G2 (d + 1) => ∑ js : Fin d → Fin 3, c js * bTarget lo hi js u) =
      (fun u : G2 (d + 1) => ∏ i ∈ suppOfG2 u, (2 * F i - 1)) := by
    ext u
    have hD_ne : ∀ js : Fin d → Fin 3, (∏ i : Fin d, uniCoeff lo hi false true (js i)) ≠ 0 :=
      fun js => ne_of_gt (Finset.prod_pos fun i _ => uniCoeff_01_pos hlo hlt (js i))
    have hterm : ∀ js : Fin d → Fin 3,
        c js * bTarget lo hi js u =
          ((∏ i : Fin d, B2 (js i) (t i)) *
            (if u 0 = 0 then
              ∏ i : Fin d, uniCoeff lo hi (decide (u i.succ ≠ 0)) true (js i)
            else
              5 * (∏ i : Fin d, uniCoeff lo hi (decide (u i.succ ≠ 0)) false (js i)) -
                ∏ i : Fin d, uniCoeff lo hi (decide (u i.succ ≠ 0)) true (js i))) / H := fun js => by
      dsimp only [c, bTarget]
      have hd := hD_ne js
      have hh := ne_of_gt hH_pos
      field_simp [hd, hh]
    simp_rw [hterm, ← Finset.sum_div]
    have hprod_id : ∀ h : Bool,
        ∑ js : Fin d → Fin 3,
          (∏ i : Fin d, B2 (js i) (t i)) *
          (∏ i : Fin d, uniCoeff lo hi (decide (u i.succ ≠ 0)) h (js i)) =
        ∏ i : Fin d,
          ((if u i.succ ≠ 0 then 2 * F i.succ - 1 else 1) * (if h then 2 * F i.succ else 1)) := by
      intro h
      have hmerge : ∀ js : Fin d → Fin 3,
          (∏ i : Fin d, B2 (js i) (t i)) *
          (∏ i : Fin d, uniCoeff lo hi (decide (u i.succ ≠ 0)) h (js i)) =
          ∏ i : Fin d, (B2 (js i) (t i) * uniCoeff lo hi (decide (u i.succ ≠ 0)) h (js i)) :=
        fun js => (Finset.prod_mul_distrib).symm
      simp_rw [hmerge]
      rw [← Fintype.prod_sum (fun i j => B2 j (t i) * uniCoeff lo hi (decide (u i.succ ≠ 0)) h j)]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [bernstein_uni_id lo hi (t i) (decide (u i.succ ≠ 0)) h]
      dsimp only
      rw [hx_eq i]
      have h1x : 1 + (2 * F i.succ - 1) = 2 * F i.succ := by ring
      rw [h1x]
      by_cases hi : u i.succ ≠ 0 <;> simp [hi]
    have htail_prod : (∏ i : Fin d, (if u i.succ ≠ 0 then 2 * F i.succ - 1 else 1)) =
        ∏ i ∈ (suppOfG2 u).erase 0, (2 * F i - 1) := by
      have hsub : (suppOfG2 u).erase 0 =
          (Finset.univ.filter fun i : Fin d => u i.succ ≠ 0).map (Fin.succEmb d) := by
        ext i
        refine Fin.cases ?_ ?_ i
        · simp
        · intro j; simp [suppOfG2]
      rw [hsub, Finset.prod_map, ← Finset.prod_filter]
      rfl
    have hA_eq : ∏ i : Fin d, ((if u i.succ ≠ 0 then 2 * F i.succ - 1 else 1) * (2 * F i.succ)) =
        (∏ i ∈ (suppOfG2 u).erase 0, (2 * F i - 1)) * H := by
      rw [Finset.prod_mul_distrib, htail_prod]
    by_cases hu0 : u 0 = 0
    · simp only [hu0, ↓reduceIte]
      rw [hprod_id true]
      simp only [↓reduceIte, hA_eq, mul_div_cancel_right₀ _ (ne_of_gt hH_pos)]
      have h0not : (0 : Fin (d + 1)) ∉ suppOfG2 u := by simp [suppOfG2, hu0]
      rw [Finset.erase_eq_of_notMem h0not]
    · simp only [hu0, ↓reduceIte]
      have hsplit_sum : ∑ js : Fin d → Fin 3,
          (∏ i : Fin d, B2 (js i) (t i)) *
            (5 * (∏ i : Fin d, uniCoeff lo hi (decide (u i.succ ≠ 0)) false (js i)) -
              ∏ i : Fin d, uniCoeff lo hi (decide (u i.succ ≠ 0)) true (js i)) =
          5 * (∑ js : Fin d → Fin 3,
            (∏ i : Fin d, B2 (js i) (t i)) *
              ∏ i : Fin d, uniCoeff lo hi (decide (u i.succ ≠ 0)) false (js i)) -
          (∑ js : Fin d → Fin 3,
            (∏ i : Fin d, B2 (js i) (t i)) *
              ∏ i : Fin d, uniCoeff lo hi (decide (u i.succ ≠ 0)) true (js i)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun js _ => by ring
      rw [hsplit_sum, hprod_id false, hprod_id true]
      simp only [Bool.false_eq_true, ↓reduceIte, mul_one, htail_prod, hA_eq]
      have h0mem : (0 : Fin (d + 1)) ∈ suppOfG2 u := by simp [suppOfG2, hu0]
      rw [← Finset.mul_prod_erase (suppOfG2 u) _ h0mem, hF0_eq]
      field_simp [ne_of_gt hH_pos]
  rw [hEq] at hmix_sum
  exact hasProjMix_surface_isSchmidtNumberLe_five (Nat.succ_pos d) F hSurf hmix_sum

/-- One-call master theorem certifying all claims of Theorem 1 of
`papers/isotropic-zero-error-schmidt/rank-five-full-heterogeneous-boxes` for `n = d + 1`. -/
theorem fullHetBox_theorem {d : ℕ}
    (lo hi rad q_n : ℝ)
    (hlo : (1 / 4 : ℝ) < lo) (hlt : lo < hi) (hhi : hi < 1)
    (hFmin : (1 / 4 : ℝ) < 5 / (2 * (2 * hi) ^ d))
    (hFmax : 5 / (2 * (2 * lo) ^ d) < 1)
    (hlo_pow4 : (4 : ℝ) < (2 * lo) ^ (d + 1))
    (hcube_lo : (2 * (lo + rad)) ^ (d + 1) < 5)
    (hcube_hi : (5 : ℝ) < (2 * (hi - rad)) ^ (d + 1))
    (hq_pow : (2 * q_n) ^ (d + 1) = 5)
    (hq_pos : 0 ≤ q_n)
    (hSorted : ∀ js : Fin d → Fin 3, Monotone js → HasProjMix (bTarget lo hi js)) :
    (∀ F : Fin (d + 1) → ℝ,
      (∀ i : Fin d, lo ≤ F i.succ ∧ F i.succ ≤ hi) →
      (1 / 4 : ℝ) < 5 / (2 * ∏ i : Fin d, (2 * F i.succ)) ∧
      5 / (2 * ∏ i : Fin d, (2 * F i.succ)) < 1) ∧
    (∀ F : Fin (d + 1) → ℝ,
      (∀ i : Fin d, lo ≤ F i.succ ∧ F i.succ ≤ hi) →
      (1 / 4 : ℝ) ≤ F 0 → F 0 ≤ 1 →
      (IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin (d + 1) => 2) F) ↔
        F 0 ≤ 5 / (2 * ∏ i : Fin d, (2 * F i.succ))) ∧
      ((4 : ℝ) < ∏ i : Fin (d + 1), (2 * F i) →
        ∏ i : Fin (d + 1), (2 * F i) ≤ 5 →
        IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin (d + 1) => 2) F) ∧
        ¬ IsSchmidtNumberLe 4 (prodIsoState (fun _ : Fin (d + 1) => 2) F))) ∧
    (∀ F : Fin (d + 1) → ℝ,
      (∀ i : Fin (d + 1), lo ≤ F i ∧ F i ≤ hi) →
      ((IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin (d + 1) => 2) F) ∧
        ¬ IsSchmidtNumberLe 4 (prodIsoState (fun _ : Fin (d + 1) => 2) F)) ↔
        ∏ i : Fin (d + 1), (2 * F i) ≤ 5)) ∧
    (∀ F : Fin (d + 1) → ℝ,
      (∀ i : Fin (d + 1), |F i - q_n| ≤ rad) →
      ∀ i : Fin (d + 1), lo ≤ F i ∧ F i ≤ hi) := by
  have hRange : ∀ F : Fin (d + 1) → ℝ,
      (∀ i : Fin d, lo ≤ F i.succ ∧ F i.succ ≤ hi) →
      (1 / 4 : ℝ) < 5 / (2 * ∏ i : Fin d, (2 * F i.succ)) ∧
      5 / (2 * ∏ i : Fin d, (2 * F i.succ)) < 1 := by
    intro F hBox
    have hRest_lo : (2 * lo) ^ d ≤ ∏ i : Fin d, (2 * F i.succ) := by
      have hc : (2 * lo) ^ d = ∏ _i : Fin d, (2 * lo) := by
        simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hc]
      exact prod_le_prod_of_nonneg Finset.univ _ _ (fun _ _ => by linarith) (fun i _ => by linarith [(hBox i).1])
    have hRest_hi : ∏ i : Fin d, (2 * F i.succ) ≤ (2 * hi) ^ d := by
      have hc : (2 * hi) ^ d = ∏ _i : Fin d, (2 * hi) := by
        simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hc]
      exact prod_le_prod_of_nonneg Finset.univ _ _ (fun i _ => by linarith [(hBox i).1]) (fun i _ => by linarith [(hBox i).2])
    have hRest_pos : 0 < ∏ i : Fin d, (2 * F i.succ) :=
      Finset.prod_pos fun i _ => by linarith [(hBox i).1]
    have hlo_d_pos : 0 < (2 * lo) ^ d := pow_pos (by linarith) d
    constructor
    · have h1 : 5 / (2 * (2 * hi) ^ d) ≤ 5 / (2 * ∏ i : Fin d, (2 * F i.succ)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      linarith
    · have h2 : 5 / (2 * ∏ i : Fin d, (2 * F i.succ)) ≤ 5 / (2 * (2 * lo) ^ d) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      linarith
  have hMain : ∀ F : Fin (d + 1) → ℝ,
      (∀ i : Fin d, lo ≤ F i.succ ∧ F i.succ ≤ hi) →
      (1 / 4 : ℝ) ≤ F 0 → F 0 ≤ 1 →
      (IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin (d + 1) => 2) F) ↔
        F 0 ≤ 5 / (2 * ∏ i : Fin d, (2 * F i.succ))) ∧
      ((4 : ℝ) < ∏ i : Fin (d + 1), (2 * F i) →
        ∏ i : Fin (d + 1), (2 * F i) ≤ 5 →
        IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin (d + 1) => 2) F) ∧
        ¬ IsSchmidtNumberLe 4 (prodIsoState (fun _ : Fin (d + 1) => 2) F)) := by
    intro F hBox hF0_lo hF0_hi
    have hF01 : ∀ i : Fin (d + 1), 0 ≤ F i ∧ F i ≤ 1 := fun i => by
      refine Fin.cases ?_ ?_ i
      · exact ⟨by linarith, hF0_hi⟩
      · intro j; exact ⟨by linarith [(hBox j).1], by linarith [(hBox j).2]⟩
    have hRest_pos : 0 < ∏ i : Fin d, (2 * F i.succ) :=
      Finset.prod_pos fun i _ => by linarith [(hBox i).1]
    have hIff : IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin (d + 1) => 2) F) ↔
        F 0 ≤ 5 / (2 * ∏ i : Fin d, (2 * F i.succ)) := by
      constructor
      · intro h5
        have hlb := (thm_divisible_and_overhead_isotropic (fun _ : Fin (d + 1) => 2)
          (fun _ => le_rfl) F hF01).1 5 h5
        have hlb' : ∏ i : Fin (d + 1), max (1 : ℝ) (2 * F i) ≤ 5 := by simpa using hlb
        have hprod_le : ∏ i : Fin (d + 1), (2 * F i) ≤ 5 := by
          have hle : ∏ i : Fin (d + 1), (2 * F i) ≤ ∏ i : Fin (d + 1), max (1 : ℝ) (2 * F i) :=
            prod_le_prod_of_nonneg Finset.univ _ _ (fun i _ => by linarith [(hF01 i).1])
              (fun i _ => le_max_right 1 (2 * F i))
          linarith
        rw [Fin.prod_univ_succ] at hprod_le
        rw [le_div_iff₀ (by positivity)]
        linarith
      · intro hF0_le
        let F0' : ℝ := 5 / (2 * ∏ i : Fin d, (2 * F i.succ))
        let F' : Fin (d + 1) → ℝ := Function.update F 0 F0'
        have hF'_box : ∀ i : Fin d, lo ≤ F' i.succ ∧ F' i.succ ≤ hi := fun i => by
          simpa [F', Function.update_of_ne (Fin.succ_ne_zero i)] using hBox i
        have hF'_surf : ∏ i : Fin (d + 1), (2 * F' i) = 5 := by
          rw [Fin.prod_univ_succ]
          have hrest : ∏ i : Fin d, (2 * F' i.succ) = ∏ i : Fin d, (2 * F i.succ) :=
            Finset.prod_congr rfl fun i _ => by
              simp [F']
          rw [hrest]
          simp only [F', Function.update_self, F0']
          field_simp [ne_of_gt hRest_pos]
        have hsn_F' := bernstein_full_box_surface_isSchmidtNumberLe_five lo hi hlo hlt
          hSorted F' hF'_box hF'_surf
        exact prodIsoState_depolarize_site0 (Nat.succ_pos d) F F0' hF0_lo hF0_le hsn_F'
    refine ⟨hIff, ?_⟩
    intro hgt4 hle5
    have hF0_le : F 0 ≤ 5 / (2 * ∏ i : Fin d, (2 * F i.succ)) := by
      rw [Fin.prod_univ_succ] at hle5
      rw [le_div_iff₀ (by positivity)]
      linarith
    refine ⟨hIff.mpr hF0_le, ?_⟩
    intro h4
    have hlb := (thm_divisible_and_overhead_isotropic (fun _ : Fin (d + 1) => 2)
      (fun _ => le_rfl) F hF01).1 4 h4
    have hlb' : ∏ i : Fin (d + 1), max (1 : ℝ) (2 * F i) ≤ 4 := by simpa using hlb
    have hle : ∏ i : Fin (d + 1), (2 * F i) ≤ ∏ i : Fin (d + 1), max (1 : ℝ) (2 * F i) :=
      prod_le_prod_of_nonneg Finset.univ _ _ (fun i _ => by linarith [(hF01 i).1])
        (fun i _ => le_max_right 1 (2 * F i))
    linarith
  have hBoxFull : ∀ F : Fin (d + 1) → ℝ,
      (∀ i : Fin (d + 1), lo ≤ F i ∧ F i ≤ hi) →
      ((IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin (d + 1) => 2) F) ∧
        ¬ IsSchmidtNumberLe 4 (prodIsoState (fun _ : Fin (d + 1) => 2) F)) ↔
        ∏ i : Fin (d + 1), (2 * F i) ≤ 5) := by
    intro F hF
    have hgt4 : (4 : ℝ) < ∏ i : Fin (d + 1), (2 * F i) := by
      have hconst : (2 * lo) ^ (d + 1) = ∏ _i : Fin (d + 1), (2 * lo) := by
        simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hge : (2 * lo) ^ (d + 1) ≤ ∏ i : Fin (d + 1), (2 * F i) := by
        rw [hconst]
        exact prod_le_prod_of_nonneg Finset.univ _ _ (fun _ _ => by linarith) (fun i _ => by linarith [(hF i).1])
      linarith
    have hM := hMain F (fun i => hF i.succ) (by linarith [(hF 0).1]) (by linarith [(hF 0).2])
    constructor
    · rintro ⟨h5, _⟩
      have hF0_le := hM.1.mp h5
      have hRest_pos : 0 < ∏ i : Fin d, (2 * F i.succ) :=
        Finset.prod_pos fun i _ => by linarith [(hF i.succ).1]
      rw [le_div_iff₀ (by positivity)] at hF0_le
      rw [Fin.prod_univ_succ]; linarith
    · intro hle5
      exact hM.2 hgt4 hle5
  have hCube : ∀ F : Fin (d + 1) → ℝ,
      (∀ i : Fin (d + 1), |F i - q_n| ≤ rad) →
      ∀ i : Fin (d + 1), lo ≤ F i ∧ F i ≤ hi := by
    have hq_lo : lo + rad < q_n := by
      by_contra hge; push Not at hge
      have h1 : (2 * q_n) ^ (d + 1) ≤ (2 * (lo + rad)) ^ (d + 1) :=
        pow_le_pow_left₀ (by linarith) (by linarith) (d + 1)
      linarith
    have hq_hi : q_n < hi - rad := by
      have hhi_rad_nn : 0 ≤ hi - rad := by
        by_contra hneg; push Not at hneg
        have h1 : 2 * (2 * lo) ≤ 2 * (lo + rad) := by linarith
        have h2 : (2 * (2 * lo)) ^ (d + 1) ≤ (2 * (lo + rad)) ^ (d + 1) :=
          pow_le_pow_left₀ (by linarith) h1 (d + 1)
        have h3 : (2 : ℝ) ^ (d + 1) ≥ 2 := by
          have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (d + 1) :=
            pow_le_pow_right₀ (by norm_num) (Nat.succ_pos d)
          simpa using this
        have h4 : (2 * (2 * lo)) ^ (d + 1) = (2 : ℝ) ^ (d + 1) * (2 * lo) ^ (d + 1) := mul_pow _ _ _
        nlinarith
      by_contra hge; push Not at hge
      have h1 : (2 * (hi - rad)) ^ (d + 1) ≤ (2 * q_n) ^ (d + 1) :=
        pow_le_pow_left₀ (by linarith) (by linarith) (d + 1)
      linarith
    intro F hF i
    have hi_abs := abs_le.mp (hF i)
    exact ⟨by linarith, by linarith⟩
  exact ⟨hRange, hMain, hBoxFull, hCube⟩

end IsotropicZeroErrorSchmidt.FullHetBoxCore
