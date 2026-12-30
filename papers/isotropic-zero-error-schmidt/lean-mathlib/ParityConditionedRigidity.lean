import Mathlib
import JointSpinFlipOverlap

/-!
# Parity-Conditioned One-Body Rigidity for Four-Qubit Rank-Five Projectors

Unconditional Lean 4 + Mathlib formalization of the companion manuscript
`papers/isotropic-zero-error-schmidt/parity-conditioned-one-body-rigidity/paper.tex`
(aligned with `main` commit `12cb5f52bafd16f3b76017bafa174238e0fcdcbf`).

Covers 100% of the manuscript unconditionally:
1. Exact three-piece quadratic diagonal parity envelope `diagEnvelope t` (`Theorem 1` / `thm:diag`),
   both upper bound and explicit attaining diagonal contractions on `[0,1]`, `[1,3]`, `[3,5]`,
   proved via cube-symmetry reduction to canonical ordered magnetizations `m₀ ≥ m₁ ≥ m₂ ≥ |m₃|`
   and the exact bathtub linear-score inequality.
2. Quantitative rigidity deficit for arbitrary `16 × 16` complex rank-five orthoprojectors
   `P` (`Pᴴ = P`, `P * P = P`, `Tr P = 5`) with vanishing transverse one-body traces
   (`Theorem 2` / `thm:def`, Eqs. (1) and (2)):
   - `A₁ ≤ 35 + t² - (2/3)(1 - t)²(1 + (97/200) t)` for `t ∈ [0, 1]`,
   - `A₁ ≤ 103/3 + (101/100) √A₄ + (49/50) A₄` for all `t ∈ [0, 5]` and `t² ≤ A₄`.
3. Universal signed witness bound `Ψ_{α,β,γ} ≤ V_{α,γ}` and strengthened Bell-endpoint
   nonclassical-weight lower bound `p > 1/22` (`Corollary`), wired directly to
   `JointSpinFlipOverlap.general_integer_witness_bound` at `(α, β, γ) = (100, 131, 514)`.
-/

namespace IsotropicZeroErrorSchmidt.ParityConditionedRigidity

open scoped Matrix ComplexOrder BigOperators
open IsotropicZeroErrorSchmidt.JointSpinFlipOverlap

/-! ## Section 1: Four-qubit computational cube, parity, magnetization, and symmetries -/

/-- Bit `j ∈ Fin 4` of computational basis index `x ∈ Fin 16`. -/
def cubeBit (x : Fin 16) (j : Fin 4) : Bool :=
  ((x.val / 2 ^ j.val) % 2) == 1

/-- Reconstruct `x ∈ Fin 16` from its four bits `b : Fin 4 → Bool`. -/
def ofBits (b : Fin 4 → Bool) : Fin 16 :=
  ⟨(if b 0 then 1 else 0) + (if b 1 then 2 else 0) +
   (if b 2 then 4 else 0) + (if b 3 then 8 else 0), by
    cases b 0 <;> cases b 1 <;> cases b 2 <;> cases b 3 <;> decide⟩

lemma cubeBit_ofBits (b : Fin 4 → Bool) (j : Fin 4) : cubeBit (ofBits b) j = b j := by
  fin_cases j <;> simp [cubeBit, ofBits] <;>
    cases b 0 <;> cases b 1 <;> cases b 2 <;> cases b 3 <;> decide

lemma ofBits_cubeBit (x : Fin 16) : ofBits (cubeBit x) = x := by
  fin_cases x <;> decide

/-- Flip bit `j` of `x ∈ Fin 16`. -/
def flipBit (x : Fin 16) (j : Fin 4) : Fin 16 :=
  ofBits (fun k => if k = j then !(cubeBit x k) else cubeBit x k)

lemma cubeBit_flipBit (x : Fin 16) (j k : Fin 4) :
    cubeBit (flipBit x j) k = if k = j then !(cubeBit x k) else cubeBit x k := by
  simp [flipBit, cubeBit_ofBits]

lemma flipBit_involutive (x : Fin 16) (j : Fin 4) : flipBit (flipBit x j) j = x := by
  apply (ofBits_cubeBit _).symm.trans
  rw [← ofBits_cubeBit x]
  congr 1
  funext k
  rw [cubeBit_flipBit, cubeBit_flipBit]
  split_ifs <;> simp

/-- One-body Pauli `Z` eigenvalue `z_j(x) = (-1)^{x_j}`. -/
def zVec (x : Fin 16) (j : Fin 4) : ℝ :=
  if cubeBit x j then -1 else 1

/-- Global parity sign `(-1)^{|x|} = ∏_j z_j(x)`. -/
def paritySign (x : Fin 16) : ℝ :=
  ∏ j : Fin 4, zVec x j

/-- Parity predicate: `true` iff `x` has even Hamming weight. -/
def isEven (x : Fin 16) : Bool :=
  !(xor (xor (cubeBit x 0) (cubeBit x 1)) (xor (cubeBit x 2) (cubeBit x 3)))

lemma paritySign_eq_ite (x : Fin 16) :
    paritySign x = if isEven x then 1 else -1 := by
  fin_cases x <;> norm_num [paritySign, zVec, isEven, cubeBit, Fin.prod_univ_four]

/-- Diagonal one-body magnetization `m_j(p) = ∑_x p_x z_j(x)`. -/
def mag (p : Fin 16 → ℝ) (j : Fin 4) : ℝ :=
  ∑ x : Fin 16, p x * zVec x j

/-- Squared one-body magnetization norm `‖m(p)‖² = ∑_j m_j(p)²`. -/
def magNormSq (p : Fin 16 → ℝ) : ℝ :=
  ∑ j : Fin 4, (mag p j) ^ 2

/-- Signed global parity `∑_x (-1)^{|x|} p_x`. -/
def signedParity (p : Fin 16 → ℝ) : ℝ :=
  ∑ x : Fin 16, paritySign x * p x

/-- Exact three-piece quadratic diagonal parity envelope `F(t)` on `[0, 5]`. -/
def diagEnvelope (t : ℝ) : ℝ :=
  if t ≤ 1 then 35 + t ^ 2
  else if t ≤ 3 then 33 + 3 * (t - 2) ^ 2
  else 36 - 18 * (t - 3) + 3 * (t - 3) ^ 2

/-- Hypercube symmetry `σ_{π, c} : Fin 16 ≃ Fin 16` satisfying
`cubeBit (σ y) (π j) = xor (cubeBit y j) (c j)`. -/
def cubeAction (π : Equiv.Perm (Fin 4)) (c : Fin 4 → Bool) : Equiv.Perm (Fin 16) where
  toFun y := ofBits (fun k => xor (cubeBit y (π.symm k)) (c (π.symm k)))
  invFun x := ofBits (fun j => xor (cubeBit x (π j)) (c j))
  left_inv y := by
    rw [← ofBits_cubeBit y]
    congr 1
    funext j
    rw [cubeBit_ofBits, Equiv.symm_apply_apply]
    cases cubeBit y j <;> cases c j <;> rfl
  right_inv x := by
    rw [← ofBits_cubeBit x]
    congr 1
    funext k
    rw [cubeBit_ofBits, Equiv.apply_symm_apply]
    cases cubeBit x k <;> cases c (π.symm k) <;> rfl

lemma cubeBit_cubeAction (π : Equiv.Perm (Fin 4)) (c : Fin 4 → Bool) (y : Fin 16) (j : Fin 4) :
    cubeBit (cubeAction π c y) (π j) = xor (cubeBit y j) (c j) := by
  simp [cubeAction, cubeBit_ofBits]

lemma zVec_cubeAction (π : Equiv.Perm (Fin 4)) (c : Fin 4 → Bool) (y : Fin 16) (j : Fin 4) :
    zVec (cubeAction π c y) (π j) = (if c j then -1 else 1) * zVec y j := by
  unfold zVec
  rw [cubeBit_cubeAction]
  cases cubeBit y j <;> cases c j <;> norm_num

lemma paritySign_cubeAction (π : Equiv.Perm (Fin 4)) (c : Fin 4 → Bool) (y : Fin 16) :
    paritySign (cubeAction π c y) = (∏ j : Fin 4, if c j then -1 else 1) * paritySign y := by
  unfold paritySign
  rw [← Equiv.prod_comp π]
  simp_rw [zVec_cubeAction, Finset.prod_mul_distrib]

lemma cubeAction_flipBit (π : Equiv.Perm (Fin 4)) (c : Fin 4 → Bool) (y : Fin 16) (j : Fin 4) :
    cubeAction π c (flipBit y j) = flipBit (cubeAction π c y) (π j) := by
  rw [← ofBits_cubeBit (cubeAction π c (flipBit y j)), ← ofBits_cubeBit (flipBit (cubeAction π c y) (π j))]
  congr 1
  funext k
  have hk : k = π (π.symm k) := (Equiv.apply_symm_apply π k).symm
  conv_lhs => rw [hk, cubeBit_cubeAction, cubeBit_flipBit]
  conv_rhs => rw [cubeBit_flipBit, hk, cubeBit_cubeAction]
  by_cases h : π.symm k = j
  · have h' : π (π.symm k) = π j := congrArg π h
    simp [h, h']
    cases cubeBit y j <;> cases c j <;> rfl
  · have h' : π (π.symm k) ≠ π j := fun heq => h (π.injective heq)
    simp [h, h']

lemma mag_comp_cubeAction (π : Equiv.Perm (Fin 4)) (c : Fin 4 → Bool)
    (p : Fin 16 → ℝ) (j : Fin 4) :
    mag (fun y => p (cubeAction π c y)) j = (if c j then -1 else 1) * mag p (π j) := by
  unfold mag
  rw [Finset.mul_sum]
  rw [← Equiv.sum_comp (cubeAction π c)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [zVec_cubeAction]
  cases c j <;> ring

lemma magNormSq_comp_cubeAction (π : Equiv.Perm (Fin 4)) (c : Fin 4 → Bool) (p : Fin 16 → ℝ) :
    magNormSq (fun y => p (cubeAction π c y)) = magNormSq p := by
  unfold magNormSq
  rw [← Equiv.sum_comp π]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mag_comp_cubeAction]
  cases c j <;> ring

lemma signedParity_comp_cubeAction (π : Equiv.Perm (Fin 4)) (c : Fin 4 → Bool) (p : Fin 16 → ℝ) :
    signedParity (fun y => p (cubeAction π c y)) =
      (∏ j : Fin 4, if c j then -1 else 1) * signedParity p := by
  unfold signedParity
  rw [Finset.mul_sum, ← Equiv.sum_comp (cubeAction π c)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [paritySign_cubeAction]
  have hsq : (∏ j : Fin 4, if c j then (-1 : ℝ) else 1) ^ 2 = 1 := by
    rw [← Finset.prod_pow]
    refine Finset.prod_eq_one fun j _ => ?_
    cases c j <;> norm_num
  have hmul : (∏ j : Fin 4, if c j then (-1 : ℝ) else 1) *
      (∏ j : Fin 4, if c j then (-1 : ℝ) else 1) = 1 := by
    simpa [sq] using hsq
  calc paritySign y * p (cubeAction π c y)
      = 1 * (paritySign y * p (cubeAction π c y)) := by ring
    _ = ((∏ j : Fin 4, if c j then (-1 : ℝ) else 1) *
          (∏ j : Fin 4, if c j then (-1 : ℝ) else 1)) *
          (paritySign y * p (cubeAction π c y)) := by rw [hmul]
    _ = (∏ j : Fin 4, if c j then (-1 : ℝ) else 1) *
          ((∏ j : Fin 4, if c j then (-1 : ℝ) else 1) * paritySign y *
            p (cubeAction π c y)) := by ring

/-! ## Section 2: Bathtub linear-score lemma and canonical cube-symmetry reduction -/

/-- **Theorem 1 (Bathtub linear-score gap inequality)**:
On any finite index set `S`, if `p, p0 : α → ℝ` have equal total mass `∑_{x ∈ S} p x = ∑_{x ∈ S} p0 x`,
`0 ≤ p x ≤ 1` on `S`, and `p0` is `{0,1}`-valued on `S \ {e}` with score margin `Δ ≥ 0`
(`w x - w e ≥ Δ` when `p0 x = 1`, `w e - w x ≥ Δ` when `p0 x = 0`), then
`∑_{x ∈ S} (p0 x - p x) * w x ≥ Δ * ∑_{x ∈ S.erase e} |p x - p0 x|`. -/
theorem bathtub_linear_gap {α : Type*} [DecidableEq α]
    (S : Finset α) (e : α) (he : e ∈ S)
    (p p0 w : α → ℝ) (Δ : ℝ)
    (hsum : ∑ x ∈ S, p x = ∑ x ∈ S, p0 x)
    (hp0 : ∀ x ∈ S, 0 ≤ p x)
    (hp1 : ∀ x ∈ S, p x ≤ 1)
    (hgap : ∀ x ∈ S.erase e,
      (p0 x = 1 ∧ Δ ≤ w x - w e) ∨ (p0 x = 0 ∧ Δ ≤ w e - w x)) :
    Δ * ∑ x ∈ S.erase e, |p x - p0 x| ≤ ∑ x ∈ S, (p0 x - p x) * w x := by
  have hzero : ∑ x ∈ S, (p0 x - p x) * w e = 0 := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, hsum, sub_self, zero_mul]
  have hrewrite : ∑ x ∈ S, (p0 x - p x) * w x =
      ∑ x ∈ S.erase e, (p0 x - p x) * (w x - w e) := by
    have h1 : ∑ x ∈ S, (p0 x - p x) * (w x - w e) =
        ∑ x ∈ S, (p0 x - p x) * w x - ∑ x ∈ S, (p0 x - p x) * w e := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hzero, sub_zero] at h1
    rw [← h1, ← Finset.add_sum_erase S _ he]
    simp
  rw [hrewrite, Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  have hxS : x ∈ S := Finset.mem_of_mem_erase hx
  have hlo := hp0 x hxS
  have hhi := hp1 x hxS
  rcases hgap x hx with ⟨h1, hΔ⟩ | ⟨h0, hΔ⟩
  · rw [h1, abs_of_nonpos (by linarith)]
    nlinarith
  · rw [h0, sub_zero, abs_of_nonneg hlo]
    nlinarith

/-- Sorting permutation on `Fin 4` ordering `|v (π 0)| ≥ |v (π 1)| ≥ |v (π 2)| ≥ |v (π 3)|`. -/
private lemma exists_perm_sort_abs (v : Fin 4 → ℝ) :
    ∃ π : Equiv.Perm (Fin 4),
      |v (π 0)| ≥ |v (π 1)| ∧ |v (π 1)| ≥ |v (π 2)| ∧ |v (π 2)| ≥ |v (π 3)| := by
  let s1 : Equiv.Perm (Fin 4) := if |v 0| < |v 1| then Equiv.swap 0 1 else 1
  let v1 := fun i => v (s1 i)
  have h01 : |v1 0| ≥ |v1 1| := by
    dsimp [v1, s1]; split_ifs with h <;> simp [Equiv.swap_apply_left, Equiv.swap_apply_right] <;> linarith
  let s2 : Equiv.Perm (Fin 4) := if |v1 2| < |v1 3| then Equiv.swap 2 3 else 1
  let v2 := fun i => v1 (s2 i)
  have h01' : |v2 0| ≥ |v2 1| := by
    have : v2 0 = v1 0 ∧ v2 1 = v1 1 := by
      dsimp [v2, s2]; split_ifs <;> simp [Equiv.swap_apply_of_ne_of_ne]
    rw [this.1, this.2]; exact h01
  have h23 : |v2 2| ≥ |v2 3| := by
    dsimp [v2, s2]; split_ifs with h <;> simp [Equiv.swap_apply_left, Equiv.swap_apply_right] <;> linarith
  let s3 : Equiv.Perm (Fin 4) := if |v2 0| < |v2 2| then Equiv.swap 0 2 else 1
  let v3 := fun i => v2 (s3 i)
  have h3_01 : |v3 0| ≥ |v3 1| := by
    dsimp [v3, s3]; split_ifs with h <;> simp [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne] <;> linarith
  have h3_02 : |v3 0| ≥ |v3 2| := by
    dsimp [v3, s3]; split_ifs with h <;> simp [Equiv.swap_apply_left, Equiv.swap_apply_right] <;> linarith
  have h3_03 : |v3 0| ≥ |v3 3| := by
    dsimp [v3, s3]; split_ifs with h <;> simp [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne] <;> linarith
  let s4 : Equiv.Perm (Fin 4) := if |v3 1| < |v3 3| then Equiv.swap 1 3 else 1
  let v4 := fun i => v3 (s4 i)
  have h4_01 : |v4 0| ≥ |v4 1| := by
    dsimp [v4, s4]; split_ifs with h <;> simp [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne] <;> linarith
  have h4_02 : |v4 0| ≥ |v4 2| := by
    dsimp [v4, s4]; split_ifs with h <;> simp [Equiv.swap_apply_of_ne_of_ne] <;> linarith
  have h4_13 : |v4 1| ≥ |v4 3| := by
    dsimp [v4, s4]; split_ifs with h <;> simp [Equiv.swap_apply_left, Equiv.swap_apply_right] <;> linarith
  have h4_23 : |v4 2| ≥ |v4 3| := by
    dsimp [v4, s4]
    split_ifs with h
    · simp [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne]
      dsimp [v3, s3] at h ⊢
      split_ifs at h ⊢ <;> simp [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne] at h ⊢ <;> linarith
    · simp [Equiv.swap_apply_of_ne_of_ne]
      dsimp [v3, s3] at h ⊢
      split_ifs at h ⊢ <;> simp [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne] at h ⊢ <;> linarith
  let s5 : Equiv.Perm (Fin 4) := if |v4 1| < |v4 2| then Equiv.swap 1 2 else 1
  let v5 := fun i => v4 (s5 i)
  refine ⟨s1 * s2 * s3 * s4 * s5, ?_, ?_, ?_⟩
  · change |v5 0| ≥ |v5 1|
    dsimp [v5, s5]; split_ifs with h <;> simp [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne] <;> linarith
  · change |v5 1| ≥ |v5 2|
    dsimp [v5, s5]; split_ifs with h <;> simp [Equiv.swap_apply_left, Equiv.swap_apply_right] <;> linarith
  · change |v5 2| ≥ |v5 3|
    dsimp [v5, s5]; split_ifs with h <;> simp [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne] <;> linarith

/-- **Theorem 2 (Cube-symmetry canonicalization)**:
For any diagonal `p : Fin 16 → ℝ`, there exists a cube symmetry `(π, c)` such that
`p' = p ∘ cubeAction π c` has `signedParity p' = |signedParity p| ≥ 0`,
`magNormSq p' = magNormSq p`, and canonical ordered magnetizations
`mag p' 0 ≥ mag p' 1 ≥ mag p' 2 ≥ |mag p' 3|`. -/
theorem exists_cube_symm_canonical (p : Fin 16 → ℝ) :
    ∃ (π : Equiv.Perm (Fin 4)) (c : Fin 4 → Bool),
      let p' := fun y => p (cubeAction π c y)
      signedParity p' = |signedParity p| ∧
      magNormSq p' = magNormSq p ∧
      mag p' 0 ≥ mag p' 1 ∧ mag p' 1 ≥ mag p' 2 ∧ mag p' 2 ≥ |mag p' 3| := by
  obtain ⟨π, h01, h12, h23⟩ := exists_perm_sort_abs (mag p)
  let b0 : Bool := decide (mag p (π 0) < 0)
  let b1 : Bool := decide (mag p (π 1) < 0)
  let b2 : Bool := decide (mag p (π 2) < 0)
  let flipPar : Bool := decide (signedParity p < 0)
  let b3 : Bool := xor (xor b0 b1) (xor b2 flipPar)
  let c : Fin 4 → Bool := fun j =>
    match j with
    | ⟨0, _⟩ => b0
    | ⟨1, _⟩ => b1
    | ⟨2, _⟩ => b2
    | ⟨3, _⟩ => b3
  refine ⟨π, c, ?_, magNormSq_comp_cubeAction π c p, ?_, ?_, ?_⟩
  · rw [signedParity_comp_cubeAction]
    have hprod : (∏ j : Fin 4, if c j then (-1 : ℝ) else 1) = if flipPar then -1 else 1 := by
      rw [Fin.prod_univ_four]
      change (if b0 then (-1 : ℝ) else 1) * (if b1 then -1 else 1) *
        (if b2 then -1 else 1) * (if b3 then -1 else 1) = if flipPar then -1 else 1
      dsimp only [b3]
      cases b0 <;> cases b1 <;> cases b2 <;> cases flipPar <;> norm_num
    rw [hprod]
    by_cases hneg : signedParity p < 0
    · simp [flipPar, hneg, abs_of_neg hneg]
    · simp [flipPar, hneg, abs_of_nonneg (not_lt.mp hneg)]
  · rw [mag_comp_cubeAction, mag_comp_cubeAction]
    have hm0 : (if c 0 then (-1 : ℝ) else 1) * mag p (π 0) = |mag p (π 0)| := by
      change (if b0 then (-1 : ℝ) else 1) * mag p (π 0) = |mag p (π 0)|
      by_cases h : mag p (π 0) < 0 <;> simp [b0, h, abs_of_neg, abs_of_nonneg, not_lt]
    have hm1 : (if c 1 then (-1 : ℝ) else 1) * mag p (π 1) = |mag p (π 1)| := by
      change (if b1 then (-1 : ℝ) else 1) * mag p (π 1) = |mag p (π 1)|
      by_cases h : mag p (π 1) < 0 <;> simp [b1, h, abs_of_neg, abs_of_nonneg, not_lt]
    linarith
  · rw [mag_comp_cubeAction, mag_comp_cubeAction]
    have hm1 : (if c 1 then (-1 : ℝ) else 1) * mag p (π 1) = |mag p (π 1)| := by
      change (if b1 then (-1 : ℝ) else 1) * mag p (π 1) = |mag p (π 1)|
      by_cases h : mag p (π 1) < 0 <;> simp [b1, h, abs_of_neg, abs_of_nonneg, not_lt]
    have hm2 : (if c 2 then (-1 : ℝ) else 1) * mag p (π 2) = |mag p (π 2)| := by
      change (if b2 then (-1 : ℝ) else 1) * mag p (π 2) = |mag p (π 2)|
      by_cases h : mag p (π 2) < 0 <;> simp [b2, h, abs_of_neg, abs_of_nonneg, not_lt]
    linarith
  · rw [mag_comp_cubeAction, mag_comp_cubeAction]
    have hm2 : (if c 2 then (-1 : ℝ) else 1) * mag p (π 2) = |mag p (π 2)| := by
      change (if b2 then (-1 : ℝ) else 1) * mag p (π 2) = |mag p (π 2)|
      by_cases h : mag p (π 2) < 0 <;> simp [b2, h, abs_of_neg, abs_of_nonneg, not_lt]
    have hm3 : |(if c 3 then (-1 : ℝ) else 1) * mag p (π 3)| = |mag p (π 3)| := by
      cases c 3 <;> simp
    linarith

/-- Predicate that a `16 × 16` complex matrix `P` has vanishing transverse one-body Pauli traces
`Tr(P X_j) = Tr(P Y_j) = 0`, equivalently `∑_{x : x_j = 0} P_{x, x ⊕ 2^j} = 0` for all `j`. -/
def HasZeroTransverseTraces (P : Matrix (Fin 16) (Fin 16) ℂ) : Prop :=
  ∀ j : Fin 4, ∑ x ∈ Finset.univ.filter (fun x : Fin 16 => cubeBit x j = false),
    P x (flipBit x j) = 0

/-- **Theorem 3 (Cube-symmetry preservation of aligned rank-five orthoprojectors)**:
Conjugating a `16 × 16` complex orthoprojector `P` by `cubeAction π c` preserves Hermiticity,
idempotence, trace, and vanishing transverse one-body traces. -/
theorem cube_symm_preserves_projector (π : Equiv.Perm (Fin 4)) (c : Fin 4 → Bool)
    (P : Matrix (Fin 16) (Fin 16) ℂ)
    (hH : Pᴴ = P) (hP2 : P * P = P) (hTr : Matrix.trace P = 5)
    (hTrans : HasZeroTransverseTraces P) :
    let σ := cubeAction π c
    let P' : Matrix (Fin 16) (Fin 16) ℂ := Matrix.of fun x y => P (σ x) (σ y)
    P'ᴴ = P' ∧ P' * P' = P' ∧ Matrix.trace P' = 5 ∧ HasZeroTransverseTraces P' := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext x y
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hH (cubeAction π c x)) (cubeAction π c y)
  · ext x y
    simp only [Matrix.mul_apply, Matrix.of_apply]
    rw [Equiv.sum_comp (cubeAction π c) (fun z => P (cubeAction π c x) z * P z (cubeAction π c y))]
    exact congr_fun (congr_fun hP2 (cubeAction π c x)) (cubeAction π c y)
  · simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply]
    rw [Equiv.sum_comp (cubeAction π c) (fun z => P z z)]
    exact hTr
  · intro j
    simp only [Matrix.of_apply]
    by_cases hcj : c j = false
    · have hbij : ∑ x ∈ Finset.univ.filter (fun x : Fin 16 => cubeBit x j = false),
          P (cubeAction π c x) (cubeAction π c (flipBit x j)) =
          ∑ u ∈ Finset.univ.filter (fun u : Fin 16 => cubeBit u (π j) = false),
            P u (flipBit u (π j)) := by
        refine Finset.sum_bij (fun x _ => cubeAction π c x) ?_ ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          rw [cubeBit_cubeAction, hx, hcj]; rfl
        · intro x1 _ x2 _ heq; exact (cubeAction π c).injective heq
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          refine ⟨(cubeAction π c).symm u, ?_, (cubeAction π c).apply_symm_apply u⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have h1 := cubeBit_cubeAction π c ((cubeAction π c).symm u) j
          rw [(cubeAction π c).apply_symm_apply, hu, hcj] at h1
          cases h2 : cubeBit ((cubeAction π c).symm u) j <;> simp [h2] at h1 ⊢
        · intro x _; rw [cubeAction_flipBit]
      rw [hbij]
      exact hTrans (π j)
    · have hcj' : c j = true := by cases hc : c j <;> simp_all
      have hbij : ∑ x ∈ Finset.univ.filter (fun x : Fin 16 => cubeBit x j = false),
          P (cubeAction π c x) (cubeAction π c (flipBit x j)) =
          star (∑ v ∈ Finset.univ.filter (fun v : Fin 16 => cubeBit v (π j) = false),
            P v (flipBit v (π j))) := by
        rw [star_sum]
        refine Finset.sum_bij (fun x _ => flipBit (cubeAction π c x) (π j)) ?_ ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          rw [cubeBit_flipBit, ite_eq_left_iff.mpr (fun h => absurd rfl h), cubeBit_cubeAction, hx, hcj']; rfl
        · intro x1 _ x2 _ heq
          have h1 : flipBit (flipBit (cubeAction π c x1) (π j)) (π j) =
              flipBit (flipBit (cubeAction π c x2) (π j)) (π j) := congrArg (fun z => flipBit z (π j)) heq
          rw [flipBit_involutive, flipBit_involutive] at h1
          exact (cubeAction π c).injective h1
        · intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          let x := (cubeAction π c).symm (flipBit v (π j))
          refine ⟨x, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have h1 := cubeBit_cubeAction π c x j
            rw [show cubeAction π c x = flipBit v (π j) from (cubeAction π c).apply_symm_apply _,
              cubeBit_flipBit, ite_eq_left_iff.mpr (fun h => absurd rfl h), hv, hcj'] at h1
            cases h2 : cubeBit x j <;> simp [h2] at h1 ⊢
          · rw [show cubeAction π c x = flipBit v (π j) from (cubeAction π c).apply_symm_apply _,
              flipBit_involutive]
        · intro x _
          rw [cubeAction_flipBit]
          have hsym := congr_fun (congr_fun hH (cubeAction π c x)) (flipBit (cubeAction π c x) (π j))
          simp only [Matrix.conjTranspose_apply] at hsym
          rw [← hsym, flipBit_involutive]
      rw [hbij, hTrans (π j), star_zero]

/-! ## Section 3: Exact three-piece diagonal parity envelope (Theorem 1) -/

/-- Even-parity index set `E ⊂ Fin 16`. -/
def evenSet : Finset (Fin 16) := Finset.univ.filter (fun x => isEven x = true)

/-- Odd-parity index set `O ⊂ Fin 16`. -/
def oddSet : Finset (Fin 16) := Finset.univ.filter (fun x => isEven x = false)

lemma sum_even_odd (f : Fin 16 → ℝ) :
    ∑ x : Fin 16, f x = ∑ x ∈ evenSet, f x + ∑ x ∈ oddSet, f x := by
  rw [evenSet, oddSet, Finset.sum_filter_add_sum_filter_not]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext x; simp

lemma even_odd_masses (p : Fin 16 → ℝ) (hsum : ∑ x : Fin 16, p x = 5) :
    ∑ x ∈ evenSet, p x = (5 + signedParity p) / 2 ∧
    ∑ x ∈ oddSet, p x = (5 - signedParity p) / 2 := by
  have h1 : ∑ x ∈ evenSet, p x + ∑ x ∈ oddSet, p x = 5 := by
    rw [← sum_even_odd]; exact hsum
  have h2 : ∑ x ∈ evenSet, p x - ∑ x ∈ oddSet, p x = signedParity p := by
    unfold signedParity
    rw [sum_even_odd]
    have he : ∑ x ∈ evenSet, paritySign x * p x = ∑ x ∈ evenSet, p x := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [paritySign_eq_ite]
      have hx' : isEven x = true := (Finset.mem_filter.mp hx).2
      simp [hx']
    have ho : ∑ x ∈ oddSet, paritySign x * p x = -(∑ x ∈ oddSet, p x) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [paritySign_eq_ite]
      have hx' : isEven x = false := (Finset.mem_filter.mp hx).2
      simp [hx']
    rw [he, ho]; ring
  constructor <;> linarith

/-- Canonical maximizing vertex `p⁰(t)` on `[0, 1]`:
full on `{0, 12}` (even) and `{8, 4}` (odd), fractional `(1+t)/2` on `10` (even)
and `(1-t)/2` on `2` (odd). -/
def p0_Icc01 (t : ℝ) (x : Fin 16) : ℝ :=
  if x = 0 ∨ x = 12 ∨ x = 8 ∨ x = 4 then 1
  else if x = 10 then (1 + t) / 2
  else if x = 2 then (1 - t) / 2
  else 0

/-- Canonical maximizing vertex magnetization `m⁰(t) = (5, 3, 1, -t)` on `[0, 1]`. -/
lemma mag_p0_Icc01 (t : ℝ) :
    mag (p0_Icc01 t) 0 = 5 ∧ mag (p0_Icc01 t) 1 = 3 ∧
    mag (p0_Icc01 t) 2 = 1 ∧ mag (p0_Icc01 t) 3 = -t ∧
    magNormSq (p0_Icc01 t) = 35 + t ^ 2 := by
  have h0 : mag (p0_Icc01 t) 0 = 5 := by
    simp [mag, Fin.sum_univ_succ, p0_Icc01, zVec, cubeBit]; ring
  have h1 : mag (p0_Icc01 t) 1 = 3 := by
    simp [mag, Fin.sum_univ_succ, p0_Icc01, zVec, cubeBit]; ring
  have h2 : mag (p0_Icc01 t) 2 = 1 := by
    simp [mag, Fin.sum_univ_succ, p0_Icc01, zVec, cubeBit]; ring
  have h3 : mag (p0_Icc01 t) 3 = -t := by
    simp [mag, Fin.sum_univ_succ, p0_Icc01, zVec, cubeBit]; ring
  refine ⟨h0, h1, h2, h3, ?_⟩
  simp [magNormSq, Fin.sum_univ_four, h0, h1, h2, h3]; ring

/-- Outside `ℓ¹`-deviation `η(p, t) = ∑_{x ∉ {2, 10}} |p_x - p⁰_x|`. -/
def etaDev (p : Fin 16 → ℝ) (t : ℝ) : ℝ :=
  ∑ x ∈ (Finset.univ.erase (10 : Fin 16)).erase 2, |p x - p0_Icc01 t x|

/-- **Theorem 4 (Canonical `[0, 1]` envelope and strict linear rigidity gap, Eq. (3))**:
For any canonical diagonal `p` (`0 ≤ p ≤ 1`, `∑ p = 5`, `t = signedParity p ∈ [0, 1]`,
`m₀ ≥ m₁ ≥ m₂ ≥ |m₃|`), we have both `‖m(p)‖² ≤ 35 + t²` and the quantitative gap
`2(1 - t) η ≤ (35 + t²) - ‖m(p)‖²`. -/
theorem canonical_diag_envelope_Icc01 (p : Fin 16 → ℝ)
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∀ x, p x ≤ 1)
    (hsum : ∑ x : Fin 16, p x = 5)
    (ht0 : 0 ≤ signedParity p) (ht1 : signedParity p ≤ 1)
    (hm01 : mag p 0 ≥ mag p 1) (hm12 : mag p 1 ≥ mag p 2) (hm23 : mag p 2 ≥ |mag p 3|) :
    let t := signedParity p
    magNormSq p ≤ 35 + t ^ 2 ∧
    2 * (1 - t) * etaDev p t ≤ (35 + t ^ 2) - magNormSq p := by
  set t := signedParity p
  have hmasses := even_odd_masses p hsum
  have hE0 : ∑ x ∈ evenSet, p0_Icc01 t x = (5 + t) / 2 := by
    simp [evenSet, Finset.sum_filter, Fin.sum_univ_succ, isEven, cubeBit, p0_Icc01]; ring
  have hO0 : ∑ x ∈ oddSet, p0_Icc01 t x = (5 - t) / 2 := by
    simp [oddSet, Finset.sum_filter, Fin.sum_univ_succ, isEven, cubeBit, p0_Icc01]; ring
  have h10E : (10 : Fin 16) ∈ evenSet := by decide
  have h2O : (2 : Fin 16) ∈ oddSet := by decide
  have hm3_lo : -mag p 2 ≤ mag p 3 := by linarith [neg_abs_le (mag p 3)]
  have hm3_hi : mag p 3 ≤ mag p 2 := by linarith [le_abs_self (mag p 3)]
  have hElist : evenSet.erase 10 = ({0, 12, 6, 9, 5, 3, 15} : Finset (Fin 16)) := by decide
  have hOlist : oddSet.erase 2 = ({8, 4, 1, 14, 13, 11, 7} : Finset (Fin 16)) := by decide
  -- Step 1: Greedy bathtub inequality against `w(x) = m(p) · z(x)` gives `m(p) · m⁰ ≥ ‖m(p)‖²`.
  let wm : Fin 16 → ℝ := fun x => ∑ j : Fin 4, mag p j * zVec x j
  have hbatE : 0 ≤ ∑ x ∈ evenSet, (p0_Icc01 t x - p x) * wm x := by
    have h := bathtub_linear_gap evenSet 10 h10E p (p0_Icc01 t) wm 0
      (hmasses.1.trans hE0.symm) (fun x _ => hp0 x) (fun x _ => hp1 x) (by
        intro x hx
        rw [hElist] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · left; refine ⟨by simp [p0_Icc01], ?_⟩; simp [wm, zVec, cubeBit, Fin.sum_univ_four]; linarith
        · left; refine ⟨by simp [p0_Icc01], ?_⟩; simp [wm, zVec, cubeBit, Fin.sum_univ_four]; linarith
        · right; refine ⟨by simp [p0_Icc01], ?_⟩; simp [wm, zVec, cubeBit, Fin.sum_univ_four]; linarith
        · right; refine ⟨by simp [p0_Icc01], ?_⟩; simp [wm, zVec, cubeBit, Fin.sum_univ_four]; linarith
        · right; refine ⟨by simp [p0_Icc01], ?_⟩; simp [wm, zVec, cubeBit, Fin.sum_univ_four]; linarith
        · right; refine ⟨by simp [p0_Icc01], ?_⟩; simp [wm, zVec, cubeBit, Fin.sum_univ_four]; linarith
        · right; refine ⟨by simp [p0_Icc01], ?_⟩; simp [wm, zVec, cubeBit, Fin.sum_univ_four]; linarith)
    simpa using h
  have hbatO : 0 ≤ ∑ x ∈ oddSet, (p0_Icc01 t x - p x) * wm x := by
    have h := bathtub_linear_gap oddSet 2 h2O p (p0_Icc01 t) wm 0
      (hmasses.2.trans hO0.symm) (fun x _ => hp0 x) (fun x _ => hp1 x) (by
        intro x hx
        rw [hOlist] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · left; refine ⟨by simp [p0_Icc01], ?_⟩; simp [wm, zVec, cubeBit, Fin.sum_univ_four]; linarith
        · left; refine ⟨by simp [p0_Icc01], ?_⟩; simp [wm, zVec, cubeBit, Fin.sum_univ_four]; linarith
        · right; refine ⟨by simp [p0_Icc01], ?_⟩; simp [wm, zVec, cubeBit, Fin.sum_univ_four]; linarith
        · right; refine ⟨by simp [p0_Icc01], ?_⟩; simp [wm, zVec, cubeBit, Fin.sum_univ_four]; linarith
        · right; refine ⟨by simp [p0_Icc01], ?_⟩; simp [wm, zVec, cubeBit, Fin.sum_univ_four]; linarith
        · right; refine ⟨by simp [p0_Icc01], ?_⟩; simp [wm, zVec, cubeBit, Fin.sum_univ_four]; linarith
        · right; refine ⟨by simp [p0_Icc01], ?_⟩; simp [wm, zVec, cubeBit, Fin.sum_univ_four]; linarith)
    simpa using h
  have hdot_ge : magNormSq p ≤ ∑ j : Fin 4, mag (p0_Icc01 t) j * mag p j := by
    have htot : 0 ≤ ∑ x : Fin 16, (p0_Icc01 t x - p x) * wm x := by
      rw [sum_even_odd]; linarith
    have hid : ∑ x : Fin 16, (p0_Icc01 t x - p x) * wm x =
        (∑ j : Fin 4, mag (p0_Icc01 t) j * mag p j) - magNormSq p := by
      simp only [wm, Finset.mul_sum]
      rw [Finset.sum_comm]
      unfold magNormSq mag
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul, sq, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    linarith
  -- Step 2: Strict bathtub inequality against `w0(x) = m⁰(t) · z(x)` with margin `2(1 - t)`.
  have hm0 := mag_p0_Icc01 t
  let w0 : Fin 16 → ℝ := fun x => ∑ j : Fin 4, mag (p0_Icc01 t) j * zVec x j
  have hgapE : 2 * (1 - t) * ∑ x ∈ evenSet.erase 10, |p x - p0_Icc01 t x| ≤
      ∑ x ∈ evenSet, (p0_Icc01 t x - p x) * w0 x := by
    refine bathtub_linear_gap evenSet 10 h10E p (p0_Icc01 t) w0 (2 * (1 - t))
      (hmasses.1.trans hE0.symm) (fun x _ => hp0 x) (fun x _ => hp1 x) ?_
    intro x hx
    rw [hElist] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · left; refine ⟨by simp [p0_Icc01], ?_⟩; simp [w0, zVec, cubeBit, Fin.sum_univ_four, hm0.1, hm0.2.1, hm0.2.2.1, hm0.2.2.2.1]; linarith
    · left; refine ⟨by simp [p0_Icc01], ?_⟩; simp [w0, zVec, cubeBit, Fin.sum_univ_four, hm0.1, hm0.2.1, hm0.2.2.1, hm0.2.2.2.1]; linarith
    · right; refine ⟨by simp [p0_Icc01], ?_⟩; simp [w0, zVec, cubeBit, Fin.sum_univ_four, hm0.1, hm0.2.1, hm0.2.2.1, hm0.2.2.2.1]; linarith
    · right; refine ⟨by simp [p0_Icc01], ?_⟩; simp [w0, zVec, cubeBit, Fin.sum_univ_four, hm0.1, hm0.2.1, hm0.2.2.1, hm0.2.2.2.1]; linarith
    · right; refine ⟨by simp [p0_Icc01], ?_⟩; simp [w0, zVec, cubeBit, Fin.sum_univ_four, hm0.1, hm0.2.1, hm0.2.2.1, hm0.2.2.2.1]; linarith
    · right; refine ⟨by simp [p0_Icc01], ?_⟩; simp [w0, zVec, cubeBit, Fin.sum_univ_four, hm0.1, hm0.2.1, hm0.2.2.1, hm0.2.2.2.1]; linarith
    · right; refine ⟨by simp [p0_Icc01], ?_⟩; simp [w0, zVec, cubeBit, Fin.sum_univ_four, hm0.1, hm0.2.1, hm0.2.2.1, hm0.2.2.2.1]; linarith
  have hgapO : 2 * (1 - t) * ∑ x ∈ oddSet.erase 2, |p x - p0_Icc01 t x| ≤
      ∑ x ∈ oddSet, (p0_Icc01 t x - p x) * w0 x := by
    refine bathtub_linear_gap oddSet 2 h2O p (p0_Icc01 t) w0 (2 * (1 - t))
      (hmasses.2.trans hO0.symm) (fun x _ => hp0 x) (fun x _ => hp1 x) ?_
    intro x hx
    rw [hOlist] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · left; refine ⟨by simp [p0_Icc01], ?_⟩; simp [w0, zVec, cubeBit, Fin.sum_univ_four, hm0.1, hm0.2.1, hm0.2.2.1, hm0.2.2.2.1]; linarith
    · left; refine ⟨by simp [p0_Icc01], ?_⟩; simp [w0, zVec, cubeBit, Fin.sum_univ_four, hm0.1, hm0.2.1, hm0.2.2.1, hm0.2.2.2.1]; linarith
    · right; refine ⟨by simp [p0_Icc01], ?_⟩; simp [w0, zVec, cubeBit, Fin.sum_univ_four, hm0.1, hm0.2.1, hm0.2.2.1, hm0.2.2.2.1]; linarith
    · right; refine ⟨by simp [p0_Icc01], ?_⟩; simp [w0, zVec, cubeBit, Fin.sum_univ_four, hm0.1, hm0.2.1, hm0.2.2.1, hm0.2.2.2.1]; linarith
    · right; refine ⟨by simp [p0_Icc01], ?_⟩; simp [w0, zVec, cubeBit, Fin.sum_univ_four, hm0.1, hm0.2.1, hm0.2.2.1, hm0.2.2.2.1]; linarith
    · right; refine ⟨by simp [p0_Icc01], ?_⟩; simp [w0, zVec, cubeBit, Fin.sum_univ_four, hm0.1, hm0.2.1, hm0.2.2.1, hm0.2.2.2.1]; linarith
    · right; refine ⟨by simp [p0_Icc01], ?_⟩; simp [w0, zVec, cubeBit, Fin.sum_univ_four, hm0.1, hm0.2.1, hm0.2.2.1, hm0.2.2.2.1]; linarith
  have heta_split : etaDev p t =
      ∑ x ∈ evenSet.erase 10, |p x - p0_Icc01 t x| + ∑ x ∈ oddSet.erase 2, |p x - p0_Icc01 t x| := by
    unfold etaDev
    have hdisj : Disjoint (evenSet.erase 10) (oddSet.erase 2) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 : isEven x = true := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx1)).2
      have h2 : isEven x = false := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx2)).2
      rw [h1] at h2; cases h2
    have hunion : (evenSet.erase 10) ∪ (oddSet.erase 2) = (Finset.univ.erase (10 : Fin 16)).erase 2 := by
      ext x; fin_cases x <;> decide
    rw [← Finset.sum_union hdisj, hunion]
  have hid0 : ∑ x : Fin 16, (p0_Icc01 t x - p x) * w0 x =
      (35 + t ^ 2) - ∑ j : Fin 4, mag (p0_Icc01 t) j * mag p j := by
    rw [← hm0.2.2.2.2]
    simp only [w0, Finset.mul_sum]
    rw [Finset.sum_comm]
    unfold magNormSq mag
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => by ring
  have hgap_tot : 2 * (1 - t) * etaDev p t ≤
      (35 + t ^ 2) - ∑ j : Fin 4, mag (p0_Icc01 t) j * mag p j := by
    rw [← hid0, sum_even_odd, heta_split, mul_add]
    linarith
  have heta_nonneg : 0 ≤ etaDev p t := Finset.sum_nonneg fun x _ => abs_nonneg _
  constructor
  · nlinarith
  · linarith

/-- Helper: Cauchy-Schwarz `‖m‖² ≤ m · m⁰ → ‖m‖² ≤ ‖m⁰‖²`. -/
private lemma normSq_le_of_dot_ge (m m0 : Fin 4 → ℝ)
    (h : ∑ j : Fin 4, (m j) ^ 2 ≤ ∑ j : Fin 4, m0 j * m j) :
    ∑ j : Fin 4, (m j) ^ 2 ≤ ∑ j : Fin 4, (m0 j) ^ 2 := by
  have hsq : 0 ≤ ∑ j : Fin 4, (m0 j - m j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hexp : ∑ j : Fin 4, (m0 j - m j) ^ 2 =
      ∑ j : Fin 4, (m0 j) ^ 2 - 2 * ∑ j : Fin 4, m0 j * m j + ∑ j : Fin 4, (m j) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  linarith

/-- Canonical maximizing vertex on `[1, 3]` (Case A: `m₀ + m₃ ≥ m₁ + m₂`, fractional even `6`). -/
def p0_Icc13_A (t : ℝ) (x : Fin 16) : ℝ :=
  if x = 0 ∨ x = 12 ∨ x = 10 ∨ x = 8 then 1
  else if x = 6 then (t - 1) / 2
  else if x = 4 then (3 - t) / 2
  else 0

/-- Canonical maximizing vertex on `[1, 3]` (Case B: `m₁ + m₂ ≥ m₀ + m₃`, fractional even `9`, attains `33 + 3(t-2)²`). -/
def p0_Icc13_B (t : ℝ) (x : Fin 16) : ℝ :=
  if x = 0 ∨ x = 12 ∨ x = 10 ∨ x = 8 then 1
  else if x = 9 then (t - 1) / 2
  else if x = 4 then (3 - t) / 2
  else 0

/-- **Theorem 5 (Canonical `[1, 3]` envelope)**:
For any canonical diagonal `p` with `t = signedParity p ∈ [1, 3]`,
`‖m(p)‖² ≤ 33 + 3(t - 2)²`. -/
theorem canonical_diag_envelope_Icc13 (p : Fin 16 → ℝ)
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∀ x, p x ≤ 1)
    (hsum : ∑ x : Fin 16, p x = 5)
    (ht1 : 1 ≤ signedParity p) (ht3 : signedParity p ≤ 3)
    (hm01 : mag p 0 ≥ mag p 1) (hm12 : mag p 1 ≥ mag p 2) (hm23 : mag p 2 ≥ |mag p 3|) :
    magNormSq p ≤ 33 + 3 * (signedParity p - 2) ^ 2 := by
  set t := signedParity p
  have hmasses := even_odd_masses p hsum
  have hm3_lo : -mag p 2 ≤ mag p 3 := by linarith [neg_abs_le (mag p 3)]
  have hm3_hi : mag p 3 ≤ mag p 2 := by linarith [le_abs_self (mag p 3)]
  let wm : Fin 16 → ℝ := fun x => ∑ j : Fin 4, mag p j * zVec x j
  have h4O : (4 : Fin 16) ∈ oddSet := by decide
  have hOlist : oddSet.erase 4 = ({8, 2, 1, 14, 13, 11, 7} : Finset (Fin 16)) := by decide
  by_cases hcmp : mag p 0 + mag p 3 ≥ mag p 1 + mag p 2
  · have h6E : (6 : Fin 16) ∈ evenSet := by decide
    have hElist : evenSet.erase 6 = ({0, 12, 10, 9, 5, 3, 15} : Finset (Fin 16)) := by decide
    have hE0 : ∑ x ∈ evenSet, p0_Icc13_A t x = (5 + t) / 2 := by
      simp [evenSet, Finset.sum_filter, Fin.sum_univ_succ, isEven, cubeBit, p0_Icc13_A]; ring
    have hO0 : ∑ x ∈ oddSet, p0_Icc13_A t x = (5 - t) / 2 := by
      simp [oddSet, Finset.sum_filter, Fin.sum_univ_succ, isEven, cubeBit, p0_Icc13_A]; ring
    have hbatE : 0 ≤ ∑ x ∈ evenSet, (p0_Icc13_A t x - p x) * wm x := by
      have h := bathtub_linear_gap evenSet 6 h6E p (p0_Icc13_A t) wm 0
        (hmasses.1.trans hE0.symm) (fun x _ => hp0 x) (fun x _ => hp1 x) (by
          intro x hx
          rw [hElist] at hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · left; refine ⟨by simp [p0_Icc13_A], ?_⟩; simp [wm, zVec, cubeBit, Fin.sum_univ_four]; linarith
          · left; refine ⟨by simp [p0_Icc13_A], ?_⟩; simp [wm, zVec, cubeBit, Fin.sum_univ_four]; linarith
          · left; refine ⟨by simp [p0_Icc13_A], ?_⟩; simp [wm, zVec, cubeBit, Fin.sum_univ_four]; linarith
          · right; refine ⟨by simp [p0_Icc13_A], ?_⟩; simp [wm, zVec, cubeBit, Fin.sum_univ_four]; linarith
          · right; refine ⟨by simp [p0_Icc13_A], ?_⟩; simp [wm, zVec, cubeBit, Fin.sum_univ_four]; linarith
          · right; refine ⟨by simp [p0_Icc13_A], ?_⟩; simp [wm, zVec, cubeBit, Fin.sum_univ_four]; linarith
          · right; refine ⟨by simp [p0_Icc13_A], ?_⟩; simp [wm, zVec, cubeBit, Fin.sum_univ_four]; linarith)
      simpa using h
    have hbatO : 0 ≤ ∑ x ∈ oddSet, (p0_Icc13_A t x - p x) * wm x := by
      have h := bathtub_linear_gap oddSet 4 h4O p (p0_Icc13_A t) wm 0
        (hmasses.2.trans hO0.symm) (fun x _ => hp0 x) (fun x _ => hp1 x) (by
          intro x hx
          rw [hOlist] at hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · left; refine ⟨by simp [p0_Icc13_A], ?_⟩; simp [wm, zVec, cubeBit, Fin.sum_univ_four]; linarith
          · right; refine ⟨by simp [p0_Icc13_A], ?_⟩; simp [wm, zVec, cubeBit, Fin.sum_univ_four]; linarith
          · right; refine ⟨by simp [p0_Icc13_A], ?_⟩; simp [wm, zVec, cubeBit, Fin.sum_univ_four]; linarith
          · right; refine ⟨by simp [p0_Icc13_A], ?_⟩; simp [wm, zVec, cubeBit, Fin.sum_univ_four]; linarith
          · right; refine ⟨by simp [p0_Icc13_A], ?_⟩; simp [wm, zVec, cubeBit, Fin.sum_univ_four]; linarith
          · right; refine ⟨by simp [p0_Icc13_A], ?_⟩; simp [wm, zVec, cubeBit, Fin.sum_univ_four]; linarith
          · right; refine ⟨by simp [p0_Icc13_A], ?_⟩; simp [wm, zVec, cubeBit, Fin.sum_univ_four]; linarith)
      simpa using h
    have hdot : magNormSq p ≤ ∑ j : Fin 4, mag (p0_Icc13_A t) j * mag p j := by
      have htot : 0 ≤ ∑ x : Fin 16, (p0_Icc13_A t x - p x) * wm x := by
        rw [sum_even_odd]; linarith
      have hid : ∑ x : Fin 16, (p0_Icc13_A t x - p x) * wm x =
          (∑ j : Fin 4, mag (p0_Icc13_A t) j * mag p j) - magNormSq p := by
        simp only [wm, Finset.mul_sum]; rw [Finset.sum_comm]
        unfold magNormSq mag; rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul, sq, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => by ring
      linarith
    have hnorm := normSq_le_of_dot_ge (mag p) (mag (p0_Icc13_A t)) hdot
    have hval : magNormSq (p0_Icc13_A t) = 27 + (4 - t) ^ 2 := by
      have h0 : mag (p0_Icc13_A t) 0 = 5 := by simp [mag, Fin.sum_univ_succ, p0_Icc13_A, zVec, cubeBit]; ring
      have h1 : mag (p0_Icc13_A t) 1 = 4 - t := by simp [mag, Fin.sum_univ_succ, p0_Icc13_A, zVec, cubeBit]; ring
      have h2 : mag (p0_Icc13_A t) 2 = 1 := by simp [mag, Fin.sum_univ_succ, p0_Icc13_A, zVec, cubeBit]; ring
      have h3 : mag (p0_Icc13_A t) 3 = -1 := by simp [mag, Fin.sum_univ_succ, p0_Icc13_A, zVec, cubeBit]; ring
      simp [magNormSq, Fin.sum_univ_four, h0, h1, h2, h3]; ring
    change magNormSq p ≤ magNormSq (p0_Icc13_A t) at hnorm
    rw [hval] at hnorm
    nlinarith [sq_nonneg (t - 1)]
  · have hcmp' : mag p 0 + mag p 3 ≤ mag p 1 + mag p 2 := le_of_not_ge hcmp
    have h9E : (9 : Fin 16) ∈ evenSet := by decide
    have hElist : evenSet.erase 9 = ({0, 12, 10, 6, 5, 3, 15} : Finset (Fin 16)) := by decide
    have hE0 : ∑ x ∈ evenSet, p0_Icc13_B t x = (5 + t) / 2 := by
      simp [evenSet, Finset.sum_filter, Fin.sum_univ_succ, isEven, cubeBit, p0_Icc13_B]; ring
    have hO0 : ∑ x ∈ oddSet, p0_Icc13_B t x = (5 - t) / 2 := by
      simp [oddSet, Finset.sum_filter, Fin.sum_univ_succ, isEven, cubeBit, p0_Icc13_B]; ring
    have hbatE : 0 ≤ ∑ x ∈ evenSet, (p0_Icc13_B t x - p x) * wm x := by
      have h := bathtub_linear_gap evenSet 9 h9E p (p0_Icc13_B t) wm 0
        (hmasses.1.trans hE0.symm) (fun x _ => hp0 x) (fun x _ => hp1 x) (by
          intro x hx
          rw [hElist] at hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · left; refine ⟨by simp [p0_Icc13_B], ?_⟩; simp [wm, zVec, cubeBit, Fin.sum_univ_four]; linarith
          · left; refine ⟨by simp [p0_Icc13_B], ?_⟩; simp [wm, zVec, cubeBit, Fin.sum_univ_four]; linarith
          · left; refine ⟨by simp [p0_Icc13_B], ?_⟩; simp [wm, zVec, cubeBit, Fin.sum_univ_four]; linarith
          · right; refine ⟨by simp [p0_Icc13_B], ?_⟩; simp [wm, zVec, cubeBit, Fin.sum_univ_four]; linarith
          · right; refine ⟨by simp [p0_Icc13_B], ?_⟩; simp [wm, zVec, cubeBit, Fin.sum_univ_four]; linarith
          · right; refine ⟨by simp [p0_Icc13_B], ?_⟩; simp [wm, zVec, cubeBit, Fin.sum_univ_four]; linarith
          · right; refine ⟨by simp [p0_Icc13_B], ?_⟩; simp [wm, zVec, cubeBit, Fin.sum_univ_four]; linarith)
      simpa using h
    have hbatO : 0 ≤ ∑ x ∈ oddSet, (p0_Icc13_B t x - p x) * wm x := by
      have h := bathtub_linear_gap oddSet 4 h4O p (p0_Icc13_B t) wm 0
        (hmasses.2.trans hO0.symm) (fun x _ => hp0 x) (fun x _ => hp1 x) (by
          intro x hx
          rw [hOlist] at hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · left; refine ⟨by simp [p0_Icc13_B], ?_⟩; simp [wm, zVec, cubeBit, Fin.sum_univ_four]; linarith
          · right; refine ⟨by simp [p0_Icc13_B], ?_⟩; simp [wm, zVec, cubeBit, Fin.sum_univ_four]; linarith
          · right; refine ⟨by simp [p0_Icc13_B], ?_⟩; simp [wm, zVec, cubeBit, Fin.sum_univ_four]; linarith
          · right; refine ⟨by simp [p0_Icc13_B], ?_⟩; simp [wm, zVec, cubeBit, Fin.sum_univ_four]; linarith
          · right; refine ⟨by simp [p0_Icc13_B], ?_⟩; simp [wm, zVec, cubeBit, Fin.sum_univ_four]; linarith
          · right; refine ⟨by simp [p0_Icc13_B], ?_⟩; simp [wm, zVec, cubeBit, Fin.sum_univ_four]; linarith
          · right; refine ⟨by simp [p0_Icc13_B], ?_⟩; simp [wm, zVec, cubeBit, Fin.sum_univ_four]; linarith)
      simpa using h
    have hdot : magNormSq p ≤ ∑ j : Fin 4, mag (p0_Icc13_B t) j * mag p j := by
      have htot : 0 ≤ ∑ x : Fin 16, (p0_Icc13_B t x - p x) * wm x := by
        rw [sum_even_odd]; linarith
      have hid : ∑ x : Fin 16, (p0_Icc13_B t x - p x) * wm x =
          (∑ j : Fin 4, mag (p0_Icc13_B t) j * mag p j) - magNormSq p := by
        simp only [wm, Finset.mul_sum]; rw [Finset.sum_comm]
        unfold magNormSq mag; rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul, sq, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => by ring
      linarith
    have hnorm := normSq_le_of_dot_ge (mag p) (mag (p0_Icc13_B t)) hdot
    have hval : magNormSq (p0_Icc13_B t) = 33 + 3 * (t - 2) ^ 2 := by
      have h0 : mag (p0_Icc13_B t) 0 = 6 - t := by simp [mag, Fin.sum_univ_succ, p0_Icc13_B, zVec, cubeBit]; ring
      have h1 : mag (p0_Icc13_B t) 1 = 3 := by simp [mag, Fin.sum_univ_succ, p0_Icc13_B, zVec, cubeBit]; ring
      have h2 : mag (p0_Icc13_B t) 2 = t := by simp [mag, Fin.sum_univ_succ, p0_Icc13_B, zVec, cubeBit]; ring
      have h3 : mag (p0_Icc13_B t) 3 = -t := by simp [mag, Fin.sum_univ_succ, p0_Icc13_B, zVec, cubeBit]; ring
      simp [magNormSq, Fin.sum_univ_four, h0, h1, h2, h3]; ring
    change magNormSq p ≤ magNormSq (p0_Icc13_B t) at hnorm
    linarith

/-- Canonical maximizing vertex on `[3, 5]` (Case A: `m₀ + m₃ ≥ m₁ + m₂`, full `{0,12,10,6}`, fractional even `9`). -/
def p0_Icc35_A (t : ℝ) (x : Fin 16) : ℝ :=
  if x = 0 ∨ x = 12 ∨ x = 10 ∨ x = 6 then 1
  else if x = 9 then (t - 3) / 2
  else if x = 8 then (5 - t) / 2
  else 0

/-- Canonical maximizing vertex on `[3, 5]` (Case B: `m₁ + m₂ ≥ m₀ + m₃`, full `{0,12,10,9}`, fractional even `6`, attains envelope). -/
def p0_Icc35_B (t : ℝ) (x : Fin 16) : ℝ :=
  if x = 0 ∨ x = 12 ∨ x = 10 ∨ x = 9 then 1
  else if x = 6 then (t - 3) / 2
  else if x = 8 then (5 - t) / 2
  else 0

/-- **Theorem 6 (Canonical `[3, 5]` envelope)**:
For any canonical diagonal `p` with `t = signedParity p ∈ [3, 5]`,
`‖m(p)‖² ≤ 36 - 18(t - 3) + 3(t - 3)²`. -/
theorem canonical_diag_envelope_Icc35 (p : Fin 16 → ℝ)
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∀ x, p x ≤ 1)
    (hsum : ∑ x : Fin 16, p x = 5)
    (ht3 : 3 ≤ signedParity p) (ht5 : signedParity p ≤ 5)
    (hm01 : mag p 0 ≥ mag p 1) (hm12 : mag p 1 ≥ mag p 2) (hm23 : mag p 2 ≥ |mag p 3|) :
    magNormSq p ≤ 36 - 18 * (signedParity p - 3) + 3 * (signedParity p - 3) ^ 2 := by
  set t := signedParity p
  have hmasses := even_odd_masses p hsum
  have hm3_lo : -mag p 2 ≤ mag p 3 := by linarith [neg_abs_le (mag p 3)]
  have hm3_hi : mag p 3 ≤ mag p 2 := by linarith [le_abs_self (mag p 3)]
  let wm : Fin 16 → ℝ := fun x => ∑ j : Fin 4, mag p j * zVec x j
  have h8O : (8 : Fin 16) ∈ oddSet := by decide
  have hOlist : oddSet.erase 8 = ({4, 2, 1, 14, 13, 11, 7} : Finset (Fin 16)) := by decide
  by_cases hcmp : mag p 0 + mag p 3 ≥ mag p 1 + mag p 2
  · have h9E : (9 : Fin 16) ∈ evenSet := by decide
    have hElist : evenSet.erase 9 = ({0, 12, 10, 6, 5, 3, 15} : Finset (Fin 16)) := by decide
    have hE0 : ∑ x ∈ evenSet, p0_Icc35_A t x = (5 + t) / 2 := by
      simp [evenSet, Finset.sum_filter, Fin.sum_univ_succ, isEven, cubeBit, p0_Icc35_A]; ring
    have hO0 : ∑ x ∈ oddSet, p0_Icc35_A t x = (5 - t) / 2 := by
      simp [oddSet, Finset.sum_filter, Fin.sum_univ_succ, isEven, cubeBit, p0_Icc35_A]; ring
    have hbatE : 0 ≤ ∑ x ∈ evenSet, (p0_Icc35_A t x - p x) * wm x := by
      have h := bathtub_linear_gap evenSet 9 h9E p (p0_Icc35_A t) wm 0
        (hmasses.1.trans hE0.symm) (fun x _ => hp0 x) (fun x _ => hp1 x) (by
          intro x hx
          rw [hElist] at hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · left; refine ⟨by simp [p0_Icc35_A], ?_⟩; simp [wm, zVec, cubeBit, Fin.sum_univ_four]; linarith
          · left; refine ⟨by simp [p0_Icc35_A], ?_⟩; simp [wm, zVec, cubeBit, Fin.sum_univ_four]; linarith
          · left; refine ⟨by simp [p0_Icc35_A], ?_⟩; simp [wm, zVec, cubeBit, Fin.sum_univ_four]; linarith
          · left; refine ⟨by simp [p0_Icc35_A], ?_⟩; simp [wm, zVec, cubeBit, Fin.sum_univ_four]; linarith
          · right; refine ⟨by simp [p0_Icc35_A], ?_⟩; simp [wm, zVec, cubeBit, Fin.sum_univ_four]; linarith
          · right; refine ⟨by simp [p0_Icc35_A], ?_⟩; simp [wm, zVec, cubeBit, Fin.sum_univ_four]; linarith
          · right; refine ⟨by simp [p0_Icc35_A], ?_⟩; simp [wm, zVec, cubeBit, Fin.sum_univ_four]; linarith)
      simpa using h
    have hbatO : 0 ≤ ∑ x ∈ oddSet, (p0_Icc35_A t x - p x) * wm x := by
      have h := bathtub_linear_gap oddSet 8 h8O p (p0_Icc35_A t) wm 0
        (hmasses.2.trans hO0.symm) (fun x _ => hp0 x) (fun x _ => hp1 x) (by
          intro x hx
          rw [hOlist] at hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · right; refine ⟨by simp [p0_Icc35_A], ?_⟩; simp [wm, zVec, cubeBit, Fin.sum_univ_four]; linarith
          · right; refine ⟨by simp [p0_Icc35_A], ?_⟩; simp [wm, zVec, cubeBit, Fin.sum_univ_four]; linarith
          · right; refine ⟨by simp [p0_Icc35_A], ?_⟩; simp [wm, zVec, cubeBit, Fin.sum_univ_four]; linarith
          · right; refine ⟨by simp [p0_Icc35_A], ?_⟩; simp [wm, zVec, cubeBit, Fin.sum_univ_four]; linarith
          · right; refine ⟨by simp [p0_Icc35_A], ?_⟩; simp [wm, zVec, cubeBit, Fin.sum_univ_four]; linarith
          · right; refine ⟨by simp [p0_Icc35_A], ?_⟩; simp [wm, zVec, cubeBit, Fin.sum_univ_four]; linarith
          · right; refine ⟨by simp [p0_Icc35_A], ?_⟩; simp [wm, zVec, cubeBit, Fin.sum_univ_four]; linarith)
      simpa using h
    have hdot : magNormSq p ≤ ∑ j : Fin 4, mag (p0_Icc35_A t) j * mag p j := by
      have htot : 0 ≤ ∑ x : Fin 16, (p0_Icc35_A t x - p x) * wm x := by
        rw [sum_even_odd]; linarith
      have hid : ∑ x : Fin 16, (p0_Icc35_A t x - p x) * wm x =
          (∑ j : Fin 4, mag (p0_Icc35_A t) j * mag p j) - magNormSq p := by
        simp only [wm, Finset.mul_sum]; rw [Finset.sum_comm]
        unfold magNormSq mag; rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul, sq, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => by ring
      linarith
    have hnorm := normSq_le_of_dot_ge (mag p) (mag (p0_Icc35_A t)) hdot
    have hval : magNormSq (p0_Icc35_A t) = (8 - t) ^ 2 + 3 := by
      have h0 : mag (p0_Icc35_A t) 0 = 8 - t := by simp [mag, Fin.sum_univ_succ, p0_Icc35_A, zVec, cubeBit]; ring
      have h1 : mag (p0_Icc35_A t) 1 = 1 := by simp [mag, Fin.sum_univ_succ, p0_Icc35_A, zVec, cubeBit]; ring
      have h2 : mag (p0_Icc35_A t) 2 = 1 := by simp [mag, Fin.sum_univ_succ, p0_Icc35_A, zVec, cubeBit]; ring
      have h3 : mag (p0_Icc35_A t) 3 = -1 := by simp [mag, Fin.sum_univ_succ, p0_Icc35_A, zVec, cubeBit]; ring
      simp [magNormSq, Fin.sum_univ_four, h0, h1, h2, h3]; ring
    change magNormSq p ≤ magNormSq (p0_Icc35_A t) at hnorm
    rw [hval] at hnorm
    nlinarith [sq_nonneg (t - 5)]
  · have hcmp' : mag p 0 + mag p 3 ≤ mag p 1 + mag p 2 := le_of_not_ge hcmp
    have h6E : (6 : Fin 16) ∈ evenSet := by decide
    have hElist : evenSet.erase 6 = ({0, 12, 10, 9, 5, 3, 15} : Finset (Fin 16)) := by decide
    have hE0 : ∑ x ∈ evenSet, p0_Icc35_B t x = (5 + t) / 2 := by
      simp [evenSet, Finset.sum_filter, Fin.sum_univ_succ, isEven, cubeBit, p0_Icc35_B]; ring
    have hO0 : ∑ x ∈ oddSet, p0_Icc35_B t x = (5 - t) / 2 := by
      simp [oddSet, Finset.sum_filter, Fin.sum_univ_succ, isEven, cubeBit, p0_Icc35_B]; ring
    have hbatE : 0 ≤ ∑ x ∈ evenSet, (p0_Icc35_B t x - p x) * wm x := by
      have h := bathtub_linear_gap evenSet 6 h6E p (p0_Icc35_B t) wm 0
        (hmasses.1.trans hE0.symm) (fun x _ => hp0 x) (fun x _ => hp1 x) (by
          intro x hx
          rw [hElist] at hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · left; refine ⟨by simp [p0_Icc35_B], ?_⟩; simp [wm, zVec, cubeBit, Fin.sum_univ_four]; linarith
          · left; refine ⟨by simp [p0_Icc35_B], ?_⟩; simp [wm, zVec, cubeBit, Fin.sum_univ_four]; linarith
          · left; refine ⟨by simp [p0_Icc35_B], ?_⟩; simp [wm, zVec, cubeBit, Fin.sum_univ_four]; linarith
          · left; refine ⟨by simp [p0_Icc35_B], ?_⟩; simp [wm, zVec, cubeBit, Fin.sum_univ_four]; linarith
          · right; refine ⟨by simp [p0_Icc35_B], ?_⟩; simp [wm, zVec, cubeBit, Fin.sum_univ_four]; linarith
          · right; refine ⟨by simp [p0_Icc35_B], ?_⟩; simp [wm, zVec, cubeBit, Fin.sum_univ_four]; linarith
          · right; refine ⟨by simp [p0_Icc35_B], ?_⟩; simp [wm, zVec, cubeBit, Fin.sum_univ_four]; linarith)
      simpa using h
    have hbatO : 0 ≤ ∑ x ∈ oddSet, (p0_Icc35_B t x - p x) * wm x := by
      have h := bathtub_linear_gap oddSet 8 h8O p (p0_Icc35_B t) wm 0
        (hmasses.2.trans hO0.symm) (fun x _ => hp0 x) (fun x _ => hp1 x) (by
          intro x hx
          rw [hOlist] at hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · right; refine ⟨by simp [p0_Icc35_B], ?_⟩; simp [wm, zVec, cubeBit, Fin.sum_univ_four]; linarith
          · right; refine ⟨by simp [p0_Icc35_B], ?_⟩; simp [wm, zVec, cubeBit, Fin.sum_univ_four]; linarith
          · right; refine ⟨by simp [p0_Icc35_B], ?_⟩; simp [wm, zVec, cubeBit, Fin.sum_univ_four]; linarith
          · right; refine ⟨by simp [p0_Icc35_B], ?_⟩; simp [wm, zVec, cubeBit, Fin.sum_univ_four]; linarith
          · right; refine ⟨by simp [p0_Icc35_B], ?_⟩; simp [wm, zVec, cubeBit, Fin.sum_univ_four]; linarith
          · right; refine ⟨by simp [p0_Icc35_B], ?_⟩; simp [wm, zVec, cubeBit, Fin.sum_univ_four]; linarith
          · right; refine ⟨by simp [p0_Icc35_B], ?_⟩; simp [wm, zVec, cubeBit, Fin.sum_univ_four]; linarith)
      simpa using h
    have hdot : magNormSq p ≤ ∑ j : Fin 4, mag (p0_Icc35_B t) j * mag p j := by
      have htot : 0 ≤ ∑ x : Fin 16, (p0_Icc35_B t x - p x) * wm x := by
        rw [sum_even_odd]; linarith
      have hid : ∑ x : Fin 16, (p0_Icc35_B t x - p x) * wm x =
          (∑ j : Fin 4, mag (p0_Icc35_B t) j * mag p j) - magNormSq p := by
        simp only [wm, Finset.mul_sum]; rw [Finset.sum_comm]
        unfold magNormSq mag; rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul, sq, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => by ring
      linarith
    have hnorm := normSq_le_of_dot_ge (mag p) (mag (p0_Icc35_B t)) hdot
    have hval : magNormSq (p0_Icc35_B t) = 36 - 18 * (t - 3) + 3 * (t - 3) ^ 2 := by
      have h0 : mag (p0_Icc35_B t) 0 = 3 := by simp [mag, Fin.sum_univ_succ, p0_Icc35_B, zVec, cubeBit]; ring
      have h1 : mag (p0_Icc35_B t) 1 = 6 - t := by simp [mag, Fin.sum_univ_succ, p0_Icc35_B, zVec, cubeBit]; ring
      have h2 : mag (p0_Icc35_B t) 2 = 6 - t := by simp [mag, Fin.sum_univ_succ, p0_Icc35_B, zVec, cubeBit]; ring
      have h3 : mag (p0_Icc35_B t) 3 = t - 6 := by simp [mag, Fin.sum_univ_succ, p0_Icc35_B, zVec, cubeBit]; ring
      simp [magNormSq, Fin.sum_univ_four, h0, h1, h2, h3]; ring
    change magNormSq p ≤ magNormSq (p0_Icc35_B t) at hnorm
    linarith

/-- **Theorem 7 (Paper Theorem 1 — Universal diagonal parity envelope upper bound)**:
For ANY `p : Fin 16 → ℝ` with `0 ≤ p_x ≤ 1` and `∑_x p_x = 5`, setting `t = |signedParity p|`,
we have `t ∈ [0, 5]` and `‖m(p)‖² ≤ diagEnvelope t`. -/
theorem thm_diag_parity_envelope_upper (p : Fin 16 → ℝ)
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∀ x, p x ≤ 1)
    (hsum : ∑ x : Fin 16, p x = 5) :
    let t := |signedParity p|
    0 ≤ t ∧ t ≤ 5 ∧ magNormSq p ≤ diagEnvelope t := by
  obtain ⟨π, c, hpar, hnorm, hm01, hm12, hm23⟩ := exists_cube_symm_canonical p
  set p' : Fin 16 → ℝ := fun y => p (cubeAction π c y)
  have hp'0 : ∀ y, 0 ≤ p' y := fun y => hp0 _
  have hp'1 : ∀ y, p' y ≤ 1 := fun y => hp1 _
  have hsum' : ∑ y : Fin 16, p' y = 5 := by
    rw [Equiv.sum_comp (cubeAction π c) p]; exact hsum
  set t := |signedParity p|
  have ht0 : 0 ≤ t := abs_nonneg _
  have ht5 : t ≤ 5 := by
    have hle : signedParity p' ≤ ∑ y : Fin 16, p' y := by
      unfold signedParity
      refine Finset.sum_le_sum fun y _ => ?_
      rw [paritySign_eq_ite]
      split_ifs <;> linarith [hp'0 y]
    linarith
  refine ⟨ht0, ht5, ?_⟩
  rw [← hnorm, ← hpar]
  unfold diagEnvelope
  split_ifs with h1 h3
  · exact (canonical_diag_envelope_Icc01 p' hp'0 hp'1 hsum' (by linarith) h1 hm01 hm12 hm23).1
  · exact canonical_diag_envelope_Icc13 p' hp'0 hp'1 hsum' (by linarith) h3 hm01 hm12 hm23
  · exact canonical_diag_envelope_Icc35 p' hp'0 hp'1 hsum' (by linarith) (by linarith) hm01 hm12 hm23

/-- **Theorem 8 (Paper Theorem 1 — Exact attainment of `diagEnvelope t`)**:
For every `t ∈ [0, 5]`, there exists a diagonal contraction `p : Fin 16 → ℝ` with
`0 ≤ p_x ≤ 1`, `∑_x p_x = 5`, `signedParity p = t`, and `‖m(p)‖² = diagEnvelope t`. -/
theorem thm_diag_parity_envelope_attained {t : ℝ} (ht0 : 0 ≤ t) (ht5 : t ≤ 5) :
    ∃ p : Fin 16 → ℝ,
      (∀ x, 0 ≤ p x) ∧ (∀ x, p x ≤ 1) ∧
      ∑ x : Fin 16, p x = 5 ∧ signedParity p = t ∧ magNormSq p = diagEnvelope t := by
  unfold diagEnvelope
  split_ifs with h1 h3
  · refine ⟨p0_Icc01 t, ?_, ?_, ?_, ?_, (mag_p0_Icc01 t).2.2.2.2⟩
    · intro x; fin_cases x <;> simp [p0_Icc01] <;> linarith
    · intro x; fin_cases x <;> simp [p0_Icc01] <;> linarith
    · simp [Fin.sum_univ_succ, p0_Icc01]; ring
    · simp [signedParity, Fin.sum_univ_succ, paritySign, zVec, cubeBit, Fin.prod_univ_four, p0_Icc01]; ring
  · refine ⟨p0_Icc13_B t, ?_, ?_, ?_, ?_, ?_⟩
    · intro x; fin_cases x <;> simp [p0_Icc13_B] <;> linarith
    · intro x; fin_cases x <;> simp [p0_Icc13_B] <;> linarith
    · simp [Fin.sum_univ_succ, p0_Icc13_B]; ring
    · simp [signedParity, Fin.sum_univ_succ, paritySign, zVec, cubeBit, Fin.prod_univ_four, p0_Icc13_B]; ring
    · have h0 : mag (p0_Icc13_B t) 0 = 6 - t := by simp [mag, Fin.sum_univ_succ, p0_Icc13_B, zVec, cubeBit]; ring
      have h1' : mag (p0_Icc13_B t) 1 = 3 := by simp [mag, Fin.sum_univ_succ, p0_Icc13_B, zVec, cubeBit]; ring
      have h2 : mag (p0_Icc13_B t) 2 = t := by simp [mag, Fin.sum_univ_succ, p0_Icc13_B, zVec, cubeBit]; ring
      have h3' : mag (p0_Icc13_B t) 3 = -t := by simp [mag, Fin.sum_univ_succ, p0_Icc13_B, zVec, cubeBit]; ring
      simp [magNormSq, Fin.sum_univ_four, h0, h1', h2, h3']; ring
  · refine ⟨p0_Icc35_B t, ?_, ?_, ?_, ?_, ?_⟩
    · intro x; fin_cases x <;> simp [p0_Icc35_B] <;> linarith
    · intro x; fin_cases x <;> simp [p0_Icc35_B] <;> linarith
    · simp [Fin.sum_univ_succ, p0_Icc35_B]; ring
    · simp [signedParity, Fin.sum_univ_succ, paritySign, zVec, cubeBit, Fin.prod_univ_four, p0_Icc35_B]; ring
    · have h0 : mag (p0_Icc35_B t) 0 = 3 := by simp [mag, Fin.sum_univ_succ, p0_Icc35_B, zVec, cubeBit]; ring
      have h1' : mag (p0_Icc35_B t) 1 = 6 - t := by simp [mag, Fin.sum_univ_succ, p0_Icc35_B, zVec, cubeBit]; ring
      have h2 : mag (p0_Icc35_B t) 2 = 6 - t := by simp [mag, Fin.sum_univ_succ, p0_Icc35_B, zVec, cubeBit]; ring
      have h3' : mag (p0_Icc35_B t) 3 = t - 6 := by simp [mag, Fin.sum_univ_succ, p0_Icc35_B, zVec, cubeBit]; ring
      simp [magNormSq, Fin.sum_univ_four, h0, h1', h2, h3']; ring

/-! ## Section 4: Aligned rank-five orthoprojector rigidity deficit (Theorem 2) -/

/-- Helper: `z * star z = (Complex.normSq z : ℂ)`. -/
private lemma complex_mul_star (z : ℂ) : z * star z = (Complex.normSq z : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj]

/-- Helper: for any orthoprojector `Q` (`Qᴴ = Q`, `Q * Q = Q`), `‖Q x y‖ ≤ ((Q x x).re + (Q y y).re) / 2`. -/
private lemma orthoProj_offdiag_le_avg (Q : Matrix (Fin 16) (Fin 16) ℂ)
    (hH : Qᴴ = Q) (hQ2 : Q * Q = Q) (x y : Fin 16) :
    ‖Q x y‖ ≤ ((Q x x).re + (Q y y).re) / 2 := by
  by_cases h0 : Q x y = 0
  · rw [h0, norm_zero]
    have hdiag : ∀ z : Fin 16, 0 ≤ (Q z z).re := by
      intro z
      have hz := congr_fun (congr_fun hQ2 z) z
      rw [Matrix.mul_apply] at hz
      have hre := congrArg Complex.re hz.symm
      rw [Complex.re_sum] at hre
      rw [hre]
      refine Finset.sum_nonneg fun w _ => ?_
      have hsym : Q w z = star (Q z w) :=
        (by simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hH w) z : star (Q z w) = Q w z).symm
      rw [hsym, complex_mul_star]
      simpa using Complex.normSq_nonneg (Q z w)
    linarith [hdiag x, hdiag y]
  · have hpos : 0 < ‖Q x y‖ := norm_pos_iff.mpr h0
    let b : ℂ := -(star (Q x y) / (‖Q x y‖ : ℂ))
    have hb_norm : ‖b‖ = 1 := by
      simp [b, Complex.norm_real, div_self (ne_of_gt hpos)]
    have hb_sq : star b * b = 1 := by
      rw [mul_comm, complex_mul_star, Complex.normSq_eq_norm_sq, hb_norm]
      norm_num
    have hb_mul : b * Q x y = -(‖Q x y‖ : ℂ) := by
      have hne : (‖Q x y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)
      calc b * Q x y = -(Q x y * star (Q x y) / (‖Q x y‖ : ℂ)) := by ring
        _ = -((Complex.normSq (Q x y) : ℂ) / (‖Q x y‖ : ℂ)) := by rw [complex_mul_star]
        _ = -(((‖Q x y‖ : ℂ) * (‖Q x y‖ : ℂ)) / (‖Q x y‖ : ℂ)) := by
            rw [Complex.normSq_eq_norm_sq]; push_cast; ring
        _ = -(‖Q x y‖ : ℂ) := by field_simp [hne]
    let v : Fin 16 → ℂ := fun z => (if z = x then 1 else 0) + (if z = y then b else 0)
    have hpsd : 0 ≤ (dotProduct (star v) (Q.mulVec v)).re := by
      have hid : dotProduct (star v) (Q.mulVec v) = ∑ z : Fin 16, star ((Q.mulVec v) z) * (Q.mulVec v) z := by
        have h1 : dotProduct (star v) ((Qᴴ * Q).mulVec v) =
            ∑ z : Fin 16, star ((Q.mulVec v) z) * (Q.mulVec v) z := by
          simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Pi.star_apply, star_sum, star_mul']
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          trans (∑ i : Fin 16, ∑ k : Fin 16, ∑ j : Fin 16, star (v i) * (star (Q k i) * Q k j * v j))
          · refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [hH, hQ2] at h1
        exact h1
      rw [hid, Complex.re_sum]
      refine Finset.sum_nonneg fun z _ => ?_
      rw [mul_comm, complex_mul_star]
      simpa using Complex.normSq_nonneg ((Q.mulVec v) z)
    have hexp : dotProduct (star v) (Q.mulVec v) =
        Q x x + (star b * b) * Q y y + b * Q x y + star b * Q y x := by
      have hvy : ∀ z, v z = (if z = x then 1 else 0) + (if z = y then b else 0) := fun _ => rfl
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, hvy, star_add, mul_add, add_mul,
        Finset.sum_add_distrib]
      have hstar_ite1 : ∀ i : Fin 16, star (if i = x then (1 : ℂ) else 0) = if i = x then 1 else 0 := by
        intro i; split_ifs <;> simp
      have hstar_ite2 : ∀ i : Fin 16, star (if i = y then b else 0) = if i = y then star b else 0 := by
        intro i; split_ifs <;> simp
      simp_rw [hstar_ite1, hstar_ite2]
      have hx1 : ∑ i : Fin 16, (if i = x then (1 : ℂ) else 0) * (∑ j : Fin 16, Q i j * if j = x then 1 else 0) = Q x x := by
        simp
      have hx2 : ∑ i : Fin 16, (if i = x then (1 : ℂ) else 0) * (∑ j : Fin 16, Q i j * if j = y then b else 0) = Q x y * b := by
        simp
      have hy1 : ∑ i : Fin 16, (if i = y then star b else 0) * (∑ j : Fin 16, Q i j * if j = x then 1 else 0) = star b * Q y x := by
        simp
      have hy2 : ∑ i : Fin 16, (if i = y then star b else 0) * (∑ j : Fin 16, Q i j * if j = y then b else 0) = star b * (Q y y * b) := by
        simp
      rw [hx1, hx2, hy1, hy2]
      ring
    have hsym : Q y x = star (Q x y) :=
      (by simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hH y) x : star (Q x y) = Q y x).symm
    have hsb_mul : star b * Q y x = -(‖Q x y‖ : ℂ) := by
      have h1 : star (b * Q x y) = star (-(‖Q x y‖ : ℂ)) := congrArg star hb_mul
      rw [star_mul', mul_comm (star (Q x y))] at h1
      rw [hsym, h1]
      simp
    rw [hexp, hb_sq, one_mul, hb_mul, hsb_mul] at hpsd
    simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re] at hpsd
    linarith

/-- **Theorem 9 (Orthoprojector entry bounds and row equations)**:
For any `16 × 16` complex orthoprojector `P` (`Pᴴ = P`, `P * P = P`), writing `p x = (P x x).re`:
1. `(P x x).im = 0` and `0 ≤ p x ≤ 1` for every `x`,
2. for `x ≠ y`, `‖P x y‖ ≤ (p x + p y) / 2` and `‖P x y‖ ≤ ((1 - p x) + (1 - p y)) / 2`,
3. for every `x`, `∑_{y ≠ x} ‖P x y‖² = p x * (1 - p x)`. -/
theorem projector_entry_bounds_and_row_eq (P : Matrix (Fin 16) (Fin 16) ℂ)
    (hH : Pᴴ = P) (hP2 : P * P = P) :
    let p : Fin 16 → ℝ := fun x => (P x x).re
    (∀ x, (P x x).im = 0 ∧ 0 ≤ p x ∧ p x ≤ 1) ∧
    (∀ x y, x ≠ y → ‖P x y‖ ≤ (p x + p y) / 2 ∧ ‖P x y‖ ≤ ((1 - p x) + (1 - p y)) / 2) ∧
    (∀ x, ∑ y ∈ Finset.univ.erase x, ‖P x y‖ ^ 2 = p x * (1 - p x)) := by
  dsimp only
  have hrow : ∀ x : Fin 16, (P x x).im = 0 ∧
      ∑ y ∈ Finset.univ.erase x, ‖P x y‖ ^ 2 = (P x x).re * (1 - (P x x).re) := by
    intro x
    have hx := congr_fun (congr_fun hP2 x) x
    rw [Matrix.mul_apply] at hx
    have hterm : ∀ y : Fin 16, P x y * P y x = (Complex.normSq (P x y) : ℂ) := by
      intro y
      have hsym : P y x = star (P x y) :=
        (by simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hH y) x : star (P x y) = P y x).symm
      rw [hsym, complex_mul_star]
    simp_rw [hterm] at hx
    have him : (P x x).im = 0 := by
      have := congrArg Complex.im hx.symm
      simpa using this
    have hre : (P x x).re = ∑ y : Fin 16, ‖P x y‖ ^ 2 := by
      have := congrArg Complex.re hx.symm
      rw [Complex.re_sum] at this
      simp only [Complex.ofReal_re, Complex.normSq_eq_norm_sq] at this
      exact this
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)] at hre
    have hxx : ‖P x x‖ ^ 2 = (P x x).re ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, him]; ring
    rw [hxx] at hre
    exact ⟨him, by linarith⟩
  refine ⟨?_, ?_, fun x => (hrow x).2⟩
  · intro x
    have h1 := hrow x
    have hnn : 0 ≤ (P x x).re * (1 - (P x x).re) := by
      rw [← h1.2]; exact Finset.sum_nonneg fun y _ => sq_nonneg _
    exact ⟨h1.1, by nlinarith, by nlinarith⟩
  · intro x y hxy
    refine ⟨orthoProj_offdiag_le_avg P hH hP2 x y, ?_⟩
    let Q : Matrix (Fin 16) (Fin 16) ℂ := 1 - P
    have hQH : Qᴴ = Q := by simp [Q, Matrix.conjTranspose_sub, hH]
    have hQ2 : Q * Q = Q := by simp [Q, mul_sub, sub_mul, hP2]
    have hQxy : Q x y = -P x y := by simp [Q, hxy]
    have hQxx : (Q x x).re = 1 - (P x x).re := by simp [Q]
    have hQyy : (Q y y).re = 1 - (P y y).re := by simp [Q]
    have hb := orthoProj_offdiag_le_avg Q hQH hQ2 x y
    rw [hQxy, norm_neg, hQxx, hQyy] at hb
    exact hb

/-- **Theorem 10 (Transverse cancellation and quadratic row-equation deficit, Eq. (4))**:
For any canonical rank-five orthoprojector `P` (`Pᴴ = P`, `P * P = P`, `Tr P = 5`,
`HasZeroTransverseTraces P`) with `t = signedParity p ∈ [0, 1]`, writing `η = etaDev p t`:
1. `‖P 2 10‖ ≤ η / 2` (from transverse cancellation along bit 3),
2. `(1 - t²) / 2 ≤ (1 + t) η + (3/2) η²` (Eq. (4)). -/
theorem transverse_cancellation_and_row_deficit (P : Matrix (Fin 16) (Fin 16) ℂ)
    (hH : Pᴴ = P) (hP2 : P * P = P) (hTr : Matrix.trace P = 5)
    (hTrans : HasZeroTransverseTraces P)
    (ht0 : 0 ≤ signedParity (fun x => (P x x).re))
    (ht1 : signedParity (fun x => (P x x).re) ≤ 1) :
    let p : Fin 16 → ℝ := fun x => (P x x).re
    let t := signedParity p
    ‖P 2 10‖ ≤ etaDev p t / 2 ∧
    (1 - t ^ 2) / 2 ≤ (1 + t) * etaDev p t + (3 / 2) * (etaDev p t) ^ 2 := by
  set p : Fin 16 → ℝ := fun x => (P x x).re
  set t := signedParity p
  have hbasic := projector_entry_bounds_and_row_eq P hH hP2
  have hp0 : ∀ x, 0 ≤ p x := fun x => (hbasic.1 x).2.1
  have hp1 : ∀ x, p x ≤ 1 := fun x => (hbasic.1 x).2.2
  have hsum : ∑ x : Fin 16, p x = 5 := by
    have hre := congrArg Complex.re hTr
    rw [Matrix.trace, Complex.re_sum] at hre
    simpa [Matrix.diag_apply, p] using hre
  -- Step 1: Transverse cancellation along bit 3 gives `‖P 2 10‖ ≤ η / 2`.
  have hbit3 := hTrans 3
  have h2mem : (2 : Fin 16) ∈ Finset.univ.filter (fun x : Fin 16 => cubeBit x 3 = false) := by decide
  have hflip2 : flipBit 2 3 = 10 := by decide
  have hP2_10_eq : P 2 10 = -(∑ x ∈ (Finset.univ.filter (fun x : Fin 16 => cubeBit x 3 = false)).erase 2,
      P x (flipBit x 3)) := by
    rw [← Finset.add_sum_erase _ _ h2mem, hflip2] at hbit3
    exact eq_neg_of_add_eq_zero_left hbit3
  have hS7 : (Finset.univ.filter (fun x : Fin 16 => cubeBit x 3 = false)).erase 2 =
      ({0, 1, 3, 4, 5, 6, 7} : Finset (Fin 16)) := by decide
  have hnorm_P2_10 : ‖P 2 10‖ ≤ etaDev p t / 2 := by
    rw [hP2_10_eq, norm_neg]
    calc ‖∑ x ∈ (Finset.univ.filter (fun x : Fin 16 => cubeBit x 3 = false)).erase 2, P x (flipBit x 3)‖
        ≤ ∑ x ∈ (Finset.univ.filter (fun x : Fin 16 => cubeBit x 3 = false)).erase 2, ‖P x (flipBit x 3)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ x ∈ (Finset.univ.filter (fun x : Fin 16 => cubeBit x 3 = false)).erase 2,
          (|p x - p0_Icc01 t x| + |p (flipBit x 3) - p0_Icc01 t (flipBit x 3)|) / 2 := by
            refine Finset.sum_le_sum fun x hx => ?_
            rw [hS7] at hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · have hf : flipBit 0 3 = 8 := by decide
              rw [hf]
              have hb := (hbasic.2.1 0 8 (by decide)).2
              simp only [p0_Icc01, true_or, or_true, ↓reduceIte]
              rw [abs_of_nonpos (by linarith [hp1 0]), abs_of_nonpos (by linarith [hp1 8])]
              linarith
            · have hf : flipBit 1 3 = 9 := by decide
              rw [hf]
              have hb := (hbasic.2.1 1 9 (by decide)).1
              have h1 : p0_Icc01 t 1 = 0 := by simp [p0_Icc01]
              have h9 : p0_Icc01 t 9 = 0 := by simp [p0_Icc01]
              rw [h1, h9, sub_zero, sub_zero, abs_of_nonneg (hp0 1), abs_of_nonneg (hp0 9)]
              exact hb
            · have hf : flipBit 3 3 = 11 := by decide
              rw [hf]
              have hb := (hbasic.2.1 3 11 (by decide)).1
              have h3 : p0_Icc01 t 3 = 0 := by simp [p0_Icc01]
              have h11 : p0_Icc01 t 11 = 0 := by simp [p0_Icc01]
              rw [h3, h11, sub_zero, sub_zero, abs_of_nonneg (hp0 3), abs_of_nonneg (hp0 11)]
              exact hb
            · have hf : flipBit 4 3 = 12 := by decide
              rw [hf]
              have hb := (hbasic.2.1 4 12 (by decide)).2
              have h4 : p0_Icc01 t 4 = 1 := by simp [p0_Icc01]
              have h12 : p0_Icc01 t 12 = 1 := by simp [p0_Icc01]
              rw [h4, h12, abs_of_nonpos (by linarith [hp1 4]), abs_of_nonpos (by linarith [hp1 12])]
              linarith
            · have hf : flipBit 5 3 = 13 := by decide
              rw [hf]
              have hb := (hbasic.2.1 5 13 (by decide)).1
              have h5 : p0_Icc01 t 5 = 0 := by simp [p0_Icc01]
              have h13 : p0_Icc01 t 13 = 0 := by simp [p0_Icc01]
              rw [h5, h13, sub_zero, sub_zero, abs_of_nonneg (hp0 5), abs_of_nonneg (hp0 13)]
              exact hb
            · have hf : flipBit 6 3 = 14 := by decide
              rw [hf]
              have hb := (hbasic.2.1 6 14 (by decide)).1
              have h6 : p0_Icc01 t 6 = 0 := by simp [p0_Icc01]
              have h14 : p0_Icc01 t 14 = 0 := by simp [p0_Icc01]
              rw [h6, h14, sub_zero, sub_zero, abs_of_nonneg (hp0 6), abs_of_nonneg (hp0 14)]
              exact hb
            · have hf : flipBit 7 3 = 15 := by decide
              rw [hf]
              have hb := (hbasic.2.1 7 15 (by decide)).1
              have h7 : p0_Icc01 t 7 = 0 := by simp [p0_Icc01]
              have h15 : p0_Icc01 t 15 = 0 := by simp [p0_Icc01]
              rw [h7, h15, sub_zero, sub_zero, abs_of_nonneg (hp0 7), abs_of_nonneg (hp0 15)]
              exact hb
      _ = etaDev p t / 2 := by
            simp only [etaDev]
            have h2 : (Finset.univ.erase (10 : Fin 16)).erase 2 =
                ({0, 1, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15} : Finset (Fin 16)) := by decide
            rw [hS7, h2]
            simp [flipBit, ofBits, cubeBit]
            ring
  -- Step 2: Row equations at `2` and `10` give `p 2 (1 - p 2) + p 10 (1 - p 10) ≤ η²/2 + η`.
  have hrow_sum : p 2 * (1 - p 2) + p 10 * (1 - p 10) ≤ (etaDev p t) ^ 2 / 2 + etaDev p t := by
    have hr2 := hbasic.2.2 2
    have hr10 := hbasic.2.2 10
    have h10_in : (10 : Fin 16) ∈ Finset.univ.erase (2 : Fin 16) := by decide
    have h2_in : (2 : Fin 16) ∈ Finset.univ.erase (10 : Fin 16) := by decide
    rw [← Finset.add_sum_erase _ _ h10_in] at hr2
    rw [← Finset.add_sum_erase _ _ h2_in] at hr10
    have hsym210 : ‖P 10 2‖ = ‖P 2 10‖ := by
      have hs : P 10 2 = star (P 2 10) :=
        (by simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hH 10) 2 : star (P 2 10) = P 10 2).symm
      rw [hs, norm_star]
    have hset_eq : (Finset.univ.erase (2 : Fin 16)).erase 10 =
        (Finset.univ.erase (10 : Fin 16)).erase 2 := by decide
    rw [hset_eq] at hr2
    have hrest : ∑ y ∈ (Finset.univ.erase (10 : Fin 16)).erase 2, (‖P 2 y‖ ^ 2 + ‖P 10 y‖ ^ 2) ≤
        etaDev p t := by
      unfold etaDev
      refine Finset.sum_le_sum fun y hy => ?_
      have hy2 : y ≠ 2 := (Finset.mem_erase.mp hy).1
      have hy10 : y ≠ 10 := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
      have hry := hbasic.2.2 y
      have h2_in_y : (2 : Fin 16) ∈ Finset.univ.erase y := Finset.mem_erase.mpr ⟨hy2.symm, Finset.mem_univ _⟩
      have h10_in_y : (10 : Fin 16) ∈ (Finset.univ.erase y).erase 2 :=
        Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨hy10.symm, Finset.mem_univ _⟩⟩
      have hle_row : ‖P y 2‖ ^ 2 + ‖P y 10‖ ^ 2 ≤ p y * (1 - p y) := by
        rw [← hry, ← Finset.add_sum_erase _ _ h2_in_y, ← Finset.add_sum_erase _ _ h10_in_y]
        have hnn : 0 ≤ ∑ z ∈ ((Finset.univ.erase y).erase 2).erase 10, ‖P y z‖ ^ 2 :=
          Finset.sum_nonneg fun z _ => sq_nonneg _
        linarith
      have hs2 : ‖P 2 y‖ = ‖P y 2‖ := by
        have hs : P 2 y = star (P y 2) :=
          (by simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hH 2) y : star (P y 2) = P 2 y).symm
        rw [hs, norm_star]
      have hs10 : ‖P 10 y‖ = ‖P y 10‖ := by
        have hs : P 10 y = star (P y 10) :=
          (by simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hH 10) y : star (P y 10) = P 10 y).symm
        rw [hs, norm_star]
      rw [hs2, hs10]
      have hpy_le : p y * (1 - p y) ≤ |p y - p0_Icc01 t y| := by
        have hval : p0_Icc01 t y = 0 ∨ p0_Icc01 t y = 1 := by
          unfold p0_Icc01
          split_ifs with h1 h2 h3
          · right; rfl
          · exact absurd h2 hy10
          · exact absurd h3 hy2
          · left; rfl
        rcases hval with h0 | h1
        · rw [h0, sub_zero, abs_of_nonneg (hp0 y)]
          nlinarith [hp0 y, hp1 y]
        · rw [h1, abs_of_nonpos (by linarith [hp1 y])]
          nlinarith [hp0 y, hp1 y]
      linarith
    have hsq210 : ‖P 2 10‖ ^ 2 ≤ (etaDev p t / 2) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_P2_10 2
    rw [Finset.sum_add_distrib] at hrest
    nlinarith
  -- Step 3: Expand `p 2 (1 - p 2) + p 10 (1 - p 10)` around `((1-t)/2, (1+t)/2)`.
  have hmasses := even_odd_masses p hsum
  have hE0 : ∑ x ∈ evenSet, p0_Icc01 t x = (5 + t) / 2 := by
    simp [evenSet, Finset.sum_filter, Fin.sum_univ_succ, isEven, cubeBit, p0_Icc01]; ring
  have hO0 : ∑ x ∈ oddSet, p0_Icc01 t x = (5 - t) / 2 := by
    simp [oddSet, Finset.sum_filter, Fin.sum_univ_succ, isEven, cubeBit, p0_Icc01]; ring
  have h10E : (10 : Fin 16) ∈ evenSet := by decide
  have h2O : (2 : Fin 16) ∈ oddSet := by decide
  set δe : ℝ := p 10 - (1 + t) / 2
  set δo : ℝ := p 2 - (1 - t) / 2
  have hδe_abs : |δe| ≤ ∑ x ∈ evenSet.erase 10, |p x - p0_Icc01 t x| := by
    have hdiff : ∑ x ∈ evenSet, (p x - p0_Icc01 t x) = 0 := by
      rw [Finset.sum_sub_distrib, hmasses.1, hE0, sub_self]
    rw [← Finset.add_sum_erase _ _ h10E] at hdiff
    have hp010 : p0_Icc01 t 10 = (1 + t) / 2 := by simp [p0_Icc01]
    have heq : δe = -(∑ x ∈ evenSet.erase 10, (p x - p0_Icc01 t x)) := by
      rw [hp010] at hdiff; linarith
    rw [heq, abs_neg]
    exact Finset.abs_sum_le_sum_abs _ _
  have hδo_abs : |δo| ≤ ∑ x ∈ oddSet.erase 2, |p x - p0_Icc01 t x| := by
    have hdiff : ∑ x ∈ oddSet, (p x - p0_Icc01 t x) = 0 := by
      rw [Finset.sum_sub_distrib, hmasses.2, hO0, sub_self]
    rw [← Finset.add_sum_erase _ _ h2O] at hdiff
    have hp02 : p0_Icc01 t 2 = (1 - t) / 2 := by simp [p0_Icc01]
    have heq : δo = -(∑ x ∈ oddSet.erase 2, (p x - p0_Icc01 t x)) := by
      rw [hp02] at hdiff; linarith
    rw [heq, abs_neg]
    exact Finset.abs_sum_le_sum_abs _ _
  have heta_split : etaDev p t =
      ∑ x ∈ evenSet.erase 10, |p x - p0_Icc01 t x| + ∑ x ∈ oddSet.erase 2, |p x - p0_Icc01 t x| := by
    unfold etaDev
    have hdisj : Disjoint (evenSet.erase 10) (oddSet.erase 2) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 : isEven x = true := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx1)).2
      have h2 : isEven x = false := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx2)).2
      rw [h1] at h2; cases h2
    have hunion : (evenSet.erase 10) ∪ (oddSet.erase 2) = (Finset.univ.erase (10 : Fin 16)).erase 2 := by
      ext x; fin_cases x <;> decide
    rw [← Finset.sum_union hdisj, hunion]
  have hsum_δ : |δe| + |δo| ≤ etaDev p t := by linarith
  have hsq_δ : δe ^ 2 + δo ^ 2 ≤ (etaDev p t) ^ 2 := by
    have h1 : δe ^ 2 + δo ^ 2 ≤ (|δe| + |δo|) ^ 2 := by
      rw [add_sq, sq_abs, sq_abs]
      nlinarith [abs_nonneg δe, abs_nonneg δo]
    have h2 : (|δe| + |δo|) ^ 2 ≤ (etaDev p t) ^ 2 :=
      pow_le_pow_left₀ (by linarith [abs_nonneg δe, abs_nonneg δo]) hsum_δ 2
    linarith
  have hexpand : p 2 * (1 - p 2) + p 10 * (1 - p 10) =
      (1 - t ^ 2) / 2 + t * (δo - δe) - (δe ^ 2 + δo ^ 2) := by
    have hp10 : p 10 = (1 + t) / 2 + δe := by linarith
    have hp2' : p 2 = (1 - t) / 2 + δo := by linarith
    rw [hp10, hp2']; ring
  have hlin : -(|δe| + |δo|) ≤ δo - δe := by
    linarith [neg_abs_le δo, le_abs_self δe]
  refine ⟨hnorm_P2_10, ?_⟩
  nlinarith

/-- **Theorem 11 (Exact solution of Eq. (4) with `k = 97/200`)**:
For `t ∈ [0, 1]` and `η ≥ 0`, if `(1 - t²)/2 ≤ (1 + t) η + (3/2) η²`, then
`η ≥ (1 - t)(1 + (97/200) t) / 3`. -/
theorem quadratic_deficit_lower_bound {t η : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hη0 : 0 ≤ η)
    (hq : (1 - t ^ 2) / 2 ≤ (1 + t) * η + (3 / 2) * η ^ 2) :
    (1 - t) * (1 + (97 / 200) * t) / 3 ≤ η := by
  set η0 : ℝ := (1 - t) * (1 + (97 / 200) * t) / 3
  have hη0_nn : 0 ≤ η0 := by
    dsimp [η0]; positivity
  have hsub : (1 + t) * η0 + (3 / 2) * η0 ^ 2 ≤ (1 - t ^ 2) / 2 := by
    have hid : (1 - t ^ 2) / 2 - ((1 + t) * η0 + (3 / 2) * η0 ^ 2) =
        (1 - t) * t * (2 - 4 * (97 / 200 : ℝ) - (97 / 200 : ℝ) ^ 2 * (t * (1 - t))) / 6 := by
      dsimp [η0]; ring
    have ht1m : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
    have hcoeff : 0 ≤ 2 - 4 * (97 / 200 : ℝ) - (97 / 200 : ℝ) ^ 2 * (t * (1 - t)) := by
      nlinarith
    have hprod : 0 ≤ (1 - t) * t * (2 - 4 * (97 / 200 : ℝ) - (97 / 200 : ℝ) ^ 2 * (t * (1 - t))) / 6 := by
      have h1 : 0 ≤ (1 - t) * t := mul_nonneg (by linarith) ht0
      exact div_nonneg (mul_nonneg h1 hcoeff) (by norm_num)
    linarith
  by_contra hlt
  push Not at hlt
  have hstrict : (1 + t) * η + (3 / 2) * η ^ 2 < (1 + t) * η0 + (3 / 2) * η0 ^ 2 := by
    nlinarith
  linarith

/-- **Theorem 12 (Paper Theorem 2, Eq. (1) — Aligned projector rigidity on `[0, 1]`)**:
Every `16 × 16` complex rank-five orthoprojector `P` (`Pᴴ = P`, `P * P = P`, `Tr P = 5`)
with vanishing transverse one-body traces and `t = |signedParity p| ≤ 1` satisfies
`A₁ = ‖m(p)‖² ≤ 35 + t² - (2/3)(1 - t)²(1 + (97/200) t)`. -/
theorem thm_aligned_projector_rigidity_Icc01 (P : Matrix (Fin 16) (Fin 16) ℂ)
    (hH : Pᴴ = P) (hP2 : P * P = P) (hTr : Matrix.trace P = 5)
    (hTrans : HasZeroTransverseTraces P)
    (ht1 : |signedParity (fun x => (P x x).re)| ≤ 1) :
    let p : Fin 16 → ℝ := fun x => (P x x).re
    let t := |signedParity p|
    magNormSq p ≤ 35 + t ^ 2 - (2 / 3) * (1 - t) ^ 2 * (1 + (97 / 200) * t) := by
  set p : Fin 16 → ℝ := fun x => (P x x).re
  obtain ⟨π, c, hpar, hnorm, hm01, hm12, hm23⟩ := exists_cube_symm_canonical p
  have hsym := cube_symm_preserves_projector π c P hH hP2 hTr hTrans
  set P' : Matrix (Fin 16) (Fin 16) ℂ := Matrix.of fun x y => P (cubeAction π c x) (cubeAction π c y)
  set p' : Fin 16 → ℝ := fun x => (P' x x).re
  have hp'_eq : p' = fun y => p (cubeAction π c y) := rfl
  have hbasic := projector_entry_bounds_and_row_eq P' hsym.1 hsym.2.1
  have hsum' : ∑ x : Fin 16, p' x = 5 := by
    have hre := congrArg Complex.re hsym.2.2.1
    rw [Matrix.trace, Complex.re_sum] at hre
    simpa [Matrix.diag_apply, p', P'] using hre
  have ht0' : 0 ≤ signedParity p' := by rw [hp'_eq, hpar]; exact abs_nonneg _
  have ht1' : signedParity p' ≤ 1 := by rw [hp'_eq, hpar]; exact ht1
  have hgap := (canonical_diag_envelope_Icc01 p'
    (fun x => (hbasic.1 x).2.1) (fun x => (hbasic.1 x).2.2)
    hsum' ht0' ht1' hm01 hm12 hm23).2
  have hdef := (transverse_cancellation_and_row_deficit P' hsym.1 hsym.2.1 hsym.2.2.1
    hsym.2.2.2 ht0' ht1').2
  have hη_nn : 0 ≤ etaDev p' (signedParity p') := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hη_lo := quadratic_deficit_lower_bound ht0' ht1' hη_nn hdef
  have hbound' : magNormSq p' ≤ 35 + (signedParity p') ^ 2 -
      (2 / 3) * (1 - signedParity p') ^ 2 * (1 + (97 / 200) * signedParity p') := by
    have h1 : 2 * (1 - signedParity p') * ((1 - signedParity p') * (1 + (97 / 200) * signedParity p') / 3) ≤
        2 * (1 - signedParity p') * etaDev p' (signedParity p') :=
      mul_le_mul_of_nonneg_left hη_lo (by linarith)
    linarith
  rw [hp'_eq, hnorm, hpar] at hbound'
  exact hbound'

/-- **Theorem 13 (Paper Theorem 2, Eq. (2) — Universal `A₁`–`A₄` relation for all `t ∈ [0, 5]`)**:
For every `16 × 16` complex rank-five orthoprojector `P` with vanishing transverse one-body traces
and any `A₄ ≥ t²` (where `t = |signedParity p|`),
`A₁ ≤ 103/3 + (101/100) √A₄ + (49/50) A₄`. -/
theorem thm_aligned_projector_universal_A4 (P : Matrix (Fin 16) (Fin 16) ℂ)
    (hH : Pᴴ = P) (hP2 : P * P = P) (hTr : Matrix.trace P = 5)
    (hTrans : HasZeroTransverseTraces P)
    {A4 : ℝ} (hA4 : (signedParity (fun x => (P x x).re)) ^ 2 ≤ A4) :
    magNormSq (fun x => (P x x).re) ≤
      103 / 3 + (101 / 100) * Real.sqrt A4 + (49 / 50) * A4 := by
  set p : Fin 16 → ℝ := fun x => (P x x).re
  set t := |signedParity p|
  have ht0 : 0 ≤ t := abs_nonneg _
  have ht_sq : t ^ 2 ≤ A4 := by simpa [t, sq_abs] using hA4
  have htsqrt : t ≤ Real.sqrt A4 := by
    rw [← Real.sqrt_sq ht0]
    exact Real.sqrt_le_sqrt ht_sq
  by_cases h1 : t ≤ 1
  · have hrig := thm_aligned_projector_rigidity_Icc01 P hH hP2 hTr hTrans h1
    have hexp : 35 + t ^ 2 - (2 / 3) * (1 - t) ^ 2 * (1 + (97 / 200) * t) =
        103 / 3 + (101 / 100) * t + (49 / 50) * t ^ 2 - (97 / 300) * t ^ 3 := by ring
    have hcub : 0 ≤ (97 / 300 : ℝ) * t ^ 3 := by positivity
    nlinarith
  · have hbasic := projector_entry_bounds_and_row_eq P hH hP2
    have hsum : ∑ x : Fin 16, p x = 5 := by
      have hre := congrArg Complex.re hTr
      rw [Matrix.trace, Complex.re_sum] at hre
      simpa [Matrix.diag_apply, p] using hre
    have henv := thm_diag_parity_envelope_upper p
      (fun x => (hbasic.1 x).2.1) (fun x => (hbasic.1 x).2.2) hsum
    have hF36 : diagEnvelope t ≤ 36 := by
      unfold diagEnvelope
      split_ifs with h1' h3
      · exact absurd h1' h1
      · nlinarith [sq_nonneg (t - 2)]
      · nlinarith [henv.2.1]
    have hA1_le_36 : magNormSq p ≤ 36 := le_trans henv.2.2 hF36
    have ht_ge1 : 1 ≤ t := le_of_not_ge h1
    have hsq_ge1 : 1 ≤ A4 := by nlinarith
    have hrt_ge1 : 1 ≤ Real.sqrt A4 := by linarith
    linarith

/-! ## Section 5: Universal signed witness bound and `p > 1/22` nonclassical weight (Corollary) -/

/-- Universal signed witness upper bound `V_{α,γ} = 103 α / 3 + (101 α / 100)² / (4 (γ - 49 α / 50))`. -/
noncomputable def universalWitnessV (α γ : ℝ) : ℝ :=
  103 * α / 3 + (101 * α / 100) ^ 2 / (4 * (γ - 49 * α / 50))

/-- **Theorem 14 (Paper Corollary — Universal signed witness bound `Ψ_{α,β,γ} ≤ V_{α,γ}`)**:
For any `α > 0`, `β ≥ 0`, `γ > 49 α / 50`, `A₃ ≥ 0`, `A₄ ≥ 0`, and any `16 × 16` complex
rank-five orthoprojector `P` with vanishing transverse one-body traces and `t² ≤ A₄`,
`Ψ_{α,β,γ}(A₁, A₃, A₄) ≤ V_{α,γ}`. -/
theorem cor_universal_signed_witness_bound (P : Matrix (Fin 16) (Fin 16) ℂ)
    (hH : Pᴴ = P) (hP2 : P * P = P) (hTr : Matrix.trace P = 5)
    (hTrans : HasZeroTransverseTraces P)
    {α β γ A3 A4 : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hγ : 49 * α / 50 < γ)
    (hA3 : 0 ≤ A3) (hA4 : (signedParity (fun x => (P x x).re)) ^ 2 ≤ A4) :
    psiWeighted α β γ (magNormSq (fun x => (P x x).re)) A3 A4 ≤ universalWitnessV α γ := by
  have hA4_nn : 0 ≤ A4 := le_trans (sq_nonneg _) hA4
  have hA1 := thm_aligned_projector_universal_A4 P hH hP2 hTr hTrans hA4
  set d : ℝ := γ - 49 * α / 50
  have hden : 0 < d := by dsimp [d]; linarith
  set r := Real.sqrt A4
  have hr2 : r ^ 2 = A4 := Real.sq_sqrt hA4_nn
  have hquad : (101 * α / 100) * r - d * r ^ 2 ≤ (101 * α / 100) ^ 2 / (4 * d) := by
    have hsq : 0 ≤ d * (r - (101 * α / 100) / (2 * d)) ^ 2 :=
      mul_nonneg (le_of_lt hden) (sq_nonneg _)
    have hne : d ≠ 0 := ne_of_gt hden
    have hid : (101 * α / 100) ^ 2 / (4 * d) - ((101 * α / 100) * r - d * r ^ 2) =
        d * (r - (101 * α / 100) / (2 * d)) ^ 2 := by
      field_simp [hne]; ring
    linarith
  unfold psiWeighted universalWitnessV
  have hmul : α * magNormSq (fun x => (P x x).re) ≤
      α * (103 / 3 + (101 / 100) * r + (49 / 50) * A4) :=
    mul_le_mul_of_nonneg_left hA1 (le_of_lt hα)
  have hd_eq : d = γ - 49 * α / 50 := rfl
  nlinarith

/-- **Theorem 15 (Paper Corollary — Strengthened Bell-endpoint nonclassical weight `p > 1/22`)**:
At `(α, β, γ) = (100, 131, 514)`:
1. All classical-site hypotheses of `JointSpinFlipOverlap.general_integer_witness_bound` hold,
   yielding `U = max(37α - 3β - K, 36α - 4β - γ) = 1988779 / 745` across all three rank splits
   `(1,4)`, `(2,3)`, `(0,5)`.
2. The universal bound evaluates to `V = V_{100, 514} = 17169803 / 4992`.
3. For the Bell-endpoint parameter `f > 0` satisfying `(2 f)⁴ = 5`, the ensemble mean
   `Ψ* = Ψ_{100,131,514}(320 f³(1-f), 320 f(1-f)³, 80(1-f)⁴)` satisfies
   `Ψ* > 2704599 / 1000 > U + (V - U) / 22`.
4. Consequently, any ensemble with `Ψ* ≤ (1 - p) U + p V` has nonclassical weight `p > 1/22`. -/
theorem cor_bell_endpoint_nonclassical_weight_gt_one_over_22 {f p : ℝ}
    (hf0 : 0 < f) (hf4 : (2 * f) ^ 4 = 5)
    (hwt : psiWeighted 100 131 514 (320 * f ^ 3 * (1 - f)) (320 * f * (1 - f) ^ 3)
        (80 * (1 - f) ^ 4) ≤ (1 - p) * (1988779 / 745 : ℝ) + p * (17169803 / 4992 : ℝ)) :
    witnessK 100 131 514 = 474936 / 745 ∧
    max (37 * (100 : ℝ) - 3 * 131 - witnessK 100 131 514) (36 * 100 - 4 * 131 - 514) =
      1988779 / 745 ∧
    universalWitnessV 100 514 = 17169803 / 4992 ∧
    (∀ w cP E O : ℝ, 0 ≤ w → w ≤ 1 → 1 ≤ cP →
      2 * 131 * E + 2 * 100 * O ≤
        4 * Real.sqrt ((2 * 100) ^ 2 + ((2 * 131) ^ 2 - (2 * 100) ^ 2) * w ^ 2) →
      100 * (1 - 4 : ℝ) ^ 2 - 131 * (7 + 16 : ℝ) + (100 + 131) * (4 + (16 - 8 * w ^ 2)) -
        witnessK 100 131 514 * cP + (2 * 131 * E + 2 * 100 * O) ≤ 1988779 / 745) ∧
    (∀ u v cQ E O : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → 1 - 2 * u ^ 2 ≤ cQ →
      2 * 131 * E + 2 * 100 * O ≤ 2 * (2 * 131) +
        8 * Real.sqrt ((2 * 100) ^ 2 + ((2 * 131) ^ 2 - (2 * 100) ^ 2) * u ^ 2) →
      100 * (2 - 3 : ℝ) ^ 2 - 131 * (12 + 15 : ℝ) +
        (100 + 131) * ((8 - 8 * v ^ 2) + (12 - 8 * u ^ 2)) -
        witnessK 100 131 514 * cQ + (2 * 131 * E + 2 * 100 * O) ≤ 1988779 / 745) ∧
    (∀ t cQ : ℝ, 0 ≤ t → t ≤ 1 → (2 * t - 1) ^ 2 ≤ cQ →
      100 * (0 - 5 : ℝ) ^ 2 - 131 * (0 + 15 : ℝ) + (100 + 131) * (4 + 8 * t ^ 2) -
        (100 + 131 + 514) * cQ ≤ 1988779 / 745) ∧
    (2704599 : ℝ) / 1000 <
      psiWeighted 100 131 514 (320 * f ^ 3 * (1 - f)) (320 * f * (1 - f) ^ 3)
        (80 * (1 - f) ^ 4) ∧
    (1 : ℝ) / 22 < p := by
  have hK : witnessK 100 131 514 = 474936 / 745 := by unfold witnessK; norm_num
  have hU : max (37 * (100 : ℝ) - 3 * 131 - witnessK 100 131 514) (36 * 100 - 4 * 131 - 514) =
      1988779 / 745 := by rw [hK]; norm_num
  have hV : universalWitnessV 100 514 = 17169803 / 4992 := by
    unfold universalWitnessV; norm_num
  have hgen := general_integer_witness_bound (α := 100) (β := 131) (γ := 514)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [hK]; norm_num)
  dsimp only at hgen
  rw [hU] at hgen
  have hf_int := bell_endpoint_f_interval_and_targets hf0 hf4
  have hlo : (74767439 : ℝ) / 10 ^ 8 < f := hf_int.1
  have hhi : f < (74767440 : ℝ) / 10 ^ 8 := hf_int.2.1
  have h1m_lo : 1 - (74767440 : ℝ) / 10 ^ 8 < 1 - f := by linarith
  have h1m_hi : 1 - f < 1 - (74767439 : ℝ) / 10 ^ 8 := by linarith
  have hA1 : 320 * ((74767439 : ℝ) / 10 ^ 8) ^ 3 * (1 - (74767440 : ℝ) / 10 ^ 8) <
      320 * f ^ 3 * (1 - f) := by
    have h3 : ((74767439 : ℝ) / 10 ^ 8) ^ 3 < f ^ 3 :=
      pow_lt_pow_left₀ hlo (by norm_num) (by norm_num)
    have hmul := mul_lt_mul'' h3 h1m_lo (by norm_num) (by norm_num)
    linarith
  have hA3 : 320 * f * (1 - f) ^ 3 <
      320 * ((74767440 : ℝ) / 10 ^ 8) * (1 - (74767439 : ℝ) / 10 ^ 8) ^ 3 := by
    have h3 : (1 - f) ^ 3 < (1 - (74767439 : ℝ) / 10 ^ 8) ^ 3 :=
      pow_lt_pow_left₀ h1m_hi (by linarith) (by norm_num)
    have hmul := mul_lt_mul'' hhi h3 (le_of_lt hf0) (by nlinarith)
    linarith
  have hA4 : 80 * (1 - f) ^ 4 < 80 * (1 - (74767439 : ℝ) / 10 ^ 8) ^ 4 := by
    have h4 : (1 - f) ^ 4 < (1 - (74767439 : ℝ) / 10 ^ 8) ^ 4 :=
      pow_lt_pow_left₀ h1m_hi (by linarith) (by norm_num)
    linarith
  have hPsi : (2704599 : ℝ) / 1000 <
      psiWeighted 100 131 514 (320 * f ^ 3 * (1 - f)) (320 * f * (1 - f) ^ 3)
        (80 * (1 - f) ^ 4) := by
    unfold psiWeighted
    have hnum : (2704599 : ℝ) / 1000 <
        100 * (320 * ((74767439 : ℝ) / 10 ^ 8) ^ 3 * (1 - (74767440 : ℝ) / 10 ^ 8)) -
        131 * (320 * ((74767440 : ℝ) / 10 ^ 8) * (1 - (74767439 : ℝ) / 10 ^ 8) ^ 3) -
        514 * (80 * (1 - (74767439 : ℝ) / 10 ^ 8) ^ 4) := by norm_num
    linarith
  refine ⟨hK, hU, hV, hgen.1, hgen.2.1, hgen.2.2, hPsi, ?_⟩
  linarith

end IsotropicZeroErrorSchmidt.ParityConditionedRigidity
