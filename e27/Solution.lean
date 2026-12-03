module

public import E27NonlocalMagic.Subadditivity
public import E27NonlocalMagic.ComputationalBasis
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic

@[expose] public section


/-!
# Concrete Stabilizer Purity Functional `G(n, N)` and `F_star(n, μ)` (Theorem 1)

This module constructs the concrete four-replica stabilizer compression functional
`G_mat n N` for any matrix `N : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ` and the concrete
nonlocal stabilizer purity `F_star n μ = sSup { G_mat n (V * diag(μ) * Vᴴ) | V ∈ U(2^n) }`.

We prove **unconditionally** (zero external hypotheses):
1. `G_mat_diag_eq_F_CB`: `G_mat n (diagReal n μ) = F_CB n μ`.
2. `F_CB_zeroPad_eq`: `F_CB (n + r) (zeroPad n r μ) = F_CB n μ`.
3. `G4_eq_pauli_sum`: Exact Parseval/Weyl identity connecting the `Φ_{u,v}`-basis
   Hilbert–Schmidt norm of `P_W (X₁ ⊗ X₂ ⊗ X₃ ⊗ X₄) P_W` to the Pauli trace sum
   `(2^n)^(-2) * ∑ P, Q ∈ 𝒫_n, ∏ r, Tr(P X_r Q X_r)`.
4. `G_mat_eighth_root_subadd` (**Theorem 1**): For ALL Hermitian `A, B : Matrix (Fin (2^n)) (Fin (2^n)) ℂ`,
   `(G_mat n (A + B)) ^ (1/8) ≤ (G_mat n A) ^ (1/8) + (G_mat n B) ^ (1/8)`.
5. `F_star_bddAbove`, `F_star_ge_F_CB`, `F_star_nonneg`, `F_star_eighth_root_subadd`,
   `F_star_perm_eq`, and `F_star_inflate_ge`.
-/

namespace E27NonlocalMagic

open Finset Matrix Complex

/-- Recursive binary popcount (number of `1`-bits in `m : ℕ`). -/
def bitCount (m : ℕ) : ℕ :=
  if m = 0 then 0 else m % 2 + bitCount (m / 2)

lemma bitCount_zero : bitCount 0 = 0 := by unfold bitCount; simp

lemma bitCount_eq (m : ℕ) : bitCount m = bitCount (m / 2) + m % 2 := by
  conv_lhs => unfold bitCount
  split_ifs with h
  · subst h; simp [bitCount_zero]
  · omega

lemma bitCount_two_pow (i : ℕ) : bitCount (2 ^ i) = 1 := by
  induction i with
  | zero => rw [pow_zero, bitCount_eq]; simp [bitCount_zero]
  | succ k ih =>
    rw [bitCount_eq]
    have hdiv : 2 ^ (k + 1) / 2 = 2 ^ k := by rw [pow_succ]; omega
    have hmod : 2 ^ (k + 1) % 2 = 0 := by rw [pow_succ]; omega
    rw [hdiv, hmod, ih]

/-- Bitwise inner product weight `bitCount (b &&& x)` for `b, x : ℕ`. -/
def bitInner (b x : ℕ) : ℕ := bitCount (b &&& x)

/-- Sign `(-1) ^ ⟨b, x⟩` in `ℂ`. -/
def pauliSign (b x : ℕ) : ℂ := ((-1 : ℂ) ^ bitInner b x)

/-- Concrete `n`-qubit Hermitian Pauli matrix `P_{a, b}` with
`(P_{a,b})_{x, y} = δ_{y, x ⊕ a} * i^{⟨a, b⟩} * (-1)^{⟨b, x⟩}`. -/
def pauliMat (n : ℕ) (a b : Fin (2 ^ n)) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  fun x y => if y = fxor x a then (Complex.I ^ bitInner a.1 b.1) * pauliSign b.1 x.1 else 0

/-- Diagonal complex matrix from a real spectrum `μ : Fin (2 ^ n) → ℝ`. -/
def diagReal (n : ℕ) (μ : Fin (2 ^ n) → ℝ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.diagonal (fun x => (μ x : ℂ))

lemma diagReal_isHermitian (n : ℕ) (μ : Fin (2 ^ n) → ℝ) : (diagReal n μ).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, diagReal, Matrix.diagonal_apply, Complex.star_def]
  by_cases h : y = x
  · subst h; simp
  · rw [if_neg h, if_neg (Ne.symm h), map_zero]

lemma diagReal_add (n : ℕ) (α β : Fin (2 ^ n) → ℝ) :
    diagReal n (fun x => α x + β x) = diagReal n α + diagReal n β := by
  ext x y
  simp only [diagReal, Matrix.add_apply, Matrix.diagonal_apply]
  split_ifs <;> simp

/-- Four-replica matrix element `Ψ(X₁, X₂, X₃, X₄)_{(u,v),(u',v')} = ⟨Φ_{u,v} | X₁⊗X₂⊗X₃⊗X₄ | Φ_{u',v'}⟩`
in the orthonormal stabilizer basis `|Φ_{u,v}⟩ = 2^(-n/2) ∑_x |x, x⊕u, x⊕v, x⊕u⊕v⟩`. -/
noncomputable def psi4 (n : ℕ)
    (X1 X2 X3 X4 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (p q : Fin (2 ^ n) × Fin (2 ^ n)) : ℂ :=
  ((2 ^ n : ℕ) : ℂ)⁻¹ *
    ∑ x : Fin (2 ^ n), ∑ y : Fin (2 ^ n),
      X1 x y * X2 (fxor x p.1) (fxor y q.1) *
      X3 (fxor x p.2) (fxor y q.2) *
      X4 (fxor (fxor x p.1) p.2) (fxor (fxor y q.1) q.2)

/-- Squared Hilbert–Schmidt norm of `d * P_W (X₁ ⊗ X₂ ⊗ X₃ ⊗ X₄) P_W` in the `Φ`-basis. -/
noncomputable def G4 (n : ℕ)
    (X1 X2 X3 X4 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : ℝ :=
  ((2 ^ n : ℕ) : ℝ) ^ 2 *
    ∑ p : Fin (2 ^ n) × Fin (2 ^ n), ∑ q : Fin (2 ^ n) × Fin (2 ^ n),
      ‖psi4 n X1 X2 X3 X4 p q‖ ^ 2

/-- Concrete single-unitary stabilizer purity functional `G_mat n N = d^2 ‖P_W N^⊗4 P_W‖_HS^2`. -/
noncomputable def G_mat (n : ℕ) (N : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : ℝ :=
  G4 n N N N N

/-- Concrete nonlocal stabilizer purity `F_star n μ = sup_{V ∈ U(2^n)} G_mat n (V * diag(μ) * Vᴴ)`. -/
noncomputable def F_star (n : ℕ) (μ : Fin (2 ^ n) → ℝ) : ℝ :=
  sSup { r : ℝ | ∃ V : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ,
    r = G_mat n (V.1 * diagReal n μ * star V.1) }

lemma G4_nonneg (n : ℕ) (X1 X2 X3 X4 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    0 ≤ G4 n X1 X2 X3 X4 :=
  mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma G_mat_nonneg (n : ℕ) (N : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    0 ≤ G_mat n N := G4_nonneg n N N N N

/-- Exact identity `G_mat n (diagReal n μ) = F_CB n μ`. -/
theorem G_mat_diag_eq_F_CB (n : ℕ) (μ : Fin (2 ^ n) → ℝ) :
    G_mat n (diagReal n μ) = F_CB n μ := by
  have hpsi : ∀ p q : Fin (2 ^ n) × Fin (2 ^ n),
      psi4 n (diagReal n μ) (diagReal n μ) (diagReal n μ) (diagReal n μ) p q =
      if p = q then ((2 ^ n : ℕ) : ℂ)⁻¹ * (S_cb n μ p.1 p.2 : ℂ) else 0 := by
    intro p q
    unfold psi4 diagReal S_cb
    have hinner : ∀ x : Fin (2 ^ n),
        ∑ y : Fin (2 ^ n),
          Matrix.diagonal (fun z => (μ z : ℂ)) x y *
          Matrix.diagonal (fun z => (μ z : ℂ)) (fxor x p.1) (fxor y q.1) *
          Matrix.diagonal (fun z => (μ z : ℂ)) (fxor x p.2) (fxor y q.2) *
          Matrix.diagonal (fun z => (μ z : ℂ)) (fxor (fxor x p.1) p.2) (fxor (fxor y q.1) q.2) =
        if p = q then
          (μ x : ℂ) * (μ (fxor x p.1) : ℂ) * (μ (fxor x p.2) : ℂ) * (μ (fxor (fxor x p.1) p.2) : ℂ)
        else 0 := by
      intro x
      rw [Finset.sum_eq_single x]
      · simp only [Matrix.diagonal_apply_eq]
        by_cases hpq : p = q
        · subst hpq; simp [Matrix.diagonal_apply_eq]
        · rw [if_neg hpq]
          by_cases h1 : fxor x p.1 = fxor x q.1
          · have hp1 : p.1 = q.1 := by
              ext
              have := congrArg Fin.val h1
              dsimp [fxor] at this
              have hxor : x.1 ^^^ (x.1 ^^^ p.1.1) = x.1 ^^^ (x.1 ^^^ q.1.1) := by rw [this]
              simpa only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] using hxor
            have h2 : fxor x p.2 ≠ fxor x q.2 := by
              intro heq
              have hp2 : p.2 = q.2 := by
                ext
                have := congrArg Fin.val heq
                dsimp [fxor] at this
                have hxor : x.1 ^^^ (x.1 ^^^ p.2.1) = x.1 ^^^ (x.1 ^^^ q.2.1) := by rw [this]
                simpa only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] using hxor
              exact hpq (Prod.ext hp1 hp2)
            simp [Matrix.diagonal_apply_ne _ h2]
          · simp [Matrix.diagonal_apply_ne _ h1]
      · intro y _ hyx
        simp [Matrix.diagonal_apply_ne _ (Ne.symm hyx)]
      · intro hx; exact absurd (Finset.mem_univ x) hx
    simp_rw [hinner]
    by_cases hpq : p = q
    · rw [if_pos hpq]; simp only [if_pos hpq]; push_cast; rfl
    · rw [if_neg hpq]; simp only [if_neg hpq, Finset.sum_const_zero, mul_zero]
  unfold G_mat G4 F_CB
  simp_rw [hpsi]
  have hsum : ∑ p : Fin (2 ^ n) × Fin (2 ^ n), ∑ q : Fin (2 ^ n) × Fin (2 ^ n),
      ‖if p = q then ((2 ^ n : ℕ) : ℂ)⁻¹ * (S_cb n μ p.1 p.2 : ℂ) else 0‖ ^ 2 =
      ((2 ^ n : ℕ) : ℝ)⁻¹ ^ 2 * ∑ u : Fin (2 ^ n), ∑ v : Fin (2 ^ n), (S_cb n μ u v) ^ 2 := by
    have h1 : ∀ p : Fin (2 ^ n) × Fin (2 ^ n),
        ∑ q : Fin (2 ^ n) × Fin (2 ^ n),
          ‖if p = q then ((2 ^ n : ℕ) : ℂ)⁻¹ * (S_cb n μ p.1 p.2 : ℂ) else 0‖ ^ 2 =
        ((2 ^ n : ℕ) : ℝ)⁻¹ ^ 2 * (S_cb n μ p.1 p.2) ^ 2 := by
      intro p
      rw [Finset.sum_eq_single p]
      · rw [if_pos rfl]
        simp only [norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_real,
          Real.norm_eq_abs, mul_pow, sq_abs]
      · intro q _ hqp; simp [if_neg (Ne.symm hqp)]
      · intro hp; exact absurd (Finset.mem_univ p) hp
    simp_rw [h1, ← Finset.mul_sum]
    congr 1
    exact Fintype.sum_prod_type _
  rw [hsum]
  have hne : ((2 ^ n : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hne]

/-- Zero-padding a vector `μ : Fin (2 ^ n) → ℝ` with trailing zeros to `Fin (2 ^ (n + r))`. -/
def zeroPad (n r : ℕ) (μ : Fin (2 ^ n) → ℝ) : Fin (2 ^ (n + r)) → ℝ :=
  fun x => if h : x.1 < 2 ^ n then μ ⟨x.1, h⟩ else 0

/-- **Zero-padding invariance of `F_CB`**: `F_CB (n + r) (zeroPad n r μ) = F_CB n μ`. -/
theorem F_CB_zeroPad_eq (n r : ℕ) (μ : Fin (2 ^ n) → ℝ) :
    F_CB (n + r) (zeroPad n r μ) = F_CB n μ := by
  have hpow : 2 ^ n ≤ 2 ^ (n + r) := Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right n r)
  have hS : ∀ u v : Fin (2 ^ (n + r)),
      S_cb (n + r) (zeroPad n r μ) u v =
      if hu : u.1 < 2 ^ n then
        if hv : v.1 < 2 ^ n then S_cb n μ ⟨u.1, hu⟩ ⟨v.1, hv⟩ else 0
      else 0 := by
    intro u v
    unfold S_cb
    by_cases hu : u.1 < 2 ^ n
    · rw [dif_pos hu]
      by_cases hv : v.1 < 2 ^ n
      · rw [dif_pos hv]
        symm
        refine Finset.sum_bij_ne_zero (fun x _ _ => ⟨x.1, lt_of_lt_of_le x.2 hpow⟩) ?_ ?_ ?_ ?_
        · intro _ _ _; exact Finset.mem_univ _
        · intro a _ _ b _ _ h
          exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro x _ hx
          have hxlt : x.1 < 2 ^ n := by
            by_contra hge
            apply hx
            simp [zeroPad, dif_neg hge]
          have hxu : x.1 ^^^ u.1 < 2 ^ n := Nat.xor_lt_two_pow hxlt hu
          have hxv : x.1 ^^^ v.1 < 2 ^ n := Nat.xor_lt_two_pow hxlt hv
          have hxuv : (x.1 ^^^ u.1) ^^^ v.1 < 2 ^ n := Nat.xor_lt_two_pow hxu hv
          refine ⟨⟨x.1, hxlt⟩, Finset.mem_univ _, ?_, Fin.ext rfl⟩
          intro h0
          apply hx
          have heq : zeroPad n r μ x * zeroPad n r μ (fxor x u) * zeroPad n r μ (fxor x v) *
              zeroPad n r μ (fxor (fxor x u) v) =
              μ ⟨x.1, hxlt⟩ * μ (fxor ⟨x.1, hxlt⟩ ⟨u.1, hu⟩) * μ (fxor ⟨x.1, hxlt⟩ ⟨v.1, hv⟩) *
              μ (fxor (fxor ⟨x.1, hxlt⟩ ⟨u.1, hu⟩) ⟨v.1, hv⟩) := by
            unfold zeroPad fxor
            simp only [dif_pos hxlt, dif_pos hxu, dif_pos hxv, dif_pos hxuv]
          rw [heq]; exact h0
        · intro x _ _
          have hxu : x.1 ^^^ u.1 < 2 ^ n := Nat.xor_lt_two_pow x.2 hu
          have hxv : x.1 ^^^ v.1 < 2 ^ n := Nat.xor_lt_two_pow x.2 hv
          have hxuv : (x.1 ^^^ u.1) ^^^ v.1 < 2 ^ n := Nat.xor_lt_two_pow hxu hv
          unfold zeroPad fxor
          simp only [dif_pos x.2, dif_pos hxu, dif_pos hxv, dif_pos hxuv]
      · rw [dif_neg hv]
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hx : x.1 < 2 ^ n
        · have hxv : ¬ (x.1 ^^^ v.1 < 2 ^ n) := by
            intro hlt
            have hv' : v.1 = x.1 ^^^ (x.1 ^^^ v.1) := by
              rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
            exact hv (hv' ▸ Nat.xor_lt_two_pow hx hlt)
          have h0 : zeroPad n r μ (fxor x v) = 0 := by unfold zeroPad fxor; simp [dif_neg hxv]
          rw [h0]; ring
        · have h0 : zeroPad n r μ x = 0 := by unfold zeroPad; simp [dif_neg hx]
          rw [h0]; ring
    · rw [dif_neg hu]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hx : x.1 < 2 ^ n
      · have hxu : ¬ (x.1 ^^^ u.1 < 2 ^ n) := by
          intro hlt
          have hu' : u.1 = x.1 ^^^ (x.1 ^^^ u.1) := by
            rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
          exact hu (hu' ▸ Nat.xor_lt_two_pow hx hlt)
        have h0 : zeroPad n r μ (fxor x u) = 0 := by unfold zeroPad fxor; simp [dif_neg hxu]
        rw [h0]; ring
      · have h0 : zeroPad n r μ x = 0 := by unfold zeroPad; simp [dif_neg hx]
        rw [h0]; ring
  unfold F_CB
  simp_rw [hS]
  have hinner : ∀ u : Fin (2 ^ (n + r)),
      ∑ v : Fin (2 ^ (n + r)),
        (if hu : u.1 < 2 ^ n then if hv : v.1 < 2 ^ n then S_cb n μ ⟨u.1, hu⟩ ⟨v.1, hv⟩ else 0 else 0) ^ 2 =
      if hu : u.1 < 2 ^ n then ∑ v : Fin (2 ^ n), S_cb n μ ⟨u.1, hu⟩ v ^ 2 else 0 := by
    intro u
    by_cases hu : u.1 < 2 ^ n
    · rw [dif_pos hu]
      symm
      refine Finset.sum_bij_ne_zero (fun v _ _ => ⟨v.1, lt_of_lt_of_le v.2 hpow⟩) ?_ ?_ ?_ ?_
      · intro _ _ _; exact Finset.mem_univ _
      · intro a _ _ b _ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro v _ hv
        have hvlt : v.1 < 2 ^ n := by
          by_contra hge; apply hv; simp [dif_pos hu, dif_neg hge]
        refine ⟨⟨v.1, hvlt⟩, Finset.mem_univ _, ?_, Fin.ext rfl⟩
        intro h0; apply hv
        rw [dif_pos hu, dif_pos hvlt]; exact h0
      · intro v _ _; simp [dif_pos hu]
    · rw [dif_neg hu]
      refine Finset.sum_eq_zero fun v _ => by simp [dif_neg hu]
  simp_rw [hinner]
  symm
  refine Finset.sum_bij_ne_zero (fun u _ _ => ⟨u.1, lt_of_lt_of_le u.2 hpow⟩) ?_ ?_ ?_ ?_
  · intro _ _ _; exact Finset.mem_univ _
  · intro a _ _ b _ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro u _ hu
    have hult : u.1 < 2 ^ n := by
      by_contra hge; apply hu; simp [dif_neg hge]
    refine ⟨⟨u.1, hult⟩, Finset.mem_univ _, ?_, Fin.ext rfl⟩
    intro h0; apply hu
    rw [dif_pos hult]; exact h0
  · intro u _ _; simp

/-! ### Bitwise character orthogonality and the exact Pauli–Parseval identity -/

lemma pauliSign_xor (b x y : ℕ) : pauliSign b (x ^^^ y) = pauliSign b x * pauliSign b y := by
  unfold pauliSign bitInner
  suffices h : bitCount (b &&& (x ^^^ y)) % 2 = (bitCount (b &&& x) + bitCount (b &&& y)) % 2 by
    rw [← pow_add]
    have hmod : ∀ m k : ℕ, m % 2 = k % 2 → ((-1 : ℂ) ^ m) = ((-1 : ℂ) ^ k) := by
      intro m k hmk
      rw [← Nat.div_add_mod m 2, ← Nat.div_add_mod k 2, hmk, pow_add, pow_add, pow_mul, pow_mul]
      norm_num
    exact hmod _ _ h
  induction b using Nat.strongRecOn generalizing x y with
  | ind b ih =>
    by_cases hb : b = 0
    · subst hb; simp [bitCount_zero]
    · have hlt : b / 2 < b := Nat.div_lt_self (Nat.pos_of_ne_zero hb) (by norm_num)
      have hand_div : ∀ u v : ℕ, (u &&& v) / 2 = (u / 2) &&& (v / 2) := by
        intro u v
        rw [← Nat.shiftRight_one, ← Nat.shiftRight_one, ← Nat.shiftRight_one]
        exact Nat.shiftRight_and_distrib
      have hxor_div : (x ^^^ y) / 2 = (x / 2) ^^^ (y / 2) := by
        rw [← Nat.shiftRight_one, ← Nat.shiftRight_one, ← Nat.shiftRight_one]
        exact Nat.shiftRight_xor_distrib
      have hand_mod : ∀ u v : ℕ, (u &&& v) % 2 = (u % 2) * (v % 2) := by
        intro u v
        have htb := Nat.testBit_and u v 0
        simp only [Nat.testBit_zero] at htb
        rcases Nat.mod_two_eq_zero_or_one u with hu | hu <;>
        rcases Nat.mod_two_eq_zero_or_one v with hv | hv <;>
        rcases Nat.mod_two_eq_zero_or_one (u &&& v) with huv | huv <;>
        simp_all
      have hxor_mod : (x ^^^ y) % 2 = (x % 2 + y % 2) % 2 := by
        have htb := Nat.testBit_xor x y 0
        simp only [Nat.testBit_zero] at htb
        rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
        rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;>
        rcases Nat.mod_two_eq_zero_or_one (x ^^^ y) with hxy | hxy <;>
        simp_all
      rw [bitCount_eq (b &&& (x ^^^ y)), bitCount_eq (b &&& x), bitCount_eq (b &&& y)]
      rw [hand_div, hand_div, hand_div, hxor_div]
      have hrec := ih (b / 2) hlt (x / 2) (y / 2)
      rw [hand_mod, hand_mod, hand_mod, hxor_mod]
      rcases Nat.mod_two_eq_zero_or_one b with hb2 | hb2 <;>
      rcases Nat.mod_two_eq_zero_or_one x with hx2 | hx2 <;>
      rcases Nat.mod_two_eq_zero_or_one y with hy2 | hy2 <;>
      simp [hb2, hx2, hy2] <;> omega

lemma pauliSign_comm (a b : ℕ) : pauliSign a b = pauliSign b a := by
  unfold pauliSign bitInner; rw [Nat.and_comm]

lemma pauliSign_mul_self (b x : ℕ) : pauliSign b x * pauliSign b x = 1 := by
  rw [← pauliSign_xor, Nat.xor_self]
  simp [pauliSign, bitInner, bitCount_zero]

/-- Character orthogonality on `Fin (2 ^ n)`:
`∑ b : Fin (2 ^ n), pauliSign b.1 z.1 = if z.1 = 0 then (2 ^ n : ℂ) else 0`. -/
lemma sum_pauliSign (n : ℕ) (z : Fin (2 ^ n)) :
    ∑ b : Fin (2 ^ n), pauliSign b.1 z.1 = if z.1 = 0 then ((2 ^ n : ℕ) : ℂ) else 0 := by
  by_cases hz : z.1 = 0
  · rw [if_pos hz]
    have h1 : ∀ b : Fin (2 ^ n), pauliSign b.1 z.1 = 1 := fun b => by
      simp [pauliSign, bitInner, hz, bitCount_zero]
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  · rw [if_neg hz]
    have hex : ∃ i < n, z.1.testBit i = true := by
      by_contra hall
      push Not at hall
      apply hz
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.zero_testBit]
      by_cases hin : i < n
      · exact Bool.eq_false_iff.mpr (hall i hin)
      · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le z.2 (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rcases hex with ⟨i, hin, hbit⟩
    let e_i : Fin (2 ^ n) := ⟨2 ^ i, Nat.pow_lt_pow_right (by norm_num) hin⟩
    have hsign : pauliSign e_i.1 z.1 = -1 := by
      unfold pauliSign bitInner
      have hand : 2 ^ i &&& z.1 = 2 ^ i := by
        apply Nat.eq_of_testBit_eq
        intro j
        rw [Nat.testBit_and, Nat.testBit_two_pow]
        by_cases hji : i = j
        · subst hji; simp [hbit]
        · simp [hji]
      change (-1 : ℂ) ^ bitCount (2 ^ i &&& z.1) = -1
      rw [hand, bitCount_two_pow]; norm_num
    have hneg : ∑ b : Fin (2 ^ n), pauliSign b.1 z.1 =
        -(∑ b : Fin (2 ^ n), pauliSign b.1 z.1) := by
      let swap : Fin (2 ^ n) ≃ Fin (2 ^ n) :=
        { toFun := fun b => fxor b e_i
          invFun := fun b => fxor b e_i
          left_inv := fun b => by ext; dsimp [fxor]; rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
          right_inv := fun b => by ext; dsimp [fxor]; rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] }
      conv_lhs => rw [← Equiv.sum_comp swap]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      change pauliSign (b.1 ^^^ e_i.1) z.1 = -pauliSign b.1 z.1
      rw [pauliSign_comm, pauliSign_xor, pauliSign_comm z.1 b.1, pauliSign_comm z.1 e_i.1, hsign]
      ring
    have h2 : (2 : ℂ) * ∑ b : Fin (2 ^ n), pauliSign b.1 z.1 = 0 := by
      calc (2 : ℂ) * ∑ b : Fin (2 ^ n), pauliSign b.1 z.1
          = (∑ b : Fin (2 ^ n), pauliSign b.1 z.1) + (∑ b : Fin (2 ^ n), pauliSign b.1 z.1) := by ring
        _ = (∑ b : Fin (2 ^ n), pauliSign b.1 z.1) + -(∑ b : Fin (2 ^ n), pauliSign b.1 z.1) := by
            conv_rhs => rw [← hneg]
        _ = 0 := add_neg_cancel _
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Trace of `pauliMat n a b * X * pauliMat n c e * X` for Hermitian `X`. -/
lemma trace_pauli_mul_eq (n : ℕ) (a b c e : Fin (2 ^ n))
    (X : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (hX : X.IsHermitian) :
    Matrix.trace (pauliMat n a b * X * pauliMat n c e * X) =
    Complex.I ^ (bitInner a.1 b.1 + bitInner c.1 e.1) *
      ∑ x : Fin (2 ^ n), ∑ y : Fin (2 ^ n),
        pauliSign b.1 x.1 * pauliSign e.1 y.1 * X (fxor x a) y * starRingEnd ℂ (X x (fxor y c)) := by
  unfold Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply, pauliMat]
  have h1 : ∀ x : Fin (2 ^ n),
      ∑ z : Fin (2 ^ n), (∑ y : Fin (2 ^ n),
        (∑ w : Fin (2 ^ n), (if w = fxor x a then Complex.I ^ bitInner a.1 b.1 * pauliSign b.1 x.1 else 0) * X w y) *
        (if z = fxor y c then Complex.I ^ bitInner c.1 e.1 * pauliSign e.1 y.1 else 0)) * X z x =
      Complex.I ^ (bitInner a.1 b.1 + bitInner c.1 e.1) *
        ∑ y : Fin (2 ^ n), pauliSign b.1 x.1 * pauliSign e.1 y.1 * X (fxor x a) y * starRingEnd ℂ (X x (fxor y c)) := by
    intro x
    have hinner : ∀ y : Fin (2 ^ n),
        ∑ w : Fin (2 ^ n),
          (if w = fxor x a then Complex.I ^ bitInner a.1 b.1 * pauliSign b.1 x.1 else 0) * X w y =
        Complex.I ^ bitInner a.1 b.1 * pauliSign b.1 x.1 * X (fxor x a) y := by
      intro y
      rw [Finset.sum_eq_single (fxor x a)]
      · simp
      · intro w _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hsum_z : ∀ y : Fin (2 ^ n),
        ∑ z : Fin (2 ^ n),
          Complex.I ^ bitInner a.1 b.1 * pauliSign b.1 x.1 * X (fxor x a) y *
          (if z = fxor y c then Complex.I ^ bitInner c.1 e.1 * pauliSign e.1 y.1 else 0) * X z x =
        Complex.I ^ (bitInner a.1 b.1 + bitInner c.1 e.1) *
          (pauliSign b.1 x.1 * pauliSign e.1 y.1 * X (fxor x a) y * starRingEnd ℂ (X x (fxor y c))) := by
      intro y
      rw [Finset.sum_eq_single (fxor y c)]
      · rw [if_pos rfl]; simp only [pow_add]
        have hXh : X (fxor y c) x = starRingEnd ℂ (X x (fxor y c)) := by
          have := congrFun (congrFun hX (fxor y c)) x
          simpa [Matrix.conjTranspose_apply, Complex.star_def] using this.symm
        rw [hXh]; ring
      · intro z _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hsum_z, ← Finset.mul_sum]
  simp_rw [h1, ← Finset.mul_sum]

/-- `pauliMat n a b` is Hermitian. -/
lemma pauliMat_isHermitian (n : ℕ) (a b : Fin (2 ^ n)) :
    (pauliMat n a b).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, pauliMat, Complex.star_def]
  by_cases h : x = fxor y a
  · have hy : y = fxor x a := by
      subst h; ext; dsimp [fxor]; rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    rw [if_pos h, if_pos hy]
    simp only [map_mul, map_pow, Complex.conj_I]
    have hsign : starRingEnd ℂ (pauliSign b.1 y.1) = pauliSign b.1 y.1 := by
      unfold pauliSign; simp
    rw [hsign]
    have hxy : pauliSign b.1 y.1 = pauliSign b.1 x.1 * pauliSign b.1 a.1 := by
      rw [hy]; exact pauliSign_xor b.1 x.1 a.1
    rw [hxy]
    have hI : (-Complex.I) ^ bitInner a.1 b.1 * pauliSign b.1 a.1 = Complex.I ^ bitInner a.1 b.1 := by
      rw [pauliSign_comm]
      unfold pauliSign
      rw [← mul_pow]
      congr 1; ring
    calc (-Complex.I) ^ bitInner a.1 b.1 * (pauliSign b.1 x.1 * pauliSign b.1 a.1)
        = ((-Complex.I) ^ bitInner a.1 b.1 * pauliSign b.1 a.1) * pauliSign b.1 x.1 := by ring
      _ = Complex.I ^ bitInner a.1 b.1 * pauliSign b.1 x.1 := by rw [hI]
  · have hy : y ≠ fxor x a := by
      intro hy; apply h; subst hy; ext; dsimp [fxor]; rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    rw [if_neg h, if_neg hy, map_zero]

/-- For Hermitian `X`, `Tr(P_{a,b} X P_{c,e} X)` is purely real (`im = 0`). -/
lemma trace_pauli_mul_im_zero (n : ℕ) (a b c e : Fin (2 ^ n))
    (X : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (hX : X.IsHermitian) :
    (Matrix.trace (pauliMat n a b * X * pauliMat n c e * X)).im = 0 := by
  have hconj : starRingEnd ℂ (Matrix.trace (pauliMat n a b * X * pauliMat n c e * X)) =
      Matrix.trace (pauliMat n a b * X * pauliMat n c e * X) := by
    rw [← Complex.star_def, ← Matrix.trace_conjTranspose]
    simp only [Matrix.conjTranspose_mul, (pauliMat_isHermitian n a b).eq,
      (pauliMat_isHermitian n c e).eq, hX.eq]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  exact Complex.conj_eq_iff_im.mp hconj

set_option maxHeartbeats 400000 in
/-- **Exact Pauli–Parseval Identity**: for any four Hermitian matrices `X₁, X₂, X₃, X₄`,
  `G4 n X₁ X₂ X₃ X₄ = (2^n)^(-2) * ∑ p q, ∏ r, (Tr(P_p X_r P_q X_r)).re`. -/
theorem G4_eq_pauli_sum (n : ℕ)
    (X1 X2 X3 X4 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (h1 : X1.IsHermitian) (h2 : X2.IsHermitian) (h3 : X3.IsHermitian) (h4 : X4.IsHermitian) :
    G4 n X1 X2 X3 X4 =
      (((2 ^ n : ℕ) : ℝ) ^ 2)⁻¹ *
        ∑ p : Fin (2 ^ n) × Fin (2 ^ n), ∑ q : Fin (2 ^ n) × Fin (2 ^ n),
          (Matrix.trace (pauliMat n p.1 p.2 * X1 * pauliMat n q.1 q.2 * X1)).re *
          (Matrix.trace (pauliMat n p.1 p.2 * X2 * pauliMat n q.1 q.2 * X2)).re *
          (Matrix.trace (pauliMat n p.1 p.2 * X3 * pauliMat n q.1 q.2 * X3)).re *
          (Matrix.trace (pauliMat n p.1 p.2 * X4 * pauliMat n q.1 q.2 * X4)).re := by
  have hC : ((2 ^ n : ℕ) : ℂ) ^ 2 * (G4 n X1 X2 X3 X4 : ℂ) =
      ∑ p : Fin (2 ^ n) × Fin (2 ^ n), ∑ q : Fin (2 ^ n) × Fin (2 ^ n),
        Matrix.trace (pauliMat n p.1 p.2 * X1 * pauliMat n q.1 q.2 * X1) *
        Matrix.trace (pauliMat n p.1 p.2 * X2 * pauliMat n q.1 q.2 * X2) *
        Matrix.trace (pauliMat n p.1 p.2 * X3 * pauliMat n q.1 q.2 * X3) *
        Matrix.trace (pauliMat n p.1 p.2 * X4 * pauliMat n q.1 q.2 * X4) := by
    have hRHS : ∀ a b c e : Fin (2 ^ n),
        Matrix.trace (pauliMat n a b * X1 * pauliMat n c e * X1) *
        Matrix.trace (pauliMat n a b * X2 * pauliMat n c e * X2) *
        Matrix.trace (pauliMat n a b * X3 * pauliMat n c e * X3) *
        Matrix.trace (pauliMat n a b * X4 * pauliMat n c e * X4) =
        ∑ x1 : Fin (2 ^ n), ∑ y1 : Fin (2 ^ n),
        ∑ x2 : Fin (2 ^ n), ∑ y2 : Fin (2 ^ n),
        ∑ x3 : Fin (2 ^ n), ∑ y3 : Fin (2 ^ n),
        ∑ x4 : Fin (2 ^ n), ∑ y4 : Fin (2 ^ n),
          pauliSign b.1 (fxor (fxor (fxor x1 x2) x3) x4).1 *
          pauliSign e.1 (fxor (fxor (fxor y1 y2) y3) y4).1 *
          (X1 (fxor x1 a) y1 * X2 (fxor x2 a) y2 * X3 (fxor x3 a) y3 * X4 (fxor x4 a) y4) *
          starRingEnd ℂ (X1 x1 (fxor y1 c) * X2 x2 (fxor y2 c) * X3 x3 (fxor y3 c) * X4 x4 (fxor y4 c)) := by
      intro a b c e
      rw [trace_pauli_mul_eq n a b c e X1 h1, trace_pauli_mul_eq n a b c e X2 h2,
          trace_pauli_mul_eq n a b c e X3 h3, trace_pauli_mul_eq n a b c e X4 h4]
      have hI4 : (Complex.I ^ (bitInner a.1 b.1 + bitInner c.1 e.1)) ^ 4 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hpull : ∀ (cI S1 S2 S3 S4 : ℂ), cI ^ 4 = 1 →
          (cI * S1) * (cI * S2) * (cI * S3) * (cI * S4) = S1 * S2 * S3 * S4 := by
        intro cI S1 S2 S3 S4 hcI
        calc (cI * S1) * (cI * S2) * (cI * S3) * (cI * S4)
            = cI ^ 4 * (S1 * S2 * S3 * S4) := by ring
          _ = 1 * (S1 * S2 * S3 * S4) := by rw [hcI]
          _ = S1 * S2 * S3 * S4 := one_mul _
      rw [hpull _ _ _ _ _ hI4]
      have h4sum : ∀ (f1 f2 f3 f4 : Fin (2 ^ n) → Fin (2 ^ n) → ℂ),
          (∑ x1, ∑ y1, f1 x1 y1) * (∑ x2, ∑ y2, f2 x2 y2) *
          (∑ x3, ∑ y3, f3 x3 y3) * (∑ x4, ∑ y4, f4 x4 y4) =
          ∑ x1, ∑ y1, ∑ x2, ∑ y2, ∑ x3, ∑ y3, ∑ x4, ∑ y4,
            f1 x1 y1 * f2 x2 y2 * f3 x3 y3 * f4 x4 y4 := by
        intro f1 f2 f3 f4
        have h12 : (∑ x1, ∑ y1, f1 x1 y1) * (∑ x2, ∑ y2, f2 x2 y2) =
            ∑ x1, ∑ y1, ∑ x2, ∑ y2, f1 x1 y1 * f2 x2 y2 := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x1 _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun y1 _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x2 _ => Finset.mul_sum _ _ _
        have h123 : (∑ x1, ∑ y1, ∑ x2, ∑ y2, f1 x1 y1 * f2 x2 y2) * (∑ x3, ∑ y3, f3 x3 y3) =
            ∑ x1, ∑ y1, ∑ x2, ∑ y2, ∑ x3, ∑ y3, f1 x1 y1 * f2 x2 y2 * f3 x3 y3 := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [h12, h123]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [h4sum]
      refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun y1 _ =>
        Finset.sum_congr rfl fun x2 _ => Finset.sum_congr rfl fun y2 _ =>
        Finset.sum_congr rfl fun x3 _ => Finset.sum_congr rfl fun y3 _ =>
        Finset.sum_congr rfl fun x4 _ => Finset.sum_congr rfl fun y4 _ => ?_
      simp only [fxor, pauliSign_xor, map_mul]
      ring
    rw [Fintype.sum_prod_type]
    have hsplit : ∀ a : Fin (2 ^ n), ∑ b : Fin (2 ^ n),
        ∑ q : Fin (2 ^ n) × Fin (2 ^ n),
          Matrix.trace (pauliMat n a b * X1 * pauliMat n q.1 q.2 * X1) *
          Matrix.trace (pauliMat n a b * X2 * pauliMat n q.1 q.2 * X2) *
          Matrix.trace (pauliMat n a b * X3 * pauliMat n q.1 q.2 * X3) *
          Matrix.trace (pauliMat n a b * X4 * pauliMat n q.1 q.2 * X4) =
        ∑ b : Fin (2 ^ n), ∑ c : Fin (2 ^ n), ∑ e : Fin (2 ^ n),
          ∑ x1 : Fin (2 ^ n), ∑ y1 : Fin (2 ^ n),
          ∑ x2 : Fin (2 ^ n), ∑ y2 : Fin (2 ^ n),
          ∑ x3 : Fin (2 ^ n), ∑ y3 : Fin (2 ^ n),
          ∑ x4 : Fin (2 ^ n), ∑ y4 : Fin (2 ^ n),
            pauliSign b.1 (fxor (fxor (fxor x1 x2) x3) x4).1 *
            pauliSign e.1 (fxor (fxor (fxor y1 y2) y3) y4).1 *
            (X1 (fxor x1 a) y1 * X2 (fxor x2 a) y2 * X3 (fxor x3 a) y3 * X4 (fxor x4 a) y4) *
            starRingEnd ℂ (X1 x1 (fxor y1 c) * X2 x2 (fxor y2 c) * X3 x3 (fxor y3 c) * X4 x4 (fxor y4 c)) := by
      intro a
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => hRHS a b c e
    rw [Finset.sum_congr rfl fun a _ => hsplit a]
    have hLHS : ((2 ^ n : ℕ) : ℂ) ^ 2 * (G4 n X1 X2 X3 X4 : ℂ) =
        ((2 ^ n : ℕ) : ℂ) ^ 2 *
          ∑ u : Fin (2 ^ n), ∑ v : Fin (2 ^ n), ∑ u' : Fin (2 ^ n), ∑ v' : Fin (2 ^ n),
          ∑ x : Fin (2 ^ n), ∑ y : Fin (2 ^ n), ∑ x' : Fin (2 ^ n), ∑ y' : Fin (2 ^ n),
            (X1 x y * X2 (fxor x u) (fxor y u') * X3 (fxor x v) (fxor y v') * X4 (fxor (fxor x u) v) (fxor (fxor y u') v')) *
            starRingEnd ℂ (X1 x' y' * X2 (fxor x' u) (fxor y' u') * X3 (fxor x' v) (fxor y' v') * X4 (fxor (fxor x' u) v) (fxor (fxor y' u') v')) := by
      unfold G4 psi4
      simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sum, Complex.ofReal_natCast]
      have hne : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
      have hnorm : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = z * starRingEnd ℂ z := fun z => by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
      have hinner : ∀ u v u' v' : Fin (2 ^ n),
          (‖((2 ^ n : ℕ) : ℂ)⁻¹ *
            ∑ x, ∑ y, X1 x y * X2 (fxor x u) (fxor y u') * X3 (fxor x v) (fxor y v') * X4 (fxor (fxor x u) v) (fxor (fxor y u') v')‖ : ℂ) ^ 2 =
          (((2 ^ n : ℕ) : ℂ) ^ 2)⁻¹ *
            ∑ x, ∑ y, ∑ x', ∑ y',
              (X1 x y * X2 (fxor x u) (fxor y u') * X3 (fxor x v) (fxor y v') * X4 (fxor (fxor x u) v) (fxor (fxor y u') v')) *
              starRingEnd ℂ (X1 x' y' * X2 (fxor x' u) (fxor y' u') * X3 (fxor x' v) (fxor y' v') * X4 (fxor (fxor x' u) v) (fxor (fxor y' u') v')) := by
        intro u v u' v'
        rw [hnorm, map_mul, map_inv₀, map_natCast, map_sum]
        have hconj2 : ∀ x' : Fin (2 ^ n),
            starRingEnd ℂ (∑ y', X1 x' y' * X2 (fxor x' u) (fxor y' u') * X3 (fxor x' v) (fxor y' v') * X4 (fxor (fxor x' u) v) (fxor (fxor y' u') v')) =
            ∑ y', starRingEnd ℂ (X1 x' y' * X2 (fxor x' u) (fxor y' u') * X3 (fxor x' v) (fxor y' v') * X4 (fxor (fxor x' u) v) (fxor (fxor y' u') v')) :=
          fun _ => map_sum _ _ _
        simp_rw [hconj2]
        have hmul2 : ∀ (c1 : ℂ) (f g : Fin (2 ^ n) → Fin (2 ^ n) → ℂ),
            (c1 * ∑ x, ∑ y, f x y) * (c1 * ∑ x', ∑ y', g x' y') =
            (c1 * c1) * ∑ x, ∑ y, ∑ x', ∑ y', f x y * g x' y' := by
          intro c1 f g
          calc (c1 * ∑ x, ∑ y, f x y) * (c1 * ∑ x', ∑ y', g x' y')
              = (c1 * c1) * ((∑ x, ∑ y, f x y) * (∑ x', ∑ y', g x' y')) := by ring
            _ = (c1 * c1) * ∑ x, ∑ y, ∑ x', ∑ y', f x y * g x' y' := by
                congr 1
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun x _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun y _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun x' _ => Finset.mul_sum _ _ _
        rw [hmul2]
        congr 1
        field_simp [hne]
      have hstep : ∑ p : Fin (2 ^ n) × Fin (2 ^ n), ∑ q : Fin (2 ^ n) × Fin (2 ^ n),
            (‖((2 ^ n : ℕ) : ℂ)⁻¹ *
              ∑ x, ∑ y, X1 x y * X2 (fxor x p.1) (fxor y q.1) * X3 (fxor x p.2) (fxor y q.2) *
                X4 (fxor (fxor x p.1) p.2) (fxor (fxor y q.1) q.2)‖ : ℂ) ^ 2 =
          (((2 ^ n : ℕ) : ℂ) ^ 2)⁻¹ *
            ∑ u : Fin (2 ^ n), ∑ v : Fin (2 ^ n), ∑ u' : Fin (2 ^ n), ∑ v' : Fin (2 ^ n),
            ∑ x : Fin (2 ^ n), ∑ y : Fin (2 ^ n), ∑ x' : Fin (2 ^ n), ∑ y' : Fin (2 ^ n),
              (X1 x y * X2 (fxor x u) (fxor y u') * X3 (fxor x v) (fxor y v') * X4 (fxor (fxor x u) v) (fxor (fxor y u') v')) *
              starRingEnd ℂ (X1 x' y' * X2 (fxor x' u) (fxor y' u') * X3 (fxor x' v) (fxor y' v') * X4 (fxor (fxor x' u) v) (fxor (fxor y' u') v')) := by
        rw [Fintype.sum_prod_type]
        have hq : ∀ u v : Fin (2 ^ n),
            ∑ q : Fin (2 ^ n) × Fin (2 ^ n),
              (‖((2 ^ n : ℕ) : ℂ)⁻¹ *
                ∑ x, ∑ y, X1 x y * X2 (fxor x u) (fxor y q.1) * X3 (fxor x v) (fxor y q.2) *
                  X4 (fxor (fxor x u) v) (fxor (fxor y q.1) q.2)‖ : ℂ) ^ 2 =
            ∑ u' : Fin (2 ^ n), ∑ v' : Fin (2 ^ n),
              (((2 ^ n : ℕ) : ℂ) ^ 2)⁻¹ *
                ∑ x, ∑ y, ∑ x', ∑ y',
                  (X1 x y * X2 (fxor x u) (fxor y u') * X3 (fxor x v) (fxor y v') * X4 (fxor (fxor x u) v) (fxor (fxor y u') v')) *
                  starRingEnd ℂ (X1 x' y' * X2 (fxor x' u) (fxor y' u') * X3 (fxor x' v) (fxor y' v') * X4 (fxor (fxor x' u) v) (fxor (fxor y' u') v')) := by
          intro u v
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun v' _ => hinner u v u' v'
        rw [Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hq u v]
        simp_rw [← Finset.mul_sum]
      rw [hstep]
      field_simp [hne]
    rw [hLHS]
    have hswap : ∀ a c : Fin (2 ^ n),
        ∑ b : Fin (2 ^ n), ∑ e : Fin (2 ^ n),
          ∑ x1 : Fin (2 ^ n), ∑ y1 : Fin (2 ^ n),
          ∑ x2 : Fin (2 ^ n), ∑ y2 : Fin (2 ^ n),
          ∑ x3 : Fin (2 ^ n), ∑ y3 : Fin (2 ^ n),
          ∑ x4 : Fin (2 ^ n), ∑ y4 : Fin (2 ^ n),
            pauliSign b.1 (fxor (fxor (fxor x1 x2) x3) x4).1 *
            pauliSign e.1 (fxor (fxor (fxor y1 y2) y3) y4).1 *
            (X1 (fxor x1 a) y1 * X2 (fxor x2 a) y2 * X3 (fxor x3 a) y3 * X4 (fxor x4 a) y4) *
            starRingEnd ℂ (X1 x1 (fxor y1 c) * X2 x2 (fxor y2 c) * X3 x3 (fxor y3 c) * X4 x4 (fxor y4 c)) =
        ((2 ^ n : ℕ) : ℂ) ^ 2 *
          ∑ x1 : Fin (2 ^ n), ∑ y1 : Fin (2 ^ n),
          ∑ x2 : Fin (2 ^ n), ∑ y2 : Fin (2 ^ n),
          ∑ x3 : Fin (2 ^ n), ∑ y3 : Fin (2 ^ n),
            (X1 (fxor x1 a) y1 * X2 (fxor x2 a) y2 * X3 (fxor x3 a) y3 *
              X4 (fxor (fxor (fxor x1 x2) x3) a) (fxor (fxor y1 y2) y3)) *
            starRingEnd ℂ (X1 x1 (fxor y1 c) * X2 x2 (fxor y2 c) * X3 x3 (fxor y3 c) *
              X4 (fxor (fxor x1 x2) x3) (fxor (fxor (fxor y1 y2) y3) c)) := by
      intro a c
      trans ∑ x1 : Fin (2 ^ n), ∑ y1 : Fin (2 ^ n),
            ∑ x2 : Fin (2 ^ n), ∑ y2 : Fin (2 ^ n),
            ∑ x3 : Fin (2 ^ n), ∑ y3 : Fin (2 ^ n),
            ∑ x4 : Fin (2 ^ n), ∑ y4 : Fin (2 ^ n),
              (∑ b : Fin (2 ^ n), pauliSign b.1 (fxor (fxor (fxor x1 x2) x3) x4).1) *
              (∑ e : Fin (2 ^ n), pauliSign e.1 (fxor (fxor (fxor y1 y2) y3) y4).1) *
              (X1 (fxor x1 a) y1 * X2 (fxor x2 a) y2 * X3 (fxor x3 a) y3 * X4 (fxor x4 a) y4) *
              starRingEnd ℂ (X1 x1 (fxor y1 c) * X2 x2 (fxor y2 c) * X3 x3 (fxor y3 c) * X4 x4 (fxor y4 c))
      · have hpull : ∀ (f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) →
            Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → ℂ),
            (∑ b, ∑ e, ∑ x1, ∑ y1, ∑ x2, ∑ y2, ∑ x3, ∑ y3, ∑ x4, ∑ y4,
              f b e x1 y1 x2 y2 x3 y3 x4 y4) =
            (∑ x1, ∑ y1, ∑ x2, ∑ y2, ∑ x3, ∑ y3, ∑ x4, ∑ y4, ∑ b, ∑ e,
              f b e x1 y1 x2 y2 x3 y3 x4 y4) := by
          intro f
          have h1 : ∀ (g : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) →
              Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → ℂ),
              (∑ k, ∑ x1, ∑ y1, ∑ x2, ∑ y2, ∑ x3, ∑ y3, ∑ x4, ∑ y4, g k x1 y1 x2 y2 x3 y3 x4 y4) =
              (∑ x1, ∑ y1, ∑ x2, ∑ y2, ∑ x3, ∑ y3, ∑ x4, ∑ y4, ∑ k, g k x1 y1 x2 y2 x3 y3 x4 y4) := by
            intro g
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
            exact Finset.sum_comm
          calc ∑ b, ∑ e, ∑ x1, ∑ y1, ∑ x2, ∑ y2, ∑ x3, ∑ y3, ∑ x4, ∑ y4, f b e x1 y1 x2 y2 x3 y3 x4 y4
              = ∑ b, ∑ x1, ∑ y1, ∑ x2, ∑ y2, ∑ x3, ∑ y3, ∑ x4, ∑ y4, ∑ e, f b e x1 y1 x2 y2 x3 y3 x4 y4 :=
                Finset.sum_congr rfl fun b _ => h1 (fun e => f b e)
            _ = ∑ x1, ∑ y1, ∑ x2, ∑ y2, ∑ x3, ∑ y3, ∑ x4, ∑ y4, ∑ b, ∑ e, f b e x1 y1 x2 y2 x3 y3 x4 y4 :=
                h1 (fun b x1 y1 x2 y2 x3 y3 x4 y4 => ∑ e, f b e x1 y1 x2 y2 x3 y3 x4 y4)
        rw [hpull]
        refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun y1 _ =>
          Finset.sum_congr rfl fun x2 _ => Finset.sum_congr rfl fun y2 _ =>
          Finset.sum_congr rfl fun x3 _ => Finset.sum_congr rfl fun y3 _ =>
          Finset.sum_congr rfl fun x4 _ => Finset.sum_congr rfl fun y4 _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      · simp_rw [sum_pauliSign]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x1 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y1 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x2 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y2 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x3 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y3 _ => ?_
        rw [Finset.sum_eq_single (fxor (fxor x1 x2) x3)]
        · rw [Finset.sum_eq_single (fxor (fxor y1 y2) y3)]
          · have hx0 : (fxor (fxor (fxor x1 x2) x3) (fxor (fxor x1 x2) x3)).1 = 0 := Nat.xor_self _
            have hy0 : (fxor (fxor (fxor y1 y2) y3) (fxor (fxor y1 y2) y3)).1 = 0 := Nat.xor_self _
            rw [if_pos hx0, if_pos hy0]; ring
          · intro y4 _ hne
            have hyne : (fxor (fxor (fxor y1 y2) y3) y4).1 ≠ 0 := by
              intro h0; apply hne; ext
              have h1 : (fxor (fxor y1 y2) y3).1 ^^^ y4.1 = 0 := h0
              have := congrArg (fun t => (fxor (fxor y1 y2) y3).1 ^^^ t) h1
              simpa only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, Nat.xor_zero] using this
            rw [if_neg hyne]; ring
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro x4 _ hne
          refine Finset.sum_eq_zero fun y4 _ => ?_
          have hxne : (fxor (fxor (fxor x1 x2) x3) x4).1 ≠ 0 := by
            intro h0; apply hne; ext
            have h1 : (fxor (fxor x1 x2) x3).1 ^^^ x4.1 = 0 := h0
            have := congrArg (fun t => (fxor (fxor x1 x2) x3).1 ^^^ t) h1
            simpa only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, Nat.xor_zero] using this
          rw [if_neg hxne]; ring
        · intro h; exact absurd (Finset.mem_univ _) h
    have hbc : ∑ a : Fin (2 ^ n), ∑ b : Fin (2 ^ n), ∑ c : Fin (2 ^ n), ∑ e : Fin (2 ^ n),
        ∑ x1 : Fin (2 ^ n), ∑ y1 : Fin (2 ^ n),
        ∑ x2 : Fin (2 ^ n), ∑ y2 : Fin (2 ^ n),
        ∑ x3 : Fin (2 ^ n), ∑ y3 : Fin (2 ^ n),
        ∑ x4 : Fin (2 ^ n), ∑ y4 : Fin (2 ^ n),
          pauliSign b.1 (fxor (fxor (fxor x1 x2) x3) x4).1 *
          pauliSign e.1 (fxor (fxor (fxor y1 y2) y3) y4).1 *
          (X1 (fxor x1 a) y1 * X2 (fxor x2 a) y2 * X3 (fxor x3 a) y3 * X4 (fxor x4 a) y4) *
          starRingEnd ℂ (X1 x1 (fxor y1 c) * X2 x2 (fxor y2 c) * X3 x3 (fxor y3 c) * X4 x4 (fxor y4 c)) =
        ((2 ^ n : ℕ) : ℂ) ^ 2 *
        ∑ a : Fin (2 ^ n), ∑ c : Fin (2 ^ n),
        ∑ x1 : Fin (2 ^ n), ∑ y1 : Fin (2 ^ n),
        ∑ x2 : Fin (2 ^ n), ∑ y2 : Fin (2 ^ n),
        ∑ x3 : Fin (2 ^ n), ∑ y3 : Fin (2 ^ n),
          (X1 (fxor x1 a) y1 * X2 (fxor x2 a) y2 * X3 (fxor x3 a) y3 *
            X4 (fxor (fxor (fxor x1 x2) x3) a) (fxor (fxor y1 y2) y3)) *
          starRingEnd ℂ (X1 x1 (fxor y1 c) * X2 x2 (fxor y2 c) * X3 x3 (fxor y3 c) *
            X4 (fxor (fxor x1 x2) x3) (fxor (fxor (fxor y1 y2) y3) c)) := by
      rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm]
      rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => hswap a c]
      simp_rw [← Finset.mul_sum]
    rw [hbc]
    apply congrArg (((2 ^ n : ℕ) : ℂ) ^ 2 * ·)
    let T := Fin (2 ^ n) × Fin (2 ^ n) × Fin (2 ^ n) × Fin (2 ^ n) ×
             Fin (2 ^ n) × Fin (2 ^ n) × Fin (2 ^ n) × Fin (2 ^ n)
    let bij : T ≃ T :=
      { toFun := fun ⟨u, v, u', v', x, y, x', y'⟩ =>
          ⟨fxor x x', fxor y y', x', y, fxor x' u, fxor y u', fxor x' v, fxor y v'⟩
        invFun := fun ⟨a, c, x1, y1, x2, y2, x3, y3⟩ =>
          ⟨fxor x1 x2, fxor x1 x3, fxor y1 y2, fxor y1 y3, fxor x1 a, y1, x1, fxor y1 c⟩
        left_inv := fun ⟨u, v, u', v', x, y, x', y'⟩ => by
          refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl (Prod.ext rfl ?_))))))
          · ext; dsimp [fxor]; rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
          · ext; dsimp [fxor]; rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
          · ext; dsimp [fxor]; rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
          · ext; dsimp [fxor]; rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
          · ext; dsimp [fxor]; rw [Nat.xor_comm x x', ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
          · ext; dsimp [fxor]; rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
        right_inv := fun ⟨a, c, x1, y1, x2, y2, x3, y3⟩ => by
          refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))))))
          · ext; dsimp [fxor]; rw [Nat.xor_comm x1 a, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
          · ext; dsimp [fxor]; rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
          · ext; dsimp [fxor]; rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
          · ext; dsimp [fxor]; rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
          · ext; dsimp [fxor]; rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
          · ext; dsimp [fxor]; rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] }
    have hL_T : ∑ u : Fin (2 ^ n), ∑ v : Fin (2 ^ n), ∑ u' : Fin (2 ^ n), ∑ v' : Fin (2 ^ n),
        ∑ x : Fin (2 ^ n), ∑ y : Fin (2 ^ n), ∑ x' : Fin (2 ^ n), ∑ y' : Fin (2 ^ n),
          (X1 x y * X2 (fxor x u) (fxor y u') * X3 (fxor x v) (fxor y v') * X4 (fxor (fxor x u) v) (fxor (fxor y u') v')) *
          starRingEnd ℂ (X1 x' y' * X2 (fxor x' u) (fxor y' u') * X3 (fxor x' v) (fxor y' v') * X4 (fxor (fxor x' u) v) (fxor (fxor y' u') v')) =
        ∑ t : T,
          (X1 t.2.2.2.2.1 t.2.2.2.2.2.1 *
           X2 (fxor t.2.2.2.2.1 t.1) (fxor t.2.2.2.2.2.1 t.2.2.1) *
           X3 (fxor t.2.2.2.2.1 t.2.1) (fxor t.2.2.2.2.2.1 t.2.2.2.1) *
           X4 (fxor (fxor t.2.2.2.2.1 t.1) t.2.1) (fxor (fxor t.2.2.2.2.2.1 t.2.2.1) t.2.2.2.1)) *
          starRingEnd ℂ (X1 t.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2 *
           X2 (fxor t.2.2.2.2.2.2.1 t.1) (fxor t.2.2.2.2.2.2.2 t.2.2.1) *
           X3 (fxor t.2.2.2.2.2.2.1 t.2.1) (fxor t.2.2.2.2.2.2.2 t.2.2.2.1) *
           X4 (fxor (fxor t.2.2.2.2.2.2.1 t.1) t.2.1) (fxor (fxor t.2.2.2.2.2.2.2 t.2.2.1) t.2.2.2.1)) := by
      symm
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun _ _ => ?_
      exact Fintype.sum_prod_type _
    have hR_T : ∑ a : Fin (2 ^ n), ∑ c : Fin (2 ^ n),
        ∑ x1 : Fin (2 ^ n), ∑ y1 : Fin (2 ^ n),
        ∑ x2 : Fin (2 ^ n), ∑ y2 : Fin (2 ^ n),
        ∑ x3 : Fin (2 ^ n), ∑ y3 : Fin (2 ^ n),
          (X1 (fxor x1 a) y1 * X2 (fxor x2 a) y2 * X3 (fxor x3 a) y3 *
            X4 (fxor (fxor (fxor x1 x2) x3) a) (fxor (fxor y1 y2) y3)) *
          starRingEnd ℂ (X1 x1 (fxor y1 c) * X2 x2 (fxor y2 c) * X3 x3 (fxor y3 c) *
            X4 (fxor (fxor x1 x2) x3) (fxor (fxor (fxor y1 y2) y3) c)) =
        ∑ t : T,
          (X1 (fxor t.2.2.1 t.1) t.2.2.2.1 *
           X2 (fxor t.2.2.2.2.1 t.1) t.2.2.2.2.2.1 *
           X3 (fxor t.2.2.2.2.2.2.1 t.1) t.2.2.2.2.2.2.2 *
           X4 (fxor (fxor (fxor t.2.2.1 t.2.2.2.2.1) t.2.2.2.2.2.2.1) t.1)
              (fxor (fxor t.2.2.2.1 t.2.2.2.2.2.1) t.2.2.2.2.2.2.2)) *
          starRingEnd ℂ (X1 t.2.2.1 (fxor t.2.2.2.1 t.2.1) *
           X2 t.2.2.2.2.1 (fxor t.2.2.2.2.2.1 t.2.1) *
           X3 t.2.2.2.2.2.2.1 (fxor t.2.2.2.2.2.2.2 t.2.1) *
           X4 (fxor (fxor t.2.2.1 t.2.2.2.2.1) t.2.2.2.2.2.2.1)
              (fxor (fxor (fxor t.2.2.2.1 t.2.2.2.2.2.1) t.2.2.2.2.2.2.2) t.2.1)) := by
      symm
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun _ _ => ?_
      exact Fintype.sum_prod_type _
    rw [hL_T, hR_T]
    conv_rhs => rw [← Equiv.sum_comp bij]
    refine Finset.sum_congr rfl fun ⟨u, v, u', v', x, y, x', y'⟩ _ => ?_
    dsimp only [bij, Equiv.coe_fn_mk]
    have e1 : fxor x' (fxor x x') = x := by
      ext; dsimp [fxor]; rw [Nat.xor_comm x x', ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    have e2 : fxor (fxor x' u) (fxor x x') = fxor x u := by
      ext; dsimp [fxor]; rw [Nat.xor_comm x' u, Nat.xor_assoc, Nat.xor_comm x x', ← Nat.xor_assoc x' x' x,
        Nat.xor_self, Nat.zero_xor, Nat.xor_comm]
    have e3 : fxor (fxor x' v) (fxor x x') = fxor x v := by
      ext; dsimp [fxor]; rw [Nat.xor_comm x' v, Nat.xor_assoc, Nat.xor_comm x x', ← Nat.xor_assoc x' x' x,
        Nat.xor_self, Nat.zero_xor, Nat.xor_comm]
    have e4 : fxor (fxor x' (fxor x' u)) (fxor x' v) = fxor (fxor x' u) v := by
      ext; dsimp [fxor]; rw [← Nat.xor_assoc x' x' u, Nat.xor_self, Nat.zero_xor, ← Nat.xor_assoc u x' v, Nat.xor_comm u x']
    have e5 : fxor (fxor (fxor x' (fxor x' u)) (fxor x' v)) (fxor x x') = fxor (fxor x u) v := by
      rw [e4]; ext; dsimp [fxor]
      rw [Nat.xor_assoc x' u v, Nat.xor_comm x' (u ^^^ v), Nat.xor_assoc, Nat.xor_comm x x',
          ← Nat.xor_assoc x' x' x, Nat.xor_self, Nat.zero_xor, Nat.xor_comm (u ^^^ v) x, ← Nat.xor_assoc]
    have e6 : fxor (fxor y (fxor y u')) (fxor y v') = fxor (fxor y u') v' := by
      ext; dsimp [fxor]; rw [← Nat.xor_assoc y y u', Nat.xor_self, Nat.zero_xor, ← Nat.xor_assoc u' y v', Nat.xor_comm u' y]
    have e7 : fxor y (fxor y y') = y' := by
      ext; dsimp [fxor]; rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    have e8 : fxor (fxor y u') (fxor y y') = fxor y' u' := by
      ext; dsimp [fxor]; rw [Nat.xor_comm y u', Nat.xor_assoc, ← Nat.xor_assoc y y y', Nat.xor_self, Nat.zero_xor, Nat.xor_comm]
    have e9 : fxor (fxor y v') (fxor y y') = fxor y' v' := by
      ext; dsimp [fxor]; rw [Nat.xor_comm y v', Nat.xor_assoc, ← Nat.xor_assoc y y y', Nat.xor_self, Nat.zero_xor, Nat.xor_comm]
    have e10 : fxor (fxor (fxor y (fxor y u')) (fxor y v')) (fxor y y') = fxor (fxor y' u') v' := by
      rw [e6]; ext; dsimp [fxor]
      rw [Nat.xor_assoc y u' v', Nat.xor_comm y (u' ^^^ v'), Nat.xor_assoc, ← Nat.xor_assoc y y y',
          Nat.xor_self, Nat.zero_xor, Nat.xor_comm (u' ^^^ v') y', ← Nat.xor_assoc]
    rw [e5, e10, e1, e2, e3, e4, e6, e7, e8, e9]
  have hre := congrArg Complex.re hC
  have hLHS_re : (((2 ^ n : ℕ) : ℂ) ^ 2 * (G4 n X1 X2 X3 X4 : ℂ)).re =
      ((2 ^ n : ℕ) : ℝ) ^ 2 * G4 n X1 X2 X3 X4 := by
    norm_cast
  have hRHS_re : (∑ p : Fin (2 ^ n) × Fin (2 ^ n), ∑ q : Fin (2 ^ n) × Fin (2 ^ n),
      Matrix.trace (pauliMat n p.1 p.2 * X1 * pauliMat n q.1 q.2 * X1) *
      Matrix.trace (pauliMat n p.1 p.2 * X2 * pauliMat n q.1 q.2 * X2) *
      Matrix.trace (pauliMat n p.1 p.2 * X3 * pauliMat n q.1 q.2 * X3) *
      Matrix.trace (pauliMat n p.1 p.2 * X4 * pauliMat n q.1 q.2 * X4)).re =
      ∑ p : Fin (2 ^ n) × Fin (2 ^ n), ∑ q : Fin (2 ^ n) × Fin (2 ^ n),
        (Matrix.trace (pauliMat n p.1 p.2 * X1 * pauliMat n q.1 q.2 * X1)).re *
        (Matrix.trace (pauliMat n p.1 p.2 * X2 * pauliMat n q.1 q.2 * X2)).re *
        (Matrix.trace (pauliMat n p.1 p.2 * X3 * pauliMat n q.1 q.2 * X3)).re *
        (Matrix.trace (pauliMat n p.1 p.2 * X4 * pauliMat n q.1 q.2 * X4)).re := by
    simp only [Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    have hi1 := trace_pauli_mul_im_zero n p.1 p.2 q.1 q.2 X1 h1
    have hi2 := trace_pauli_mul_im_zero n p.1 p.2 q.1 q.2 X2 h2
    have hi3 := trace_pauli_mul_im_zero n p.1 p.2 q.1 q.2 X3 h3
    have hi4 := trace_pauli_mul_im_zero n p.1 p.2 q.1 q.2 X4 h4
    simp [Complex.mul_re, Complex.mul_im, hi1, hi2, hi3, hi4]
  rw [hLHS_re, hRHS_re] at hre
  have hne : ((2 ^ n : ℕ) : ℝ) ^ 2 ≠ 0 := by positivity
  rw [← hre]
  field_simp [hne]

/-- **Theorem 1 (Concrete, Unconditional Eighth-Root Subadditivity on All Hermitian Matrices)**:
For EVERY `n : ℕ` and ALL Hermitian matrices `A, B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ`,
  `(G_mat n (A + B)) ^ (1 / 8) ≤ (G_mat n A) ^ (1 / 8) + (G_mat n B) ^ (1 / 8)`. -/
theorem G_mat_eighth_root_subadd (n : ℕ)
    (A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (G_mat n (A + B)) ^ ((1 : ℝ) / 8) ≤
      (G_mat n A) ^ ((1 : ℝ) / 8) + (G_mat n B) ^ ((1 : ℝ) / 8) := by
  let ι := (Fin (2 ^ n) × Fin (2 ^ n)) × (Fin (2 ^ n) × Fin (2 ^ n))
  let a : ι → ℝ := fun pq => (Matrix.trace (pauliMat n pq.1.1 pq.1.2 * A * pauliMat n pq.2.1 pq.2.2 * A)).re
  let b : ι → ℝ := fun pq => (Matrix.trace (pauliMat n pq.1.1 pq.1.2 * B * pauliMat n pq.2.1 pq.2.2 * B)).re
  let c : ℝ := (((2 ^ n : ℕ) : ℝ) ^ 2)⁻¹
  have hc : 0 ≤ c := by positivity
  have hGA : G_mat n A = c * ∑ pq : ι, a pq ^ 4 := by
    unfold G_mat
    rw [G4_eq_pauli_sum n A A A A hA hA hA hA]
    congr 1
    rw [Fintype.sum_prod_type (f := fun pq : ι => a pq ^ 4)]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    dsimp only [a]; ring
  have hGB : G_mat n B = c * ∑ pq : ι, b pq ^ 4 := by
    unfold G_mat
    rw [G4_eq_pauli_sum n B B B B hB hB hB hB]
    congr 1
    rw [Fintype.sum_prod_type (f := fun pq : ι => b pq ^ 4)]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    dsimp only [b]; ring
  rw [hGA, hGB]
  apply eighth_root_subadd_core Finset.univ a b c (G_mat n (A + B)) hc (G_mat_nonneg n (A + B))
  let chooseM : Finset (Fin 4) → Fin 4 → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
    fun S r => if r ∈ S then A else B
  let vS : Finset (Fin 4) → EuclideanSpace ℂ ι :=
    fun S => WithLp.toLp 2 (fun pq => ((2 ^ n : ℕ) : ℂ) *
      psi4 n (chooseM S 0) (chooseM S 1) (chooseM S 2) (chooseM S 3) pq.1 pq.2)
  let vAB : EuclideanSpace ℂ ι :=
    WithLp.toLp 2 (fun pq => ((2 ^ n : ℕ) : ℂ) * psi4 n (A + B) (A + B) (A + B) (A + B) pq.1 pq.2)
  have hsum_v : vAB = ∑ S : Finset (Fin 4), vS S := by
    ext pq
    simp only [vAB, vS, WithLp.ofLp_sum, Finset.sum_apply, ← Finset.mul_sum]
    congr 1
    unfold psi4
    rw [← Finset.mul_sum]
    congr 1
    have hexp : ∀ x y : Fin (2 ^ n),
        (A + B) x y * (A + B) (fxor x pq.1.1) (fxor y pq.2.1) *
        (A + B) (fxor x pq.1.2) (fxor y pq.2.2) *
        (A + B) (fxor (fxor x pq.1.1) pq.1.2) (fxor (fxor y pq.2.1) pq.2.2) =
        ∑ S : Finset (Fin 4),
          chooseM S 0 x y * chooseM S 1 (fxor x pq.1.1) (fxor y pq.2.1) *
          chooseM S 2 (fxor x pq.1.2) (fxor y pq.2.2) *
          chooseM S 3 (fxor (fxor x pq.1.1) pq.1.2) (fxor (fxor y pq.2.1) pq.2.2) := by
      intro x y
      have hprod : ∀ f g : Fin 4 → ℂ,
          (f 0 + g 0) * (f 1 + g 1) * (f 2 + g 2) * (f 3 + g 3) =
          ∑ S : Finset (Fin 4),
            (if (0 : Fin 4) ∈ S then f 0 else g 0) *
            (if (1 : Fin 4) ∈ S then f 1 else g 1) *
            (if (2 : Fin 4) ∈ S then f 2 else g 2) *
            (if (3 : Fin 4) ∈ S then f 3 else g 3) := by
        intro f g
        have hp := Finset.prod_add (s := (Finset.univ : Finset (Fin 4))) f g
        rw [Fin.prod_univ_four] at hp
        rw [hp]
        refine Finset.sum_congr rfl fun S _ => ?_
        have h4 : (∏ r ∈ S, f r) * (∏ r ∈ Finset.univ \ S, g r) =
            ∏ r : Fin 4, (if r ∈ S then f r else g r) := by
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r => r ∈ S)
            (fun r => if r ∈ S then f r else g r)]
          congr 1
          · refine Finset.prod_congr (by ext r; simp) fun r hr => ?_
            simp [(Finset.mem_filter.mp hr).2]
          · refine Finset.prod_congr (by ext r; simp) fun r hr => ?_
            simp [(Finset.mem_filter.mp hr).2]
        rw [h4, Fin.prod_univ_four]
      let fA : Fin 4 → ℂ := fun r =>
        match r with
        | 0 => A x y
        | 1 => A (fxor x pq.1.1) (fxor y pq.2.1)
        | 2 => A (fxor x pq.1.2) (fxor y pq.2.2)
        | 3 => A (fxor (fxor x pq.1.1) pq.1.2) (fxor (fxor y pq.2.1) pq.2.2)
      let fB : Fin 4 → ℂ := fun r =>
        match r with
        | 0 => B x y
        | 1 => B (fxor x pq.1.1) (fxor y pq.2.1)
        | 2 => B (fxor x pq.1.2) (fxor y pq.2.2)
        | 3 => B (fxor (fxor x pq.1.1) pq.1.2) (fxor (fxor y pq.2.1) pq.2.2)
      have h := hprod fA fB
      simp only [Matrix.add_apply]
      rw [show A x y + B x y = fA 0 + fB 0 from rfl,
          show A (fxor x pq.1.1) (fxor y pq.2.1) + B (fxor x pq.1.1) (fxor y pq.2.1) = fA 1 + fB 1 from rfl,
          show A (fxor x pq.1.2) (fxor y pq.2.2) + B (fxor x pq.1.2) (fxor y pq.2.2) = fA 2 + fB 2 from rfl,
          show A (fxor (fxor x pq.1.1) pq.1.2) (fxor (fxor y pq.2.1) pq.2.2) +
               B (fxor (fxor x pq.1.1) pq.1.2) (fxor (fxor y pq.2.1) pq.2.2) = fA 3 + fB 3 from rfl,
          h]
      refine Finset.sum_congr rfl fun S _ => ?_
      dsimp only [fA, fB, chooseM]
      refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_) ?_ <;> (split_ifs <;> rfl)
    simp_rw [hexp]
    have hcomm : ∑ x : Fin (2 ^ n), ∑ y : Fin (2 ^ n), ∑ S : Finset (Fin 4),
          chooseM S 0 x y * chooseM S 1 (fxor x pq.1.1) (fxor y pq.2.1) *
          chooseM S 2 (fxor x pq.1.2) (fxor y pq.2.2) *
          chooseM S 3 (fxor (fxor x pq.1.1) pq.1.2) (fxor (fxor y pq.2.1) pq.2.2) =
        ∑ S : Finset (Fin 4), ∑ x : Fin (2 ^ n), ∑ y : Fin (2 ^ n),
          chooseM S 0 x y * chooseM S 1 (fxor x pq.1.1) (fxor y pq.2.1) *
          chooseM S 2 (fxor x pq.1.2) (fxor y pq.2.2) *
          chooseM S 3 (fxor (fxor x pq.1.1) pq.1.2) (fxor (fxor y pq.2.1) pq.2.2) := by
      have h1 : ∀ x : Fin (2 ^ n),
          ∑ y : Fin (2 ^ n), ∑ S : Finset (Fin 4),
            chooseM S 0 x y * chooseM S 1 (fxor x pq.1.1) (fxor y pq.2.1) *
            chooseM S 2 (fxor x pq.1.2) (fxor y pq.2.2) *
            chooseM S 3 (fxor (fxor x pq.1.1) pq.1.2) (fxor (fxor y pq.2.1) pq.2.2) =
          ∑ S : Finset (Fin 4), ∑ y : Fin (2 ^ n),
            chooseM S 0 x y * chooseM S 1 (fxor x pq.1.1) (fxor y pq.2.1) *
            chooseM S 2 (fxor x pq.1.2) (fxor y pq.2.2) *
            chooseM S 3 (fxor (fxor x pq.1.1) pq.1.2) (fxor (fxor y pq.2.1) pq.2.2) :=
        fun _ => Finset.sum_comm
      simp_rw [h1]
      exact Finset.sum_comm
    exact hcomm
  have hnorm_AB : ‖vAB‖ = Real.sqrt (G_mat n (A + B)) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    unfold G_mat G4 vAB
    rw [Fintype.sum_prod_type]
    simp only [norm_mul, Complex.norm_natCast, mul_pow, ← Finset.mul_sum]
  have hnorm_S : ∀ S : Finset (Fin 4),
      ‖vS S‖ = Real.sqrt (c * ∑ pq : ι, a pq ^ S.card * b pq ^ (4 - S.card)) := by
    intro S
    rw [EuclideanSpace.norm_eq]
    congr 1
    have hG4_eq : ∑ pq : ι, ‖vS S pq‖ ^ 2 =
        G4 n (chooseM S 0) (chooseM S 1) (chooseM S 2) (chooseM S 3) := by
      unfold G4 vS
      rw [Fintype.sum_prod_type]
      simp only [norm_mul, Complex.norm_natCast, mul_pow, ← Finset.mul_sum]
    rw [hG4_eq]
    have hH : ∀ r : Fin 4, (chooseM S r).IsHermitian := fun r => by
      dsimp [chooseM]; split_ifs <;> assumption
    rw [G4_eq_pauli_sum n _ _ _ _ (hH 0) (hH 1) (hH 2) (hH 3)]
    congr 1
    rw [Fintype.sum_prod_type (f := fun pq : ι => a pq ^ S.card * b pq ^ (4 - S.card))]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    have h4 : (Matrix.trace (pauliMat n p.1 p.2 * chooseM S 0 * pauliMat n q.1 q.2 * chooseM S 0)).re *
        (Matrix.trace (pauliMat n p.1 p.2 * chooseM S 1 * pauliMat n q.1 q.2 * chooseM S 1)).re *
        (Matrix.trace (pauliMat n p.1 p.2 * chooseM S 2 * pauliMat n q.1 q.2 * chooseM S 2)).re *
        (Matrix.trace (pauliMat n p.1 p.2 * chooseM S 3 * pauliMat n q.1 q.2 * chooseM S 3)).re =
        ∏ r : Fin 4, (if r ∈ S then a (p, q) else b (p, q)) := by
      rw [Fin.prod_univ_four]
      simp only [chooseM, a, b]
      refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_) ?_ <;> (split_ifs <;> rfl)
    rw [h4]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r : Fin 4 => r ∈ S)
      (fun r => if r ∈ S then a (p, q) else b (p, q))]
    have hf1 : ∏ r ∈ Finset.univ.filter (fun r : Fin 4 => r ∈ S), (if r ∈ S then a (p, q) else b (p, q)) =
        a (p, q) ^ S.card := by
      have heq : Finset.univ.filter (fun r : Fin 4 => r ∈ S) = S := by ext r; simp
      rw [heq]
      trans ∏ _r ∈ S, a (p, q)
      · exact Finset.prod_congr rfl fun r hr => by simp [hr]
      · rw [Finset.prod_const]
    have hf2 : ∏ r ∈ Finset.univ.filter (fun r : Fin 4 => r ∉ S), (if r ∈ S then a (p, q) else b (p, q)) =
        b (p, q) ^ (4 - S.card) := by
      have heq : Finset.univ.filter (fun r : Fin 4 => r ∉ S) = Finset.univ \ S := by ext r; simp
      rw [heq]
      trans ∏ _r ∈ Finset.univ \ S, b (p, q)
      · exact Finset.prod_congr rfl fun r hr => by simp [(Finset.mem_sdiff.mp hr).2]
      · rw [Finset.prod_const, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
    rw [hf1, hf2]
  calc Real.sqrt (G_mat n (A + B))
      = ‖vAB‖ := hnorm_AB.symm
    _ = ‖∑ S : Finset (Fin 4), vS S‖ := by rw [hsum_v]
    _ ≤ ∑ S : Finset (Fin 4), ‖vS S‖ := norm_sum_le _ _
    _ = ∑ S : Finset (Fin 4), Real.sqrt (c * ∑ pq : ι, a pq ^ S.card * b pq ^ (4 - S.card)) := by
        simp_rw [hnorm_S]

/-! ### Properties of the concrete nonlocal stabilizer purity `F_star n μ` -/

lemma unitary_entry_norm_le_one (n : ℕ) (V : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (i j : Fin (2 ^ n)) : ‖V.1 i j‖ ≤ 1 := by
  have hsq : ‖V.1 i j‖ ^ 2 ≤ 1 := by
    have hV : V.1 * star V.1 = 1 := Unitary.coe_mul_star_self V
    have hii : (V.1 * star V.1) i i = 1 := by rw [hV]; simp
    have hsum : ∑ k : Fin (2 ^ n), ‖V.1 i k‖ ^ 2 = 1 := by
      have hre := congrArg Complex.re hii
      rw [Matrix.mul_apply] at hre
      simp only [Complex.re_sum, Matrix.star_apply, Complex.star_def,
        Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re, Complex.one_re] at hre
      exact hre
    rw [← hsum]
    exact Finset.single_le_sum (fun k _ => sq_nonneg ‖V.1 i k‖) (Finset.mem_univ j)
  nlinarith [norm_nonneg (V.1 i j)]

/-- `F_star n μ` is bounded above over `V ∈ U(2^n)`. -/
lemma F_star_bddAbove (n : ℕ) (μ : Fin (2 ^ n) → ℝ) :
    BddAbove { r : ℝ | ∃ V : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ,
      r = G_mat n (V.1 * diagReal n μ * star V.1) } := by
  let M : ℝ := ∑ z : Fin (2 ^ n), |μ z|
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨((2 ^ n : ℕ) : ℝ) ^ 2 * ((2 ^ n : ℕ) : ℝ) ^ 4 *
      (((2 ^ n : ℕ) : ℝ) * M ^ 4) ^ 2, ?_⟩
  rintro r ⟨V, rfl⟩
  let N := V.1 * diagReal n μ * star V.1
  have hN : ∀ x y : Fin (2 ^ n), ‖N x y‖ ≤ M := by
    intro x y
    have hentry : N x y = ∑ z : Fin (2 ^ n), V.1 x z * (μ z : ℂ) * star (V.1 y z) := by
      simp only [N, Matrix.mul_apply, diagReal, Matrix.diagonal_apply, Matrix.star_apply]
      have h1 : ∀ k : Fin (2 ^ n),
          (∑ z : Fin (2 ^ n), V.1 x z * (if z = k then (μ z : ℂ) else 0)) * star (V.1 y k) =
          V.1 x k * (μ k : ℂ) * star (V.1 y k) := by
        intro k
        rw [Finset.sum_eq_single k]
        · simp
        · intro z _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [h1]
    rw [hentry]
    calc ‖∑ z : Fin (2 ^ n), V.1 x z * (μ z : ℂ) * star (V.1 y z)‖
        ≤ ∑ z : Fin (2 ^ n), ‖V.1 x z * (μ z : ℂ) * star (V.1 y z)‖ := norm_sum_le _ _
      _ ≤ ∑ z : Fin (2 ^ n), |μ z| := by
          refine Finset.sum_le_sum fun z _ => ?_
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star]
          have h1 := unitary_entry_norm_le_one n V x z
          have h2 := unitary_entry_norm_le_one n V y z
          have h1' := norm_nonneg (V.1 x z)
          have h2' := norm_nonneg (V.1 y z)
          have h3 : ‖V.1 x z‖ * |μ z| ≤ 1 * |μ z| :=
            mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
          calc ‖V.1 x z‖ * |μ z| * ‖V.1 y z‖
              ≤ (1 * |μ z|) * 1 := mul_le_mul h3 h2 h2' (by positivity)
            _ = |μ z| := by ring
  have hpsi : ∀ p q : Fin (2 ^ n) × Fin (2 ^ n),
      ‖psi4 n N N N N p q‖ ≤ ((2 ^ n : ℕ) : ℝ) * M ^ 4 := by
    intro p q
    unfold psi4
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hsum_le : ‖∑ x : Fin (2 ^ n), ∑ y : Fin (2 ^ n),
        N x y * N (fxor x p.1) (fxor y q.1) * N (fxor x p.2) (fxor y q.2) *
        N (fxor (fxor x p.1) p.2) (fxor (fxor y q.1) q.2)‖ ≤
        ((2 ^ n : ℕ) : ℝ) ^ 2 * M ^ 4 := by
      calc ‖∑ x : Fin (2 ^ n), ∑ y : Fin (2 ^ n),
              N x y * N (fxor x p.1) (fxor y q.1) * N (fxor x p.2) (fxor y q.2) *
              N (fxor (fxor x p.1) p.2) (fxor (fxor y q.1) q.2)‖
          ≤ ∑ x : Fin (2 ^ n), ∑ y : Fin (2 ^ n),
              ‖N x y * N (fxor x p.1) (fxor y q.1) * N (fxor x p.2) (fxor y q.2) *
              N (fxor (fxor x p.1) p.2) (fxor (fxor y q.1) q.2)‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
        _ ≤ ∑ _x : Fin (2 ^ n), ∑ _y : Fin (2 ^ n), M ^ 4 := by
            refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
            simp only [norm_mul]
            have hb1 := hN x y
            have hb2 := hN (fxor x p.1) (fxor y q.1)
            have hb3 := hN (fxor x p.2) (fxor y q.2)
            have hb4 := hN (fxor (fxor x p.1) p.2) (fxor (fxor y q.1) q.2)
            have h12 : ‖N x y‖ * ‖N (fxor x p.1) (fxor y q.1)‖ ≤ M * M :=
              mul_le_mul hb1 hb2 (norm_nonneg _) hM
            have h123 : ‖N x y‖ * ‖N (fxor x p.1) (fxor y q.1)‖ * ‖N (fxor x p.2) (fxor y q.2)‖ ≤ M * M * M :=
              mul_le_mul h12 hb3 (norm_nonneg _) (mul_nonneg hM hM)
            have h1234 := mul_le_mul h123 hb4 (norm_nonneg _) (mul_nonneg (mul_nonneg hM hM) hM)
            linarith [show M * M * M * M = M ^ 4 by ring]
        _ = ((2 ^ n : ℕ) : ℝ) ^ 2 * M ^ 4 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    have hpos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
    calc ((2 ^ n : ℕ) : ℝ)⁻¹ * ‖∑ x, ∑ y, _‖
        ≤ ((2 ^ n : ℕ) : ℝ)⁻¹ * (((2 ^ n : ℕ) : ℝ) ^ 2 * M ^ 4) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = ((2 ^ n : ℕ) : ℝ) * M ^ 4 := by field_simp [ne_of_gt hpos]
  unfold G_mat G4
  have hsum : ∑ p : Fin (2 ^ n) × Fin (2 ^ n), ∑ q : Fin (2 ^ n) × Fin (2 ^ n),
      ‖psi4 n N N N N p q‖ ^ 2 ≤
      ((2 ^ n : ℕ) : ℝ) ^ 4 * (((2 ^ n : ℕ) : ℝ) * M ^ 4) ^ 2 := by
    calc ∑ p : Fin (2 ^ n) × Fin (2 ^ n), ∑ q : Fin (2 ^ n) × Fin (2 ^ n), ‖psi4 n N N N N p q‖ ^ 2
        ≤ ∑ _p : Fin (2 ^ n) × Fin (2 ^ n), ∑ _q : Fin (2 ^ n) × Fin (2 ^ n),
            (((2 ^ n : ℕ) : ℝ) * M ^ 4) ^ 2 := by
          refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
          exact pow_le_pow_left₀ (norm_nonneg _) (hpsi p q) 2
      _ = ((2 ^ n : ℕ) : ℝ) ^ 4 * (((2 ^ n : ℕ) : ℝ) * M ^ 4) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_mul]
          ring
  calc ((2 ^ n : ℕ) : ℝ) ^ 2 * ∑ p, ∑ q, ‖psi4 n N N N N p q‖ ^ 2
      ≤ ((2 ^ n : ℕ) : ℝ) ^ 2 * (((2 ^ n : ℕ) : ℝ) ^ 4 * (((2 ^ n : ℕ) : ℝ) * M ^ 4) ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ = ((2 ^ n : ℕ) : ℝ) ^ 2 * ((2 ^ n : ℕ) : ℝ) ^ 4 * (((2 ^ n : ℕ) : ℝ) * M ^ 4) ^ 2 := by ring

lemma F_star_ge_G_mat (n : ℕ) (μ : Fin (2 ^ n) → ℝ) (V : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    G_mat n (V.1 * diagReal n μ * star V.1) ≤ F_star n μ :=
  le_csSup (F_star_bddAbove n μ) ⟨V, rfl⟩

/-- `F_CB n μ ≤ F_star n μ` (achieved at `V = I`). -/
theorem F_star_ge_F_CB (n : ℕ) (μ : Fin (2 ^ n) → ℝ) : F_CB n μ ≤ F_star n μ := by
  have h1 := F_star_ge_G_mat n μ 1
  simpa [G_mat_diag_eq_F_CB] using h1

theorem F_star_nonneg (n : ℕ) (μ : Fin (2 ^ n) → ℝ) : 0 ≤ F_star n μ :=
  le_trans (F_CB_nonneg n μ) (F_star_ge_F_CB n μ)

/-- **Concrete Eighth-Root Subadditivity of `F_star`**:
For ALL `n : ℕ` and ALL `α, β : Fin (2 ^ n) → ℝ`,
  `(F_star n (α + β)) ^ (1 / 8) ≤ (F_star n α) ^ (1 / 8) + (F_star n β) ^ (1 / 8)`. -/
theorem F_star_eighth_root_subadd (n : ℕ) (α β : Fin (2 ^ n) → ℝ) :
    (F_star n (fun x => α x + β x)) ^ ((1 : ℝ) / 8) ≤
      (F_star n α) ^ ((1 : ℝ) / 8) + (F_star n β) ^ ((1 : ℝ) / 8) := by
  have hα : 0 ≤ F_star n α := F_star_nonneg n α
  have hβ : 0 ≤ F_star n β := F_star_nonneg n β
  have hRHS : 0 ≤ (F_star n α) ^ ((1 : ℝ) / 8) + (F_star n β) ^ ((1 : ℝ) / 8) :=
    add_nonneg (Real.rpow_nonneg hα _) (Real.rpow_nonneg hβ _)
  have hsup : F_star n (fun x => α x + β x) ≤
      ((F_star n α) ^ ((1 : ℝ) / 8) + (F_star n β) ^ ((1 : ℝ) / 8)) ^ (8 : ℝ) := by
    have hne : Set.Nonempty { r : ℝ | ∃ V : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ,
      r = G_mat n (V.1 * diagReal n (fun x => α x + β x) * star V.1) } :=
      ⟨_, ⟨(1 : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ), rfl⟩⟩
    apply csSup_le hne
    rintro r ⟨V, rfl⟩
    let A := V.1 * diagReal n α * star V.1
    let B := V.1 * diagReal n β * star V.1
    have hA : A.IsHermitian := by
      simp only [Matrix.IsHermitian, A, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, (diagReal_isHermitian n α).eq, Matrix.mul_assoc]
    have hB : B.IsHermitian := by
      simp only [Matrix.IsHermitian, B, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, (diagReal_isHermitian n β).eq, Matrix.mul_assoc]
    have hAB : V.1 * diagReal n (fun x => α x + β x) * star V.1 = A + B := by
      rw [diagReal_add, Matrix.mul_add, Matrix.add_mul]
    rw [hAB]
    have h1 := G_mat_eighth_root_subadd n A B hA hB
    have h2 : (G_mat n A) ^ ((1 : ℝ) / 8) ≤ (F_star n α) ^ ((1 : ℝ) / 8) :=
      Real.rpow_le_rpow (G_mat_nonneg n A) (F_star_ge_G_mat n α V) (by norm_num)
    have h3 : (G_mat n B) ^ ((1 : ℝ) / 8) ≤ (F_star n β) ^ ((1 : ℝ) / 8) :=
      Real.rpow_le_rpow (G_mat_nonneg n B) (F_star_ge_G_mat n β V) (by norm_num)
    have h4 : (G_mat n (A + B)) ^ ((1 : ℝ) / 8) ≤
        (F_star n α) ^ ((1 : ℝ) / 8) + (F_star n β) ^ ((1 : ℝ) / 8) := by linarith
    calc G_mat n (A + B)
        = ((G_mat n (A + B)) ^ ((1 : ℝ) / 8)) ^ (8 : ℝ) := by
          rw [← Real.rpow_mul (G_mat_nonneg n (A + B))]; norm_num
      _ ≤ ((F_star n α) ^ ((1 : ℝ) / 8) + (F_star n β) ^ ((1 : ℝ) / 8)) ^ (8 : ℝ) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (G_mat_nonneg n (A + B)) _) h4 (by norm_num)
  calc (F_star n (fun x => α x + β x)) ^ ((1 : ℝ) / 8)
      ≤ (((F_star n α) ^ ((1 : ℝ) / 8) + (F_star n β) ^ ((1 : ℝ) / 8)) ^ (8 : ℝ)) ^ ((1 : ℝ) / 8) :=
        Real.rpow_le_rpow (F_star_nonneg n _) hsup (by norm_num)
    _ = (F_star n α) ^ ((1 : ℝ) / 8) + (F_star n β) ^ ((1 : ℝ) / 8) := by
        rw [← Real.rpow_mul hRHS]; norm_num

/-- Permutation matrix associated with a bijection `e : Fin (2 ^ n) ≃ Fin (2 ^ n)`. -/
def permMat (n : ℕ) (e : Fin (2 ^ n) ≃ Fin (2 ^ n)) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  fun x y => if x = e y then 1 else 0

lemma permMat_mem_unitary (n : ℕ) (e : Fin (2 ^ n) ≃ Fin (2 ^ n)) :
    permMat n e ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext x y
  simp only [Matrix.mul_apply, Matrix.star_apply, permMat, Matrix.one_apply]
  rw [Finset.sum_eq_single (e.symm x)]
  · simp only [Equiv.apply_symm_apply, ↓reduceIte, one_mul]
    by_cases h : x = y
    · subst h; simp
    · rw [if_neg h, if_neg (fun heq => h (by simpa using heq.symm)), star_zero]
  · intro z _ hne
    have : x ≠ e z := fun h => hne (by simp [h])
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Permutation invariance of `F_star`**: `F_star n (μ ∘ e) = F_star n μ`. -/
lemma permMat_conj_diagReal (n : ℕ) (μ : Fin (2 ^ n) → ℝ) (e : Fin (2 ^ n) ≃ Fin (2 ^ n)) :
    permMat n e * diagReal n (μ ∘ e) * star (permMat n e) = diagReal n μ := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.star_apply, permMat, diagReal, Matrix.diagonal_apply, Function.comp_apply]
  have hinner : ∀ k : Fin (2 ^ n),
      (∑ z : Fin (2 ^ n), (if x = e z then (1 : ℂ) else 0) * (if z = k then ((μ (e z) : ℝ) : ℂ) else 0)) *
        star (if y = e k then (1 : ℂ) else 0) =
      if x = e k ∧ y = e k then ((μ (e k) : ℝ) : ℂ) else 0 := by
    intro k
    rw [Finset.sum_eq_single k]
    · by_cases hx : x = e k <;> by_cases hy : y = e k <;> simp [hx, hy]
    · intro z _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner]
  rw [Finset.sum_eq_single (e.symm x)]
  · simp only [Equiv.apply_symm_apply, true_and]
    by_cases h : x = y
    · subst h; simp
    · rw [if_neg h, if_neg (Ne.symm h)]
  · intro k _ hne
    have : x ≠ e k := fun h => hne (by simp [h])
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma F_star_le_of_unitary_conj (n : ℕ) (μ1 μ2 : Fin (2 ^ n) → ℝ)
    (P : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (hconj : P.1 * diagReal n μ1 * star P.1 = diagReal n μ2) :
    F_star n μ1 ≤ F_star n μ2 := by
  have hne : Set.Nonempty { r : ℝ | ∃ V : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ,
    r = G_mat n (V.1 * diagReal n μ1 * star V.1) } :=
    ⟨_, ⟨(1 : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ), rfl⟩⟩
  apply csSup_le hne
  rintro r ⟨V, rfl⟩
  let Q : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := V * star P
  have hQ : Q.1 * diagReal n μ2 * star Q.1 = V.1 * diagReal n μ1 * star V.1 := by
    have h1 : Q.1 = V.1 * star P.1 := by
      rfl
    have hP1 : star P.1 * P.1 = 1 := (Unitary.mem_iff.mp P.2).1
    rw [h1, star_mul, star_star, ← hconj]
    calc (V.1 * star P.1) * (P.1 * diagReal n μ1 * star P.1) * (P.1 * star V.1)
        = V.1 * (star P.1 * P.1) * diagReal n μ1 * (star P.1 * P.1) * star V.1 := by
          simp only [mul_assoc]
      _ = V.1 * diagReal n μ1 * star V.1 := by rw [hP1, mul_one, mul_one]
  rw [← hQ]
  exact F_star_ge_G_mat n μ2 Q

lemma F_star_eq_of_unitary_conj (n : ℕ) (μ1 μ2 : Fin (2 ^ n) → ℝ)
    (P : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (hconj : P.1 * diagReal n μ1 * star P.1 = diagReal n μ2) :
    F_star n μ1 = F_star n μ2 := by
  refine le_antisymm (F_star_le_of_unitary_conj n μ1 μ2 P hconj) ?_
  have hconj' : (star P).1 * diagReal n μ2 * star (star P).1 = diagReal n μ1 := by
    have hP1 : star P.1 * P.1 = 1 := (Unitary.mem_iff.mp P.2).1
    have hS : (star P).1 = star P.1 := rfl
    rw [hS, star_star, ← hconj]
    calc star P.1 * (P.1 * diagReal n μ1 * star P.1) * P.1
        = (star P.1 * P.1) * diagReal n μ1 * (star P.1 * P.1) := by simp only [mul_assoc]
      _ = diagReal n μ1 := by rw [hP1, one_mul, mul_one]
  exact F_star_le_of_unitary_conj n μ2 μ1 (star P) hconj'

/-- **Permutation invariance of `F_star`**: `F_star n (μ ∘ e) = F_star n μ`. -/
theorem F_star_perm_eq (n : ℕ) (μ : Fin (2 ^ n) → ℝ) (e : Fin (2 ^ n) ≃ Fin (2 ^ n)) :
    F_star n (μ ∘ e) = F_star n μ :=
  F_star_eq_of_unitary_conj n (μ ∘ e) μ ⟨permMat n e, permMat_mem_unitary n e⟩
    (permMat_conj_diagReal n μ e)

/-! ### Bell-pair inflation: `(2^r)^4 * F_star n μ ≤ F_star (n + r) (inflate n r μ)` -/

/-- Block-Kronecker embedding `N ⊗ I_{2^r}` on `Fin (2 ^ (n + r))`. -/
def kronId (n r : ℕ) (N : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    Matrix (Fin (2 ^ (n + r))) (Fin (2 ^ (n + r))) ℂ :=
  fun x y => if x.1 % 2 ^ r = y.1 % 2 ^ r then
    N ⟨x.1 / 2 ^ r, by rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]; exact x.2⟩
      ⟨y.1 / 2 ^ r, by rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]; exact y.2⟩
  else 0

lemma kronId_mul (n r : ℕ) (A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    kronId n r A * kronId n r B = kronId n r (A * B) := by
  ext x y
  simp only [Matrix.mul_apply, kronId]
  by_cases hxy : x.1 % 2 ^ r = y.1 % 2 ^ r
  · rw [if_pos hxy]
    -- Restrict sum over z to z.1 % 2^r = x.1 % 2^r, parameterized by q : Fin (2^n) via z = q * 2^r + (x % 2^r)
    have hpos : 0 < 2 ^ r := by positivity
    symm
    refine Finset.sum_bij_ne_zero
      (fun q _ _ => ⟨q.1 * 2 ^ r + x.1 % 2 ^ r, by
        have h2 : x.1 % 2 ^ r < 2 ^ r := Nat.mod_lt _ hpos
        calc q.1 * 2 ^ r + x.1 % 2 ^ r < (q.1 + 1) * 2 ^ r := by nlinarith
          _ ≤ 2 ^ n * 2 ^ r := Nat.mul_le_mul_right _ q.2
          _ = 2 ^ (n + r) := (pow_add 2 n r).symm⟩) ?_ ?_ ?_ ?_
    · intro _ _ _; exact Finset.mem_univ _
    · intro a _ _ b _ _ h
      have hval := congrArg Fin.val h
      dsimp only at hval
      ext
      have := Nat.eq_of_mul_eq_mul_right hpos (by omega : a.1 * 2 ^ r = b.1 * 2 ^ r)
      exact this
    · intro z _ hz
      have hzx : x.1 % 2 ^ r = z.1 % 2 ^ r := by
        by_contra hne; apply hz; simp [if_neg hne]
      have hq : z.1 / 2 ^ r < 2 ^ n := by
        rw [Nat.div_lt_iff_lt_mul hpos, ← pow_add]; exact z.2
      refine ⟨⟨z.1 / 2 ^ r, hq⟩, Finset.mem_univ _, ?_, ?_⟩
      · intro h0; apply hz
        rw [if_pos hzx, if_pos (hzx.symm.trans hxy)]; exact h0
      · ext; dsimp only; rw [hzx, mul_comm, Nat.div_add_mod]
    · intro q _ _
      have hmod : (q.1 * 2 ^ r + x.1 % 2 ^ r) % 2 ^ r = x.1 % 2 ^ r := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_mod_of_dvd _ (dvd_refl _)]
      have hdiv : (q.1 * 2 ^ r + x.1 % 2 ^ r) / 2 ^ r = q.1 := by
        rw [mul_comm q.1, Nat.mul_add_div hpos, Nat.div_eq_of_lt (Nat.mod_lt _ hpos), add_zero]
      rw [if_pos hmod.symm, if_pos (hmod.trans hxy)]
      have hfin : (⟨(q.1 * 2 ^ r + x.1 % 2 ^ r) / 2 ^ r,
          by rw [Nat.div_lt_iff_lt_mul hpos, ← pow_add]; have h2 : x.1 % 2 ^ r < 2 ^ r := Nat.mod_lt _ hpos; calc q.1 * 2 ^ r + x.1 % 2 ^ r < (q.1 + 1) * 2 ^ r := by nlinarith
          _ ≤ 2 ^ n * 2 ^ r := Nat.mul_le_mul_right _ q.2
          _ = 2 ^ (n + r) := (pow_add 2 n r).symm⟩ : Fin (2 ^ n)) = q :=
        Fin.ext hdiv
      simp only [hfin]
  · rw [if_neg hxy]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases h1 : x.1 % 2 ^ r = z.1 % 2 ^ r
    · rw [if_pos h1, if_neg (fun h2 => hxy (h1.trans h2)), mul_zero]
    · rw [if_neg h1, zero_mul]

lemma kronId_star (n r : ℕ) (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    star (kronId n r A) = kronId n r (star A) := by
  ext x y
  simp only [Matrix.star_apply, kronId]
  by_cases h : x.1 % 2 ^ r = y.1 % 2 ^ r
  · rw [if_pos h.symm, if_pos h]
  · rw [if_neg (Ne.symm h), if_neg h, star_zero]

lemma kronId_one (n r : ℕ) : kronId n r (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) = 1 := by
  ext x y
  simp only [kronId, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · by_cases hmod : x.1 % 2 ^ r = y.1 % 2 ^ r
    · rw [if_pos hmod, if_neg hxy]
      have hdiv : x.1 / 2 ^ r ≠ y.1 / 2 ^ r := by
        intro heq; apply hxy; ext
        have hx := Nat.div_add_mod x.1 (2 ^ r)
        have hy := Nat.div_add_mod y.1 (2 ^ r)
        rw [heq, hmod] at hx; omega
      rw [if_neg (fun h => hdiv (congrArg Fin.val h))]
    · rw [if_neg hmod, if_neg hxy]

lemma kronId_diagReal_eq_inflate (n r : ℕ) (μ : Fin (2 ^ n) → ℝ) :
    kronId n r (diagReal n μ) = diagReal (n + r) (inflate n r μ) := by
  ext x y
  simp only [kronId, diagReal, Matrix.diagonal_apply, inflate]
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [if_neg hxy]
    by_cases hmod : x.1 % 2 ^ r = y.1 % 2 ^ r
    · rw [if_pos hmod]
      have hdiv : x.1 / 2 ^ r ≠ y.1 / 2 ^ r := by
        intro heq; apply hxy; ext
        have hx := Nat.div_add_mod x.1 (2 ^ r)
        have hy := Nat.div_add_mod y.1 (2 ^ r)
        rw [heq, hmod] at hx; omega
      rw [if_neg (fun h => hdiv (congrArg Fin.val h))]
    · rw [if_neg hmod]

/-- Helper: bitwise XOR commutes with `/ 2^r` and `% 2^r`. -/
lemma xor_div_two_pow (a b r : ℕ) : (a ^^^ b) / 2 ^ r = (a / 2 ^ r) ^^^ (b / 2 ^ r) := by
  rw [← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow]
  exact Nat.shiftRight_xor_distrib

lemma xor_mod_two_pow (a b r : ℕ) : (a ^^^ b) % 2 ^ r = (a % 2 ^ r) ^^^ (b % 2 ^ r) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_xor,
      Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hi : i < r <;> simp [hi]

/-- Exact Bell-pair scaling for `G_mat`:
`G_mat (n + r) (kronId n r N) = ((2 ^ r : ℕ) : ℝ) ^ 4 * G_mat n N`. -/
theorem G_mat_kronId (n r : ℕ) (N : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    G_mat (n + r) (kronId n r N) = ((2 ^ r : ℕ) : ℝ) ^ 4 * G_mat n N := by
  have hpos : 0 < 2 ^ r := by positivity
  let split : Fin (2 ^ (n + r)) ≃ Fin (2 ^ n) × Fin (2 ^ r) :=
    { toFun := fun x =>
        (⟨x.1 / 2 ^ r, by rw [Nat.div_lt_iff_lt_mul hpos, ← pow_add]; exact x.2⟩,
         ⟨x.1 % 2 ^ r, Nat.mod_lt _ hpos⟩)
      invFun := fun qr =>
        ⟨qr.1.1 * 2 ^ r + qr.2.1, by
          calc qr.1.1 * 2 ^ r + qr.2.1 < (qr.1.1 + 1) * 2 ^ r := by nlinarith [qr.2.2]
          _ ≤ 2 ^ n * 2 ^ r := Nat.mul_le_mul_right _ qr.1.2
          _ = 2 ^ (n + r) := (pow_add 2 n r).symm⟩
      left_inv := fun x => by ext; dsimp only; rw [mul_comm, Nat.div_add_mod]
      right_inv := fun ⟨q, s⟩ => by
        ext
        · dsimp only; rw [mul_comm q.1, Nat.mul_add_div hpos, Nat.div_eq_of_lt s.2, add_zero]
        · dsimp only; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt s.2] }
  have hpsi : ∀ p q : Fin (2 ^ (n + r)) × Fin (2 ^ (n + r)),
      psi4 (n + r) (kronId n r N) (kronId n r N) (kronId n r N) (kronId n r N) p q =
      if p.1.1 % 2 ^ r = q.1.1 % 2 ^ r ∧ p.2.1 % 2 ^ r = q.2.1 % 2 ^ r then
        psi4 n N N N N ((split p.1).1, (split p.2).1) ((split q.1).1, (split q.2).1)
      else 0 := by
    intro p q
    unfold psi4
    by_cases hmod : p.1.1 % 2 ^ r = q.1.1 % 2 ^ r ∧ p.2.1 % 2 ^ r = q.2.1 % 2 ^ r
    · rw [if_pos hmod]
      have hx_comp : ∑ x : Fin (2 ^ (n + r)), ∑ y : Fin (2 ^ (n + r)),
          kronId n r N x y *
          kronId n r N (fxor x p.1) (fxor y q.1) *
          kronId n r N (fxor x p.2) (fxor y q.2) *
          kronId n r N (fxor (fxor x p.1) p.2) (fxor (fxor y q.1) q.2) =
        ∑ xr : Fin (2 ^ n) × Fin (2 ^ r), ∑ y : Fin (2 ^ (n + r)),
          kronId n r N (split.symm xr) y *
          kronId n r N (fxor (split.symm xr) p.1) (fxor y q.1) *
          kronId n r N (fxor (split.symm xr) p.2) (fxor y q.2) *
          kronId n r N (fxor (fxor (split.symm xr) p.1) p.2) (fxor (fxor y q.1) q.2) :=
        (Equiv.sum_comp split.symm _).symm
      rw [hx_comp]
      have hy_comp : ∀ xr : Fin (2 ^ n) × Fin (2 ^ r),
          ∑ y : Fin (2 ^ (n + r)),
            kronId n r N (split.symm xr) y *
            kronId n r N (fxor (split.symm xr) p.1) (fxor y q.1) *
            kronId n r N (fxor (split.symm xr) p.2) (fxor y q.2) *
            kronId n r N (fxor (fxor (split.symm xr) p.1) p.2) (fxor (fxor y q.1) q.2) =
          ∑ yq : Fin (2 ^ n),
            N xr.1 yq *
            N (fxor xr.1 (split p.1).1) (fxor yq (split q.1).1) *
            N (fxor xr.1 (split p.2).1) (fxor yq (split q.2).1) *
            N (fxor (fxor xr.1 (split p.1).1) (split p.2).1) (fxor (fxor yq (split q.1).1) (split q.2).1) := by
        intro ⟨xq, xs⟩
        rw [← Equiv.sum_comp split.symm, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun yq _ => ?_
        rw [Finset.sum_eq_single xs]
        · have hx_mod : (split.symm (xq, xs)).1 % 2 ^ r = xs.1 := by
            dsimp [split]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt xs.2]
          have hy_mod : (split.symm (yq, xs)).1 % 2 ^ r = xs.1 := by
            dsimp [split]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt xs.2]
          have hx_div : (split.symm (xq, xs)).1 / 2 ^ r = xq.1 := by
            dsimp [split]; rw [mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt xs.2, add_zero]
          have hy_div : (split.symm (yq, xs)).1 / 2 ^ r = yq.1 := by
            dsimp [split]; rw [mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt xs.2, add_zero]
          have hm1 : (fxor (split.symm (xq, xs)) p.1).1 % 2 ^ r =
              (fxor (split.symm (yq, xs)) q.1).1 % 2 ^ r := by
            dsimp [fxor]; rw [xor_mod_two_pow, xor_mod_two_pow, hx_mod, hy_mod, hmod.1]
          have hm2 : (fxor (split.symm (xq, xs)) p.2).1 % 2 ^ r =
              (fxor (split.symm (yq, xs)) q.2).1 % 2 ^ r := by
            dsimp [fxor]; rw [xor_mod_two_pow, xor_mod_two_pow, hx_mod, hy_mod, hmod.2]
          have hm3 : (fxor (fxor (split.symm (xq, xs)) p.1) p.2).1 % 2 ^ r =
              (fxor (fxor (split.symm (yq, xs)) q.1) q.2).1 % 2 ^ r := by
            dsimp [fxor]; rw [xor_mod_two_pow, xor_mod_two_pow, xor_mod_two_pow, xor_mod_two_pow,
              hx_mod, hy_mod, hmod.1, hmod.2]
          unfold kronId
          rw [if_pos (hx_mod.trans hy_mod.symm), if_pos hm1, if_pos hm2, if_pos hm3]
          have c1 : (⟨(split.symm (xq, xs)).1 / 2 ^ r, by rw [Nat.div_lt_iff_lt_mul hpos, ← pow_add]; exact (split.symm (xq, xs)).2⟩ : Fin (2 ^ n)) = xq := Fin.ext hx_div
          have c2 : (⟨(split.symm (yq, xs)).1 / 2 ^ r, by rw [Nat.div_lt_iff_lt_mul hpos, ← pow_add]; exact (split.symm (yq, xs)).2⟩ : Fin (2 ^ n)) = yq := Fin.ext hy_div
          have c3 : (⟨(fxor (split.symm (xq, xs)) p.1).1 / 2 ^ r, by rw [Nat.div_lt_iff_lt_mul hpos, ← pow_add]; exact (fxor (split.symm (xq, xs)) p.1).2⟩ : Fin (2 ^ n)) = fxor xq (split p.1).1 :=
            Fin.ext (by dsimp only [fxor]; rw [xor_div_two_pow, hx_div]; rfl)
          have c4 : (⟨(fxor (split.symm (yq, xs)) q.1).1 / 2 ^ r, by rw [Nat.div_lt_iff_lt_mul hpos, ← pow_add]; exact (fxor (split.symm (yq, xs)) q.1).2⟩ : Fin (2 ^ n)) = fxor yq (split q.1).1 :=
            Fin.ext (by dsimp only [fxor]; rw [xor_div_two_pow, hy_div]; rfl)
          have c5 : (⟨(fxor (split.symm (xq, xs)) p.2).1 / 2 ^ r, by rw [Nat.div_lt_iff_lt_mul hpos, ← pow_add]; exact (fxor (split.symm (xq, xs)) p.2).2⟩ : Fin (2 ^ n)) = fxor xq (split p.2).1 :=
            Fin.ext (by dsimp only [fxor]; rw [xor_div_two_pow, hx_div]; rfl)
          have c6 : (⟨(fxor (split.symm (yq, xs)) q.2).1 / 2 ^ r, by rw [Nat.div_lt_iff_lt_mul hpos, ← pow_add]; exact (fxor (split.symm (yq, xs)) q.2).2⟩ : Fin (2 ^ n)) = fxor yq (split q.2).1 :=
            Fin.ext (by dsimp only [fxor]; rw [xor_div_two_pow, hy_div]; rfl)
          have c7 : (⟨(fxor (fxor (split.symm (xq, xs)) p.1) p.2).1 / 2 ^ r, by rw [Nat.div_lt_iff_lt_mul hpos, ← pow_add]; exact (fxor (fxor (split.symm (xq, xs)) p.1) p.2).2⟩ : Fin (2 ^ n)) = fxor (fxor xq (split p.1).1) (split p.2).1 :=
            Fin.ext (by dsimp only [fxor]; rw [xor_div_two_pow, xor_div_two_pow, hx_div]; rfl)
          have c8 : (⟨(fxor (fxor (split.symm (yq, xs)) q.1) q.2).1 / 2 ^ r, by rw [Nat.div_lt_iff_lt_mul hpos, ← pow_add]; exact (fxor (fxor (split.symm (yq, xs)) q.1) q.2).2⟩ : Fin (2 ^ n)) = fxor (fxor yq (split q.1).1) (split q.2).1 :=
            Fin.ext (by dsimp only [fxor]; rw [xor_div_two_pow, xor_div_two_pow, hy_div]; rfl)
          simp only [c1, c2, c3, c4, c5, c6, c7, c8]
        · intro ys _ hne
          have hne_mod : (split.symm (xq, xs)).1 % 2 ^ r ≠ (split.symm (yq, ys)).1 % 2 ^ r := by
            dsimp [split]
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt xs.2,
                Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ys.2]
            exact fun h => hne (Fin.ext h.symm)
          unfold kronId; rw [if_neg hne_mod]; ring
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hy_comp]
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      have hne : ((2 ^ r : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
      have hpowC : ((2 ^ (n + r) : ℕ) : ℂ) = ((2 ^ n : ℕ) : ℂ) * ((2 ^ r : ℕ) : ℂ) := by
        rw [pow_add]; push_cast; rfl
      rw [hpowC]
      field_simp [hne]
    · rw [if_neg hmod]
      have h0 : ∑ x : Fin (2 ^ (n + r)), ∑ y : Fin (2 ^ (n + r)),
          kronId n r N x y *
          kronId n r N (fxor x p.1) (fxor y q.1) *
          kronId n r N (fxor x p.2) (fxor y q.2) *
          kronId n r N (fxor (fxor x p.1) p.2) (fxor (fxor y q.1) q.2) = 0 := by
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
        by_cases hxy : x.1 % 2 ^ r = y.1 % 2 ^ r
        · by_cases h1 : p.1.1 % 2 ^ r = q.1.1 % 2 ^ r
          · have h2 : p.2.1 % 2 ^ r ≠ q.2.1 % 2 ^ r := fun h2 => hmod ⟨h1, h2⟩
            have hne2 : (fxor x p.2).1 % 2 ^ r ≠ (fxor y q.2).1 % 2 ^ r := by
              intro heq; apply h2
              dsimp [fxor] at heq
              rw [xor_mod_two_pow, xor_mod_two_pow, hxy] at heq
              have := congrArg (fun t => (y.1 % 2 ^ r) ^^^ t) heq
              simpa only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] using this
            unfold kronId; rw [if_neg hne2]; ring
          · have hne1 : (fxor x p.1).1 % 2 ^ r ≠ (fxor y q.1).1 % 2 ^ r := by
              intro heq; apply h1
              dsimp [fxor] at heq
              rw [xor_mod_two_pow, xor_mod_two_pow, hxy] at heq
              have := congrArg (fun t => (y.1 % 2 ^ r) ^^^ t) heq
              simpa only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] using this
            unfold kronId; rw [if_neg hne1]; ring
        · unfold kronId; rw [if_neg hxy]; ring
      rw [h0, mul_zero]
  unfold G_mat G4
  simp_rw [hpsi]
  let split2 : Fin (2 ^ (n + r)) × Fin (2 ^ (n + r)) ≃
      (Fin (2 ^ n) × Fin (2 ^ n)) × (Fin (2 ^ r) × Fin (2 ^ r)) :=
    { toFun := fun ⟨a, b⟩ => (((split a).1, (split b).1), ((split a).2, (split b).2))
      invFun := fun ⟨⟨aq, bq⟩, ⟨as, bs⟩⟩ => (split.symm (aq, as), split.symm (bq, bs))
      left_inv := fun ⟨a, b⟩ => by simp
      right_inv := fun ⟨⟨aq, bq⟩, ⟨as, bs⟩⟩ => by simp }
  rw [← Equiv.sum_comp split2.symm]
  have hinner : ∀ p : (Fin (2 ^ n) × Fin (2 ^ n)) × (Fin (2 ^ r) × Fin (2 ^ r)),
      ∑ q : Fin (2 ^ (n + r)) × Fin (2 ^ (n + r)),
        ‖if (split2.symm p).1.1 % 2 ^ r = q.1.1 % 2 ^ r ∧
            (split2.symm p).2.1 % 2 ^ r = q.2.1 % 2 ^ r then
          psi4 n N N N N ((split (split2.symm p).1).1, (split (split2.symm p).2).1)
            ((split q.1).1, (split q.2).1)
        else 0‖ ^ 2 =
      ∑ qq : Fin (2 ^ n) × Fin (2 ^ n), ‖psi4 n N N N N p.1 qq‖ ^ 2 := by
    intro ⟨pq, ps⟩
    rw [← Equiv.sum_comp split2.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun qq _ => ?_
    rw [Finset.sum_eq_single ps]
    · have h1 : (split2.symm (pq, ps)).1.1 % 2 ^ r = ps.1.1 := by
        dsimp [split2, split]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ps.1.2]
      have h2 : (split2.symm (pq, ps)).2.1 % 2 ^ r = ps.2.1 := by
        dsimp [split2, split]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ps.2.2]
      have h3 : (split2.symm (qq, ps)).1.1 % 2 ^ r = ps.1.1 := by
        dsimp [split2, split]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ps.1.2]
      have h4 : (split2.symm (qq, ps)).2.1 % 2 ^ r = ps.2.1 := by
        dsimp [split2, split]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ps.2.2]
      rw [if_pos ⟨h1.trans h3.symm, h2.trans h4.symm⟩]
      simp [split2]
    · intro qs _ hne
      have hnot : ¬ ((split2.symm (pq, ps)).1.1 % 2 ^ r = (split2.symm (qq, qs)).1.1 % 2 ^ r ∧
                     (split2.symm (pq, ps)).2.1 % 2 ^ r = (split2.symm (qq, qs)).2.1 % 2 ^ r) := by
        rintro ⟨h1, h2⟩
        dsimp [split2, split] at h1 h2
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ps.1.2,
            Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt qs.1.2] at h1
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ps.2.2,
            Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt qs.2.2] at h2
        exact hne (Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm))
      rw [if_neg hnot]; simp
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul, ← Finset.mul_sum]
  have hpowR : ((2 ^ (n + r) : ℕ) : ℝ) = ((2 ^ n : ℕ) : ℝ) * ((2 ^ r : ℕ) : ℝ) := by
    rw [pow_add]; push_cast; rfl
  rw [hpowR]; ring

/-- **Bell-pair inflation lower bound for `F_star`**:
`((2 ^ r : ℕ) : ℝ) ^ 4 * F_star n μ ≤ F_star (n + r) (inflate n r μ)`. -/
theorem F_star_inflate_ge (n r : ℕ) (μ : Fin (2 ^ n) → ℝ) :
    ((2 ^ r : ℕ) : ℝ) ^ 4 * F_star n μ ≤ F_star (n + r) (inflate n r μ) := by
  have hpos : (0 : ℝ) < ((2 ^ r : ℕ) : ℝ) ^ 4 := by positivity
  rw [← le_div_iff₀' hpos]
  have hne : Set.Nonempty { r : ℝ | ∃ V : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ,
    r = G_mat n (V.1 * diagReal n μ * star V.1) } :=
    ⟨_, ⟨(1 : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ), rfl⟩⟩
  apply csSup_le hne
  rintro x ⟨V, rfl⟩
  rw [le_div_iff₀' hpos]
  let W : Matrix.unitaryGroup (Fin (2 ^ (n + r))) ℂ :=
    ⟨kronId n r V.1, by
      exact Unitary.mem_iff.mpr ⟨by rw [kronId_star, kronId_mul, (Unitary.mem_iff.mp V.2).1, kronId_one], by rw [kronId_star, kronId_mul, (Unitary.mem_iff.mp V.2).2, kronId_one]⟩⟩
  have hW : W.1 * diagReal (n + r) (inflate n r μ) * star W.1 =
      kronId n r (V.1 * diagReal n μ * star V.1) := by
    dsimp only [W]
    rw [← kronId_diagReal_eq_inflate, kronId_star, kronId_mul, kronId_mul]
  have hle := F_star_ge_G_mat (n + r) (inflate n r μ) W
  rw [hW, G_mat_kronId] at hle
  exact hle

end E27NonlocalMagic
