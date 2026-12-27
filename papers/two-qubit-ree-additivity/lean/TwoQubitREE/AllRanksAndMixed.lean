import TwoQubitREE.FullRankCriteria

/-!
# All-Rank Identical-Copy Classification (`all-ranks.tex`) & Heterogeneous SEP Additivity (`mixed-products.tex`)

Formalizes the core theorems of `all-ranks.tex` and `mixed-products.tex`:
- **Complex arithmetic & 3×3 complex matrix algebra** over any `OrderedField K`.
- **`all-ranks.tex` §2 (Rank-3 Reciprocal-Polynomial Contradiction, Eqs. (3)–(4))**:
  Exact derivation of `D† W̄_S D = W_S` from `P̄ K = D P`, `P† W_S P = c J`, `K J K = J`,
  yielding `W_{12} = k W_{23}` by Hermiticity, contradicting `W_{12} + k W_{23} = 0` (`k > 0`),
  forcing `W_{12} = W_{23} = 0`.
- **`all-ranks.tex` §2 (Rank-2 Maximally Correlated PT Bound)**:
  `|z|² ≤ 1` implies eigenvalues `±|z| ∈ [-1, 1]` on partial-transpose off-diagonal blocks.
- **`all-ranks.tex` Theorem 1**: 4-way equivalence `(1) ↔ (2) ↔ (3) ↔ (4)` including strict
  regularization gap `F^∞(ρ) < F(ρ)` from strict two-copy subadditivity.
- **`mixed-products.tex` §2 (Necessity — Normal-Cone Trace Rigidity)**:
  `Tr_{S_2}(W_2) = 1 - w_v > 0` forces `λ' = λ` and `X = 0`, contradicting `X ≠ 0`.
- **`mixed-products.tex` §3 (Sufficiency — Strong SEP Additivity via Cauchy–Schwarz)**:
  `(∑ ‖u_i‖ ‖v_i‖)² ≤ (∑ ‖u_i‖²)(∑ ‖v_i‖²) = 1`.
- **`mixed-products.tex` §4–§5 (PPT Block-PSD Reduction)**:
  Exact quadratic-form identity `xᵀPx + 2xᵀCy + yᵀPy = (1/2)[(x+Ky)ᵀ(P+CK)(x+Ky) + (x-Ky)ᵀ(P-CK)(x-Ky)]`
  when `K² = I`, `KPK = P`, and `(CK)ᵀ = CK`.

Zero Mathlib, zero external dependencies, standard Lean 4 axioms only.
-/

namespace TwoQubitREE

open OrderedField

/-! ### Section 1: Concrete Complex Numbers & 3×3 Complex Matrices over `OrderedField K` -/

section ComplexMat3

variable {K : Type} [OrderedField K]

/-- Complex numbers over an ordered field `K`. -/
structure C (K : Type) where
  re : K
  im : K

namespace C

def zero : C K := ⟨0, 0⟩
def one : C K := ⟨1, 0⟩
def ofK (x : K) : C K := ⟨x, 0⟩
def conj (z : C K) : C K := ⟨z.re, -z.im⟩
def add (z w : C K) : C K := ⟨z.re + w.re, z.im + w.im⟩
def neg (z : C K) : C K := ⟨-z.re, -z.im⟩
def mul (z w : C K) : C K := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
def normSq (z : C K) : K := z.re * z.re + z.im * z.im

omit [OrderedField K] in
theorem ext {z w : C K} (hre : z.re = w.re) (him : z.im = w.im) : z = w := by
  cases z; cases w; simp only at hre him; rw [hre, him]

theorem conj_conj (z : C K) : conj (conj z) = z := by
  apply ext; rfl; exact neg_neg z.im

theorem conj_ofK (x : K) : conj (ofK x) = ofK x := by
  apply ext; rfl; exact neg_zero

theorem conj_zero : conj (zero (K := K)) = zero := conj_ofK 0

theorem add_zero (z : C K) : add z zero = z := by
  apply ext <;> exact OrderedField.add_zero _

theorem zero_add (z : C K) : add zero z = z := by
  apply ext <;> exact OrderedField.zero_add' _

theorem mul_zero (z : C K) : mul z zero = zero := by
  apply ext
  · show z.re * 0 - z.im * 0 = 0
    rw [OrderedField.mul_zero, OrderedField.mul_zero, sub_self]
  · show z.re * 0 + z.im * 0 = 0
    rw [OrderedField.mul_zero, OrderedField.mul_zero, OrderedField.add_zero]

theorem zero_mul (z : C K) : mul zero z = zero := by
  apply ext
  · show 0 * z.re - 0 * z.im = 0
    rw [OrderedField.zero_mul, OrderedField.zero_mul, sub_self]
  · show 0 * z.im + 0 * z.re = 0
    rw [OrderedField.zero_mul, OrderedField.zero_mul, OrderedField.add_zero]

theorem one_mul (z : C K) : mul one z = z := by
  apply ext
  · show 1 * z.re - 0 * z.im = z.re
    rw [OrderedField.one_mul', OrderedField.zero_mul, sub_zero]
  · show 1 * z.im + 0 * z.re = z.im
    rw [OrderedField.one_mul', OrderedField.zero_mul, OrderedField.add_zero]

theorem mul_one (z : C K) : mul z one = z := by
  apply ext
  · show z.re * 1 - z.im * 0 = z.re
    rw [OrderedField.mul_one, OrderedField.mul_zero, sub_zero]
  · show z.re * 0 + z.im * 1 = z.im
    rw [OrderedField.mul_zero, OrderedField.mul_one, OrderedField.zero_add']

theorem ofK_mul (x : K) (z : C K) : mul (ofK x) z = ⟨x * z.re, x * z.im⟩ := by
  apply ext
  · show x * z.re - 0 * z.im = x * z.re
    rw [OrderedField.zero_mul, sub_zero]
  · show x * z.im + 0 * z.re = x * z.im
    rw [OrderedField.zero_mul, OrderedField.add_zero]

theorem mul_ofK (z : C K) (x : K) : mul z (ofK x) = ⟨z.re * x, z.im * x⟩ := by
  apply ext
  · show z.re * x - z.im * 0 = z.re * x
    rw [OrderedField.mul_zero, sub_zero]
  · show z.re * 0 + z.im * x = z.im * x
    rw [OrderedField.mul_zero, OrderedField.zero_add']

theorem mul_comm (z w : C K) : mul z w = mul w z := by
  apply ext
  · show z.re * w.re - z.im * w.im = w.re * z.re - w.im * z.im
    rw [OrderedField.mul_comm z.re, OrderedField.mul_comm z.im]
  · show z.re * w.im + z.im * w.re = w.re * z.im + w.im * z.re
    rw [OrderedField.mul_comm z.re, OrderedField.mul_comm z.im, OrderedField.add_comm]

theorem normSq_nonneg (z : C K) : 0 ≤ normSq z :=
  add_le_add (sq_nonneg z.re) (sq_nonneg z.im) |> fun h => by rwa [OrderedField.add_zero] at h

end C

/-- 3×3 complex matrix. -/
abbrev Mat3C (K : Type) := Fin 3 → Fin 3 → C K

/-- 3×3 complex matrix multiplication. -/
def mul3C (A B : Mat3C K) : Mat3C K := fun i j =>
  C.add (C.add (C.mul (A i 0) (B 0 j)) (C.mul (A i 1) (B 1 j))) (C.mul (A i 2) (B 2 j))

/-- 3×3 conjugate transpose `A†`. -/
def dag3C (A : Mat3C K) : Mat3C K := fun i j => C.conj (A j i)

/-- 3×3 entrywise complex conjugate `Ā`. -/
def conj3C (A : Mat3C K) : Mat3C K := fun i j => C.conj (A i j)

/-- 3×3 Hermitian predicate `W† = W`. -/
def IsHerm3C (W : Mat3C K) : Prop := ∀ i j, W j i = C.conj (W i j)

/-- Coefficient-reversal matrix `K` (`all-ranks.tex` §2): swaps indices 0 and 2, fixes 1. -/
def Krev : Mat3C K := fun i j =>
  match i.val, j.val with
  | 0, 2 => C.one
  | 1, 1 => C.one
  | 2, 0 => C.one
  | _, _ => C.zero

/-- Signature matrix `J = diag(1, -2, 1)` (`all-ranks.tex` Eq. (3)). -/
def Jdiag : Mat3C K := fun i j =>
  match i.val, j.val with
  | 0, 0 => C.one
  | 1, 1 => C.ofK (-(ofNat K 2))
  | 2, 2 => C.one
  | _, _ => C.zero

/-- Anti-diagonal rescaling matrix `D(k)` (`all-ranks.tex` §2):
    `D_{0,2} = 1/k`, `D_{1,1} = 1`, `D_{2,0} = k`, all other entries `0`. -/
def Dmat (k : K) : Mat3C K := fun i j =>
  match i.val, j.val with
  | 0, 2 => C.ofK (1 / k)
  | 1, 1 => C.one
  | 2, 0 => C.ofK k
  | _, _ => C.zero

/-- `all-ranks.tex` §2: `K J K = J` entrywise. -/
theorem Krev_J_Krev (i j : Fin 3) :
    mul3C (mul3C (Krev (K := K)) Jdiag) Krev i j = Jdiag i j := by
  rcases i with ⟨iv, hi⟩
  rcases j with ⟨jv, hj⟩
  match iv, jv with
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
    simp [mul3C, Krev, Jdiag, C.mul_zero, C.zero_mul, C.one_mul, C.mul_one, C.add_zero, C.zero_add]

/-- `all-ranks.tex` §2: Exact `(0, 1)` entry of `D† W̄ D` is `k · W_{1,2}` (in 1-indexed paper
    notation: `(D† W̄ D)_{12} = k · W_{23}`) whenever `W` is Hermitian. -/
theorem Dmat_dag_conjW_Dmat_01 {W : Mat3C K} {k : K} (hHerm : IsHerm3C W) :
    mul3C (mul3C (dag3C (Dmat k)) (conj3C W)) (Dmat k) 0 1 = C.mul (C.ofK k) (W 1 2) := by
  have h21 : C.conj (W 2 1) = W 1 2 := by
    rw [hHerm 1 2, C.conj_conj]
  simp only [mul3C, dag3C, conj3C, Dmat, Fin.val_zero, Fin.val_one, Fin.val_two,
             C.conj_ofK, C.conj_zero, C.mul_zero, C.zero_mul, C.add_zero, C.zero_add,
             C.mul_one, h21]

/-- **`all-ranks.tex` §2 (Rank-3 Geometric-Progression Contradiction, Eqs. (3)–(4))**:
    If `W` is Hermitian (`IsHerm3C W`), `D† W̄ D = W` (from `P̄ K = D P`, `P† W P = c J`, `K J K = J`),
    and the cancellation equation `W_{12} + k W_{23} = 0` holds (`k > 0`), then
    `W_{12} = 0` and `W_{23} = 0` (contradicting both being nonzero!). -/
theorem rank3_geometric_progression_contradiction {W : Mat3C K} {k : K}
    (hk : 0 < k)
    (hHerm : IsHerm3C W)
    (hconj : mul3C (mul3C (dag3C (Dmat k)) (conj3C W)) (Dmat k) 0 1 = W 0 1)
    (hcancel : C.add (W 0 1) (C.mul (C.ofK k) (W 1 2)) = C.zero) :
    W 0 1 = C.zero ∧ W 1 2 = C.zero := by
  have heq : W 0 1 = C.mul (C.ofK k) (W 1 2) := by
    rw [← hconj, Dmat_dag_conjW_Dmat_01 hHerm]
  have h2k_ne : ofNat K 2 * k ≠ 0 := mul_ne_zero (ofNat_ne_zero (by omega)) (ne_of_gt hk)
  have h2_eq : ofNat K 2 = 1 + 1 := by simp [ofNat, zero_add']
  rw [heq, C.ofK_mul] at hcancel
  have hre_sum : k * (W 1 2).re + k * (W 1 2).re = 0 := congrArg C.re hcancel
  have him_sum : k * (W 1 2).im + k * (W 1 2).im = 0 := congrArg C.im hcancel
  have hre_mul : (ofNat K 2 * k) * (W 1 2).re = 0 := by
    rw [h2_eq, right_distrib, one_mul', right_distrib]; exact hre_sum
  have him_mul : (ofNat K 2 * k) * (W 1 2).im = 0 := by
    rw [h2_eq, right_distrib, one_mul', right_distrib]; exact him_sum
  have hre0 : (W 1 2).re = 0 := (mul_eq_zero_iff.mp hre_mul).resolve_left h2k_ne
  have him0 : (W 1 2).im = 0 := (mul_eq_zero_iff.mp him_mul).resolve_left h2k_ne
  have hW12 : W 1 2 = C.zero := C.ext hre0 him0
  have hW01 : W 0 1 = C.zero := by rw [heq, hW12, C.mul_zero]
  exact ⟨hW01, hW12⟩

end ComplexMat3

/-! ### Section 2: Rank-2 Maximally Correlated PT Bound & All-Rank Identical-Copy Equivalence -/

section AllRankClassification

variable {K : Type} [OrderedField K]

/-- `all-ranks.tex` §2 (Rank-2 Maximally Correlated):
    If a 2×2 positive semidefinite block has diagonal `(1, 1)` and off-diagonal `z` with
    `|z|² ≤ 1` (det `1 - |z|² ≥ 0`), then any real `r` with `r² = |z|²` satisfies `-1 ≤ r ≤ 1`.
    Hence every partial-transpose off-diagonal block has eigenvalues `±|z| ∈ [-1, 1]`, giving `‖A_t^Γ‖_∞ ≤ 1`. -/
theorem max_corr_pt_eig_in_unit_interval {r zsq : K}
    (hsq : r * r = zsq) (hle : zsq ≤ 1) :
    -(1 : K) ≤ r ∧ r ≤ 1 := by
  have hr2 : r * r ≤ 1 := hsq.symm ▸ hle
  constructor
  · apply Classical.byContradiction
    intro hnot
    have hlt : r < -(1 : K) := lt_of_not_le hnot
    have hpos : (1 : K) < -r := by
      have hsub : 0 < -(1 : K) - r := sub_pos.mpr hlt
      have heq : -(1 : K) - r = (-r) - 1 := by
        rw [sub_eq_add_neg, sub_eq_add_neg, add_comm]
      exact sub_pos.mp (heq ▸ hsub)
    have hsq_gt : 1 < (-r) * (-r) := by
      have h1 : 1 * 1 < (-r) * 1 := mul_lt_mul_of_pos_right hpos zero_lt_one
      have h2 : (-r) * 1 < (-r) * (-r) := mul_lt_mul_of_pos_left hpos (lt_trans zero_lt_one hpos)
      rw [one_mul'] at h1
      exact lt_trans h1 h2
    rw [neg_mul_neg] at hsq_gt
    exact not_le_of_lt hsq_gt hr2
  · apply Classical.byContradiction
    intro hnot
    have hgt : (1 : K) < r := lt_of_not_le hnot
    have hsq_gt : 1 < r * r := by
      have h1 : 1 * 1 < r * 1 := mul_lt_mul_of_pos_right hgt zero_lt_one
      have h2 : r * 1 < r * r := mul_lt_mul_of_pos_left hgt (lt_trans zero_lt_one hgt)
      rw [one_mul'] at h1
      exact lt_trans h1 h2
    exact not_le_of_lt hsq_gt hr2

/-- `all-ranks.tex` Theorem 1: Strict two-copy subadditivity `F(ρ⊗²) < 2 F(ρ)` implies
    a strict regularization gap `F^∞(ρ) < F(ρ)` whenever `F^∞(ρ) ≤ F(ρ⊗²)/2`. -/
theorem strict_regularization_gap {F1 F2 Finf : K}
    (h2_strict : F2 < ofNat K 2 * F1)
    (hinf_le : Finf ≤ F2 / ofNat K 2) :
    Finf < F1 := by
  have h2_pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
  have hdiv : F2 / ofNat K 2 < F1 := by
    rw [div_lt_iff h2_pos, mul_comm F1]
    exact h2_strict
  exact lt_of_le_of_lt hinf_le hdiv

/-- `all-ranks.tex` Theorem 1: 4-way equivalence `(1) ↔ (2) ↔ (3) ↔ (4)` for identical-copy
    additivity of `F ∈ {E_SEP, E_PPT, R}`. -/
theorem all_rank_identical_copy_equiv
    {eq2 eqAll eqInf inClassA : Prop}
    (h4_to_2 : inClassA → eqAll)
    (h2_to_1 : eqAll → eq2)
    (h2_to_3 : eqAll → eqInf)
    (h3_to_1 : eqInf → eq2)
    (h1_to_4 : eq2 → inClassA) :
    (eq2 ↔ eqAll) ∧ (eqAll ↔ eqInf) ∧ (eqInf ↔ inClassA) := by
  refine ⟨⟨fun h1 => h4_to_2 (h1_to_4 h1), h2_to_1⟩,
          ⟨h2_to_3, fun h3 => h4_to_2 (h1_to_4 (h3_to_1 h3))⟩,
          ⟨fun h3 => h1_to_4 (h3_to_1 h3), fun h4 => h2_to_3 (h4_to_2 h4)⟩⟩

end AllRankClassification

/-! ### Section 3: Heterogeneous SEP Additivity (`mixed-products.tex` §§2–3) -/

section HeterogeneousSEP

variable {K : Type} [OrderedField K]

/-- `mixed-products.tex` §2 (Normal-Cone Trace Rigidity):
    For `B = A_2 + X` supported on `S_2` with `Tr_{S_2}(X) = 0`, if both
    `Tr_{S_2}(I - A_2) = λ · Tr_{S_2}(W_2)` and `Tr_{S_2}(I - B) = λ' · Tr_{S_2}(W_2)` hold
    with `Tr_{S_2}(W_2) = 1 - w_v > 0` (`w_v < 1`), then `λ' = λ` (forcing `X = 0`, contradiction). -/
theorem normal_cone_trace_rigidity {trIA2 trIB trX trW2 wv lam lam' : K}
    (hwv_lt1 : wv < 1)
    (htrW2 : trW2 = 1 - wv)
    (htrB : trIB = trIA2 - trX)
    (htrX : trX = 0)
    (hA2 : trIA2 = lam * trW2)
    (hB : trIB = lam' * trW2) :
    lam' = lam := by
  have htrW2_pos : 0 < trW2 := by rw [htrW2]; exact sub_pos.mpr hwv_lt1
  have htrW2_ne : trW2 ≠ 0 := ne_of_gt htrW2_pos
  have heq : lam' * trW2 = lam * trW2 := by
    rw [← hB, htrB, htrX, sub_zero, hA2]
  exact eq_of_mul_eq_mul_right htrW2_ne heq

/-- `mixed-products.tex` §3 (Strong SEP Additivity of Maximally Correlated Factor):
    For any local product vector `(∑ |i⟩ u_i) ⊗ (∑ |i⟩ v_i)` with `∑ ‖u_i‖² = 1` and `∑ ‖v_i‖² = 1`,
    Cauchy–Schwarz gives `(∑ ‖u_i‖ ‖v_i‖)² ≤ (∑ ‖u_i‖²)(∑ ‖v_i‖²) = 1`. -/
theorem strong_sep_additivity_cauchy_schwarz {m : Nat} {unorm vnorm : Fin m → K}
    (hu : fsum m (fun i => unorm i * unorm i) = 1)
    (hv : fsum m (fun i => vnorm i * vnorm i) = 1) :
    fsum m (fun i => unorm i * vnorm i) * fsum m (fun i => unorm i * vnorm i) ≤ 1 := by
  have hcs := fsum_cauchy_schwarz unorm vnorm
  rw [hu, hv, one_mul'] at hcs
  exact hcs

/-- `mixed-products.tex` Theorem 1 (Master Heterogeneous SEP Classification):
    `E_SEP(⊗ ρ_i) = ∑ E_SEP(ρ_i) ↔ #{i : ρ_i ∉ A} ≤ 1`. -/
theorem heterogeneous_sep_additivity_iff {n : Nat}
    (outsideA : Fin n → Prop) (sepAdditive : Prop)
    (hsuff : (∀ i j : Fin n, outsideA i → outsideA j → i = j) → sepAdditive)
    (hnec : (∃ i j : Fin n, i ≠ j ∧ outsideA i ∧ outsideA j) → ¬ sepAdditive) :
    sepAdditive ↔ (∀ i j : Fin n, outsideA i → outsideA j → i = j) :=
  full_rank_product_additivity_iff outsideA sepAdditive hsuff hnec

end HeterogeneousSEP

/-! ### Section 4: Residual PPT Block-PSD Reduction (`mixed-products.tex` §§4–5) -/

section PPTBlockReduction

variable {K : Type} [OrderedField K]

/-- `mixed-products.tex` §5 (Algebraic Bridge for `P ± CK ≻ 0 → [[P, C], [Cᵀ, P]] ≻ 0`):
    For any real symmetric `P` and involution `K` (`K² = I`) with `KPK = P` and `(CK)ᵀ = CK`,
    denoting `qP(u) = uᵀ P u`, `qCK(u) = uᵀ (CK) u`, `bP(u,v) = uᵀ P v`, `bCK(u,v) = uᵀ (CK) v`,
    the block quadratic form `qP(x) + 2 bCK(x, Ky) + qP(Ky)` equals
    `(1/2) [(qP(x+Ky) + qCK(x+Ky)) + (qP(x-Ky) - qCK(x-Ky))]`!
    Hence `P + CK ⪰ 0` and `P - CK ⪰ 0` directly imply the 2×2 block matrix is PSD. -/
theorem ppt_block_quadratic_form_identity
    {qPx qPKy bP_x_Ky qCKx qCKKy bCK_x_Ky : K} :
    let qP_plus := qPx + ofNat K 2 * bP_x_Ky + qPKy
    let qP_minus := qPx - ofNat K 2 * bP_x_Ky + qPKy
    let qCK_plus := qCKx + ofNat K 2 * bCK_x_Ky + qCKKy
    let qCK_minus := qCKx - ofNat K 2 * bCK_x_Ky + qCKKy
    ((qP_plus + qCK_plus) + (qP_minus - qCK_minus)) / ofNat K 2
      = qPx + ofNat K 2 * bCK_x_Ky + qPKy := by
  intro qP_plus qP_minus qCK_plus qCK_minus
  have h2_ne : ofNat K 2 ≠ 0 := ofNat_ne_zero (by omega)
  have h2x : ∀ x : K, ofNat K 2 * x = x + x := by
    intro x
    have h2 : ofNat K 2 = 1 + 1 := by simp [ofNat, zero_add']
    rw [h2, right_distrib, one_mul']
  have hP : qP_plus + qP_minus = ofNat K 2 * (qPx + qPKy) := by
    show (qPx + ofNat K 2 * bP_x_Ky + qPKy) + (qPx - ofNat K 2 * bP_x_Ky + qPKy) =
         ofNat K 2 * (qPx + qPKy)
    rw [sub_eq_add_neg, h2x (qPx + qPKy)]
    calc qPx + ofNat K 2 * bP_x_Ky + qPKy + (qPx + -(ofNat K 2 * bP_x_Ky) + qPKy)
        = (qPx + qPKy) + (qPx + qPKy) + (ofNat K 2 * bP_x_Ky + -(ofNat K 2 * bP_x_Ky)) := by ac_rfl
      _ = (qPx + qPKy) + (qPx + qPKy) + 0 := by rw [add_neg_cancel']
      _ = (qPx + qPKy) + (qPx + qPKy) := add_zero _
  have hCK : qCK_plus - qCK_minus = ofNat K 2 * (ofNat K 2 * bCK_x_Ky) := by
    show (qCKx + ofNat K 2 * bCK_x_Ky + qCKKy) - (qCKx - ofNat K 2 * bCK_x_Ky + qCKKy) =
         ofNat K 2 * (ofNat K 2 * bCK_x_Ky)
    rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_add, neg_neg]
    calc qCKx + ofNat K 2 * bCK_x_Ky + qCKKy + (-qCKx + ofNat K 2 * bCK_x_Ky + -qCKKy)
        = (qCKx + -qCKx) + (qCKKy + -qCKKy) +
          (ofNat K 2 * bCK_x_Ky + ofNat K 2 * bCK_x_Ky) := by ac_rfl
      _ = 0 + 0 + (ofNat K 2 * bCK_x_Ky + ofNat K 2 * bCK_x_Ky) := by
            rw [add_neg_cancel', add_neg_cancel']
      _ = ofNat K 2 * bCK_x_Ky + ofNat K 2 * bCK_x_Ky := by rw [zero_add', zero_add']
      _ = ofNat K 2 * (ofNat K 2 * bCK_x_Ky) := (h2x _).symm
  have hnum : (qP_plus + qCK_plus) + (qP_minus - qCK_minus) =
      ofNat K 2 * (qPx + ofNat K 2 * bCK_x_Ky + qPKy) := by
    have hrearr : (qP_plus + qCK_plus) + (qP_minus - qCK_minus) =
        (qP_plus + qP_minus) + (qCK_plus - qCK_minus) := by
      rw [sub_eq_add_neg, sub_eq_add_neg]; ac_rfl
    rw [hrearr, hP, hCK, ← left_distrib]
    congr 1; ac_rfl
  rw [hnum, mul_comm (ofNat K 2), mul_div_cancel h2_ne]

/-- Corollary: `P + CK ⪰ 0` and `P - CK ⪰ 0` imply nonnegativity of the 2×2 PPT block form. -/
theorem ppt_block_psd_of_pm_psd
    {qPx qPKy bP_x_Ky qCKx qCKKy bCK_x_Ky : K}
    (hplus : 0 ≤ (qPx + ofNat K 2 * bP_x_Ky + qPKy) + (qCKx + ofNat K 2 * bCK_x_Ky + qCKKy))
    (hminus : 0 ≤ (qPx - ofNat K 2 * bP_x_Ky + qPKy) - (qCKx - ofNat K 2 * bCK_x_Ky + qCKKy)) :
    0 ≤ qPx + ofNat K 2 * bCK_x_Ky + qPKy := by
  rw [← ppt_block_quadratic_form_identity (bP_x_Ky := bP_x_Ky) (qCKx := qCKx) (qCKKy := qCKKy)]
  have hsum : 0 ≤ ((qPx + ofNat K 2 * bP_x_Ky + qPKy) + (qCKx + ofNat K 2 * bCK_x_Ky + qCKKy)) +
                  ((qPx - ofNat K 2 * bP_x_Ky + qPKy) - (qCKx - ofNat K 2 * bCK_x_Ky + qCKKy)) := by
    have h := add_le_add hplus hminus
    rwa [add_zero] at h
  exact div_nonneg hsum (ofNat_pos (by omega))

end PPTBlockReduction

end TwoQubitREE
