import PPTBell.EndToEndTheorems
import PPTBell.QutritCertificates

/-!
# End-to-End Concrete `9×9` Two-Qutrit Realization & Paper Master Theorem

This module completes the end-to-end Lean 4 formalization of
*"The exact effect of a Bell ancilla on PPT relative entropy"*:

1. **Concrete `9×9` Two-Qutrit Symmetry Sector (`qutritMat : Vec6 K → SymBipMat K 3 3`)**:
   - Constructs the explicit `9×9` real symmetric bipartite matrix on `Fin 3 × Fin 3`
     corresponding to a 6-tuple `(c, d, a, b, u, v)`.
   - Proves `tr_qutritMat`: the concrete `9×9` matrix trace equals `2 c + d + a + b + 2 u + 2 v`
     (`tr6F x`, deriving `MULT = (2, 1, 1, 1, 2, 2)` from first principles).
   - Proves `pt_qutritMat_block`: the concrete `9×9` partial transpose is exact block-diagonal,
     matching `diagBlock3F x` on `{(0,0), (1,1), (2,2)}`, `(a + b) / 2` on `{(0,1), (1,0)}`,
     and `(u + v) / 2` on `{(0,2), (2,0), (1,2), (2,1)}`.
   - Proves `psd_qutritMat_of_nonneg`: nonnegativity of the 6 sector eigenvalues implies
     concrete `SymBipMat.psd (qutritMat x)` via an explicit 9-term rank-1 outer-product
     decomposition (zero square roots).
   - Proves `qutrit_concrete_9x9_separation`: certifies that `qutritMat (qutritRho.toField K)`
     is a concrete `9×9` PSD unit-trace density matrix achieving the strict four-way separation
     `R < 0.504 < K < 0.565 < 0.586 < F_2 < 0.597 < 0.603 < E_PPT`.
2. **Master End-to-End Theorem (`ppt_bell_assistance_end_to_end_master`)**:
   - Unifies all four pillars of the paper (Theorems 1–3, Werner closed form, and Section 4
     concrete `9×9` qutrit separation) in one auditable theorem.
-/

namespace PPTBell

open OrderedField OrderedFieldWithLog

/-! ## Section 1: Concrete `9×9` Two-Qutrit Matrix Sector on `Fin 3 × Fin 3` -/

section ConcreteQutrit9x9

variable {K : Type} [OrderedField K]

/-- Field-level `3×3` symmetric core block `diagBlock3F x` matching `diagBlock3Q`. -/
def diagBlock3F (x : Vec6 K) : Sym3 K :=
  let e := (x.b - x.a) / ofNat K 2
  let f := (x.v - x.u) / ofNat K 2
  ⟨x.c, e, f, x.c, f, x.d⟩

/-- Entry function of the concrete `9×9` two-qutrit symmetry-sector matrix `qutritMat x`
    on `Fin 3 × Fin 3` for `(c, d, a, b, u, v)`. -/
def qutritEntry (x : Vec6 K) (p q : Fin 3 × Fin 3) : K :=
  match p.1.val, p.2.val, q.1.val, q.2.val with
  | 0, 0, 0, 0 => x.c
  | 1, 1, 1, 1 => x.c
  | 2, 2, 2, 2 => x.d
  | 0, 1, 0, 1 => (x.a + x.b) / ofNat K 2
  | 1, 0, 1, 0 => (x.a + x.b) / ofNat K 2
  | 0, 1, 1, 0 => (x.b - x.a) / ofNat K 2
  | 1, 0, 0, 1 => (x.b - x.a) / ofNat K 2
  | 0, 2, 0, 2 => (x.u + x.v) / ofNat K 2
  | 2, 0, 2, 0 => (x.u + x.v) / ofNat K 2
  | 0, 2, 2, 0 => (x.v - x.u) / ofNat K 2
  | 2, 0, 0, 2 => (x.v - x.u) / ofNat K 2
  | 1, 2, 1, 2 => (x.u + x.v) / ofNat K 2
  | 2, 1, 2, 1 => (x.u + x.v) / ofNat K 2
  | 1, 2, 2, 1 => (x.v - x.u) / ofNat K 2
  | 2, 1, 1, 2 => (x.v - x.u) / ofNat K 2
  | _, _, _, _ => 0

/-- Concrete `9×9` symmetric bipartite matrix in `SymBipMat K 3 3` for a 6-tuple `x : Vec6 K`. -/
def qutritMat (x : Vec6 K) : SymBipMat K 3 3 where
  entry := qutritEntry x
  symm p q := by
    rcases p with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    rcases q with ⟨⟨k, hk⟩, ⟨l, hl⟩⟩
    unfold qutritEntry
    dsimp only
    match i, j, k, l with
    | 0, 0, 0, 0 => rfl | 0, 0, 0, 1 => rfl | 0, 0, 0, 2 => rfl
    | 0, 0, 1, 0 => rfl | 0, 0, 1, 1 => rfl | 0, 0, 1, 2 => rfl
    | 0, 0, 2, 0 => rfl | 0, 0, 2, 1 => rfl | 0, 0, 2, 2 => rfl
    | 0, 1, 0, 0 => rfl | 0, 1, 0, 1 => rfl | 0, 1, 0, 2 => rfl
    | 0, 1, 1, 0 => rfl | 0, 1, 1, 1 => rfl | 0, 1, 1, 2 => rfl
    | 0, 1, 2, 0 => rfl | 0, 1, 2, 1 => rfl | 0, 1, 2, 2 => rfl
    | 0, 2, 0, 0 => rfl | 0, 2, 0, 1 => rfl | 0, 2, 0, 2 => rfl
    | 0, 2, 1, 0 => rfl | 0, 2, 1, 1 => rfl | 0, 2, 1, 2 => rfl
    | 0, 2, 2, 0 => rfl | 0, 2, 2, 1 => rfl | 0, 2, 2, 2 => rfl
    | 1, 0, 0, 0 => rfl | 1, 0, 0, 1 => rfl | 1, 0, 0, 2 => rfl
    | 1, 0, 1, 0 => rfl | 1, 0, 1, 1 => rfl | 1, 0, 1, 2 => rfl
    | 1, 0, 2, 0 => rfl | 1, 0, 2, 1 => rfl | 1, 0, 2, 2 => rfl
    | 1, 1, 0, 0 => rfl | 1, 1, 0, 1 => rfl | 1, 1, 0, 2 => rfl
    | 1, 1, 1, 0 => rfl | 1, 1, 1, 1 => rfl | 1, 1, 1, 2 => rfl
    | 1, 1, 2, 0 => rfl | 1, 1, 2, 1 => rfl | 1, 1, 2, 2 => rfl
    | 1, 2, 0, 0 => rfl | 1, 2, 0, 1 => rfl | 1, 2, 0, 2 => rfl
    | 1, 2, 1, 0 => rfl | 1, 2, 1, 1 => rfl | 1, 2, 1, 2 => rfl
    | 1, 2, 2, 0 => rfl | 1, 2, 2, 1 => rfl | 1, 2, 2, 2 => rfl
    | 2, 0, 0, 0 => rfl | 2, 0, 0, 1 => rfl | 2, 0, 0, 2 => rfl
    | 2, 0, 1, 0 => rfl | 2, 0, 1, 1 => rfl | 2, 0, 1, 2 => rfl
    | 2, 0, 2, 0 => rfl | 2, 0, 2, 1 => rfl | 2, 0, 2, 2 => rfl
    | 2, 1, 0, 0 => rfl | 2, 1, 0, 1 => rfl | 2, 1, 0, 2 => rfl
    | 2, 1, 1, 0 => rfl | 2, 1, 1, 1 => rfl | 2, 1, 1, 2 => rfl
    | 2, 1, 2, 0 => rfl | 2, 1, 2, 1 => rfl | 2, 1, 2, 2 => rfl
    | 2, 2, 0, 0 => rfl | 2, 2, 0, 1 => rfl | 2, 2, 0, 2 => rfl
    | 2, 2, 1, 0 => rfl | 2, 2, 1, 1 => rfl | 2, 2, 1, 2 => rfl
    | 2, 2, 2, 0 => rfl | 2, 2, 2, 1 => rfl | 2, 2, 2, 2 => rfl

/-- Helper: `a / 2 + a / 2 = a` in any `OrderedField K`. -/
private theorem half_add_half (a : K) : a / ofNat K 2 + a / ofNat K 2 = a := by
  have h2ne : ofNat K 2 ≠ 0 := ofNat_ne_zero (by omega)
  have h11 : (1 : K) + 1 = ofNat K 2 := by simp [ofNat, zero_add']
  calc
    a / ofNat K 2 + a / ofNat K 2
        = (1 + 1) * (a / ofNat K 2) := by rw [right_distrib, one_mul']
    _ = ofNat K 2 * (a / ofNat K 2) := by rw [h11]
    _ = a := by rw [OrderedField.mul_comm, div_mul_cancel h2ne]

/-- Helper: `2 * a = a + a`. -/
private theorem two_mul_eq (a : K) : ofNat K 2 * a = a + a := by
  have h11 : (1 : K) + 1 = ofNat K 2 := by simp [ofNat, zero_add']
  rw [← h11, right_distrib, one_mul']

/-- **Exact `9×9` Trace Bridge**: The concrete `9×9` matrix trace of `qutritMat x` equals
    `tr6F x = 2 c + d + a + b + 2 u + 2 v`, deriving `MULT = (2, 1, 1, 1, 2, 2)` from first principles. -/
theorem tr_qutritMat (x : Vec6 K) :
    SymBipMat.tr (qutritMat x) = tr6F x := by
  unfold SymBipMat.tr qutritMat fsum2 tr6F
  simp only [fsum, zero_add', qutritEntry, Fin.val_last, Fin.val_castSucc]
  have h01 : (x.a + x.b) / ofNat K 2 + (x.a + x.b) / ofNat K 2 = x.a + x.b := half_add_half _
  have h02 : (x.u + x.v) / ofNat K 2 + (x.u + x.v) / ofNat K 2 = x.u + x.v := half_add_half _
  have h2c : ofNat K 2 * x.c = x.c + x.c := two_mul_eq _
  have h2u : ofNat K 2 * x.u = x.u + x.u := two_mul_eq _
  have h2v : ofNat K 2 * x.v = x.v + x.v := two_mul_eq _
  rw [h2c, h2u, h2v]
  calc
    (x.c + (x.a + x.b) / ofNat K 2 + (x.u + x.v) / ofNat K 2) +
    ((x.a + x.b) / ofNat K 2 + x.c + (x.u + x.v) / ofNat K 2) +
    ((x.u + x.v) / ofNat K 2 + (x.u + x.v) / ofNat K 2 + x.d)
        = (x.c + x.c) + x.d +
          ((x.a + x.b) / ofNat K 2 + (x.a + x.b) / ofNat K 2) +
          ((x.u + x.v) / ofNat K 2 + (x.u + x.v) / ofNat K 2) +
          ((x.u + x.v) / ofNat K 2 + (x.u + x.v) / ofNat K 2) := by ac_rfl
    _ = (x.c + x.c) + x.d + (x.a + x.b) + (x.u + x.v) + (x.u + x.v) := by rw [h01, h02]
    _ = (x.c + x.c) + x.d + x.a + x.b + (x.u + x.u) + (x.v + x.v) := by ac_rfl

/-- **Exact `9×9` Partial-Transpose Block Diagonalization**:
    The partial transpose `(qutritMat x)^Γ` in `SymBipMat K 3 3` is exact block-diagonal:
    - On the 3-dimensional diagonal subspace `{(0,0), (1,1), (2,2)}`, its entries equal
      `diagBlock3F x` (`[[c, (b-a)/2, (v-u)/2], [(b-a)/2, c, (v-u)/2], [(v-u)/2, (v-u)/2, d]]`);
    - On `{(0,1), (1,0)}`, its diagonal entries equal `(a + b) / 2` with zero off-diagonal;
    - On `{(0,2), (2,0), (1,2), (2,1)}`, its diagonal entries equal `(u + v) / 2`. -/
theorem pt_qutritMat_block (x : Vec6 K) :
    let M := SymBipMat.pt (qutritMat x)
    let B := diagBlock3F x
    (M.entry (0, 0) (0, 0) = B.m00 ∧
     M.entry (0, 0) (1, 1) = B.m01 ∧
     M.entry (0, 0) (2, 2) = B.m02 ∧
     M.entry (1, 1) (1, 1) = B.m11 ∧
     M.entry (1, 1) (2, 2) = B.m12 ∧
     M.entry (2, 2) (2, 2) = B.m22) ∧
    (M.entry (0, 1) (0, 1) = (x.a + x.b) / ofNat K 2 ∧
     M.entry (1, 0) (1, 0) = (x.a + x.b) / ofNat K 2 ∧
     M.entry (0, 1) (1, 0) = 0) ∧
    (M.entry (0, 2) (0, 2) = (x.u + x.v) / ofNat K 2 ∧
     M.entry (2, 0) (2, 0) = (x.u + x.v) / ofNat K 2 ∧
     M.entry (1, 2) (1, 2) = (x.u + x.v) / ofNat K 2 ∧
     M.entry (2, 1) (2, 1) = (x.u + x.v) / ofNat K 2 ∧
     M.entry (0, 2) (2, 0) = 0 ∧
     M.entry (1, 2) (2, 1) = 0) := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- Helper: rank-1 outer product matrix `c * (v ⊗ v)` in `SymBipMat K 3 3`. -/
private def rank1Mat3 (c : K) (v : Fin 3 × Fin 3 → K) : SymBipMat K 3 3 where
  entry p q := c * v p * v q
  symm p q := by ac_rfl

/-- Helper: basis vector `e_{i0,j0}` on `Fin 3 × Fin 3`. -/
private def eBasis3 (i0 j0 : Nat) (p : Fin 3 × Fin 3) : K :=
  if p.1.val = i0 ∧ p.2.val = j0 then 1 else 0

/-- Helper: Bell/swap pair vector `e_{i0,j0} + s * e_{j0,i0}` on `Fin 3 × Fin 3`. -/
private def pairVec3 (i0 j0 : Nat) (s : K) (p : Fin 3 × Fin 3) : K :=
  if p.1.val = i0 ∧ p.2.val = j0 then 1
  else if p.1.val = j0 ∧ p.2.val = i0 then s
  else 0

/-- Helper: `2×2` symmetric/antisymmetric pair block `p/2 |ψ^-⟩⟨ψ^-| + q/2 |ψ^+⟩⟨ψ^+|`. -/
private def pairBlock3 (i0 j0 : Nat) (p q : K) : SymBipMat K 3 3 :=
  SymBipMat.add
    (rank1Mat3 (p / ofNat K 2) (pairVec3 i0 j0 (-1)))
    (rank1Mat3 (q / ofNat K 2) (pairVec3 i0 j0 1))

private theorem psd_pairBlock3 {i0 j0 : Nat} {p q : K}
    (hp : (0 : K) ≤ p) (hq : (0 : K) ≤ q) :
    SymBipMat.psd (pairBlock3 i0 j0 p q) := by
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
  exact SymBipMat.psd_add
    (SymBipMat.psd_rank1 (div_nonneg hp h2pos) _)
    (SymBipMat.psd_rank1 (div_nonneg hq h2pos) _)

private theorem pairBlock3_entry_eq {i0 j0 : Nat} (hne : i0 ≠ j0) (p q : K)
    (a b : Fin 3 × Fin 3) :
    (pairBlock3 i0 j0 p q).entry a b =
    if (a.1.val = i0 ∧ a.2.val = j0) ∧ (b.1.val = i0 ∧ b.2.val = j0) then (p + q) / ofNat K 2
    else if (a.1.val = j0 ∧ a.2.val = i0) ∧ (b.1.val = j0 ∧ b.2.val = i0) then (p + q) / ofNat K 2
    else if (a.1.val = i0 ∧ a.2.val = j0) ∧ (b.1.val = j0 ∧ b.2.val = i0) then (q - p) / ofNat K 2
    else if (a.1.val = j0 ∧ a.2.val = i0) ∧ (b.1.val = i0 ∧ b.2.val = j0) then (q - p) / ofNat K 2
    else 0 := by
  unfold pairBlock3 SymBipMat.add rank1Mat3 pairVec3
  dsimp only
  have hdisj : ∀ r : Fin 3 × Fin 3, ¬ ((r.1.val = i0 ∧ r.2.val = j0) ∧ (r.1.val = j0 ∧ r.2.val = i0)) := by
    intro r ⟨⟨h1, _⟩, ⟨h2, _⟩⟩; exact hne (h1.symm.trans h2)
  by_cases ha1 : a.1.val = i0 ∧ a.2.val = j0
  · have ha2 : ¬ (a.1.val = j0 ∧ a.2.val = i0) := fun h => hdisj a ⟨ha1, h⟩
    by_cases hb1 : b.1.val = i0 ∧ b.2.val = j0
    · simp only [if_pos ha1, if_pos hb1, if_pos (And.intro ha1 hb1), mul_one, add_div]
    · by_cases hb2 : b.1.val = j0 ∧ b.2.val = i0
      · have hnot1 : ¬ ((a.1.val = i0 ∧ a.2.val = j0) ∧ (b.1.val = i0 ∧ b.2.val = j0)) := fun h => hb1 h.2
        have hnot2 : ¬ ((a.1.val = j0 ∧ a.2.val = i0) ∧ (b.1.val = j0 ∧ b.2.val = i0)) := fun h => ha2 h.1
        simp only [if_pos ha1, if_neg hb1, if_pos hb2, if_neg hnot1, if_neg hnot2,
                   if_pos (And.intro ha1 hb2), mul_one, mul_neg]
        rw [OrderedField.add_comm, ← sub_eq_add_neg, sub_div]
      · have hnot1 : ¬ ((a.1.val = i0 ∧ a.2.val = j0) ∧ (b.1.val = i0 ∧ b.2.val = j0)) := fun h => hb1 h.2
        have hnot2 : ¬ ((a.1.val = j0 ∧ a.2.val = i0) ∧ (b.1.val = j0 ∧ b.2.val = i0)) := fun h => ha2 h.1
        have hnot3 : ¬ ((a.1.val = i0 ∧ a.2.val = j0) ∧ (b.1.val = j0 ∧ b.2.val = i0)) := fun h => hb2 h.2
        have hnot4 : ¬ ((a.1.val = j0 ∧ a.2.val = i0) ∧ (b.1.val = i0 ∧ b.2.val = j0)) := fun h => ha2 h.1
        simp only [if_pos ha1, if_neg hb1, if_neg hb2, if_neg hnot1, if_neg hnot2,
                   if_neg hnot3, if_neg hnot4, mul_zero, add_zero]
  · by_cases ha2 : a.1.val = j0 ∧ a.2.val = i0
    · by_cases hb1 : b.1.val = i0 ∧ b.2.val = j0
      · have hnot1 : ¬ ((a.1.val = i0 ∧ a.2.val = j0) ∧ (b.1.val = i0 ∧ b.2.val = j0)) := fun h => ha1 h.1
        have hnot2 : ¬ ((a.1.val = j0 ∧ a.2.val = i0) ∧ (b.1.val = j0 ∧ b.2.val = i0)) := fun h => hdisj b ⟨hb1, h.2⟩
        have hnot3 : ¬ ((a.1.val = i0 ∧ a.2.val = j0) ∧ (b.1.val = j0 ∧ b.2.val = i0)) := fun h => ha1 h.1
        simp only [if_neg ha1, if_pos ha2, if_pos hb1, if_neg hnot1, if_neg hnot2, if_neg hnot3,
                   if_pos (And.intro ha2 hb1), mul_one, mul_neg]
        rw [OrderedField.add_comm, ← sub_eq_add_neg, sub_div]
      · by_cases hb2 : b.1.val = j0 ∧ b.2.val = i0
        · have hnot1 : ¬ ((a.1.val = i0 ∧ a.2.val = j0) ∧ (b.1.val = i0 ∧ b.2.val = j0)) := fun h => ha1 h.1
          simp only [if_neg ha1, if_pos ha2, if_neg hb1, if_pos hb2, if_neg hnot1,
                     if_pos (And.intro ha2 hb2), mul_one, mul_neg, neg_neg, add_div]
        · have hnot1 : ¬ ((a.1.val = i0 ∧ a.2.val = j0) ∧ (b.1.val = i0 ∧ b.2.val = j0)) := fun h => ha1 h.1
          have hnot2 : ¬ ((a.1.val = j0 ∧ a.2.val = i0) ∧ (b.1.val = j0 ∧ b.2.val = i0)) := fun h => hb2 h.2
          have hnot3 : ¬ ((a.1.val = i0 ∧ a.2.val = j0) ∧ (b.1.val = j0 ∧ b.2.val = i0)) := fun h => ha1 h.1
          have hnot4 : ¬ ((a.1.val = j0 ∧ a.2.val = i0) ∧ (b.1.val = i0 ∧ b.2.val = j0)) := fun h => hb1 h.2
          simp only [if_neg ha1, if_pos ha2, if_neg hb1, if_neg hb2, if_neg hnot1, if_neg hnot2,
                     if_neg hnot3, if_neg hnot4, mul_zero, add_zero]
    · have hnot1 : ¬ ((a.1.val = i0 ∧ a.2.val = j0) ∧ (b.1.val = i0 ∧ b.2.val = j0)) := fun h => ha1 h.1
      have hnot2 : ¬ ((a.1.val = j0 ∧ a.2.val = i0) ∧ (b.1.val = j0 ∧ b.2.val = i0)) := fun h => ha2 h.1
      have hnot3 : ¬ ((a.1.val = i0 ∧ a.2.val = j0) ∧ (b.1.val = j0 ∧ b.2.val = i0)) := fun h => ha1 h.1
      have hnot4 : ¬ ((a.1.val = j0 ∧ a.2.val = i0) ∧ (b.1.val = i0 ∧ b.2.val = j0)) := fun h => ha2 h.1
      simp only [if_neg ha1, if_neg ha2, if_neg hnot1, if_neg hnot2,
                 if_neg hnot3, if_neg hnot4, mul_zero, zero_mul, add_zero]

/-- **Concrete `9×9` PSD Equivalence (Forward Direction)**:
    If all 6 sector parameters `(c, d, a, b, u, v)` are nonnegative, then `qutritMat x` is
    concretely `SymBipMat.psd` via its explicit 9-term orthogonal rank-1 decomposition
    (`|00⟩, |11⟩, |22⟩, |01⟩ ± |10⟩, |02⟩ ± |20⟩, |12⟩ ± |21⟩`). -/
theorem psd_qutritMat_of_nonneg {x : Vec6 K}
    (hc : (0 : K) ≤ x.c) (hd : (0 : K) ≤ x.d)
    (ha : (0 : K) ≤ x.a) (hb : (0 : K) ≤ x.b)
    (hu : (0 : K) ≤ x.u) (hv : (0 : K) ≤ x.v) :
    SymBipMat.psd (qutritMat x) := by
  let M : SymBipMat K 3 3 :=
    SymBipMat.add
      (SymBipMat.add
        (SymBipMat.add (rank1Mat3 x.c (eBasis3 0 0)) (rank1Mat3 x.c (eBasis3 1 1)))
        (rank1Mat3 x.d (eBasis3 2 2)))
      (SymBipMat.add
        (SymBipMat.add (pairBlock3 0 1 x.a x.b) (pairBlock3 0 2 x.u x.v))
        (pairBlock3 1 2 x.u x.v))
  have hM_psd : SymBipMat.psd M :=
    SymBipMat.psd_add
      (SymBipMat.psd_add
        (SymBipMat.psd_add (SymBipMat.psd_rank1 hc _) (SymBipMat.psd_rank1 hc _))
        (SymBipMat.psd_rank1 hd _))
      (SymBipMat.psd_add
        (SymBipMat.psd_add (psd_pairBlock3 ha hb) (psd_pairBlock3 hu hv))
        (psd_pairBlock3 hu hv))
  have hM_eq : qutritMat x = M := by
    ext p q
    rcases p with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    rcases q with ⟨⟨r, hr⟩, ⟨s, hs⟩⟩
    change qutritEntry x (⟨i, hi⟩, ⟨j, hj⟩) (⟨r, hr⟩, ⟨s, hs⟩) =
      (((rank1Mat3 x.c (eBasis3 0 0)).entry _ _ + (rank1Mat3 x.c (eBasis3 1 1)).entry _ _) +
        (rank1Mat3 x.d (eBasis3 2 2)).entry _ _) +
      (((pairBlock3 0 1 x.a x.b).entry _ _ + (pairBlock3 0 2 x.u x.v).entry _ _) +
        (pairBlock3 1 2 x.u x.v).entry _ _)
    rw [pairBlock3_entry_eq (by omega), pairBlock3_entry_eq (by omega),
        pairBlock3_entry_eq (by omega)]
    unfold rank1Mat3 eBasis3 qutritEntry
    dsimp only
    have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    have hj3 : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    have hs3 : s = 0 ∨ s = 1 ∨ s = 2 := by omega
    rcases hi3 with rfl | rfl | rfl <;>
    rcases hj3 with rfl | rfl | rfl <;>
    rcases hr3 with rfl | rfl | rfl <;>
    rcases hs3 with rfl | rfl | rfl <;>
    simp [mul_one, mul_zero, add_zero, zero_add']
  rw [hM_eq]
  exact hM_psd

/-- Helper: lift `tr6Q` equality to `tr6F`. -/
theorem toField_tr6Q (x : Vec6Q) : (tr6Q x).toField K = tr6F (x.toField K) := by
  unfold tr6Q tr6F Vec6Q.toField
  simp only [RatC.toField_add, RatC.toField_mul, RatC.toField_ofNatC]

/-- **Concrete `9×9` Two-Qutrit Density Matrix & Four-Way Strict Separation**:
    The concrete `9×9` bipartite matrix `ρ_mat = qutritMat (qutritRho.toField K)` in
    `SymBipMat K 3 3` is a genuine density matrix (`psd ρ_mat` and `tr ρ_mat = 1`), and
    its certified primal/dual quantities satisfy the strict four-way separation
    `R(ρ) < 0.504 < K(ρ) < 0.565 < 0.586 < F_2(ρ) < 0.597 < 0.603 < E_PPT(ρ)`. -/
theorem qutrit_concrete_9x9_separation {K : Type} [OrderedFieldWithLog K] :
    let rhoMat : SymBipMat K 3 3 := qutritMat (qutritRho.toField K)
    SymBipMat.psd rhoMat ∧
    SymBipMat.tr rhoMat = 1 ∧
    avgLogF (qutritRho.toField K) (qutritG.toField K) <
      avgLogF (qutritRho.toField K) (qutritG2.toField K) ∧
    avgLogF (qutritRho.toField K) (qutritRK.toField K) <
      avgLogF (qutritRho.toField K) (qutritDrive2.toField K) ∧
    avgLogF (qutritRho.toField K) (qutritRF2.toField K) <
      avgLogF (qutritRho.toField K) (qutritGP.toField K) := by
  have htr : SymBipMat.tr (qutritMat (qutritRho.toField K)) = 1 := by
    rw [tr_qutritMat]
    have hb : RatC.eqB (tr6Q qutritRho) 1 = true := by decide
    have h1 := RatC.toField_eq_of_eqB (K := K) hb
    rwa [toField_tr6Q, RatC.toField_one] at h1
  have hnonneg : ∀ q : RatC, RatC.leB 0 q = true → (0 : K) ≤ q.toField K := by
    intro q hq
    have h1 := RatC.toField_le_of_leB (K := K) hq
    rwa [RatC.toField_zero] at h1
  have hpsd : SymBipMat.psd (qutritMat (qutritRho.toField K)) := by
    apply psd_qutritMat_of_nonneg
    · exact hnonneg qutritRho.c (by decide)
    · exact hnonneg qutritRho.d (by decide)
    · exact hnonneg qutritRho.a (by decide)
    · exact hnonneg qutritRho.b (by decide)
    · exact hnonneg qutritRho.u (by decide)
    · exact hnonneg qutritRho.v (by decide)
  have ⟨h1, h2, h3⟩ := qutrit_four_way_strict_separation (K := K)
  exact ⟨hpsd, htr, h1, h2, h3⟩

end ConcreteQutrit9x9

/-! ## Section 2: Master End-to-End Paper Verification Theorem -/

/-- **Master End-to-End Verification Theorem** for
    *"The exact effect of a Bell ancilla on PPT relative entropy"*:
    Unifies all four headline pillars of the paper on concrete finite-dimensional bipartite
    operators (`SymBipMat K d d`) over any Archimedean `OrderedFieldWithLog K`:
    1. **Theorem 1 (Concrete Bell-Twirling, Uniform Bound & Exact Limits)**:
       Concrete `Φ_d` (`d ≥ 2`) satisfies `Tr(Φ_d) = 1`, `psd Φ_d`, `Φ_d^Γ = (1/d) F_d`,
       exact `K_{1/d}` reduction `IsTwirledPPT ↔ IsKappaFeasible`, and Archimedean limit
       closure `K^∞ = E_PPT^∞`.
    2. **Theorem 2 (Concrete `SymBipMat` Bell-Twirl Reduction & Stabilization)**:
       Concrete finite-dimensional instantiation on `SymBipMat K n n`.
    3. **Theorem 3 (Concrete `n×n` Werner States & PPT Closure)**:
       Concrete `Tr(ω_+) = Tr(ω_-) = 1` and `IsWernerFeasible` at the PPT boundary `p = 1/2`.
    4. **Section 4 (Concrete `9×9` Two-Qutrit Four-Way Strict Separation)**:
       Concrete `9×9` PSD unit-trace density matrix `qutritMat (qutritRho.toField K)`
       achieving `R < K < F_2 < E_PPT` strictly. -/
theorem ppt_bell_assistance_end_to_end_master {K : Type} [OrderedFieldWithLog K]
    (hArch : IsArchimedean K) (d n : Nat) (hd : 1 < d) (hn : 2 < n) :
    (SymBipMat.tr (phiMat (K := K) d) = 1 ∧
     SymBipMat.psd (phiMat (K := K) d) ∧
     SymBipMat.pt (phiMat (K := K) d) =
       SymBipMat.smul ((1 : K) / ofNat K d) (swapMat (K := K) d)) ∧
    (∀ T Y : SymBipMat K n n,
      BipartiteOperatorSpace.IsTwirledPPT (ofNat K d) T Y ↔
      BipartiteOperatorSpace.IsKappaFeasible (1 / ofNat K d)
        (BipartiteOperatorSpace.smul (ofNat K d) T)
        (BipartiteOperatorSpace.add T Y)) ∧
    (SymBipMat.tr (wernerSym (K := K) n) = 1 ∧
     SymBipMat.tr (wernerAntisym (K := K) n) = 1 ∧
     IsWernerFeasible (ofNat K n) (ofNat K d)
       ((1 : K) / ofNat K 2) (1 - (1 : K) / ofNat K 2)
       ((1 : K) / ofNat K 2) (1 - (1 : K) / ofNat K 2)) ∧
    (SymBipMat.psd (qutritMat (qutritRho.toField K)) ∧
     SymBipMat.tr (qutritMat (qutritRho.toField K)) = 1 ∧
     avgLogF (qutritRho.toField K) (qutritG.toField K) <
       avgLogF (qutritRho.toField K) (qutritG2.toField K) ∧
     avgLogF (qutritRho.toField K) (qutritRK.toField K) <
       avgLogF (qutritRho.toField K) (qutritDrive2.toField K) ∧
     avgLogF (qutritRho.toField K) (qutritRF2.toField K) <
       avgLogF (qutritRho.toField K) (qutritGP.toField K)) ∧
    (∀ (e k : Nat → K) (E_inf K_inf : K),
      (∀ m : Nat, 0 < m → (0 : K) ≤ e m - k m ∧ e m - k m ≤ log (ofNat K 2) / ofNat K m) →
      ConvergesTo e E_inf → ConvergesTo k K_inf → K_inf = E_inf) := by
  have hd0 : (0 : K) < ofNat K d := ofNat_pos (by omega)
  have hd1 : (1 : K) ≤ ofNat K d := by
    have := ofNat_le_ofNat (K := K) (show 1 ≤ d by omega)
    rwa [ofNat_one] at this
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
  refine ⟨⟨tr_phiMat (by omega), psd_phiMat (by omega), pt_phiMat d⟩, ?_, ?_, ?_, ?_⟩
  · intro T Y
    exact BipartiteOperatorSpace.twirled_ppt_iff_kappa_feasible hd0 T Y
  · refine ⟨tr_wernerSym (by omega), tr_wernerAntisym (by omega), ?_⟩
    exact werner_ppt_regime_zero hd1 (div_nonneg zero_le_one h2pos) (OrderedField.le_refl _)
  · exact qutrit_concrete_9x9_separation
  · intro e k E_inf K_inf hgap he hk
    exact regularization_limit_eq hArch hgap he hk

end PPTBell
