import A37Carleman.ConcreteCoefficients

/-!
# Forest blocks for the concrete Carleman transformation

A composition of the input degree specifies the ordered widths of the
individual homogeneous coefficient matrices. Their tensor product is
the corresponding forest term in the change of coordinates.
-/

namespace A37Carleman

open scoped BigOperators Classical Matrix

set_option maxHeartbeats 2000000

variable {N : ℕ}

/-- Reindex a rectangular tensor matrix by canonical equalities of its degrees. -/
def transportBlock {a b c d : ℕ} (ha : a = c) (hb : b = d)
    (M : Matrix (Fin a → Fin N) (Fin b → Fin N) ℂ) :
    Matrix (Fin c → Fin N) (Fin d → Fin N) ℂ :=
  Matrix.reindex (Equiv.arrowCongr (finCongr ha) (Equiv.refl (Fin N)))
    (Equiv.arrowCongr (finCongr hb) (Equiv.refl (Fin N))) M

theorem transportBlock_norm {a b c d : ℕ} (ha : a = c) (hb : b = d)
    (M : Matrix (Fin a → Fin N) (Fin b → Fin N) ℂ) :
    matOpNorm (transportBlock ha hb M) = matOpNorm M :=
  matOpNorm_reindex _ _ _

/-- View a one-output homogeneous matrix as a tensor matrix of row degree one. -/
def oneOutputBlock {m : ℕ} (P : Matrix (Fin N) (Fin m → Fin N) ℂ) :
    Matrix (Fin 1 → Fin N) (Fin m → Fin N) ℂ :=
  Matrix.reindex tupleOneEquiv.symm (Equiv.refl _) P

theorem oneOutputBlock_norm {m : ℕ} (P : Matrix (Fin N) (Fin m → Fin N) ℂ) :
    matOpNorm (oneOutputBlock P) = matOpNorm P :=
  matOpNorm_reindex _ _ _

/-- Tensor product of the coefficient matrices specified by an ordered forest. -/
def forestBlock (P : (m : ℕ) → Matrix (Fin N) (Fin m → Fin N) ℂ) :
    (c : List ℕ) → Matrix (Fin c.length → Fin N) (Fin c.sum → Fin N) ℂ
  | [] => (1 : Matrix (Fin 0 → Fin N) (Fin 0 → Fin N) ℂ)
  | m :: c =>
    transportBlock (by simp [Nat.add_comm]) (by simp [List.sum_cons])
      (tensorMat (oneOutputBlock (P m)) (forestBlock P c))

theorem forestBlock_norm_le (P : (m : ℕ) → Matrix (Fin N) (Fin m → Fin N) ℂ)
    (f : ℕ → ℝ) (hf : ∀ m, 0 ≤ f m)
    (hP : ∀ m, matOpNorm (P m) ≤ f m) (c : List ℕ) :
    matOpNorm (forestBlock P c) ≤ listProd f c := by
  induction c with
  | nil =>
    change matOpNorm (1 : Matrix (Fin 0 → Fin N) (Fin 0 → Fin N) ℂ) ≤ 1
    exact matOpNorm_one_le
  | cons m c ih =>
    change matOpNorm (transportBlock (by omega : 1 + c.length = c.length + 1)
      (rfl : m + c.sum = m + c.sum)
      (tensorMat (oneOutputBlock (P m)) (forestBlock P c))) ≤ f m * listProd f c
    rw [transportBlock_norm]
    calc
      _ ≤ matOpNorm (oneOutputBlock (P m)) * matOpNorm (forestBlock P c) :=
        matOpNorm_tensorMat_le _ _
      _ ≤ f m * listProd f c := by
        rw [oneOutputBlock_norm]
        exact mul_le_mul (hP m) ih (matOpNorm_nonneg _) (hf m)

/-- Transport an ordered forest to the requested output and input degrees. -/
noncomputable def forestTerm
    (P : (m : ℕ) → Matrix (Fin N) (Fin m → Fin N) ℂ)
    (a b : ℕ) (c : List ℕ) :
    Matrix (Fin a → Fin N) (Fin b → Fin N) ℂ :=
  if ha : c.length = a then
    if hb : c.sum = b then transportBlock ha hb (forestBlock P c) else 0
  else 0

/-- The actual block of the change of tensor coordinates, constructed by a
finite sum over ordered compositions rather than supplied as an assumption. -/
noncomputable def compositionBlock
    (P : (m : ℕ) → Matrix (Fin N) (Fin m → Fin N) ℂ)
    (a b : ℕ) : Matrix (Fin a → Fin N) (Fin b → Fin N) ℂ :=
  ((compositions b a).map (forestTerm P a b)).sum

theorem forestTerm_norm_le
    (P : (m : ℕ) → Matrix (Fin N) (Fin m → Fin N) ℂ)
    (f : ℕ → ℝ) (hf : ∀ m, 0 ≤ f m) (hP : ∀ m, matOpNorm (P m) ≤ f m)
    (a b : ℕ) (c : List ℕ) :
    matOpNorm (forestTerm P a b c) ≤ listProd f c := by
  unfold forestTerm
  split_ifs
  · rw [transportBlock_norm]
    exact forestBlock_norm_le P f hf hP c
  all_goals
    rw [matOpNorm_zero]
    exact listProd_nonneg hf c

theorem listMatrixSum_norm_le {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (L : List (Matrix I J ℂ)) :
    matOpNorm L.sum ≤ (L.map matOpNorm).sum := by
  induction L with
  | nil => simp [matOpNorm_zero]
  | cons M L ih =>
    simp only [List.sum_cons, List.map_cons]
    calc
      matOpNorm (M + L.sum) ≤ matOpNorm M + matOpNorm L.sum := matOpNorm_add_le M L.sum
      _ ≤ matOpNorm M + (L.map matOpNorm).sum := add_le_add_left ih _

theorem compositionBlock_norm_le
    (P : (m : ℕ) → Matrix (Fin N) (Fin m → Fin N) ℂ)
    (f : ℕ → ℝ) (hf : ∀ m, 0 ≤ f m) (hP : ∀ m, matOpNorm (P m) ≤ f m)
    (a b : ℕ) :
    matOpNorm (compositionBlock P a b) ≤ compProdSum f b a := by
  unfold compositionBlock compProdSum
  apply le_trans (listMatrixSum_norm_le _)
  rw [List.map_map]
  let L := compositions b a
  change (L.map (fun c => matOpNorm (forestTerm P a b c))).sum ≤
    (L.map (listProd f)).sum
  induction L with
  | nil => simp
  | cons c L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (forestTerm_norm_le P f hf hP a b c) ih

/-- Forward Carleman transformation block constructed from actual coefficients. -/
noncomputable def forwardBlock (lam : Fin N → ℂ)
    (F : Matrix (Fin N) (Fin N × Fin N) ℂ) (a b : ℕ) :
    Matrix (Fin a → Fin N) (Fin b → Fin N) ℂ :=
  compositionBlock (psiCoefficient lam F) a b

/-- Generic inverse-block bound: once the concrete inverse coefficients satisfy
the scalar majorant, their composition blocks inherit the proved bound. -/
theorem compositionBlock_majorant_le
    (P : (m : ℕ) → Matrix (Fin N) (Fin m → Fin N) ℂ)
    {R : ℝ} (hR : 0 < R)
    (hP : ∀ m, matOpNorm (P m) ≤ majorantCoeff R m)
    {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    matOpNorm (compositionBlock P a b) ≤ (3 / 2 : ℝ)^a * (6 * R)^(b - a) :=
  le_trans (compositionBlock_norm_le P _ (majorantCoeff_nonneg hR.le) hP a b)
    (majorantBlock_le hR ha hab)

/-- Positive degree and its word jointly index the finite truncation. -/
abbrev TruncatedIndex (N k : ℕ) := Σ j : Fin k, Fin (j.val + 1) → Fin N

/-- Assemble a dependent family of rectangular blocks into the actual finite matrix. -/
def assembleBlocks {k : ℕ}
    (P : (a b : ℕ) → Matrix (Fin a → Fin N) (Fin b → Fin N) ℂ) :
    Matrix (TruncatedIndex N k) (TruncatedIndex N k) ℂ :=
  fun i j => P (i.1.val + 1) (j.1.val + 1) i.2 j.2

/-- Spectral diagonal blocks of the truncated linearized ODE. -/
noncomputable def truncatedSpectralMatrix (lam : Fin N → ℂ) (k : ℕ) :
    Matrix (TruncatedIndex N k) (TruncatedIndex N k) ℂ :=
  Matrix.diagonal (fun i => ∑ r : Fin (i.1.val + 1), lam (i.2 r))

/-- The actual finite Carleman matrix in eigen-coordinates. -/
noncomputable def truncatedCarlemanMatrix (lam : Fin N → ℂ)
    (F : Matrix (Fin N) (Fin N × Fin N) ℂ) (k : ℕ) :
    Matrix (TruncatedIndex N k) (TruncatedIndex N k) ℂ :=
  truncatedSpectralMatrix lam k + (fun (i j : TruncatedIndex N k) =>
    if h : i.1.val + 2 = j.1.val + 1 then
      quadraticBlock F (i.1.val + 1) i.2 (fun r => j.2 (Fin.cast h r))
    else 0 : Matrix (TruncatedIndex N k) (TruncatedIndex N k) ℂ)

/-- The forward change of coordinates, with all blocks computed from the
Sylvester recurrence. -/
noncomputable def truncatedForwardMatrix (lam : Fin N → ℂ)
    (F : Matrix (Fin N) (Fin N × Fin N) ℂ) (k : ℕ) :
    Matrix (TruncatedIndex N k) (TruncatedIndex N k) ℂ :=
  assembleBlocks (forwardBlock lam F)

/-- A matrix entry outside the diagonal and immediate superdiagonal is zero. -/
theorem truncatedCarleman_offBand (lam : Fin N → ℂ)
    (F : Matrix (Fin N) (Fin N × Fin N) ℂ) (k : ℕ)
    (i j : TruncatedIndex N k)
    (hd : i.1 ≠ j.1) (hs : i.1.val + 2 ≠ j.1.val + 1) :
    truncatedCarlemanMatrix lam F k i j = 0 := by
  classical
  have hij : i ≠ j := fun h => hd (congrArg Sigma.fst h)
  simp [truncatedCarlemanMatrix, truncatedSpectralMatrix, Matrix.add_apply,
    Matrix.diagonal_apply, hij, hs]

/-- The exact lifted initial condition, in the same coordinates as the finite matrix. -/
def truncatedTensorState (x : Fin N → ℂ) (k : ℕ) : TruncatedIndex N k → ℂ :=
  fun i => tensorPower x (i.1.val + 1) i.2


end A37Carleman
