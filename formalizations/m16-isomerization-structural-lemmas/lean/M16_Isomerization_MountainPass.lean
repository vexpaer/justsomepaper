/- 
  M16_Isomerization_MountainPass.lean
  Lean 4.36.0 formalization of selected integer-vector identities and a conditional
  discrete path criterion associated with Open Quantum Problem M16.
  This is a supporting-lemma package, not a resolution of M16.
  Mathematical priority is not claimed. Lean priority is provisional for this exact package.
  Scope:
    - 3D integer-vector translation invariance; 1D charge-weighted centering,
      Lagrange identity, and a one-way diameter-to-inertia bound.
    - Cleared dipole numerator trace-zero orthonormal-axis sum, evenness, scaling,
      aligned attraction and perpendicular repulsion identities.
    - Discrete list path-peak bounds and a conditional confinement implication
      assuming an escape-energy lower bound.
    - Finite exact arithmetic certificates.
  General flexible Born-Oppenheimer molecules, continuous reaction paths, min-maxing
  compactness modulo translations, and the required escape-energy bound remain open.
  No external dependencies; no custom axioms.
-/

namespace M16Isomerization
/-! ## Section 1: 3D Vector Algebra & Finite Sum Helpers -/
structure Vec3 where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq, Repr
def Vec3.add (u v : Vec3) : Vec3 := ⟨u.x + v.x, u.y + v.y, u.z + v.z⟩
def Vec3.sub (u v : Vec3) : Vec3 := ⟨u.x - v.x, u.y - v.y, u.z - v.z⟩
def Vec3.neg (u : Vec3) : Vec3 := ⟨-u.x, -u.y, -u.z⟩
def Vec3.scale (s : Int) (u : Vec3) : Vec3 := ⟨s * u.x, s * u.y, s * u.z⟩
def Vec3.dot (u v : Vec3) : Int := u.x * v.x + u.y * v.y + u.z * v.z
def Vec3.sq (u : Vec3) : Int := Vec3.dot u u
def e1 : Vec3 := ⟨1, 0, 0⟩
def e2 : Vec3 := ⟨0, 1, 0⟩
def e3 : Vec3 := ⟨0, 0, 1⟩
theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -a := by omega
    have := Int.mul_nonneg hn hn
    rw [Int.neg_mul_neg] at this
    exact this
theorem vec3_sq_nonneg (u : Vec3) : 0 ≤ Vec3.sq u := by
  unfold Vec3.sq Vec3.dot
  have hx := int_sq_nonneg u.x
  have hy := int_sq_nonneg u.y
  have hz := int_sq_nonneg u.z
  omega
theorem vec3_sq_pos_of_ne_zero (u : Vec3) (hne : u ≠ ⟨0, 0, 0⟩) : 0 < Vec3.sq u := by
  cases u with | mk x y z =>
  unfold Vec3.sq Vec3.dot
  dsimp only
  have hx := int_sq_nonneg x
  have hy := int_sq_nonneg y
  have hz := int_sq_nonneg z
  by_cases h0 : x * x + y * y + z * z = 0
  · exfalso
    have hx0 : x * x = 0 := by omega
    have hy0 : y * y = 0 := by omega
    have hz0 : z * z = 0 := by omega
    have rx : x = 0 := by rcases Int.mul_eq_zero.mp hx0 with h | h <;> exact h
    have ry : y = 0 := by rcases Int.mul_eq_zero.mp hy0 with h | h <;> exact h
    have rz : z = 0 := by rcases Int.mul_eq_zero.mp hz0 with h | h <;> exact h
    subst rx; subst ry; subst rz
    exact hne rfl
  · omega
def finSum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => finSum n f + f n
theorem finSum_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]
theorem finSum_add (n : Nat) (f g : Nat → Int) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [finSum, ih]; omega
theorem finSum_sub (n : Nat) (f g : Nat → Int) :
    finSum n (fun i => f i - g i) = finSum n f - finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [finSum, ih]; omega
theorem finSum_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero => simp [finSum]
  | succ k ih => simp only [finSum, ih, Int.mul_add]
theorem finSum_mul_right (n : Nat) (f : Nat → Int) (c : Int) :
    finSum n (fun i => f i * c) = finSum n f * c := by
  induction n with
  | zero => simp [finSum]
  | succ k ih => simp only [finSum, ih, Int.add_mul]
theorem finSum_nonneg {n : Nat} {f : Nat → Int} (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ finSum n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [finSum]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    omega
theorem finSum_le_finSum {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i ≤ g i) :
    finSum n f ≤ finSum n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [finSum]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    omega
/-! ## Section 2: Theorem 1 — Translation Invariance & Center-of-Mass Lagrange Identity -/
/-- **Theorem 1a (Exact Translation Invariance of Internuclear Differences & Squared Distances)**. -/
theorem inter_diff_trans_inv (u v t : Vec3) :
    Vec3.sub (Vec3.add u t) (Vec3.add v t) = Vec3.sub u v := by
  cases u; cases v; cases t
  unfold Vec3.add Vec3.sub
  dsimp only
  congr 1 <;> omega
theorem sqDist3_trans_inv (u v t : Vec3) :
    Vec3.sq (Vec3.sub (Vec3.add u t) (Vec3.add v t)) = Vec3.sq (Vec3.sub u v) := by
  rw [inter_diff_trans_inv]
/-- 1D charge-weighted total charge `Z = sum_{j < M} z_j` and CoM numerator `C = sum_{j < M} z_j y_j`. -/
def totalCharge (M : Nat) (z : Nat → Int) : Int := finSum M z
def comNum1D (M : Nat) (z y : Nat → Int) : Int := finSum M (fun j => z j * y j)
/-- **Theorem 1b (Exact Zero-Sum Centering)**:
    `sum_{j < M} z_j (Z y_j - C) = 0`. -/
theorem centered_charge_sum_zero (M : Nat) (z y : Nat → Int) :
    finSum M (fun j => z j * (totalCharge M z * y j - comNum1D M z y)) = 0 := by
  have h1 :
      finSum M (fun j => z j * (totalCharge M z * y j - comNum1D M z y)) =
      finSum M (fun j => totalCharge M z * (z j * y j)) -
      finSum M (fun j => z j * comNum1D M z y) := by
    rw [← finSum_sub]
    apply finSum_congr; intro j _
    rw [Int.mul_sub]
    congr 1; ac_rfl
  rw [h1, finSum_mul_left, finSum_mul_right]
  unfold totalCharge comNum1D
  omega
/-- **Theorem 1c (Exact 1D Weighted Lagrange / Parallel-Axis Identity)**:
    `2 * sum_j z_j (Z y_j - C)^2 = Z * sum_{j,k} z_j z_k (y_j - y_k)^2`. -/
theorem lagrange_com_1d (M : Nat) (z y : Nat → Int) :
    2 * finSum M (fun j => z j * ((totalCharge M z * y j - comNum1D M z y) *
                                  (totalCharge M z * y j - comNum1D M z y))) =
    totalCharge M z * finSum M (fun j => finSum M (fun k =>
      z j * z k * ((y j - y k) * (y j - y k)))) := by
  let Z := totalCharge M z
  let C := comNum1D M z y
  let S2 := finSum M (fun j => z j * (y j * y j))
  -- Expand LHS = 2 * (Z^2 * S2 - Z * C^2)
  have hL :
      finSum M (fun j => z j * ((Z * y j - C) * (Z * y j - C))) =
      Z * Z * S2 - Z * (C * C) := by
    have hpt : ∀ j,
        z j * ((Z * y j - C) * (Z * y j - C)) =
        (Z * Z) * (z j * (y j * y j)) - (2 * Z * C) * (z j * y j) + (C * C) * z j := by
      intro j
      simp only [Int.sub_mul, Int.mul_sub]
      have e1 : z j * (Z * y j * (Z * y j)) = Z * Z * (z j * (y j * y j)) := by ac_rfl
      have e2 : z j * (Z * y j * C) = Z * C * (z j * y j) := by ac_rfl
      have e3 : z j * (C * (Z * y j)) = Z * C * (z j * y j) := by ac_rfl
      have e4 : z j * (C * C) = C * C * z j := by ac_rfl
      have e5 : 2 * Z * C * (z j * y j) = Z * C * (z j * y j) + Z * C * (z j * y j) := by
        have : (2 : Int) * Z = Z + Z := by omega
        rw [this, Int.add_mul, Int.add_mul]
      rw [e1, e2, e3, e4, e5]; omega
    have hs :
        finSum M (fun j => z j * ((Z * y j - C) * (Z * y j - C))) =
        (Z * Z) * S2 - (2 * Z * C) * C + (C * C) * Z := by
      rw [finSum_congr (fun j _ => hpt j), finSum_add, finSum_sub,
          finSum_mul_left, finSum_mul_left, finSum_mul_left]
      rfl
    rw [hs]
    have c1 : 2 * Z * C * C = Z * (C * C) + Z * (C * C) := by
      have : (2 : Int) * Z = Z + Z := by omega
      rw [this, Int.add_mul, Int.add_mul, Int.mul_assoc]
    have c2 : C * C * Z = Z * (C * C) := Int.mul_comm (C * C) Z
    rw [c1, c2]; omega
  -- Expand RHS double sum = 2 * (Z * S2 - C^2)
  have hR :
      finSum M (fun j => finSum M (fun k => z j * z k * ((y j - y k) * (y j - y k)))) =
      2 * (Z * S2 - C * C) := by
    have hpt : ∀ j k,
        z j * z k * ((y j - y k) * (y j - y k)) =
        (z j * (y j * y j)) * z k + z j * (z k * (y k * y k)) - 2 * ((z j * y j) * (z k * y k)) := by
      intro j k
      simp only [Int.sub_mul, Int.mul_sub]
      have e1 : z j * z k * (y j * y j) = z j * (y j * y j) * z k := by ac_rfl
      have e2 : z j * z k * (y k * y k) = z j * (z k * (y k * y k)) := by ac_rfl
      have e3 : z j * z k * (y j * y k) = (z j * y j) * (z k * y k) := by ac_rfl
      have e4 : z j * z k * (y k * y j) = (z j * y j) * (z k * y k) := by ac_rfl
      rw [e1, e2, e3, e4]; omega
    have s1 :
        finSum M (fun j => finSum M (fun k => z j * z k * ((y j - y k) * (y j - y k)))) =
        finSum M (fun j => finSum M (fun k => (z j * (y j * y j)) * z k)) +
        finSum M (fun j => finSum M (fun k => z j * (z k * (y k * y k)))) -
        finSum M (fun j => finSum M (fun k => 2 * ((z j * y j) * (z k * y k)))) := by
      have step :
          finSum M (fun j => finSum M (fun k => z j * z k * ((y j - y k) * (y j - y k)))) =
          finSum M (fun j =>
            finSum M (fun k => (z j * (y j * y j)) * z k) +
            finSum M (fun k => z j * (z k * (y k * y k))) -
            finSum M (fun k => 2 * ((z j * y j) * (z k * y k)))) := by
        apply finSum_congr; intro j _
        rw [finSum_congr (fun k _ => hpt j k), finSum_sub, finSum_add]
      rw [step, finSum_sub, finSum_add]
    rw [s1]
    have tA : finSum M (fun j => finSum M (fun k => (z j * (y j * y j)) * z k)) = S2 * Z := by
      have step : finSum M (fun j => finSum M (fun k => (z j * (y j * y j)) * z k)) =
                  finSum M (fun j => (z j * (y j * y j)) * Z) := by
        apply finSum_congr; intro j _; exact finSum_mul_left M (z j * (y j * y j)) z
      rw [step, finSum_mul_right]
    have tB : finSum M (fun j => finSum M (fun k => z j * (z k * (y k * y k)))) = Z * S2 := by
      have step : finSum M (fun j => finSum M (fun k => z j * (z k * (y k * y k)))) =
                  finSum M (fun j => z j * S2) := by
        apply finSum_congr; intro j _; exact finSum_mul_left M (z j) (fun k => z k * (y k * y k))
      rw [step, finSum_mul_right]; rfl
    have tC : finSum M (fun j => finSum M (fun k => 2 * ((z j * y j) * (z k * y k)))) = 2 * (C * C) := by
      have step : finSum M (fun j => finSum M (fun k => 2 * ((z j * y j) * (z k * y k)))) =
                  finSum M (fun j => (2 * (z j * y j)) * C) := by
        apply finSum_congr; intro j _
        have inner : finSum M (fun k => 2 * ((z j * y j) * (z k * y k))) =
                     finSum M (fun k => (2 * (z j * y j)) * (z k * y k)) := by
          apply finSum_congr; intro k _; ac_rfl
        rw [inner, finSum_mul_left]; rfl
      rw [step, finSum_mul_right, finSum_mul_left, Int.mul_assoc]; rfl
    rw [tA, tB, tC, Int.mul_comm S2 Z, Int.mul_sub]; omega
  rw [hL, hR]
  simp only [Int.mul_sub]
  have e1 : 2 * (Z * Z * S2) = Z * (2 * (Z * S2)) := by ac_rfl
  have e2 : 2 * (Z * (C * C)) = Z * (2 * (C * C)) := by ac_rfl
  rw [e1, e2]
/-- **Theorem 1d (Diameter Controls Centered Radius Modulo Translation)**:
    If all pairwise 1D squared distances satisfy `(y_j - y_k)^2 ≤ D2` with `z_j ≥ 0`,
    then `2 * sum_j z_j (Z y_j - C)^2 ≤ Z^3 * D2`. -/
theorem diameter_controls_com_inertia (M : Nat) (z y : Nat → Int) (D2 : Int)
    (hz : ∀ j, j < M → 0 ≤ z j)
    (hdiam : ∀ j k, j < M → k < M → (y j - y k) * (y j - y k) ≤ D2) :
    2 * finSum M (fun j => z j * ((totalCharge M z * y j - comNum1D M z y) *
                                  (totalCharge M z * y j - comNum1D M z y))) ≤
    totalCharge M z * (totalCharge M z * totalCharge M z * D2) := by
  rw [lagrange_com_1d]
  have hZ : 0 ≤ totalCharge M z := finSum_nonneg hz
  apply Int.mul_le_mul_of_nonneg_left _ hZ
  have hbound :
      finSum M (fun j => finSum M (fun k => z j * z k * ((y j - y k) * (y j - y k)))) ≤
      finSum M (fun j => finSum M (fun k => z j * z k * D2)) := by
    apply finSum_le_finSum; intro j hj
    apply finSum_le_finSum; intro k hk
    have hzk : 0 ≤ z j * z k := Int.mul_nonneg (hz j hj) (hz k hk)
    exact Int.mul_le_mul_of_nonneg_left (hdiam j k hj hk) hzk
  have hrhs :
      finSum M (fun j => finSum M (fun k => z j * z k * D2)) =
      totalCharge M z * totalCharge M z * D2 := by
    have step :
        finSum M (fun j => finSum M (fun k => z j * z k * D2)) =
        finSum M (fun j => (z j * D2) * totalCharge M z) := by
      apply finSum_congr; intro j _
      have inner : finSum M (fun k => z j * z k * D2) =
                   finSum M (fun k => (z j * D2) * z k) := by
        apply finSum_congr; intro k _; ac_rfl
      rw [inner, finSum_mul_left]; rfl
    rw [step, finSum_mul_right, finSum_mul_right]
    ac_rfl
  rw [← hrhs]
  exact hbound
/-! ## Section 3: Theorem 2 — Dipole-Dipole Harmonicity & Head-to-Tail Attraction -/
/-- Cleared-denominator dipole-dipole interaction:
    `W_dd(r; d1, d2) = ||r||^2 (d1 . d2) - 3 (d1 . r)(d2 . r)`. -/
def dipoleW (r d1 d2 : Vec3) : Int :=
  Vec3.sq r * Vec3.dot d1 d2 - 3 * (Vec3.dot d1 r * Vec3.dot d2 r)
/-- **Theorem 2a (Exact Zero Orthonormal-Axis Sum / Trace-Zero Identity)**:
    `W_dd(e1; d1, d2) + W_dd(e2; d1, d2) + W_dd(e3; d1, d2) = 0`. -/
theorem dipole_orthogonal_sum_zero (d1 d2 : Vec3) :
    dipoleW e1 d1 d2 + dipoleW e2 d1 d2 + dipoleW e3 d1 d2 = 0 := by
  cases d1; cases d2
  unfold dipoleW e1 e2 e3 Vec3.sq Vec3.dot
  simp only [Int.mul_one, Int.mul_zero, Int.add_zero, Int.zero_add, Int.one_mul]
  omega
/-- Corollary: `W_dd` cannot be strictly positive along all three orthogonal axes. -/
theorem dipole_cannot_be_pos_all_axes (d1 d2 : Vec3) :
    ¬ (0 < dipoleW e1 d1 d2 ∧ 0 < dipoleW e2 d1 d2 ∧ 0 < dipoleW e3 d1 d2) := by
  intro ⟨h1, h2, h3⟩
  have hsum := dipole_orthogonal_sum_zero d1 d2
  omega
/-- **Theorem 2b (Antipodal Evenness & Quadratic Scaling in Separation `r`)**. -/
theorem dipole_even_in_r (r d1 d2 : Vec3) :
    dipoleW (Vec3.neg r) d1 d2 = dipoleW r d1 d2 := by
  cases r with | mk rx ry rz =>
  cases d1 with | mk a1 b1 c1 =>
  cases d2 with | mk a2 b2 c2 =>
  unfold dipoleW Vec3.neg Vec3.sq Vec3.dot
  dsimp only
  rw [Int.neg_mul_neg rx rx, Int.neg_mul_neg ry ry, Int.neg_mul_neg rz rz]
  simp only [Int.mul_neg]
  have h1 : ∀ u v w : Int, -u + -v + -w = -(u + v + w) := fun u v w => by omega
  rw [h1, h1, Int.neg_mul_neg]
theorem dipole_scaling (lam : Int) (r d1 d2 : Vec3) :
    dipoleW (Vec3.scale lam r) d1 d2 = (lam * lam) * dipoleW r d1 d2 := by
  cases r with | mk rx ry rz =>
  cases d1 with | mk a1 b1 c1 =>
  cases d2 with | mk a2 b2 c2 =>
  unfold dipoleW Vec3.scale Vec3.sq Vec3.dot
  dsimp only
  have hsq : lam * rx * (lam * rx) + lam * ry * (lam * ry) + lam * rz * (lam * rz) =
             (lam * lam) * (rx * rx + ry * ry + rz * rz) := by
    simp only [Int.mul_add]
    have s1 : lam * rx * (lam * rx) = lam * lam * (rx * rx) := by ac_rfl
    have s2 : lam * ry * (lam * ry) = lam * lam * (ry * ry) := by ac_rfl
    have s3 : lam * rz * (lam * rz) = lam * lam * (rz * rz) := by ac_rfl
    rw [s1, s2, s3]
  have hd1 : a1 * (lam * rx) + b1 * (lam * ry) + c1 * (lam * rz) =
             lam * (a1 * rx + b1 * ry + c1 * rz) := by
    simp only [Int.mul_add]
    have s1 : a1 * (lam * rx) = lam * (a1 * rx) := by ac_rfl
    have s2 : b1 * (lam * ry) = lam * (b1 * ry) := by ac_rfl
    have s3 : c1 * (lam * rz) = lam * (c1 * rz) := by ac_rfl
    rw [s1, s2, s3]
  have hd2 : a2 * (lam * rx) + b2 * (lam * ry) + c2 * (lam * rz) =
             lam * (a2 * rx + b2 * ry + c2 * rz) := by
    simp only [Int.mul_add]
    have s1 : a2 * (lam * rx) = lam * (a2 * rx) := by ac_rfl
    have s2 : b2 * (lam * ry) = lam * (b2 * ry) := by ac_rfl
    have s3 : c2 * (lam * rz) = lam * (c2 * rz) := by ac_rfl
    rw [s1, s2, s3]
  rw [hsq, hd1, hd2, Int.mul_sub]
  congr 1
  · ac_rfl
  · ac_rfl
/-- **Theorem 2c (Strict Head-to-Tail Attraction)**:
    For identical nonzero dipoles d ≠ 0, W_dd(d; d, d) = -2 ||d||^4 < 0. -/
theorem dipole_aligned_attraction (d : Vec3) (hne : d ≠ ⟨0, 0, 0⟩) :
    dipoleW d d d = -2 * (Vec3.sq d * Vec3.sq d) ∧ dipoleW d d d < 0 := by
  have heq : dipoleW d d d = -2 * (Vec3.sq d * Vec3.sq d) := by
    unfold dipoleW Vec3.sq
    omega
  have hpos : 0 < Vec3.sq d := vec3_sq_pos_of_ne_zero d hne
  have hsq_pos : 0 < Vec3.sq d * Vec3.sq d := Int.mul_pos hpos hpos
  exact ⟨heq, by omega⟩
theorem dipole_ortho_repulsion (r d : Vec3) (hortho : Vec3.dot d r = 0) :
    dipoleW r d d = Vec3.sq r * Vec3.sq d := by
  unfold dipoleW Vec3.sq
  rw [hortho]; simp
/- The perpendicular identity is exact; nonzero vectors make it strictly positive. -/
theorem dipole_ortho_repulsion_positive (r d : Vec3)
    (hr : r ≠ ⟨0, 0, 0⟩) (hd : d ≠ ⟨0, 0, 0⟩)
    (hortho : Vec3.dot d r = 0) :
    0 < dipoleW r d d := by
  rw [dipole_ortho_repulsion r d hortho]
  exact Int.mul_pos (vec3_sq_pos_of_ne_zero r hr) (vec3_sq_pos_of_ne_zero d hd)
/-! ## Section 4: Theorem 3 — Mountain-Pass Peak Bounds & Sub-Dissociation Compactness -/
/-- Peak energy along a nonempty discrete path `x :: xs`. -/
def pathPeak {α : Type u} (E : α → Int) : List α → Int
  | [] => 0
  | [x] => E x
  | x :: y :: ys => max (E x) (pathPeak E (y :: ys))
theorem pathPeak_ge_mem {α : Type u} (E : α → Int) (xs : List α) (x : α) (hx : x ∈ xs) :
    E x ≤ pathPeak E xs := by
  induction xs with
  | nil => cases hx
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.mem_singleton] at hx
      subst hx
      exact Int.le_refl _
    | cons b bs =>
      simp only [pathPeak]
      cases hx with
      | head => exact Int.le_max_left _ _
      | tail _ hmem => exact Int.le_trans (ih hmem) (Int.le_max_right _ _)
/-- **Theorem 3a (Mountain-Pass Min-Max Lower Bound by Endpoints)**:
    Every path from `Y0` to `Y1` has peak energy at least `max(E(Y0), E(Y1))`. -/
theorem mountain_pass_ge_endpoints {α : Type u} (E : α → Int) (xs : List α) (Y0 Y1 : α)
    (h0 : Y0 ∈ xs) (h1 : Y1 ∈ xs) :
    max (E Y0) (E Y1) ≤ pathPeak E xs := by
  have g0 := pathPeak_ge_mem E xs Y0 h0
  have g1 := pathPeak_ge_mem E xs Y1 h1
  omega
/-- **Theorem 3b (Sub-Dissociation Compactness Criterion)**:
    If every escaping configuration outside ball `InBall` has energy `≥ e_diss`, and a
    reaction path `xs` has peak energy `pathPeak E xs < e_diss`, then EVERY vertex along
    `xs` lies strictly inside `InBall`. -/
theorem sub_dissociation_stays_in_ball {α : Type u} (E : α → Int) (InBall : α → Prop)
    (e_diss : Int) (h_escape : ∀ y, ¬ InBall y → e_diss ≤ E y)
    (xs : List α) (h_below : pathPeak E xs < e_diss) :
    ∀ x, x ∈ xs → InBall x := by
  intro x hx
  by_cases hin : InBall x
  · exact hin
  · exfalso
    have h1 := h_escape x hin
    have h2 := pathPeak_ge_mem E xs x hx
    omega
/-! ## Section 5: Theorem 4 — Zero-Axiom Finite Certificates (`decide`) -/
/-- Certificate 1: Concrete 3-nucleus neutral HCN molecule (`z = [1, 6, 7]`, `Z = 14`,
    `y = [0, 2, 5]`), verifying charge-weighted center numerator C = 47 (centroid coordinate 47/14), zero-sum centering, and Lagrange identity `16156`. -/
def hcnZ : Nat → Int
  | 0 => 1
  | 1 => 6
  | _ => 7
def hcnY : Nat → Int
  | 0 => 0
  | 1 => 2
  | _ => 5
theorem cert_m16_hcn_com_identity :
    totalCharge 3 hcnZ = 14 ∧
    comNum1D 3 hcnZ hcnY = 47 ∧
    finSum 3 (fun j => hcnZ j * (totalCharge 3 hcnZ * hcnY j - comNum1D 3 hcnZ hcnY)) = 0 ∧
    2 * finSum 3 (fun j => hcnZ j * ((totalCharge 3 hcnZ * hcnY j - comNum1D 3 hcnZ hcnY) *
                                     (totalCharge 3 hcnZ * hcnY j - comNum1D 3 hcnZ hcnY))) = 16156 ∧
    totalCharge 3 hcnZ * finSum 3 (fun j => finSum 3 (fun k =>
      hcnZ j * hcnZ k * ((hcnY j - hcnY k) * (hcnY j - hcnY k)))) = 16156 := by
  decide
/-- Certificate 2: Concrete dipole orthogonal cancellation and head-to-tail attraction `-392`. -/
theorem cert_m16_dipole_axes_cancel :
    dipoleW e1 ⟨2, -1, 3⟩ ⟨1, 4, -2⟩ +
    dipoleW e2 ⟨2, -1, 3⟩ ⟨1, 4, -2⟩ +
    dipoleW e3 ⟨2, -1, 3⟩ ⟨1, 4, -2⟩ = 0 ∧
    dipoleW ⟨2, -1, 3⟩ ⟨2, -1, 3⟩ ⟨2, -1, 3⟩ = -392 := by
  decide
/-- Certificate 3: Concrete 5-step discrete isomerization path with peak `-4 < -2 = e_diss`. -/
def samplePathE : Nat → Int
  | 0 => -10
  | 1 => -7
  | 2 => -4
  | 3 => -7
  | _ => -9
theorem cert_m16_mountain_pass_ball :
    pathPeak samplePathE [0, 1, 2, 3, 4] = -4 ∧
    max (samplePathE 0) (samplePathE 4) = -9 ∧
    pathPeak samplePathE [0, 1, 2, 3, 4] < -2 := by
  decide
end M16Isomerization
-- Axiom audit of every top-level theorem declaration:
#print axioms M16Isomerization.int_sq_nonneg
#print axioms M16Isomerization.vec3_sq_nonneg
#print axioms M16Isomerization.vec3_sq_pos_of_ne_zero
#print axioms M16Isomerization.finSum_congr
#print axioms M16Isomerization.finSum_add
#print axioms M16Isomerization.finSum_sub
#print axioms M16Isomerization.finSum_mul_left
#print axioms M16Isomerization.finSum_mul_right
#print axioms M16Isomerization.finSum_nonneg
#print axioms M16Isomerization.finSum_le_finSum
#print axioms M16Isomerization.inter_diff_trans_inv
#print axioms M16Isomerization.sqDist3_trans_inv
#print axioms M16Isomerization.centered_charge_sum_zero
#print axioms M16Isomerization.lagrange_com_1d
#print axioms M16Isomerization.diameter_controls_com_inertia
#print axioms M16Isomerization.dipole_orthogonal_sum_zero
#print axioms M16Isomerization.dipole_cannot_be_pos_all_axes
#print axioms M16Isomerization.dipole_even_in_r
#print axioms M16Isomerization.dipole_scaling
#print axioms M16Isomerization.dipole_aligned_attraction
#print axioms M16Isomerization.dipole_ortho_repulsion
#print axioms M16Isomerization.dipole_ortho_repulsion_positive
#print axioms M16Isomerization.pathPeak_ge_mem
#print axioms M16Isomerization.mountain_pass_ge_endpoints
#print axioms M16Isomerization.sub_dissociation_stays_in_ball
#print axioms M16Isomerization.cert_m16_hcn_com_identity
#print axioms M16Isomerization.cert_m16_dipole_axes_cancel
#print axioms M16Isomerization.cert_m16_mountain_pass_ball
