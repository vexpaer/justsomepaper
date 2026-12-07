import OddMoments.OrderedField

/-!
# Probabilist Hermite Polynomials, Christoffel–Darboux Identity & Theorem 2

Proves **Theorem 2 (Universal Equilibrium Strict Hyperbolicity for All Odd `M = 2n - 1 ≥ 3`)**:
1. Defines the monic probabilist Hermite polynomials `He : Nat → Poly F`.
2. Proves the exact algebraic Christoffel–Darboux / Turán identity for all `n : Nat`:
   `He_{n+1}(x)² - He_{n+2}(x) · He_n(x) = n! · ∑_{j=0}^{n} He_j(x)² / j! > 0`.
3. Proves Ruffini factorization for monic polynomials with `m` strictly ordered roots.
4. Proves by induction over any `IVTOrdField F` that `He (n+1)` and `He n` have `n+1` and `n`
   strictly interlacing real simple roots (`hermite_interlacing_roots`).
5. Defines `P_MM_eq n = He_n² - (n+2) He_{n-1}² + 2(n-2)! ∑_{j=0}^{n-2} He_j² / j!`,
   proves `P_MM_eq(s) > 0` at every root `s` of `He_{n-1}` and `P_MM_eq(r) < 0` at every root `r`
   of `He_n`, and concludes `HasStrictRealRoots (P_MM_eq n) (2 * n)` for every `n ≥ 2`!
-/

namespace OddMoments

section HermiteAlgebra

variable {F : Type} [OrdField F]

/-- Monic probabilist Hermite polynomials `He_n(x)`. -/
def He : Nat → Poly F
  | 0 => [1]
  | 1 => [0, 1]
  | n + 2 => polySub (polyMul polyX (He (n + 1))) (polyScale (natCast (n + 1)) (He n))

theorem eval_He_zero (x : F) : evalPoly (He 0) x = 1 := evalPoly_const 1 x
theorem eval_He_one (x : F) : evalPoly (He 1) x = x := evalPoly_X x

theorem eval_He_succ2 (n : Nat) (x : F) :
    evalPoly (He (n + 2)) x = x * evalPoly (He (n + 1)) x - natCast (n + 1) * evalPoly (He n) x := by
  change evalPoly (polySub (polyMul polyX (He (n + 1))) (polyScale (natCast (n + 1)) (He n))) x = _
  rw [evalPoly_sub, evalPoly_mul, evalPoly_X, evalPoly_scale]

/-- Prepend `k` zeros (multiply by `x^k`). -/
def shiftX : Nat → Poly F → Poly F
  | 0, p => p
  | k + 1, p => 0 :: shiftX k p

theorem evalPoly_shiftX (k : Nat) (p : Poly F) (x : F) :
    evalPoly (shiftX k p) x = powF x k * evalPoly p x := by
  induction k with
  | zero => unfold shiftX; rw [powF_zero, OrdField.one_mul]
  | succ k ih =>
    unfold shiftX
    rw [evalPoly_cons, OrdField.zero_add, ih]
    change x * (powF x k * evalPoly p x) = (x * powF x k) * evalPoly p x
    rw [OrdField.mul_assoc]

theorem length_shiftX (k : Nat) (p : Poly F) :
    (shiftX k p).length = k + p.length := by
  induction k with
  | zero => simp [shiftX]
  | succ k ih => simp [shiftX, ih]; omega

def padZeros (p : Poly F) : Nat → Poly F
  | 0 => p
  | k + 1 => padZeros p k ++ [0]

theorem evalPoly_append_zero (p : Poly F) (x : F) :
    evalPoly (p ++ [0]) x = evalPoly p x := by
  induction p with
  | nil => simp only [List.nil_append, evalPoly, mul_zero', add_zero']
  | cons c cs ih => simp only [List.cons_append, evalPoly]; rw [ih]

theorem evalPoly_padZeros (p : Poly F) (k : Nat) (x : F) :
    evalPoly (padZeros p k) x = evalPoly p x := by
  induction k with
  | zero => rfl
  | succ k ih => unfold padZeros; rw [evalPoly_append_zero, ih]

theorem length_padZeros (p : Poly F) (k : Nat) :
    (padZeros p k).length = p.length + k := by
  induction k with
  | zero => rfl
  | succ k ih => unfold padZeros; simp only [List.length_append, List.length_cons, List.length_nil, ih]; omega

def normalizeLen (p : Poly F) (d : Nat) : Poly F :=
  padZeros p (d - p.length)

theorem evalPoly_normalizeLen (p : Poly F) (d : Nat) (x : F) :
    evalPoly (normalizeLen p d) x = evalPoly p x :=
  evalPoly_padZeros p (d - p.length) x

theorem length_normalizeLen (p : Poly F) (d : Nat) (h : p.length ≤ d) :
    (normalizeLen p d).length = d := by
  unfold normalizeLen; rw [length_padZeros]; omega

theorem length_polyAdd_le (p q : Poly F) :
    (polyAdd p q).length ≤ max p.length q.length := by
  induction p generalizing q with
  | nil => unfold polyAdd; simp
  | cons a p ih =>
    cases q with
    | nil => unfold polyAdd; simp
    | cons b q =>
      unfold polyAdd; simp only [List.length_cons]
      have h := ih q; omega

theorem length_polyScale (s : F) (p : Poly F) :
    (polyScale s p).length = p.length := by
  induction p with
  | nil => rfl
  | cons a p ih => unfold polyScale; simp [ih]

theorem length_polySub_le (p q : Poly F) :
    (polySub p q).length ≤ max p.length q.length := by
  unfold polySub polyNeg
  have h := length_polyAdd_le p (polyScale (-1) q)
  rw [length_polyScale] at h; exact h

theorem length_polyMul_le (p q : Poly F) :
    (polyMul p q).length ≤ p.length + q.length := by
  induction p with
  | nil => unfold polyMul; simp
  | cons a p ih =>
    unfold polyMul
    have h1 := length_polyAdd_le (polyScale a q) (0 :: polyMul p q)
    rw [length_polyScale] at h1
    simp only [List.length_cons] at h1 ⊢
    omega

theorem length_He_le (k : Nat) : (He (F := F) k).length ≤ k + 1 := by
  suffices hs : ∀ m : Nat, ∀ j ≤ m, (He (F := F) j).length ≤ j + 1 from hs k k (Nat.le_refl k)
  intro m
  induction m with
  | zero =>
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp [He]
  | succ m ih =>
    intro j hj
    by_cases hle : j ≤ m
    · exact ih j hle
    · have hjm : j = m + 1 := by omega
      subst hjm
      cases m with
      | zero => simp [He]
      | succ r =>
        change (polySub (polyMul (polyX : Poly F) (He (r + 1))) (polyScale (natCast (r + 1)) (He r))).length ≤ r + 3
        have h1 := length_polySub_le (polyMul (polyX : Poly F) (He (r + 1))) (polyScale (natCast (r + 1)) (He r))
        have h3 := ih (r + 1) (by omega)
        have h4 := ih r (by omega)
        rw [length_polyScale] at h1
        have hmulX : ∀ p : Poly F, (polyMul (polyX : Poly F) p).length ≤ max 2 (p.length + 1) := by
          intro p
          change (polyAdd (polyScale (0 : F) p) (0 :: polyAdd (polyScale 1 p) (0 :: []))).length ≤ max 2 (p.length + 1)
          have ha := length_polyAdd_le (polyScale (0 : F) p) (0 :: polyAdd (polyScale 1 p) [0])
          have hb := length_polyAdd_le (polyScale (1 : F) p) [0]
          rw [length_polyScale] at ha hb
          simp only [List.length_cons, List.length_nil] at ha hb
          omega
        have hm := hmulX (He (F := F) (r + 1))
        omega

/-- Monic decomposition of `He n`: `He_n(x) = x^n + q(x)` with `q.length = n`. -/
theorem He_monic_decomp (n : Nat) :
    ∃ q : Poly F, q.length = n ∧ ∀ x : F, evalPoly (He n) x = powF x n + evalPoly q x := by
  suffices h : ∀ m : Nat, ∀ k ≤ m,
      ∃ q : Poly F, q.length = k ∧ ∀ x : F, evalPoly (He k) x = powF x k + evalPoly q x from
    h n n (Nat.le_refl n)
  intro m
  induction m with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    exact ⟨[], rfl, fun x => by rw [eval_He_zero, powF_zero, evalPoly_nil, add_zero']⟩
  | succ m ih =>
    intro k hk
    by_cases hle : k ≤ m
    · exact ih k hle
    · have hkeq : k = m + 1 := by omega
      subst hkeq
      cases m with
      | zero =>
        exact ⟨[0], rfl, fun x => by
          rw [eval_He_one, powF_one, evalPoly_cons, evalPoly_nil, mul_zero', add_zero', add_zero']⟩
      | succ r =>
        rcases ih (r + 1) (by omega) with ⟨q1, hq1_len, hq1⟩
        let q_raw : Poly F := polySub (0 :: q1) (polyScale (natCast (r + 1)) (He r))
        have hqraw_len : q_raw.length ≤ r + 2 := by
          have h1 := length_polySub_le (0 :: q1) (polyScale (natCast (r + 1)) (He (F := F) r))
          have h2 := length_He_le (F := F) r
          rw [length_polyScale, List.length_cons, hq1_len] at h1
          unfold q_raw; omega
        refine ⟨normalizeLen q_raw (r + 2), length_normalizeLen q_raw (r + 2) hqraw_len, fun x => ?_⟩
        rw [evalPoly_normalizeLen, eval_He_succ2, hq1 x]
        unfold q_raw
        rw [evalPoly_sub, evalPoly_cons, OrdField.zero_add, evalPoly_scale]
        change x * (powF x (r + 1) + evalPoly q1 x) - natCast (r + 1) * evalPoly (He r) x =
          x * powF x (r + 1) + (x * evalPoly q1 x - natCast (r + 1) * evalPoly (He r) x)
        rw [OrdField.left_distrib, OrdField.sub_eq_add_neg, OrdField.sub_eq_add_neg, OrdField.add_assoc]

/-- Exact algebraic Christoffel–Darboux / Turán identity for probabilist Hermite polynomials:
    For all `n : Nat` and `x : F`:
    `He_{n+1}(x)² - He_{n+2}(x) · He_n(x) = n! · ∑_{j=0}^{n} He_j(x)² / j!`. -/
theorem hermite_christoffel_darboux (n : Nat) (x : F) :
    evalPoly (He (n + 1)) x * evalPoly (He (n + 1)) x -
      evalPoly (He (n + 2)) x * evalPoly (He n) x =
    factF n * sumFin (n + 1) (fun j => (evalPoly (He j.val) x * evalPoly (He j.val) x) / factF j.val) := by
  induction n with
  | zero =>
    simp only [sumFin, Fin.last]
    rw [eval_He_one, eval_He_zero, eval_He_succ2, eval_He_one, eval_He_zero, natCast_one]
    change x * x - (x * x - 1 * 1) * 1 = factF 0 * (0 + (1 * 1) / factF 0)
    have hf0 : (factF 0 : F) = 1 := natCast_one
    rw [hf0, OrdField.one_mul, mul_one', OrdField.zero_add, OrdField.div_eq_mul_inv,
        OrdField.one_mul, OrdField.one_mul]
    have hinv1 : OrdField.inv (1 : F) = 1 := by
      have h := OrdField.mul_inv_cancel (ne_of_gt' (OrdField.zero_lt_one (F := F)))
      rw [OrdField.one_mul] at h; exact h
    rw [hinv1, OrdField.sub_eq_add_neg, OrdField.sub_eq_add_neg, neg_add', neg_neg',
        ← OrdField.add_assoc, OrdField.add_neg_cancel, OrdField.zero_add]
  | succ n ih =>
    have hstep : evalPoly (He (n + 2)) x * evalPoly (He (n + 2)) x -
        evalPoly (He (n + 3)) x * evalPoly (He (n + 1)) x =
        natCast (n + 1) * (evalPoly (He (n + 1)) x * evalPoly (He (n + 1)) x -
          evalPoly (He (n + 2)) x * evalPoly (He n) x) +
        evalPoly (He (n + 1)) x * evalPoly (He (n + 1)) x := by
      rw [eval_He_succ2 (n + 1) x]
      have hrec : evalPoly (He (n + 2)) x =
          x * evalPoly (He (n + 1)) x - natCast (n + 1) * evalPoly (He n) x := eval_He_succ2 n x
      let A := evalPoly (He (n + 1)) x
      let B := evalPoly (He (n + 2)) x
      let C := evalPoly (He n) x
      let k1 : F := natCast (n + 1)
      have hk2 : (natCast (n + 2) : F) = k1 + 1 := rfl
      change B * B - (x * B - natCast (n + 2) * A) * A = k1 * (A * A - B * C) + A * A
      have hBxA : B * B - (x * B) * A = -(k1 * (B * C)) := by
        have h1 : B - x * A = -(k1 * C) := by
          change evalPoly (He (n + 2)) x - x * evalPoly (He (n + 1)) x = -(natCast (n + 1) * evalPoly (He n) x)
          rw [hrec, OrdField.sub_eq_add_neg, OrdField.sub_eq_add_neg]
          calc x * A + -(k1 * C) + -(x * A) = (x * A + -(x * A)) + -(k1 * C) := by ac_rfl
            _ = 0 + -(k1 * C) := by rw [OrdField.add_neg_cancel]
            _ = -(k1 * C) := OrdField.zero_add _
        calc B * B - (x * B) * A = B * (B - x * A) := by
              rw [OrdField.sub_eq_add_neg, OrdField.sub_eq_add_neg, OrdField.left_distrib, mul_neg']
              congr 1; congr 1; ac_rfl
          _ = B * -(k1 * C) := by rw [h1]
          _ = -(k1 * (B * C)) := by rw [mul_neg']; congr 1; ac_rfl
      rw [hk2]
      calc B * B - (x * B - (k1 + 1) * A) * A
          = (B * B - (x * B) * A) + ((k1 + 1) * A) * A := by
            rw [OrdField.sub_eq_add_neg, OrdField.sub_eq_add_neg, OrdField.sub_eq_add_neg,
                right_distrib', neg_mul', neg_add', neg_neg', OrdField.add_assoc]
        _ = -(k1 * (B * C)) + (k1 * (A * A) + A * A) := by
            rw [hBxA, right_distrib', OrdField.one_mul, right_distrib', OrdField.mul_assoc]
        _ = k1 * (A * A - B * C) + A * A := by
            rw [OrdField.sub_eq_add_neg, OrdField.left_distrib, mul_neg']; ac_rfl
    rw [hstep, ih]
    let f : Nat → F := fun j => (evalPoly (He j) x * evalPoly (He j) x) / factF j
    have hsum_step : sumFin (n + 2) (fun j => f j.val) = sumFin (n + 1) (fun j => f j.val) + f (n + 1) := rfl
    change natCast (n + 1) * (factF n * sumFin (n + 1) (fun j => f j.val)) +
        evalPoly (He (n + 1)) x * evalPoly (He (n + 1)) x =
      factF (n + 1) * sumFin (n + 2) (fun j => f j.val)
    rw [hsum_step, OrdField.left_distrib, ← OrdField.mul_assoc, ← factF_succ n]
    congr 1
    unfold f
    exact (mul_div_cancel' (factF_ne_zero (F := F) (n + 1))).symm

theorem hermite_turan_pos (n : Nat) (x : F) :
    0 < evalPoly (He (n + 1)) x * evalPoly (He (n + 1)) x -
        evalPoly (He (n + 2)) x * evalPoly (He n) x := by
  rw [hermite_christoffel_darboux n x]
  apply OrdField.mul_pos (factF_pos n)
  apply sumFin_pos_of_nonneg_of_exists_pos
  · intro j
    rw [OrdField.div_eq_mul_inv]
    exact mul_nonneg' (sq_nonneg' _) (le_of_lt' (inv_pos' (factF_pos j.val)))
  · refine ⟨⟨0, Nat.zero_lt_succ n⟩, ?_⟩
    dsimp only
    rw [eval_He_zero, OrdField.one_mul]
    exact div_pos' OrdField.zero_lt_one (factF_pos 0)

theorem hermite_no_common_root (n : Nat) {r : F}
    (hr : evalPoly (He (n + 2)) r = 0) : evalPoly (He (n + 1)) r ≠ 0 := by
  intro h0
  have hpos := hermite_turan_pos n r
  rw [hr, h0, mul_zero', zero_mul', sub_self'] at hpos
  exact OrdField.lt_irrefl 0 hpos

def sumPoly : (m : Nat) → (Fin m → Poly F) → Poly F
  | 0, _ => []
  | m + 1, f => polyAdd (sumPoly m (fun i => f i.castSucc)) (f (Fin.last m))

theorem evalPoly_sumPoly (m : Nat) (f : Fin m → Poly F) (x : F) :
    evalPoly (sumPoly m f) x = sumFin m (fun i => evalPoly (f i) x) := by
  induction m with
  | zero => rfl
  | succ m ih => unfold sumPoly sumFin; rw [evalPoly_add, ih]

theorem length_sumPoly_le (m : Nat) (f : Fin m → Poly F) (B : Nat)
    (hf : ∀ i, (f i).length ≤ B) : (sumPoly m f).length ≤ B := by
  induction m with
  | zero => unfold sumPoly; simp
  | succ m ih =>
    unfold sumPoly
    have h1 := length_polyAdd_le (sumPoly m (fun i => f i.castSucc)) (f (Fin.last m))
    have h2 := ih (fun i => f i.castSucc) (fun i => hf i.castSucc)
    have h3 := hf (Fin.last m)
    omega

/-- **Exact Morin–McDonald / `C_{η,n}` Equilibrium Characteristic Polynomial** (`n ≥ 2`):
    `P_MM_eq n = He_n² - (n+2) He_{n-1}² + 2(n-2)! ∑_{j=0}^{n-2} He_j² / j!`. -/
def P_MM_eq (n : Nat) : Poly F :=
  polyAdd
    (polySub (polyMul (He n) (He n)) (polyScale (natCast (n + 2)) (polyMul (He (n - 1)) (He (n - 1)))))
    (polyScale ((2 : F) * factF (n - 2))
      (sumPoly (n - 1) (fun j => polyScale (1 / factF j.val) (polyMul (He j.val) (He j.val)))))

theorem eval_P_MM_eq (n : Nat) (x : F) :
    evalPoly (P_MM_eq n) x =
      evalPoly (He n) x * evalPoly (He n) x -
      natCast (n + 2) * (evalPoly (He (n - 1)) x * evalPoly (He (n - 1)) x) +
      ((2 : F) * factF (n - 2)) *
        sumFin (n - 1) (fun j => (evalPoly (He j.val) x * evalPoly (He j.val) x) / factF j.val) := by
  unfold P_MM_eq
  rw [evalPoly_add, evalPoly_sub, evalPoly_mul, evalPoly_scale, evalPoly_mul,
      evalPoly_scale, evalPoly_sumPoly]
  congr 1; congr 1
  apply sumFin_congr; intro j
  rw [evalPoly_scale, evalPoly_mul, OrdField.div_eq_mul_inv, OrdField.div_eq_mul_inv,
      OrdField.one_mul, OrdField.mul_comm]

theorem P_MM_eq_pos_at_prev_root {n : Nat} (hn : 2 ≤ n) {s : F}
    (hs : evalPoly (He (n - 1)) s = 0) : 0 < evalPoly (P_MM_eq n) s := by
  rw [eval_P_MM_eq, hs, mul_zero', mul_zero', OrdField.sub_eq_add_neg, neg_zero', add_zero']
  apply add_pos_of_nonneg_of_pos' (sq_nonneg' _)
  apply OrdField.mul_pos (OrdField.mul_pos (pos_of_natCast_succ 1) (factF_pos (n - 2)))
  apply sumFin_pos_of_nonneg_of_exists_pos
  · intro j
    rw [OrdField.div_eq_mul_inv]
    exact mul_nonneg' (sq_nonneg' _) (le_of_lt' (inv_pos' (factF_pos j.val)))
  · refine ⟨⟨0, by omega⟩, ?_⟩
    dsimp only; rw [eval_He_zero, OrdField.one_mul]
    exact div_pos' OrdField.zero_lt_one (factF_pos 0)

theorem P_MM_eq_neg_at_root {n : Nat} (hn : 2 ≤ n) {r : F}
    (hr : evalPoly (He n) r = 0) : evalPoly (P_MM_eq n) r < 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hcd := hermite_christoffel_darboux m r
  rw [hr, zero_mul', OrdField.sub_eq_add_neg, neg_zero', add_zero'] at hcd
  rw [eval_P_MM_eq]
  simp only [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega]
  rw [hr, mul_zero', OrdField.mul_assoc (2 : F) (factF m)]
  change (0 : F) - natCast (m + 4) * (evalPoly (He (m + 1)) r * evalPoly (He (m + 1)) r) +
      2 * (factF m * sumFin (m + 1) (fun j => (evalPoly (He j.val) r * evalPoly (He j.val) r) / factF j.val)) < 0
  rw [← hcd]
  have hval : (0 : F) - natCast (m + 4) * (evalPoly (He (m + 1)) r * evalPoly (He (m + 1)) r) +
      2 * (evalPoly (He (m + 1)) r * evalPoly (He (m + 1)) r) =
      -(natCast (m + 2) * (evalPoly (He (m + 1)) r * evalPoly (He (m + 1)) r)) := by
    have h4 : (natCast (m + 4) : F) = natCast (m + 2) + 2 := by
      rw [show m + 4 = (m + 2) + 2 by omega, natCast_add]; rfl
    rw [h4, right_distrib', OrdField.sub_eq_add_neg, OrdField.zero_add, neg_add',
        OrdField.add_assoc, OrdField.add_comm (-(2 * _)), OrdField.add_neg_cancel, add_zero']
  rw [hval]
  have hne : evalPoly (He (m + 1)) r ≠ 0 := hermite_no_common_root m hr
  exact neg_neg_of_pos' (OrdField.mul_pos (pos_of_natCast_succ (m + 1)) (sq_pos_of_ne_zero' hne))

theorem P_MM_eq_monic_decomp {n : Nat} (hn : 2 ≤ n) :
    ∃ q : Poly F, q.length = 2 * n ∧ ∀ x : F, evalPoly (P_MM_eq n) x = powF x (2 * n) + evalPoly q x := by
  rcases He_monic_decomp (F := F) n with ⟨qn, hqn_len, hqn⟩
  have h2 : (2 : F) = 1 + 1 := by change ((0 : F) + 1) + 1 = 1 + 1; rw [OrdField.zero_add]
  let p_low : Poly F :=
    polyAdd
      (polyAdd (polyScale 2 (shiftX n qn)) (polyMul qn qn))
      (polyAdd
        (polyNeg (polyScale (natCast (n + 2)) (polyMul (He (n - 1)) (He (n - 1)))))
        (polyScale ((2 : F) * factF (n - 2))
          (sumPoly (n - 1) (fun j => polyScale (1 / factF j.val) (polyMul (He j.val) (He j.val))))))
  have hplow_len : p_low.length ≤ 2 * n := by
    have hA : (polyAdd (polyScale (2 : F) (shiftX n qn)) (polyMul qn qn)).length ≤ 2 * n := by
      have h1 := length_polyAdd_le (polyScale (2 : F) (shiftX n qn)) (polyMul qn qn)
      have h2' : (polyScale (2 : F) (shiftX n qn)).length = 2 * n := by
        rw [length_polyScale, length_shiftX, hqn_len]; omega
      have h3' := length_polyMul_le qn qn
      rw [hqn_len] at h3'; omega
    have hB : (polyNeg (polyScale (natCast (n + 2)) (polyMul (He (F := F) (n - 1)) (He (n - 1))))).length ≤ 2 * n := by
      unfold polyNeg
      rw [length_polyScale, length_polyScale]
      have h1 := length_polyMul_le (He (F := F) (n - 1)) (He (n - 1))
      have h2' := length_He_le (F := F) (n - 1)
      omega
    have hC : (polyScale ((2 : F) * factF (n - 2))
        (sumPoly (n - 1) (fun j => polyScale (1 / factF j.val) (polyMul (He (F := F) j.val) (He j.val))))).length ≤ 2 * n := by
      rw [length_polyScale]
      apply length_sumPoly_le
      intro j
      rw [length_polyScale]
      have h1 := length_polyMul_le (He (F := F) j.val) (He j.val)
      have h2' := length_He_le (F := F) j.val
      have hj : j.val < n - 1 := j.isLt
      omega
    have hBC := length_polyAdd_le
      (polyNeg (polyScale (natCast (n + 2)) (polyMul (He (F := F) (n - 1)) (He (n - 1)))))
      (polyScale ((2 : F) * factF (n - 2))
        (sumPoly (n - 1) (fun j => polyScale (1 / factF j.val) (polyMul (He j.val) (He j.val)))))
    have hall := length_polyAdd_le
      (polyAdd (polyScale (2 : F) (shiftX n qn)) (polyMul qn qn))
      (polyAdd
        (polyNeg (polyScale (natCast (n + 2)) (polyMul (He (F := F) (n - 1)) (He (n - 1)))))
        (polyScale ((2 : F) * factF (n - 2))
          (sumPoly (n - 1) (fun j => polyScale (1 / factF j.val) (polyMul (He j.val) (He j.val))))))
    unfold p_low; omega
  refine ⟨normalizeLen p_low (2 * n), length_normalizeLen p_low (2 * n) hplow_len, fun x => ?_⟩
  rw [evalPoly_normalizeLen, eval_P_MM_eq, hqn x]
  unfold p_low
  rw [evalPoly_add, evalPoly_add, evalPoly_scale, evalPoly_shiftX, evalPoly_mul,
      evalPoly_add, evalPoly_neg, evalPoly_scale, evalPoly_mul, evalPoly_scale, evalPoly_sumPoly]
  have hsum_eq : sumFin (n - 1) (fun j => evalPoly (polyScale (1 / factF j.val) (polyMul (He j.val) (He j.val))) x) =
      sumFin (n - 1) (fun j => (evalPoly (He j.val) x * evalPoly (He j.val) x) / factF j.val) := by
    apply sumFin_congr; intro j
    rw [evalPoly_scale, evalPoly_mul, OrdField.div_eq_mul_inv, OrdField.div_eq_mul_inv,
        OrdField.one_mul, OrdField.mul_comm]
  rw [hsum_eq]
  have hsq : (powF x n + evalPoly qn x) * (powF x n + evalPoly qn x) =
      powF x (2 * n) + (2 * (powF x n * evalPoly qn x) + evalPoly qn x * evalPoly qn x) := by
    have h2n : powF x (2 * n) = powF x n * powF x n := by
      rw [show 2 * n = n + n by omega, powF_add]
    rw [h2n, h2]
    simp only [OrdField.left_distrib, right_distrib', OrdField.one_mul]
    rw [OrdField.mul_comm (evalPoly qn x) (powF x n)]; ac_rfl
  rw [hsq, OrdField.sub_eq_add_neg]; ac_rfl

/-- Ruffini synthetic division by `(x - r)`. -/
def ruffiniStep (r : F) : Poly F → Poly F × F
  | [] => ([], 0)
  | [c] => ([], c)
  | c :: cs =>
    let (qs, rem) := ruffiniStep r cs
    (rem :: qs, c + r * rem)

theorem ruffiniStep_spec (r : F) (p : Poly F) (x : F) :
    let (q, rem) := ruffiniStep r p
    evalPoly p x = (x - r) * evalPoly q x + rem := by
  induction p with
  | nil => dsimp only [ruffiniStep, evalPoly]; rw [mul_zero', OrdField.zero_add]
  | cons c cs ih =>
    cases cs with
    | nil => dsimp only [ruffiniStep, evalPoly]; rw [mul_zero', mul_zero', add_zero', OrdField.zero_add]
    | cons c2 cs2 =>
      dsimp only [ruffiniStep]
      have hih := ih
      rcases hst : ruffiniStep r (c2 :: cs2) with ⟨qs, rem⟩
      rw [hst] at hih
      dsimp only at hih ⊢
      rw [evalPoly_cons, hih, evalPoly_cons]
      simp only [OrdField.sub_eq_add_neg, OrdField.left_distrib, right_distrib', neg_mul', mul_neg']
      have hc : r * rem + -(r * rem) = 0 := OrdField.add_neg_cancel _
      have ha1 : x * (r * evalPoly qs x) = r * (x * evalPoly qs x) := by ac_rfl
      rw [ha1]
      calc c + (x * (x * evalPoly qs x) + -(r * (x * evalPoly qs x)) + x * rem)
          = x * rem + x * (x * evalPoly qs x) + -(r * (x * evalPoly qs x)) + c + (r * rem + -(r * rem)) := by
            rw [hc, add_zero']; ac_rfl
        _ = _ := by ac_rfl

theorem ruffiniStep_monic (r : F) (q : Poly F) (d : Nat) (hq : q.length = d + 1) :
    ∃ q' : Poly F, q'.length = d ∧
      ∀ x : F, (powF x (d + 1) + evalPoly q x) - (powF r (d + 1) + evalPoly q r) =
        (x - r) * (powF x d + evalPoly q' x) := by
  let p : Poly F := q ++ [1]
  have hp_ev : ∀ x : F, evalPoly p x = powF x (d + 1) + evalPoly q x := by
    intro x
    have h0 : ∀ (l : Poly F), evalPoly (l ++ [1]) x = evalPoly l x + powF x l.length := by
      intro l
      induction l with
      | nil => simp only [List.nil_append, evalPoly, mul_zero', add_zero', List.length_nil, powF_zero, OrdField.zero_add]
      | cons a l ihl =>
        simp only [List.cons_append, evalPoly, List.length_cons]
        rw [ihl, OrdField.left_distrib]; change a + (x * evalPoly l x + x * powF x l.length) = (a + x * evalPoly l x) + x * powF x l.length
        rw [← OrdField.add_assoc]
    have h1 := h0 q; rw [hq, OrdField.add_comm] at h1; exact h1
  have hspec := ruffiniStep_spec r p
  have hrem_eq : (ruffiniStep r p).2 = evalPoly p r := by
    have hr := hspec r
    rcases hst : ruffiniStep r p with ⟨qs, rem⟩
    rw [hst] at hr; dsimp only at hr ⊢
    rw [sub_self', zero_mul', OrdField.zero_add] at hr; exact hr.symm
  have hlead : ∀ (l : Poly F), (ruffiniStep r (l ++ [1])).1.length = l.length ∧
      ∃ qs : Poly F, qs.length = l.length - 1 ∧
        (∀ x : F, 1 ≤ l.length → evalPoly (ruffiniStep r (l ++ [1])).1 x = powF x (l.length - 1) + evalPoly qs x) := by
    intro l
    induction l with
    | nil => refine ⟨rfl, [], rfl, fun _ h => by simp at h⟩
    | cons a l ihl =>
      cases l with
      | nil =>
        refine ⟨rfl, [], rfl, fun x _ => ?_⟩
        change evalPoly [1] x = powF x 0 + evalPoly [] x
        simp only [evalPoly, mul_zero', add_zero', powF_zero]
      | cons a2 l2 =>
        rcases ihl with ⟨hlen, qs, hqs_len, hqs_ev⟩
        refine ⟨?_, ?_⟩
        · change ((ruffiniStep r ((a2 :: l2) ++ [1])).2 :: (ruffiniStep r ((a2 :: l2) ++ [1])).1).length = (a2 :: l2).length + 1
          rw [List.length_cons, hlen]
        · refine ⟨(ruffiniStep r ((a2 :: l2) ++ [1])).2 :: qs, by simp [hqs_len], ?_⟩
          intro x _
          have hstep_ev := hqs_ev x (by simp)
          simp only [List.length_cons, Nat.add_sub_cancel] at hstep_ev ⊢
          change evalPoly ((ruffiniStep r ((a2 :: l2) ++ [1])).2 :: (ruffiniStep r ((a2 :: l2) ++ [1])).1) x =
            powF x (l2.length + 1) + evalPoly ((ruffiniStep r ((a2 :: l2) ++ [1])).2 :: qs) x
          rw [evalPoly_cons, evalPoly_cons, hstep_ev, OrdField.left_distrib]
          change _ + (x * powF x l2.length + x * evalPoly qs x) = x * powF x l2.length + (_ + x * evalPoly qs x)
          ac_rfl
  rcases hlead q with ⟨_, qs, hqs_len, hqs_ev⟩
  rw [hq, Nat.add_sub_cancel] at hqs_len
  refine ⟨qs, hqs_len, fun x => ?_⟩
  have hx := hspec x
  rcases hst : ruffiniStep r p with ⟨qfull, rem⟩
  rw [hst] at hx hrem_eq; dsimp only at hx hrem_eq
  rw [hrem_eq] at hx
  have hsub : evalPoly p x - evalPoly p r = (x - r) * evalPoly qfull x := by
    rw [hx, OrdField.sub_eq_add_neg, OrdField.add_assoc, OrdField.add_neg_cancel, add_zero']
  rw [hp_ev x, hp_ev r] at hsub
  rw [hsub]
  have hqf : evalPoly qfull x = powF x d + evalPoly qs x := by
    have h1 := hqs_ev x (by rw [hq]; omega)
    rw [hq, Nat.add_sub_cancel] at h1
    change evalPoly (ruffiniStep r p).1 x = _ at h1
    rw [hst] at h1; exact h1
  rw [hqf]

theorem monic_eq_prodFin_of_roots (m : Nat) :
    ∀ (q : Poly F), q.length = m →
      ∀ (r : Fin m → F),
        (∀ i j : Fin m, i.val < j.val → r i < r j) →
        (∀ i : Fin m, powF (r i) m + evalPoly q (r i) = 0) →
        ∀ x : F, powF x m + evalPoly q x = prodFin m (fun i => x - r i) := by
  induction m with
  | zero =>
    intro q hq r _ _ x
    cases q with
    | nil => simp only [prodFin, evalPoly, powF_zero, add_zero']
    | cons _ _ => simp at hq
  | succ m ih =>
    intro q hq r hr_inc hr_zero x
    let rlast : F := r (Fin.last m)
    rcases ruffiniStep_monic rlast q m hq with ⟨q', hq'_len, hq'_ev⟩
    have hsub := hq'_ev x
    rw [hr_zero (Fin.last m), OrdField.sub_eq_add_neg, neg_zero', add_zero'] at hsub
    rw [hsub]
    have hr'_zero : ∀ i : Fin m, powF (r i.castSucc) m + evalPoly q' (r i.castSucc) = 0 := by
      intro i
      have hi := hq'_ev (r i.castSucc)
      rw [hr_zero i.castSucc, hr_zero (Fin.last m), sub_self'] at hi
      have hne : r i.castSucc - rlast ≠ 0 := by
        have hlt : r i.castSucc < rlast := hr_inc i.castSucc (Fin.last m) i.isLt
        exact ne_of_lt' (by
          have hp := sub_pos_of_lt' hlt
          have hn := neg_neg_of_pos' hp
          rw [OrdField.sub_eq_add_neg, neg_add', neg_neg', OrdField.add_comm, ← OrdField.sub_eq_add_neg] at hn
          exact hn)
      rcases mul_eq_zero' hi.symm with h | h
      · exact absurd h hne
      · exact h
    have hih := ih q' hq'_len (fun i => r i.castSucc) (fun i j hij => hr_inc i.castSucc j.castSucc hij) hr'_zero x
    rw [hih]
    change (x - r (Fin.last m)) * prodFin m (fun i => x - r i.castSucc) =
      prodFin m (fun i => x - r i.castSucc) * (x - r (Fin.last m))
    exact OrdField.mul_comm _ _

theorem prodFin_sign_at_gap {m : Nat} (r : Fin m → F)
    (hr_inc : ∀ i j : Fin m, i.val < j.val → r i < r j)
    (k : Nat) (hk : k ≤ m) (z : F)
    (hleft : ∀ j : Fin m, j.val < k → r j < z)
    (hright : ∀ j : Fin m, k ≤ j.val → z < r j) :
    ((m - k) % 2 = 0 → 0 < prodFin m (fun j => z - r j)) ∧
    ((m - k) % 2 = 1 → prodFin m (fun j => z - r j) < 0) := by
  induction m generalizing k with
  | zero =>
    unfold prodFin
    have hk0 : k = 0 := by omega
    subst hk0
    exact ⟨fun _ => OrdField.zero_lt_one, fun h => by omega⟩
  | succ m ih =>
    unfold prodFin
    by_cases hkm : k = m + 1
    · subst hkm
      have hih := ih (fun i => r i.castSucc) (fun i j hij => hr_inc i.castSucc j.castSucc hij) m (Nat.le_refl m)
        (fun j _ => hleft j.castSucc (by dsimp only [Fin.castSucc]; omega))
        (fun j hj => by omega)
      have hpos1 : 0 < prodFin m (fun j => z - r j.castSucc) := hih.1 (by simp)
      have hpos2 : 0 < z - r (Fin.last m) := sub_pos_of_lt' (hleft (Fin.last m) (by simp))
      exact ⟨fun _ => OrdField.mul_pos hpos1 hpos2, fun h => by omega⟩
    · have hkle : k ≤ m := by omega
      have hih := ih (fun i => r i.castSucc) (fun i j hij => hr_inc i.castSucc j.castSucc hij) k hkle
        (fun j hj => hleft j.castSucc hj)
        (fun j hj => hright j.castSucc hj)
      have hneg_last : z - r (Fin.last m) < 0 := by
        have hlt : z < r (Fin.last m) := hright (Fin.last m) (by simp; omega)
        have hp := sub_pos_of_lt' hlt
        have hn := neg_neg_of_pos' hp
        rw [OrdField.sub_eq_add_neg, neg_add', neg_neg', OrdField.add_comm, ← OrdField.sub_eq_add_neg] at hn
        exact hn
      constructor
      · intro hev
        have hodd : (m - k) % 2 = 1 := by omega
        exact mul_pos_of_neg_of_neg' (hih.2 hodd) hneg_last
      · intro hodd
        have hev : (m - k) % 2 = 0 := by omega
        exact mul_neg_of_pos_of_neg' (hih.1 hev) hneg_last

end HermiteAlgebra

section HermiteIVT

variable {F : Type} [IVTOrdField F]

/-- **Sturm Interlacing of Probabilist Hermite Roots**:
    For every `n : Nat`, `He (n + 1)` has `n + 1` strictly ordered roots `r` and `He n` has `n`
    strictly ordered roots `s` that strictly interlace: `r k < s k < r (k + 1)`. -/
theorem hermite_interlacing_roots (n : Nat) :
    ∃ (r : Fin (n + 1) → F) (s : Fin n → F),
      (∀ i j : Fin (n + 1), i.val < j.val → r i < r j) ∧
      (∀ i : Fin (n + 1), evalPoly (He (n + 1)) (r i) = 0) ∧
      (∀ i j : Fin n, i.val < j.val → s i < s j) ∧
      (∀ i : Fin n, evalPoly (He n) (s i) = 0) ∧
      (∀ k : Fin n, r ⟨k.val, by omega⟩ < s k ∧ s k < r ⟨k.val + 1, by omega⟩) ∧
      (∀ k : Fin (n + 1),
        ((n - k.val) % 2 = 0 → 0 < evalPoly (He n) (r k)) ∧
        ((n - k.val) % 2 = 1 → evalPoly (He n) (r k) < 0)) := by
  induction n with
  | zero =>
    refine ⟨fun _ => 0, fun i => Fin.elim0 i, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j hij; omega
    · intro _; exact eval_He_one 0
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
    · intro k
      have hk : k.val = 0 := by omega
      simp only [hk, Nat.sub_zero, Nat.zero_mod, eval_He_zero]
      exact ⟨fun _ => OrdField.zero_lt_one, fun h => by omega⟩
  | succ n ih =>
    rcases ih with ⟨r, s, hr_inc, hr_zero, _hs_inc, _hs_zero, _hinter, hsign⟩
    have hprod_neg : ∀ k : Fin (n + 1), evalPoly (He (n + 2)) (r k) * evalPoly (He n) (r k) < 0 := by
      intro k
      have ht := hermite_turan_pos n (r k)
      rw [hr_zero k, mul_zero', OrdField.sub_eq_add_neg, OrdField.zero_add] at ht
      have h2 := neg_neg_of_pos' ht; rw [neg_neg'] at h2; exact h2
    have hsign2 : ∀ k : Fin (n + 1),
        ((n + 1 - k.val) % 2 = 0 → 0 < evalPoly (He (n + 2)) (r k)) ∧
        ((n + 1 - k.val) % 2 = 1 → evalPoly (He (n + 2)) (r k) < 0) := by
      intro k
      have hpn := hprod_neg k
      constructor
      · intro hev
        have hodd : (n - k.val) % 2 = 1 := by omega
        have hneg := (hsign k).2 hodd
        rcases OrdField.lt_total (evalPoly (He (n + 2)) (r k)) 0 with h | h | h
        · exact absurd (mul_pos_of_neg_of_neg' h hneg) (lt_asymm' hpn)
        · rw [h, zero_mul'] at hpn; exact absurd hpn (OrdField.lt_irrefl 0)
        · exact h
      · intro hodd
        have hev : (n - k.val) % 2 = 0 := by omega
        have hpos := (hsign k).1 hev
        rcases OrdField.lt_total (evalPoly (He (n + 2)) (r k)) 0 with h | h | h
        · exact h
        · rw [h, zero_mul'] at hpn; exact absurd hpn (OrdField.lt_irrefl 0)
        · exact absurd (OrdField.mul_pos h hpos) (lt_asymm' hpn)
    rcases He_monic_decomp (F := F) (n + 2) with ⟨q, hq_len, hq_ev⟩
    let bd : F := absMax (absF (r ⟨0, Nat.zero_lt_succ n⟩)) (absF (r ⟨n, Nat.lt_succ_self n⟩))
    rcases monic_asymptotic_pos q (n + 2) hq_len bd with ⟨M, hM_gt, _hM_pos, hM_pos_ev, hNM_even, hNM_odd⟩
    have h_negM_lt : -M < r ⟨0, Nat.zero_lt_succ n⟩ := by
      have h1 : absF (r ⟨0, Nat.zero_lt_succ n⟩) < M := lt_of_le_of_lt' (le_absMax_left _ _) hM_gt
      exact lt_of_lt_of_le' (neg_lt_neg' h1) (neg_absF_le _)
    have h_rn_lt_M : r ⟨n, Nat.lt_succ_self n⟩ < M := by
      have h1 : absF (r ⟨n, Nat.lt_succ_self n⟩) < M := lt_of_le_of_lt' (le_absMax_right _ _) hM_gt
      exact lt_of_le_of_lt' (le_absF _) h1
    let e : Fin (n + 3) → F := fun i =>
      if h0 : i.val = 0 then -M
      else if hlast : i.val = n + 2 then M
      else r ⟨i.val - 1, by omega⟩
    have he_lt : ∀ k : Fin (n + 2), e ⟨k.val, by omega⟩ < e ⟨k.val + 1, by omega⟩ := by
      intro ⟨k, hk⟩; unfold e; dsimp only
      by_cases hk0 : k = 0
      · subst hk0; simp only [dite_true, show (1 : Nat) ≠ 0 by omega, show (1 : Nat) ≠ n + 2 by omega, dite_false]; exact h_negM_lt
      · by_cases hkl : k + 1 = n + 2
        · have hkeq : k - 1 = n := by omega
          simp only [hk0, show k ≠ n + 2 by omega, hkl, dite_false, dite_true, show n + 2 ≠ 0 by omega]
          exact (show r ⟨k - 1, by omega⟩ = r ⟨n, Nat.lt_succ_self n⟩ by congr 1; exact Fin.ext hkeq) ▸ h_rn_lt_M
        · simp only [hk0, show k ≠ n + 2 by omega, show k + 1 ≠ 0 by omega, hkl, dite_false]
          exact hr_inc ⟨k - 1, by omega⟩ ⟨k, by omega⟩ (by dsimp only; omega)
    have he_opp : ∀ k : Fin (n + 2),
        evalPoly (He (n + 2)) (e ⟨k.val, by omega⟩) * evalPoly (He (n + 2)) (e ⟨k.val + 1, by omega⟩) < 0 := by
      intro ⟨k, hk⟩; unfold e; dsimp only
      by_cases hk0 : k = 0
      · subst hk0
        simp only [dite_true, show (1 : Nat) ≠ 0 by omega, show (1 : Nat) ≠ n + 2 by omega, dite_false]
        rw [hq_ev (-M)]
        by_cases hev : (n + 2) % 2 = 0
        · have hodd : (n + 1 - 0) % 2 = 1 := by omega
          exact mul_neg_of_pos_of_neg' (hNM_even hev) ((hsign2 ⟨0, Nat.zero_lt_succ n⟩).2 hodd)
        · have hodd : (n + 2) % 2 = 1 := by omega
          have hev2 : (n + 1 - 0) % 2 = 0 := by omega
          exact mul_neg_of_neg_of_pos' (hNM_odd hodd) ((hsign2 ⟨0, Nat.zero_lt_succ n⟩).1 hev2)
      · by_cases hkl : k + 1 = n + 2
        · simp only [hk0, show k ≠ n + 2 by omega, hkl, dite_false, dite_true, show n + 2 ≠ 0 by omega]
          rw [hq_ev M]
          have hodd : (n + 1 - (k - 1)) % 2 = 1 := by omega
          exact mul_neg_of_neg_of_pos' ((hsign2 ⟨k - 1, by omega⟩).2 hodd) hM_pos_ev
        · simp only [hk0, show k ≠ n + 2 by omega, show k + 1 ≠ 0 by omega, hkl, dite_false]
          by_cases hev : (n + 1 - (k - 1)) % 2 = 0
          · have hodd : (n + 1 - k) % 2 = 1 := by omega
            exact mul_neg_of_pos_of_neg' ((hsign2 ⟨k - 1, by omega⟩).1 hev) ((hsign2 ⟨k, by omega⟩).2 hodd)
          · have hodd : (n + 1 - (k - 1)) % 2 = 1 := by omega
            have hev2 : (n + 1 - k) % 2 = 0 := by omega
            exact mul_neg_of_neg_of_pos' ((hsign2 ⟨k - 1, by omega⟩).2 hodd) ((hsign2 ⟨k, by omega⟩).1 hev2)
    have hex : ∀ k : Fin (n + 2),
        ∃ z : F, e ⟨k.val, by omega⟩ < z ∧ z < e ⟨k.val + 1, by omega⟩ ∧ evalPoly (He (n + 2)) z = 0 :=
      fun k => IVTOrdField.poly_ivt (He (n + 2)) _ _ (he_lt k) (he_opp k)
    let r2 : Fin (n + 2) → F := fun k => Classical.choose (hex k)
    have hr2_spec : ∀ k : Fin (n + 2),
        e ⟨k.val, by omega⟩ < r2 k ∧ r2 k < e ⟨k.val + 1, by omega⟩ ∧ evalPoly (He (n + 2)) (r2 k) = 0 :=
      fun k => Classical.choose_spec (hex k)
    have he_mono : ∀ (i j : Nat) (hi : i < n + 3) (hj : j < n + 3), i ≤ j → e ⟨i, hi⟩ ≤ e ⟨j, hj⟩ := by
      intro i j hi hj hij
      have hd : ∃ d, j = i + d := ⟨j - i, by omega⟩
      rcases hd with ⟨d, rfl⟩
      induction d with
      | zero => exact le_refl' _
      | succ d ihd => exact le_trans' (ihd (by omega) (by omega)) (le_of_lt' (he_lt ⟨i + d, by omega⟩))
    have he_r : ∀ k : Fin (n + 1), e ⟨k.val + 1, by omega⟩ = r k := by
      intro ⟨k, hk⟩; unfold e; dsimp only; simp only [show k + 1 ≠ 0 by omega, show k + 1 ≠ n + 2 by omega, dite_false, Nat.add_sub_cancel]
    rcases He_monic_decomp (F := F) (n + 1) with ⟨q1, hq1_len, hq1_ev⟩
    have hfac1 : ∀ x : F, evalPoly (He (n + 1)) x = prodFin (n + 1) (fun j => x - r j) := by
      intro x; rw [hq1_ev x]
      exact monic_eq_prodFin_of_roots (n + 1) q1 hq1_len r hr_inc
        (fun i => by rw [← hq1_ev (r i)]; exact hr_zero i) x
    refine ⟨r2, r, ?_, fun k => (hr2_spec k).2.2, hr_inc, hr_zero, ?_, ?_⟩
    · intro i j hij
      exact OrdField.lt_trans (lt_of_lt_of_le' (hr2_spec i).2.1 (he_mono (i.val + 1) j.val (by omega) (by omega) (by omega))) (hr2_spec j).1
    · intro k
      constructor
      · have h1 := (hr2_spec ⟨k.val, by omega⟩).2.1
        rw [he_r k] at h1; exact h1
      · have h2 := (hr2_spec ⟨k.val + 1, by omega⟩).1
        rw [he_r k] at h2; exact h2
    · intro k
      rw [hfac1 (r2 k)]
      apply prodFin_sign_at_gap r hr_inc k.val (by omega) (r2 k)
      · intro j hj
        have h1 : e ⟨j.val + 1, by omega⟩ ≤ e ⟨k.val, by omega⟩ :=
          he_mono (j.val + 1) k.val (by omega) (by omega) (by omega)
        rw [he_r j] at h1
        exact lt_of_le_of_lt' h1 (hr2_spec k).1
      · intro j hj
        have h1 : e ⟨k.val + 1, by omega⟩ ≤ e ⟨j.val + 1, by omega⟩ :=
          he_mono (k.val + 1) (j.val + 1) (by omega) (by omega) (by omega)
        rw [he_r j] at h1
        exact lt_of_lt_of_le' (hr2_spec k).2.1 h1

/-- **Theorem 2 (Universal Equilibrium Strict Hyperbolicity for All Odd `M = 2n - 1 ≥ 3`)**:
    For EVERY `n ≥ 2` and every `IVTOrdField F`, the Morin–McDonald / `C_{η,n}` equilibrium
    characteristic polynomial `P_MM_eq n` has `2 * n` strictly ordered, pairwise distinct real roots! -/
theorem theorem2_equilibrium_strict_hyperbolicity (n : Nat) (hn : 2 ≤ n) :
    HasStrictRealRoots (P_MM_eq (F := F) n) (2 * n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rcases hermite_interlacing_roots (F := F) m with ⟨r, s, hr_inc, hr_zero, _hs_inc, hs_zero, hinter, _⟩
  let x : Fin (2 * (m + 1) - 1) → F := fun i =>
    if hev : i.val % 2 = 0 then r ⟨i.val / 2, by omega⟩
    else s ⟨i.val / 2, by omega⟩
  have hx_inc : ∀ i j : Fin (2 * (m + 1) - 1), i.val < j.val → x i < x j := by
    have hadj : ∀ (k : Nat) (hk : k + 1 < 2 * (m + 1) - 1),
        x ⟨k, by omega⟩ < x ⟨k + 1, hk⟩ := by
      intro k hk; unfold x; dsimp only
      by_cases hev : k % 2 = 0
      · have hodd : (k + 1) % 2 ≠ 0 := by omega
        simp only [hev, hodd, dite_true, dite_false]
        have hdiv : (k + 1) / 2 = k / 2 := by omega
        have h1 := (hinter ⟨k / 2, by omega⟩).1
        exact (show s ⟨(k + 1) / 2, by omega⟩ = s ⟨k / 2, by omega⟩ by congr 1; exact Fin.ext hdiv) ▸ h1
      · have hev2 : (k + 1) % 2 = 0 := by omega
        simp only [hev, hev2, dite_false, dite_true]
        have hdiv : (k + 1) / 2 = k / 2 + 1 := by omega
        have h2 := (hinter ⟨k / 2, by omega⟩).2
        exact (show r ⟨(k + 1) / 2, by omega⟩ = r ⟨k / 2 + 1, by omega⟩ by congr 1; exact Fin.ext hdiv) ▸ h2
    intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    dsimp only at hij
    have hd : ∃ d, j = i + d + 1 := ⟨j - i - 1, by omega⟩
    rcases hd with ⟨d, rfl⟩
    induction d with
    | zero => exact hadj i hj
    | succ d ihd =>
      exact OrdField.lt_trans (ihd (by omega) (by omega)) (hadj (i + d + 1) hj)
  rcases P_MM_eq_monic_decomp (F := F) hn with ⟨q, hq_len, hq_ev⟩
  let bd : F := absMax (absF (x ⟨0, by omega⟩)) (absF (x ⟨2 * (m + 1) - 2, by omega⟩))
  rcases monic_asymptotic_pos q (2 * (m + 1)) hq_len bd with ⟨M, hM_gt, _hM_pos, hM_pos_ev, hNM_even, _⟩
  have h_negM_lt : -M < x ⟨0, by omega⟩ := by
    have h1 : absF (x ⟨0, by omega⟩) < M := lt_of_le_of_lt' (le_absMax_left _ _) hM_gt
    exact lt_of_lt_of_le' (neg_lt_neg' h1) (neg_absF_le _)
  have h_xlast_lt : x ⟨2 * (m + 1) - 2, by omega⟩ < M := by
    have h1 : absF (x ⟨2 * (m + 1) - 2, by omega⟩) < M := lt_of_le_of_lt' (le_absMax_right _ _) hM_gt
    exact lt_of_le_of_lt' (le_absF _) h1
  apply roots_from_alternating_signs (P_MM_eq (m + 1)) (m + 1) (by omega) (-M) M x
    h_negM_lt h_xlast_lt hx_inc
  · rw [hq_ev (-M)]; exact hNM_even (by omega)
  · rw [hq_ev M]; exact hM_pos_ev
  · intro i
    constructor
    · intro hev
      unfold x; simp only [hev, dite_true]
      exact P_MM_eq_neg_at_root hn (hr_zero ⟨i.val / 2, by omega⟩)
    · intro hodd
      unfold x; simp only [show i.val % 2 ≠ 0 by omega, dite_false]
      exact P_MM_eq_pos_at_prev_root hn (by simp only [Nat.add_sub_cancel]; exact hs_zero ⟨i.val / 2, by omega⟩)

end HermiteIVT

end OddMoments
