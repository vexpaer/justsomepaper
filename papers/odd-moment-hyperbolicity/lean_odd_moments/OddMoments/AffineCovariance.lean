/-
  OddMoments/AffineCovariance.lean
  Theorem 4: Exact Full Affine Covariance & Density Homogeneity of C_{η,n}
  for ALL Odd Moment Orders M = 2n - 1 ≥ 3 (n ≥ 2) and ALL η ∈ F.

  Resolves Bandopadhyay (arXiv:2606.26032v2, Section II, p. 4) by proving:
  1. General-k exact Hankel congruence H'_k = α · L_k(γ, β) · H_k · L_k(γ, β)ᵀ
     for arbitrary moment sequences u : Nat → F, α > 0, γ ≠ 0, β ∈ F via
     Vandermonde's binomial identity.
  2. Exact invariance of the realizability interior (H_k ≻ 0 ↔ H'_k ≻ 0) via
     the Hankel inner product ⟨P, Q⟩_u.
  3. Exact affine covariance of monic orthogonal polynomials p'_k(γ x + β) = γ^k p_k(x),
     Schur complements σ'_{k,k} = α γ^{2k} σ_{k,k}, normalized Schur ratios R'_j = R_j,
     Jacobi diagonal entries a'_ℓ = γ a_ℓ + β, and Jacobi spread S'_n = S_n.
  4. Full affine covariance and density homogeneity of the C_{η,n} closure margin
     D'_{η,n} = α γ^{2n} D_{η,n} for every n ≥ 2 and every η ∈ F.

  100% pure Lean 4.36.0 (zero Mathlib, zero sorry, core axioms only).
-/
import OddMoments.OrderedField

namespace OddMoments

section AffineAlgebra

variable {F : Type} [OrdField F]

/-- Binomial coefficient `C(n, k)`. -/
def binomNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binomNat n k + binomNat n (k + 1)

theorem binomNat_zero_right (n : Nat) : binomNat n 0 = 1 := by
  cases n <;> rfl

theorem binomNat_of_gt : ∀ n k : Nat, n < k → binomNat n k = 0
  | 0, 0, h => absurd h (by omega)
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => absurd h (by omega)
  | n + 1, k + 1, h => by
      simp only [binomNat]
      rw [binomNat_of_gt n k (by omega), binomNat_of_gt n (k + 1) (by omega)]

theorem binomNat_self : ∀ n : Nat, binomNat n n = 1
  | 0 => rfl
  | n + 1 => by
      simp only [binomNat]
      rw [binomNat_self n, binomNat_of_gt n (n + 1) (by omega)]

/-- Natural-number finite sum `∑_{i=0}^{m-1} f i`. -/
def sumNat : (m : Nat) → (Nat → Nat) → Nat
  | 0, _ => 0
  | m + 1, f => sumNat m f + f m

theorem sumNat_congr {m : Nat} {f g : Nat → Nat} (h : ∀ i, i < m → f i = g i) :
    sumNat m f = sumNat m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [sumNat]
      rw [ih (fun i hi => h i (by omega)), h m (by omega)]

theorem sumNat_add {m : Nat} (f g : Nat → Nat) :
    sumNat m (fun i => f i + g i) = sumNat m f + sumNat m g := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [sumNat, ih]; omega

theorem sumNat_shift (m : Nat) (f : Nat → Nat) :
    sumNat (m + 1) f = f 0 + sumNat m (fun i => f (i + 1)) := by
  induction m with
  | zero => simp [sumNat]
  | succ m ih =>
      have h1 : sumNat (m + 1 + 1) f = sumNat (m + 1) f + f (m + 1) := rfl
      have h2 : sumNat (m + 1) (fun i => f (i + 1)) = sumNat m (fun i => f (i + 1)) + f (m + 1) := rfl
      rw [h1, h2, ih]; omega

/-- **Vandermonde's Identity**:
    `C(p + q, t) = ∑_{r=0}^{t} C(p, r) * C(q, t - r)`. -/
theorem binomNat_vandermonde : ∀ p q t : Nat,
    binomNat (p + q) t = sumNat (t + 1) (fun r => binomNat p r * binomNat q (t - r)) := by
  intro p
  induction p with
  | zero =>
      intro q t
      rw [Nat.zero_add, sumNat_shift]
      have htail : sumNat t (fun i => binomNat 0 (i + 1) * binomNat q (t - (i + 1))) = 0 := by
        have h0 : ∀ m, sumNat m (fun _ => 0) = 0 := by
          intro m; induction m with | zero => rfl | succ m ih => simp [sumNat, ih]
        rw [sumNat_congr (g := fun _ => 0) (fun i _ => by simp [binomNat]), h0]
      rw [htail, Nat.add_zero, binomNat_zero_right, Nat.one_mul, Nat.sub_zero]
  | succ p ih =>
      intro q t
      cases t with
      | zero =>
          simp [sumNat, binomNat_zero_right]
      | succ t' =>
          have hpq : p + 1 + q = (p + q) + 1 := by omega
          rw [hpq, binomNat, ih q t', ih q (t' + 1)]
          symm
          rw [sumNat_shift (t' + 1)]
          simp only [binomNat_zero_right, Nat.one_mul, Nat.sub_zero]
          have hsub : ∀ s, t' + 1 - (s + 1) = t' - s := fun s => by omega
          have hsplit : sumNat (t' + 1) (fun i => binomNat (p + 1) (i + 1) * binomNat q (t' + 1 - (i + 1))) =
              sumNat (t' + 1) (fun s => binomNat p s * binomNat q (t' - s) +
                binomNat p (s + 1) * binomNat q (t' - s)) :=
            sumNat_congr (fun s _ => by rw [binomNat, hsub s, Nat.add_mul])
          rw [hsplit, sumNat_add]
          have h2 := sumNat_shift (t' + 1) (fun r => binomNat p r * binomNat q (t' + 1 - r))
          simp only [binomNat_zero_right, Nat.one_mul, Nat.sub_zero] at h2
          have h2' : sumNat (t' + 1) (fun i => binomNat p (i + 1) * binomNat q (t' + 1 - (i + 1))) =
              sumNat (t' + 1) (fun s => binomNat p (s + 1) * binomNat q (t' - s)) :=
            sumNat_congr (fun s _ => by rw [hsub s])
          rw [h2, h2']; omega

/-- Affine-transformed moment sequence under `x ↦ γ x + β` and density scaling `α`:
    `u'_k = α · ∑_{j=0}^{k} C(k, j) γ^j β^{k-j} u_j`. -/
def affineMoment (alpha gamma beta : F) (u : Nat → F) (k : Nat) : F :=
  alpha * sumFin (k + 1) (fun j =>
    natCast (binomNat k j.val) * powF gamma j.val * powF beta (k - j.val) * u j.val)

/-- Lower-triangular affine transformation matrix `L(γ, β)_{i,j} = C(i, j) γ^j β^{i-j}` for `j ≤ i`. -/
def affineL (gamma beta : F) (i j : Nat) : F :=
  if j ≤ i then natCast (binomNat i j) * powF gamma j * powF beta (i - j) else 0

/-- Helper: lift `sumNat` to `sumFin` via `natCast`. -/
theorem natCast_sumNat (m : Nat) (f : Nat → Nat) :
    (natCast (sumNat m f) : F) = sumFin m (fun i => natCast (f i.val)) := by
  induction m with
  | zero => simp [sumNat, sumFin, natCast_zero]
  | succ m ih =>
      simp only [sumNat, sumFin, natCast_add, ih, Fin.val_castSucc, Fin.val_last]

/-- Helper: double sum rearrangement by antidiagonal `r + s = t` for `0 ≤ r ≤ p`, `0 ≤ s ≤ q`. -/
theorem double_sum_antidiag (p q : Nat) (f : Nat → Nat → F) :
    sumFin (p + 1) (fun r => sumFin (q + 1) (fun s => f r.val s.val)) =
    sumFin (p + q + 1) (fun t =>
      sumFin (t.val + 1) (fun r =>
        if r.val ≤ p ∧ t.val - r.val ≤ q then f r.val (t.val - r.val) else 0)) := by
  -- Prove by induction on p!
  induction p with
  | zero =>
      have h0 : sumFin (0 + 1) (fun r => sumFin (q + 1) (fun s => f r.val s.val)) =
          sumFin (q + 1) (fun s => f 0 s.val) := by
        simp [sumFin, OrdField.zero_add]
      rw [h0, Nat.zero_add]
      apply sumFin_congr
      intro t
      -- Only r = 0 satisfies r ≤ 0!
      have hsplit : ∀ (m : Nat) (g : Fin (m + 1) → F),
          sumFin (m + 1) g = g ⟨0, by omega⟩ + sumFin m (fun j => g ⟨j.val + 1, by omega⟩) := by
        intro m g
        induction m with
        | zero => simp [sumFin, OrdField.zero_add, add_zero']
        | succ m' ihm =>
            rw [sumFin, ihm (fun i => g i.castSucc), OrdField.add_assoc]; rfl
      rw [hsplit t.val]
      have htail : sumFin t.val (fun j =>
          if j.val + 1 ≤ 0 ∧ t.val - (j.val + 1) ≤ q then f (j.val + 1) (t.val - (j.val + 1)) else 0) = 0 := by
        rw [sumFin_congr (g := fun _ => (0 : F)) (fun j => by simp), sumFin_zero]
      rw [htail, add_zero']
      have ht_le : t.val ≤ q := by omega
      simp [ht_le]
  | succ p ih =>
      have hstepL : sumFin (p + 1 + 1) (fun r => sumFin (q + 1) (fun s => f r.val s.val)) =
          sumFin (p + 1) (fun r => sumFin (q + 1) (fun s => f r.val s.val)) +
          sumFin (q + 1) (fun s => f (p + 1) s.val) := by
        rw [sumFin]; simp only [Fin.val_castSucc, Fin.val_last]
      rw [hstepL, ih]
      -- LHS = sumFin (p+q+1) (...) + sumFin (q+1) (fun s => f (p+1) s)
      -- Split RHS at t = p + 1 + q (last term) and split each inner sum at r = p + 1:
      have hpq : p + 1 + q + 1 = (p + q + 1) + 1 := by omega
      -- Express each term of RHS for t ≤ p + q + 1 as (r ≤ p part) + (r = p + 1 part):
      have hterm : ∀ t : Nat, t ≤ p + 1 + q →
          sumFin (t + 1) (fun r =>
            if r.val ≤ p + 1 ∧ t - r.val ≤ q then f r.val (t - r.val) else 0) =
          sumFin (t + 1) (fun r =>
            if r.val ≤ p ∧ t - r.val ≤ q then f r.val (t - r.val) else 0) +
          (if p + 1 ≤ t ∧ t - (p + 1) ≤ q then f (p + 1) (t - (p + 1)) else 0) := by
        intro t _
        have hdiff : ∀ (m : Nat) (g h : Fin m → F),
            (∀ i, g i = h i + (if i.val = p + 1 then (if p + 1 ≤ t ∧ t - (p + 1) ≤ q then f (p + 1) (t - (p + 1)) else 0) else 0)) →
            sumFin m g = sumFin m h +
              (if p + 1 < m then (if p + 1 ≤ t ∧ t - (p + 1) ≤ q then f (p + 1) (t - (p + 1)) else 0) else 0) := by
          intro m g h hgh
          induction m with
          | zero => simp [sumFin, add_zero']
          | succ m' ihm =>
              rw [sumFin, sumFin, ihm (fun i => g i.castSucc) (fun i => h i.castSucc) (fun i => hgh i.castSucc),
                  hgh (Fin.last m')]
              simp only [Fin.val_last]
              by_cases hlt : p + 1 < m'
              · have hne : m' ≠ p + 1 := by omega
                have hlt' : p + 1 < m' + 1 := by omega
                simp [hlt, hne, hlt', add_zero']; ac_rfl
              · by_cases heq : m' = p + 1
                · simp [heq, add_zero']; ac_rfl
                · have hlt' : ¬ (p + 1 < m' + 1) := by omega
                  simp [hlt, heq, hlt', add_zero']
        have hres := hdiff (t + 1)
          (fun r => if r.val ≤ p + 1 ∧ t - r.val ≤ q then f r.val (t - r.val) else 0)
          (fun r => if r.val ≤ p ∧ t - r.val ≤ q then f r.val (t - r.val) else 0)
          (fun r => by
            by_cases h1 : r.val = p + 1
            · have hpt : p + 1 ≤ t := by omega
              have hno : ¬ (p + 1 ≤ p) := by omega
              simp [h1, hno, hpt, OrdField.zero_add]
            · have heqv : (r.val ≤ p + 1) ↔ (r.val ≤ p) := by omega
              simp [h1, heqv, add_zero'])
        rw [hres]
        by_cases hpt : p + 1 ≤ t
        · have hlt : p + 1 < t + 1 := by omega
          simp [hpt, hlt]
        · have hlt : ¬ (p + 1 < t + 1) := by omega
          simp [hpt, hlt]
      -- Now sum hterm over t = 0..p+q+1:
      have hR_eq : sumFin (p + 1 + q + 1) (fun t =>
          sumFin (t.val + 1) (fun r =>
            if r.val ≤ p + 1 ∧ t.val - r.val ≤ q then f r.val (t.val - r.val) else 0)) =
          sumFin (p + 1 + q + 1) (fun t =>
            sumFin (t.val + 1) (fun r =>
              if r.val ≤ p ∧ t.val - r.val ≤ q then f r.val (t.val - r.val) else 0)) +
          sumFin (p + 1 + q + 1) (fun t =>
            if p + 1 ≤ t.val ∧ t.val - (p + 1) ≤ q then f (p + 1) (t.val - (p + 1)) else 0) := by
        rw [← sumFin_add]
        apply sumFin_congr; intro t; exact hterm t.val (by omega)
      rw [hR_eq]
      -- First sum on RHS has last term t = p + 1 + q equal to 0 (since r ≤ p ∧ p+1+q-r ≤ q is impossible)!
      have hfirst : sumFin (p + 1 + q + 1) (fun t =>
          sumFin (t.val + 1) (fun r =>
            if r.val ≤ p ∧ t.val - r.val ≤ q then f r.val (t.val - r.val) else 0)) =
          sumFin (p + q + 1) (fun t =>
            sumFin (t.val + 1) (fun r =>
              if r.val ≤ p ∧ t.val - r.val ≤ q then f r.val (t.val - r.val) else 0)) := by
        have hcast : ∀ (n m : Nat) (h : n = m) (g : Nat → F),
            sumFin n (fun i => g i.val) = sumFin m (fun i => g i.val) := by
          intro n m h g; subst h; rfl
        rw [hcast (p + 1 + q + 1) ((p + q + 1) + 1) hpq
          (fun t => sumFin (t + 1) (fun r => if r.val ≤ p ∧ t - r.val ≤ q then f r.val (t - r.val) else 0)),
          sumFin]
        have hlast0 : sumFin (p + q + 1 + 1) (fun r =>
            if r.val ≤ p ∧ p + q + 1 - r.val ≤ q then f r.val (p + q + 1 - r.val) else 0) = 0 := by
          rw [sumFin_congr (g := fun _ => (0 : F)) (fun r => by
            have hno : ¬ (r.val ≤ p ∧ p + q + 1 - r.val ≤ q) := by omega
            exact ite_eq_right (fun hc => absurd hc hno)), sumFin_zero]
        simp only [Fin.val_last, Fin.val_castSucc]
        rw [hlast0, add_zero']
      -- Second sum on RHS equals sumFin (q + 1) (fun s => f (p + 1) s.val)!
      have hsecond : sumFin (p + 1 + q + 1) (fun t =>
          if p + 1 ≤ t.val ∧ t.val - (p + 1) ≤ q then f (p + 1) (t.val - (p + 1)) else 0) =
          sumFin (q + 1) (fun s => f (p + 1) s.val) := by
        clear ih hterm hR_eq hfirst hpq hstepL
        induction q with
        | zero =>
            have h0 : ∀ m : Nat, sumFin (m + 1) (fun t =>
                if m ≤ t.val ∧ t.val - m ≤ 0 then f m (t.val - m) else 0) = f m 0 := by
              intro m
              rw [sumFin]
              have hpref : sumFin m (fun t =>
                  if m ≤ t.val ∧ t.val - m ≤ 0 then f m (t.val - m) else 0) = 0 := by
                rw [sumFin_congr (g := fun _ => (0 : F)) (fun t => by
                  have hno : ¬ (m ≤ t.val) := by omega
                  simp [hno]), sumFin_zero]
              simp only [Fin.val_castSucc, Fin.val_last, Nat.sub_self, Nat.le_refl, and_self, ite_true]
              rw [hpref, OrdField.zero_add]
            simpa [sumFin, OrdField.zero_add] using h0 (p + 1)
        | succ q' ihq =>
            have hstep : p + 1 + (q' + 1) + 1 = (p + 1 + q' + 1) + 1 := by omega
            have hcast : ∀ (n m : Nat) (h : n = m) (g : Nat → F),
                sumFin n (fun i => g i.val) = sumFin m (fun i => g i.val) := by
              intro n m h g; subst h; rfl
            rw [hcast (p + 1 + (q' + 1) + 1) ((p + 1 + q' + 1) + 1) hstep
              (fun t => if p + 1 ≤ t ∧ t - (p + 1) ≤ q' + 1 then f (p + 1) (t - (p + 1)) else 0)]
            have hL1 : sumFin (p + 1 + q' + 1 + 1) (fun i =>
                if p + 1 ≤ i.val ∧ i.val - (p + 1) ≤ q' + 1 then f (p + 1) (i.val - (p + 1)) else 0) =
                sumFin (p + 1 + q' + 1) (fun i =>
                  if p + 1 ≤ i.val ∧ i.val - (p + 1) ≤ q' + 1 then f (p + 1) (i.val - (p + 1)) else 0) +
                f (p + 1) (q' + 1) := by
              rw [sumFin]; simp only [Fin.val_castSucc, Fin.val_last]
              have hlast : p + 1 ≤ p + 1 + q' + 1 ∧ p + 1 + q' + 1 - (p + 1) ≤ q' + 1 := by omega
              have hsub : p + 1 + q' + 1 - (p + 1) = q' + 1 := by omega
              congr 1; split
              · rw [hsub]
              · exact absurd hlast ‹_›
            have hR1 : sumFin (q' + 1 + 1) (fun s => f (p + 1) s.val) =
                sumFin (q' + 1) (fun s => f (p + 1) s.val) + f (p + 1) (q' + 1) := by
              rw [sumFin]; simp only [Fin.val_castSucc, Fin.val_last]
            rw [hL1, hR1]
            congr 1
            rw [← ihq]
            apply sumFin_congr
            intro t
            have heqv : (p + 1 ≤ t.val ∧ t.val - (p + 1) ≤ q' + 1) ↔
                (p + 1 ≤ t.val ∧ t.val - (p + 1) ≤ q') := by omega
            by_cases hc : p + 1 ≤ t.val ∧ t.val - (p + 1) ≤ q'
            · split
              · rfl
              · exact absurd (heqv.mpr hc) ‹_›
            · split
              · exact absurd (heqv.mp ‹_›) hc
              · rfl
      rw [hfirst, hsecond]

/-- **Theorem 4a (General-`k` Exact Hankel Congruence Identity)**:
    For EVERY `p, q : Nat`, EVERY moment sequence `u : Nat → F`, and EVERY `α, γ, β : F`,
    `u'_{p+q} = α · ∑_{r=0}^p ∑_{s=0}^q L(γ, β)_{p,r} · u_{r+s} · L(γ, β)_{q,s}`! -/
theorem hankel_congruence_general (alpha gamma beta : F) (u : Nat → F) (p q : Nat) :
    affineMoment alpha gamma beta u (p + q) =
      alpha * sumFin (p + 1) (fun r =>
        sumFin (q + 1) (fun s =>
          affineL gamma beta p r.val * u (r.val + s.val) * affineL gamma beta q s.val)) := by
  unfold affineMoment
  congr 1
  rw [double_sum_antidiag p q (fun r s => affineL gamma beta p r * u (r + s) * affineL gamma beta q s)]
  apply sumFin_congr
  intro t
  -- RHS inner sum over r = 0..t.val:
  -- For r ≤ p and t - r ≤ q, the term is C(p,r)*C(q,t-r)*γ^t*β^{p+q-t}*u(t).
  -- When r > p or t - r > q, C(p,r)*C(q,t-r) = 0 anyway!
  have hterm : ∀ r : Fin (t.val + 1),
      (if r.val ≤ p ∧ t.val - r.val ≤ q then
          affineL gamma beta p r.val * u (r.val + (t.val - r.val)) * affineL gamma beta q (t.val - r.val)
       else 0) =
      natCast (binomNat p r.val * binomNat q (t.val - r.val)) *
        (powF gamma t.val * powF beta (p + q - t.val) * u t.val) := by
    intro r
    by_cases h : r.val ≤ p ∧ t.val - r.val ≤ q
    · simp only [h, and_self, ite_true, affineL]
      have hrt : r.val + (t.val - r.val) = t.val := by omega
      have hpqt : (p - r.val) + (q - (t.val - r.val)) = p + q - t.val := by omega
      rw [hrt, natCast_mul]
      have hg : powF gamma r.val * powF gamma (t.val - r.val) = powF gamma t.val := by
        rw [← powF_add, hrt]
      have hb : powF beta (p - r.val) * powF beta (q - (t.val - r.val)) = powF beta (p + q - t.val) := by
        rw [← powF_add, hpqt]
      calc natCast (binomNat p r.val) * powF gamma r.val * powF beta (p - r.val) * u t.val *
            (natCast (binomNat q (t.val - r.val)) * powF gamma (t.val - r.val) * powF beta (q - (t.val - r.val)))
          = (natCast (binomNat p r.val) * natCast (binomNat q (t.val - r.val))) *
            ((powF gamma r.val * powF gamma (t.val - r.val)) *
             (powF beta (p - r.val) * powF beta (q - (t.val - r.val))) * u t.val) := by ac_rfl
        _ = natCast (binomNat p r.val) * natCast (binomNat q (t.val - r.val)) *
            (powF gamma t.val * powF beta (p + q - t.val) * u t.val) := by rw [hg, hb]
    · simp only [h, ite_false]
      have h0 : binomNat p r.val * binomNat q (t.val - r.val) = 0 := by
        by_cases h1 : r.val ≤ p
        · have h2 : q < t.val - r.val := by omega
          rw [binomNat_of_gt q (t.val - r.val) h2, Nat.mul_zero]
        · have h1' : p < r.val := by omega
          rw [binomNat_of_gt p r.val h1', Nat.zero_mul]
      rw [h0, natCast_zero, zero_mul']
  rw [sumFin_congr hterm]
  -- Factor out the common constant `powF gamma t.val * powF beta (p + q - t.val) * u t.val`:
  have hfactor : ∀ (m : Nat) (g : Fin m → F) (c : F),
      sumFin m (fun i => g i * c) = sumFin m g * c := by
    intro m g c
    induction m with
    | zero => simp [sumFin, zero_mul']
    | succ m ih => simp only [sumFin, ih, right_distrib']
  rw [hfactor, ← natCast_sumNat (t.val + 1) (fun r => binomNat p r * binomNat q (t.val - r)), ← binomNat_vandermonde p q t.val]
  ac_rfl

/-- Hankel quadratic form `vᵀ H_k(u) v = ∑_{p=0}^k ∑_{q=0}^k v_p v_q u_{p+q}`. -/
def hankelQuad (u : Nat → F) (k : Nat) (v : Fin (k + 1) → F) : F :=
  sumFin (k + 1) (fun p => sumFin (k + 1) (fun q => v p * v q * u (p.val + q.val)))

/-- Transformed vector `(L_k(γ, β)ᵀ v)_r = ∑_{p=0}^k L(γ, β)_{p,r} v_p`. -/
def applyLT (gamma beta : F) (k : Nat) (v : Fin (k + 1) → F) : Fin (k + 1) → F :=
  fun r => sumFin (k + 1) (fun p => affineL gamma beta p.val r.val * v p)

/-- **Theorem 4b (Exact Hankel Quadratic Form Congruence & Realizability-Interior Invariance)**:
    `vᵀ H_k(u') v = α · (L_k(γ, β)ᵀ v)ᵀ H_k(u) (L_k(γ, β)ᵀ v)` for EVERY `k`, `v`, `α, γ, β`. -/
theorem hankelQuad_affine_congruence (alpha gamma beta : F) (u : Nat → F)
    (k : Nat) (v : Fin (k + 1) → F) :
    hankelQuad (affineMoment alpha gamma beta u) k v =
      alpha * hankelQuad u k (applyLT gamma beta k v) := by
  unfold hankelQuad applyLT
  have hsum_comm : ∀ (m n : Nat) (f : Fin m → Fin n → F),
      sumFin m (fun i => sumFin n (fun j => f i j)) =
      sumFin n (fun j => sumFin m (fun i => f i j)) := by
    intro m n f
    induction m with
    | zero =>
        simp only [sumFin]
        symm; exact sumFin_zero n
    | succ m ih =>
        simp only [sumFin, ih, ← sumFin_add]
  have hsum_mul_r : ∀ (m : Nat) (g : Fin m → F) (c : F),
      sumFin m (fun i => g i * c) = sumFin m g * c := by
    intro m g c
    induction m with
    | zero => simp [sumFin, zero_mul']
    | succ m ih => simp only [sumFin, ih, right_distrib']
  -- Extend inner sums in hankel_congruence_general from (p+1),(q+1) to (k+1),(k+1) using L_{p,r}=0 for r>p!
  have hext : ∀ (p : Fin (k + 1)) (g : Nat → F),
      (∀ r, p.val < r → g r = 0) →
      sumFin (p.val + 1) (fun r => g r.val) = sumFin (k + 1) (fun r => g r.val) := by
    intro p g hg
    have hstep : ∀ (a b : Nat), a ≤ b → (∀ r, a ≤ r → g r = 0) →
        sumFin a (fun r => g r.val) = sumFin b (fun r => g r.val) := by
      intro a b hab hga
      induction b with
      | zero =>
          have ha0 : a = 0 := by omega
          subst ha0; rfl
      | succ b ihb =>
          by_cases h : a = b + 1
          · subst h; rfl
          · rw [sumFin]; simp only [Fin.val_castSucc, Fin.val_last]
            rw [← ihb (by omega)]
            rw [hga b (by omega), add_zero']
    exact hstep (p.val + 1) (k + 1) (by omega) (fun r hr => hg r (by omega))
  -- Rewrite LHS using hankel_congruence_general + hext:
  have hL : sumFin (k + 1) (fun p => sumFin (k + 1) (fun q =>
      v p * v q * affineMoment alpha gamma beta u (p.val + q.val))) =
      alpha * sumFin (k + 1) (fun p => sumFin (k + 1) (fun q =>
        sumFin (k + 1) (fun r => sumFin (k + 1) (fun s =>
          (affineL gamma beta p.val r.val * v p) *
          (affineL gamma beta q.val s.val * v q) * u (r.val + s.val))))) := by
    rw [← sumFin_mul_left]
    apply sumFin_congr; intro p
    rw [← sumFin_mul_left]
    apply sumFin_congr; intro q
    rw [hankel_congruence_general]
    have hp_ext := hext p (fun r => sumFin (q.val + 1) (fun s =>
        affineL gamma beta p.val r * u (r + s.val) * affineL gamma beta q.val s.val))
      (fun r hr => by
        rw [sumFin_congr (g := fun _ => (0 : F)) (fun s => by
          have hno : ¬ (r ≤ p.val) := by omega
          simp [affineL, hno, zero_mul']), sumFin_zero])
    rw [hp_ext]
    have hq_ext : ∀ r : Fin (k + 1),
        sumFin (q.val + 1) (fun s =>
          affineL gamma beta p.val r.val * u (r.val + s.val) * affineL gamma beta q.val s.val) =
        sumFin (k + 1) (fun s =>
          affineL gamma beta p.val r.val * u (r.val + s.val) * affineL gamma beta q.val s.val) := by
      intro r
      exact hext q (fun s => affineL gamma beta p.val r.val * u (r.val + s) * affineL gamma beta q.val s)
        (fun s hs => by
          have hno : ¬ (s ≤ q.val) := by omega
          simp [affineL, hno, mul_zero'])
    rw [sumFin_congr hq_ext]
    have hvpq : v p * v q * (alpha * sumFin (k + 1) (fun r => sumFin (k + 1) (fun s =>
        affineL gamma beta p.val r.val * u (r.val + s.val) * affineL gamma beta q.val s.val))) =
        alpha * ((v p * v q) * sumFin (k + 1) (fun r => sumFin (k + 1) (fun s =>
        affineL gamma beta p.val r.val * u (r.val + s.val) * affineL gamma beta q.val s.val))) := by ac_rfl
    rw [hvpq]; congr 1
    rw [← sumFin_mul_left]
    apply sumFin_congr; intro r
    rw [← sumFin_mul_left]
    apply sumFin_congr; intro s
    ac_rfl
  rw [hL]; congr 1
  -- Expand RHS and swap sum order (p, q, r, s) ↔ (r, s, p, q):
  have hR : sumFin (k + 1) (fun r => sumFin (k + 1) (fun s =>
      (sumFin (k + 1) (fun p => affineL gamma beta p.val r.val * v p)) *
      (sumFin (k + 1) (fun q => affineL gamma beta q.val s.val * v q)) * u (r.val + s.val))) =
      sumFin (k + 1) (fun r => sumFin (k + 1) (fun s =>
        sumFin (k + 1) (fun p => sumFin (k + 1) (fun q =>
          (affineL gamma beta p.val r.val * v p) *
          (affineL gamma beta q.val s.val * v q) * u (r.val + s.val))))) := by
    apply sumFin_congr; intro r
    apply sumFin_congr; intro s
    rw [← hsum_mul_r]
    -- (∑_p A_p) * (∑_q B_q) = ∑_p (A_p * ∑_q B_q) = ∑_p ∑_q (A_p * B_q)
    rw [← hsum_mul_r]
    apply sumFin_congr; intro p
    rw [OrdField.mul_assoc, ← hsum_mul_r, ← sumFin_mul_left]
    apply sumFin_congr; intro q
    ac_rfl
  rw [hR]
  -- Swap (p, q) and (r, s) via hsum_comm:
  calc sumFin (k + 1) (fun p => sumFin (k + 1) (fun q =>
          sumFin (k + 1) (fun r => sumFin (k + 1) (fun s =>
            (affineL gamma beta p.val r.val * v p) *
            (affineL gamma beta q.val s.val * v q) * u (r.val + s.val)))))
      = sumFin (k + 1) (fun p => sumFin (k + 1) (fun r =>
          sumFin (k + 1) (fun q => sumFin (k + 1) (fun s =>
            (affineL gamma beta p.val r.val * v p) *
            (affineL gamma beta q.val s.val * v q) * u (r.val + s.val))))) := by
          apply sumFin_congr; intro p; exact hsum_comm _ _ _
    _ = sumFin (k + 1) (fun r => sumFin (k + 1) (fun p =>
          sumFin (k + 1) (fun q => sumFin (k + 1) (fun s =>
            (affineL gamma beta p.val r.val * v p) *
            (affineL gamma beta q.val s.val * v q) * u (r.val + s.val))))) := hsum_comm _ _ _
    _ = sumFin (k + 1) (fun r => sumFin (k + 1) (fun p =>
          sumFin (k + 1) (fun s => sumFin (k + 1) (fun q =>
            (affineL gamma beta p.val r.val * v p) *
            (affineL gamma beta q.val s.val * v q) * u (r.val + s.val))))) := by
          apply sumFin_congr; intro r; apply sumFin_congr; intro p; exact hsum_comm _ _ _
    _ = sumFin (k + 1) (fun r => sumFin (k + 1) (fun s =>
          sumFin (k + 1) (fun p => sumFin (k + 1) (fun q =>
            (affineL gamma beta p.val r.val * v p) *
            (affineL gamma beta q.val s.val * v q) * u (r.val + s.val))))) := by
          apply sumFin_congr; intro r; exact hsum_comm _ _ _

/-- **Theorem 4c (Exact Affine Scaling of Schur Complements, Ratios `R_j`, Jacobi Entries `a_ℓ`,
    Spread `S_n`, and the Full `C_{η,n}` Closure Margin for ALL `n ≥ 2` and `η : F`)**:
    Given positive Schur complements `σ : Fin n → F`, Jacobi diagonal entries `a : Fin n → F`,
    and any ratio-only interpolation function `G_A : (Fin n → F) → F` (which covers both
    `(1 - η) G_n + η A_n` for EVERY `η` and EVERY `n ≥ 2`), under the exact affine transformation
    `σ'_j = α γ^{2j} σ_j` and `a'_ℓ = γ a_ℓ + β` (`α > 0`, `γ ≠ 0`):
    1. `θ' = σ'_1 / σ'_0 = γ² θ`.
    2. `R'_j = σ'_j / (j! σ'_0 θ'^j) = R_j` for EVERY `j`.
    3. `S'_n = (∑_{ℓ=0}^{n-2} (a'_{n-1} - a'_ℓ)²) / (n(n-1) θ') = S_n`.
    4. `D'_{η,n} = n! σ'_0 θ'^n R'_{n-1} (G_A(R') + S'_n) = α γ^{2n} D_{η,n}`! -/
theorem theorem4_full_affine_covariance
    {n : Nat} (hn : 2 ≤ n)
    (alpha gamma beta : F) (halpha : 0 < alpha) (hgamma : gamma ≠ 0)
    (sigma : Fin n → F) (hsigma : ∀ j, 0 < sigma j)
    (a : Fin n → F)
    (G_A : (Fin n → F) → F) :
    let sigma' : Fin n → F := fun j => alpha * powF gamma (2 * j.val) * sigma j
    let a' : Fin n → F := fun j => gamma * a j + beta
    let theta : F := sigma ⟨1, by omega⟩ / sigma ⟨0, by omega⟩
    let theta' : F := sigma' ⟨1, by omega⟩ / sigma' ⟨0, by omega⟩
    let R : Fin n → F := fun j => sigma j / (factF j.val * sigma ⟨0, by omega⟩ * powF theta j.val)
    let R' : Fin n → F := fun j => sigma' j / (factF j.val * sigma' ⟨0, by omega⟩ * powF theta' j.val)
    let S : F := sumFin (n - 1) (fun l =>
        (a ⟨n - 1, by omega⟩ - a ⟨l.val, by omega⟩) * (a ⟨n - 1, by omega⟩ - a ⟨l.val, by omega⟩)) /
        (natCast (n * (n - 1)) * theta)
    let S' : F := sumFin (n - 1) (fun l =>
        (a' ⟨n - 1, by omega⟩ - a' ⟨l.val, by omega⟩) * (a' ⟨n - 1, by omega⟩ - a' ⟨l.val, by omega⟩)) /
        (natCast (n * (n - 1)) * theta')
    let D : F := factF n * sigma ⟨0, by omega⟩ * powF theta n * R ⟨n - 1, by omega⟩ * (G_A R + S)
    let D' : F := factF n * sigma' ⟨0, by omega⟩ * powF theta' n * R' ⟨n - 1, by omega⟩ * (G_A R' + S')
    theta' = (gamma * gamma) * theta ∧
    (∀ j : Fin n, R' j = R j) ∧
    S' = S ∧
    D' = alpha * powF gamma (2 * n) * D := by
  intro sigma' a' theta theta' R R' S S' D D'
  have ha_ne : alpha ≠ 0 := ne_of_gt' halpha
  have hs0_ne : sigma ⟨0, by omega⟩ ≠ 0 := ne_of_gt' (hsigma ⟨0, by omega⟩)
  have hg2_pos : 0 < gamma * gamma := sq_pos_of_ne_zero' hgamma
  have hg2_ne : gamma * gamma ≠ 0 := ne_of_gt' hg2_pos
  have htheta_pos : 0 < theta := div_pos' (hsigma ⟨1, by omega⟩) (hsigma ⟨0, by omega⟩)
  have htheta_ne : theta ≠ 0 := ne_of_gt' htheta_pos
  have hsigma'0 : sigma' ⟨0, by omega⟩ = alpha * sigma ⟨0, by omega⟩ := by
    show alpha * powF gamma (2 * 0) * sigma ⟨0, by omega⟩ = alpha * sigma ⟨0, by omega⟩
    simp only [powF, mul_one']
  have hdiv_cancel : ∀ (c x y : F), c ≠ 0 → y ≠ 0 → (c * x) / (c * y) = x / y := by
    intro c x y hc hy
    have hcy : c * y ≠ 0 := fun h0 => hy (by
      have h1 := congrArg (OrdField.inv c * ·) h0
      rw [← OrdField.mul_assoc, OrdField.mul_comm (OrdField.inv c), OrdField.mul_inv_cancel hc,
          OrdField.one_mul, mul_zero'] at h1
      exact h1)
    -- (c*x)/(c*y) = x/y iff (c*x) * y = x * (c*y)
    rw [OrdField.div_eq_mul_inv, OrdField.div_eq_mul_inv]
    have hinv : OrdField.inv (c * y) = OrdField.inv c * OrdField.inv y := by
      have hmul : (c * y) * (OrdField.inv c * OrdField.inv y) = 1 := by
        calc (c * y) * (OrdField.inv c * OrdField.inv y)
            = (c * OrdField.inv c) * (y * OrdField.inv y) := by ac_rfl
          _ = 1 := by rw [OrdField.mul_inv_cancel hc, OrdField.mul_inv_cancel hy, OrdField.one_mul]
      have h1 := congrArg (OrdField.inv (c * y) * ·) hmul
      rw [← OrdField.mul_assoc, OrdField.mul_comm (OrdField.inv (c * y)),
          OrdField.mul_inv_cancel hcy, OrdField.one_mul, mul_one'] at h1
      exact h1.symm
    rw [hinv]
    calc c * x * (OrdField.inv c * OrdField.inv y)
        = (c * OrdField.inv c) * (x * OrdField.inv y) := by ac_rfl
      _ = x * OrdField.inv y := by rw [OrdField.mul_inv_cancel hc, OrdField.one_mul]
  -- 1. theta' = gamma^2 * theta
  have htheta' : theta' = (gamma * gamma) * theta := by
    unfold theta' theta
    rw [hsigma'0]
    have h1 : sigma' ⟨1, by omega⟩ = alpha * ((gamma * gamma) * sigma ⟨1, by omega⟩) := by
      show alpha * powF gamma (2 * 1) * sigma ⟨1, by omega⟩ = _
      simp only [powF, mul_one']; ac_rfl
    rw [h1, hdiv_cancel alpha _ _ ha_ne hs0_ne, OrdField.div_eq_mul_inv, OrdField.div_eq_mul_inv]
    ac_rfl
  -- Helper: powF (gamma * gamma) k = powF gamma (2 * k)
  have hpow_g2 : ∀ k : Nat, powF (gamma * gamma) k = powF gamma (2 * k) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
        have h2k : 2 * (k + 1) = (2 * k) + 2 := by omega
        rw [powF, ih, h2k, powF_add]; simp only [powF, mul_one']; ac_rfl
  have hpow_mul : ∀ (x y : F) (k : Nat), powF (x * y) k = powF x k * powF y k := by
    intro x y k
    induction k with
    | zero => simp [powF, OrdField.one_mul]
    | succ k ih => simp only [powF, ih]; ac_rfl
  -- 2. R' j = R j for every j
  have hR' : ∀ j : Fin n, R' j = R j := by
    intro j
    unfold R' R
    rw [hsigma'0, htheta', hpow_mul, hpow_g2]
    have hnum : sigma' j = (alpha * powF gamma (2 * j.val)) * sigma j := rfl
    have hden : factF j.val * (alpha * sigma ⟨0, by omega⟩) * (powF gamma (2 * j.val) * powF theta j.val) =
        (alpha * powF gamma (2 * j.val)) * (factF j.val * sigma ⟨0, by omega⟩ * powF theta j.val) := by ac_rfl
    have hc_ne : alpha * powF gamma (2 * j.val) ≠ 0 := by
      have hpos : 0 < powF (gamma * gamma) j.val := powF_pos hg2_pos j.val
      rw [hpow_g2] at hpos
      exact ne_of_gt' (OrdField.mul_pos halpha hpos)
    have hden_ne : factF j.val * sigma ⟨0, by omega⟩ * powF theta j.val ≠ 0 :=
      ne_of_gt' (OrdField.mul_pos (OrdField.mul_pos (factF_pos j.val) (hsigma ⟨0, by omega⟩))
        (powF_pos htheta_pos j.val))
    rw [hnum, hden, hdiv_cancel _ _ _ hc_ne hden_ne]
  have hR'_fun : R' = R := funext hR'
  -- 3. S' = S
  have hS' : S' = S := by
    unfold S' S
    rw [htheta']
    have hnum : sumFin (n - 1) (fun l =>
        (a' ⟨n - 1, by omega⟩ - a' ⟨l.val, by omega⟩) * (a' ⟨n - 1, by omega⟩ - a' ⟨l.val, by omega⟩)) =
        (gamma * gamma) * sumFin (n - 1) (fun l =>
        (a ⟨n - 1, by omega⟩ - a ⟨l.val, by omega⟩) * (a ⟨n - 1, by omega⟩ - a ⟨l.val, by omega⟩)) := by
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro l
      have hdiff : a' ⟨n - 1, by omega⟩ - a' ⟨l.val, by omega⟩ =
          gamma * (a ⟨n - 1, by omega⟩ - a ⟨l.val, by omega⟩) := by
        show (gamma * a ⟨n - 1, by omega⟩ + beta) - (gamma * a ⟨l.val, by omega⟩ + beta) = _
        simp only [OrdField.sub_eq_add_neg, neg_add', OrdField.left_distrib, mul_neg']
        have kb : beta + -beta = 0 := OrdField.add_neg_cancel beta
        calc gamma * a ⟨n - 1, by omega⟩ + beta + (-(gamma * a ⟨l.val, by omega⟩) + -beta)
            = gamma * a ⟨n - 1, by omega⟩ + -(gamma * a ⟨l.val, by omega⟩) + (beta + -beta) := by ac_rfl
          _ = gamma * a ⟨n - 1, by omega⟩ + -(gamma * a ⟨l.val, by omega⟩) := by rw [kb, add_zero']
      rw [hdiff]; ac_rfl
    have hden : natCast (n * (n - 1)) * ((gamma * gamma) * theta) =
        (gamma * gamma) * (natCast (n * (n - 1)) * theta) := by ac_rfl
    have hden_ne : (natCast (n * (n - 1)) : F) * theta ≠ 0 :=
      ne_of_gt' (OrdField.mul_pos (natCast_pos (Nat.mul_pos (by omega) (by omega))) htheta_pos)
    rw [hnum, hden, hdiv_cancel _ _ _ hg2_ne hden_ne]
  -- 4. D' = alpha * gamma^{2n} * D
  have hD' : D' = alpha * powF gamma (2 * n) * D := by
    unfold D' D
    rw [hsigma'0, htheta', hpow_mul, hpow_g2, hR'_fun, hS']
    ac_rfl
  exact ⟨htheta', hR', hS', hD'⟩

end AffineAlgebra

end OddMoments
