import Mathlib
import PN6_BridgeBase
import PN6_OrbitA
import PN6_OrbitB

open Matrix
open scoped BigOperators Kronecker

namespace PN6ThreeCopySLD

noncomputable section

namespace MeasurementBridge

/-! ## 4. Assembly of all eight orthogonal support sectors

A pair component is embedded with the spectator digit fixed. Its weight is
one when the spectator is 3, and one half otherwise. Consequently the
all-active sector is the half-sum of the three embedded pair certificates.
-/

def aLocal (k : Fin 3) (a : Fin 64) : Fin 3 :=
  ⟨copyDigit k a % 3, Nat.mod_lt _ (by decide)⟩

def bLocal (k : Fin 3) (a : Fin 64) : Fin 9 :=
  ⟨3 * (copyRest k a / 4 % 3) + copyRest k a % 4 % 3, by omega⟩

def inSingle (k : Fin 3) (a : Fin 64) : Prop :=
  copyDigit k a < 3 ∧ copyRest k a = 15

def inPair (k : Fin 3) (s : Fin 4) (a : Fin 64) : Prop :=
  copyDigit k a = s.val ∧ copyRest k a / 4 < 3 ∧ copyRest k a % 4 < 3

instance (k : Fin 3) (a : Fin 64) : Decidable (inSingle k a) :=
  by unfold inSingle; infer_instance

instance (k : Fin 3) (s : Fin 4) (a : Fin 64) : Decidable (inPair k s a) :=
  by unfold inPair; infer_instance

def sectorA20 (k : Fin 3) (i j : Fin 3) (a b : Fin 64) : Int :=
  if inSingle k a ∧ inSingle k b then
    targetA (3*i.val+(aLocal k a).val) (3*j.val+(aLocal k b).val)
  else 0

def sectorB20 (k : Fin 3) (s : Fin 4) (i j : Fin 3) (a b : Fin 64) : Int :=
  if inPair k s a ∧ inPair k s b then
    (if s.val = 3 then 2 else 1) *
    targetB (9*i.val+(bLocal k a).val) (9*j.val+(bLocal k b).val)
  else 0

/-- Remaining scalar identity: the all-inactive sector has weight 9,
and each two-active sector has an additional weight 3. -/
def diagonalWeight20 (a : Fin 64) : Int :=
  if a.val = 63 then 9
  else if (∃ k : Fin 3, inPair k 3 a) then 3 else 0

def sectorZero20 (i j : Fin 3) (a b : Fin 64) : Int :=
  if i = j ∧ a = b then diagonalWeight20 a else 0

set_option trace.profiler true in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
/-- Entrywise sector assembly checked over integers, before taking square
roots of any weights. No separability or positivity premise is needed. -/
theorem threeCopy_sector_assembly (i j : Fin 3) :
    ∀ a b : Fin 64,
      threeCopyH20 i j a b =
      sectorZero20 i j a b + (∑ k : Fin 3, sectorA20 k i j a b) +
        ∑ k : Fin 3, ∑ s : Fin 4, sectorB20 k s i j a b := by
  fin_cases i <;> fin_cases j <;> decide

abbrev FullOrbitIndex :=
  (Fin 3 × Fin 64) ⊕ ((Fin 3 × AOrbitIndex) ⊕ (Fin 3 × Fin 4 × BOrbitIndex))

def zeroU (g : Fin 3 × Fin 64) (i : Fin 3) : ℝ :=
  if g.1 = i then Real.sqrt ((diagonalWeight20 g.2 : ℝ) / 20) else 0

def zeroV (g : Fin 3 × Fin 64) (a : Fin 64) : ℝ := if g.2 = a then 1 else 0

def embeddedAV (k : Fin 3) (g : AOrbitIndex) (a : Fin 64) : ℝ :=
  if inSingle k a then aRealV g (aLocal k a) else 0

def pairWeight (s : Fin 4) : ℝ := if s.val = 3 then 1 else 1/2

def embeddedBU (s : Fin 4) (g : BOrbitIndex) (i : Fin 3) : ℝ :=
  Real.sqrt (pairWeight s) * bRealU g i

def embeddedBV (k : Fin 3) (s : Fin 4) (g : BOrbitIndex) (a : Fin 64) : ℝ :=
  if inPair k s a then bRealV g (bLocal k a) else 0

def fullU (g : FullOrbitIndex) (i : Fin 3) : ℝ :=
  match g with
  | Sum.inl n => zeroU n i
  | Sum.inr (Sum.inl (_, h)) => aRealU h i
  | Sum.inr (Sum.inr (_, s, h)) => embeddedBU s h i

def fullV (g : FullOrbitIndex) (a : Fin 64) : ℝ :=
  match g with
  | Sum.inl n => zeroV n a
  | Sum.inr (Sum.inl (k, h)) => embeddedAV k h a
  | Sum.inr (Sum.inr (k, s, h)) => embeddedBV k s h a

theorem zeroSectorFactorization (i j : Fin 3) (a b : Fin 64) :
    (∑ g : Fin 3 × Fin 64, (zeroU g i * zeroV g a) *
      (zeroU g j * zeroV g b)) =
      (sectorZero20 i j a b : ℝ) / 20 := by
  have hw : 0 ≤ (diagonalWeight20 a : ℝ) / 20 := by
    unfold diagonalWeight20
    split_ifs <;> norm_num
  rw [Finset.sum_eq_single (i,a)]
  · by_cases hij : i = j
    · subst j
      by_cases hab : a = b
      · subst b
        simp only [zeroU, zeroV, sectorZero20, if_pos rfl, one_mul, mul_one]
        rw [← pow_two, Real.sq_sqrt hw]
      · simp [zeroU, zeroV, sectorZero20, hab]
    · simp [zeroU, zeroV, sectorZero20, hij]
  · intro g _ hne
    by_cases hi : g.1 = i
    · have ha : g.2 ≠ a := by
        intro ha
        exact hne (Prod.ext hi ha)
      simp [zeroV, ha]
    · simp [zeroU, hi]
  · simp

theorem embeddedAFactorization (k : Fin 3) (i j : Fin 3) (a b : Fin 64) :
    (∑ g : AOrbitIndex,
      (aRealU g i * embeddedAV k g a) * (aRealU g j * embeddedAV k g b)) =
      (sectorA20 k i j a b : ℝ) / 20 := by
  by_cases ha : inSingle k a <;> by_cases hb : inSingle k b
  · simpa [embeddedAV, sectorA20, ha, hb] using
      aRealFactorization i (aLocal k a) j (aLocal k b)
  · simp [embeddedAV, sectorA20, ha, hb]
  · simp [embeddedAV, sectorA20, ha, hb]
  · simp [embeddedAV, sectorA20, ha, hb]

theorem embeddedBFactorization (k : Fin 3) (s : Fin 4)
    (i j : Fin 3) (a b : Fin 64) :
    (∑ g : BOrbitIndex,
      (embeddedBU s g i * embeddedBV k s g a) *
      (embeddedBU s g j * embeddedBV k s g b)) =
      (sectorB20 k s i j a b : ℝ) / 20 := by
  by_cases ha : inPair k s a <;> by_cases hb : inPair k s b
  · have hw : 0 ≤ pairWeight s := by
      unfold pairWeight
      split_ifs <;> norm_num
    have hterm (g : BOrbitIndex) :
        (embeddedBU s g i * embeddedBV k s g a) *
        (embeddedBU s g j * embeddedBV k s g b) =
        pairWeight s * ((bRealU g i * bRealV g (bLocal k a)) *
          (bRealU g j * bRealV g (bLocal k b))) := by
      simp only [embeddedBU, embeddedBV, ha, hb, if_true]
      calc
        _ = (Real.sqrt (pairWeight s))^2 *
          ((bRealU g i * bRealV g (bLocal k a)) *
            (bRealU g j * bRealV g (bLocal k b))) := by ring
        _ = _ := by rw [Real.sq_sqrt hw]
    rw [Finset.sum_congr rfl (fun g _ => hterm g), ← Finset.mul_sum,
      bRealFactorization]
    by_cases h : s.val = 3 <;>
      simp [pairWeight, sectorB20, ha, hb, h] <;> ring
  · simp [embeddedBU, embeddedBV, sectorB20, ha, hb]
  · simp [embeddedBU, embeddedBV, sectorB20, ha, hb]
  · simp [embeddedBU, embeddedBV, sectorB20, ha, hb]

/-- The complete three-copy Gram admits an explicit real product
decomposition on the parameter/support bipartition. -/
theorem fullSectorFactorization (i j : Fin 3) (a b : Fin 64) :
    (∑ g : FullOrbitIndex, (fullU g i * fullV g a) * (fullU g j * fullV g b)) =
      threeCopyGram (i,a) (j,b) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  change (∑ g : Fin 3 × Fin 64, (zeroU g i * zeroV g a) * (zeroU g j * zeroV g b)) +
      ((∑ g : Fin 3 × AOrbitIndex,
        (aRealU g.2 i * embeddedAV g.1 g.2 a) *
        (aRealU g.2 j * embeddedAV g.1 g.2 b)) +
       (∑ g : Fin 3 × Fin 4 × BOrbitIndex,
        (embeddedBU g.2.1 g.2.2 i * embeddedBV g.1 g.2.1 g.2.2 a) *
        (embeddedBU g.2.1 g.2.2 j * embeddedBV g.1 g.2.1 g.2.2 b))) = _
  rw [zeroSectorFactorization, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have ha : (∑ k : Fin 3, ∑ g : AOrbitIndex,
      (aRealU g i * embeddedAV k g a) * (aRealU g j * embeddedAV k g b)) =
      ∑ k : Fin 3, (sectorA20 k i j a b : ℝ) / 20 := by
    apply Finset.sum_congr rfl
    intro k _
    exact embeddedAFactorization k i j a b
  have hb : (∑ k : Fin 3, ∑ g : Fin 4 × BOrbitIndex,
      (embeddedBU g.1 g.2 i * embeddedBV k g.1 g.2 a) *
      (embeddedBU g.1 g.2 j * embeddedBV k g.1 g.2 b)) =
      ∑ k : Fin 3, ∑ s : Fin 4, (sectorB20 k s i j a b : ℝ) / 20 := by
    apply Finset.sum_congr rfl
    intro k _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro s _
    exact embeddedBFactorization k s i j a b
  rw [ha, hb]
  simp_rw [← Finset.sum_div]
  have h := threeCopy_sector_assembly i j a b
  change _ = (threeCopyH20 i j a b : ℝ) / 20
  rw [h]
  push_cast
  ring

/-- Reindex the finite explicit factor family by Fin M, as required by
the measurement-construction theorem. -/
theorem exists_threeCopy_productFactorization :
    ∃ (M : ℕ) (u : Fin M → Fin 3 → ℝ) (v : Fin M → Fin 64 → ℝ),
      productFactorMatrix u v * (productFactorMatrix u v)ᴴ = threeCopyGram := by
  let e := (Fintype.equivFin FullOrbitIndex).symm
  refine ⟨Fintype.card FullOrbitIndex, fun g => fullU (e g),
    fun g => fullV (e g), ?_⟩
  ext r c
  rcases r with ⟨i,a⟩
  rcases c with ⟨j,b⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, productFactorMatrix,
    star_trivial]
  calc
    (∑ g : Fin (Fintype.card FullOrbitIndex),
        (fullU (e g) i * fullV (e g) a) * (fullU (e g) j * fullV (e g) b)) =
      ∑ g : FullOrbitIndex,
        (fullU g i * fullV g a) * (fullU g j * fullV g b) :=
      Equiv.sum_comp e (fun g =>
        (fullU g i * fullV g a) * (fullU g j * fullV g b))
    _ = threeCopyGram (i,a) (j,b) := fullSectorFactorization i j a b

end MeasurementBridge

end

end PN6ThreeCopySLD
