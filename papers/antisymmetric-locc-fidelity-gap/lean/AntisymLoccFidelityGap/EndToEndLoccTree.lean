import AntisymLoccFidelityGap.RatBasic
import AntisymLoccFidelityGap.LoccFidelityGap
import AntisymLoccFidelityGap.SingleCopySepLocc
import AntisymLoccFidelityGap.MultiCopyPpt
import AntisymLoccFidelityGap.OptimalExpectedEntropy

namespace AntisymLoccFidelityGap

namespace EndToEndBridges

open OrderedField
open LoccFidelityGap
open SingleCopySepLocc
open MultiCopyPpt
open OptimalExpectedEntropy

variable {K : Type} [OrderedField K]

/-! ## Section 1: Finite Binary LOCC Tree Induction & Corollary 1 Concrete Bridge -/

/-- Classification of cut leaves in a finite binary LOCC measurement tree (Section 2–3). -/
inductive LoccLeafKind where
  | spectral
  | trace
  | comparison
  | terminal
  deriving DecidableEq

/-- A finite binary LOCC measurement tree stopped at the safe-region boundary (eq. (2))
or at an interior terminal leaf. -/
inductive LoccTree (K : Type) where
  | leaf (kind : LoccLeafKind) (w H trM trN infid : K)
  | split (w H trM trN : K) (left right : LoccTree K)

def LoccTree.rootW : LoccTree K → K
  | .leaf _ w _ _ _ _ => w
  | .split w _ _ _ _ _ => w

def LoccTree.rootH : LoccTree K → K
  | .leaf _ _ H _ _ _ => H
  | .split _ H _ _ _ _ => H

def LoccTree.rootTrM : LoccTree K → K
  | .leaf _ _ _ trM _ _ => trM
  | .split _ _ trM _ _ _ => trM

def LoccTree.rootTrN : LoccTree K → K
  | .leaf _ _ _ _ trN _ => trN
  | .split _ _ _ trN _ _ => trN

def LoccTree.totalWeight : LoccTree K → K
  | .leaf _ w _ _ _ _ => w
  | .split _ _ _ _ l r => l.totalWeight + r.totalWeight

def LoccTree.weightOf (k : LoccLeafKind) : LoccTree K → K
  | .leaf kind w _ _ _ _ => if kind = k then w else 0
  | .split _ _ _ _ l r => l.weightOf k + r.weightOf k

def LoccTree.weightedH : LoccTree K → K
  | .leaf _ w H _ _ _ => w * H
  | .split _ _ _ _ l r => l.weightedH + r.weightedH

def LoccTree.weightedTrM : LoccTree K → K
  | .leaf _ w _ trM _ _ => w * trM
  | .split _ _ _ _ l r => l.weightedTrM + r.weightedTrM

def LoccTree.weightedTrN : LoccTree K → K
  | .leaf _ w _ _ trN _ => w * trN
  | .split _ _ _ _ l r => l.weightedTrN + r.weightedTrN

def LoccTree.totalInfid : LoccTree K → K
  | .leaf _ _ _ _ _ infid => infid
  | .split _ _ _ _ l r => l.totalInfid + r.totalInfid

/-- Validity of a cut LOCC tree under the Section 2–3 martingale, barrier-concavity,
boundary-threshold, and leaf-infidelity laws. -/
def LoccTree.Valid (B delta mu l logBd : K) : LoccTree K → Prop
  | .leaf kind w H trM trN infid =>
      0 ≤ w ∧ 0 ≤ H ∧ 0 ≤ trM ∧ 0 ≤ trN ∧ 0 ≤ infid ∧
      (kind = .spectral → logBd ≤ H) ∧
      (kind = .trace → B ≤ trM ∨ B ≤ trN) ∧
      (kind = .comparison →
        mu * (delta * delta) * ((l - etaParam l) * (l - etaParam l)) * w ≤ infid) ∧
      (kind = .terminal → mu * (delta * delta) * w ≤ infid)
  | .split w H trM trN left right =>
      w = left.rootW + right.rootW ∧
      left.rootW * left.rootH + right.rootW * right.rootH ≤ w * H ∧
      left.rootW * left.rootTrM + right.rootW * right.rootTrM = w * trM ∧
      left.rootW * left.rootTrN + right.rootW * right.rootTrN = w * trN ∧
      left.Valid B delta mu l logBd ∧
      right.Valid B delta mu l logBd

/-- Reference weight conservation across any valid finite LOCC cut tree. -/
theorem loccTree_weight_conservation {B delta mu l logBd : K} :
    ∀ t : LoccTree K, t.Valid B delta mu l logBd → t.totalWeight = t.rootW
  | .leaf _ _ _ _ _ _, _ => rfl
  | .split _ _ _ _ left right, hv => by
    simp only [LoccTree.totalWeight, LoccTree.rootW]
    rw [loccTree_weight_conservation left hv.2.2.2.2.1,
      loccTree_weight_conservation right hv.2.2.2.2.2, hv.1]

/-- Exact four-way partition of total reference weight across leaf classes. -/
theorem loccTree_weight_partition :
    ∀ t : LoccTree K,
      t.totalWeight =
        t.weightOf .spectral + t.weightOf .trace +
        t.weightOf .comparison + t.weightOf .terminal
  | .leaf kind w _ _ _ _ => by
    cases kind <;> simp [LoccTree.totalWeight, LoccTree.weightOf, add_zero, zero_add']
  | .split _ _ _ _ left right => by
    simp only [LoccTree.totalWeight, LoccTree.weightOf]
    rw [loccTree_weight_partition left, loccTree_weight_partition right]
    ac_rfl

/-- Barrier supermartingale inequality over any finite binary LOCC cut tree:
`∑_{leaf} w_leaf H_leaf ≤ w_root H_root`. -/
theorem loccTree_barrier_supermartingale {B delta mu l logBd : K} :
    ∀ t : LoccTree K, t.Valid B delta mu l logBd → t.weightedH ≤ t.rootW * t.rootH
  | .leaf _ _ _ _ _ _, _ => le_refl _
  | .split _ _ _ _ left right, hv => by
    simp only [LoccTree.weightedH, LoccTree.rootW, LoccTree.rootH]
    exact le_trans
      (add_le_add (loccTree_barrier_supermartingale left hv.2.2.2.2.1)
        (loccTree_barrier_supermartingale right hv.2.2.2.2.2))
      hv.2.1

/-- Trace martingale identities over any finite binary LOCC cut tree:
`∑_{leaf} w_leaf Tr(M_leaf) = w_root Tr(M_root)` and symmetrically for `N`. -/
theorem loccTree_trace_martingale {B delta mu l logBd : K} :
    ∀ t : LoccTree K, t.Valid B delta mu l logBd →
      t.weightedTrM = t.rootW * t.rootTrM ∧ t.weightedTrN = t.rootW * t.rootTrN
  | .leaf _ _ _ _ _ _, _ => ⟨rfl, rfl⟩
  | .split _ _ _ _ left right, hv => by
    have hl := loccTree_trace_martingale left hv.2.2.2.2.1
    have hr := loccTree_trace_martingale right hv.2.2.2.2.2
    simp only [LoccTree.weightedTrM, LoccTree.weightedTrN, LoccTree.rootW, LoccTree.rootTrM,
      LoccTree.rootTrN]
    exact ⟨by rw [hl.1, hr.1, hv.2.2.1], by rw [hl.2, hr.2, hv.2.2.2.1]⟩

/-- Markov bound on spectral-boundary leaves: `logBd * weightOf(.spectral) ≤ weightedH`. -/
theorem loccTree_spectral_markov {B delta mu l logBd : K} :
    ∀ t : LoccTree K, t.Valid B delta mu l logBd →
      logBd * t.weightOf .spectral ≤ t.weightedH
  | .leaf kind w H _ _ _, hv => by
    cases kind with
    | spectral =>
      simp only [LoccTree.weightOf, LoccTree.weightedH, ite_true]
      rw [OrderedField.mul_comm]
      exact mul_le_mul_of_nonneg_left (hv.2.2.2.2.2.1 rfl) hv.1
    | trace | comparison | terminal =>
      simp only [LoccTree.weightOf, LoccTree.weightedH, reduceCtorEq, ite_false, mul_zero]
      exact mul_nonneg hv.1 hv.2.1
  | .split _ _ _ _ left right, hv => by
    simp only [LoccTree.weightOf, LoccTree.weightedH, OrderedField.left_distrib]
    exact add_le_add (loccTree_spectral_markov left hv.2.2.2.2.1)
      (loccTree_spectral_markov right hv.2.2.2.2.2)

/-- Markov bound on trace-boundary leaves: `B * weightOf(.trace) ≤ weightedTrM + weightedTrN`. -/
theorem loccTree_trace_markov {B delta mu l logBd : K} :
    ∀ t : LoccTree K, t.Valid B delta mu l logBd →
      B * t.weightOf .trace ≤ t.weightedTrM + t.weightedTrN
  | .leaf kind w _ trM trN _, hv => by
    cases kind with
    | trace =>
      simp only [LoccTree.weightOf, LoccTree.weightedTrM, LoccTree.weightedTrN, ite_true]
      rcases hv.2.2.2.2.2.2.1 rfl with hM | hN
      · have h1 : w * B ≤ w * trM := mul_le_mul_of_nonneg_left hM hv.1
        have h2 : w * trM ≤ w * trM + w * trN := by
          have h := OrderedField.add_le_add_left (w * trM) (mul_nonneg hv.1 hv.2.2.2.1)
          change w * trM + 0 ≤ w * trM + w * trN at h
          rwa [add_zero] at h
        rw [OrderedField.mul_comm]
        exact le_trans h1 h2
      · have h1 : w * B ≤ w * trN := mul_le_mul_of_nonneg_left hN hv.1
        have h2 : w * trN ≤ w * trM + w * trN := by
          have h := OrderedField.add_le_add_left (w * trN) (mul_nonneg hv.1 hv.2.2.1)
          change w * trN + 0 ≤ w * trN + w * trM at h
          rwa [add_zero, OrderedField.add_comm] at h
        rw [OrderedField.mul_comm]
        exact le_trans h1 h2
    | spectral | comparison | terminal =>
      simp only [LoccTree.weightOf, LoccTree.weightedTrM, LoccTree.weightedTrN,
        reduceCtorEq, ite_false, mul_zero]
      exact add_nonneg (mul_nonneg hv.1 hv.2.2.1) (mul_nonneg hv.1 hv.2.2.2.1)
  | .split _ _ _ _ left right, hv => by
    simp only [LoccTree.weightOf, LoccTree.weightedTrM, LoccTree.weightedTrN,
      OrderedField.left_distrib]
    have hadd := add_le_add (loccTree_trace_markov left hv.2.2.2.2.1)
      (loccTree_trace_markov right hv.2.2.2.2.2)
    have hR : (left.weightedTrM + left.weightedTrN) + (right.weightedTrM + right.weightedTrN) =
        (left.weightedTrM + right.weightedTrM) + (left.weightedTrN + right.weightedTrN) := by ac_rfl
    rwa [hR] at hadd

/-- Nonnegativity of terminal leaf mass. -/
theorem loccTree_weightOf_nonneg {B delta mu l logBd : K} (k : LoccLeafKind) :
    ∀ t : LoccTree K, t.Valid B delta mu l logBd → 0 ≤ t.weightOf k
  | .leaf kind w _ _ _ _, hv => by
    unfold LoccTree.weightOf
    by_cases h : kind = k
    · simp only [if_pos h]; exact hv.1
    · simp only [if_neg h]; exact le_refl 0
  | .split _ _ _ _ left right, hv =>
    add_nonneg (loccTree_weightOf_nonneg k left hv.2.2.2.2.1)
      (loccTree_weightOf_nonneg k right hv.2.2.2.2.2)

/-- Tree-level infidelity summation lower bound across all leaves. -/
theorem loccTree_infid_ge_good {B delta mu l logBd : K} :
    ∀ t : LoccTree K, t.Valid B delta mu l logBd →
      mu * (delta * delta) * ((l - etaParam l) * (l - etaParam l)) * t.weightOf .comparison +
      mu * (delta * delta) * t.weightOf .terminal ≤ t.totalInfid
  | .leaf kind w _ _ _ infid, hv => by
    cases kind with
    | comparison =>
      simp only [LoccTree.weightOf, LoccTree.totalInfid, ite_true, reduceCtorEq, ite_false,
        mul_zero, add_zero]
      exact hv.2.2.2.2.2.2.2.1 rfl
    | terminal =>
      simp only [LoccTree.weightOf, LoccTree.totalInfid, ite_true, reduceCtorEq, ite_false,
        mul_zero, zero_add']
      exact hv.2.2.2.2.2.2.2.2 rfl
    | spectral | trace =>
      simp only [LoccTree.weightOf, LoccTree.totalInfid, reduceCtorEq, ite_false,
        mul_zero, add_zero]
      exact hv.2.2.2.2.1
  | .split _ _ _ _ left right, hv => by
    simp only [LoccTree.weightOf, LoccTree.totalInfid, OrderedField.left_distrib]
    have hadd := add_le_add (loccTree_infid_ge_good left hv.2.2.2.2.1)
      (loccTree_infid_ge_good right hv.2.2.2.2.2)
    have hL :
        (mu * (delta * delta) * ((l - etaParam l) * (l - etaParam l)) * left.weightOf .comparison +
          mu * (delta * delta) * left.weightOf .terminal) +
        (mu * (delta * delta) * ((l - etaParam l) * (l - etaParam l)) * right.weightOf .comparison +
          mu * (delta * delta) * right.weightOf .terminal) =
        (mu * (delta * delta) * ((l - etaParam l) * (l - etaParam l)) * left.weightOf .comparison +
          mu * (delta * delta) * ((l - etaParam l) * (l - etaParam l)) * right.weightOf .comparison) +
        (mu * (delta * delta) * left.weightOf .terminal +
          mu * (delta * delta) * right.weightOf .terminal) := by ac_rfl
    rwa [hL] at hadd

/-- **End-to-End Theorem 1 (`t:gap`) for Arbitrary Finite Binary LOCC Trees**:
For any valid cut LOCC tree `t` with root weight `1`, root barrier `H₀ > 0`,
root traces `Tr(M) = Tr(N) = d`, `B = 8 d`, `log(B/δ) ≥ 4 H₀`, `μ > 0`, `δ > 0`,
and `0 < ℓ < 1`:
1. `t.weightOf .spectral ≤ 1 / 4`,
2. `t.weightOf .trace ≤ 1 / 4`,
3. `1 / 2 ≤ t.weightOf .comparison + t.weightOf .terminal`,
4. Any output fidelity `F ≤ 1 - t.totalInfid` obeys `F ≤ 1 - (1 / 2) μ δ² (ℓ - η)²`
   uniformly in the tree depth and number of LOCC rounds! -/
theorem loccTree_end_to_end_theorem1 {d : Nat} (hd : 3 ≤ d)
    {delta mu l H0 logBd F : K}
    (hmu : 0 < mu) (hdelta : 0 < delta) (hl0 : 0 < l) (hl1 : l < 1)
    (hH0 : 0 < H0) (hlog : ofNat K 4 * H0 ≤ logBd)
    (t : LoccTree K) (hv : t.Valid (BParam K d) delta mu l logBd)
    (hrootW : t.rootW = 1) (hrootH : t.rootH = H0)
    (hrootM : t.rootTrM = ofNat K d) (hrootN : t.rootTrN = ofNat K d)
    (hF : t.totalInfid ≤ 1 - F) :
    t.weightOf .spectral ≤ 1 / ofNat K 4 ∧
    t.weightOf .trace ≤ 1 / ofNat K 4 ∧
    1 / ofNat K 2 ≤ t.weightOf .comparison + t.weightOf .terminal ∧
    F ≤ 1 - fidelityGap mu delta l := by
  have hlog_pos : 0 < logBd := lt_of_lt_of_le (mul_pos (ofNat_pos (by omega)) hH0) hlog
  have hB_pos : (0 : K) < BParam K d := ofNat_pos (by omega)
  -- 1. Spectral mass ≤ 1/4
  have hspec : t.weightOf .spectral ≤ 1 / ofNat K 4 := by
    have hm := loccTree_spectral_markov t hv
    have hs := loccTree_barrier_supermartingale t hv
    rw [hrootW, hrootH, one_mul'] at hs
    have h1 : t.weightOf .spectral ≤ H0 / logBd := by
      rw [le_div_iff hlog_pos, OrderedField.mul_comm]
      exact le_trans hm hs
    exact le_trans h1 (spectral_boundary_mass_le_quarter hH0 hlog)
  -- 2. Trace mass ≤ 1/4
  have htrace : t.weightOf .trace ≤ 1 / ofNat K 4 := by
    have hm := loccTree_trace_markov t hv
    have ht := loccTree_trace_martingale t hv
    rw [hrootW, hrootM, hrootN] at ht
    simp only [one_mul'] at ht
    have hsum : t.weightedTrM + t.weightedTrN = ofNat K (2 * d) := by
      rw [ht.1, ht.2, ← ofNat_add]; congr 1; omega
    rw [hsum] at hm
    have h1 : t.weightOf .trace ≤ ofNat K (2 * d) / BParam K d := by
      rw [le_div_iff hB_pos, OrderedField.mul_comm]; exact hm
    exact le_trans h1 (by rw [trace_boundary_mass_eq_quarter (by omega)]; exact le_refl _)
  -- 3. Good mass ≥ 1/2
  have hgood : 1 / ofNat K 2 ≤ t.weightOf .comparison + t.weightOf .terminal := by
    have hpart := loccTree_weight_partition t
    rw [loccTree_weight_conservation t hv, hrootW] at hpart
    have hge := good_node_mass_ge_half hspec htrace
    have heq : 1 - t.weightOf .spectral - t.weightOf .trace =
        t.weightOf .comparison + t.weightOf .terminal := by
      rw [hpart]
      simp only [OrderedField.sub_eq_add_neg]
      refine Eq.trans (b :=
        (t.weightOf .comparison + t.weightOf .terminal) +
        (t.weightOf .spectral + -t.weightOf .spectral) +
        (t.weightOf .trace + -t.weightOf .trace)) ?_ ?_
      · ac_rfl
      · rw [add_neg_cancel', add_neg_cancel', add_zero, add_zero]
    rwa [heq] at hge
  -- 4. Infidelity bound
  have hF_bound : F ≤ 1 - fidelityGap mu delta l :=
    theorem1_fidelity_upper_bound hmu hdelta hl0 hl1
      (loccTree_weightOf_nonneg .terminal t hv) hgood
      (le_trans (loccTree_infid_ge_good t hv) hF)
  exact ⟨hspec, htrace, hgood, hF_bound⟩

/-- **Concrete `2 × 2` Wedge-Image Matrix Identity (Section 3)**:
For the `2 × 2` coefficient matrix `C = [[n - m, sqB], [-sqA, 0]]` with `sqA² = a`,
`sqB² = b`: Frobenius norm squared equals `a + b + (m - n)²` and `(det C)² = a * b`. -/
theorem wedge_matrix_frob_and_det {a b m n sqA sqB : K}
    (hA : sqA * sqA = a) (hB : sqB * sqB = b) :
    let c00 : K := n - m
    let c01 : K := sqB
    let c10 : K := -sqA
    let c11 : K := 0
    c00 * c00 + c01 * c01 + c10 * c10 + c11 * c11 = a + b + (m - n) * (m - n) ∧
    (c00 * c11 - c01 * c10) * (c00 * c11 - c01 * c10) = a * b := by
  dsimp only
  have hnm : (n - m) * (n - m) = (m - n) * (m - n) := by
    have hneg : n - m = -(m - n) := by
      simp only [OrderedField.sub_eq_add_neg, neg_add]; rw [neg_neg]; ac_rfl
    rw [hneg, neg_mul, mul_neg, neg_neg]
  refine ⟨?_, ?_⟩
  · rw [hnm, hB, neg_mul, mul_neg, neg_neg, hA, mul_zero, add_zero]; ac_rfl
  · rw [mul_zero, zero_sub, neg_mul_neg, mul_neg, neg_mul_neg]
    have hre : (sqB * sqA) * (sqB * sqA) = (sqA * sqA) * (sqB * sqB) := by ac_rfl
    rw [hre, hA, hB]

/-- **Concurrence-to-Schmidt Monotonicity (Section 3)**:
If `0 ≤ lam ≤ 1/2`, `0 < eta ≤ 1/4`, and `4 lam (1 - lam) < 4 eta (1 - eta)`,
then `lam < eta` (strictly separating the smaller squared Schmidt coefficient). -/
theorem schmidt_lt_of_concurrence_sq_lt {lam eta : K}
    (hlam_le : lam ≤ 1 / ofNat K 2) (heta_le : eta ≤ 1 / ofNat K 4)
    (hconc : ofNat K 4 * lam * (1 - lam) < ofNat K 4 * eta * (1 - eta)) :
    lam < eta := by
  have h4_pos : (0 : K) < ofNat K 4 := ofNat_pos (by omega)
  have h2_pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
  have h2_ne : ofNat K 2 ≠ 0 := ne_of_gt h2_pos
  have h4_ne : ofNat K 4 ≠ 0 := ne_of_gt h4_pos
  -- Factor: 4 eta (1 - eta) - 4 lam (1 - lam) = 4 (eta - lam) (1 - eta - lam) > 0!
  have hfac : ofNat K 4 * eta * (1 - eta) - ofNat K 4 * lam * (1 - lam) =
      ofNat K 4 * (eta - lam) * (1 - eta - lam) := by
    simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
      mul_one, mul_neg, neg_mul, neg_add, neg_neg]
    refine Eq.trans (b :=
      (ofNat K 4 * eta + -(ofNat K 4 * eta * eta) + -(ofNat K 4 * lam) + ofNat K 4 * lam * lam) +
      (ofNat K 4 * eta * lam + -(ofNat K 4 * eta * lam))) ?_ ?_
    · rw [add_neg_cancel', add_zero]; ac_rfl
    · ac_rfl
  have hprod_pos : 0 < ofNat K 4 * (eta - lam) * (1 - eta - lam) := by
    rw [← hfac]; exact sub_pos.mpr hconc
  -- Note 1 - eta - lam ≥ 1 - 1/4 - 1/2 = 1/4 > 0!
  have hsum_le : eta + lam ≤ ofNat K 3 / ofNat K 4 := by
    have hadd := add_le_add heta_le hlam_le
    have hq : (1 : K) / ofNat K 4 + 1 / ofNat K 2 = ofNat K 3 / ofNat K 4 := by
      have h12 : (1 : K) / ofNat K 2 = ofNat K 2 / ofNat K 4 := by
        rw [div_eq_div_iff h2_ne h4_ne, one_mul', ← ofNat_mul]
      rw [h12, ← add_div, ← ofNat_one, ← ofNat_add]
    rwa [hq] at hadd
  have h34_lt1 : ofNat K 3 / ofNat K 4 < (1 : K) := by
    rw [div_lt_iff h4_pos, one_mul']; exact ofNat_lt_ofNat (by omega)
  have h1m_pos : 0 < 1 - eta - lam := by
    have hre : 1 - eta - lam = 1 - (eta + lam) := by
      simp only [OrderedField.sub_eq_add_neg, neg_add]; ac_rfl
    rw [hre]; exact sub_pos.mpr (lt_of_le_of_lt hsum_le h34_lt1)
  -- Since 4 > 0 and 1 - eta - lam > 0, we must have eta - lam > 0!
  by_cases h : lam < eta
  · exact h
  · exfalso
    have hle : eta ≤ lam := by
      by_cases h1 : eta ≤ lam
      · exact h1
      · exact absurd (lt_of_not_le h1) h
    have hneg : eta - lam ≤ 0 := by
      have := sub_nonneg.mpr hle
      have h1 := neg_le_neg this
      rw [neg_zero] at h1
      have h2 : -(lam - eta) = eta - lam := by
        simp only [OrderedField.sub_eq_add_neg, neg_add]; rw [neg_neg]; ac_rfl
      rwa [h2] at h1
    have hnp : ofNat K 4 * (eta - lam) * (1 - eta - lam) ≤ 0 := by
      have h1 := mul_le_mul_of_nonneg_left hneg (le_of_lt h4_pos)
      rw [mul_zero] at h1
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt h1m_pos)
      rwa [zero_mul] at h2
    exact not_le_of_lt hprod_pos hnp

/-- Finite weighted Cauchy–Schwarz inequality on lists of `(weight, value)` pairs:
`(∑ wᵢ xᵢ)² ≤ (∑ wᵢ) (∑ wᵢ xᵢ²)` whenever every `wᵢ ≥ 0`. -/
def wsumSq : List (K × K) → K
  | [] => 0
  | (w, x) :: xs => w * (x * x) + wsumSq xs

theorem finite_weighted_cauchy_schwarz :
    ∀ xs : List (K × K),
      (∀ p ∈ xs, 0 ≤ p.1) →
      wsum xs * wsum xs ≤ wtotal xs * wsumSq xs
  | [], _ => by simp [wsum, wtotal, wsumSq, mul_zero]; exact le_refl 0
  | (w, x) :: xs, hmem => by
    have hw : 0 ≤ w := hmem (w, x) (List.Mem.head _)
    have hxs_mem : ∀ p ∈ xs, 0 ≤ p.1 := fun p hp => hmem p (List.Mem.tail _ hp)
    have ih := finite_weighted_cauchy_schwarz xs hxs_mem
    -- Key auxiliary: for any t : K, w * (x - t)^2 + ∑ wᵢ (xᵢ - t)^2 ≥ 0;
    -- directly expand: (w + W)(w x^2 + S2) - (w x + S1)^2
    -- = (W S2 - S1^2) + w * (W x^2 - 2 x S1 + S2)!
    -- And W * (W x^2 - 2 x S1 + S2) = (W x - S1)^2 + (W S2 - S1^2) ≥ 0!
    -- Even simpler: prove by induction on xs that ∀ x, 0 ≤ wtotal xs * x^2 - 2 * x * wsum xs + wsumSq xs!
    have hquad : ∀ ys : List (K × K), (∀ p ∈ ys, 0 ≤ p.1) →
        0 ≤ wtotal ys * (x * x) - ofNat K 2 * x * wsum ys + wsumSq ys := by
      intro ys
      induction ys with
      | nil =>
        intro _
        simp only [wtotal, wsum, wsumSq, zero_mul, mul_zero, sub_zero, add_zero]
        exact le_refl 0
      | cons q qs ihq =>
        intro hqmem
        have hq : 0 ≤ q.1 := hqmem q (List.Mem.head _)
        have hqs := ihq (fun p hp => hqmem p (List.Mem.tail _ hp))
        have hhead : 0 ≤ q.1 * ((x - q.2) * (x - q.2)) := mul_nonneg hq (sq_nonneg _)
        have hsplit : (q.1 + wtotal qs) * (x * x) - ofNat K 2 * x * (q.1 * q.2 + wsum qs) +
            (q.1 * (q.2 * q.2) + wsumSq qs) =
            q.1 * ((x - q.2) * (x - q.2)) +
            (wtotal qs * (x * x) - ofNat K 2 * x * wsum qs + wsumSq qs) := by
          have h2 : ofNat K 2 = (1 : K) + 1 := by simp [ofNat, zero_add']
          rw [h2]
          simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
            one_mul', mul_neg, neg_mul, neg_add, neg_neg]
          ac_rfl
        simp only [wtotal, wsum, wsumSq]
        rw [hsplit]
        exact add_nonneg hhead hqs
    have hqxs := hquad xs hxs_mem
    simp only [wsum, wtotal, wsumSq]
    have hdiff : (w + wtotal xs) * (w * (x * x) + wsumSq xs) - (w * x + wsum xs) * (w * x + wsum xs) =
        (wtotal xs * wsumSq xs - wsum xs * wsum xs) +
        w * (wtotal xs * (x * x) - ofNat K 2 * x * wsum xs + wsumSq xs) := by
      have h2 : ofNat K 2 = (1 : K) + 1 := by simp [ofNat, zero_add']
      rw [h2]
      simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
        one_mul', mul_neg, neg_add]
      refine Eq.trans (b :=
        (w * wsumSq xs + wtotal xs * (w * (x * x)) + wtotal xs * wsumSq xs +
         -(w * x * wsum xs) + -(wsum xs * (w * x)) + -(wsum xs * wsum xs)) +
        (w * (w * (x * x)) + -(w * x * (w * x)))) ?_ ?_
      · ac_rfl
      · have hcancel : w * (w * (x * x)) + -(w * x * (w * x)) = 0 := by
          have heq : w * (w * (x * x)) = w * x * (w * x) := by ac_rfl
          rw [heq, add_neg_cancel']
        rw [hcancel, add_zero]; ac_rfl
    exact sub_nonneg.mp (hdiff ▸ add_nonneg (sub_nonneg.mpr ih) (mul_nonneg hw hqxs))

/-- **Section 3 Continuation Jensen Lower Bound**:
Given any finite pure-state continuation list `xs` of `(q, e2, x)` (where `x = √(1 - f) ≥ 0`,
`q ≥ 0`, `∑ q = 1`, `l - x ≤ e2`, and `∑ q e2 ≤ eta < l`), the expected infidelity
`∑ q (1 - f) = ∑ q x²` is at least `(l - eta)²`. -/
theorem finite_jensen_continuation_infidelity {l eta : K} (hleta : eta ≤ l)
    (xs : List (K × K × K))
    (hvalid : ∀ t ∈ xs, 0 ≤ t.1 ∧ l - t.2.2 ≤ t.2.1)
    (hprob : wtotal (xs.map fun t => (t.1, t.2.2)) = 1)
    (he2 : wsum (xs.map fun t => (t.1, t.2.1)) ≤ eta) :
    (l - eta) * (l - eta) ≤ wsumSq (xs.map fun t => (t.1, t.2.2)) := by
  -- Step 1: ∑ q (l - x) ≤ ∑ q e2 ≤ eta ⇒ l - eta ≤ ∑ q x!
  have hlin : ∀ ys : List (K × K × K),
      (∀ t ∈ ys, 0 ≤ t.1 ∧ l - t.2.2 ≤ t.2.1) →
      l * wtotal (ys.map fun t => (t.1, t.2.2)) - wsum (ys.map fun t => (t.1, t.2.2)) ≤
        wsum (ys.map fun t => (t.1, t.2.1)) := by
    intro ys
    induction ys with
    | nil =>
      intro _
      simp only [List.map_nil, wtotal, wsum, mul_zero, sub_self]
      exact le_refl 0
    | cons t ts iht =>
      intro hmem
      have ht := hmem t (List.Mem.head _)
      have hts := iht (fun q hq => hmem q (List.Mem.tail _ hq))
      simp only [List.map_cons, wtotal, wsum]
      have hhead : t.1 * (l - t.2.2) ≤ t.1 * t.2.1 := mul_le_mul_of_nonneg_left ht.2 ht.1
      have hadd := add_le_add hhead hts
      have hL : t.1 * (l - t.2.2) +
          (l * wtotal (ts.map fun x => (x.1, x.2.2)) - wsum (ts.map fun x => (x.1, x.2.2))) =
          l * (t.1 + wtotal (ts.map fun x => (x.1, x.2.2))) -
          (t.1 * t.2.2 + wsum (ts.map fun x => (x.1, x.2.2))) := by
        simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, mul_neg, neg_add]
        ac_rfl
      rwa [hL] at hadd
  have hstep1 := le_trans (hlin xs hvalid) he2
  rw [hprob, mul_one] at hstep1
  -- l - ∑ q x ≤ eta ⇒ l - eta ≤ ∑ q x
  have hl_eta_le : l - eta ≤ wsum (xs.map fun t => (t.1, t.2.2)) := by
    have h1 := add_le_add_right (wsum (xs.map fun t => (t.1, t.2.2))) hstep1
    rw [sub_add_cancel] at h1
    have h2 := sub_le_sub_right h1 eta
    have hR : eta + wsum (xs.map fun t => (t.1, t.2.2)) - eta =
        wsum (xs.map fun t => (t.1, t.2.2)) := by
      rw [OrderedField.add_comm, add_sub_cancel]
    rwa [hR] at h2
  -- Step 2: (l - eta)² ≤ (∑ q x)² ≤ 1 * (∑ q x²)!
  have hcs := finite_weighted_cauchy_schwarz (xs.map fun t => (t.1, t.2.2)) (by
    intro p hp
    rcases List.mem_map.mp hp with ⟨t, ht, rfl⟩
    exact (hvalid t ht).1)
  rw [hprob, one_mul'] at hcs
  have hsq : (l - eta) * (l - eta) ≤
      wsum (xs.map fun t => (t.1, t.2.2)) * wsum (xs.map fun t => (t.1, t.2.2)) :=
    mul_le_mul hl_eta_le hl_eta_le (sub_nonneg.mpr hleta)
      (le_trans (sub_nonneg.mpr hleta) hl_eta_le)
  exact le_trans hsq hcs

/-- Concrete two-qutrit (`Fin 3 × Fin 3`) Chitambar–Duan vectors and Bob's local
sign-flip unitary `Z₀ = diag(-1, 1, 1)` mapping them onto `S_{|0⟩}` (Corollary 1). -/
def cdVec1 (i j : Fin 3) : K :=
  if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) then 1 else 0

def cdVec2 (i j : Fin 3) : K :=
  if (i.val = 0 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 0) then 1 else 0

def bobSign0 (j : Fin 3) : K :=
  if j.val = 0 then -(1 : K) else 1

def wedge01 (i j : Fin 3) : K :=
  if i.val = 0 ∧ j.val = 1 then 1 else if i.val = 1 ∧ j.val = 0 then -(1 : K) else 0

def wedge02 (i j : Fin 3) : K :=
  if i.val = 0 ∧ j.val = 2 then 1 else if i.val = 2 ∧ j.val = 0 then -(1 : K) else 0

def mat3Inner (A B : Fin 3 → Fin 3 → K) : K :=
  fsum 3 (fun i => fsum 3 (fun j => A i j * B i j))

/-- **Corollary 1 Concrete Two-Qutrit Sign-Flip Equivalence**:
Bob's local unitary `Z₀ = diag(-1, 1, 1)` maps `|01⟩ + |10⟩ ↦ |01⟩ - |10⟩` and
`|02⟩ + |20⟩ ↦ |02⟩ - |20⟩`, which are orthogonal with equal norm squared `2`,
while SEP achieves exact success probability `1` at `d = 3, c = 1/2`. -/
theorem corollary1_chitambar_duan_concrete :
    (∀ i j : Fin 3, bobSign0 j * cdVec1 (K := K) i j = wedge01 i j) ∧
    (∀ i j : Fin 3, bobSign0 j * cdVec2 (K := K) i j = wedge02 i j) ∧
    mat3Inner (K := K) wedge01 wedge02 = 0 ∧
    mat3Inner (K := K) wedge01 wedge01 = ofNat K 2 ∧
    mat3Inner (K := K) wedge02 wedge02 = ofNat K 2 ∧
    fmin (1 : K) (1 / (ofNat K (3 - 1) * (1 / ofNat K 2))) = 1 := by
  have h1 : ∀ i j : Fin 3, bobSign0 j * cdVec1 (K := K) i j = wedge01 i j := by
    intro ⟨i, hi⟩ ⟨j, hj⟩
    match i, j with
    | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
      simp [bobSign0, cdVec1, wedge01, mul_one, mul_zero]
  have h2 : ∀ i j : Fin 3, bobSign0 j * cdVec2 (K := K) i j = wedge02 i j := by
    intro ⟨i, hi⟩ ⟨j, hj⟩
    match i, j with
    | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
      simp [bobSign0, cdVec2, wedge02, mul_one, mul_zero]
  have horth : mat3Inner (K := K) wedge01 wedge02 = 0 := by
    simp [mat3Inner, fsum, wedge01, wedge02, mul_zero, zero_mul, add_zero]
  have hn1 : mat3Inner (K := K) wedge01 wedge01 = ofNat K 2 := by
    simp [mat3Inner, fsum, wedge01, mul_zero, add_zero, zero_add',
      mul_one, neg_mul_neg, ofNat]
  have hn2 : mat3Inner (K := K) wedge02 wedge02 = ofNat K 2 := by
    simp [mat3Inner, fsum, wedge02, mul_zero, add_zero, zero_add',
      mul_one, neg_mul_neg, ofNat]
  have hsep : fmin (1 : K) (1 / (ofNat K (3 - 1) * (1 / ofNat K 2))) = 1 := by
    have h2_pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
    have h12_pos : (0 : K) < 1 / ofNat K 2 := div_pos zero_lt_one h2_pos
    exact (sep_boundary_cases (K := K) (d := 3) (by omega) h12_pos).2 (le_refl _)
  exact ⟨h1, h2, horth, hn1, hn2, hsep⟩


end EndToEndBridges

end AntisymLoccFidelityGap
