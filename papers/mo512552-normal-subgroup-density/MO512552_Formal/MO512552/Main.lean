import MO512552.RatReal
import MO512552.GroupDef
import MO512552.Primes
import MO512552.GreedyPrimes
import MO512552.DihedralSum
import MO512552.LocalizedZ2
import MO512552.Asymptotic

/-!
# End-to-End Resolution of MathOverflow 512552

**Main Theorem (`mo_512552_main`)**: For every real number `α ∈ [0, 1]`, there exists
an infinite, residually finite group `G` (with finitely many subgroups of each finite
index `k ≥ 1`) whose normal subgroup density `N_k(G) / S_k(G)` converges to `α` as `k → ∞`.

- `α = 0`: `G = D_{allOddPrimes}` (`DP.case_zero`)
- `α = 1`: `G = ℤ` (`IntGroup.case_one`)
- `0 < α < 1`: `G = AS2 S_α × DP P_α` (`case_interior`)
-/

namespace MO512552

/-! ### 1. Exact Subgroup Counting for `AS2 S` and `AS2 S × DP P` -/

theorem as2Count_eq_finSumRec (S : Nat → Bool) : ∀ k : Nat,
    as2Count S k = Equiv.finSumRec k (fun i => as2CountAt S (i.val + 1))
  | 0 => rfl
  | k + 1 => by
    change as2Count S k + as2CountAt S (k + 1) =
           Equiv.finSumRec k (fun i => as2CountAt S (i.val + 1)) + as2CountAt S (k + 1)
    rw [as2Count_eq_finSumRec S k]

theorem isSubgroupCount_AS2 (S : Nat → Bool) (k : Nat) :
    IsSubgroupCount (AS2 S) k (as2Count S k) := by
  rw [IsSubgroupCount, as2Count_eq_finSumRec S k]
  let f : Fin k → Nat := fun i => as2CountAt S (i.val + 1)
  have e_at : ∀ i : Fin k, Equiv {H : Subgroup (AS2 S) // Subgroup.HasIndex H (i.val + 1)} (Fin (f i)) :=
    fun i => Classical.choice (AS2.as2_subgroup_equiv_at (S := S) (i.val + 1) (Nat.zero_lt_succ i.val))
  let toSig : {H : Subgroup (AS2 S) // Subgroup.HasIndexLe H k} → Sigma (fun i : Fin k => Fin (f i)) :=
    fun ⟨H, hle⟩ =>
      let d := Classical.choose hle
      have hspec := Classical.choose_spec hle
      let i : Fin k := ⟨d - 1, by omega⟩
      have hi : i.val + 1 = d := by dsimp only [i]; omega
      ⟨i, (e_at i).toFun ⟨H, hi.symm ▸ hspec.2.2⟩⟩
  let fromSig : Sigma (fun i : Fin k => Fin (f i)) → {H : Subgroup (AS2 S) // Subgroup.HasIndexLe H k} :=
    fun ⟨i, j⟩ =>
      let p := (e_at i).invFun j
      ⟨p.val, ⟨i.val + 1, Nat.zero_lt_succ i.val, i.isLt, p.property⟩⟩
  have e1 : Equiv {H : Subgroup (AS2 S) // Subgroup.HasIndexLe H k} (Sigma (fun i : Fin k => Fin (f i))) := {
    toFun := toSig
    invFun := fromSig
    left_inv := fun ⟨H, hle⟩ => by
      apply Subtype.ext
      dsimp only [toSig, fromSig]
      let d := Classical.choose hle
      have hspec := Classical.choose_spec hle
      let i : Fin k := ⟨d - 1, by omega⟩
      have hi : i.val + 1 = d := by dsimp only [i]; omega
      exact congrArg Subtype.val ((e_at i).left_inv ⟨H, hi.symm ▸ hspec.2.2⟩)
    right_inv := fun ⟨i, j⟩ => by
      dsimp only [toSig, fromSig]
      let p := (e_at i).invFun j
      have hle : Subgroup.HasIndexLe p.val k := ⟨i.val + 1, Nat.zero_lt_succ i.val, i.isLt, p.property⟩
      let d := Classical.choose hle
      have hspec := Classical.choose_spec hle
      have hd_eq : d = i.val + 1 := Subgroup.hasIndex_unique hspec.2.2 p.property
      have hi_eq : (⟨d - 1, by omega⟩ : Fin k) = i := Fin.ext (by change d - 1 = i.val; omega)
      refine Sigma.ext hi_eq ?_
      have hsub : ∀ (i' : Fin k) (heq : i' = i) (hidx : Subgroup.HasIndex p.val (i'.val + 1)),
          HEq ((e_at i').toFun ⟨p.val, hidx⟩) j := by
        intro i' heq hidx; subst heq
        have hEq : (e_at i').toFun ⟨p.val, hidx⟩ = j := (e_at i').right_inv j
        rw [hEq]
      exact hsub _ hi_eq _
  }
  exact ⟨e1.trans (Equiv.sigmaFinEquiv k f)⟩

/-- Convolution count of normal subgroups of `AS2 S × DP P` of index `≤ k`. -/
def prodNormalCount (P S : Nat → Bool) (k : Nat) : Nat :=
  natSum (fun j => DP.dpNormalCountAt P (j + 1) * as2Count S (k / (j + 1))) k

/-- Convolution count of all subgroups of `AS2 S × DP P` of index `≤ k`. -/
def prodSubgroupCount (P S : Nat → Bool) (k : Nat) : Nat :=
  natSum (fun j => DP.dpSubgroupCountAt P (j + 1) * as2Count S (k / (j + 1))) k

theorem natSum_eq_finSumRec (f : Nat → Nat) : ∀ k : Nat,
    natSum f k = Equiv.finSumRec k (fun i => f i.val)
  | 0 => rfl
  | k + 1 => by
    change natSum f k + f k = Equiv.finSumRec k (fun i => f i.val) + f k
    rw [natSum_eq_finSumRec f k]

theorem isInfinite_prod_AS2_DP {P S : Nat → Bool} (hP3 : ∀ p, P p = true → 3 ≤ p) :
    IsInfinite (AS2 S × DP P) := by
  intro n f
  obtain ⟨x, hx⟩ := AS2.isInfinite_AS2 (S := S) n (fun i => (f i).1)
  refine ⟨(x, ⟨KMod.zero hP3, false⟩), fun i heq => hx i (congrArg Prod.fst heq)⟩

theorem isResiduallyFinite_prod_AS2_DP {P S : Nat → Bool}
    (hP : ∀ p, P p = true → IsPrime p ∧ 3 ≤ p)
    (hmiss : ∀ N : Nat, ∃ q : Nat, N < q ∧ IsPrime q ∧ S q = false) :
    letI := DP.groupInst (fun p hp => (hP p hp).2)
    IsResiduallyFinite (AS2 S × DP P) := by
  letI := DP.groupInst (fun p hp => (hP p hp).2)
  intro ⟨x, y⟩ hne
  by_cases hx : x ≠ Group.one
  · obtain ⟨H₁, hN₁, ⟨n, hn1, hidx₁⟩, hxnot⟩ := AS2.isResiduallyFinite_AS2 hmiss x hx
    refine ⟨H₁.prod Subgroup.top,
      (Subgroup.isNormal_prod_iff H₁ Subgroup.top).mpr ⟨hN₁, Subgroup.top_isNormal⟩,
      ⟨n * 1, by omega, Subgroup.hasIndex_prod hidx₁ Subgroup.hasIndex_top⟩, fun hmem => hxnot hmem.1⟩
  · have hy : y ≠ Group.one := fun hy0 => hne (Prod.ext (Classical.byContradiction fun h => hx h) hy0)
    obtain ⟨H₂, hN₂, ⟨n, hn1, hidx₂⟩, hynot⟩ := DP.isResiduallyFinite_DP hP y hy
    refine ⟨Subgroup.top.prod H₂,
      (Subgroup.isNormal_prod_iff Subgroup.top H₂).mpr ⟨Subgroup.top_isNormal, hN₂⟩,
      ⟨1 * n, by omega, Subgroup.hasIndex_prod Subgroup.hasIndex_top hidx₂⟩, fun hmem => hynot hmem.2⟩

/-- Every finite-index subgroup of `AS2 S × DP P` splits uniquely as `H₁ × H₂` when
    `S 2 = true` and `∀ p, P p = true → S p = true`. -/
theorem split_prod_AS2_DP {P S : Nat → Bool}
    (hP : ∀ p, P p = true → IsPrime p ∧ 3 ≤ p)
    (hS2 : S 2 = true) (hPS : ∀ p, P p = true → S p = true) :
    letI := DP.groupInst (fun p hp => (hP p hp).2)
    ∀ (H : Subgroup (AS2 S × DP P)) {d : Nat}, 1 ≤ d → Subgroup.HasIndex H d →
      H = H.slice1.prod H.slice2 ∧
      ∃ d₁ d₂ : Nat, 1 ≤ d₁ ∧ 1 ≤ d₂ ∧ d₁ * d₂ = d ∧
        Subgroup.HasIndex H.slice1 d₁ ∧ Subgroup.HasIndex H.slice2 d₂ := by
  letI := DP.groupInst (fun p hp => (hP p hp).2)
  intro H d hd hidx
  have h1 : ∀ (H₁ : Subgroup (AS2 S)) (m : Nat), 1 ≤ m → Subgroup.HasIndex H₁ m →
      ∃ e₁ : Nat, 1 ≤ e₁ ∧ (∀ x : AS2 S, H₁.mem (Group.pow x e₁)) ∧
      ∀ p : Nat, IsPrime p → p ∣ e₁ → S p = false := by
    intro H₁ m hm hidx₁
    obtain ⟨hcop, hpow⟩ := AS2.exponent_coprime_AS2 H₁ hm hidx₁
    exact ⟨m, hm, hpow, hcop.2⟩
  have h2 : ∀ y : DP P, ∃ e₂ : Nat, 1 ≤ e₂ ∧ Group.pow y e₂ = Group.one ∧
      ∀ p : Nat, IsPrime p → p ∣ e₂ → S p = true := by
    intro y
    obtain ⟨e₂, he₂1, hpow, hfac⟩ := DP.exists_order_in_S hP y
    refine ⟨e₂, he₂1, hpow, fun p hp hpd => ?_⟩
    cases hfac p hp hpd with
    | inl h2eq => rw [h2eq]; exact hS2
    | inr hPp => exact hPS p hPp
  have hsplit : H = H.slice1.prod H.slice2 :=
    Subgroup.subgroup_prod_eq_slices H hidx fun H₁ ⟨m, hm, hidx₁⟩ => by
      obtain ⟨e₁, he₁1, hpow₁, hfac₁⟩ := h1 H₁ m hm hidx₁
      refine ⟨e₁, he₁1, hpow₁, fun y => ?_⟩
      obtain ⟨e₂, he₂1, hpow₂, hfac₂⟩ := h2 y
      have hgcd : Nat.Coprime e₂ e₁ := by
        unfold Nat.Coprime
        cases h : Nat.gcd e₂ e₁ with
        | zero =>
          have := Nat.gcd_eq_zero_iff.mp h; omega
        | succ g =>
          cases g with
          | zero => rfl
          | succ g' =>
            obtain ⟨p, hp, hpg⟩ := exists_prime_dvd (g' + 2) (by omega)
            have hp2 : p ∣ e₂ := Nat.dvd_trans hpg (h ▸ Nat.gcd_dvd_left e₂ e₁)
            have hp1 : p ∣ e₁ := Nat.dvd_trans hpg (h ▸ Nat.gcd_dvd_right e₂ e₁)
            have hf := hfac₁ p hp hp1
            have ht := hfac₂ p hp hp2
            rw [ht] at hf; cases hf
      exact ⟨e₂, he₂1, hpow₂, hgcd⟩
  obtain ⟨⟨d₁, hd₁, _, hidx₁⟩, ⟨d₂, hd₂, _, hidx₂⟩⟩ := Subgroup.hasIndex_le_of_inj_coset H hidx
  have hmul : d₁ * d₂ = d := Subgroup.hasIndex_unique (Subgroup.hasIndex_prod hidx₁ hidx₂) (hsplit ▸ hidx)
  exact ⟨hsplit, d₁, d₂, hd₁, hd₂, hmul, hidx₁, hidx₂⟩

theorem isSubgroupCount_prod {P S : Nat → Bool}
    (hP : ∀ p, P p = true → IsPrime p ∧ 3 ≤ p)
    (hS2 : S 2 = true) (hPS : ∀ p, P p = true → S p = true) (k : Nat) :
    letI := DP.groupInst (fun p hp => (hP p hp).2)
    IsSubgroupCount (AS2 S × DP P) k (prodSubgroupCount P S k) := by
  letI := DP.groupInst (fun p hp => (hP p hp).2)
  rw [IsSubgroupCount, prodSubgroupCount, natSum_eq_finSumRec]
  let f : Fin k → Nat := fun j => DP.dpSubgroupCountAt P (j.val + 1) * as2Count S (k / (j.val + 1))
  have e2 : ∀ j : Fin k, Equiv {H₂ : Subgroup (DP P) // Subgroup.HasIndex H₂ (j.val + 1)} (Fin (DP.dpSubgroupCountAt P (j.val + 1))) :=
    fun j => Classical.choice (DP.dp_subgroup_equiv_at hP (j.val + 1) (Nat.zero_lt_succ j.val))
  have e1 : ∀ j : Fin k, Equiv {H₁ : Subgroup (AS2 S) // Subgroup.HasIndexLe H₁ (k / (j.val + 1))} (Fin (as2Count S (k / (j.val + 1)))) :=
    fun j => Classical.choice (isSubgroupCount_AS2 S (k / (j.val + 1)))
  have eProd : ∀ j : Fin k,
      Equiv ({H₂ : Subgroup (DP P) // Subgroup.HasIndex H₂ (j.val + 1)} ×
             {H₁ : Subgroup (AS2 S) // Subgroup.HasIndexLe H₁ (k / (j.val + 1))})
            (Fin (f j)) :=
    fun j => (Equiv.prodCongr (e2 j) (e1 j)).trans (Equiv.finProd _ _)
  let toSig : {H : Subgroup (AS2 S × DP P) // Subgroup.HasIndexLe H k} → Sigma (fun j : Fin k => Fin (f j)) :=
    fun ⟨H, hle⟩ =>
      let d := Classical.choose hle
      have hspec := Classical.choose_spec hle
      have hsp := split_prod_AS2_DP hP hS2 hPS H hspec.1 hspec.2.2
      let d₁ := Classical.choose hsp.2
      let hex1 := Classical.choose_spec hsp.2
      let d₂ := Classical.choose hex1
      have hspec2 := Classical.choose_spec hex1
      have hd_le_k : d ≤ k := hspec.2.1
      have hmul_eq : d₁ * d₂ = d := hspec2.2.2.1
      have hd₂_pos : 1 ≤ d₂ := hspec2.2.1
      have hd₂_le_k : d₂ ≤ k := by
        have : d₂ ≤ d₁ * d₂ := Nat.le_mul_of_pos_left d₂ hspec2.1
        omega
      let j : Fin k := ⟨d₂ - 1, by omega⟩
      have hj_eq : j.val + 1 = d₂ := by dsimp only [j]; omega
      have hd₁_le : d₁ ≤ k / (j.val + 1) := by
        rw [hj_eq]; exact (Nat.le_div_iff_mul_le hd₂_pos).mpr (by omega)
      ⟨j, (eProd j).toFun (⟨H.slice2, hj_eq.symm ▸ hspec2.2.2.2.2⟩,
                           ⟨H.slice1, ⟨d₁, hspec2.1, hd₁_le, hspec2.2.2.2.1⟩⟩)⟩
  let fromSig : Sigma (fun j : Fin k => Fin (f j)) → {H : Subgroup (AS2 S × DP P) // Subgroup.HasIndexLe H k} :=
    fun ⟨j, idx⟩ =>
      let pair := (eProd j).invFun idx
      let H₂ := pair.1.val
      let H₁ := pair.2.val
      have hle₁ := pair.2.property
      let d₁ := Classical.choose hle₁
      have hspec₁ := Classical.choose_spec hle₁
      have hmul_le : d₁ * (j.val + 1) ≤ k := by
        calc d₁ * (j.val + 1) ≤ (k / (j.val + 1)) * (j.val + 1) := Nat.mul_le_mul_right _ hspec₁.2.1
          _ ≤ k := by rw [Nat.mul_comm]; exact Nat.mul_div_le k (j.val + 1)
      ⟨H₁.prod H₂, ⟨d₁ * (j.val + 1), Nat.mul_pos hspec₁.1 (Nat.zero_lt_succ j.val), hmul_le,
                    Subgroup.hasIndex_prod hspec₁.2.2 pair.1.property⟩⟩
  have hslice_prod1 : ∀ (H₁ : Subgroup (AS2 S)) (H₂ : Subgroup (DP P)), (H₁.prod H₂).slice1 = H₁ := by
    intro H₁ H₂; apply Subgroup.ext; intro x
    exact ⟨fun h => h.1, fun h => ⟨h, H₂.one_mem⟩⟩
  have hslice_prod2 : ∀ (H₁ : Subgroup (AS2 S)) (H₂ : Subgroup (DP P)), (H₁.prod H₂).slice2 = H₂ := by
    intro H₁ H₂; apply Subgroup.ext; intro y
    exact ⟨fun h => h.2, fun h => ⟨H₁.one_mem, h⟩⟩
  have eMain : Equiv {H : Subgroup (AS2 S × DP P) // Subgroup.HasIndexLe H k} (Sigma (fun j : Fin k => Fin (f j))) := {
    toFun := toSig
    invFun := fromSig
    left_inv := fun ⟨H, hle⟩ => by
      apply Subtype.ext
      dsimp only [toSig, fromSig]
      let d := Classical.choose hle
      have hspec := Classical.choose_spec hle
      have hsp := split_prod_AS2_DP hP hS2 hPS H hspec.1 hspec.2.2
      let d₁ := Classical.choose hsp.2
      let hex1 := Classical.choose_spec hsp.2
      let d₂ := Classical.choose hex1
      have hspec2 := Classical.choose_spec hex1
      have hd_le_k : d ≤ k := hspec.2.1
      have hmul_eq : d₁ * d₂ = d := hspec2.2.2.1
      have hd₂_pos : 1 ≤ d₂ := hspec2.2.1
      let j : Fin k := ⟨d₂ - 1, by
        have : d₂ ≤ d₁ * d₂ := Nat.le_mul_of_pos_left d₂ hspec2.1
        omega⟩
      have hj_eq : j.val + 1 = d₂ := by dsimp only [j]; omega
      have hd₁_le : d₁ ≤ k / (j.val + 1) := by
        rw [hj_eq]; exact (Nat.le_div_iff_mul_le hd₂_pos).mpr (by omega)
      have hinv := (eProd j).left_inv
        (⟨H.slice2, hj_eq.symm ▸ hspec2.2.2.2.2⟩, ⟨H.slice1, ⟨d₁, hspec2.1, hd₁_le, hspec2.2.2.2.1⟩⟩)
      rw [hinv]
      exact hsp.1.symm
    right_inv := fun ⟨j, idx⟩ => by
      have h_toSig : ∀ (H₁ : Subgroup (AS2 S)) (H₂ : Subgroup (DP P))
          (hidx₂ : Subgroup.HasIndex H₂ (j.val + 1))
          (hle₁ : Subgroup.HasIndexLe H₁ (k / (j.val + 1)))
          (hleP : Subgroup.HasIndexLe (H₁.prod H₂) k),
          toSig ⟨H₁.prod H₂, hleP⟩ = ⟨j, (eProd j).toFun (⟨H₂, hidx₂⟩, ⟨H₁, hle₁⟩)⟩ := by
        intro H₁ H₂ hidx₂ hle₁ hleP
        dsimp only [toSig]
        let d := Classical.choose hleP
        have hspec := Classical.choose_spec hleP
        have hsp := split_prod_AS2_DP hP hS2 hPS (H₁.prod H₂) hspec.1 hspec.2.2
        let d₁ := Classical.choose hsp.2
        let hex1 := Classical.choose_spec hsp.2
        let d₂ := Classical.choose hex1
        have hspec2 := Classical.choose_spec hex1
        have hidx₂' : Subgroup.HasIndex H₂ d₂ := by
          rw [← hslice_prod2 H₁ H₂]; exact hspec2.2.2.2.2
        have hd₂_eq : d₂ = j.val + 1 := Subgroup.hasIndex_unique hidx₂' hidx₂
        have hj_eq : (⟨d₂ - 1, by have := Nat.le_mul_of_pos_left d₂ hspec2.1; omega⟩ : Fin k) = j :=
          Fin.ext (by change d₂ - 1 = j.val; omega)
        refine Sigma.ext hj_eq ?_
        have hsub : ∀ (j' : Fin k) (heq : j' = j)
            (p₂ : Subgroup.HasIndex (H₁.prod H₂).slice2 (j'.val + 1))
            (p₁ : Subgroup.HasIndexLe (H₁.prod H₂).slice1 (k / (j'.val + 1))),
            HEq ((eProd j').toFun (⟨(H₁.prod H₂).slice2, p₂⟩, ⟨(H₁.prod H₂).slice1, p₁⟩))
                ((eProd j).toFun (⟨H₂, hidx₂⟩, ⟨H₁, hle₁⟩)) := by
          intro j' heq p₂ p₁; subst heq
          have hpair : ((⟨(H₁.prod H₂).slice2, p₂⟩, ⟨(H₁.prod H₂).slice1, p₁⟩) :
                        {H₂ : Subgroup (DP P) // Subgroup.HasIndex H₂ (j'.val + 1)} ×
                        {H₁ : Subgroup (AS2 S) // Subgroup.HasIndexLe H₁ (k / (j'.val + 1))}) =
                       (⟨H₂, hidx₂⟩, ⟨H₁, hle₁⟩) := by
            apply Prod.ext <;> apply Subtype.ext
            · exact hslice_prod2 H₁ H₂
            · exact hslice_prod1 H₁ H₂
          rw [hpair]
        exact hsub _ hj_eq _ _
      let pair := (eProd j).invFun idx
      have hfrom : fromSig ⟨j, idx⟩ =
          ⟨pair.2.val.prod pair.1.val,
            ⟨Classical.choose pair.2.property * (j.val + 1),
             Nat.mul_pos (Classical.choose_spec pair.2.property).1 (Nat.zero_lt_succ j.val),
             by have h1 := (Classical.choose_spec pair.2.property).2.1
                calc Classical.choose pair.2.property * (j.val + 1)
                    ≤ (k / (j.val + 1)) * (j.val + 1) := Nat.mul_le_mul_right _ h1
                  _ ≤ k := by rw [Nat.mul_comm]; exact Nat.mul_div_le k (j.val + 1),
             Subgroup.hasIndex_prod (Classical.choose_spec pair.2.property).2.2 pair.1.property⟩⟩ := rfl
      rw [hfrom]
      have hres := h_toSig pair.2.val pair.1.val pair.1.property pair.2.property
        ⟨Classical.choose pair.2.property * (j.val + 1),
         Nat.mul_pos (Classical.choose_spec pair.2.property).1 (Nat.zero_lt_succ j.val),
         by have h1 := (Classical.choose_spec pair.2.property).2.1
            calc Classical.choose pair.2.property * (j.val + 1)
                ≤ (k / (j.val + 1)) * (j.val + 1) := Nat.mul_le_mul_right _ h1
              _ ≤ k := by rw [Nat.mul_comm]; exact Nat.mul_div_le k (j.val + 1),
         Subgroup.hasIndex_prod (Classical.choose_spec pair.2.property).2.2 pair.1.property⟩
      rw [hres]
      have hrt : (eProd j).toFun (pair.1, pair.2) = idx := (eProd j).right_inv idx
      exact congrArg (Sigma.mk j) hrt
  }
  exact ⟨eMain.trans (Equiv.sigmaFinEquiv k f)⟩

theorem isNormalSubgroupCount_prod {P S : Nat → Bool}
    (hP : ∀ p, P p = true → IsPrime p ∧ 3 ≤ p)
    (hS2 : S 2 = true) (hPS : ∀ p, P p = true → S p = true) (k : Nat) :
    letI := DP.groupInst (fun p hp => (hP p hp).2)
    IsNormalSubgroupCount (AS2 S × DP P) k (prodNormalCount P S k) := by
  letI := DP.groupInst (fun p hp => (hP p hp).2)
  rw [IsNormalSubgroupCount, prodNormalCount, natSum_eq_finSumRec]
  let f : Fin k → Nat := fun j => DP.dpNormalCountAt P (j.val + 1) * as2Count S (k / (j.val + 1))
  have e2 : ∀ j : Fin k, Equiv {H₂ : Subgroup (DP P) // H₂.IsNormal ∧ Subgroup.HasIndex H₂ (j.val + 1)} (Fin (DP.dpNormalCountAt P (j.val + 1))) :=
    fun j => Classical.choice (DP.dp_normal_equiv_at hP (j.val + 1) (Nat.zero_lt_succ j.val))
  have e1 : ∀ j : Fin k, Equiv {H₁ : Subgroup (AS2 S) // Subgroup.HasIndexLe H₁ (k / (j.val + 1))} (Fin (as2Count S (k / (j.val + 1)))) :=
    fun j => Classical.choice (isSubgroupCount_AS2 S (k / (j.val + 1)))
  have eProd : ∀ j : Fin k,
      Equiv ({H₂ : Subgroup (DP P) // H₂.IsNormal ∧ Subgroup.HasIndex H₂ (j.val + 1)} ×
             {H₁ : Subgroup (AS2 S) // Subgroup.HasIndexLe H₁ (k / (j.val + 1))})
            (Fin (f j)) :=
    fun j => (Equiv.prodCongr (e2 j) (e1 j)).trans (Equiv.finProd _ _)
  have hslice_prod1 : ∀ (H₁ : Subgroup (AS2 S)) (H₂ : Subgroup (DP P)), (H₁.prod H₂).slice1 = H₁ := by
    intro H₁ H₂; apply Subgroup.ext; intro x
    exact ⟨fun h => h.1, fun h => ⟨h, H₂.one_mem⟩⟩
  have hslice_prod2 : ∀ (H₁ : Subgroup (AS2 S)) (H₂ : Subgroup (DP P)), (H₁.prod H₂).slice2 = H₂ := by
    intro H₁ H₂; apply Subgroup.ext; intro y
    exact ⟨fun h => h.2, fun h => ⟨H₁.one_mem, h⟩⟩
  let toSig : {H : Subgroup (AS2 S × DP P) // H.IsNormal ∧ Subgroup.HasIndexLe H k} → Sigma (fun j : Fin k => Fin (f j)) :=
    fun ⟨H, hN, hle⟩ =>
      let d := Classical.choose hle
      have hspec := Classical.choose_spec hle
      have hsp := split_prod_AS2_DP hP hS2 hPS H hspec.1 hspec.2.2
      let d₁ := Classical.choose hsp.2
      let hex1 := Classical.choose_spec hsp.2
      let d₂ := Classical.choose hex1
      have hspec2 := Classical.choose_spec hex1
      have hd_le_k : d ≤ k := hspec.2.1
      have hmul_eq : d₁ * d₂ = d := hspec2.2.2.1
      have hd₂_pos : 1 ≤ d₂ := hspec2.2.1
      have hN₂ : H.slice2.IsNormal :=
        ((Subgroup.isNormal_prod_iff H.slice1 H.slice2).mp (hsp.1 ▸ hN)).2
      let j : Fin k := ⟨d₂ - 1, by have : d₂ ≤ d₁ * d₂ := Nat.le_mul_of_pos_left d₂ hspec2.1; omega⟩
      have hj_eq : j.val + 1 = d₂ := by dsimp only [j]; omega
      have hd₁_le : d₁ ≤ k / (j.val + 1) := by
        rw [hj_eq]; exact (Nat.le_div_iff_mul_le hd₂_pos).mpr (by omega)
      ⟨j, (eProd j).toFun (⟨H.slice2, hN₂, hj_eq.symm ▸ hspec2.2.2.2.2⟩,
                           ⟨H.slice1, ⟨d₁, hspec2.1, hd₁_le, hspec2.2.2.2.1⟩⟩)⟩
  let fromSig : Sigma (fun j : Fin k => Fin (f j)) → {H : Subgroup (AS2 S × DP P) // H.IsNormal ∧ Subgroup.HasIndexLe H k} :=
    fun ⟨j, idx⟩ =>
      let pair := (eProd j).invFun idx
      let H₂ := pair.1.val
      let H₁ := pair.2.val
      have hle₁ := pair.2.property
      let d₁ := Classical.choose hle₁
      have hspec₁ := Classical.choose_spec hle₁
      have hmul_le : d₁ * (j.val + 1) ≤ k := by
        calc d₁ * (j.val + 1) ≤ (k / (j.val + 1)) * (j.val + 1) := Nat.mul_le_mul_right _ hspec₁.2.1
          _ ≤ k := by rw [Nat.mul_comm]; exact Nat.mul_div_le k (j.val + 1)
      have hN : (H₁.prod H₂).IsNormal :=
        (Subgroup.isNormal_prod_iff H₁ H₂).mpr ⟨AS2.all_normal H₁, pair.1.property.1⟩
      ⟨H₁.prod H₂, hN, ⟨d₁ * (j.val + 1), Nat.mul_pos hspec₁.1 (Nat.zero_lt_succ j.val), hmul_le,
                        Subgroup.hasIndex_prod hspec₁.2.2 pair.1.property.2⟩⟩
  have eMain : Equiv {H : Subgroup (AS2 S × DP P) // H.IsNormal ∧ Subgroup.HasIndexLe H k} (Sigma (fun j : Fin k => Fin (f j))) := {
    toFun := toSig
    invFun := fromSig
    left_inv := fun ⟨H, hN, hle⟩ => by
      apply Subtype.ext
      dsimp only [toSig, fromSig]
      let d := Classical.choose hle
      have hspec := Classical.choose_spec hle
      have hsp := split_prod_AS2_DP hP hS2 hPS H hspec.1 hspec.2.2
      let d₁ := Classical.choose hsp.2
      let hex1 := Classical.choose_spec hsp.2
      let d₂ := Classical.choose hex1
      have hspec2 := Classical.choose_spec hex1
      have hd_le_k : d ≤ k := hspec.2.1
      have hmul_eq : d₁ * d₂ = d := hspec2.2.2.1
      have hd₂_pos : 1 ≤ d₂ := hspec2.2.1
      have hN₂ : H.slice2.IsNormal :=
        ((Subgroup.isNormal_prod_iff H.slice1 H.slice2).mp (hsp.1 ▸ hN)).2
      let j : Fin k := ⟨d₂ - 1, by have : d₂ ≤ d₁ * d₂ := Nat.le_mul_of_pos_left d₂ hspec2.1; omega⟩
      have hj_eq : j.val + 1 = d₂ := by dsimp only [j]; omega
      have hd₁_le : d₁ ≤ k / (j.val + 1) := by
        rw [hj_eq]; exact (Nat.le_div_iff_mul_le hd₂_pos).mpr (by omega)
      have hinv := (eProd j).left_inv
        (⟨H.slice2, hN₂, hj_eq.symm ▸ hspec2.2.2.2.2⟩, ⟨H.slice1, ⟨d₁, hspec2.1, hd₁_le, hspec2.2.2.2.1⟩⟩)
      rw [hinv]
      exact hsp.1.symm
    right_inv := fun ⟨j, idx⟩ => by
      have h_toSig : ∀ (H₁ : Subgroup (AS2 S)) (H₂ : Subgroup (DP P))
          (hN₂ : H₂.IsNormal) (hidx₂ : Subgroup.HasIndex H₂ (j.val + 1))
          (hle₁ : Subgroup.HasIndexLe H₁ (k / (j.val + 1)))
          (hNP : (H₁.prod H₂).IsNormal)
          (hleP : Subgroup.HasIndexLe (H₁.prod H₂) k),
          toSig ⟨H₁.prod H₂, hNP, hleP⟩ = ⟨j, (eProd j).toFun (⟨H₂, hN₂, hidx₂⟩, ⟨H₁, hle₁⟩)⟩ := by
        intro H₁ H₂ hN₂ hidx₂ hle₁ hNP hleP
        dsimp only [toSig]
        let d := Classical.choose hleP
        have hspec := Classical.choose_spec hleP
        have hsp := split_prod_AS2_DP hP hS2 hPS (H₁.prod H₂) hspec.1 hspec.2.2
        let d₁ := Classical.choose hsp.2
        let hex1 := Classical.choose_spec hsp.2
        let d₂ := Classical.choose hex1
        have hspec2 := Classical.choose_spec hex1
        have hidx₂' : Subgroup.HasIndex H₂ d₂ := by
          rw [← hslice_prod2 H₁ H₂]; exact hspec2.2.2.2.2
        have hd₂_eq : d₂ = j.val + 1 := Subgroup.hasIndex_unique hidx₂' hidx₂
        have hj_eq : (⟨d₂ - 1, by have := Nat.le_mul_of_pos_left d₂ hspec2.1; omega⟩ : Fin k) = j :=
          Fin.ext (by change d₂ - 1 = j.val; omega)
        refine Sigma.ext hj_eq ?_
        have hsub : ∀ (j' : Fin k) (heq : j' = j)
            (pN₂ : (H₁.prod H₂).slice2.IsNormal)
            (p₂ : Subgroup.HasIndex (H₁.prod H₂).slice2 (j'.val + 1))
            (p₁ : Subgroup.HasIndexLe (H₁.prod H₂).slice1 (k / (j'.val + 1))),
            HEq ((eProd j').toFun (⟨(H₁.prod H₂).slice2, pN₂, p₂⟩, ⟨(H₁.prod H₂).slice1, p₁⟩))
                ((eProd j).toFun (⟨H₂, hN₂, hidx₂⟩, ⟨H₁, hle₁⟩)) := by
          intro j' heq pN₂ p₂ p₁; subst heq
          have hpair : ((⟨(H₁.prod H₂).slice2, pN₂, p₂⟩, ⟨(H₁.prod H₂).slice1, p₁⟩) :
                        {H₂ : Subgroup (DP P) // H₂.IsNormal ∧ Subgroup.HasIndex H₂ (j'.val + 1)} ×
                        {H₁ : Subgroup (AS2 S) // Subgroup.HasIndexLe H₁ (k / (j'.val + 1))}) =
                       (⟨H₂, hN₂, hidx₂⟩, ⟨H₁, hle₁⟩) := by
            apply Prod.ext <;> apply Subtype.ext
            · exact hslice_prod2 H₁ H₂
            · exact hslice_prod1 H₁ H₂
          rw [hpair]
        have hjd₂ : (⟨d₂ - 1, by have := Nat.le_mul_of_pos_left d₂ hspec2.1; omega⟩ : Fin k).val + 1 = d₂ := by dsimp; have := hspec2.2.1; omega
        exact hsub _ hj_eq ((Subgroup.isNormal_prod_iff _ _).mp (hsp.1 ▸ hNP)).2 (hjd₂.symm ▸ hspec2.2.2.2.2) _
      let pair := (eProd j).invFun idx
      have hfrom : fromSig ⟨j, idx⟩ =
          ⟨pair.2.val.prod pair.1.val,
            (Subgroup.isNormal_prod_iff pair.2.val pair.1.val).mpr ⟨AS2.all_normal _, pair.1.property.1⟩,
            ⟨Classical.choose pair.2.property * (j.val + 1),
             Nat.mul_pos (Classical.choose_spec pair.2.property).1 (Nat.zero_lt_succ j.val),
             by have h1 := (Classical.choose_spec pair.2.property).2.1
                calc Classical.choose pair.2.property * (j.val + 1)
                    ≤ (k / (j.val + 1)) * (j.val + 1) := Nat.mul_le_mul_right _ h1
                  _ ≤ k := by rw [Nat.mul_comm]; exact Nat.mul_div_le k (j.val + 1),
             Subgroup.hasIndex_prod (Classical.choose_spec pair.2.property).2.2 pair.1.property.2⟩⟩ := rfl
      rw [hfrom]
      have hres := h_toSig pair.2.val pair.1.val pair.1.property.1 pair.1.property.2 pair.2.property
        ((Subgroup.isNormal_prod_iff pair.2.val pair.1.val).mpr ⟨AS2.all_normal _, pair.1.property.1⟩)
        ⟨Classical.choose pair.2.property * (j.val + 1),
         Nat.mul_pos (Classical.choose_spec pair.2.property).1 (Nat.zero_lt_succ j.val),
         by have h1 := (Classical.choose_spec pair.2.property).2.1
            calc Classical.choose pair.2.property * (j.val + 1)
                ≤ (k / (j.val + 1)) * (j.val + 1) := Nat.mul_le_mul_right _ h1
              _ ≤ k := by rw [Nat.mul_comm]; exact Nat.mul_div_le k (j.val + 1),
         Subgroup.hasIndex_prod (Classical.choose_spec pair.2.property).2.2 pair.1.property.2⟩
      rw [hres]
      have hrt : (eProd j).toFun (pair.1, pair.2) = idx := (eProd j).right_inv idx
      exact congrArg (Sigma.mk j) hrt
  }
  exact ⟨eMain.trans (Equiv.sigmaFinEquiv k f)⟩

theorem as2Count_pos (S : Nat → Bool) {k : Nat} (hk : 1 ≤ k) : 1 ≤ as2Count S k := by
  induction k with
  | zero => omega
  | succ k ih =>
    change 1 ≤ as2Count S k + as2CountAt S (k + 1)
    cases k with
    | zero =>
      have h1 : as2CountAt S 1 = 1 := by
        unfold as2CountAt; simp [coprimeToS_one S, sigma1]
      change 1 ≤ as2Count S 0 + as2CountAt S 1
      rw [h1]; omega
    | succ k' =>
      have := ih (Nat.zero_lt_succ k')
      omega

theorem prodSubgroupCount_pos (P S : Nat → Bool) {k : Nat} (hk : 1 ≤ k) :
    1 ≤ prodSubgroupCount P S k := by
  unfold prodSubgroupCount
  have h1 : k = 1 + (k - 1) := by omega
  have hsp := natSum_split (fun j => DP.dpSubgroupCountAt P (j + 1) * as2Count S (k / (j + 1))) 1 (k - 1)
  rw [← h1] at hsp
  rw [hsp]
  have h0 : natSum (fun j => DP.dpSubgroupCountAt P (j + 1) * as2Count S (k / (j + 1))) 1 =
            DP.dpSubgroupCountAt P 1 * as2Count S (k / 1) := by simp [natSum]
  rw [h0, Nat.div_one]
  have hdp1 : DP.dpSubgroupCountAt P 1 = 1 := by simp [DP.dpSubgroupCountAt]
  rw [hdp1, Nat.one_mul]
  have := as2Count_pos S hk
  omega

/-! ### 2. Greedy Prime Indicator `P_α`, `S_α`, and Euler Product Sandwich -/

/-- Decidable indicator of the greedy prime set `greedyPrimeSet α`. -/
noncomputable def P_α (α : Real) (p : Nat) : Bool :=
  @ite _ (greedyPrimeSet α p) (Classical.propDecidable _) true false

/-- Localized prime set `S_α = {2} ∪ P_α`. -/
noncomputable def S_α (α : Real) (p : Nat) : Bool :=
  (p == 2) || P_α α p

theorem P_α_eq_true (α : Real) (p : Nat) : P_α α p = true ↔ greedyPrimeSet α p := by
  unfold P_α
  cases Classical.propDecidable (greedyPrimeSet α p) with
  | isTrue h => simp [h]
  | isFalse h => simp [h]

theorem P_α_spec (α : Real) (p : Nat) (h : P_α α p = true) : IsPrime p ∧ 3 ≤ p := by
  obtain ⟨n, rfl, _⟩ := (P_α_eq_true α p).mp h
  exact ⟨nthOddPrime_isPrime n, nthOddPrime_ge_three n⟩

theorem S_α_two (α : Real) : S_α α 2 = true := by simp [S_α]

theorem P_α_imp_S_α (α : Real) (p : Nat) (h : P_α α p = true) : S_α α p = true := by
  simp [S_α, h]

theorem S_α_spec (α : Real) (p : Nat) (h : S_α α p = true) : IsPrime p := by
  unfold S_α at h
  cases h2 : (p == 2) with
  | true =>
    have hp2 : p = 2 := by simpa using h2
    rw [hp2]; exact isPrime_two
  | false =>
    simp [h2] at h
    exact (P_α_spec α p h).1

/-- Helper: if `nthOddPrime n < m < nthOddPrime (n + 1)`, then `P_α α m = false`. -/
theorem P_α_false_between (α : Real) (n m : Nat)
    (h1 : nthOddPrime n < m) (h2 : m < nthOddPrime (n + 1)) : P_α α m = false := by
  cases h : P_α α m with
  | false => rfl
  | true =>
    obtain ⟨i, hi, _⟩ := (P_α_eq_true α m).mp h
    by_cases hle : i ≤ n
    · have := nthOddPrime_strictMono (m := i) (n := n)
      cases Nat.eq_or_lt_of_le hle with
      | inl hEq => rw [hEq] at hi; omega
      | inr hlt => have := nthOddPrime_strictMono hlt; omega
    · have hge : n + 1 ≤ i := by omega
      cases Nat.eq_or_lt_of_le hge with
      | inl hEq => rw [← hEq] at hi; omega
      | inr hlt => have := nthOddPrime_strictMono hlt; omega

theorem P_α_at_nthOddPrime (α : Real) (n : Nat) : P_α α (nthOddPrime n) = greedyChosen α n := by
  cases hc : greedyChosen α n with
  | true =>
    exact (P_α_eq_true α (nthOddPrime n)).mpr ⟨n, rfl, hc⟩
  | false =>
    cases hp : P_α α (nthOddPrime n) with
    | false => rfl
    | true =>
      obtain ⟨i, hi, hci⟩ := (P_α_eq_true α (nthOddPrime n)).mp hp
      have hin : i = n := by
        cases Nat.lt_trichotomy i n with
        | inl hlt => have := nthOddPrime_strictMono hlt; omega
        | inr hrest =>
          cases hrest with
          | inl hEq => exact hEq
          | inr hgt => have := nthOddPrime_strictMono hgt; omega
      rw [hin] at hci; rw [hci] at hc; cases hc

/-- Exact identity: `recipSumUpTo (S_α α) (nthOddPrime n) = 1 / 2 + greedyRecipSum α n`. -/
theorem recipSumUpTo_S_α_nthOddPrime (α : Real) : ∀ n : Nat,
    recipSumUpTo (S_α α) (nthOddPrime n) = (1 : QRat) / 2 + greedyRecipSum α n
  | 0 => by
    have h0 : nthOddPrime 0 = 3 := rfl
    rw [h0]
    have hS0 : S_α α 0 = false := by
      unfold S_α; simp only [Bool.or_eq_false_iff]
      refine ⟨by decide, ?_⟩
      cases h : P_α α 0 with | false => rfl | true => have := (P_α_spec α 0 h).2; omega
    have hS1 : S_α α 1 = false := by
      unfold S_α; simp only [Bool.or_eq_false_iff]
      refine ⟨by decide, ?_⟩
      cases h : P_α α 1 with | false => rfl | true => have := (P_α_spec α 1 h).2; omega
    have hS2 : S_α α 2 = true := S_α_two α
    change (((0 : QRat) + (if S_α α 0 && decide (1 ≤ 0) then 1 / QRat.ofNat 0 else 0)) +
            (if S_α α 1 && decide (1 ≤ 1) then 1 / QRat.ofNat 1 else 0)) +
           (if S_α α 2 && decide (1 ≤ 2) then 1 / QRat.ofNat 2 else 0) = (1 : QRat) / 2 + 0
    have hd12 : decide (1 ≤ 2) = true := by decide
    simp only [hS0, hS1, hS2, hd12, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
               QRat.add_zero, QRat.zero_add, QRat.ofNat_two]
  | n + 1 => by
    have ih := recipSumUpTo_S_α_nthOddPrime α n
    let p := nthOddPrime n
    let q := nthOddPrime (n + 1)
    have hp3 : 3 ≤ p := nthOddPrime_ge_three n
    have hpq : p + 1 ≤ q := nthOddPrime_strictMono (Nat.lt_succ_self n)
    -- Step from `p` to `p + 1`, then constant from `p + 1` to `q`!
    have hconst : ∀ k : Nat, p + 1 + k ≤ q →
        recipSumUpTo (S_α α) (p + 1 + k) = recipSumUpTo (S_α α) (p + 1) := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ihk =>
        intro hle
        have hstep : recipSumUpTo (S_α α) (p + 1 + (k + 1)) =
                     recipSumUpTo (S_α α) (p + 1 + k) +
                     if S_α α (p + 1 + k) && decide (1 ≤ p + 1 + k) then 1 / QRat.ofNat (p + 1 + k) else 0 := rfl
        rw [hstep, ihk (by omega)]
        have hPf := P_α_false_between α n (p + 1 + k) (by omega) (by omega)
        have hSf : S_α α (p + 1 + k) = false := by
          unfold S_α; rw [beq_false_of_ne (by omega), hPf]; rfl
        simp only [hSf, Bool.false_and, Bool.false_eq_true, ↓reduceIte, QRat.add_zero]
    have hq_eq : p + 1 + (q - (p + 1)) = q := by omega
    have hrec_q : recipSumUpTo (S_α α) q = recipSumUpTo (S_α α) (p + 1) := by
      rw [← hq_eq]; exact hconst (q - (p + 1)) (by omega)
    rw [hrec_q]
    have hSp : S_α α p = greedyChosen α n := by
      unfold S_α
      have hne2 : (p == 2) = false := beq_false_of_ne (by omega)
      rw [hne2, Bool.false_or, P_α_at_nthOddPrime α n]
    change recipSumUpTo (S_α α) p + (if S_α α p && decide (1 ≤ p) then 1 / QRat.ofNat p else 0) =
           (1 : QRat) / 2 + (greedyRecipSum α n + if greedyChosen α n then 1 / QRat.ofNat p else 0)
    rw [ih, hSp, QRat.add_assoc]
    have hp1 : decide (1 ≤ p) = true := decide_eq_true (by omega)
    rw [hp1, Bool.and_true]

/-- Reciprocal sum of `S_α` is uniformly bounded for `0 < α ≤ 1`. -/
theorem recipSumUpTo_S_α_bounded (α : Real) (h0 : Real.zero < α) (h1 : α ≤ Real.one) :
    ∃ B : QRat, ∀ n : Nat, recipSumUpTo (S_α α) n ≤ B := by
  obtain ⟨BX, _, hBX⟩ := greedyX_bounded α h0 h1
  refine ⟨1 + BX, fun n => ?_⟩
  have hle_p : n ≤ nthOddPrime n := by have := nthOddPrime_ge n; omega
  have h1' : recipSumUpTo (S_α α) n ≤ recipSumUpTo (S_α α) (nthOddPrime n) :=
    recipSumUpTo_mono (S_α α) hle_p
  rw [recipSumUpTo_S_α_nthOddPrime α n] at h1'
  have h2' : greedyRecipSum α n ≤ greedyX α n := by
    have h := greedyRecipSum_le_greedyX α n
    calc greedyRecipSum α n = 0 + greedyRecipSum α n := (QRat.zero_add _).symm
      _ ≤ 1 + greedyRecipSum α n := QRat.add_le_add_right QRat.zero_le_one _
      _ ≤ greedyX α n := h
  have hhalf_le1 : (1 : QRat) / 2 ≤ 1 := by
    rw [QRat.div_le_iff QRat.zero_lt_two, QRat.one_mul, ← QRat.ofNat_one, ← QRat.ofNat_two]
    exact QRat.ofNat_le_ofNat.mpr (by omega)
  exact QRat.le_trans h1' (QRat.add_le_add hhalf_le1 (QRat.le_trans h2' (hBX n)))

/-! ### 3. Euler Product Sandwich: `dpXSum`, `dpYSum` vs `greedyX`, `greedyY` -/

/-- Partial `1/m` sum over `P`-squarefree `m ∈ {1, ..., M}`. -/
def dpXSum (P : Nat → Bool) (M : Nat) : QRat :=
  qSum (fun j => if isPSqFreeBool P (j + 1) then (1 : QRat) / QRat.ofNat (j + 1) else 0) M

/-- Partial `1/m²` sum over `P`-squarefree `m ∈ {1, ..., M}`. -/
def dpYSum (P : Nat → Bool) (M : Nat) : QRat :=
  qSum (fun j => if isPSqFreeBool P (j + 1) then (1 : QRat) / QRat.ofNat ((j + 1) * (j + 1)) else 0) M

theorem dpXSum_mono (P : Nat → Bool) {a b : Nat} (h : a ≤ b) : dpXSum P a ≤ dpXSum P b := by
  unfold dpXSum; apply qSum_mono_len _ h; intro j
  split
  · exact QRat.le_of_lt (QRat.div_pos QRat.zero_lt_one (QRat.ofNat_pos (Nat.zero_lt_succ j)))
  · exact QRat.le_refl 0

theorem dpYSum_mono (P : Nat → Bool) {a b : Nat} (h : a ≤ b) : dpYSum P a ≤ dpYSum P b := by
  unfold dpYSum; apply qSum_mono_len _ h; intro j
  split
  · exact QRat.le_of_lt (QRat.div_pos QRat.zero_lt_one
      (QRat.ofNat_pos (Nat.mul_pos (Nat.zero_lt_succ j) (Nat.zero_lt_succ j))))
  · exact QRat.le_refl 0

theorem dpXSum_ge_one (P : Nat → Bool) {M : Nat} (hM : 1 ≤ M) : (1 : QRat) ≤ dpXSum P M := by
  have h1 : dpXSum P 1 = 1 := by
    change (0 : QRat) + (if isPSqFreeBool P 1 then (1 : QRat) / QRat.ofNat 1 else 0) = 1
    have hsq : isPSqFreeBool P 1 = true := (isPSqFreeBool_eq_true P 1).mpr ⟨Nat.le_refl 1, fun _ hp hd => by
      have := Nat.le_of_dvd (by omega) hd; have := hp.1; omega, fun _ hp hd => by
      have := Nat.le_of_dvd (by omega) hd; have := hp.1; have := Nat.mul_le_mul hp.1 hp.1; omega⟩
    simp only [hsq, ↓reduceIte, QRat.zero_add, QRat.ofNat_one]
    exact QRat.div_self (QRat.ne_zero_of_pos QRat.zero_lt_one)
  rw [← h1]; exact dpXSum_mono P hM

theorem dpYSum_ge_one (P : Nat → Bool) {M : Nat} (hM : 1 ≤ M) : (1 : QRat) ≤ dpYSum P M := by
  have h1 : dpYSum P 1 = 1 := by
    change (0 : QRat) + (if isPSqFreeBool P 1 then (1 : QRat) / QRat.ofNat (1 * 1) else 0) = 1
    have hsq : isPSqFreeBool P 1 = true := (isPSqFreeBool_eq_true P 1).mpr ⟨Nat.le_refl 1, fun _ hp hd => by
      have := Nat.le_of_dvd (by omega) hd; have := hp.1; omega, fun _ hp hd => by
      have := Nat.le_of_dvd (by omega) hd; have := hp.1; have := Nat.mul_le_mul hp.1 hp.1; omega⟩
    simp only [hsq, ↓reduceIte, QRat.zero_add, Nat.mul_one, QRat.ofNat_one]
    exact QRat.div_self (QRat.ne_zero_of_pos QRat.zero_lt_one)
  rw [← h1]; exact dpYSum_mono P hM

/-- Prefix of `P_α` containing only primes `< nthOddPrime n`. -/
noncomputable def greedyPrefixP (α : Real) (n : Nat) (p : Nat) : Bool :=
  P_α α p && decide (p < nthOddPrime n)

/-- Product of all chosen primes `< nthOddPrime n`. -/
noncomputable def prodChosen (α : Real) : Nat → Nat
  | 0 => 1
  | n + 1 => if greedyChosen α n then nthOddPrime n * prodChosen α n else prodChosen α n

theorem prodChosen_pos (α : Real) : ∀ n, 1 ≤ prodChosen α n
  | 0 => Nat.le_refl 1
  | n + 1 => by
    unfold prodChosen
    split
    · exact Nat.mul_pos (by have := nthOddPrime_ge_three n; omega) (prodChosen_pos α n)
    · exact prodChosen_pos α n

theorem dvd_prodChosen_of_prefix (α : Real) : ∀ (n m : Nat),
    IsPSqFree (greedyPrefixP α n) m → m ∣ prodChosen α n
  | 0, m, hm => by
    have hm1 : m = 1 := by
      cases Nat.eq_or_lt_of_le hm.1 with
      | inl hEq => exact hEq.symm
      | inr hgt =>
        obtain ⟨p, hp, hpm⟩ := exists_prime_dvd m hgt
        have hpre := hm.2.1 p hp hpm
        simp only [greedyPrefixP, Bool.and_eq_true, decide_eq_true_eq] at hpre
        have h3 := (P_α_spec α p hpre.1).2
        have h0 : nthOddPrime 0 = 3 := rfl
        omega
    rw [hm1]; exact Nat.one_dvd _
  | n + 1, m, hm => by
    let p := nthOddPrime n
    have hp : IsPrime p := nthOddPrime_isPrime n
    have hstep : prodChosen α (n + 1) = if greedyChosen α n then p * prodChosen α n else prodChosen α n := rfl
    rw [hstep]
    by_cases hpm : p ∣ m
    · -- Then `greedyPrefixP α (n + 1) p = true`, hence `greedyChosen α n = true`, and `m / p` is `greedyPrefixP α n`-sqfree!
      have hpre_p := hm.2.1 p hp hpm
      have hch : greedyChosen α n = true := by
        simp only [greedyPrefixP, Bool.and_eq_true] at hpre_p
        rw [P_α_at_nthOddPrime α n] at hpre_p; exact hpre_p.1
      simp only [hch, ↓reduceIte]
      obtain ⟨r, hr⟩ := hpm
      have hr1 : 1 ≤ r := by cases r with | zero => have := hm.1; simp at hr; omega | succ _ => exact Nat.zero_lt_succ _
      have hr_sq : IsPSqFree (greedyPrefixP α n) r := by
        refine ⟨hr1, fun q hq hqr => ?_, fun q hq hq2 => hm.2.2 q hq (Nat.dvd_trans hq2 ⟨p, by rw [Nat.mul_comm]; exact hr⟩)⟩
        have hqm : q ∣ m := Nat.dvd_trans hqr ⟨p, by rw [Nat.mul_comm]; exact hr⟩
        have hq1 := hm.2.1 q hq hqm
        have hq_ne_p : q ≠ p := by
          intro hEq; subst hEq
          have hp2 : p * p ∣ m := by
            obtain ⟨t, ht⟩ := hqr; exact ⟨t, by rw [hr, ht, Nat.mul_assoc]⟩
          exact hm.2.2 p hp hp2
        simp only [greedyPrefixP, Bool.and_eq_true, decide_eq_true_eq] at hq1 ⊢
        refine ⟨hq1.1, ?_⟩
        by_cases hgt : p < q
        · have hf := P_α_false_between α n q hgt hq1.2
          rw [hf] at hq1; cases hq1.1
        · omega
      rw [hr]
      exact Nat.mul_dvd_mul_left p (dvd_prodChosen_of_prefix α n r hr_sq)
    · -- `¬(p ∣ m)`, so `m` is already `greedyPrefixP α n`-sqfree!
      have hm_n : IsPSqFree (greedyPrefixP α n) m := by
        refine ⟨hm.1, fun q hq hqm => ?_, hm.2.2⟩
        have hq1 := hm.2.1 q hq hqm
        have hq_ne_p : q ≠ p := fun hEq => hpm (hEq ▸ hqm)
        simp only [greedyPrefixP, Bool.and_eq_true, decide_eq_true_eq] at hq1 ⊢
        refine ⟨hq1.1, ?_⟩
        by_cases hgt : p < q
        · have hf := P_α_false_between α n q hgt hq1.2
          rw [hf] at hq1; cases hq1.1
        · omega
      have hd := dvd_prodChosen_of_prefix α n m hm_n
      split
      · exact Nat.dvd_mul_left_of_dvd hd p
      · exact hd

theorem le_prodChosen_of_prefix (α : Real) {n m : Nat} (hm : IsPSqFree (greedyPrefixP α n) m) :
    m ≤ prodChosen α n :=
  Nat.le_of_dvd (prodChosen_pos α n) (dvd_prodChosen_of_prefix α n m hm)

/-- Helper for Euler factor step: summing `g (j + 1)` over `j < M` where `p ∣ (j + 1)` equals
    summing `g (p * (r + 1))` over `r < M / p`. -/
theorem qSum_multiples (p : Nat) (hp : 1 ≤ p) (g : Nat → QRat) : ∀ M : Nat,
    qSum (fun j => if p ∣ (j + 1) then g (j + 1) else 0) M =
    qSum (fun r => g (p * (r + 1))) (M / p)
  | 0 => by simp [qSum, Nat.zero_div]
  | M + 1 => by
    have hstep : qSum (fun j => if p ∣ (j + 1) then g (j + 1) else 0) (M + 1) =
                 qSum (fun j => if p ∣ (j + 1) then g (j + 1) else 0) M +
                 if p ∣ (M + 1) then g (M + 1) else 0 := rfl
    rw [hstep, qSum_multiples p hp g M]
    by_cases hdvd : p ∣ (M + 1)
    · simp only [hdvd, ↓reduceIte]
      obtain ⟨q, hq⟩ := hdvd
      have hq1 : 1 ≤ q := by cases q with | zero => simp at hq | succ _ => exact Nat.zero_lt_succ _
      have hdiv1 : (M + 1) / p = q := by rw [hq, Nat.mul_div_cancel_left q hp]
      have hdiv0 : M / p = q - 1 := by
        have hlt : p * (q - 1) ≤ M := by
          have : p * (q - 1) + p = p * q := by
            have : q - 1 + 1 = q := by omega
            rw [← Nat.mul_add_one, this]
          omega
        have h1 : q - 1 ≤ M / p := (Nat.le_div_iff_mul_le hp).mpr (by rw [Nat.mul_comm]; exact hlt)
        have h2 : M / p < q := (Nat.div_lt_iff_lt_mul hp).mpr (by rw [Nat.mul_comm]; omega)
        omega
      rw [hdiv1, hdiv0]
      have hq_eq : q = (q - 1) + 1 := by omega
      conv => rhs; rw [hq_eq]
      change qSum (fun r => g (p * (r + 1))) (q - 1) + g (M + 1) =
             qSum (fun r => g (p * (r + 1))) (q - 1) + g (p * ((q - 1) + 1))
      rw [← hq_eq, ← hq]
    · simp only [hdvd, ↓reduceIte, QRat.add_zero]
      have hdiv_eq : (M + 1) / p = M / p := by
        have h1 : p * (M / p) + M % p = M := Nat.div_add_mod M p
        have hlt : M % p < p := Nat.mod_lt M hp
        have hlt2 : M % p + 1 < p := Classical.byContradiction fun hge => by
          have heq : M % p + 1 = p := by omega
          exact hdvd ⟨M / p + 1, by rw [Nat.mul_add_one]; omega⟩
        have h3 : M / p ≤ (M + 1) / p := Nat.div_le_div_right (by omega)
        have h4 : (M + 1) / p < M / p + 1 := (Nat.div_lt_iff_lt_mul hp).mpr (by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega)
        omega
      rw [hdiv_eq]

/-- Euler product identity for `greedyPrefixP α n` on both `1/m` and `1/m²`. -/
theorem dpSum_prefix_eq (α : Real) : ∀ (n M : Nat), prodChosen α n ≤ M →
    dpXSum (greedyPrefixP α n) M = greedyX α n ∧
    dpYSum (greedyPrefixP α n) M = greedyY α n
  | 0, M, hM => by
    have hM1 : 1 ≤ M := hM
    have hM_split : M = 1 + (M - 1) := by omega
    have hfalse_gt1 : ∀ m, 2 ≤ m → isPSqFreeBool (greedyPrefixP α 0) m = false := by
      intro m hm
      cases hb : isPSqFreeBool (greedyPrefixP α 0) m with
      | false => rfl
      | true =>
        have hle := le_prodChosen_of_prefix α ((isPSqFreeBool_eq_true _ _).mp hb)
        change m ≤ 1 at hle; omega
    constructor
    · unfold dpXSum
      rw [hM_split, qSum_split]
      have hhead : qSum (fun j => if isPSqFreeBool (greedyPrefixP α 0) (j + 1) then (1 : QRat) / QRat.ofNat (j + 1) else 0) 1 = 1 := by
        have h1 : isPSqFreeBool (greedyPrefixP α 0) 1 = true :=
          (isPSqFreeBool_eq_true _ 1).mpr ⟨Nat.le_refl 1, fun _ hp hd => by have := Nat.le_of_dvd (by omega) hd; have := hp.1; omega, fun _ hp hd => by have := Nat.le_of_dvd (by omega) hd; have := Nat.mul_le_mul hp.1 hp.1; omega⟩
        change (0 : QRat) + (if isPSqFreeBool (greedyPrefixP α 0) 1 then (1 : QRat) / QRat.ofNat 1 else 0) = 1
        simp only [h1, ↓reduceIte, QRat.zero_add, QRat.ofNat_one]
        exact QRat.div_self (QRat.ne_zero_of_pos QRat.zero_lt_one)
      have htail : qSum (fun i => if isPSqFreeBool (greedyPrefixP α 0) (1 + i + 1) then (1 : QRat) / QRat.ofNat (1 + i + 1) else 0) (M - 1) = 0 := by
        have hz : qSum (fun i => if isPSqFreeBool (greedyPrefixP α 0) (1 + i + 1) then (1 : QRat) / QRat.ofNat (1 + i + 1) else 0) (M - 1) =
                  qSum (fun _ => (0 : QRat)) (M - 1) :=
          qSum_congr (fun i _ => by rw [hfalse_gt1 (1 + i + 1) (by omega)]; rfl)
        rw [hz, qSum_const, QRat.mul_zero]
      rw [hhead, htail, QRat.add_zero]; rfl
    · unfold dpYSum
      rw [hM_split, qSum_split]
      have hhead : qSum (fun j => if isPSqFreeBool (greedyPrefixP α 0) (j + 1) then (1 : QRat) / QRat.ofNat ((j + 1) * (j + 1)) else 0) 1 = 1 := by
        have h1 : isPSqFreeBool (greedyPrefixP α 0) 1 = true :=
          (isPSqFreeBool_eq_true _ 1).mpr ⟨Nat.le_refl 1, fun _ hp hd => by have := Nat.le_of_dvd (by omega) hd; have := hp.1; omega, fun _ hp hd => by have := Nat.le_of_dvd (by omega) hd; have := Nat.mul_le_mul hp.1 hp.1; omega⟩
        change (0 : QRat) + (if isPSqFreeBool (greedyPrefixP α 0) 1 then (1 : QRat) / QRat.ofNat (1 * 1) else 0) = 1
        simp only [h1, ↓reduceIte, QRat.zero_add, Nat.mul_one, QRat.ofNat_one]
        exact QRat.div_self (QRat.ne_zero_of_pos QRat.zero_lt_one)
      have htail : qSum (fun i => if isPSqFreeBool (greedyPrefixP α 0) (1 + i + 1) then (1 : QRat) / QRat.ofNat ((1 + i + 1) * (1 + i + 1)) else 0) (M - 1) = 0 := by
        have hz : qSum (fun i => if isPSqFreeBool (greedyPrefixP α 0) (1 + i + 1) then (1 : QRat) / QRat.ofNat ((1 + i + 1) * (1 + i + 1)) else 0) (M - 1) =
                  qSum (fun _ => (0 : QRat)) (M - 1) :=
          qSum_congr (fun i _ => by rw [hfalse_gt1 (1 + i + 1) (by omega)]; rfl)
        rw [hz, qSum_const, QRat.mul_zero]
      rw [hhead, htail, QRat.add_zero]; rfl
  | n + 1, M, hM => by
    let p := nthOddPrime n
    have hp : IsPrime p := nthOddPrime_isPrime n
    have hp3 : 3 ≤ p := nthOddPrime_ge_three n
    have hp_pos : (0 : QRat) < QRat.ofNat p := QRat.ofNat_pos (by omega)
    have hstep_pc : prodChosen α (n + 1) = if greedyChosen α n then p * prodChosen α n else prodChosen α n := rfl
    rw [hstep_pc] at hM
    cases hc : greedyChosen α n with
    | false =>
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at hM
      have hP_eq : greedyPrefixP α (n + 1) = greedyPrefixP α n := by
        funext q; unfold greedyPrefixP
        by_cases hlt : q < p
        · have hlt2 : q < nthOddPrime (n + 1) := Nat.lt_trans hlt (nthOddPrime_strictMono (Nat.lt_succ_self n))
          simp [p, hlt, hlt2]
        · by_cases hEq : q = p
          · subst hEq; rw [P_α_at_nthOddPrime α n, hc]; simp
          · by_cases hlt2 : q < nthOddPrime (n + 1)
            · rw [P_α_false_between α n q (by omega) hlt2]; simp
            · simp [p, hlt, hlt2]
      have hnot : ¬(α ≤ Real.ofRat (rhoVal (greedyX α n * (1 + 1 / QRat.ofNat p))
                                           (greedyY α n * (1 + 1 / QRat.ofNat (p * p))))) := by
        intro hle
        have htrue : greedyChosen α n = true := by
          unfold greedyChosen; dsimp only
          exact (@ite_eq_left_iff _ (α ≤ Real.ofRat (rhoVal (greedyX α n * (1 + 1 / QRat.ofNat p))
                                                            (greedyY α n * (1 + 1 / QRat.ofNat (p * p)))))
                 (Classical.propDecidable _) true false).mpr (fun h => absurd hle h)
        rw [htrue] at hc; cases hc
      have hX_eq : greedyX α (n + 1) = greedyX α n := by
        change (@ite _ (α ≤ Real.ofRat (rhoVal (greedyX α n * (1 + 1 / QRat.ofNat p))
                                               (greedyY α n * (1 + 1 / QRat.ofNat (p * p)))))
                (Classical.propDecidable _) _ (greedyX α n, greedyY α n)).1 = greedyX α n
        cases Classical.propDecidable (α ≤ Real.ofRat (rhoVal (greedyX α n * (1 + 1 / QRat.ofNat p))
                                                              (greedyY α n * (1 + 1 / QRat.ofNat (p * p))))) with
        | isTrue h => exact absurd h hnot
        | isFalse _ => rfl
      have hY_eq : greedyY α (n + 1) = greedyY α n := by
        change (@ite _ (α ≤ Real.ofRat (rhoVal (greedyX α n * (1 + 1 / QRat.ofNat p))
                                               (greedyY α n * (1 + 1 / QRat.ofNat (p * p)))))
                (Classical.propDecidable _) _ (greedyX α n, greedyY α n)).2 = greedyY α n
        cases Classical.propDecidable (α ≤ Real.ofRat (rhoVal (greedyX α n * (1 + 1 / QRat.ofNat p))
                                                              (greedyY α n * (1 + 1 / QRat.ofNat (p * p))))) with
        | isTrue h => exact absurd h hnot
        | isFalse _ => rfl
      rw [hP_eq, hX_eq, hY_eq]
      exact dpSum_prefix_eq α n M hM
    | true =>
      simp only [hc, ↓reduceIte] at hM
      have hM_ge_prev : prodChosen α n ≤ M := Nat.le_trans (Nat.le_mul_of_pos_left _ (by omega)) hM
      have hMdiv_ge : prodChosen α n ≤ M / p := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact hM)
      have ⟨ihX, ihY⟩ := dpSum_prefix_eq α n M hM_ge_prev
      have ⟨ihX_div, ihY_div⟩ := dpSum_prefix_eq α n (M / p) hMdiv_ge
      have hle_cond : α ≤ Real.ofRat (rhoVal (greedyX α n * (1 + 1 / QRat.ofNat p))
                                             (greedyY α n * (1 + 1 / QRat.ofNat (p * p)))) :=
        Classical.byContradiction fun hnot => by
          have hf : greedyChosen α n = false := by
            unfold greedyChosen; dsimp only
            exact (@ite_eq_right_iff _ (α ≤ Real.ofRat (rhoVal (greedyX α n * (1 + 1 / QRat.ofNat p))
                                                               (greedyY α n * (1 + 1 / QRat.ofNat (p * p)))))
                   (Classical.propDecidable _) true false).mpr (fun h => absurd h hnot)
          rw [hf] at hc; cases hc
      have hstate_eq : greedyState α (n + 1) =
          (greedyX α n * (1 + 1 / QRat.ofNat p), greedyY α n * (1 + 1 / QRat.ofNat (p * p))) := by
        unfold greedyState; dsimp only
        exact (@ite_eq_left_iff _ (α ≤ Real.ofRat (rhoVal (greedyX α n * (1 + 1 / QRat.ofNat p))
                                                          (greedyY α n * (1 + 1 / QRat.ofNat (p * p)))))
               (Classical.propDecidable _) _ _).mpr (fun h => absurd hle_cond h)
      have hX_eq : greedyX α (n + 1) = greedyX α n * (1 + 1 / QRat.ofNat p) := congrArg Prod.fst hstate_eq
      have hY_eq : greedyY α (n + 1) = greedyY α n * (1 + 1 / QRat.ofNat (p * p)) := congrArg Prod.snd hstate_eq
      -- Classify `IsPSqFree (greedyPrefixP α (n + 1)) m` by whether `p ∣ m`!
      have hnot_dvd_iff : ∀ m, ¬(p ∣ m) →
          (isPSqFreeBool (greedyPrefixP α (n + 1)) m = isPSqFreeBool (greedyPrefixP α n) m) := by
        intro m hnd
        have hiff : IsPSqFree (greedyPrefixP α (n + 1)) m ↔ IsPSqFree (greedyPrefixP α n) m := by
          constructor
          · intro ⟨hm1, hm2, hm3⟩
            refine ⟨hm1, fun q hq hqm => ?_, hm3⟩
            have hq1 := hm2 q hq hqm
            have hq_ne_p : q ≠ p := fun hEq => hnd (hEq ▸ hqm)
            simp only [greedyPrefixP, Bool.and_eq_true, decide_eq_true_eq] at hq1 ⊢
            refine ⟨hq1.1, ?_⟩
            by_cases hgt : p < q
            · have hf := P_α_false_between α n q hgt hq1.2
              rw [hf] at hq1; cases hq1.1
            · omega
          · intro ⟨hm1, hm2, hm3⟩
            refine ⟨hm1, fun q hq hqm => ?_, hm3⟩
            have hq1 := hm2 q hq hqm
            simp only [greedyPrefixP, Bool.and_eq_true, decide_eq_true_eq] at hq1 ⊢
            exact ⟨hq1.1, Nat.lt_trans hq1.2 (nthOddPrime_strictMono (Nat.lt_succ_self n))⟩
        cases hb : isPSqFreeBool (greedyPrefixP α n) m with
        | true => exact (isPSqFreeBool_eq_true _ _).mpr (hiff.mpr ((isPSqFreeBool_eq_true _ _).mp hb))
        | false =>
          cases hb2 : isPSqFreeBool (greedyPrefixP α (n + 1)) m with
          | false => rfl
          | true =>
            have ht := (isPSqFreeBool_eq_true _ _).mpr (hiff.mp ((isPSqFreeBool_eq_true _ _).mp hb2))
            rw [ht] at hb; cases hb
      have hdvd_iff : ∀ r, 1 ≤ r →
          (isPSqFreeBool (greedyPrefixP α (n + 1)) (p * r) = isPSqFreeBool (greedyPrefixP α n) r) := by
        intro r hr1
        have hiff : IsPSqFree (greedyPrefixP α (n + 1)) (p * r) ↔ IsPSqFree (greedyPrefixP α n) r := by
          constructor
          · intro ⟨_, hm2, hm3⟩
            refine ⟨hr1, fun q hq hqr => ?_, fun q hq hq2 => hm3 q hq (Nat.dvd_mul_left_of_dvd hq2 p)⟩
            have hqpr : q ∣ p * r := Nat.dvd_mul_left_of_dvd hqr p
            have hq1 := hm2 q hq hqpr
            have hq_ne_p : q ≠ p := by
              intro hEq; subst hEq
              obtain ⟨t, ht⟩ := hqr
              exact hm3 p hp ⟨t, by rw [ht, Nat.mul_assoc]⟩
            simp only [greedyPrefixP, Bool.and_eq_true, decide_eq_true_eq] at hq1 ⊢
            refine ⟨hq1.1, ?_⟩
            by_cases hgt : p < q
            · have hf := P_α_false_between α n q hgt hq1.2
              rw [hf] at hq1; cases hq1.1
            · omega
          · intro ⟨_, hr2, hr3⟩
            refine ⟨Nat.mul_pos (by omega) hr1, fun q hq hqpr => ?_, fun q hq hq2 => ?_⟩
            · cases isPrime_dvd_mul hq hqpr with
              | inl hqp =>
                have hq_eq_p : q = p := by
                  cases hp.2 q hqp with
                  | inl h1 => have := hq.1; omega
                  | inr h2 => exact h2
                subst hq_eq_p
                simp only [greedyPrefixP, Bool.and_eq_true, decide_eq_true_eq]
                exact ⟨by rw [P_α_at_nthOddPrime α n]; exact hc, nthOddPrime_strictMono (Nat.lt_succ_self n)⟩
              | inr hqr =>
                have hq1 := hr2 q hq hqr
                simp only [greedyPrefixP, Bool.and_eq_true, decide_eq_true_eq] at hq1 ⊢
                exact ⟨hq1.1, Nat.lt_trans hq1.2 (nthOddPrime_strictMono (Nat.lt_succ_self n))⟩
            · by_cases hqp_eq : q = p
              · subst hqp_eq
                obtain ⟨t, ht⟩ := hq2
                have hpr : p ∣ r := ⟨t, Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) (by rw [← Nat.mul_assoc]; exact ht)⟩
                have hpre_p_n := hr2 p hp hpr
                simp only [greedyPrefixP, Bool.and_eq_true, decide_eq_true_eq] at hpre_p_n
                omega
              · have hnd : ¬(q ∣ p) := fun hd => by
                  cases hp.2 q hd with
                  | inl h1 => have := hq.1; omega
                  | inr h2 => exact hqp_eq h2
                have hq_pr : q ∣ p * r := Nat.dvd_trans (Nat.dvd_mul_right q q) hq2
                have hqr : q ∣ r := by
                  cases isPrime_dvd_mul hq hq_pr with
                  | inl h => exact absurd h hnd
                  | inr h => exact h
                obtain ⟨r', hr'⟩ := hqr
                obtain ⟨t, ht⟩ := hq2
                have hq0 : 0 < q := by have := hq.1; omega
                have h1 : q * t = p * r' := Nat.eq_of_mul_eq_mul_left hq0 (by
                  calc q * (q * t) = (q * q) * t := (Nat.mul_assoc q q t).symm
                    _ = p * r := ht.symm
                    _ = p * (q * r') := by rw [hr']
                    _ = q * (p * r') := by ac_rfl)
                cases isPrime_dvd_mul hq ⟨t, h1.symm⟩ with
                | inl hqp => exact absurd hqp hnd
                | inr hqr' =>
                  obtain ⟨s, hs⟩ := hqr'
                  exact hr3 q hq ⟨s, by rw [hr', hs, Nat.mul_assoc]⟩
        cases hb : isPSqFreeBool (greedyPrefixP α n) r with
        | true => exact (isPSqFreeBool_eq_true _ _).mpr (hiff.mpr ((isPSqFreeBool_eq_true _ _).mp hb))
        | false =>
          cases hb2 : isPSqFreeBool (greedyPrefixP α (n + 1)) (p * r) with
          | false => rfl
          | true =>
            have ht := (isPSqFreeBool_eq_true _ _).mpr (hiff.mp ((isPSqFreeBool_eq_true _ _).mp hb2))
            rw [ht] at hb; cases hb
      -- Notice: if `p ∣ m`, then `isPSqFreeBool (greedyPrefixP α n) m = false`!
      have hfalse_of_dvd : ∀ m, p ∣ m → isPSqFreeBool (greedyPrefixP α n) m = false := by
        intro m hpm
        cases hb : isPSqFreeBool (greedyPrefixP α n) m with
        | false => rfl
        | true =>
          have hpre_p := ((isPSqFreeBool_eq_true _ _).mp hb).2.1 p hp hpm
          simp only [greedyPrefixP, Bool.and_eq_true, decide_eq_true_eq] at hpre_p; omega
      constructor
      · -- `dpXSum`
        rw [hX_eq, QRat.mul_add, QRat.mul_one]
        conv => rhs; arg 1; rw [← ihX]
        conv => rhs; arg 2; arg 1; rw [← ihX_div]
        unfold dpXSum
        -- Split `qSum` into `¬(p ∣ j + 1)` and `p ∣ j + 1`!
        have hsplit : qSum (fun j => if isPSqFreeBool (greedyPrefixP α (n + 1)) (j + 1) then (1 : QRat) / QRat.ofNat (j + 1) else 0) M =
                      qSum (fun j => if isPSqFreeBool (greedyPrefixP α n) (j + 1) then (1 : QRat) / QRat.ofNat (j + 1) else 0) M +
                      qSum (fun j => if p ∣ (j + 1) then
                                       (if isPSqFreeBool (greedyPrefixP α (n + 1)) (j + 1) then (1 : QRat) / QRat.ofNat (j + 1) else 0)
                                     else 0) M := by
          rw [← qSum_add]
          apply qSum_congr; intro j _
          by_cases hdvd : p ∣ (j + 1)
          · simp only [hdvd, hfalse_of_dvd (j + 1) hdvd, Bool.false_eq_true, ↓reduceIte, QRat.zero_add]
          · simp only [hdvd, hnot_dvd_iff (j + 1) hdvd, ↓reduceIte, QRat.add_zero]
        rw [hsplit]
        congr 1
        rw [qSum_multiples p (by omega)
              (fun m => if isPSqFreeBool (greedyPrefixP α (n + 1)) m then (1 : QRat) / QRat.ofNat m else 0) M]
        rw [QRat.mul_comm, ← qSum_mul_left]
        apply qSum_congr; intro r _
        rw [hdvd_iff (r + 1) (Nat.zero_lt_succ r)]
        split
        · rw [QRat.ofNat_mul, QRat.div_eq_mul_inv, QRat.div_eq_mul_inv, QRat.div_eq_mul_inv,
              QRat.one_mul, QRat.one_mul, QRat.one_mul]
          have hne_p := QRat.ne_zero_of_pos hp_pos
          have hne_r := QRat.ne_zero_of_pos (QRat.ofNat_pos (Nat.zero_lt_succ r))
          have hne_pr := QRat.ne_zero_of_pos (QRat.mul_pos hp_pos (QRat.ofNat_pos (Nat.zero_lt_succ r)))
          apply QRat.mul_right_cancel hne_pr
          rw [QRat.inv_mul_cancel hne_pr]
          have e : QRat.inv (QRat.ofNat p) * QRat.inv (QRat.ofNat (r + 1)) * (QRat.ofNat p * QRat.ofNat (r + 1)) =
                   (QRat.inv (QRat.ofNat p) * QRat.ofNat p) * (QRat.inv (QRat.ofNat (r + 1)) * QRat.ofNat (r + 1)) := by
            ac_rfl
          rw [e, QRat.inv_mul_cancel hne_p, QRat.inv_mul_cancel hne_r, QRat.mul_one]
        · rw [QRat.mul_zero]
      · -- `dpYSum`
        rw [hY_eq, QRat.mul_add, QRat.mul_one]
        conv => rhs; arg 1; rw [← ihY]
        conv => rhs; arg 2; arg 1; rw [← ihY_div]
        unfold dpYSum
        have hsplit : qSum (fun j => if isPSqFreeBool (greedyPrefixP α (n + 1)) (j + 1) then (1 : QRat) / QRat.ofNat ((j + 1) * (j + 1)) else 0) M =
                      qSum (fun j => if isPSqFreeBool (greedyPrefixP α n) (j + 1) then (1 : QRat) / QRat.ofNat ((j + 1) * (j + 1)) else 0) M +
                      qSum (fun j => if p ∣ (j + 1) then
                                       (if isPSqFreeBool (greedyPrefixP α (n + 1)) (j + 1) then (1 : QRat) / QRat.ofNat ((j + 1) * (j + 1)) else 0)
                                     else 0) M := by
          rw [← qSum_add]
          apply qSum_congr; intro j _
          by_cases hdvd : p ∣ (j + 1)
          · simp only [hdvd, hfalse_of_dvd (j + 1) hdvd, Bool.false_eq_true, ↓reduceIte, QRat.zero_add]
          · simp only [hdvd, hnot_dvd_iff (j + 1) hdvd, ↓reduceIte, QRat.add_zero]
        rw [hsplit]
        congr 1
        rw [qSum_multiples p (by omega)
              (fun m => if isPSqFreeBool (greedyPrefixP α (n + 1)) m then (1 : QRat) / QRat.ofNat (m * m) else 0) M]
        rw [QRat.mul_comm, ← qSum_mul_left]
        apply qSum_congr; intro r _
        rw [hdvd_iff (r + 1) (Nat.zero_lt_succ r)]
        split
        · have hsq_eq : (p * (r + 1)) * (p * (r + 1)) = (p * p) * ((r + 1) * (r + 1)) := by ac_rfl
          rw [hsq_eq, QRat.ofNat_mul, QRat.div_eq_mul_inv, QRat.div_eq_mul_inv, QRat.div_eq_mul_inv,
              QRat.one_mul, QRat.one_mul, QRat.one_mul]
          have hp2_pos : (0 : QRat) < QRat.ofNat (p * p) := QRat.ofNat_pos (Nat.mul_pos (by omega) (by omega))
          have hr2_pos : (0 : QRat) < QRat.ofNat ((r + 1) * (r + 1)) := QRat.ofNat_pos (Nat.mul_pos (Nat.zero_lt_succ r) (Nat.zero_lt_succ r))
          have hne_p2 := QRat.ne_zero_of_pos hp2_pos
          have hne_r2 := QRat.ne_zero_of_pos hr2_pos
          have hne_pr2 := QRat.ne_zero_of_pos (QRat.mul_pos hp2_pos hr2_pos)
          apply QRat.mul_right_cancel hne_pr2
          rw [QRat.inv_mul_cancel hne_pr2]
          have e : QRat.inv (QRat.ofNat (p * p)) * QRat.inv (QRat.ofNat ((r + 1) * (r + 1))) *
                   (QRat.ofNat (p * p) * QRat.ofNat ((r + 1) * (r + 1))) =
                   (QRat.inv (QRat.ofNat (p * p)) * QRat.ofNat (p * p)) *
                   (QRat.inv (QRat.ofNat ((r + 1) * (r + 1))) * QRat.ofNat ((r + 1) * (r + 1))) := by ac_rfl
          rw [e, QRat.inv_mul_cancel hne_p2, QRat.inv_mul_cancel hne_r2, QRat.mul_one]
        · rw [QRat.mul_zero]

/-- Sandwich bounds: `dpXSum (P_α α) M ≤ greedyX α M` and `greedyX α n ≤ dpXSum (P_α α) (prodChosen α n)`. -/
theorem dpSum_sandwich (α : Real) :
    (∀ M, dpXSum (P_α α) M ≤ greedyX α M ∧ dpYSum (P_α α) M ≤ greedyY α M) ∧
    (∀ n, greedyX α n ≤ dpXSum (P_α α) (prodChosen α n) ∧ greedyY α n ≤ dpYSum (P_α α) (prodChosen α n)) := by
  constructor
  · intro M
    have hM_le : M ≤ max M (prodChosen α M) := Nat.le_max_left _ _
    have ⟨hXeq, hYeq⟩ := dpSum_prefix_eq α M (max M (prodChosen α M)) (Nat.le_max_right _ _)
    have himp : ∀ j, j < M → isPSqFreeBool (P_α α) (j + 1) = true → isPSqFreeBool (greedyPrefixP α M) (j + 1) = true := by
      intro j hj hsq
      have h1 := (isPSqFreeBool_eq_true _ _).mp hsq
      apply (isPSqFreeBool_eq_true _ _).mpr
      refine ⟨h1.1, fun q hq hqd => ?_, h1.2.2⟩
      have hq1 := h1.2.1 q hq hqd
      have hq_le : q ≤ j + 1 := Nat.le_of_dvd (Nat.zero_lt_succ j) hqd
      have hlt : q < nthOddPrime M := by have := nthOddPrime_ge M; omega
      simp [greedyPrefixP, hq1, hlt]
    constructor
    · rw [← hXeq]
      calc dpXSum (P_α α) M
          ≤ dpXSum (greedyPrefixP α M) M := by
            unfold dpXSum; apply qSum_mono_fun_lt; intro j hj
            cases hb : isPSqFreeBool (P_α α) (j + 1) with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              split
              · exact QRat.le_of_lt (QRat.div_pos QRat.zero_lt_one (QRat.ofNat_pos (Nat.zero_lt_succ j)))
              · exact QRat.le_refl 0
            | true =>
              simp only [himp j hj hb, ↓reduceIte]; exact QRat.le_refl _
        _ ≤ dpXSum (greedyPrefixP α M) (max M (prodChosen α M)) := dpXSum_mono _ hM_le
    · rw [← hYeq]
      calc dpYSum (P_α α) M
          ≤ dpYSum (greedyPrefixP α M) M := by
            unfold dpYSum; apply qSum_mono_fun_lt; intro j hj
            cases hb : isPSqFreeBool (P_α α) (j + 1) with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              split
              · exact QRat.le_of_lt (QRat.div_pos QRat.zero_lt_one
                  (QRat.ofNat_pos (Nat.mul_pos (Nat.zero_lt_succ j) (Nat.zero_lt_succ j))))
              · exact QRat.le_refl 0
            | true =>
              simp only [himp j hj hb, ↓reduceIte]; exact QRat.le_refl _
        _ ≤ dpYSum (greedyPrefixP α M) (max M (prodChosen α M)) := dpYSum_mono _ hM_le
  · intro n
    have ⟨hXeq, hYeq⟩ := dpSum_prefix_eq α n (prodChosen α n) (Nat.le_refl _)
    have himp : ∀ j, isPSqFreeBool (greedyPrefixP α n) (j + 1) = true → isPSqFreeBool (P_α α) (j + 1) = true := by
      intro j hsq
      have h1 := (isPSqFreeBool_eq_true _ _).mp hsq
      apply (isPSqFreeBool_eq_true _ _).mpr
      refine ⟨h1.1, fun q hq hqd => ?_, h1.2.2⟩
      have hq1 := h1.2.1 q hq hqd
      simp only [greedyPrefixP, Bool.and_eq_true] at hq1; exact hq1.1
    constructor
    · rw [← hXeq]; unfold dpXSum; apply qSum_mono_fun_lt; intro j _
      cases hb : isPSqFreeBool (greedyPrefixP α n) (j + 1) with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        split
        · exact QRat.le_of_lt (QRat.div_pos QRat.zero_lt_one (QRat.ofNat_pos (Nat.zero_lt_succ j)))
        · exact QRat.le_refl 0
      | true =>
        simp only [himp j hb, ↓reduceIte]; exact QRat.le_refl _
    · rw [← hYeq]; unfold dpYSum; apply qSum_mono_fun_lt; intro j _
      cases hb : isPSqFreeBool (greedyPrefixP α n) (j + 1) with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        split
        · exact QRat.le_of_lt (QRat.div_pos QRat.zero_lt_one
            (QRat.ofNat_pos (Nat.mul_pos (Nat.zero_lt_succ j) (Nat.zero_lt_succ j))))
        · exact QRat.le_refl 0
      | true =>
        simp only [himp j hb, ↓reduceIte]; exact QRat.le_refl _

/-- Partial normal series `∑_{m=1}^M DP.dpNormalCountAt P m / m²`. -/
def dpNormalSeries (P : Nat → Bool) (M : Nat) : QRat :=
  qSum (fun j => QRat.ofNat (DP.dpNormalCountAt P (j + 1)) / QRat.ofNat ((j + 1) * (j + 1))) M

/-- Partial all-subgroup series `∑_{m=1}^M DP.dpSubgroupCountAt P m / m²`. -/
def dpSubgroupSeries (P : Nat → Bool) (M : Nat) : QRat :=
  qSum (fun j => QRat.ofNat (DP.dpSubgroupCountAt P (j + 1)) / QRat.ofNat ((j + 1) * (j + 1))) M

theorem dpSeries_exact {P : Nat → Bool} (hP : ∀ p, P p = true → IsPrime p ∧ 3 ≤ p)
    (M : Nat) (hM : 1 ≤ M) :
    dpNormalSeries P (2 * M) = 1 + dpYSum P M / 4 ∧
    dpSubgroupSeries P (2 * M) = dpXSum P (2 * M) + dpYSum P M / 4 := by
  have heven_not_sq : ∀ r, 1 ≤ r → ¬ IsPSqFree P (2 * r) := by
    intro r _ hsq
    have h2 := hsq.2.1 2 isPrime_two (Nat.dvd_mul_right 2 r)
    have := (hP 2 h2).2; omega
  have h1_4_eq : ∀ r : Nat, (1 : QRat) / QRat.ofNat ((2 * (r + 1)) * (2 * (r + 1))) =
                 ((1 : QRat) / QRat.ofNat ((r + 1) * (r + 1))) / 4 := by
    intro r
    have hsq : (2 * (r + 1)) * (2 * (r + 1)) = 4 * ((r + 1) * (r + 1)) := by
      calc (2 * (r + 1)) * (2 * (r + 1)) = (2 * 2) * ((r + 1) * (r + 1)) := by ac_rfl
        _ = 4 * ((r + 1) * (r + 1)) := rfl
    rw [hsq, QRat.ofNat_mul, QRat.div_eq_mul_inv, QRat.div_eq_mul_inv, QRat.div_eq_mul_inv,
        QRat.one_mul, QRat.one_mul]
    have hr2_pos : (0 : QRat) < QRat.ofNat ((r + 1) * (r + 1)) :=
      QRat.ofNat_pos (Nat.mul_pos (Nat.zero_lt_succ r) (Nat.zero_lt_succ r))
    have hne4 := QRat.ne_zero_of_pos QRat.zero_lt_four
    have hne_r2 := QRat.ne_zero_of_pos hr2_pos
    have hne4r2 := QRat.ne_zero_of_pos (QRat.mul_pos QRat.zero_lt_four hr2_pos)
    apply QRat.mul_right_cancel hne4r2
    have h4eq : QRat.ofNat 4 = (4 : QRat) := rfl
    rw [h4eq, QRat.inv_mul_cancel hne4r2]
    have e : QRat.inv (QRat.ofNat ((r + 1) * (r + 1))) * QRat.inv 4 * (4 * QRat.ofNat ((r + 1) * (r + 1))) =
             (QRat.inv 4 * 4) * (QRat.inv (QRat.ofNat ((r + 1) * (r + 1))) * QRat.ofNat ((r + 1) * (r + 1))) := by
      ac_rfl
    rw [e, QRat.inv_mul_cancel hne4, QRat.inv_mul_cancel hne_r2, QRat.mul_one]
  -- Helper: splitting `qSum f (2 * M)` into even-indexed (`j = 2*r`, i.e., `j+1` odd) and odd-indexed (`j = 2*r+1`, i.e., `j+1 = 2*(r+1)` even).
  have hsum_2M : ∀ (f : Nat → QRat) (n : Nat),
      qSum f (2 * n) = qSum (fun r => f (2 * r)) n + qSum (fun r => f (2 * r + 1)) n := by
    intro f n
    induction n with
    | zero => simp [qSum, QRat.add_zero]
    | succ n ih =>
      have h2n : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
      rw [h2n]
      change qSum f (2 * n) + f (2 * n) + f (2 * n + 1) =
             (qSum (fun r => f (2 * r)) n + f (2 * n)) + (qSum (fun r => f (2 * r + 1)) n + f (2 * n + 1))
      rw [ih]; ac_rfl
  constructor
  · -- `dpNormalSeries P (2 * M) = 1 + dpYSum P M / 4`
    unfold dpNormalSeries
    rw [hsum_2M]
    -- Odd `j + 1 = 2 * r + 1`: only `r = 0` (`j + 1 = 1`) is nonzero (equals `1`)!
    have hodd : qSum (fun r => QRat.ofNat (DP.dpNormalCountAt P (2 * r + 1)) / QRat.ofNat ((2 * r + 1) * (2 * r + 1))) M = 1 := by
      have hM_split : M = 1 + (M - 1) := by omega
      rw [hM_split, qSum_split]
      have h0 : qSum (fun r => QRat.ofNat (DP.dpNormalCountAt P (2 * r + 1)) / QRat.ofNat ((2 * r + 1) * (2 * r + 1))) 1 = 1 := by
        change (0 : QRat) + QRat.ofNat (DP.dpNormalCountAt P 1) / QRat.ofNat (1 * 1) = 1
        simp only [DP.dpNormalCountAt, ↓reduceIte, QRat.zero_add, Nat.mul_one, QRat.ofNat_one]
        exact QRat.div_self (QRat.ne_zero_of_pos QRat.zero_lt_one)
      have htail : qSum (fun i => QRat.ofNat (DP.dpNormalCountAt P (2 * (1 + i) + 1)) / QRat.ofNat ((2 * (1 + i) + 1) * (2 * (1 + i) + 1))) (M - 1) = 0 := by
        have hz : qSum (fun i => QRat.ofNat (DP.dpNormalCountAt P (2 * (1 + i) + 1)) / QRat.ofNat ((2 * (1 + i) + 1) * (2 * (1 + i) + 1))) (M - 1) =
                  qSum (fun _ => (0 : QRat)) (M - 1) := by
          apply qSum_congr; intro i _
          have hne1 : 2 * (1 + i) + 1 ≠ 1 := by omega
          have hmod : (2 * (1 + i) + 1) % 2 ≠ 0 := by omega
          have hdp0 : DP.dpNormalCountAt P (2 * (1 + i) + 1) = 0 := by unfold DP.dpNormalCountAt; simp only [hne1, hmod, false_and, ↓reduceIte]
          rw [hdp0, QRat.ofNat_zero, QRat.div_eq_mul_inv, QRat.zero_mul]
        rw [hz, qSum_const, QRat.mul_zero]
      rw [h0, htail, QRat.add_zero]
    -- Even `j + 1 = 2 * r + 2 = 2 * (r + 1)`: equals `dpYSum P M / 4`!
    have heven : qSum (fun r => QRat.ofNat (DP.dpNormalCountAt P (2 * r + 1 + 1)) / QRat.ofNat ((2 * r + 1 + 1) * (2 * r + 1 + 1))) M =
                 dpYSum P M / 4 := by
      unfold dpYSum; rw [← qSum_div_right]
      apply qSum_congr; intro r _
      have h2r : 2 * r + 1 + 1 = 2 * (r + 1) := by omega
      rw [h2r]
      have hne1 : 2 * (r + 1) ≠ 1 := by omega
      have hmod : (2 * (r + 1)) % 2 = 0 := by omega
      have hdiv : (2 * (r + 1)) / 2 = r + 1 := by omega
      unfold DP.dpNormalCountAt
      cases hb : isPSqFreeBool P (r + 1) with
      | true =>
        have hsq := (isPSqFreeBool_eq_true P (r + 1)).mp hb
        simp only [hne1, hmod, hdiv, hsq, and_self, ↓reduceIte, QRat.ofNat_one]
        exact h1_4_eq r
      | false =>
        have hnsq : ¬ IsPSqFree P (r + 1) := fun h => by
          have := (isPSqFreeBool_eq_true P (r + 1)).mpr h; rw [this] at hb; cases hb
        simp only [hne1, hmod, hdiv, hnsq, and_false, Bool.false_eq_true, ↓reduceIte,
                   QRat.ofNat_zero, QRat.div_eq_mul_inv, QRat.zero_mul]
    rw [hodd, heven]
  · -- `dpSubgroupSeries P (2 * M) = dpXSum P (2 * M) + dpYSum P M / 4`
    unfold dpSubgroupSeries dpXSum
    rw [hsum_2M, hsum_2M]
    -- Even part of `dpXSum P (2 * M)` is 0 (since `2 * (r + 1)` is never `P`-squarefree)!
    have hXeven : qSum (fun r => if isPSqFreeBool P (2 * r + 1 + 1) then (1 : QRat) / QRat.ofNat (2 * r + 1 + 1) else 0) M = 0 := by
      have hz : qSum (fun r => if isPSqFreeBool P (2 * r + 1 + 1) then (1 : QRat) / QRat.ofNat (2 * r + 1 + 1) else 0) M =
                qSum (fun _ => (0 : QRat)) M := by
        apply qSum_congr; intro r _
        have h2r : 2 * r + 1 + 1 = 2 * (r + 1) := by omega
        rw [h2r]
        have hf : isPSqFreeBool P (2 * (r + 1)) = false := by
          cases hb : isPSqFreeBool P (2 * (r + 1)) with
          | false => rfl
          | true => exact absurd ((isPSqFreeBool_eq_true _ _).mp hb) (heven_not_sq (r + 1) (Nat.zero_lt_succ r))
        simp [hf]
      rw [hz, qSum_const, QRat.mul_zero]
    rw [hXeven, QRat.add_zero]
    congr 1
    · -- Odd part: `DP.dpSubgroupCountAt P (2*r + 1) / (2*r + 1)² = if IsPSqFree P (2*r+1) then 1/(2*r+1) else 0`!
      apply qSum_congr; intro r _
      let m := 2 * r + 1
      have hm1 : 1 ≤ m := by omega
      have hm_pos : (0 : QRat) < QRat.ofNat m := QRat.ofNat_pos hm1
      have hne_m := QRat.ne_zero_of_pos hm_pos
      have hm_div_m2 : QRat.ofNat m / QRat.ofNat (m * m) = (1 : QRat) / QRat.ofNat m := by
        rw [QRat.ofNat_mul, QRat.div_eq_mul_inv, QRat.div_eq_mul_inv, QRat.one_mul]
        have hne_m2 := QRat.ne_zero_of_pos (QRat.mul_pos hm_pos hm_pos)
        apply QRat.mul_right_cancel hne_m2
        rw [QRat.mul_assoc, QRat.inv_mul_cancel hne_m2, QRat.mul_one]
        rw [← QRat.mul_assoc, QRat.inv_mul_cancel hne_m, QRat.one_mul]
      cases r with
      | zero =>
        have hsq1 : isPSqFreeBool P 1 = true :=
          (isPSqFreeBool_eq_true P 1).mpr ⟨Nat.le_refl 1, fun _ hp hd => by have := Nat.le_of_dvd (by omega) hd; have := hp.1; omega, fun _ hp hd => by have := Nat.le_of_dvd (by omega) hd; have := Nat.mul_le_mul hp.1 hp.1; omega⟩
        simp only [Nat.mul_zero, Nat.zero_add, DP.dpSubgroupCountAt, hsq1, ↓reduceIte, Nat.mul_one, QRat.ofNat_one]
      | succ r' =>
        have hne1 : m ≠ 1 := by omega
        have hmod : m % 2 ≠ 0 := by omega
        unfold DP.dpSubgroupCountAt
        cases hb : isPSqFreeBool P m with
        | true =>
          have hsq := (isPSqFreeBool_eq_true P m).mp hb
          simp only [m, hne1, hmod, false_and, hsq, ↓reduceIte]
          exact hm_div_m2
        | false =>
          have hnsq : ¬ IsPSqFree P m := fun h => by
            have := (isPSqFreeBool_eq_true P m).mpr h; rw [this] at hb; cases hb
          simp only [m, hne1, hmod, false_and, hnsq, Bool.false_eq_true, ↓reduceIte,
                     QRat.ofNat_zero, QRat.div_eq_mul_inv, QRat.zero_mul]
    · -- Even part: equals `dpYSum P M / 4`!
      unfold dpYSum; rw [← qSum_div_right]
      apply qSum_congr; intro r _
      have h2r : 2 * r + 1 + 1 = 2 * (r + 1) := by omega
      rw [h2r]
      have hne1 : 2 * (r + 1) ≠ 1 := by omega
      have hmod : (2 * (r + 1)) % 2 = 0 := by omega
      have hdiv : (2 * (r + 1)) / 2 = r + 1 := by omega
      have hnsq2 : ¬ IsPSqFree P (2 * (r + 1)) := heven_not_sq (r + 1) (Nat.zero_lt_succ r)
      unfold DP.dpSubgroupCountAt
      cases hb : isPSqFreeBool P (r + 1) with
      | true =>
        have hsq := (isPSqFreeBool_eq_true P (r + 1)).mp hb
        simp only [hne1, hmod, hdiv, hsq, and_self, ↓reduceIte, QRat.ofNat_one]
        exact h1_4_eq r
      | false =>
        have hnsq : ¬ IsPSqFree P (r + 1) := fun h => by
          have := (isPSqFreeBool_eq_true P (r + 1)).mpr h; rw [this] at hb; cases hb
        simp only [hne1, hmod, hdiv, hnsq, hnsq2, and_false, Bool.false_eq_true, ↓reduceIte,
                   QRat.ofNat_zero, QRat.div_eq_mul_inv, QRat.zero_mul]

/-! ### 4. Dominated Tail-Truncation & Interior Case `0 < α < 1` -/

/-- General dominated convolution lemma: given a non-negative sequence `w : Nat → Nat` whose
    series `W(M) = ∑_{m=1}^M w(m)/m²` is bounded by `B_W` and Cauchy, the convolution
    `C(k) = ∑_{m=1}^k w(m) * as2Count S (k / m)` satisfies `C(k) / k² ≈ cS_approx S M * W(M)`. -/
theorem conv_asymptotic {S : Nat → Bool} (hS : ∀ p, S p = true → IsPrime p)
    {B_S : QRat} (hB_S : ∀ n, recipSumUpTo S n ≤ B_S)
    (w : Nat → Nat) {B_W : QRat} (hBW_pos : 0 < B_W)
    (hW_bdd : ∀ M, qSum (fun j => QRat.ofNat (w (j + 1)) / QRat.ofNat ((j + 1) * (j + 1))) M ≤ B_W) :
    ∀ ε : QRat, 0 < ε → ∃ M₀ : Nat, 1 ≤ M₀ ∧ ∀ M : Nat, M₀ ≤ M →
      ∃ K₀ : Nat, 1 ≤ K₀ ∧ ∀ k : Nat, K₀ ≤ k →
        QRat.abs (QRat.ofNat (natSum (fun j => w (j + 1) * as2Count S (k / (j + 1))) k) / QRat.ofNat (k * k) -
                  cS_approx S M * qSum (fun j => QRat.ofNat (w (j + 1)) / QRat.ofNat ((j + 1) * (j + 1))) M) < ε := by
  intro ε hε
  let W : Nat → QRat := fun M => qSum (fun j => QRat.ofNat (w (j + 1)) / QRat.ofNat ((j + 1) * (j + 1))) M
  have hW_nn : ∀ j, (0 : QRat) ≤ QRat.ofNat (w (j + 1)) / QRat.ofNat ((j + 1) * (j + 1)) := fun j =>
    QRat.div_nonneg (QRat.ofNat_le_ofNat.mpr (Nat.zero_le _))
      (QRat.ofNat_pos (Nat.mul_pos (Nat.zero_lt_succ j) (Nat.zero_lt_succ j)))
  have hW_mono : ∀ n, W n ≤ W (n + 1) := fun n => qSum_mono_len hW_nn (Nat.le_succ n)
  have hε3 : 0 < ε / 3 := QRat.div_pos hε QRat.zero_lt_three
  have hε6 : 0 < ε / 6 := QRat.div_pos hε QRat.zero_lt_six
  -- Tail of `W`: pick `M_W` so `W(k) - W(M) ≤ ε / 6` for `k ≥ M ≥ M_W` (so `2 * (W(k) - W(M)) ≤ ε / 3`)!
  obtain ⟨M_W, hMW⟩ := mono_bounded_cauchy W B_W hW_mono hW_bdd (ε / 12) (QRat.div_pos hε (QRat.ofNat_pos (n := 12) (by omega)))
  -- Asymptotic of `as2Count S y / y²`: pick `M_S` so error `< (ε / 3) / B_W`!
  have hη_pos : 0 < (ε / 3) / B_W := QRat.div_pos hε3 hBW_pos
  obtain ⟨M_S, hMS1, hMS⟩ := as2Count_asymptotic hS hB_S ((ε / 3) / B_W) hη_pos
  refine ⟨max M_W M_S, Nat.le_trans hMS1 (Nat.le_max_right _ _), fun M hM => ?_⟩
  have hM_ge_W : M_W ≤ M := Nat.le_trans (Nat.le_max_left _ _) hM
  have hM_ge_S : M_S ≤ M := Nat.le_trans (Nat.le_max_right _ _) hM
  have hM1 : 1 ≤ M := Nat.le_trans hMS1 hM_ge_S
  obtain ⟨Y₀, hY₀1, hY₀⟩ := hMS M hM_ge_S
  -- Also need `2 * B_W * (M / k) < ε / 3` for the floor error `(k/m)²/k² vs 1/m²`!
  -- Actually for each `1 ≤ m ≤ M`, `0 ≤ 1/m² - ⌊k/m⌋²/k² ≤ 2 / (m * k) ≤ 2 * m / (m² * k) ≤ (2 * M / k) * (1 / m²)`!
  -- Wait: multiplying by `w(m)` gives `(2 * M / k) * (w(m) / m²)`, summing to `(2 * M / k) * W(M) ≤ (2 * M * B_W) / k`!!
  have h2MB_pos : 0 < QRat.ofNat (2 * M) * B_W := QRat.mul_pos (QRat.ofNat_pos (by omega)) hBW_pos
  obtain ⟨K₁, hK₁1, hK₁⟩ := QRat.archimedean ((ε / 3) / (QRat.ofNat (2 * M) * B_W)) (QRat.div_pos hε3 h2MB_pos)
  refine ⟨max (M * Y₀) K₁, Nat.le_trans hK₁1 (Nat.le_max_right _ _), fun k hk => ?_⟩
  have hk_MY : M * Y₀ ≤ k := Nat.le_trans (Nat.le_max_left _ _) hk
  have hk_K1 : K₁ ≤ k := Nat.le_trans (Nat.le_max_right _ _) hk
  have hk_M : M ≤ k := Nat.le_trans (Nat.le_mul_of_pos_right M hY₀1) hk_MY
  have hk1 : 1 ≤ k := Nat.le_trans hM1 hk_M
  have hk2_pos : (0 : QRat) < QRat.ofNat (k * k) := QRat.ofNat_pos (Nat.mul_pos hk1 hk1)
  have hk_split : k = M + (k - M) := by omega
  have hsum_split :
      QRat.ofNat (natSum (fun j => w (j + 1) * as2Count S (k / (j + 1))) k) / QRat.ofNat (k * k) =
      qSum (fun j => QRat.ofNat (w (j + 1) * as2Count S (k / (j + 1))) / QRat.ofNat (k * k)) M +
      qSum (fun i => QRat.ofNat (w (M + i + 1) * as2Count S (k / (M + i + 1))) / QRat.ofNat (k * k)) (k - M) := by
    rw [← qSum_ofNat, ← qSum_div_right]
    have hsp := qSum_split (fun j => QRat.ofNat (w (j + 1) * as2Count S (k / (j + 1))) / QRat.ofNat (k * k)) M (k - M)
    rw [← hk_split] at hsp; exact hsp
  -- 1. Tail bound: `< ε / 3`
  have htail_nn : 0 ≤ qSum (fun i => QRat.ofNat (w (M + i + 1) * as2Count S (k / (M + i + 1))) / QRat.ofNat (k * k)) (k - M) :=
    qSum_nonneg (fun _ => QRat.div_nonneg (QRat.ofNat_le_ofNat.mpr (Nat.zero_le _)) hk2_pos) _
  have htail_lt : qSum (fun i => QRat.ofNat (w (M + i + 1) * as2Count S (k / (M + i + 1))) / QRat.ofNat (k * k)) (k - M) < ε / 3 := by
    have hterm_le : ∀ i, i < k - M →
        QRat.ofNat (w (M + i + 1) * as2Count S (k / (M + i + 1))) / QRat.ofNat (k * k) ≤
        2 * (QRat.ofNat (w (M + i + 1)) / QRat.ofNat ((M + i + 1) * (M + i + 1))) := by
      intro i _
      let m := M + i + 1
      have hm1 : 1 ≤ m := by omega
      have hm2_pos : (0 : QRat) < QRat.ofNat (m * m) := QRat.ofNat_pos (Nat.mul_pos hm1 hm1)
      have has2 := as2Count_le_two_sq hS (k / m)
      have hkm : m * (k / m) ≤ k := Nat.mul_div_le k m
      have hsq : QRat.ofNat ((k / m) * (k / m)) / QRat.ofNat (k * k) ≤ (1 : QRat) / QRat.ofNat (m * m) := by
        rw [QRat.div_le_iff hk2_pos, QRat.div_eq_mul_inv, QRat.one_mul, QRat.mul_comm,
            ← QRat.div_eq_mul_inv, QRat.le_div_iff hm2_pos, ← QRat.ofNat_mul, Nat.mul_comm]
        have : (m * m) * ((k / m) * (k / m)) = (m * (k / m)) * (m * (k / m)) := by ac_rfl
        rw [this]; exact QRat.ofNat_le_ofNat.mpr (Nat.mul_le_mul hkm hkm)
      rw [QRat.ofNat_mul, QRat.div_eq_mul_inv, QRat.mul_assoc]
      have h1 : QRat.ofNat (as2Count S (k / m)) * QRat.inv (QRat.ofNat (k * k)) ≤
                2 * ((1 : QRat) / QRat.ofNat (m * m)) := by
        calc QRat.ofNat (as2Count S (k / m)) * QRat.inv (QRat.ofNat (k * k))
            ≤ (2 * QRat.ofNat ((k / m) * (k / m))) * QRat.inv (QRat.ofNat (k * k)) :=
              QRat.mul_le_mul_of_nonneg_right has2 (QRat.le_of_lt (QRat.inv_pos hk2_pos))
          _ = 2 * (QRat.ofNat ((k / m) * (k / m)) / QRat.ofNat (k * k)) := QRat.mul_assoc _ _ _
          _ ≤ 2 * ((1 : QRat) / QRat.ofNat (m * m)) := QRat.mul_le_mul_of_nonneg_left hsq (QRat.le_of_lt QRat.zero_lt_two)
      calc QRat.ofNat (w m) * (QRat.ofNat (as2Count S (k / m)) * QRat.inv (QRat.ofNat (k * k)))
          ≤ QRat.ofNat (w m) * (2 * ((1 : QRat) / QRat.ofNat (m * m))) :=
            QRat.mul_le_mul_of_nonneg_left h1 (QRat.ofNat_le_ofNat.mpr (Nat.zero_le _))
        _ = 2 * (QRat.ofNat (w m) / QRat.ofNat (m * m)) := by
            rw [QRat.div_eq_mul_inv, QRat.div_eq_mul_inv, QRat.one_mul]; ac_rfl
    have hle1 : qSum (fun i => QRat.ofNat (w (M + i + 1) * as2Count S (k / (M + i + 1))) / QRat.ofNat (k * k)) (k - M) ≤
                2 * (W k - W M) := by
      have h1 := qSum_mono_fun_lt hterm_le
      rw [qSum_mul_left] at h1
      have hW_diff : qSum (fun i => QRat.ofNat (w (M + i + 1)) / QRat.ofNat ((M + i + 1) * (M + i + 1))) (k - M) = W k - W M := by
        have hsp := qSum_split (fun j => QRat.ofNat (w (j + 1)) / QRat.ofNat ((j + 1) * (j + 1))) M (k - M)
        rw [← hk_split] at hsp
        change _ = W k - W M
        have hWsp : W k = W M + qSum (fun i => QRat.ofNat (w (M + i + 1)) / QRat.ofNat ((M + i + 1) * (M + i + 1))) (k - M) := hsp
        rw [hWsp, QRat.add_comm, QRat.add_sub_cancel]
      rwa [hW_diff] at h1
    have h2 : 2 * (W k - W M) ≤ 2 * (ε / 12) :=
      QRat.mul_le_mul_of_nonneg_left (hMW M k hM_ge_W hk_M) (QRat.le_of_lt QRat.zero_lt_two)
    have h3 : 2 * (ε / 12) < ε / 3 := by
      have h12 : (12 : QRat) = 4 * 3 := by change QRat.ofNat (4 * 3) = QRat.ofNat 4 * QRat.ofNat 3; exact QRat.ofNat_mul 4 3
      have h12pos : (0 : QRat) < 12 := QRat.ofNat_pos (n := 12) (by omega)
      have hne12 := QRat.ne_zero_of_pos h12pos
      have hne3 := QRat.ne_zero_of_pos QRat.zero_lt_three
      have heq : 2 * (ε / 12) = ε / 6 := by
        apply QRat.mul_right_cancel hne12
        rw [QRat.div_eq_mul_inv, QRat.div_eq_mul_inv]
        have h12' : (12 : QRat) = 2 * 6 := by change QRat.ofNat (2 * 6) = QRat.ofNat 2 * QRat.ofNat 6; exact QRat.ofNat_mul 2 6
        have e1 : 2 * (ε * QRat.inv 12) * 12 = 2 * ε * (QRat.inv 12 * 12) := by ac_rfl
        have e2 : ε * QRat.inv 6 * 12 = 2 * ε * (QRat.inv 6 * 6) := by rw [h12']; ac_rfl
        rw [e1, e2, QRat.inv_mul_cancel hne12, QRat.inv_mul_cancel (QRat.ne_zero_of_pos QRat.zero_lt_six)]
      rw [heq]
      have hhalf6 : ε / 6 + ε / 6 = ε / 3 := by
        apply QRat.mul_right_cancel (QRat.ne_zero_of_pos QRat.zero_lt_six)
        rw [QRat.add_mul, QRat.div_eq_mul_inv, QRat.div_eq_mul_inv, QRat.mul_assoc,
            QRat.inv_mul_cancel (QRat.ne_zero_of_pos QRat.zero_lt_six), QRat.mul_one]
        have h6eq : (6 : QRat) = 2 * 3 := by change QRat.ofNat (2 * 3) = QRat.ofNat 2 * QRat.ofNat 3; exact QRat.ofNat_mul 2 3
        have e2 : ε * QRat.inv 3 * 6 = ε * 2 * (QRat.inv 3 * 3) := by rw [h6eq]; ac_rfl
        rw [e2, QRat.inv_mul_cancel hne3, QRat.mul_one]
        have h2eq : (2 : QRat) = 1 + 1 := by change QRat.ofNat (1 + 1) = QRat.ofNat 1 + QRat.ofNat 1; exact QRat.ofNat_add 1 1
        rw [h2eq, QRat.mul_add, QRat.mul_one]
      have := QRat.add_lt_add_left hε6 (ε / 6)
      rwa [QRat.add_zero, hhalf6] at this
    exact QRat.lt_of_le_of_lt (QRat.le_trans hle1 h2) h3
  -- 2. Head bound: `< ε / 3 + ε / 3`
  have hhead_lt :
      QRat.abs (qSum (fun j => QRat.ofNat (w (j + 1) * as2Count S (k / (j + 1))) / QRat.ofNat (k * k)) M -
                cS_approx S M * W M) < ε / 3 + ε / 3 := by
    dsimp only [W]
    rw [← qSum_mul_left, ← qSum_sub]
    have htri := qSum_abs_le
      (fun j => QRat.ofNat (w (j + 1) * as2Count S (k / (j + 1))) / QRat.ofNat (k * k) -
                cS_approx S M * (QRat.ofNat (w (j + 1)) / QRat.ofNat ((j + 1) * (j + 1)))) M
    obtain ⟨c₀', hc0', hcs_bdd⟩ := cS_approx_bounds hS hB_S
    have hcs_le1 : cS_approx S M ≤ 1 := (hcs_bdd M hM1).2
    have hcs_nn : 0 ≤ cS_approx S M := QRat.le_trans (QRat.le_of_lt hc0') (hcs_bdd M hM1).1
    have hterm : ∀ j, j < M →
        QRat.abs (QRat.ofNat (w (j + 1) * as2Count S (k / (j + 1))) / QRat.ofNat (k * k) -
                  cS_approx S M * (QRat.ofNat (w (j + 1)) / QRat.ofNat ((j + 1) * (j + 1)))) ≤
        ((ε / 3) / B_W + QRat.ofNat (2 * M) / QRat.ofNat k) *
        (QRat.ofNat (w (j + 1)) / QRat.ofNat ((j + 1) * (j + 1))) := by
      intro j hj
      let m := j + 1
      let y := k / m
      have hm1 : 1 ≤ m := by omega
      have hm_le : m ≤ M := by omega
      have hy_ge : Y₀ ≤ y := (Nat.le_div_iff_mul_le hm1).mpr (by
        calc Y₀ * m ≤ Y₀ * M := Nat.mul_le_mul_left Y₀ hm_le
          _ = M * Y₀ := Nat.mul_comm _ _
          _ ≤ k := hk_MY)
      have hy1 : 1 ≤ y := Nat.le_trans hY₀1 hy_ge
      have hy2_pos : (0 : QRat) < QRat.ofNat (y * y) := QRat.ofNat_pos (Nat.mul_pos hy1 hy1)
      have hm2_pos : (0 : QRat) < QRat.ofNat (m * m) := QRat.ofNat_pos (Nat.mul_pos hm1 hm1)
      have hfactor : QRat.ofNat (w m * as2Count S y) / QRat.ofNat (k * k) -
                     cS_approx S M * (QRat.ofNat (w m) / QRat.ofNat (m * m)) =
                     QRat.ofNat (w m) * (QRat.ofNat (as2Count S y) / QRat.ofNat (k * k) -
                                         cS_approx S M * ((1 : QRat) / QRat.ofNat (m * m))) := by
        rw [QRat.mul_sub, QRat.ofNat_mul]
        congr 1
        · rw [QRat.div_eq_mul_inv, QRat.div_eq_mul_inv, QRat.mul_assoc]
        · rw [QRat.div_eq_mul_inv, QRat.div_eq_mul_inv, QRat.one_mul]; ac_rfl
      rw [hfactor]
      have habs_w : QRat.abs (QRat.ofNat (w m) * (QRat.ofNat (as2Count S y) / QRat.ofNat (k * k) -
                              cS_approx S M * ((1 : QRat) / QRat.ofNat (m * m)))) ≤
                    QRat.ofNat (w m) * QRat.abs (QRat.ofNat (as2Count S y) / QRat.ofNat (k * k) -
                              cS_approx S M * ((1 : QRat) / QRat.ofNat (m * m))) := by
        have hw_nn : (0 : QRat) ≤ QRat.ofNat (w m) := QRat.ofNat_le_ofNat.mpr (Nat.zero_le _)
        rw [QRat.abs_le]
        refine ⟨?_, QRat.mul_le_mul_of_nonneg_left (QRat.le_abs_self _) hw_nn⟩
        have h3 := QRat.mul_le_mul_of_nonneg_left
          (QRat.neg_le_abs_self (QRat.ofNat (as2Count S y) / QRat.ofNat (k * k) - cS_approx S M * ((1 : QRat) / QRat.ofNat (m * m)))) hw_nn
        rw [QRat.mul_neg] at h3
        have h4 := QRat.neg_le_neg h3
        simpa [QRat.neg_neg] using h4
      have hinner : QRat.abs (QRat.ofNat (as2Count S y) / QRat.ofNat (k * k) -
                              cS_approx S M * ((1 : QRat) / QRat.ofNat (m * m))) ≤
                    ((ε / 3) / B_W + QRat.ofNat (2 * M) / QRat.ofNat k) * ((1 : QRat) / QRat.ofNat (m * m)) := by
        have hmid := QRat.abs_sub_le
          (QRat.ofNat (as2Count S y) / QRat.ofNat (k * k))
          (cS_approx S M * (QRat.ofNat (y * y) / QRat.ofNat (k * k)))
          (cS_approx S M * ((1 : QRat) / QRat.ofNat (m * m)))
        have hy2k2_nn : 0 ≤ QRat.ofNat (y * y) / QRat.ofNat (k * k) := QRat.le_of_lt (QRat.div_pos hy2_pos hk2_pos)
        have hmy : m * y ≤ k := Nat.mul_div_le k m
        have hy2k2_le : QRat.ofNat (y * y) / QRat.ofNat (k * k) ≤ (1 : QRat) / QRat.ofNat (m * m) := by
          rw [QRat.div_le_iff hk2_pos, QRat.div_eq_mul_inv, QRat.one_mul, QRat.mul_comm,
              ← QRat.div_eq_mul_inv, QRat.le_div_iff hm2_pos, ← QRat.ofNat_mul, Nat.mul_comm]
          have : (m * m) * (y * y) = (m * y) * (m * y) := by ac_rfl
          rw [this]; exact QRat.ofNat_le_ofNat.mpr (Nat.mul_le_mul hmy hmy)
        have hs1 : QRat.abs (QRat.ofNat (as2Count S y) / QRat.ofNat (k * k) -
                             cS_approx S M * (QRat.ofNat (y * y) / QRat.ofNat (k * k))) ≤
                   ((ε / 3) / B_W) * ((1 : QRat) / QRat.ofNat (m * m)) := by
          have hfac : QRat.ofNat (as2Count S y) / QRat.ofNat (k * k) -
                      cS_approx S M * (QRat.ofNat (y * y) / QRat.ofNat (k * k)) =
                      (QRat.ofNat (as2Count S y) / QRat.ofNat (y * y) - cS_approx S M) *
                      (QRat.ofNat (y * y) / QRat.ofNat (k * k)) := by
            rw [QRat.sub_mul]; congr 1
            rw [QRat.div_eq_mul_inv, QRat.div_eq_mul_inv, QRat.div_eq_mul_inv]
            have e : QRat.ofNat (as2Count S y) * QRat.inv (QRat.ofNat (y * y)) *
                     (QRat.ofNat (y * y) * QRat.inv (QRat.ofNat (k * k))) =
                     QRat.ofNat (as2Count S y) * QRat.inv (QRat.ofNat (k * k)) *
                     (QRat.inv (QRat.ofNat (y * y)) * QRat.ofNat (y * y)) := by ac_rfl
            rw [e, QRat.inv_mul_cancel (QRat.ne_zero_of_pos hy2_pos), QRat.mul_one]
          rw [hfac]
          have habs_m : QRat.abs ((QRat.ofNat (as2Count S y) / QRat.ofNat (y * y) - cS_approx S M) *
                                  (QRat.ofNat (y * y) / QRat.ofNat (k * k))) ≤
                        QRat.abs (QRat.ofNat (as2Count S y) / QRat.ofNat (y * y) - cS_approx S M) *
                        (QRat.ofNat (y * y) / QRat.ofNat (k * k)) := by
            rw [QRat.abs_le]
            refine ⟨?_, QRat.mul_le_mul_of_nonneg_right (QRat.le_abs_self _) hy2k2_nn⟩
            have h3 := QRat.mul_le_mul_of_nonneg_right
              (QRat.neg_le_abs_self (QRat.ofNat (as2Count S y) / QRat.ofNat (y * y) - cS_approx S M)) hy2k2_nn
            rw [QRat.neg_mul] at h3
            have h4 := QRat.neg_le_neg h3
            simpa [QRat.neg_neg, QRat.neg_mul] using h4
          exact QRat.le_trans habs_m (QRat.mul_le_mul (QRat.le_of_lt (hY₀ y hy_ge)) hy2k2_le hy2k2_nn (QRat.le_of_lt hη_pos))
        have hs2 : QRat.abs (cS_approx S M * (QRat.ofNat (y * y) / QRat.ofNat (k * k)) -
                             cS_approx S M * ((1 : QRat) / QRat.ofNat (m * m))) ≤
                   (QRat.ofNat (2 * M) / QRat.ofNat k) * ((1 : QRat) / QRat.ofNat (m * m)) := by
          rw [QRat.abs_sub_comm, ← QRat.mul_sub]
          have hdiff_nn : 0 ≤ (1 : QRat) / QRat.ofNat (m * m) - QRat.ofNat (y * y) / QRat.ofNat (k * k) := by
            have := QRat.add_le_add_right hy2k2_le (-(QRat.ofNat (y * y) / QRat.ofNat (k * k)))
            simpa [QRat.sub_eq_add_neg, QRat.add_neg_cancel] using this
          rw [QRat.abs_of_nonneg (QRat.mul_nonneg hcs_nn hdiff_nn)]
          -- `1/m² - y²/k² = (k² - (m*y)²) / (m² * k²) ≤ (2 * m * k) / (m² * k²) ≤ (2 * M / k) * (1 / m²)`!
          have hk_lt : k ≤ m * y + m := by
            have hdiv : m * y + k % m = k := Nat.div_add_mod k m
            have hmod : k % m < m := Nat.mod_lt k hm1
            omega
          have hsq_diff : k * k ≤ (m * y) * (m * y) + 2 * M * k := by
            have h1 : k * k ≤ (m * y + m) * k := Nat.mul_le_mul_right k hk_lt
            have h2 : m * y * k ≤ m * y * (m * y + m) := Nat.mul_le_mul_left (m * y) hk_lt
            have h3 : (m * y) * m ≤ M * k := by
              calc (m * y) * m = m * (m * y) := by ac_rfl
                _ ≤ M * k := Nat.mul_le_mul hm_le hmy
            have h4 : m * k ≤ M * k := Nat.mul_le_mul_right k hm_le
            rw [Nat.add_mul] at h1; rw [Nat.mul_add] at h2
            have h2Mk : M * k + M * k = 2 * M * k := by
              calc M * k + M * k = (1 + 1) * (M * k) := (by rw [Nat.add_mul, Nat.one_mul] : (1 + 1) * (M * k) = M * k + M * k).symm
                _ = 2 * M * k := by ac_rfl
            calc k * k ≤ m * y * k + m * k := h1
              _ ≤ (m * y * (m * y) + m * y * m) + M * k := Nat.add_le_add h2 h4
              _ ≤ (m * y * (m * y) + M * k) + M * k := Nat.add_le_add_right (Nat.add_le_add_left h3 _) _
              _ = (m * y) * (m * y) + (M * k + M * k) := Nat.add_assoc _ _ _
              _ = (m * y) * (m * y) + 2 * M * k := by rw [h2Mk]
          have hdiff_le : (1 : QRat) / QRat.ofNat (m * m) - QRat.ofNat (y * y) / QRat.ofNat (k * k) ≤
                          (QRat.ofNat (2 * M) / QRat.ofNat k) * ((1 : QRat) / QRat.ofNat (m * m)) := by
            have hmk2_pos : (0 : QRat) < QRat.ofNat (m * m * (k * k)) :=
              QRat.ofNat_pos (Nat.mul_pos (Nat.mul_pos hm1 hm1) (Nat.mul_pos hk1 hk1))
            have hne_m2 := QRat.ne_zero_of_pos hm2_pos
            have hne_k2 := QRat.ne_zero_of_pos hk2_pos
            have hne_k := QRat.ne_zero_of_pos (QRat.ofNat_pos hk1)
            have hmul_le : ((1 : QRat) / QRat.ofNat (m * m) - QRat.ofNat (y * y) / QRat.ofNat (k * k)) *
                           QRat.ofNat (m * m * (k * k)) ≤
                           ((QRat.ofNat (2 * M) / QRat.ofNat k) * ((1 : QRat) / QRat.ofNat (m * m))) *
                           QRat.ofNat (m * m * (k * k)) := by
              rw [QRat.sub_mul, QRat.ofNat_mul (m * m) (k * k)]
              have t1 : ((1 : QRat) / QRat.ofNat (m * m)) * (QRat.ofNat (m * m) * QRat.ofNat (k * k)) = QRat.ofNat (k * k) := by
                rw [QRat.div_eq_mul_inv, QRat.one_mul, ← QRat.mul_assoc, QRat.inv_mul_cancel hne_m2, QRat.one_mul]
              have t2 : (QRat.ofNat (y * y) / QRat.ofNat (k * k)) * (QRat.ofNat (m * m) * QRat.ofNat (k * k)) =
                        QRat.ofNat ((m * y) * (m * y)) := by
                rw [QRat.div_eq_mul_inv]
                have e : QRat.ofNat (y * y) * QRat.inv (QRat.ofNat (k * k)) * (QRat.ofNat (m * m) * QRat.ofNat (k * k)) =
                         (QRat.ofNat (m * m) * QRat.ofNat (y * y)) * (QRat.inv (QRat.ofNat (k * k)) * QRat.ofNat (k * k)) := by ac_rfl
                rw [e, QRat.inv_mul_cancel hne_k2, QRat.mul_one, ← QRat.ofNat_mul]; congr 1; ac_rfl
              have t3 : (QRat.ofNat (2 * M) / QRat.ofNat k) * ((1 : QRat) / QRat.ofNat (m * m)) *
                        (QRat.ofNat (m * m) * QRat.ofNat (k * k)) = QRat.ofNat (2 * M * k) := by
                rw [QRat.div_eq_mul_inv, QRat.div_eq_mul_inv, QRat.one_mul, QRat.ofNat_mul k k]
                have e : QRat.ofNat (2 * M) * QRat.inv (QRat.ofNat k) * QRat.inv (QRat.ofNat (m * m)) *
                         (QRat.ofNat (m * m) * (QRat.ofNat k * QRat.ofNat k)) =
                         (QRat.ofNat (2 * M) * QRat.ofNat k) *
                         ((QRat.inv (QRat.ofNat k) * QRat.ofNat k) * (QRat.inv (QRat.ofNat (m * m)) * QRat.ofNat (m * m))) := by ac_rfl
                rw [e, QRat.inv_mul_cancel hne_k, QRat.inv_mul_cancel hne_m2, QRat.mul_one, QRat.mul_one, ← QRat.ofNat_mul]
              rw [t1, t2, t3]
              have hq := QRat.ofNat_le_ofNat.mpr hsq_diff
              rw [QRat.ofNat_add] at hq
              have h1 := QRat.add_le_add_right hq (-QRat.ofNat ((m * y) * (m * y)))
              have hr : (QRat.ofNat ((m * y) * (m * y)) + QRat.ofNat (2 * M * k)) +
                        -QRat.ofNat ((m * y) * (m * y)) = QRat.ofNat (2 * M * k) := by
                rw [QRat.add_comm (QRat.ofNat ((m * y) * (m * y))), QRat.add_assoc, QRat.add_neg_cancel, QRat.add_zero]
              rwa [hr] at h1
            have hmul_inv := QRat.mul_le_mul_of_nonneg_right hmul_le (QRat.le_of_lt (QRat.inv_pos hmk2_pos))
            have hne := QRat.ne_zero_of_pos hmk2_pos
            rwa [QRat.mul_assoc, QRat.mul_assoc, QRat.mul_inv_cancel hne, QRat.mul_one, QRat.mul_one] at hmul_inv
          calc cS_approx S M * ((1 : QRat) / QRat.ofNat (m * m) - QRat.ofNat (y * y) / QRat.ofNat (k * k))
              ≤ 1 * ((QRat.ofNat (2 * M) / QRat.ofNat k) * ((1 : QRat) / QRat.ofNat (m * m))) :=
                QRat.mul_le_mul hcs_le1 hdiff_le hdiff_nn QRat.zero_le_one
            _ = (QRat.ofNat (2 * M) / QRat.ofNat k) * ((1 : QRat) / QRat.ofNat (m * m)) := QRat.one_mul _
        rw [QRat.add_mul]
        exact QRat.le_trans hmid (QRat.add_le_add hs1 hs2)
      calc QRat.abs (QRat.ofNat (w m) * _)
          ≤ QRat.ofNat (w m) * QRat.abs _ := habs_w
        _ ≤ QRat.ofNat (w m) * (((ε / 3) / B_W + QRat.ofNat (2 * M) / QRat.ofNat k) * ((1 : QRat) / QRat.ofNat (m * m))) :=
            QRat.mul_le_mul_of_nonneg_left hinner (QRat.ofNat_le_ofNat.mpr (Nat.zero_le _))
        _ = ((ε / 3) / B_W + QRat.ofNat (2 * M) / QRat.ofNat k) * (QRat.ofNat (w m) / QRat.ofNat (m * m)) := by
            rw [QRat.div_eq_mul_inv (1 : QRat), QRat.div_eq_mul_inv (QRat.ofNat (w m)), QRat.one_mul]; ac_rfl
    have hsum_le := qSum_mono_fun_lt hterm
    rw [qSum_mul_left] at hsum_le
    have hW_M_nn : 0 ≤ W M := qSum_nonneg hW_nn M
    have hcoeff_nn : 0 ≤ (ε / 3) / B_W + QRat.ofNat (2 * M) / QRat.ofNat k := by
      have h1 := QRat.le_of_lt hη_pos
      have h2 := QRat.le_of_lt (QRat.div_pos (QRat.ofNat_pos (by omega : 0 < 2 * M)) (QRat.ofNat_pos hk1))
      calc (0 : QRat) = 0 + 0 := by rw [QRat.add_zero]
        _ ≤ _ := QRat.add_le_add h1 h2
    have hprod_le : ((ε / 3) / B_W + QRat.ofNat (2 * M) / QRat.ofNat k) * W M ≤
                    ((ε / 3) / B_W + QRat.ofNat (2 * M) / QRat.ofNat k) * B_W :=
      QRat.mul_le_mul_of_nonneg_left (hW_bdd M) hcoeff_nn
    have hprod_le' : ((ε / 3) / B_W + QRat.ofNat (2 * M) / QRat.ofNat k) * W M ≤
                     ((ε / 3) / B_W) * B_W + (QRat.ofNat (2 * M) / QRat.ofNat k) * B_W :=
      QRat.le_trans hprod_le (by rw [QRat.add_mul]; exact QRat.le_refl _)
    have hp1 : ((ε / 3) / B_W) * B_W = ε / 3 := by
      rw [QRat.div_eq_mul_inv, QRat.mul_assoc, QRat.inv_mul_cancel (QRat.ne_zero_of_pos hBW_pos), QRat.mul_one]
    have hp2 : (QRat.ofNat (2 * M) / QRat.ofNat k) * B_W < ε / 3 := by
      have hle_K1 : (QRat.ofNat (2 * M) / QRat.ofNat k) * B_W ≤ (QRat.ofNat (2 * M) * B_W) * ((1 : QRat) / QRat.ofNat K₁) := by
        have hinv := one_div_le_one_div (QRat.ofNat_pos hK₁1) (QRat.ofNat_le_ofNat.mpr hk_K1)
        have e1 : (QRat.ofNat (2 * M) / QRat.ofNat k) * B_W = (QRat.ofNat (2 * M) * B_W) * ((1 : QRat) / QRat.ofNat k) := by
          rw [QRat.div_eq_mul_inv, QRat.div_eq_mul_inv, QRat.one_mul]; ac_rfl
        rw [e1]; exact QRat.mul_le_mul_of_nonneg_left hinv (QRat.le_of_lt h2MB_pos)
      have hlt_K1 : (QRat.ofNat (2 * M) * B_W) * ((1 : QRat) / QRat.ofNat K₁) < ε / 3 := by
        have hmul := QRat.mul_lt_mul_of_pos_left hK₁ h2MB_pos
        have e2 : (QRat.ofNat (2 * M) * B_W) * ((ε / 3) / (QRat.ofNat (2 * M) * B_W)) = ε / 3 := by
          rw [QRat.div_eq_mul_inv, QRat.mul_comm (ε / 3), ← QRat.mul_assoc,
              QRat.mul_inv_cancel (QRat.ne_zero_of_pos h2MB_pos), QRat.one_mul]
        rwa [e2] at hmul
      exact QRat.lt_of_le_of_lt hle_K1 hlt_K1
    rw [hp1] at hprod_le'
    exact QRat.lt_of_le_of_lt (QRat.le_trans htri (QRat.le_trans hsum_le hprod_le'))
      (QRat.add_lt_add_of_le_of_lt (QRat.le_refl _) hp2)
  -- 3. Combine head and tail!
  rw [hsum_split]
  have hrearr :
      (qSum (fun j => QRat.ofNat (w (j + 1) * as2Count S (k / (j + 1))) / QRat.ofNat (k * k)) M +
       qSum (fun i => QRat.ofNat (w (M + i + 1) * as2Count S (k / (M + i + 1))) / QRat.ofNat (k * k)) (k - M)) -
      cS_approx S M * W M =
      (qSum (fun j => QRat.ofNat (w (j + 1) * as2Count S (k / (j + 1))) / QRat.ofNat (k * k)) M - cS_approx S M * W M) +
      qSum (fun i => QRat.ofNat (w (M + i + 1) * as2Count S (k / (M + i + 1))) / QRat.ofNat (k * k)) (k - M) := by
    simp only [QRat.sub_eq_add_neg]
    rw [QRat.add_assoc, QRat.add_comm _ (-(cS_approx S M * W M)), ← QRat.add_assoc]
  rw [hrearr]
  have h3thirds : (ε / 3 + ε / 3) + ε / 3 = ε := by
    rw [QRat.div_eq_mul_inv]
    have h111 : ((1 : QRat) + 1 + 1) = 3 := by
      change QRat.ofNat 1 + QRat.ofNat 1 + QRat.ofNat 1 = QRat.ofNat 3
      rw [← QRat.ofNat_add, ← QRat.ofNat_add]
    have e : ε * QRat.inv 3 + ε * QRat.inv 3 + ε * QRat.inv 3 = ε * ((1 + 1 + 1) * QRat.inv 3) := by
      rw [QRat.add_mul, QRat.add_mul, QRat.one_mul, QRat.mul_add, QRat.mul_add]
    rw [e, h111, QRat.mul_inv_cancel (QRat.ne_zero_of_pos QRat.zero_lt_three), QRat.mul_one]
  have h1 := QRat.abs_add
    (qSum (fun j => QRat.ofNat (w (j + 1) * as2Count S (k / (j + 1))) / QRat.ofNat (k * k)) M - cS_approx S M * W M)
    (qSum (fun i => QRat.ofNat (w (M + i + 1) * as2Count S (k / (M + i + 1))) / QRat.ofNat (k * k)) (k - M))
  rw [QRat.abs_of_nonneg htail_nn] at h1
  have h2 := QRat.lt_of_le_of_lt h1 (QRat.add_lt_add hhead_lt htail_lt)
  rwa [h3thirds] at h2

/-- Elementary ratio perturbation lemma in `QRat`:
    if `0 < b`, `0 < b₀`, `0 ≤ a₀`, `|a - a₀| ≤ δ`, `|b - b₀| ≤ δ`, then
    `|a / b - a₀ / b₀| ≤ δ * (b₀ + a₀) / (b * b₀)`. -/
theorem ratio_approx_bound {a b a₀ b₀ δ : QRat}
    (hb : 0 < b) (hb₀ : 0 < b₀) (ha₀ : 0 ≤ a₀)
    (ha : QRat.abs (a - a₀) ≤ δ) (hbd : QRat.abs (b - b₀) ≤ δ) :
    QRat.abs (a / b - a₀ / b₀) ≤ δ * (b₀ + a₀) / (b * b₀) := by
  have hbb₀ : 0 < b * b₀ := QRat.mul_pos hb hb₀
  have hne_b := QRat.ne_zero_of_pos hb
  have hne_b₀ := QRat.ne_zero_of_pos hb₀
  have hne_bb₀ := QRat.ne_zero_of_pos hbb₀
  have hEq : a / b - a₀ / b₀ = ((a - a₀) * b₀ + a₀ * (b₀ - b)) / (b * b₀) := by
    apply QRat.mul_right_cancel hne_bb₀
    rw [QRat.div_eq_mul_inv (_ + _), QRat.mul_assoc, QRat.inv_mul_cancel hne_bb₀, QRat.mul_one]
    rw [QRat.sub_mul, QRat.sub_mul, QRat.mul_sub]
    have t1 : (a / b) * (b * b₀) = a * b₀ := by
      rw [QRat.div_eq_mul_inv]
      have e : a * QRat.inv b * (b * b₀) = a * b₀ * (QRat.inv b * b) := by ac_rfl
      rw [e, QRat.inv_mul_cancel hne_b, QRat.mul_one]
    have t2 : (a₀ / b₀) * (b * b₀) = a₀ * b := by
      rw [QRat.div_eq_mul_inv]
      have e : a₀ * QRat.inv b₀ * (b * b₀) = a₀ * b * (QRat.inv b₀ * b₀) := by ac_rfl
      rw [e, QRat.inv_mul_cancel hne_b₀, QRat.mul_one]
    rw [t1, t2]
    simp only [QRat.sub_eq_add_neg]
    symm
    rw [QRat.add_assoc, ← QRat.add_assoc (-(a₀ * b₀)), QRat.neg_add_cancel, QRat.zero_add]
  have habs_div : ∀ x y c : QRat, 0 < y → QRat.abs x ≤ c → QRat.abs (x / y) ≤ c / y := by
    intro x y c hy hle
    have ⟨hlo, hhi⟩ := QRat.abs_le.mp hle
    rw [QRat.abs_le]
    refine ⟨?_, QRat.div_le_div_of_nonneg_right hhi hy⟩
    have hneg : -(c / y) = (-c) / y := by rw [QRat.div_eq_mul_inv, QRat.div_eq_mul_inv, QRat.neg_mul]
    rw [hneg]; exact QRat.div_le_div_of_nonneg_right hlo hy
  have habs_mul_r : ∀ x y : QRat, 0 ≤ y → QRat.abs (x * y) ≤ QRat.abs x * y := by
    intro x y hy; rw [QRat.abs_le]
    refine ⟨?_, QRat.mul_le_mul_of_nonneg_right (QRat.le_abs_self x) hy⟩
    have h := QRat.mul_le_mul_of_nonneg_right (QRat.neg_le_abs_self x) hy
    rw [QRat.neg_mul] at h; simpa [QRat.neg_neg, QRat.neg_mul] using QRat.neg_le_neg h
  rw [hEq]
  apply habs_div _ _ _ hbb₀
  have h1 : QRat.abs ((a - a₀) * b₀) ≤ δ * b₀ :=
    QRat.le_trans (habs_mul_r (a - a₀) b₀ (QRat.le_of_lt hb₀))
      (QRat.mul_le_mul_of_nonneg_right ha (QRat.le_of_lt hb₀))
  have h2 : QRat.abs (a₀ * (b₀ - b)) ≤ δ * a₀ := by
    rw [QRat.mul_comm a₀]
    have hcomm : QRat.abs (b₀ - b) ≤ δ := by rw [QRat.abs_sub_comm]; exact hbd
    exact QRat.le_trans (habs_mul_r (b₀ - b) a₀ ha₀) (QRat.mul_le_mul_of_nonneg_right hcomm ha₀)
  rw [QRat.mul_add]
  exact QRat.le_trans (QRat.abs_add _ _) (QRat.add_le_add h1 h2)

/-- Interior case `0 < α < 1` of MO 512552, realized by `G = AS2 (S_α α) × DP (P_α α)`. -/
theorem case_interior (α : Real) (h0 : Real.zero < α) (h1 : α < Real.one) :
    ∃ (G : Type) (_ : Group G),
      IsInfinite G ∧ IsResiduallyFinite G ∧
      ∃ (N S : Nat → Nat),
        (∀ k : Nat, 1 ≤ k →
          IsSubgroupCount G k (S k) ∧ IsNormalSubgroupCount G k (N k) ∧ 1 ≤ S k) ∧
        Real.TendstoRat (fun k => QRat.ofNat (N k) / QRat.ofNat (S k)) α := by
  have h1le : α ≤ Real.one := (Real.lt_iff_le_not_le.mp h1).1
  let P := P_α α
  let S := S_α α
  have hP := P_α_spec α
  have hS := S_α_spec α
  have hS2 := S_α_two α
  have hPS := P_α_imp_S_α α
  have hP3 : ∀ p, P p = true → 3 ≤ p := fun p hp => (hP p hp).2
  obtain ⟨B_S, hB_S⟩ := recipSumUpTo_S_α_bounded α h0 h1le
  have hmiss := exists_prime_not_in_S hB_S
  letI := DP.groupInst hP3
  refine ⟨AS2 S × DP P, inferInstance, isInfinite_prod_AS2_DP hP3,
    isResiduallyFinite_prod_AS2_DP hP hmiss,
    prodNormalCount P S, prodSubgroupCount P S,
    fun k hk => ⟨isSubgroupCount_prod hP hS2 hPS k,
                 isNormalSubgroupCount_prod hP hS2 hPS k,
                 prodSubgroupCount_pos P S hk⟩, ?_⟩
  -- Prove `Real.TendstoRat (fun k => prodNormalCount P S k / prodSubgroupCount P S k) α`!
  obtain ⟨BX, _, hBX⟩ := greedyX_bounded α h0 h1le
  have hBX_ge1 : (1 : QRat) ≤ BX := QRat.le_trans (greedyX_ge_one α 0) (hBX 0)
  have hBX_pos : (0 : QRat) < BX := QRat.lt_of_lt_of_le QRat.zero_lt_one hBX_ge1
  obtain ⟨c₀, hc₀_pos, hc₀_bdd⟩ := cS_approx_bounds hS hB_S
  have ⟨hsand_up, hsand_lo⟩ := dpSum_sandwich α
  -- Uniform bounds on `dpNormalSeries` and `dpSubgroupSeries`:
  have hNorm_bdd : ∀ M, dpNormalSeries P M ≤ 2 := by
    intro M
    have hM2 : M ≤ 2 * (M + 1) := by omega
    have hmono : dpNormalSeries P M ≤ dpNormalSeries P (2 * (M + 1)) :=
      qSum_mono_len (fun j => QRat.div_nonneg (QRat.ofNat_le_ofNat.mpr (Nat.zero_le _))
        (QRat.ofNat_pos (Nat.mul_pos (Nat.zero_lt_succ j) (Nat.zero_lt_succ j)))) hM2
    rw [(dpSeries_exact hP (M + 1) (by omega)).1] at hmono
    have hY2 : dpYSum P (M + 1) ≤ 2 := QRat.le_trans (hsand_up (M + 1)).2 (QRat.le_of_lt (greedyY_lt_two α (M + 1)))
    have hY4 : dpYSum P (M + 1) / 4 ≤ 1 := by
      rw [QRat.div_le_iff QRat.zero_lt_four, QRat.one_mul]
      exact QRat.le_trans hY2 (by change QRat.ofNat 2 ≤ QRat.ofNat 4; exact QRat.ofNat_le_ofNat.mpr (by omega))
    calc dpNormalSeries P M ≤ 1 + dpYSum P (M + 1) / 4 := hmono
      _ ≤ 1 + 1 := QRat.add_le_add_left hY4 1
      _ = 2 := by change QRat.ofNat 1 + QRat.ofNat 1 = QRat.ofNat 2; rw [← QRat.ofNat_add]
  have hSub_bdd : ∀ M, dpSubgroupSeries P M ≤ BX + 1 := by
    intro M
    have hM2 : M ≤ 2 * (M + 1) := by omega
    have hmono : dpSubgroupSeries P M ≤ dpSubgroupSeries P (2 * (M + 1)) :=
      qSum_mono_len (fun j => QRat.div_nonneg (QRat.ofNat_le_ofNat.mpr (Nat.zero_le _))
        (QRat.ofNat_pos (Nat.mul_pos (Nat.zero_lt_succ j) (Nat.zero_lt_succ j)))) hM2
    rw [(dpSeries_exact hP (M + 1) (by omega)).2] at hmono
    have hXle : dpXSum P (2 * (M + 1)) ≤ BX := QRat.le_trans (hsand_up (2 * (M + 1))).1 (hBX (2 * (M + 1)))
    have hY2 : dpYSum P (M + 1) ≤ 2 := QRat.le_trans (hsand_up (M + 1)).2 (QRat.le_of_lt (greedyY_lt_two α (M + 1)))
    have hY4 : dpYSum P (M + 1) / 4 ≤ 1 := by
      rw [QRat.div_le_iff QRat.zero_lt_four, QRat.one_mul]
      exact QRat.le_trans hY2 (by change QRat.ofNat 2 ≤ QRat.ofNat 4; exact QRat.ofNat_le_ofNat.mpr (by omega))
    exact QRat.le_trans hmono (QRat.add_le_add hXle hY4)
  -- Now prove `TendstoRat`: given `ε > 0`, find `K` such that for all `k ≥ K`, `|N_k / S_k - α| ≤ ε`!
  intro ε hε
  have hε2 : 0 < ε / 2 := QRat.half_pos hε
  -- Step 1: Pick `n₁` from `greedyRho_tendsto` so `|greedyRho α n - α| ≤ ε / 2` for `n ≥ n₁`.
  obtain ⟨n₁, hn₁⟩ := greedyRho_tendsto α h0 h1le (ε / 2) hε2
  -- Step 2: Pick tolerance `δ > 0` for the ratio approximation!
  -- Here `a₀ = cS_approx S (2 * M) * (1 + greedyY α n / 4) ≤ 2`,
  -- `b₀ = cS_approx S (2 * M) * (greedyX α n + greedyY α n / 4) ∈ [c₀, BX + 1]`.
  -- If `|a - a₀| < δ` and `|b - b₀| < δ` with `δ ≤ c₀ / 2`, then `b ≥ c₀ / 2`, so
  -- `|a / b - a₀ / b₀| ≤ δ * (BX + 3) / ((c₀ / 2) * c₀)`!
  let denom_scale : QRat := (c₀ / 2) * c₀
  have hds_pos : 0 < denom_scale := QRat.mul_pos (QRat.half_pos hc₀_pos) hc₀_pos
  have hBX3_pos : 0 < BX + 3 := QRat.lt_of_lt_of_le (QRat.ofNat_pos (n := 3) (by omega))
    (by have := QRat.add_le_add_right (QRat.le_of_lt hBX_pos) 3; rwa [QRat.zero_add] at this)
  let δ₁ : QRat := (ε / 2) * denom_scale / (BX + 3)
  have hδ₁_pos : 0 < δ₁ := QRat.div_pos (QRat.mul_pos hε2 hds_pos) hBX3_pos
  -- Choose `δ = min (c₀ / 2) δ₁` (using `if c₀ / 2 ≤ δ₁ then c₀ / 2 else δ₁`)!
  let δ : QRat := @ite _ (c₀ / 2 ≤ δ₁) (Classical.propDecidable _) (c₀ / 2) δ₁
  have hδ_pos : 0 < δ := by
    dsimp only [δ]; cases Classical.propDecidable (c₀ / 2 ≤ δ₁) with
    | isTrue _ => exact QRat.half_pos hc₀_pos
    | isFalse _ => exact hδ₁_pos
  have hδ_le_c02 : δ ≤ c₀ / 2 := by
    dsimp only [δ]; cases Classical.propDecidable (c₀ / 2 ≤ δ₁) with
    | isTrue _ => exact QRat.le_refl _
    | isFalse h => cases QRat.le_total (c₀ / 2) δ₁ with | inl h1 => exact absurd h1 h | inr h2 => exact h2
  have hδ_le_δ1 : δ ≤ δ₁ := by
    dsimp only [δ]; cases Classical.propDecidable (c₀ / 2 ≤ δ₁) with
    | isTrue h => exact h
    | isFalse _ => exact QRat.le_refl _
  have hδ2_pos : 0 < δ / 2 := QRat.half_pos hδ_pos
  -- Step 3: Pick `n₀ ≥ n₁` so `greedyX α K - greedyX α n₀ ≤ δ / 4` and `greedyY α K - greedyY α n₀ ≤ δ / 4`!
  have hδ4_pos : 0 < δ / 4 := QRat.div_pos hδ_pos QRat.zero_lt_four
  obtain ⟨nX, hnX⟩ := mono_bounded_cauchy (greedyX α) BX (greedyX_mono α) hBX (δ / 4) hδ4_pos
  obtain ⟨nY, hnY⟩ := mono_bounded_cauchy (greedyY α) 2 (greedyY_mono α)
    (fun n => QRat.le_of_lt (greedyY_lt_two α n)) (δ / 4) hδ4_pos
  let n₀ := max n₁ (max nX nY)
  have hn₀_n1 : n₁ ≤ n₀ := Nat.le_max_left _ _
  have hn₀_nX : nX ≤ n₀ := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hn₀_nY : nY ≤ n₀ := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  -- Step 4: Apply `conv_asymptotic` to `DP.dpNormalCountAt P` and `DP.dpSubgroupCountAt P` with tolerance `δ / 2`!
  obtain ⟨M_N, hMN1, hMN⟩ := conv_asymptotic hS hB_S (DP.dpNormalCountAt P) QRat.zero_lt_two hNorm_bdd (δ / 2) hδ2_pos
  have hBX1_pos : 0 < BX + 1 := QRat.lt_of_lt_of_le QRat.zero_lt_one
    (by have := QRat.add_le_add_right (QRat.le_of_lt hBX_pos) 1; rwa [QRat.zero_add] at this)
  obtain ⟨M_S, hMS1, hMS⟩ := conv_asymptotic hS hB_S (DP.dpSubgroupCountAt P) hBX1_pos hSub_bdd (δ / 2) hδ2_pos
  -- Choose `M = max (prodChosen α n₀) (max M_N M_S)` and use `2 * M`!
  let M := max (prodChosen α n₀) (max M_N M_S)
  have hM_pc : prodChosen α n₀ ≤ M := Nat.le_max_left _ _
  have hM_MN : M_N ≤ 2 * M := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) (Nat.le_mul_of_pos_left M (by omega))
  have hM_MS : M_S ≤ 2 * M := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) (Nat.le_mul_of_pos_left M (by omega))
  have hM1 : 1 ≤ M := Nat.le_trans (prodChosen_pos α n₀) hM_pc
  have h2M1 : 1 ≤ 2 * M := by omega
  obtain ⟨K_N, hKN1, hKN⟩ := hMN (2 * M) hM_MN
  obtain ⟨K_S, hKS1, hKS⟩ := hMS (2 * M) hM_MS
  refine ⟨max K_N K_S, fun k hk => ?_⟩
  have hk_N : K_N ≤ k := Nat.le_trans (Nat.le_max_left _ _) hk
  have hk_S : K_S ≤ k := Nat.le_trans (Nat.le_max_right _ _) hk
  have hk1 : 1 ≤ k := Nat.le_trans hKN1 hk_N
  have hk2_pos : (0 : QRat) < QRat.ofNat (k * k) := QRat.ofNat_pos (Nat.mul_pos hk1 hk1)
  -- Compare `dpXSum P (2*M)` with `greedyX α n₀`, and `dpYSum P M` with `greedyY α n₀`!
  have hX_diff : QRat.abs (dpXSum P (2 * M) - greedyX α n₀) ≤ δ / 4 := by
    have hlo : greedyX α n₀ ≤ dpXSum P (2 * M) :=
      QRat.le_trans (hsand_lo n₀).1 (dpXSum_mono P (by omega : prodChosen α n₀ ≤ 2 * M))
    have hhi : dpXSum P (2 * M) ≤ greedyX α (2 * M) := (hsand_up (2 * M)).1
    have hnn : 0 ≤ dpXSum P (2 * M) - greedyX α n₀ := by
      have := QRat.add_le_add_right hlo (-greedyX α n₀)
      simpa [QRat.sub_eq_add_neg, QRat.add_neg_cancel] using this
    rw [QRat.abs_of_nonneg hnn]
    have hmono_X : ∀ a b, a ≤ b → greedyX α a ≤ greedyX α b := by
      intro a b hab; induction b with
      | zero =>
        have ha : a = 0 := by omega
        rw [ha]; exact QRat.le_refl _
      | succ b ih =>
        by_cases h : a ≤ b
        · exact QRat.le_trans (ih h) (greedyX_mono α b)
        · have ha : a = b + 1 := by omega
          rw [ha]; exact QRat.le_refl _
    have hhi' : dpXSum P (2 * M) ≤ greedyX α (max n₀ (2 * M)) :=
      QRat.le_trans hhi (hmono_X (2 * M) (max n₀ (2 * M)) (Nat.le_max_right _ _))
    exact QRat.le_trans (QRat.add_le_add_right hhi' (-greedyX α n₀))
      (hnX n₀ (max n₀ (2 * M)) hn₀_nX (Nat.le_max_left _ _))
  have hY_diff : QRat.abs (dpYSum P M - greedyY α n₀) ≤ δ / 4 := by
    have hlo : greedyY α n₀ ≤ dpYSum P M :=
      QRat.le_trans (hsand_lo n₀).2 (dpYSum_mono P hM_pc)
    have hhi : dpYSum P M ≤ greedyY α M := (hsand_up M).2
    have hnn : 0 ≤ dpYSum P M - greedyY α n₀ := by
      have := QRat.add_le_add_right hlo (-greedyY α n₀)
      simpa [QRat.sub_eq_add_neg, QRat.add_neg_cancel] using this
    rw [QRat.abs_of_nonneg hnn]
    have hmono_Y : ∀ a b, a ≤ b → greedyY α a ≤ greedyY α b := by
      intro a b hab; induction b with
      | zero =>
        have ha : a = 0 := by omega
        rw [ha]; exact QRat.le_refl _
      | succ b ih =>
        by_cases h : a ≤ b
        · exact QRat.le_trans (ih h) (greedyY_mono α b)
        · have ha : a = b + 1 := by omega
          rw [ha]; exact QRat.le_refl _
    have hhi' : dpYSum P M ≤ greedyY α (max n₀ M) :=
      QRat.le_trans hhi (hmono_Y M (max n₀ M) (Nat.le_max_right _ _))
    exact QRat.le_trans (QRat.add_le_add_right hhi' (-greedyY α n₀))
      (hnY n₀ (max n₀ M) hn₀_nY (Nat.le_max_left _ _))
  -- Now set `a = N_k / k²`, `b = S_k / k²`, `a₀ = cS * (1 + Y_{n₀}/4)`, `b₀ = cS * (X_{n₀} + Y_{n₀}/4)`!
  let cS := cS_approx S (2 * M)
  have hcS_lo : c₀ ≤ cS := (hc₀_bdd (2 * M) h2M1).1
  have hcS_hi : cS ≤ 1 := (hc₀_bdd (2 * M) h2M1).2
  have hcS_pos : 0 < cS := QRat.lt_of_lt_of_le hc₀_pos hcS_lo
  let a : QRat := QRat.ofNat (prodNormalCount P S k) / QRat.ofNat (k * k)
  let b : QRat := QRat.ofNat (prodSubgroupCount P S k) / QRat.ofNat (k * k)
  let a₀ : QRat := cS * (1 + greedyY α n₀ / 4)
  let b₀ : QRat := cS * (greedyX α n₀ + greedyY α n₀ / 4)
  have ha_close : QRat.abs (a - a₀) ≤ δ := by
    have h1 := QRat.le_of_lt (hKN k hk_N)
    have hser := (dpSeries_exact hP M hM1).1
    have h2 : QRat.abs (cS * dpNormalSeries P (2 * M) - a₀) ≤ δ / 2 := by
      rw [hser]
      dsimp only [a₀]
      rw [← QRat.mul_sub]
      have hsub_eq : (1 + dpYSum P M / 4) - (1 + greedyY α n₀ / 4) = (dpYSum P M - greedyY α n₀) / 4 := by
        simp only [QRat.sub_eq_add_neg, QRat.neg_add, QRat.div_eq_mul_inv]
        rw [QRat.add_mul, QRat.neg_mul]
        calc (1 + dpYSum P M * QRat.inv 4) + (-1 + -(greedyY α n₀ * QRat.inv 4))
            = (1 + -1) + (dpYSum P M * QRat.inv 4 + -(greedyY α n₀ * QRat.inv 4)) := by ac_rfl
          _ = dpYSum P M * QRat.inv 4 + -(greedyY α n₀ * QRat.inv 4) := by rw [QRat.add_neg_cancel, QRat.zero_add]
      rw [hsub_eq]
      have hcs_abs : QRat.abs (cS * ((dpYSum P M - greedyY α n₀) / 4)) ≤
                     cS * QRat.abs ((dpYSum P M - greedyY α n₀) / 4) := by
        rw [QRat.abs_le]
        refine ⟨?_, QRat.mul_le_mul_of_nonneg_left (QRat.le_abs_self _) (QRat.le_of_lt hcS_pos)⟩
        have h := QRat.mul_le_mul_of_nonneg_left (QRat.neg_le_abs_self ((dpYSum P M - greedyY α n₀) / 4)) (QRat.le_of_lt hcS_pos)
        rw [QRat.mul_neg] at h; simpa [QRat.neg_neg] using QRat.neg_le_neg h
      have hdiv4 : QRat.abs ((dpYSum P M - greedyY α n₀) / 4) ≤ (δ / 4) / 4 := by
        have ⟨hlo, hhi⟩ := QRat.abs_le.mp hY_diff
        rw [QRat.abs_le]
        refine ⟨?_, QRat.div_le_div_of_nonneg_right hhi QRat.zero_lt_four⟩
        have hneg : -((δ / 4) / 4) = (-(δ / 4)) / 4 := by rw [QRat.div_eq_mul_inv (δ / 4), QRat.div_eq_mul_inv (-(δ / 4)), QRat.neg_mul]
        rw [hneg]; exact QRat.div_le_div_of_nonneg_right hlo QRat.zero_lt_four
      have hle_d2 : (δ / 4) / 4 ≤ δ / 2 := by
        have h1 : (δ / 4) / 4 ≤ δ / 4 := by
          rw [QRat.div_le_iff QRat.zero_lt_four]
          have h41 : (1 : QRat) ≤ 4 := by change QRat.ofNat 1 ≤ QRat.ofNat 4; exact QRat.ofNat_le_ofNat.mpr (by omega)
          calc δ / 4 = (δ / 4) * 1 := (QRat.mul_one _).symm
            _ ≤ (δ / 4) * 4 := QRat.mul_le_mul_of_nonneg_left h41 (QRat.le_of_lt hδ4_pos)
        have h2 : δ / 4 ≤ δ / 2 := by
          rw [QRat.div_eq_mul_inv, QRat.div_eq_mul_inv]
          apply QRat.mul_le_mul_of_nonneg_left _ (QRat.le_of_lt hδ_pos)
          have h24 : (2 : QRat) ≤ (4 : QRat) := by change QRat.ofNat 2 ≤ QRat.ofNat 4; exact QRat.ofNat_le_ofNat.mpr (by omega)
          have := one_div_le_one_div QRat.zero_lt_two h24
          simpa [QRat.div_eq_mul_inv, QRat.one_mul] using this
        exact QRat.le_trans h1 h2
      calc QRat.abs (cS * _) ≤ cS * ((δ / 4) / 4) := QRat.le_trans hcs_abs (QRat.mul_le_mul_of_nonneg_left hdiv4 (QRat.le_of_lt hcS_pos))
        _ ≤ 1 * (δ / 2) := QRat.mul_le_mul hcS_hi hle_d2 (QRat.le_of_lt (QRat.div_pos hδ4_pos QRat.zero_lt_four)) QRat.zero_le_one
        _ = δ / 2 := QRat.one_mul _
    calc QRat.abs (a - a₀) ≤ QRat.abs (a - cS * dpNormalSeries P (2 * M)) + QRat.abs (cS * dpNormalSeries P (2 * M) - a₀) :=
          QRat.abs_sub_le _ _ _
      _ ≤ δ / 2 + δ / 2 := QRat.add_le_add h1 h2
      _ = δ := QRat.half_add_half δ
  have hb_close : QRat.abs (b - b₀) ≤ δ := by
    have h1 := QRat.le_of_lt (hKS k hk_S)
    have hser := (dpSeries_exact hP M hM1).2
    have h2 : QRat.abs (cS * dpSubgroupSeries P (2 * M) - b₀) ≤ δ / 2 := by
      rw [hser]
      dsimp only [b₀]
      rw [← QRat.mul_sub]
      have hsub_eq : (dpXSum P (2 * M) + dpYSum P M / 4) - (greedyX α n₀ + greedyY α n₀ / 4) =
                     (dpXSum P (2 * M) - greedyX α n₀) + (dpYSum P M - greedyY α n₀) / 4 := by
        simp only [QRat.sub_eq_add_neg, QRat.neg_add, QRat.div_eq_mul_inv]
        rw [QRat.add_mul, QRat.neg_mul]; ac_rfl
      rw [hsub_eq]
      have hcs_abs : QRat.abs (cS * ((dpXSum P (2 * M) - greedyX α n₀) + (dpYSum P M - greedyY α n₀) / 4)) ≤
                     cS * QRat.abs ((dpXSum P (2 * M) - greedyX α n₀) + (dpYSum P M - greedyY α n₀) / 4) := by
        rw [QRat.abs_le]
        refine ⟨?_, QRat.mul_le_mul_of_nonneg_left (QRat.le_abs_self _) (QRat.le_of_lt hcS_pos)⟩
        have h := QRat.mul_le_mul_of_nonneg_left
          (QRat.neg_le_abs_self ((dpXSum P (2 * M) - greedyX α n₀) + (dpYSum P M - greedyY α n₀) / 4)) (QRat.le_of_lt hcS_pos)
        rw [QRat.mul_neg] at h; simpa [QRat.neg_neg] using QRat.neg_le_neg h
      have hdiv4 : QRat.abs ((dpYSum P M - greedyY α n₀) / 4) ≤ δ / 4 := by
        have ⟨hlo, hhi⟩ := QRat.abs_le.mp hY_diff
        have hle1 : QRat.abs ((dpYSum P M - greedyY α n₀) / 4) ≤ (δ / 4) / 4 := by
          rw [QRat.abs_le]
          refine ⟨?_, QRat.div_le_div_of_nonneg_right hhi QRat.zero_lt_four⟩
          have hneg : -((δ / 4) / 4) = (-(δ / 4)) / 4 := by rw [QRat.div_eq_mul_inv (δ / 4), QRat.div_eq_mul_inv (-(δ / 4)), QRat.neg_mul]
          rw [hneg]; exact QRat.div_le_div_of_nonneg_right hlo QRat.zero_lt_four
        have hle2 : (δ / 4) / 4 ≤ δ / 4 := by
          rw [QRat.div_le_iff QRat.zero_lt_four]
          have h41 : (1 : QRat) ≤ 4 := by change QRat.ofNat 1 ≤ QRat.ofNat 4; exact QRat.ofNat_le_ofNat.mpr (by omega)
          calc δ / 4 = (δ / 4) * 1 := (QRat.mul_one _).symm
            _ ≤ (δ / 4) * 4 := QRat.mul_le_mul_of_nonneg_left h41 (QRat.le_of_lt hδ4_pos)
        exact QRat.le_trans hle1 hle2
      have hsum4 : δ / 4 + δ / 4 = δ / 2 := by
        have hne4 := QRat.ne_zero_of_pos QRat.zero_lt_four
        have hne2 := QRat.ne_zero_of_pos QRat.zero_lt_two
        apply QRat.mul_right_cancel hne4
        rw [QRat.add_mul, QRat.div_eq_mul_inv, QRat.div_eq_mul_inv, QRat.mul_assoc,
            QRat.inv_mul_cancel hne4, QRat.mul_one]
        have h4eq : (4 : QRat) = 2 * 2 := by change QRat.ofNat (2 * 2) = QRat.ofNat 2 * QRat.ofNat 2; exact QRat.ofNat_mul 2 2
        have e2 : δ * QRat.inv 2 * 4 = δ * 2 * (QRat.inv 2 * 2) := by rw [h4eq]; ac_rfl
        rw [e2, QRat.inv_mul_cancel hne2, QRat.mul_one]
        have h2eq : (2 : QRat) = 1 + 1 := by change QRat.ofNat (1 + 1) = QRat.ofNat 1 + QRat.ofNat 1; exact QRat.ofNat_add 1 1
        rw [h2eq, QRat.mul_add, QRat.mul_one]
      have hinner_le : QRat.abs ((dpXSum P (2 * M) - greedyX α n₀) + (dpYSum P M - greedyY α n₀) / 4) ≤ δ / 2 := by
        rw [← hsum4]; exact QRat.le_trans (QRat.abs_add _ _) (QRat.add_le_add hX_diff hdiv4)
      calc QRat.abs (cS * _) ≤ cS * (δ / 2) := QRat.le_trans hcs_abs (QRat.mul_le_mul_of_nonneg_left hinner_le (QRat.le_of_lt hcS_pos))
        _ ≤ 1 * (δ / 2) := QRat.mul_le_mul_of_nonneg_right hcS_hi (QRat.le_of_lt hδ2_pos)
        _ = δ / 2 := QRat.one_mul _
    calc QRat.abs (b - b₀) ≤ QRat.abs (b - cS * dpSubgroupSeries P (2 * M)) + QRat.abs (cS * dpSubgroupSeries P (2 * M) - b₀) :=
          QRat.abs_sub_le _ _ _
      _ ≤ δ / 2 + δ / 2 := QRat.add_le_add h1 h2
      _ = δ := QRat.half_add_half δ
  -- Now apply `ratio_approx_bound`!
  have hY0_nn : 0 ≤ greedyY α n₀ / 4 := QRat.div_nonneg (QRat.le_trans QRat.zero_le_one (greedyY_ge_one α n₀)) QRat.zero_lt_four
  have hY0_le1 : greedyY α n₀ / 4 ≤ 1 := by
    rw [QRat.div_le_iff QRat.zero_lt_four, QRat.one_mul]
    exact QRat.le_trans (QRat.le_of_lt (greedyY_lt_two α n₀)) (by change QRat.ofNat 2 ≤ QRat.ofNat 4; exact QRat.ofNat_le_ofNat.mpr (by omega))
  have hb₀_ge_c0 : c₀ ≤ b₀ := by
    dsimp only [b₀]
    have h1 : (1 : QRat) ≤ greedyX α n₀ + greedyY α n₀ / 4 := by
      calc (1 : QRat) = 1 + 0 := (QRat.add_zero 1).symm
        _ ≤ greedyX α n₀ + greedyY α n₀ / 4 := QRat.add_le_add (greedyX_ge_one α n₀) hY0_nn
    calc c₀ = c₀ * 1 := (QRat.mul_one c₀).symm
      _ ≤ cS * (greedyX α n₀ + greedyY α n₀ / 4) := QRat.mul_le_mul hcS_lo h1 QRat.zero_le_one (QRat.le_of_lt hcS_pos)
  have hb₀_pos : 0 < b₀ := QRat.lt_of_lt_of_le hc₀_pos hb₀_ge_c0
  have hb_ge_c02 : c₀ / 2 ≤ b := by
    have ⟨hlo, _⟩ := QRat.abs_le.mp hb_close
    have h1 : b₀ - δ ≤ b := by
      have := QRat.add_le_add_right hlo b₀
      rwa [QRat.sub_add_cancel, QRat.add_comm (-δ) b₀] at this
    have h2 : c₀ / 2 ≤ b₀ - δ := by
      have := QRat.add_le_add hb₀_ge_c0 (QRat.neg_le_neg hδ_le_c02)
      have hc0_half : c₀ + -(c₀ / 2) = c₀ / 2 := by
        have h := congrArg (fun x => x + -(c₀ / 2)) (QRat.half_add_half c₀)
        simpa [QRat.add_assoc, QRat.add_neg_cancel, QRat.add_zero] using h.symm
      rwa [hc0_half] at this
    exact QRat.le_trans h2 h1
  have hb_pos : 0 < b := QRat.lt_of_lt_of_le (QRat.half_pos hc₀_pos) hb_ge_c02
  have ha₀_nn : 0 ≤ a₀ := QRat.mul_nonneg (QRat.le_of_lt hcS_pos)
    (by calc (0 : QRat) = 0 + 0 := by rw [QRat.add_zero]
          _ ≤ 1 + greedyY α n₀ / 4 := QRat.add_le_add QRat.zero_le_one hY0_nn)
  have hratio_eq : a / b = QRat.ofNat (prodNormalCount P S k) / QRat.ofNat (prodSubgroupCount P S k) := by
    have hS_pos : (0 : QRat) < QRat.ofNat (prodSubgroupCount P S k) :=
      QRat.ofNat_pos (prodSubgroupCount_pos P S hk1)
    have hne_S := QRat.ne_zero_of_pos hS_pos
    have hne_b := QRat.ne_zero_of_pos hb_pos
    apply QRat.mul_right_cancel hne_b
    rw [QRat.div_eq_mul_inv a b, QRat.mul_assoc, QRat.inv_mul_cancel hne_b, QRat.mul_one]
    dsimp only [a, b]
    rw [QRat.div_eq_mul_inv (QRat.ofNat (prodNormalCount P S k)) (QRat.ofNat (prodSubgroupCount P S k)),
        QRat.div_eq_mul_inv (QRat.ofNat (prodSubgroupCount P S k)) (QRat.ofNat (k * k)),
        QRat.div_eq_mul_inv (QRat.ofNat (prodNormalCount P S k)) (QRat.ofNat (k * k))]
    have e : QRat.ofNat (prodNormalCount P S k) * QRat.inv (QRat.ofNat (prodSubgroupCount P S k)) *
             (QRat.ofNat (prodSubgroupCount P S k) * QRat.inv (QRat.ofNat (k * k))) =
             QRat.ofNat (prodNormalCount P S k) * QRat.inv (QRat.ofNat (k * k)) *
             (QRat.inv (QRat.ofNat (prodSubgroupCount P S k)) * QRat.ofNat (prodSubgroupCount P S k)) := by ac_rfl
    rw [e, QRat.inv_mul_cancel hne_S, QRat.mul_one]
  have hratio0_eq : a₀ / b₀ = greedyRho α n₀ := by
    dsimp only [a₀, b₀, greedyRho, rhoVal]
    have hden_pos : 0 < greedyX α n₀ + greedyY α n₀ / 4 :=
      QRat.lt_of_lt_of_le QRat.zero_lt_one (by
        calc (1 : QRat) = 1 + 0 := (QRat.add_zero 1).symm
          _ ≤ greedyX α n₀ + greedyY α n₀ / 4 := QRat.add_le_add (greedyX_ge_one α n₀) hY0_nn)
    have hne_den := QRat.ne_zero_of_pos hden_pos
    have hne_cS := QRat.ne_zero_of_pos hcS_pos
    have hne_b₀ := QRat.ne_zero_of_pos hb₀_pos
    apply QRat.mul_right_cancel hne_b₀
    rw [QRat.div_eq_mul_inv a₀ b₀, QRat.mul_assoc, QRat.inv_mul_cancel hne_b₀, QRat.mul_one]
    rw [QRat.div_eq_mul_inv]
    have e : (1 + greedyY α n₀ / 4) * QRat.inv (greedyX α n₀ + greedyY α n₀ / 4) *
             (cS * (greedyX α n₀ + greedyY α n₀ / 4)) =
             cS * (1 + greedyY α n₀ / 4) *
             (QRat.inv (greedyX α n₀ + greedyY α n₀ / 4) * (greedyX α n₀ + greedyY α n₀ / 4)) := by ac_rfl
    rw [e, QRat.inv_mul_cancel hne_den, QRat.mul_one]
  have hratio_close : QRat.abs (QRat.ofNat (prodNormalCount P S k) / QRat.ofNat (prodSubgroupCount P S k) - greedyRho α n₀) ≤ ε / 2 := by
    rw [← hratio_eq, ← hratio0_eq]
    have h1 := ratio_approx_bound hb_pos hb₀_pos ha₀_nn ha_close hb_close
    have ha₀_le2 : a₀ ≤ 2 := by
      dsimp only [a₀]
      have h2 : 1 + greedyY α n₀ / 4 ≤ 2 := by
        calc 1 + greedyY α n₀ / 4 ≤ 1 + 1 := QRat.add_le_add_left hY0_le1 1
          _ = 2 := by change QRat.ofNat 1 + QRat.ofNat 1 = QRat.ofNat 2; rw [← QRat.ofNat_add]
      calc cS * (1 + greedyY α n₀ / 4) ≤ 1 * 2 := QRat.mul_le_mul hcS_hi h2 (by
            calc (0 : QRat) = 0 + 0 := by rw [QRat.add_zero]
              _ ≤ 1 + greedyY α n₀ / 4 := QRat.add_le_add QRat.zero_le_one hY0_nn) QRat.zero_le_one
        _ = 2 := QRat.one_mul 2
    have hb₀_le_BX1 : b₀ ≤ BX + 1 := by
      dsimp only [b₀]
      have h2 : greedyX α n₀ + greedyY α n₀ / 4 ≤ BX + 1 := QRat.add_le_add (hBX n₀) hY0_le1
      calc cS * (greedyX α n₀ + greedyY α n₀ / 4) ≤ 1 * (BX + 1) :=
            QRat.mul_le_mul hcS_hi h2 (QRat.le_of_lt (QRat.lt_of_lt_of_le QRat.zero_lt_one (by
              calc (1 : QRat) = 1 + 0 := (QRat.add_zero 1).symm
                _ ≤ greedyX α n₀ + greedyY α n₀ / 4 := QRat.add_le_add (greedyX_ge_one α n₀) hY0_nn))) QRat.zero_le_one
        _ = BX + 1 := QRat.one_mul _
    have hba_le : b₀ + a₀ ≤ BX + 3 := by
      have h3 : (BX + 1) + 2 = BX + 3 := by
        rw [QRat.add_assoc]; congr 1
      rw [← h3]; exact QRat.add_le_add hb₀_le_BX1 ha₀_le2
    have hbb0_ge : denom_scale ≤ b * b₀ :=
      QRat.mul_le_mul hb_ge_c02 hb₀_ge_c0 (QRat.le_of_lt hc₀_pos) (QRat.le_of_lt hb_pos)
    have h2 : δ * (b₀ + a₀) / (b * b₀) ≤ δ₁ * (BX + 3) / denom_scale := by
      have hnum_le : δ * (b₀ + a₀) ≤ δ₁ * (BX + 3) :=
        QRat.mul_le_mul hδ_le_δ1 hba_le
          (by calc (0 : QRat) = 0 + 0 := by rw [QRat.add_zero]
                _ ≤ b₀ + a₀ := QRat.add_le_add (QRat.le_of_lt hb₀_pos) ha₀_nn)
          (QRat.le_of_lt hδ₁_pos)
      have hinv_le : (1 : QRat) / (b * b₀) ≤ (1 : QRat) / denom_scale :=
        one_div_le_one_div hds_pos hbb0_ge
      rw [QRat.div_eq_mul_inv, QRat.div_eq_mul_inv]
      have hinv_le' : QRat.inv (b * b₀) ≤ QRat.inv denom_scale := by
        simpa [QRat.div_eq_mul_inv, QRat.one_mul] using hinv_le
      exact QRat.mul_le_mul hnum_le hinv_le' (QRat.le_of_lt (QRat.inv_pos (QRat.mul_pos hb_pos hb₀_pos)))
        (QRat.mul_nonneg (QRat.le_of_lt hδ₁_pos) (QRat.le_of_lt hBX3_pos))
    have h3 : δ₁ * (BX + 3) / denom_scale = ε / 2 := by
      dsimp only [δ₁]
      rw [QRat.div_eq_mul_inv ((ε / 2) * denom_scale) (BX + 3), QRat.mul_assoc,
          QRat.inv_mul_cancel (QRat.ne_zero_of_pos hBX3_pos), QRat.mul_one,
          QRat.div_eq_mul_inv ((ε / 2) * denom_scale) denom_scale, QRat.mul_assoc,
          QRat.mul_inv_cancel (QRat.ne_zero_of_pos hds_pos), QRat.mul_one]
    exact QRat.le_trans h1 (QRat.le_trans h2 (h3 ▸ QRat.le_refl _))
  -- Combine `|N_k / S_k - greedyRho α n₀| ≤ ε / 2` with `|greedyRho α n₀ - α| ≤ ε / 2`!
  have ⟨hlo_r, hhi_r⟩ := QRat.abs_le.mp hratio_close
  have ⟨hhi_a, hlo_a⟩ := hn₁ n₀ hn₀_n1
  let r := QRat.ofNat (prodNormalCount P S k) / QRat.ofNat (prodSubgroupCount P S k)
  constructor
  · have h2 : Real.ofRat (greedyRho α n₀ + ε / 2) ≤ Real.ofRat (r + ε) := by
      apply Real.ofRat_le_ofRat.mpr
      have := QRat.add_le_add_right hlo_r (greedyRho α n₀ + ε)
      have hl : -(ε / 2) + (greedyRho α n₀ + ε) = greedyRho α n₀ + ε / 2 := by
        have h := congrArg (fun x => -(ε / 2) + x) (QRat.half_add_half ε)
        have h1' : -(ε / 2) + ε = ε / 2 := by
          rw [← QRat.add_assoc, QRat.neg_add_cancel, QRat.zero_add] at h; exact h.symm
        calc -(ε / 2) + (greedyRho α n₀ + ε) = greedyRho α n₀ + (-(ε / 2) + ε) := by ac_rfl
          _ = greedyRho α n₀ + ε / 2 := by rw [h1']
      have hr : (r - greedyRho α n₀) + (greedyRho α n₀ + ε) = r + ε := by
        simp only [QRat.sub_eq_add_neg]
        calc (r + -greedyRho α n₀) + (greedyRho α n₀ + ε) = r + ((-greedyRho α n₀ + greedyRho α n₀) + ε) := by ac_rfl
          _ = r + ε := by rw [QRat.neg_add_cancel, QRat.zero_add]
      rwa [hl, hr] at this
    exact Real.le_trans hhi_a h2
  · have h2 : Real.ofRat (r - ε) ≤ Real.ofRat (greedyRho α n₀ - ε / 2) := by
      apply Real.ofRat_le_ofRat.mpr
      have := QRat.add_le_add_right hhi_r (greedyRho α n₀ + -ε)
      have hl : (r - greedyRho α n₀) + (greedyRho α n₀ + -ε) = r - ε := by
        simp only [QRat.sub_eq_add_neg]
        calc (r + -greedyRho α n₀) + (greedyRho α n₀ + -ε) = r + ((-greedyRho α n₀ + greedyRho α n₀) + -ε) := by ac_rfl
          _ = r + -ε := by rw [QRat.neg_add_cancel, QRat.zero_add]
      have hr : ε / 2 + (greedyRho α n₀ + -ε) = greedyRho α n₀ - ε / 2 := by
        simp only [QRat.sub_eq_add_neg]
        have h2' : ε / 2 + -ε = -(ε / 2) := by
          have h := congrArg (fun x => x + -ε) (QRat.half_add_half ε)
          have h' := congrArg (fun x => x + -(ε / 2)) h
          have he1 : (ε / 2 + ε / 2) + -ε + -(ε / 2) = ε / 2 + -ε := by
            calc (ε / 2 + ε / 2) + -ε + -(ε / 2) = (ε / 2 + -ε) + (ε / 2 + -(ε / 2)) := by ac_rfl
              _ = ε / 2 + -ε := by rw [QRat.add_neg_cancel, QRat.add_zero]
          have he2 : ε + -ε + -(ε / 2) = -(ε / 2) := by rw [QRat.add_neg_cancel, QRat.zero_add]
          rwa [he1, he2] at h'
        calc ε / 2 + (greedyRho α n₀ + -ε) = greedyRho α n₀ + (ε / 2 + -ε) := by ac_rfl
          _ = greedyRho α n₀ + -(ε / 2) := by rw [h2']
      rwa [hl, hr] at this
    exact Real.le_trans h2 hlo_a

/-! ### 5. Main Theorem: Complete Resolution of MathOverflow 512552 -/

/-- **Main Theorem (MathOverflow 512552)**:
    Every real number `α ∈ [0, 1]` is attained as the normal subgroup density
    `lim_{k → ∞} N_k(G) / S_k(G)` of an infinite, residually finite group `G`
    with finitely many subgroups of every finite index `k ≥ 1`. -/
theorem mo_512552_main (α : Real) (h0 : Real.zero ≤ α) (h1 : α ≤ Real.one) :
    ∃ (G : Type) (_ : Group G),
      IsInfinite G ∧ IsResiduallyFinite G ∧
      ∃ (N S : Nat → Nat),
        (∀ k : Nat, 1 ≤ k →
          IsSubgroupCount G k (S k) ∧ IsNormalSubgroupCount G k (N k) ∧ 1 ≤ S k) ∧
        Real.TendstoRat (fun k => QRat.ofNat (N k) / QRat.ofNat (S k)) α := by
  rcases Real.trichotomy Real.zero α with h0lt | h0eq | h0gt
  · rcases Real.trichotomy α Real.one with h1lt | h1eq | h1gt
    · exact case_interior α h0lt h1lt
    · rw [h1eq]; exact IntGroup.case_one
    · exact absurd h1 (Real.lt_iff_le_not_le.mp h1gt).2
  · rw [← h0eq]; exact DP.case_zero
  · exact absurd h0 (Real.lt_iff_le_not_le.mp h0gt).2

end MO512552
