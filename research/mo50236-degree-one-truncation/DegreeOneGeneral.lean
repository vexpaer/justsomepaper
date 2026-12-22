import MO50236Lean.Basic

namespace MO50236.DegreeOneGeneral

structure IsDegreeAtMostOne (A : DGAlg) : Prop where
  above_one : ∀ i : Int, 1 < i → ∀ a : A.carrier i, a = A.zero i

private theorem castDeg_smul_left {A : DGAlg} (M : DGMod A) {i i' j : Int}
    (hi : i = i') (a : A.carrier i) (m : M.carrier j) :
    M.smul (A.toComplex.castDeg hi a) m =
    M.toComplex.castDeg (by omega : i + j = i' + j) (M.smul a m) := by
  cases hi; rfl

private theorem castDeg_smul_both {A : DGAlg} (M : DGMod A) {i i' j j' : Int}
    (hi : i = i') (hj : j = j') (a : A.carrier i) (m : M.carrier j) :
    M.smul (A.toComplex.castDeg hi a) (M.toComplex.castDeg hj m) =
    M.toComplex.castDeg (by omega : i + j = i' + j') (M.smul a m) := by
  cases hi; cases hj; rfl

private theorem smul_assoc_cast {A : DGAlg} (M : DGMod A) {i k j m : Int}
    (h : i + (k + j) = m) (a : A.carrier i) (b : A.carrier k) (x : M.carrier j) :
    M.toComplex.castDeg h (M.smul a (M.smul b x)) =
    M.toComplex.castDeg (by omega : (i + k) + j = m) (M.smul (A.mul a b) x) := by
  rw [M.smul_assoc, M.toComplex.castDeg_trans]

/-- Elements of `M^q` in the additive subgroup `A^1 · M^{q-1}`. -/
inductive InA1M {A : DGAlg} (M : DGMod A) (q : Int) : M.carrier q → Prop where
  | zero : InA1M M q (M.zero q)
  | smul (a : A.carrier 1) (m : M.carrier (q - 1)) :
      InA1M M q (M.toComplex.castDeg (by omega : 1 + (q - 1) = q) (M.smul a m))
  | add {x y : M.carrier q} : InA1M M q x → InA1M M q y → InA1M M q (M.add x y)
  | neg {x : M.carrier q} : InA1M M q x → InA1M M q (M.neg x)



/-- Elements of `M^q` in the additive subgroup `A^1 · B^{q-1}(M)`. -/
inductive InA1B {A : DGAlg} (M : DGMod A) (q : Int) : M.carrier q → Prop where
  | zero : InA1B M q (M.zero q)
  | smul (a : A.carrier 1) (u : M.carrier (q - 2)) :
      InA1B M q (M.toComplex.castDeg (by omega : 1 + (q - 1) = q)
        (M.smul a (M.toComplex.castDeg (by omega : (q - 2) + 1 = q - 1) (M.d u))))
  | add {x y : M.carrier q} : InA1B M q x → InA1B M q y → InA1B M q (M.add x y)
  | neg {x : M.carrier q} : InA1B M q x → InA1B M q (M.neg x)

private theorem inA1M_d_inA1B {A : DGAlg} (M : DGMod A) (hA : IsDegreeAtMostOne A) (p : Int)
    {w : M.carrier p} (hw : InA1M M p w) :
    InA1B M (p + 1) (M.d w) := by
  induction hw with
  | zero =>
    rw [M.d_zero]
    exact InA1B.zero
  | smul a m =>
    have hdc : A.d a = A.zero (1 + 1) := hA.above_one (1 + 1) (by omega) (A.d a)
    rcases M.d_smul a m with ⟨sm, hsm, hdm⟩
    have h_eq : M.d (M.toComplex.castDeg (by omega : 1 + (p - 1) = p) (M.smul a m)) =
                M.toComplex.castDeg (by omega : (1 + (p - 1)) + 1 = p + 1) (M.d (M.smul a m)) := by
      have h1 := M.toComplex.castDeg_d (by omega : 1 + (p - 1) = p)
                   (by omega : (1 + (p - 1)) + 1 = p + 1) (M.smul a m)
      rw [M.toComplex.castDeg_rfl] at h1
      exact h1.symm
    rw [h_eq, hdm, hdc, M.zero_smul, M.toComplex.castDeg_zero, M.zero_add, M.toComplex.castDeg_trans]
    have hcast : M.toComplex.castDeg (by omega : 1 + ((p - 1) + 1) = p + 1) (M.smul a (M.d m)) =
                 M.toComplex.castDeg (by omega : 1 + ((p + 1) - 1) = p + 1)
                   (M.smul a (M.toComplex.castDeg (by omega : ((p + 1) - 2) + 1 = (p + 1) - 1)
                     (M.d (M.toComplex.castDeg (by omega : p - 1 = (p + 1) - 2) m)))) := by
      rw [← M.toComplex.castDeg_d (by omega : p - 1 = (p + 1) - 2) (by omega : (p - 1) + 1 = (p + 1) - 1) m]
      rw [M.smul_castDeg, M.toComplex.castDeg_trans]
    rcases hsm with rfl | rfl
    · rw [hcast]
      exact InA1B.smul a (M.toComplex.castDeg (by omega : p - 1 = (p + 1) - 2) m)
    · rw [M.smul_neg, M.toComplex.castDeg_neg, hcast]
      exact InA1B.neg (InA1B.smul a (M.toComplex.castDeg (by omega : p - 1 = (p + 1) - 2) m))
  | add _ _ ih1 ih2 =>
    rw [M.d_add]
    exact InA1B.add ih1 ih2
  | neg _ ih =>
    rw [M.d_neg]
    exact InA1B.neg ih

private theorem inA1B_d_zero {A : DGAlg} (M : DGMod A) (hA : IsDegreeAtMostOne A) (q : Int)
    {x : M.carrier q} (hx : InA1B M q x) :
    M.d x = M.zero (q + 1) := by
  induction hx with
  | zero => exact M.d_zero q
  | smul a u =>
    have hcd := M.toComplex.castDeg_d (by omega : 1 + (q - 1) = q)
                  (by omega : (1 + (q - 1)) + 1 = q + 1)
                  (M.smul a (M.toComplex.castDeg (by omega : (q - 2) + 1 = q - 1) (M.d u)))
    rw [M.toComplex.castDeg_rfl] at hcd
    rw [← hcd]
    rcases M.d_smul a (M.toComplex.castDeg (by omega : (q - 2) + 1 = q - 1) (M.d u)) with ⟨sm, hsm, hdm⟩
    have hda : A.d a = A.zero (1 + 1) := hA.above_one (1 + 1) (by omega) (A.d a)
    have hsm0 : sm = M.zero ((q - 1) + 1) := by
      have hdd : M.d (M.toComplex.castDeg (by omega : (q - 2) + 1 = q - 1) (M.d u)) = M.zero ((q - 1) + 1) :=
        M.toComplex.castDeg_d_zero (by omega) u
      rcases hsm with rfl | rfl
      · exact hdd
      · rw [hdd, M.toComplex.neg_zero]
    rw [hdm, hda, M.zero_smul, hsm0, M.smul_zero, M.toComplex.castDeg_zero,
        M.toComplex.castDeg_zero, M.add_zero, M.toComplex.castDeg_zero]
  | add _ _ ih1 ih2 => rw [M.d_add, ih1, ih2, M.add_zero]
  | neg _ ih => rw [M.d_neg, ih, M.toComplex.neg_zero]

private theorem inA1B_isCoboundary_in_inA1M {A : DGAlg} (M : DGMod A) (hA : IsDegreeAtMostOne A)
    (q : Int) {x : M.carrier q} (hx : InA1B M q x) :
    ∃ y : M.carrier (q - 1), InA1M M (q - 1) y ∧
      M.toComplex.castDeg (by omega : (q - 1) + 1 = q) (M.d y) = x := by
  induction hx with
  | zero =>
    refine ⟨M.zero (q - 1), InA1M.zero, ?_⟩
    rw [M.d_zero, M.toComplex.castDeg_zero]
  | smul a u =>
    have hda : A.d a = A.zero (1 + 1) := hA.above_one (1 + 1) (by omega) (A.d a)
    have hu_deg : (q - 2 : Int) = (q - 1) - 1 := by omega
    let u' := M.toComplex.castDeg hu_deg u
    let y0 := M.toComplex.castDeg (by omega : 1 + ((q - 1) - 1) = q - 1) (M.smul a u')
    have hy0_mem : InA1M M (q - 1) y0 := InA1M.smul a u'
    rcases M.d_smul a u' with ⟨su, hsu, hdu⟩
    have hcd : M.toComplex.castDeg (by omega : (q - 1) + 1 = q) (M.d y0) =
               M.toComplex.castDeg (by omega : (1 + ((q - 1) - 1)) + 1 = q) (M.d (M.smul a u')) := by
      have h1 := M.toComplex.castDeg_d (by omega : 1 + ((q - 1) - 1) = q - 1)
                   (by omega : (1 + ((q - 1) - 1)) + 1 = q) (M.smul a u')
      exact h1.symm
    rw [hdu, hda, M.zero_smul, M.toComplex.castDeg_zero, M.zero_add, M.toComplex.castDeg_trans] at hcd
    have hsm_eq : M.toComplex.castDeg (by omega : 1 + (((q - 1) - 1) + 1) = q) (M.smul a (M.d u')) =
                  M.toComplex.castDeg (by omega : 1 + (q - 1) = q)
                    (M.smul a (M.toComplex.castDeg (by omega : (q - 2) + 1 = q - 1) (M.d u))) := by
      have hdu' : M.toComplex.castDeg (by omega : ((q - 1) - 1) + 1 = q - 1) (M.d u') =
                  M.toComplex.castDeg (by omega : (q - 2) + 1 = q - 1) (M.d u) := by
        dsimp only [u']
        rw [← M.toComplex.castDeg_d hu_deg (by omega : (q - 2) + 1 = q - 1) u]
      rw [← hdu', M.smul_castDeg, M.toComplex.castDeg_trans]
    rcases hsu with hpos | hneg
    · refine ⟨y0, hy0_mem, ?_⟩
      rw [hcd, hpos, hsm_eq]
    · refine ⟨M.neg y0, InA1M.neg hy0_mem, ?_⟩
      rw [M.d_neg, M.toComplex.castDeg_neg, hcd, hneg, M.smul_neg, M.toComplex.castDeg_neg]
      have hnn : M.neg (M.neg (M.toComplex.castDeg (by omega : 1 + (((q - 1) - 1) + 1) = q) (M.smul a (M.d u')))) =
                 M.toComplex.castDeg (by omega : 1 + (((q - 1) - 1) + 1) = q) (M.smul a (M.d u')) := by
        have h0 := M.add_zero (M.neg (M.neg (M.toComplex.castDeg (by omega : 1 + (((q - 1) - 1) + 1) = q) (M.smul a (M.d u')))))
        rw [← M.neg_add_cancel (M.toComplex.castDeg (by omega : 1 + (((q - 1) - 1) + 1) = q) (M.smul a (M.d u'))),
            ← M.add_assoc, M.neg_add_cancel, M.zero_add] at h0
        exact h0.symm
      rw [hnn, hsm_eq]
  | add _ _ ih1 ih2 =>
    rcases ih1 with ⟨y1, hy1, hd1⟩
    rcases ih2 with ⟨y2, hy2, hd2⟩
    refine ⟨M.add y1 y2, InA1M.add hy1 hy2, ?_⟩
    rw [M.d_add, M.toComplex.castDeg_add, hd1, hd2]
  | neg _ ih =>
    rcases ih with ⟨y1, hy1, hd1⟩
    refine ⟨M.neg y1, InA1M.neg hy1, ?_⟩
    rw [M.d_neg, M.toComplex.castDeg_neg, hd1]

/-- The sum of the boundary subgroup and the degree-one image. -/
def SumBM {A : DGAlg} (M : DGMod A) (n : Int) (x : M.carrier n) : Prop :=
  ∃ b w : M.carrier n, M.toComplex.IsCoboundary n b ∧ InA1M M n w ∧ x = M.add b w

private theorem sumBM_add {A : DGAlg} (M : DGMod A) {n : Int} {x y : M.carrier n}
    (hx : SumBM M n x) (hy : SumBM M n y) : SumBM M n (M.add x y) := by
  rcases hx with ⟨bx, wx, hbx, hwx, rfl⟩
  rcases hy with ⟨by_, wy, hby, hwy, rfl⟩
  refine ⟨M.add bx by_, M.add wx wy, M.toComplex.isCoboundary_add n hbx hby,
    InA1M.add hwx hwy, ?_⟩
  rw [M.add_assoc, ← M.add_assoc wx by_ wy, M.add_comm wx by_, M.add_assoc by_ wx wy, ← M.add_assoc]

private theorem sumBM_neg {A : DGAlg} (M : DGMod A) {n : Int} {x : M.carrier n}
    (hx : SumBM M n x) : SumBM M n (M.neg x) := by
  rcases hx with ⟨bx, wx, hbx, hwx, rfl⟩
  refine ⟨M.neg bx, M.neg wx, M.toComplex.isCoboundary_neg n hbx, InA1M.neg hwx, ?_⟩
  have hsum : M.add (M.add bx wx) (M.add (M.neg bx) (M.neg wx)) = M.zero n := by
    rw [M.add_assoc, ← M.add_assoc wx (M.neg bx) (M.neg wx), M.add_comm wx (M.neg bx),
      M.add_assoc (M.neg bx) wx (M.neg wx), M.add_neg_cancel, M.add_zero, M.add_neg_cancel]
  have h0 := M.add_zero (M.neg (M.add bx wx))
  rw [← hsum, ← M.add_assoc, M.neg_add_cancel, M.zero_add] at h0
  exact h0.symm

private theorem sumBM_cast {A : DGAlg} (M : DGMod A) {n m : Int} (h : n = m)
    {x : M.carrier n} (hx : SumBM M n x) :
    SumBM M m (M.toComplex.castDeg h x) := by
  cases h
  exact hx

/-- The Leibniz correction for a degree-zero scalar is in A¹M, not necessarily zero. -/
private theorem smul_deg0_coboundary {A : DGAlg} (M : DGMod A)
    (a : A.carrier 0) {j : Int} {b : M.carrier j} (hb : M.toComplex.IsCoboundary j b) :
    SumBM M (0 + j) (M.smul a b) := by
  rcases hb with ⟨u, hu⟩
  let v := M.toComplex.castDeg (by omega : 0 + (j - 1) = (0 + j) - 1) (M.smul a u)
  let D := M.toComplex.castDeg (by omega : ((0 + j) - 1) + 1 = 0 + j) (M.d v)
  let T := M.toComplex.castDeg (by omega : (0 + 1) + (j - 1) = 0 + j) (M.smul (A.d a) u)
  have hD : M.toComplex.IsCoboundary (0 + j) D := ⟨v, rfl⟩
  have hT : InA1M M (0 + j) T := by
    have h1 : InA1M M (0 + j) (M.toComplex.castDeg (by omega : 1 + ((0 + j) - 1) = 0 + j)
        (M.smul (A.toComplex.castDeg (by omega : (0 : Int) + 1 = 1) (A.d a))
          (M.toComplex.castDeg (by omega : j - 1 = (0 + j) - 1) u))) := InA1M.smul _ _
    rw [castDeg_smul_both M (by omega : (0 : Int) + 1 = 1) (by omega : j - 1 = (0 + j) - 1),
      M.toComplex.castDeg_trans] at h1
    exact h1
  rcases M.d_smul a u with ⟨su, hsu, hdu⟩
  have hcd := M.toComplex.castDeg_d (by omega : 0 + (j - 1) = (0 + j) - 1)
      (by omega : (0 + (j - 1)) + 1 = 0 + j) (M.smul a u)
  have heq : D = M.add T (M.toComplex.castDeg (by omega : 0 + ((j - 1) + 1) = 0 + j)
      (M.smul a su)) := by
    dsimp only [D, v, T]
    rw [← hcd, hdu, M.toComplex.castDeg_add, M.toComplex.castDeg_trans, M.toComplex.castDeg_trans]
  have hbcast := congrArg (M.smul a) hu
  rw [M.smul_castDeg] at hbcast
  rcases hsu with hpos | hneg
  · rw [hpos, hbcast] at heq
    refine ⟨D, M.neg T, hD, InA1M.neg hT, ?_⟩
    rw [heq, M.add_comm T, M.add_assoc, M.add_neg_cancel, M.add_zero]
  · rw [hneg, M.smul_neg, M.toComplex.castDeg_neg, hbcast] at heq
    refine ⟨M.neg D, T, M.toComplex.isCoboundary_neg _ hD, hT, ?_⟩
    have hsum : M.add D (M.smul a b) = T := by
      rw [heq, M.add_assoc, M.neg_add_cancel, M.add_zero]
    rw [← hsum, ← M.add_assoc, M.neg_add_cancel, M.zero_add]

private theorem smul_deg0_inA1M {A : DGAlg} (M : DGMod A) (a : A.carrier 0) (q : Int)
    {w : M.carrier q} (hw : InA1M M q w) :
    InA1M M (0 + q) (M.smul a w) := by
  induction hw with
  | zero => rw [M.smul_zero]; exact InA1M.zero
  | smul c m =>
    rw [M.smul_castDeg, smul_assoc_cast]
    have h1 : InA1M M (0 + q) (M.toComplex.castDeg (by omega : 1 + ((0 + q) - 1) = 0 + q)
        (M.smul (A.toComplex.castDeg (by omega : (0 : Int) + 1 = 1) (A.mul a c))
                (M.toComplex.castDeg (by omega : q - 1 = (0 + q) - 1) m))) :=
      InA1M.smul _ _
    rw [castDeg_smul_both M (by omega : (0 : Int) + 1 = 1) (by omega : q - 1 = (0 + q) - 1),
        M.toComplex.castDeg_trans] at h1
    exact h1
  | add _ _ ih1 ih2 => rw [M.smul_add]; exact InA1M.add ih1 ih2
  | neg _ ih => rw [M.smul_neg]; exact InA1M.neg ih

private theorem smul_deg0_inA1B {A : DGAlg} (M : DGMod A) (a : A.carrier 0) (q : Int)
    {x : M.carrier q} (hx : InA1B M q x) :
    InA1B M (0 + q) (M.smul a x) := by
  induction hx with
  | zero => rw [M.smul_zero]; exact InA1B.zero
  | smul c u =>
    rw [M.smul_castDeg, smul_assoc_cast]
    have h1 : InA1B M (0 + q) (M.toComplex.castDeg (by omega : 1 + ((0 + q) - 1) = 0 + q)
        (M.smul (A.toComplex.castDeg (by omega : (0 : Int) + 1 = 1) (A.mul a c))
                (M.toComplex.castDeg (by omega : ((0 + q) - 2) + 1 = (0 + q) - 1)
                  (M.d (M.toComplex.castDeg (by omega : q - 2 = (0 + q) - 2) u))))) :=
      InA1B.smul _ _
    rw [← M.toComplex.castDeg_d (by omega : q - 2 = (0 + q) - 2)
          (by omega : (q - 2) + 1 = (0 + q) - 1) u] at h1
    rw [castDeg_smul_both M (by omega : (0 : Int) + 1 = 1) (by omega : (q - 2) + 1 = (0 + q) - 1),
        M.toComplex.castDeg_trans] at h1
    rw [M.smul_castDeg (A.mul a c), M.toComplex.castDeg_trans]
    exact h1
  | add _ _ ih1 ih2 => rw [M.smul_add]; exact InA1B.add ih1 ih2
  | neg _ ih => rw [M.smul_neg]; exact InA1B.neg ih

private theorem smul_deg1_inA1M_zero {A : DGAlg} (M : DGMod A) (hA : IsDegreeAtMostOne A)
    (a : A.carrier 1) (q : Int) {w : M.carrier q} (hw : InA1M M q w) :
    M.smul a w = M.zero (1 + q) := by
  induction hw with
  | zero => exact M.smul_zero a
  | smul c m =>
    rw [M.smul_castDeg, smul_assoc_cast,
        hA.above_one (1 + 1) (by omega) (A.mul a c), M.zero_smul, M.toComplex.castDeg_zero]
  | add _ _ ih1 ih2 => rw [M.smul_add, ih1, ih2, M.add_zero]
  | neg _ ih => rw [M.smul_neg, ih, M.toComplex.neg_zero]

private theorem smul_deg1_inA1B_zero {A : DGAlg} (M : DGMod A) (hA : IsDegreeAtMostOne A)
    (a : A.carrier 1) (q : Int) {x : M.carrier q} (hx : InA1B M q x) :
    M.smul a x = M.zero (1 + q) := by
  induction hx with
  | zero => exact M.smul_zero a
  | smul c u =>
    rw [M.smul_castDeg, smul_assoc_cast,
        hA.above_one (1 + 1) (by omega) (A.mul a c), M.zero_smul, M.toComplex.castDeg_zero]
  | add _ _ ih1 ih2 => rw [M.smul_add, ih1, ih2, M.add_zero]
  | neg _ ih => rw [M.smul_neg, ih, M.toComplex.neg_zero]

private theorem smul_neg1_inA1B_coboundary {A : DGAlg} (M : DGMod A)
    (a : A.carrier (-1)) (q : Int) {x : M.carrier q} (hx : InA1B M q x) :
    SumBM M (-1 + q) (M.smul a x) := by
  induction hx with
  | zero =>
    rw [M.smul_zero]
    exact ⟨M.zero _, M.zero _, M.toComplex.isCoboundary_zero _, InA1M.zero, (M.add_zero _).symm⟩
  | smul c u =>
    rw [M.smul_castDeg, smul_assoc_cast]
    have hcob : M.toComplex.IsCoboundary (q - 1)
        (M.toComplex.castDeg (by omega : (q - 2) + 1 = q - 1) (M.d u)) :=
      ⟨M.toComplex.castDeg (by omega : q - 2 = (q - 1) - 1) u, by
        rw [← M.toComplex.castDeg_d (by omega : q - 2 = (q - 1) - 1) (by omega : (q - 2) + 1 = q - 1) u]⟩
    have h0 := sumBM_cast M (by omega : 0 + (q - 1) = -1 + q)
      (smul_deg0_coboundary M (A.toComplex.castDeg (by omega : (-1 : Int) + 1 = 0) (A.mul a c)) hcob)
    rw [castDeg_smul_left M (by omega : (-1 : Int) + 1 = 0), M.toComplex.castDeg_trans] at h0
    exact h0
  | add _ _ ih1 ih2 => rw [M.smul_add]; exact sumBM_add M ih1 ih2
  | neg _ ih => rw [M.smul_neg]; exact sumBM_neg M ih

/-- The acyclic dg-`A`-submodule `K_p ⊂ M` for `A = A^{≤ 0} ⊕ A^1` (no restriction on `d(A^0)`). -/
def degOneKp {A : DGAlg} (M : DGMod A) (p : Int) (hA : IsDegreeAtMostOne A) : DGSubmodule M where
  mem n x :=
    (n = p → ∃ b w : M.carrier n, M.toComplex.IsCoboundary n b ∧ InA1M M n w ∧ x = M.add b w) ∧
    (n = p + 1 → InA1B M n x) ∧
    (p + 1 < n → x = M.zero n)
  zero_mem n :=
    ⟨fun _ => ⟨M.zero n, M.zero n, M.toComplex.isCoboundary_zero n, InA1M.zero, (M.add_zero _).symm⟩,
     fun _ => InA1B.zero,
     fun _ => rfl⟩
  add_mem {n x y} hx hy :=
    ⟨fun h => by
       rcases hx.1 h with ⟨bx, wx, hbx, hwx, rfl⟩
       rcases hy.1 h with ⟨by_, wy, hby, hwy, rfl⟩
       refine ⟨M.add bx by_, M.add wx wy, M.toComplex.isCoboundary_add n hbx hby,
               InA1M.add hwx hwy, ?_⟩
       rw [M.add_assoc, ← M.add_assoc wx by_ wy, M.add_comm wx by_, M.add_assoc by_ wx wy, ← M.add_assoc],
     fun h => InA1B.add (hx.2.1 h) (hy.2.1 h),
     fun h => by rw [hx.2.2 h, hy.2.2 h, M.add_zero]⟩
  neg_mem {n x} hx :=
    ⟨fun h => by
       rcases hx.1 h with ⟨bx, wx, hbx, hwx, rfl⟩
       refine ⟨M.neg bx, M.neg wx, M.toComplex.isCoboundary_neg n hbx, InA1M.neg hwx, ?_⟩
       have hsum : M.add (M.add bx wx) (M.add (M.neg bx) (M.neg wx)) = M.zero n := by
         rw [M.add_assoc, ← M.add_assoc wx (M.neg bx) (M.neg wx), M.add_comm wx (M.neg bx),
             M.add_assoc (M.neg bx) wx (M.neg wx), M.add_neg_cancel, M.add_zero, M.add_neg_cancel]
       have h0 := M.add_zero (M.neg (M.add bx wx))
       rw [← hsum, ← M.add_assoc, M.neg_add_cancel, M.zero_add] at h0
       exact h0.symm,
     fun h => InA1B.neg (hx.2.1 h),
     fun h => by rw [hx.2.2 h, M.toComplex.neg_zero]⟩
  d_mem {n x} hx :=
    ⟨fun h => ⟨M.d x, M.zero (n + 1),
       ⟨M.toComplex.castDeg (by omega : n = (n + 1) - 1) x, by
          have hcd := M.toComplex.castDeg_d (by omega : n = (n + 1) - 1) (by omega : n + 1 = n + 1) x
          simpa using hcd.symm⟩,
       InA1M.zero, (M.add_zero _).symm⟩,
     fun h => by
       have hn : n = p := by omega
       rcases hx.1 hn with ⟨bx, wx, hbx, hwx, rfl⟩
       have hdb : M.d bx = M.zero (n + 1) := M.toComplex.isCoboundary_implies_isCocycle n hbx
       rw [M.d_add, hdb, M.zero_add]
       subst hn
       exact inA1M_d_inA1B M hA n hwx,
     fun h => by
       by_cases hn : n = p + 1
       · exact inA1B_d_zero M hA n (hx.2.1 hn)
       · have hgt : p + 1 < n := by omega
         rw [hx.2.2 hgt, M.d_zero]⟩
  smul_mem {i j} a {m} hm := by
    by_cases hi1 : 1 < i
    · rw [hA.above_one i hi1 a, M.zero_smul]
      exact ⟨fun _ => ⟨M.zero _, M.zero _, M.toComplex.isCoboundary_zero _, InA1M.zero, (M.add_zero _).symm⟩,
             fun _ => InA1B.zero, fun _ => rfl⟩
    · refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
      · by_cases hi_eq1 : i = 1
        · subst hi_eq1
          refine ⟨M.zero (1 + j), M.smul a m, M.toComplex.isCoboundary_zero _, ?_, (M.zero_add _).symm⟩
          have h1 : InA1M M (1 + j) (M.toComplex.castDeg (by omega : 1 + ((1 + j) - 1) = 1 + j)
              (M.smul a (M.toComplex.castDeg (by omega : j = (1 + j) - 1) m))) :=
            InA1M.smul a _
          rw [M.smul_castDeg, M.toComplex.castDeg_trans, M.toComplex.castDeg_rfl] at h1
          exact h1
        · by_cases hi0 : i = 0
          · subst hi0
            have hj : j = p := by omega
            rcases hm.1 hj with ⟨bm, wm, hbm, hwm, rfl⟩
            rw [M.smul_add]
            exact sumBM_add M (smul_deg0_coboundary M a hbm)
              ⟨M.zero _, M.smul a wm, M.toComplex.isCoboundary_zero _,
                smul_deg0_inA1M M a j hwm, (M.zero_add _).symm⟩
          · by_cases hj1 : j = p + 1
            · have hi_neg1 : i = -1 := by omega
              subst hi_neg1
              exact smul_neg1_inA1B_coboundary M a j (hm.2.1 hj1)
            · have hgt : p + 1 < j := by omega
              rw [hm.2.2 hgt, M.smul_zero]
              exact ⟨M.zero _, M.zero _, M.toComplex.isCoboundary_zero _, InA1M.zero, (M.add_zero _).symm⟩
      · by_cases hi_eq1 : i = 1
        · subst hi_eq1
          have hj : j = p := by omega
          rcases hm.1 hj with ⟨bm, wm, hbm, hwm, rfl⟩
          rw [M.smul_add, smul_deg1_inA1M_zero M hA a j hwm, M.add_zero]
          rcases hbm with ⟨u, hu⟩
          have h1 : InA1B M (1 + j) (M.toComplex.castDeg (by omega : 1 + ((1 + j) - 1) = 1 + j)
              (M.smul a (M.toComplex.castDeg (by omega : ((1 + j) - 2) + 1 = (1 + j) - 1)
                (M.d (M.toComplex.castDeg (by omega : j - 1 = (1 + j) - 2) u))))) :=
            InA1B.smul a _
          rw [← M.toComplex.castDeg_d (by omega : j - 1 = (1 + j) - 2) (by omega : (j - 1) + 1 = (1 + j) - 1) u,
              M.smul_castDeg, M.toComplex.castDeg_trans] at h1
          rw [← hu, M.smul_castDeg]
          exact h1
        · by_cases hi0 : i = 0
          · subst hi0
            have hj : j = p + 1 := by omega
            exact smul_deg0_inA1B M a j (hm.2.1 hj)
          · have hgt : p + 1 < j := by omega
            rw [hm.2.2 hgt, M.smul_zero]
            exact InA1B.zero
      · by_cases hi_eq1 : i = 1
        · subst hi_eq1
          by_cases hj : j = p + 1
          · exact smul_deg1_inA1B_zero M hA a j (hm.2.1 hj)
          · have hgt : p + 1 < j := by omega
            rw [hm.2.2 hgt, M.smul_zero]
        · have hgt : p + 1 < j := by omega
          rw [hm.2.2 hgt, M.smul_zero]

theorem degOneKp_acyclic {A : DGAlg} (M : DGMod A) (a p : Int) (hA : IsDegreeAtMostOne A)
    (hpa : p < a) (hH : ∀ n : Int, n < a → M.toComplex.IsAcyclicAt n) :
    (degOneKp M p hA).toComplexSub.IsAcyclic := by
  intro n x hx
  have hx' : M.toComplex.IsCocycle n x.1 := congrArg Subtype.val hx
  by_cases hlt : n ≤ p
  · rcases hH n (by omega) x.1 hx' with ⟨y, hy⟩
    have hy_mem : (degOneKp M p hA).mem (n - 1) y :=
      ⟨fun h => absurd h (by omega), fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
    refine ⟨⟨y, hy_mem⟩, ?_⟩
    apply Subtype.ext
    rw [DGSubmodule.castDeg_sub_val']
    exact hy
  · by_cases heq : n = p + 1
    · have hB : InA1B M n x.1 := x.2.2.1 heq
      rcases inA1B_isCoboundary_in_inA1M M hA n hB with ⟨y, hy_in, hyd⟩
      have hy_mem : (degOneKp M p hA).mem (n - 1) y :=
        ⟨fun _ => ⟨M.zero _, y, M.toComplex.isCoboundary_zero _, hy_in, (M.zero_add _).symm⟩,
         fun h => absurd h (by omega),
         fun h => absurd h (by omega)⟩
      refine ⟨⟨y, hy_mem⟩, ?_⟩
      apply Subtype.ext
      rw [DGSubmodule.castDeg_sub_val']
      exact hyd
    · have hgt : p + 1 < n := by omega
      have hx0 : x.1 = M.zero n := x.2.2.2 hgt
      refine ⟨(degOneKp M p hA).toComplexSub.zero (n - 1), ?_⟩
      apply Subtype.ext
      rw [DGSubmodule.castDeg_sub_val']
      change M.toComplex.castDeg _ (M.d (M.zero (n - 1))) = x.1
      rw [hx0, M.d_zero, M.toComplex.castDeg_zero]

/-- Theorem 3: For `A^{>1}=0`, without any assumption on `d(A^0)`,
    and any `M` with `M^{> b} = 0`, `H^{< a}(M) = 0`, and `p < a`,
    `M / K_p` is strictly bounded in `[p, b]` and quasi-isomorphic to `M`. -/
theorem degOne_strictlyBounded_quotient {A : DGAlg} (M : DGMod A) (a b p : Int)
    (hA : IsDegreeAtMostOne A) (hpa : p < a)
    (hTop : M.toComplex.IsBoundedAbove b)
    (hH : ∀ n : Int, n < a → M.toComplex.IsAcyclicAt n) :
    let K := degOneKp M p hA
    K.quotientComplex.IsStrictlyBounded p b ∧
    (∀ n : Int, K.toDGMod.toComplex.IsAcyclicAt n) := by
  intro K
  have hK_acyc := degOneKp_acyclic M a p hA hpa hH
  refine ⟨⟨?_, ?_⟩, hK_acyc⟩
  · intro n hn q
    refine Quotient.inductionOn q (fun x => ?_)
    apply Quotient.sound
    show K.mem n (M.toComplex.sub x (M.zero n))
    rw [M.toComplex.sub_zero]
    exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
  · intro n hn q
    refine Quotient.inductionOn q (fun x => ?_)
    apply Quotient.sound
    show K.mem n (M.toComplex.sub x (M.zero n))
    rw [M.toComplex.sub_zero, hTop n hn x]
    exact K.zero_mem n

/-- This is the smallest DG-submodule containing M in every degree strictly below p.
    In particular the construction is canonical, without any splitting choices. -/
theorem degOneKp_least {A : DGAlg} (M : DGMod A) (p : Int) (hA : IsDegreeAtMostOne A)
    (L : DGSubmodule M) (hL : ∀ n : Int, n < p → ∀ x : M.carrier n, L.mem n x) :
    ∀ n : Int, ∀ x : M.carrier n, (degOneKp M p hA).mem n x → L.mem n x := by
  intro n x hx
  by_cases hlt : n < p
  · exact hL n hlt x
  by_cases hp : n = p
  · rcases hx.1 hp with ⟨b, w, ⟨u, hu⟩, hw, rfl⟩
    have hb : L.mem n b := by
      rw [← hu]
      exact L.castDeg_mem (by omega) (L.d_mem (hL _ (by omega) u))
    apply L.add_mem hb
    clear hx
    induction hw with
    | zero => exact L.zero_mem _
    | smul a m =>
      exact L.castDeg_mem (by omega) (L.smul_mem a (hL _ (by omega) m))
    | add _ _ ih1 ih2 => exact L.add_mem ih1 ih2
    | neg _ ih => exact L.neg_mem ih
  by_cases hp1 : n = p + 1
  · have hw := hx.2.1 hp1
    clear hx
    induction hw with
    | zero => exact L.zero_mem _
    | smul a u =>
      exact L.castDeg_mem (by omega)
        (L.smul_mem a (L.castDeg_mem (by omega) (L.d_mem (hL _ (by omega) u))))
    | add _ _ ih1 ih2 => exact L.add_mem ih1 ih2
    | neg _ ih => exact L.neg_mem ih
  · rw [hx.2.2 (by omega)]
    exact L.zero_mem _

/-- The truncation kernels form a monotone family in the cutoff. -/
theorem degOneKp_mono {A : DGAlg} (M : DGMod A) (p q : Int) (hA : IsDegreeAtMostOne A)
    (hpq : p ≤ q) : ∀ n : Int, ∀ x : M.carrier n,
    (degOneKp M p hA).mem n x → (degOneKp M q hA).mem n x := by
  apply degOneKp_least M p hA (degOneKp M q hA)
  intro n hn x
  exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega), fun h => absurd h (by omega)⟩

/-- The actual quotient induces a cohomology isomorphism in every degree. -/
theorem degOne_quotient_cohomology {A : DGAlg} (M : DGMod A) (a p : Int)
    (hA : IsDegreeAtMostOne A) (hpa : p < a)
    (hH : ∀ n : Int, n < a → M.toComplex.IsAcyclicAt n) (n : Int) :
    let K := degOneKp M p hA
    (∀ z : K.quotientComplex.carrier n, K.quotientComplex.IsCocycle n z →
      ∃ m : M.carrier n, M.toComplex.IsCocycle n m ∧
        Quotient.mk (K.setoid n) m = z) ∧
    (∀ m : M.carrier n, M.toComplex.IsCocycle n m →
      K.quotientComplex.IsCoboundary n (Quotient.mk (K.setoid n) m) →
      M.toComplex.IsCoboundary n m) := by
  intro K
  exact K.quotient_cohomology_iso (degOneKp_acyclic M a p hA hpa hH) n

#print axioms degOneKp
#print axioms degOneKp_least
#print axioms degOneKp_mono
#print axioms degOneKp_acyclic
#print axioms degOne_strictlyBounded_quotient
#print axioms degOne_quotient_cohomology

end MO50236.DegreeOneGeneral
