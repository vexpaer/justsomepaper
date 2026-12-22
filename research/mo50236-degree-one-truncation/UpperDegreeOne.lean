import MO50236Lean.QuotientDG

namespace MO50236.DegreeOneGeneral

def AnnOne {A : DGAlg} (M : DGMod A) {n : Int} (x : M.carrier n) : Prop :=
  ∀ a : A.carrier 1, M.smul a x = M.zero (1 + n)

private theorem ann_zero {A : DGAlg} (M : DGMod A) (n : Int) : AnnOne M (M.zero n) :=
  fun a => M.smul_zero a

private theorem ann_add {A : DGAlg} (M : DGMod A) {n : Int} {x y : M.carrier n}
    (hx : AnnOne M x) (hy : AnnOne M y) : AnnOne M (M.add x y) := by
  intro a
  rw [M.smul_add, hx a, hy a, M.add_zero]

private theorem ann_neg {A : DGAlg} (M : DGMod A) {n : Int} {x : M.carrier n}
    (hx : AnnOne M x) : AnnOne M (M.neg x) := by
  intro a
  rw [M.smul_neg, hx a, M.toComplex.neg_zero]

private theorem ann_cast {A : DGAlg} (M : DGMod A) {n m : Int} (h : n = m)
    {x : M.carrier n} (hx : AnnOne M x) : AnnOne M (M.toComplex.castDeg h x) := by
  cases h
  exact hx

private theorem ann_smul0 {A : DGAlg} (M : DGMod A) {j i : Int} (hi : i = 0)
    (a : A.carrier i) {x : M.carrier j} (hx : AnnOne M x) :
    AnnOne M (M.smul a x) := by
  intro c
  have h := hx (A.toComplex.castDeg (by omega : 1 + i = 1) (A.mul c a))
  have heq : M.smul (A.toComplex.castDeg (by omega : 1 + i = 1) (A.mul c a)) x =
      M.toComplex.castDeg (by omega : 1 + (i + j) = 1 + j) (M.smul c (M.smul a x)) := by
    subst hi
    have h1 : ∀ {k k' : Int} (hk : k = k') (d : A.carrier k),
        M.smul (A.toComplex.castDeg hk d) x =
          M.toComplex.castDeg (by omega : k + j = k' + j) (M.smul d x) := by
      intro k k' hk d; cases hk; rfl
    rw [h1, M.smul_assoc, M.toComplex.castDeg_trans]
  rw [heq] at h
  have hh := congrArg (M.toComplex.castDeg (by omega : 1 + j = 1 + (i + j))) h
  rw [M.toComplex.castDeg_trans, M.toComplex.castDeg_rfl, M.toComplex.castDeg_zero] at hh
  exact hh

private theorem ann_smul1 {A : DGAlg} (M : DGMod A) (hA : IsDegreeAtMostOne A)
    {j i : Int} (hi : i = 1) (a : A.carrier i) (x : M.carrier j) :
    AnnOne M (M.smul a x) := by
  intro c
  have hh := M.smul_assoc c a x
  rw [hA.above_one (1 + i) (by omega) (A.mul c a), M.zero_smul] at hh
  have he := congrArg (M.toComplex.castDeg (Int.add_assoc 1 i j)) hh
  rw [M.toComplex.castDeg_zero, M.toComplex.castDeg_trans, M.toComplex.castDeg_rfl] at he
  exact he.symm

private theorem smul_ann {A : DGAlg} (M : DGMod A) {j i : Int} (hi : i = 1)
    (a : A.carrier i) {x : M.carrier j} (hx : AnnOne M x) :
    M.smul a x = M.zero (i + j) := by
  subst hi
  exact hx a

private theorem ann_d_smul1 {A : DGAlg} (M : DGMod A) (hA : IsDegreeAtMostOne A)
    {j : Int} (a : A.carrier 1) (x : M.carrier j) :
    AnnOne M (M.d (M.smul a x)) := by
  rcases M.d_smul a x with ⟨s, _, h⟩
  rw [h, hA.above_one (1+1) (by omega) (A.d a), M.zero_smul,
    M.toComplex.castDeg_zero, M.zero_add]
  exact ann_cast M _ (ann_smul1 M hA rfl a s)

private theorem ann_d_smul0 {A : DGAlg} (M : DGMod A) (hA : IsDegreeAtMostOne A)
    {j : Int} (a : A.carrier 0) {x : M.carrier j} (hx : AnnOne M (M.d x)) :
    AnnOne M (M.d (M.smul a x)) := by
  rcases M.d_smul a x with ⟨s, hs, h⟩
  rw [h]
  apply ann_add M
  · exact ann_cast M _ (ann_smul1 M hA (by omega) (A.d a) x)
  · apply ann_cast M _
    apply ann_smul0 M rfl a
    rcases hs with rfl | rfl
    · exact hx
    · exact ann_neg M hx

private theorem ann_d_smulNeg1 {A : DGAlg} (M : DGMod A)
    {j : Int} (a : A.carrier (-1)) {x : M.carrier j}
    (hxd : M.d x = M.zero (j + 1)) (hx : AnnOne M x) :
    AnnOne M (M.d (M.smul a x)) := by
  rcases M.d_smul a x with ⟨s, hs, h⟩
  have hz : s = M.zero (j+1) := by
    rcases hs with rfl | rfl
    · exact hxd
    · rw [hxd, M.toComplex.neg_zero]
  rw [h, hz, M.smul_zero, M.toComplex.castDeg_zero, M.add_zero]
  exact ann_cast M _ (ann_smul0 M (by omega) (A.d a) hx)

private theorem d_smul1_zero {A : DGAlg} (M : DGMod A) (hA : IsDegreeAtMostOne A)
    {j : Int} (a : A.carrier 1) {x : M.carrier j} (hx : AnnOne M (M.d x)) :
    M.d (M.smul a x) = M.zero ((1+j)+1) := by
  rcases M.d_smul a x with ⟨s, hs, h⟩
  have ha : AnnOne M s := by
    rcases hs with rfl | rfl
    · exact hx
    · exact ann_neg M hx
  rw [h, hA.above_one (1+1) (by omega) (A.d a), M.zero_smul,
    M.toComplex.castDeg_zero, M.zero_add, ha a, M.toComplex.castDeg_zero]

private theorem d_smul0_zero {A : DGAlg} (M : DGMod A)
    {j : Int} (a : A.carrier 0) {x : M.carrier j}
    (hxd : M.d x = M.zero (j+1)) (hx : AnnOne M x) :
    M.d (M.smul a x) = M.zero ((0+j)+1) := by
  rcases M.d_smul a x with ⟨s, hs, h⟩
  have hz : s = M.zero (j+1) := by
    rcases hs with rfl | rfl
    · exact hxd
    · rw [hxd, M.toComplex.neg_zero]
  have ha := smul_ann M (by omega : (0 : Int)+1=1) (A.d a) hx
  rw [h, ha, hz, M.smul_zero, M.toComplex.castDeg_zero, M.toComplex.castDeg_zero, M.add_zero]

/-- The upper canonical DG submodule for algebra support ≤ 1. -/
def upperDegreeOne {A : DGAlg} (M : DGMod A) (q : Int) (hA : IsDegreeAtMostOne A) :
    DGSubmodule M where
  mem n x := (n = q - 1 → AnnOne M (M.d x)) ∧
    (n = q → M.d x = M.zero (n+1) ∧ AnnOne M x) ∧
    (q < n → x = M.zero n)
  zero_mem n := ⟨fun _ => by rw [M.d_zero]; exact ann_zero M _,
    fun _ => ⟨M.d_zero n, ann_zero M _⟩, fun _ => rfl⟩
  add_mem {n x y} hx hy := ⟨fun h => by rw [M.d_add]; exact ann_add M (hx.1 h) (hy.1 h),
    fun h => ⟨by rw [M.d_add, (hx.2.1 h).1, (hy.2.1 h).1, M.add_zero],
      ann_add M (hx.2.1 h).2 (hy.2.1 h).2⟩,
    fun h => by rw [hx.2.2 h, hy.2.2 h, M.add_zero]⟩
  neg_mem {n x} hx := ⟨fun h => by rw [M.d_neg]; exact ann_neg M (hx.1 h),
    fun h => ⟨by rw [M.d_neg, (hx.2.1 h).1, M.toComplex.neg_zero],
      ann_neg M (hx.2.1 h).2⟩,
    fun h => by rw [hx.2.2 h, M.toComplex.neg_zero]⟩
  d_mem {n x} hx := ⟨fun _ => by rw [M.d_sq]; exact ann_zero M _,
    fun h => ⟨M.d_sq x, hx.1 (by omega)⟩,
    fun h => by
      by_cases hq : n=q
      · exact (hx.2.1 hq).1
      · rw [hx.2.2 (by omega), M.d_zero]⟩
  smul_mem {i j} a {x} hx := by
    by_cases hbig : 1 < i
    · rw [hA.above_one i hbig a, M.zero_smul]
      exact ⟨fun _ => by rw [M.d_zero]; exact ann_zero M _,
        fun _ => ⟨M.d_zero _, ann_zero M _⟩, fun _ => rfl⟩
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · by_cases h1 : i=1
      · subst h1
        exact ann_d_smul1 M hA a x
      by_cases h0 : i=0
      · subst h0
        exact ann_d_smul0 M hA a (hx.1 (by omega))
      by_cases hj : j=q
      · have hi : i = -1 := by omega
        subst hi
        exact ann_d_smulNeg1 M a (hx.2.1 hj).1 (hx.2.1 hj).2
      · rw [hx.2.2 (by omega), M.smul_zero, M.d_zero]
        exact ann_zero M _
    · by_cases h1 : i=1
      · subst h1
        exact ⟨d_smul1_zero M hA a (hx.1 (by omega)), ann_smul1 M hA rfl a x⟩
      by_cases h0 : i=0
      · subst h0
        exact ⟨d_smul0_zero M a (hx.2.1 (by omega)).1 (hx.2.1 (by omega)).2,
          ann_smul0 M rfl a (hx.2.1 (by omega)).2⟩
      · rw [hx.2.2 (by omega), M.smul_zero]
        exact ⟨M.d_zero _, ann_zero M _⟩
    · by_cases h1 : i=1
      · subst h1
        by_cases hj : j=q
        · exact (hx.2.1 hj).2 a
        · rw [hx.2.2 (by omega), M.smul_zero]
      · rw [hx.2.2 (by omega), M.smul_zero]

theorem upperDegreeOne_bounded {A : DGAlg} (M : DGMod A) (q : Int)
    (hA : IsDegreeAtMostOne A) :
    (upperDegreeOne M q hA).toComplexSub.IsBoundedAbove q := by
  intro n hn x
  apply Subtype.ext
  exact x.2.2.2 hn

/-- Among DG submodules vanishing above q, the construction is greatest. -/
theorem upperDegreeOne_greatest {A : DGAlg} (M : DGMod A) (q : Int)
    (hA : IsDegreeAtMostOne A) (L : DGSubmodule M)
    (hL : L.toComplexSub.IsBoundedAbove q) : ∀ n : Int, ∀ x : M.carrier n,
    L.mem n x → (upperDegreeOne M q hA).mem n x := by
  intro n x hx
  refine ⟨fun hn a => ?_, fun hn => ⟨?_, fun a => ?_⟩, fun hn => ?_⟩
  · have he := hL (1+(n+1)) (by omega) ⟨M.smul a (M.d x), L.smul_mem a (L.d_mem hx)⟩
    exact congrArg Subtype.val he
  · have he := hL (n+1) (by omega) ⟨M.d x, L.d_mem hx⟩
    exact congrArg Subtype.val he
  · have he := hL (1+n) (by omega) ⟨M.smul a x, L.smul_mem a hx⟩
    exact congrArg Subtype.val he
  · exact congrArg Subtype.val (hL n hn ⟨x,hx⟩)

theorem upperDegreeOne_mono {A : DGAlg} (M : DGMod A) (q r : Int)
    (hA : IsDegreeAtMostOne A) (hqr : q ≤ r) : ∀ n : Int, ∀ x : M.carrier n,
    (upperDegreeOne M q hA).mem n x → (upperDegreeOne M r hA).mem n x := by
  apply upperDegreeOne_greatest M r hA (upperDegreeOne M q hA)
  intro n hn x
  exact upperDegreeOne_bounded M q hA n (by omega) x

/-- If H^n(M)=0 above b and b<q, inclusion of the upper truncation is a
quasi-isomorphism, with cohomology surjectivity expressed by representatives
differing by a coboundary. -/
theorem upperDegreeOne_cohomology {A : DGAlg} (M : DGMod A) (b q : Int)
    (hA : IsDegreeAtMostOne A) (hbq : b < q)
    (hH : ∀ n : Int, b < n → M.toComplex.IsAcyclicAt n) (n : Int) :
    let L := upperDegreeOne M q hA
    (∀ x : M.carrier n, M.toComplex.IsCocycle n x →
      ∃ z : L.toComplexSub.carrier n, L.toComplexSub.IsCocycle n z ∧
        M.toComplex.IsCoboundary n (M.toComplex.sub x z.val)) ∧
    (∀ z : L.toComplexSub.carrier n, L.toComplexSub.IsCocycle n z →
      M.toComplex.IsCoboundary n z.val → L.toComplexSub.IsCoboundary n z) := by
  intro L
  constructor
  · intro x hx
    by_cases hn : n < q
    · have hmem : L.mem n x := ⟨fun _ => by
          change M.d x = M.zero (n+1) at hx
          rw [hx]; exact ann_zero M _,
        fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
      refine ⟨⟨x,hmem⟩, Subtype.ext hx, ?_⟩
      change M.toComplex.IsCoboundary n (M.toComplex.sub x x)
      rw [M.toComplex.sub_self]
      exact M.toComplex.isCoboundary_zero n
    · refine ⟨L.toComplexSub.zero n, L.toComplexSub.d_zero n, ?_⟩
      change M.toComplex.IsCoboundary n (M.toComplex.sub x (M.zero n))
      rw [M.toComplex.sub_zero]
      exact hH n (by omega) x hx
  · intro z _hz hx
    by_cases hn : n ≤ q
    · rcases hx with ⟨u, hu⟩
      have hmem : L.mem (n-1) u := by
        refine ⟨fun heq => ?_, fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
        have hq : n=q := by omega
        have hAnn : AnnOne M z.val := (z.2.2.1 hq).2
        rw [← hu] at hAnn
        have hh := ann_cast M (by omega : n = (n-1)+1) hAnn
        rwa [M.toComplex.castDeg_trans, M.toComplex.castDeg_rfl] at hh
      refine ⟨⟨u,hmem⟩, ?_⟩
      apply Subtype.ext
      rw [DGSubmodule.castDeg_sub_val']
      exact hu
    · have hz0 : z = L.toComplexSub.zero n := upperDegreeOne_bounded M q hA n (by omega) z
      rw [hz0]
      exact L.toComplexSub.isCoboundary_zero n

/-- Lower cohomology vanishing is inherited by this upper truncation. -/
theorem upperDegreeOne_acyclicAt {A : DGAlg} (M : DGMod A) (b q : Int)
    (hA : IsDegreeAtMostOne A) (hbq : b < q)
    (hH : ∀ n : Int, b < n → M.toComplex.IsAcyclicAt n)
    (n : Int) (hn : M.toComplex.IsAcyclicAt n) :
    (upperDegreeOne M q hA).toComplexSub.IsAcyclicAt n := by
  intro z hz
  exact (upperDegreeOne_cohomology M b q hA hbq hH n).2 z hz (hn z.val (congrArg Subtype.val hz))

/-- With no strict boundedness assumption on M, the canonical upper submodule
followed by the canonical lower quotient yields a bounded DG representative.
Both legs of the zigzag induce cohomology isomorphisms. -/
theorem boundedDG_from_bounded_cohomology {A : DGAlg} (M : DGMod A) (a b p q : Int)
    (hA : IsDegreeAtMostOne A) (hpa : p < a) (hbq : b < q)
    (hH : M.toComplex.HasCohomologyIn a b) :
    let L := upperDegreeOne M q hA
    let U := L.toDGMod
    let K := degOneKp U p hA
    let N := quotientDG K
    N.toComplex.IsStrictlyBounded p q ∧
    (∀ n : Int,
      (∀ x : M.carrier n, M.toComplex.IsCocycle n x →
        ∃ z : L.toComplexSub.carrier n, L.toComplexSub.IsCocycle n z ∧
          M.toComplex.IsCoboundary n (M.toComplex.sub x z.val)) ∧
      (∀ z : L.toComplexSub.carrier n, L.toComplexSub.IsCocycle n z →
        M.toComplex.IsCoboundary n z.val → L.toComplexSub.IsCoboundary n z)) ∧
    (∀ n : Int,
      (∀ z : N.carrier n, N.toComplex.IsCocycle n z →
        ∃ m : U.carrier n, U.toComplex.IsCocycle n m ∧
          Quotient.mk (K.setoid n) m = z) ∧
      (∀ m : U.carrier n, U.toComplex.IsCocycle n m →
        N.toComplex.IsCoboundary n (Quotient.mk (K.setoid n) m) →
        U.toComplex.IsCoboundary n m)) := by
  intro L U K N
  have hLow : ∀ n : Int, n < a → U.toComplex.IsAcyclicAt n := by
    intro n hn
    exact upperDegreeOne_acyclicAt M b q hA hbq hH.2 n (hH.1 n hn)
  have h := boundedDG_degreeOne U a q p hA hpa (upperDegreeOne_bounded M q hA) hLow
  exact ⟨h.1, fun n => upperDegreeOne_cohomology M b q hA hbq hH.2 n, h.2⟩

#print axioms upperDegreeOne
#print axioms upperDegreeOne_bounded
#print axioms upperDegreeOne_greatest
#print axioms upperDegreeOne_mono
#print axioms upperDegreeOne_cohomology
#print axioms boundedDG_from_bounded_cohomology

end MO50236.DegreeOneGeneral
