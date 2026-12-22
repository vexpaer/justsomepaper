import MO50236Lean.DegreeOneGeneral

namespace MO50236

/-- The inherited A-action on the actual quotient complex. -/
def quotientDG {A : DGAlg} {M : DGMod A} (K : DGSubmodule M) : DGMod A where
  toComplex := K.quotientComplex
  smul {i j} a := Quotient.lift (fun x => Quotient.mk (K.setoid (i + j)) (M.smul a x)) (by
    intro x y h
    apply Quotient.sound
    show K.mem (i + j) (M.toComplex.sub (M.smul a x) (M.smul a y))
    have heq : M.smul a (M.toComplex.sub x y) = M.toComplex.sub (M.smul a x) (M.smul a y) := by
      simp only [CochainComplex.sub, M.smul_add, M.smul_neg]
    rw [← heq]
    exact K.smul_mem a h)
  smul_zero a := Quotient.sound (by rw [M.smul_zero]; exact K.rel_refl _ _)
  zero_smul x := Quotient.inductionOn x (fun m => Quotient.sound (by
    rw [M.zero_smul]; exact K.rel_refl _ _))
  smul_add a x y := Quotient.inductionOn₂ x y (fun m n => Quotient.sound (by
    rw [M.smul_add]; exact K.rel_refl _ _))
  add_smul a b x := Quotient.inductionOn x (fun m => Quotient.sound (by
    rw [M.add_smul]; exact K.rel_refl _ _))
  smul_neg a x := Quotient.inductionOn x (fun m => Quotient.sound (by
    rw [M.smul_neg]; exact K.rel_refl _ _))
  neg_smul a x := Quotient.inductionOn x (fun m => Quotient.sound (by
    rw [M.neg_smul]; exact K.rel_refl _ _))
  one_smul {j} x := by
    refine Quotient.inductionOn x (fun m => ?_)
    change K.quotientComplex.castDeg (Int.zero_add j)
      (Quotient.mk (K.setoid (0 + j)) (M.smul A.one m)) = Quotient.mk (K.setoid j) m
    rw [K.castDeg_quot, M.one_smul]
  smul_assoc {i k j} a b x := by
    refine Quotient.inductionOn x (fun m => ?_)
    change Quotient.mk (K.setoid ((i + k) + j)) (M.smul (A.mul a b) m) =
      K.quotientComplex.castDeg (Int.add_assoc i k j).symm
        (Quotient.mk (K.setoid (i + (k + j))) (M.smul a (M.smul b m)))
    rw [K.castDeg_quot, M.smul_assoc]
  d_smul {i j} a x := by
    refine Quotient.inductionOn x (fun m => ?_)
    rcases M.d_smul a m with ⟨s, hs, hd⟩
    refine ⟨Quotient.mk (K.setoid (j + 1)) s, ?_, ?_⟩
    · rcases hs with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · change Quotient.mk (K.setoid (i + j + 1)) (M.d (M.smul a m)) =
        K.quotientComplex.add
          (K.quotientComplex.castDeg (by omega : (i + 1) + j = i + j + 1)
            (Quotient.mk (K.setoid ((i + 1) + j)) (M.smul (A.d a) m)))
          (K.quotientComplex.castDeg (by omega : i + (j + 1) = i + j + 1)
            (Quotient.mk (K.setoid (i + (j + 1))) (M.smul a s)))
      rw [K.castDeg_quot, K.castDeg_quot]
      exact congrArg (Quotient.mk (K.setoid _)) hd

/-- Quotient projection commutes with the inherited scalar action. -/
theorem quotientDG_smul {A : DGAlg} {M : DGMod A} (K : DGSubmodule M)
    {i j : Int} (a : A.carrier i) (m : M.carrier j) :
    (quotientDG K).smul a (Quotient.mk (K.setoid j) m) =
      Quotient.mk (K.setoid (i+j)) (M.smul a m) := rfl

/-- Bounded DG representative over every algebra concentrated in degrees at most one,
without assuming its degree-zero differential vanishes. The quotient induces an
isomorphism on cohomology, expressed as surjectivity and injectivity on cycle classes. -/
theorem boundedDG_degreeOne {A : DGAlg} (M : DGMod A) (a b p : Int)
    (hA : DegreeOneGeneral.IsDegreeAtMostOne A) (hpa : p < a)
    (hTop : M.toComplex.IsBoundedAbove b)
    (hH : ∀ n : Int, n < a → M.toComplex.IsAcyclicAt n) :
    let K := DegreeOneGeneral.degOneKp M p hA
    let N := quotientDG K
    N.toComplex.IsStrictlyBounded p b ∧
    ∀ n : Int,
      (∀ z : N.carrier n, N.toComplex.IsCocycle n z →
        ∃ m : M.carrier n, M.toComplex.IsCocycle n m ∧
          Quotient.mk (K.setoid n) m = z) ∧
      (∀ m : M.carrier n, M.toComplex.IsCocycle n m →
        N.toComplex.IsCoboundary n (Quotient.mk (K.setoid n) m) →
        M.toComplex.IsCoboundary n m) := by
  intro K N
  refine ⟨(DegreeOneGeneral.degOne_strictlyBounded_quotient M a b p hA hpa hTop hH).1, ?_⟩
  intro n
  exact DegreeOneGeneral.degOne_quotient_cohomology M a p hA hpa hH n

#print axioms quotientDG
#print axioms quotientDG_smul
#print axioms boundedDG_degreeOne

end MO50236
