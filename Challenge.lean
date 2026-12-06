module
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic

@[expose] public section

namespace SharpSeparable

open Matrix

open scoped ComplexOrder MatrixOrder BigOperators

section ComplexMatrices

variable {n : Type*} [Fintype n] [DecidableEq n]

def tracePair (A B : Matrix n n ℂ) : ℝ := (Matrix.trace (A * B)).re

def filtered (d : n → ℂ) (A : Matrix n n ℂ) : Matrix n n ℂ :=
  fun i j => d i * A i j * d j

noncomputable def weightedAverage (s : ℝ) (A B : Matrix n n ℂ) : Matrix n n ℂ :=
  ((s/2 : ℝ):ℂ) • A + ((1/(2*s) : ℝ):ℂ) • B

def phaseTests (A B H L : Matrix n n ℂ) : Prop :=
  ∀ s : ℝ, 0 < s →
    (weightedAverage s A B + H).PosSemidef ∧
    (weightedAverage s A B - H).PosSemidef ∧
    (weightedAverage s A B + L).PosSemidef ∧
    (weightedAverage s A B - L).PosSemidef

def pairedVector (w : n → ℝ) : n × n → ℂ :=
  fun p => if p.1=p.2 then (w p.1:ℂ) else 0

end ComplexMatrices

section Bipartite

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

def operatorBlock (J : Matrix (m × n) (m × n) ℂ) (i j : m) : Matrix n n ℂ :=
  fun k l => J (i,k) (j,l)

def firstCompression (J : Matrix (m × n) (m × n) ℂ) (x : m → ℂ) : Matrix n n ℂ :=
  fun k l => ∑ i, ∑ j, star (x i) * J (i,k) (j,l) * x j

def productColumn (x : m → ℂ) : Matrix (m × n) n ℂ :=
  fun p k => if p.2 = k then x p.1 else 0

def productVector (x : m → ℂ) (y : n → ℂ) : m × n → ℂ :=
  fun p => x p.1 * y p.2

def productPositive (J : Matrix (m × n) (m × n) ℂ) : Prop :=
  J.IsHermitian ∧ ∀ (x : m → ℂ) (y : n → ℂ),
    0 ≤ star (productVector x y) ⬝ᵥ (J *ᵥ productVector x y)

noncomputable def hermitianPart (Y : Matrix n n ℂ) : Matrix n n ℂ :=
  (1/2 : ℂ) • (Y+Yᴴ)

noncomputable def imaginaryPart (Y : Matrix n n ℂ) : Matrix n n ℂ :=
  (-Complex.I/2) • (Y-Yᴴ)

def referenceOperator (B : Matrix n n ℂ) : Matrix (m × n) (m × n) ℂ :=
  fun p q => if p.1 = q.1 then B p.2 q.2 else 0

noncomputable def offEnergy (Y : Matrix n n ℂ) : ℝ :=
  tracePair (hermitianPart Y) (hermitianPart Y) +
  tracePair (imaginaryPart Y) (imaginaryPart Y)

noncomputable def firstFiltered (a : m → ℝ) (J : Matrix (m × n) (m × n) ℂ) :
    Matrix (m × n) (m × n) ℂ :=
  filtered (fun p => (Real.sqrt (a p.1):ℂ)) J

def secondFiltered (C : Matrix n n ℂ) (J : Matrix (m × n) (m × n) ℂ) :
    Matrix (m × n) (m × n) ℂ :=
  (referenceOperator C)ᴴ * J * referenceOperator C

noncomputable def secondDiagonal (b : n → ℝ) : Matrix n n ℂ :=
  Matrix.diagonal (fun i => (Real.sqrt (b i):ℂ))

def exchange : Matrix (n × n) (n × n) ℂ :=
  fun p q => if q = (p.2,p.1) then 1 else 0

def wernerHolevo : Matrix (n × n) (n × n) ℂ := 1-exchange

def gramColumn (C : Matrix (m × n) (m × n) ℂ) (i : m) : Matrix (m × n) n ℂ :=
  fun p k => C p (i,k)

def overlapAtMost (J : Matrix (m × n) (m × n) ℂ) (h : ℝ) : Prop :=
  productPositive (h • (1 : Matrix (m × n) (m × n) ℂ)-J)

end Bipartite

section LocalCompression

variable {p q s t : Type*} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
  [Fintype s] [DecidableEq s] [Fintype t] [DecidableEq t]

def localEmbedding (U : Matrix p s ℂ) (V : Matrix q t ℂ) : Matrix (p × q) (s × t) ℂ :=
  Matrix.kronecker U V

def localCompress (U : Matrix p s ℂ) (V : Matrix q t ℂ)
    (J : Matrix (p × q) (p × q) ℂ) : Matrix (s × t) (s × t) ℂ :=
  Matrix.conjTranspose (localEmbedding U V)*J*localEmbedding U V

end LocalCompression

section SchmidtExistence

variable {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]

end SchmidtExistence

section GroupedTester

variable {p q p' q' s t : Type*} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
  [Fintype p'] [DecidableEq p'] [Fintype q'] [DecidableEq q']
  [Fintype s] [DecidableEq s] [Fintype t] [DecidableEq t]

def groupedTester (X : Matrix p p' ℂ) (Y : Matrix q q' ℂ) :
    (p × q) × (p' × q') → ℂ :=
  fun z => X z.1.1 z.2.1 * Y z.1.2 z.2.2

def conjugateEntries (W : Matrix p s ℂ) : Matrix p s ℂ := fun i j => star (W i j)

def testerNormSq (X : Matrix p p' ℂ) : ℝ :=
  (Matrix.trace (Matrix.conjTranspose X*X)).re

noncomputable def amplificationConstant (r : ℕ) : ℝ :=
  if r ≤ 2 then 1 else if r=3 then 4/3 else (r:ℝ)/2

end GroupedTester

section SwapParties

variable {p q p' q' : Type*} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
  [Fintype p'] [DecidableEq p'] [Fintype q'] [DecidableEq q']

def swapParties (J : Matrix (p × q) (p × q) ℂ) : Matrix (q × p) (q × p) ℂ :=
  J.submatrix (Equiv.prodComm q p) (Equiv.prodComm q p)

end SwapParties

section Saturation

variable {n : Type*} [Fintype n] [DecidableEq n]

end Saturation

section ProjectionAlgebra

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem saturatedOperatorWernerHolevoBlocks (a : Fin 3 → ℝ) (b : n → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0<b j)
    (han : a 0^2+a 1^2+a 2^2=1) (hbn : ∑ j, b j^2=1)
    (J : Matrix (Fin 3 × n) (Fin 3 × n) ℂ)
    (hJ : J.PosSemidef) (hD : productPositive (1-J))
    (he : tracePair (firstFiltered a (secondFiltered (secondDiagonal b) J))
      (firstFiltered a (secondFiltered (secondDiagonal b) J))=4/3) :
    (∀ i, a i=1/Real.sqrt 3) ∧ ∃ (k : ℕ) (W : Fin 3 → Matrix n (Fin k) ℂ),
      Fintype.card n=3*k ∧
      (∀ i, (W i)ᴴ*W i=1) ∧
      (let V : Matrix n (Fin 3 × Fin k) ℂ := fun x p => W p.1 x p.2
       Vᴴ*V=1 ∧ V*Vᴴ=1) ∧
      (∀ i, operatorBlock J i i=1-W i*(W i)ᴴ) ∧
      (∀ i j, i≠j → operatorBlock J i j= -(W j*(W i)ᴴ)) := by sorry

end ProjectionAlgebra

section EndToEnd

variable {p p' q q' : Type*} [Fintype p] [DecidableEq p] [Fintype p'] [DecidableEq p']
  [Fintype q] [DecidableEq q] [Fintype q'] [DecidableEq q']

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

def rankThreeNormalForm (K : Matrix (Fin 3 × n) (Fin 3 × n) ℂ) : Prop :=
  ∃ (k : ℕ) (W : Fin 3 → Matrix n (Fin k) ℂ),
    Fintype.card n=3*k ∧ (∀ i, (W i)ᴴ*W i=1) ∧
    (let V : Matrix n (Fin 3 × Fin k) ℂ := fun x p => W p.1 x p.2
     Vᴴ*V=1 ∧ V*Vᴴ=1) ∧
    (∀ i, operatorBlock K i i=1-W i*(W i)ᴴ) ∧
    (∀ i j, i≠j → operatorBlock K i j= -(W j*(W i)ᴴ))

end EndToEnd

section MaximumOverlap

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

def vectorNormSq (x : m → ℂ) : ℝ := ∑ i, Complex.normSq (x i)

def productExpectation (J : Matrix (m × n) (m × n) ℂ) (x : m → ℂ) (y : n → ℂ) : ℝ :=
  (star (productVector x y) ⬝ᵥ (J *ᵥ productVector x y)).re

def unitProductValues (J : Matrix (m × n) (m × n) ℂ) : Set ℝ :=
  {t | ∃ (x : m → ℂ) (y : n → ℂ), vectorNormSq x=1 ∧ vectorNormSq y=1 ∧
      productExpectation J x y=t}

noncomputable def separableOverlap (J : Matrix (m × n) (m × n) ℂ) : ℝ :=
  sSup (unitProductValues J)

theorem separableOverlapGreatest [Nonempty m] [Nonempty n] (J : Matrix (m × n) (m × n) ℂ) :
    IsGreatest (unitProductValues J) (separableOverlap J) := by sorry

end MaximumOverlap

section FinalTheorems

variable {p p' q q' : Type*} [Fintype p] [DecidableEq p] [Fintype p'] [DecidableEq p']
  [Fintype q] [DecidableEq q] [Fintype q'] [DecidableEq q']

variable [Nonempty p] [Nonempty p'] [Nonempty q] [Nonempty q']

theorem sharpLowRankAmplification (X : Matrix p p' ℂ) (Y : Matrix q q' ℂ)
    (hX : testerNormSq X=1) (hY : testerNormSq Y=1)
    (J : Matrix (p × q) (p × q) ℂ) (K : Matrix (p' × q') (p' × q') ℂ)
    (hJ : J.PosSemidef) (hK : K.PosSemidef) :
    (star (groupedTester X Y) ⬝ᵥ (Matrix.kronecker J K *ᵥ groupedTester X Y)).re ≤
      amplificationConstant (min X.rank Y.rank)*separableOverlap J*separableOverlap K := by sorry

theorem sharpMinimumRankThreeDivisibility (X : Matrix p p' ℂ) (Y : Matrix q q' ℂ)
    (hX : testerNormSq X=1) (hY : testerNormSq Y=1) (hr : min X.rank Y.rank=3)
    (J : Matrix (p × q) (p × q) ℂ) (K : Matrix (p' × q') (p' × q') ℂ)
    (hJ : J.PosSemidef) (hK : K.PosSemidef)
    (hu : 0 < separableOverlap J) (hv : 0 < separableOverlap K)
    (he : (star (groupedTester X Y) ⬝ᵥ (Matrix.kronecker J K *ᵥ groupedTester X Y)).re =
      (4/3)*separableOverlap J*separableOverlap K) :
    3 ∣ X.rank ∧ 3 ∣ Y.rank := by sorry

end FinalTheorems

section Sharpness

noncomputable def flatTester (r : ℕ) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.diagonal (fun _ => ((1/Real.sqrt (r:ℝ):ℝ):ℂ))

theorem qutritSharpness :
    (flatTester 3).rank=3 ∧ testerNormSq (flatTester 3)=1 ∧
      (wernerHolevo (n:=Fin 3)).PosSemidef ∧
      separableOverlap (wernerHolevo (n:=Fin 3))=1 ∧
      (star (groupedTester (flatTester 3) (flatTester 3)) ⬝ᵥ
        (Matrix.kronecker (wernerHolevo (n:=Fin 3)) wernerHolevo *ᵥ
          groupedTester (flatTester 3) (flatTester 3))).re =
          (4/3)*separableOverlap (wernerHolevo (n:=Fin 3))*separableOverlap (wernerHolevo (n:=Fin 3)) := by sorry

end Sharpness

section UnitaryNormalForm

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem saturatedSpectatorFilter (a : Fin 3 → ℝ) (b : n → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0<b j)
    (han : a 0^2+a 1^2+a 2^2=1) (hbn : ∑ j, b j^2=1)
    (J : Matrix (Fin 3 × n) (Fin 3 × n) ℂ)
    (hJ : J.PosSemidef) (hD : productPositive (1-J))
    (he : tracePair (firstFiltered a (secondFiltered (secondDiagonal b) J))
      (firstFiltered a (secondFiltered (secondDiagonal b) J))=4/3) :
    ∃ (k : ℕ) (W : Fin 3 → Matrix n (Fin k) ℂ) (T : Matrix (Fin k) (Fin k) ℂ),
      Fintype.card n=3*k ∧ (∀ i, (W i)ᴴ*W i=1) ∧
      (let V : Matrix n (Fin 3 × Fin k) ℂ := fun x p => W p.1 x p.2
       Vᴴ*V=1 ∧ V*Vᴴ=1) ∧
      (∀ i, operatorBlock J i i=1-W i*(W i)ᴴ) ∧
      (∀ i j, i≠j → operatorBlock J i j= -(W j*(W i)ᴴ)) ∧
      (∀ i, secondDiagonal b*W i=W i*T) := by sorry

end UnitaryNormalForm

section CompleteStatement

variable {p p' q q' : Type*} [Fintype p] [DecidableEq p] [Fintype p'] [DecidableEq p']
  [Fintype q] [DecidableEq q] [Fintype q'] [DecidableEq q']

variable [Nonempty p] [Nonempty p'] [Nonempty q] [Nonempty q']

def rankThreeEqualityWitness (X : Matrix p p' ℂ) (Y : Matrix q q' ℂ)
    (J : Matrix (p × q) (p × q) ℂ) (K : Matrix (p' × q') (p' × q') ℂ) : Prop :=
  ∃ (U : Matrix p (Fin 3) ℂ) (W : Matrix p' (Fin 3) ℂ)
      (V : Matrix q (Fin Y.rank) ℂ) (Z : Matrix q' (Fin Y.rank) ℂ)
      (a : Fin 3 → ℝ) (b : Fin Y.rank → ℝ),
      Uᴴ*U=1 ∧ Wᴴ*W=1 ∧ Vᴴ*V=1 ∧ Zᴴ*Z=1 ∧
      X=U*Matrix.diagonal (fun k => (a k:ℂ))*Wᴴ ∧
      Y=V*Matrix.diagonal (fun k => (b k:ℂ))*Zᴴ ∧
      (∀ j, 0<b j) ∧ (∀ i, a i=1/Real.sqrt 3) ∧
      ((separableOverlap J)⁻¹ • localCompress U V J)ᵀ =
        (separableOverlap K)⁻¹ • localCompress (conjugateEntries W) (conjugateEntries Z) K ∧
      rankThreeNormalForm ((separableOverlap J)⁻¹ • localCompress U V J) ∧
      rankThreeNormalForm ((separableOverlap K)⁻¹ • localCompress (conjugateEntries W) (conjugateEntries Z) K)

theorem rankThreeEqualityWitnessOfSaturation (X : Matrix p p' ℂ) (Y : Matrix q q' ℂ)
    (hX : testerNormSq X=1) (hY : testerNormSq Y=1) (hr : X.rank=3)
    (J : Matrix (p × q) (p × q) ℂ) (K : Matrix (p' × q') (p' × q') ℂ)
    (hJ : J.PosSemidef) (hK : K.PosSemidef)
    (hu : 0 < separableOverlap J) (hv : 0 < separableOverlap K)
    (he : (star (groupedTester X Y) ⬝ᵥ (Matrix.kronecker J K *ᵥ groupedTester X Y)).re =
      (4/3)*separableOverlap J*separableOverlap K) :
    rankThreeEqualityWitness X Y J K := by sorry

theorem sharpMinimumRankThreeRigidity (X : Matrix p p' ℂ) (Y : Matrix q q' ℂ)
    (hX : testerNormSq X=1) (hY : testerNormSq Y=1) (hr : min X.rank Y.rank=3)
    (J : Matrix (p × q) (p × q) ℂ) (K : Matrix (p' × q') (p' × q') ℂ)
    (hJ : J.PosSemidef) (hK : K.PosSemidef)
    (hu : 0 < separableOverlap J) (hv : 0 < separableOverlap K)
    (he : (star (groupedTester X Y) ⬝ᵥ (Matrix.kronecker J K *ᵥ groupedTester X Y)).re =
      (4/3)*separableOverlap J*separableOverlap K) :
    (X.rank=3 ∧ rankThreeEqualityWitness X Y J K) ∨
    (Y.rank=3 ∧ rankThreeEqualityWitness Y X (swapParties J) (swapParties K)) := by sorry

theorem generalMinimumRankAmplification (X : Matrix p p' ℂ) (Y : Matrix q q' ℂ)
    (hX : testerNormSq X=1) (hY : testerNormSq Y=1) (hr : 2 ≤ min X.rank Y.rank)
    (J : Matrix (p × q) (p × q) ℂ) (K : Matrix (p' × q') (p' × q') ℂ)
    (hJ : J.PosSemidef) (hK : K.PosSemidef) :
    (star (groupedTester X Y) ⬝ᵥ (Matrix.kronecker J K *ᵥ groupedTester X Y)).re ≤
      ((min X.rank Y.rank:ℕ):ℝ)/2*separableOverlap J*separableOverlap K := by sorry

end CompleteStatement

theorem lowRankIdentitySharpness (r : ℕ) (hr : 0<r) (hr2 : r ≤ 2) :
    (flatTester r).rank=r ∧ testerNormSq (flatTester r)=1 ∧
    (1:Matrix (Fin r × Fin r) (Fin r × Fin r) ℂ).PosSemidef ∧
    (star (groupedTester (flatTester r) (flatTester r)) ⬝ᵥ
      (Matrix.kronecker (1:Matrix (Fin r × Fin r) (Fin r × Fin r) ℂ) 1 *ᵥ
        groupedTester (flatTester r) (flatTester r))).re =
      amplificationConstant r*separableOverlap (1:Matrix (Fin r × Fin r) (Fin r × Fin r) ℂ)*
        separableOverlap (1:Matrix (Fin r × Fin r) (Fin r × Fin r) ℂ) := by sorry

section GroupedOverlapCorollary

variable {p p' q q' : Type*} [Fintype p] [DecidableEq p] [Fintype p'] [DecidableEq p']
  [Fintype q] [DecidableEq q] [Fintype q'] [DecidableEq q']

variable [Nonempty p] [Nonempty p'] [Nonempty q] [Nonempty q']

def groupedIndex : ((p × p') × (q × q')) ≃ ((p × q) × (p' × q')) where
  toFun z := ((z.1.1,z.2.1),(z.1.2,z.2.2))
  invFun z := ((z.1.1,z.2.1),(z.1.2,z.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

def groupedOperator (J : Matrix (p × q) (p × q) ℂ) (K : Matrix (p' × q') (p' × q') ℂ) :
    Matrix ((p × p') × (q × q')) ((p × p') × (q × q')) ℂ :=
  (Matrix.kronecker J K).submatrix groupedIndex groupedIndex

theorem qubitStrongMultiplicativity (J : Matrix (p × q) (p × q) ℂ)
    (K : Matrix (p' × q') (p' × q') ℂ) (hJ : J.PosSemidef) (hK : K.PosSemidef)
    (hcard : min (min (Fintype.card p) (Fintype.card p'))
      (min (Fintype.card q) (Fintype.card q')) ≤ 2) :
    separableOverlap (groupedOperator J K)=separableOverlap J*separableOverlap K := by sorry

end GroupedOverlapCorollary

end SharpSeparable
