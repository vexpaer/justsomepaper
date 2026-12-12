import QutritGram
import QutritParity
import QutritCalibration

open scoped BigOperators Matrix
namespace QutritWernerHolevo
set_option maxRecDepth 4096
set_option maxHeartbeats 0

/-- Arbitrary site splitting, rather than a last-site-only construction. -/
def splitSite {n : ℕ} (j : Fin n) : QWord n ≃ BellRest j × Fin 3 where
  toFun a := (⟨Function.update a j 0,Function.update_self _ _ _⟩,a j)
  invFun p := Function.update p.1.val j p.2
  left_inv a := by
    change Function.update (Function.update a j 0) j (a j)=a
    rw [Function.update_idem]
    exact Function.update_eq_self_iff.mpr rfl
  right_inv p := by
    rcases p with ⟨a,c⟩
    apply Prod.ext
    · apply Subtype.ext
      change Function.update (Function.update a.val j c) j 0=a.val
      rw [Function.update_idem]
      exact Function.update_eq_self_iff.mpr a.property.symm
    · exact Function.update_self _ _ _

theorem sum_splitSite {R : Type*} [AddCommMonoid R] {n : ℕ} (j : Fin n)
    (f : QWord n → R) :
    (∑ a : QWord n, f a)=∑ a : BellRest j,∑ c : Fin 3, f (Function.update a.val j c) := by
  calc
    _ = ∑ p : BellRest j × Fin 3, f ((splitSite j).symm p) :=
      Fintype.sum_equiv (splitSite j) f (fun p => f ((splitSite j).symm p)) (fun a => by simp)
    _ = _ := Fintype.sum_prod_type _

def restTensor {n : ℕ} (j : Fin n) (a b c : BellRest j) : ℤ :=
  ∏ i ∈ Finset.univ.erase j, eps (a.val i).val (b.val i).val (c.val i).val

theorem eTensor_splitSite {n : ℕ} (j : Fin n) (a b c : BellRest j)
    (i l k : Fin 3) :
    eTensor (Function.update a.val j i) (Function.update b.val j l)
      (Function.update c.val j k)=restTensor j a b c*eps i.val l.val k.val := by
  unfold eTensor restTensor
  rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ j)]
  simp only [Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have hp' := Finset.ne_of_mem_erase hp
  simp [Function.update_of_ne hp']

def siteSlice {n : ℕ} (j : Fin n) (x : QWord n → ℂ) (i : Fin 3) :
    BellRest j → ℂ := fun a => x (Function.update a.val j i)

noncomputable def restTri {n : ℕ} (j : Fin n)
    (x y z : BellRest j → ℂ) : ℂ :=
  ∑ a : BellRest j, ∑ b : BellRest j, ∑ c : BellRest j,
    (restTensor j a b c:ℂ)*x a*y b*z c

theorem determinantTri_site {n : ℕ} (j : Fin n) (x y z : QWord n → ℂ) :
    determinantTri n x y z =
      ∑ i : Fin 3, ∑ l : Fin 3, ∑ k : Fin 3, (eps i.val l.val k.val:ℂ)*
        restTri j (siteSlice j x i) (siteSlice j y l) (siteSlice j z k) := by
  unfold determinantTri restTri
  simp_rw [sum_splitSite j]
  simp only [eTensor_splitSite,Int.cast_mul,siteSlice]
  rw [sum_reorder_last]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  ring

def siteInsert {n : ℕ} (j : Fin n) (i : Fin 3) (w : BellRest j → ℂ) :
    QWord n → ℂ := fun a =>
  if a j=i then w (splitSite j a).1 else 0

theorem siteSlice_insert {n : ℕ} (j : Fin n) (i k : Fin 3) (w : BellRest j → ℂ) :
    siteSlice j (siteInsert j i w) k=if k=i then w else 0 := by
  funext a
  have h := congrArg Prod.fst ((splitSite j).apply_symm_apply (a,k))
  change (splitSite j (Function.update a.val j k)).1=a at h
  simp only [siteSlice,siteInsert,Function.update_self,h]
  split <;> rfl

theorem restTri_zero_third {n : ℕ} (j : Fin n) (x y : BellRest j → ℂ) :
    restTri j x y 0=0 := by simp [restTri]

theorem determinantTri_site_insert {n : ℕ} (j : Fin n) (i : Fin 3)
    (x y : QWord n → ℂ) (w : BellRest j → ℂ) :
    determinantTri n x y (siteInsert j i w)=
      ∑ a : Fin 3,∑ b : Fin 3, (eps a.val b.val i.val:ℂ)*
        restTri j (siteSlice j x a) (siteSlice j y b) w := by
  rw [determinantTri_site j]
  simp only [siteSlice_insert]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  have h (k : Fin 3) :
      (eps a.val b.val k.val:ℂ)*
        restTri j (siteSlice j x a) (siteSlice j y b) (if k=i then w else 0)=
      if k=i then (eps a.val b.val k.val:ℂ)*
        restTri j (siteSlice j x a) (siteSlice j y b) w else 0 := by
    by_cases hk : k=i <;> simp [hk,restTri_zero_third]
  simp_rw [h]
  simp

theorem siteInsert_dot {n : ℕ} (j : Fin n) (i : Fin 3)
    (x : QWord n → ℂ) (w : BellRest j → ℂ) :
    star x ⬝ᵥ siteInsert j i w = star (siteSlice j x i) ⬝ᵥ w := by
  unfold dotProduct
  rw [sum_splitSite j]
  simp only [Pi.star_apply,siteInsert,Function.update_self,siteSlice]
  apply Finset.sum_congr rfl
  intro a _
  have h (k : Fin 3) :
      (splitSite j (Function.update a.val j k)).1=a :=
    congrArg Prod.fst ((splitSite j).apply_symm_apply (a,k))
  simp_rw [h]
  simp [mul_ite]

/-- The exact stationary formula for all pairs of rows in an odd-copy
extremizing triple. -/
theorem odd_rows_stationarity (m : ℕ) (x y z : QWord (2*m+1) → ℂ)
    (hx : vecSq x=1) (hy : vecSq y=1) (hz : vecSq z=1)
    (hmax : ‖determinantTri (2*m+1) x y z‖^2=tSq (2*m+1))
    (i j : Fin 3) (w : QWord (2*m+1) → ℂ) :
    let U := normingRows m x y z
    determinantTri (2*m+1) (U i) (U j) w =
      determinantTri (2*m+1) x y z *
      ∑ k : Fin 3, (eps i.val j.val k.val:ℂ)*(star (U k) ⬝ᵥ w) := by
  let n := 2*m+1
  let U := normingRows m x y z
  let B := determinantTri n
  have hs12 (a b c : QWord n → ℂ) : B b a c= -B a b c := by
    simpa [B,n,pow_succ,pow_mul] using determinantTri_swap12 n a b c
  have hs23 (a b c : QWord n → ℂ) : B a c b= -B a b c := by
    simpa [B,n,pow_succ,pow_mul] using determinantTri_swap23 n a b c
  have h0 : U 0=x := rfl
  have h1 : U 1=y := rfl
  have h2 : U 2=z := rfl
  have hmax1 : ‖B x z y‖^2=tSq n := by rw [hs23]; simpa [B,n] using hmax
  have hmax2 : ‖B y z x‖^2=tSq n := by
    rw [hs23 y x z,hs12 x y z,neg_neg]
    exact hmax
  have hxy := norming_third_stationary n x y z hx hy hz hmax w
  have hxz := norming_third_stationary n x z y hx hz hy hmax1 w
  have hyz := norming_third_stationary n y z x hy hz hx hmax2 w
  change B (U i) (U j) w = B x y z*∑ k : Fin 3, (eps i.val j.val k.val:ℂ)*(star (U k) ⬝ᵥ w)
  change B x y w=B x y z*(star z ⬝ᵥ w) at hxy
  change B x z w=B x z y*(star y ⬝ᵥ w) at hxz
  change B y z w=B y z x*(star x ⬝ᵥ w) at hyz
  rw [hs23 x y z] at hxz
  rw [hs23 y x z,hs12 x y z,neg_neg] at hyz
  have hyx : B y x w = -(B x y z*(star z ⬝ᵥ w)) := by
    rw [hs12 x y w,hxy]
  have hzx : B z x w = B x y z*(star y ⬝ᵥ w) := by
    rw [hs12 x z w,hxz,neg_mul,neg_neg]
  have hzy : B z y w = -(B x y z*(star x ⬝ᵥ w)) := by
    rw [hs12 y z w,hyz]
  have hxx : B x x w=0 := determinantTri_odd_repeat m x w
  have hyy : B y y w=0 := determinantTri_odd_repeat m y w
  have hzz : B z z w=0 := determinantTri_odd_repeat m z w
  rw [Fin.sum_univ_three]
  simp only [h0, h1, h2]
  fin_cases i <;> fin_cases j
  · change B x x w = _; rw [hxx]; simp [eps]
  · change B x y w = _; rw [hxy]; simp [eps]
  · change B x z w = _; rw [hxz]; simp [eps, mul_neg, neg_mul]
  · change B y x w = _; rw [hyx]; simp [eps, mul_neg]
  · change B y y w = _; rw [hyy]; simp [eps]
  · change B y z w = _; rw [hyz]; simp [eps]
  · change B z x w = _; rw [hzx]; simp [eps]
  · change B z y w = _; rw [hzy]; simp [eps, mul_neg]
  · change B z z w = _; rw [hzz]; simp [eps]


noncomputable def siteCubic {n : ℕ} (U : Matrix (Fin 3) (QWord n) ℂ)
    (j : Fin n) : CubicCoeffs :=
  fun r s l => restTri j (siteMap U j r) (siteMap U j s) (siteMap U j l)

private lemma sum_eps_contract_fin3 (i : Fin 3) (P : ℂ) (f : Fin 3 → ℂ) :
    (∑ r : Fin 3, ∑ s : Fin 3, (eps r.val s.val i.val : ℂ) *
      (P * ∑ k : Fin 3, (eps r.val s.val k.val : ℂ) * f k)) = 2 * P * f i := by
  fin_cases i <;> simp only [Fin.sum_univ_three] <;> norm_num [eps] <;> ring

/-- The paper's exact contraction M(T)=2 B(u1,u2,u3) G for the
actual arbitrary physical site of an odd-copy norming triple. -/
theorem actual_cubic_stationary_contract (m : ℕ) (x y z : QWord (2*m+1) → ℂ)
    (hx : vecSq x=1) (hy : vecSq y=1) (hz : vecSq z=1)
    (hmax : ‖determinantTri (2*m+1) x y z‖^2=tSq (2*m+1))
    (j : Fin (2*m+1)) :
    let U := normingRows m x y z
    cubicContract (siteCubic U j)=
      (2*determinantTri (2*m+1) x y z) • actualSiteGram U j := by
  dsimp only
  let U := normingRows m x y z
  let P := determinantTri (2*m+1) x y z
  ext k l
  rcases k with ⟨i,a⟩
  have he (r s : Fin 3) :
      (∑ b : Fin 3, ∑ c : Fin 3, (eps b.val c.val a.val:ℂ)*
        siteCubic U j (r,b) (s,c) l) =
      P*∑ k : Fin 3, (eps r.val s.val k.val:ℂ)*actualSiteGram U j (k,a) l := by
    have hs := odd_rows_stationarity m x y z hx hy hz hmax r s
      (siteInsert j a (siteMap U j l))
    change determinantTri (2*m+1) (U r) (U s) (siteInsert j a (siteMap U j l)) =
      P*∑ k : Fin 3, (eps r.val s.val k.val:ℂ)*(star (U k) ⬝ᵥ siteInsert j a (siteMap U j l)) at hs
    rw [determinantTri_site_insert] at hs
    simp_rw [siteInsert_dot] at hs
    exact hs
  change (∑ r : Coord,∑ s : Coord, (ePair r s (i,a):ℂ)*siteCubic U j r s l) =
    2*P*actualSiteGram U j (i,a) l
  simp only [Fintype.sum_prod_type,ePair,Int.cast_mul]
  calc
    _ = ∑ r : Fin 3, ∑ s : Fin 3, (eps r.val s.val i.val:ℂ)*
        ∑ b : Fin 3, ∑ c : Fin 3, (eps b.val c.val a.val:ℂ)*siteCubic U j (r,b) (s,c) l := by
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro c _
      ring
    _ = ∑ r : Fin 3, ∑ s : Fin 3, (eps r.val s.val i.val:ℂ)*
        (P*∑ k : Fin 3, (eps r.val s.val k.val:ℂ)*actualSiteGram U j (k,a) l) := by
      simp_rw [he]
    _ = _ := sum_eps_contract_fin3 i P (fun k => actualSiteGram U j (k,a) l)

end QutritWernerHolevo
