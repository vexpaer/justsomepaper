module

public import C1HopfInvariantAlgebra

@[expose] public section

namespace KiteDynamics
open MvPolynomial Finset

noncomputable section

private def hp (a b c d : ℕ) : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![a,b,c,d]

private theorem rot_expand (P : C1SymplecticPoly) :
    c1HopfRotationD ℝ P =
      X 0 * pderiv 1 P - X 1 * pderiv 0 P + X 2 * pderiv 3 P - X 3 * pderiv 2 P := by
  let D : Derivation ℝ C1SymplecticPoly C1SymplecticPoly :=
    X (R := ℝ) (0 : Fin 4) • pderiv 1 - X (R := ℝ) (1 : Fin 4) • pderiv 0 + X (R := ℝ) (2 : Fin 4) • pderiv 3 - X (R := ℝ) (3 : Fin 4) • pderiv 2
  have h : c1HopfRotationD ℝ = D := by
    apply MvPolynomial.derivation_ext (R := ℝ)
    intro i
    fin_cases i <;> simp [D,c1HopfRotationD,pderiv_X]
  rw [h]
  rfl

private theorem hp_app (a b c d : ℕ) (i : Fin 4) :
    hp a b c d i = (![a,b,c,d] : Fin 4 → ℕ) i := rfl

private theorem rot_0004 (P : C1SymplecticPoly) :
    (c1HopfRotationD ℝ P).coeff (hp 0 0 0 4) = (-1:ℝ)*(P.coeff (hp 0 0 1 3)) := by
  rw [rot_expand]
  simp only [MvPolynomial.coeff_add,coeff_sub,coeff_X_mul',Finsupp.mem_support_iff,hp_app,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three]
  norm_num
  have h0013 : hp 0 0 0 4 - Finsupp.single 3 1 + Finsupp.single 2 1 = hp 0 0 1 3 := by
    ext k
    fin_cases k <;> simp [hp_app,Finsupp.add_apply,Finsupp.tsub_apply]
  simp only [coeff_pderiv,h0013]
  norm_num [hp_app,Finsupp.tsub_apply]
  <;> ring

private theorem rot_0022 (P : C1SymplecticPoly) :
    (c1HopfRotationD ℝ P).coeff (hp 0 0 2 2) = (3:ℝ)*(P.coeff (hp 0 0 1 3)) + (-3:ℝ)*(P.coeff (hp 0 0 3 1)) := by
  rw [rot_expand]
  simp only [MvPolynomial.coeff_add,coeff_sub,coeff_X_mul',Finsupp.mem_support_iff,hp_app,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three]
  norm_num
  have h0013 : hp 0 0 2 2 - Finsupp.single 2 1 + Finsupp.single 3 1 = hp 0 0 1 3 := by
    ext k
    fin_cases k <;> simp [hp_app,Finsupp.add_apply,Finsupp.tsub_apply]
  have h0031 : hp 0 0 2 2 - Finsupp.single 3 1 + Finsupp.single 2 1 = hp 0 0 3 1 := by
    ext k
    fin_cases k <;> simp [hp_app,Finsupp.add_apply,Finsupp.tsub_apply]
  simp only [coeff_pderiv,h0013,h0031]
  norm_num [hp_app,Finsupp.tsub_apply]
  <;> ring

private theorem rot_0031 (P : C1SymplecticPoly) :
    (c1HopfRotationD ℝ P).coeff (hp 0 0 3 1) = (2:ℝ)*(P.coeff (hp 0 0 2 2)) + (-4:ℝ)*(P.coeff (hp 0 0 4 0)) := by
  rw [rot_expand]
  simp only [MvPolynomial.coeff_add,coeff_sub,coeff_X_mul',Finsupp.mem_support_iff,hp_app,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three]
  norm_num
  have h0022 : hp 0 0 3 1 - Finsupp.single 2 1 + Finsupp.single 3 1 = hp 0 0 2 2 := by
    ext k
    fin_cases k <;> simp [hp_app,Finsupp.add_apply,Finsupp.tsub_apply]
  have h0040 : hp 0 0 3 1 - Finsupp.single 3 1 + Finsupp.single 2 1 = hp 0 0 4 0 := by
    ext k
    fin_cases k <;> simp [hp_app,Finsupp.add_apply,Finsupp.tsub_apply]
  simp only [coeff_pderiv,h0022,h0040]
  norm_num [hp_app,Finsupp.tsub_apply]
  <;> ring

private theorem rot_0013 (P : C1SymplecticPoly) :
    (c1HopfRotationD ℝ P).coeff (hp 0 0 1 3) = (4:ℝ)*(P.coeff (hp 0 0 0 4)) + (-2:ℝ)*(P.coeff (hp 0 0 2 2)) := by
  rw [rot_expand]
  simp only [MvPolynomial.coeff_add,coeff_sub,coeff_X_mul',Finsupp.mem_support_iff,hp_app,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three]
  norm_num
  have h0004 : hp 0 0 1 3 - Finsupp.single 2 1 + Finsupp.single 3 1 = hp 0 0 0 4 := by
    ext k
    fin_cases k <;> simp [hp_app,Finsupp.add_apply,Finsupp.tsub_apply]
  have h0022 : hp 0 0 1 3 - Finsupp.single 3 1 + Finsupp.single 2 1 = hp 0 0 2 2 := by
    ext k
    fin_cases k <;> simp [hp_app,Finsupp.add_apply,Finsupp.tsub_apply]
  simp only [coeff_pderiv,h0004,h0022]
  norm_num [hp_app,Finsupp.tsub_apply]
  <;> ring

private theorem rot_0103 (P : C1SymplecticPoly) :
    (c1HopfRotationD ℝ P).coeff (hp 0 1 0 3) = (-1:ℝ)*(P.coeff (hp 1 0 0 3)) + (-1:ℝ)*(P.coeff (hp 0 1 1 2)) := by
  rw [rot_expand]
  simp only [MvPolynomial.coeff_add,coeff_sub,coeff_X_mul',Finsupp.mem_support_iff,hp_app,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three]
  norm_num
  have h1003 : hp 0 1 0 3 - Finsupp.single 1 1 + Finsupp.single 0 1 = hp 1 0 0 3 := by
    ext k
    fin_cases k <;> simp [hp_app,Finsupp.add_apply,Finsupp.tsub_apply]
  have h0112 : hp 0 1 0 3 - Finsupp.single 3 1 + Finsupp.single 2 1 = hp 0 1 1 2 := by
    ext k
    fin_cases k <;> simp [hp_app,Finsupp.add_apply,Finsupp.tsub_apply]
  simp only [coeff_pderiv,h1003,h0112]
  norm_num [hp_app,Finsupp.tsub_apply]
  <;> ring

private theorem rot_0130 (P : C1SymplecticPoly) :
    (c1HopfRotationD ℝ P).coeff (hp 0 1 3 0) = (-1:ℝ)*(P.coeff (hp 1 0 3 0)) + (1:ℝ)*(P.coeff (hp 0 1 2 1)) := by
  rw [rot_expand]
  simp only [MvPolynomial.coeff_add,coeff_sub,coeff_X_mul',Finsupp.mem_support_iff,hp_app,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three]
  norm_num
  have h1030 : hp 0 1 3 0 - Finsupp.single 1 1 + Finsupp.single 0 1 = hp 1 0 3 0 := by
    ext k
    fin_cases k <;> simp [hp_app,Finsupp.add_apply,Finsupp.tsub_apply]
  have h0121 : hp 0 1 3 0 - Finsupp.single 2 1 + Finsupp.single 3 1 = hp 0 1 2 1 := by
    ext k
    fin_cases k <;> simp [hp_app,Finsupp.add_apply,Finsupp.tsub_apply]
  simp only [coeff_pderiv,h1030,h0121]
  norm_num [hp_app,Finsupp.tsub_apply]
  <;> ring

private theorem rot_0400 (P : C1SymplecticPoly) :
    (c1HopfRotationD ℝ P).coeff (hp 0 4 0 0) = (-1:ℝ)*(P.coeff (hp 1 3 0 0)) := by
  rw [rot_expand]
  simp only [MvPolynomial.coeff_add,coeff_sub,coeff_X_mul',Finsupp.mem_support_iff,hp_app,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three]
  norm_num
  have h1300 : hp 0 4 0 0 - Finsupp.single 1 1 + Finsupp.single 0 1 = hp 1 3 0 0 := by
    ext k
    fin_cases k <;> simp [hp_app,Finsupp.add_apply,Finsupp.tsub_apply]
  simp only [coeff_pderiv,h1300]
  norm_num [hp_app,Finsupp.tsub_apply]
  <;> ring

private theorem rot_1012 (P : C1SymplecticPoly) :
    (c1HopfRotationD ℝ P).coeff (hp 1 0 1 2) = (3:ℝ)*(P.coeff (hp 1 0 0 3)) + (-2:ℝ)*(P.coeff (hp 1 0 2 1)) + (1:ℝ)*(P.coeff (hp 0 1 1 2)) := by
  rw [rot_expand]
  simp only [MvPolynomial.coeff_add,coeff_sub,coeff_X_mul',Finsupp.mem_support_iff,hp_app,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three]
  norm_num
  have h1003 : hp 1 0 1 2 - Finsupp.single 2 1 + Finsupp.single 3 1 = hp 1 0 0 3 := by
    ext k
    fin_cases k <;> simp [hp_app,Finsupp.add_apply,Finsupp.tsub_apply]
  have h1021 : hp 1 0 1 2 - Finsupp.single 3 1 + Finsupp.single 2 1 = hp 1 0 2 1 := by
    ext k
    fin_cases k <;> simp [hp_app,Finsupp.add_apply,Finsupp.tsub_apply]
  have h0112 : hp 1 0 1 2 - Finsupp.single 0 1 + Finsupp.single 1 1 = hp 0 1 1 2 := by
    ext k
    fin_cases k <;> simp [hp_app,Finsupp.add_apply,Finsupp.tsub_apply]
  simp only [coeff_pderiv,h1003,h1021,h0112]
  norm_num [hp_app,Finsupp.tsub_apply]
  <;> ring

private theorem rot_0121 (P : C1SymplecticPoly) :
    (c1HopfRotationD ℝ P).coeff (hp 0 1 2 1) = (-1:ℝ)*(P.coeff (hp 1 0 2 1)) + (2:ℝ)*(P.coeff (hp 0 1 1 2)) + (-3:ℝ)*(P.coeff (hp 0 1 3 0)) := by
  rw [rot_expand]
  simp only [MvPolynomial.coeff_add,coeff_sub,coeff_X_mul',Finsupp.mem_support_iff,hp_app,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three]
  norm_num
  have h1021 : hp 0 1 2 1 - Finsupp.single 1 1 + Finsupp.single 0 1 = hp 1 0 2 1 := by
    ext k
    fin_cases k <;> simp [hp_app,Finsupp.add_apply,Finsupp.tsub_apply]
  have h0112 : hp 0 1 2 1 - Finsupp.single 2 1 + Finsupp.single 3 1 = hp 0 1 1 2 := by
    ext k
    fin_cases k <;> simp [hp_app,Finsupp.add_apply,Finsupp.tsub_apply]
  have h0130 : hp 0 1 2 1 - Finsupp.single 3 1 + Finsupp.single 2 1 = hp 0 1 3 0 := by
    ext k
    fin_cases k <;> simp [hp_app,Finsupp.add_apply,Finsupp.tsub_apply]
  simp only [coeff_pderiv,h1021,h0112,h0130]
  norm_num [hp_app,Finsupp.tsub_apply]
  <;> ring

private theorem rot_1021 (P : C1SymplecticPoly) :
    (c1HopfRotationD ℝ P).coeff (hp 1 0 2 1) = (2:ℝ)*(P.coeff (hp 1 0 1 2)) + (-3:ℝ)*(P.coeff (hp 1 0 3 0)) + (1:ℝ)*(P.coeff (hp 0 1 2 1)) := by
  rw [rot_expand]
  simp only [MvPolynomial.coeff_add,coeff_sub,coeff_X_mul',Finsupp.mem_support_iff,hp_app,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three]
  norm_num
  have h1012 : hp 1 0 2 1 - Finsupp.single 2 1 + Finsupp.single 3 1 = hp 1 0 1 2 := by
    ext k
    fin_cases k <;> simp [hp_app,Finsupp.add_apply,Finsupp.tsub_apply]
  have h1030 : hp 1 0 2 1 - Finsupp.single 3 1 + Finsupp.single 2 1 = hp 1 0 3 0 := by
    ext k
    fin_cases k <;> simp [hp_app,Finsupp.add_apply,Finsupp.tsub_apply]
  have h0121 : hp 1 0 2 1 - Finsupp.single 0 1 + Finsupp.single 1 1 = hp 0 1 2 1 := by
    ext k
    fin_cases k <;> simp [hp_app,Finsupp.add_apply,Finsupp.tsub_apply]
  simp only [coeff_pderiv,h1012,h1030,h0121]
  norm_num [hp_app,Finsupp.tsub_apply]
  <;> ring

private theorem rot_0112 (P : C1SymplecticPoly) :
    (c1HopfRotationD ℝ P).coeff (hp 0 1 1 2) = (-1:ℝ)*(P.coeff (hp 1 0 1 2)) + (3:ℝ)*(P.coeff (hp 0 1 0 3)) + (-2:ℝ)*(P.coeff (hp 0 1 2 1)) := by
  rw [rot_expand]
  simp only [MvPolynomial.coeff_add,coeff_sub,coeff_X_mul',Finsupp.mem_support_iff,hp_app,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three]
  norm_num
  have h1012 : hp 0 1 1 2 - Finsupp.single 1 1 + Finsupp.single 0 1 = hp 1 0 1 2 := by
    ext k
    fin_cases k <;> simp [hp_app,Finsupp.add_apply,Finsupp.tsub_apply]
  have h0103 : hp 0 1 1 2 - Finsupp.single 2 1 + Finsupp.single 3 1 = hp 0 1 0 3 := by
    ext k
    fin_cases k <;> simp [hp_app,Finsupp.add_apply,Finsupp.tsub_apply]
  have h0121 : hp 0 1 1 2 - Finsupp.single 3 1 + Finsupp.single 2 1 = hp 0 1 2 1 := by
    ext k
    fin_cases k <;> simp [hp_app,Finsupp.add_apply,Finsupp.tsub_apply]
  simp only [coeff_pderiv,h1012,h0103,h0121]
  norm_num [hp_app,Finsupp.tsub_apply]
  <;> ring

private theorem rot_2002 (P : C1SymplecticPoly) :
    (c1HopfRotationD ℝ P).coeff (hp 2 0 0 2) = (1:ℝ)*(P.coeff (hp 1 1 0 2)) + (-1:ℝ)*(P.coeff (hp 2 0 1 1)) := by
  rw [rot_expand]
  simp only [MvPolynomial.coeff_add,coeff_sub,coeff_X_mul',Finsupp.mem_support_iff,hp_app,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three]
  norm_num
  have h1102 : hp 2 0 0 2 - Finsupp.single 0 1 + Finsupp.single 1 1 = hp 1 1 0 2 := by
    ext k
    fin_cases k <;> simp [hp_app,Finsupp.add_apply,Finsupp.tsub_apply]
  have h2011 : hp 2 0 0 2 - Finsupp.single 3 1 + Finsupp.single 2 1 = hp 2 0 1 1 := by
    ext k
    fin_cases k <;> simp [hp_app,Finsupp.add_apply,Finsupp.tsub_apply]
  simp only [coeff_pderiv,h1102,h2011]
  norm_num [hp_app,Finsupp.tsub_apply]
  <;> ring

private theorem rot_0202 (P : C1SymplecticPoly) :
    (c1HopfRotationD ℝ P).coeff (hp 0 2 0 2) = (-1:ℝ)*(P.coeff (hp 1 1 0 2)) + (-1:ℝ)*(P.coeff (hp 0 2 1 1)) := by
  rw [rot_expand]
  simp only [MvPolynomial.coeff_add,coeff_sub,coeff_X_mul',Finsupp.mem_support_iff,hp_app,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three]
  norm_num
  have h1102 : hp 0 2 0 2 - Finsupp.single 1 1 + Finsupp.single 0 1 = hp 1 1 0 2 := by
    ext k
    fin_cases k <;> simp [hp_app,Finsupp.add_apply,Finsupp.tsub_apply]
  have h0211 : hp 0 2 0 2 - Finsupp.single 3 1 + Finsupp.single 2 1 = hp 0 2 1 1 := by
    ext k
    fin_cases k <;> simp [hp_app,Finsupp.add_apply,Finsupp.tsub_apply]
  simp only [coeff_pderiv,h1102,h0211]
  norm_num [hp_app,Finsupp.tsub_apply]
  <;> ring

private theorem rot_0220 (P : C1SymplecticPoly) :
    (c1HopfRotationD ℝ P).coeff (hp 0 2 2 0) = (-1:ℝ)*(P.coeff (hp 1 1 2 0)) + (1:ℝ)*(P.coeff (hp 0 2 1 1)) := by
  rw [rot_expand]
  simp only [MvPolynomial.coeff_add,coeff_sub,coeff_X_mul',Finsupp.mem_support_iff,hp_app,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three]
  norm_num
  have h1120 : hp 0 2 2 0 - Finsupp.single 1 1 + Finsupp.single 0 1 = hp 1 1 2 0 := by
    ext k
    fin_cases k <;> simp [hp_app,Finsupp.add_apply,Finsupp.tsub_apply]
  have h0211 : hp 0 2 2 0 - Finsupp.single 2 1 + Finsupp.single 3 1 = hp 0 2 1 1 := by
    ext k
    fin_cases k <;> simp [hp_app,Finsupp.add_apply,Finsupp.tsub_apply]
  simp only [coeff_pderiv,h1120,h0211]
  norm_num [hp_app,Finsupp.tsub_apply]
  <;> ring

private theorem rot_2011 (P : C1SymplecticPoly) :
    (c1HopfRotationD ℝ P).coeff (hp 2 0 1 1) = (1:ℝ)*(P.coeff (hp 1 1 1 1)) + (2:ℝ)*(P.coeff (hp 2 0 0 2)) + (-2:ℝ)*(P.coeff (hp 2 0 2 0)) := by
  rw [rot_expand]
  simp only [MvPolynomial.coeff_add,coeff_sub,coeff_X_mul',Finsupp.mem_support_iff,hp_app,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three]
  norm_num
  have h1111 : hp 2 0 1 1 - Finsupp.single 0 1 + Finsupp.single 1 1 = hp 1 1 1 1 := by
    ext k
    fin_cases k <;> simp [hp_app,Finsupp.add_apply,Finsupp.tsub_apply]
  have h2002 : hp 2 0 1 1 - Finsupp.single 2 1 + Finsupp.single 3 1 = hp 2 0 0 2 := by
    ext k
    fin_cases k <;> simp [hp_app,Finsupp.add_apply,Finsupp.tsub_apply]
  have h2020 : hp 2 0 1 1 - Finsupp.single 3 1 + Finsupp.single 2 1 = hp 2 0 2 0 := by
    ext k
    fin_cases k <;> simp [hp_app,Finsupp.add_apply,Finsupp.tsub_apply]
  simp only [coeff_pderiv,h1111,h2002,h2020]
  norm_num [hp_app,Finsupp.tsub_apply]
  <;> ring

private theorem rot_1102 (P : C1SymplecticPoly) :
    (c1HopfRotationD ℝ P).coeff (hp 1 1 0 2) = (-1:ℝ)*(P.coeff (hp 1 1 1 1)) + (-2:ℝ)*(P.coeff (hp 2 0 0 2)) + (2:ℝ)*(P.coeff (hp 0 2 0 2)) := by
  rw [rot_expand]
  simp only [MvPolynomial.coeff_add,coeff_sub,coeff_X_mul',Finsupp.mem_support_iff,hp_app,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three]
  norm_num
  have h1111 : hp 1 1 0 2 - Finsupp.single 3 1 + Finsupp.single 2 1 = hp 1 1 1 1 := by
    ext k
    fin_cases k <;> simp [hp_app,Finsupp.add_apply,Finsupp.tsub_apply]
  have h2002 : hp 1 1 0 2 - Finsupp.single 1 1 + Finsupp.single 0 1 = hp 2 0 0 2 := by
    ext k
    fin_cases k <;> simp [hp_app,Finsupp.add_apply,Finsupp.tsub_apply]
  have h0202 : hp 1 1 0 2 - Finsupp.single 0 1 + Finsupp.single 1 1 = hp 0 2 0 2 := by
    ext k
    fin_cases k <;> simp [hp_app,Finsupp.add_apply,Finsupp.tsub_apply]
  simp only [coeff_pderiv,h1111,h2002,h0202]
  norm_num [hp_app,Finsupp.tsub_apply]
  <;> ring

private theorem rot_0211 (P : C1SymplecticPoly) :
    (c1HopfRotationD ℝ P).coeff (hp 0 2 1 1) = (-1:ℝ)*(P.coeff (hp 1 1 1 1)) + (2:ℝ)*(P.coeff (hp 0 2 0 2)) + (-2:ℝ)*(P.coeff (hp 0 2 2 0)) := by
  rw [rot_expand]
  simp only [MvPolynomial.coeff_add,coeff_sub,coeff_X_mul',Finsupp.mem_support_iff,hp_app,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three]
  norm_num
  have h1111 : hp 0 2 1 1 - Finsupp.single 1 1 + Finsupp.single 0 1 = hp 1 1 1 1 := by
    ext k
    fin_cases k <;> simp [hp_app,Finsupp.add_apply,Finsupp.tsub_apply]
  have h0202 : hp 0 2 1 1 - Finsupp.single 2 1 + Finsupp.single 3 1 = hp 0 2 0 2 := by
    ext k
    fin_cases k <;> simp [hp_app,Finsupp.add_apply,Finsupp.tsub_apply]
  have h0220 : hp 0 2 1 1 - Finsupp.single 3 1 + Finsupp.single 2 1 = hp 0 2 2 0 := by
    ext k
    fin_cases k <;> simp [hp_app,Finsupp.add_apply,Finsupp.tsub_apply]
  simp only [coeff_pderiv,h1111,h0202,h0220]
  norm_num [hp_app,Finsupp.tsub_apply]
  <;> ring

private theorem rot_2200 (P : C1SymplecticPoly) :
    (c1HopfRotationD ℝ P).coeff (hp 2 2 0 0) = (3:ℝ)*(P.coeff (hp 1 3 0 0)) + (-3:ℝ)*(P.coeff (hp 3 1 0 0)) := by
  rw [rot_expand]
  simp only [MvPolynomial.coeff_add,coeff_sub,coeff_X_mul',Finsupp.mem_support_iff,hp_app,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three]
  norm_num
  have h1300 : hp 2 2 0 0 - Finsupp.single 0 1 + Finsupp.single 1 1 = hp 1 3 0 0 := by
    ext k
    fin_cases k <;> simp [hp_app,Finsupp.add_apply,Finsupp.tsub_apply]
  have h3100 : hp 2 2 0 0 - Finsupp.single 1 1 + Finsupp.single 0 1 = hp 3 1 0 0 := by
    ext k
    fin_cases k <;> simp [hp_app,Finsupp.add_apply,Finsupp.tsub_apply]
  simp only [coeff_pderiv,h1300,h3100]
  norm_num [hp_app,Finsupp.tsub_apply]
  <;> ring

private theorem rot_3001 (P : C1SymplecticPoly) :
    (c1HopfRotationD ℝ P).coeff (hp 3 0 0 1) = (1:ℝ)*(P.coeff (hp 2 1 0 1)) + (-1:ℝ)*(P.coeff (hp 3 0 1 0)) := by
  rw [rot_expand]
  simp only [MvPolynomial.coeff_add,coeff_sub,coeff_X_mul',Finsupp.mem_support_iff,hp_app,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three]
  norm_num
  have h2101 : hp 3 0 0 1 - Finsupp.single 0 1 + Finsupp.single 1 1 = hp 2 1 0 1 := by
    ext k
    fin_cases k <;> simp [hp_app,Finsupp.add_apply,Finsupp.tsub_apply]
  have h3010 : hp 3 0 0 1 - Finsupp.single 3 1 + Finsupp.single 2 1 = hp 3 0 1 0 := by
    ext k
    fin_cases k <;> simp [hp_app,Finsupp.add_apply,Finsupp.tsub_apply]
  simp only [coeff_pderiv,h2101,h3010]
  norm_num [hp_app,Finsupp.tsub_apply]
  <;> ring

private theorem rot_2110 (P : C1SymplecticPoly) :
    (c1HopfRotationD ℝ P).coeff (hp 2 1 1 0) = (2:ℝ)*(P.coeff (hp 1 2 1 0)) + (1:ℝ)*(P.coeff (hp 2 1 0 1)) + (-3:ℝ)*(P.coeff (hp 3 0 1 0)) := by
  rw [rot_expand]
  simp only [MvPolynomial.coeff_add,coeff_sub,coeff_X_mul',Finsupp.mem_support_iff,hp_app,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three]
  norm_num
  have h1210 : hp 2 1 1 0 - Finsupp.single 0 1 + Finsupp.single 1 1 = hp 1 2 1 0 := by
    ext k
    fin_cases k <;> simp [hp_app,Finsupp.add_apply,Finsupp.tsub_apply]
  have h2101 : hp 2 1 1 0 - Finsupp.single 2 1 + Finsupp.single 3 1 = hp 2 1 0 1 := by
    ext k
    fin_cases k <;> simp [hp_app,Finsupp.add_apply,Finsupp.tsub_apply]
  have h3010 : hp 2 1 1 0 - Finsupp.single 1 1 + Finsupp.single 0 1 = hp 3 0 1 0 := by
    ext k
    fin_cases k <;> simp [hp_app,Finsupp.add_apply,Finsupp.tsub_apply]
  simp only [coeff_pderiv,h1210,h2101,h3010]
  norm_num [hp_app,Finsupp.tsub_apply]
  <;> ring

private theorem rot_0310 (P : C1SymplecticPoly) :
    (c1HopfRotationD ℝ P).coeff (hp 0 3 1 0) = (-1:ℝ)*(P.coeff (hp 1 2 1 0)) + (1:ℝ)*(P.coeff (hp 0 3 0 1)) := by
  rw [rot_expand]
  simp only [MvPolynomial.coeff_add,coeff_sub,coeff_X_mul',Finsupp.mem_support_iff,hp_app,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three]
  norm_num
  have h1210 : hp 0 3 1 0 - Finsupp.single 1 1 + Finsupp.single 0 1 = hp 1 2 1 0 := by
    ext k
    fin_cases k <;> simp [hp_app,Finsupp.add_apply,Finsupp.tsub_apply]
  have h0301 : hp 0 3 1 0 - Finsupp.single 2 1 + Finsupp.single 3 1 = hp 0 3 0 1 := by
    ext k
    fin_cases k <;> simp [hp_app,Finsupp.add_apply,Finsupp.tsub_apply]
  simp only [coeff_pderiv,h1210,h0301]
  norm_num [hp_app,Finsupp.tsub_apply]
  <;> ring

private theorem rot_3010 (P : C1SymplecticPoly) :
    (c1HopfRotationD ℝ P).coeff (hp 3 0 1 0) = (1:ℝ)*(P.coeff (hp 2 1 1 0)) + (1:ℝ)*(P.coeff (hp 3 0 0 1)) := by
  rw [rot_expand]
  simp only [MvPolynomial.coeff_add,coeff_sub,coeff_X_mul',Finsupp.mem_support_iff,hp_app,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three]
  norm_num
  have h2110 : hp 3 0 1 0 - Finsupp.single 0 1 + Finsupp.single 1 1 = hp 2 1 1 0 := by
    ext k
    fin_cases k <;> simp [hp_app,Finsupp.add_apply,Finsupp.tsub_apply]
  have h3001 : hp 3 0 1 0 - Finsupp.single 2 1 + Finsupp.single 3 1 = hp 3 0 0 1 := by
    ext k
    fin_cases k <;> simp [hp_app,Finsupp.add_apply,Finsupp.tsub_apply]
  simp only [coeff_pderiv,h2110,h3001]
  norm_num [hp_app,Finsupp.tsub_apply]
  <;> ring

private theorem rot_2101 (P : C1SymplecticPoly) :
    (c1HopfRotationD ℝ P).coeff (hp 2 1 0 1) = (2:ℝ)*(P.coeff (hp 1 2 0 1)) + (-1:ℝ)*(P.coeff (hp 2 1 1 0)) + (-3:ℝ)*(P.coeff (hp 3 0 0 1)) := by
  rw [rot_expand]
  simp only [MvPolynomial.coeff_add,coeff_sub,coeff_X_mul',Finsupp.mem_support_iff,hp_app,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three]
  norm_num
  have h1201 : hp 2 1 0 1 - Finsupp.single 0 1 + Finsupp.single 1 1 = hp 1 2 0 1 := by
    ext k
    fin_cases k <;> simp [hp_app,Finsupp.add_apply,Finsupp.tsub_apply]
  have h2110 : hp 2 1 0 1 - Finsupp.single 3 1 + Finsupp.single 2 1 = hp 2 1 1 0 := by
    ext k
    fin_cases k <;> simp [hp_app,Finsupp.add_apply,Finsupp.tsub_apply]
  have h3001 : hp 2 1 0 1 - Finsupp.single 1 1 + Finsupp.single 0 1 = hp 3 0 0 1 := by
    ext k
    fin_cases k <;> simp [hp_app,Finsupp.add_apply,Finsupp.tsub_apply]
  simp only [coeff_pderiv,h1201,h2110,h3001]
  norm_num [hp_app,Finsupp.tsub_apply]
  <;> ring

private theorem rot_0301 (P : C1SymplecticPoly) :
    (c1HopfRotationD ℝ P).coeff (hp 0 3 0 1) = (-1:ℝ)*(P.coeff (hp 1 2 0 1)) + (-1:ℝ)*(P.coeff (hp 0 3 1 0)) := by
  rw [rot_expand]
  simp only [MvPolynomial.coeff_add,coeff_sub,coeff_X_mul',Finsupp.mem_support_iff,hp_app,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three]
  norm_num
  have h1201 : hp 0 3 0 1 - Finsupp.single 1 1 + Finsupp.single 0 1 = hp 1 2 0 1 := by
    ext k
    fin_cases k <;> simp [hp_app,Finsupp.add_apply,Finsupp.tsub_apply]
  have h0310 : hp 0 3 0 1 - Finsupp.single 3 1 + Finsupp.single 2 1 = hp 0 3 1 0 := by
    ext k
    fin_cases k <;> simp [hp_app,Finsupp.add_apply,Finsupp.tsub_apply]
  simp only [coeff_pderiv,h1201,h0310]
  norm_num [hp_app,Finsupp.tsub_apply]
  <;> ring

private theorem rot_3100 (P : C1SymplecticPoly) :
    (c1HopfRotationD ℝ P).coeff (hp 3 1 0 0) = (2:ℝ)*(P.coeff (hp 2 2 0 0)) + (-4:ℝ)*(P.coeff (hp 4 0 0 0)) := by
  rw [rot_expand]
  simp only [MvPolynomial.coeff_add,coeff_sub,coeff_X_mul',Finsupp.mem_support_iff,hp_app,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three]
  norm_num
  have h2200 : hp 3 1 0 0 - Finsupp.single 0 1 + Finsupp.single 1 1 = hp 2 2 0 0 := by
    ext k
    fin_cases k <;> simp [hp_app,Finsupp.add_apply,Finsupp.tsub_apply]
  have h4000 : hp 3 1 0 0 - Finsupp.single 1 1 + Finsupp.single 0 1 = hp 4 0 0 0 := by
    ext k
    fin_cases k <;> simp [hp_app,Finsupp.add_apply,Finsupp.tsub_apply]
  simp only [coeff_pderiv,h2200,h4000]
  norm_num [hp_app,Finsupp.tsub_apply]
  <;> ring

private theorem rot_1300 (P : C1SymplecticPoly) :
    (c1HopfRotationD ℝ P).coeff (hp 1 3 0 0) = (-2:ℝ)*(P.coeff (hp 2 2 0 0)) + (4:ℝ)*(P.coeff (hp 0 4 0 0)) := by
  rw [rot_expand]
  simp only [MvPolynomial.coeff_add,coeff_sub,coeff_X_mul',Finsupp.mem_support_iff,hp_app,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three]
  norm_num
  have h2200 : hp 1 3 0 0 - Finsupp.single 1 1 + Finsupp.single 0 1 = hp 2 2 0 0 := by
    ext k
    fin_cases k <;> simp [hp_app,Finsupp.add_apply,Finsupp.tsub_apply]
  have h0400 : hp 1 3 0 0 - Finsupp.single 0 1 + Finsupp.single 1 1 = hp 0 4 0 0 := by
    ext k
    fin_cases k <;> simp [hp_app,Finsupp.add_apply,Finsupp.tsub_apply]
  simp only [coeff_pderiv,h2200,h0400]
  norm_num [hp_app,Finsupp.tsub_apply]
  <;> ring
private theorem hp_elim (P : C1SymplecticPoly) (hrot : c1HopfRotationD ℝ P = 0)
    (z4000 : (P.coeff (hp 4 0 0 0)) = 0)
    (z3010 : (P.coeff (hp 3 0 1 0)) = 0)
    (z3001 : (P.coeff (hp 3 0 0 1)) = 0)
    (z2020 : (P.coeff (hp 2 0 2 0)) = 0)
    (z2011 : (P.coeff (hp 2 0 1 1)) = 0)
    (z2002 : (P.coeff (hp 2 0 0 2)) = 0)
    (z1030 : (P.coeff (hp 1 0 3 0)) = 0)
    (z1003 : (P.coeff (hp 1 0 0 3)) = 0)
    (z0040 : (P.coeff (hp 0 0 4 0)) = 0) :
    (P.coeff (hp 1 0 0 3)) = 0 ∧
      (P.coeff (hp 1 0 1 2)) = 0 ∧
      (P.coeff (hp 1 0 2 1)) = 0 ∧
      (P.coeff (hp 1 0 3 0)) = 0 ∧
      (P.coeff (hp 1 1 0 2)) = 0 ∧
      (P.coeff (hp 1 1 1 1)) = 0 ∧
      (P.coeff (hp 1 1 2 0)) = 0 ∧
      (P.coeff (hp 1 2 0 1)) = 0 ∧
      (P.coeff (hp 1 2 1 0)) = 0 ∧
      (P.coeff (hp 1 3 0 0)) = 0 ∧
      (P.coeff (hp 2 0 0 2)) = 0 ∧
      (P.coeff (hp 2 0 1 1)) = 0 ∧
      (P.coeff (hp 2 0 2 0)) = 0 ∧
      (P.coeff (hp 2 1 0 1)) = 0 ∧
      (P.coeff (hp 2 1 1 0)) = 0 ∧
      (P.coeff (hp 2 2 0 0)) = 0 ∧
      (P.coeff (hp 3 0 0 1)) = 0 ∧
      (P.coeff (hp 3 0 1 0)) = 0 ∧
      (P.coeff (hp 3 1 0 0)) = 0 ∧
      (P.coeff (hp 4 0 0 0)) = 0 ∧
      (P.coeff (hp 0 0 0 4)) = 0 ∧
      (P.coeff (hp 0 0 1 3)) = 0 ∧
      (P.coeff (hp 0 0 2 2)) = 0 ∧
      (P.coeff (hp 0 0 3 1)) = 0 ∧
      (P.coeff (hp 0 0 4 0)) = 0 ∧
      (P.coeff (hp 0 1 0 3)) = 0 ∧
      (P.coeff (hp 0 1 1 2)) = 0 ∧
      (P.coeff (hp 0 1 2 1)) = 0 ∧
      (P.coeff (hp 0 1 3 0)) = 0 ∧
      (P.coeff (hp 0 2 0 2)) = 0 ∧
      (P.coeff (hp 0 2 1 1)) = 0 ∧
      (P.coeff (hp 0 2 2 0)) = 0 ∧
      (P.coeff (hp 0 3 0 1)) = 0 ∧
      (P.coeff (hp 0 3 1 0)) = 0 ∧
      (P.coeff (hp 0 4 0 0)) = 0 := by
  have z0013 : (P.coeff (hp 0 0 1 3)) = 0 := by
    have h := rot_0004 P
    rw [hrot,MvPolynomial.coeff_zero] at h
    change (0:ℝ) = _ at h
    nlinarith only [h]
  have z0031 : (P.coeff (hp 0 0 3 1)) = 0 := by
    have h := rot_0022 P
    rw [hrot,MvPolynomial.coeff_zero] at h
    change (0:ℝ) = _ at h
    nlinarith only [h,z0013]
  have z0022 : (P.coeff (hp 0 0 2 2)) = 0 := by
    have h := rot_0031 P
    rw [hrot,MvPolynomial.coeff_zero] at h
    change (0:ℝ) = _ at h
    nlinarith only [h,z0040]
  have z0004 : (P.coeff (hp 0 0 0 4)) = 0 := by
    have h := rot_0013 P
    rw [hrot,MvPolynomial.coeff_zero] at h
    change (0:ℝ) = _ at h
    nlinarith only [h,z0022]
  have z0112 : (P.coeff (hp 0 1 1 2)) = 0 := by
    have h := rot_0103 P
    rw [hrot,MvPolynomial.coeff_zero] at h
    change (0:ℝ) = _ at h
    nlinarith only [h,z1003]
  have z0121 : (P.coeff (hp 0 1 2 1)) = 0 := by
    have h := rot_0130 P
    rw [hrot,MvPolynomial.coeff_zero] at h
    change (0:ℝ) = _ at h
    nlinarith only [h,z1030]
  have z1300 : (P.coeff (hp 1 3 0 0)) = 0 := by
    have h := rot_0400 P
    rw [hrot,MvPolynomial.coeff_zero] at h
    change (0:ℝ) = _ at h
    nlinarith only [h]
  have z1021 : (P.coeff (hp 1 0 2 1)) = 0 := by
    have h := rot_1012 P
    rw [hrot,MvPolynomial.coeff_zero] at h
    change (0:ℝ) = _ at h
    nlinarith only [h,z1003,z0112]
  have z0130 : (P.coeff (hp 0 1 3 0)) = 0 := by
    have h := rot_0121 P
    rw [hrot,MvPolynomial.coeff_zero] at h
    change (0:ℝ) = _ at h
    nlinarith only [h,z1021,z0112]
  have z1012 : (P.coeff (hp 1 0 1 2)) = 0 := by
    have h := rot_1021 P
    rw [hrot,MvPolynomial.coeff_zero] at h
    change (0:ℝ) = _ at h
    nlinarith only [h,z1030,z0121]
  have z0103 : (P.coeff (hp 0 1 0 3)) = 0 := by
    have h := rot_0112 P
    rw [hrot,MvPolynomial.coeff_zero] at h
    change (0:ℝ) = _ at h
    nlinarith only [h,z1012,z0121]
  have z1102 : (P.coeff (hp 1 1 0 2)) = 0 := by
    have h := rot_2002 P
    rw [hrot,MvPolynomial.coeff_zero] at h
    change (0:ℝ) = _ at h
    nlinarith only [h,z2011]
  have z0211 : (P.coeff (hp 0 2 1 1)) = 0 := by
    have h := rot_0202 P
    rw [hrot,MvPolynomial.coeff_zero] at h
    change (0:ℝ) = _ at h
    nlinarith only [h,z1102]
  have z1120 : (P.coeff (hp 1 1 2 0)) = 0 := by
    have h := rot_0220 P
    rw [hrot,MvPolynomial.coeff_zero] at h
    change (0:ℝ) = _ at h
    nlinarith only [h,z0211]
  have z1111 : (P.coeff (hp 1 1 1 1)) = 0 := by
    have h := rot_2011 P
    rw [hrot,MvPolynomial.coeff_zero] at h
    change (0:ℝ) = _ at h
    nlinarith only [h,z2002,z2020]
  have z0202 : (P.coeff (hp 0 2 0 2)) = 0 := by
    have h := rot_1102 P
    rw [hrot,MvPolynomial.coeff_zero] at h
    change (0:ℝ) = _ at h
    nlinarith only [h,z1111,z2002]
  have z0220 : (P.coeff (hp 0 2 2 0)) = 0 := by
    have h := rot_0211 P
    rw [hrot,MvPolynomial.coeff_zero] at h
    change (0:ℝ) = _ at h
    nlinarith only [h,z1111,z0202]
  have z3100 : (P.coeff (hp 3 1 0 0)) = 0 := by
    have h := rot_2200 P
    rw [hrot,MvPolynomial.coeff_zero] at h
    change (0:ℝ) = _ at h
    nlinarith only [h,z1300]
  have z2101 : (P.coeff (hp 2 1 0 1)) = 0 := by
    have h := rot_3001 P
    rw [hrot,MvPolynomial.coeff_zero] at h
    change (0:ℝ) = _ at h
    nlinarith only [h,z3010]
  have z1210 : (P.coeff (hp 1 2 1 0)) = 0 := by
    have h := rot_2110 P
    rw [hrot,MvPolynomial.coeff_zero] at h
    change (0:ℝ) = _ at h
    nlinarith only [h,z2101,z3010]
  have z0301 : (P.coeff (hp 0 3 0 1)) = 0 := by
    have h := rot_0310 P
    rw [hrot,MvPolynomial.coeff_zero] at h
    change (0:ℝ) = _ at h
    nlinarith only [h,z1210]
  have z2110 : (P.coeff (hp 2 1 1 0)) = 0 := by
    have h := rot_3010 P
    rw [hrot,MvPolynomial.coeff_zero] at h
    change (0:ℝ) = _ at h
    nlinarith only [h,z3001]
  have z1201 : (P.coeff (hp 1 2 0 1)) = 0 := by
    have h := rot_2101 P
    rw [hrot,MvPolynomial.coeff_zero] at h
    change (0:ℝ) = _ at h
    nlinarith only [h,z2110,z3001]
  have z0310 : (P.coeff (hp 0 3 1 0)) = 0 := by
    have h := rot_0301 P
    rw [hrot,MvPolynomial.coeff_zero] at h
    change (0:ℝ) = _ at h
    nlinarith only [h,z1201]
  have z2200 : (P.coeff (hp 2 2 0 0)) = 0 := by
    have h := rot_3100 P
    rw [hrot,MvPolynomial.coeff_zero] at h
    change (0:ℝ) = _ at h
    nlinarith only [h,z4000]
  have z0400 : (P.coeff (hp 0 4 0 0)) = 0 := by
    have h := rot_1300 P
    rw [hrot,MvPolynomial.coeff_zero] at h
    change (0:ℝ) = _ at h
    nlinarith only [h,z2200]
  exact ⟨z1003,z1012,z1021,z1030,z1102,z1111,z1120,z1201,z1210,z1300,z2002,z2011,z2020,z2101,z2110,z2200,z3001,z3010,z3100,z4000,z0004,z0013,z0022,z0031,z0040,z0103,z0112,z0121,z0130,z0202,z0211,z0220,z0301,z0310,z0400⟩

private def hpWords : List (ℕ × ℕ × ℕ × ℕ) :=
  [(1,0,0,3),(1,0,1,2),(1,0,2,1),(1,0,3,0),(1,1,0,2),(1,1,1,1),(1,1,2,0),(1,2,0,1),(1,2,1,0),(1,3,0,0),(2,0,0,2),(2,0,1,1),(2,0,2,0),(2,1,0,1),(2,1,1,0),(2,2,0,0),(3,0,0,1),(3,0,1,0),(3,1,0,0),(4,0,0,0),(0,0,0,4),(0,0,1,3),(0,0,2,2),(0,0,3,1),(0,0,4,0),(0,1,0,3),(0,1,1,2),(0,1,2,1),(0,1,3,0),(0,2,0,2),(0,2,1,1),(0,2,2,0),(0,3,0,1),(0,3,1,0),(0,4,0,0)]

private theorem hp_words_mem (a b c d : ℕ) (h : a+b+c+d=4) : (a,b,c,d) ∈ hpWords := by
  have ha : a ≤ 4 := by omega
  have hb : b ≤ 4 := by omega
  have hc : c ≤ 4 := by omega
  have hd : d ≤ 4 := by omega
  interval_cases a <;> interval_cases b <;> interval_cases c <;> try omega
  all_goals interval_cases d <;> norm_num at h <;> norm_num [hpWords]

private theorem hp_eq_coeffs (P : C1SymplecticPoly) (hP : P.IsHomogeneous 4)
    (hrot : c1HopfRotationD ℝ P = 0)
    (z4000 : P.coeff (hp 4 0 0 0) = 0)
    (z3010 : P.coeff (hp 3 0 1 0) = 0)
    (z3001 : P.coeff (hp 3 0 0 1) = 0)
    (z2020 : P.coeff (hp 2 0 2 0) = 0)
    (z2011 : P.coeff (hp 2 0 1 1) = 0)
    (z2002 : P.coeff (hp 2 0 0 2) = 0)
    (z1030 : P.coeff (hp 1 0 3 0) = 0)
    (z1003 : P.coeff (hp 1 0 0 3) = 0)
    (z0040 : P.coeff (hp 0 0 4 0) = 0) :
    P = 0 := by
  obtain ⟨w1003,w1012,w1021,w1030,w1102,w1111,w1120,w1201,w1210,w1300,w2002,w2011,w2020,w2101,w2110,w2200,w3001,w3010,w3100,w4000,w0004,w0013,w0022,w0031,w0040,w0103,w0112,w0121,w0130,w0202,w0211,w0220,w0301,w0310,w0400⟩ :=
    hp_elim P hrot z4000 z3010 z3001 z2020 z2011 z2002 z1030 z1003 z0040
  have h (w : ℕ × ℕ × ℕ × ℕ) (hw : w ∈ hpWords) :
      P.coeff (hp w.1 w.2.1 w.2.2.1 w.2.2.2) = 0 := by
    simp only [hpWords,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact w1003
    · exact w1012
    · exact w1021
    · exact w1030
    · exact w1102
    · exact w1111
    · exact w1120
    · exact w1201
    · exact w1210
    · exact w1300
    · exact w2002
    · exact w2011
    · exact w2020
    · exact w2101
    · exact w2110
    · exact w2200
    · exact w3001
    · exact w3010
    · exact w3100
    · exact w4000
    · exact w0004
    · exact w0013
    · exact w0022
    · exact w0031
    · exact w0040
    · exact w0103
    · exact w0112
    · exact w0121
    · exact w0130
    · exact w0202
    · exact w0211
    · exact w0220
    · exact w0301
    · exact w0310
    · exact w0400
  ext e
  rw [MvPolynomial.coeff_zero]
  by_cases he : e ∈ P.support
  · have hd := hP.degree_eq_sum_deg_support he
    change 4 = Finsupp.sum e (fun _ n => n) at hd
    rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_four] at hd
    have he' : e = hp (e 0) (e 1) (e 2) (e 3) := by
      ext i
      fin_cases i <;> simp [hp_app]
    conv_lhs => rw [he']
    exact h (e 0,e 1,e 2,e 3) (hp_words_mem _ _ _ _ hd.symm)
  · exact notMem_support_iff.mp he

/-- The nine displayed products of quadratic rotation invariants. -/
def c1HopfQuarticInvariantBasis (A D B E G C₀ F I H : ℝ) : C1SymplecticPoly :=
    C A*c1HopfRadialX^2 + C D*c1HopfRadialX*c1HopfDotXY + C B*c1HopfRadialX*c1HopfAngularJ +
    C E*c1HopfDotXY^2 + C G*c1HopfDotXY*c1HopfAngularJ + C C₀*c1HopfAngularJ^2 +
    C F*c1HopfDotXY*c1HopfRadialY + C I*c1HopfAngularJ*c1HopfRadialY + C H*c1HopfRadialY^2

private theorem hp_monomial (a b c d : ℕ) (v : ℝ) :
    monomial (hp a b c d) v = C v*(X 0^a*X 1^b*X 2^c*X 3^d) := by
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_four]
  simp [hp_app,mul_assoc]

private theorem hp_eq_hp (a b c d a' b' c' d' : ℕ) :
    hp a b c d = hp a' b' c' d' ↔ a=a' ∧ b=b' ∧ c=c' ∧ d=d' := by
  constructor
  · intro h
    have h₀ := congrArg (fun f : Fin 4 →₀ ℕ => f 0) h
    have h₁ := congrArg (fun f : Fin 4 →₀ ℕ => f 1) h
    have h₂ := congrArg (fun f : Fin 4 →₀ ℕ => f 2) h
    have h₃ := congrArg (fun f : Fin 4 →₀ ℕ => f 3) h
    exact ⟨h₀,h₁,h₂,h₃⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    rfl

private theorem hp_basis_expand (A D B E G C₀ F I H : ℝ) :
    c1HopfQuarticInvariantBasis A D B E G C₀ F I H =
      monomial (hp 1 0 0 3) (I) +
      monomial (hp 1 0 1 2) (F) +
      monomial (hp 1 0 2 1) (I) +
      monomial (hp 1 0 3 0) (F) +
      monomial (hp 1 1 0 2) (G) +
      monomial (hp 1 1 1 1) ((2:ℝ)*E + (-2:ℝ)*C₀) +
      monomial (hp 1 1 2 0) ((-G)) +
      monomial (hp 1 2 0 1) (B) +
      monomial (hp 1 2 1 0) (D) +
      monomial (hp 2 0 0 2) (C₀) +
      monomial (hp 2 0 1 1) (G) +
      monomial (hp 2 0 2 0) (E) +
      monomial (hp 2 1 0 1) (D) +
      monomial (hp 2 1 1 0) ((-B)) +
      monomial (hp 2 2 0 0) ((2:ℝ)*A) +
      monomial (hp 3 0 0 1) (B) +
      monomial (hp 3 0 1 0) (D) +
      monomial (hp 4 0 0 0) (A) +
      monomial (hp 0 0 0 4) (H) +
      monomial (hp 0 0 2 2) ((2:ℝ)*H) +
      monomial (hp 0 0 4 0) (H) +
      monomial (hp 0 1 0 3) (F) +
      monomial (hp 0 1 1 2) ((-I)) +
      monomial (hp 0 1 2 1) (F) +
      monomial (hp 0 1 3 0) ((-I)) +
      monomial (hp 0 2 0 2) (E) +
      monomial (hp 0 2 1 1) ((-G)) +
      monomial (hp 0 2 2 0) (C₀) +
      monomial (hp 0 3 0 1) (D) +
      monomial (hp 0 3 1 0) ((-B)) +
      monomial (hp 0 4 0 0) (A) := by
  simp only [c1HopfQuarticInvariantBasis,c1HopfRadialX,c1HopfRadialY,c1HopfDotXY,c1HopfAngularJ,
    hp_monomial,map_add,map_neg,map_mul,map_ofNat, map_zero, map_one]
  ring

private theorem hp_basis_coeff (A D B E G C₀ F I H : ℝ) :
    (c1HopfQuarticInvariantBasis A D B E G C₀ F I H).coeff (hp 4 0 0 0) = A ∧
    (c1HopfQuarticInvariantBasis A D B E G C₀ F I H).coeff (hp 3 0 1 0) = D ∧
    (c1HopfQuarticInvariantBasis A D B E G C₀ F I H).coeff (hp 3 0 0 1) = B ∧
    (c1HopfQuarticInvariantBasis A D B E G C₀ F I H).coeff (hp 2 0 2 0) = E ∧
    (c1HopfQuarticInvariantBasis A D B E G C₀ F I H).coeff (hp 2 0 1 1) = G ∧
    (c1HopfQuarticInvariantBasis A D B E G C₀ F I H).coeff (hp 2 0 0 2) = C₀ ∧
    (c1HopfQuarticInvariantBasis A D B E G C₀ F I H).coeff (hp 1 0 3 0) = F ∧
    (c1HopfQuarticInvariantBasis A D B E G C₀ F I H).coeff (hp 1 0 0 3) = I ∧
    (c1HopfQuarticInvariantBasis A D B E G C₀ F I H).coeff (hp 0 0 4 0) = H := by
  rw [hp_basis_expand]
  norm_num [MvPolynomial.coeff_add,coeff_monomial,hp_eq_hp]

private theorem hp_basis_homogeneous (A D B E G C₀ F I H : ℝ) :
    (c1HopfQuarticInvariantBasis A D B E G C₀ F I H).IsHomogeneous 4 := by
  have hx (i : Fin 4) : (X (R := ℝ) i).IsHomogeneous 1 := isHomogeneous_X ℝ i
  have hr : c1HopfRadialX.IsHomogeneous 2 := ((hx 0).pow 2).add ((hx 1).pow 2)
  have hp' : c1HopfRadialY.IsHomogeneous 2 := ((hx 2).pow 2).add ((hx 3).pow 2)
  have hs : c1HopfDotXY.IsHomogeneous 2 := ((hx 0).mul (hx 2)).add ((hx 1).mul (hx 3))
  have hj : c1HopfAngularJ.IsHomogeneous 2 := ((hx 0).mul (hx 3)).sub ((hx 1).mul (hx 2))
  have hprod (c : ℝ) {P Q : C1SymplecticPoly}
      (hP : P.IsHomogeneous 2) (hQ : Q.IsHomogeneous 2) :
      (C c*P*Q).IsHomogeneous 4 :=
    ((isHomogeneous_C (σ := Fin 4) c).mul hP).mul hQ
  unfold c1HopfQuarticInvariantBasis
  simp only [pow_two,←mul_assoc]
  exact ((((((((hprod A hr hr).add (hprod D hr hs)).add (hprod B hr hj)).add
    (hprod E hs hs)).add (hprod G hs hj)).add (hprod C₀ hj hj)).add
    (hprod F hs hp')).add (hprod I hj hp')).add (hprod H hp' hp')

private theorem hp_basis_invariant (A D B E G C₀ F I H : ℝ) :
    c1HopfRotationD ℝ (c1HopfQuarticInvariantBasis A D B E G C₀ F I H) = 0 := by
  obtain ⟨hr,hp',hs,hj⟩ := c1_hopf_quadratic_invariants_rotation
  simp [c1HopfQuarticInvariantBasis,pow_two,Derivation.leibniz,derivation_C,
    smul_eq_mul,hr,hp',hs,hj]

/-- Every invariant real homogeneous quartic has a coefficient
vector in the nine quadratic products of rotation invariants. -/
theorem c1_hopf_real_quartic_invariant_span {P : C1SymplecticPoly}
    (hP : P.IsHomogeneous 4) (hrot : c1HopfRotationD ℝ P = 0) :
    ∃ A D B E G C₀ F I H : ℝ, P = c1HopfQuarticInvariantBasis A D B E G C₀ F I H := by
  let A := P.coeff (hp 4 0 0 0)
  let D := P.coeff (hp 3 0 1 0)
  let B := P.coeff (hp 3 0 0 1)
  let E := P.coeff (hp 2 0 2 0)
  let G := P.coeff (hp 2 0 1 1)
  let C₀ := P.coeff (hp 2 0 0 2)
  let F := P.coeff (hp 1 0 3 0)
  let I := P.coeff (hp 1 0 0 3)
  let H := P.coeff (hp 0 0 4 0)
  let B₀ := c1HopfQuarticInvariantBasis A D B E G C₀ F I H
  have hb : B₀.IsHomogeneous 4 := hp_basis_homogeneous _ _ _ _ _ _ _ _ _
  have hdrot : c1HopfRotationD ℝ (P-B₀) = 0 := by
    rw [map_sub,hrot,show c1HopfRotationD ℝ B₀ = 0 from hp_basis_invariant _ _ _ _ _ _ _ _ _,sub_zero]
  have hcoeff := hp_basis_coeff A D B E G C₀ F I H
  obtain ⟨h4000,h3010,h3001,h2020,h2011,h2002,h1030,h1003,h0040⟩ := hcoeff
  have hz := hp_eq_coeffs (P-B₀) (hP.sub hb) hdrot
    (by rw [coeff_sub,show B₀.coeff (hp 4 0 0 0) = A from h4000]; exact sub_self _)
    (by rw [coeff_sub,show B₀.coeff (hp 3 0 1 0) = D from h3010]; exact sub_self _)
    (by rw [coeff_sub,show B₀.coeff (hp 3 0 0 1) = B from h3001]; exact sub_self _)
    (by rw [coeff_sub,show B₀.coeff (hp 2 0 2 0) = E from h2020]; exact sub_self _)
    (by rw [coeff_sub,show B₀.coeff (hp 2 0 1 1) = G from h2011]; exact sub_self _)
    (by rw [coeff_sub,show B₀.coeff (hp 2 0 0 2) = C₀ from h2002]; exact sub_self _)
    (by rw [coeff_sub,show B₀.coeff (hp 1 0 3 0) = F from h1030]; exact sub_self _)
    (by rw [coeff_sub,show B₀.coeff (hp 1 0 0 3) = I from h1003]; exact sub_self _)
    (by rw [coeff_sub,show B₀.coeff (hp 0 0 4 0) = H from h0040]; exact sub_self _)
  exact ⟨A,D,B,E,G,C₀,F,I,H,sub_eq_zero.mp hz⟩


/-- Every real resonant quartic admits the exact three-term reduced
normal form, with the radial coefficient unchanged. -/
theorem c1_hopf_resonant_standard_quartic {P : C1SymplecticPoly}
    (hP : P.IsHomogeneous 4) (hrot : c1HopfRotationD ℝ P = 0) :
    ∃ a b c : ℝ, ∃ S : C1SymplecticPoly, S.IsHomogeneous 4 ∧
      c1HopfRotationD ℝ S = 0 ∧
      a = eval (![1,0,0,0] : Fin 4 → ℝ) P ∧
      c1HopfKineticD ℝ S =
        P - (C a*c1HopfRadialX^2 + C b*c1HopfRadialX*c1HopfAngularJ + C c*c1HopfAngularJ^2) := by
  obtain ⟨A,D,B,E,G,C₀,F,I,H,h⟩ := c1_hopf_real_quartic_invariant_span hP hrot
  let r := c1HopfRadialX
  let p := c1HopfRadialY
  let s := c1HopfDotXY
  let j := c1HopfAngularJ
  let S := C (D/4)*r^2 + C (E/3)*(r*s) + C (F/2)*(r*p) +
    C (G/2)*(r*j) + C H*(s*p) + C I*(s*j)
  have hS : S = c1HopfQuarticInvariantBasis (D/4) (E/3) (G/2) (F/2) I (F/2) H 0 0 := by
    change C (D/4)*r^2 + C (E/3)*(r*s) + C (F/2)*(r*p) +
      C (G/2)*(r*j) + C H*(s*p) + C I*(s*j) = _
    rw [show r*p = s^2+j^2 from c1_hopf_invariant_relation]
    change _ = C (D/4)*r^2 + C (E/3)*r*s + C (G/2)*r*j +
      C (F/2)*s^2 + C I*s*j + C (F/2)*j^2 + C H*s*p + C 0*j*p + C 0*p^2
    simp only [map_zero]
    ring
  obtain ⟨hrotS,hkinS⟩ := c1_hopf_invariant_kinetic_remove A B C₀ D E F G H I
  refine ⟨A,B,C₀-E/3,S,?_,hrotS,?_,?_⟩
  · rw [hS]
    exact hp_basis_homogeneous _ _ _ _ _ _ _ _ _
  · rw [h]
    simp [c1HopfQuarticInvariantBasis,c1HopfRadialX,c1HopfRadialY,c1HopfDotXY,c1HopfAngularJ]
  · rw [h]
    exact hkinS.trans (by unfold c1HopfQuarticInvariantBasis; ring)

end
end KiteDynamics
