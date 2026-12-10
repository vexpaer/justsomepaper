/-
  PTRTStability/D2Q9Basis.lean
  Exact D2Q9 discrete velocities, lattice weights, orthogonal Hermite moment matrix M,
  exact inverse M⁻¹, and weighted orthogonality M W Mᵀ = D.
-/


import PTRTStability.Algebra


namespace PTRTStability


def qmatMul (n : Nat) (A B : Fin n → Fin n → QRat) : Fin n → Fin n → QRat :=
  fun i j => finSum n (fun k => A i k * B k j)


def qtranspose {n : Nat} (A : Fin n → Fin n → QRat) : Fin n → Fin n → QRat :=
  fun i j => A j i


def qdiag {n : Nat} (d : Fin n → QRat) : Fin n → Fin n → QRat :=
  fun i j => if i == j then d i else 0


def w9 (i : Fin 9) : QRat :=
  match i.val with
  | 0 => QRat.mk' (4) 9
  | 1 => QRat.mk' (1) 9
  | 2 => QRat.mk' (1) 9
  | 3 => QRat.mk' (1) 9
  | 4 => QRat.mk' (1) 9
  | 5 => QRat.mk' (1) 36
  | 6 => QRat.mk' (1) 36
  | 7 => QRat.mk' (1) 36
  | _ => QRat.mk' (1) 36


def D9 (i : Fin 9) : QRat :=
  match i.val with
  | 0 => QRat.ofInt (1)
  | 1 => QRat.mk' (1) 3
  | 2 => QRat.mk' (1) 3
  | 3 => QRat.mk' (2) 9
  | 4 => QRat.mk' (2) 9
  | 5 => QRat.mk' (1) 9
  | 6 => QRat.mk' (2) 27
  | 7 => QRat.mk' (2) 27
  | _ => QRat.mk' (4) 81


def M_mat (i j : Fin 9) : QRat :=
  match i.val, j.val with
  | 0, 0 => QRat.ofInt (1)
  | 0, 1 => QRat.ofInt (1)
  | 0, 2 => QRat.ofInt (1)
  | 0, 3 => QRat.ofInt (1)
  | 0, 4 => QRat.ofInt (1)
  | 0, 5 => QRat.ofInt (1)
  | 0, 6 => QRat.ofInt (1)
  | 0, 7 => QRat.ofInt (1)
  | 0, 8 => QRat.ofInt (1)
  | 1, 0 => QRat.ofInt (0)
  | 1, 1 => QRat.ofInt (1)
  | 1, 2 => QRat.ofInt (0)
  | 1, 3 => QRat.ofInt (-1)
  | 1, 4 => QRat.ofInt (0)
  | 1, 5 => QRat.ofInt (1)
  | 1, 6 => QRat.ofInt (-1)
  | 1, 7 => QRat.ofInt (-1)
  | 1, 8 => QRat.ofInt (1)
  | 2, 0 => QRat.ofInt (0)
  | 2, 1 => QRat.ofInt (0)
  | 2, 2 => QRat.ofInt (1)
  | 2, 3 => QRat.ofInt (0)
  | 2, 4 => QRat.ofInt (-1)
  | 2, 5 => QRat.ofInt (1)
  | 2, 6 => QRat.ofInt (1)
  | 2, 7 => QRat.ofInt (-1)
  | 2, 8 => QRat.ofInt (-1)
  | 3, 0 => QRat.mk' (-1) 3
  | 3, 1 => QRat.mk' (2) 3
  | 3, 2 => QRat.mk' (-1) 3
  | 3, 3 => QRat.mk' (2) 3
  | 3, 4 => QRat.mk' (-1) 3
  | 3, 5 => QRat.mk' (2) 3
  | 3, 6 => QRat.mk' (2) 3
  | 3, 7 => QRat.mk' (2) 3
  | 3, 8 => QRat.mk' (2) 3
  | 4, 0 => QRat.mk' (-1) 3
  | 4, 1 => QRat.mk' (-1) 3
  | 4, 2 => QRat.mk' (2) 3
  | 4, 3 => QRat.mk' (-1) 3
  | 4, 4 => QRat.mk' (2) 3
  | 4, 5 => QRat.mk' (2) 3
  | 4, 6 => QRat.mk' (2) 3
  | 4, 7 => QRat.mk' (2) 3
  | 4, 8 => QRat.mk' (2) 3
  | 5, 0 => QRat.ofInt (0)
  | 5, 1 => QRat.ofInt (0)
  | 5, 2 => QRat.ofInt (0)
  | 5, 3 => QRat.ofInt (0)
  | 5, 4 => QRat.ofInt (0)
  | 5, 5 => QRat.ofInt (1)
  | 5, 6 => QRat.ofInt (-1)
  | 5, 7 => QRat.ofInt (1)
  | 5, 8 => QRat.ofInt (-1)
  | 6, 0 => QRat.ofInt (0)
  | 6, 1 => QRat.mk' (-1) 3
  | 6, 2 => QRat.ofInt (0)
  | 6, 3 => QRat.mk' (1) 3
  | 6, 4 => QRat.ofInt (0)
  | 6, 5 => QRat.mk' (2) 3
  | 6, 6 => QRat.mk' (-2) 3
  | 6, 7 => QRat.mk' (-2) 3
  | 6, 8 => QRat.mk' (2) 3
  | 7, 0 => QRat.ofInt (0)
  | 7, 1 => QRat.ofInt (0)
  | 7, 2 => QRat.mk' (-1) 3
  | 7, 3 => QRat.ofInt (0)
  | 7, 4 => QRat.mk' (1) 3
  | 7, 5 => QRat.mk' (2) 3
  | 7, 6 => QRat.mk' (2) 3
  | 7, 7 => QRat.mk' (-2) 3
  | 7, 8 => QRat.mk' (-2) 3
  | 8, 0 => QRat.mk' (1) 9
  | 8, 1 => QRat.mk' (-2) 9
  | 8, 2 => QRat.mk' (-2) 9
  | 8, 3 => QRat.mk' (-2) 9
  | 8, 4 => QRat.mk' (-2) 9
  | 8, 5 => QRat.mk' (4) 9
  | 8, 6 => QRat.mk' (4) 9
  | 8, 7 => QRat.mk' (4) 9
  | _, _ => QRat.mk' (4) 9


def Minv_mat (i j : Fin 9) : QRat :=
  match i.val, j.val with
  | 0, 0 => QRat.mk' (4) 9
  | 0, 1 => QRat.ofInt (0)
  | 0, 2 => QRat.ofInt (0)
  | 0, 3 => QRat.mk' (-2) 3
  | 0, 4 => QRat.mk' (-2) 3
  | 0, 5 => QRat.ofInt (0)
  | 0, 6 => QRat.ofInt (0)
  | 0, 7 => QRat.ofInt (0)
  | 0, 8 => QRat.ofInt (1)
  | 1, 0 => QRat.mk' (1) 9
  | 1, 1 => QRat.mk' (1) 3
  | 1, 2 => QRat.ofInt (0)
  | 1, 3 => QRat.mk' (1) 3
  | 1, 4 => QRat.mk' (-1) 6
  | 1, 5 => QRat.ofInt (0)
  | 1, 6 => QRat.mk' (-1) 2
  | 1, 7 => QRat.ofInt (0)
  | 1, 8 => QRat.mk' (-1) 2
  | 2, 0 => QRat.mk' (1) 9
  | 2, 1 => QRat.ofInt (0)
  | 2, 2 => QRat.mk' (1) 3
  | 2, 3 => QRat.mk' (-1) 6
  | 2, 4 => QRat.mk' (1) 3
  | 2, 5 => QRat.ofInt (0)
  | 2, 6 => QRat.ofInt (0)
  | 2, 7 => QRat.mk' (-1) 2
  | 2, 8 => QRat.mk' (-1) 2
  | 3, 0 => QRat.mk' (1) 9
  | 3, 1 => QRat.mk' (-1) 3
  | 3, 2 => QRat.ofInt (0)
  | 3, 3 => QRat.mk' (1) 3
  | 3, 4 => QRat.mk' (-1) 6
  | 3, 5 => QRat.ofInt (0)
  | 3, 6 => QRat.mk' (1) 2
  | 3, 7 => QRat.ofInt (0)
  | 3, 8 => QRat.mk' (-1) 2
  | 4, 0 => QRat.mk' (1) 9
  | 4, 1 => QRat.ofInt (0)
  | 4, 2 => QRat.mk' (-1) 3
  | 4, 3 => QRat.mk' (-1) 6
  | 4, 4 => QRat.mk' (1) 3
  | 4, 5 => QRat.ofInt (0)
  | 4, 6 => QRat.ofInt (0)
  | 4, 7 => QRat.mk' (1) 2
  | 4, 8 => QRat.mk' (-1) 2
  | 5, 0 => QRat.mk' (1) 36
  | 5, 1 => QRat.mk' (1) 12
  | 5, 2 => QRat.mk' (1) 12
  | 5, 3 => QRat.mk' (1) 12
  | 5, 4 => QRat.mk' (1) 12
  | 5, 5 => QRat.mk' (1) 4
  | 5, 6 => QRat.mk' (1) 4
  | 5, 7 => QRat.mk' (1) 4
  | 5, 8 => QRat.mk' (1) 4
  | 6, 0 => QRat.mk' (1) 36
  | 6, 1 => QRat.mk' (-1) 12
  | 6, 2 => QRat.mk' (1) 12
  | 6, 3 => QRat.mk' (1) 12
  | 6, 4 => QRat.mk' (1) 12
  | 6, 5 => QRat.mk' (-1) 4
  | 6, 6 => QRat.mk' (-1) 4
  | 6, 7 => QRat.mk' (1) 4
  | 6, 8 => QRat.mk' (1) 4
  | 7, 0 => QRat.mk' (1) 36
  | 7, 1 => QRat.mk' (-1) 12
  | 7, 2 => QRat.mk' (-1) 12
  | 7, 3 => QRat.mk' (1) 12
  | 7, 4 => QRat.mk' (1) 12
  | 7, 5 => QRat.mk' (1) 4
  | 7, 6 => QRat.mk' (-1) 4
  | 7, 7 => QRat.mk' (-1) 4
  | 7, 8 => QRat.mk' (1) 4
  | 8, 0 => QRat.mk' (1) 36
  | 8, 1 => QRat.mk' (1) 12
  | 8, 2 => QRat.mk' (-1) 12
  | 8, 3 => QRat.mk' (1) 12
  | 8, 4 => QRat.mk' (1) 12
  | 8, 5 => QRat.mk' (-1) 4
  | 8, 6 => QRat.mk' (1) 4
  | 8, 7 => QRat.mk' (-1) 4
  | _, _ => QRat.mk' (1) 4


theorem M_mul_Minv : ∀ i j : Fin 9,
    qmatMul 9 M_mat Minv_mat i j = (if i == j then 1 else 0) := by
  decide


theorem Minv_mul_M : ∀ i j : Fin 9,
    qmatMul 9 Minv_mat M_mat i j = (if i == j then 1 else 0) := by
  decide


theorem M_weighted_orthogonal : ∀ i j : Fin 9,
    finSum 9 (fun k => M_mat i k * w9 k * M_mat j k) =
      (if i == j then D9 i else 0) := by
  decide


theorem D9_pos : ∀ i : Fin 9, (0 : QRat) < D9 i := by
  decide


theorem w9_pos : ∀ i : Fin 9, (0 : QRat) < w9 i := by
  decide


end PTRTStability