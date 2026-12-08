import QutritWH.RatBasic

/-!
# Exact SU(3) Adjoint Casimir, Symmetric-Square Spectrum & Zero-Sum Bound (`paper.tex`, Lemma 3)

Formalizes the exact SU(3) representation-theoretic calculations of Lemma 3 (`cubic`) and
`verify.py` in the orthogonal Gell-Mann basis `B₀, …, B₇` with exact norms
`g = [2, 2, 2, 2, 2, 2, 2, 6]` — zero floating point, zero `native_decide`, zero `sorry`:

1. `casimir_adjoint_eq_neg6`: `∑_k (1/g_k) A_k² = -6 I₈` (adjoint Casimir = 6).
2. `quartic_3D_plus_F`, `F_row_sum_three_halves`, `d_norm_sq_eq`, `f_norm_sq_eq`:
   `3 D_{ij} + F_{ij} = 1/2`, `∑_j F_{ij} = 3/2`, `‖d‖² = 20/3`, `‖f‖² = 12`.
3. `K8_self_adjoint`, `K8_scalar_eigen`, `K8_minimal_poly`, `K8_multiplicity_8`:
   On the 36-dimensional symmetric square `Sym²(su(3))` with positive diagonal metric `D`,
   the operator `K₃₆ = K8 / 8` satisfies:
   - `D K₃₆ = K₃₆ᵀ D`
   - `K₃₆ P = (3/2) P`
   - `(K₃₆ - (3/4) I₃₆)(K₃₆ + (1/2) I₃₆) = (3/2) P`
   - `Tr((4/5)(K₃₆ + (1/2) I₃₆ - 2 P)) = 8` (multiplicities `1 + 8 + 27 = 36`).
4. `zero_sum_quadratic_F_bound`:
   Lifting the exact minimal polynomial to ANY `OrderedField K`, we prove algebraically
   (with NO spectral theorem needed!) that for EVERY `w : Fin 8 → K` with `∑ w_i = 0`:
   `wᵀ F w ≤ (3 / 4) ‖w‖²`.
-/

namespace QutritWH

open OrderedField

/-! ### Exact Orthogonal Gell-Mann Basis Data (`verify.py`) -/

/-- Exact basis norms `g_i = Tr(B_i²)`. -/
def gVec : Array Int := #[2, 2, 2, 2, 2, 2, 2, 6]

/-- Exact integer commutator matrices `A_k` (in the `B_i` basis, denominators = 1). -/
def A_mats : Array (Array (Array Int)) := #[
  #[
    #[0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 2, 0],
    #[0, 0, 0, 0, 0, 1, 0, 0],
    #[0, 0, 0, 0, -1, 0, 0, 0],
    #[0, 0, 0, 1, 0, 0, 0, 0],
    #[0, 0, -1, 0, 0, 0, 0, 0],
    #[0, -2, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0]
  ],
  #[
    #[0, 0, 0, 0, 0, 0, -2, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 1, 0, 0, 0],
    #[0, 0, 0, 0, 0, 1, 0, 0],
    #[0, 0, -1, 0, 0, 0, 0, 0],
    #[0, 0, 0, -1, 0, 0, 0, 0],
    #[2, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0]
  ],
  #[
    #[0, 0, 0, 0, 0, -1, 0, 0],
    #[0, 0, 0, 0, -1, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 1, 3],
    #[0, 1, 0, 0, 0, 0, 0, 0],
    #[1, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, -1, 0, 0, 0, 0],
    #[0, 0, 0, -1, 0, 0, 0, 0]
  ],
  #[
    #[0, 0, 0, 0, 1, 0, 0, 0],
    #[0, 0, 0, 0, 0, -1, 0, 0],
    #[0, 0, 0, 0, 0, 0, -1, -3],
    #[0, 0, 0, 0, 0, 0, 0, 0],
    #[-1, 0, 0, 0, 0, 0, 0, 0],
    #[0, 1, 0, 0, 0, 0, 0, 0],
    #[0, 0, 1, 0, 0, 0, 0, 0],
    #[0, 0, 1, 0, 0, 0, 0, 0]
  ],
  #[
    #[0, 0, 0, -1, 0, 0, 0, 0],
    #[0, 0, 1, 0, 0, 0, 0, 0],
    #[0, -1, 0, 0, 0, 0, 0, 0],
    #[1, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, -1, 3],
    #[0, 0, 0, 0, 0, 1, 0, 0],
    #[0, 0, 0, 0, 0, -1, 0, 0]
  ],
  #[
    #[0, 0, 1, 0, 0, 0, 0, 0],
    #[0, 0, 0, 1, 0, 0, 0, 0],
    #[-1, 0, 0, 0, 0, 0, 0, 0],
    #[0, -1, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 1, -3],
    #[0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, -1, 0, 0, 0],
    #[0, 0, 0, 0, 1, 0, 0, 0]
  ],
  #[
    #[0, 2, 0, 0, 0, 0, 0, 0],
    #[-2, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 1, 0, 0, 0, 0],
    #[0, 0, -1, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, -1, 0, 0],
    #[0, 0, 0, 0, 1, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0]
  ],
  #[
    #[0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 3, 0, 0, 0, 0],
    #[0, 0, -3, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 3, 0, 0],
    #[0, 0, 0, 0, -3, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0]
  ]
]

/-- Exact integer-scaled `24 * D_{ij}` and `24 * F_{ij}` matrices. -/
def D24_mat : Array (Array Int) := #[
  #[4, 0, 3, 3, 3, 3, 0, 4],
  #[0, 4, 3, 3, 3, 3, 0, 4],
  #[3, 3, 4, 0, 3, 3, 3, 1],
  #[3, 3, 0, 4, 3, 3, 3, 1],
  #[3, 3, 3, 3, 4, 0, 3, 1],
  #[3, 3, 3, 3, 0, 4, 3, 1],
  #[0, 0, 3, 3, 3, 3, 4, 4],
  #[4, 4, 1, 1, 1, 1, 4, 4]
]

def F24_mat : Array (Array Int) := #[
  #[0, 12, 3, 3, 3, 3, 12, 0],
  #[12, 0, 3, 3, 3, 3, 12, 0],
  #[3, 3, 0, 12, 3, 3, 3, 9],
  #[3, 3, 12, 0, 3, 3, 3, 9],
  #[3, 3, 3, 3, 0, 12, 3, 9],
  #[3, 3, 3, 3, 12, 0, 3, 9],
  #[12, 12, 3, 3, 3, 3, 0, 0],
  #[0, 0, 9, 9, 9, 9, 0, 0]
]

/-- Exact integer-scaled `K8 = 8 * K₃₆` on `Sym²(su(3))` (`36 × 36`). -/
def K8_mat : Array (Array Int) := #[
  #[0, 4, 1, 1, 1, 1, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[4, 0, 1, 1, 1, 1, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[1, 1, 0, 4, 1, 1, 1, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6],
  #[1, 1, 4, 0, 1, 1, 1, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6],
  #[1, 1, 1, 1, 0, 4, 1, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -6],
  #[1, 1, 1, 1, 4, 0, 1, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -6],
  #[4, 4, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -3, -3, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -3, -3, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, -3, 0, 0, 0, 0, 0, 3, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, -3, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -3, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -3, -3, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, -3, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -3, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, -3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -6, 0, 0, -1, 0, 0, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, -3, 0, 0, 0, 0, 0, -1, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, -3, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -3, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -3, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, -3, 0, 0, 0, 0, 0, 0, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 3, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -3, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -3, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 3, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -3, 0],
  #[0, 0, 1, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
]

/-- Positive diagonal metric `D` on `Sym²(su(3))` (`36` entries). -/
def D36_diag : Array Int := #[4, 4, 4, 4, 4, 4, 4, 36, 8, 8, 8, 8, 8, 8, 24, 8, 8, 8, 8, 8, 24, 8, 8, 8, 8, 24, 8, 8, 8, 24, 8, 8, 24, 8, 24, 24]

/-- Exact integer-scaled `P24 = 24 * P` (rank-1 projection onto scalar metric invariant `ω`). -/
def P24_mat : Array (Array Int) := #[
  #[3, 3, 3, 3, 3, 3, 3, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[3, 3, 3, 3, 3, 3, 3, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[3, 3, 3, 3, 3, 3, 3, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[3, 3, 3, 3, 3, 3, 3, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[3, 3, 3, 3, 3, 3, 3, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[3, 3, 3, 3, 3, 3, 3, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[3, 3, 3, 3, 3, 3, 3, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[1, 1, 1, 1, 1, 1, 1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
]

/-- Safe indexed lookup helpers. -/
def gAt (i : Nat) : Int := gVec.getD i 0
def AAt (k a b : Nat) : Int := (A_mats.getD k #[]).getD a #[] |>.getD b 0
def D24At (a b : Nat) : Int := (D24_mat.getD a #[]).getD b 0
def F24At (a b : Nat) : Int := (F24_mat.getD a #[]).getD b 0
def K8At (p q : Nat) : Int := (K8_mat.getD p #[]).getD q 0
def D36At (p : Nat) : Int := D36_diag.getD p 0
def P24At (p q : Nat) : Int := (P24_mat.getD p #[]).getD q 0

/-! ### Pure Kernel-Verified Integer Identities (zero `native_decide`) -/

/-- Check `∑_k (6 / g_k) A_k² = -36 I₈` (i.e. `∑ (1/g_k) A_k² = -6 I₈`). -/
def checkAdjointCasimir : Bool :=
  (List.range 8).all fun a =>
    (List.range 8).all fun b =>
      let s := (List.range 8).foldl (fun acc k =>
        let scale := 6 / gAt k
        let prod := (List.range 8).foldl (fun acc2 c => acc2 + AAt k a c * AAt k c b) 0
        acc + scale * prod) 0
      s == (if a == b then -36 else 0)

theorem casimir_adjoint_eq_neg6 : checkAdjointCasimir = true := by decide

/-- Check `3 * D24 + F24 = 12` (i.e. `3 D_{ij} + F_{ij} = 1/2`),
    `∑_j F24[i][j] = 36` (`∑_j F_{ij} = 3/2`), `∑ D24 = 160` (`‖d‖² = 20/3`),
    `∑ F24 = 288` (`‖f‖² = 12`), and `K8[a][b] * 3 * g_a = F24[a][b] * g_b`. -/
def checkDFIdentities : Bool :=
  let c1 := (List.range 8).all fun a =>
    (List.range 8).all fun b => 3 * D24At a b + F24At a b == 12
  let c2 := (List.range 8).all fun a =>
    ((List.range 8).foldl (fun acc b => acc + F24At a b) 0) == 36
  let c3 := ((List.range 8).foldl (fun acc a =>
    (List.range 8).foldl (fun acc2 b => acc2 + D24At a b) acc) 0) == 160
  let c4 := ((List.range 8).foldl (fun acc a =>
    (List.range 8).foldl (fun acc2 b => acc2 + F24At a b) acc) 0) == 288
  let c5 := (List.range 8).all fun a =>
    (List.range 8).all fun b => K8At a b * 3 * gAt a == F24At a b * gAt b
  c1 && c2 && c3 && c4 && c5

theorem df_identities_true : checkDFIdentities = true := by decide

/-- Check `D36 * K8 = K8ᵀ * D36` and `D36[p] > 0` for all `p < 36`. -/
def checkK8SelfAdjoint : Bool :=
  (List.range 36).all fun p =>
    (0 < D36At p) &&
    (List.range 36).all fun q => D36At p * K8At p q == D36At q * K8At q p

theorem K8_self_adjoint_true : checkK8SelfAdjoint = true := by decide

/-- Check `K8 * P24 = 12 * P24` (`K₃₆ P = (3/2) P`). -/
def checkK8ScalarEigen : Bool :=
  (List.range 36).all fun p =>
    (List.range 36).all fun q =>
      let s := (List.range 36).foldl (fun acc r => acc + K8At p r * P24At r q) 0
      s == 12 * P24At p q

set_option maxRecDepth 4000 in
theorem K8_scalar_eigen_true : checkK8ScalarEigen = true := by decide

/-- Check `(K8 - 6 I₃₆)(K8 + 4 I₃₆) = 4 * P24` (`(K₃₆ - 3/4 I)(K₃₆ + 1/2 I) = (3/2) P`). -/
def checkK8MinimalPoly : Bool :=
  (List.range 36).all fun p =>
    (List.range 36).all fun q =>
      let s := (List.range 36).foldl (fun acc r =>
        let a := K8At p r - (if p == r then 6 else 0)
        let b := K8At r q + (if r == q then 4 else 0)
        acc + a * b) 0
      s == 4 * P24At p q

set_option maxRecDepth 4000 in
theorem K8_minimal_poly_true : checkK8MinimalPoly = true := by decide

/-- Check `Tr(3 * (K8 + 4 I₃₆) - 2 * P24) = 240`, i.e., `Tr((4/5)(K₃₆ + 1/2 I - 2 P)) = 8`,
    confirming multiplicities `1` (eigenvalue `3/2`), `8` (`3/4`), and `27` (`-1/2`). -/
def checkK8Multiplicity : Bool :=
  ((List.range 36).foldl (fun acc p => acc + (3 * (K8At p p + 4) - 2 * P24At p p)) 0) == 240

theorem K8_multiplicity_8 : checkK8Multiplicity = true := by decide

/-- Check exact `P24` formula on the first 8 coordinates: `P24[p][q] = 3 * g_q / g_p` for `p, q < 8`
    and `0` otherwise (`P24[p][q] * g_p = 3 * g_q` for `p, q < 8`, `0` if `p ≥ 8 ∨ q ≥ 8`). -/
def checkP24Block : Bool :=
  (List.range 36).all fun p =>
    (List.range 36).all fun q =>
      if p < 8 && q < 8 then P24At p q * gAt p == 3 * gAt q
      else P24At p q == 0

theorem P24_block_true : checkP24Block = true := by decide

/-- Check `D36[a] = g_a * g_a` and `g_a > 0` for all `a < 8`. -/
def checkD36DiagFirst8 : Bool :=
  (List.range 8).all fun a => (0 < gAt a) && (D36At a == gAt a * gAt a)

theorem D36_diag_first8_true : checkD36DiagFirst8 = true := by decide

/-! ### Lifting to Any `OrderedField K`: Algebraic Proof of `wᵀ F w ≤ (3/4) ‖w‖²` -/

section ZeroSumBound

variable {K : Type} [OrderedField K]

/-- Entry `(a, b)` of the symmetric matrix `F` in the orthonormal basis `T_i = B_i / √g_i`,
    as an element of any `OrderedField K`: `F_{ab} = F24[a][b] / 24`. -/
def Fmat (a b : Fin 8) : K := ofInt K (F24At a.val b.val) / ofNat K 24

/-- Quadratic form `wᵀ F w` on `Fin 8 → K`. -/
def quadF (w : Fin 8 → K) : K :=
  fsum 8 fun a => fsum 8 fun b => w a * Fmat a b * w b

/-- Squared Euclidean norm `‖w‖² = ∑ w_a²` on `Fin 8 → K`. -/
def normSq8 (w : Fin 8 → K) : K :=
  fsum 8 fun a => w a * w a

/-- Helper: extract pointwise `Int` identity from `List.all` on `List.range n`. -/
theorem range_all_mp {n : Nat} {p : Nat → Bool} (h : (List.range n).all p = true)
    {i : Nat} (hi : i < n) : p i = true :=
  List.all_eq_true.mp h i (List.mem_range.mpr hi)

/-- Helper: convert `fsum n (fun i => ofInt K (f i.val))` to `ofInt K ((List.range n).foldl ...)`. -/
theorem fsum_ofInt_eq_foldl (n : Nat) (f : Nat → Int) :
    fsum n (fun i => ofInt K (f i.val)) =
      ofInt K ((List.range n).foldl (fun acc i => acc + f i) 0) := by
  have hfold : ∀ (L : List Nat) (init : Int),
      ofInt K (L.foldl (fun acc i => acc + f i) init) =
        ofInt K init + ofInt K (L.foldl (fun acc i => acc + f i) 0) := by
    intro L
    induction L with
    | nil => intro init; simp only [List.foldl, ofInt_zero, add_zero]
    | cons a tl ih =>
        intro init
        simp only [List.foldl, Int.zero_add]
        rw [ih (init + f a), ih (f a), ofInt_add, add_assoc]
  induction n with
  | zero => exact ofInt_zero.symm
  | succ m ih =>
      simp only [fsum, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Fin.val_castSucc, Fin.val_last]
      rw [ofInt_add, ih]

/-- Entry `(p, q)` of `X = 6 I₃₆ - K8` as `Int`. -/
def Xint (p q : Nat) : Int := (if p == q then 6 else 0) - K8At p q

/-- Check `10 * X + 4 * P24 = X²` directly (equivalent to `(K8 - 6 I)(K8 + 4 I) = 4 P24`). -/
def checkTenX : Bool :=
  (List.range 36).all fun p =>
    (List.range 36).all fun q =>
      let s := (List.range 36).foldl (fun acc r => acc + Xint p r * Xint r q) 0
      10 * Xint p q + 4 * P24At p q == s

set_option maxRecDepth 4000 in
theorem ten_X_check_true : checkTenX = true := by decide

theorem ten_X_identity (p q : Fin 36) :
    ofInt K (10 * Xint p.val q.val) + ofInt K (4 * P24At p.val q.val) =
      fsum 36 (fun r => ofInt K (Xint p.val r.val) * ofInt K (Xint r.val q.val)) := by
  have h := beq_iff_eq.mp (range_all_mp (range_all_mp ten_X_check_true p.isLt) q.isLt)
  rw [← ofInt_add, h, fsum_congr (g := fun r => ofInt K (Xint p.val r.val * Xint r.val q.val))
      (fun r => (ofInt_mul ..).symm), fsum_ofInt_eq_foldl (f := fun r => Xint p.val r * Xint r q.val)]

theorem X_self_adjoint (p q : Fin 36) :
    ofInt K (D36At p.val) * ofInt K (Xint p.val q.val) =
      ofInt K (D36At q.val) * ofInt K (Xint q.val p.val) := by
  have hK := beq_iff_eq.mp (range_all_mp (Bool.and_eq_true _ _ |>.mp (range_all_mp K8_self_adjoint_true p.isLt)).2 q.isLt)
  rw [← ofInt_mul, ← ofInt_mul]
  congr 1
  unfold Xint
  by_cases hpq : p.val = q.val
  · simp [hpq]
  · have h1 : (p.val == q.val) = false := beq_false_of_ne hpq
    have h2 : (q.val == p.val) = false := beq_false_of_ne (Ne.symm hpq)
    simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Int.zero_sub, Int.mul_neg]
    exact congrArg (fun x => -x) hK

theorem D36_pos (p : Fin 36) : (0 : K) < ofInt K (D36At p.val) := by
  have h := decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp (range_all_mp K8_self_adjoint_true p.isLt)).1
  have heq : D36At p.val = ((D36At p.val).toNat : Int) := by omega
  rw [heq, ofInt_ofNat]
  exact ofNat_pos (by omega)

theorem fsum_comm' {m n : Nat} (f : Fin m → Fin n → K) :
    fsum m (fun i => fsum n (fun j => f i j)) = fsum n (fun j => fsum m (fun i => f i j)) := by
  induction m with
  | zero =>
      simp only [fsum]
      exact (fsum_zero (K := K) n).symm
  | succ k ih =>
      simp only [fsum]
      rw [ih (fun i j => f i.castSucc j), ← fsum_add]

theorem fsum_ite_eq {n : Nat} (p : Fin n) (g : Fin n → K) :
    fsum n (fun q => (if p.val == q.val then (1 : K) else 0) * g q) = g p := by
  have hgen : ∀ (m : Nat) (k : Nat) (hk : k < m) (h : Fin m → K),
      fsum m (fun q => (if k == q.val then (1 : K) else 0) * h q) = h ⟨k, hk⟩ := by
    intro m
    induction m with
    | zero => intro k hk; omega
    | succ r ih =>
        intro k hk h
        simp only [fsum]
        by_cases hkr : k < r
        · have hne : (k == r) = false := beq_false_of_ne (by omega)
          simp only [Fin.val_last, hne, Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero]
          exact ih k hkr (fun q => h q.castSucc)
        · have hkeq : k = r := by omega
          have hzero : fsum r (fun q : Fin r => (if k == q.val then (1 : K) else 0) * h q.castSucc) = 0 := by
            rw [fsum_congr (g := fun _ => (0 : K)) (fun q => by
              have hne : (k == q.val) = false := beq_false_of_ne (by have := q.isLt; omega)
              simp only [hne, Bool.false_eq_true, ↓reduceIte, zero_mul]), fsum_zero]
          have htrue : (k == r) = true := beq_iff_eq.mpr hkeq
          simp only [Fin.val_castSucc, Fin.val_last, htrue, ↓reduceIte, one_mul']
          rw [hzero, zero_add']
          congr 1; exact Fin.ext (by simp [hkeq])
  exact hgen n p.val p.isLt g

/-- **Core Spectral-Free Positivity on `Sym²(su(3))`**:
    For ANY vector `v : Fin 36 → K` annihilated by `P24` (`∀ p, ∑_q P24[p][q] v_q = 0`),
    `10 * vᵀ D (6 I - K8) v = (X v)ᵀ D (X v) ≥ 0`, hence `vᵀ D K8 v ≤ 6 * vᵀ D v`. -/
theorem sym_sq_positivity (v : Fin 36 → K)
    (hP0 : ∀ p : Fin 36, fsum 36 (fun q => ofInt K (P24At p.val q.val) * v q) = 0) :
    fsum 36 (fun p => fsum 36 (fun q => v p * ofInt K (D36At p.val) * ofInt K (K8At p.val q.val) * v q)) ≤
      ofNat K 6 * fsum 36 (fun p => ofInt K (D36At p.val) * (v p * v p)) := by
  let Xv : Fin 36 → K := fun r => fsum 36 (fun q => ofInt K (Xint r.val q.val) * v q)
  have hnonneg : (0 : K) ≤ fsum 36 (fun r => ofInt K (D36At r.val) * (Xv r * Xv r)) :=
    fsum_nonneg (fun r => mul_nonneg (le_of_lt (D36_pos r)) (sq_nonneg (Xv r)))
  have hstep1 : ∀ r : Fin 36,
      ofInt K (D36At r.val) * (Xv r * Xv r) =
        fsum 36 (fun p => fsum 36 (fun q =>
          v p * ofInt K (D36At p.val) * (ofInt K (Xint p.val r.val) * ofInt K (Xint r.val q.val)) * v q)) := by
    intro r
    dsimp only [Xv]
    rw [← fsum_mul_right, ← fsum_mul_left]
    apply fsum_congr; intro p
    rw [← mul_assoc (ofInt K (D36At r.val)), ← fsum_mul_left]
    apply fsum_congr; intro q
    have hsa := X_self_adjoint (K := K) r p
    calc ofInt K (D36At r.val) * (ofInt K (Xint r.val p.val) * v p) * (ofInt K (Xint r.val q.val) * v q)
        = (ofInt K (D36At r.val) * ofInt K (Xint r.val p.val)) * v p * ofInt K (Xint r.val q.val) * v q := by ac_rfl
      _ = (ofInt K (D36At p.val) * ofInt K (Xint p.val r.val)) * v p * ofInt K (Xint r.val q.val) * v q := by rw [hsa]
      _ = v p * ofInt K (D36At p.val) * (ofInt K (Xint p.val r.val) * ofInt K (Xint r.val q.val)) * v q := by ac_rfl
  have hquad_eq :
      fsum 36 (fun r => ofInt K (D36At r.val) * (Xv r * Xv r)) =
      ofNat K 10 * fsum 36 (fun p => fsum 36 (fun q => v p * ofInt K (D36At p.val) * ofInt K (Xint p.val q.val) * v q)) := by
    rw [fsum_congr hstep1, fsum_comm']
    have hinner : ∀ p : Fin 36,
        fsum 36 (fun r => fsum 36 (fun q =>
          v p * ofInt K (D36At p.val) * (ofInt K (Xint p.val r.val) * ofInt K (Xint r.val q.val)) * v q)) =
        ofNat K 10 * fsum 36 (fun q => v p * ofInt K (D36At p.val) * ofInt K (Xint p.val q.val) * v q) := by
      intro p
      rw [fsum_comm']
      have hterm : ∀ q : Fin 36,
          fsum 36 (fun r => v p * ofInt K (D36At p.val) * (ofInt K (Xint p.val r.val) * ofInt K (Xint r.val q.val)) * v q) =
          v p * ofInt K (D36At p.val) * (ofNat K 10 * ofInt K (Xint p.val q.val) + ofNat K 4 * ofInt K (P24At p.val q.val)) * v q := by
        intro q
        rw [fsum_congr (g := fun r => (v p * ofInt K (D36At p.val) * v q) * (ofInt K (Xint p.val r.val) * ofInt K (Xint r.val q.val)))
            (fun r => by ac_rfl),
            fsum_mul_left, ← ten_X_identity p q, ofInt_mul, ofInt_mul]
        change (v p * ofInt K (D36At p.val) * v q) * (ofNat K 10 * ofInt K (Xint p.val q.val) + ofNat K 4 * ofInt K (P24At p.val q.val)) = _
        ac_rfl
      rw [fsum_congr hterm]
      have hsplit : ∀ q : Fin 36,
          v p * ofInt K (D36At p.val) * (ofNat K 10 * ofInt K (Xint p.val q.val) + ofNat K 4 * ofInt K (P24At p.val q.val)) * v q =
          ofNat K 10 * (v p * ofInt K (D36At p.val) * ofInt K (Xint p.val q.val) * v q) +
          (ofNat K 4 * v p * ofInt K (D36At p.val)) * (ofInt K (P24At p.val q.val) * v q) := by
        intro q; rw [left_distrib, right_distrib]; congr 1 <;> ac_rfl
      rw [fsum_congr hsplit, fsum_add, fsum_mul_left, fsum_mul_left, hP0 p, mul_zero, add_zero]
    rw [fsum_congr hinner, fsum_mul_left]
  rw [hquad_eq] at hnonneg
  have h10_pos : (0 : K) < ofNat K 10 := ofNat_pos (by omega)
  have hX_nonneg : (0 : K) ≤ fsum 36 (fun p => fsum 36 (fun q => v p * ofInt K (D36At p.val) * ofInt K (Xint p.val q.val) * v q)) := by
    have h := mul_le_mul_of_nonneg_left hnonneg (le_of_lt (inv_pos h10_pos))
    rw [mul_zero, ← mul_assoc, inv_mul_cancel (ne_of_gt h10_pos), one_mul'] at h
    exact h
  -- Rewrite `Xint p q = (if p == q then 6 else 0) - K8At p q`!
  have hX_sub :
      fsum 36 (fun p => fsum 36 (fun q => v p * ofInt K (D36At p.val) * ofInt K (Xint p.val q.val) * v q)) =
      ofNat K 6 * fsum 36 (fun p => ofInt K (D36At p.val) * (v p * v p)) -
      fsum 36 (fun p => fsum 36 (fun q => v p * ofInt K (D36At p.val) * ofInt K (K8At p.val q.val) * v q)) := by
    have hpt : ∀ p q : Fin 36,
        v p * ofInt K (D36At p.val) * ofInt K (Xint p.val q.val) * v q =
        (if p.val == q.val then (1 : K) else 0) * (ofNat K 6 * (v p * ofInt K (D36At p.val) * v q)) -
        v p * ofInt K (D36At p.val) * ofInt K (K8At p.val q.val) * v q := by
      intro p q
      unfold Xint
      rw [ofInt_sub, mul_sub, sub_mul]
      congr 1
      by_cases hpq : p.val = q.val
      · have htrue : (p.val == q.val) = true := beq_iff_eq.mpr hpq
        simp only [htrue, ↓reduceIte, one_mul']
        change v p * ofInt K (D36At p.val) * ofNat K 6 * v q = _
        ac_rfl
      · have hfalse : (p.val == q.val) = false := beq_false_of_ne hpq
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte, ofInt_zero, mul_zero, zero_mul]
    rw [fsum_congr (fun p => by rw [fsum_congr (hpt p), fsum_sub, fsum_ite_eq p]), fsum_sub]
    congr 1
    rw [fsum_congr (g := fun p => ofNat K 6 * (ofInt K (D36At p.val) * (v p * v p))) (fun p => by ac_rfl),
        fsum_mul_left]
  rw [hX_sub] at hX_nonneg
  exact sub_nonneg.mp hX_nonneg

/-- Helper: splitting `fsum 36` into the first 8 terms when the tail (`≥ 8`) is `0`. -/
theorem fsum_36_eq_fsum_8 (f : Fin 36 → K) (htail : ∀ p : Fin 36, 8 ≤ p.val → f p = 0) :
    fsum 36 f = fsum 8 (fun a => f ⟨a.val, by omega⟩) := by
  have hgen : ∀ (m : Nat) (hm : 8 ≤ m) (hm36 : m ≤ 36) (g : Fin m → K),
      (∀ p : Fin m, 8 ≤ p.val → g p = 0) →
      fsum m g = fsum 8 (fun a => g ⟨a.val, by omega⟩) := by
    intro m hm
    induction m with
    | zero => omega
    | succ r ih =>
        intro hm36 g hg
        by_cases hr : r = 7
        · subst hr; rfl
        · simp only [fsum]
          have hlast : g (Fin.last r) = 0 := hg (Fin.last r) (by simp only [Fin.val_last]; omega)
          rw [hlast, add_zero]
          exact ih (by omega) (by omega) (fun p => g p.castSucc) (fun p hp => hg p.castSucc hp)
  exact hgen 36 (by omega) (by omega) f htail

/-- **Sharp Zero-Sum Quadratic Bound (`paper.tex` Lemma 3)**:
    For EVERY `w : Fin 8 → K` with `fsum 8 w = 0`,
    `wᵀ F w ≤ (3 / 4) ‖w‖²`. -/
theorem zero_sum_quadratic_F_bound (w : Fin 8 → K) (hw : fsum 8 w = 0) :
    quadF w ≤ (ofNat K 3 / ofNat K 4) * normSq8 w := by
  have hg_pos : ∀ a : Fin 8, (0 : K) < ofInt K (gAt a.val) := by
    intro a
    have h := decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp (range_all_mp D36_diag_first8_true a.isLt)).1
    have heq : gAt a.val = ((gAt a.val).toNat : Int) := by omega
    rw [heq, ofInt_ofNat]; exact ofNat_pos (by omega)
  have hD_eq : ∀ a : Fin 8, ofInt K (D36At a.val) = ofInt K (gAt a.val) * ofInt K (gAt a.val) := by
    intro a
    have h := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp (range_all_mp D36_diag_first8_true a.isLt)).2
    rw [h, ofInt_mul]
  -- Embed `w : Fin 8 → K` into `v : Fin 36 → K` via `v_a = w_a / g_a` (`a < 8`), `0` (`a ≥ 8`)!
  let v : Fin 36 → K := fun p =>
    if h : p.val < 8 then w ⟨p.val, h⟩ / ofInt K (gAt p.val) else 0
  have hv_tail : ∀ p : Fin 36, 8 ≤ p.val → v p = 0 := fun p hp => by
    dsimp only [v]; rw [dif_neg (by omega)]
  -- Show `P24 v = 0`:
  have hP0 : ∀ p : Fin 36, fsum 36 (fun q => ofInt K (P24At p.val q.val) * v q) = 0 := by
    intro p
    rw [fsum_36_eq_fsum_8 _ (fun q hq => by rw [hv_tail q hq, mul_zero])]
    by_cases hp8 : p.val < 8
    · have hp_ne : ofInt K (gAt p.val) ≠ 0 := ne_of_gt (hg_pos ⟨p.val, hp8⟩)
      have hterm : ∀ b : Fin 8,
          ofInt K (P24At p.val b.val) * v ⟨b.val, by omega⟩ = (ofNat K 3 / ofInt K (gAt p.val)) * w b := by
        intro b
        have hblk := range_all_mp (range_all_mp P24_block_true p.isLt) (by omega : b.val < 36)
        have hcond : (p.val < 8 && b.val < 8) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hp8, b.isLt⟩
        simp only [hcond, ↓reduceIte, beq_iff_eq] at hblk
        dsimp only [v]; rw [dif_pos b.isLt]
        have hP_eq : ofInt K (P24At p.val b.val) = ofNat K 3 * ofInt K (gAt b.val) / ofInt K (gAt p.val) := by
          have h1 : ofInt K (P24At p.val b.val) * ofInt K (gAt p.val) = ofNat K 3 * ofInt K (gAt b.val) := by
            rw [← ofInt_mul, hblk, ofInt_mul]; rfl
          calc ofInt K (P24At p.val b.val)
              = (ofInt K (P24At p.val b.val) * ofInt K (gAt p.val)) / ofInt K (gAt p.val) := (mul_div_cancel hp_ne).symm
            _ = ofNat K 3 * ofInt K (gAt b.val) / ofInt K (gAt p.val) := by rw [h1]
        rw [hP_eq]
        have hgb_ne : ofInt K (gAt b.val) ≠ 0 := ne_of_gt (hg_pos b)
        calc (ofNat K 3 * ofInt K (gAt b.val) / ofInt K (gAt p.val)) * (w b / ofInt K (gAt b.val))
            = (ofNat K 3 * w b * ofInt K (gAt b.val)) / (ofInt K (gAt p.val) * ofInt K (gAt b.val)) := by
                rw [div_mul_div _ _ _ _ hp_ne hgb_ne]; congr 1; ac_rfl
          _ = (ofNat K 3 * w b) / ofInt K (gAt p.val) := by
                rw [div_eq_div_iff (mul_ne_zero hp_ne hgb_ne) hp_ne]; ac_rfl
          _ = (ofNat K 3 / ofInt K (gAt p.val)) * w b := (div_mul_eq_mul_div ..).symm
      rw [fsum_congr hterm, fsum_mul_left, hw, mul_zero]
    · have hzero : ∀ b : Fin 8, ofInt K (P24At p.val b.val) * v ⟨b.val, by omega⟩ = 0 := by
        intro b
        have hblk := range_all_mp (range_all_mp P24_block_true p.isLt) (by omega : b.val < 36)
        have hcond : (p.val < 8 && b.val < 8) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; left; omega
        simp only [hcond, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hblk
        rw [hblk, ofInt_zero, zero_mul]
      rw [fsum_congr hzero, fsum_zero]
  -- Apply `sym_sq_positivity`:
  have hpos := sym_sq_positivity v hP0
  -- Identify RHS = `6 * normSq8 w` and LHS = `8 * quadF w`!
  have hrhs : fsum 36 (fun p => ofInt K (D36At p.val) * (v p * v p)) = normSq8 w := by
    rw [fsum_36_eq_fsum_8 _ (fun p hp => by rw [hv_tail p hp, zero_mul, mul_zero])]
    unfold normSq8
    apply fsum_congr; intro a
    dsimp only [v]; rw [dif_pos a.isLt, hD_eq a]
    have hga_ne : ofInt K (gAt a.val) ≠ 0 := ne_of_gt (hg_pos a)
    rw [div_mul_div _ _ _ _ hga_ne hga_ne, mul_div_assoc, mul_comm (ofInt K (gAt a.val) * ofInt K (gAt a.val)),
        mul_div_cancel (mul_ne_zero hga_ne hga_ne)]
  have hlhs : fsum 36 (fun p => fsum 36 (fun q => v p * ofInt K (D36At p.val) * ofInt K (K8At p.val q.val) * v q)) =
      ofNat K 8 * quadF w := by
    rw [fsum_36_eq_fsum_8 _ (fun p hp => by
      rw [fsum_congr (g := fun _ => (0 : K)) (fun q => by rw [hv_tail p hp, zero_mul, zero_mul, zero_mul]), fsum_zero])]
    unfold quadF
    rw [← fsum_mul_left]
    apply fsum_congr; intro a
    rw [fsum_36_eq_fsum_8 _ (fun q hq => by rw [hv_tail q hq, mul_zero]), ← fsum_mul_left]
    apply fsum_congr; intro b
    dsimp only [v]; rw [dif_pos a.isLt, dif_pos b.isLt, hD_eq a]
    unfold Fmat
    -- Use `K8[a][b] * 3 * g_a = F24[a][b] * g_b`:
    have hdf := df_identities_true; unfold checkDFIdentities at hdf; have hc5 := (Bool.and_eq_true _ _ |>.mp hdf).2
    have hKF := beq_iff_eq.mp (range_all_mp (range_all_mp hc5 a.isLt) b.isLt)
    have hga_ne : ofInt K (gAt a.val) ≠ 0 := ne_of_gt (hg_pos a)
    have hgb_ne : ofInt K (gAt b.val) ≠ 0 := ne_of_gt (hg_pos b)
    have h24_ne : ofNat K 24 ≠ 0 := ofNat_ne_zero (by omega)
    -- `LHS = (w a / g_a) * (g_a * g_a) * K8(a,b) * (w b / g_b) = w a * (g_a * K8(a,b) / g_b) * w b`
    -- `RHS = 8 * (w a * (F24(a,b) / 24) * w b) = w a * (8 * F24(a,b) / 24) * w b`
    have hcoeff : (w a / ofInt K (gAt a.val)) * (ofInt K (gAt a.val) * ofInt K (gAt a.val)) *
        ofInt K (K8At a.val b.val) * (w b / ofInt K (gAt b.val)) =
        (ofInt K (K8At a.val b.val) * ofInt K (gAt a.val) / ofInt K (gAt b.val)) * (w a * w b) := by
      have hcancel : (w a / ofInt K (gAt a.val)) * (ofInt K (gAt a.val) * ofInt K (gAt a.val)) =
          w a * ofInt K (gAt a.val) := by
        rw [← mul_assoc, div_mul_cancel hga_ne]
      rw [hcancel, mul_div_assoc, div_mul_eq_mul_div]; congr 1; ac_rfl
    have hcoeff_eq : ofInt K (K8At a.val b.val) * ofInt K (gAt a.val) / ofInt K (gAt b.val) =
        ofNat K 8 * (ofInt K (F24At a.val b.val) / ofNat K 24) := by
      rw [mul_div_assoc, div_eq_div_iff hgb_ne h24_ne]
      have h24_eq : ofNat K 24 = ofNat K 8 * ofNat K 3 := by rw [← ofNat_mul]
      rw [h24_eq]
      have h1 : ofInt K (K8At a.val b.val) * ofInt K (gAt a.val) * (ofNat K 8 * ofNat K 3) =
          ofNat K 8 * ofInt K (K8At a.val b.val * 3 * gAt a.val) := by
        rw [ofInt_mul, ofInt_mul]; change _ = ofNat K 8 * (ofInt K (K8At a.val b.val) * ofNat K 3 * ofInt K (gAt a.val)); ac_rfl
      rw [h1, hKF, ofInt_mul]; ac_rfl
    rw [hcoeff, hcoeff_eq]; ac_rfl
  rw [hlhs, hrhs] at hpos
  have h8_pos : (0 : K) < ofNat K 8 := ofNat_pos (by omega)
  have h4_ne : ofNat K 4 ≠ 0 := ofNat_ne_zero (by omega)
  have hdiv := mul_le_mul_of_nonneg_left hpos (le_of_lt (inv_pos h8_pos))
  rw [← mul_assoc, inv_mul_cancel (ne_of_gt h8_pos), one_mul'] at hdiv
  have h68 : inv (ofNat K 8) * (ofNat K 6 * normSq8 w) = (ofNat K 3 / ofNat K 4) * normSq8 w := by
    rw [← mul_assoc, mul_comm (inv (ofNat K 8)), ← div_eq_mul_inv]
    congr 1
    rw [div_eq_div_iff (ne_of_gt h8_pos) h4_ne, ← ofNat_mul, ← ofNat_mul]
  rwa [h68] at hdiv

end ZeroSumBound

end QutritWH
