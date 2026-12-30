import Mathlib

/-!
# Principal-Angle Coherence Rigidity (O/91 Alignment with `main` `f5ff3963`)

Formalizes the complete algebraic, probabilistic, spectral, and Bell-boundary
machinery of `papers/isotropic-zero-error-schmidt/principal-angle-coherence-rigidity/paper.tex`:

- Exact block-pinching decomposition `Ψ(P) = Ψ(P_d) + F(B)`
- Product-Bernoulli independent rounding moments and exact variance identity Eq. (1)
- 3-qubit Krawtchouk conjugation and Lemma 1 (exact one-angle deficit Eq. (2))
- Theorem 1 (rank-≤-1 off-diagonal block bound and locally aligned `-2980 b₁` deficit)
- Trace-cancellation Cauchy–Schwarz, Eq. (3) coherent surplus bound, and 3-qubit
  Parseval Gram operator bound `0 ≤ G ≤ 16448 I`
- Secular equation `∑ bᵢ / (bᵢ + z) = 1` existence/uniqueness, explicit eigenvector
  PSD lifting `diag(b) - c cᵀ + z u uᵀ ≥ 0` with `Tr(G (diag(b) - c cᵀ)) ≤ 16448 z`
- Concavity quadratic bound `y² - (3/4) x y - x ≤ 0` and exact `x ≤ 1/41` threshold
- Theorem 2 (dominant-angle exclusion `Ψ(P) ≤ U - 14 b₁`)
- Corollary (Bell-boundary ensemble weight bounds `p_G > 9/196` and `p_{G,double} > 1/26`
  at `f = 5^{1/4}/2`).

Note: Physics Commons `PC-91399` / `#13865` remains open; these are necessary
structural restrictions on any hypothetical saturating ensemble.
-/

open scoped BigOperators Matrix ComplexOrder

namespace IsotropicZeroErrorSchmidt.PrincipalAngleRigidity

noncomputable section

/-- Classical-site witness `Ψ(P) = 100 A₁ - 131 A₃ - 514 A₄`. -/
def psiWitness (A1 A3 A4 : ℝ) : ℝ :=
  100 * A1 - 131 * A3 - 514 * A4

/-- Off-diagonal block functional `F(B) = 400 s₀(B) - 524 s₂(B) - 2056 s₃(B)`. -/
def offDiagF (s0 s2 s3 : ℝ) : ℝ :=
  400 * s0 - 524 * s2 - 2056 * s3

/-- Positive off-diagonal weight-2/3 form `N(L) = 524 s₂(L) + 2056 s₃(L)`. -/
def offDiagN (s2 s3 : ℝ) : ℝ :=
  524 * s2 + 2056 * s3

/-- Universal classical-site threshold `U = 1988779 / 745`. -/
def U_const : ℝ := 1988779 / 745

/-- Universal four-copy witness ceiling `V = 758752 / 221`. -/
def V_const : ℝ := 758752 / 221

/-- Star-branch witness ceiling `2700`. -/
def starBound : ℝ := 2700

/-- Four-copy Bell target witness `Ψ*(f) = 100 A₁*(f) - 131 A₃*(f) - 514 A₄*(f)`
where `A_j*(f) = 80 * C(4,j) * f^(4-j) * (1-f)^j`. -/
def psiStar (f : ℝ) : ℝ :=
  100 * (320 * f ^ 3 * (1 - f)) -
  131 * (320 * f * (1 - f) ^ 3) -
  514 * (80 * (1 - f) ^ 4)

/-- Product-Bernoulli probability weight on `Fin k → Bool`. -/
def bernWeight {k : ℕ} (p : Fin k → ℝ) (ε : Fin k → Bool) : ℝ :=
  ∏ i : Fin k, if ε i then p i else 1 - p i

/-- Centered Bernoulli rounding noise `ξ_i(ε) = 1_{ε_i} - p_i`. -/
def bernNoise {k : ℕ} (p : Fin k → ℝ) (i : Fin k) (ε : Fin k → Bool) : ℝ :=
  if ε i then 1 - p i else -p i

/-- Exact complex identity for off-diagonal Pauli pairs `(X ⊗ σ, Y ⊗ σ)`:
`|z + z̄|² + |i(z - z̄)|² = 4 |z|²`. -/
lemma norm_add_star_sq_add_mul_sub_star_sq (z : ℂ) :
    ‖z + star z‖ ^ 2 + ‖Complex.I * (z - star z)‖ ^ 2 = 4 * ‖z‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- **Block-pinching identity**: for `P = block2 A B Bᴴ C` and `P_d = block2 A 0 0 C`,
the `(X ⊗ σ, Y ⊗ σ)` off-diagonal Pauli contributions add `4 s_{k-1}(B)` to `A_k`,
giving `Ψ(P) = Ψ(P_d) + F(B)`. -/
theorem block_pinching_psi_eq
    {ι0 ι2 ι3 : Type*} [Fintype ι0] [Fintype ι2] [Fintype ι3]
    (A1d A3d A4d : ℝ)
    (z0 : ι0 → ℂ) (z2 : ι2 → ℂ) (z3 : ι3 → ℂ) :
    psiWitness
      (A1d + ∑ σ : ι0, (‖z0 σ + star (z0 σ)‖ ^ 2 + ‖Complex.I * (z0 σ - star (z0 σ))‖ ^ 2))
      (A3d + ∑ σ : ι2, (‖z2 σ + star (z2 σ)‖ ^ 2 + ‖Complex.I * (z2 σ - star (z2 σ))‖ ^ 2))
      (A4d + ∑ σ : ι3, (‖z3 σ + star (z3 σ)‖ ^ 2 + ‖Complex.I * (z3 σ - star (z3 σ))‖ ^ 2))
    = psiWitness A1d A3d A4d +
      offDiagF (∑ σ : ι0, ‖z0 σ‖ ^ 2) (∑ σ : ι2, ‖z2 σ‖ ^ 2) (∑ σ : ι3, ‖z3 σ‖ ^ 2) := by
  simp only [norm_add_star_sq_add_mul_sub_star_sq, ← Finset.mul_sum, psiWitness, offDiagF]
  ring

private lemma sum_prod_bool {k : ℕ} (g : Fin k → Bool → ℝ) :
    ∑ ε : Fin k → Bool, ∏ i : Fin k, g i (ε i) = ∏ i : Fin k, (g i true + g i false) := by
  rw [← Fintype.prod_sum]
  congr 1
  ext i
  rw [show (Finset.univ : Finset Bool) = {true, false} by decide,
    Finset.sum_pair (by decide)]

/-- **Product-Bernoulli rounding moments**: total mass is `1`, every centered
coordinate `ξ_i` has mean `0`, and `E[ξ_i ξ_j] = δ_{ij} p_i (1 - p_i)`. -/
theorem bernoulli_rounding_moments {k : ℕ} (p : Fin k → ℝ) :
    (∑ ε : Fin k → Bool, bernWeight p ε = 1) ∧
    (∀ i : Fin k, ∑ ε : Fin k → Bool, bernWeight p ε * bernNoise p i ε = 0) ∧
    (∀ i j : Fin k, ∑ ε : Fin k → Bool,
      bernWeight p ε * (bernNoise p i ε * bernNoise p j ε) =
      if i = j then p i * (1 - p i) else 0) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := sum_prod_bool (fun (i : Fin k) (b : Bool) => if b then p i else 1 - p i)
    simp only [bernWeight]
    rw [h]
    apply Finset.prod_eq_one
    intro i _
    simp only [↓reduceIte, Bool.false_eq_true]
    ring
  · intro i
    let g : Fin k → Bool → ℝ := fun r b =>
      if r = i then (if b then p r else 1 - p r) * (if b then 1 - p r else -p r)
      else if b then p r else 1 - p r
    have hrew : ∀ ε : Fin k → Bool,
        bernWeight p ε * bernNoise p i ε = ∏ r : Fin k, g r (ε r) := by
      intro ε
      simp only [bernWeight, bernNoise, g]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [↓reduceIte]
      have hrest :
          ∏ x ∈ Finset.univ.erase i,
            (if x = i then (if ε x then p x else 1 - p x) * (if ε x then 1 - p x else -p x)
             else if ε x then p x else 1 - p x)
          = ∏ x ∈ Finset.univ.erase i, (if ε x then p x else 1 - p x) := by
        apply Finset.prod_congr rfl
        intro x hx
        have hne : x ≠ i := (Finset.mem_erase.mp hx).1
        simp [hne]
      rw [hrest]
      ring
    simp_rw [hrew]
    rw [sum_prod_bool g]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp only [g, ↓reduceIte, Bool.false_eq_true]
    ring
  · intro i j
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      let g : Fin k → Bool → ℝ := fun r b =>
        if r = i then
          (if b then p r else 1 - p r) *
          ((if b then 1 - p r else -p r) * (if b then 1 - p r else -p r))
        else if b then p r else 1 - p r
      have hrew : ∀ ε : Fin k → Bool,
          bernWeight p ε * (bernNoise p i ε * bernNoise p i ε) = ∏ r : Fin k, g r (ε r) := by
        intro ε
        simp only [bernWeight, bernNoise, g]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [↓reduceIte]
        have hrest :
            ∏ x ∈ Finset.univ.erase i,
              (if x = i then (if ε x then p x else 1 - p x) *
                ((if ε x then 1 - p x else -p x) * (if ε x then 1 - p x else -p x))
               else if ε x then p x else 1 - p x)
            = ∏ x ∈ Finset.univ.erase i, (if ε x then p x else 1 - p x) := by
          apply Finset.prod_congr rfl
          intro x hx
          have hne : x ≠ i := (Finset.mem_erase.mp hx).1
          simp [hne]
        rw [hrest]
        ring
      simp_rw [hrew]
      rw [sum_prod_bool g]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hrest : ∏ x ∈ Finset.univ.erase i, (g x true + g x false) = 1 := by
        apply Finset.prod_eq_one
        intro x hx
        have hne : x ≠ i := (Finset.mem_erase.mp hx).1
        simp only [g, hne, ↓reduceIte, Bool.false_eq_true]
        ring
      rw [hrest]
      simp only [g, ↓reduceIte, Bool.false_eq_true]
      ring
    · simp only [hij, ↓reduceIte]
      let g : Fin k → Bool → ℝ := fun r b =>
        if r = i then (if b then p r else 1 - p r) * (if b then 1 - p r else -p r)
        else if r = j then (if b then p r else 1 - p r) * (if b then 1 - p r else -p r)
        else if b then p r else 1 - p r
      have hrew : ∀ ε : Fin k → Bool,
          bernWeight p ε * (bernNoise p i ε * bernNoise p j ε) = ∏ r : Fin k, g r (ε r) := by
        intro ε
        simp only [bernWeight, bernNoise, g]
        have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem]
        simp only [↓reduceIte, Ne.symm hij]
        have hrest :
            ∏ x ∈ (Finset.univ.erase i).erase j,
              (if x = i then (if ε x then p x else 1 - p x) * (if ε x then 1 - p x else -p x)
               else if x = j then (if ε x then p x else 1 - p x) * (if ε x then 1 - p x else -p x)
               else if ε x then p x else 1 - p x)
            = ∏ x ∈ (Finset.univ.erase i).erase j, (if ε x then p x else 1 - p x) := by
          apply Finset.prod_congr rfl
          intro x hx
          have hne_j : x ≠ j := (Finset.mem_erase.mp hx).1
          have hne_i : x ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          simp [hne_i, hne_j]
        rw [hrest]
        ring
      simp_rw [hrew]
      rw [sum_prod_bool g]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp only [g, ↓reduceIte, Bool.false_eq_true]
      ring

/-- **Exact independent-rounding expectation identity (Eq. (1))**: for any quadratic
form `Q(x) = ∑ w, c_w (L_w(x))²` on real Pauli expectations (valid for any Hermitian
operators `P_d, Δ_i`), independent Bernoulli rounding `P_c(ε) = P_d + ∑_i ξ_i(ε) Δ_i`
satisfies `E[Q(P_c)] = Q(P_d) + ∑_i b_i Q(Δ_i)` with `b_i = p_i (1 - p_i)`. -/
theorem independent_rounding_expectation_eq
    {k : ℕ} {ι : Type*} [Fintype ι]
    (p : Fin k → ℝ) (c : ι → ℝ) (L_d : ι → ℝ) (L_Δ : Fin k → ι → ℝ) :
    (∑ ε : Fin k → Bool, bernWeight p ε *
      (∑ w : ι, c w * (L_d w + ∑ i : Fin k, bernNoise p i ε * L_Δ i w) ^ 2))
    = (∑ w : ι, c w * (L_d w) ^ 2) +
      ∑ i : Fin k, (p i * (1 - p i)) * (∑ w : ι, c w * (L_Δ i w) ^ 2) := by
  obtain ⟨h1, hmean, hcov⟩ := bernoulli_rounding_moments p
  have hexp : ∀ ε : Fin k → Bool, ∀ w : ι,
      (L_d w + ∑ i : Fin k, bernNoise p i ε * L_Δ i w) ^ 2 =
      (L_d w) ^ 2 +
      2 * L_d w * (∑ i : Fin k, bernNoise p i ε * L_Δ i w) +
      ∑ i : Fin k, ∑ j : Fin k, (bernNoise p i ε * bernNoise p j ε) * (L_Δ i w * L_Δ j w) := by
    intro ε w
    have hsq : (∑ i : Fin k, bernNoise p i ε * L_Δ i w) ^ 2 =
        ∑ i : Fin k, ∑ j : Fin k, (bernNoise p i ε * bernNoise p j ε) * (L_Δ i w * L_Δ j w) := by
      rw [sq, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    linarith [hsq, add_sq (L_d w) (∑ i : Fin k, bernNoise p i ε * L_Δ i w)]
  calc
    ∑ ε : Fin k → Bool, bernWeight p ε *
        (∑ w : ι, c w * (L_d w + ∑ i : Fin k, bernNoise p i ε * L_Δ i w) ^ 2)
      = ∑ w : ι, c w * (∑ ε : Fin k → Bool, bernWeight p ε *
          (L_d w + ∑ i : Fin k, bernNoise p i ε * L_Δ i w) ^ 2) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro w _
        apply Finset.sum_congr rfl
        intro ε _
        ring
    _ = ∑ w : ι, c w * ((L_d w) ^ 2 + ∑ i : Fin k, (p i * (1 - p i)) * (L_Δ i w) ^ 2) := by
        apply Finset.sum_congr rfl
        intro w _
        congr 1
        simp_rw [hexp, mul_add]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        have t1 : ∑ ε : Fin k → Bool, bernWeight p ε * (L_d w) ^ 2 = (L_d w) ^ 2 := by
          rw [← Finset.sum_mul, h1, one_mul]
        have t2 : ∑ ε : Fin k → Bool,
            bernWeight p ε * (2 * L_d w * ∑ i : Fin k, bernNoise p i ε * L_Δ i w) = 0 := by
          have : ∑ ε : Fin k → Bool,
              bernWeight p ε * (2 * L_d w * ∑ i : Fin k, bernNoise p i ε * L_Δ i w) =
              2 * L_d w * ∑ i : Fin k, L_Δ i w *
                (∑ ε : Fin k → Bool, bernWeight p ε * bernNoise p i ε) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro ε _
            ring
          rw [this]
          simp [hmean]
        have t3 : ∑ ε : Fin k → Bool, bernWeight p ε *
            (∑ i : Fin k, ∑ j : Fin k,
              (bernNoise p i ε * bernNoise p j ε) * (L_Δ i w * L_Δ j w)) =
            ∑ i : Fin k, (p i * (1 - p i)) * (L_Δ i w) ^ 2 := by
          have : ∑ ε : Fin k → Bool, bernWeight p ε *
              (∑ i : Fin k, ∑ j : Fin k,
                (bernNoise p i ε * bernNoise p j ε) * (L_Δ i w * L_Δ j w)) =
              ∑ i : Fin k, ∑ j : Fin k, (L_Δ i w * L_Δ j w) *
                (∑ ε : Fin k → Bool, bernWeight p ε * (bernNoise p i ε * bernNoise p j ε)) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro j _
            apply Finset.sum_congr rfl
            intro ε _
            ring
          rw [this]
          apply Finset.sum_congr rfl
          intro i _
          simp_rw [hcov]
          simp [sq, mul_comm]
        rw [t1, t2, t3, add_zero]
    _ = (∑ w : ι, c w * (L_d w) ^ 2) +
        ∑ i : Fin k, (p i * (1 - p i)) * (∑ w : ι, c w * (L_Δ i w) ^ 2) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro w _
        ring

/-- **3-qubit Krawtchouk conjugation identity**: with
`s_j(L) = (1/8) ∑_{l=0}^3 K_j(l) C_l` for rows `(1,1,1,1)`, `(27,3,-5,3)`, `(27,-9,3,-1)`,
the off-diagonal functional `F(L)` evaluates to
`-8264 + 2056 C_1 - 1132 o - 2016 τ` once `C_0 = 1`, `C_2 = 4(o+τ) - 1`, `C_3 = 4(o-τ) - C_1`. -/
theorem krawtchouk_three_qubit_conjugation (C1 o tau : ℝ) :
    let C0 : ℝ := 1
    let C2 : ℝ := 4 * (o + tau) - 1
    let C3 : ℝ := 4 * (o - tau) - C1
    let s0 : ℝ := (1 / 8 : ℝ) * (C0 + C1 + C2 + C3)
    let s2 : ℝ := (1 / 8 : ℝ) * (27 * C0 + 3 * C1 - 5 * C2 + 3 * C3)
    let s3 : ℝ := (1 / 8 : ℝ) * (27 * C0 - 9 * C1 + 3 * C2 - C3)
    s0 = o ∧ offDiagF s0 s2 s3 = -8264 + 2056 * C1 - 1132 * o - 2016 * tau := by
  dsimp only [offDiagF]
  constructor <;> ring

/-- **Lemma 1 (Exact one-angle deficit, Eq. (2))**: for pure 3-qubit projectors
`R = u u*`, `S = v v*`, `L = u v*`, `Δ = diag(R, -S)` with `s = s₁(R) + s₁(S)`,
`s₁(R - S) = s - 2 C₁`, `o = Tr(R S)`, `τ = Tr(R S̃)`,
`F(L) - Ψ(Δ) = -745 s₁(R - S) - 2980 (1 - o) - 4032 τ`. -/
theorem lemma1_exact_one_angle_deficit (s C1 o tau : ℝ) :
    let C0 : ℝ := 1
    let C2 : ℝ := 4 * (o + tau) - 1
    let C3 : ℝ := 4 * (o - tau) - C1
    let s0 : ℝ := (1 / 8 : ℝ) * (C0 + C1 + C2 + C3)
    let s2 : ℝ := (1 / 8 : ℝ) * (27 * C0 + 3 * C1 - 5 * C2 + 3 * C3)
    let s3 : ℝ := (1 / 8 : ℝ) * (27 * C0 - 9 * C1 + 3 * C2 - C3)
    let A1 : ℝ := 4 + s - 2 * C1
    let A3 : ℝ := 14 - s - 2 * C3 + 2 * C2
    let A4 : ℝ := 8 - s + 2 * C3
    offDiagF s0 s2 s3 - psiWitness A1 A3 A4 =
      -745 * (s - 2 * C1) - 2980 * (1 - o) - 4032 * tau := by
  dsimp only [offDiagF, psiWitness]
  ring

/-- **Theorem 1 (Rank-≤-1 off-diagonal block)**: if `rank B ≤ 1` with squared singular
value `b₁ ≥ 0`, `E[Ψ(P_c)] ≤ U`, `s₁(R - S) ≥ 0`, `o₁ ≤ 1`, `τ₁ ≥ 0`, then
`Ψ(P) ≤ U`; and if locally aligned (`o₁ = 0`), then `Ψ(P) ≤ U - 2980 b₁`. -/
theorem thm1_rank_one_offdiag_bound
    (psiP expPsiPc b1 s1diff o1 tau1 : ℝ)
    (heq : psiP = expPsiPc + b1 * (-745 * s1diff - 2980 * (1 - o1) - 4032 * tau1))
    (hU : expPsiPc ≤ U_const)
    (hb1 : 0 ≤ b1) (hs1 : 0 ≤ s1diff) (ho1 : o1 ≤ 1) (htau : 0 ≤ tau1) :
    psiP ≤ U_const ∧ (o1 = 0 → psiP ≤ U_const - 2980 * b1) := by
  constructor
  · have hdef : -745 * s1diff - 2980 * (1 - o1) - 4032 * tau1 ≤ 0 := by
      linarith only [hs1, ho1, htau]
    nlinarith only [heq, hU, hb1, hdef]
  · intro ho0
    have hdef : -745 * s1diff - 2980 * (1 - o1) - 4032 * tau1 ≤ -2980 := by
      subst ho0; linarith only [hs1, htau]
    nlinarith only [heq, hU, hb1, hdef]

/-- **Trace-cancellation Cauchy–Schwarz**: if `∑_i √(b_i) t_i = 0` (`Tr B = 0`)
with `b_i ≥ 0` and `o_i = ‖t_i‖² ≤ 1`, then for `r ≥ 1` and `R₀ = ∑_{i ≠ 0} b_i`,
`b_0 o_0 ≤ (r - 1) R₀` and `∑_i b_i o_i ≤ r R₀`. -/
theorem trace_cancellation_cauchy_schwarz
    {r : ℕ} (hr : 1 ≤ r)
    (b : Fin r → ℝ) (t : Fin r → ℂ)
    (hb : ∀ i, 0 ≤ b i)
    (ho : ∀ i, ‖t i‖ ^ 2 ≤ 1)
    (htr : ∑ i : Fin r, (Real.sqrt (b i) : ℂ) * t i = 0) :
    let i0 : Fin r := ⟨0, hr⟩
    let R0 : ℝ := ∑ i ∈ Finset.univ.erase i0, b i
    b i0 * ‖t i0‖ ^ 2 ≤ ((r : ℝ) - 1) * R0 ∧
    ∑ i : Fin r, b i * ‖t i‖ ^ 2 ≤ (r : ℝ) * R0 := by
  intro i0 R0
  have hsplit : (Real.sqrt (b i0) : ℂ) * t i0 =
      -(∑ i ∈ Finset.univ.erase i0, (Real.sqrt (b i) : ℂ) * t i) := by
    have h1 := Finset.add_sum_erase Finset.univ
      (fun i : Fin r => (Real.sqrt (b i) : ℂ) * t i) (Finset.mem_univ i0)
    rw [htr] at h1
    exact eq_neg_of_add_eq_zero_left h1
  have hnorm : ‖(Real.sqrt (b i0) : ℂ) * t i0‖ ≤
      ∑ i ∈ Finset.univ.erase i0, ‖(Real.sqrt (b i) : ℂ) * t i‖ := by
    rw [hsplit, norm_neg]
    exact norm_sum_le _ _
  have hsq_le : ‖(Real.sqrt (b i0) : ℂ) * t i0‖ ^ 2 ≤
      (∑ i ∈ Finset.univ.erase i0, ‖(Real.sqrt (b i) : ℂ) * t i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hcs_raw := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ.erase i0)
    (fun _ : Fin r => (1 : ℝ))
    (fun i : Fin r => ‖(Real.sqrt (b i) : ℂ) * t i‖)
  have hcs : (∑ i ∈ Finset.univ.erase i0, ‖(Real.sqrt (b i) : ℂ) * t i‖) ^ 2 ≤
      ((Finset.univ.erase i0).card : ℝ) *
      ∑ i ∈ Finset.univ.erase i0, ‖(Real.sqrt (b i) : ℂ) * t i‖ ^ 2 := by
    simpa [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using hcs_raw
  have hcard : ((Finset.univ.erase i0).card : ℝ) = (r : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
    rw [Nat.cast_sub hr, Nat.cast_one]
  have hterm : ∀ i : Fin r, ‖(Real.sqrt (b i) : ℂ) * t i‖ ^ 2 = b i * ‖t i‖ ^ 2 := by
    intro i
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (hb i)]
  rw [hterm i0] at hsq_le
  simp_rw [hterm] at hcs
  rw [hcard] at hcs
  have hsum_le : ∑ i ∈ Finset.univ.erase i0, b i * ‖t i‖ ^ 2 ≤ R0 := by
    apply Finset.sum_le_sum
    intro i _
    nlinarith only [hb i, ho i]
  have hfirst : b i0 * ‖t i0‖ ^ 2 ≤ ((r : ℝ) - 1) * R0 := by
    have hr1 : 0 ≤ (r : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
      linarith
    nlinarith only [hsq_le, hcs, hsum_le, hr1]
  refine ⟨hfirst, ?_⟩
  rw [← Finset.add_sum_erase Finset.univ (fun i : Fin r => b i * ‖t i‖ ^ 2) (Finset.mem_univ i0)]
  linarith only [hfirst, hsum_le]

/-- **Eq. (3) coherent surplus bound**: combining Eq. (1), Lemma 1, `s₀(B) = 0`,
and `∑ b_i o_i ≤ r R₀` yields
`Ψ(P) - U ≤ -2980 b + 2580 r R₀ + ∑ b_i N(B_i) - N(B)`. -/
theorem eq3_coherent_surplus_bound
    {r : ℕ} (psiP expPsiPc NB R0 : ℝ)
    (b o N_i psiDelta : Fin r → ℝ)
    (heq1 : psiP = expPsiPc + (-NB) - ∑ i : Fin r, b i * psiDelta i)
    (hU : expPsiPc ≤ U_const)
    (hb : ∀ i, 0 ≤ b i)
    (hL1 : ∀ i, (400 * o i - N_i i) - psiDelta i ≤ -2980 * (1 - o i))
    (hbo : ∑ i : Fin r, b i * o i ≤ (r : ℝ) * R0) :
    psiP - U_const ≤
      -2980 * (∑ i : Fin r, b i) + 2580 * (r : ℝ) * R0 +
      (∑ i : Fin r, b i * N_i i) - NB := by
  have hterm : ∀ i : Fin r,
      b i * (-psiDelta i) ≤ b i * (-2980 + 2580 * o i + N_i i) := by
    intro i
    have hi : -psiDelta i ≤ -2980 + 2580 * o i + N_i i := by
      linarith only [hL1 i]
    exact mul_le_mul_of_nonneg_left hi (hb i)
  have hsum : ∑ i : Fin r, b i * (-psiDelta i) ≤
      ∑ i : Fin r, b i * (-2980 + 2580 * o i + N_i i) :=
    Finset.sum_le_sum (fun i _ => hterm i)
  have hexp : ∑ i : Fin r, b i * (-2980 + 2580 * o i + N_i i) =
      -2980 * (∑ i : Fin r, b i) + 2580 * (∑ i : Fin r, b i * o i) +
      ∑ i : Fin r, b i * N_i i := by
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    congr 1
    · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
  have hneg : -(∑ i : Fin r, b i * psiDelta i) = ∑ i : Fin r, b i * (-psiDelta i) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _; ring
  linarith only [heq1, hU, hsum, hexp, hneg, hbo]

/-- **3-qubit Parseval Gram operator bound `0 ≤ G ≤ 16448 I`**: if `0 ≤ w_σ ≤ 2056`
and the 3-qubit Pauli projections satisfy Parseval `∑_σ ‖∑_i x_i T_{σ,i}‖² = 8 ∑_i x_i²`,
then the real symmetric Gram matrix `G_{ij} = Re ∑_σ w_σ conj(T_{σ,i}) T_{σ,j}`
satisfies `G.PosSemidef` and `(16448 • 1 - G).PosSemidef`. -/
theorem gram_operator_norm_bound_16448
    {ι : Type*} [Fintype ι] {r : ℕ}
    (T : ι → Fin r → ℂ) (w : ι → ℝ)
    (hw_nonneg : ∀ σ, 0 ≤ w σ)
    (hw_le : ∀ σ, w σ ≤ 2056)
    (hParseval : ∀ x : Fin r → ℝ,
      ∑ σ : ι, ‖∑ i : Fin r, (x i : ℂ) * T σ i‖ ^ 2 = 8 * ∑ i : Fin r, (x i) ^ 2) :
    let G : Matrix (Fin r) (Fin r) ℝ :=
      Matrix.of fun i j => (∑ σ : ι, (w σ : ℂ) * star (T σ i) * T σ j).re
    G.PosSemidef ∧ ((16448 : ℝ) • (1 : Matrix (Fin r) (Fin r) ℝ) - G).PosSemidef := by
  intro G
  have hHermG : G.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, G, Matrix.of_apply]
    rw [Complex.re_sum, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro σ _
    have hconj : star ((w σ : ℂ) * star (T σ j) * T σ i) =
        (w σ : ℂ) * star (T σ i) * T σ j := by
      simp only [star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
      ring
    rw [← hconj, Complex.star_def, Complex.conj_re]
  have hquad : ∀ x : Fin r → ℝ,
      star x ⬝ᵥ G.mulVec x = ∑ σ : ι, w σ * ‖∑ i : Fin r, (x i : ℂ) * T σ i‖ ^ 2 := by
    intro x
    simp only [star_trivial, dotProduct, Matrix.mulVec, G, Matrix.of_apply]
    have hstep1 : ∑ i : Fin r, x i * ∑ j : Fin r,
        (∑ σ : ι, (w σ : ℂ) * star (T σ i) * T σ j).re * x j =
        ∑ σ : ι, w σ * (∑ i : Fin r, ∑ j : Fin r,
          (x i : ℂ) * star (T σ i) * ((x j : ℂ) * T σ j)).re := by
      calc
        ∑ i : Fin r, x i * ∑ j : Fin r,
            (∑ σ : ι, (w σ : ℂ) * star (T σ i) * T σ j).re * x j
          = ∑ i : Fin r, ∑ j : Fin r, ∑ σ : ι,
              x i * (((w σ : ℂ) * star (T σ i) * T σ j).re * x j) := by
            apply Finset.sum_congr rfl; intro i _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro j _
            rw [Complex.re_sum, Finset.sum_mul, Finset.mul_sum]
        _ = ∑ i : Fin r, ∑ σ : ι, ∑ j : Fin r,
              x i * (((w σ : ℂ) * star (T σ i) * T σ j).re * x j) :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = ∑ σ : ι, ∑ i : Fin r, ∑ j : Fin r,
              x i * (((w σ : ℂ) * star (T σ i) * T σ j).re * x j) :=
            Finset.sum_comm
        _ = ∑ σ : ι, ∑ i : Fin r, ∑ j : Fin r,
              w σ * ((x i : ℂ) * star (T σ i) * ((x j : ℂ) * T σ j)).re := by
            apply Finset.sum_congr rfl
            intro σ _
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro j _
            simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.star_def, Complex.conj_re, Complex.conj_im]
            ring
        _ = ∑ σ : ι, w σ * (∑ i : Fin r, ∑ j : Fin r,
              (x i : ℂ) * star (T σ i) * ((x j : ℂ) * T σ j)).re := by
            apply Finset.sum_congr rfl
            intro σ _
            rw [Complex.re_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            rw [Complex.re_sum, Finset.mul_sum]
    rw [hstep1]
    apply Finset.sum_congr rfl
    intro σ _
    congr 1
    have hfac : ∑ i : Fin r, ∑ j : Fin r,
        (x i : ℂ) * star (T σ i) * ((x j : ℂ) * T σ j) =
        star (∑ i : Fin r, (x i : ℂ) * T σ i) * (∑ j : Fin r, (x j : ℂ) * T σ j) := by
      rw [star_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp [mul_comm, mul_left_comm]
    rw [hfac, Complex.sq_norm]
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.normSq_apply]
    ring
  constructor
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hHermG, fun x => ?_⟩
    rw [hquad]
    exact Finset.sum_nonneg (fun σ _ => mul_nonneg (hw_nonneg σ) (sq_nonneg _))
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    have hHerm2 : ((16448 : ℝ) • (1 : Matrix (Fin r) (Fin r) ℝ) - G).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, star_trivial, hHermG]
    refine ⟨hHerm2, fun x => ?_⟩
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul, hquad]
    have hxx : star x ⬝ᵥ x = ∑ i : Fin r, (x i) ^ 2 := by
      simp [dotProduct, sq]
    rw [hxx]
    have hle : ∑ σ : ι, w σ * ‖∑ i : Fin r, (x i : ℂ) * T σ i‖ ^ 2 ≤
        ∑ σ : ι, 2056 * ‖∑ i : Fin r, (x i : ℂ) * T σ i‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro σ _
      exact mul_le_mul_of_nonneg_right (hw_le σ) (sq_nonneg _)
    rw [← Finset.mul_sum, hParseval x] at hle
    linarith only [hle]

/-- **Secular equation existence and uniqueness**: for `r ≥ 2` and positive weights
`b_i > 0`, there exists a unique `z > 0` satisfying `∑_i b_i / (b_i + z) = 1`. -/
theorem secular_equation_unique_pos_root
    {r : ℕ} (hr : 2 ≤ r) (b : Fin r → ℝ) (hb : ∀ i, 0 < b i) :
    ∃! z : ℝ, 0 < z ∧ ∑ i : Fin r, b i / (b i + z) = 1 := by
  let f : ℝ → ℝ := fun z => ∑ i : Fin r, b i / (b i + z)
  have hf_strictAnti : ∀ {u v : ℝ}, 0 < u → u < v → f v < f u := by
    intro u v hu huv
    apply Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
    intro i _
    exact div_lt_div_of_pos_left (hb i) (by linarith [hb i]) (by linarith)
  have hne : (Finset.univ : Finset (Fin r)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  obtain ⟨i_min, _, hi_min⟩ := Finset.exists_min_image Finset.univ b hne
  let z0 : ℝ := b i_min / 2
  let z1 : ℝ := ∑ i : Fin r, b i
  have hz0_pos : 0 < z0 := by dsimp [z0]; linarith [hb i_min]
  have hz0_le_z1 : z0 ≤ z1 := by
    have hle : b i_min ≤ z1 :=
      Finset.single_le_sum (fun i _ => le_of_lt (hb i)) (Finset.mem_univ i_min)
    dsimp [z0]; linarith [hb i_min]
  have hfz0 : 1 ≤ f z0 := by
    have hterm : ∀ i : Fin r, (2 / 3 : ℝ) ≤ b i / (b i + z0) := by
      intro i
      have hbi : b i_min ≤ b i := hi_min i (Finset.mem_univ i)
      have hden : 0 < b i + z0 := by linarith [hb i, hz0_pos]
      rw [le_div_iff₀ hden]
      dsimp [z0]
      linarith [hb i, hbi]
    have hsum : ∑ _i : Fin r, (2 / 3 : ℝ) ≤ f z0 :=
      Finset.sum_le_sum (fun i _ => hterm i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hfz1 : f z1 ≤ 1 := by
    have hz1_pos : 0 < z1 :=
      Finset.sum_pos (fun i _ => hb i) hne
    have hterm : ∀ i : Fin r, b i / (b i + z1) ≤ b i / z1 := by
      intro i
      exact div_le_div_of_nonneg_left (le_of_lt (hb i)) hz1_pos (by linarith [hb i])
    have hsum : f z1 ≤ ∑ i : Fin r, b i / z1 :=
      Finset.sum_le_sum (fun i _ => hterm i)
    rw [← Finset.sum_div, div_self (ne_of_gt hz1_pos)] at hsum
    exact hsum
  have hcont_s : ∀ s : Finset (Fin r),
      ContinuousOn (fun z => ∑ i ∈ s, b i / (b i + z)) (Set.Icc z0 z1) := by
    intro s
    refine Finset.induction_on s continuousOn_const (fun a s ha ih => ?_)
    simp_rw [Finset.sum_insert ha]
    exact (continuousOn_const.div (continuousOn_const.add continuousOn_id)
      (fun z hz => ne_of_gt (by dsimp; linarith [hb a, hz.1, hz0_pos]))).add ih
  have hcont : ContinuousOn f (Set.Icc z0 z1) := hcont_s Finset.univ
  have hmem : (1 : ℝ) ∈ Set.Icc (f z1) (f z0) := ⟨hfz1, hfz0⟩
  obtain ⟨z, hz_mem, hfz⟩ := intermediate_value_Icc' hz0_le_z1 hcont hmem
  have hz_pos : 0 < z := lt_of_lt_of_le hz0_pos hz_mem.1
  refine ⟨z, ⟨hz_pos, hfz⟩, ?_⟩
  intro w ⟨hw_pos, hfw⟩
  rcases lt_trichotomy w z with hlt | heq | hgt
  · exfalso; linarith [hf_strictAnti hw_pos hlt]
  · exact heq
  · exfalso; linarith [hf_strictAnti hz_pos hgt]

private lemma psd_trace_mul_nonneg {r : ℕ}
    {A B : Matrix (Fin r) (Fin r) ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace := by
  have hA_quad := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2
  have hB_quad := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hB).2
  let U : Matrix (Fin r) (Fin r) ℝ := hA.isHermitian.eigenvectorUnitary
  let d : Fin r → ℝ := hA.isHermitian.eigenvalues
  have hspec : A = U * Matrix.diagonal d * star U := by
    simpa [U, d, RCLike.ofReal_real_eq_id, Function.comp_id] using hA.isHermitian.spectral_theorem
  have hU_mul : star U * U = 1 := by
    simpa [U] using (Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary)
  have hquad_entry : ∀ (M : Matrix (Fin r) (Fin r) ℝ) (i : Fin r),
      (star U * M * U) i i = star (fun k => U k i) ⬝ᵥ M.mulVec (fun k => U k i) := by
    intro M i
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.conjTranspose_apply, star_trivial,
      dotProduct, Matrix.mulVec]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    ring
  have hd_nonneg : ∀ i : Fin r, 0 ≤ d i := by
    intro i
    have hdiag : star U * A * U = Matrix.diagonal d := by
      calc
        star U * A * U = star U * (U * Matrix.diagonal d * star U) * U := by rw [hspec]
        _ = (star U * U) * Matrix.diagonal d * (star U * U) := by simp [Matrix.mul_assoc]
        _ = Matrix.diagonal d := by rw [hU_mul, Matrix.one_mul, Matrix.mul_one]
    have hdi : d i = (star U * A * U) i i := by rw [hdiag, Matrix.diagonal_apply_eq]
    rw [hdi, hquad_entry]
    exact hA_quad (fun k => U k i)
  have htr_eq : (A * B).trace = ∑ i : Fin r, d i * (star U * B * U) i i := by
    calc
      (A * B).trace = (U * Matrix.diagonal d * star U * B).trace := by rw [hspec]
      _ = (U * (Matrix.diagonal d * (star U * B))).trace := by simp [Matrix.mul_assoc]
      _ = (Matrix.diagonal d * (star U * B) * U).trace := by rw [Matrix.trace_mul_comm]
      _ = (Matrix.diagonal d * (star U * B * U)).trace := by simp [Matrix.mul_assoc]
      _ = ∑ i : Fin r, d i * (star U * B * U) i i := by
        simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [htr_eq]
  apply Finset.sum_nonneg
  intro i _
  refine mul_nonneg (hd_nonneg i) ?_
  rw [hquad_entry]
  exact hB_quad (fun k => U k i)

/-- **Spectral PSD lifting and positive-mass trace bound**: for `b_i > 0`, `z > 0`
with `∑ b_i / (b_i + z) = 1`, let `M = diag(b) - c cᵀ` (`c_i = √b_i`) and
`a_i = √b_i / (b_i + z)`, `S = ∑ a_i² > 0`, `P_+ = M + (z / S) a aᵀ`.
Then `P_+` is positive semidefinite with `Tr(P_+) = z`, and for every real
symmetric `0 ≤ G ≤ C • 1`, `Tr(G M) ≤ C z`. -/
theorem secular_psd_lifting_and_trace_bound
    {r : ℕ} (hr : 1 ≤ r) (b : Fin r → ℝ) (hb : ∀ i, 0 < b i)
    (z C : ℝ) (hz : 0 < z) (hsec : ∑ i : Fin r, b i / (b i + z) = 1)
    (G : Matrix (Fin r) (Fin r) ℝ)
    (hG : G.PosSemidef)
    (hGC : (C • (1 : Matrix (Fin r) (Fin r) ℝ) - G).PosSemidef) :
    let a : Fin r → ℝ := fun i => Real.sqrt (b i) / (b i + z)
    let S : ℝ := ∑ i : Fin r, (a i) ^ 2
    let M : Matrix (Fin r) (Fin r) ℝ :=
      Matrix.of fun i j => (if i = j then b i else 0) - Real.sqrt (b i) * Real.sqrt (b j)
    let Pplus : Matrix (Fin r) (Fin r) ℝ :=
      Matrix.of fun i j => M i j + (z / S) * a i * a j
    Pplus.PosSemidef ∧ Pplus.trace = z ∧ (G * M).trace ≤ C * z := by
  intro a S M Pplus
  have hS_pos : 0 < S := by
    apply Finset.sum_pos
    · intro i _
      exact sq_pos_of_pos (div_pos (Real.sqrt_pos.mpr (hb i)) (by linarith [hb i]))
    · exact Finset.univ_nonempty_iff.mpr ⟨⟨0, hr⟩⟩
  have hHermP : Pplus.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, Pplus, M, Matrix.of_apply]
    by_cases h : i = j
    · subst h; simp only [↓reduceIte]
    · have h' : j ≠ i := Ne.symm h
      simp only [h, h', ↓reduceIte]; ring
  have hMa : ∀ i : Fin r, (M.mulVec a) i = -z * a i := by
    intro i
    simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply]
    have h1 : ∑ j : Fin r,
        ((if i = j then b i else 0) - Real.sqrt (b i) * Real.sqrt (b j)) * a j =
        b i * a i - Real.sqrt (b i) * ∑ j : Fin r, Real.sqrt (b j) * a j := by
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _; ring
    rw [h1]
    have hsum : ∑ j : Fin r, Real.sqrt (b j) * a j = 1 := by
      rw [← hsec]
      apply Finset.sum_congr rfl
      intro j _
      dsimp [a]
      rw [← mul_div_assoc, Real.mul_self_sqrt (le_of_lt (hb j))]
    rw [hsum, mul_one]
    dsimp [a]
    have hden : b i + z ≠ 0 := ne_of_gt (by linarith [hb i])
    field_simp [hden]
    ring
  have hPplus_psd : Pplus.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hHermP, fun v => ?_⟩
    let α : ℝ := (∑ j : Fin r, a j * v j) / S
    let w : Fin r → ℝ := fun i => v i - α * a i
    have haw : ∑ i : Fin r, a i * w i = 0 := by
      simp only [w, mul_sub, Finset.sum_sub_distrib]
      have hmul : ∑ i : Fin r, a i * (α * a i) = α * S := by
        dsimp [S]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _; ring
      rw [hmul]
      dsimp [α]
      field_simp [ne_of_gt hS_pos]
      ring
    have hquad_eq : star v ⬝ᵥ Pplus.mulVec v =
        (∑ i : Fin r, b i * (w i) ^ 2) - (∑ i : Fin r, Real.sqrt (b i) * w i) ^ 2 := by
      have hv_eq : ∀ i, v i = w i + α * a i := fun i => by dsimp [w]; ring
      have hP_quad : star v ⬝ᵥ Pplus.mulVec v =
          (star v ⬝ᵥ M.mulVec v) + (z / S) * (∑ i : Fin r, a i * v i) ^ 2 := by
        simp only [star_trivial, dotProduct, Matrix.mulVec, Pplus, Matrix.of_apply]
        have : ∑ i : Fin r, v i * ∑ j : Fin r, (M i j + z / S * a i * a j) * v j =
            (∑ i : Fin r, v i * ∑ j : Fin r, M i j * v j) +
            (z / S) * (∑ i : Fin r, a i * v i) ^ 2 := by
          simp_rw [add_mul, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
          congr 1
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _; ring
        exact this
      rw [hP_quad]
      have hM_quad : star v ⬝ᵥ M.mulVec v =
          (∑ i : Fin r, b i * (w i) ^ 2) - (∑ i : Fin r, Real.sqrt (b i) * w i) ^ 2 -
          z * α ^ 2 * S := by
        have hM_sym : ∀ u₁ u₂ : Fin r → ℝ,
            u₁ ⬝ᵥ M.mulVec u₂ = u₂ ⬝ᵥ M.mulVec u₁ := by
          intro u₁ u₂
          simp only [dotProduct, Matrix.mulVec, M, Matrix.of_apply]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro j _
          apply Finset.sum_congr rfl
          intro i _
          by_cases h : i = j
          · subst h; simp only [↓reduceIte]; ring
          · have h' : j ≠ i := Ne.symm h
            simp only [h, h', ↓reduceIte]; ring
        have hdecomp : star v ⬝ᵥ M.mulVec v =
            (w ⬝ᵥ M.mulVec w) + 2 * α * (w ⬝ᵥ M.mulVec a) + α ^ 2 * (a ⬝ᵥ M.mulVec a) := by
          have hv_add : v = w + α • a := by ext i; exact hv_eq i
          simp only [star_trivial]
          rw [hv_add, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
            add_dotProduct, dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul,
            smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hM_sym a w]
          ring
        rw [hdecomp]
        have hwa : w ⬝ᵥ M.mulVec a = 0 := by
          simp only [dotProduct, hMa]
          have : ∑ i : Fin r, w i * (-z * a i) = -z * ∑ i : Fin r, a i * w i := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
          rw [this, haw, mul_zero]
        have haa : a ⬝ᵥ M.mulVec a = -z * S := by
          simp only [dotProduct, hMa, S]
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
        have hww : w ⬝ᵥ M.mulVec w =
            (∑ i : Fin r, b i * (w i) ^ 2) - (∑ i : Fin r, Real.sqrt (b i) * w i) ^ 2 := by
          simp only [dotProduct, Matrix.mulVec, M, Matrix.of_apply]
          simp_rw [sub_mul, Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib]
          congr 1
          · apply Finset.sum_congr rfl
            intro i _
            simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
            ring
          · rw [sq, Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _; ring
        rw [hwa, haa, hww]
        ring
      rw [hM_quad]
      have hαS : (z / S) * (∑ i : Fin r, a i * v i) ^ 2 = z * α ^ 2 * S := by
        dsimp [α]
        field_simp [ne_of_gt hS_pos]
      linarith only [hαS]
    rw [hquad_eq]
    have hshift : ∑ i : Fin r, Real.sqrt (b i) * w i =
        ∑ i : Fin r, (Real.sqrt (b i) * w i) * (b i / (b i + z)) := by
      have hzero : z * ∑ i : Fin r, a i * w i = 0 := by rw [haw, mul_zero]
      rw [← sub_zero (∑ i : Fin r, Real.sqrt (b i) * w i), ← hzero, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [a]
      have hden : b i + z ≠ 0 := ne_of_gt (by linarith [hb i])
      field_simp [hden]
      ring
    rw [hshift]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : Fin r => Real.sqrt (b i) * w i)
      (fun i : Fin r => b i / (b i + z))
    have hsq1 : ∑ i : Fin r, (Real.sqrt (b i) * w i) ^ 2 = ∑ i : Fin r, b i * (w i) ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_pow, Real.sq_sqrt (le_of_lt (hb i))]
    have hsq2 : ∑ i : Fin r, (b i / (b i + z)) ^ 2 ≤ 1 := by
      rw [← hsec]
      apply Finset.sum_le_sum
      intro i _
      have h0 : 0 ≤ b i / (b i + z) := le_of_lt (div_pos (hb i) (by linarith [hb i]))
      have h1 : b i / (b i + z) ≤ 1 := (div_le_one (by linarith [hb i])).mpr (by linarith)
      nlinarith only [h0, h1]
    have hnonneg : 0 ≤ ∑ i : Fin r, b i * (w i) ^ 2 :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (le_of_lt (hb i)) (sq_nonneg _))
    rw [hsq1] at hcs
    nlinarith only [hcs, hsq2, hnonneg]
  have htrP : Pplus.trace = z := by
    simp only [Matrix.trace, Matrix.diag, Pplus, M, Matrix.of_apply, ↓reduceIte]
    have h1 : ∀ i : Fin r,
        b i - Real.sqrt (b i) * Real.sqrt (b i) + z / S * a i * a i =
        (z / S) * (a i) ^ 2 := by
      intro i
      rw [Real.mul_self_sqrt (le_of_lt (hb i))]
      ring
    simp_rw [h1, ← Finset.mul_sum]
    change (z / S) * S = z
    exact div_mul_cancel₀ z (ne_of_gt hS_pos)
  refine ⟨hPplus_psd, htrP, ?_⟩
  let E : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i j => (z / S) * a i * a j
  have hE_psd : E.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x => ?_⟩
    · ext i j; simp [E]; ring
    · have : star x ⬝ᵥ E.mulVec x = (z / S) * (∑ i : Fin r, a i * x i) ^ 2 := by
        simp only [star_trivial, dotProduct, Matrix.mulVec, E, Matrix.of_apply]
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _; ring
      rw [this]
      exact mul_nonneg (le_of_lt (div_pos hz hS_pos)) (sq_nonneg _)
  have hsplitP : Pplus = M + E := by
    ext i j; simp [Pplus, E]
  have hGE : 0 ≤ (G * E).trace := psd_trace_mul_nonneg hG hE_psd
  have hCGP : 0 ≤ ((C • (1 : Matrix (Fin r) (Fin r) ℝ) - G) * Pplus).trace :=
    psd_trace_mul_nonneg hGC hPplus_psd
  have htr1 : (G * Pplus).trace = (G * M).trace + (G * E).trace := by
    rw [hsplitP, Matrix.mul_add, Matrix.trace_add]
  have htr2 : ((C • (1 : Matrix (Fin r) (Fin r) ℝ) - G) * Pplus).trace =
      C * Pplus.trace - (G * Pplus).trace := by
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
      smul_eq_mul]
  rw [htrP] at htr2
  linarith only [hGE, hCGP, htr1, htr2]

/-- **Concavity quadratic bound on the secular root**: for `2 ≤ r ≤ 5`, `b_i > 0`,
`b₁ = b 0`, `R₀ = ∑_{i ≠ 0} b_i`, `x = R₀ / b₁`, `y = z / b₁ > 0` with
`∑_i b_i / (b_i + z) = 1`, we have `1 ≤ 1/(1+y) + x/(x/4 + y)` and
`y² - (3/4) x y - x ≤ 0`. -/
theorem secular_concavity_quadratic_bound
    {r : ℕ} (hr2 : 2 ≤ r) (hr5 : r ≤ 5)
    (b : Fin r → ℝ) (hb : ∀ i, 0 < b i)
    (z : ℝ) (hz : 0 < z) (hsec : ∑ i : Fin r, b i / (b i + z) = 1) :
    let i0 : Fin r := ⟨0, by omega⟩
    let R0 : ℝ := ∑ i ∈ Finset.univ.erase i0, b i
    let x : ℝ := R0 / b i0
    let y : ℝ := z / b i0
    1 ≤ 1 / (1 + y) + x / (x / 4 + y) ∧ y ^ 2 - (3 / 4 : ℝ) * x * y - x ≤ 0 := by
  intro i0 R0 x y
  have hb0 : 0 < b i0 := hb i0
  have hy_pos : 0 < y := div_pos hz hb0
  let s : Finset (Fin r) := Finset.univ.erase i0
  have hs_card : s.card = r - 1 := by
    simp [s, Finset.card_erase_of_mem (Finset.mem_univ i0)]
  have hm_pos : (0 : ℝ) < (s.card : ℝ) := by
    rw [hs_card]; have : (1 : ℕ) ≤ r - 1 := by omega
    exact_mod_cast (by omega : 0 < r - 1)
  have hm_le4 : (s.card : ℝ) ≤ 4 := by
    rw [hs_card]; exact_mod_cast (by omega : r - 1 ≤ 4)
  have hR0_pos : 0 < R0 := by
    apply Finset.sum_pos (fun i _ => hb i)
    exact Finset.card_pos.mp (by rw [hs_card]; omega)
  have hx_pos : 0 < x := div_pos hR0_pos hb0
  -- Cauchy–Schwarz: (∑_{i ∈ s} (b_i + z)) * (∑_{i ∈ s} 1/(b_i + z)) ≥ (s.card)²
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun i : Fin r => Real.sqrt (b i + z))
    (fun i : Fin r => 1 / Real.sqrt (b i + z))
  have hlhs : ∑ i ∈ s, Real.sqrt (b i + z) * (1 / Real.sqrt (b i + z)) = (s.card : ℝ) := by
    have : ∀ i ∈ s, Real.sqrt (b i + z) * (1 / Real.sqrt (b i + z)) = 1 := by
      intro i _
      have hpos : 0 < Real.sqrt (b i + z) := Real.sqrt_pos.mpr (by linarith [hb i])
      field_simp [ne_of_gt hpos]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hrhs1 : ∑ i ∈ s, (Real.sqrt (b i + z)) ^ 2 = R0 + (s.card : ℝ) * z := by
    have : ∀ i ∈ s, (Real.sqrt (b i + z)) ^ 2 = b i + z := fun i _ =>
      Real.sq_sqrt (le_of_lt (by linarith [hb i]))
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hrhs2 : ∑ i ∈ s, (1 / Real.sqrt (b i + z)) ^ 2 = ∑ i ∈ s, 1 / (b i + z) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [one_div, inv_pow, Real.sq_sqrt (le_of_lt (by linarith [hb i])), one_div]
  rw [hlhs, hrhs1, hrhs2] at hcs
  have hinv_ge : (s.card : ℝ) ^ 2 / (R0 + (s.card : ℝ) * z) ≤ ∑ i ∈ s, 1 / (b i + z) := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hcs]
  have htail_eq : ∑ i ∈ s, b i / (b i + z) = (s.card : ℝ) - z * ∑ i ∈ s, 1 / (b i + z) := by
    rw [Finset.mul_sum]
    have : (s.card : ℝ) = ∑ _i ∈ s, (1 : ℝ) := by simp
    rw [this, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hden : b i + z ≠ 0 := ne_of_gt (by linarith [hb i])
    field_simp [hden]
    ring
  have htail_le : ∑ i ∈ s, b i / (b i + z) ≤ R0 / (R0 / 4 + z) := by
    have hstep1 : (s.card : ℝ) - z * ∑ i ∈ s, 1 / (b i + z) ≤
        (s.card : ℝ) - z * ((s.card : ℝ) ^ 2 / (R0 + (s.card : ℝ) * z)) := by
      nlinarith only [hz, hinv_ge]
    have hstep2 : (s.card : ℝ) - z * ((s.card : ℝ) ^ 2 / (R0 + (s.card : ℝ) * z)) =
        ((s.card : ℝ) * R0) / (R0 + (s.card : ℝ) * z) := by
      have hden : R0 + (s.card : ℝ) * z ≠ 0 := ne_of_gt (by positivity)
      field_simp [hden]
      ring
    have hstep3 : ((s.card : ℝ) * R0) / (R0 + (s.card : ℝ) * z) ≤ R0 / (R0 / 4 + z) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hdiff : (s.card : ℝ) * R0 * (R0 / 4 + z) - R0 * (R0 + (s.card : ℝ) * z) =
          R0 ^ 2 * ((s.card : ℝ) / 4 - 1) := by ring
      nlinarith only [hdiff, sq_nonneg R0, hm_le4]
    linarith only [htail_eq, hstep1, hstep2, hstep3]
  have hsec_split : b i0 / (b i0 + z) + ∑ i ∈ s, b i / (b i + z) = 1 := by
    simpa [s] using (Finset.add_sum_erase Finset.univ (fun i : Fin r => b i / (b i + z))
      (Finset.mem_univ i0)).trans hsec
  have hterm0 : b i0 / (b i0 + z) = 1 / (1 + y) := by
    dsimp [y]
    have hb0' : b i0 ≠ 0 := ne_of_gt hb0
    have hden : b i0 + z ≠ 0 := ne_of_gt (by linarith)
    field_simp [hb0', hden]
  have hterm1 : R0 / (R0 / 4 + z) = x / (x / 4 + y) := by
    dsimp [x, y]
    have hb0' : b i0 ≠ 0 := ne_of_gt hb0
    have hden : R0 / 4 + z ≠ 0 := ne_of_gt (by positivity)
    field_simp [hb0', hden]
  have hineq1 : 1 ≤ 1 / (1 + y) + x / (x / 4 + y) := by
    linarith only [hsec_split, htail_le, hterm0, hterm1]
  refine ⟨hineq1, ?_⟩
  have h1y : 0 < 1 + y := by linarith
  have hxy : 0 < x / 4 + y := by positivity
  have hmul : (1 + y) * (x / 4 + y) ≤
      (1 / (1 + y) + x / (x / 4 + y)) * ((1 + y) * (x / 4 + y)) := by
    simpa [one_mul] using mul_le_mul_of_nonneg_right hineq1 (le_of_lt (mul_pos h1y hxy))
  have hsimp : (1 / (1 + y) + x / (x / 4 + y)) * ((1 + y) * (x / 4 + y)) =
      (x / 4 + y) + x * (1 + y) := by
    field_simp [ne_of_gt h1y, ne_of_gt hxy]
  linarith only [hmul, hsimp]

/-- **Exact `x ≤ 1/41` threshold**: if `0 ≤ x ≤ 1/41` and `y > 0` satisfies
`y² - (3/4) x y - x ≤ 0`, then `-2980 + 9920 x + 16448 y ≤ -14`. -/
theorem dominant_angle_threshold_41 (x y : ℝ)
    (hx0 : 0 ≤ x) (hx : x ≤ 1 / 41) (hy : 0 < y)
    (hquad : y ^ 2 - (3 / 4 : ℝ) * x * y - x ≤ 0) :
    -2980 + 9920 * x + 16448 * y ≤ -14 := by
  let q : ℝ := (2980 - 14 - 9920 / 41) / 16448
  have hq_pos : 0 < q := by dsimp [q]; norm_num
  have hq_quad : 0 < q ^ 2 - (3 / 4 : ℝ) * (1 / 41) * q - 1 / 41 := by
    dsimp [q]; norm_num
  have hq_x : 0 < q ^ 2 - (3 / 4 : ℝ) * x * q - x := by
    nlinarith only [hq_quad, hq_pos, hx]
  have hy_lt_q : y < q := by
    by_contra hge
    push Not at hge
    have hsum_pos : 0 < y + q - (3 / 4 : ℝ) * x := by
      have : (3 / 4 : ℝ) * x < q := by dsimp [q]; linarith
      linarith
    have hdiff : (y ^ 2 - (3 / 4 : ℝ) * x * y - x) - (q ^ 2 - (3 / 4 : ℝ) * x * q - x) =
        (y - q) * (y + q - (3 / 4 : ℝ) * x) := by ring
    have hprod : 0 ≤ (y - q) * (y + q - (3 / 4 : ℝ) * x) :=
      mul_nonneg (by linarith only [hge]) (le_of_lt hsum_pos)
    linarith only [hdiff, hprod, hquad, hq_x]
  dsimp [q] at hy_lt_q
  linarith [hx, hy_lt_q]

/-- **Theorem 2 (Dominant-angle exclusion)**: in any locally aligned basis (`Tr B = 0`)
with `2 ≤ r ≤ 5` mixed angles `b_i > 0`, `R₀ = ∑_{i ≠ 0} b_i ≤ b_0 / 41`,
`E[Ψ(P_c)] ≤ U`, `0 ≤ G ≤ 16448 I`, and Eq. (3) surplus, we have `Ψ(P) ≤ U - 14 b_0`. -/
theorem thm2_dominant_angle_exclusion
    {r : ℕ} (hr2 : 2 ≤ r) (hr5 : r ≤ 5)
    (psiP expPsiPc NB : ℝ)
    (b o N_i psiDelta : Fin r → ℝ)
    (hb : ∀ i, 0 < b i)
    (heq1 : psiP = expPsiPc + (-NB) - ∑ i : Fin r, b i * psiDelta i)
    (hU : expPsiPc ≤ U_const)
    (hL1 : ∀ i, (400 * o i - N_i i) - psiDelta i ≤ -2980 * (1 - o i))
    (hbo : ∑ i : Fin r, b i * o i ≤ (r : ℝ) * ∑ i ∈ Finset.univ.erase ⟨0, by omega⟩, b i)
    (G : Matrix (Fin r) (Fin r) ℝ)
    (hG : G.PosSemidef)
    (hGC : ((16448 : ℝ) • (1 : Matrix (Fin r) (Fin r) ℝ) - G).PosSemidef)
    (hGM : (∑ i : Fin r, b i * N_i i) - NB =
      (G * Matrix.of fun i j =>
        (if i = j then b i else 0) - Real.sqrt (b i) * Real.sqrt (b j)).trace)
    (hR0 : ∑ i ∈ Finset.univ.erase ⟨0, by omega⟩, b i ≤ b ⟨0, by omega⟩ / 41) :
    psiP ≤ U_const - 14 * b ⟨0, by omega⟩ := by
  let i0 : Fin r := ⟨0, by omega⟩
  let R0 : ℝ := ∑ i ∈ Finset.univ.erase i0, b i
  have hb0 : 0 < b i0 := hb i0
  have hR0_nonneg : 0 ≤ R0 := Finset.sum_nonneg (fun i _ => le_of_lt (hb i))
  have heq3 := eq3_coherent_surplus_bound psiP expPsiPc NB R0 b o N_i psiDelta
    heq1 hU (fun i => le_of_lt (hb i)) hL1 hbo
  obtain ⟨z, ⟨hz_pos, hsec⟩, _⟩ := secular_equation_unique_pos_root hr2 b hb
  obtain ⟨_, _, htr_le⟩ := secular_psd_lifting_and_trace_bound (by omega : 1 ≤ r) b hb
    z 16448 hz_pos hsec G hG hGC
  obtain ⟨_, hquad⟩ := secular_concavity_quadratic_bound hr2 hr5 b hb z hz_pos hsec
  let x : ℝ := R0 / b i0
  let y : ℝ := z / b i0
  have hx0 : 0 ≤ x := div_nonneg hR0_nonneg (le_of_lt hb0)
  have hx41 : x ≤ 1 / 41 := by
    dsimp [x]
    rw [div_le_iff₀ hb0]
    linarith only [hR0]
  have hy0 : 0 < y := div_pos hz_pos hb0
  have hthresh := dominant_angle_threshold_41 x y hx0 hx41 hy0 hquad
  have hsum_b : ∑ i : Fin r, b i = b i0 + R0 := by
    simp [R0]
  have hr_real : (r : ℝ) ≤ 5 := by exact_mod_cast hr5
  have hlin : -2980 * (b i0 + R0) + 2580 * (r : ℝ) * R0 + 16448 * z ≤
      b i0 * (-2980 + 9920 * x + 16448 * y) := by
    have hbx : b i0 * x = R0 := mul_div_cancel₀ R0 (ne_of_gt hb0)
    have hby : b i0 * y = z := mul_div_cancel₀ z (ne_of_gt hb0)
    have hrR0 : 2580 * (r : ℝ) * R0 ≤ 2580 * 5 * R0 := by
      nlinarith only [hr_real, hR0_nonneg]
    linarith only [hbx, hby, hrR0]
  have hmul_thresh : b i0 * (-2980 + 9920 * x + 16448 * y) ≤ -14 * b i0 := by
    nlinarith only [hb0, hthresh]
  rw [hsum_b] at heq3
  linarith only [heq3, hGM, htr_le, hlin, hmul_thresh]

private lemma psiStar_strictMono_Ioo {a b : ℝ}
    (ha : (1 / 4 : ℝ) < a) (hab : a < b) (hb : b < 3 / 4) :
    psiStar a < psiStar b := by
  have h1 : a ^ 3 * (1 - a) < b ^ 3 * (1 - b) := by
    have hid : b ^ 3 * (1 - b) - a ^ 3 * (1 - a) =
        (b - a) * ((b ^ 2 + b * a + a ^ 2) * (1 - b) - a ^ 3) := by ring
    have hsq : 3 * a ^ 2 < b ^ 2 + b * a + a ^ 2 := by nlinarith
    have h1mb : (1 / 4 : ℝ) < 1 - b := by linarith
    have ha_sq_pos : 0 < a ^ 2 := sq_pos_of_pos (by linarith)
    have hprod : 3 * a ^ 2 * (1 / 4 : ℝ) < (b ^ 2 + b * a + a ^ 2) * (1 - b) := by nlinarith
    have ha_lt34 : a < 3 / 4 := lt_trans hab hb
    have h34 : a ^ 3 < 3 * a ^ 2 * (1 / 4 : ℝ) := by
      have : 3 * a ^ 2 * (1 / 4 : ℝ) - a ^ 3 = a ^ 2 * (3 / 4 - a) := by ring
      nlinarith
    have hfac : 0 < (b ^ 2 + b * a + a ^ 2) * (1 - b) - a ^ 3 := by linarith
    nlinarith
  have h3 : b * (1 - b) ^ 3 < a * (1 - a) ^ 3 := by
    have hid : a * (1 - a) ^ 3 - b * (1 - b) ^ 3 =
        (b - a) * (a * ((1 - a) ^ 2 + (1 - a) * (1 - b) + (1 - b) ^ 2) - (1 - b) ^ 3) := by ring
    have h1mb_pos : 0 < 1 - b := by linarith
    have h1mb_lt : 1 - b < 1 - a := by linarith
    have hsq : 3 * (1 - b) ^ 2 < (1 - a) ^ 2 + (1 - a) * (1 - b) + (1 - b) ^ 2 := by nlinarith
    have hprod : a * (3 * (1 - b) ^ 2) <
        a * ((1 - a) ^ 2 + (1 - a) * (1 - b) + (1 - b) ^ 2) := by nlinarith
    have h1mb_sq_pos : 0 < (1 - b) ^ 2 := sq_pos_of_pos h1mb_pos
    have h34 : (1 - b) ^ 3 < a * (3 * (1 - b) ^ 2) := by
      have : a * (3 * (1 - b) ^ 2) - (1 - b) ^ 3 = (1 - b) ^ 2 * (3 * a + b - 1) := by ring
      nlinarith
    have hfac : 0 < a * ((1 - a) ^ 2 + (1 - a) * (1 - b) + (1 - b) ^ 2) - (1 - b) ^ 3 := by
      linarith
    nlinarith
  have h4 : (1 - b) ^ 4 < (1 - a) ^ 4 :=
    pow_lt_pow_left₀ (by linarith) (by linarith) (by norm_num)
  simp only [psiStar]
  linarith

/-- **Corollary (Bell-boundary ensemble weight bounds)**: at the four-copy Bell target
`f = 5^{1/4} / 2`, we have `74767439 / 10^8 < f < 74767440 / 10^8`,
`Ψ*(f) > U + (9/196)(V - U)`, and `Ψ*(f) > U + (3/16)(2700 - U) + (1/26)(V - U)`.
Consequently, any saturating ensemble has `p_G > 9/196` and `p_{G,double} > 1/26`. -/
theorem cor_bell_boundary_weights
    (f pG w pGd : ℝ)
    (hf_pos : 0 < f) (hf_eq : (2 * f) ^ 4 = 5)
    (hEns1 : psiStar f ≤ U_const + pG * (V_const - U_const))
    (hw : w ≤ 3 / 16)
    (hEns2 : psiStar f ≤ U_const + w * (starBound - U_const) + pGd * (V_const - U_const)) :
    (74767439 / 100000000 : ℝ) < f ∧
    f < (74767440 / 100000000 : ℝ) ∧
    U_const + (9 / 196 : ℝ) * (V_const - U_const) < psiStar f ∧
    U_const + (3 / 16 : ℝ) * (starBound - U_const) + (1 / 26 : ℝ) * (V_const - U_const) <
      psiStar f ∧
    (9 / 196 : ℝ) < pG ∧
    (1 / 26 : ℝ) < pGd := by
  let f0 : ℝ := 74767439 / 100000000
  let f1 : ℝ := 74767440 / 100000000
  have hf0_lt : f0 < f := by
    by_contra hle
    push Not at hle
    have hpow : (2 * f) ^ 4 ≤ (2 * f0) ^ 4 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 4
    have hnum : (2 * f0) ^ 4 < (5 : ℝ) := by dsimp [f0]; norm_num
    linarith
  have hf_lt_f1 : f < f1 := by
    by_contra hge
    push Not at hge
    have hpow : (2 * f1) ^ 4 ≤ (2 * f) ^ 4 :=
      pow_le_pow_left₀ (by dsimp [f1]; norm_num) (by linarith) 4
    have hnum : (5 : ℝ) < (2 * f1) ^ 4 := by dsimp [f1]; norm_num
    linarith
  have hmono : psiStar f0 < psiStar f :=
    psiStar_strictMono_Ioo (by dsimp [f0]; norm_num) hf0_lt
      (lt_trans hf_lt_f1 (by dsimp [f1]; norm_num))
  have hnum1 : U_const + (9 / 196 : ℝ) * (V_const - U_const) < psiStar f0 := by
    dsimp [U_const, V_const, psiStar, f0]; norm_num
  have hnum2 :
      U_const + (3 / 16 : ℝ) * (starBound - U_const) + (1 / 26 : ℝ) * (V_const - U_const) <
        psiStar f0 := by
    dsimp [U_const, V_const, starBound, psiStar, f0]; norm_num
  have hpsi1 : U_const + (9 / 196 : ℝ) * (V_const - U_const) < psiStar f :=
    lt_trans hnum1 hmono
  have hpsi2 :
      U_const + (3 / 16 : ℝ) * (starBound - U_const) + (1 / 26 : ℝ) * (V_const - U_const) <
        psiStar f :=
    lt_trans hnum2 hmono
  have hVU : 0 < V_const - U_const := by dsimp [U_const, V_const]; norm_num
  have hSU : 0 < starBound - U_const := by dsimp [U_const, starBound]; norm_num
  have hpG : (9 / 196 : ℝ) < pG := by nlinarith only [hpsi1, hEns1, hVU]
  have hpGd : (1 / 26 : ℝ) < pGd := by nlinarith only [hpsi2, hEns2, hw, hSU, hVU]
  exact ⟨hf0_lt, hf_lt_f1, hpsi1, hpsi2, hpG, hpGd⟩

end

end IsotropicZeroErrorSchmidt.PrincipalAngleRigidity
