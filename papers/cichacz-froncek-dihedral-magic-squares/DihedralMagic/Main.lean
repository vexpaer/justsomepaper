import DihedralMagic.Group
import DihedralMagic.Necessity
import DihedralMagic.Base4
import DihedralMagic.Blocks
import DihedralMagic.Core6
import DihedralMagic.Core8
import DihedralMagic.Bordering

/-!
# Main Theorems: Complete Resolution of Cichacz–Froncek Problems 1.3 and 1.4

We assemble the `4 × 4` base square (`Base4`), the symbolic `6 × 6` and `8 × 8` cores
(`Core6`, `Core8`), and the concentric-ring bordering engine (`Bordering`) into a single
unconditional existence theorem:

For every even `n ≥ 4` and `2 * l = n * n`, there exists a linearly `D_l`-magic square
`LMS_{D_l}(n)` with magic constant `μ = r^0`.

Combined with `Necessity.sms_necessity`, this yields the complete characterization:
for every `n ≥ 1` and `2 * l = n * n`, a dihedral square of order `n` over `D_l` exists
in any of the four classes `SMS`, `LSMS`, `MS`, `LMS` if and only if `n` is even and `n ≥ 4`.
In particular, Problems 1.3 and 1.4 of Cichacz & Froncek (Discrete Math. 350(2), 2027, 115447;
restated in Cichacz, Utilitas Math. 129, 2026, 481–491) are completely resolved.
-/

namespace DihedralMagic

open Dihedral

/-! ## Generic Concentric-Ring Iteration Engine -/

/-- Cumulative number of `R`-quadruples (and equally `S`-quadruples) used by the first `k`
    concentric rings around a core of block-size `m0`. -/
def ringOff (m0 k : Nat) : Nat := 2 * k * (m0 + k)

theorem ringOff_zero (m0 : Nat) : ringOff m0 0 = 0 := by unfold ringOff; simp

theorem ringOff_succ (m0 k : Nat) :
    ringOff m0 (k + 1) = ringOff m0 k + (2 * (m0 + 2 * k) + 2) := by
  unfold ringOff
  have h1 : (k + 1) * (m0 + (k + 1)) = k * (m0 + k) + (m0 + 2 * k + 1) := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega
  have h2 : 2 * (k + 1) * (m0 + (k + 1)) = 2 * ((k + 1) * (m0 + (k + 1))) := Nat.mul_assoc 2 _ _
  have h3 : 2 * k * (m0 + k) = 2 * (k * (m0 + k)) := Nat.mul_assoc 2 _ _
  omega

/-- Iteratively wrap `k` concentric rings around a `(2 * m0) × (2 * m0)` core. -/
def iterRings {half m0 : Nat} (hl : 0 < 2 * half) (hm0 : 3 ≤ m0)
    (base : Fin (2 * m0) → Fin (2 * m0) → Dihedral (2 * half))
    (rStartFn sStartFn : Nat → Nat) :
    (k : Nat) → Fin (2 * (m0 + 2 * k)) → Fin (2 * (m0 + 2 * k)) → Dihedral (2 * half)
  | 0 => base
  | k + 1 =>
    addRing hl (by omega : 3 ≤ m0 + 2 * k)
      (iterRings hl hm0 base rStartFn sStartFn k)
      (fun idx => rStartFn (ringOff m0 k + idx.val))
      (fun idx => sStartFn (ringOff m0 k + idx.val))

/-- Elements covered after `k` concentric rings around `inBase`. -/
def inIter (half m0 : Nat) (inBase : Dihedral (2 * half) → Prop)
    (rStartFn sStartFn : Nat → Nat) (k : Nat) (g : Dihedral (2 * half)) : Prop :=
  inBase g ∨ ∃ q, q < ringOff m0 k ∧
    (inRQuad half (rStartFn q) g ∨ inSQuad (2 * half) (sStartFn q) g)

/-- Row, column, and diagonal magic products are preserved by `iterRings`. -/
theorem iterRings_magic {half m0 : Nat} (hl : 0 < 2 * half) (hm0 : 3 ≤ m0)
    (base : Fin (2 * m0) → Fin (2 * m0) → Dihedral (2 * half))
    (rStartFn sStartFn : Nat → Nat)
    (hRows : ∀ i, listProd hl (rowList base i) = one hl)
    (hCols : ∀ j, listProd hl (colListBT base j) = one hl)
    (hMain : listProd hl (mainDiagList base) = one hl)
    (hAnti : listProd hl (antiDiagList base) = one hl) (k : Nat) :
    (∀ i, listProd hl (rowList (iterRings hl hm0 base rStartFn sStartFn k) i) = one hl) ∧
    (∀ j, listProd hl (colListBT (iterRings hl hm0 base rStartFn sStartFn k) j) = one hl) ∧
    listProd hl (mainDiagList (iterRings hl hm0 base rStartFn sStartFn k)) = one hl ∧
    listProd hl (antiDiagList (iterRings hl hm0 base rStartFn sStartFn k)) = one hl := by
  induction k with
  | zero => exact ⟨hRows, hCols, hMain, hAnti⟩
  | succ k ih =>
    rcases ih with ⟨ihR, ihC, ihM, ihA⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact addRing_rows hl (by omega) _ ihR _ _
    · exact addRing_cols hl (by omega) _ ihC _ _
    · exact addRing_mainDiag hl (by omega) _ ihM _ _
    · exact addRing_antiDiag hl (by omega) _ ihA _ _

/-- Bijectivity onto `inIter` is preserved by `iterRings` for all `k ≤ K`. -/
theorem iterRings_bij {half m0 K : Nat} (hl : 0 < 2 * half) (hm0 : 3 ≤ m0)
    (base : Fin (2 * m0) → Fin (2 * m0) → Dihedral (2 * half))
    (inBase : Dihedral (2 * half) → Prop)
    (hBaseBij : ArrayBijOn (2 * m0) (2 * half) base inBase)
    (rStartFn sStartFn : Nat → Nat)
    (hrBnd : ∀ q, q < ringOff m0 K → 1 ≤ rStartFn q ∧ rStartFn q + 1 < half)
    (hsBnd : ∀ q, q < ringOff m0 K → sStartFn q + 3 < 2 * half)
    (hDisjBaseR : ∀ q, q < ringOff m0 K → ∀ g, inBase g → ¬ inRQuad half (rStartFn q) g)
    (hDisjBaseS : ∀ q, q < ringOff m0 K → ∀ g, inBase g → ¬ inSQuad (2 * half) (sStartFn q) g)
    (hDisjR : ∀ q1 q2, q1 < ringOff m0 K → q2 < ringOff m0 K → ∀ g,
        inRQuad half (rStartFn q1) g → inRQuad half (rStartFn q2) g → q1 = q2)
    (hDisjS : ∀ q1 q2, q1 < ringOff m0 K → q2 < ringOff m0 K → ∀ g,
        inSQuad (2 * half) (sStartFn q1) g → inSQuad (2 * half) (sStartFn q2) g → q1 = q2)
    (k : Nat) (hk : k ≤ K) :
    ArrayBijOn (2 * (m0 + 2 * k)) (2 * half)
      (iterRings hl hm0 base rStartFn sStartFn k)
      (inIter half m0 inBase rStartFn sStartFn k) := by
  have hOffMono : ∀ a b, a ≤ b → ringOff m0 a ≤ ringOff m0 b := by
    intro a b hab
    unfold ringOff
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 hab) (Nat.add_le_add_left hab m0)
  induction k with
  | zero =>
    refine ⟨?_, hBaseBij.2.1, ?_⟩
    · intro i j; exact Or.inl (hBaseBij.1 i j)
    · intro g hg
      rcases hg with hb | ⟨q, hq, _⟩
      · exact hBaseBij.2.2 g hb
      · rw [ringOff_zero] at hq; omega
  | succ k ih =>
    have hk_le : k ≤ K := by omega
    have hOffSuccLe : ringOff m0 (k + 1) ≤ ringOff m0 K := hOffMono (k + 1) K hk
    have hStep := addRing_bij hl (by omega : 3 ≤ m0 + 2 * k)
      (iterRings hl hm0 base rStartFn sStartFn k)
      (inIter half m0 inBase rStartFn sStartFn k)
      (ih hk_le)
      (fun idx => rStartFn (ringOff m0 k + idx.val))
      (fun idx => sStartFn (ringOff m0 k + idx.val))
      (fun idx => hrBnd (ringOff m0 k + idx.val) (by rw [ringOff_succ] at hOffSuccLe; omega))
      (fun idx => hsBnd (ringOff m0 k + idx.val) (by rw [ringOff_succ] at hOffSuccLe; omega))
      (by
        intro g hgIn hgRing
        rcases hgRing with ⟨idx, hR⟩ | ⟨idx, hS⟩
        · rcases hgIn with hb | ⟨q, hq, hqR | hqS⟩
          · exact hDisjBaseR (ringOff m0 k + idx.val)
              (by rw [ringOff_succ] at hOffSuccLe; omega) g hb hR
          · have heq := hDisjR q (ringOff m0 k + idx.val)
              (by have := hOffMono k K hk_le; omega)
              (by rw [ringOff_succ] at hOffSuccLe; omega) g hqR hR
            omega
          · have := hR.1; have := hqS.1; simp_all
        · rcases hgIn with hb | ⟨q, hq, hqR | hqS⟩
          · exact hDisjBaseS (ringOff m0 k + idx.val)
              (by rw [ringOff_succ] at hOffSuccLe; omega) g hb hS
          · have := hS.1; have := hqR.1; simp_all
          · have heq := hDisjS q (ringOff m0 k + idx.val)
              (by have := hOffMono k K hk_le; omega)
              (by rw [ringOff_succ] at hOffSuccLe; omega) g hqS hS
            omega)
      (by
        intro idx1 idx2 g h1 h2
        have heq := hDisjR (ringOff m0 k + idx1.val) (ringOff m0 k + idx2.val)
          (by rw [ringOff_succ] at hOffSuccLe; omega)
          (by rw [ringOff_succ] at hOffSuccLe; omega) g h1 h2
        exact Fin.ext (by omega))
      (by
        intro idx1 idx2 g h1 h2
        have heq := hDisjS (ringOff m0 k + idx1.val) (ringOff m0 k + idx2.val)
          (by rw [ringOff_succ] at hOffSuccLe; omega)
          (by rw [ringOff_succ] at hOffSuccLe; omega) g h1 h2
        exact Fin.ext (by omega))
    -- Equivalence between `inIter k ∨ inRing` and `inIter (k + 1)`
    have hPredIff : ∀ g,
        (inIter half m0 inBase rStartFn sStartFn k g ∨
         inRing half (m0 + 2 * k)
           (fun idx => rStartFn (ringOff m0 k + idx.val))
           (fun idx => sStartFn (ringOff m0 k + idx.val)) g) ↔
        inIter half m0 inBase rStartFn sStartFn (k + 1) g := by
      intro g
      constructor
      · intro h
        rcases h with (hb | ⟨q, hq, hqRS⟩) | (⟨idx, hR⟩ | ⟨idx, hS⟩)
        · exact Or.inl hb
        · exact Or.inr ⟨q, by rw [ringOff_succ]; omega, hqRS⟩
        · exact Or.inr ⟨ringOff m0 k + idx.val, by rw [ringOff_succ]; omega, Or.inl hR⟩
        · exact Or.inr ⟨ringOff m0 k + idx.val, by rw [ringOff_succ]; omega, Or.inr hS⟩
      · intro h
        rcases h with hb | ⟨q, hq, hqRS⟩
        · exact Or.inl (Or.inl hb)
        · by_cases hlt : q < ringOff m0 k
          · exact Or.inl (Or.inr ⟨q, hlt, hqRS⟩)
          · right
            have hidx : q - ringOff m0 k < 2 * (m0 + 2 * k) + 2 := by
              rw [ringOff_succ] at hq; omega
            have hqeq : ringOff m0 k + (q - ringOff m0 k) = q := by omega
            rcases hqRS with hR | hS
            · exact Or.inl ⟨⟨q - ringOff m0 k, hidx⟩, by dsimp; rw [hqeq]; exact hR⟩
            · exact Or.inr ⟨⟨q - ringOff m0 k, hidx⟩, by dsimp; rw [hqeq]; exact hS⟩
    refine ⟨?_, hStep.2.1, ?_⟩
    · intro i j; exact (hPredIff _).mp (hStep.1 i j)
    · intro g hg; exact hStep.2.2 g ((hPredIff g).mpr hg)

/-- Helper: turning `ArrayBijOn` onto a tautological predicate into `IsBijective`. -/
theorem arrayBijOn_univ_to_isBijective {n l : Nat} {A : Fin n → Fin n → Dihedral l}
    {P : Dihedral l → Prop} (hBij : ArrayBijOn n l A P) (hAll : ∀ g, P g) :
    IsBijective n l A :=
  ⟨hBij.2.1, fun g => hBij.2.2 g (hAll g)⟩

/-! ## Odd Half-Size Family: `n = 2 * (2 * K + 3)` (`n = 6, 10, 14, ...`) -/

def rStartOdd (q : Nat) : Nat := 9 + 2 * q

def sStartOdd (half q : Nat) : Nat :=
  let hq := (half - 9) / 4
  if q < hq then 9 + 4 * q else half + 9 + 4 * (q - hq)

/-- Existence of `LMS_{D_{2 M^2}}(2 M)` for every odd `M = 2 * K + 3`. -/
theorem lms_odd_half (K : Nat) :
    ∃ A : Fin (2 * (3 + 2 * K)) → Fin (2 * (3 + 2 * K)) → Dihedral (2 * ((3 + 2 * K) * (3 + 2 * K))),
      IsLMS (2 * (3 + 2 * K)) (2 * ((3 + 2 * K) * (3 + 2 * K)))
        (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))) A
        (one (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega)))) := by
  let M : Nat := 3 + 2 * K
  let half : Nat := M * M
  have hM : 3 ≤ M := by omega
  have hhalf_ge : 9 ≤ half := by
    show 9 ≤ (3 + 2 * K) * (3 + 2 * K)
    have : 3 * 3 ≤ (3 + 2 * K) * (3 + 2 * K) := Nat.mul_le_mul hM hM
    omega
  have hl : 0 < 2 * half := by omega
  have hhalf_eq : half = 9 + 4 * (K * (3 + K)) := by
    show (3 + 2 * K) * (3 + 2 * K) = 9 + 4 * (K * (3 + K))
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add]
    have h1 : 2 * K * (2 * K) = 4 * (K * K) := by
      have : 2 * K * (2 * K) = 2 * (K * (2 * K)) := Nat.mul_assoc 2 K (2 * K)
      have : K * (2 * K) = 2 * (K * K) := by
        rw [← Nat.mul_assoc, Nat.mul_comm K 2, Nat.mul_assoc]
      omega
    have h2 : 4 * (K * 3 + K * K) = 4 * (K * 3) + 4 * (K * K) := Nat.mul_add 4 _ _
    have h3 : K * 3 = 3 * K := Nat.mul_comm K 3
    have h4 : 2 * K * 3 = 6 * K := by
      rw [Nat.mul_assoc, Nat.mul_comm K 3, ← Nat.mul_assoc]
    have h5 : 3 * (2 * K) = 6 * K := by rw [← Nat.mul_assoc]
    omega
  have hOff : ringOff 3 K = 2 * (K * (3 + K)) := by
    unfold ringOff; exact Nat.mul_assoc 2 K (3 + K)
  have hhq : (half - 9) / 4 = K * (3 + K) := by omega
  let A := iterRings hl (by omega : 3 ≤ 3) (core6 half hhalf_ge) rStartOdd (sStartOdd half) K
  have hBaseBij : ArrayBijOn (2 * 3) (2 * half) (core6 half hhalf_ge) (inCore6 half) :=
    ⟨core6_mem half hhalf_ge, core6_inj half hhalf_ge, core6_surj half hhalf_ge⟩
  have hMagic := iterRings_magic hl (by omega : 3 ≤ 3) (core6 half hhalf_ge)
    rStartOdd (sStartOdd half)
    (core6_rows half hhalf_ge) (core6_cols half hhalf_ge)
    (core6_mainDiag half hhalf_ge) (core6_antiDiag half hhalf_ge) K
  have hBij := iterRings_bij (K := K) hl (by omega : 3 ≤ 3) (core6 half hhalf_ge) (inCore6 half)
    hBaseBij rStartOdd (sStartOdd half)
    (by
      intro q hq
      unfold rStartOdd; omega)
    (by
      intro q hq
      unfold sStartOdd; dsimp
      split <;> omega)
    (by
      intro q hq g hb hR
      rcases g with ⟨rf, e⟩
      have hrf : rf = false := hR.1
      subst hrf
      unfold inCore6 at hb; dsimp at hb
      unfold inRQuad rStartOdd at hR; dsimp at hR
      omega)
    (by
      intro q hq g hb hS
      rcases g with ⟨rf, e⟩
      have hrf : rf = true := hS.1
      subst hrf
      unfold inCore6 at hb; dsimp at hb
      unfold inSQuad sStartOdd at hS; dsimp at hS
      split at hS <;> omega)
    (by
      intro q1 q2 hq1 hq2 g h1 h2
      rcases g with ⟨rf, e⟩
      unfold inRQuad rStartOdd at h1 h2; dsimp at h1 h2
      omega)
    (by
      intro q1 q2 hq1 hq2 g h1 h2
      rcases g with ⟨rf, e⟩
      unfold inSQuad sStartOdd at h1 h2; dsimp at h1 h2
      split at h1 <;> split at h2 <;> omega)
    K (Nat.le_refl K)
  have hAll : ∀ g : Dihedral (2 * half),
      inIter half 3 (inCore6 half) rStartOdd (sStartOdd half) K g := by
    intro g
    rcases g with ⟨rf, ⟨e, he⟩⟩
    cases rf
    · -- Rotation
      by_cases hc : e ≤ 8 ∨ e = half ∨ 2 * half - 8 ≤ e
      · exact Or.inl hc
      · right
        by_cases hlt : e < half
        · refine ⟨(e - 9) / 2, by omega, Or.inl ?_⟩
          unfold inRQuad rStartOdd; exact ⟨rfl, by dsimp; omega⟩
        · refine ⟨(2 * half - e - 9) / 2, by omega, Or.inl ?_⟩
          unfold inRQuad rStartOdd; exact ⟨rfl, by dsimp; omega⟩
    · -- Reflection
      by_cases hc : e ≤ 8 ∨ (half ≤ e ∧ e ≤ half + 8)
      · exact Or.inl hc
      · right
        by_cases hlt : e < half
        · refine ⟨(e - 9) / 4, by omega, Or.inr ?_⟩
          unfold inSQuad sStartOdd
          refine ⟨rfl, ?_⟩
          dsimp
          have hltq : (e - 9) / 4 < (half - 9) / 4 := by omega
          simp only [hltq, ↓reduceIte]
          omega
        · refine ⟨(half - 9) / 4 + (e - (half + 9)) / 4, by omega, Or.inr ?_⟩
          unfold inSQuad sStartOdd
          refine ⟨rfl, ?_⟩
          dsimp
          have hgeq : ¬ ((half - 9) / 4 + (e - (half + 9)) / 4 < (half - 9) / 4) := by omega
          simp only [hgeq, ↓reduceIte]
          omega
  exact ⟨A, ⟨arrayBijOn_univ_to_isBijective hBij hAll, hMagic.1, hMagic.2.1⟩, hMagic.2.2.1, hMagic.2.2.2⟩

/-! ## Even Half-Size Family: `n = 2 * (2 * K + 4)` (`n = 8, 12, 16, ...`) -/

def rStartEven (q : Nat) : Nat := 16 + 2 * q

def sStartEven (half q : Nat) : Nat :=
  let hq := (half - 16) / 4
  if q < hq then 12 + 4 * q else half + 15 + 4 * (q - hq)

/-- Existence of `LMS_{D_{2 M^2}}(2 M)` for every even `M = 2 * K + 4`. -/
theorem lms_even_half (K : Nat) :
    ∃ A : Fin (2 * (4 + 2 * K)) → Fin (2 * (4 + 2 * K)) → Dihedral (2 * ((4 + 2 * K) * (4 + 2 * K))),
      IsLMS (2 * (4 + 2 * K)) (2 * ((4 + 2 * K) * (4 + 2 * K)))
        (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))) A
        (one (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega)))) := by
  let M : Nat := 4 + 2 * K
  let half : Nat := M * M
  have hM : 4 ≤ M := by omega
  have hhalf_ge : 16 ≤ half := by
    show 16 ≤ (4 + 2 * K) * (4 + 2 * K)
    have : 4 * 4 ≤ (4 + 2 * K) * (4 + 2 * K) := Nat.mul_le_mul hM hM
    omega
  have hl : 0 < 2 * half := by omega
  have hhalf_eq : half = 16 + 4 * (K * (4 + K)) := by
    show (4 + 2 * K) * (4 + 2 * K) = 16 + 4 * (K * (4 + K))
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add]
    have h1 : 2 * K * (2 * K) = 4 * (K * K) := by
      have : 2 * K * (2 * K) = 2 * (K * (2 * K)) := Nat.mul_assoc 2 K (2 * K)
      have : K * (2 * K) = 2 * (K * K) := by
        rw [← Nat.mul_assoc, Nat.mul_comm K 2, Nat.mul_assoc]
      omega
    have h2 : 4 * (K * 4 + K * K) = 4 * (K * 4) + 4 * (K * K) := Nat.mul_add 4 _ _
    have h3 : K * 4 = 4 * K := Nat.mul_comm K 4
    have h4 : 2 * K * 4 = 8 * K := by
      rw [Nat.mul_assoc, Nat.mul_comm K 4, ← Nat.mul_assoc]
    have h5 : 4 * (2 * K) = 8 * K := by rw [← Nat.mul_assoc]
    omega
  have hOff : ringOff 4 K = 2 * (K * (4 + K)) := by
    unfold ringOff; exact Nat.mul_assoc 2 K (4 + K)
  have hhq : (half - 16) / 4 = K * (4 + K) := by omega
  let A := iterRings hl (by omega : 3 ≤ 4) (core8 half hhalf_ge) rStartEven (sStartEven half) K
  have hBaseBij : ArrayBijOn (2 * 4) (2 * half) (core8 half hhalf_ge) (inCore8 half) :=
    ⟨core8_mem half hhalf_ge, core8_inj half hhalf_ge, core8_surj half hhalf_ge⟩
  have hMagic := iterRings_magic hl (by omega : 3 ≤ 4) (core8 half hhalf_ge)
    rStartEven (sStartEven half)
    (core8_rows half hhalf_ge) (core8_cols half hhalf_ge)
    (core8_mainDiag half hhalf_ge) (core8_antiDiag half hhalf_ge) K
  have hBij := iterRings_bij (K := K) hl (by omega : 3 ≤ 4) (core8 half hhalf_ge) (inCore8 half)
    hBaseBij rStartEven (sStartEven half)
    (by
      intro q hq
      unfold rStartEven; omega)
    (by
      intro q hq
      unfold sStartEven; dsimp
      split <;> omega)
    (by
      intro q hq g hb hR
      rcases g with ⟨rf, e⟩
      have hrf : rf = false := hR.1
      subst hrf
      unfold inCore8 at hb; dsimp at hb
      unfold inRQuad rStartEven at hR; dsimp at hR
      omega)
    (by
      intro q hq g hb hS
      rcases g with ⟨rf, e⟩
      have hrf : rf = true := hS.1
      subst hrf
      unfold inCore8 at hb; dsimp at hb
      unfold inSQuad sStartEven at hS; dsimp at hS
      split at hS <;> omega)
    (by
      intro q1 q2 hq1 hq2 g h1 h2
      rcases g with ⟨rf, e⟩
      unfold inRQuad rStartEven at h1 h2; dsimp at h1 h2
      omega)
    (by
      intro q1 q2 hq1 hq2 g h1 h2
      rcases g with ⟨rf, e⟩
      unfold inSQuad sStartEven at h1 h2; dsimp at h1 h2
      split at h1 <;> split at h2 <;> omega)
    K (Nat.le_refl K)
  have hAll : ∀ g : Dihedral (2 * half),
      inIter half 4 (inCore8 half) rStartEven (sStartEven half) K g := by
    intro g
    rcases g with ⟨rf, ⟨e, he⟩⟩
    cases rf
    · -- Rotation
      by_cases hc : e ≤ 15 ∨ e = half ∨ 2 * half - 15 ≤ e
      · exact Or.inl hc
      · right
        by_cases hlt : e < half
        · refine ⟨(e - 16) / 2, by omega, Or.inl ?_⟩
          unfold inRQuad rStartEven; exact ⟨rfl, by dsimp; omega⟩
        · refine ⟨(2 * half - e - 16) / 2, by omega, Or.inl ?_⟩
          unfold inRQuad rStartEven; exact ⟨rfl, by dsimp; omega⟩
    · -- Reflection
      by_cases hc : e ≤ 11 ∨ e = 2 * half - 1 ∨ (half - 4 ≤ e ∧ e ≤ half + 14)
      · exact Or.inl hc
      · right
        by_cases hlt : e < half
        · refine ⟨(e - 12) / 4, by omega, Or.inr ?_⟩
          unfold inSQuad sStartEven
          refine ⟨rfl, ?_⟩
          dsimp
          have hltq : (e - 12) / 4 < (half - 16) / 4 := by omega
          simp only [hltq, ↓reduceIte]
          omega
        · refine ⟨(half - 16) / 4 + (e - (half + 15)) / 4, by omega, Or.inr ?_⟩
          unfold inSQuad sStartEven
          refine ⟨rfl, ?_⟩
          dsimp
          have hgeq : ¬ ((half - 16) / 4 + (e - (half + 15)) / 4 < (half - 16) / 4) := by omega
          simp only [hgeq, ↓reduceIte]
          omega
  exact ⟨A, ⟨arrayBijOn_univ_to_isBijective hBij hAll, hMagic.1, hMagic.2.1⟩, hMagic.2.2.1, hMagic.2.2.2⟩

/-! ## Master Theorems -/

/-- For every even `n ≥ 4` and `2 * l = n * n`, there exists a linearly `D_l`-magic square
    `LMS_{D_l}(n)` with magic constant `μ = r^0`. -/
theorem lms_exists_of_even_ge_four {n l : Nat} (heven : n % 2 = 0) (hge : 4 ≤ n)
    (hl_eq : 2 * l = n * n) (hl : 0 < l) :
    ∃ A : Fin n → Fin n → Dihedral l, IsLMS n l hl A (one hl) := by
  by_cases hn4 : n = 4
  · subst hn4
    have hl8 : l = 8 := by omega
    subst hl8
    exact ⟨base4, isLMS_base4⟩
  · have hM_ge : 3 ≤ n / 2 := by omega
    by_cases hpar : (n / 2) % 2 = 1
    · obtain ⟨K, hK⟩ : ∃ K, n = 2 * (3 + 2 * K) := ⟨(n / 2 - 3) / 2, by omega⟩
      have hl_eq' : l = 2 * ((3 + 2 * K) * (3 + 2 * K)) := by
        rw [hK] at hl_eq
        have : 2 * (3 + 2 * K) * (2 * (3 + 2 * K)) = 2 * (2 * ((3 + 2 * K) * (3 + 2 * K))) := by
          rw [Nat.mul_assoc, ← Nat.mul_assoc (3 + 2 * K) 2, Nat.mul_comm (3 + 2 * K) 2,
              Nat.mul_assoc 2 (3 + 2 * K)]
        omega
      subst hK; subst hl_eq'
      exact lms_odd_half K
    · obtain ⟨K, hK⟩ : ∃ K, n = 2 * (4 + 2 * K) := ⟨(n / 2 - 4) / 2, by omega⟩
      have hl_eq' : l = 2 * ((4 + 2 * K) * (4 + 2 * K)) := by
        rw [hK] at hl_eq
        have : 2 * (4 + 2 * K) * (2 * (4 + 2 * K)) = 2 * (2 * ((4 + 2 * K) * (4 + 2 * K))) := by
          rw [Nat.mul_assoc, ← Nat.mul_assoc (4 + 2 * K) 2, Nat.mul_comm (4 + 2 * K) 2,
              Nat.mul_assoc 2 (4 + 2 * K)]
        omega
      subst hK; subst hl_eq'
      exact lms_even_half K

/-- **Complete Characterization of Linearly Dihedral-Magic Squares**:
    For `n ≥ 1` and `2 * l = n * n`, a linearly `D_l`-magic square `LMS_{D_l}(n)` exists
    if and only if `n` is even and `n ≥ 4`. -/
theorem main_lms_iff {n l : Nat} (hn : 1 ≤ n) (hl_eq : 2 * l = n * n) (hl : 0 < l) :
    (∃ (A : Fin n → Fin n → Dihedral l) (μ : Dihedral l), IsLMS n l hl A μ) ↔
      (n % 2 = 0 ∧ 4 ≤ n) := by
  constructor
  · rintro ⟨A, μ, hLMS⟩
    exact sms_necessity hn hl_eq hl A μ hLMS.toLSMS.toSMS
  · rintro ⟨heven, hge⟩
    obtain ⟨A, hA⟩ := lms_exists_of_even_ge_four heven hge hl_eq hl
    exact ⟨A, one hl, hA⟩

/-- **Resolution of Problem 1.3** (Cichacz & Froncek, *Discrete Math.* 350(2), 2027, 115447;
    Cichacz, *Utilitas Math.* 129, 2026, 481–491):
    For every even `n ≥ 4` and `2 * l = n * n`, a linearly `D_l`-semi-magic square
    `LSMS_{D_l}(n)` exists. -/
theorem problem_1_3_lsms {n l : Nat} (heven : n % 2 = 0) (hge : 4 ≤ n)
    (hl_eq : 2 * l = n * n) (hl : 0 < l) :
    ∃ (A : Fin n → Fin n → Dihedral l) (μ : Dihedral l), IsLSMS n l hl A μ := by
  obtain ⟨A, hA⟩ := lms_exists_of_even_ge_four heven hge hl_eq hl
  exact ⟨A, one hl, hA.toLSMS⟩

/-- **Resolution of Problem 1.4** (Cichacz & Froncek, *Discrete Math.* 350(2), 2027, 115447;
    Cichacz, *Utilitas Math.* 129, 2026, 481–491):
    For every even `n ≥ 4` and `2 * l = n * n`, a `D_l`-magic square `MS_{D_l}(n)` exists. -/
theorem problem_1_4_ms {n l : Nat} (heven : n % 2 = 0) (hge : 4 ≤ n)
    (hl_eq : 2 * l = n * n) (hl : 0 < l) :
    ∃ (A : Fin n → Fin n → Dihedral l) (μ : Dihedral l), IsMS n l hl A μ := by
  obtain ⟨A, hA⟩ := lms_exists_of_even_ge_four heven hge hl_eq hl
  exact ⟨A, one hl, hA.toMS⟩

/-- **Unified Existence Hierarchy**: All four classes (`SMS`, `LSMS`, `MS`, `LMS`) over the
    dihedral group `D_{n^2 / 2}` of order `n^2` exist if and only if `n` is even and `n ≥ 4`. -/
theorem main_hierarchy_iff {n l : Nat} (hn : 1 ≤ n) (hl_eq : 2 * l = n * n) (hl : 0 < l) :
    ((∃ A μ, IsSMS n l hl A μ) ↔ (n % 2 = 0 ∧ 4 ≤ n)) ∧
    ((∃ A μ, IsLSMS n l hl A μ) ↔ (n % 2 = 0 ∧ 4 ≤ n)) ∧
    ((∃ A μ, IsMS n l hl A μ) ↔ (n % 2 = 0 ∧ 4 ≤ n)) ∧
    ((∃ A μ, IsLMS n l hl A μ) ↔ (n % 2 = 0 ∧ 4 ≤ n)) := by
  refine ⟨?_, ?_, ?_, main_lms_iff hn hl_eq hl⟩
  · constructor
    · rintro ⟨A, μ, h⟩; exact sms_necessity hn hl_eq hl A μ h
    · rintro ⟨he, hge⟩
      obtain ⟨A, hA⟩ := lms_exists_of_even_ge_four he hge hl_eq hl
      exact ⟨A, one hl, hA.toLSMS.toSMS⟩
  · constructor
    · rintro ⟨A, μ, h⟩; exact sms_necessity hn hl_eq hl A μ h.toSMS
    · rintro ⟨he, hge⟩; exact problem_1_3_lsms he hge hl_eq hl
  · constructor
    · rintro ⟨A, μ, h⟩; exact sms_necessity hn hl_eq hl A μ h.1
    · rintro ⟨he, hge⟩; exact problem_1_4_ms he hge hl_eq hl

end DihedralMagic
