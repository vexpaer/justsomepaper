import Bridge

namespace BarryKevrekidis.RealModel

open BigOperators Set Filter
open scoped Topology

noncomputable section
set_option maxHeartbeats 4000000

def radius (n : ℕ) (M : ℝ) : ℝ := 4*(n:ℝ)+2*|M|+6

theorem radius_pos (n : ℕ) (M : ℝ) : 0 < radius n M := by
  unfold radius
  positivity

theorem extend_ordered (n : ℕ) (x : Fin (n+2) → ℝ) (hx : StrictMono x)
    (a b : ℕ) (hab : a < b) (hb : b ≤ n+1) :
    extend x a < extend x b := by
  have ha' : a < n+2 := by omega
  have hb' : b < n+2 := by omega
  simp only [extend, dif_pos ha', dif_pos hb']
  exact hx (show (⟨a,ha'⟩ : Fin (n+2)) < ⟨b,hb'⟩ from hab)

theorem extend_abs_le {n : ℕ} (x : Fin n → ℝ) (R : ℝ)
    (h : ∀ i, |x i| ≤ R) (k : ℕ) (hk : k < n) : |extend x k| ≤ R := by
  simpa [extend, hk] using h ⟨k,hk⟩

theorem log_distance_le {n : ℕ} (x : Fin n → ℝ) (R : ℝ)
    (h : ∀ i, |x i| ≤ R) (a b : ℕ) (ha : a < n) (hb : b < n)
    (hpos : 0 ≤ extend x b-extend x a) :
    Real.log (extend x b-extend x a) ≤ 2*R := by
  have h1 := (abs_le.mp (extend_abs_le x R h a ha)).1
  have h2 := (abs_le.mp (extend_abs_le x R h b hb)).2
  have h3 := Real.log_le_self hpos
  linarith

/-- Every sublevel set has an explicit uniform coordinate bound. -/
theorem sublevel_coordinate_bound (n : ℕ) (x : Fin (n+2) → ℝ) (hx : StrictMono x)
    (M : ℝ) (hM : energy x ≤ M) :
    ∀ i, |x i| ≤ radius n M := by
  classical
  let s := Finset.univ.image (fun i : Fin (n+2) => |x i|)
  have hs : s.Nonempty := ⟨|x 0|, Finset.mem_image.mpr ⟨0,by simp,rfl⟩⟩
  let R := s.max' hs
  have hRm : R ∈ s := s.max'_mem hs
  have hmax (i : Fin (n+2)) : |x i| ≤ R :=
    s.le_max' _ (Finset.mem_image.mpr ⟨i,by simp,rfl⟩)
  obtain ⟨k,hk,hkv⟩ := Finset.mem_image.mp hRm
  have hR : 0 ≤ R := hkv ▸ abs_nonneg (x k)
  have hsq : R^2 ≤ ∑ j, (x j)^2 := by
    rw [← hkv, sq_abs]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ k)
  have hD := log_distance_le x R hmax 0 (n+1) (by omega) (by omega)
    (sub_nonneg.mpr (extend_ordered n x hx 0 (n+1) (by omega) (by omega)).le)
  have hg := log_distance_le x R hmax 0 1 (by omega) (by omega)
    (sub_nonneg.mpr (extend_ordered n x hx 0 1 (by omega) (by omega)).le)
  have hE := energy_gap_lower n x hx (2*R) (by positivity) hD 0 (by omega)
  change -Real.log (extend x 1-extend x 0) - (n:ℝ)*(2*R) +
    (1/2:ℝ)*(∑ j, (x j)^2) ≤ energy x at hE
  have hbound : R^2/2 - 2*((n:ℝ)+1)*R ≤ M := by nlinarith
  have hR0 : R ≤ radius n M := by
    by_contra! h
    unfold radius at h
    have hmul : 0 ≤ R*(R-(4*(n:ℝ)+6)) := mul_nonneg hR (by linarith [abs_nonneg M])
    have hn : 0 ≤ (n:ℝ) := by positivity
    have hma := le_abs_self M
    nlinarith
  intro i
  exact (hmax i).trans hR0

def minGap (n : ℕ) (M : ℝ) : ℝ :=
  Real.exp (-M-(n:ℝ)*(2*radius n M))

theorem minGap_pos (n : ℕ) (M : ℝ) : 0 < minGap n M := Real.exp_pos _

/-- No collision can occur in the sublevel of the actual energy. -/
theorem sublevel_gap_bound (n : ℕ) (x : Fin (n+2) → ℝ) (hx : StrictMono x)
    (M : ℝ) (hM : energy x ≤ M) (i : ℕ) (hi : i ≤ n) :
    minGap n M ≤ extend x (i+1)-extend x i := by
  let R := radius n M
  have hR : 0 ≤ R := (radius_pos n M).le
  have hcoords := sublevel_coordinate_bound n x hx M hM
  have hD := log_distance_le x R hcoords 0 (n+1) (by omega) (by omega)
    (sub_nonneg.mpr (extend_ordered n x hx 0 (n+1) (by omega) (by omega)).le)
  have hE := energy_gap_lower n x hx (2*R) (by positivity) hD i hi
  have hsum : 0 ≤ ∑ j, (x j)^2 := Finset.sum_nonneg (fun j _ => sq_nonneg (x j))
  have hp : 0 < extend x (i+1)-extend x i :=
    sub_pos.mpr (extend_ordered n x hx i (i+1) (by omega) (by omega))
  change -Real.log (extend x (i+1)-extend x i) - (n:ℝ)*(2*R) +
      (1/2:ℝ)*(∑ j, (x j)^2) ≤ energy x at hE
  have hl : -M-(n:ℝ)*(2*R) ≤ Real.log (extend x (i+1)-extend x i) := by linarith
  unfold minGap
  calc
    Real.exp (-M-(n:ℝ)*(2*radius n M)) ≤ Real.exp (Real.log (extend x (i+1)-extend x i)) :=
      Real.exp_le_exp.mpr hl
    _ = _ := Real.exp_log hp

theorem sublevel_pair_bound (n : ℕ) (x : Fin (n+2) → ℝ) (hx : StrictMono x)
    (M : ℝ) (hM : energy x ≤ M) (i j : Fin (n+2)) (hij : i < j) :
    minGap n M ≤ x j-x i := by
  have hi : i.val ≤ n := by omega
  have hnext : i.val+1 < n+2 := by omega
  have hg := sublevel_gap_bound n x hx M hM i.val hi
  have hle : (⟨i.val+1,hnext⟩ : Fin (n+2)) ≤ j := by
    change i.val+1 ≤ j.val
    omega
  have h := hx.monotone hle
  rw [extend_apply x i] at hg
  simp only [extend, dif_pos hnext] at hg
  linarith

/-- Ordered chamber is the continuity domain of the genuine logarithmic energy. -/
theorem energy_continuousOn (n : ℕ) :
    ContinuousOn (@energy n) {x | StrictMono x} := by
  unfold energy
  apply ContinuousOn.add
  · apply continuousOn_const.mul
    exact continuousOn_finsetSum Finset.univ (f := fun i x => ∑ j, pairEnergy x i j) (by
      intro i hi
      apply continuousOn_finsetSum Finset.univ (f := fun j x => pairEnergy x i j)
      intro j hj
      by_cases h : i = j
      · subst j
        simp only [pairEnergy_self]
        exact continuousOn_const
      · unfold pairEnergy
        apply continuousOn_const.mul
        apply ContinuousOn.log
        · exact ((continuous_apply j).sub (continuous_apply i)).continuousOn
        · intro x hx
          exact sub_ne_zero.mpr (fun he => h ((hx : StrictMono x).injective he).symm))
  · apply continuousOn_const.mul
    exact continuousOn_finsetSum Finset.univ (f := fun i x => (x i)^2) (by
      intro i hi
      exact ((continuous_apply i).pow 2).continuousOn)

def separatedBox (n : ℕ) (R d : ℝ) : Set (Fin n → ℝ) :=
  (Set.pi Set.univ (fun _ => Set.Icc (-R) R)) ∩
  (⋂ i : Fin n, ⋂ j : Fin n, ⋂ _ : i < j, {x | d ≤ x j-x i})

theorem separatedBox_compact (n : ℕ) (R d : ℝ) : IsCompact (separatedBox n R d) := by
  unfold separatedBox
  apply IsCompact.inter_right (isCompact_univ_pi (fun _ => isCompact_Icc))
  apply isClosed_iInter
  intro i
  apply isClosed_iInter
  intro j
  apply isClosed_iInter
  intro hij
  exact isClosed_le continuous_const ((continuous_apply j).sub (continuous_apply i))

theorem separatedBox_ordered {n : ℕ} {R d : ℝ} (hd : 0 < d)
    {x : Fin n → ℝ} (hx : x ∈ separatedBox n R d) : StrictMono x := by
  intro i j hij
  have h := Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hx.2 i) j) hij
  change d ≤ x j-x i at h
  linarith

theorem sublevel_mem_box (n : ℕ) (x : Fin (n+2) → ℝ) (hx : StrictMono x)
    (M : ℝ) (hM : energy x ≤ M) :
    x ∈ separatedBox (n+2) (radius n M) (minGap n M) := by
  constructor
  · intro i hi
    exact abs_le.mp (sublevel_coordinate_bound n x hx M hM i)
  · apply Set.mem_iInter.mpr
    intro i
    apply Set.mem_iInter.mpr
    intro j
    apply Set.mem_iInter.mpr
    intro hij
    exact sublevel_pair_bound n x hx M hM i j hij

/-- Existence of a global minimizer on the genuine ordered chamber, from
the uniform sublevel coordinate and collision bounds. -/
theorem energy_global_min (n : ℕ) :
    ∃ x : Fin (n+2) → ℝ, StrictMono x ∧
      ∀ y : Fin (n+2) → ℝ, StrictMono y → energy x ≤ energy y := by
  let x0 : Fin (n+2) → ℝ := fun i => i.val
  have hx0 : StrictMono x0 := by
    intro i j hij
    change (i.val : ℝ) < (j.val : ℝ)
    exact_mod_cast (show i.val < j.val from hij)
  let M := energy x0
  let K := separatedBox (n+2) (radius n M) (minGap n M)
  have hx0K : x0 ∈ K := sublevel_mem_box n x0 hx0 M le_rfl
  have hcomp : IsCompact K := separatedBox_compact _ _ _
  have hsubset : K ⊆ {x | StrictMono x} :=
    fun _ hx => separatedBox_ordered (minGap_pos n M) hx
  have hcont : ContinuousOn (@energy (n+2)) K := (energy_continuousOn _).mono hsubset
  obtain ⟨x,hx,hmin⟩ := hcomp.exists_isMinOn ⟨x0,hx0K⟩ hcont
  refine ⟨x,hsubset hx,?_⟩
  intro y hy
  by_cases h : energy y ≤ M
  · exact hmin (sublevel_mem_box n y hy M h)
  · exact le_trans (hmin hx0K) (le_of_not_ge h)

/-- A global chamber minimum is a local minimum along every line, hence an equilibrium. -/
theorem equilibrium_of_global_min {n : ℕ} (x : Fin n → ℝ) (hx : StrictMono x)
    (hmin : ∀ y : Fin n → ℝ, StrictMono y → energy x ≤ energy y) :
    Equilibrium x := by
  apply equilibrium_of_line_minimum x hx
  intro v
  have hnear : ∀ᶠ t in 𝓝 (0:ℝ), StrictMono (line x v t) := by
    simp only [StrictMono, Filter.eventually_all]
    intro i j
    by_cases hij : i < j
    · simp only [hij, true_implies]
      have hi : ContinuousAt (fun t : ℝ => line x v t i) 0 := by unfold line; fun_prop
      have hj : ContinuousAt (fun t : ℝ => line x v t j) 0 := by unfold line; fun_prop
      exact hi.eventually_lt hj (by simpa [line] using hx hij)
    · exact Filter.Eventually.of_forall (fun _ h => (hij h).elim)
  have h0 : line x v 0 = x := by funext i; simp [line]
  change ∀ᶠ t in 𝓝 (0:ℝ), energy (line x v 0) ≤ energy (line x v t)
  filter_upwards [hnear] with t ht
  rw [h0]
  exact hmin _ ht

/-- Unconditional all-dimensional existence, independent of uniqueness. -/
theorem equilibrium_exists (n : ℕ) (hn : 2 ≤ n) :
    ∃ x : Fin n → ℝ, Equilibrium x := by
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, n = k+2 := ⟨n-2,by omega⟩
  obtain ⟨x,hx,hm⟩ := energy_global_min k
  exact ⟨x,equilibrium_of_global_min x hx hm⟩

end
end BarryKevrekidis.RealModel
