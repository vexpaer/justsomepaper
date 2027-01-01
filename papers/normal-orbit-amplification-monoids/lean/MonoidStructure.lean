import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace NormalOrbitMonoids

/-- Every threshold sublevel set `{0} ∪ {h > 0 | d h ≤ t}` of a sub-max sequence is an
additive submonoid of `ℕ` (Section 1 of the main paper). -/
def thresholdSubmonoid (d : ℕ → ℝ) (t : ℝ)
    (hd : ∀ h j, 0 < h → 0 < j → d (h + j) ≤ max (d h) (d j)) : AddSubmonoid ℕ where
  carrier := {h | h = 0 ∨ (0 < h ∧ d h ≤ t)}
  zero_mem' := Or.inl rfl
  add_mem' := by
    rintro h j (rfl | ⟨hh, hdh⟩) (rfl | ⟨hj, hdj⟩)
    · exact Or.inl rfl
    · right; simpa using And.intro hj hdj
    · right; simpa using And.intro hh hdh
    · right
      refine ⟨by omega, le_trans (hd h j hh hj) (max_le hdh hdj)⟩

theorem mem_thresholdSubmonoid_iff (d : ℕ → ℝ) (t : ℝ)
    (hd : ∀ h j, 0 < h → 0 < j → d (h + j) ≤ max (d h) (d j)) (h : ℕ) :
    h ∈ thresholdSubmonoid d t hd ↔ h = 0 ∨ (0 < h ∧ d h ≤ t) := Iff.rfl

theorem nsmul_mem_of_mem {S : AddSubmonoid ℕ} {a : ℕ} (ha : a ∈ S) (k : ℕ) :
    k * a ∈ S := by
  induction k with
  | zero => simpa using S.zero_mem
  | succ k ih =>
    rw [Nat.succ_mul]
    exact S.add_mem ih ha

/-- Every additive submonoid of `ℕ` is finitely generated (Section 1 of the main paper). -/
theorem addSubmonoid_nat_finitely_generated (S : AddSubmonoid ℕ) :
    ∃ G : Finset ℕ, (G : Set ℕ) ⊆ S ∧ AddSubmonoid.closure (G : Set ℕ) = S := by
  classical
  by_cases hpos : ∃ n ∈ S, 0 < n
  · let a := Nat.find hpos
    have ha_spec : a ∈ S ∧ 0 < a := Nat.find_spec hpos
    have haS : a ∈ S := ha_spec.1
    have ha_pos : 0 < a := ha_spec.2
    let rep : Fin a → ℕ := fun r =>
      if hr : ∃ x ∈ S, x % a = r.val then Nat.find hr else 0
    have hrep_mem : ∀ r : Fin a, rep r ∈ S := by
      intro r
      dsimp [rep]
      split_ifs with hr
      · exact (Nat.find_spec hr).1
      · exact S.zero_mem
    let G : Finset ℕ := insert a (Finset.univ.image rep)
    refine ⟨G, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_coe, G, Finset.mem_insert, Finset.mem_image,
        Finset.mem_univ, true_and] at hx
      rcases hx with rfl | ⟨r, rfl⟩
      · exact haS
      · exact hrep_mem r
    · apply le_antisymm
      · rw [AddSubmonoid.closure_le]
        intro x hx
        simp only [Finset.mem_coe, G, Finset.mem_insert, Finset.mem_image,
          Finset.mem_univ, true_and] at hx
        rcases hx with rfl | ⟨r, rfl⟩
        · exact haS
        · exact hrep_mem r
      · intro n hn
        let r : Fin a := ⟨n % a, Nat.mod_lt n ha_pos⟩
        have hr : ∃ x ∈ S, x % a = r.val := ⟨n, hn, rfl⟩
        let m := Nat.find hr
        have hm_spec : m ∈ S ∧ m % a = r.val := Nat.find_spec hr
        have hm_le : m ≤ n := Nat.find_min' hr ⟨hn, rfl⟩
        have hm_eq_rep : rep r = m := by
          dsimp [rep]
          rw [dif_pos hr]
        have hmG : m ∈ G := by
          simp only [G, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
          exact Or.inr ⟨r, hm_eq_rep⟩
        have haG : a ∈ G := Finset.mem_insert_self a _
        have hmod : m % a = n % a := hm_spec.2
        have hdiv : a ∣ (n - m) := by
          have h1 : m + (n - m) = n := Nat.add_sub_of_le hm_le
          have h2 : (n - m) % a = 0 := by
            have := congrArg (· % a) h1
            omega
          exact Nat.dvd_of_mod_eq_zero h2
        rcases hdiv with ⟨q, hq⟩
        have hn_eq : n = m + q * a := by
          have h1 : m + (n - m) = n := Nat.add_sub_of_le hm_le
          rw [hq, mul_comm] at h1
          exact h1.symm
        rw [hn_eq]
        exact (AddSubmonoid.closure (G : Set ℕ)).add_mem
          (AddSubmonoid.subset_closure (Finset.mem_coe.mpr hmG))
          (nsmul_mem_of_mem (AddSubmonoid.subset_closure (Finset.mem_coe.mpr haG)) q)
  · push_neg at hpos
    refine ⟨∅, by simp, ?_⟩
    apply le_antisymm
    · rw [AddSubmonoid.closure_le]
      simp
    · intro n hn
      have hn0 : n = 0 := Nat.eq_zero_of_le_zero (hpos n hn)
      rw [hn0]
      exact (AddSubmonoid.closure _).zero_mem

/-- Elementary Frobenius theorem for two coprime positive integers: every `n ≥ a * b`
is a nonnegative integer linear combination `x * a + y * b`. -/
theorem frobenius_two_coprime {a b : ℕ} (ha : 0 < a) (hcop : Nat.Coprime a b)
    {n : ℕ} (hn : a * b ≤ n) : ∃ x y : ℕ, n = x * a + y * b := by
  haveI : NeZero a := ⟨Nat.ne_of_gt ha⟩
  let f : Fin a → Fin a := fun y => ⟨(y.val * b) % a, Nat.mod_lt _ ha⟩
  have hf_inj : Function.Injective f := by
    intro y₁ y₂ h
    have hmod : y₁.val * b ≡ y₂.val * b [MOD a] := congrArg Fin.val h
    have hy : y₁.val ≡ y₂.val [MOD a] := hmod.cancel_right_of_coprime hcop.symm
    apply Fin.ext
    rw [Nat.ModEq, Nat.mod_eq_of_lt y₁.isLt, Nat.mod_eq_of_lt y₂.isLt] at hy
    exact hy
  have hf_surj : Function.Surjective f := Finite.injective_iff_surjective.mp hf_inj
  obtain ⟨y, hy⟩ := hf_surj ⟨n % a, Nat.mod_lt n ha⟩
  have hymod : (y.val * b) % a = n % a := congrArg Fin.val hy
  have hy_le : y.val * b ≤ n := by
    have h1 : y.val * b ≤ a * b := Nat.mul_le_mul_right b (Nat.le_of_lt y.isLt)
    exact le_trans h1 hn
  have hdiv : a ∣ (n - y.val * b) := by
    have h1 : y.val * b + (n - y.val * b) = n := Nat.add_sub_of_le hy_le
    have h2 : (n - y.val * b) % a = 0 := by omega
    exact Nat.dvd_of_mod_eq_zero h2
  rcases hdiv with ⟨x, hx⟩
  refine ⟨x, y.val, ?_⟩
  have h1 : y.val * b + (n - y.val * b) = n := Nat.add_sub_of_le hy_le
  rw [hx] at h1
  linarith

/-- Any additive submonoid of `ℕ` containing a finite nonempty set `G` with at least one
positive element contains all sufficiently large multiples of `G.gcd id` (Section 6). -/
theorem addSubmonoid_eventually_all_gcd_multiples (S : AddSubmonoid ℕ) (G : Finset ℕ)
    (hGS : (G : Set ℕ) ⊆ S) (hpos : ∃ x ∈ G, 0 < x) :
    0 < G.gcd id ∧ ∃ N₀ : ℕ, ∀ k ≥ N₀, k * G.gcd id ∈ S := by
  classical
  induction G using Finset.induction_on with
  | empty =>
    rcases hpos with ⟨x, hx, _⟩
    exact absurd hx (Finset.notMem_empty x)
  | insert b G' hbG' ih =>
    have hbS : b ∈ S := hGS (Finset.mem_coe.mpr (Finset.mem_insert_self b G'))
    have hG'S : (G' : Set ℕ) ⊆ S := by
      intro x hx
      exact hGS (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hx)))
    by_cases hG'pos : ∃ x ∈ G', 0 < x
    · obtain ⟨hg'_pos, N', hN'⟩ := ih hG'S hG'pos
      set g' := G'.gcd id
      set g := Nat.gcd b g'
      have hgcd_eq : (insert b G').gcd id = g := by
        simp [g, g', Finset.gcd_insert]
      rw [hgcd_eq]
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right b hg'_pos
      refine ⟨hg_pos, ?_⟩
      by_cases hb0 : b = 0
      · subst hb0
        have hg_eq : g = g' := by simp [g]
        rw [hg_eq]
        exact ⟨N', hN'⟩
      · have hb_pos : 0 < b := Nat.pos_of_ne_zero hb0
        have hcop : Nat.Coprime (b / g) (g' / g) :=
          Nat.coprime_div_gcd_div_gcd hg_pos
        have hb_div_pos : 0 < b / g :=
          Nat.div_pos (Nat.le_of_dvd hb_pos (Nat.gcd_dvd_left b g')) hg_pos
        have hg'_div_pos : 0 < g' / g :=
          Nat.div_pos (Nat.le_of_dvd hg'_pos (Nat.gcd_dvd_right b g')) hg_pos
        refine ⟨N' * (g' / g) + (b / g) * (g' / g), ?_⟩
        intro k hk
        have hdiff : (b / g) * (g' / g) ≤ k - N' * (g' / g) := by omega
        obtain ⟨x, y, hxy⟩ := frobenius_two_coprime hb_div_pos hcop hdiff
        have hk_eq : k = x * (b / g) + (y + N') * (g' / g) := by
          have hle : N' * (g' / g) ≤ k := by omega
          have := Nat.add_sub_of_le hle
          rw [hxy] at this
          linarith
        have hkg : k * g = x * b + (y + N') * g' := by
          have hb_mul : (b / g) * g = b := Nat.div_mul_cancel (Nat.gcd_dvd_left b g')
          have hg'_mul : (g' / g) * g = g' := Nat.div_mul_cancel (Nat.gcd_dvd_right b g')
          calc
            k * g = (x * (b / g) + (y + N') * (g' / g)) * g := by rw [hk_eq]
            _ = x * ((b / g) * g) + (y + N') * ((g' / g) * g) := by ring
            _ = x * b + (y + N') * g' := by rw [hb_mul, hg'_mul]
        rw [hkg]
        exact S.add_mem (nsmul_mem_of_mem hbS x) (hN' (y + N') (by omega))
    · push_neg at hG'pos
      have hb_pos : 0 < b := by
        rcases hpos with ⟨x, hx, hxpos⟩
        rcases Finset.mem_insert.mp hx with rfl | hxG'
        · exact hxpos
        · exact absurd (hG'pos x hxG') (by omega)
      have hG'_zero : ∀ x ∈ G', x = 0 := fun x hx => Nat.eq_zero_of_le_zero (hG'pos x hx)
      have hgcd_G' : G'.gcd id = 0 := by
        rw [Finset.gcd_eq_zero_iff]
        intro x hx
        exact hG'_zero x hx
      have hgcd_eq : (insert b G').gcd id = b := by
        rw [Finset.gcd_insert, hgcd_G']
        simp
      rw [hgcd_eq]
      exact ⟨hb_pos, 0, fun k _ => nsmul_mem_of_mem hbS k⟩

/-- Exact UHF stage divisibility criterion (Theorem 2 combinatorial core):
for an unbounded divisibility chain `h j ∣ h (j+1)` and a nonzero additive submonoid `S`
with generating gcd `g > 0`, some stage `h j` belongs to `S` iff some stage is divisible by `g`. -/
theorem uhf_stage_in_monoid_iff_gcd_dvd (S : AddSubmonoid ℕ) (G : Finset ℕ)
    (hGS : (G : Set ℕ) ⊆ S) (hgen : AddSubmonoid.closure (G : Set ℕ) = S)
    (hpos : ∃ x ∈ G, 0 < x) (h : ℕ → ℕ)
    (hdvd : ∀ j, h j ∣ h (j + 1)) (hunb : ∀ M, ∃ j, M ≤ h j) :
    (∃ j, h j ∈ S) ↔ (∃ j, G.gcd id ∣ h j) := by
  have hdvd_le : ∀ {i j}, i ≤ j → h i ∣ h j := by
    intro i j hij
    induction hij with
    | refl => exact dvd_refl _
    | step _ ih => exact dvd_trans ih (hdvd _)
  have hg_dvd_S : ∀ n ∈ S, G.gcd id ∣ n := by
    intro n hn
    rw [← hgen] at hn
    refine AddSubmonoid.closure_induction (p := fun x _ => G.gcd id ∣ x) ?_ ?_ ?_ hn
    · intro x hx
      exact Finset.gcd_dvd (Finset.mem_coe.mp hx)
    · exact dvd_zero _
    · intro x y _ _ hx hy
      exact dvd_add hx hy
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨j, hg_dvd_S (h j) hj⟩
  · rintro ⟨j₀, hj₀⟩
    obtain ⟨hg_pos, N₀, hN₀⟩ := addSubmonoid_eventually_all_gcd_multiples S G hGS hpos
    obtain ⟨j₁, hj₁⟩ := hunb (N₀ * G.gcd id)
    let j := max j₀ j₁
    have hdiv : G.gcd id ∣ h j := dvd_trans hj₀ (hdvd_le (le_max_left j₀ j₁))
    have hge : N₀ * G.gcd id ≤ h j := by
      rcases hdiv with ⟨k, hk⟩
      have hj₁_le : h j₁ ∣ h j := hdvd_le (le_max_right j₀ j₁)
      by_cases hhj : h j = 0
      · rw [hhj]
        exact S.zero_mem |> fun _ => by
          -- handled below
          omega
      · exact le_trans hj₁ (Nat.le_of_dvd (Nat.pos_of_ne_zero hhj) hj₁_le)
    rcases hdiv with ⟨k, hk⟩
    by_cases hhj : h j = 0
    · exact ⟨j, by rw [hhj]; exact S.zero_mem⟩
    · have hk_ge : N₀ ≤ k := by
        have h1 : N₀ * G.gcd id ≤ G.gcd id * k := by rwa [← hk]
        have h2 : N₀ * G.gcd id ≤ k * G.gcd id := by linarith
        exact Nat.le_of_mul_le_mul_right h2 hg_pos
      refine ⟨j, ?_⟩
      rw [hk, mul_comm]
      exact hN₀ k hk_ge

end NormalOrbitMonoids
