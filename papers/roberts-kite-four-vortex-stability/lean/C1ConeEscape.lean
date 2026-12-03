module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Tactic

@[expose] public section

open Filter Metric Topology

namespace KiteDynamics

variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- One step preserves the unstable cone if its two diagonal linear
blocks have a strict gap and the full nonlinear error is small. -/
theorem unstable_cone_step {f : U × V → U × V} {A : U →L[ℝ] U} {B : V →L[ℝ] V}
    {a b e : ℝ} (hgap : b + 2 * e ≤ a)
    (hA : ∀ u, a * ‖u‖ ≤ ‖A u‖) (hB : ∀ v, ‖B v‖ ≤ b * ‖v‖)
    {p : U × V} (hp : ‖p.2‖ ≤ ‖p.1‖) (hb : 0 ≤ b)
    (hre : ‖f p - (A p.1, B p.2)‖ ≤ e * ‖p‖) :
    ‖(f p).2‖ ≤ ‖(f p).1‖ ∧ (a-e) * ‖p.1‖ ≤ ‖(f p).1‖ := by
  rw [show ‖p‖ = ‖p.1‖ by rw [Prod.norm_def, max_eq_left hp], Prod.norm_def] at hre
  have he₁ : ‖(f p).1 - A p.1‖ ≤ e * ‖p.1‖ :=
    (le_max_left _ _).trans hre
  have he₂ : ‖(f p).2 - B p.2‖ ≤ e * ‖p.1‖ :=
    (le_max_right _ _).trans hre
  have hlow : (a-e) * ‖p.1‖ ≤ ‖(f p).1‖ := by
    have htri : ‖A p.1‖ ≤ ‖(f p).1‖ + ‖(f p).1 - A p.1‖ := by
      have h := norm_sub_le (f p).1 ((f p).1 - A p.1)
      rwa [sub_sub_cancel] at h
    linarith only [hA p.1, htri, he₁]
  have hhigh : ‖(f p).2‖ ≤ (b+e) * ‖p.1‖ := by
    have htri : ‖(f p).2‖ ≤ ‖(f p).2 - B p.2‖ + ‖B p.2‖ := by
      have h := norm_add_le ((f p).2 - B p.2) (B p.2)
      rwa [sub_add_cancel] at h
    linarith only [hB p.2, htri, he₂, mul_le_mul_of_nonneg_left hp hb]
  exact ⟨hhigh.trans ((mul_le_mul_of_nonneg_right (by linarith only [hgap]) (norm_nonneg _)).trans hlow), hlow⟩

/-- A uniformly expanding cone leads to actual orbit escape, not merely
growth of formal linear iterates. The starting point can be arbitrarily
small and changes only the unstable component. -/
theorem unstable_cone_orbit_escape {f : U × V → U × V}
    {r c : ℝ} (hr : 0 < r) (hc : 1 < c) {u : U} (hu : u ≠ 0)
    (hstep : ∀ p, ‖p‖ < r → ‖p.2‖ ≤ ‖p.1‖ →
      ‖(f p).2‖ ≤ ‖(f p).1‖ ∧ c * ‖p.1‖ ≤ ‖(f p).1‖) :
    ∀ δ > 0, ∃ p : U × V, p.2 = 0 ∧ ‖p‖ < δ ∧
      ∃ n : ℕ, r ≤ ‖(f^[n]) p‖ := by
  intro δ hδ
  let s := min (δ / 2) (r / 2)
  have hs : 0 < s := lt_min (by linarith) (by linarith)
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let p : U × V := ((s / ‖u‖) • u, 0)
  have hx : ‖p.1‖ = s := by
    change ‖(s / ‖u‖) • u‖ = s
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hs hun), div_mul_cancel₀ _ hun.ne']
  have hp : ‖p‖ = s := by
    rw [Prod.norm_def, hx, show p.2 = 0 from rfl, norm_zero, max_eq_left hs.le]
  refine ⟨p, rfl, hp.trans_lt ((min_le_left _ _).trans_lt (by linarith)), ?_⟩
  by_contra! hb
  have hcone (n : ℕ) : ‖((f^[n]) p).2‖ ≤ ‖((f^[n]) p).1‖ ∧
      c^n * s ≤ ‖((f^[n]) p).1‖ := by
    induction n with
    | zero => simp [hx, hs.le, show p.2 = 0 from rfl]
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨hnext, hmul⟩ := hstep ((f^[n]) p) (hb n) ih.1
      refine ⟨hnext, ?_⟩
      calc
        c^(n+1) * s = c * (c^n*s) := by rw [pow_succ]; ring
        _ ≤ c * ‖((f^[n]) p).1‖ :=
          mul_le_mul_of_nonneg_left ih.2 (by linarith)
        _ ≤ _ := hmul
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (r / s) hc
  have hnr : r < c^n * s := (div_lt_iff₀ hs).mp hn
  have hn' : c^n * s ≤ ‖(f^[n]) p‖ :=
    (hcone n).2.trans (by rw [Prod.norm_def]; exact le_max_left _ _)
  exact (hnr.trans_le hn').not_ge (hb n).le

/-- A differentiable map with a strictly expanding block separated from
the complementary block is unstable at its fixed point. The result uses
the actual nonlinear map and only differentiability at the fixed point. -/
theorem unstable_of_block_fderiv {f : U × V → U × V} {A : U →L[ℝ] U} {B : V →L[ℝ] V}
    {a b : ℝ} (ha : 1 < a) (hb : 0 ≤ b) (hgap : b < a) {u : U} (hu : u ≠ 0)
    (h0 : f 0 = 0) (hD : HasFDerivAt f (A.prodMap B) 0)
    (hA : ∀ x, a * ‖x‖ ≤ ‖A x‖) (hB : ∀ y, ‖B y‖ ≤ b * ‖y‖) :
    ∃ r > 0, ∀ δ > 0, ∃ p : U × V, p.2 = 0 ∧ ‖p‖ < δ ∧
      ∃ n : ℕ, r ≤ ‖(f^[n]) p‖ := by
  let e := min ((a-b)/2) ((a-1)/2)
  have he : 0 < e := lt_min (by linarith) (by linarith)
  have h₁ : b + 2 * e ≤ a := by linarith only [min_le_left ((a-b)/2) ((a-1)/2)]
  have h₂ : 1 < a-e := by linarith only [ha, min_le_right ((a-b)/2) ((a-1)/2)]
  have hrem : ∀ᶠ p in 𝓝 (0 : U × V), ‖f p - (A p.1, B p.2)‖ ≤ e * ‖p‖ := by
    simpa [h0, Prod.map] using hD.isLittleO.bound he
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hrem
  refine ⟨r, hr, unstable_cone_orbit_escape hr h₂ hu ?_⟩
  intro p hp hc
  exact unstable_cone_step h₁ hA hB hc hb (hball p (by simpa [dist_zero_right] using hp))

end KiteDynamics
