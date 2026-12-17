/-
  ChordalRing/Main.lean
  Main theorem resolving the Javaid–Ismail–Salman–Ahmad–Slamin (2013) conjecture.
  Historical status: Gallian 20th ed. (2017), §6.2, and 27th ed. (2024), §6.2,
  list the (a,d)-antimagic statement as a conjecture. Gallian 29th ed. (2026),
  §5.3, ref. [1576], instead records a distinct super vertex-magic-total conjecture.
-/
import ChordalRing.Construction
import ChordalRing.Duality

namespace ChordalRing

/-- Main Theorem (Javaid–Ismail–Salman–Ahmad–Slamin 2013 Conjecture):
    For every m >= 2 (i.e. n = 4m >= 8) and every odd Delta with 3 <= Delta <= 4m - 3,
    CR_{4m}(1, Delta, 4m - 1) admits a (7m + 2, 1)-antimagic edge labeling,
    where 7m + 2 = (7n + 8) / 4. -/
theorem javaid_2013_chordal_ring_antimagic (m Δ : Nat) (hm : 2 ≤ m)
    (hΔ_lo : 3 ≤ Δ) (hΔ_hi : Δ ≤ 4 * m - 3) (hΔ_odd : Δ % 2 = 1) :
    ∃ f : Edge m → Nat, IsAntimagicLabeling m Δ (7 * m + 2) 1 (by omega) f := by
  let d := Δ / 2
  have hΔ_eq : Δ = 2 * d + 1 := by omega
  have hd_lo : 1 ≤ d := by omega
  have hd_hi : d ≤ 2 * m - 2 := by omega
  rw [hΔ_eq]
  by_cases hhalf : d ≤ m - 1
  · exact ⟨labelLower m d hm hd_lo hhalf, labelLower_isAntimagic m d hm hd_lo hhalf⟩
  · have hd' : 1 ≤ 2 * m - 1 - d := by omega
    have hd'_hi : 2 * m - 1 - d ≤ m - 1 := by omega
    have hlower := labelLower_isAntimagic m (2 * m - 1 - d) hm hd' hd'_hi
    exact ⟨pullbackLabel m (labelLower m (2 * m - 1 - d) hm hd' hd'_hi),
           isAntimagic_duality m d (7 * m + 2) 1 (by omega) (by omega) hlower⟩

#print axioms javaid_2013_chordal_ring_antimagic

end ChordalRing
