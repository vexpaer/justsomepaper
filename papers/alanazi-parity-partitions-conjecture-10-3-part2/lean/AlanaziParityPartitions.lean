import AlanaziParityPartitions.Regime1a
import AlanaziParityPartitions.Regime1b
import AlanaziParityPartitions.Regime2

/-!
# Proof of Conjecture 10.3 (Part 2) of Alanazi, Kalita, Mahanta, and Saikia (arXiv:2611.38934v1)

**Main Theorem (`alanazi_conjecture_10_3_part2`):**
In Convention (BW), for `n = 23` and all `n ≥ 25`,
$$p_{ou}^{ed,(BW)}(n) > 2\,p_{ed}^{ou,(BW)}(n).$$
-/

namespace AlanaziParityPartitions

/-- **Main Theorem** (Alanazi–Kalita–Mahanta–Saikia, arXiv:2611.38934v1, Conjecture 10.3, Part 2):
    In Convention (BW), `p_{ou}^{ed}(n) > 2 * p_{ed}^{ou}(n)` for `n = 23` and all `n ≥ 25`. -/
theorem alanazi_conjecture_10_3_part2 (n : Nat) (hn : n = 23 ∨ 25 ≤ n) :
    2 * p_ed_ou_BW n < p_ou_ed_BW n := by
  by_cases h1 : n ≤ 58
  · exact regime1a (by rcases hn with rfl | h; exact Or.inl rfl; exact Or.inr ⟨h, h1⟩)
  · by_cases h2 : n ≤ 596
    · exact regime1b (by omega) h2
    · by_cases h3 : n ≤ 3319
      · exact regime2 (by omega) h3
      · exact regime3 (by omega)

end AlanaziParityPartitions
