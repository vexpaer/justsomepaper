import ComplementaryEq.Basic
import ComplementaryEq.Conjecture6

namespace ComplementaryEq

/-!
# Main Theorems: Correction and Resolution of Conjecture 6
# of Kimberling & Moses (Journal of Integer Sequences 24, 2021, Article 21.3.3)
-/

/-- **Combined Resolution of Conjecture 6 (Kimberling & Moses, JIS 24, 2021, p. 8)**:
    For every `h ≥ 2` and `k ≥ 2`, there exists a unique complementary solution `(a, b)` of
    `a n = b (h * n) + b (k * h * n)` with `b 0 = 1`, and it satisfies:
    1. Exact initial terms `a 0 = 2`, `a j = j * h * (k + 1) + j + 3` (`1 ≤ j ≤ k`),
       exact recurrence `a n = a (n - 1) + a (n - (k + 1)) - a (n - (k + 2))` (`n ≥ k + 2`),
       and exact congruence characterization modulo `M(h, k) = (k + 1) * (h * (k + 1) + 1)`.
    2. Exact recurrence `b m = b (m - 1) + b (m - P(h, k)) - b (m - P(h, k) - 1)` (`m ≥ P(h, k) + 1`)
       with true lag `P(h, k) = h * (k + 1)^2 = (k + 2) * h * k + h`.
    3. The printed lag `m_conj = (k + 2) * h * k + h - 5` fails for EVERY `h ≥ 2, k ≥ 2` at `m = P(h, k) + 1`.
    4. The printed modulus `M_conj = (k + 1) * (2 * k + h + 1)` fails for EVERY `h ≥ 3, k ≥ 2`
       (and coincides with `M(h, k)` if and only if `h = 2`). -/
theorem kimberling_moses_conjecture_6 {h k : Nat} (hh : 2 ≤ h) (hk : 2 ≤ k) :
    (∃ a b, IsSolution h k 0 a b) ∧
    (∀ a b, IsSolution h k 0 a b →
      (a 0 = 2) ∧
      (∀ j, 1 ≤ j → j ≤ k → a j = j * h * (k + 1) + j + 3) ∧
      (∀ n, k + 2 ≤ n → a n = a (n - 1) + a (n - (k + 1)) - a (n - (k + 2))) ∧
      (∀ x, 1 ≤ x → ((∃ n, a n = x) ↔ ∃ j, j ≤ k ∧ x % modM h k = a j)) ∧
      (∀ m, perP h k + 1 ≤ m → b m = b (m - 1) + b (m - perP h k) - b (m - perP h k - 1)) ∧
      (b (perP h k + 1) ≠
        b (perP h k) + b (perP h k + 1 - ((k + 2) * h * k + h - 5)) -
          b (perP h k + 1 - ((k + 2) * h * k + h - 5) - 1)) ∧
      (3 ≤ h →
        ¬ (∀ x, 1 ≤ x →
          ((∃ n, a n = x) ↔
            ∃ j, j ≤ k ∧ x % ((k + 1) * (2 * k + h + 1)) = a j % ((k + 1) * (2 * k + h + 1)))))) := by
  refine ⟨⟨aSeq h k, bSeq h k, conjecture6_isSolution hh hk⟩, ?_⟩
  intro a b hs
  have hc := conjecture6_exact_characterization hh hk hs
  refine ⟨hc.1, hc.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.2, ?_, ?_⟩
  · have hlag := conjecture6_printed_lag_false hh hk hs
    simpa only [Nat.add_sub_cancel] using hlag
  · intro hh3
    exact conjecture6_printed_modulus_false hh3 hk hs


end ComplementaryEq
