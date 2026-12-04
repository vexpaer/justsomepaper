# Corrections to the preserved manuscript

The original PDF, TeX, and source ZIP are retained unchanged. The following index ranges should be corrected in any revised manuscript.

1. **Three-term recurrence (manuscript Eq. (1)).** For `a_n`, the displayed homogeneous recurrence is valid for `n ≥ 2`. For `b_n = [z^n]e^{1/(1-z)}E_1(1/(1-z))`, the shifted homogeneous recurrence is valid for `n ≥ 3`, not `n ≥ 2`. At `n = 2`, the differential equation for the generating function gives the inhomogeneous initial relation `2b_2 - 3b_1 = 1`.

2. **Casoratian recurrence and linear companion identity.** Consequently, `nW_n = (n-2)W_{n-1}` and `S_n + S_{n-1} = 2(2n-1)σ_{n-1}` are to be stated for `n ≥ 3`. The initial values give `W_2 = -1/2`, so `n(n-1)W_n = -1` for all `n ≥ 2`. The quadratic identity `S_n^2 = 4n(n-1)σ_nσ_{n-1} + 1` follows from this Wronskian normalization.

3. **Sign of the companion asymptotic branch.** To justify `S_n ∼ -n^{1/2}S(n^{-1})` with `S(0)=1`, state that `a_n > 0` and use
   `b_n = -∫_0^1 e^{-s/(1-s)}s^{n-1} ds < 0` for `n ≥ 1`.
   Hence `S_n < 0`, fixing the negative square-root branch in the asymptotic identification.

These corrections affect only the stated starting indices and the explicit justification of the square-root branch. The formal coefficient argument uses the identities for sufficiently large `n`, and the Lean development formalizes the algebraic coefficient recurrence from BGG Corollary 15 rather than the analytic generating-function bridge.
