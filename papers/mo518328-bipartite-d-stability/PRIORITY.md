# Priority audit — MathOverflow 518328

## Mathematics: 🟡 provisional first-located, scoped result

The [original MathOverflow question](https://mathoverflow.net/questions/518328/d-stability-for-a-structured-bipartite-sign-pattern-is-this-characterised) already contains a separate 5×5 positive-stable/non-D-stable example and points to the classical low-order D-stability literature. The new scoped result is an exact rational 4×4 member of the same incidence family ($Y=P_4$, $\rho=19/20$) that is D-stable but not Lyapunov diagonally stable. Its 15 principal minors are positive; the exact Routh–Hurwitz polynomial $\Delta_3(DB_{sep})$ has 38 positive rational coefficients; and a rank-two PSD dual certificate rules out LDS.

Targeted searches for the exact matrix, its rational certificate values, the manuscript title, and the relevant D-stability/LDS terms in literature and public GitHub code did not locate a matching prior witness in this exact family. The MathOverflow page snapshot checked for this audit showed the question and original 5×5 example but no posted answer. This remains a provisional first-located claim, not a worldwide-first certification or a characterization of the full family.

The general distinction D-stability $\not\Rightarrow$ diagonal/Lyapunov diagonal stability is prior. The weighted-LDS sufficient condition is also standard and is not claimed as new. The original MO 5×5 example, classical Routh–Hurwitz criteria, and the known low-order D-stability theory are prior work.

## Lean: 🟡 partial first-located formalization

The supplied Lean 4.36.0 project contains seven files / 1,559 lines. Its supplied README reports `lake build` 16/16, zero `sorry`, zero `native_decide`, and only standard core axioms. Lean formalizes Q1 integer certificates, weighted-LDS lemmas and the 2×2 witness, a positivity lemma for a defined $I_2$ polynomial expression, and the P-matrix / non-LDS dual certificates for $B_{sep}$.

It does not formalize the Routh–Hurwitz spectral bridge, the $I_2$ identity connecting the defined expression to $\Delta_3(DB_{I_2})$, or the universal-in-$D$ positivity of $\Delta_3(DB_{sep})$. Thus the Lean work is a partial first-located formalization, not a complete formal proof of the headline D-stability claims. See [FORMALIZATION_AUDIT.md](FORMALIZATION_AUDIT.md).

## Sources checked

- [MathOverflow 518328](https://mathoverflow.net/questions/518328/d-stability-for-a-structured-bipartite-sign-pattern-is-this-characterised)
- Hershkowitz–Keller (2003), [DOI 10.1016/S0024-3795(02)00547-5](https://doi.org/10.1016/S0024-3795(02)00547-5)
- Johnson (1974), [Second, Third, and Fourth Order D-Stability (NIST PDF)](https://nvlpubs.nist.gov/nistpubs/jres/78B/jresv78Bn1p11_A1b.pdf)
- Kanovei–Logofet (1998), *D-stability of 4-by-4 matrices*
- Impram–Johnson–Pavani (2005), [The D-stability problem for 4×4 real matrices](https://www.researchgate.net/publication/251265258_The_D-stability_problem_for_44_real_matrices)


## 2026-12-31 continuation
[Complete-incidence scope](complete-incidence-p0-boundary/PRIORITY.md): exact singleton criterion and strict P counterexample for every nonsingleton size; distinct from the prior Y=P₄ witness, priority provisional.
