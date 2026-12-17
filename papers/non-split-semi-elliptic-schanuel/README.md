# Non-Split Semi-Elliptic and Weierstrass Sigma Schanuel

**Status: Pending. The draft's main field bound is false as stated.** The [field audit](FIELD-AUDIT.md) gives a skew-pair counterexample even with independent algebraic elliptic logarithms. Its split logarithm passes the printed test, but the Serre normalization cancels it exactly; the field has transcendence degree at most eight, versus the claimed nine.

The [manuscript](paper.tex) retains the original argument and the local connection calculations for inspection, with the failed claim and dependent corollaries marked as archived. It does not prove Bertolin's conjectures. The necessary split-coordinate adjustment is explicit, but a revised general field bound is not proved. The counterexample does not refute the OpenAI period-orbit theorem.

- [Counterexample and necessary correction](FIELD-AUDIT.md)
- [Unbounded degree shortfall with one fixed algebraic argument](UNBOUNDED-GAP.md): the archived bound exceeds a proven upper bound by at least N−1.
- [Exact calibration for all integer-matrix split characters](SPLIT-CHARACTERS.md) in the non-CM case. This does not prove a new lower bound.
- [CM split-character calibration and the exact parity obstruction](SPLIT-CHARACTERS-CM.md). This does not prove the general lower bound.
- [Numerical replay of the skew cancellation](verify_skew_counterexample.py); not a transcendence proof
- [Earlier identity checks](verify_non_split_semi_elliptic.py); their scope does not verify the general field bound
- [Related varying-moduli audit and independently supported torsion results](../varying-moduli-non-split-semi-elliptic/FIELD-AUDIT.md)
- [O.W.L. assessment](RATING.md). The project remains Pending and is not Lean-formalized.
