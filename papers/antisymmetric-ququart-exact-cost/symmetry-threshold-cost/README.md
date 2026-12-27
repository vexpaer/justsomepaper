# Optimal one-copy qubit extraction and formation at the isotropic and Werner separability thresholds

**Author:** Ximing Wang. **Version:** v1.8.0. **Status:** mathematical proof; no new Lean formalization.

- Exact local one-copy reduction to qubit pairs: matched two-plane projection maximizes expected formation for both symmetry families, even among complete separable instruments.
- True isotropic LOCC cost at fidelity \(1/d+\epsilon\) has order \(\epsilon^2\log(1/\epsilon)\) for every fixed dimension. The leading coefficient is bracketed, not evaluated in dimensions above two.
- For every fixed number of copies, the leading formation coefficient at the separable threshold equals the one-copy coefficient for both families. This does not justify taking the regularization limit first.

[PDF proof](symmetry-threshold-cost.pdf) · [LaTeX](symmetry-threshold-cost.tex) · [Scope and priority](PRIORITY.md). Replay exact scalar tests with `python3 verify_threshold.py`.
