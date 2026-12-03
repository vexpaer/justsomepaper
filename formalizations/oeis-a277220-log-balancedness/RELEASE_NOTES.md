# OEIS A277220 — Lean formalization v1.0.0

This release packages the Lean 4.36.0 formalization of Kowitz–Zhao (2026), Journal of Integer Sequences 29, Article 26.5.8, Conjecture 26.

**Verified scope:** positivity of the Catalan–Fibonacci binomial convolution for n ≥ 1, log-convexity for n ≥ 2, and log-concavity of the factorial-normalized sequence for n ≥ 2. The top-level theorem is FibCatalan.conjecture_26_log_balanced.

**Priority:** this release claims provisional Lean-formalization priority only. The mathematical theorem was already proved in Tencent-Hunyuan/Hyra-results, HYM002, publicly committed on 2026-12-01 ([commit 9d645385](https://github.com/Tencent-Hunyuan/Hyra-results/commit/9d645385dc592bc1126739a579031fc542e59ab1)). No first-mathematical-proof claim is made.

The release includes the original Lean ZIP, archived manuscript PDF/LaTeX, Python verifier, and the CI build and axiom-audit reports.
