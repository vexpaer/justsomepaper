# Full Character Spectra of Projective Systems — v1.0.0

Complete resolution of Conjecture 1 / Problem 5.1 of Shitao Li, Yang Li and Gaojun Luo, *Extremal character spectra of finite projective systems*, [arXiv:2610.42006v1](https://arxiv.org/abs/2610.42006v1) (2026-10-30).

For any field and integers 1 ≤ r ≤ k ≤ n, an r-FCS projective [n,k] system exists iff n − r + 1 < 2^(k − r + 1). The main new direction is unconditional necessity; the sharp boosted covering bound N ≤ (2^d − 1)(a + 2) and its sharpness are also established.

**Mathematical priority: Provisional. Lean priority: Provisional.** Searches of the source literature and public code repositories on 2026-11-30 did not identify an earlier complete proof or formalization. This is not a certification of worldwide priority. Credit Li–Li–Luo Theorem 1.2(i) (finite-field sufficiency), Theorem 1.2(ii), Proposition 3.3 (conditional necessity), Remark 3.4, and Alderson's [r=1 theorem](https://arxiv.org/abs/1807.11798). The coding-theoretic corollary uses the original projective-system correspondence and is not separately formalized.

Five main theorems are included in the original Lean source. The supplied package reports a successful build and standard-axiom-only audit; consult the repository's independent [Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/november-30-research-lean.yml) for the actual replay. This release workflow publishes only following successful CI.

Research, manuscript, formalization and computational checks were produced with Gemini as disclosed in the original manuscript. Archive assets retain original bytes.
