# v1.0.0 — Exact all-diameter extremal order

For every (k\geq1),
\[
N_{\max}(k)=\left\lfloor\frac{9k^2+22k+11}{8}\right\rfloor.
\]
The manuscript proves a matching construction and universal upper bound, fully resolves Dalfó–Fiol–Reyes Conjecture 2.3 for even diameters, and extends the exact extremal formula to odd diameters.

- All-diameter optimality theorem: 🟡 provisional first proof.
- Universal upper bound and exact all-(k) Lean theorem: 🟡 provisional first formalization.
- Conjecture 2.4 lattice/sector construction: prior work in [TrureTuring commit 76aed8d](https://github.com/the-omega-institute/trureturing/commit/76aed8d3765fe7d337ba8256a950d7a1bd96eac0), 2026-09-29. No priority claim is made for that component.

At (k=1), Conjecture 2.4 gives (N=3), (a=1\equiv b=-5\pmod3). The two steps coincide, so the literal degree-two simple-digraph assertion fails. The corrected manuscript records this boundary.

This release is created only after Lean 4.36.0 build, theorem-axiom audit, Python verifier, and PDF compilation pass in GitHub Actions. Assets: corrected manuscript PDF, TeX source, Lean source archive, Python verifier, and axiom-audit log.
