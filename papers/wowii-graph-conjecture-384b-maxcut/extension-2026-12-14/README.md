# WOWII Conjecture 384b — further partial progress (2026-12-14)

This extension supplements the earlier [Max-Cut partial result](../README.md). Theorem 1 (the Max-Cut bound), Theorem 2 (the distinct triangle-count bound), and Theorem 3 (the low-triangle-count closure) restate or strengthen results already in that earlier package; they are not claimed as new.

## New mathematical contributions

- **Theorem 4 — Vertex-removal Max-Cut bound.** For every \(u\in V_3\),
  \[
  2\gamma_2(G)\le 2n-(|V_3|-1+|N_2(u)|),
  \]
  where \(N_2(u)\) is the set of degree-two neighbors of \(u\). This closes the conjecture if some \(u\in V_3\) has at least three such neighbors, or at least two when \(|V_3|\) is even.
- **Theorem 5 — small-\(V_3\) closure.** Conjecture 384b holds for all connected simple graphs with \(|V_3|\le4\).

The full conjecture remains open. The remaining theorem-level regime is \(|V_3|\ge5\) and \(|T(G)\cap\{0,1\}|=2\), with \(\max_{u\in V_3}|N_2(u)|\le1\) when \(|V_3|\) is even and \(\max_{u\in V_3}|N_2(u)|\le2\) when \(|V_3|\) is odd. The potentially unresolved boundary values are \(|T(G)|\in\{|V_3|+1,|V_3|+2\}\) for even \(|V_3|\), and \(|T(G)|=|V_3|+2\) for odd \(|V_3|\).

## Lean and computational verification

- Lean 4.36.0, Init-only, five theorem modules plus the root file.
- Supplied Lean report: 14/14 Lake jobs, zero sorry, zero admit, zero native_decide, zero warnings; only standard core axioms.
- Theorems 1–5 are fully formalized. The unresolved general case is not claimed as formalized.
- Python verifier: 994 connected graphs on 3–7 vertices; 8,262 configurations for \(|V_3|=5\); 113,724 configurations for \(|V_3|=6\); 667 random connected graphs on 8–12 vertices. All four suites passed in the supplied run.
- The finite core-and-attachment checks do not establish a universal reduction for all graphs with \(|V_3|=5\) or \(6\).

## Priority

- Mathematical priority for the **new Theorems 4–5 only**: 🟡 provisional first.
- Lean priority for the **new Theorems 4–5 only**: 🟡 provisional first.
- Theorem 1–3 overlap with the December 12, 2026 repository entry. No claim is made that the full Conjecture 384b has been solved.
