# Priority and prior work

## Mathematical priority — 🟡 provisional first

Gallian and Schoenhard (2014), Conjecture 4.12, asserts that every star forest with at least one star of size at least three is strongly even harmonious. Gallian's 29th-edition Dynamic Survey of Graph Labeling (2026), §4.6, p.145, still records the statement as a conjecture.

The new result proves a universal quadratic excess inequality and derives 2k² ≤ n(n+1) for S_n ∪ kP₂. Thus S_n ∪ kP₂ is a counterexample whenever n ≥ 3 and k ≥ n. Henderson (2024) studies the related properly even harmonious property of unions of stars, without the additional strong unreduced-edge-sum restriction.

Targeted literature searches found no equivalent resolution. The priority claim remains provisional.

## Lean priority — 🟡 provisional first

The standalone Lean 4.36.0, Init-only project formalizes the universal inequality, the counterexample family, the single-star parity obstruction, the explicit positive construction and exact iff classifications for n = 3, 4, 5. It also formalizes the finite witnesses that close the threshold gap through n = 10.

Targeted public GitHub code searches for the conjecture, the named definition and the Gallian–Schoenhard star-forest problem found no equivalent Lean implementation. The supplied Gemini build report is treated as passed; the repository CI replays the build. Lean priority remains provisional.

## Attribution

- Gallian–Schoenhard (2014): original strongly even harmonious definition, Theorem 4.11 and Conjecture 4.12.
- Gallian (2026): current survey statement and definition clarification.
- Henderson (2024): related properly even harmonious star-union results; not a solution of the strong conjecture.
