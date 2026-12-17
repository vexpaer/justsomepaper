# WOWII Conjecture 434e — scoped Lean formalization

**Disposition (2026-12-12):** mathematical proof priority 🟡 unresolved and not claimed; Lean priority 🟡 provisional first formalization of this exact partial package. The full conjecture remains open.

## Problem

Written on the Wall II Conjecture 434e asks whether every finite simple connected graph with more than three vertices satisfies

\[ i(G) \le \mathrm{SW}(G^c)-\operatorname{ecc}(C)+2, \]

where \(i(G)\) is the independent domination number, \(\mathrm{SW}\) is the Szekeres–Wilf number of the complement, and \(C\) is the center.

- [Official DeepMind formalization](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/WrittenOnTheWallII/GraphConjecture434e/)
- [Official Lean source](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/WrittenOnTheWallII/GraphConjecture434e.lean)
- [UHD Written on the Wall II register](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/)

## Prior-art and priority audit

1. **The full conjecture remains open in the official statement repository.** The current official entry is tagged `research open` and its theorem body remains `sorry`.
2. **An earlier proof claim exists.** The merged [DeepMind PR #9652](https://github.com/google-deepmind/formal-conjectures/pull/9652) records that Zixuan He’s preprint, DOI [10.5281/zenodo.24670206](https://doi.org/10.5281/zenodo.24670206), claims proofs of both WOWII 434d and 434e. The PR author explicitly says the arguments were not checked and leaves 434e `research open`. The DOI target could not be independently retrieved during this audit. Accordingly, this project makes no first-proof claim; mathematical priority is unresolved.
3. **The base greedy inequality is prior.** The manuscript’s \(i(G)\le 1+\delta(G^c)\) is exactly Berge’s standard bound \(i(G)\le n-\Delta(G)\), since \(1+\delta(G^c)=n-\Delta(G)\). See the [independent-domination survey, §2.1](https://www.sciencedirect.com/science/article/pii/S0012365X13000083/pdf#page=2).
4. **Lean priority is scoped and provisional.** The official 434e statement has no proof, and the merged PR #9652 states that the earlier preprint has no Lean proof. Targeted public GitHub searches found no equivalent Lean artifact for this package. The claim is limited to the partial statements listed below; it is not a formalization of the full conjecture.

## What the Lean project proves

The supplied five-module, 1,112-line Lean 4.36.0 project uses only `Init` and models finite simple graphs as `SGraph n` over `Fin n`, rather than Mathlib’s `SimpleGraph`. `Graph434e/Main.lean` includes `#print axioms` checks for ten principal declarations.

- Greedy independent-domination extension and the bound \(i(G)\le 1+\deg_{G^c}(v)\).
- The minimum-complement-degree bound and its comparison with the Szekeres–Wilf number.
- The center-eccentricity-at-most-one case.
- The implication \(\alpha(G)\le2\Rightarrow\operatorname{ecc}(C)\le1\), and the resulting \(\alpha(G)\le2\) / \(\mathrm{SW}(G^c)\le1\) cases.
- The disjoint-edge greedy-saving lemma and its general path-based corollary.

**Not formalized:** the full Conjecture 434e, the manuscript’s Theorem 4 (`ecc(C)=2` structural reduction), and the remaining open regimes. The Lean archive contains no `sorry`, `admit`, or custom `axiom` declaration; the supplied report states `lake build` 14/14 and only standard Lean axioms.

## Manuscript audit and exclusions

- Theorem 1’s base inequality is classical (Berge), so it is not counted as a new mathematical result.
- The manuscript’s Theorem 4 is not in the Lean project. Its `|A|=1` argument has a degree-count inconsistency: after accounting for the `d−1` complement-neighbors in `N_{G^c}(v)`, the stated lower bound `deg_{G^c}(u) ≥ d+1` forces at least two additional complement-neighbors in `N_G(v)`, not at most one. Theorem 4 is therefore excluded from the verified scope.
- The original Python verifier was executed during intake and passed all four groups: 992 connected graphs on 4–7 vertices, 16 tight-family witnesses, and 963 connected randomized complement-degenerate graphs, with zero counterexamples. These finite checks do not prove the conjecture.

## Reproduction

```bash
tar -xzf wowii_434e_lean.tar.gz
cd wowii_434e_lean
lake build
cd ..
python verify_wowii_434e.py
```

The repository workflow replays the Lean build, prints the axiom audit, and runs the Python verifier. [CI run #1 passed](https://github.com/vexpaer/justsomepaper/actions/runs/48974899988); [release v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/wowii-434e-partial-lean-v1.0.0) was published with the source artifacts.

## Preserved source artifacts

- `wowii_434e_lean.tar.gz` — original Lean archive.
- `verify_wowii_434e.py` — original Python verifier.
- `paper/original.pdf` — original manuscript PDF.
- `paper/source.tex` — TeX source reconstructed paragraph-for-paragraph from the supplied Google Doc.
- [Original Drive folder](https://drive.google.com/drive/folders/143F6a3UnO7pBgmxaLr1HRH8TTMQ_LWcJ) — moved to the requested archive folder after intake.