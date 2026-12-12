# Gallian–Schoenhard Conjecture 4.12: strongly even harmonious star forests

**Priority:** mathematics 🟡 provisional first · Lean 🟡 provisional first  
**Release:** v1.0.0, published only after the repository verification workflow succeeds.

## Result

The Gallian–Schoenhard (2014) conjecture is false. For every integer n ≥ 3 and every k ≥ n, the star forest S_n ∪ kP₂ is not strongly even harmonious.

The proof establishes a universal quadratic inequality for arbitrary star forests. If a star forest has q edges and t star components, with centers c_i and star sizes n_i, every strongly even harmonious labeling f must satisfy

(q+t)(q+t−1) + 2 Σᵢ (nᵢ−1)f(cᵢ) ≤ 2q(q+1).

For S_n ∪ kP₂, q=n+k and t=k+1. Dropping the nonnegative center term gives 2k² ≤ n(n+1). When k ≥ n and n ≥ 3, this is impossible because 2n² > n(n+1).

## Prior work and priority

- Gallian and Schoenhard, “Even harmonious graphs,” *AKCE International Journal of Graphs and Combinatorics* 11 (2014), 27–49, Theorem 4.11 and Conjecture 4.12.
- Gallian, *A Dynamic Survey of Graph Labeling*, 29th edition (2026), §4.6, pp. 144–145: p.144 gives the properly even harmonious definition and the additional strong edge-sum condition; p.145 still lists the star-forest statement as a conjecture.
- Henderson (2024) studies properly even harmonious labelings of unions of stars. That property omits the additional unreduced edge-sum restriction defining strongly even harmonious labelings, so it does not resolve Conjecture 4.12.

Targeted literature and public GitHub searches found no equivalent counterexample proof or Lean formalization. The mathematical and Lean priority claims are therefore **provisional**, not a certification of worldwide priority.

## Scope

1. The universal quadratic inequality is proved for arbitrary star forests.
2. The necessary bound 2k² ≤ n(n+1) holds for all n,k ≥ 1.
3. The conjecture is refuted for every n ≥ 3 by taking any k ≥ n.
4. An explicit construction proves S_n ∪ kP₂ strongly even harmonious for 1 ≤ k ≤ floor((n+1)/2).
5. Exact thresholds are established for n = 3,…,10 using the obstruction and eight finite witnesses. The general quadratic bound is only a necessary condition; no all-n sufficiency claim at that bound is made.
6. Single stars S_n are ruled out by a parity obstruction.

## Lean and independent verification

The Lean 4.36.0 project uses only Init and has no Mathlib dependency. Its master theorem is R115.gallian_schoenhard_2014_resolution in the source bundle's lean/R115/Main.lean. It covers the universal inequality, the infinite refutation family, single-star impossibility, the closed-form positive construction and exact iff results for n = 3, 4, 5. Additional Lean theorems include the general necessary bound and the finite gap witnesses through n = 10.

The supplied Gemini build report is accepted as passed under the project's verification policy. The repository CI independently replays lake build, checks the main module, runs the Python verifier and compiles the manuscript.

The Python verifier reports:
- 2,548 closed-form instances checked for 3 ≤ n ≤ 100;
- all 8 finite gap witnesses checked;
- the quadratic inequality sanity-checked on generated labelings;
- exhaustive backtracking for S₃ ∪ 3P₂ and S_n for 2 ≤ n ≤ 6;
- ALL_PASS.

The general inequality is proved in Lean; the Python checks are finite consistency tests, not a substitute for that theorem.

## Reproduce

1. Unzip r115_source_bundle_original.zip into a directory named source_bundle.
2. Run lake build and lake env lean R115/Main.lean inside source_bundle/lean/.
3. Run python3 verify_strongly_even_harmonious_stars.py.
4. Compile the manuscript twice with pdflatex; the CI workflow performs this and attaches the generated PDF to the release.

## Files

- gallian_schoenhard_star_forests.tex — audited manuscript source. The repository copy clarifies the scope of the quadratic bound and the distinction from Henderson's properly even harmonious problem.
- r115_source_bundle_original.zip — the supplied source bundle preserved as received; its Lean subproject is under lean/. The standalone TeX and Python files are the audited copies.
- verify_strongly_even_harmonious_stars.py — standalone finite verifier.
- The compiled manuscript PDF is attached to the GitHub release after CI succeeds.

## References

- [Gallian–Schoenhard (2014), *Even harmonious graphs*](https://www.tandfonline.com/doi/pdf/10.1080/09728600.2014.12088761)
- [Gallian (2026), *A Dynamic Survey of Graph Labeling*, 29th ed.](https://www.combinatorics.org/files/Surveys/ds6/ds6v29-2026.pdf)
- [Henderson (2024), *Properly even harmonious labeling of a union of stars*](https://ejgta.org/index.php/ejgta/article/view/1375)
