# Counterexamples and infinite join families for b⁺-vertex and b⁺-edge critical graphs

**Author:** Ximing Wang.

Provisional first resolution of Problems 4.13 and 4.14 of [Ikhlef Eschouf and Blidia (2015)](https://doi.org/10.7494/OpMath.2015.35.2.171), p. 178. The 9-vertex graph C₉(1,3) has b=3; deleting any vertex or edge yields b=4. Its k-fold joins yield simultaneous counterexamples for every k≥1. The manuscript also proves the general edge-critical join theorem for factors that are both vertex- and edge-critical, including the cross-edge lower bound.

## Priority
- Mathematical priority: provisional, restricted to the simultaneous counterexample, infinite family, and general edge-critical join theorem. The original 2015 Proposition 3.5 already proves the vertex-critical join equivalence; its Lemma 2.2 cites Hoàng–Kouider (2005) for join additivity. Proposition 4.11 and Corollary 4.12 cover specified base factors. These are prior results.
- Literature and code searches (arXiv, ProbXiv, MathDB, GitHub; December 3, 2026) did not identify an equivalent earlier resolution or Lean formalization. See [original PDF](https://www.opuscula.agh.edu.pl/vol35/2/art/opuscula_math_3512.pdf), [2018 survey](https://doi.org/10.1016/j.dam.2017.08.008), and [GitHub code search](https://github.com/search?q=BPlusCritical&type=code). Negative search is not proof of absolute priority.
- Lean priority: provisional. Gemini reports pure Lean 4.36.0, 10/10 build jobs, zero errors/warnings, zero sorry/native_decide, standard kernel axioms only. Source ZIP contains all four Lean files and Lake metadata; CI replay pending.

## Manuscript caveat
The submitted PDF and TeX are preserved unchanged. Proposition 3.1's textual upper-bound argument for five colors incorrectly assumes that neighbors of a singleton color class are necessarily the unique b-vertices of their respective classes; the case analysis for four colors also requires correction. The finite conclusion is supported independently by exhaustive proper-color partition enumeration: b(C₉)=3 and the vertex and two edge orbit representatives each have b=4. The supplied Python verifier also passed all checks, including 9 vertex deletions, 18 edge deletions and 81 cross-edge deletions of the double join. The general join proof uses neighborhood saturation and a shared color on the removed cross-edge endpoints; it is independent of the flawed hand-written finite case analysis. Treat the manuscript as provisional pending prose repair.

## Reproduce
```sh
unzip BPlusCritical_Lean4_v4.36.0.zip
cd BPlusCritical
lake build
python3 verify.py
```

Main theorems: `BPlusCritical.disproof_problem_4_13`, `BPlusCritical.disproof_problem_4_14`, `BPlusCritical.infinite_family_bPlus_critical`. The original source archive is retained intact. CI builds and audits these statements and publishes a release on success.
