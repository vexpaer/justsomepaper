# Priority audit — Matsakis–Vandervelde Conjecture 6

## Verdict

- **Mathematical proof:** 🟡 provisional first proof.
- **Lean formalization:** 🟡 provisional first formalization.
- **Repository destination:** papers/matsakis-vandervelde-conjecture-6/. Both contributions are assessed as first, so the item belongs in papers/ only.

## Original problem

Peter Matsakis and Sam Vandervelde, [*A Motzkin-Inspired Bijection*](https://cs.uwaterloo.ca/journals/JIS/VOL25/Matsakis/matsakis2.pdf), *Journal of Integer Sequences* 25 (2022), Article 22.7.8, p. 10, Conjecture 6. The paper asks whether for every distinct $m_1,m_2\ge2$ there exists $n$ with $M_{m_1,n}<M_{m_2,n}$.

The submitted manuscript proves this for every pair and establishes eventual dominance for all sufficiently large $n$ when $m_1<m_2$.

## Literature and code searches

The following targeted searches were checked:

- [Google Scholar: exact original paper title](https://scholar.google.com/scholar?q=%22A+Motzkin-Inspired+Bijection%22).
- [arXiv: Matsakis, Vandervelde and Motzkin](https://arxiv.org/search/?query=Matsakis+Vandervelde+Motzkin&searchtype=all).
- [GitHub code search: Matsakis + Vandervelde + Motzkin](https://github.com/search?q=%22Matsakis%22+%22Vandervelde%22+%22Motzkin%22&type=code).
- [GitHub code search: m-MOT](https://github.com/search?q=%22m-MOT%22+Motzkin&type=code).
- [GitHub code search: original-paper citation key](https://github.com/search?q=%22MatsakisVandervelde2022%22&type=code).
- The current vexpaer/justsomepaper papers/ and formalizations/ directory listings contain no earlier Matsakis–Vandervelde or generalized-Motzkin entry.

These searches found the original conjecture but no later complete proof and no equivalent public Lean implementation. This supports provisional priority, not a claim of exhaustive worldwide certification.

## Lean status

The supplied package pins Lean 4.36.0 and reports a clean lake build, 90 theorems, no sorry/admit, and only the core axioms [propext, Classical.choice, Quot.sound]. The source contains four proof modules plus the main theorem. The Python verifier was run independently and passed its brute-force/DP comparisons, original-table checks, balanced-block checks and threshold computations.

The repository CI adds a named-theorem axiom audit and repeats the Lean build and Python checks. The Lean priority assessment remains provisional because public code searches are not exhaustive.

## Scope boundary

The result resolves **Conjecture 6**. It proves eventual dominance after an explicit threshold; it does not prove Conjecture 7's stronger persistence claim from the first crossover. The threshold is explicit but conservative.
