# A pair condition for sum-free complements — Erdős Problem 949

**Author:** Ximing Wang.

**Status:** v0.1.0 research draft (12 December 2026). Conditional advance on [Erdős Problem 949](https://www.erdosproblems.com/949). The unrestricted ZFC question remains open. Mathematical priority is provisional; no Lean formalization or independent external review is claimed.

- [Manuscript (PDF)](manuscript.pdf) · [LaTeX source](manuscript.tex) · [Priority and prior work](PRIORITY.md) · [Finite rational check](verify_dilations.py) · [Citation](CITATION.cff)

## Main result

Let V be a rational vector space of singular cardinality κ and let S be sum-free, including the exclusion of doubles. For d in V define E_d = {b in S : b+d in S and b+d/2 outside S}. Theorem 1 proves that S misses A and A+A for some A of cardinality κ whenever, on sets Θ of arbitrarily large cardinality below κ, the cardinalities of E_{d(θ−θ')} for pairs θ,θ' in Θ and the specified finite collection of rational scales d have a common bound strictly below κ.

In particular, the conclusion follows if every coloring of unordered pairs of κ by cf(κ) colors has subsets of arbitrarily large size below κ on whose pairs the color range is bounded strictly below cf(κ).

The construction averages with a single center at each step. Under these operations every pair difference remains a dyadic multiple of an original pair difference. This leads to a criterion involving pairs and finitely many scales, compared with the prior bounded-partition criterion involving finite subsets of size at most 2^27. No strict separation between the set-theoretic partition principles is claimed. The manuscript also works for singular κ of countable cofinality under its stated pair condition.

## Verification

The paper proof is in the manuscript. To reproduce the finite rational calculation in Section 4 with Python 3:

```sh
python3 verify_dilations.py
```

The script exhausts the 512 combinations and checks the Schur-triple obstruction by exact rational arithmetic. It does not verify the infinite-cardinal argument. To build the PDF in a standard TeX Live installation:

```sh
pdflatex -halt-on-error manuscript.tex
pdflatex -halt-on-error manuscript.tex
```

AI-assisted research and manuscript development with ChatGPT.
