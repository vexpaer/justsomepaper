# Matsakis–Vandervelde Conjecture 6 — Generalized Motzkin Numbers

**Mathematics:** 🟡 provisional first proof  
**Lean:** 🟡 provisional first formalization  
**O.W.L.:** 🐈 P (57/100)

## Result

Let $M_{m,n}$ count the $m$-multiple occurrence tableaux introduced by Matsakis and Vandervelde. Their 2022 paper, *A Motzkin-Inspired Bijection*, posed Conjecture 6:

$$
\forall m_1\ne m_2\ge2,\quad \exists n\ge0:\ M_{m_1,n}<M_{m_2,n}.
$$

This project proves the conjecture for every distinct pair. It also proves a stronger eventual-dominance statement: whenever $2\le m_1<m_2$, there is an explicit $N_0(m_1,m_2)$ such that

$$
M_{m_1,n}<M_{m_2,n}\qquad\text{for every }n\ge N_0(m_1,m_2).
$$

The reverse initial lead is also established:
$M_{m_2,m_1}=1<2\le M_{m_1,m_1}$.

## Proof architecture

1. Encode each $m$-MOT as a ballot-constrained word over $\{0,1,\ldots,m\}$.
2. Prove that the balanced count profile maximizes the corresponding multinomial fiber, yielding a central multinomial lower bound.
3. Construct an injective three-phase map: an initial buffer, any sequence of balanced blocks, and a cleanup buffer.
4. Compare the resulting exponential lower bound with the alphabet-size upper bound $(m_1+1)^n$.

The proof is elementary and constructive; it does not use Stirling's approximation or analytic combinatorics. The threshold is explicit but deliberately conservative. For $(m_1,m_2)=(2,3)$, the manuscript gives the certified threshold $N_0=1630$, while the first computed crossover is $n=13$.

## Formalization and verification

The source archive contains:

- Pure Lean 4.36.0 project (four proof modules, main entry point and named-theorem axiom audit).
- The complete manuscript source in paper/manuscript.tex.
- verify.py, an independent zero-dependency Python 3 checker.

The supplied Lean report records a clean build, 90 theorems, zero sorry/admit, zero custom axioms, and only Lean's core axioms. The repository CI repeats the build and checks the named theorem axioms, runs the Python verifier, and compiles the manuscript.

### Reproduce

~~~bash
mkdir motzkin-check && cd motzkin-check
tar -xzf source-package.tar.gz
cd lean
lake clean && lake build
lake env lean AxiomAudit.lean
cd ..
python3 verify.py
~~~

The CI-built PDF and source archive are attached to the [v1.0.0 release](https://github.com/vexpaer/justsomepaper/releases/tag/matsakis-vandervelde-conjecture-6-v1.0.0).

## Scope

This resolves Conjecture 6. It does **not** prove Conjecture 7 (that every first crossover persists at every later index), nor does it give an exact asymptotic formula for $M_{m,n}$.
