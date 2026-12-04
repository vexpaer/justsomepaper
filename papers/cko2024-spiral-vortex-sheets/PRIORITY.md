# Priority review — CKO 2024 symmetric logarithmic spiral vortex sheets

Review date: 2026-12-04  
Mathematics: 🟡 **provisional first proof**  
Lean: 🟡 **provisional first formalization**

## 1. Original problem and prior results

T. Cieślak, P. Kokocki, and W. S. Ożański, “Linear Instability of Symmetric Logarithmic Spiral Vortex Sheets,” *Journal of Mathematical Fluid Mechanics* 26 (2024), Article 21:

- [arXiv:2305.08764](https://arxiv.org/abs/2305.08764)
- [Journal DOI](https://doi.org/10.1007/s00021-023-00847-y)

The original paper derives the \(2\times2\) linearized Birkhoff–Rott system and proves that the non-collinearity condition
\[
\operatorname{Im}\!\left(\overline{(c_0-c^-)}(c_0-c^+)\right)\ne0
\]
implies a growing mode. This is the criterion in the original Eq. (1.11), with the matrix in Eq. (1.17). The authors establish the condition in a restricted asymptotic regime and then state the almost-everywhere conjecture in the prose immediately after Eq. (1.11).

The label “Conjecture (1.11)” used in the supplied draft is shorthand for that conjecture about the condition; Eq. (1.11) itself is the geometric condition, not a separately numbered conjecture.

## 2. Mathematical priority

**Status: 🟡 provisional first proof.**

Theorem 1 in the supplied manuscript formalizes the known spectral implication from the original paper. It is credited as prior work.

The claimed new mathematical results are:

- an explicit high-frequency threshold valid for every \(M\geq3\) and \(a>0\);
- finiteness of the exceptional frequency set for every fixed \(M,a\), rather than merely an almost-everywhere assertion;
- a construction, for every \(M\geq3\), of some \(a>0\) and admissible \(\alpha_*\) where collinearity occurs.

The source article leaves the almost-everywhere question open and does not contain these three results.

### Search evidence

Targeted searches performed on 2026-12-04:

- exact title, author names, arXiv identifier, and the almost-everywhere non-collinearity statement across arXiv and indexed mathematical literature;
- exact phrases concerning a finite zero set and an effective large-frequency instability bound;
- GitHub code/repository searches for CKO2024, SpiralInstability, the paper title, and the authors' names;
- the current vexpaer/justsomepaper repository, including papers/ and formalizations/.

No earlier equivalent proof or counterexample construction was found. This is a documented search result, not a certification that no unpublished or unindexed work exists.

## 3. Lean priority

**Status: 🟡 provisional first formalization.**

The supplied package contains a pure Lean 4.36.0 development with no Mathlib dependency. The source inventory reports 6,287 lines and 283 theorem/lemma declarations. A source scan found no sorry, admit, custom axiom, or opaque declarations. The supplied README reports a successful Lean build and the standard axiom dependencies only:
propext, Classical.choice, and Quot.sound.

GitHub searches for the theorem identifiers, paper title, author names, and CKO2024 returned no equivalent public Lean project. The new repository CI rebuilds the package and prints axiom dependencies for all four main theorems.

## 4. Scope and limitations

- The spectral criterion in Theorem 1 is prior CKO work, not a novel theorem.
- The new finite-zero theorem is formalized section-wise for each fixed \(M,a\). The elementary joint-continuity/measurability and Fubini implication to the two-parameter statement are explained in the manuscript but are not a separate Lean theorem.
- The collinear-zero construction shows that the sufficient non-collinearity condition can fail at admissible parameters. It does not prove nonlinear stability at those parameters.
- The physical interpretation of the matrix result remains subject to the original parameter compatibility relation for an actual Alexander spiral solution.

Priority remains provisional pending independent external confirmation and peer review.
