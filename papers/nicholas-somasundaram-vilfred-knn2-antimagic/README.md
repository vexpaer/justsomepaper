# Nicholas–Somasundaram–Vilfred conjecture for \(K_{n,n+2}\)

**Ximing Wang, with AI assistance.** 11 December 2026.  
**Priority:** provisional first general proof and provisional first complete Lean formalization.

## Main theorem

For every odd integer \(n\ge 3\), the complete bipartite graph \(K_{n,n+2}\) has an \((a,d)\)-antimagic edge labeling with

\[
a=\frac{(n+1)(n^2-1)}2,\qquad d=n+1.
\]

That is, the edges are bijectively labeled by \(1,\ldots,n(n+2)\), and the \(2n+2\) vertex weights are pairwise distinct and form the arithmetic progression
\[
a,\ a+d,\ a+2d,\ \ldots,\ a+(2n+1)d.
\]

The main Lean theorem is
\[
\texttt{KnAntimagic.nicholas\_somasundaram\_vilfred\_conjecture}.
\]

## Construction

Write \(n=2k+1\), \(k\ge1\), and put
\[
H_k=2k^2+4k+1,\qquad q_k=(2k+1)(2k+3)=2H_k+1.
\]
The proof constructs a signed \((2k+1)\times(2k+3)\) matrix \(M_k\) which bijects onto
\(\{-H_k,\ldots,H_k\}\), is centrosymmetric, and has exact row/column sums
\[
\sum_j M_k(i,j)=(i-k)(2k+2),\qquad
\sum_i M_k(i,j)=(j-k-1)(2k+2).
\]
The \(3\times5\) base matrix is extended by a closed-form centrosymmetric border. The new border uses a parity-dependent sign pattern; its entries fill exactly the two signed intervals outside the old range, while the border corrections preserve the linear row and column sums.

Shifting every entry by \(H_k+1\) gives labels \(1,\ldots,q_k\). The column weights occupy the first \(2k+3\) positions of the target progression and the row weights occupy the remaining \(2k+1\) positions. The initial term simplifies to
\[
a=4k(k+1)^2=\frac{(n+1)(n^2-1)}2,
\]
and the common difference is \(d=2k+2=n+1\).

## Priority assessment

- **2004 original paper:** Nicholas, Somasundaram, and Vilfred prove necessary conditions and small cases. It gives a \(K_{3,5}\) example and an explicit \(K_{5,7}\) labeling, then states the all-odd-\(n\) family as Conjecture 1. Thus \(n=3\) and \(n=5\) are prior examples; the new proof is the general construction, especially \(n\ge7\).
- **2019 monograph:** Bača, Miller, Ryan, and Semaničová-Feňovčíková reproduce the family as Conjecture 5.1.3.
- **Gallian 2026, 29th edition:** §6.2, pp. 251–252, still explicitly says Nicholas et al. conjecture the family.
- **Historical table discrepancy:** Gallian's 2005 summary table contains a positive VAE row for this family, citing the 2004 paper. That conflicts with the cited paper's explicit Conjecture 1 and with the 2019 monograph and 2026 survey narrative. We treat the old table row as an unresolved summary-table inconsistency, not as evidence of a general proof.
- **Original-paper erratum:** the 2004 paper's Theorem 3.10 and Figure 7 caption say \(K_{3,3}\), but the equation, Table 1, and the paragraph before Conjecture 1 identify the demonstrated graph as \(K_{3,5}\). This typographical error does not affect the conjecture or this proof.
- **Lean priority:** targeted GitHub code searches of this repository, google-deepmind/formal-conjectures, and the-omega-institute/trureturing, including \(K_{n,n+2}\), KnAntimagic, and the conjecture identifier, found no prior matching formalization.

Both priority claims are recorded as **provisional**.

## Formal verification and reproducibility

- Lean 4.36.0, Init only; no Mathlib dependency.
- 8 Lean files, 1,860 lines, 79 declarations.
- Supplied Lean build report: 18/18 jobs; 0 sorry, 0 native_decide; only core axioms [propext, Classical.choice, Quot.sound].
- Repository CI replays lake build, rejects sorry/admit/custom axiom/native_decide, and runs the independent Python verifier.
- Python verifier: all 50 odd values \(n=3,5,\ldots,101\) passed bijection, centrosymmetry, and exact vertex-weight checks (ALL_PASS).

### Run locally

~~~bash
unzip Knn2_Antimagic_Lean4.zip -d lean_project
cd lean_project
lake build
cd ..
python3 verify_k_n_n2_antimagic.py
~~~

## Artifacts

- [Original proof manuscript (PDF)](paper.pdf)
- [LaTeX source](paper.tex)
- [Lean 4.36.0 project](Knn2_Antimagic_Lean4.zip)
- [Independent Python verifier](verify_k_n_n2_antimagic.py)
- [Verification certificate](knn2_antimagic_verification.json)

## References

1. T. Nicholas, S. Somasundaram, and V. Vilfred, “On \((a,d)\)-antimagic special trees, unicyclic graphs and complete bipartite graphs,” *Ars Combinatoria* 70 (2004), 207–220. [Original PDF](https://combinatorialpress.com/article/ars/Volume%20070/volume-70-paper-19.pdf).
2. M. Bača, M. Miller, J. Ryan, and A. Semaničová-Feňovčíková, *Magic and Antimagic Graphs: Attributes, Observations and Challenges in Graph Labelings*, Springer (2019), Conjecture 5.1.3. [DOI](https://doi.org/10.1007/978-3-030-24582-5_5).
3. J. A. Gallian, *A Dynamic Survey of Graph Labeling*, 29th edition (6 November 2026), §6.2. [Official PDF](https://www.combinatorics.org/ojs/index.php/eljc/article/download/DS6/pdf/0#page=251).
4. J. A. Gallian, *A Dynamic Survey of Graph Labeling*, 2005 edition, Table 9. [Official PDF](https://www.combinatorics.org/files/Surveys/ds6/ds6v9-2005.pdf#page=92).
