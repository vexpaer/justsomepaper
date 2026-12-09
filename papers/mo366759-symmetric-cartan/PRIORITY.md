# Priority and first-publication assessment — MO 366759

## Mathematical proof

- **Q1: ❌ not first.** The congruence argument C'=XᵀCX was already stated by Jeremy Rickard in a comment on the original MathOverflow question.
- **Q2 general case: 🟡 provisional first.** No earlier matching 9-dimensional A1 example with symmetric all-ones Cartan matrix and domdim=Gdim=1 was found.
- **Q2 finite-global-dimension case: 🟡 provisional first.** No earlier matching 14-dimensional A2 example with symmetric unimodular Cartan matrix and gldim=Gdim=3 was found.

Evidence reviewed:
1. [MathOverflow 366759](https://mathoverflow.net/questions/366759/algebras-with-symmetric-cartan-matrix), including its comments and answer status.
2. Literature searches for symmetric Cartan matrices with odd global/Gorenstein/dominant dimension, exact matrix entries, algebra dimension, and defining quiver relations.
3. GitHub repository/code searches for 366759, symmetric Cartan, and the defining relation pattern.
4. The supplied manuscript, projective resolutions, Python verification, and Lean source package.

The Q2 priority is provisional because literature and repository searches cannot certify the absence of every unpublished or unindexed construction.

## Lean formalization

**🟡 Partial first encoding only.** The package contains coordinate-level definitions and selected proofs, and the supplied Lake report is 12/12 with no sorry. However, the A2 multiplication associativity theorem and projective right-module axioms are absent; A1's coordinate module structures are also not fully packaged with their module laws. Therefore this is not a full Lean proof and is not classified as end-to-end Lean Verified.

## Repository routing

**papers/ — include.** The mathematical proof has provisional first-publication status for Q2. The partial Lean source is retained as supporting material in the paper directory. It is not placed in formalizations/ as a completed formalization.
