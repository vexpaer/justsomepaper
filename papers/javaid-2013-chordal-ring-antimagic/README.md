# Javaid et al. (2013): chordal-ring (a,d)-antimagic conjecture

**Status:** provisional first public general proof and first public Lean formalization.  
**Scope:** every n = 4m >= 8 and every odd Delta with 3 <= Delta <= n - 3.

## Main theorem

For the chordal ring CR_{4m}(1, Delta, 4m-1), there is a bijection from its 6m edges to {1,...,6m} whose 4m induced vertex weights are exactly
\[
\{7m+2,7m+3,\ldots,11m+1\}
=\left\{\frac{7n+8}{4},\frac{7n+8}{4}+1,\ldots,\frac{7n+8}{4}+4m-1\right\}.
\]
Thus the graph is ((7n+8)/4,1)-antimagic.

The construction reduces Delta to the lower half by the cycle-reversal isomorphism
\[
v\longmapsto -v\pmod{4m},\qquad \Delta\longleftrightarrow 4m-\Delta.
\]
For the reduced parameter Delta = 2d+1, set s=d+1 and partition {1,...,2m} into P1,P2,P3. The explicit quotient-parity rule determines P1, P3=P1+s, and the complement P2. A bijection j -> y_j built from these sets gives
\[
f(e_-(j))=6m-j,\quad
f(e_c(j))=((j+m)\bmod 2m)+1,\quad
f(e_+(j))=2m+y_j.
\]
The Lean proof establishes that the edge labels are a bijection and the vertex weights are pairwise distinct and form the required progression.

## Literature and priority audit

- Javaid, Ismail, Salman, Ahmad, and Slamin, “Labeling of chordal rings,” Utilitas Mathematica 90 (2013), 61–75. The survey records their special cases CR_n(1,3,7) and CR_n(1,5,n-1).
- Gallian, A Dynamic Survey of Graph Labeling, 20th ed. (2017), §6.2, records the general (a,d)-antimagic statement as a conjecture.
- Gallian, A Dynamic Survey of Graph Labeling, 27th ed. (2024), §6.2, again explicitly records the exact CR_n(1,Delta,n-1), ((7n+8)/4,1)-antimagic conjecture.
- The 29th ed. (2026) does not list that (a,d)-antimagic conjecture. Its §5.3, ref. [1576], instead records a different super vertex-magic total conjecture for the same graph family, with magic constant 23n/4+2. Earlier source notes incorrectly attributed the antimagic conjecture to §6.1/ref. [1576]; this repository's manuscript corrects that citation.
- GitHub searches for the exact graph family, the (7n+8)/4 parameter, and the theorem identifier returned no public code matches. No earlier public Lean formalization was found.

**Priority classification:** proof first publication **supported provisionally**; Lean first public formalization **supported provisionally**. These are separate priority claims. The 2024 survey is the latest located source explicitly listing the target statement as a conjecture.

## Lean and computational verification

- Lean 4.36.0, pure Init only; no Mathlib.
- 7 Lean modules, 1,496 lines, 87 declarations.
- Submitted build report: lake build 16/16 jobs; 0 sorry, 0 native_decide, 0 warnings.
- No custom axiom declarations. The theorem's reported dependencies are only [propext, Classical.choice, Quot.sound].
- The Python verifier checks the partition for 595 (m,d) pairs (2 <= m <= 35) and the full graph construction for 600 instances (2 <= m <= 25); the run completed with ALL_PASS.

The CI workflow replays the Lean build, theorem axiom audit, Python checks, and LaTeX compilation. The Main.lean overlay in lean/ChordalRing/ updates the archived source's incorrect survey comment; the complete remaining Lean project is in source_bundle.zip.

## Build locally

    unzip -q source_bundle.zip -d source
    cd source/lean
    lake build
    cd ../..
    python3 verify_crn_antimagic.py

## Source material

- [Original Drive folder](https://drive.google.com/drive/folders/1kPTBCa4JKpD-ZD8RTvUvPIlEOiINDywu)
- [Original PDF](https://drive.google.com/file/d/1yQryoR8h7nrifer29B_FIbgpMj6AU49W/view)
- [Corrected TeX source](paper.tex) · [Original TeX Google Doc](https://docs.google.com/document/d/1tJyIgE-l6Hmjv9PA4SCCZkVqmDqLbwu6M3eLGzv_7AA/edit)
- [Submitted Lean source bundle](source_bundle.zip) · [Python verifier](verify_crn_antimagic.py)

**Release:** javaid-2013-chordal-ring-antimagic-v1.0.0, published automatically only after all CI checks pass.  
**O.W.L.:** Pending; no six-component rating has been assigned.
