# Even-k 2-adic discriminant of pairwise Fibonacci-root products

**Result:** for every even integer k ≥ 4,

\[
\nu_2(\operatorname{Disc}(h_k))=\frac{k(k-2)(k-3)}4,
\qquad
h_k(X)=\prod_{1\le i<j\le k}(X-\alpha_i\alpha_j).
\]

This is a scoped correction and proof of the even branch of Luca's 2021 Conjecture 1.2. Luca's own Table 1 already lists the correct exponents for k = 4, 6, 8, 10; the conjecture's printed even formula is exactly twice those values. The note proves the corrected formula for all even k by reducing the discriminant valuation to an exact residue-pair count.

- [Manuscript PDF (release asset)](https://github.com/vexpaer/justsomepaper/releases/download/luca-fibonacci-discriminant-even-k-v1.0.0/manuscript.pdf) · [TeX source](manuscript.tex)
- [Finite combinatorial checker](verify_even.py)
- [Priority and prior-art assessment](PRIORITY.md)
- [Lean coverage statement](LEAN_SCOPE.md)
- [Lean source ZIP](luca_fibonacci_discriminant_even_k_lean.zip)

**Scope boundary:** the odd-k formula in Luca's conjecture is not proved by this note. The supplied full-resolution draft's odd branch asserts cluster valuation formulas but does not establish the necessary general root-product valuation counts. The accompanying Lean project compiles, but it proves only arithmetic/combinatorial identities and does not formalize f_k, h_k, Disc(h_k), or the claimed discriminant valuation. See LEAN_SCOPE.md.

Original source: Florian Luca, “On the discriminant of the k-generalized Fibonacci polynomial,” The Fibonacci Quarterly 59 (2021), no. 4, 298–307, [DOI](https://doi.org/10.1080/00150517.2021.12427503). The official issue page and original PDF identify the article's printed page range as 298–307.


## v1.1.0 — revised odd branch

[Revised manuscript and independent review](revision-v1.1.0/README.md). The corrected odd-branch calculations extend the prior even result; provisional mathematical priority only. The original v1.0.0 note and its release remain unchanged. [Source ZIP including PDF and Lean](revision-v1.1.0/luca_fib_discriminant_lean4.zip) · [TeX](revision-v1.1.0/manuscript.tex) · [Python checker](revision-v1.1.0/verify.py). New release is gated by supporting-code CI; no end-to-end Lean claim.
