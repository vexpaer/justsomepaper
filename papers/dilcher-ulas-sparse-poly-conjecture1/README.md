# Dilcher–Ulas Conjecture 1: sparse polynomial divisibility

**Author:** Ximing Wang.

Provisional first complete proof and provisional first Lean formalization (search dated 2026-12-05). Original: Karl Dilcher and Maciej Ulas, INTEGERS 22 (2022), #A8, Section 3, Conjecture 1, [arXiv:2008.13475](https://arxiv.org/abs/2008.13475), [journal PDF](https://math.colgate.edu/~integers/w8/w8.pdf). The original Proposition 3 and Corollary 2 cover k without small odd prime divisors; no earlier unrestricted proof or matching Lean formalization was located in searches of arXiv, the journal, general web and GitHub (including exact theorem identifiers). Priority remains provisional.

For all positive μ,k and natural t, put m=2^μ, D=m!/2^(m−1), n=(kD(2t+1)+1)m−1. Then z^k+1 divides f_{m,n}(z)=Σ_j binom(n,j) z^binom(j,m) in Z[z]. In particular the original conjecture holds for unbounded n. The proof uses paired exponents and a uniform 2-adic bound; the explicit arithmetic progression is a strengthening.

## Artifacts

- [Manuscript PDF](manuscript.pdf), [TeX](manuscript.tex), [Python verifier](verify.py).
- [Original complete Lean package](original.zip): extract to obtain the Lean 4.36.0 project, including four Lean files and upstream README. The source is preserved unchanged. Gemini reports clean build 10/10, zero errors/warnings/sorry/native_decide and standard core axioms only. Independent GitHub CI status is tracked by [workflow](https://github.com/vexpaer/justsomepaper/actions/workflows/dilcher-ulas-sparse-poly-conjecture1-lean.yml).
- Main theorems: `SparsePolyDiv.dilcher_ulas_conjecture_1_explicit_ap` and `SparsePolyDiv.dilcher_ulas_conjecture_1`. The latter proves existence beyond every natural bound in a finitely supported integer-coefficient polynomial model.

```sh
unzip original.zip
cd dilcher_ulas_sparse_poly
lake build
```
