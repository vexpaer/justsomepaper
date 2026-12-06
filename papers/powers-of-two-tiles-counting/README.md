# An exponential lower bound for the number of power-of-two tiles

[Current manuscript source](manuscript.tex) · [PDF](manuscript.pdf). The original archive is retained unchanged for provenance.

**Author:** Ximing Wang.

Benjamini–Kozma–Tzalik Question 9 was already refuted and the complete size spectrum established by Salem Levinstein on 2026-11-27: [paper and Lean source](https://github.com/s66lem/conjectures/tree/bbb5516bb0881bd7a43b767e404c3caa8c5e1384/results/benjamini-kozma-tzalik-tiles), [DOI](https://doi.org/10.5281/zenodo.24581640). The prior paper also gives small-n exact counts. The admitted contribution is the explicit quantitative counting bound, with provisional priority; underlying coset construction and size spectrum are credited.

## Theorem
If P_n={2^j:0<=j<=n}, and tau(P_n) counts its nonempty subsets that tile Z by translations, then for every n>=1, tau(P_n)^12 >= 6^(n+1).

Proof: put N=floor(n/2)+1. For any q=3^(m-1)<=N, the powers 4^j modulo 3^m have exact order q (LTE gives v_3(4^j-1)=1+v_3(j) for j>0). Choosing one j in [0,N-1] per residue class modulo q produces a distinct tile A={4^j} in P_n: its residues are precisely 1+3Z modulo 3^m; the complement {0,1,2}+3^m Z gives unique representations of every integer. The number of choices is product_r c_r, where c_r counts indices in class r.

For n>=2 choose the largest power q of 3 with 2q<=N. Then 2q<=N<6q, every c_r is in {2,3,4,5,6}, and sum c_r=N. For these five integers c^6>=6^c by direct arithmetic. Thus tau^6>=6^N, hence tau^12>=6^(2N)>=6^(n+1). For n=1 the two singleton tiles and {1,2} give tau=3, and 3^12>=6^2.

The original archive (including earlier non-original results, TeX and Lean) is preserved. Its reported Lean build has not been independently replayed, so no verified first formalization of the counting theorem is asserted. AI-assisted research (Gemini) and scoped review (ChatGPT).
[Original archive](https://drive.google.com/file/d/1UKjp6P5snIZYZ5XBMZQfhOh54kuRV0yM/view).
