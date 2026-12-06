# Global Optimality of Shift-and-Reverse Permutations for Odd-Power Displacement Sums

**Author:** Ximing Wang.

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24625736.svg)](https://doi.org/10.5281/zenodo.24625736)

Manuscript dated November 27, 2026, by Ximing Wang. AI-assisted research and formalization.

The manuscript proves Jean-Christophe Pain's conjecture in *Maxima of Partial Sums over the Symmetric Group*, [INTEGERS 26 (2026), #A125](https://math.colgate.edu/~integers/aa125/aa125.pdf) ([DOI](https://doi.org/10.5281/zenodo.24472869)): for every $n \ge 1$ and every odd exponent $q = 2r+1 \ge 3$, the global maximum of $F_{q,n}(\sigma) = \sum_{k=1}^{n}(k-\sigma(k))^q$ over $\sigma \in S_n$ is attained by a shift-and-reverse permutation. The proof uses an explicit symmetric linear-programming dual potential. It also gives the exact closed-form maximum and the non-asymptotic sandwich bound $27n^4-120n^2 \le 256\max F_{3,n} \le 27n^4$ for $q=3$, and a finite closed form for $q=5$.

The shift-and-reverse family, the candidate sum $G_{q,n}(s)$, the $q=3$ asymptotic constant $27/256$, and the $q=5$ asymptotic leading term are prior work in Pain's paper. Priority for the general proof, the dual-potential method, the exact $q=3$ formula and sandwich bound, the finite $q=5$ closed form, and the Lean formalization is provisional. The Lean build was not independently replayed from a lakefile in this archive; the formalization is the supplied `OddPowerPermMax.lean` source.

- [PDF](paper/odd_power_perm_max_paper.pdf)
- [TeX](paper/odd_power_perm_max_paper.tex)
- [Original ZIP](original/odd-power-perm-max-lean.zip)
- Lean source: OddPowerPermMax.lean, extracted without conversion from the original ZIP.

## Citation

Cite the version-specific Zenodo DOI [10.5281/zenodo.24625736](https://doi.org/10.5281/zenodo.24625736) ([record 24625736](https://zenodo.org/records/24625736); published 2026-11-28; CC BY 4.0). The concept DOI for all versions is [10.5281/zenodo.24625735](https://doi.org/10.5281/zenodo.24625735). Citation metadata is in [CITATION.cff](CITATION.cff). The paper-specific release tag is `odd-power-perm-max-v1.0.0`.
