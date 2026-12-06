# Words, Off-Diagonal Ranks, and Signed Ribbon Graphs (MO 338730)

**Author:** Ximing Wang.

**Mathematical status:** provisional first proof candidate for Helfgott's Problem 2 via off-diagonal rank and signed ribbon graphs. Problem 1 was previously solved; no priority claim for it. **Lean status: partial formalization only.** Global dual-spanning-tree counting injection and the unrestricted counting theorem are not fully formalized. Finite checks are not a proof of the general theorem.

- [Original problem](https://mathoverflow.net/questions/338730/words-and-ranks)
- Prior work: Fiedler–Markham (1987), diagonal completion; [Traldi (2009), extended Cohn–Lempel equality](https://arxiv.org/abs/0903.4405).
- [PDF](paper.pdf), [TeX](paper.tex), [unaltered original delivery](original.zip).
- Run `lake build` and `python3 verify_mo338730.py` (Lean 4.36.0). The [CI build and independent finite checks passed](https://github.com/vexpaer/justsomepaper/actions/runs/47043984922).

## Remaining Lean work

1. Define the global dual spanning-tree/GEM encoding and inverse on signed ribbon graphs.
2. Prove injectivity and count the image including genus-zero cases.
3. Connect the rank–boundary theorem to the unrestricted cardinality and asymptotic bounds.
4. Audit the actual main theorem's axioms.

Imported on 2026-12-03 by explicit author request before completion of Lean. Original claims retained in the archive; this README states reviewed scope.
