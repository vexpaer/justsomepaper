# Disproof of three conjectures on the distance irregularity strength of trees

**Author:** Ximing Wang.

Susanto et al. (2022), Conjectures 3.1–3.3. Provisional first mathematical disproof and provisional first Lean formalization; see [priority review](PRIORITY.md).

- B(3,2): 24 vertices, n1=9, n2=8, exact dis=10, disproving 3.1 and 3.2.
- B(2,3): 18 vertices, n1=6, n2=8, exact dis=8, disproving 3.3.
- Infinite families establish gaps at least floor(r/10) above the conjectured lower bound for r≥10.

[Paper](manuscript.pdf) · [TeX](manuscript.tex) · [Lean source archive](DistanceIrregularTrees_Lean4_v4.36.0.zip) · [Python verifier](verify.py).

Gemini reports a complete Lean 4.36.0 build (16/16, zero sorry, zero native_decide); source contains all five main theorems. Independently reproduced Python verification. CI builds and audits the archive; release is published only after CI passes.

```sh
unzip DistanceIrregularTrees_Lean4_v4.36.0.zip
cd DistanceIrregularTrees
lake build
python3 verify.py
```
