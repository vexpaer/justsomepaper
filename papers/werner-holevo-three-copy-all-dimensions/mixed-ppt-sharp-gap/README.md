# The sharp uniform PPT-to-separable gap for five antisymmetric factors

Ximing Wang · December 2026

For every five-factor dimension profile with local dimensions at least
two, other than all qubits, the PPT overlap divided by the separable
overlap is at least **96/89**. Equality holds only at the dimension
multiset **{3,3,2,2,2}**, where the respective values are **4/89** and
**1/24**. Equivalently, the PPT-relative-entropy and separable-relative-
entropy optima differ by at least log2(96/89) bits, sharply.

- [Paper](sharp-five-factor-ppt-gap.pdf) and [LaTeX](sharp-five-factor-ppt-gap.tex)
- [Priority and scope](PRIORITY.md)
- [Complete ordered paired PPT atlas](https://github.com/vexpaer/justsomepaper/releases/tag/werner-holevo-three-copy-all-dimensions-v1.31.0)

Replay the exact six-sector certificates and the comparison constants:

```sh
python3 -m pip install 'sympy==1.14.0'
python3 verify_gap.py
sha256sum -c SHA256SUMS
```

The global comparison uses the cited earlier exact separable results as
theorems; the short checker covers the new certificate arithmetic. This
does not determine either overlap individually for general profiles and
does not claim a new Lean proof.
