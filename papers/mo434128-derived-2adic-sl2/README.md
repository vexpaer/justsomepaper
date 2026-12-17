# MO 434128 — Derived Subgroups of 2-Adic Principal Congruence Subgroups

**Author:** Ximing Wang  
**Mathematical priority:** 🟡 provisional first complete resolution  
**Lean priority:** 🟡 provisional first end-to-end formalization of the subgroup characterization

Problem: [MathOverflow 434128 — Derived subgroups of 2-adic congruence subgroups of SL₂](https://mathoverflow.net/questions/434128/derived-subgroups-of-2-adic-congruence-subgroups-of-mathrmsl-2).

## Main result

Let
\[
\Gamma_r=\ker\!\left(\mathrm{SL}_2(\mathbb Z_2)\to
\mathrm{SL}_2(\mathbb Z_2/2^r\mathbb Z_2)\right).
\]

For every \(r\ge2\),
\[
\Gamma_r'=H_r=
\left\{
\begin{pmatrix}a&b\\c&d\end{pmatrix}\in\Gamma_{2r}:
2^{2r+1}\mid b,\;2^{2r+1}\mid c
\right\}
=\langle\Gamma_{2r+1},[U_r,L_r]\rangle.
\]
Here \([\Gamma_{2r}:\Gamma_r']=4\), and
\[
\Gamma_r^{\mathrm{ab}}\cong
(\mathbb Z/2^{r+1}\mathbb Z)^2\times\mathbb Z/2^r\mathbb Z.
\]

The first level is exceptional:
\[
\Gamma_1'=K_1=
\left\{
g=\begin{pmatrix}a&b\\c&d\end{pmatrix}\in\Gamma_2:
8\mid b,c,\quad 2(a-1)\equiv b\equiv c\pmod{16}
\right\}
=\langle\Gamma_4,[U_1,L_1]\rangle.
\]
In this case \([\Gamma_2:\Gamma_1']=16\), and
\[
\Gamma_1^{\mathrm{ab}}\cong
(\mathbb Z/8\mathbb Z)^2\times\mathbb Z/2\mathbb Z.
\]

The proof constructs every element of the stated subgroup as a finite product of commutators, so the result concerns the abstract derived subgroup itself.

## Proof and verification artifacts

- Compiled PDF: [mo434128.pdf](https://github.com/vexpaer/justsomepaper/releases/download/mo434128-derived-2adic-sl2-v1.0.0/mo434128.pdf) — built from the corrected TeX source by CI.
- TeX source: [mo434128_derived_2adic_sl2.tex](mo434128_derived_2adic_sl2.tex).
- Lean source bundle: [MO434128Lean.zip](MO434128Lean.zip).
- Independent finite checks: [verify_mo434128.py](verify_mo434128.py).
- [Scope audit](SCOPE_AUDIT.md).
- [Prior-work review](PRIORITY.md).
- [CI workflow](../../.github/workflows/mo434128-derived-2adic-sl2.yml).

## Lean scope

The Lean 4.36.0 project uses Init only and contains 8 Lean source files (2,531 lines). It formalizes the two subgroup equalities and the unified characterization:

- MO434128.SL2Z2.gamma_derived_iff_inHr
- MO434128.SL2Z2.gamma1_derived_iff_inK1
- MO434128.SL2Z2.gamma_derived_characterization

The source contains no sorry, admit, custom axiom, or unsafe declarations. The reported axiom dependencies are only [propext, Classical.choice, Quot.sound].

The subgroup-characterization statements are Lean-verified. The index computations and abelianization isomorphisms are proved in the manuscript and checked on finite quotients, but are not encoded as Lean theorems. See SCOPE_AUDIT.md.

## Reproducibility

The supplied Lean build report records lake build 18/18. The repository CI independently rebuilds the package, audits theorem axioms, runs the Python checks, and compiles the TeX manuscript.

The Python suite has four passing checks: finite-quotient derived-subgroup comparisons, commutator congruences, LDU/Hensel lifting modulo \(2^{20}\), and full \(2^k\)-torsion profiles for the abelianization examples.

The repository copy corrects the supplied draft's abelianization argument: for \(r\ge2\), it uses the exact orders of the three topological generators and the quotient index; for \(r=1\), it accounts for the additional generator \(-I\) and proves its redundancy modulo \(K_1\).
