# Münkel–Pehlivan–Williams Conjecture 1.14 — complete elementary proof

[Current manuscript source](manuscript.tex) · [PDF](manuscript.pdf). The original archive is retained unchanged for provenance.

By Ximing Wang (with AI assistance).

**Provisional first complete unconditional resolution** of Conjecture 1.14 in Florian Münkel, Lerna Pehlivan and Kenneth S. Williams, “Arithmetic Properties of the Ternary Quadratic Form \(3x^2+6y^2+14z^2+4yz+2zx+2xy\),” *INTEGERS* 22 (2022), #A70, p. 12.

The result is an exact representation-count identity for every positive integer \(n\equiv3\pmod4\). It is proved by two index-four lattice bijections and a sign-flip involution, with a pure Lean 4.36.0 formalization.

## Main theorem

For
\[
\begin{aligned}
f(X,Y,Z)&=3X^2+6Y^2+14Z^2+4YZ+2ZX+2XY,\\
g(X,Y,Z)&=6X^2+7Y^2+7Z^2+2YZ+2ZX+6XY,\\
k(x,y,z)&=x^2+3y^2+5z^2+2yz,
\end{aligned}
\]
let \(r_1,r_2,r_3\) be the representation counts with the parity and modulo-four conditions in Conjecture 1.14 of the source paper. For every \(n\in\mathbb N\) with \(n\equiv3\pmod4\),
\[
r_1(k;n)\equiv0\pmod2,
\]
\[
r(f;n)=\frac12r_1(k;n)+r_2(k;n),\qquad
r(g;n)=\frac12r_1(k;n)+r_3(k;n).
\]

The maps
\[
L_f(X,Y,Z)=(-Y+3Z,-X,-Y-Z),\qquad
L_g(X,Y,Z)=(-X-2Y-2Z,-Y+Z,-X)
\]
satisfy \(k\circ L_f=f\) and \(k\circ L_g=g\). Their images are respectively the sublattices \(x\equiv z\pmod4\) and \(x-z\equiv2y\pmod4\). The involution \((x,y,z)\mapsto(-x,y,z)\) pairs the two modulo-four halves of the odd-coordinate representation set.

## Prior-work boundary

The priority claim concerns **Conjecture 1.14**, not every statement in the manuscript.

- The 2022 source paper explicitly labels Conjecture 1.14 as open and reports numerical verification for \(n<3\cdot10^6\).
- The source paper's Theorem 1.3 already proves \(r(f;n)+r(g;n)=r(k;n)\) for \(n\equiv3\pmod4\). The second displayed identity follows from the first together with this prior theorem.
- The source paper's equation (1.12), p. 9, already contains the inverse coordinate map corresponding to \(L_f\).
- The source paper's Section 4, pp. 24–25, already proves Theorem 1.4 by an explicit bijection. For even \(n\), that bijection is exactly \(L_g^{-1}\circ L_f\). Theorem 1.4 and the sum identity are therefore credited as prior results; their Lean formalization here is not claimed as mathematical priority.

The new mathematical contribution claimed here is the exact count formula in Conjecture 1.14, in particular the first equality and the evenness of \(r_1(k;n)\), established by the sign-flip pairing.

## Formal verification

The supplied complete package is preserved in munkel_ternary_conjecture114_lean4.zip. It contains the manuscript PDF and TeX, verify.py, and a self-contained Lean project:

- Lean 4.36.0; no Mathlib.
- 3 Lean files; 802 lines; 42 theorems; 27 definitions.
- Gemini-reported clean build: lake clean && lake build, 8/8 jobs.
- Gemini-reported 0 sorry, 0 native_decide; headline theorem axioms: [propext, Classical.choice, Quot.sound].
- The independent Python verifier checks the polynomial identities, lattice inverses, all \(4^3\) residue classes, and representation counts through \(n=200\).

The repository CI replays the Lean build and Python verifier. The supplied build report is accepted under the project's stated verification policy; no local recompilation is claimed.

### Reproduce

~~~sh
unzip munkel_ternary_conjecture114_lean4.zip -d /tmp/munkel
cd /tmp/munkel/munkel_ternary_conjecture114
lake clean
lake build
python3 verify.py
~~~

## Sources

- Original article PDF: https://math.colgate.edu/~integers/w70/w70.pdf
- INTEGERS Volume 22 entry: https://math.colgate.edu/~integers/vol22.html
- Supplied manuscript and complete package: https://drive.google.com/drive/folders/1TKfn-Uj_4EPXGbtU8nkwhb6C70cN0qVR
- Priority assessment: PRIORITY.md
- Lean CI: https://github.com/vexpaer/justsomepaper/actions/workflows/munkel-pehlivan-williams-conjecture-1-14-lean.yml

AI-assisted research by Vexpaer & many AI.
