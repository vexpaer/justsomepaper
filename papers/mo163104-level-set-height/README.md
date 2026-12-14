# MO 163104 — Level-set height bounds for symmetric matrices

**Author:** Ximing Wang  
**Version:** 1.0.0 · 2026-12-14  
**Status:** 🟡 provisional mathematical priority · 🟡 provisional Lean priority

## Main result

For a nonzero real symmetric matrix \(A\), put \(\rho=\rho(A)\) and \(S=\|A\|_\infty\). If \(S\le K\rho\), then there is a nonzero vector \(x\) satisfying
\[
\|Ax\|_2\ge\frac{2}{15}\rho\|x\|_2,
\qquad
h(x)=\frac{\|x\|_1\|x\|_\infty}{\|x\|_2^2}\le9K^2.
\]
This quantitatively resolves the target in [MathOverflow 163104](https://mathoverflow.net/questions/163104/symmetric-matrices-with-rhoa-gg-a-infty), whose original height target was \(10K^{10}\).

The proof partitions a dominant eigenvector into geometric level sets with ratio \(3K\). Five near-diagonal interaction bands contribute at most \(2\rho\|v\|_2^2/3\); the two far triangles contribute strictly less than \(\rho\|v\|_2^2/3\), contradicting the eigenpair identity if every slice failed the norm lower bound.

## Prior work and attribution

The original MathOverflow page currently has zero answers. Terry Tao's comment of 2014-04-24 proposed decomposing a top eigenvector into approximate step functions, including geometric level sets. This is the conceptual precursor and is explicitly credited in paper.md. The directed literature and public-code search found no equivalent complete proof or public Lean formalization. Both priority claims are therefore provisional, not certified worldwide priority. See PRIORITY.md.

## Lean formalization

The Lean 4.36.0, Init-only project is archived in lean/MO163104Lean.zip. It contains six core Lean modules and the supplied project README. The main theorem is polymorphic over an abstract ArchimedeanOrderedField and assumes a nonzero dominant eigenpair as input. The formalization does not include the real spectral theorem or a concrete real-number instance; the theorem is the level-set estimate conditional on the eigenpair.

The supplied README reports 3,086 lines, 171 declarations and a successful lake build. The repository CI rebuilds the archive and runs the axiom audit.

## Reproduction

From the repository root:

~~~bash
python3 papers/mo163104-level-set-height/verify_mo163104.py
mkdir -p /tmp/mo163104
unzip -q papers/mo163104-level-set-height/lean/MO163104Lean.zip -d /tmp/mo163104
cd /tmp/mo163104/MO163104Lean
lake build
lake env lean MO163104Lean/Main.lean
~~~

The Python script reports exact-rational checks (5/5), the explicit bipartite witness, and 150 numerical symmetric-matrix trials. Numerical trials are supplementary checks, not a substitute for the proof.

## Files

- MO163104_Level_Set_Height.pdf — original submitted manuscript PDF.
- paper.md — corrected, self-contained manuscript source.
- verify_mo163104.py — exact-rational and numerical verification script.
- lean/MO163104Lean.zip — original Lean 4.36.0 project archive.
- lean/README.md — Lean archive and scope notes.
- PRIORITY.md — mathematical and Lean prior-work audit.
- CITATION.cff, .zenodo.json, LICENSE — citation and license metadata.

## Release and CI

- Release: [mo163104-level-set-height-v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/mo163104-level-set-height-v1.0.0)
- CI: [Lean build, axiom audit and Python checks](https://github.com/vexpaer/justsomepaper/actions/workflows/mo163104-level-set-height-lean.yml)
