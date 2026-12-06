# MO 320418 — Kernel and Relation Module of the Grid Epimorphism

**Author:** Ximing Wang.

<sub>Provisional mathematical priority · Partial Lean 4.36.0 package · 2026-12-06</sub>

Problem: [MathOverflow 320418 — Map from coproduct of products to product of coproducts](https://mathoverflow.net/questions/320418/map-from-coproduct-of-products-to-product-of-coproducts), asked by Denis T. on 2019-01-08.

## Main mathematical results

For
\[
G_{k,l}=\underbrace{\mathbb Z^k*\cdots*\mathbb Z^k}_{l\text{ factors}},\qquad
Q_{k,l}=F(l)^{\times k},
\]
let \(p_{k,l}:G_{k,l}\twoheadrightarrow Q_{k,l}\) be the canonical map and \(K_{k,l}=\ker p_{k,l}\).

1. **All groups — relation-module resolution.** The manuscript constructs a quotient of the tensor-product free resolution of \(Q_{k,l}\) by the amalgamated column-Koszul subcomplex. The resulting free resolution of \(K_{k,l}^{\mathrm{ab}}\) has
   \[
   \operatorname{rank}_{\mathbb Z[Q_{k,l}]}D_r^{k,l}=\binom{k}{r}(l^r-l),\quad 2\le r\le k.
   \]
   In particular, \(K_{2,l}^{\mathrm{ab}}\) is free of rank \(l(l-1)\).
2. **Nilpotence class two.** The kernel of \(p_{k,l}^{(2)}\) is central and free abelian of rank
   \[
   k(k-1)\binom l2=\binom k2(l^2-l).
   \]
3. **All nilpotence classes.** The kernel of \(p_{k,l}^{(d)}\) has class at most \(\lfloor d/2\rfloor\). A corrected class-four witness uses the nilpotent unit group \(1+tM_3(\mathbb Q[t]/(t^5))\), proving sharpness at \(d=4\).

The corrected TeX source is [paper.tex](paper.tex). The compiled PDF is available as a [release asset](https://github.com/vexpaer/justsomepaper/releases/download/mo320418-kernel-relation-module-v1.0.0/manuscript.pdf).

## Priority assessment

**Mathematics: 🟡 provisional first proof.** The checked MathOverflow page has no answers. Targeted searches for the exact grid epimorphism, its relation module, RAAG kernel resolutions, and matching code did not find an equivalent prior solution. Standard ingredients (the Crowell–Lyndon sequence, RAAG/free-group resolutions, and Koszul resolutions for free abelian subgroups) are prior; the claimed contribution is their explicit assembly into the stated functorial resolution and the nilpotent-kernel classification. This is a provisional priority assessment, not a claim of exhaustive literature coverage.

**Lean: 🟡 provisional partial formalization only.** No prior exact Lean implementation was found. The submitted bundle is preserved unchanged as [MO320418_Lean_Source.zip](MO320418_Lean_Source.zip). Source inspection shows that it does not formalize the main RAAG relation-module resolution end-to-end; its internal README overstates coverage. This project's [SCOPE_AUDIT.md](SCOPE_AUDIT.md) is the authoritative description of what the code actually verifies.

## Verification

The bundle reports Lean 4.36.0, no Mathlib dependency, zero sorry, and a successful lake clean && lake build. CI replays the build and the supplied finite Python checks, then compiles the corrected manuscript. A successful build certifies only the declarations present in the source.

- [SCOPE_AUDIT.md](SCOPE_AUDIT.md): independent source and mathematical scope review.
- [PRIORITY.md](PRIORITY.md): literature and code-search record.
- [RELEASE_NOTES.md](RELEASE_NOTES.md): release scope and artifacts.
