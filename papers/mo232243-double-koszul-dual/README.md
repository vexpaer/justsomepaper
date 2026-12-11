# MO 232243 — Associated graded ring of the double Koszul dual

**Author:** Ximing Wang.  
<sub>Mathematical priority: 🟡 provisional first explicit answer · Lean priority: 🟡 first partial formalization · 2026-12-11</sub>

Problem: [MathOverflow 232243 — Associated graded of double Koszul dual](https://mathoverflow.net/questions/232243/associated-graded-of-double-koszul-dual), asked by Craig Westerland on 2016-02-27.

## Main result

Let \(k\) be a field and \(A=\bigoplus_{w\ge0}A_w=k\oplus\mathfrak m\) a graded, connected, augmented, locally finite associative \(k\)-algebra. Put \(K=\Omega^*\Omega^*A\), and filter it by outer cobar degree:
\[
F^pK=\bigoplus_{s\ge p,t}K^{s,t}.
\]
Under the canonical multiplication quasi-isomorphism \(\mu:H^0(K)\xrightarrow{\sim}A\), the induced filtration is
\[
\boxed{F^pA=\mathfrak m^p=A_+^p\quad(p\ge0).}
\]
Consequently,
\[
E_\infty\cong\operatorname{gr}_{\mathfrak m}(A)
=\bigoplus_{p\ge0}\mathfrak m^p/\mathfrak m^{p+1}
\]
as a graded \(k\)-algebra. The outer filtration spectral sequence has \(E_1\cong\Omega^*(E)\), \(E_2\cong\operatorname{Ext}_E(k,k)\), and converges strongly in each internal weight, where \(E=\operatorname{Ext}^{*,*}_A(k,k)\).

## Proof outline

The key diagonal identification is \(K^{s,s}\cong A_+^{\otimes s}\). The multiplication map sends a diagonal tensor to the product of its entries. Thus the image of the filtered degree-zero part with \(s\ge p\) lies in \(\mathfrak m^p\); conversely, every finite sum of products of \(p\) augmentation-ideal elements is represented by a tensor in \(K^{p,p}\). The explicit bar–cobar differential identifies the kernel of the multiplication map with boundaries, giving \(H^0(K)\cong A\). Multiplicativity then identifies the associated graded ring.

## Prior work and priority

The double-Koszul-dual reconstruction \(E(E(A))\simeq A\) is established prior work. In particular, Lu–Palmieri–Wu–Zhang, *Koszul equivalences in \(A_\infty\)-algebras*, New York J. Math. 14 (2008), 325–378, Theorem 2.4, proves the double-dual quasi-isomorphism under local-finiteness hypotheses ([arXiv:0710.5492](https://arxiv.org/abs/0710.5492)). Baues, *The double bar and cobar constructions*, Compositio Math. 43 (1981), 331–341, is earlier background on iterated bar/cobar constructions.

The contribution claimed here is the explicit identification of the filtration attached to the outer double-cobar spectral sequence with the powers of the augmentation ideal, answering the exact question posed on MO 232243. The public MO page still has no answer, and the targeted literature/code searches recorded in [PRIORITY.md](PRIORITY.md) found no earlier explicit statement of this filtration identity. Priority is therefore provisional, not globally certified.

## Formalization and verification

- [MO232243Lean.zip](MO232243Lean.zip): pure Init-only Lean 4.36.0 package. Its supplied README reports 12/12 build targets, zero occurrences of sorry, and zero warnings. The core \(H^0\)-quotient and filtration-equality statements are formalized; the spectral-sequence construction/convergence and degree-1-generation corollary are outside the Lean scope. See [SCOPE_AUDIT.md](SCOPE_AUDIT.md).
- [verify_mo232243.py](verify_mo232243.py): exact rational checks over four test algebras. The script was run and reports 4/4 PASS through internal weight 4.
- [paper.tex](paper.tex): complete manuscript source.
- [Original PDF in Drive](https://drive.google.com/file/d/1chdLCaWStHEmoLsWGCcKzn7lsZEOlW9q/view). The CI workflow compiles the PDF from the TeX source and attaches it to the release.

The Lean build status is accepted from the supplied project report; the formalization's semantic coverage is recorded separately from that build status.
