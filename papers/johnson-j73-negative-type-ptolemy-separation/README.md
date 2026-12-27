# Negative-type Ptolemaic separation on $J(7,3)$

**Result.** $648/5\le\kappa_{\mathrm{neg}\cap P}(J(7,3))<525/4=\mathrm{SDP}(J(7,3))=\kappa_m(J(7,3))$. The strict upper bound is unconditional for negative-type Ptolemaic pseudometrics. It is not by itself an unconditional bound on the asymptotic graph tensor exponent. The manuscript makes that spectral inference only with [Zhou's Spectral SPN conjecture](https://arxiv.org/abs/2611.38525v3), in addition to the spectral mass and Ptolemy inputs. Tomar's (H14) is the quadratic mass inequality, not SPN.

[Tomar §10.2](https://hexagonmath.org/2612.00226v4) poses the spectral ceiling question, identifies the SDP optimizer, and proves a strict obstruction for three classes. The present upper-bound proof uses two exact Schur-square identities on a 70-dimensional affine slice, collapse to rank at most four, and the ordered-clique coloring obstruction. An explicit capacity-one three-class star with interclass counts $(90,36,36)$ and distances $(24,15,15)/25$ improves the previous $2055/16$ witness to $648/5$.

**Geometric extension.** The sharp simplex bounds in $\mathbb R^2,\mathbb R^3$ do not persist in higher dimensions. Inverse stereographic projection proves $m(S^d)=m(\mathbb R^d)+1$ for squared Ptolemaic distances, and orthogonal simplex–antipode configurations give $m(\mathbb R^d)\ge d+2$ for $d\ge4$. Near-equidistant binary codes give an exponential lower bound on spheres.

**Verification.** [Paper source](paper.tex) · [O.W.L. A/67, provisional](RATING.md). No Lean formalization. The seven exact integer/rational suites can be run with:

```bash
python3 verify_round26.py
```
