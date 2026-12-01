# Parameter-uniform counterexamples to traceless q-commutator inequalities

**Scope:** Provisional priority for the parameter-uniform extensions only. TruReTuring already disproved the original positive-q conjecture at q=2 (including both-traceless) and negative-q conjecture at q=-1 in October 2026: [positive](https://www.trureturing.org/research/chruscinski-2022-qdeformed-commutator-traceless-refutation/), [negative](https://www.trureturing.org/research/chruscinski-2022-qdeformed-commutator-negative-q-refutation/). Original problem [arXiv:2202.11520](https://arxiv.org/abs/2202.11520). The original TeX's priority language is superseded by this note.

## Theorems
For every real q !=0,1 and n>=3, a traceless real A and real B violate ||AB-qBA||_F^2 <= (1+q^2)||A||_F^2||B||_F^2. The conjectured maximum bound for negative q fails for all q<0, n>=3. Both matrices can be made traceless when (n-3)q^2>(1+q^2)(2+q^2).

Proof: embed A=[[1,s,0],[0,0,0],[0,0,-1]], B=[[qd,0,0],[-s,-d,0],[0,0,0]]. Direct expansion gives gap (2q(q-1)d-(2+q^2))s^2-d^2(2(1+q^2)^2-q^2(1-q)^2). Choose d=(q^2+3)/(2q(q-1)) and s sufficiently large. For q<0, this violates the maximum if its first branch 1+q^2 is maximal; otherwise use A=diag(n-1,-1,...,-1), B=E11, whose quotient (n-1)(1-q)^2/n exceeds g(n)(1-q)^2, g(n)=(n^2-3n+3)/(n(n-1)). To make B traceless append -((q-1)d)/(n-3) on its remaining diagonal entries. The s^2 coefficient becomes 2q(q-1)d-(2+q^2)-(1+q^2)(q-1)^2d^2/(n-3). Choosing d=(n-3)q/[(1+q^2)(q-1)] makes it positive under the stated sufficient dimension condition. Choose s large.

Full original TeX and Lean source are retained. The Lean draft has not been independently built or axiom-audited; no verified Lean priority claim. AI-assisted research (Gemini) and scoped review (ChatGPT).

[Original Drive archive](https://drive.google.com/drive/folders/1ROlgXaDYhtyPL0S97roQvO-ZquWeYmqB).

## Lean 4 verification status

The shared [scoped Lean replay](https://github.com/vexpaer/justsomepaper/actions/runs/46648916332/job/142647479746) is now configured for this draft (Lean 4.33.1 / Mathlib). The current build fails at multiple matrix-entry, norm-square, and trace obligations; the three advertised conjecture-disproof declarations still depend on `sorryAx` in Lean's error-recovery output. The source contains no literal `sorry`, but the file is not kernel-verified and no Lean result is claimed.
