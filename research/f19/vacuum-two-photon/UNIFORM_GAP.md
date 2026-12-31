# Vacuum--two-photon F19: reproducibility and a uniform quantitative gap

Ximing Wang (South China University of Technology), with AI-assisted mathematical and computational verification. 2026-12-31.

This is a scoped research supplement to [v3.1](n2_vacuum_two_photon_v3.1.md), not an unrestricted F19 proof, not a new O.W.L. admission, and not a Lean artifact. The historical v3.1 manuscript and its original scripts remain unchanged.

## Result

Write
\[
B(\rho)=\frac{1}{8\pi}\left(\int\sqrt{Q_\rho}\right)^2.
\]
For every real \(s\ge 0\), in the exact normalization of v3.1,
\[
H_2(s)^2-A_2(s)>\frac15.
\]
This improves the previous certified unnormalized lower bound \(1/500\) by a factor of 100, without claiming optimality. Consequently for a normalized pure state \(\psi=D(\alpha)(c_0|0\rangle+c_2|2\rangle)\) with \(c_2\ne0\),
\[
B(\psi)-\|W_\psi\|_1>\tfrac15|c_2|^2.
\]
At \(c_2=0\) the coherent-state gap is exactly zero. The same linear population lower bound (non-strict for uniform statement) holds for every density operator supported on this **fixed-displacement** two-dimensional subspace:
\[
B(\rho)-\|W_\rho\|_1\ge\tfrac15\langle2|D(\alpha)^\dagger\rho D(\alpha)|2\rangle.
\]
It is strict if the population is positive. Indeed take a finite spectral decomposition into these pure states. The triangle inequality for the Wigner L1 norm and the triangle inequality for the integral of the vector \((\sqrt{p_i Q_i(r)})_i\) imply \(B(\rho)\ge\sum_i p_i B(\psi_i)\). The population is the same weighted sum of squared two-photon amplitudes. This is the quantitative version of the pure-to-mixed argument in Gagatsos, Proposition 1.

## Certificate

Original v3.1 regeneration: all 53 boxes on [1/8,12] verified in Python 3.12.16, normally and with optimization enabled. Exact minimum certified margin is 170663223956394947673554593/79228162514264337593543950336, greater than 1/500. The JSON and both logs are now archived.

The stronger certificate has 79 contiguous closed intervals covering [0,12] and 327,800 radial cells in each independent invocation (Wigner and Husimi grids combined). The rigorous minimum rational gap is
\[
\frac{16250075199546881172726190505}{79228162514264337593543950336}>\frac15.
\]
The minimum is attained in the **certificate lower bounds**, not asserted to be the actual minimum, on box 24 [33/64,9/16].

For clarity, the mathematical enclosure argument is as follows. Let \(K(a,b)\) be the angular mean of \((-a-b\cos\theta)_+\) for \(b\ge0\). It decreases in \(a\) and increases in \(b\), the latter by evenness and convexity. For \(s\in[l,u]\) and radial cell \([p,q]\), enclosure parameters are
\[
a_-=l^2+1+\min_{p\le t\le q}(8t^2-8t),\quad b_+=4\sqrt2\,u q.
\]
Thus the contribution to the excess \(N(s)=A_2(s)-(s^2+1)\) is at most \(2(e^{-2p}-e^{-2q})K(a_-,b_+)\). Outside the radial cutoff \(R\), \(P_s\ge(s-2\sqrt2t)^2+1-8t\) gives tail at most \((16R+8)e^{-2R}\). The angular formula used in the original v3 exact arithmetic is \(K(a,b)=0\) for \(a\ge b\), \(-a\) for \(a\le-b\), and \((\sqrt{b^2-a^2}+a\arcsin(a/b))/\pi-a/2\) otherwise.

For the Husimi bound, write \(H_2(s)=\int_0^\infty e^{-w}M(s,\sqrt2 w)\,dw\), where \(M(s,x)\) is the angular mean of \(|s+x e^{i\theta}|\). It equals \(\max(s,x)F(\min(s,x)/\max(s,x))\), where \(F(v)=\sum_{k\ge0}\binom{1/2}k^2v^{2k}\) for \(0\le v\le1\). For \(s=u>0\), lower bound on each \([p,q]\) is obtained using the positive truncated series: if \(\sqrt2q\le u\), use \(u F_M(\sqrt2p/u)\); if \(\sqrt2p\ge u\), use \(\sqrt2p F_M(u/(\sqrt2q))\); otherwise use \(u\). Multiply by exact lower exponential weights, discard the positive tail. The implemented comparisons and arithmetic round outwards. No angular truncation or float hint enters the trusted enclosures.

By the reverse triangle inequality, \(H_2(s)-s\) is nonnegative and nonincreasing. Thus if \(H_2(u)\ge H_-\) and \(N(s)\le N_+\), take \(d=\max(0,H_--u)\); throughout \([l,u]\) the gap is bounded below by \(d(2l+d)-1-N_+\). This works also at \(l=0\), since every box has \(u>0\). The verified minimum quoted above is from these rational bounds. For \(s\ge12\), v3.1 Lemma 2.2 gives \(607/2809>1/5\); it follows from the monotonicity of its explicit exponential bound \(G\) and \(e>27/10\).

## Reproduction

```sh
python3 generate_n2_certificate_v2.py
python3 verify_n2_certificate_v3.py n2_certificate.json
python3 -O verify_n2_certificate_v3.py n2_certificate.json
python3 generate_uniform_gap.py
python3 verify_uniform_gap.py uniform_gap_certificate.json
python3 -O verify_uniform_gap.py uniform_gap_certificate.json
sha256sum -c SHA256SUMS
```

The generators are untrusted floating-point candidate searches; use the included JSON directly for verification. The stronger verifier uses the audited exact fixed-point primitives from v3 but independently constructs the whole [0,12] cover. It checks rational interval adjacency and strict positivity at each box, and uses certified integer square-root, alternating-series exponential and Machin pi intervals, and positive-coefficient arcsine intervals. Python optimized execution was also checked to ensure the proofs do not depend on removable assertions.

## Attribution and limitations

Original conjecture: [Christos N. Gagatsos, arXiv:2611.30969v1](https://arxiv.org/abs/2611.30969v1). [OQM F19](https://openquantumproblems.com/p/F19) records Aryan Singh's earlier rational certificates for vacuum--Fock spans including n=2 and Yi Yu's technical note ([Zenodo 24571414](https://doi.org/10.5281/zenodo.24571414)) with broader proven/claimed special cases. We make **no first-proof or novelty claim for this family**, nor claim other authors' stronger statements were independently verified here. This supplement improves and archives our own previous quantitative bound. General degree-two polynomials containing |1>, arbitrary finite Fock superpositions, and unrestricted F19 remain outside this proof. The two remaining LTS reduction hypotheses H2.R1.H3 and H3.R1.H1 are unrestricted and therefore not closed by this certificate.
