# O11 — Toom sparsity for periodically forced continuous-time Glauber π-Toom dynamics

**Author:** Ximing Wang.

<em>Provisional proof candidate for the official no-inertia intermediate target only.</em>

## Result and scope

The construction is a two-layer, finite-range spin-flip process on $({\pm1}^2)^{\mathbb Z^2}$ with alternating half-periods. In the first half, the auxiliary spin $b_x$ aligns to the anti-majority of the primary NEC triple $(a_x,a_{x+e_1},a_{x+e_2})$; in the second half, $a_x$ aligns to $b_x$. Thermal pinning escapes and bounded local rate perturbations are dominated by independent site-cycle fault indicators.

The corrected single-cell estimate is

$$
p_{\rm int}\leq 2e^{-(\Gamma/2-\eta)\tau/2}
+2\bigl(\Gamma e^{-2\beta\min(J,\Delta)}+2\eta\bigr)\tau.
$$

A 3-to-1 hitting-set argument and a Chernoff bound give Toom sparsity with $\varepsilon=3p_{\rm int}^{1/3}$ when $p_{\rm int}\leq1/27$. A staggered gauge maps the stroboscopic anti-majority rule to the NEC majority rule. The explanation-tree Peierls estimate then gives positive period-doubled magnetization and autocorrelation in the infinite-volume process when $C_{\rm Toom}\varepsilon<1/5$.

The explicit parameter choice $\Gamma\tau=320$, $\beta\min(J,\Delta)=45$, $\eta\leq10^{-35}$ gives the corrected estimate $C_{\rm Toom}\varepsilon<2.17\times10^{-3}<1/100$, yielding lower bounds $97/99$ and $95/99$.

**O11 itself remains open.** This result addresses only the catalog's intermediate target of Toom sparsity for periodically forced continuous-time Glauber dynamics without inertia. It does not prove the original underdamped continuous-coordinate Floquet–Langevin model, nor arbitrary local CPTP stability of a quantum channel.

## Corrections applied to the source draft

1. The four bad-clock intervals consist of both half-periods for each of the two bad-clock processes. Their combined contribution is bounded by $2(1-e^{-q_{\rm bad}\tau})\leq2q_{\rm bad}\tau$; the original draft counted only half of this exposure.
2. The Chernoff step is stated as $\Pr(X\geq k)\leq(e\mu/k)^k$ with $\mu\leq3mp$ and $k=\lceil m/3\rceil$.
3. The condition $C_{\rm Toom}\varepsilon<1/3$ suffices for the magnetization bound only. The autocorrelation bound requires $C_{\rm Toom}\varepsilon<1/5$.
4. The explanation-tree reference is Gács (2021), Lemma 2.3. The plane-tree counting overestimate is supplied explicitly in the corrected manuscript.
5. The Peierls argument is stated directly on $\mathbb Z^2$. Finite-torus simulations are diagnostics; a uniform finite-torus Peierls estimate is not claimed.

## Lean coverage

The supplied Lean 4.36.0 source is accepted as a Gemini-reported successful build; CI replays it. It proves selected statements:
- staggered-gauge Boolean identity;
- a finite Boolean abstraction of the good-ring update;
- NEC conflict geometry and greedy 7-packing;
- the 3-to-1 hitting-set bound;
- an arithmetic implication converting $C\varepsilon\leq1/100$ into $97/99$ and $95/99$.

It does **not** formalize the stochastic Harris coupling, independence or probability estimates, Chernoff tail, explanation-tree counting, or the end-to-end main theorem. The Lean artifact is therefore a partial formalization, not a Lean-verified proof of O11's intermediate target.

## Current release

[v0.1.1 — corrected p_int definition](https://github.com/vexpaer/justsomepaper/releases/tag/o11-glauber-pi-toom-v0.1.1). This supersedes v0.1.0, whose theorem-definition line retained the old bad-clock factor.

## Files

- [Corrected manuscript copy](O11_Glauber_PiToom_TimeCrystal.md)
- [Lean source](O11.lean)
- [Python checks and Gillespie simulation](verify_o11_glauber_toom.py)
- [Lean toolchain](lean-toolchain), [Lake project](lakefile.toml)
- [Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/o11-glauber-pi-toom-lean.yml)
- [Original Drive folder](https://drive.google.com/drive/folders/152fRJOT6naOUjd4Dsm6fEhItYBHfB6lC)
- [Original manuscript Google Doc](https://docs.google.com/document/d/1Rx_6LSFuXDeNknPh89SIkY6zQhGKPFZR_oP62322DWg/edit)
- [Original Lean Google Doc](https://docs.google.com/document/d/1jn56KMvEdTYMIpXG9M9hFJKHDYkxO7fI3GL4FwmWwUE/edit)
- [Original verifier file](https://drive.google.com/file/d/1SFADr7-uy9KDLorvJOVH95W36bL8NBZE/view)

## Prior work

- A. L. Toom, stability theorem for monotone cellular automata (1980).
- P. Gács, [A new version of Toom's proof](https://arxiv.org/abs/2105.05968) (2021).
- F. Machado, Q. Zhuang, N. Y. Yao, and M. P. Zaletel, [Absolutely Stable Time Crystals at Finite Temperature](https://doi.org/10.1103/PhysRevLett.131.180402), PRL 131, 180402 (2023).
- J. M. Swart, R. Szabó, and C. Toninelli, [Peierls Bounds from Toom Contours](https://doi.org/10.1007/s10959-026-01508-2) (2026).

**Priority assessment:** provisional for this specific no-inertia intermediate target. The public literature and code searches did not reveal an earlier equivalent proof or full Lean formalization. This is not a claim that the full O11 problem is solved or peer-reviewed.
