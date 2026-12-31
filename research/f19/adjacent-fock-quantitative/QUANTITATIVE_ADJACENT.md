# Quantitative three-quarter F19 bounds on higher adjacent Fock spans

Ximing Wang (South China University of Technology). December 31, 2026. AI-assisted research and exact verification.

## Statement and scope

Let A(ρ)=||Wρ||₁ and B(ρ)=(∫√Qρ dx dp)²/(8π), with [x,p]=i as in Gagatsos. For every finite mixture of density operators supported on displaced adjacent pairs span{|m>,|m+1>}, where m is any integer from 2 through 8, the sharp F19 constant holds in the stronger form

```
A(ρ) - 1 < (3/4)(B(ρ) - 1) - 1/250.
```

Equivalently B(ρ)-A(ρ) is strictly greater than (B(ρ)-1)/4+1/250. The displacements of different mixture components may differ. The proof below reduces to normalized pure states in the undisplaced span. No bound is claimed for arbitrary superpositions across these spans, arbitrary squeezing, general polynomial-Gaussian states, or the unrestricted F19 problem.

This is a quantitative strengthening in specific adjacent pairs, not a priority claim for the basic sharp inequality there. Trureturing (December 1) claims the sharp inequality on all two-level Fock spans, while Wenrui Ma (December 22) claims the stronger three-quarter bound on the first three Fock levels; Yi Yu claims the ordinary inequality on the first four levels. The present certificate extends the quantitative form to the stated higher adjacent spans, including pairs outside those first four levels.

## Exact formulas

Rotations and overall phase reduce a normalized vector in one pair to

```
ψ=√v |m> + √(1-v)|m+1>,   0≤v≤1.
```

Set α=(x+ip)/√2. With t=2|α|², the Wigner polynomial after removing (2/π)e^{-t} in the complex α-plane is
$$
D(v,t)+C(v,t)\cos\theta,
\quad D=v(-1)^m L_m(2t)+(1-v)(-1)^{m+1}L_{m+1}(2t),
\quad |C|=2\sqrt{v(1-v)}\sqrt{2t/(m+1)}\,|L_m^1(2t)|.
$$
This follows directly from the number-state Wigner matrix elements (the phase of the adjacent cross term is immaterial to the angular mean). In particular
$$
A=\int_0^\infty e^{-t} J(|D|,|C|)\,dt,
\quad J(a,b)=\frac2\pi\int_0^{\pi/2}\max(a,b\cos\theta)\,d\theta.
$$
The latter identity follows by pairing opposite angular values and using (|a+x|+|a-x|)/2=max(a,|x|).

For the Husimi side take u=|α|²/2. Then B=H², where
$$
H=\int_0^\infty e^{-u} M(a(u),b(u))\,du,
\quad a(u)=\sqrt{v}(2u)^{m/2}/\sqrt{m!},
\quad b(u)=\sqrt{1-v}(2u)^{(m+1)/2}/\sqrt{(m+1)!},
$$
and M(a,b) is the angular mean of |a+b e^{iθ}|. (In this convention H=1 for the vacuum.) For M0=max(a,b)>0, r=min(a,b)/M0, its exact series has coefficients binom(1/2,k)²≥0. The lower bound used is
$$
M(a,b)\ge M_0(1+r^2/4+r^4/64+r^6/256+25r^8/16384).
$$
The series follows by expanding the two conjugate square-root binomial series on r<1 and taking the constant Fourier coefficient; continuity supplies r=1. The angular mean is even and convex separately in a,b, hence nondecreasing for nonnegative arguments, allowing both amplitudes to be replaced by directed lower endpoints.

## Certificate design

Partition v into 512 closed equal intervals. Radial u and t each use 10,240 closed cells of width 1/256 on [0,40]; the positive Husimi tail is discarded. The proof on each v box obtains a directed lower bound H_- and upper bound A_+, and tests the exact fixed-point integer lower numerator of 3H_-²−4A_++1. The trusted scale is 2^80.

To bound each signed Laguerre polynomial on radial cell [j/256,(j+1)/256], expand it as a polynomial in ξ∈[0,1] at the left endpoint. Each nonconstant coefficient times ξ^k lies between min(0,c_k) and max(0,c_k). All coefficients and interval extrema are evaluated with exact integer numerators, denominators n!·256^n, and directed rounding. For D, the maximum and minimum occur at the two parameter endpoints because D is affine in v. For |C| use the upper endpoint square roots and maximum of v(1-v), together with the Laguerre interval. For J, monotonicity in a,b and a left Riemann sum of max(a,b cos θ) over 256 equal angular cells give an upper bound. Each cosine is upper-bounded by its even Taylor truncation at a lower argument, using rational Machin arctangent bounds for π.

Radial exponential masses are e^{-j/256}(1-e^{-1/256}); alternating Taylor bounds for the second factor and directed multiplication propagate both endpoints. The Wigner tail is bounded by the integral of the polynomial of absolute coefficients of L_m(2t), L_(m+1)(2t), and t L_m^1(2t), since 2√(v(1-v))≤1 and √(2t/(m+1))≤t on t≥40. Every term integrates by the finite identity ∫_T^∞ e^{-t}t^k dt=e^{-T} Σ_{j=0}^k k! T^j/j!. The implementation uses only the standard library, exact integer square roots, rational arithmetic, and explicit failure checks (no removable assertions).

For mixtures, the Wigner triangle inequality gives A(Σ p_iρ_i)≤Σ p_i A(ρ_i); the triangle inequality for the integral of the vector (√(p_i Q_i))_i gives B(Σ p_iρ_i)≥Σ p_i B(ρ_i). Thus the linear three-quarter bound and uniform positive margin extend to every finite mixture of the allowed pure states. Displacements and rotations preserve A,B.

## Reproduction and prior work

Run `python3 verify.py 2 3 4 5 6 7 8` (all exact, about a few minutes) and `python3 independent_identities.py`. The latter verifies normalization of all nine diagonal Wigner polynomials and their associated-Laguerre derivative identities. Across seven spans, the replay covers 3,584 closed parameter boxes and 36,700,160 paired radial cells. The smallest integer lower numerator is 21676133018555893065238 / 1208925819614629174706176 for the fourfold margin, which is greater than 4/250. The m=2 replay used Python optimized execution, the other six normal execution. The log checker below verifies the stated quantitative constant and coverage. Logs and manifest are provided. The checker proves a quantitative subcase only, not a Lean verification. No external submission or grade change.

Sources:
- Gagatsos, [arXiv:2611.30969](https://arxiv.org/abs/2611.30969), original conjecture and normalization.
- [OQM F19](https://openquantumproblems.com/p/F19), current scope and the earlier reported partials by Ma, Yu and others.
- [Trureturing two-level Fock bound, fixed project record](https://github.com/the-omega-institute/trureturing/blob/864003ba92ba434c283a3c39a28c531e7b9d238d/Library/ContinuousObservables/gagatsos2026wignerhusimi.md), earlier ordinary bound.
- [Yu, Zenodo 24571414](https://doi.org/10.5281/zenodo.24571414), earlier first-four-level claim.
