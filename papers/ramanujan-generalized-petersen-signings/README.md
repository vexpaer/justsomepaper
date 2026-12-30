# Strict Ramanujan signings for generalized Petersen graphs

**Author:** Ximing Wang. Mathematics with AI assistance (Gemini2 seat G2-05 Round 2; Dot independent review and extension). December 24, 2026.

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Exact verifier](verify.py) · [Certificates](cert.json)

Every connected simple cubic generalized Petersen graph GP(n,k) that is Ramanujan admits an explicit signing of strictly sub-Ramanujan norm. A pigeonhole argument excludes n ≥ 256; whole-parameter exact Fourier classification gives 460 accepted pairs (not necessarily distinct isomorphism classes), 198 nonbipartite, largest n = 112. All 460 strict signed certificates pass 41,352 integer Bareiss pivots. In the infinite family even n and k, a deterministic signing has exact norm sqrt(5+2 sqrt(2)), even when the unsigned graph is not Ramanujan. Only finitely many GP(n,k) are Ramanujan. The general Ramanujan-base Bilu–Linial question remains open.

Run `python verify.py` next to `cert.json` (Python standard library, all exact integer arithmetic). 16,129 parameter pairs, 205,601 outward interval determinant checks; strict signs, no unknown cases. The first-page author and PDF metadata match. Lean not formalized. No release or DOI yet. [Priority assessment](PRIORITY.md) · [O.W.L. rating](RATING.md).

## Modular-group signings (G2-05 Round 3)

[PDF](modular-signings/modular-signing.pdf) · [TeX](modular-signings/modular-signing.tex) · [Exact independent replay](modular-signings/verify_modular_signing.py). On every simple cubic Schreier graph with involution U and T=UV, V³=I, the explicit signed adjacency T+T⁻¹−U has norm ≤√7 strictly below 2√2; exact integer SOS, sharp on the S4 Cayley graph. Universal free-product formula for all m≥3. Independent SOS rows checked on nine group presentations and exact characteristic-polynomial root counts for A4, S4, A5 and PSL(2,7). S4 is Ramanujan after excluding ±3; no generalized claim for other primes. This is a noncommutative family, not the general Ramanujan-base conjecture. Lean pending.

## Explicit LPS Ramanujan spin covers (G2-05 R6)

[PDF](lps-spin-signings/spin-signing.pdf) · [TeX](lps-spin-signings/spin-signing.tex) · [exact replay](lps-spin-signings/verify_spin.py) · [priority](lps-spin-signings/PRIORITY.md). G2-05 Round 6 independent repair: an explicit scalar-normalized two-fold SL2 cover of every specified nonbipartite LPS graph is Ramanujan. Discriminant-form anti-invariance proves scalar-residue theta difference cusp at every cusp; Deligne and primitive quaternion nonbacktracking traces give the sharp 2√p signed norm. 54 exact count tests, 5,070,672 transition checks and 13,600 cusp exponent histograms. Classical projective LPS and recent arithmetic towers credited; no general Bilu–Linial solution or Lean. A/70 provisional.

## Composite-modulus central-character covers (G2-05 R7)

[PDF](lps-spin-signings/composite-moduli/paper.pdf) · [TeX](lps-spin-signings/composite-moduli/paper.tex) · [verification](lps-spin-signings/composite-moduli/verify.js) · [priority](lps-spin-signings/composite-moduli/PRIORITY.md).

G2-05 Round 7, independently reconstructed: for any odd composite or prime-power modulus split for the prime norm, the full determinant-normalized quaternion Cayley graph and its projective quotient are connected nonbipartite Ramanujan graphs. Every nontrivial character of the multi-prime center yields a 2√p norm bound by simultaneous anti-invariant theta cancellation. When N>p/2 this gives 2^t−1 pairwise switching-inequivalent signings of the simple base. The earlier N>2√p sufficiency fails at p=149,N=35. 7,388,728 exact transitions and 106 central-return comparisons pass. Classical congruence Ramanujan theory credited; no global priority or general signing claim; no Lean. A/72 provisional.

## Explicit Ramanujan signings of all regular line graphs (G2-05 R8)

[PDF](regular-line-graphs/paper.pdf) · [TeX](regular-line-graphs/paper.tex) · [exact verifier](regular-line-graphs/verify.js) · [scope](regular-line-graphs/PRIORITY.md).

G2-05 R8 independent major extension: every finite simple d-regular line graph (d≥2, simple root), whether or not the unsigned base is Ramanujan, admits an explicit signing of norm ≤2√(d−1). Root degree≥4 uses local conference matrices and prime intervals; cubic and (2,3) semiregular cases use locally maximal cuts and exact block quotients; all other semiregular cases closed. Generalizes to regular edge-clique partitions of membership at most three and clique order≥21, including linear 3-uniform regular hypergraph intersection graphs. Exact T(10) norm≤6 replaces floating greedy. 1,753 finite prime-power checks, eight conference identities, 28 exact PSD graph checks pass. Classical incidence/conference inputs credited, prior general counterexamples distinguished; general Ramanujan-base conjecture still open, no Lean. E/77 provisional.


## Irregular ordinary line graphs and Krausz-three maximum degree

R9 independently strengthened: all finite simple ordinary line graphs of maximum degree Δ≥2 admit signing norm≤2√(Δ−1), without root regularity; every finite simple graph of Krausz dimension ≤3 and Δ≥58 also admits this bound without minimum or uniform clique sizes. Exact optimum signed K11 norm √13; local norm-sum method obstruction only. Paley and Cullinan–Hajir explicit interval credited, unrestricted counterexample literature distinguished. Exact 13,949 triples, 33,866 small-clique matrices and 200 irregular root PSD certificates pass; nonuniform and low-degree constructions are new scope (difficulty and originality +1 each, E/79). No unrestricted Bilu–Linial or Lean.

[PDF](irregular-line-graphs-and-krausz-three/paper.pdf) · [TeX](irregular-line-graphs-and-krausz-three/paper.tex) · [Verification](irregular-line-graphs-and-krausz-three/)


## December 26 — Cyclic Latin-square signing theorem

Independent R11 reconstruction: every cyclic Latin-square graph of order r≥2 admits a signing of norm≤2√(3r−4), with unsigned Ramanujan range r≤16. Eight missing orders filled by exact integer PSD, K4 direct, plus three concrete cyclic Steiner block graphs; twelve exact witness matrices, repaired rational LDL and exact unsigned spectra, 1,458 length-four walk controls. Standard incidence Gram credited, mixed-clique moment corrected to odd incidence rather than all mixed walks. Not all Latin squares or general Bilu–Linial; no Lean. E/79 retained.

[PDF](cyclic-latin-square-all-orders/paper.pdf) · [TeX](cyclic-latin-square-all-orders/paper.tex) · [Scope and priority](cyclic-latin-square-all-orders/PRIORITY.md) · [Verification](cyclic-latin-square-all-orders/)

## December 26 — Every Latin-square graph

[PDF](latin-square-all-orders/paper.pdf) · [Source](latin-square-all-orders/paper.tex) · [Priority](latin-square-all-orders/PRIORITY.md) · [Exact checks](latin-square-all-orders/verify.log). Independent reconstruction and substantial extension of Gemini2 R12/R13: every Latin square graph of every order r≥2 (not only cyclic or group tables) admits a strict two-sided signing norm<2√(3r−4); all order 2≤r≤16 are unsigned Ramanujan. New universal row-column Kronecker anticommutator bound solves r=5,8,11,19,20; exact 147 main classes and independent 564 isotopy classes of r=7, all reduced squares r=2,3,4; prior local criterion and 868 prime-power sieve rows cover remaining orders. Actual published McKay catalogues credited/not redistributed; exact Bareiss norm certificates, no numerical eigenvalue reliance. General Bilu–Linial open, no Lean. E/82 (+1 difficulty, originality and reach).

## December 26 — Steiner triple-system block graphs

[PDF](steiner-triple-system-signings/paper.pdf) · [TeX](steiner-triple-system-signings/paper.tex) · [Priority](steiner-triple-system-signings/PRIORITY.md) · [Verification](steiner-triple-system-signings/). Gemini2 R14 independently extended: all unsigned Ramanujan Steiner triple-system block graphs have strict two-sided signings; all admissible orders except universal v=39, with one Bose39 explicit witness. Eight uniform clique regimes plus 82 exact finite certificates, 247-vertex Bose39; all 46,656 principal Gram patterns exclude signed-incidence transfer at replication h≥11. Primary order-15 catalogue cited and hash-pinned, not redistributed. E/83 (reach +1), no general Bilu–Linial or Lean.

## December 26 — Odd graph exterior-algebra signings

[PDF](odd-graph-exterior-signings/paper.pdf) · [TeX](odd-graph-exterior-signings/paper.tex) · [Priority](odd-graph-exterior-signings/PRIORITY.md) · [Verification](odd-graph-exterior-signings/). Gemini2 R15 finite examples independently extended to all odd graphs K(2k+1,k): even k minimum signed norm √(2k+1), all minimizers switch-equivalent up to global sign via exterior Hodge signing. Odd k equality impossible, explicit one-coordinate reflection signing exact norm (√(2k−1)+√(2k+7))/2. Strict Ramanujan bound for every k≥2, including unsigned non-Ramanujan k≥5. 13,461 hexagons, exact cubic/compression identities, 10 SRG signings and 20 exact PD checks. Prior Petersen case credited, no general Bilu–Linial resolution or Lean. E/85 (difficulty and originality +1).

## December 26 — Pair-label Walsh Kneser signings

[PDF](pair-label-walsh-kneser/paper.pdf) · [TeX](pair-label-walsh-kneser/paper.tex) · [Priority](pair-label-walsh-kneser/PRIORITY.md) · [Verification](pair-label-walsh-kneser/). Gemini2 R16 finite examples inspired a new independent Walsh construction: every K(N,2) for 5≤N≤q=2^r has explicit signed norm ≤q+2√q+1. In particular strict two-sided Ramanujan signings for q≥64 and N=q or q−1, plus exact terminal intervals. Injective pair labels, symmetric nondegenerate bilinear form ac+ad+bc on every incidence star, and exact mask identity. 2,396,736 affine identities, 4,325,492 mask entries and field/table orthogonality and exact thresholds PASS, root rerun byte-identical. Classical unsigned K(N,2) property credited to Krebs–Shaheen, no separate novelty claim for finite R16 certificates. E/86 (reach +1); general Bilu–Linial remains open, no Lean. E/86.

## December 26 — Finite Vieta–Walsh signings

[PDF](vieta-walsh-finite-signings/paper.pdf) · [TeX](vieta-walsh-finite-signings/paper.tex) · [Priority](vieta-walsh-finite-signings/PRIORITY.md) · [Verification](vieta-walsh-finite-signings/). Gemini2 R17 independently extended finite explicit signings to K(N,2), 5≤N≤32 (14 additional N=19..32), K(8,3) and J(N,3,1), 7≤N≤11. 34 exact integer diagonal-dominance positive-definite certificates, including 40 Bareiss checks on original 20; original signing hashes matched. Classical full Walsh norm and Vieta injection are background, Petersen prior; no general analytic or Bilu–Linial claim, no Lean. E/86 retained.

## December 26 — Odd-prime Paley–Vieta Kneser signings

[PDF](odd-prime-paley-vieta/paper.pdf) · [TeX](odd-prime-paley-vieta/paper.tex) · [Priority](odd-prime-paley-vieta/PRIORITY.md) · [Verification](odd-prime-paley-vieta/). Gemini2 R19 independently repaired the exceptional zero-extension at t=0 and extended the odd-prime Paley–Vieta norm bound to p+4√p+6 for p≡3 mod 4; explicit strict Ramanujan signings for every K(N,2), N≥181 (earlier incoming cutoff 318), and additional intervals 149–150, 159–166, 172–178. Classical Weil and Nagura credited; 848 exact threshold checks, 7,013,422 star-entry checks, 21,526 hyperbola counts, seven Gram identities, and 13 finite signing replays pass. General Bilu–Linial remains open, no Lean. E/87 (reach +1).

## December 26 — All two-subset Kneser signings

[PDF](all-two-subset-kneser-signings/paper.pdf) · [TeX](all-two-subset-kneser-signings/paper.tex) · [Priority](all-two-subset-kneser-signings/PRIORITY.md) · [Verification](all-two-subset-kneser-signings/). Gemini2 R20 independently corrected both square-class star sign scalings, zero star, and prior coverage. Every K(N,2), N≥5, now admits an explicit strict two-sided Ramanujan signing: 41 prior intermediate orders, 22 new rational Fourier, 27 finite individual and 58 larger endpoint intervals cover every N=33..180 (107 previously missing). Seven exact endpoint matrices, largest 11,935 vertices, strict integer positive-definiteness margins; 24 Gram tables, 2,243,344 scaling identities, 16,900 rational Fourier coefficient checks, 54 individual and 14 endpoint certificates. Prior R17 N5..32 and R19 N≥181 credited. Unrestricted regular graph Bilu–Linial has published counterclaims; the Ramanujan-base restriction and k≥3 families remain open. Provisional E/88 (22/22/14/19/7/4; originality +1 on prior R19 E87 for complete specified family, existing reach calibration maintained); not a general theorem or O claim, no Lean.

## Ramanujan Kneser k≥3 (R21) — December 27, 2026

[Manuscript](ramanujan-kneser-k3/paper.pdf) · [TeX](ramanujan-kneser-k3/paper.tex) · [Scope and priority](ramanujan-kneser-k3/PRIORITY.md) · [Verification](ramanujan-kneser-k3/).

K(8,3) explicit norm<5<6, 56 exact positive Bareiss minors, 2352 classification controls. Combined previous families closes ordinary Ramanujan Kneser bases k≥2, not general Bilu–Linial. Local P/46; parent E/88 retained. Prior symplectic construction credited. No Lean verification or general-conjecture claim.

## Three sparse Hermitian Ramanujan signings (R23+) — December 27, 2026

[PDF](sparse-hermitian-finite-signings/paper.pdf) · [TeX](sparse-hermitian-finite-signings/paper.tex) · [Scope and verification](sparse-hermitian-finite-signings/). Exact norm-squared upper bounds <17,73,162 for sparse NU(3,q) at q=3,5,7 (Ramanujan limits 20,76,164), n=63,525,2107; independent graph and integer congruence certificates. Dense weighing matrix classical; no infinite-family result. E/88 retained, no Lean.


## lps finite strict sign conventions — December 27, 2026

[PDF](lps-finite-strict-sign-conventions/paper.pdf) · [TeX](lps-finite-strict-sign-conventions/paper.tex) · [Verification and scope](lps-finite-strict-sign-conventions/). Four exact finite LPS strict signings (p,q)=(13,17),(17,13),(29,13),(53,17) with norm² <51,63,114,199, against 52,68,116,212; two exact Rayleigh counterexamples for positive-a0 convention. Existing nonstrict infinite LPS covers credited; purported R24 infinite central-character argument HOLD. E/88 retained, no Lean.

## December 28 — Uniform strict signings of symplectic polar graphs

[PDF](symplectic-polar-caterpillar-signings/paper.pdf) · [TeX](symplectic-polar-caterpillar-signings/paper.tex) · [Verification](symplectic-polar-caterpillar-signings/). Gemini1 G1-02 Bilu R4, independently repaired zero-prefix, varying-representative, and per-pattern Fourier supremum gaps. For every m≥2 and sufficiently large odd prime power q an explicit signing has norm q^(m−1)+O_m(q^(m−3/2)), strictly below 2√(d−1). Exact 9,160 pattern term identities and 25,936 W0 square entries; 2,944 numerical diagnostics (not proof). No general Bilu–Linial resolution or base-graph Ramanujan assertion. Parent E/88 unchanged, unformalized.

## December 30 — Uniform symplectic power-of-two towers (Gemini1 G1-02 R6 + dot)

[PDF](symplectic-polar-power-two-tower/paper.pdf) · [Source](symplectic-polar-power-two-tower/paper.tex) · [Exact verification](symplectic-polar-power-two-tower/). Independently verified W(3,q), then generalized by alternating quadratic-extension recursion to every vector dimension N=2^a≥4 and every odd prime power q≡1 mod 4, uniformly down to q=5. The signed norm is <2√(d−1), and the base and connected nonbipartite two-lift are Ramanujan. 4,452,692 integer/rational checks. Distinct uniform small-field improvement of the Dec 28 large-q theorem; no general Bilu–Linial solution or Lean. Parent E/88 retained.

## December 31 — Strict signings for every odd-order W(3,q)

[PDF](symplectic-polar-all-odd-q/paper.pdf) · [TeX](symplectic-polar-all-odd-q/paper.tex) · [Exact verification](symplectic-polar-all-odd-q/). Gemini1 G1-02 R6 Hermitian trace-mask extension independently reconstructed: all odd prime powers q≡3 mod 4, including q=3, yield strict Ramanujan signings and connected nonbipartite Ramanujan two-lifts of W(3,q). Together with the prior alternating tower this closes all odd q in dimension 4. 2,304,896 exact square entries plus block and Paley identities. General Ramanujan-base Bilu–Linial remains open; E/88 retained, no Lean.

## December 31 — Strict signings of W(5,q) and the 3·2^a polar tower

[Strict signings of W(5,q) and the 3·2^a polar tower](symplectic-polar-3x2a-tower/paper.pdf) · [audit](symplectic-polar-3x2a-tower/AUDIT.md). Every odd prime power q≥3 admits an explicit strict Ramanujan signing and a connected nonbipartite Ramanujan two-lift of W(5,q). Alternating quadratic-extension recursion further gives vector dimensions N=3·2^a, a≥2, q≡1 mod 4, uniformly down to q=5. The general Bilu–Linial conjecture and q≡3 mod 4 higher tower are not proved. Companion verifier passed all five stages. Exact integer residual certificates at q=3,5 give signed norm <21 and <55, respectively; exact T²=3⁴I, Paley identities, analytic Katz and recursion bounds. The FFT spectrum checks are numerical diagnostics only. The corrected verifier adds an explicit int64 overflow guard and was rerun successfully. Parent E/88 retained; no Lean.

## December 31 — Odd-u towers and orthogonal polar signings

[Polynomial-threshold odd-u symplectic polar towers](symplectic-polar-odd-u-duality/paper.pdf) · [audit](symplectic-polar-odd-u-duality/AUDIT.md). For odd u≥5, explicit strict Ramanujan signings of W(2u−1,q) hold for odd prime powers q≥(A+2)², A=(u−1)²/2, and the higher tower N=u·2^a, a≥2, q≡1 mod 4, q≥A+2. For u=5 the sharper base bounds q≥67 (3 mod 4) and q≥81 (1 mod 4), and higher tower q≥9, apply. These are sufficient thresholds, not all fields or general Bilu–Linial. G1-02 supplied layered Gauss-sum duality with C=(u−3)(u−1). Dot independently reconstructed the direct Katz layer exponent and combined it with the dual bound, improving C to A for u≥7. Original numeric Fourier checks rerun successfully, and independent threshold audit: 251,552 exact rational/integer assertions. Floating-point checks are diagnostics, not proof. Parent E/88 retained; no Lean.

[Orthogonal Q(4,q) Paley–conference signings (Rev4)](orthogonal-polar-q4q-paley-conference/paper.pdf) · [audit](orthogonal-polar-q4q-paley-conference/AUDIT.md). The specified signing of Q(4,q) has signed norm ≤2q for odd prime powers q≡1 mod 4, q≥9; q=5 has norm <21/2. This proves strict Ramanujan two-lifts in the stated family, not q≡3 mod 4 or general Bilu–Linial. G1-02 Rev4 closes the previously held semilinear descent: inversion of both torus coordinates and δ→−δ, descended h=2(u₁v₂−u₂v₁+v₁−v₂), six-line arrangement with four triple points and nontrivial ten boundary monodromies, Euler characteristic two and weight-two H_c². Both original verifiers rerun successfully; q=5 exact 312 positive Bareiss minors; independent 14,003 exact descent/scalar checks. Numerical spectra are diagnostics only. Parent E/88 retained; no Lean.



