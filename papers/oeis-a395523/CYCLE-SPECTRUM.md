# Exact cycle spectrum of the Fibonacci iteration above modulus 24

Ximing Wang — supplement to the existing A395523 proof, December 26, 2026.

Let M_e=24·5^e, and f_e(x)=F_x mod M_e. The previously established fiber covering lemma gives base attractor residues 0,1,5,13,17 modulo 24 and base cycles (0),(1),(5),(13,17). This supplement computes the **individual period of every attractor vertex**, hence all cycle counts at all e. Together with the existing fiber covering and tree theorem, it determines the cycle lengths and attached tree types of the entire functional graph. It does not solve A395523 Conjecture 1 or alter the existing proof of Conjecture 2.

## Theorem

For e≥1 let r=x mod 24 be on the base attractor and let z=x mod 5^e, using any integer representative for valuations truncated at e. Write v=v_5, with v(0)=∞.

* On r=0, if z=0 the period is 1. If z is a unit, it is 4·5^(e−1). For 1≤j=v(z)<e it is 4·5^max(0,e−j−3).
* On r=1,5,13,17 put D(z)=1+v(z(z²−1)(z²−25)). Then the period is ℓ·5^max(0,e−D(z)), where ℓ=1 for r=1,5 and ℓ=2 for r=13,17.

In particular for e≥5 the full functional graph has exactly **949e−3304 cycles** and 771 fixed vertices. The total cycle counts for e=0,...,7 are 4,17,54,143,492,1441,2390,3339. No new OEIS entry is proposed here.

## Proof

### 1. Analytic interpolation and exact displacement

Use the twisted Fibonacci interpolation of Rowland–Yassawi (Corollary 16, *p-adic asymptotic properties of constant-recursive sequences*, Indagationes Mathematicae 28 (2017), 205–220, [primary text](https://ericrowland.github.io/papers/p-adic_asymptotic_properties_of_constant-recursive_sequences.pdf)). In K=Q_5(√5), write φ=(1+√5)/2, let ω be the fourth root of unity congruent to 3 modulo 5, and λ=log(φ/ω). The normalized valuation v(5)=1 gives v(λ)=1/2: φ−ω has valuation 1/2 because 1/2−ω has valuation at least 1 and √5/2 has valuation 1/2; the logarithm preserves this valuation. For x≡1 mod 4 the interpolation is
```
 f(z) = sinh(λ z)/sinh(λ),
```
and for x≡0 mod 4 it is g(z)=ω^(-1) f(z). Indeed F_x=2ω^x sinh(λ x)/√5, and F_1=1. The coefficient ratio for f lies in Q_5 (conjugating √5 changes λ to −λ and fixes ω); it is a restricted power series, i.e. its coefficients tend to zero in the 5-adic norm.

For z^(2j+1) the coefficient a_(2j+1) has valuation j−v((2j+1)!), so a_1 is a unit, a_3 and a_5 have valuation 1, all higher coefficients have valuation at least 2 and tend 5-adically to zero. This follows from v(λ)=v(sinh λ)=1/2 and Legendre's factorial formula. Because f(1)=1, a_1−1 is divisible by 5. Thus f(z)−z belongs to 5 Z_5⟨z⟩ and reduction of (f(z)−z)/5 has degree 5 with nonzero leading coefficient. Moreover f is odd, f(1)=1, f(5)=5, giving five exact distinct roots 0,±1,±5 for the displacement.

Successive division of an integral restricted power series by z−r at a root r∈Z_5 preserves integrality and restrictedness: for a series S(z)=Σa_j z^j with S(r)=0, use (z^j−r^j)/(z−r)=Σ_{i=0}^{j−1}z^i r^(j−1−i); the coefficients are convergent integral sums and tend to zero. At the other distinct roots the quotient still vanishes, since Z_5 is a domain. Therefore
```
 f(z)−z = 5 z(z²−1)(z²−25) U(z)
```
with U∈Z_5⟨z⟩. Reducing this identity modulo 5 after dividing by 5, the monic degree-five polynomial multiplies the reduction of U; the left side has degree exactly five. Hence U reduces to a nonzero constant. In particular every U(z) is a unit, proving the asserted D(z), including at the exact roots.

### 2. Period growth for a near-identity restricted series

If H(z)=z+5J(z), J∈Z_5⟨z⟩, and v(H(z)−z)=d≥1 is finite, then
```
 v(H^5(z)−z)=d+1.
```
For δ=H(z)−z and μ=H'(z)≡1 mod 5, the restricted-series Taylor expansion gives H(z+w)=H(z)+μw modulo 5^(d+2) whenever v(w)≥d: the remainder coefficients of degree at least two are divisible by 5, so v(remainder)≥1+2d≥d+2. Inductively H^5(z)−z≡δ Σ_{i=0}^4 μ^i mod 5^(d+2). The sum is 5 mod 25. Also H^5 is of the same restricted-series near-identity form. Iteration proves exact valuation d+j for H^(5^j)−id at z. Consequently the period modulo 5^e is 5^max(0,e−d): this power returns and no smaller power of 5 does, and the minimal period divides any returning power. The case of zero displacement is a fixed point. Specializing H=f proves the odd-residue formula after taking the least common multiple with the base cycle length ℓ (1 or 2, coprime to 5).

### 3. Even fiber

The map g=ω^(−1)f preserves v(z) and reduces to 2z modulo 5. Every nonzero z of valuation j<e must have period divisible by 4, by reducing g(z)/5^j modulo 5. Put H=g^4, a near-identity series as above.

For units, v(H(z)−z)=1. To see this, H(z)−z divided by 5 is an integral restricted series, so its reduction only depends on z modulo 5. The existing A395523 witness gives F^4(24)≡144 mod 25, i.e. v(H(24)−24)=1. Since g commutes with H and is an isometry (its linear coefficient is a unit and all its higher coefficients are multiples of 5), this valuation holds on the orbit of 24, which covers all nonzero residues modulo 5.

For j=v(z)≥1, use the displacement factorization at zero: v(a_1−1)=3 because (z²−1)(z²−25) at zero is 25 and U(0) is a unit. Write g(z)=A z+B z³+... with A=ω^(−1)a_1, B=ω^(−1)a_3. The linear coefficient of H is A^4=a_1^4, so v(A^4−1)=3. The cubic coefficient of H is B A³(1+A²+A⁴+A⁶), as follows by four successive substitutions. Here A²=−a_1²≡−1 mod 125, so the parenthesis is divisible by 125 and the cubic coefficient has valuation at least 4. All remaining nonlinear coefficients (degree at least five, since g is odd) of H have valuation at least 1, because H reduces to z modulo 5. At z of valuation j≥1 their contributions have valuation ≥1+5j>j+3; the cubic term also has valuation ≥4+3j>j+3. The linear displacement term thus uniquely has valuation j+3. Applying the near-identity period growth lemma to H gives the even-fiber formula. The point z=0 is fixed since g is odd.

### 4. Full cycle counts

The previous fiber-tree theorem implies that non-attractor vertices lie at the same depths as their base vertices; all periodic vertices are accounted for by the five attractor fibers.

On the even base fiber, the zero and unit cycles contribute two cycles when e≥1. For each valuation j=1,...,e−1, there are 4·5^(e−j−1) vertices, each with the period in the theorem; hence 5^min(e−j−1,2) cycles. For e≥3 this yields 25e−67 cycles.

On the odd fibers, each base cycle gives the same number of cycles as f on Z/5^e (multiplying their lengths by ℓ). For e≥5, the residues z≡2,3 mod 5 give two cycles. Near ±1, each shell t=v(z∓1)=1,...,e−2 yields four cycles per root, and the deeper neighborhoods have ten fixed points in total. For z=5u, D=4+v(u(u²−1)); the two nonroot residue classes u≡2,3 produce fifty cycles. The three root neighborhoods u≡0,±1 produce 300 cycles per shell t=1,...,e−5, with 375 final fixed points. Thus f has 2+8(e−2)+10+50+300(e−5)+375 = 308e−1079 cycles, including 385 fixed points, for e≥5. There are three such lifted base cycles (over 1, 5, and the pair 13↔17). The full number is (25e−67)+3(308e−1079)=949e−3304. The fixed vertices consist of one over 0 and 385 each over 1 and 5. All formulas count cycles rather than distinct vertices except where expressly stated. The two-element base cycle multiplies the odd periods by two and does not double the cycle counts.

## Verification and attribution

Run `python VERIFY-CYCLE-SPECTRUM.py`. It constructs the complete periodic residue maps for e=0,...,7 (2,343,744 vertices) and independently checks 488,280 individual attractor periods, every predicted cycle multiplicity, and the total cycle count. It also checks 6,325 displacement valuations modulo large powers (e=9,15,25,40,80) by independent fast doubling on CRT representatives, including values near all five roots. The computation verifies finite cases, not the analytic proof itself. Rowland–Yassawi's interpolation and the original manuscript's fiber covering and witness congruence are explicit inputs; the displacement factorization and cycle-spectrum deductions are the added results. No new independent Lean proof, global priority claim or automatic OEIS submission. AI assistance was used in derivation and independent exact checking.
