# An explicit lower-density certificate for OEIS A382837

Ximing Wang — research supplement, December 23, 2026 (AI-assisted).

The [published entry](https://oeis.org/A382837) gives the elementary lower-density bound $1/210$ and numerical evidence for density near 0.08. Its even-gap conjecture was already proved and formalized in [Left to Solve PR #20036](https://github.com/lefttosolve2/open-math-agents/pull/20036). The following finite, exact arithmetic certificate improves the lower bound recorded in the entry; it does not establish existence of the natural density, prove an optimal bound, or claim first priority in the literature.

## Certificate theorem

Write $A=\{n\ge1:n-\chi(n)>\varphi(n)\}$. Then

$$
\underline d(A)\ge \frac{920935350625927485}{15208273956022020874}>\frac3{50}.
$$

**Proof.** Fix $B\ge2$, put $L=\operatorname{lcm}(1,\ldots,B)$, and for $g\mid L$ list the divisors $2\le d_1<\cdots<d_s\le B$ of $g$. If $s$ is odd, append the fictitious cofactor $B+1$. Let $C(g)$ be the resulting sum of reciprocal differences of successive pairs. Every integer $n$ with $\gcd(n,L)=g$ has exactly this prefix of its nontrivial cofactors at most $B$. If $2\le c_1<\cdots<c_r$ are all the nontrivial divisors of $n$, then the original descending-divisor definition gives

$$
\frac{n-\chi(n)}{n}=\sum_{j=1}^r\frac{(-1)^{j-1}}{c_j}.
$$

The magnitudes are decreasing. If the prefix length is even, the remaining alternating sum is nonnegative. If odd, the next cofactor, when present, is at least $B+1$, so the omitted tail is at least $-1/(B+1)$. Thus $(n-\chi(n))/n\ge C(g)$, including when the actual list ends at the prefix. In addition, $g\mid n$ implies $\varphi(n)/n\le\varphi(g)/g$ by the Euler product. Whenever $gC(g)>\varphi(g)$, the whole gcd class belongs to $A$, for all positive $n$.

Each class is periodic modulo $L$ and has exactly $\varphi(L/g)$ residues modulo $L$. Disjointness of classes gives the finite lower-density certificate

$$
\underline d(A)\ge\frac1L\sum_{\substack{g\mid L\\gC(g)>\varphi(g)}}\varphi(L/g).
$$

For $B=53$, exact summation over 884,736 divisor classes yields 685,890 certified classes and the reduced fraction above. The strict comparison to $3/50$ is integer arithmetic. No floating-point threshold or sampling is used in the classification. This proves the claimed lower bound, not that all other classes are disjoint from $A$. QED.

## Independent computations

- [Prime-valuation enumeration and data replay](verify_a382837_extended.py) computes integer class weights with denominator $L$. It replays all 10,000 published b-file terms through 118,930 by cofactor sieve, including every integer not in the b-file within that range; none of these terms is odd. It also checks the minimum-prime and sharpened odd inequalities at every applicable integer in the range.
- [Independent gcd-class computation](independent_density.py) directly enumerates divisors of $L$, constructs each reciprocal-pair bound, and sums $\varphi(L/g)$. It independently reproduces the exact certificates for $B=15,47,53$.
- The finite certificates give 0.035597735598 ($B=15$), 0.053541683824 ($B=31$), 0.059776428606 ($B=47$), and 0.060554889614 ($B=53$). These are rounded display values of rigorous rational lower bounds, not observations of natural density.

```sh
curl -fsSL https://oeis.org/A382837/b382837.txt -o b382837.txt
python3 verify_a382837_extended.py b382837.txt
python3 independent_density.py
```

The existing constellation source has a separate historical Lean 4.24.0 verification: its current blob `5ba2a3aa537406e89d806dbff7d6566c08b57fa2` is byte-identical to the November 30 CI snapshot `849ff0aaacd7e6743a8c4c52bb9b5942add11b32`. The [CI job](https://github.com/vexpaer/justsomepaper/actions/runs/46419165175/job/141849550648) passed build/no-sorry checks and the selected-declaration axiom audit. The new density certificate is exact Python arithmetic plus the proof above; it **has not been formalized in Lean**. It is not a replacement submission for the already solved even-gap target. OEIS update eligibility remains subject to its AI and editorial rules.

## December 24 extension: same modulus, longer known prefix

Every integer from 54 through 58 already divides (L=\operatorname{lcm}(1,\ldots,53)=164249358725037825439200). Therefore the same 884,736 gcd classes also determine the divisor prefix through 58, with no increase in the modulus or class count. Apply the theorem above with (B=58), replacing the final fictitious cofactor by 59. The independent prime-valuation and actual gcd-class implementations now both give 686,741 certified classes, with total weight 10,097,863,566,220,317,942,768. Hence

\[
\underline d(A)\ge\frac{30053165375655708163}{488837377157850670950}>\frac{61}{1000}\approx0.061.
\]
The rational lower bound is about 0.061478861437 (6.147886%). It uses a longer prefix, not a numerical estimate of natural density. [Prime-valuation replay](density_extended.py) and [independent gcd replay](density_independent58.py) both run with the Python standard library. They agree exactly on the B=58 weight; the former also independently checks the B=53 fraction.

### Verified Lean subtheorems (not the complete numerical density theorem)

Three new standalone Lean 4.24.0 / Std sources compile with the official release toolchain, with no sorry, native_decide, or custom axioms:

- [Core](A382837DensityCore.lean): alternating tail inequalities, exact scaled prefix bound for the actual cofactor-form gap, invariance of the known cofactor prefix under gcd class, conditional membership from the totient ratio inequality, and the finite periodic counting lemma. The cofactor-form gap uses the reciprocal divisor list; its equivalence to the original descending-divisor definition is still a prose mathematical bridge.
- [Arithmetic](A382837DensityArithmetic.lean): kernel-proved exact class-weight sums at B=15 (12828/360360) and B=23 (250206168/5354228880, greater than 4%). No axioms for these numerical equalities. These are arithmetic certificates, not yet the end-to-end density statements.
- [Bridge](A382837DensityBridge.lean): proves the arithmetic evaluator agrees with the list-based certificate, checks all d=2…58 divide L and the scaling denominator D, and establishes the actual cofactor bound at B=58. The totient monotonicity inequality remains explicit input from the existing historical Lean theorem, and the counting identity for all gcd-class residue multiplicities has not been integrated with the new proof. The 884,736-class numerical B=58 sum is exact independently replayed Python, not yet a Lean kernel equality.

Run from this folder with the official Lean 4.24.0 binary:

```sh
lean -o A382837DensityCore.olean A382837DensityCore.lean
lean -o A382837DensityArithmetic.olean A382837DensityArithmetic.lean
LEAN_PATH=. lean A382837DensityBridge.lean
python3 density_extended.py
python3 density_independent58.py
```

All printed axiom dependencies are subsets of the three standard axioms; the arithmetic equality proofs use none. The existing constellation CI badge is historical and not a claim that the new density threshold is fully Lean-verified. No claim that natural density exists, or of global first priority, or of OEIS acceptance.
