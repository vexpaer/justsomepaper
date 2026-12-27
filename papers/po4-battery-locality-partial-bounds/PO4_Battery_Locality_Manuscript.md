# Partial Bounds for PO4: Pairwise-Anticommuting and Intersecting Quantum Batteries

## Abstract

We study Open Quantum Problem PO4 (*Battery locality in noncommuting charging-power bounds: $\sqrt{k_B}$ or $k_B$?*, [official problem page](https://openquantumproblems.com/np/PO4)). Mathew ([arXiv:2609.06104v1](https://arxiv.org/abs/2609.06104v1), 2026) gives the $K_M$ construction with $F(k_B)\geq\sqrt{k_B+1}$ and a commuting-battery constant-2 bound, while the general noncommuting upper bound is $6k_B$.

This manuscript records an **Improved / partial result**, not a solution of unrestricted PO4. Its new restricted-class contributions are:

1. A norm ceiling for arbitrary pairwise-anticommuting $k_B$-local battery terms, matching the $K_M$ lower bound to leading constant 1.
2. A Nesterov-$\pi/2$ upper bound of order $\sqrt{k_B}$ for batteries whose support hypergraph is intersecting, without assuming pairwise anticommutation. Together with Mathew's construction this gives matching-order bounds in this restricted class for $k_C^{\mathrm{eff}}=1$.
3. A block-disjoint-union corollary obtained by grouping pairwise-anticommuting blocks as commuting super-sites.
4. A general noncommuting upper bound $F(k_B)\leq2(k_B-1+1/k_B)$, using the weighted uniform-hypergraph matching theorem of Füredi–Kahn–Seymour (1993) and private-vertex padding for supports of rank at most $k_B$.
5. A constant-2 bound for ancilla-free one-site chargers, independent of battery locality.

The commuting-battery constant 2 itself is prior: Mathew (2026) already proves it. The Riesz interpolation argument below is an alternative derivation; the block-disjoint-union consequence is the additional result. Likewise, the FKS weighted matching theorem is prior combinatorics; Theorem 4 is its application to the battery commutator bound. Füredi (1981) alone is not the weighted polytope theorem needed for this step.

The Lean file is a scoped auxiliary formalization of scalar algebraic lemmas and a finite $K_4$ support/Pauli-parity certificate. It does not formalize the operator-norm arguments, Nesterov's SDP inequality, the Riesz interpolation formula, or the FKS matching-polytope theorem. The Python program performs finite and numerical spot checks, not a proof of the general statements.

The unrestricted asymptotic exponent of $F(k_B)$ over arbitrary non-intersecting, non-block-disjoint hypergraphs on unbounded $N$ remains open.

---

## 1. Exact Ceiling for Pairwise-Anticommuting Batteries

**Theorem 1.** *Let $H_B = \sum_{X} h_X$ be a $k_B$-local battery ($|X| \le k_B$, $k_B \ge 2$) with local load $g_B = \max_i \sum_{X \ni i} \|h_X\| > 0$ whose nonzero terms pairwise anticommute: $\{h_X, h_{X'}\} = 0$ for $X \neq X'$. Then:*
$$\|H_B\| \le \frac{k_B}{2\sqrt{k_B - 1}}\, g_B,$$
*and consequently, for every charger $H_C$ (of any locality or ancilla structure),*
$$\|[H_B, H_C]\| \le 2 \|H_B\| \|H_C\| \le \frac{k_B}{\sqrt{k_B - 1}}\, g_B \|H_C\|.$$
*Moreover, if every term has uniform norm $m = g_B / 2$ (as in $2$-regular star models such as $K_M$), then $\|H_B\| \le \frac{g_B}{2}\sqrt{k_B + 1}$, which is saturated identically by Mathew's $K_M$ model ($k_B = M - 1$, $g_B = 2$, $\|H_B^{\mathrm{NC}}\| = \sqrt{M}$).*

*Proof.* Because $\{h_X, h_{X'}\} = 0$ for all $X \neq X'$, every two nonzero terms must have intersecting supports ($X \cap X' \neq \emptyset$). Let $X_0$ be a term attaining the maximum norm $m := \max_X \|h_X\| \le g_B$, with $k := |X_0| \le k_B$. Summing local loads over all $i \in X_0$ counts $X_0$ itself $k$ times and every other term $X \neq X_0$ at least once:
$$\sum_{X} \|h_X\| + (k - 1) m \le \sum_{i \in X_0} \sum_{X \ni i} \|h_X\| \le k g_B.$$
Since $k \le k_B$ and $m \le g_B$, $(k_B - k)(g_B - m) \ge 0$ gives (`intersecting_weight_monotone` in Lean 4)
$$\sum_{X} \|h_X\| \le k_B g_B - (k_B - 1) m.$$
Now pairwise anticommutation implies $H_B^2 = \sum_X h_X^2$, so
$$\|H_B\|^2 = \|H_B^2\| \le \sum_X \|h_X\|^2 \le m \sum_X \|h_X\| \le m\big(k_B g_B - (k_B - 1) m\big).$$
By the exact quadratic discriminant identity (`anticommuting_discriminant_identity`, `anticommuting_norm_ceiling` in Lean 4),
$$4(k_B - 1) m\big(k_B g_B - (k_B - 1) m\big) + \big(2(k_B - 1) m - k_B g_B\big)^2 = k_B^2 g_B^2,$$
whence $\|H_B\|^2 \le \frac{k_B^2}{4(k_B - 1)} g_B^2$. When $g_B = 2m$, $m(k_B \cdot 2m - (k_B - 1) m) = (k_B + 1) m^2$ (`anticommuting_uniform_saturation`). Finally, $(k_B + 1)(k_B - 1) = k_B^2 - 1 < k_B^2$ (`anticommuting_bracketing_strict`), so $\sqrt{k_B + 1} < \frac{k_B}{\sqrt{k_B - 1}}$ for all $k_B \ge 2$ with ratio $1 + O(k_B^{-2})$. $\square$

---

## 2. Universal $O(\sqrt{k_B})$ Ceiling for All Intersecting Noncommuting Batteries

**Theorem 2.** *Let $H_B = \sum_X h_X$ be any (not necessarily anticommuting) battery on $N$ qubits with local load $g_B = \max_i \sum_{X \ni i} \|h_X\|$ and total weight $\sum_X \|h_X\| \le k_B g_B$ (which holds for every intersecting hypergraph of rank $\le k_B$, including $K_M$ and $\mathrm{PG}(2, q)$). Let $H_C = \sum_{i=1}^N Y_i \otimes A_i$ be any single-Pauli $k_C^{\mathrm{eff}} = 1$ charger with arbitrary ancilla operators $A_i$. Then:*
$$\|[H_B, H_C]\| \le \sqrt{2\pi}\, g_B \sqrt{k_B}\, \|H_C\|.$$
*For a general $k_C^{\mathrm{eff}} = 1$ charger $H_C = \sum_{i=1}^N (X_i \otimes A_i^X + Y_i \otimes A_i^Y + Z_i \otimes A_i^Z + I_i \otimes A_i^0)$, local Pauli conjugation projects out each component with norm $\le \|H_C\|$, giving $\|[H_B, H_C]\| \le 3\sqrt{2\pi}\, g_B \sqrt{k_B}\, \|H_C\|$.*

*Proof.* Write $w_X = \|h_X\|$, $\hat{h}_X = h_X / w_X$ ($\|\hat{h}_X\| = 1$), and $C_X = \sum_{i \in X} Y_i \otimes A_i$. Since $[h_X, H_C] = [h_X, C_X]$, for any unit vectors $|\phi\rangle, |\psi\rangle \in \mathcal{H}_B \otimes \mathcal{H}_A$:
$$|\langle \phi | [H_B, H_C] | \psi \rangle| \le \sum_X w_X |\langle \hat{h}_X \phi | C_X \psi \rangle| + \sum_X w_X |\langle C_X^\dagger \phi | \hat{h}_X \psi \rangle|.$$
By Cauchy–Schwarz over $X$, the first sum is bounded by $\left(\sum_X w_X\right)^{1/2} \left(\sum_X w_X \|C_X \psi\|^2\right)^{1/2} \le \sqrt{k_B g_B} \left\|\sum_X w_X C_X^\dagger C_X\right\|^{1/2}$ (and analogously for the second sum).

To bound $\left\|\sum_X w_X C_X^\dagger C_X\right\|$, note that $Y_1, \dots, Y_N$ commute, so $\sum_X w_X C_X^\dagger C_X$ is block-diagonal in the product $Y$-eigenbasis $|y\rangle$ ($y \in \{\pm 1\}^N$). Absorbing $y_i$ into $A_i$ (which leaves $\|H_C\| = \max_{\varepsilon \in \{\pm 1\}^N} \|\sum_i \varepsilon_i A_i\|$ invariant), for any unit vector $|u\rangle \in \mathcal{H}_A$ define $v_i := A_i |u\rangle$. Then $\left\|\sum_{i=1}^N \varepsilon_i v_i\right\|_2 \le \|H_C\|$ for all $\varepsilon \in \{\pm 1\}^N$. Setting $K_{ij} := \sum_{X \ni i, j} w_X$, the matrix $K$ is real symmetric positive semidefinite with diagonal $K_{ii} = \sum_{X \ni i} w_X \le g_B$, and $M_{ij} := \operatorname{Re}\langle v_i, v_j \rangle$ is real symmetric positive semidefinite with $\varepsilon^T M \varepsilon \le \|H_C\|^2$ for all $\varepsilon \in \{\pm 1\}^N$. By Nesterov's $\frac{\pi}{2}$ theorem (1998) for PSD quadratic forms over the hypercube:
$$\sum_X w_X \|C_X (|y\rangle \otimes |u\rangle)\|^2 = \operatorname{tr}(K M) \le \frac{\pi}{2}\, g_B \max_{\varepsilon \in \{\pm 1\}^N} \varepsilon^T M \varepsilon \le \frac{\pi}{2}\, g_B \|H_C\|^2.$$
Hence $\|[H_B, H_C]\| \le 2 \sqrt{k_B g_B} \sqrt{\frac{\pi}{2} g_B} \|H_C\| = \sqrt{2\pi}\, g_B \sqrt{k_B}\, \|H_C\|$. $\square$

---

## 3. Known Commuting Bound 2, Riesz Derivation, and Block-Disjoint Unions

**Theorem 3 (Known commuting bound; Riesz derivation and block-disjoint corollary).** *For every commuting battery $H_B^{\mathrm{c}}$ with local load $g_B$ and every charger $H_C$ with effective battery locality $k_C^{\mathrm{eff}}$,*
$$\|[H_B^{\mathrm{c}}, H_C]\| \le 2 k_C^{\mathrm{eff}} g_B \|H_C\|.$$
*The constant 2 is already established by Mathew (2026, Eqs. (5), (8), and (35)); it is not a new bound here. We give an alternative Riesz-interpolation derivation and use the bound to prove the additional block-disjoint-union corollary: any block-disjoint union $H_B = \sum_{\ell=1}^L H_{B,\ell}$ of pairwise-anticommuting $k_B$-local batteries obeys $\|[H_B, H_C]\| \le \frac{k_B}{\sqrt{k_B - 1}} k_C^{\mathrm{eff}} g_B \|H_C\|$ independently of $L$ and $N$.*
 
*Proof.* Mathew's commuting transition bound (Eq. (55)) gives $\Pi_{E'} H_C \Pi_E = 0$ whenever $|E' - E| > \Delta := 2 k_C^{\mathrm{eff}} g_B$. For any unit vectors $|\phi\rangle, |\psi\rangle$, $f(t) := \langle \phi | e^{i t H_B^{\mathrm{c}}} H_C e^{-i t H_B^{\mathrm{c}}} | \psi \rangle$ is a finite trigonometric polynomial of exponential type $\le \Delta$ with $\sup_{t \in \mathbb{R}} |f(t)| \le \|H_C\|$. By M. Riesz's interpolation formula (1914),
$$i \langle \phi | [H_B^{\mathrm{c}}, H_C] | \psi \rangle = f'(0) = \Delta \sum_{k \in \mathbb{Z}} (-1)^k p_k \, f\!\left(\frac{(k + \tfrac{1}{2})\pi}{\Delta}\right), \qquad p_k := \frac{1}{\pi^2 (k + \tfrac{1}{2})^2} > 0, \quad \sum_{k \in \mathbb{Z}} p_k = 1.$$
Taking absolute values gives $|\langle \phi | [H_B^{\mathrm{c}}, H_C] | \psi \rangle| \le \Delta \|H_C\| = 2 k_C^{\mathrm{eff}} g_B \|H_C\|$. For a block-disjoint union $H_B = \sum_{\ell=1}^L H_{B,\ell}$, each block acts as a single super-site of norm $\le \frac{k_B}{2\sqrt{k_B - 1}} g_B$ (Theorem 1), so $H_B$ is $1$-local commuting on the $L$ super-sites with $g_{\mathrm{super}} \le \frac{k_B}{2\sqrt{k_B - 1}} g_B$, yielding $\|[H_B, H_C]\| \le 2 k_C^{\mathrm{eff}} g_{\mathrm{super}} \|H_C\|$. $\square$

**Theorem 4 (FKS-Derived General Bound & $F(2) \le 3$).** *For every (arbitrary noncommuting) $k_B$-local battery $H_B = \sum_X h_X$ on any $N$ qubits and every charger $H_C$,*
$$F(k_B) \le 2\!\left(k_B - 1 + \frac{1}{k_B}\right) < 6 k_B \qquad (\forall k_B \ge 1).$$
*In particular, $F(2) \le 3$ (all $2$-local batteries), $F_{\mathrm{bip}}(2) \le 2$ (bipartite $2$-local batteries), and $F_{\mathrm{interval}}(k_B) \le 2$ (1D interval-local batteries).*

*Proof.* First combine terms with identical supports, discard zero terms and discard empty supports (scalar terms commute with $H_C$). If $g_B=0$, all remaining terms vanish and the claim is trivial. For $k_B=1$, the remaining singleton supports are disjoint, so the battery is commuting and the claim follows from Theorem 3. For $k_B\geq2$, pad each nonempty support $X$ with $k_B-|X|$ private dummy vertices, obtaining a $k_B$-uniform hypergraph $\mathcal H'$. Two padded edges intersect exactly when their original supports intersect. The fractional-matching constraints at the new vertices are $x_X\leq1$; these are redundant because every original edge is nonempty and any original vertex $i\in X$ already gives $x_X\leq\sum_{X'\ni i}x_{X'}\leq1$.

The vector $x_X=w_X/g_B$, where $w_X=\|h_X\|$, is a fractional matching. The weighted uniform-hypergraph theorem of Füredi–Kahn–Seymour (1993, Theorem 1.3) gives the polytope inclusion $\mathrm{FMP}(\mathcal H')\subseteq C\,\mathrm{MP}(\mathcal H')$, where $C=k_B-1+1/k_B$ and $\mathrm{MP}$ is the convex hull of matching incidence vectors. Hence $x/C=\sum_M p_M\mathbf 1_M$ for a probability distribution over matchings. Set $\lambda_M=Cg_Bp_M$ and $H_B^{(M)}=\sum_{X\in M}h_X/w_X$. Then $\sum_M\lambda_M=Cg_B$ and $\sum_{M\ni X}\lambda_M=w_X$, so $H_B=\sum_M\lambda_M H_B^{(M)}$. Each $M$ is a matching of the original supports, hence $H_B^{(M)}$ is commuting with local load at most $1$. Applying the known commuting bound of Theorem 3 to each matching and using the triangle inequality gives
$$\|[H_B,H_C]\|\leq 2C k_C^{\mathrm{eff}}g_B\|H_C\|.$$
$\square$

---

## 4. Ancilla-Free $k_C^{\mathrm{eff}} = 1$ Ceiling

**Theorem 5.** *If $H_C = \sum_{i=1}^N h_i^C$ acts purely on the $N$ battery qubits (no ancillas) with $k_C^{\mathrm{eff}} = 1$, then for every noncommuting battery $H_B$ of arbitrary locality $k_B$, $\|[H_B, H_C]\| \le 2 g_B \|H_C\|$.*

*Proof.* Let $a_i = \lambda_{\max}(h_i^C) \ge b_i = \lambda_{\min}(h_i^C)$, and shift $\tilde{h}_i^C := h_i^C - \frac{a_i + b_i}{2} I$, which leaves $[H_B, H_C]$ invariant and has $\|\tilde{h}_i^C\| = \frac{a_i - b_i}{2}$. Since the $h_i^C$ act on disjoint qubits, $\|H_C\| = \max\big(|\sum_i a_i|, |\sum_i b_i|\big) \ge \frac{1}{2}\sum_i (a_i - b_i)$ (`ancilla_free_spread_bound` in Lean 4). Hence $\|[H_B, H_C]\| \le \sum_i \|[H_B, \tilde{h}_i^C]\| \le \sum_i 2 g_B \|\tilde{h}_i^C\| = g_B \sum_i (a_i - b_i) \le 2 g_B \|H_C\|$. $\square$

---

## 5. Verification Summary & Open Residual

- **Lean 4.36.0 (PO4_Battery_Locality.lean)**: Standalone Init-only package with 11 theorem declarations and no sorry/custom axioms according to the supplied verification record. It formalizes selected scalar algebraic lemmas and a finite K4 support/Pauli-parity certificate. It does not formalize operator norms, the Nesterov SDP inequality, the Riesz interpolation formula, the FKS matching-polytope theorem, or the proof bridges to the commutator results.
- **Python 3 (verify_PO4_battery_locality.py)**: Runs four finite/numerical spot-check suites (small matrix examples, selected Nesterov instances, finite Riesz checks, and scalar spectral-spread checks). These tests do not prove the general theorems or the FKS decomposition.
- **Open Residual**: Determining whether the unrestricted supremum $F(k_B)$ over arbitrary non-intersecting, non-block-disjoint hypergraphs on unbounded $N$ obeys $F(k_B) = O(\sqrt{k_B})$ or grows faster (up to $2(k_B - 1 + 1/k_B)$) remains open.

## References
- Open Quantum Problems — **PO4**: [https://openquantumproblems.com/np/PO4](https://openquantumproblems.com/np/PO4)
- S. Mathew, *Battery Locality Is Necessary in Noncommuting Quantum Charging Bounds* (5 Sep 2026): [https://arxiv.org/abs/2609.06104v1](https://arxiv.org/abs/2609.06104v1)
- T. Kuwahara, *Exponential bound on information scrambling and charging power*, New J. Phys. 18, 053034 (2016): [https://arxiv.org/abs/1509.00521](https://arxiv.org/abs/1509.00521)
- Z. Füredi, *Maximum degree and fractional matchings in uniform hypergraphs*, Combinatorica 1, 155–162 (1981).
- Yu. Nesterov, *Semidefinite relaxation and nonconvex quadratic optimization*, Optim. Methods Softw. 9, 141–160 (1998).


## Additional references and attribution corrections

- Z. Füredi, J. Kahn, and P. D. Seymour, *On the fractional matching polytope of a hypergraph*, Combinatorica 13(2), 167–180 (1993), [DOI: 10.1007/BF01303202](https://doi.org/10.1007/BF01303202). The weighted uniform-hypergraph theorem used in Theorem 4 is from this paper.
- Z. Füredi, *Maximum degree and fractional matchings in uniform hypergraphs*, Combinatorica 1, 155–162 (1981), [DOI: 10.1007/BF02579271](https://doi.org/10.1007/BF02579271). Related background, but not the weighted polytope theorem used in Theorem 4.
- M. Riesz, *Formule d'interpolation pour la dérivée d'un polynôme trigonométrique*, C. R. Acad. Sci. Paris 158 (1914), 1152–1154.
