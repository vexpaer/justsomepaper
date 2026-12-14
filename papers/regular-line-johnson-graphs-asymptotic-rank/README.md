# Exact Asymptotic Rank and GHZ Entanglement Cost of Regular Line Graphs and Johnson Graphs via Balanced Three-Color Design Decompositions

- **Status**: Unformalized (`未形式化`, Lean 4 formalization not yet attempted; no CI badge claimed)
- **OWL Rating**: Pending (`🥚 Pending`)
- **Domain**: Quantum information & algebraic combinatorics (Euclidean geometry in the asymptotic spectrum of tensors)

## Main Results

Using a sharp **Balanced Three-Color Clique Criterion** (with an explicit three-point metric $d_{12}=c(a+b-c)$, $d_{13}=b(a+c-b)$, $d_{23}=a(b+c-a)$ on $\{1,2,3\}$) within the Euclidean-geometry framework of Zhou (`arXiv:2611.38525v3`) and Tomar (`hexagon:2612.00226v4`), we prove over **every field $\mathbb{F}$** (and for $\mathbb{F}=\mathbb{C}$, for the asymptotic many-copy $\mathrm{SLOCC}$ $\mathsf{GHZ}$ entanglement cost of the corresponding $\mathsf{EPR}$-pair network state):

1. **All Even-Regular Line Graphs ($r \ge 4$)**: By Petersen's 2-factor theorem, $\Gamma_{\mathbb{F}}(\Lambda(X)) = L_3(\Lambda(X)) = U_{\mathrm{SDP}}(\Lambda(X)) = |V(X)| r^2 / 4$ for **every** $r$-regular graph $X$ with even $r \ge 4$—completely removing Tomar §8.6(c)'s even-$|E(X)|$ parity restriction and settling all $J(v, 2) = \Lambda(K_v)$ ($v \ge 4$). Whenever $r \equiv 2 \pmod{4}$ and $|E(X)|$ is odd (e.g. $K_v$ for $v \equiv 3 \pmod{4}$ or $K_{3,3,3}$), $\mathrm{MaxCut}(\Lambda(X)) \le |V(X)| r^2/4 - 1 < L_3(\Lambda(X)) = \Gamma_{\mathbb{F}}(\Lambda(X))$.
2. **Complete Classification of $L_3(J(v, 3))$ and Exact $\Gamma_{\mathbb{F}}(J(v, 3))$**: For **every** $v \in \{6\} \cup \{9, 10, 11, \dots\}$ (all six residue classes modulo $6$, extending Tomar §8.6(d) beyond $v \equiv 1, 3 \pmod{6}$), $\Gamma_{\mathbb{F}}(J(v, 3)) = L_3(J(v, 3)) = U_{\mathrm{SDP}}(J(v, 3)) = \binom{v}{2}(v-2)^2/4$, with strict $\mathrm{MaxCut} < L_3$ separation for all odd $v \ge 9$ and all $v \equiv 0 \pmod{4}$ ($v \ge 12$). Conversely, $L_3(J(v, 3)) < \binom{v}{2}(v-2)^2/4$ holds for the exact exceptional set $v \in \{4, 5, 7, 8\}$ (including an exact exhaustive proof that $K_7^{(3)}$ admits no $(1,2,2)$ partition into an $\mathrm{STS}(7)$ and two simple $2$-$(7,3,2)$ designs).
3. **Universal Asymptotic Exactness for All Johnson Graphs $J(v, k)$**: Combining a $p$-adic prime-divisor admissibility lemma ($v_p(v-k+1) > v_p(k!)$ for all $v > k!+k-1$) with Keevash's large-set theorem (`arXiv:1802.05900`, Theorem 1.2), for every fixed $k \ge 2$ there exists $v_0(k)$ such that $\Gamma_{\mathbb{F}}(J(v, k)) = L_3(J(v, k)) = U_{\mathrm{SDP}}(J(v, k)) = \binom{v}{k-1}(v-k+1)^2/4$ for **every** $v > v_0(k)$ with zero congruence restrictions. By derived-design reduction to $K_7^{(3)}$, we also prove $L_3(J(8, 4)) < 350 = U_{\mathrm{SDP}}(J(8, 4))$ and $L_3(J(9, 4)) < 756 = U_{\mathrm{SDP}}(J(9, 4))$.

> **Scope note**: All bounds and identities are strictly **asymptotic** (many-copy $\mathrm{SLOCC}$ / asymptotic tensor rank); no finite-copy tensor rank or single-copy $\mathrm{LOCC}$ claim is derived.

## Verification

Run the exact integer/`Fraction` verification script (5 suites, zero floating-point):

```bash
python3 verify_round25.py
```
