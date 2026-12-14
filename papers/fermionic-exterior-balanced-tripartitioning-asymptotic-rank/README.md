# Asymptotic Rank, Kronecker Scaling Exponents, and Exponential Asymptotic SLOCC Irreversibility of Fermionic Exterior-Multiplication and Balanced Tripartitioning Tensors

**Status**: Preprint (`main`) · **Formalization**: 未形式化 (Unformalized; no Lean 4 proof or CI badge) · **O.W.L.**: 🦌 A — 66/100 (provisional; incremental exterior-tensor scope only)

## Main Results

Using only OpenAI Preprint 379's Euclidean-geometry spectral point $\phi_* \in \Delta(\mathcal{T}_3(\mathbb{F}))$ satisfying $\omega_{\phi_*} \ge 9/4$ (over every field $\mathbb{F}$, without needing $\phi_*(|A_3\rangle)$) together with coordinate-block tight-block decompositions, we prove unconditional super-flattening asymptotic rank lower bounds for both the **fermionic ($\mathrm{SL}_n$-invariant) exterior-multiplication tensors** $\Lambda_{a,b,c} : \bigwedge^a \mathbb{F}^n \otimes \bigwedge^b \mathbb{F}^n \otimes \bigwedge^c \mathbb{F}^n \to \mathbb{F}$ and the **bosonic ($S_n$-invariant) balanced tripartitioning tensors** $P_{a,b,c}$ of Björklund–Kaski–Koana–Nederlof (ICALP 2026, `arXiv:2504.05772`):

1. **Exact finite-$n$ closed-form separation**:
   - For all $a,b,c \ge 1$ ($n=a+b+c$, $p=\lfloor n/2\rfloor$):
     $$\bar{\phi}_*(P_{a,b,c}),\; \bar{\phi}_*(\Lambda_{a,b,c}) \ge \left(\binom{n}{a}\binom{n}{b}\binom{n}{c}\right)^{1/3} \cdot 2^{\frac{p(ab+bc+ca)}{6n(n-1)}}.$$
   - For every balanced $m \ge 1$:
     $$\widetilde{R}_{\mathbb{F}}(P_m),\; \widetilde{R}_{\mathbb{F}}(\Lambda_m) \ge \binom{3m}{m} \cdot 3^{\frac{m^2(m-1)}{2(3m-1)(3m-2)}} \cdot 2^{\frac{m^3}{6(3m-1)(3m-2)}} > \binom{3m}{m} = \widetilde{Q}_{\mathbb{F}}(P_m) = \widetilde{Q}_{\mathbb{F}}(\Lambda_m).$$
   - In particular, at $m=1$ both $P_1 = \mathrm{perm}_3$ and $\Lambda_1 = \det_3 = |A_3\rangle$ satisfy $\phi_* \ge 3\cdot 2^{1/12} > 3$ (via a 2-line proof), and at $m=2$ (the $15\times 15\times 15$ $\mathrm{SL}_6$ cubic Pfaffian $\Lambda_2$ and $P_2$), $\widetilde{R}_{\mathbb{F}} \ge 17.555408\ldots > 15$.
2. **Sharp Kronecker-scaling exponent lower bound** (certified $s=8$ dyadic rational witness, 60-digit `mpmath`):
   $$\liminf_{m\to\infty} \widetilde{R}_{\mathbb{F}}(P_m)^{1/m},\; \liminf_{m\to\infty} \widetilde{R}_{\mathbb{F}}(\Lambda_m)^{1/m} \ge 7.3773998593\ldots > \frac{27}{4} = 6.75,$$
   $$\sigma_{\mathbb{F}}(P_{\mathbb{N}}),\; \sigma_{\mathbb{F}}(\Lambda_{\mathbb{N}}) \ge 1.0465445251\ldots, \qquad H(1/3)\,\sigma_{\mathbb{F}}(P_{\mathbb{N}}) \ge 0.9610374775\ldots,$$
   closing **52.31%** of the gap between Strassen's ARC ($H(1/3) \approx 0.918296$) and the Ryser permanent / $W_3^{\otimes 3m}$ ceiling ($1.000000$).
3. **Exponentially growing asymptotic SLOCC irreversibility**: Over $\mathbb{C}$, both $|\Lambda_m\rangle$ and $|P_m\rangle$ have maximally mixed single-party marginals $\rho_A = \rho_B = \rho_C = \binom{3m}{m}^{-1} I_{\binom{3m}{m}}$ and all CVZ quantum functionals equal to $\binom{3m}{m}$, yet exhibit a strictly positive asymptotic SLOCC irreversibility rate of at least $0.0427416$ bits per site as $m \to \infty$.

## Verification

- **Manuscript**: `paper.tex` compiles cleanly with `pdflatex` (8 pages, 0 errors).
- **Independent Python Verification**: `python3 verify_round19.py` directly enumerates finite-$m$ block marginals, verifies all exact closed forms and rational dyadic witnesses ($s=2,4,8$) to 60 decimal digits in `mpmath`, and confirms $\|\rho_A - \frac{1}{15}I_{15}\|_\infty = 0.00\times 10^0$ for both $|\Lambda_2\rangle$ and $|P_2\rangle$.
- **Lean 4**: 未形式化 (not formalized in Lean 4).
