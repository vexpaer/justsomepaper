# Sharp Constant-One Local Advance for Open Quantum Problem F19 on the Vacuum–Two-Photon Family $\operatorname{span}\{|0\rangle, |2\rangle\}$ (v3.1 — Self-Contained Manuscript)


**Status:**
- **Analytical Regimes I ($0 \le s \le 1/8$) & III ($s \ge 12$):** Proved rigorously and frozen at manuscript level.
- **Intermediate Regime II ($1/8 \le s \le 12$):** Computer-assisted monotone-box certificate architecture completed (`generate_n2_certificate_v2.py` + `verify_n2_certificate_v3.py`). An external independent run (ChatGPT) verified all 53 boxes covering $[1/8, 12]$ with minimum exact margin $> 1/500$; **our own independent local/CI execution and archival of `n2_certificate.json`, run log, and SHA-256 checksums remain pending.**
- **Lean 4 Formalization:** Pending (not yet compiled; no `Lean verified` claim is made).
- **Scope Boundary:** Covers only displaced vacuum–two-photon states $\hat D(\alpha)(c_0|0\rangle + c_2|2\rangle)$ and density operators supported on $\hat D(\alpha)\operatorname{span}\{|0\rangle, |2\rangle\}$. Does **not** cover general degree-2 Fock polynomials (with nonzero $|1\rangle$ component), general coherent superpositions, or general F19 ([arXiv:2611.30969](https://arxiv.org/abs/2611.30969), [openquantumproblems.com/p/F19](https://openquantumproblems.com/p/F19)), and makes no priority claim. Frozen phase-invariant baselines (`vexpaer/f19-wigner-phase-area`, `justsomepaper/papers/f19`), v4.1 Final Candidate, and frozen $n=1$ results remain completely separate and untouched.


---


## 1. Exact Normalization and Target Inequality


For $\hat\phi_s := (s|0\rangle + |2\rangle)/\sqrt{1+s^2}$ ($s \ge 0$, after absorbing the relative phase $\arg(\bar c_2 c_0)$ by an area-preserving rotation), let $t := |z|^2 = \frac{1}{2}(x^2 + p^2)$ ($\mathrm{d}x\,\mathrm{d}p = \mathrm{d}t\,\mathrm{d}\theta$). Define the exact unnormalized functionals:
$$A_2(s) \;:=\; \frac{1}{\pi}\int_0^\infty e^{-2t}\int_0^{2\pi}\bigl|P_s(t,\theta)\bigr|\,\mathrm{d}\theta\,\mathrm{d}t, \qquad P_s(t,\theta) := s^2 + 1 - 8t + 8t^2 + 4\sqrt{2}\,s t\cos(2\theta),$$
$$H_2(s) \;:=\; \frac{1}{4\pi}\int_0^\infty e^{-t/2}\int_0^{2\pi}\left|s + \frac{t}{\sqrt{2}}e^{2i\theta}\right|\mathrm{d}\theta\,\mathrm{d}t.$$
Then $\|W_{\hat\phi_s}\|_{L^1(\mathbb{R}^2)} = \frac{A_2(s)}{1+s^2}$ and $B(\hat\phi_s) = \frac{H_2(s)^2}{1+s^2}$, so the sharp constant-1 F19 inequality $\|W_{\hat\phi_s}\|_1 < B(\hat\phi_s)$ is **exact and equivalent** to $A_2(s) < H_2(s)^2$ ($\forall s \ge 0$).


---


## 2. Regime III ($s \ge 12$) and Global Asymptotic Limit (Frozen Analytical Lemmas)


### Lemma 2.1 (Binomial-Series Angular Average Identity — Frozen)
For $F(u) := \frac{1}{2\pi}\int_0^{2\pi}|1 + u e^{i\phi}|\,\mathrm{d}\phi$:
1. For all $u \in [0, 1]$, $F(u) = \sum_{k=0}^\infty \binom{1/2}{k}^2 u^{2k}$ (Parseval on $[0, 1)$; dominated convergence with dominating function $2$ on the left and monotone convergence on the right extend the identity to $u = 1$, where $F(1) = \frac{4}{\pi}$). In particular, $0 \le F(u) - 1 - \frac{u^2}{4} \le (\frac{4}{\pi} - \frac{5}{4})u^4 < \frac{1}{4}u^4$ on $[0, 1]$.
2. For all $u > 1$, $F(u) = u\,F(1/u) \ge u > 1$.


### Lemma 2.2 (Explicit Tail Lower Bound for $s \ge 12$ — Frozen, Full Proof)
Let $s \ge 6$, $v := s/\sqrt{2} > 0$, and $T(v) := e^{-v}(1 + v + \frac{v^2}{2})$. Then:
$$H_2(s)^2 - A_2(s) \;\ge\; G(v) \;:=\; 1 - 2T(v) - (4v + 8)e^{-v/2}.$$
In particular, $H_2(s)^2 - A_2(s) \ge \frac{607}{2809} > \frac{1}{5} > 0$ for all $s \ge 12$, and $H_2(s)^2 - A_2(s) > 0.9357 > \frac{9}{10} > 0$ for all $s \ge 20$.


*Proof.*
1. **Husimi lower bound:** Substituting $w = t/2$ ($\mathrm{d}t = 2\,\mathrm{d}w$) gives $H_2(s) = s\int_0^\infty e^{-w} F(w/v)\,\mathrm{d}w$. Using Lemma 2.1 ($F(u) \ge 1 + u^2/4$ on $[0, 1]$ and $F(u) \ge 1$ on $(1, \infty)$) together with $\int_0^v w^2 e^{-w}\,\mathrm{d}w = 2(1 - T(v))$ and $\frac{s}{2v^2} = \frac{1}{s}$ yields
   $$H_2(s) \;\ge\; s + \frac{1 - T(v)}{s}.$$
   Squaring and explicitly retaining then dropping the nonnegative term $\frac{(1 - T(v))^2}{s^2} \ge 0$ gives
   $$H_2(s)^2 \;\ge\; s^2 + 2(1 - T(v)) + \frac{(1 - T(v))^2}{s^2} \;\ge\; s^2 + 2 - 2T(v).$$
2. **Wigner upper bound:** Set $a := \frac{s}{4\sqrt{2}} = \frac{v}{4}$. Since $\cos(2\theta) \ge -1$, $P_s(t,\theta) \ge (s - 2\sqrt{2}\,t)^2 + 1 - 8t$. On $0 \le t \le a$, $2\sqrt{2}\,t \le s/2$ and $8t \le \sqrt{2}\,s$, so for all $s \ge 6$: $P_s(t,\theta) \ge \frac{s^2}{4} + 1 - \sqrt{2}\,s > 1 > 0$. Thus $(P_s)_- := \max(0, -P_s)$ vanishes on $[0, a]$ and satisfies $(P_s)_- \le 8t$ for $t > a$. Writing $|P_s| = P_s + 2(P_s)_-$ and using $\frac{1}{\pi}\int_0^\infty e^{-2t}\int_0^{2\pi} P_s\,\mathrm{d}\theta\,\mathrm{d}t = s^2 + 1$:
   $$A_2(s) \;\le\; s^2 + 1 + 32\int_a^\infty t e^{-2t}\,\mathrm{d}t \;=\; s^2 + 1 + 8(2a + 1)e^{-2a} \;=\; s^2 + 1 + (4v + 8)e^{-v/2}.$$
3. **Monotonicity and rational verification:** $G'(v) = v^2 e^{-v} + 2v e^{-v/2} > 0$ for all $v > 0$, so $G$ is strictly increasing. For $s \ge 12$, $v \ge \sqrt{72} > 8$ and $e^4 > (27/10)^4 > 53$ yield $G(v) > G(8) > 1 - \frac{82}{2809} - \frac{40}{53} = \frac{607}{2809} > \frac{1}{5}$. For $s \ge 20$, $v \ge \sqrt{200} > 14$ and $e^7 > (27/10)^7 > 1000$ yield $G(v) > G(14) > 0.9357 > \frac{9}{10}$. $\square$


### Lemma 2.3 (Global Uniform Remainder Bound and Exact Unnormalized Limit via Squeeze)
For all $u \ge 0$, $\bigl|F(u) - 1 - \frac{u^2}{4}\bigr| \le u^4$. Consequently, for every $s > 0$:
$$\left|H_2(s) - s - \frac{1}{s}\right| \;\le\; \frac{96}{s^3},$$
whence $H_2(s)^2 = s^2 + 2 + O(s^{-2})$ and $\lim_{s\to\infty}\bigl(H_2(s)^2 - A_2(s)\bigr) = 1$ (while the normalized gap satisfies $B(\hat\phi_s) - \|W_{\hat\phi_s}\|_1 = \frac{H_2(s)^2 - A_2(s)}{1+s^2} \sim \frac{1}{s^2} \to 0$).


*Proof.* On $[0, 1]$, Lemma 2.1 gives $0 \le F(u) - 1 - \frac{u^2}{4} \le (\frac{4}{\pi}-\frac{5}{4})u^4 < u^4$. On $[1, \infty)$, the integral triangle inequality gives $1 \le F(u) \le 1 + u$, whence $F(u) - 1 - \frac{u^2}{4} \le u - \frac{u^2}{4} = 1 - (1 - \frac{u}{2})^2 \le 1 \le u^4$ and $1 + \frac{u^2}{4} - F(u) \le \frac{u^2}{4} \le u^4$. Integrating against $s e^{-w}\,\mathrm{d}w$ with $u = w/v$ ($v = s/\sqrt{2}$) and $\int_0^\infty w^4 e^{-w}\,\mathrm{d}w = 24$ yields $|H_2(s) - s - \frac{1}{s}| \le \frac{24 s}{v^4} = \frac{96}{s^3}$, so $H_2(s)^2 = s^2 + 2 + O(s^{-2})$. For the limit, squeeze $H_2(s)^2 - A_2(s)$:
- **Upper bound:** Since $|P_s| \ge P_s$ pointwise, $A_2(s) \ge \frac{1}{\pi}\int_0^\infty e^{-2t}\int_0^{2\pi} P_s\,\mathrm{d}\theta\,\mathrm{d}t = s^2 + 1$, giving $H_2(s)^2 - A_2(s) \le H_2(s)^2 - (s^2 + 1) = 1 + O(s^{-2})$.
- **Lower bound:** By Lemma 2.2, $H_2(s)^2 - A_2(s) \ge G(v) \to 1$ as $s \to \infty$.
By the squeeze theorem, $\lim_{s\to\infty}(H_2(s)^2 - A_2(s)) = 1$. $\square$


---


## 3. Regime I ($0 \le s \le \frac{1}{8}$) (Frozen Analytical Lemmas)


### Lemma 3.1 (Triangle-Inequality Lower Bound on $H_2(s)$ — Frozen)
By the integral triangle inequality, $M(s, x) := \frac{1}{2\pi}\int_0^{2\pi}|s + x e^{i\phi}|\,\mathrm{d}\phi \ge \max(s, x)$ for all $s, x \ge 0$. Integrating against $e^{-w}\,\mathrm{d}w$ gives both $H_2(s) \ge H_2(0) = \sqrt{2}$ (hence $H_2(s)^2 \ge 2$) and $H_2(s) \ge s$ for all $s \ge 0$ (naturally covering $s = 0$).


### Lemma 3.2 (Exact Rational Certificate for $A_2(0)$ and Regime I Closure)
With $a := 1 - \frac{1}{\sqrt{2}}$ and $b := 1 + \frac{1}{\sqrt{2}}$, exact integration gives $A_2(0) = 1 + 2\bigl[(2b^2 + 1)e^{-b} - (2a^2 + 1)e^{-a}\bigr]$. From $a \in (\frac{29289}{100000}, \frac{29290}{100000})$, $b \in (\frac{170710}{100000}, \frac{170711}{100000})$, and $T_{15}(x) \le e^{-x} \le T_{14}(x)$ on $(0, 2]$, exact rational arithmetic gives $1.72894 < A_2(0) < 1.72904 < \frac{173}{100}$. Combined with $A_2(s) \le A_2(0) + s^2 + \frac{4\sqrt{2}}{\pi}s$ and $\frac{4\sqrt{2}}{\pi} < \frac{181}{100}$, for all $0 \le s \le \frac{1}{8}$:
$$H_2(s)^2 - A_2(s) \;\ge\; \left(2 - \frac{173}{100}\right) - \frac{1}{64} - \frac{181}{800} \;=\; \frac{9}{320} \;>\; 0$$
(and with $A_2(0) < 1.72904$, the gap exceeds $\frac{5817}{200000} = 0.029085 > 0$). $\square$


---


## 4. Combined Computer-Assisted Theorem on $\hat D(\alpha)\operatorname{span}\{|0\rangle, |2\rangle\}$


### Theorem 4.1 (Uniform Unnormalized Gap on $\operatorname{span}\{|0\rangle, |2\rangle\}$; Computer-Assisted on $[\frac{1}{8}, 12]$)
Combining Regime I ($0 \le s \le \frac{1}{8}$: gap $\ge \frac{9}{320}$, Lemma 3.2), Regime II ($\frac{1}{8} \le s \le 12$: gap $> \frac{1}{500}$ via the 53-box exact-rational monotone-box certificate verified by `verify_n2_certificate_v3.py`, pending our own local/CI reproduction archive), and Regime III ($s \ge 12$: gap $\ge \frac{607}{2809} > \frac{1}{5}$, Lemma 2.2) yields
$$H_2(s)^2 - A_2(s) \;>\; \frac{1}{500} \qquad (\forall s \ge 0).$$
Consequently, every displaced state $\psi = \hat D(\alpha)(c_0|0\rangle + c_2|2\rangle)$ ($|c_0|^2 + |c_2|^2 = 1$, $\alpha \in \mathbb{C}$) satisfies $\|W_\psi\|_1 \le B(\psi)$, with strict inequality whenever $c_2 \ne 0$ and equality if and only if $c_2 = 0$ (pure coherent state $\hat D(\alpha)|0\rangle$). Applying the proof of Gagatsos's Proposition 1 ([arXiv:2611.30969](https://arxiv.org/abs/2611.30969)) to the spectral decomposition of any density operator supported inside the fixed-displacement two-dimensional subspace $\hat D(\alpha)\operatorname{span}\{|0\rangle, |2\rangle\}$ extends the same sharp inequality and equality characterization to all mixed states in that subspace.


### Reproducibility Commands (Python 3 Standard Library Only)
```bash
python3 generate_n2_certificate_v2.py
python3 verify_n2_certificate_v3.py n2_certificate.json
python3 -O verify_n2_certificate_v3.py n2_certificate.json
sha256sum generate_n2_certificate_v2.py verify_n2_certificate_v3.py n2_certificate.json
```
*(In a future live environment, we will run the commands above ourselves and archive `n2_certificate.json`, verbatim run logs, Python version, and SHA-256 checksums in this folder before beginning Lean 4 formalization in `F19/DegreeOne/*` $\to$ `OperatorDegreeOne.lean` $\to$ `F19/DegreeTwo/*`.)*