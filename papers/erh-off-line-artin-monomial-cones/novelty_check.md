# Novelty and Prior-Art Check

**Paper:** *Off-Line Artin Holomorphy, CM-Core Meromorphic Rigidity, and a Characteristic Trichotomy for Dedekind Zero Multiplicities in $\mathrm{PSL}_2(\mathbb{F}_q)$*  
**Author:** Ximing Wang  
**Date of audit:** November 30, 2026  
**Overall priority assessment:** **Provisional novelty** — no prior proof of our main results (Theorems 1.1(b), 1.2(b)–(d), 1.3(a)/(c)/(d), 1.4, and 1.5) was found in the literature searches documented below. As standard in this repository, provisional novelty records the result of available searches and is not a certification of global priority.

---

## 1. Searches Performed and Primary Literature Inspected

### Late-November 2026 ERH Frontier
1. **Levent Alpöge and Claude** (Nov 20, 2026), *The Riemann Hypothesis and the Generalized Riemann Hypothesis for Dirichlet $L$-functions*, `https://alpo.ge/remark.pdf`, `https://github.com/leanprover-community/riemann-hypothesis`, `https://rh-lean-roadmap.github.io/rh-lean-roadmap/`.
   - **Credited baseline:** Unconditional RH and GRH for all Dirichlet $L$-functions over $\mathbb{Q}$.
2. **Axiom Math** (Nov 29, 2026), *The Extended Riemann Hypothesis for Dedekind zeta functions of totally real fields*, Hexagon `2611.01389v1`, `https://github.com/AxiomMath/erh-totally-real`.
   - **Credited baseline:** Unconditional ERH for Dedekind zeta functions of all totally real and CM number fields, and sign-consistent finite-order Hecke characters over totally real fields (depending on Yuan–Zhang's averaged Colmez conjecture and the Dasgupta–Kakde / Dasgupta–Kakde–Silliman–Wang Brumer–Stark theorems).
   - **Checked scope:** Does not address meromorphic rigidity for non-CM fields/quotients/Hecke characters, non-solvable off-line Artin holomorphy cones, or Heilbronn off-line multiplicity thresholds.
3. **Baiying Liu** (Nov 2026), *On the Generalized Riemann Hypothesis for Totally Real and CM Fields*, Hexagon `2611.01371` (v3).
   - **Credited related work:** Establishes GRH for totally real and CM Artin $L$-functions via automorphic/covolume methods. Our Theorem 1.1(a) records an independent five-line cyclic-Heilbronn deduction directly from Axiom Math's Lean-verified Dedekind zeta theorem (explicitly attributed as a direct deduction from Axiom Math and noted alongside Liu's independent work).
4. **Dean Cureton and Jesse Thorner** (`2610.00200v2`), **Boyang Hu** (`2610.00216v2`), **Baiying Liu** (`2611.00421v2`, `2611.00741v1`), **Manvir Jaswal** (`2611.01307v1`).
   - **Checked scope:** Quasi-RH zero-free regions for general number fields ($\operatorname{Re} s > 31/32 \to 7/8 \to \theta_G \approx 0.87333$) and an earlier totally real cubic field case now subsumed by Axiom Math. None overlaps our results.

### Heilbronn Characters, Almost Monomial Groups, and $\mathrm{PSL}_2(\mathbb{F}_q)$
5. **Hans Heilbronn** (1973), *On real zeros of Dedekind $\zeta$-functions*, Canad. J. Math. 25, 870–873; **Harold M. Stark** (1974), *Some effective cases of the Brauer–Siegel theorem*, Invent. Math. 23, 135–152 (Theorem 3: simple zeros of $\zeta_L$ cannot come from non-abelian irreducibles).
   - **Credited prior work:** Origin of the Heilbronn virtual character and simple-zero non-existence (which our Theorem 1.3(a) recovers and frames inside the cone hierarchy).
6. **Richard Foote and V. Kumar Murty** (1989), *Zeros and poles of Artin $L$-series*, Math. Proc. Cambridge Philos. Soc. 105, 5–11.
   - **Credited prior work:** The $L^2$-inequality $\sum_\chi n(\chi)^2 \le \theta(1)^2$.
   - **Provisional novelty of our refinement (Theorem 1.3(a)):** We sharpen this strictly to $\|\Theta\|_G^2 \le \Theta(1)^2 - 1$ on $\mathcal{C}_{\mathrm{mon}}^+(G,N) \setminus \{0\}$ via Brauer's Characterization of Characters on nilpotent elementary subgroups, AND prove this sharpening fails in $\mathcal{C}_{\mathrm{cyc}}^+(G,G)$ via the explicit counterexample $G = A_5 \times A_5 \times \mathrm{SL}_2(\mathbb{F}_8)$. No prior proof of either the strict monomial sharpening or the cyclic $L^2$-extremizer was found.
7. **Richard Foote and David Wales** (1990), *Zeros of order 2 of Dedekind zeta functions and Artin's conjecture*, J. Algebra 131, 226–257; **Sandra L. Rhoades** (1993), *A Character-Theoretic Approach to Artin's Conjecture*, Ph.D. thesis, Univ. of Vermont.
   - **Credited prior work:** Classification of minimal Heilbronn characters of degree $2$ (Foote–Wales) and degree $3$ (Rhoades; no simple group $\mathrm{PSL}_2(\mathbb{F}_p)$ has one of degree $\le 3$).
8. **Hy Ginsberg** (2011), *Unfaithful minimal Heilbronn characters of finite groups*, J. Algebra 331, 466–481; **Hy Ginsberg** (2013), *Unfaithful minimal Heilbronn characters of $L_2(q)$*, Proc. Edinb. Math. Soc. 56, 57–69 (full PDF inspected); **Richard Foote, Hy Ginsberg, and V. Kumar Murty** (2015), *Heilbronn characters*, Bull. Amer. Math. Soc. 52, 465–496 (full PDF inspected).
   - **Careful comparison with Ginsberg (2013) & FGM (2015):**
     - Ginsberg (2013) studies unfaithful minimal Heilbronn characters of $L_2(q) = \mathrm{PSL}_2(\mathbb{F}_q)$ that contain a **single** irreducible constituent with negative coefficient (constructed from a single non-principal irreducible minus positive constituents, or equivalently fixing $\Theta|_U$ via single-negative-constituent templates), obtaining families for odd prime $p$ whose degree grows linearly ($\ge (p-1)/2$) and whose $L^2$-norm grows as $\Theta(p)$. Ginsberg also proves non-existence results for certain unfaithful minimal Heilbronn characters when $q = p^f$ ($f \ge 2$) under unipotent-kernel hypotheses (which aligns with our prime vs. proper-power jump in $\mathcal{C}_{\mathrm{prop}}^+$!).
     - **What is new in our Theorems 1.4 & 1.5 (no prior proof found):**
       1. The **four-invariant cone hierarchy** $(m_{\mathrm{cyc}}, m_{\mathrm{mon}}, m_{\mathrm{prop}}, d_{\mathrm{nc}})$ and its **complete, CFSG-free classification for all prime powers $q = p^f \ge 4$**, revealing the exact **characteristic trichotomy** ($p=2$, $p=3$, $p \ge 5$) and the **strict prime vs. proper-prime-power split** between $m_{\mathrm{mon}}$ and $m_{\mathrm{prop}}$ for $p \ge 5$.
       2. **Sub-threshold mod-$4$ rigidity** (Theorem 1.4(c)): every nonzero $\Theta \in \mathcal{C}_{\mathrm{mon}}^+(\mathrm{PSL}_2(\mathbb{F}_q))$ ($q \ge 5$ odd) of degree $< (q-1)/2$ satisfies $\langle \Theta,\mathrm{St}\rangle = 0$, $\Theta(u_\pm) = \Theta(1)$, $\Theta(\mathrm{inv}) = 0$, and $4 \mid \Theta(1)$, proved in 10 elementary lines without CFSG or any $L^2$-bound.
       3. **Universal constant-degree-$4$, norm-$\le 5$ unfaithful minimal Heilbronn characters $\Theta_p$** for every prime $p \ge 11$ (Theorem 1.5(b)): because $\Theta_p$ has two (or three) negative cuspidal constituents, it lies strictly outside Ginsberg's single-negative-constituent ansatz, dropping both the minimal degree from $\ge (p-1)/2$ to the **constant $4$** and the norm from $\Theta(p)$ to **$\le 5$**, and establishing degree $4$ as the exact sharp threshold immediately past Rhoades (1993).
       4. The **exact subfield trace-cancellation identity** $\langle \Theta_q|_H, \mathbf{1}_H \rangle_H = (c_s + c_{ns})/2$ on $\mathrm{PSL}_2(\mathbb{F}_{q_0})$ and $\mathrm{PGL}_2(\mathbb{F}_{q_0})$, proving $m_{\mathrm{mon}}(\mathrm{PSL}_2(\mathbb{F}_{p^f})) = 4$ even for proper powers $f \ge 2$ where $m_{\mathrm{prop}}$ jumps to $(q \pm 1)/2$.
9. **Andrew R. Booker** (2006), *Artin's conjecture, Turing's method, and the Riemann hypothesis*, Experiment. Math. 15, 385–416 (Section 2 inspected); **Mircea Cimpoeaș and Florin Nicolae** (2020), *Artin $L$-functions to almost monomial Galois groups*, Forum Math. 32, 937–940; **M. Ram Murty and A. Raghuram** (2000); **Joshua M. Lansky and Kevin M. Wilson** (2005).
   - **Credited prior work:** Almost monomial groups (Booker; Cimpoeaș–Nicolae) and the monomial monoid generators of $A_5$ (Booker, Proposition 2.3).
   - **Key distinction:** Booker's almost monomiality verifies holomorphy at an individual point $s_0$ under a simplicity/distinctness-of-zeros hypothesis (used numerically up to bounded height), and Cimpoeaș–Nicolae's criterion assumes absence of zeros of abelian factors at a given point $s_0$. By combining Farkas duality on the relative monomial cone $\mathcal{C}_{\mathrm{mon}}^+(G,N)$ with Alpöge–Claude's November 2026 Dirichlet GRH, Theorem 1.2 achieves **global, unconditional** off-line Artin holomorphy on all of $\mathbb{C} \setminus \{\operatorname{Re} s = 1/2\}$ for all $S_5$-extensions (including totally real $S_5$-extensions, where modularity remains open), $S_5 \times A$, $8/11$ irreducibles of $S_6$ (with exact negative-boundary certificates for the other $3$), $2$-transitive standard representations, and the entire cuspidal product identity for $\mathrm{SL}_2(\mathbb{F}_{2^f})$.

---

## 2. Summary of Attribution vs. Provisional Novelty

| Result | Status | Attribution / Distinction |
| --- | --- | --- |
| Theorem 1.1(a) — CM-core $Q_K$ holomorphy & 5-line CM Artin ERH deduction | Direct structural consequence of Axiom Math (2026) | Axiom Math (`2611.01389v1`) and Baiying Liu (`2611.01371`) explicitly credited; our contribution is the canonical $D_c = [G,c]$ decomposition, archimedean trivial-zero verification, and 5-line Lean-baseline deduction |
| Theorem 1.1(b) — Meromorphic Rigidity of $\mathcal{M}_{\mathrm{CM}}$ (for $\zeta_K$, $\zeta_K/\zeta_{K_0}$, and $L_F(s,\psi)$) | **Provisional novelty** | No prior proof found |
| Theorem 1.2(a)–(d) — Relative monomial cone Farkas duality, unconditional global off-line Artin holomorphy for $S_5$, $S_5\times A$, $8/11$ of $S_6$ (with exact $3$-irrep obstruction), and $\mathrm{SL}_2(\mathbb{F}_{2^f})$ entire cuspidal product | **Provisional novelty** | Booker (2006) & Cimpoeaș–Nicolae (2020) credited; global unconditional off-line consequences depend on Alpöge–Claude (2026) / Axiom Math (2026) |
| Theorem 1.3(a),(c),(d) — Strict monomial $L^2$-bound $\|\Theta\|_G^2 \le \Theta(1)^2 - 1$, explicit $\mathcal{C}_{\mathrm{cyc}}^+$ extremizer on $A_5\times A_5\times\mathrm{SL}_2(\mathbb{F}_8)$, perfect normal subgroup restriction, $m_{\mathrm{mon}}(S_6,A_6)=5$ | **Provisional novelty** | Foote–Murty (1989) and Stark (1974) credited |
| Theorem 1.4 — Complete 4-regime classification & characteristic trichotomy of $(m_{\mathrm{cyc}}, m_{\mathrm{mon}}, m_{\mathrm{prop}}, d_{\mathrm{nc}})$ for $\mathrm{PSL}_2(\mathbb{F}_q)$, including sub-threshold mod-$4$ rigidity | **Provisional novelty** | No prior proof found |
| Theorem 1.5 — Universal closed-form degree-$4$, norm-$\le 5$ unfaithful minimal Heilbronn characters $\Theta_p$ ($p \ge 11$ prime), exact subfield trace-cancellation identity, and unconditional off-line zero-multiplicity / cuspidal-pole corollaries | **Provisional novelty** | Foote–Wales (1990), Rhoades (1993), Ginsberg (2011, 2013), and Foote–Ginsberg–Murty (2015) explicitly credited |

---

## 3. Disclosure of AI Assistance

Literature discovery, priority comparisons, counterexample searches, theorem formulation, proof construction, and independent computational verification were carried out in an AI-assisted research workflow. All cited facts and theorem numbers were cross-checked directly against downloaded source texts and reference documentation.
