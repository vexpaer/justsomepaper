# Priority and Prior-Work Audit

**Paper:** All-Dimensional $(5,3)$ and $(6,3)$ Refined Bessis–Moussa–Villani Lower Bounds, Strict Equality Characterization, and Concentric Shell Reductions  
**Directory:** `papers/refined-bmv-53-63-all-dimensions/`  
**Audit date:** 2026-12-12  
**Mathematical novelty:** 🟡 Provisional first proof of $(E_{5,3})$, $(E_{3,5})$, $(L_{5,3})$, $(L_{3,5})$, $(E_{6,3})$, $(E_{3,6})$, $(L_{6,3})$, and $(L_{3,6})$ in all dimensions $d \ge 1$ (including full equality characterization for arbitrary singular $A, B \ge 0$), together with the general isosceles trace inequality and concentric shell reductions for $m = 3$.  
**Lean 4 formalization:** 未形式化 (Not formalized in Lean 4; no Lean priority claim; no CI badge).

## Multi-Channel Literature & Prior-Work Search

Targeted searches were conducted across arXiv, Zenodo, GitHub, TruReTuring, Open Quantum Problems, and this repository (`vexpaer/justsomepaper`):

- **Open problem source:** D. Hägele (communicated by R. F. Werner), *Refinement of the Bessis–Moussa–Villani conjecture*, Open Quantum Problems Problem 40 (M14), `https://openquantumproblems.com/p/M14`.
- **Upper-bound disproof:** M. Cha and H. Lee (2026), *One-parameter counterexamples to the refined Bessis–Moussa–Villani conjecture*, `arXiv:2603.19927v6` (disproved the upper bound; lower bound remained open).
- **Dimension $d = 3$ for $(3,3)$ and $(4,3)$:** D. Hägele (29 Oct 2026), *On the lower bound of the refined Bessis–Moussa–Villani conjecture: proof of the cases $S_{6,3}$ and $S_{7,3}$ for $3\times 3$ matrices*, `arXiv:2611.00129`. Explicitly states in §7(ii)–(iii) that $(3,3)$ and $(4,3)$ were open for $d \ge 4$ and that even for $d = 3$, the first open cases not covered were $(4,4)$ and $(5,3), (3,5)$.
- **All dimensions for $(3,3)$:** H. Ma and W. Zhang (26 Nov 2026), *Hägele's $(3,3)$ refined BMV lower bound in all dimensions*, `https://zenodo.org/records/24578015`. Proved $(E_{3,3})$ and $(L_{3,3})$ for all $d \ge 1$ with equality iff commutation via a rank-one plus single Cauchy-kernel decomposition; explicitly noted $(4,3), (3,4), (4,4), (5,3)$ were not covered.
- **All dimensions for $(4,3)$:** TruReTuring (2026), *Hägele's $(4,3)$ refined BMV lower bound in all dimensions*, `https://www.trureturing.org/research/hagele-2026-refined-bmv-43-all-dimensions/` (and `papers/m14-43-equality/` in this repository for $(4,3)$ equality).
- **Unresolved scope confirmed:** No public proof of $(E_{5,3})$, $(L_{5,3})$, $(E_{6,3})$, or $(L_{6,3})$ (or their symmetric $(3,5), (3,6)$ counterparts) was found in any dimension $d \ge 3$. Remaining open cases of OQP #40 / M14 include $(4,4)$, $(n,3)$ for $n \ge 7$ (all $d$), and general $(n,m)$ with $\min(n,m) \ge 4$.

## O.W.L. v1.3 Provisional Rating Justification

- **Provisional Grade:** **O** (Outstanding) · **Preliminary Total:** `93` · **O-gate:** `met`
  - `difficulty`: 23 — Resolves four open cases $(5,3), (3,5), (6,3), (3,6)$ in all dimensions $d \ge 1$ where single-pole Cauchy certificates fail for $(5,3)$, requiring a new 4-block multi-pole Cauchy-kernel decomposition $(1, \frac{1}{u+w}, \frac{1}{u^2+w^2}, \frac{1}{(u+w)(u^2+w^2)})$ with exact integer strictly-PD Gram certificates.
  - `originality`: 24 — Introduces multi-pole cyclic-PSD Cauchy certificates, a Fatou/Laplace + Schur-complement equality proof handling arbitrary singular $A, B \ge 0$, the all-$m$ isosceles trace inequality, and exact discrete/continuous concentric shell reductions for $m=3$.
  - `importance`: 19 — Directly advances Open Quantum Problems #40 (M14), settling the first open $m = 3$ cases beyond $(4,3)$ listed in Hägele (2026) §7 and Ma–Zhang (2026).
  - `reach`: 14 — Matrix trace inequalities, quantum statistical mechanics (BMV / Golden–Thompson / Araki–Lieb–Thirring), and operator means (Kubo–Ando).
  - `history_attention`: 8 — Active 2026 Open Quantum Problem with multiple recent papers (Cha–Lee, Hägele, Ma–Zhang, TruReTuring).
  - `method_innovation`: 5 — Multi-pole Cauchy-kernel cyclic-PSD decomposition and concentric shell reduction.
