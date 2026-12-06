
**Author:** Ximing Wang.
Even Cycle Decomposition Index of All Odd-Order 4-Regular Circulants (Diko & Mazák, Conjecture 5, r = 1)
This package contains a complete elementary proof, a pure Lean 4 (v4.36.0, zero Mathlib) formalization, an independent Python 3 verification script, and a synchronized manuscript resolving the $r = 1$ (4-regular) case of Conjecture 5 and strengthening Corollary 24 from:


* Alex Diko and Ján Mazák, Even cycle decompositions of small regular graphs, arXiv:2611.41240v1 (30 Nov 2026), https://arxiv.org/abs/2611.41240
Main Results
1. CirculantECD.circulant4_ecd_index_eq_3 (Complete $r = 1$ Case of Conjecture 5): For every odd integer $n \ge 7$ and all $0 < a < b < n/2$ with $\gcd(n, a, b) = 1$, the connected simple 4-regular circulant $C_n(a, b)$ admits a 3-ecd colouring and admits no 2-ecd colouring ($\mathrm{ecd}(C_n(a, b)) = 3$).
2. CirculantECD.circulant4r_corollary24_strengthened (Unconditional Strengthening of Corollary 24): For every $r \ge 1$, every odd $n \ge 7$ with $n > 64(r - 1)$, and any $r$ 4-regular circulant factors $(a_i, b_i)$ that are either coprime ($\gcd(n, a_i) = \gcd(n, b_i) = 1$) or non-coprime with $n / \gcd(n, b_i) \ge 5$ (in particular, every $4r$-regular circulant of prime order $n > 64(r - 1)$), the $4r$-regular circulant admits a $(2r + 1)$-ecd colouring and no $2r$-ecd colouring.


(Scope note: Dense $4r$-regular circulants with $r \ge 2$ and $4r + 1 \le n \le 64(r - 1)$ remain open.)
Repository Structure
* lean-toolchain: leanprover/lean4:v4.36.0 (zero Mathlib)
* lakefile.toml: Lake package configuration for CirculantECD
* CirculantECD.lean: Root library entry point
* CirculantECD/Basic.lean: Proposition 2 local characterization (IsKEcdColoring4), Proposition 4 lower bound (no_2ecd_of_odd), automorphism pullbacks, extended Euclidean algorithm (exists_modInv)
* CirculantECD/CoprimeStrip.lean: Case 1a (one_Q_small_3ecd), $C_n(1, 2)$ (cn_1_2_mod4_eq1), $C_n(1, 3)$ (cn_1_3_mod6_eq5), and $C_{17}(1, 4)$ (c17_1_4_small_3ecd)
* CirculantECD/TwoFourCycles.lean: Two-4-Cycle construction (twoQ_generic, two_Q_regimeA, two_Q_regimeB) and complete coprime theorem (coprime_4reg_small_3ecd, support $\le 8$)
* CirculantECD/NonCoprime.lean: Twisted torus $T(d, L; c)$ construction (noncoprime_Lge5_small_3ecd, support $\le 8$), 6-line $C_{3d}(1, d)$ construction (c3d_1_d_has_3ecd), and complete non-coprime theorem (noncoprime_4reg_has_3ecd)
* CirculantECD/Main.lean: circulant4_ecd_index_eq_3, Lemma 21 (merging_by_rotation), no_2r_ecd_of_odd, and circulant4r_corollary24_strengthened
* verify_circulant_ecd.py: Independent zero-dependency Python 3 verification script
* paper.tex / paper.pdf: Synchronized English manuscript
Build & Verification
# Build pure Lean 4 library (0 errors, 0 warnings, 0 sorry, 0 native_decide)
lake build


# Run independent Python 3 verification
python3 verify_circulant_ecd.py
Axiom Audit
Every main theorem was audited with #print axioms under Lean 4.36.0:


* CirculantECD.no_2ecd_of_odd: [propext, Quot.sound]
* CirculantECD.circulant4_ecd_index_eq_3: [propext, Classical.choice, Quot.sound]
* CirculantECD.merging_by_rotation: [propext, Classical.choice, Quot.sound]
* CirculantECD.no_2r_ecd_of_odd: [propext, Classical.choice, Quot.sound]
* CirculantECD.circulant4r_corollary24_strengthened: [propext, Classical.choice, Quot.sound]
Literature Search & AI Disclosure
Exhaustive prior-art checks on 2026-12-01 across arXiv, Google, mathdb.com, and major public GitHub conjecture/Lean repositories found no prior proof or formalization of the general 4-regular case of Conjecture 5. Proof discovery, formalization, and manuscript drafting were performed with AI assistance (Gemini), with all proofs machine-checked by Lean 4.36.0.

## Independent priority audit (2026-12-02)

Mathematical priority: provisional for the complete r=1 case; no earlier proof found. Lean priority: first known formalization, with Gemini-reported successful build; independent CI pending. The original [Diko–Mazák paper](https://arxiv.org/html/2611.41240v1#S8) already establishes the lower bound, parity cases, special step families and rotation merging. The general Conjecture 5 remains open; the higher-degree theorem requires the stated pairing condition. The TeX and Lean encode the correct ecd index (minimum number of vertex-disjoint even-cycle classes).
