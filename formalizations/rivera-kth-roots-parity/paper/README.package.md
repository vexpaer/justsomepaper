# Proof and Pure Lean 4 Formalization of Rivera's Conjecture 1.4

This package contains a complete proof, synchronized English manuscript (Google Doc and LaTeX), pure Lean 4 (`v4.36.0`, zero Mathlib) formalization, and independent zero-dependency Python 3 verification suite resolving **Conjecture 1.4** of:

- **Luis Manuel Rivera**, *On the parity of $k$th roots of permutations*, [arXiv:2611.38356v1](https://arxiv.org/abs/2611.38356) (submitted November 27, 2026), Section 1, p. 3.

## Main Result

Let $T_k(c) = \sum_{\pi \in S_c,\, \pi^k = \mathrm{id}} \operatorname{sgn}(\pi)$ (with $T_k(0) = 1$). We prove a strictly stronger **Master $p$-adic Valuation and Congruence Theorem**: for every prime $p$, even integer $k \ge 2$, and $c = m Q + \mathrm{rem}$ with $b = v_p(k)$, $Q = p^{b+1}$, and $0 \le \mathrm{rem} < Q$:

1. $Q^m m!\, \dfrac{T_k(c)}{c!} \in \mathbb{Z}_p$;
2. If $\mathrm{rem} \in \{0, 1\}$, then $Q^m m!\, \dfrac{T_k(c)}{c!} \equiv \varepsilon_p^m \pmod{p\mathbb{Z}_p}$, where $\varepsilon_2 = 1$ and $\varepsilon_p = -1$ for odd primes $p$.

**Corollary (Rivera's Conjecture 1.4):** For every even $k \ge 2$ and $c \ge 2$, if $T_k(c) = 0$, then $c(c-1) \mid k$.

## Lean 4 Formalization Details

- **Toolchain:** `leanprover/lean4:v4.36.0` (Lake `5.0.0-src+611c117`), **zero Mathlib / zero external dependencies**.
- **Build & Audit Status:** `lake build` exits with code `0` (14 jobs), **0 errors, 0 warnings, 0 `sorry`, 0 custom axioms**.
- **Top-Level Theorems (all verified via `#print axioms` to use `[propext, Classical.choice, Quot.sound]` only):**
  - `RiveraConjecture.master_padic_theorem` (`RiveraConjecture/Main.lean`)
  - `RiveraConjecture.rivera_conjecture_1_4_rec` (`RiveraConjecture/Main.lean`)
  - `RiveraConjecture.T_perm_eq_T_rec` (`RiveraConjecture/Permutations.lean`)
  - `RiveraConjecture.rivera_conjecture_1_4` (`RiveraConjecture/Permutations.lean`)
- **Formalization Scope:** Complete end-to-end formalization from the symmetric group definition $T_k(c) = \sum_{\pi \in S_c,\, \pi^k = \mathrm{id}} \operatorname{sgn}(\pi)$ on `Fin c` through the cycle-removal recurrence, finite Artin–Hasse factorization, Master $p$-adic Theorem, and Conjecture 1.4.

### How to Build and Verify Locally

```bash
# 1. Build Lean 4 formalization
cd lean
lake build

# 2. Run independent Python 3 verification
cd ..
python3 verify_rivera_conjecture_1_4.py
```

## Files Included

- `Rivera_Conjecture_1_4_Manuscript` (Google Doc, synchronized 100% with `paper.tex`)
- `paper.tex` — Complete LaTeX manuscript
- `README.md` — This overview and reproduction guide
- `verify_rivera_conjecture_1_4.py` — Independent zero-dependency Python 3 verification suite (exit code 0)
- `lean/lean-toolchain` — `leanprover/lean4:v4.36.0`
- `lean/lakefile.toml` — Lake package configuration
- `lean/RiveraConjecture.lean` — Root module
- `lean/RiveraConjecture/RatQ.lean` — Exact rational arithmetic, `IsPInt`, `ModP`, rational binomial coefficients
- `lean/RiveraConjecture/NumberTheory.lean` — `padicVal`, `stripPart`, `padicVal_two_fact_lt`, `tail_exp_ineq`, `mobius` inversion
- `lean/RiveraConjecture/PowerSeries.lean` — Formal power series, logarithmic derivative uniqueness, `binomSeries`, `expMono`
- `lean/RiveraConjecture/Main.lean` — Finite Artin–Hasse factorization, `master_padic_theorem`, `rivera_conjecture_1_4_rec`
- `lean/RiveraConjecture/Permutations.lean` — Symmetric group `Perm c`, `sgn`, `T_perm`, `T_perm_eq_T_rec`, `rivera_conjecture_1_4`
- `Rivera_Conjecture_1_4_Complete_Package.zip` — Full self-contained archive

## Novelty Verification & AI Disclosure

- **Novelty Check (2026-11-30):** Verified 0 prior proofs or formalizations across arXiv, `s66lem/conjectures` (172 entries), `the-omega-institute/trureturing`, `lefttosolve2/open-math-agents`, `Heman10x-NGU/solved-conjectures-H`, `google-deepmind/formal-conjectures`, global GitHub issues, and Google Search.
- **AI Tool Disclosure:** Proof, manuscript, Lean 4.36.0 formalization, and Python verification script were authored by Gemini in autonomous research mode and machine-verified by the Lean 4.36.0 kernel and Python 3.
