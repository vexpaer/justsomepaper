# Root-Line Restrictions, Asymptotic Rank, and SLOCC Irreversibility of Lie Tensors

**Author:** Ximing Wang. **Status:** revised mathematical manuscript; Lean 4 unformalized. **O.W.L.:** 🦌 **A** / 68 (provisional; [assessment](RATING.md)).

- **All complex simple Lie algebras.** For dimension (d) and Lie rank (r), the Cartan tensor's asymptotic subrank is between (d-r+1) and (d). Keeping all root spaces and one regular Cartan line gives a tight tensor of exact asymptotic subrank (d-r+1).
- **Rank over (mathbb C).** The full (mathfrak{sl}_n) tensor has asymptotic rank (>n^2-1) for (nge3); the (n=3) lower bound is (3+2^{13/4}/sqrt3>8). Its genuinely tight root-line restriction has rank exponent exceeding its own local dimension in the sense (widetilde R>n(n-1)+1) for (nge5). The full tensor is not tight in Lie rank at least two. The revised manuscript does not claim strict asymptotic rank at (n=2).
- **Quantum consequence.** Across the three classical series, (logwidetilde R/logwidetilde Q) converges to (omega(mathbb C)/2), or (9/8) using the cited matrix-multiplication theorem. This is a family limit, not a value for every individual conversion.

[Manuscript](paper.tex). Existing matrix and marginal checks: `python3 verify_round16.py` (NumPy, SymPy, mpmath). Exact finite root and scalar checks: `python3 verify_roots.py` (standard library). These checks do not replace the written proof or formal verification. Priority of the specific root-line construction remains provisional.
