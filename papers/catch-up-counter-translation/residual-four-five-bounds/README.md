# Residual four and five for separated unit pairs

**Ximing Wang (South China University of Technology)**

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Independent verifier](verify.py) · [Verification log](verify.log) · [Priority and scope](PRIORITY.md)

For any disjoint ordered unit pairs with arbitrary integer spacing, the large-translation Catch-Up first-player payoff is at most 0 at deficit m−4 (m≥4), and at most −1 at deficit m−5 (m≥6). The proof closes both universal base cases left open by Gemini2 v27 and proves a mixed-gap residual-one lemma. It applies in the physical game for a>r+sum(S), where S is the nonnegative offset set. No equality, unrestricted gap theorem, or original a=1 draw conjecture is claimed.

Independent exact checks: 89 four-pair boundaries, 63 residual-four/five controls, 117 mixed ordered-pair controls, 122 singleton subgames, 18 physical/symbolic comparisons (409 total). Finite replay supplements the analytic proof. **Not Lean-formalized.**

Reproduce: `python3 verify.py`; typeset `pdflatex paper.tex` twice.
