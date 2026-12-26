# All-residual bounds and exact tied parity for separated unit pairs

**Ximing Wang (South China University of Technology)**

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Independent verifier](verify.py) · [Verification log](verify.log) · [Priority and scope](PRIORITY.md)

For every union of m disjoint consecutive pairs with arbitrary inter-pair spacing, and every nonnegative integer initial deficit r, the large-common-translation Catch-Up payoff is at most m−r for r≥m; at most 0 for nonnegative even residual m−r; at most −1 for odd positive residual with r≥1; and at most 1 for odd m and r=0. The tied payoff is exactly m mod 2 and the r=1 payoff is exactly −((m−1) mod 2). In particular *all* residuals 6, 7, and higher are proved, not just individual finite base cases. General r>1 equality is false (explicit six-pair witness).

The simultaneous induction uses a general mixed ordered-gap prefix invariant and top-singleton bound. It also proves exact symbolic-to-physical transfer for any even offset set S whenever a>r+D(S), where D is the sum of the largest half of S minus the sum of the smallest half. This improves the earlier sufficient threshold a>r+sum(S).

The verifier independently checks 574 pure residual states, 92 top-singleton states, 184 mixed states, 150 physical/symbolic comparisons and 760 exact cross-gap algebra identities: **1,760 controls passed**. These are supporting finite tests; the analytic induction proves the universal result. **Not Lean-formalized.** Original a=1 consecutive-integer conjecture remains open.

Reproduce: `python3 verify.py`; typeset `pdflatex paper.tex` twice.
