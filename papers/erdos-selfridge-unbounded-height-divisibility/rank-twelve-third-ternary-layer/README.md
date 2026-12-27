# Rank-twelve ternary-layer divisibility constraints

For a hypothetical distinct odd covering, with period Q, if omega(Q)=12 and v_3(Q)=3, then 25|Q, 13|Q, and 49|Q or 121|Q.

The general conjecture remains open. No Lean or global lower-bound record is claimed.
The two uniform rank-twelve masks come from Gemini2 R20; the two finite-height-one masks were added by independent review. The rank-eleven portion of the original R20 was redundant with the parent base theorem (25|Q when omega(Q)≤11) and is excluded from novelty claims.

Reproduce using Python 3: `python verify.py` and `python verify_independent.py`. Both assert that every one of the sixteen exact certificate tests passes; the independent version uses a branch-count DP rather than exhaustive adaptive allocations. Both include first-moment tail bounds. See paper.tex for scope and the proof chain.
