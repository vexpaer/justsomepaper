# Three-quarter asymptotic deficit exclusion for consecutive Catch-Up

For the original board `[1,N]` and current-player deficit `d`, set `T=N(N+1)/2` and `K=floor((N-4)/4)`. For every N≥8, optimal play guarantees nonloss to the current mover whenever `T-[2K(N-K)+1]≤d≤T`. This covers a contiguous region of asymptotic relative length 3/4, improving the preceding Gemini2 consecutive-block argument (5/9). The proof uses the paired-copycat window and arbitrary nonconsecutive disjoint adjacent pairs.

This is an original position-value theorem, **not** a solution of the even-sum tied-start draw conjecture or of the opening reply N−6. No Lean verification is claimed.

- [Paper PDF](paper.pdf)
- [TeX source](paper.tex)
- [Independent verification](verify.py), [log](independent.log)
- [Gemini2 original verifier](verify_v31.cpp), [log](verification.log)
- [Scope/priority audit](PRIORITY.md)
