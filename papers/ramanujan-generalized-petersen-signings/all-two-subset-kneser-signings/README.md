# Strict Ramanujan signings of every two-subset Kneser graph
Ximing Wang (South China University of Technology). Unformalized.

Every K(N,2), N≥5, admits an explicit strict two-sided Ramanujan signing. This completes the full two-subset Kneser family, not general Bilu–Linial on Ramanujan base graphs or all k≥3.

Round 20's original single-star Fourier scaling and 62-new-order count were incorrect. We corrected the nonsquare zero sign and included the x=0 star, then proved exact rational Fourier intervals with both star types (42 covered, 22 new after deduplication). All 13 original finite witnesses reproduce exactly, and we independently add N46–59 and seven certified larger endpoint matrices. Principal submatrix restriction covers 58 otherwise-missing orders. The 148 consecutive intermediate orders split into 41 prior, 22 new Fourier, 27 new individual finite, and 58 new endpoint-interval cases; all 107 previously missing orders are now closed. Prior verified N5–32 and N≥181 complete the theorem.

Verification: python3 verify.py (24 exact Gram tables, 2,243,344 scaling identities, 16,900 rational Fourier coefficient bounds and 54 exact signed PD certificates); python3 verify-intervals.py (14 exact PD certificates on seven endpoints, largest 11,935 vertices; several GB memory and minutes of CPU); python3 verify-coverage.py (exact gap-free union and prior analytic endpoint checks). Integer Gram products are accelerated in binary64 only where provably exact; set EXACT_MATMUL=integer for a pure-int64 endpoint product replay (substantially slower). The matrices are explicit deterministic formulas, and positive-definiteness certificates are exact; no floating eigenvalue approximation is accepted as proof. No Lean.

[PDF](paper.pdf) · [TeX](paper.tex) · [Verification](verify.log) · [Endpoint certificates](verify-intervals.log) · [Coverage](verify-coverage.log) · [Priority](PRIORITY.md)
