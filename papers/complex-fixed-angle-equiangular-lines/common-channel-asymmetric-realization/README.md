# Common-channel realization of fully asymmetric complex clusters
**Parent provisional O/91 (23/24/18/15/6/5), no Lean/release.** A new one-channel criterion eliminates the weighted block orthogonality assumption completely. For every 4<t<t₀≈4.489308251 an open two-dimensional family around the apex is globally realizable, including four distinct positive kernel weights and all six off-diagonal entries nonreal. Explicit exact interval-certified example at t=17/4 (angle 4/21). Rank at most 3L(q−1)+8L for 8Lq lines; asymptotically optimal coefficient 8/3. Not a complete classification or unrestricted integer extremum.
[Paper](paper.pdf) · [Audit](AUDIT.md) · [Priority](PRIORITY.md).
Reproduce: `python verify_symbolic.py` and `python verify_explicit.py`. The latter uses solely fixed rational coefficients and directed integer-scaled intervals (no floating-point optimizer).

Independent finite-block certificate: 192 directed positive Cholesky pivots for L=4, h=16,32,64,128: 480/992/2016/4064 lines in rank≤200/392/776/1544 at 4/21. Run `python verify_finite.py`.
