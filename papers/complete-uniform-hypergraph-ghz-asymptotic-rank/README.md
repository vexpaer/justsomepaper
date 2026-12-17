# Asymptotic rank of complete uniform hypergraph tensors

The revised paper strengthens the all-field compression certificate for the complete $r$-uniform shared-label tensor. For fixed $r\ge4$ and $k\ge2r-1$, the lower bound on the fractional saving has logarithm
\[
-r\ln\ln r-\ln(2/\ln2)\,r+o(r)
\]
as $r\to\infty$. This improves the preceding uniform certificate by $2^{r+o(r)}$. The prior factorial baseline and the two-block framework are due to [Zhou](https://arxiv.org/abs/2611.38525v3), Lemma 5.9 and Corollary 5.11.

An invertible zero-sum weighting kills mixed blocks with a hidden label without changing either pure block. For even complement pairing it erases the balanced terms over **every field**, giving a fractional saving strictly above **1/200** for the complete four-uniform tensor on any $k\ge8$. The unweighted balanced-block rank statement remains true; it is a different construction.

The coupled odd–even recurrence gives a further factor $\exp((1+o(1))r\ln\ln r/\ln r)$ over that certificate. The even four-uniform absolute saving exceeds $5/14$ over every field and $4/11$ outside $\mathbb F_2$. The all-field five-uniform absolute savings exceed $1/31$ on nine vertices and $1/14$ on ten.

Calibrating the label dimension gives a further factor at least $\exp((\ln32-1-o(1))r/\ln r)$ over the preceding coupled certificate. For a first-layer even mixed block, the largest vertex-cut flattening exponent is exactly $\binom{2r}{r}-(r+1)$; this is not a claimed rank equality.

Using a growing number of pure blocks strengthens the logarithmic saving certificate to $-r\log^{(2)}r+r\log^{(4)}r-r\ln4+o(r)$, where $\log^{(j)}$ is the $j$-fold natural logarithm. The gain over the two-block certificate exceeds every fixed exponential factor in $r$. The argument works over every field and does not determine the exact exponent.

**Purely exponential saving.** Sparse permutation batches maintain exact coordinate marginals while allowing exponentially many pure blocks. For every fixed $Q>16$, the certified fractional saving is at least $C_Q(4Q)^{-r}$ for all $k\ge2r-1$ and over every field. In exponential-rate notation the lower rate is at least $1/64$, with no claim about a fixed prefactor at the endpoint.

**Whole-batch coverage.** A second-moment estimate uses all positions in each permutation batch, and normalized residual-core bounds close the induction at the improved exponential rate. This gives $\sigma_r(k)\ge c/(16^r\ln r)$ for an absolute $c>0$, uniformly over every field and $k\ge2r-1$. The lower exponential rate is now $1/16$ instead of $1/64$; exact rank is still open.

**Complement-correlated batches.** Targeted complement bijections for two columns, and a matching decomposition for odd vertex counts, give $\sigma_r(k)\ge c\sqrt r\,10^{-r}$ for an absolute $c>0$ over every field and $k\ge2r-1$. This raises the previous lower exponential rate from $1/16$ to $1/10$. Exact asymptotic rank remains open.

**At the 1/8 exponential endpoint.** For absolute constants $c,C>0$ the certified fractional saving is at least $c\sqrt r\,8^{-r}e^{-C\sqrt{r\ln r}}$ for every field, $r\ge4$, and $k\ge2r-1$. The subexponential loss is explicit; exact rank and a constant endpoint prefactor are not claimed.

**Parallel matching improves the subexponential coefficient.** For every fixed $\epsilon>0$, the uniform all-field saving is at least $c_\epsilon\sqrt r\,8^{-r}\exp(-(\lambda_*+\epsilon)\sqrt{r\ln r})$. A single matching of columns preserves exact marginals and reduces the targeted-pair cost from quadratic to linear in the number of columns. The stronger higher-layer estimates retain the binomial growth before comparing residual costs. This does not prove optimality of the coefficient, a constant endpoint prefactor, or exact rank.

**Earlier strict-base estimate.** Calibrating each complementary batch by the largest remaining class gives $\sigma_r(k)\ge c_Q\sqrt r\,(4Q)^{-r}$ for every fixed $Q>2$. This does not claim a fixed prefactor at $Q=2$.

[Paper source](paper.tex) · [O.W.L. E/82, provisional](RATING.md). Strictly asymptotic; no finite-copy, Lean or world-first claim. The verifier's integer/rational inequalities prove the finite certificates (some legacy trial parameters are selected numerically, then verified exactly).

```bash
python3 verify_round24.py
node verify_coupled.js
node verify_multiblock.js
node verify_sparse_multiblock.js
node verify_whole_batch.js
node verify_correlated_batches.js
node verify_eighth_endpoint.js
python3 verify_parallel_endpoint.py
```
