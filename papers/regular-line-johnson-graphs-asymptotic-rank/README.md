# Regular line graphs and Johnson graph tensors

The explicit three-color criterion converts a balanced design partition into a matching three-block lower and clique-decomposition upper bound for the asymptotic rank exponent. The MaxCut SDP meets the same bound in the stated cases; it is not assumed to upper-bound the exponent for arbitrary graphs.

- **Even-regular line graphs:** for even degree $r\ge4$, the asymptotic exponent is $|V(X)|r^2/4$. The MaxCut value is exactly this number minus the number of odd-edge connected components; alternating Euler tours attain it.
- **Johnson graphs:** $J(v,3)$ reaches its triple-clique threshold for $v=6$ and $v\ge9$. The exceptions $v=4,5,7,8$ refer to that particular clique threshold: in the first two cases complementation yields a smaller SDP.
- **General $k$:** the least admissible design index is $\gcd(v-k+1,\operatorname{lcm}(1,\dots,k))$. With [Keevash's theorem](https://arxiv.org/abs/1802.05900), this gives the eventual exact three-block exponent and MaxCut equality precisely when $2^{1+\lfloor\log_2 k\rfloor}\mid v-k+1$. The design-existence threshold is separate from the explicit arithmetic condition. The three-block value of $J(15,4)$ is strictly below its SDP value $16380$.

[Paper source](paper.tex) · [O.W.L. A/71, provisional](RATING.md). Five exact integer/rational verifier suites, including 12,400 index and halving checks. No Lean formalization or finite-copy conclusion. This revision credits [Tomar §8](https://hexagonmath.org/2612.00226v4) and [Zhou](https://arxiv.org/abs/2611.38525v3) for the geometric and tensor inputs.

```bash
python3 verify_round25.py
```
