# Werner–Holevo five- and six-factor norms with three equal middle dimensions

Ximing Wang (with AI assistance) · exact proof, no new Lean claim

For every $a\ge b\ge d\ge2$, the maximum output operator norm at dimensions
$(a,b,b,b,d)$ is **4/[b²(a−1)(b−1)(d−1)]**. At dimensions $(a,b,b,b,d,e)$
with $2\le e\le d$ it is **8/[b²e(a−1)(b−1)(d−1)]**. The paper classifies
the optimizing testers, including the qubit boundary. The arbitrary
five-factor profile with two unequal middle dimensions is not claimed.

[Proof PDF](mixed-five-six.pdf) · [LaTeX](mixed-five-six.tex) · [Priority audit](PRIORITY.md)

To replay the proof, use Python 3.12, NumPy, SymPy and python-flint:

```sh
python3 -m pip install 'numpy==2.2.2' 'sympy==1.13.3' 'python-flint==0.7.1'
python3 verify_mixed5_fixed.py
python3 verify_mixed5_all.py
```

Keep the sibling `mixed-three` directory alongside this folder: its
small local probe tables are reused. The verifiers use exact integer
and rational arithmetic only. The first replays six fixed-dimension
cases. The second independently reconstructs the polynomial probes,
certifies the positive bases in the remaining finite range, and
verifies the interval covering all larger dimensions.
