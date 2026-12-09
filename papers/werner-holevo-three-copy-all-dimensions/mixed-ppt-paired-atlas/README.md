# The complete paired five-factor PPT atlas

Ximing Wang · December 2026

Exact PPT overlap and PPT relative entropy for every integer profile
`(D,b,b,d,d)` with `D >= b >= d >= 3`. The earlier separation
requirement `b >= d^2` is removed. There are 18 rational charts and
594 small-dimension certificates, with independent checks in all 32
original sectors. The result is for the PPT optimization, not the separable
optimization. It does not cover `d = 2` or claim new Lean results.

- [Paper](paired-ppt-atlas.pdf) and [LaTeX source](paired-ppt-atlas.tex)
- [Priority and comparison](PRIORITY.md)

```sh
python3 -m pip install 'sympy==1.14.0'
python3 verify_atlas.py
python3 evaluate.py --verify
sha256sum -c SHA256SUMS
```

To evaluate a particular profile, pass the three integers `D b d`:

```sh
python3 evaluate.py 5 5 5  # 16/97 (chart C+6)
python3 evaluate.py 3 3 3  # 4/53 (finite certificate)
```

`evaluate.py` uses only the Python standard library and checks the lifted
primal-dual equality instead of trusting the tables. Numerical LP was used
to discover finite bases, not to validate them.
