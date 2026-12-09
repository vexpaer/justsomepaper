# The qubit endpoint of the paired five-factor PPT atlas

Ximing Wang · December 2026

The ordered profile `(D,b,b,2,2)` is solved for every integer `D >= b >= 2`
by four exact chambers and 202 small-dimension certificates. The two
antisymmetric qubit projectors are a single maximally entangled projector
in dimension four, enabling a 12-sector isotropic reduction. Combined with
the [d >= 3 atlas](../mixed-ppt-paired-atlas/), this gives exact PPT overlap
and PPT relative entropy throughout `D >= b >= d >= 2` for the ordered
paired profile `(D,b,b,d,d)`.

- [Qubit note PDF](paired-ppt-qubit-endpoint.pdf) and [source](paired-ppt-qubit-endpoint.tex)
- [Provisional priority](PRIORITY.md)

Run the symbolic proof and independent lift audit:

```sh
python3 -m pip install 'sympy==1.14.0'
python3 verify_qubit.py
python3 evaluate_qubit.py --verify
sha256sum -c SHA256SUMS
```

For `d = 2`, use `python3 evaluate_qubit.py D b`. For `d >= 3`, use
`python3 ../mixed-ppt-paired-atlas/evaluate.py D b d`.
These are exact PPT, not separable, values. No new Lean claim.
