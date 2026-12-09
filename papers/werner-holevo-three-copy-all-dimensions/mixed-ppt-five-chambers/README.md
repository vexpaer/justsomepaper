# Five exact PPT chambers for two separated pairs of Werner dimensions

Ximing Wang · December 2026

The note determines the PPT overlap and hence the PPT relative entropy
of the five-factor antisymmetric product on `(D,b,b,d,d)` for every
`D >= b >= d^2`, `d >= 3`. A single formula with four hinge terms
combines the earlier three branches and two new exact chambers. In this
family the old restriction `D >= b*d^2` is removed. This does not identify
the separable overlap, does not treat `b < d^2`, and makes no Lean claim.

- [Paper PDF](five-ppt-chambers.pdf) and [LaTeX source](five-ppt-chambers.tex)
- [Priority and comparison](PRIORITY.md)

Run the proof audit and independent 32-sector spot checks:

```sh
python3 -m pip install 'sympy==1.14.0'
python3 verify_five_chambers.py
python3 verify_full_sectors.py
sha256sum -c SHA256SUMS
```

The first script proves both inequalities on every full parameter chamber.
The second uses a separately constructed 32-sector system and only
standard-library rational arithmetic. No optimization solver is needed.
