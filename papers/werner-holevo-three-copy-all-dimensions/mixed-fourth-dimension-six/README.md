# Sharp fifth- and sixth-order norms with a six-dimensional fourth site

For ordered local dimensions $a\ge b\ge c\ge6\ge e\ge f\ge2$, write $h_n$ for the exact product-vector support of the antisymmetric Werner projector product. Then

- (h_5(a,b,c,6,e)=5(b-1)/(48b)).
- (h_6(a,b,c,6,e,f)=5(b-1)(f-1)/(48bf)).

At equality there are shared Bell factors of ranks (b,6) and an orthogonal singleton for five factors. For identical six-factor maximizers the singleton and final site form the rank-(f) Bell pair. For arbitrary maximizers, the precise distinction between (f=2) and (f\ge3) is the same as in v1.26.0. This extends that release's sharp values and optimizer classification from fourth dimensions 3 through 5 to dimension 6, not arbitrary fourth dimension. No new Lean verification.

## Reproduce

Python 3.12 or newer, NumPy and python-flint. From this folder:

```sh
python3 -m pip install 'numpy==2.3.5' 'python-flint==0.9.0'
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONPATH=../mixed-three:../mixed-ppt-heterogeneous python3 verify_coverage.py
```

The verifier reconstructs all portable polynomial coefficients. Direct dyadic seeds are exactly corrected at (b=7,\ldots,19) and (b=24). It checks finite intermediate dimensions with strict rational correction and the full range (b\ge513) with recentered exact interval bounds. Boundary $b=6$ uses v1.22.0. Numerical matrix inverses only propose preconditioners. Their norms, identities, complement ranks, Gram margins and the annihilation of the low-site Newton probes are checked exactly.
