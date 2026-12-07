# Resolution of Shallit's Conjecture on Frobenius Numbers of Tail Beatty Sequences

For irrational alpha > 1, q = floor(alpha), b_n = floor(n alpha), the tail Frobenius number satisfies G_alpha(n) = (q+1)b_n + O_alpha(1). In particular G_alpha(n)/n tends to (q+1)alpha. Half-integral and integral slopes provide rational obstructions.

**Priority:** provisional first proof and provisional first full Lean formalization; see [PRIORITY.md](PRIORITY.md).

[Manuscript PDF](manuscript.pdf) · [Original full source package](round83_shallit_beatty_frobenius.zip) · [Numerical verification](verify.py)

The unmodified ZIP contains manuscript.tex, manuscript.pdf, README.md, eight Lean source modules, lakefile.lean, lean-toolchain and verify.py. Supplied report: Lean 4.36.0, Init only, 4069 lines, zero sorry/native_decide/warnings, standard axioms only. The CI checks the original package and publishes a release after success.

```sh
unzip round83_shallit_beatty_frobenius.zip -d lean-build
cd lean-build
lake build
lake env lean BeattyFrobenius/Main.lean
python3 verify.py
```
