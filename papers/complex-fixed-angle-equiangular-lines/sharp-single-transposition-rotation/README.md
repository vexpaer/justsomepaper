# Sharp rotational certificate and local rigidity

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Audit](AUDIT.md) · [Priority](PRIORITY.md).

For the rank-three four-point zero-edge transposition-symmetric residual Gram with positive kernel and t>4, the entire local family is now classified: the two non-twin positive kernel coordinates must coincide. The full single-plane rotation strict feasibility condition reduces to two affine-in-q determinants, with q the squared rotation parameter. The exact sharp threshold is 4.4341094789<t_rot<4.4341094796 (previous fixed rotation 4.409985574...). For every 4<t<t_rot the previous weighted Walsh theorem realizes the local cluster with asymptotic coefficient 8/3. No strict certificate of this specified rotational form is possible at or above t_rot within this local family; nonstrict feasibility or other constructions remain open. Same parent provisional O/91.

Run `python verify.py` (SymPy, exact root counts and algebra) and `python independent.py` (exact rational matrix extension, 59,708 checks). Logs are included. No Lean or external review.
