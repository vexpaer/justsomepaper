# Priority and verification scope

Provisional mathematical priority; provisional Lean priority for the algebraic/spectral certificate core.

- Original conjecture: Kim, https://arxiv.org/html/2609.15090v2, Remark 1.5.
- Wang's https://arxiv.org/html/2610.00358v1 already classifies the five shapes and proves the regular pentagon is the global optimum.
- Classical stable configurations and general spectral criteria are prior work: Kim's references, Roberts https://arxiv.org/abs/1301.6194 and https://arxiv.org/abs/1709.01242; numerical context Dirksen–Aref, https://pubs.aip.org/aip/pof/article-abstract/23/5/051706/954895.
- The new contribution is the exact spectral cubic and rigorous root signs for the two nonclassical configurations, completing stability classification. No earlier equivalent proof or Lean artifact located; priority provisional.
- Original ZIP CRC 13/13; PDF SHA-256 039b1535a340a6ea1b434b33ae8c2bef403dc713b43e153ffaf7c3064cbada0f. Original verify.py actually passed all five configurations (1.88 s).
- Gemini reports Lean 4.36.0, 14/14 build, zero sorry/custom axioms; accepted as reported, not recompiled. The actual master theorem is a conjunction of exact Boolean algebra checks, ordered-field inequalities and sign chains; it does not establish the exhaustive physical classification, analytic Hessian construction and nonlinear ODE stability end-to-end. The reduced six-dimensional phase space also fixes angular impulse; complex conjugation conventions affect the mixed Hessian block sign but not the squared spectrum.
