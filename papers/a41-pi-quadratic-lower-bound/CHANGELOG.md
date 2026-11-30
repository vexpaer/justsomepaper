# A41 v1.0 staging changelog (vs Drive originals)

Drive sources were copied verbatim into `/workspace/a41-v1.0-publish/originals/`. Staged, corrected files live in `/workspace/a41-v1.0-publish/repo-staging/papers/a41-pi-quadratic-lower-bound/` (plus the proposed workflow under `repo-staging/.github/workflows/`). The working Drive folder was not moved, and no archive log was edited.

## Applied

1. **Bibliography titles (arXiv 2604.16023 and 2610.00561).** In `a41_pi_quadratic_lower_bound.tex`:
   - 2604.16023: *Quantum MacWilliams identities for permutation-invariant codes* → *MacWilliams Identities for Intrinsic Quantum Codes* (Kubischta–Teixeira).
   - 2610.00561: *Linear programming bounds for permutation-invariant quantum codes* → *Optimal two-mode bosonic loss codes from finite group symmetry* (Giannisis Manes–Subramanian–Jiang).
2. **Author initial in the same 2610.00561 entry.** `S.~Subramanian` → `M.~Subramanian` (Mahadevan Subramanian). This typo was in the same bibitem as the title correction.
3. **Cite Teixeira arXiv:2605.15372.** Added bibitem *Orthogonal Polynomials and the MacWilliams Transform for Permutation-Invariant Qudit Codes*, and a one-sentence citation at the \({}_4F_3\) / Racah formula in Section 4.
4. **Tone down “good-qLDPC no-go” wording.** Replaced in the abstract and the scope remark with the correct statement that every single-logical-qubit PI code satisfies \(d=O(\sqrt{n})\). The same wording was also updated in the `A41PICodes/MainTheorem.lean` module docstring (comment only; no proof terms changed).
5. **Scope remark.** Now states this is an Improved partial advance, not a solution of A41; the exact formula and construction family remain open; and Yuxuan (Vincent) Zhang’s 2026-11-10 public research record asserting \(n_{\min}(5)=19\) is mentioned, with the caveat that it is not externally reviewed and has no Lean, so the exact value is not treated as settled here. No URL for Zhang’s record was available, so no bibitem was invented.
6. **Paper README.** Rewritten in justsomepaper paper-README style (E27-like), not taken from the Drive Google Doc export (that export mangled LaTeX `\,` into commas and escaped markdown). Substance follows the Drive README plus the corrections above.
7. **Audit log.** The Drive file `a41_lean_build_and_axiom_audit.log` was a Google Doc. The staged `.log` is a normalized UTF-8/LF plaintext export of that document (no BOM, no markdown escapes). Content is otherwise the submitter’s log.

## Not changed / skipped

- Lean proof terms, `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, and `verify_a41.py` are byte-identical to the Drive tarball / script, except for the MainTheorem module docstring wording in item 4.
- No `sorry` / hypothesis formalization was strengthened (`CPTwirlingNonneg` remains a hypothesis). Gemini v1.1 was not waited for.
- Zhang’s record is mentioned in the TeX remark, paper README, root-README draft, and release notes, but is not given a fabricated URL or bibliography entry.
- The original Drive PDF is preserved under `originals/`. The staged PDF is a rebuild from the corrected TeX when compilation succeeded; otherwise the original PDF is left in place and noted below.

## Rebuild note

`pdflatex` (two passes) succeeded on 30 November 2026 (Asia/Shanghai): 9 pages, 310585 bytes, exit code 0. The staged PDF is this rebuild, not the Drive original (308430 bytes). Auxiliary TeX build files were left in `/tmp/a41-tex-build/` only and are not part of the package.

Independently, `verify_a41.py` was rerun in a local venv with SymPy on 30 November 2026 (Asia/Shanghai) and passed **6/6**. Lean `lake build` was not rerun on this box; rely on the submitter log and repository CI.
