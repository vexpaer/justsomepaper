# O.W.L. Research Rating System — v1.3

Internal research-value grading inspired by Hogwarts examination letters, not an external award, certification, or assessment of authors. Effective 2026-12-08. Absolute criteria; no target grade counts, no percentile quotas.

## Grade thresholds and gates

| Grade | Total | Meaning | Additional eligibility |
| --- | ---: | --- | --- |
| O | 90+ | Internationally significant breakthrough | Resolves an internationally recognized important mathematical problem or achieves comparable theoretical impact |
| E | 75–89 | Important resolution or major advance | Difficulty >= 17, originality >= 17, importance >= 12; substantial original contribution |
| A | 65–74 | High-value original research | Difficulty >= 12, originality >= 12, importance >= 8 |
| P | 45–64 | Substantive research contribution | Nontrivial contribution |
| D | 25–44 | General original contribution | Meets collection standards |
| T | 0–24 | Foundational or small-scale contribution | Meets collection standards |

Choose the highest tier whose minimum score and eligibility gates are satisfied; failure of a higher gate downgrades the tier, even if the numerical total is above its ordinary range. A complete result can have any tier. Pending is an assessment status, not a grade.

## Scoring rubric (open-ended points)

| Dimension | Legacy reference | Anchors |
| --- | ---: | --- |
| Mathematical difficulty | 25 | 0–5 direct definitions/computation; 6–10 routine theorem application; 11–15 multiple nontrivial deductions; 16–20 specialist research obstacles; 21–23 multiple deep obstacles; 24–25 internationally exceptional difficulty |
| Originality | 25 | 0–5 known result/rephrasing or routine formalization; 6–10 limited extension; 11–15 nontrivial new result; 16–20 complete open-problem resolution; 21–23 important class of open problems; 24–25 fundamental new result/theory |
| Problem importance | 20 | 0–4 local result; 5–8 ordinary specialist problem; 9–12 substantive published or public research question; 13–16 important to a research direction; 17–19 significant across directions; 20 internationally central problem |
| Theoretical reach | 15 | 0–3 isolated example; 4–6 limited generalization; 7–9 family of objects; 10–12 broadly reusable theory or tool; 13–15 applicability across fields |
| History and research attention | 10 | 0–2 new or little independent attention; 3–4 documented public background; 5–6 multiple independent studies or sustained open history; 7–8 sustained research and repeated attempts; 9–10 major historical significance and sustained attention |
| Methodological innovation | 5 | 0–1 standard technique; 2 nontrivial combination; 3 new technique/construction; 4 reusable new method; 5 widely applicable original proof framework |

The total is the sum of six nonnegative integer component scores, with no upper limit on any component or the total. The legacy references (25, 25, 20, 15, 10, 5; sum 100) are calibration anchors, not caps, denominators, or percentage weights. Preserve the original anchors and all grade thresholds and eligibility gates. Scores above a legacy reference require specific evidence of contributions substantially beyond that reference; do not extrapolate linearly from proof length, award status, or a desired score. Explain each above-reference component against concrete external mathematical benchmarks and document the comparison. A higher total does not waive the O eligibility gate.

Illustrative, nonbinding calibration for unusually consequential results: 100–119 major specialist breakthrough; 120–149 world-class contribution; 150–199 representative Fields Medal-scale contribution; 200–299 mathematical-history-scale breakthrough; 300+ transformative theory or research framework. These are heuristic comparison bands, not award predictions, automatic bonuses, or additional grades. A single contribution can be below or above these bands depending on its evidenced scope. Do not count an entire career or unrelated results as one project.

Historical ratings retain their values until a substantive evidence-based reassessment; never mechanically rescale earlier scores.

Do not infer difficulty from page count, lines of Lean, computation time or AI effort. Age alone does not establish importance. A problem's presence in a named catalog is insufficient for a high grade. Avoid double-counting novelty of a statement and novelty of its proof technique.

### Independent O-gate review (2026-12-12)

For every O assessment, independently justify (1) problem significance, (2) breakthrough significance compared with the closest prior results, and (3) theoretical impact of the actual supported contribution. The six existing dimensions and numeric thresholds remain unchanged; these three judgments are an explicit evidence gate, not extra points. A named public problem, historical parent conjecture, difficult technique, finite-copy optimum, CI success, or collection size is not by itself sufficient. Do not transfer a parent problem's full importance or history to a restricted case, or count overlapping contributions twice. Earlier equivalent or stronger public claims must trigger priority and grade reassessment; credit a distinct new proof only for its own independently demonstrated methodological contribution. Treat external preprints as claims until verified. Preserve the previous assessment and evidence via Git history and dated audit records. O may remain provisional where full mathematical or external validation is outstanding, but unsupported impact claims are not grounds for retaining it.

## Scope, evidence and verification

- Evaluate the strongest actually supported original contribution; credit prior results explicitly. A complete proof of a meaningful subproblem may receive a grade while the parent problem remains open. Conditional results are evaluated with their assumptions stated.
- For independent formalizations, evaluate the new formalization's technical difficulty, novelty, importance, coverage/reusability, relevant history and methodology; never award credit for the already-known mathematical result as if newly proved. Formalization novelty is distinct from mathematical novelty.
- Record proof completeness, mathematical priority, Lean priority, formal verification and external recognition independently. A green CI badge does not prove semantic coverage or priority. External acknowledgement, DOI and publication do not add points.
- Each completed assessment records six integer component scores, total, gate checks, evidence links, justification and assessment date. Unknown components remain null until supported; do not fill them to match a desired grade. Label preliminary scope-based estimates provisional; if contribution cannot yet be assessed, use Pending. Unfinished proof attempts receive no finalized grade; supported partial results may be rated independently. Provisional priority is not certified global novelty.
- Use fixed external comparison examples when available; document changes to the rubric and re-assess historical entries consistently. Re-assess after a substantive scope change, priority correction, proof gap or newly supported result. No grade quotas or inflation.

## Display convention

Use the following Hogwarts O.W.L. emblems in README O.W.L. cells, keeping the grade letter visible:

| Grade | Display | Name & emblem |
| --- | --- | --- |
| O | 🐦‍🔥 **O** | Outstanding — phoenix |
| E | 🐈 **E** | Exceeds Expectations — cat |
| A | 🦌 **A** | Acceptable — stag |
| P | 🐇 **P** | Poor — hare |
| D | 🐕 **D** | Dreadful — terrier |
| T | 🧌 **T** | Troll — troll |
| Pending | 🥚 Pending | Pending — unhatched egg |

These are decorative display motifs, not additional assessment criteria. Keep raw grade letters (or null for Pending) in `ratings.json`. Both README project tables must use the emoji plus letter, and the root README's compact rating legend must show current project counts derived from `ratings.json`. Preserve this display format when adding, re-rating or migrating projects. Keep the root README legend compact: Grade, Score, Meaning, and Projects, using the standard O.W.L. grade name plus a short research-bar anchor. Keep the full scoring explanation here rather than expanding the root README introduction.

## Maintenance

`ratings.json` is the machine-readable initial inventory keyed by repository-relative project path. The root README O.W.L. column and independent formalization index should agree with it. The initial labels are preliminary estimates from project summaries and selected READMEs; null dimensions indicate that detailed scoring has not been performed. Preliminary totals, where present, are earlier estimates, not completed rubric assessments. Future assessors should replace them with evidence-based component scores rather than reverse-engineering a score to preserve a grade. Update the ratings when adding or revising projects; leave newly indexed projects Pending until assessable. Keep assessment history in Git and do not change proof or priority metadata merely to adjust a rating.
