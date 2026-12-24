# ACZ Question 8.1: counterexamples for all τ≥3

Ximing Wang. Gemini1 Round 354, independently revised by dot. [Paper](paper.pdf) · [Source](paper.tex).

Every deletion of one basis from the 1-base matroid of this explicit simple unweighted family leaves a non-strongly-base-orderable restriction. All members nonetheless have τ disjoint dijoins via the new designated-occurrence coloring argument. This does not settle general Woodall. No Lean formalization.

Reproduce with Python 3 (assertions enabled):

```sh
python3 verify_r354_acz_q81_all_tau_refutation.py
python3 verify_all_tau_packings.py
```

Original 4/4 PASS: 299,512 proper subsets τ=3…6, 5,120 bases at τ=3, original packings τ=3,4,5. Independent constructive replay τ=3…30 (676,998 directed arcs), all obstruction triples through τ=18. Universal results come from analytic proof, not finite tests. PDF 10 pages, byline and metadata Ximing Wang. SHA-256 fee30f070b0c3e95586f0322332623de249fca75869819b0524746048c419435.
