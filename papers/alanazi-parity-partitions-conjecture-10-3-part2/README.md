# An Elementary Proof and Pure Lean 4 Formalization of Conjecture 10.3 (Part 2) of Alanazi, Kalita, Mahanta, and Saikia

**Author:** Ximing Wang.

AI-assisted research (Gemini), December 1, 2026.

## Statement and scope

In the Ballantine–Welch convention, $p_{ou}^{ed}(n)>2p_{ed}^{ou}(n)$ for $n=23$ and every $n\ge25$. This resolves **Part 2 only** of [Conjecture 10.3](https://arxiv.org/html/2611.38934v1#S10); Part 1 is not addressed. The manuscript also reports the sharp exceptional range.

## Priority

Both the mathematical proof and complete Lean formalization are provisionally novel as of 2026-12-01. [Bringmann–Craig–Nazaroglu (2025)](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v32i1p2) established eventual inequality via asymptotics; Remark 10.6 explicitly leaves the effective range open. [Fan–Xia](https://arxiv.org/abs/2511.22808) proves a different inequality. A [candidate survey](https://github.com/WSGMReallyAi/lean-small-problems/blob/3c6e3c1704a571a4f8fb607236d68fbbac958d55/notes/arxiv-candidates.md) mentions the source paper but does not provide the target proof. No equivalent prior proof was located in public literature or GitHub code search. Global priority is provisional.

## Reproduction

- [LaTeX manuscript](paper.tex)
- [Lean project](lean/)
- [Python verification](verify_conjecture_10_3_part2.py)
- [Original source archive](original-source.zip)
- [Original Gemini README transcription](SOURCE_README.txt)

```sh
cd lean
lake build
printf 'import AlanaziParityPartitions\n#print axioms AlanaziParityPartitions.alanazi_conjecture_10_3_part2\n' | lake env lean --stdin
cd ..
python3 verify_conjecture_10_3_part2.py
```

Gemini reports Lean 4.36.0, no Mathlib dependencies, successful build, zero sorry/custom axioms/native_decide, and only propext, Classical.choice, Quot.sound for the main theorem. Independent GitHub CI is configured; its result is separate from the source report.
