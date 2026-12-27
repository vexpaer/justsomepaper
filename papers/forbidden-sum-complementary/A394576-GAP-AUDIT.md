# OEIS A394576: exact binary-gap formalization

December 24, 2026. Ximing Wang (research repository); AI-assisted independent Lean extension and data replay by dot. This note preserves source attribution and the exact proof scope. It is **not** a claim of a new mathematical proof, independent first priority, or an accepted external submission.

## Prior mathematics and related formalizations

- Hoang Xuan Thanh, [OEIS A394576](https://oeis.org/A394576), May 11, 2026; gap conjecture added September 7, 2026. The live public entry, checked December 24, still states the three conjectures, including the binary gap pattern.
- [EulerSolve, Problem 1017: Complementary Sequences](https://eulersolve.org/problem/1017/), section 7. The accessible source explicitly proves all three A394576 conjectures, including the exact indexed gap exponents and count of ones. The page metadata names Alper Ferudun as author; no publication date was verified. Cite the title, section, site author metadata and access date. Credit this public mathematical proof; no claim that the present extension solves a previously unproved result.
- Krish Sardesai, [Equality intervals for greedy sequences avoiding consecutive sums](https://hexagonmath.org/2612.02505v1), Hexagon preprint 2612.02505v1, December 15, 2026; associated [Lean 4.29.0 source release v1.0](https://github.com/ksardesai/greedy-equality-intervals/releases/tag/v1.0) published December 14, 2026 21:57 UTC. This broader result covers all thresholds and all long runs of equality. Source inspected at tree adb20910ef907b04cc6a59f6d926ec94eef25d7c: theorem families `all_thresholds`, `long_runs`, `a394676_runs` include general wave information; no claim is made that the new A394576 pointwise statement is the first equivalent Lean proof. Its precise end-to-end indexed gap theorem and explicit sum-of-defects corollary are a useful separate artifact.
- Dev D. Goyal, [oeis-proofs commit 2ba1361](https://github.com/dvgyl/oeis-proofs/commit/2ba1361b4424fa42c7e531dac98afc5ad7b80499), October 24, 2026, earlier A394576 Conjecture 1 Lean formalization, as credited in the repository README.
- Left to Solve [PR #58410](https://github.com/lefttosolve2/open-math-agents/pull/58410), November 29, 2026, proves the specific platform statement for the upper envelope (Conjecture 1), not the present indexed gap target. The existing platform proof must not be duplicated. Similarly [#53435](https://github.com/lefttosolve2/open-math-agents/pull/53435) is the existing A394676 envelope contribution.
- Existing JSP module [ForbiddenSumComplementary.lean](https://github.com/vexpaer/justsomepaper/blob/2b71a03daab2673912fa813a5735e24ccc4f9562/papers/forbidden-sum-complementary/ForbiddenSumComplementary.lean) (Git blob 2f2571bf218ce4a2f7626bc382811a98f90ab544), verified by [CI 46172291457](https://github.com/vexpaer/justsomepaper/actions/runs/46172291457), builds the general complementary-pair existence/uniqueness theorem and explicit wave and long-block results. The new files import it unchanged.

## Exact theorem and proof outline

Let $a$ be the increasing retained sequence, $b$ its complementary triple-sums, and $d(n)=\lfloor(4n-1)/3\rfloor-a(n)$. Let $S(k),E(k)$ be the starts and ends of the previously established long stable blocks.

For each $k\ge2$, put $p=9^{k-2}$, $A=(p-1)/4$, $B=p$, and $C=3A$. The interval $E(k-1)+1\le n<S(k)$ has length $6p-2$; its deficit word is

$$
X^{A}Y^{B}X^{C}(1), \qquad X=(1,0,0),\ Y=(1,1,0).
$$

Its sum is $A+2B+C+1=3p$. The top-level theorem gives the indexed word on the entire interval, not only a finite list or sampled numerical values.

To derive it from the wave already formalized in the repository, write $n=3q+r$, $q\ge1$, $1\le r\le3$. Let $e(q)=b(q)-4q\in\{0,1,2\}$ and $g(n)$ count the positions $j$ with $3j+e(j)<n$. The predecessor bound $3(q-1)+e(q-1)<n$ when $q>1$ and the successor bound $3(q+1)+e(q+1)\ge n$ yield $q-1\le g(n)\le q$. The exact complement relation gives $a(n)=n+g(n)$. Therefore $d(n)=1$ exactly when $r\le e(q)$. An offset 1 gives X, offset 2 gives Y, and offset 0 gives three zeros.

The case $k=2$ is Y followed by the initial 1 of X. For $k\ge3$, set $j=k-3$ and $t=2j+1$, the odd rising phase in the previously certified wave. The $q$-positions in this gap begin at $u_t+1$, terminate at $v_{t+1}$ with only $r=1$ retained at the final position, and split into offset 1 for $\Delta_t$ positions, offset 2 for $u_{t+1}-v_t=3^{t+1}$ positions, then offset 1 for $\Delta_{t+1}$ positions (the last triple truncated to its initial 1). The existing closed forms $4\Delta_t+1=3^{t+1}$ and $4\Delta_{t+1}=3^{t+2}+1$ imply the displayed exponents. This is precisely the previously known EulerSolve gap identity, here derived via the existing certified general-$m$ phase variables.

## Machine verification

New files:
- `A394576GapCore.lean` (Std-only kernel proofs): exact count bridge, ceiling arithmetic, indexed phase-word theorem and exact word sum.
- `A394576Gap.lean`: imports the unchanged historical module and instantiates all hypotheses, using its existence/uniqueness, phase, and stable-block identities. The named headline declarations are `ForbiddenSumComplementary.a394576_gap_structure` and `ForbiddenSumComplementary.a394576_gap_count`.
- `verify_gap.py`: independent direct greedy generator for 1,000,000 terms, not using the wave recurrence; checks gaps $k=2,\dots,7$, a total of 398,568 gap positions, exact lengths and exact sums.

Actual compilation on December 24, 2026: Lean 4.33.1 and Mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474 from Formal Conjectures snapshot f606af160664c5a10952e9a957b100a1cd45bbeb (the same historical pin as the original CI). The three files compile without errors or warnings, and the audit reports only standard axioms; no `sorry`, `admit`, `native_decide`, or custom axioms.

Run from an environment with the exact pinned Mathlib and its dependencies compiled, setting LEAN_PATH to the current source directory and each dependency's .lake/build/lib/lean directory:
```sh
lean -o A394576GapCore.olean A394576GapCore.lean
lean -o ForbiddenSumComplementary.olean ForbiddenSumComplementary.lean
lean A394576Gap.lean
python3 verify_gap.py
```
The last two axiom audit declarations use only propext, Classical.choice and Quot.sound. The proof is scoped to the exact complementary pair corresponding to A394576, not a new proof of other OEIS conjectures.

## Submission boundary

This is a source-backed formalization of prior mathematics and a valid candidate for a minimal fixed-version proof link, subject to OEIS editorial rules and the contributor's own understanding. No automatic OEIS edit, comment, sequence creation, or external filing occurred. The current OEIS policy prohibits unapproved serial/automatic AI-assisted submissions or AI-generated editorial replies. The entry still labels the original statements as conjectures; any update must preserve source attribution, explain the prior proof and follow platform requirements.
