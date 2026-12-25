# A124302: explicit canonical partition interpretation and refined support counts

**Ximing Wang.** This note is a combinatorial corollary of the existing single-cycle support characterization in [the manuscript](manuscript.tex), Theorem “Exact Single-Cycle Support and OEIS A124302.” It prepares independent evidence for the existing entry, not a new OEIS sequence, new claim of the known formula, or an editorial submission. [OEIS A124302](https://oeis.org/A124302) has offset 0; its known formula is a(0)=1, a(j)=(3^(j−1)+1)/2 for j≥1.

## Correct index and explicit bijection

For n≥2 write m=n−2. The manuscript's support theorem identifies the distinct monomials of the single n-cycle signed sum with words w in {R,E,N}^m such that either all letters are R or the rightmost non-R letter is E. The two mandatory endpoint values (1 in RLMv and n in EXCv) are fixed.

Take the set {0,1,…,m}. Put 0 and every R-position in one block. Put the E-positions in a second block and the N-positions in a third block, omitting empty blocks. Conversely, in any partition into at most three blocks designate the block containing 0 as R. If other blocks exist, designate the block that contains the largest remaining element as E and the possible last block as N. These two operations are inverses, including the all-R case. Thus the support monomials of single n-cycles are in canonical bijection with partitions of a set of size n−1 into at most three nonempty blocks. **The precise OEIS index is A124302(n−1), not n−2** (n−2 is the manuscript's internal word-length index).

This directly connects the proven support characterization with the existing entry's primary interpretation. The original Alexandersson–Getachew Kebede observation (2023, p. 411), OEIS's established closed formula (2006) and Stirling-number row-sum identity are credited.

## Refinement by interior-letter counts

Put r=#R, e=#E, z=#N, with r+e+z=m. For equal word length, the number of support monomials of a given triple is

    B_m(r,e,z) = 1                          if r=m, e=z=0;
                 binom(m,r) binom(e+z−1,z) if e≥1;
                 0                          otherwise.

Choose the r R-positions first. Among the remaining e+z positions the last one is forced to be E; any z of the other positions may be N. The formula therefore counts each admissible word exactly once. The refined generating polynomial, recording interior counts only, is

    P_m(X,Y,Z) = X^m + Y sum_{j=0}^{m−1} (X+Y+Z)^j X^(m−1−j),

or equivalently

    (Y+Z) P_m(X,Y,Z) = Z X^m + Y (X+Y+Z)^m.

The full support counting polynomial by total set cardinalities is XY P_m(X,Y,1), since value 1 always belongs to RLMv and value n always belongs to EXCv. This polynomial counts *distinct* support monomials, not coefficient multiplicities or permutations.

The numbers with one, two, and three partition blocks are respectively 1, 2^m−1, and (3^m+1)/2−2^m. Summing their block-count refinement recovers the known A124302 value. Moreover, for m≥1, the total interior R count over all admissible words is m(3^(m−1)+1)/2 (delete any marked R-position); the total E−N count is (3^m−1)/2 (the last non-R letter is E and the other positions pair symmetrically). The total E+N count is m3^(m−1). All these are direct consequences of the same exact bijection, without claiming priority over known partition statistics.

## Reproducibility and scope

[verify_support_refinement.py](verify_support_refinement.py) independently enumerates every single cycle from n=2 through n=10, uses the actual RLMv and EXCv statistics, deduplicates words, and compares each refined count with the formula. It also independently computes the word distributions by a three-state automaton through length 40, and compares Stirling-number recurrences and all three block-count refinements. Actual replay: 409,113 cycles, 4,925 distinct support words, 41 exact multivariate DP rows, all PASS. The live OEIS b-file was downloaded and separately checked (1,001 rows, indices 0 through 1000) using the recurrence and closed expression; all matched.

To repeat the local independent checks, run `python3 verify_support_refinement.py`. To compare the official data, download the public `b124302.txt` from [OEIS](https://oeis.org/A124302/b124302.txt) and pass its path as the optional argument. The external b-file is not copied into this repository. The general single-cycle support result has existing Lean source and historical successful repository CI; the new canonical bijection/refinement here is a mathematical corollary with integer replay and has **not** separately been formalized. It is not an OEIS-ready AI-generated comment, a new submission, or a claim of new formula priority.
