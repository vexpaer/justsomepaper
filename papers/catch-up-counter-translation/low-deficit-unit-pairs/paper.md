# Low-deficit bounds for two and three unit pairs

**Ximing Wang, South China University of Technology**  
December 26, 2026

Write V(B,d) for the optimal final score margin of the player to move at the start of a turn while behind by d≥0. A turn consumes at least one positive integer and continues only while behind. Equality ends the turn. If B is empty then V(∅,d)=−d. If the sum of B is smaller than d, the mover takes everything and the margin is sum(B)−d. Otherwise

V(B,d) = max_C −V(B\C,sum(C)−d),

where C ranges over nonempty subsets with sum(C)≥d and sum(C)−max(C)<d, except that at d=0 C must be a singleton. Indeed a legal order exists exactly when leaving the largest element last does not reach the deficit before that element. This recurrence is exact by induction on |B|.

## 1. Two pairs at tie

Let a≥1 and b≥a+2, and B={a,a+1,b,b+1}. Then V(B,0)=0.

For defense, if the opener picks a lower pair member, the opponent replies its upper partner and leaves the other pair with deficit 1. On a pair {u,u+1} at deficit 1, the opener's optimum is zero (upper first permits lower to tie; lower first gives opponent +2). If the opener picks an upper endpoint, the defender takes its lower partner, remains behind by 1, and then takes the upper endpoint of the other pair. The opener receives exactly the final lower endpoint as deficit, yielding zero.

For nonloss, if b>2a, open a. The opponent must pick one of a+1,b,b+1. For the first two replies take b+1 and tie after the last pick; for b+1 take a+1 and then b, yielding +2a. The latter is legal because a+1<b+1−a. If b≤2a, open b+1. Each remaining singleton is too small and each pair sums to at least b+1, so the opponent picks exactly two. If these are {a,a+1}, the final margin is 2(b−a)>0; if {b,a+1}, it is zero; if {b,a}, it is 2. This proves both inequalities.

## 2. Three pairs at deficit one

Let 1≤a, b≥a+2, c≥b+2. For B={a,a+1,b,b+1,c,c+1}, V(B,1)≤0.

If a≥3, the opener takes exactly one element. Opponent replies by its partner; after an upper opening the remaining two pairs have deficit zero (Section 1); after a lower opening deficit two. The paired-response lemma from the preceding three-quarter asymptotic deficit theorem gives nonloss to the defender in the latter case: for two unit pairs, G=2, minimum gap 1 and minimum element ≥3, so 2≤d=2≤minimum−1. Thus all replies defend.

For a=1 or 2 we prove a finite exact reduction independent of any bound on b,c.

At every legal play node every comparison of a player's running score with the other player's running score, including all terminal payoff signs, has the form i b+j c+k, with integers |i|,|j|≤2, |k|≤8. Indeed each original element has coefficient −1,0,or 1 depending on its allocation or omission; the two b-dependent elements contribute at most 2b, the two c-dependent elements at most 2c. Constants consist of the two fixed elements, the +1 in b+1 and c+1, and initial deficit 1: absolute value at most 2a+4≤8. The same holds for the domain comparison c−b−2. Signs of these linear forms determine legality of every turn and sign of every terminal margin, hence determine the win/draw/loss optimal outcome by finite backward induction.

Fix b. A form with j≠0 changes sign only at c=−(ib+k)/j, a root of slope −i/j and intercept −k/j. Every root is ≤2b+8. For b≤42 and c≥b+2 it therefore suffices to check integers c through 2b+10 inclusive since beyond that all signs are constant.

For b>42, choose b0=41 if b odd, 42 if even. Distinct root slopes differ by at least 1/2. At every b≥41, roots of distinct slopes are separated by at least b/2−16>4, and their ordering is independent of b. Roots of equal slope move together; since b−b0 is even and denominators divide 2, their displacement is an integer, so their equality, order, integrality and the existence of interior integers are unchanged. Thus the complete ordered collection of root points and open intervals has precisely the same integer realizability at b0 as at b. Forms with j=0 and i≠0 have constant sign for b≥41, because |k|≤8; constant forms are unchanged. The included domain test c−b−2 guarantees representatives obey c≥b0+2. Every integer c in the target domain therefore has a representative integer c0 with b0+2≤c0≤2b0+10 and the same sign vector across all comparison forms. The game outcome sign is identical at the representative.

It remains only to evaluate a∈{1,2}, a+2≤b≤42, b+2≤c≤2b+10. The attached independent exact whole-turn verifier proves V≤0 for all 2,508 representatives. This finite certificate covers all b,c by the sign-cell argument, not an extrapolation of finite testing.

## 3. Brown-complete non-Lipschitz example

The sorted set S={1,...,10,12} satisfies the Brown complete sequence criterion: first element 1 and each later element at most one plus the sum of the earlier elements, hence every integer subset sum from zero to 67 occurs. Exact recurrence yields V(S,24)=1 and V(S,25)=4. This disproves the proposed bound |V(S,d+1)−V(S,d)|≤1 even for Brown-complete sets. The verifier evaluates both integer values without floating point.

## Scope

The general original even-triangular-sum tied-start conjecture and the all-N seventh reply remain open. The arbitrary even number of pairs at deficit zero has not been proved here; consequently the otherwise valid paired-copycat conditional induction is not elevated to a general theorem. Gemini2 v33 supplied the two-pair proof, the shifted three-pair bound and the Brown-complete example; the independent sign-cell certificate removes its minimum-element restriction. AI assistance acknowledged.
