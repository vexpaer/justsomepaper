# Exact scope and certificate audit

## Universal scope

The pinned through-140 predecessor proves 141 ≤ R16 ≤ 145. The present size-141 residual ledger has **90** tuples: 25 prior closures, 15 six-variable-link closures, 9 seven-variable-link closures, 18 higher-variable closures, and **23 unresolved**. The exact tuples and rank inequalities are in audit.log and certificates.zip/closure.log. The two exceptional higher-variable tuples are (t,v,b)=(32,9,5) and (43,9,7). No universal size-141 conclusion is made.

## Executed evidence

- Exact separated-factor and product-pencil feasibility audit: 7,220,499 integer assignments. The B44 net's fixed-point omissions have at most two variables and constant common factors; its product obstruction passes.
- Fixed masks at t=29,30,31,34,35,36,37: 98 masks, 51,522,584 deletion nodes, 200 independently reversed direct ranks, all pass. Only the specified masks are claimed where the corresponding whole tuple is not closed.
- Size 141, b=7,t=26: 42,036 masks, 714,308,488 deletion nodes, 208,544,317 rank-certified branches, 3,183 direct checks, no failures.
- Size 144, t=26: b=6 and b=7, respectively 13,049 and 42,036 masks, 367,203,921 and 1,183,009,842 deletion nodes, 112,798,842 and 363,384,544 certificate branches, 1,722 and 5,547 independent direct comparisons; all 115+386 deficient modular leaves are certified by direct rank in prime 1000033.
- Near-balanced t=47,size=144: 40,460 link masks, 343,979,434 compatible configurations, 343,979,073 full first-prime ranks, 361 first-prime rank-30 leaves, 5,611 independent direct checks, 361 opposite-prime full ranks. The row-removal identity is exact; every new row relation is verified by multiplication before reuse. At size 142 both direct and small-relation rank algorithms independently pass all 2,131,570 compatible configurations, with identical counts. At size 141 the 40,460 balanced masks pass directly. The size-144 t=48 balanced case has 29,552 masks, all directly verified.
- All rank successes are nonzero polynomial-minor certificates over characteristic zero. No inference from numerical sampling. The graph orbit enumeration preserves variable relabeling; compatible A/D deletions are enumerated exactly.

certificates.zip contains standalone replay sources and input tables and the full deterministic logs. Compile with C++20 and Python 3. Each constituent run was executed to completion; replaying them together requires substantial compute. All first-prime terminal failures in the admitted parameter pairs received opposite-prime direct certificates; no failing leaf is hidden.

PDF compiled and checked separately. No Lean, external peer review, or definitive global priority claim.
