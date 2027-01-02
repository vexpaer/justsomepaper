# Exact certificate audit

Pinned input: main 127d067d5cbb6444688128ab415841ba156bb991 and residual-142 commit 50c0a3766c134142f4b68a69b30d20c9b82b501c. The archive contains the immutable inherited two-prime rank tables and ledger, new six-variable reduction, independently ordered profile enumeration, and exact cubic quotient audit.

Fresh extraction and reproduction via unzip certificates.zip followed by bash cert/reproduce.sh passed:

```text
full pair 44 A rank12 98 B four-jet lower 33 B with 12 values 44
full pair 45 A rank12 97 B four-jet lower 33 B with 12 values 45
NEW TWO FULL TUPLES: (44,9,8),(45,9,8); CUMULATIVE 106/111; FIVE REMAIN
prime 1000003 base rank 30
zeros 0 max rank1 flat 1 [7] max rank2 flat 2 [7, 11]
independent reverse rank triples 27720
prime 1000033 base rank 30
zeros 0 max rank1 flat 1 [7] max rank2 flat 2 [7, 11]
independent reverse rank triples 27720
t 44 b8 missing-pair profiles 141907 hier 141856 corner 51 hold 0 alloc 6686
t 45 b8 missing-pair profiles 109427 hier 109424 corner 3 hold 0 alloc 108
NINE-VARIABLE EIGHT-LINK TUPLES 44 AND 45 PASS
```

The profile enumeration uses either order of the missing pair and imposes the full support of the bottom two sections, nesting, all minimum incidences and the necessary six-base incidence capacity. Every rejected feasible profile has a certified sufficient rank chart. No unresolved profile counted. The two exact cubic computations use different integer points, rank-one and rank-two span census plus all 27,720 reverse-eliminated triple ranks in each field. The source-rank bound for A is inherited, with applicability and sizes checked explicitly. A nonzero modular minor implies a characteristic-zero generic lower bound. The cumulative ledger adds exactly the two tuples, not a new project or exact R16. Internal mathematical and reproducibility audit only; priority, Lean and external peer review remain distinct.
