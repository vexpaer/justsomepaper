# Capacity nine: the exact formula and its residue correction

For the consecutive crossing times of the [main paper](bridge_torch_capacity.tex), for every integer $n\ge45$ with $n\equiv9\pmod{18}$,
$$
T_9(n)=\frac{n^2+18n-135}{18}+1 .
$$
The main paper identified positive slack for a forward move with maximum 27. A schedule need not contain such a move in general. The argument below shows that it must contain one **if the old lower bound is attained**, which is enough for the result. This note uses the local dual inequalities and block construction proved in the main paper. The lower bound is formalized in Lean as `c9_residue9_lower_schedule`.

## Lower bound

Write $w_i=\tilde d_9(i)$ for the integer-scaled weights in the paper. Then $w_i\ge-63$, and $18i+w_i=0$ exactly for $i=1,2,3$. The return slack of a move of size $r$ and maximum $m$ is at least
$$
(81-63)(r-1)+18m+w_m.
$$
Thus zero return slack forces a singleton return by one of $1,2,3$. The forward slack for a set $A$ of size $r$ and maximum $m$ is $18m-81(r-1)-\sum_{i\in A}w_i$. By the parity identities and the weight prefix sum, the total slack is $18(T-V_9(n))$ for a schedule of cost $T$, where $V_9(n)=(n^2+18n-135)/18$. All local slacks are nonnegative.

Suppose the schedule attains $V_9(n)$. Every move then has zero slack, and every person numbered at least 4 belongs to exactly one forward move. For $m\ge36$, the eight strictly best weights among the candidates below $m$ constitute the set $\{m-8,\ldots,m-1\}$: they lie on the strictly increasing linear tail $w_i=2i-64$ and dominate the earlier weights. Adding any person below $m$ increases $81(r-1)+\sum_{i\in A}w_i$ by at least 18. Consequently its unique maximizer over forward sets with maximum $m$ is the full consecutive block of nine people ending at $m$. Its score is
$$
81\cdot 8+\sum_{j=0}^{8}(2(m-j)-64)=18m,
$$
so that block is the only zero-slack possibility. Starting at $m=n$, remove these forced blocks from the partition of people numbered at least 4. As $9\mid n$, successive maxima are $n,n-9,\ldots,36,27$. Already removed people cannot recur in a forward move. Thus 27 must be the maximum of its own forward move. But at 27 the top eight weights below the maximum are $-12,-14,-18,-18,-18,-27,-27,-27$. Adding all eight gives the upper score $648-10-12-14-54-81=477<486$. This contradicts zero slack.

Since $V_9(n)$ is an integer in this residue class, the minimum is at least $V_9(n)+1$.

## Upper bound

For $n=45$, use the following eleven moves (odd moves go right, even moves return):
```
{1,2,12..18}, {1}, {19..27}, {2}, {1..5}, {1},
{28..36}, {2}, {37..45}, {3}, {1,2,3,6..11}.
```
The respective costs are $18,1,27,2,5,1,36,2,45,3,11$, totaling $151=V_9(45)+1$. The paper's six-move block construction increases $n$ by 18 at additional cost $2n$, with $n$ the new size. Since $V_9(n)-V_9(n-18)=2n$, this proves the upper bound throughout the stated residue class. The argument does not determine the small case $n=27$.


## All residues for $n\ge40$

The full formula is
$$
T_9(n)=\left\lceil\frac{n^2+18n-135}{18}\right\rceil+\mathbf 1_{n\equiv9\pmod{18}}.
$$
In the other 17 residues, the universal ceiling already gives the matching lower bound. For the upper bounds, the Lean module checks one full period of explicit, legal schedules (`baseMoves_c9`, $40\le n\le57$), with costs
$$
122,127,133,139,145,151,157,163,169,175,182,188,195,202,209,216,223,230 .
$$
Both the ceiling and the schedule construction increase the cost by $2n$ under the step from $n-18$ to $n$, while the residue correction is unchanged. This yields the formula for every $n\ge40$ and the exact recurrence from $n=58$. The main Lean declarations are `bridge_torch_c9`, `bridge_torch_c9_closed_form`, and `bridge_torch_c9_period18`.
