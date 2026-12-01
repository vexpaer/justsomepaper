# An alternative finite proof of all-dimensional force antimonotonicity

2026-12-01. Supplementary mathematical proof; Lean completion in progress. This avoids determinant differentiation entirely. It proves the force inequality needed for Conjecture 4.5, not Conjecture 4.6.

Let positions be strictly ordered and write s_i=(-1)^i. For a real list a on a contiguous block of length m, and a level t, put b_i=1 if a_i>t and 0 otherwise. Set Z=Σ_{b_i=0}(-1)^i, using block-local indices. The alternating directed cut

    C(b)=Σ_{i<j,b_i=0,b_j=1} (-1)^(j-i+1)

is exactly (Z²+Z)/2 when m is even and (Z²-Z)/2 when m is odd. Both are nonnegative since Z is an integer. This follows by induction on the block length: prepending a 1 negates Z and leaves C unchanged; prepending a 0 changes Z to 1-Z and adds the alternating sum of the 1-bits of the old block. The latter sum is (m mod 2)-Z. This proves both parity formulas. See Cuts.lean.

For arbitrary real a, decompose each positive difference (a_j-a_i)_+ into the sum of lengths of elementary level intervals (between successive distinct a-values) whose lower endpoint t satisfies a_i≤t<a_j. Therefore on any contiguous block the alternating sum of positive differences is nonnegative: it is a nonnegative combination of directed cuts. This statement also applies to -a.

Now fix ordered positions y. For i<j let w_ij=1/(y_j-y_i). With w outside the left/right boundary interpreted as zero, define

    c_ab = w_ab - w_(a-1,b) - w_(a,b+1) + w_(a-1,b+1),   a<b.

All c_ab≥0. At interior endpoints this is the mixed difference of 1/d, namely p*(1/[d(d+p)]-1/[(d+q)(d+p+q)]) with d>0, p,q>0. At boundaries it reduces to a first reciprocal difference or a positive reciprocal. Telescoping over a≤i and b≥j gives w_ij=Σ c_ab. Consequently

    Σ_{i<j} (-1)^(j-i+1) w_ij (a_j-a_i)_+ ≥ 0.

Indeed expand each w_ij into block weights and apply the directed-cut bound on each block. This is a finite identity.

Let x also be strictly ordered. The ratios r_ij=(x_j-x_i)/(y_j-y_i) are all positive. Substituting a_i=x_i-t*y_i proves nonnegativity of the signed sum of (r_ij-t)_+ for every real t. Substituting -a gives the same for (t-r_ij)_+. Now take f(r)=r+1/r-2. This is convex on (0,∞), with f(1)=0 and a minimum at 1. On the finite set of ratios, insert 1 into the sorted knots and linearly interpolate f. On the right of 1 the successive secant slopes are nonnegative and nondecreasing, so the interpolant is a nonnegative combination of right hinges (r-t)_+ with t≥1. On the left it is a nonnegative combination of left hinges (t-r)_+ with t≤1 (read the slopes in reverse). The interpolant agrees with f at all ratios. Hence

    Σ_{i<j} (-1)^(j-i+1) f(r_ij) ≥ 0.

For the concrete force F_i(x)=Σ_{j≠i} s_i s_j/(x_j-x_i), pairing (i,j) with (j,i) yields

    Σ_i (x_i-y_i)(F_i(x)-F_i(y))
      = Σ_{i<j} s_i s_j ((x_j-x_i)-(y_j-y_i))² /
                          ((x_j-x_i)(y_j-y_i))
      = -Σ_{i<j} (-1)^(j-i+1) f(r_ij) ≤ 0.

Thus the concrete force is antimonotone on the entire ordered chamber, and two equilibria x,y must coincide because their left-hand side equals Σ_i (x_i-y_i)². No differentiability or matrix factorization is needed in this uniqueness proof.

The same hinge argument proves the positive semidefinite Hessian quadratic form: substitute arbitrary real v for x in the hinge arguments and take f(r)=r² on all real slopes r=(v_j-v_i)/(y_j-y_i).

## Independent collision barrier

For N=n+2, let g_j=x_(j+1)-x_j and B≥max(0, log diameter). Pairing consecutive logarithms in row j<n gives the bound R_j≥log(g_j+g_(j+1))-log(g_j)-B≥log(g_(j+1))-log(g_j)-B; also R_j≥-B. The last row R_n=-log(g_n). Summing the first bound from any i to n-1 and the second before i proves

    V(x) ≥ -log(g_i) - n B.

On any bounded ordered chamber this diverges whenever any gap tends to zero. The manuscript's compactness proof can therefore use a single explicit uniform gap bound instead of collision-cluster limits. See Boundary.lean.

## Formalization status

Cuts.lean proves the directed-cut formula and reciprocal mixed difference; the finite level decomposition, block telescoping, piecewise-linear hinge representation, and assembly into unconditional force antimonotonicity remain to be formalized. Boundary.lean proves the collision estimate in row representation. Energy.lean contains the actual directional derivative and stationarity bridge; the equivalence of the row and symmetric double-sum potentials and compact minimizer construction remain to be formalized. CI must confirm all new declarations before claiming a verified result. The original conjecture's full Lean proof is not yet claimed.
