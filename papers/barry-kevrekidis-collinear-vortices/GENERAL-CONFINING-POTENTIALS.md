# Extension of Conjecture 4.5 to non-quadratic confining potentials

2026-12-02. Mathematical corollary of the verified force-antimonotonicity framework; not yet Lean formalized or independently priority-checked. The extension concerns the real ordered equilibrium system, not the full two-dimensional dynamics or the Gross-Pitaevskii PDE.

## Theorem

Fix N>=2 and let C={x in R^N: x_1<...<x_N}. Set

    V(x)=sum_{i<j} (-1)^(j-i) log(x_j-x_i).

For each i let U_i:R->R be a continuously differentiable, strictly convex, coercive function (U_i(t)->+infinity as |t|->infinity). Then

    E(x)=V(x)+sum_i U_i(x_i)

has a unique global minimizer x* in C. It is the unique solution in C to

    U_i'(x_i)=sum_{j!=i} (-1)^(j-i)/(x_j-x_i)  for every i.

If U_{N+1-i}(-t)=U_i(t) for all i,t, then x* is reflection-symmetric. In particular this applies to a common even strictly convex coercive trap, including positive quartic traps.

## Proof

On C the gradient of V equals -F, where F is the actual alternating reciprocal force. The unconditional theorem [force_antimonotone](real-lean/Main.lean) asserts (x-y) dot (F(x)-F(y))<=0. Thus the gradient of V is monotone on the convex open chamber C, and V is convex. The sum of the strictly convex coordinate potentials is strictly convex, so E is strictly convex.

The paired-log estimate from the original manuscript gives V(x)>=-floor(N/2) log(x_N-x_1). Each convex coercive U_i admits a bound U_i(t)>=a_i|t|-b_i with a_i>0: choose sufficiently large positive and negative endpoints where U_i exceeds U_i(0) and use monotonicity of secant slopes outside the resulting compact interval. Since N is finite, one may take a common a>0 and a finite total b. With R=max_i|x_i|, the preceding bounds imply for R>=1

    E(x)>= a R-b-floor(N/2) log(2R) -> +infinity.

The uniform collision bound of [the alternative proof](ALTERNATIVE-PROOF.md) gives on every bounded chamber subset

    V(x)>=-log(g_i)-(N-2) B,  g_i=x_{i+1}-x_i,

where B>=0 and B>=log(x_N-x_1) can be fixed uniformly on that bounded subset. Since the U_i are bounded below on a compact coordinate interval, every bounded sublevel has gaps uniformly bounded away from zero. Thus a nonempty sublevel of E is compact in R^N and lies entirely in C. By continuity E attains its global minimum there.

The minimizer is interior to C and satisfies grad E=0, the displayed equations. Strict convexity makes the minimizer unique and any stationary point a global minimizer. Reflection x_i -> -x_{N+1-i} preserves C and V; under the stated condition it also preserves the sum of the U_i. Uniqueness then gives symmetry.

## Quantitative response to external forcing

Suppose instead that the U_i are uniformly mu-strongly convex for a common mu>0. For arbitrary b in R^N consider E_b(x)=E(x)-b dot x. Each tilted U_i(t)-b_i t is still coercive and strictly convex, so there is a unique equilibrium x(b). Write A(x)=grad E(x). Strong convexity of the U_i and monotonicity of grad V give

    (A(x)-A(y)) dot (x-y) >= mu ||x-y||^2.

At the equilibria A(x(b))=b and A(x(c))=c. Applying Cauchy-Schwarz yields the global stability estimate

    ||x(b)-x(c)|| <= ||b-c||/mu.

Thus the actual ordered equilibrium map is globally single-valued and Lipschitz in arbitrary applied linear forces, without restricting the forcing direction. For the original unit harmonic trap mu=1. This is a corollary of the real-model monotonicity result; the new general-potential existence and response theorem has not been checked in Lean.
