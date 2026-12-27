# Higher-moment cyclotomic congruences and parity-only marginal flatness at 3 and 5

**Ximing Wang — South China University of Technology.** December 24, 2026. Gemini1 Round 245, independently audited by Dot. **Unformalized (Lean pending).**

## Statement

Let a cyclic Weyl–Heisenberg SIC fiducial in odd dimension (d=m^2-1), (m\ge4) even, have the full projective parity symmetry (-I_d). After centering its displacement lift, write (P_d\psi=\epsilon\psi), where (\epsilon\in\{\pm1\}). For either (p=3,5) with (p\parallel d), let (r_0\in\{-1,1\}) satisfy (m\equiv r_0\pmod p). The marginal in the (p)-dimensional CRT factor equals
$$
\rho_p=\frac{m+(p-1)r_0}{pm}\Pi_p^+
+\frac{m-(p+1)r_0}{pm}\Pi_p^-,
$$
where the orthogonal projections have ranks ((p+1)/2,(p-1)/2). This is conditional on **full parity symmetry**, not a claim that every SIC possesses it.

At (d=35,m=6), the (5\times7) Schmidt rank is three and all three nonzero squared Schmidt values are (1/3). At (d=15,m=4), the (3\times5) Schmidt rank is two and both values are (1/2). The new scope removes the earlier alignment and larger stabilizer hypotheses, but does not prove full parity SIC existence, general SIC existence, or unrestricted stabilizer cyclicity.

## Proof

Use the centered lift and CRT Weyl-coordinate convention in the [preceding marginal integrality proof](../cyclotomic-parity-purity/). In a coprime decomposition (d=AB), rescale local phase coordinates by the invertible CRT factor. This changes the local labeling, not the Weyl basis or the count of parity-symmetric signs. Full parity makes every Weyl overlap real and the SIC condition gives nonidentity overlaps (\pm1/m). Thus
$$
\rho_A=(mI_A+S_A)/(Am),\qquad S_A=\sum_{u\ne0}s_A(u)D_u,\qquad s_A(-u)=s_A(u)\in\{\pm1\}.
$$
Write (T_A^{(j)}=\mathrm{Tr}(P_A S_A^j)), including (T_A^{(0)}=1), and (N_A^{(j)}(m)=\mathrm{Tr}(P_A(mI+S_A)^j)). Schmidt decomposition separately in the two local parity eigenspaces gives equality of signed moments up to the global parity sign, (\mathrm{Tr}(P_A\rho_A^j)=\epsilon\mathrm{Tr}(P_B\rho_B^j)). Their fields of definition are coprime cyclotomic fields; multiplying by (m^j) gives algebraic integers divided respectively by (A^j,B^j). Their intersection is rational and coprime denominators then force integers. Consequently (A^j\mid N_A^{(j)}(m)), and by induction the (T_A^{(j)}) themselves are integers.

For any integer (t), the binomial identity
$$
N_A^{(j)}(At+r_0)=\sum_{h=0}^j\binom jh(At)^hN_A^{(j-h)}(r_0)
$$
shows that if all lower-order divisibilities hold at (r_0), then the (j)-th congruence modulo (A^j) is independent of (t). This also proves by induction that actual SIC divisibilities at (m=At+r_0) imply those at (r_0), a detail needed for the reduction. The binomial identity is elementary; the contribution is its use with coprime signed-moment integrality.

For (p=3,5), enumerate exactly one sign per antipodal pair of nonzero points in (\mathbb F_p^2). With the Weyl multiplication cocycle expressed using a primitive (p)-th root ($\zeta$), the coefficient histogram for (T_p^{(j)}) counts signed products at the exponent (\sum_{a<b}\langle u_a,u_b\rangle), up to an invertible common phase multiplier. A histogram represents a rational number precisely when its coefficients at all nonzero exponents coincide, by the prime cyclotomic polynomial; then its value is the coefficient at 0 minus that common coefficient. Test the first three divisibilities at each (r_0=\pm1) and check the Weyl coefficients of (S_p^2+2r_0S_p-(p^2-1)I). The independently implemented [exact checker](verify.js) exhausts all 16 or 4,096 sign functions and checks every coefficient, not numerical approximations. For (p=3), 5 signs survive for each residue (orbit sizes 1,4). For (p=5), 832 have rational second moment; 79 signs per residue survive through quadratic divisibility, 19 through cubic, with orbit sizes 1,6,12. All survivors obey the indicated operator identity. This is a finite exhaustive lemma, sufficient for all dimensions whose indicated prime factor is simple.

Hence (U=(I+r_0 S_p)/p) is Hermitian and (U^2=I), with trace 1 because each nonidentity Weyl operator has zero trace. Its positive/negative multiplicities are therefore ((p+1)/2,(p-1)/2). Substituting (S_p=r_0(pU-I)) into the marginal proves the result. For (m=4), (r_0=+1) at 3 and (-1) at 5; for (m=6,p=5), (r_0=+1). The displayed eigenvalues give the claimed ranks and maximal entanglement. The support conditions imply respectively the local involutions act as (+1,-1) (d=15) and (+1) on the 5-factor (d=35). These involutions are not asserted to be Clifford operators.

## Priority and scope

Appleby, Bengtsson, Dumitru and Flammia [arXiv:1707.09911](https://arxiv.org/abs/1707.09911) prove maximal entanglement for aligned SICs; later [arXiv:1905.09737](https://arxiv.org/abs/1905.09737) develops the analogous even-dimensional alignment theory. The rank/entanglement formulas in those aligned settings are credited. The present result applies under full parity alone, and additionally forces two spectral values for every (3\parallel d) or (5\parallel d) in the stated square-discriminant class. Earlier R242–244 signed moment integrality and finite stabilizer-specific sign tests are credited. Targeted search did not find an equal parity-only result; priority remains provisional. The method uses finite exact enumeration and complete analytic deduction. No Lean or external acceptance is claimed.

This independently checked mathematical source and exact verifier preserve the supported result. Original manuscript attribution: Ximing Wang. AI assistance: Gemini research and Dot proof review, corrections and verification; no original-script replay or new typesetting claimed in this version.
