# Priority and prior-work assessment

**Assessment date:** 2026-12-06  
**Mathematical priority:** 🟡 provisional first complete resolution of Conjecture 1.14  
**Lean priority:** 🟡 provisional first Lean 4 formalization located in the targeted search

## Primary source

Florian Münkel, Lerna Pehlivan and Kenneth S. Williams, “Arithmetic Properties of the Ternary Quadratic Form \(3x^2+6y^2+14z^2+4yz+2zx+2xy\),” *INTEGERS* 22 (2022), #A70.

- Official article PDF: https://math.colgate.edu/~integers/w70/w70.pdf
- Journal volume page: https://math.colgate.edu/~integers/vol22.html
- The article's p. 12, Conjecture 1.14, states the two representation-count identities and says they were numerically verified for \(n<3\cdot10^6\). It is explicitly presented as a conjecture.
- The source article's institutional publication record identifies the same 2022 publication: https://research.utwente.nl/en/publications/arithmetic-properties-of-the-ternary-quadratic-form-3x26y214z24yz/

## What is prior

1. **Theorem 1.3:** the source article already proves \(r(f;n)+r(g;n)=r(k;n)\) for \(n\equiv3\pmod4\).
2. **Theorem 1.4:** the source article already proves \(r(f;n)=r(g;n)\) for \(n\not\equiv3\pmod4\). Its Section 4 gives the explicit even-\(n\) bijection
   \[
   (x,y,z)\mapsto(y+z,x/2-z,-x/2-z),
   \]
   which is exactly \(L_g^{-1}\circ L_f\). For \(n\equiv1\pmod4\), the source proves both representation counts vanish.
3. **The inverse \(L_f^{-1}\):** the source article's equation (1.12), p. 9, already uses the same inverse coordinates when constructing representations by \(f\).

These results are not claimed as new mathematics here. The current formalization's proofs of Theorem 1.3's sum identity and Theorem 1.4 are formal verifications/repackagings of prior results.

## New contribution claimed

The paper proves the previously stated Conjecture 1.14. Its essential new counting step is the involution \((x,y,z)\mapsto(-x,y,z)\), which pairs the two modulo-four subclasses of odd-coordinate representations of \(k\), proving that \(r_1(k;n)\) is even and that
\[
r(f;n)=\tfrac12r_1(k;n)+r_2(k;n).
\]
The second equality in Conjecture 1.14 follows from this first equality and the already-known Theorem 1.3. The manuscript also supplies a direct \(L_g\)-lattice proof of the second equality.

## Search performed

As of 2026-12-06, the targeted public search covered:

- Exact title, exact “Conjecture 1.14” wording, the three quadratic forms, and the \(r_1,r_2,r_3\) identity.
- The original journal PDF and journal volume page.
- Institutional publication records and the authors' publication listings.
- Global GitHub code search for “Conjecture 1.14”, “Munkel Pehlivan Williams”, and the ternary-form coefficients.
- The vexpaer/justsomepaper default branch and release catalogue before this commit.

No later public proof of Conjecture 1.14 and no equivalent public Lean formalization were located in this targeted search. Search evidence is not an exhaustive MathSciNet/zbMATH/Scopus review and is not external priority certification; the two priority labels therefore remain provisional.

## Evidence links

- Source article, including Conjecture 1.14 and the earlier theorems: https://math.colgate.edu/~integers/w70/w70.pdf
- Journal listing: https://math.colgate.edu/~integers/vol22.html
- Institutional record: https://research.utwente.nl/en/publications/arithmetic-properties-of-the-ternary-quadratic-form-3x26y214z24yz/
- Global GitHub search: https://github.com/search?q=%22Munkel+Pehlivan+Williams%22&type=code
- This repository's paper package: https://github.com/vexpaer/justsomepaper/tree/main/papers/munkel-pehlivan-williams-conjecture-1-14
