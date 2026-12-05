# Priority assessment — 2026-12-05

**Mathematics: not a first complete solution. Lean: provisional first scoped package.**

- [MO 469031](https://mathoverflow.net/questions/469031/isbell-duality-for-monoids-and-groups), April 14, 2024: Steinberg already stated the idempotent principal-ideal result. [Avery–Leinster (2021), Example 6.5](https://arxiv.org/abs/2102.08290) covers groups including the C2 exception.
- [Normak (1992), The Structure of Morita Dual Monoids](https://geodesic.mathdoc.fr/item/SF_1992__45_3_135183/), Corollary 3.2 and Proposition 4.2, covers finite monogenic nilpotent monoids and their locally cyclic reflexive acts, including all principal ideals. This also covers the reflexive nonempty S2-acts. [Full text](https://www.academia.edu/19557175/The_structure_of_morita_dual_monoids).
- Kilp–Knauer, On Torsionless and Dense Acts, Semigroup Forum 63 (2001), 396–414; [On Cogenerating and Finitely Cogenerated S-acts](https://www.academia.edu/105147365/On_Cogenerating_and_Finitely_cogenerated_S_acts) explicitly relates torsionlessness to cogeneration by the regular act.
- The specific S2 Eilenberg–Moore classification and zero detection criteria have not been established as novel; the original general questions are not exhaustively resolved. The original manuscript is preserved as historical source, with its priority and complete-resolution wording superseded by this note.
- Searches for MO469031 and Isbell conjugacy in GitHub did not reveal an equivalent Lean package. GAP code exists, but is not Lean. Priority is provisional, not a global certificate. Gemini reports Lean 4.36.0, 14/14 jobs, 0 sorry, 36 theorems, standard axioms only. Source signatures inspected; collection CI replay separate.
