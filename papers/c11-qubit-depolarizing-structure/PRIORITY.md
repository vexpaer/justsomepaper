# Priority review — C11 qubit depolarizing-channel structures

## Verdict

- **Mathematics: 🟡 provisional first**, restricted to the all-\(n\) repetition-code Pauli-weight/phase-parity identities in Theorem 3.
- **Lean: 🟡 provisional first**, restricted to the recurrence-based parity package and the accompanying scalar arithmetic.
- **Official C11: not solved.** The quantum capacity and exact positivity threshold remain open.

## Mathematical prior work

The following parts are established results and receive no mathematical-priority claim:

- The qubit Pauli twirl and affine depolarizing-channel formula are standard quantum-information identities; see M. M. Wilde, *Quantum Information Theory*, 2nd ed. (2017), Chapter 4, and the [QICLean Weyl-twirl formalization](https://github.com/LionSR/QICLean/blob/main/QICLean/Channel/Twirl/WeylTwirl.lean).
- The qubit depolarizing channel is antidegradable for total nonidentity Pauli probability \(q\geq1/4\); the entanglement-breaking/PPT threshold is \(q\geq1/2\). The [OQP C11 literature review](https://openquantumproblems.com/p/C11) records the antidegradability interval and the continuing gap in the exact threshold.
- The 1996–2026 capacity-threshold ladder is compiled from the cited prior literature and OQP's C11 references; its integer ordering certificate is not a new capacity result.

The provisional candidate is the exact all-\(n\) identity for the weighted Pauli-string sums. For any fixed set of \(k\geq1\) bit-flip positions, swapping X and Y at one selected position is a weight-preserving involution that flips the parity of the number of Y/Z phase errors. Hence the even and odd sums agree. At \(k=0\), their difference is \((p_0-p)^n\). Summing over the \(\binom nk\) bit-flip supports gives the total weight
\[
\binom nk(p_0+p)^{n-k}(2p)^k.
\]
Targeted searches for the exact parity-sum statement and equivalent phrasing did not locate an earlier source. The identity is elementary and follows from the standard independent Pauli-error model, so priority is deliberately provisional and limited to this explicit general formulation. It does not improve a quantum-capacity lower bound.

## Lean prior work and scope

Existing Lean projects already cover substantial adjacent infrastructure:

- [QICLean](https://github.com/LionSR/QICLean) formalizes quantum channels in Kraus/Choi/Stinespring representations, entanglement theory, partial transpose and Weyl twirls. Relevant files include [WeylTwirl.lean](https://github.com/LionSR/QICLean/blob/main/QICLean/Channel/Twirl/WeylTwirl.lean), [JamiolkowskiSpectrum.lean](https://github.com/LionSR/QICLean/blob/main/QICLean/Channel/Choi/JamiolkowskiSpectrum.lean), and [EntanglementBreaking.lean](https://github.com/LionSR/QICLean/blob/main/QICLean/Channel/Entanglement/EntanglementBreaking.lean).
- [Physlib](https://github.com/leanprover-community/physlib) contains general CPTP, degradability and antidegradability interfaces, along with qubit Pauli gates.
- [Lean-QuantumInfo](https://github.com/Timeroot/Lean-QuantumInfo) contains general finite-dimensional quantum information and quantum-capacity developments.

Targeted code searches did not locate the same all-n repEven/repOdd parity recurrence or this exact combined C11 package. The claim is limited to this package; no first-ever claim is made for Pauli twirling, Choi theory, quantum channels, or antidegradability.

The formalization limitation is material: depolLam, ptSymEig and ptAntiEig are integer scalar definitions. The Lean file proves arithmetic equivalences involving those scalars, but does not construct the Choi matrix, diagonalize its partial transpose, define a Bužek–Hillery cloning map, or prove channel antidegradability. The recurrence-based parity identities are formalized for the recursively defined weighted sums; the Python script checks their agreement with explicit Pauli-string enumeration for \(n=1,\ldots,6\).

## Official problem status

The [official C11 entry](https://openquantumproblems.com/p/C11) still states that the capacity and q* remain open. This artifact is a scoped algebraic/formalization contribution only.
