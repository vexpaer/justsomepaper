# Priority, evidence and scope

**Mathematical priority: provisional.** We separately checked the critical and supercritical density claims, the universal bounds, and the infinite lower-bound family. We did not identify an earlier equivalent proof in the sources searched. This is not a worldwide priority certification.

| Prior source | What was already known | Distinction here |
|---|---|---|
| [Erdős Problem #845 and original references](https://www.erdosproblems.com/845) | Asked whether the sets have density zero for every fixed ratio. | We determine exactly which ratios have density zero. |
| [Van Doorn–Everts, arXiv:2511.04585](https://arxiv.org/html/2511.04585v1), §§2–3 | Original assertion disproved; universal \(6\); below-\(p\) density zero and a general upper with logarithmic factors. Ends by asking for \(C_p=O(p)\). | New critical law, positive lower density for every \(C>p\), subcritical exponent, universal \(4\), and the linear-order answer. Original existence theorem is credited to the authors. |
| [Alexeev, Cambie and van Doorn's discussion](https://www.erdosproblems.com/forum/thread/845) | Candidate \(59049/16384\), seed \(353515\), and Alexeev's proposed recurrence tested at finitely many terms. | We prove exact tightness at every index by an infinite parity descent supported by a single finite seed. The recurrence and original witness are credited to Alexeev. |
| [Formal Conjectures #845](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/845.lean) | Records the earlier Lean-verified existential result with bound \(6\). | Our Lean file checks only the specified finite seed and local lemmas. No end-to-end formalization or Lean priority is claimed. |

Priority searches on 2026-12-08 included the arXiv title and follow-ups; “3-smooth”, “C=3”, “critical”, “positive lower density”; exact constants and seeds \(59049/16384\) and \(353515\); and the corresponding repository and problem discussion. The nearest prior proofs and computational evidence are linked above. The new supercritical claim is positive **lower** density, not density one or convergence of density. No claim is made to resolve the remaining optimal eventual universal ratio, now bracketed by \(59049/16384\) and \(4\).
