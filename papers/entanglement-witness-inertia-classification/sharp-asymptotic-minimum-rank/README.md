# Sharp two-term asymptotics for multipartite border-rank witness rank

For the unrestricted-format minimum total rank R_k of non-PSD level-k witnesses,

    R_k = k log₂ k + k log₂ log₂ k + O(k).

In particular R_k/(k log₂ k) → 1. The explicit bound R_k ≥ b_k+1 uses the integer recurrence in the proof, valid for every k. It replaces the previous iterated-logarithmic gap with a sharp first and second asymptotic term; it does not give every finite minimum or fixed-format classification.

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Audit](AUDIT.md) · [Priority](PRIORITY.md) · [Rating](RATING.md).

Replay `bash REPRODUCE.sh`. Parent provisional O/92 retained; no Lean.

## January 1 follow-up: exact R6=43

[New supplement](../multipartite-border-rank-six-minimum/paper.pdf) proves the unrestricted level-six minimum is exactly 43 and strengthens the finite recurrence at every higher level. See the supplement for scope and exact certificates.
