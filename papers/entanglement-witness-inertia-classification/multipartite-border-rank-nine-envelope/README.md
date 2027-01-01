# Complete unrestricted inertia envelope at multipartite border rank nine

Ximing Wang — South China University of Technology, January 1, 2027.

[Paper](paper.pdf) · [Source](paper.tex) · [Audit](AUDIT.md) · [Priority](PRIORITY.md) · [Rating](RATING.md).

For positive count r = 9(d+1)+s, d≥6, 0≤s≤8, the exact unrestricted maximum negative count is Q9(r)=2^d−9(d+1), zero below r=63. All lesser counts occur. Ambient-truncated maximum min(Q9(r),N−r) is sharp when ≥d active factors. For r=63–69 at least six factors are necessary. The full smaller-factor requirement at r≥70 is not proved, and is distinct from unrestricted sharpness.

New exact finite inputs and recursive reduction close all nine initial unrestricted rows and seven initial smaller-mode rows. Use `sh reproduce.sh` for the exact certificates and finite rank bound; `python3 verify.py` runs the integer case reduction. Original rank sources/logs are archived in certificates.zip. No Lean or external review.
