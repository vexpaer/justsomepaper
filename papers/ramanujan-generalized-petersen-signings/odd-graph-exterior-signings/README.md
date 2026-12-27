# Sharp even and explicit odd exterior-algebra signings of odd graphs

Ximing Wang (South China University of Technology). **Unformalized.** New analytic infinite-family theorem: for K(2k+1,k), even k has minimum signing norm sqrt(2k+1), with all equality signings characterized by switching and global sign; odd k has strict lower bound sqrt(2k+1) and an explicit signing of exact norm (sqrt(2k−1)+sqrt(2k+7))/2 (not asserted globally optimal for odd k). All k≥2 satisfy the strict Ramanujan signing bound; the unsigned graphs are Ramanujan only for k≤4. K(9,4) has optimum 3, K(7,3) explicit norm (sqrt5+sqrt13)/2.

The analytic proof is independent of all finite tests. The finite SRG appendix reproduces 10 Round-15 signings using frozen edge strings and independent exact Bareiss tests. No external graph catalogue or private draft included.

Reproduce: `python3 verify.py` (stdlib only). The verifier checks 3 even cubic identities, 3 odd matching/compression polynomial identities, 13,461 canonical cover hexagons, plus 10 SRG exact equations and 20 integer PD certificates. No Lean, general Bilu–Linial resolution or global priority certification.
