# Proof and evidence audit (2027-01-01)

- Dependency fixed at main 96d63d2898bf302e8414785208a7dd6def03e69d. This uses the earlier complete unrestricted envelopes k=5 through 9, Borel projection criterion and deletion/evaluation inequality, not unsupported general secant nondefectivity.
- Check seed at r=k(d+1)-1: total max is 2^(d-1)+k-1, so a size 2^(d-1)+k ideal must have dimension ≥k(d+1).
- Physical restriction: if v=d occupied category vertices with <d factors, an incompatible pair forbids 2^(d-2) subsets. If v<d, at most 2^(d-1) faces. For m0=2^d-H+1>3*2^(d-2), v≥d+1.
- Entropy: the splitting proof uses H2(u)≥2u on [0,1/2], strict on the interior. At k=9,d=7,m=128, a deletion of size72 would force exact equality while u=56/128 is in the interior; impossible.
- Monotonicity and exact threshold: f_d(m0)>2^(d-1)+k-1 for the generic parameter, so integer deletion size ≥2^(d-1)+k. All m0+s lie below 2^(d+1). The ceiling (rather than floor) handles equality correctly.
- Induction in s: a large link adds ≥s+1 by the seed; a small positive link reduces the residue and retains the format restriction. Restrict any larger ideal by removing maximal faces.
- Therefore q≥Q−H+1 cannot occur; q≤Q−H. The bound is not asserted sharp. k=9,d=6,r=70,71 remain open under <6 modes. Not a numerical-spectrum or APPT–AS result.
- `python verify.py` independently checked 278,320 integer/rational assertions for d=7…1000, k=5…9, and residue budgets. The infinite argument is analytic. PDF first page visibly names Ximing Wang, South China University of Technology; 3 pages rendered and reviewed.
